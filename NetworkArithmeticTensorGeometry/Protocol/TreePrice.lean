import NetworkArithmeticTensorGeometry.Protocol.Sharing
import NetworkArithmeticTensorGeometry.TreeCost
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Integer communication costs on tree skeletons

Use the price of the cheapest link in each parallel bundle. Round separately
for each direction after grouping all labels that need that direction. This
file proves a lower bound and identifies its limit. Attainment needs a causal
construction of a protocol.
-/

noncomputable section
open scoped Classical Topology
open Filter

namespace NATG

variable {V E J : Type} [Fintype V] [Fintype E] [DecidableEq V] {N : Network V E}

theorem Schedule.outBits_pair [DecidableEq E] {n : ℕ} (S : Schedule N n) (A : Finset V) :
    S.outBits A + S.outBits Aᶜ = ∑ e ∈ N.boundary A, S.linkBits e := by
  rw [S.outBits_eq, S.outBits_eq, N.boundary_compl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [S.linkBits_split]
  by_cases h : N.left e ∈ A <;> simp [Network.outDir, h, add_comm]

namespace Network

/-- Aggregate lower bounds that charge each parallel bundle once. -/
theorem bundle_lower (ht : N.skeleton.IsTree) {q : Finset V → ℝ} {x : E → ℝ}
    (hx : ∀ e, 0 ≤ x e) (hq : ∀ A, q A ≤ ∑ e ∈ N.boundary A, x e) :
    ∑ e ∈ N.representatives, N.price e * q (N.cuts e) ≤ ∑ e, N.price e * x e := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := N.representatives)
    (g := N.cheapest) (fun i _ => N.rep_mem i) (fun e => N.price e * x e)]
  apply Finset.sum_le_sum
  intro e he
  apply (mul_le_mul_of_nonneg_left (hq (N.cuts e)) (N.price_nonneg e)).trans
  rw [Finset.mul_sum, N.boundary_cuts_bundle ht, ← N.fiber_eq_bundle he]
  apply Finset.sum_le_sum
  intro f hf
  rw [← (Finset.mem_filter.mp hf).2]
  exact mul_le_mul_of_nonneg_right (N.cheapest_le f) (hx f)

theorem routingCost_eq [Fintype J] (ht : N.skeleton.IsTree) (F : SharedFamily V J) :
    N.routingCost F = ∑ e ∈ N.representatives, N.price e * F.demand (N.cuts e) := by
  apply le_antisymm
  · calc
      _ ≤ ∑ j, (∑ e ∈ N.representatives with Splits (N.cuts e) (F.support j),
            N.price e) * bits (F.dim j) := by
          exact Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (N.steiner_le _ (N.representatives_connect ht _))
              (bits_nonneg (F.positive j))
      _ = _ := by
        simp only [SharedFamily.demand, SharedFamily.crossing, Finset.sum_filter,
          Finset.sum_mul, Finset.mul_sum, mul_ite, ite_mul, zero_mul, mul_zero]
        rw [Finset.sum_comm]
  · have : Nonempty V := N.connected.nonempty
    obtain ⟨D, hD, h, hcost⟩ := N.routingCost_mem F ℚ
    rw [← hcost]
    exact bundle_lower ht (fun e => bits_nonneg (hD e)) (N.cut_bits h)

end Network

namespace Distribution

variable [Fintype J] (D : Distribution V J)

/-- Fixed bit cost at block size k, with zero charged for empty payloads. -/
def blockCost (N : Network V E) (k : ℕ) : ℝ :=
  ∑ e ∈ N.representatives, N.price e *
    ((D.required k (N.cuts e) : ℝ) + D.required k (N.cuts e)ᶜ)

theorem blockCost_le [DecidableEq E] (ht : N.skeleton.IsTree) {k n : ℕ} {S : Schedule N n}
    (P : Protocol S (D.Input k) (D.Output k)) (hP : P.compute = D.deliver k) :
    D.blockCost N k ≤ S.cost := by
  apply Network.bundle_lower (q := fun A => (D.required k A : ℝ) + D.required k Aᶜ)
    (x := fun e => S.linkBits e) ht (fun e => Nat.cast_nonneg _)
  intro A
  rw [← Nat.cast_add, ← Nat.cast_sum, ← S.outBits_pair]
  exact Nat.cast_le.mpr (Nat.add_le_add (D.required_le_outBits k P hP A)
    (D.required_le_outBits k P hP Aᶜ))

omit [Fintype V] in
theorem required_eq (A : Finset V) (k : ℕ) :
    D.required k A = ⌈(k : ℝ) * bits (D.volume A)⌉₊ := by
  rw [required, ← Real.natCeil_logb_natCast, Nat.cast_pow, Real.logb_pow, bits, Nat.cast_ofNat]

omit [Fintype V] in
theorem required_limit (A : Finset V) :
    Tendsto (fun k : ℕ => (D.required k A : ℝ) / k) atTop (𝓝 (bits (D.volume A))) := by
  have hu : Tendsto (fun k : ℕ => bits (D.volume A) + 1 / (k : ℝ)) atTop
      (𝓝 (bits (D.volume A))) := by
    simpa using (tendsto_const_nhds (x := bits (D.volume A))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := bits (D.volume A))) hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    rw [D.required_eq, le_div_iff₀ (Nat.cast_pos.mpr hk), mul_comm]
    exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    rw [D.required_eq, div_le_iff₀ hk', add_mul, div_mul_cancel₀ _ hk'.ne', mul_comm]
    exact (Nat.ceil_lt_add_one (mul_nonneg (bits_nonneg (D.volume_pos A)) hk'.le)).le

/-- Integer rounding vanishes per copy. The limit equals the exact minimum
of the single-resource algebraic problem for the underlying label family. -/
theorem blockCost_limit (ht : N.skeleton.IsTree) :
    Tendsto (fun k : ℕ => D.blockCost N k / k) atTop (𝓝 (N.routingCost D.toSharedFamily)) := by
  rw [Network.routingCost_eq ht]
  simp only [blockCost, Finset.sum_div, mul_div_assoc, add_div]
  apply tendsto_finsetSum
  intro e _
  rw [← D.demand_split]
  exact ((D.required_limit _).add (D.required_limit _)).const_mul _

end Distribution

#print axioms Network.routingCost_eq
#print axioms Distribution.blockCost_le
#print axioms Distribution.required_eq
#print axioms Distribution.blockCost_limit

end NATG
