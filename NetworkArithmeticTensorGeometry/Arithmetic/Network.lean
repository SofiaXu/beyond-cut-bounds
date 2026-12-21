import NetworkArithmeticTensorGeometry.Arithmetic.Powers
import NetworkArithmeticTensorGeometry.TreeCost

/-! # Asymptotic communication lower bounds for one algebraic resource per block -/

open Filter OAI.LinearAlgebra.SpectralBooks
open scoped Topology
noncomputable section
namespace NATG

theorem bits_le_of_le {i j : ℕ} (h : i ≤ j) (hj : 0 < j) : bits i ≤ bits j := by
  by_cases hi : i = 0
  · simpa [hi, bits] using bits_nonneg hj
  exact bits_mono (Nat.pos_of_ne_zero hi) h

namespace Network
variable {V J E K : Type} [Fintype V] [Fintype E] [Fintype J] [DecidableEq V]
  (N : Network V E) {D : ℕ → E → ℕ} {hp : ∀ n e, 0 < D n e}

/-- For a finite network one can pass all the asymptotic cut bounds to the
LP at once. No assumption of convergence of the link allocations is needed. -/
theorem cost_rate_of_cuts (hp : ∀ n e, 0 < D n e) (d : ProperCut V → ℝ)
    (hc : ∀ c : ProperCut V, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      d c - η ≤ (∑ e ∈ N.cutBoundary c, bits (D n e)) / n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound d - δ ≤ N.cost (D n) / n := by
  classical
  obtain ⟨x,y,h⟩ := N.cutLP_strong_duality d
  have hy : 0 ≤ ∑ c, y c := Finset.sum_nonneg fun c _ => h.dual.1 c
  let η := δ / (1 + ∑ c, y c)
  have hη : 0 < η := by unfold η; positivity
  have hsmall : η * (∑ c, y c) ≤ δ := by
    have he : η * (1 + ∑ c, y c) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hall : ∀ᶠ n in atTop, ∀ c, d c - η ≤ (∑ e ∈ N.cutBoundary c, bits (D n e)) / n :=
    Filter.eventually_all.mpr fun c => hc c η hη
  filter_upwards [hall] with n hn
  have hx : CutLP.Primal N.cutBoundary (fun c => d c - η) (fun e => bits (D n e) / n) :=
    ⟨fun e => div_nonneg (bits_nonneg (hp n e)) (Nat.cast_nonneg _),
      fun c => by rw [← Finset.sum_div]; exact hn c⟩
  rw [N.cutBound_eq_of_optimal h, h.value_eq]
  refine le_trans (sub_le_sub_left hsmall _) ?_
  have hw := CutLP.weak_duality hx h.dual
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← mul_div_assoc,
    ← Finset.sum_div] at hw
  exact hw

theorem resource_rate [Field K] {Z : ℕ → SiteTensor.Raw.{0} V K}
    (hr : ∀ᶠ n in atTop, Restricts (Z n) (N.resource K (D n) (hp n))) (S : Finset V) :
    ∀ᶠ n in atTop, bits (flatRank S (Z n)) / n ≤ (∑ e ∈ N.boundary S, bits (D n e)) / n := by
  filter_upwards [hr] with n hn
  rw [← bits_prod _ _ (hp n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact bits_le_of_le ((rank_flatten_mono S hn).trans_eq
    (N.rank_resource (D := D n) (hD := hp n) (K := K) S)) (Finset.prod_pos fun e _ => hp n e)

variable {F : SharedFamily V J} {Z A R : F.Sequence} {b q : ℕ → ℕ} {ε : ℕ → ℝ}
  (h : F.StableApprox Z A R b q ε)
  (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0))
  (hr : ∀ᶠ n in atTop, Restricts ((F.copies n).arrayTensor (Z n))
    (N.resource ℝ (D n) (hp n)))
include h hb hr

theorem stable_cut_rate (S : Finset V) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.demand S - δ ≤ (∑ e ∈ N.boundary S, bits (D n e)) / n := by
  filter_upwards [h.rate S hb δ hδ, N.resource_rate hr S] with n h1 h2
  exact h1.trans h2

theorem stable_cost_rate (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val) - δ ≤ N.cost (D n) / n :=
  N.cost_rate_of_cuts hp _ (fun c => N.stable_cut_rate h hb hr c.val) δ hδ

theorem stable_tree_cost_rate (ht : N.skeleton.IsTree) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.routingCost F - δ ≤ N.cost (D n) / n := by
  classical
  rw [← N.tree_cutBound F ht]
  exact N.stable_cost_rate h hb hr δ hδ

end Network
end NATG

#print axioms NATG.Network.cost_rate_of_cuts
#print axioms NATG.Network.stable_cut_rate
#print axioms NATG.Network.stable_cost_rate
#print axioms NATG.Network.stable_tree_cost_rate
