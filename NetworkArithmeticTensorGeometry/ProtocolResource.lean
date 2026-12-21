import NetworkArithmeticTensorGeometry.ProtocolCost
import NetworkArithmeticTensorGeometry.Factorization
import NetworkArithmeticTensorGeometry.NetworkTensor

/-!
# From event wires to a single network resource

Grouping the events of each physical link preserves the restriction class.
The two directions have separate timing budgets but their dimensions multiply
when passing to the undirected algebraic resource.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

namespace NATG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {N : Network V E} {n : ℕ}

namespace Schedule

variable (S : Schedule N n)

def dimension (e : E) : ℕ := 2 ^ S.linkBits e

theorem dimension_pos (e : E) : 0 < S.dimension e := pow_pos (by decide) _

theorem bits_dimension (e : E) : NATG.bits (S.dimension e) = S.linkBits e := by
  simp [NATG.bits, dimension, Real.logb_pow]

theorem resource_cost : N.cost S.dimension = S.cost := by
  simp only [Network.cost, cost, S.bits_dimension]

omit [DecidableEq E] in
theorem wires_support (i : Fin n) :
    S.wires.support i = {N.left (S.edge i), N.right (S.edge i)} := by
  change {S.sender i, S.receiver i} = _
  unfold sender receiver
  split
  · rfl
  · exact Finset.pair_comm _ _

/-- All events with the same edge ID pack into a single alphabet. Unused edges
have dimension one, and parallel links with distinct IDs are kept separate. -/
theorem resource_eq (K : Type) [Field K] :
    ofRaw (S.wires.tensor K) = ofRaw (N.resource K S.dimension S.dimension_pos) := by
  let : Nonempty V := N.connected.nonempty
  rw [S.wires.ofRaw_tensor, (N.wires S.dimension S.dimension_pos).ofRaw_tensor]
  rw [← Finset.prod_fiberwise Finset.univ S.edge
    (fun i => ofRaw (Raw.maskDiagonal K (S.wires.support i) (Fin (S.wires.dim i))))]
  apply Finset.prod_congr rfl
  intro e _
  let f := maskDiagonalHom K {N.left e, N.right e} (Finset.insert_nonempty _ _)
  calc
    _ = ∏ i ∈ S.events e, f (2 ^ S.bits i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [S.wires_support i, S.mem_events.mp hi]
      rfl
    _ = f (2 ^ S.linkBits e) := by rw [← map_prod, Finset.prod_pow_eq_pow_sum]; rfl
    _ = _ := rfl

theorem linkBits_le {τ : Fin n → ℝ} (h : S.Timing τ) (e : E) :
    (S.linkBits e : ℝ) ≤ (∑ k, τ k) * (N.bandwidthLR e + N.bandwidthRL e) := by
  rw [S.linkBits_split, Nat.cast_add, mul_add]
  exact add_le_add ((div_le_iff₀ (N.bandwidthLR_pos e)).mp (max_le_iff.mp
    (S.full_duplex_bound h e)).1) ((div_le_iff₀ (N.bandwidthRL_pos e)).mp (max_le_iff.mp
    (S.full_duplex_bound h e)).2)

#print axioms resource_eq
#print axioms resource_cost

end Schedule

namespace Protocol

variable {S : Schedule N n} {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
variable (P : Protocol S X Y) (K : Type) [Field K]

/-- The protocol graph tensor is a local linear restriction of the packed resource. -/
theorem restricts_resource :
    Restricts (graphTensor K P.compute) (N.resource K S.dimension S.dimension_pos) :=
  ofRaw_le_iff.mp ((ofRaw_le_iff.mpr (P.graph_restricts K)).trans_eq (S.resource_eq K))

theorem cut_rank_bound (A : Finset V) :
    flatRank A (graphTensor K P.compute) ≤ 2 ^ (∑ e ∈ N.boundary A, S.linkBits e) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact (rank_flatten_mono A (P.restricts_resource K)).trans_eq
    (N.rank_resource (K := K) (D := S.dimension) (hD := S.dimension_pos) A)

variable [∀ v, Nonempty (X v)]

omit [DecidableEq E] [DecidableEq V] in
/-- Any task with an input has a nonzero graph tensor, even over finite fields. -/
theorem graph_rank_pos (f : (∀ v, X v) → ∀ v, Y v) (A : Finset V) :
    0 < flatRank A (graphTensor K f) := by
  let x : ∀ v, X v := fun _ => Classical.choice inferInstance
  let z : ∀ v, X v × Y v := fun v => (x v, f x v)
  let a := Crossing.cutEquiv (· ∈ A) (fun v => X v × Y v) z
  let r := fun _ : Unit => a.1
  let c := fun _ : Unit => a.2
  have one : (flatten A (graphTensor K f)).submatrix r c = 1 := by
    ext i j
    change (graphTensor K f).coeff ((Crossing.cutEquiv (· ∈ A) (fun v => X v × Y v)).symm a) = _
    rw [show (Crossing.cutEquiv (· ∈ A) (fun v => X v × Y v)).symm a = z from
      Equiv.symm_apply_apply _ _]
    simp [graphTensor, z]
  have h := (flatten A (graphTensor K f)).rank_submatrix_le r c
  rw [one, Matrix.rank_one, Fintype.card_unit] at h
  exact h

theorem cut_bits_bound (A : Finset V) :
    bits (flatRank A (graphTensor K P.compute)) ≤ ∑ e ∈ N.boundary A, (S.linkBits e : ℝ) := by
  have h := bits_mono (graph_rank_pos K P.compute A) (P.cut_rank_bound K A)
  simpa [bits, Real.logb_pow] using h

/-- A relaxation involving only the computed function and link prices. -/
theorem cut_bound_le_cost :
    N.cutBound (fun c => bits (flatRank c.val (graphTensor K P.compute))) ≤ S.cost :=
  N.cutBound_le (x := fun e => S.linkBits e)
    ⟨fun _ => Nat.cast_nonneg _, fun c => P.cut_bits_bound K c.val⟩

/-- A cut may use either direction of each crossing link, at most up to the
sum of its two directional rates. -/
theorem cut_time_bound (A : Finset V) {τ : Fin n → ℝ} (h : S.Timing τ) :
    bits (flatRank A (graphTensor K P.compute)) ≤
      (∑ k, τ k) * ∑ e ∈ N.boundary A, (N.bandwidthLR e + N.bandwidthRL e) := by
  rw [Finset.mul_sum]
  exact (P.cut_bits_bound K A).trans (Finset.sum_le_sum fun e _ => S.linkBits_le h e)

#print axioms restricts_resource
#print axioms cut_rank_bound
#print axioms cut_bound_le_cost
#print axioms cut_time_bound

end Protocol
end NATG
