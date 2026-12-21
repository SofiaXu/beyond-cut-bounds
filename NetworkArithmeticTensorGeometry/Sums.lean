import NetworkArithmeticTensorGeometry.NetworkTensor

/-! # Ordinary coefficient sums of images of different network resources

The target format is common to all terms. Addition here is pointwise, whereas
addition in the tensor restriction semiring is direct sum.
-/
noncomputable section
open OAI.LinearAlgebra.SpectralBooks
open scoped Classical
namespace NATG
variable {I U W V E K : Type} [Field K] [Fintype W]

theorem matrix_rank_add_le (M N : Matrix U W K) :
    (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem matrix_rank_sum_le (M : I → Matrix U W K) (s : Finset I) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  induction s using Finset.induction_on with
  | empty => simp [Matrix.rank_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left ih _)

variable [Fintype I] [Fintype V] {B : V → Type} [∀ v, Fintype (B v)]

def rawArray (Z : (∀ v, B v) → K) : SiteTensor.Raw.{0} V K := ⟨B, inferInstance, Z⟩

theorem flatRank_sum_le (S : Finset V) (Z : I → (∀ v, B v) → K) :
    flatRank S (rawArray (∑ i, Z i)) ≤ ∑ i, flatRank S (rawArray (Z i)) := by
  have h : flatten S (rawArray (∑ i, Z i)) = ∑ i, flatten S (rawArray (Z i)) := by
    ext x y
    erw [Matrix.sum_apply]
    simp only [flatten, rawArray, Crossing.cutMatrix, Finset.sum_apply]
    rfl
  unfold flatRank
  rw [h]
  exact matrix_rank_sum_le _ _

namespace Network
variable [Fintype E] [DecidableEq V] (N : Network V E)
  {D : I → E → ℕ} {hp : ∀ i e, 0 < D i e} {Z : I → (∀ v, B v) → K}

/-- For each cut the capacities add *before* taking a logarithm. -/
theorem sum_capacity (h : ∀ i, Restricts (rawArray (Z i)) (N.resource K (D i) (hp i)))
    (S : Finset V) :
    flatRank S (rawArray (∑ i, Z i)) ≤ ∑ i, ∏ e ∈ N.boundary S, D i e := by
  refine (flatRank_sum_le S Z).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (rank_flatten_mono S (h i)).trans_eq
    (N.rank_resource (D := D i) (hD := hp i) (K := K) S)

/-- The witness may depend on the cut. -/
theorem sum_capacity_witness [Nonempty I]
    (h : ∀ i, Restricts (rawArray (Z i)) (N.resource K (D i) (hp i))) (S : Finset V) :
    ∃ i, flatRank S (rawArray (∑ t, Z t)) ≤
      Fintype.card I * ∏ e ∈ N.boundary S, D i e := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun t => ∏ e ∈ N.boundary S, D t e) Finset.univ_nonempty
  refine ⟨i, (N.sum_capacity h S).trans ?_⟩
  simpa using Finset.sum_le_sum hi

end Network
end NATG

#print axioms NATG.flatRank_sum_le
#print axioms NATG.Network.sum_capacity
#print axioms NATG.Network.sum_capacity_witness
