import NetworkArithmeticTensorGeometry.Shared
import OAI.LinearAlgebra.SpectralBooks.SiteFlatteningProduct

/-! Rank of a product of shared indices over an arbitrary field, including trivial cuts. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks

namespace NATG

variable {V J K : Type} [Fintype V] [Fintype J] [Field K]

/-- Restriction order is target first, source second. -/
abbrev Restricts (X Y : SiteTensor.Raw.{0} V K) := X.Restricts Y

abbrev flatten (S : Finset V) (X : SiteTensor.Raw.{0} V K) :=
  Crossing.cutMatrix (· ∈ S) X.coeff

/-- Fix the column enumeration once so instantiating a network with decidable
vertex equality does not change the inferred enumeration of a cut. -/
abbrev flatRank (S : Finset V) (X : SiteTensor.Raw.{0} V K) : ℕ := (flatten S X).rank

namespace SharedFamily

variable (F : SharedFamily V J) (S : Finset V)

/-- Labels whose supports cross the cut, counted with their original IDs. -/
def crossing := Finset.univ.filter (fun j => Splits S (F.support j))

def capacity := ∏ j ∈ F.crossing S, F.dim j

omit [Fintype V] in
theorem capacity_pos : 0 < F.capacity S :=
  Finset.prod_pos (fun j _ => F.positive j)

omit [Fintype V] in
theorem card_across : Fintype.card (F.Across S) = F.capacity S := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_subtype (F.crossing S) (by simp [crossing]) F.dim).symm

variable (K : Type) [Field K]

/-- Every term is supported on one row and one column. The middle index of
this matrix factorization is precisely the crossing assignment. -/
theorem expand (x : F.Row S) (y : F.Col S) :
    flatten S (F.tensor K) x y =
      ∑ z : F.Across S, (∑ l : F.Left S, if x = F.row S l z then (1 : K) else 0) *
        (∑ r : F.Right S, if y = F.col S r z then (1 : K) else 0) := by
  change Crossing.cutMatrix (· ∈ S) (Crossing.basisTensor (F := K) F.term) x y = _
  rw [Crossing.cutMatrix, Crossing.basisTensor, ← (F.join S).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro r _
  simp only [Equiv.symm_apply_eq, F.cut_term, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Every pair of internal assignments gives an identity submatrix. Different
pairs have disjoint entries by `row_eq` and `col_eq`. -/
theorem identity_block (l : F.Left S) (r : F.Right S) :
    (flatten S (F.tensor K)).submatrix (F.row S l) (F.col S r) = 1 := by
  ext z w
  change flatten S (F.tensor K) (F.row S l z) (F.col S r w) = _
  rw [F.expand]
  simp [F.row_eq, F.col_eq, Matrix.one_apply, ite_and]

/-- The shared-index cut formula (ATG §2, Zhou Lemma 2.26). -/
theorem rank_flatten :
    (flatten S (F.tensor K)).rank = ∏ j ∈ F.crossing S, F.dim j := by
  change _ = F.capacity S
  rw [← F.card_across]
  apply le_antisymm
  · let P : Matrix (F.Row S) (F.Across S) K :=
      fun x z => ∑ l : F.Left S, if x = F.row S l z then 1 else 0
    let Q : Matrix (F.Across S) (F.Col S) K :=
      fun z y => ∑ r : F.Right S, if y = F.col S r z then 1 else 0
    have eq : flatten S (F.tensor K) = P * Q := by
      ext x y
      exact F.expand S K x y
    rw [eq]
    exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width
  · let l : F.Left S := fun j => F.defaultAssignment j
    let r : F.Right S := fun j => F.defaultAssignment j
    have h := (flatten S (F.tensor K)).rank_submatrix_le (F.row S l) (F.col S r)
    rw [F.identity_block, Matrix.rank_one] at h
    exact h

end SharedFamily

theorem rank_flatten_mul (S : Finset V) (X Y : SiteTensor.Raw.{0} V K) :
    (flatten S (X.mul Y)).rank = (flatten S X).rank * (flatten S Y).rank :=
  SiteTensor.cutMatrix_rank_product (· ∈ S) X.coeff Y.coeff

theorem rank_flatten_mono (S : Finset V) {X Y : SiteTensor.Raw.{0} V K} (h : Restricts X Y) :
    (flatten S X).rank ≤ (flatten S Y).rank :=
  Crossing.cutMatrix_rank_le_of_restriction (· ∈ S) X.coeff Y.coeff h

end NATG

#print axioms NATG.SharedFamily.rank_flatten
#print axioms NATG.rank_flatten_mul
#print axioms NATG.rank_flatten_mono
