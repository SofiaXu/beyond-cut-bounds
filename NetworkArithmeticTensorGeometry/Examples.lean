import NetworkArithmeticTensorGeometry.Arithmetic.Powers
import Mathlib.FieldTheory.Finite.Basic

/-! # Boundary cases for the independent-label formula -/

namespace NATG.Examples
open SharedFamily

/-- The first two labels have identical supports. The last is local. -/
def repeated : SharedFamily (Fin 3) (Fin 3) where
  support j := if j = 2 then {1} else {0, 1, 2}
  occupied j := by split <;> simp
  dim j := if j = 2 then 5 else if j = 1 then 3 else 2
  positive j := by split_ifs <;> decide

theorem repeated_crossing : repeated.crossing {0} = {0,1} := by
  classical
  ext j
  unfold crossing
  rw [Finset.mem_filter]
  fin_cases j <;> simp [repeated, Splits]

/-- The characteristic divides the answer. Counting a Gram determinant
instead would be unsafe here. -/
theorem repeated_mod_two :
    flatRank {0} (repeated.tensor (ZMod 2)) = 6 := by
  rw [flatRank, rank_flatten, repeated_crossing]
  simp [repeated]

theorem empty_shore {V J K : Type} [Fintype V] [Fintype J] [Field K] (F : SharedFamily V J) :
    flatRank ∅ (F.tensor K) = 1 := by
  rw [flatRank, rank_flatten]
  simp [crossing, Splits]

theorem empty_family {V J K : Type} [Fintype V] [Fintype J] [IsEmpty J] [Field K]
    (F : SharedFamily V J) (S : Finset V) : flatRank S (F.tensor K) = 1 := by
  rw [flatRank, rank_flatten]
  simp [crossing]

theorem zero_copies {V J K : Type} [Fintype V] [Fintype J] [Field K]
    (F : SharedFamily V J) (S : Finset V) : flatRank S ((F.copies 0).tensor K) = 1 :=
  empty_family _ S

end NATG.Examples

#print axioms NATG.Examples.repeated_mod_two
#print axioms NATG.Examples.zero_copies
