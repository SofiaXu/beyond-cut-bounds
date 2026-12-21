import NetworkArithmeticTensorGeometry.K23.GridBound
import NetworkArithmeticTensorGeometry.Arithmetic.PlaneFlat

/-! # The three coordinate evaluations on a doubled planar grid

The joint binary diagonal has the same width on all three pages. Collapsing
the opposite family therefore identifies each private diagonal price on the
shared page without a second geometric calculation.
-/

noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks SiteTensor SiteTensor.BookFactors
open OAI.MatrixMultiplication.Foundation PermutationStretch SitePriceEval
open scoped Classical

namespace NATG.K23

local notation "E" => EuclideanSpace ℝ (Option Unit)
local notation "B" => NoncentralGrid (Option Unit)
local notation "O" => coordinateCubeCorners (Option Unit) 1

variable {K : Type} [Field K] {l : ℕ}

private theorem page_spectral (H : SpectralPlacementPrices K E) (page : Option Bool) :
    IsSpectralPrice unit_le_nonzeroClass (gridPagePrice (l := l) H page) :=
  (H.exists_spectralPrice_of_placement (gridPlacement (n := l) page)).choose_spec.1

private theorem page_class_price (H : SpectralPlacementPrices K E) (page : Option Bool)
    (T : Raw.{0} (DoubledGridSite (Option Unit) l) K) :
    classPrice (gridPagePrice H page) (ofRaw T) = H.price T (gridPlacement page) :=
  ((H.exists_spectralPrice_of_placement (gridPlacement page)).choose_spec.2 T).symm

/-- The coordinate price includes trivial slots for the auxiliary corners. -/
def pageEval (H : SpectralPlacementPrices K E) (page : Option Bool) : SitePriceEval K (B l) (B l) :=
  ofSupportedClassPrice (gridPagePrice H page) (page_spectral H page)

theorem pageEval_value (H : SpectralPlacementPrices K E) (page : Option Bool)
    {U : Type} {X Y : B l → Type} [Fintype U] [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]
    (T : Tensor K U (∀ i, X i) (∀ j, Y j)) :
    (pageEval H page).value T =
      H.price (Raw.withTrivial O (bookRaw T)) (gridPlacement page) :=
  page_class_price H page _

private theorem pageEval_joint (H : SpectralPlacementPrices K E) (l : ℕ) (page : Option Bool) :
    (pageEval H page).value (diagAll (K := K) (B l) (B l) (Fin 2)) =
      innerCubeWidth (Option Unit) := by
  let S := gridLabels (Option Unit) l false ∪ gridLabels (Option Unit) l true
  have hs : S.Nonempty := (gridLabels_nonempty (Option Unit) l false).mono Finset.subset_union_left
  have hj : ofRaw (gridSupportDiagonal K S) = ofRaw (jointRaw K (B l) (B l) O) :=
    ofRaw_gridLabels_union_diagonal K (Option Unit) l
  change classPrice (gridPagePrice H page) (ofRaw (jointRaw K (B l) (B l) O)) = _
  rw [← hj, page_class_price, gridSupport_price H S hs, plane_diagonal H _ (hs.image _)]
  exact meanWidth_gridLabels_union (Option Unit) l page

private theorem private_page_price (H : SpectralPlacementPrices K E)
    (T : Raw.{0} (DoubledGridSite (Option Unit) l) K) {page : Option Bool}
    (h : ∀ i, gridPlacement page i = gridPlacement none i ∨ Fintype.card (T.Leg i) = 1) :
    H.price T (gridPlacement page) = H.price T (gridPlacement none) := by
  apply dist_le_zero.mp
  refine (H.transport T _ _).trans (Finset.sum_nonpos fun i _ => ?_)
  rcases h i with hi | hi <;> simp [hi]

/-- Product, sum, grouping, agreement and normalization for permutation stretch. -/
theorem pageEval_laws (H : SpectralPlacementPrices K E) (l : ℕ) :
    let a := pageEval (l := l) H none
    let b := pageEval (l := l) H (some false)
    let c := pageEval (l := l) H (some true)
    let D := innerCubeWidth (Option Unit)
    a.BinaryProductAdditive ∧ b.BinaryProductAdditive ∧ c.BinaryProductAdditive ∧
    a.OrdinarySumBound D ∧ c.OrdinarySumBound D ∧
    b.MonoGroupedC ∧ c.MonoGroupedB ∧ b.AgreesB a ∧ c.AgreesC a ∧
    a.value (diagAll (K := K) (B l) (B l) (Fin 2)) = D ∧
    a.value (diagB (K := K) (B l) (B l) (Fin 2)) = D ∧
    a.value (diagC (K := K) (B l) (B l) (Fin 2)) = D := by
  intro a b c D
  have hadd (page) : (pageEval (l := l) H page).BinaryProductAdditive :=
    ofSupportedClassPrice_binaryProductAdditive _ (page_spectral H page)
  have hsum (page) : (pageEval (l := l) H page).OrdinarySumBound D := by
    unfold D
    rw [← pageEval_joint H l page]
    exact ofSupportedClassPrice_ordinarySumBound_diagAll _ (page_spectral H page)
  have hbc : b.MonoGroupedC := by
    apply wireCollapseC_monoGroupedC _ (page_spectral H (some false))
    intro j
    rw [page_class_price, ← H.group, H.wire]
    simp [gridPlacement]
  have hcb : c.MonoGroupedB := by
    apply wireCollapseB_monoGroupedB _ (page_spectral H (some true))
    intro i
    rw [page_class_price, ← H.group, H.wire]
    simp [gridPlacement]
  have hagB : b.AgreesB a := by
    intro U X _ _ T _
    unfold a b
    rw [pageEval_value, pageEval_value]
    apply private_page_price
    rintro ((u | (i | j)) | o)
    · exact Or.inl rfl
    · exact Or.inl (by simp)
    · exact Or.inr Fintype.card_unit
    · exact Or.inr (Fintype.card_unique : Fintype.card PUnit = 1)
  have hagC : c.AgreesC a := by
    intro U Y _ _ T _
    unfold a c
    rw [pageEval_value, pageEval_value]
    apply private_page_price
    rintro ((u | (i | j)) | o)
    · exact Or.inl rfl
    · exact Or.inr Fintype.card_unit
    · exact Or.inl (by simp)
    · exact Or.inr (Fintype.card_unique : Fintype.card PUnit = 1)
  refine ⟨hadd _, hadd _, hadd _, hsum _, hsum _, hbc, hcb, hagB, hagC,
    pageEval_joint H l none, ?_, ?_⟩
  · exact ((hbc.value_diagAll_eq_diagB (Fin 2)).trans
      (hagB _ (privateDiagonal K (B l)).coeff_ne)).symm.trans (pageEval_joint H l (some false))
  · exact ((hcb.value_diagAll_eq_diagC (Fin 2)).trans
      (hagC _ (privateDiagonal K (B l)).coeff_ne)).symm.trans (pageEval_joint H l (some true))

end NATG.K23

#print axioms NATG.K23.pageEval_value
#print axioms NATG.K23.pageEval_laws
