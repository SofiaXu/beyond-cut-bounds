import NetworkArithmeticTensorGeometry.Arithmetic.PlaneFlat
import NetworkArithmeticTensorGeometry.K23.GridBound
import NetworkArithmeticTensorGeometry.Spectrum
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal

/-! # Formal products of binary diagonals on the doubled planar grid

Every generator has the same three-page price for all choices of the
planar spectral systems. Multiplicities are retained on both fields.
The exactness submonoid is tested after evaluation over the binary field.
-/

noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks SiteTensor SiteTensor.BookFactors
open scoped Classical

namespace NATG.K23.GridProduct

variable {l : ℕ} {K : Type} [Field K]

abbrev Support (l : ℕ) := {S : Finset (DoubledGridSite (Option Unit) l) // S.Nonempty}

private def extend {M : Type*} [AddCommMonoid M] (f : Support l → M) :
    Multiset (Support l) →+ M where
  toFun w := (w.map f).sum
  map_zero' := by simp
  map_add' w u := by simp

private theorem extend_single {M : Type*} [AddCommMonoid M] (f : Support l → M)
    (s : Support l) : extend f {s} = f s := by
  change (({s} : Multiset _).map f).sum = f s
  simp

/-- Independent copies of the binary diagonal on each listed support. -/
def eval (K : Type) [Field K] :
    Multiset (Support l) →+ NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K :=
  extend fun s => Additive.ofMul ⟨ofRaw (gridSupportDiagonal K s.val), fun h =>
    gridSupportDiagonal_ne_zero s.property ((ofRaw_eq_zero_iff _).mp h)⟩

def price : Multiset (Support l) →+ ℝ :=
  extend fun s => sumPlacedDiagonal s.val s.property

theorem class_single (K : Type) [Field K] (s : Support l) :
    classOfProduct (eval K {s}) = ofRaw (gridSupportDiagonal K s.val) := by
  rw [eval, extend_single]
  rfl

theorem price_single (s : Support l) : price {s} = sumPlacedDiagonal s.val s.property :=
  extend_single _ _

private theorem class_mask (K : Type) [Field K] (s : Support l) :
    classOfProduct (eval K {s}) = ofRaw (Raw.maskDiagonal K s.val (Fin 2)) := by
  rw [class_single]
  let σ : s.val ↪ DoubledGridSite (Option Unit) l := ⟨Subtype.val, Subtype.val_injective⟩
  exact Raw.ofRaw_group_diagonal_eq_mask σ s.val (fun i => by simp [σ]) (Fin 2)

theorem lift (w : Multiset (Support l)) :
    Lift (classOfProduct (eval (ZMod 2) w)) (classOfProduct (eval ℝ w)) := by
  induction w using Multiset.induction_on with
  | empty => rw [map_zero, map_zero]; exact Lift.one
  | cons s w ih =>
    have hs := Lift.maskDiagonal (I := DoubledGridSite (Option Unit) l) s.val 2
    rw [← class_mask (ZMod 2) s, ← class_mask ℝ s] at hs
    rw [← Multiset.singleton_add, map_add, map_add]
    exact hs.mul ih

theorem evaluation (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit)))
    (w : Multiset (Support l)) : gridEvaluation H (eval K w) = price w := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons s w ih =>
    rw [← Multiset.singleton_add, map_add, map_add, ih, map_add, price_single,
      gridEvaluation_eq H _ _ (class_single K s)]
    exact congrArg (· + price w) (sumGridTensorPrices_gridSupport H (plane_diagonal H) _ _)

private theorem width_nonneg (S : Finset (EuclideanSpace ℝ (Option Unit))) (hS : S.Nonempty) :
    0 ≤ meanWidth S hS := by
  let x := hS.choose
  rw [← meanWidth_translate S hS (-x)]
  exact mul_nonneg (Real.sqrt_nonneg _) (MeasureTheory.integral_nonneg
    (support_nonneg_of_zero_mem (Finset.mem_image.mpr ⟨x, hS.choose_spec, add_neg_cancel x⟩)))

theorem nonneg (w : Multiset (Support l)) : 0 ≤ price w := by
  induction w using Multiset.induction_on with
  | empty => simp
  | cons s w ih =>
    rw [← Multiset.singleton_add, map_add, price_single]
    exact add_nonneg (add_nonneg (add_nonneg (width_nonneg _ _) (width_nonneg _ _))
      (width_nonneg _ _)) ih

/-- The binary tensor is a product of private factors and joint diagonals. -/
def exactOn : AddSubmonoid (Multiset (Support l)) :=
  (targetProducts (ZMod 2) (NoncentralGrid (Option Unit) l) (NoncentralGrid (Option Unit) l)
    (coordinateCubeCorners (Option Unit) 1)).comap (eval (ZMod 2))

theorem private_mem (s : Support l) {k : Bool} (hs : s.val ⊆ gridLabels (Option Unit) l k) :
    {s} ∈ exactOn := by
  let B := NoncentralGrid (Option Unit) l
  let O := ↥(coordinateCubeCorners (Option Unit) 1)
  let T := gridSupportDiagonal (ZMod 2) s.val
  have ht : T.coeff ≠ 0 := gridSupportDiagonal_ne_zero s.property
  have hu := gridSupportDiagonal_private (F := ZMod 2) hs
  change eval (ZMod 2) {s} ∈ targetProducts (ZMod 2) B B O
  cases k
  · obtain ⟨p, hp⟩ := exists_privateData_left_of_subsingleton T ht
      (fun _ => hu _ (by simp [mem_gridLabels_false_iff, gridCenter]))
      (fun _ => hu _ (by simp [mem_gridLabels_false_iff, gridCenter]))
    have he : eval (ZMod 2) {s} = p.left O B :=
      Additive.toMul.injective (Subtype.ext ((class_single (ZMod 2) s).trans hp.symm))
    rw [he]
    exact left_mem p
  · obtain ⟨p, hp⟩ := exists_privateData_right_of_subsingleton T ht
      (fun _ => hu _ (by simp [mem_gridLabels_true_iff, gridCenter]))
      (fun _ => hu _ (by simp [mem_gridLabels_true_iff, gridCenter]))
    have he : eval (ZMod 2) {s} = p.right O B :=
      Additive.toMul.injective (Subtype.ext ((class_single (ZMod 2) s).trans hp.symm))
    rw [he]
    exact right_mem p

def joint (l : ℕ) : Support l :=
  ⟨gridLabels (Option Unit) l false ∪ gridLabels (Option Unit) l true,
    (gridLabels_nonempty _ _ false).mono Finset.subset_union_left⟩

theorem joint_mem : {joint l} ∈ exactOn := by
  let B := NoncentralGrid (Option Unit) l
  let O := ↥(coordinateCubeCorners (Option Unit) 1)
  have he : eval (ZMod 2) {joint l} = jointDiagonal (ZMod 2) B B O :=
    Additive.toMul.injective (Subtype.ext ((class_single (ZMod 2) (joint l)).trans
      (ofRaw_gridLabels_union_diagonal (ZMod 2) (Option Unit) l)))
  change eval (ZMod 2) {joint l} ∈ targetProducts (ZMod 2) B B O
  rw [he]
  exact diagonal_mem

theorem joint_price : price {joint l} = 3 * innerCubeWidth (Option Unit) := by
  rw [price_single, sumPlacedDiagonal]
  simp only [joint, meanWidth_gridLabels_union]
  ring

/-- An auxiliary site is not occupied by the joint diagonal. -/
theorem joint_cut : ∃ f, logPoint f (eval ℝ {joint l}) = 0 := by
  obtain ⟨z, hz⟩ := coordinateCubeCorners_nonempty (Option Unit) 1
  let c : DoubledGridSite (Option Unit) l := .inr ⟨z, hz⟩
  let s : ProperCut (DoubledGridSite (Option Unit) l) :=
    ⟨{c}, Finset.singleton_nonempty _, gridCenter, by simp [gridCenter, c]⟩
  refine ⟨SpectralPoint.cut ℝ s, ?_⟩
  have hn : ¬ Splits s.val (joint l).val := by
    rintro ⟨⟨i, hi, h⟩, _⟩
    have hi' : i = c := Finset.mem_singleton.mp h
    subst i
    obtain ⟨_, he⟩ := mem_gridLabels_union_iff.mp hi
    simp [c] at he
  have h := SpectralPoint.cut_diversity ℝ s zero_le_one (joint l).val
  rw [ite_eq_right hn, SpectralPoint.diversity, maskDiagonalPrice, rawLogPrice, one_mul,
    ← class_mask ℝ (joint l)] at h
  exact h

def full (l : ℕ) : Support l := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem full_class (K : Type) [Field K] : 2 ≤ classOfProduct (eval K {full l}) := by
  rw [class_mask, full, SpectralPoint.full_diagonal, one_add_one_eq_two]

end NATG.K23.GridProduct

#print axioms NATG.K23.GridProduct.lift
#print axioms NATG.K23.GridProduct.evaluation
#print axioms NATG.K23.GridProduct.nonneg
#print axioms NATG.K23.GridProduct.private_mem
#print axioms NATG.K23.GridProduct.joint_mem
#print axioms NATG.K23.GridProduct.joint_price
#print axioms NATG.K23.GridProduct.joint_cut
#print axioms NATG.K23.GridProduct.full_class
