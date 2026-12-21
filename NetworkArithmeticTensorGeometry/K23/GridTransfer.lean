import NetworkArithmeticTensorGeometry.Arithmetic.PriceTransfer
import NetworkArithmeticTensorGeometry.K23.GridProducts
import NetworkArithmeticTensorGeometry.K23.GridQualified

/-! # Selecting compatible prices on a doubled planar grid

The all-site diagonal controls the scale. The joint diagonal, which omits
the auxiliary sites, supplies a positive exact price with a vanishing cut.
-/

noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

namespace NATG.K23

variable {l : ℕ}

local instance : Nonempty ↥(coordinateCubeCorners (Option Unit) 1) :=
  (coordinateCubeCorners_nonempty _ _).to_subtype

namespace GridProduct

/-- The prescribed cost is the sum of the three mean widths. The arithmetic
bound is used only for binary products in the specified submonoid. -/
def data (h : GridBound l) :
    PriceTransfer (DoubledGridSite (Option Unit) l) (Multiset (Support l)) where
  two := eval (ZMod 2)
  real := eval ℝ
  price := price
  exactOn := exactOn
  nonneg := nonneg
  lift := lift
  anchor := {joint l}
  mem := joint_mem
  pos := by rw [joint_price]; exact mul_pos (by norm_num) innerCubeWidth_pos
  cut := joint_cut
  full := {full l}
  full_two := full_class _
  full_real := full_class _
  loss := 3 * innerCubeWidth (Option Unit)
  bound x hx L y hL hLift :=
    h (eval (ZMod 2) x) hx L (fun i => eval ℝ (y i)) hL (price x) (fun i => price (y i))
      (fun H => (evaluation H x).ge) (fun H i => (evaluation H (y i)).le) hLift

/-- The singleton products give exactly the diagonal constraints used by the
geometric limit, including every nonempty subset of a private grid. -/
theorem qualified {K : Type} [Field K]
    {g : NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K →+ ℝ}
    (hg : IsSpectralPrice unit_le_nonzeroClass g)
    (hu : ∀ x, g (eval K x) ≤ price x)
    (he : ∀ x ∈ exactOn, g (eval K x) = price x) :
    Qualified g := by
  have hs (s : Support l) :
      classPrice g (ofRaw (gridSupportDiagonal K s.val)) = g (eval K {s}) :=
    by rw [← class_single K s, classPrice_eq]
  refine ⟨hg, fun S hS => ?_, fun k S hS h => ?_, ?_⟩
  · exact (hs ⟨S, hS⟩).trans_le ((hu _).trans_eq (price_single ⟨S, hS⟩))
  · exact (hs ⟨S, hS⟩).trans
      ((he _ (private_mem ⟨S, hS⟩ h)).trans (price_single ⟨S, hS⟩))
  · exact (hs (joint l)).trans ((he _ joint_mem).trans (price_single (joint l)))

end GridProduct

/-- The selected prices may depend on the given lift. Each one satisfies
all doubled-grid diagonal constraints on its own field. -/
theorem grid_pair (h : GridBound l)
    {A : TensorClass.{0} (DoubledGridSite (Option Unit) l) (ZMod 2)}
    {B : TensorClass.{0} (DoubledGridSite (Option Unit) l) ℝ}
    (hA : A ≠ 0) (hAB : Lift A B) :
    ∃ g₂ gR, Qualified (K := ZMod 2) (l := l) g₂ ∧ Qualified (K := ℝ) (l := l) gR ∧
      classPrice g₂ A ≤ classPrice gR B := by
  obtain ⟨g₂, gR, hg₂, hgR, hu₂, huR, he₂, heR, hcmp⟩ :=
    (GridProduct.data h).pair hA hAB
  exact ⟨g₂, gR, GridProduct.qualified hg₂ hu₂ he₂, GridProduct.qualified hgR huR heR, hcmp⟩

end NATG.K23

#print axioms NATG.K23.GridProduct.data
#print axioms NATG.K23.GridProduct.qualified
#print axioms NATG.K23.grid_pair
