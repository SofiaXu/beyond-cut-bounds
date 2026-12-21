import NetworkArithmeticTensorGeometry.Arithmetic.Lift
import OAI.LinearAlgebra.SpectralBooks.GridPriceSelection

/-! # A uniform estimate on one doubled grid -/

noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks SiteTensor SiteTensor.BookFactors
open scoped Classical

namespace NATG.K23

variable {K : Type} [Field K] {l : ℕ}

/-- Evaluate a nonzero product on the shared page or on one of the two private pages. -/
def gridPagePrice (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit)))
    (page : Option Bool) : NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K →+ ℝ :=
  (H.exists_spectralPrice_of_placement (gridPlacement page)).choose

/-- The three valuations all use the same Euclidean placement prices. -/
def gridEvaluation (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit))) :
    NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K →+ ℝ :=
  gridPagePrice H none + gridPagePrice H (some false) + gridPagePrice H (some true)

/-- The arithmetic estimate needed on the finite grid. Both price hypotheses
are uniform over planar spectral prices, independently for the two fields. -/
def GridBound (l : ℕ) : Prop :=
  ∀ (x : NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) (ZMod 2)),
    x ∈ targetProducts (ZMod 2) (NoncentralGrid (Option Unit) l)
      (NoncentralGrid (Option Unit) l) (coordinateCubeCorners (Option Unit) 1) →
    ∀ (L : ℕ) (y : Fin L → NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) ℝ),
      0 < L → ∀ (A : ℝ) (b : Fin L → ℝ),
      (∀ H : SpectralPlacementPrices (ZMod 2) (EuclideanSpace ℝ (Option Unit)),
        A ≤ gridEvaluation H x) →
      (∀ H : SpectralPlacementPrices ℝ (EuclideanSpace ℝ (Option Unit)),
        ∀ i, gridEvaluation H (y i) ≤ b i) →
      Lift (classOfProduct x) (∑ i, classOfProduct (y i)) →
        ∃ i, A ≤ b i + (3 * innerCubeWidth (Option Unit)) * Real.logb 2 L

theorem gridPagePrice_eq (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit)))
    (page : Option Bool) (T : Raw.{0} (DoubledGridSite (Option Unit) l) K)
    (x : NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K)
    (hx : classOfProduct x = ofRaw T) :
    gridPagePrice H page x = H.price T (gridPlacement page) := by
  rw [← classPrice_eq, hx]
  exact ((H.exists_spectralPrice_of_placement (gridPlacement page)).choose_spec.2 T).symm

theorem gridEvaluation_eq (H : SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit)))
    (T : Raw.{0} (DoubledGridSite (Option Unit) l) K)
    (x : NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K)
    (hx : classOfProduct x = ofRaw T) :
    gridEvaluation H x = sumGridTensorPrices H T := by
  simp only [gridEvaluation, AddMonoidHom.add_apply, gridPagePrice_eq H _ T x hx,
    sumGridTensorPrices]

end NATG.K23

#print axioms NATG.K23.gridEvaluation_eq
