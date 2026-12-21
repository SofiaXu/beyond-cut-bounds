import OAI.LinearAlgebra.SpectralBooks.GridTensorDoubling
import OAI.LinearAlgebra.SpectralBooks.StretchClassPrice

/-! # Diagonal constraints on the two planar grids

The arithmetic selection uses only binary diagonals. A price on each field
may depend on the mesh and on the chosen tensor representatives.
-/

noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

namespace NATG.K23

/-- Upper bounds on all nonempty supports, with equality for each private
grid and for the joint diagonal excluding the auxiliary sites. -/
structure Qualified {K : Type} [Field K] {l : ℕ}
    (g : NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K →+ ℝ) : Prop where
  spectral : IsSpectralPrice unit_le_nonzeroClass g
  upper : ∀ (S : Finset (DoubledGridSite (Option Unit) l)) (hS : S.Nonempty),
    classPrice g (ofRaw (gridSupportDiagonal K S)) ≤ sumPlacedDiagonal S hS
  private_eq : ∀ k (S : Finset (DoubledGridSite (Option Unit) l)) (hS : S.Nonempty),
    S ⊆ gridLabels (Option Unit) l k →
      classPrice g (ofRaw (gridSupportDiagonal K S)) = sumPlacedDiagonal S hS
  joint_eq : let S := gridLabels (Option Unit) l false ∪ gridLabels (Option Unit) l true
    classPrice g (ofRaw (gridSupportDiagonal K S)) =
      sumPlacedDiagonal S ((gridLabels_nonempty (Option Unit) l false).mono Finset.subset_union_left)

end NATG.K23
