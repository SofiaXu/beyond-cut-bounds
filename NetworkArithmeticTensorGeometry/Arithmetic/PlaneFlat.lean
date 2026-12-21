import OAI.LinearAlgebra.SpectralBooks.GridCubeExtension
import OAI.LinearAlgebra.SpectralBooks.BinaryJointConvexity

/-! # The flat law for any spectral price system on the plane -/

open OAI.LinearAlgebra.SpectralBooks

namespace NATG

theorem plane_diagonal {K : Type} [Field K]
    (P : SpectralPlacementPrices K (EuclideanSpace ℝ (Option Unit)))
    (S : Finset (EuclideanSpace ℝ (Option Unit))) (hS : S.Nonempty) :
    P.diagonal S = meanWidth S hS := by
  have h := innerProductSpace_catZero (EuclideanSpace ℝ (Option Unit))
  have hj : P.JointlyConvexDiagonal h :=
    P.jointlyConvexDiagonal_of_raw h (SiteTensor.rawDiagonalJointConvexity K)
  simpa using P.flatDiagonalLaw_isometry h hj isometry_id S hS

#print axioms plane_diagonal

end NATG
