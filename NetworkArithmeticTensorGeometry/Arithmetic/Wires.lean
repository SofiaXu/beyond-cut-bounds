import NetworkArithmeticTensorGeometry.Arithmetic.Lift
import NetworkArithmeticTensorGeometry.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Finite products of binary wires in a Euclidean placement -/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor

namespace NATG

variable {V : Type} [Fintype V]

/-- Multiplicities of ordered pairs count independent binary labels. -/
def planeWireCost (p : V → EuclideanSpace ℝ (Option Unit)) (w : V × V → ℕ) : ℝ :=
  ∑ e : V × V, (w e : ℝ) * dist (p e.1) (p e.2)

variable [DecidableEq V] [Nonempty V]

def wireClass (K : Type) [Field K] (w : V × V → ℕ) : TensorClass.{0} V K :=
  ∏ e : V × V, ofRaw (Raw.maskDiagonal K {e.1, e.2} (Fin 2)) ^ w e

theorem wireClass_ne_zero (K : Type) [Field K] (w : V × V → ℕ) : wireClass K w ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun e _ => pow_ne_zero _ ?_
  exact fun h => Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty ..) (Fin 2)
    ((ofRaw_eq_zero_iff _).mp h)

theorem wireClass_lift (w : V × V → ℕ) : Lift (wireClass (ZMod 2) w) (wireClass ℝ w) :=
  Lift.prod _ fun e _ => (Lift.maskDiagonal _ 2).pow (w e)

end NATG

#print axioms NATG.wireClass_ne_zero
#print axioms NATG.wireClass_lift
