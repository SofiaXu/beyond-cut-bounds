import NetworkArithmeticTensorGeometry.Arithmetic.PlaneLimit
import NetworkArithmeticTensorGeometry.Arithmetic.PriceTransfer

/-! # Planar spectral comparison of a binary tensor and one real lift

The real witness price may depend on the lifting pair and its placement.
Restriction and grouping take place before the two prices are selected.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.NumberTheory.Transcendence.Tensor (RobustPrice)

namespace NATG

local notation "E" => EuclideanSpace ℝ (Option Unit)

/-- Two compatible spectral systems on the whole plane preserve this one
comparison. The sites of the placement need not be distinct. -/
theorem Lift.plane [RobustPrice] {I : Type} [Fintype I] [Nonempty I]
    {A : Raw.{0} I (ZMod 2)} {B : Raw.{0} I ℝ}
    (h : Lift (ofRaw A) (ofRaw B)) (ha : A.coeff ≠ 0) (p : I → E) :
    ∃ (H₂ : SpectralPlacementPrices (ZMod 2) E) (Hℝ : SpectralPlacementPrices ℝ E),
      H₂.price A p ≤ Hℝ.price B p := by
  classical
  apply PlaneWire.of_finite
  intro V _ _ z a b c hp hca hcb σ
  let D := PlaneWire.data z a b c hp hca hcb
  have hn : groupClass σ (ofRaw A) ≠ 0 :=
    fun he => (A.group_ne_zero_iff σ).mpr ha ((ofRaw_eq_zero_iff _).mp he)
  obtain ⟨g₂, gR, hg₂, hgR, _, _, he₂, heR, hcmp⟩ := D.pair hn (h.group σ)
  obtain ⟨P, q, hq, hP⟩ := PlaneWire.realize z g₂ hg₂
    (fun w => he₂ w (AddSubmonoid.mem_top _))
  obtain ⟨R, r, hr, hR⟩ := PlaneWire.realize z gR hgR
    (fun w => heR w (AddSubmonoid.mem_top _))
  refine ⟨P, R, q, r, hq, hr, ?_⟩
  rw [P.prices.group, R.prices.group, hP, hR]
  exact hcmp

#print axioms Lift.plane

end NATG
