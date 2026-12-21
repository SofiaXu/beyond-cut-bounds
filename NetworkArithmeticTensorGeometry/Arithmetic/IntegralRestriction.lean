import NetworkArithmeticTensorGeometry.Arithmetic.Optimal
import Mathlib.Algebra.Field.ZMod

/-! # Reduction of integral local restrictions modulo two

The divisibility-only model constrains the output array. This special case
additionally asks for a real restriction witnessed by integer-valued local
matrices. Its defining equations can be read over the integers and then
reduced modulo two, with the same local formats and resource dimensions.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

namespace NATG
variable {V I J E : Type} [Fintype V] [Fintype I] [Fintype J] [Fintype E]

namespace SharedFamily

/-- A real restriction from the supply `G` to the array `Z` in the format of
`F`, with an integrality condition on the local matrices themselves. -/
def IntegralRestriction (F : SharedFamily V J) (G : SharedFamily V I) (Z : F.ArrayAt) : Prop :=
  ∃ M : ∀ v, F.Leg v → G.Leg v → ℝ,
    (∀ v i j, ∃ m : ℤ, M v i j = m) ∧
    ∀ x, Z x = ∑ y : ∀ v, G.Leg v, (G.tensor ℝ).coeff y * ∏ v, M v (x v) (y v)

private theorem cast_basis (F : SharedFamily V J) (K : Type) [Field K] (x : ∀ v, F.Leg v) :
    (Crossing.basisTensor (F := ℤ) F.term x : K) = (F.tensor K).coeff x := by
  simp only [tensor, Crossing.basisTensor, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : x = F.term s <;> simp [h]

variable {F : SharedFamily V J} {G : SharedFamily V I} {Z A : F.ArrayAt}

theorem IntegralRestriction.restricts (h : F.IntegralRestriction G Z) :
    Restricts (F.arrayTensor Z) (G.tensor ℝ) := by
  obtain ⟨M, _, hM⟩ := h
  exact ⟨M, hM⟩

/-- A `2^q`-divisible error vanishes after reduction. Only integer entries
are reduced. The real field itself has no homomorphism to `ZMod 2`. -/
theorem IntegralRestriction.mod_two (h : F.IntegralRestriction G Z) {q : ℕ} (hq : 1 ≤ q)
    (hsum : (F.tensor ℝ).coeff = Z + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    Restricts (F.tensor (ZMod 2)) (G.tensor (ZMod 2)) := by
  obtain ⟨M, hint, hM⟩ := h
  choose m hm using hint
  refine ⟨fun v i j => (m v i j : ZMod 2), fun x => ?_⟩
  change ∀ v, F.Leg v at x
  obtain ⟨a, ha⟩ := ha x
  let z : ℤ := ∑ y : ∀ v, G.Leg v,
    Crossing.basisTensor (F := ℤ) G.term y * ∏ v, m v (x v) (y v)
  have hz : Crossing.basisTensor (F := ℤ) F.term x = z + (2 : ℤ) ^ q * a := by
    apply Int.cast_injective (α := ℝ)
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
      Int.cast_prod, cast_basis, hsum, Pi.add_apply, ha, hM, hm]
  have h₂ : (2 : ZMod 2) = 0 := by decide
  simpa only [z, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
    Int.cast_prod, cast_basis, h₂, zero_pow (show q ≠ 0 by omega), zero_mul, add_zero]
    using! congrArg (fun t : ℤ => (t : ZMod 2)) hz

end SharedFamily

namespace Network
variable [Nonempty V] [DecidableEq V] (N : Network V E) {F : SharedFamily V J}

/-- Every positive block with this additional local integrality property
is an exact block over the binary field, at unchanged cost. -/
theorem asymptoticCost_le_of_integral_restriction {n q : ℕ} {D : E → ℕ} {hd : ∀ e, 0 < D e}
    {Z A : (F.copies n).ArrayAt} (hn : 0 < n) (hq : 1 ≤ q)
    (hr : (F.copies n).IntegralRestriction (N.wires D hd) Z)
    (hsum : ((F.copies n).tensor ℝ).coeff = Z + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    N.asymptoticCost (F.tensor (ZMod 2)) ≤ N.cost D / n := by
  have hsub := N.blockPrices_subset _ (F.nonzero (ZMod 2))
  refine csInf_le ((N.spectralPrices_bddBelow _).mono hsub) ⟨n, hn, D, hd, ?_, rfl⟩
  rw [Realizes, ← F.copies_class]
  exact ofRaw_le_iff.mpr (hr.mod_two hq hsum ha)

end Network
end NATG

#print axioms NATG.SharedFamily.IntegralRestriction.restricts
#print axioms NATG.SharedFamily.IntegralRestriction.mod_two
#print axioms NATG.Network.asymptoticCost_le_of_integral_restriction
