import NetworkArithmeticTensorGeometry.Arithmetic.Powers
import OAI.LinearAlgebra.SpectralBooks.ScalarExtensionSpectrum
import OAI.LinearAlgebra.SpectralBooks.SiteTensor.TensorGrouping
import Mathlib.Algebra.Field.ZMod

/-! # Integer lifts between two restriction semirings

The integer tensor is an intermediate witness. Its images in the two fields
are compared in opposite directions. Only matrices over the binary field are
lifted when a prescribed target format is needed.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

namespace NATG

variable {I : Type} [Fintype I] [Nonempty I]

/-- An integer tensor whose reduction supplies the target and whose real
image is obtainable from the supply. -/
def Lift (A : TensorClass.{0} I (ZMod 2)) (B : TensorClass.{0} I ℝ) : Prop :=
  ∃ T : TensorClass.{0} I ℤ, A ≤ mapScalars (Int.castRingHom (ZMod 2)) T ∧
    mapScalars (Int.castRingHom ℝ) T ≤ B

namespace Lift

variable {A A' : TensorClass.{0} I (ZMod 2)} {B B' : TensorClass.{0} I ℝ}

theorem mono (h : Lift A B) (ha : A' ≤ A) (hb : B ≤ B') : Lift A' B' := by
  obtain ⟨T, ht, hu⟩ := h
  exact ⟨T, ha.trans ht, hu.trans hb⟩

theorem mono_left (h : Lift A B) (ha : A' ≤ A) : Lift A' B := h.mono ha le_rfl

theorem mono_right (h : Lift A B) (hb : B ≤ B') : Lift A B' := h.mono le_rfl hb

theorem zero : Lift (I := I) 0 0 := ⟨0, by simp⟩

theorem one : Lift (I := I) 1 1 := ⟨1, by simp⟩

theorem add (h : Lift A B) (h' : Lift A' B') : Lift (A + A') (B + B') := by
  obtain ⟨T, ht, hu⟩ := h
  obtain ⟨S, hs, hv⟩ := h'
  exact ⟨T + S, by rw [map_add, map_add]; exact ⟨add_mono ht hs, add_mono hu hv⟩⟩

theorem mul (h : Lift A B) (h' : Lift A' B') : Lift (A * A') (B * B') := by
  obtain ⟨T, ht, hu⟩ := h
  obtain ⟨S, hs, hv⟩ := h'
  exact ⟨T * S, by rw [map_mul, map_mul]; exact ⟨mul_mono ht hs, mul_mono hu hv⟩⟩

theorem pow (h : Lift A B) (n : ℕ) : Lift (A ^ n) (B ^ n) := by
  induction n with
  | zero => simpa using (one (I := I))
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem nsmul (h : Lift A B) (n : ℕ) : Lift (n • A) (n • B) := by
  induction n with
  | zero => simpa using (zero (I := I))
  | succ n ih => simpa only [succ_nsmul] using ih.add h

variable {J : Type*} {f : J → TensorClass.{0} I (ZMod 2)} {g : J → TensorClass.{0} I ℝ}

theorem sum (s : Finset J) (h : ∀ j ∈ s, Lift (f j) (g j)) :
    Lift (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (I := I))
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem prod (s : Finset J) (h : ∀ j ∈ s, Lift (f j) (g j)) :
    Lift (∏ j ∈ s, f j) (∏ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (I := I))
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- Grouping may combine sites or insert scalar slots. -/
theorem group {V : Type} [Fintype V] [Nonempty V] (h : Lift A B) (p : I → V) :
    Lift (groupClass p A) (groupClass p B) := by
  obtain ⟨T, ht, hu⟩ := h
  induction T using Quotient.inductionOn with
  | h X => exact ⟨ofRaw (X.group p), groupClass_mono p ht, groupClass_mono p hu⟩

/-- Realize the lift in the given coordinates, by taking the representatives
0 and 1 of the binary local matrices. -/
theorem in_format (h : Lift A B) (X : Raw.{0} I (ZMod 2)) (hx : ofRaw X = A) :
    ∃ T : (∀ i, X.Leg i) → ℤ, (∀ x, (T x : ZMod 2) = X.coeff x) ∧
      ofRaw (⟨X.Leg, X.finiteLeg, fun x => (T x : ℝ)⟩ : Raw.{0} I ℝ) ≤ B := by
  obtain ⟨R, hr, hs⟩ := h
  obtain ⟨Y, rfl⟩ := Quotient.exists_rep R
  change A ≤ ofRaw (Y.mapScalars (Int.castRingHom (ZMod 2))) at hr
  obtain ⟨M, hm⟩ := ofRaw_le_iff.mp (hx.le.trans hr)
  let m (i : I) (a : X.Leg i) (b : Y.Leg i) : ℤ := (M i a b).val
  let T (x : ∀ i, X.Leg i) := ∑ y : ∀ i, Y.Leg i, Y.coeff y * ∏ i, m i (x i) (y i)
  refine ⟨T, fun x => ?_, le_trans ?_ hs⟩
  · simpa only [T, m, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_natCast,
      ZMod.natCast_zmod_val] using! (hm x).symm
  · refine ofRaw_le_iff.mpr ⟨fun i a b => (m i a b : ℝ), fun x => ?_⟩
    simp only [T, Int.cast_sum, Int.cast_mul, Int.cast_prod]
    rfl

theorem nonzero (h : Lift A B) (ha : A ≠ 0) : B ≠ 0 := by
  obtain ⟨X, hx⟩ := Quotient.exists_rep A
  obtain ⟨T, ht, he⟩ := h.in_format X hx
  intro hb
  have hz := (ofRaw_eq_zero_iff _).mp (le_antisymm (he.trans_eq hb) (zero_le_tensor _))
  apply ha
  exact hx.symm.trans ((ofRaw_eq_zero_iff X).mpr (by
    funext x
    have hx' : (T x : ℝ) = 0 := congrFun hz x
    have h0 : T x = 0 := by exact_mod_cast hx'
    simp only [Pi.zero_apply, ← ht, h0, Int.cast_zero]))

/-- A common format with an explicit integer witness gives a lift. -/
theorem of_coeff {L : I → Type} [∀ i, Fintype (L i)] {X : (∀ i, L i) → ZMod 2}
    {Y : (∀ i, L i) → ℝ} (T : (∀ i, L i) → ℤ)
    (hx : ∀ x, (T x : ZMod 2) = X x) (hy : ∀ x, (T x : ℝ) = Y x) :
    Lift (ofRaw (⟨L, inferInstance, X⟩ : Raw.{0} I (ZMod 2)))
      (ofRaw (⟨L, inferInstance, Y⟩ : Raw.{0} I ℝ)) := by
  rw [← funext hx, ← funext hy]
  exact ⟨ofRaw (⟨L, inferInstance, T⟩ : Raw.{0} I ℤ), le_rfl, le_rfl⟩

theorem maskDiagonal (S : Finset I) (d : ℕ) :
    Lift (ofRaw (Raw.maskDiagonal (ZMod 2) S (Fin d)))
      (ofRaw (Raw.maskDiagonal ℝ S (Fin d))) := by
  let t (a : Fin d) (i : I) (_ : i ∈ S) := a
  let _ : ∀ i, Fintype (MaskLeg S (Fin d) i) := (Raw.maskDiagonal ℝ S (Fin d)).finiteLeg
  refine of_coeff (L := MaskLeg S (Fin d)) (X := Crossing.basisTensor t)
    (Y := Crossing.basisTensor t) (Crossing.basisTensor t) ?_ ?_
  all_goals
    intro x
    simp only [Crossing.basisTensor, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hx : x = t a <;> simp [hx]

end Lift

/-- The congruence constrains the output in the target coordinates.
The local matrices in the real restriction are unrestricted. -/
theorem SharedFamily.lift_of_divisible {J : Type} [Fintype J] (F : SharedFamily I J)
    {Z A : F.ArrayAt} {X : Raw.{0} I ℝ} {q : ℕ}
    (hr : Restricts (F.arrayTensor Z) X) (hq : 1 ≤ q)
    (hs : (F.tensor ℝ).coeff = Z + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    Lift (ofRaw (F.tensor (ZMod 2))) (ofRaw X) := by
  choose a h using ha
  let T (x : ∀ i, F.Leg i) : ℤ := (if ∃ u, x = F.term u then 1 else 0) - 2 ^ q * a x
  refine Lift.mono_right ?_ (ofRaw_le_iff.mpr hr)
  refine Lift.of_coeff (L := F.Leg) (X := (F.tensor (ZMod 2)).coeff) (Y := Z) T ?_ ?_
  · intro x
    have h₂ : (2 : ZMod 2) = 0 := by decide
    rw [F.coeff_eq]
    simp only [T, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, h₂, zero_pow (show q ≠ 0 by omega), zero_mul, sub_zero]
  · intro x
    have he := congrFun hs x
    rw [F.coeff_eq, Pi.add_apply, h] at he
    simp only [T, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero, Int.cast_mul,
      Int.cast_pow, Int.cast_ofNat, he, add_sub_cancel_right]

/-- Scaling a real target by `1 - δ` (`0 < δ`) yields an approximation
`Y = Z + 0 + E` with strictly positive Frobenius error `‖E‖ = δ ‖Y‖ > 0`
whose output `Z` still restricts from any resource `X` realizing `Y`, while
`Lift` for `X` still holds. Thus `E ≠ 0` alone does not rule out a lift. -/
theorem SharedFamily.nonzero_error_with_lift {J : Type} [Fintype J] (F : SharedFamily I J)
    {X : Raw.{0} I ℝ} (hr : Restricts (F.tensor ℝ) X) {δ : ℝ} (hδ : 0 < δ) :
    let Z : F.ArrayAt := fun x => (1 - δ) * (F.tensor ℝ).coeff x
    let A : F.ArrayAt := 0
    let E : F.ArrayAt := fun x => δ * (F.tensor ℝ).coeff x
    (F.tensor ℝ).coeff = Z + A + E ∧
      F.frobenius E = δ * F.frobenius (F.tensor ℝ).coeff ∧
      0 < F.frobenius E ∧
      E ≠ 0 ∧
      Restricts (F.arrayTensor Z) X ∧
      Lift (ofRaw (F.tensor (ZMod 2))) (ofRaw X) := by
  intro Z A E
  have hdecomp : (F.tensor ℝ).coeff = Z + A + E := by
    funext (x : ∀ v, F.Leg v)
    change (F.tensor ℝ).coeff x = (1 - δ) * (F.tensor ℝ).coeff x + 0 + δ * (F.tensor ℝ).coeff x
    ring
  have hnorm : F.frobenius E = δ * F.frobenius (F.tensor ℝ).coeff := by
    have hsum : ∑ x : ∀ v, F.Leg v, E x ^ 2 =
        δ ^ 2 * ∑ x : ∀ v, F.Leg v, (F.tensor ℝ).coeff x ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [E]
      ring
    change Real.sqrt (∑ x : ∀ v, F.Leg v, E x ^ 2) =
      δ * Real.sqrt (∑ x : ∀ v, F.Leg v, (F.tensor ℝ).coeff x ^ 2)
    rw [hsum, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le]
  have hpos_Y : 0 < F.frobenius (F.tensor ℝ).coeff := by
    rw [F.target_norm]
    have : Nonempty F.Assignment := ⟨F.defaultAssignment⟩
    exact Real.sqrt_pos.mpr (by positivity)
  have hpos_E : 0 < F.frobenius E := by
    rw [hnorm]
    exact mul_pos hδ hpos_Y
  have hE_ne : E ≠ 0 := by
    intro h0
    have hz : F.frobenius E = 0 := by simp [SharedFamily.frobenius, h0]
    linarith only [hpos_E, hz]
  have hresZ : Restricts (F.arrayTensor Z) X := by
    obtain ⟨M, hm⟩ := hr
    let i₀ : I := Classical.arbitrary I
    let M' (i : I) (a : F.Leg i) (b : X.Leg i) : ℝ :=
      if i = i₀ then (1 - δ) * M i a b else M i a b
    have hprod (x : ∀ i, F.Leg i) (y : ∀ i, X.Leg i) :
        ∏ i, M' i (x i) (y i) = (1 - δ) * ∏ i, M i (x i) (y i) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => M' i (x i) (y i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => M i (x i) (y i)) (Finset.mem_univ i₀)]
      have heq : ∏ i ∈ Finset.univ.erase i₀, M' i (x i) (y i) =
          ∏ i ∈ Finset.univ.erase i₀, M i (x i) (y i) :=
        Finset.prod_congr rfl fun i hi => by simp [M', (Finset.mem_erase.mp hi).1]
      simp only [M', ↓reduceIte, heq, mul_assoc]
    refine ⟨M', fun x => ?_⟩
    change (1 - δ) * (F.tensor ℝ).coeff x = ∑ y, X.coeff y * ∏ i, M' i (x i) (y i)
    rw [hm x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hprod x y]
    ring
  have hlift : Lift (ofRaw (F.tensor (ZMod 2))) (ofRaw X) :=
    F.lift_of_divisible (Z := ((F.tensor ℝ).coeff : F.ArrayAt)) (A := 0) (q := 1) hr le_rfl
      (by funext x; change (F.tensor ℝ).coeff x = (F.tensor ℝ).coeff x + 0; ring)
      (fun _ => ⟨0, by simp⟩)
  exact ⟨hdecomp, hnorm, hpos_E, hE_ne, hresZ, hlift⟩

end NATG

#print axioms NATG.Lift.mono
#print axioms NATG.Lift.add
#print axioms NATG.Lift.mul
#print axioms NATG.Lift.pow
#print axioms NATG.Lift.nsmul
#print axioms NATG.Lift.sum
#print axioms NATG.Lift.prod
#print axioms NATG.Lift.group
#print axioms NATG.Lift.in_format
#print axioms NATG.Lift.nonzero
#print axioms NATG.Lift.maskDiagonal
#print axioms NATG.SharedFamily.lift_of_divisible
#print axioms NATG.SharedFamily.nonzero_error_with_lift
