import NetworkArithmeticTensorGeometry.Arithmetic.Blocks
import Mathlib.Analysis.Complex.Norm

/-!
# Complex cut matrices

A dyadic number is a real rational embedded in the complex numbers. The
two-error decomposition then forces the norm error to be real as well.
For the bound with only a norm error we allow arbitrary complex entries.
-/

noncomputable section
open scoped Matrix.Norms.Frobenius Classical
open OAI.LinearAlgebra.SpectralBooks

namespace NATG.SharedFamily

variable {V J : Type} [Fintype V] [Fintype J] (F : SharedFamily V J) (S : Finset V)

abbrev ComplexCutMatrix := Matrix (F.Row S) (F.Col S) ℂ
abbrev complexTarget : F.ComplexCutMatrix S := flatten S (F.tensor ℂ)

theorem complexTarget_ofReal :
    (F.target S).map Complex.ofRealHom = F.complexTarget S := by
  ext i j : 1
  let x := (Crossing.cutEquiv (· ∈ S) F.Leg).symm (i, j)
  change Complex.ofRealHom ((F.tensor ℝ).coeff x) = (F.tensor ℂ).coeff x
  rw [F.coeff_eq, F.coeff_eq]
  split <;> simp

private theorem norm_ofReal_map {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ) :
    ‖M.map Complex.ofRealHom‖ = ‖M‖ :=
  Matrix.frobenius_norm_map_eq M _ Complex.norm_real

omit [Fintype V] [Fintype J] in
private theorem divisible_lift (A : F.ComplexCutMatrix S) {q : ℕ}
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℂ) ^ q * z) :
    ∃ B : F.CutMatrix S, B.map Complex.ofRealHom = A ∧
      ∀ i j, ∃ z : ℤ, B i j = (2 : ℝ) ^ q * z := by
  choose a ha' using ha
  refine ⟨Matrix.of fun i j => (2 : ℝ) ^ q * a i j, ?_, fun i j => ⟨a i j, rfl⟩⟩
  ext i j : 1
  simp [ha']

/-- ATG, Theorem 2.1, with real dyadics and ordinary integers in ℂ. -/
theorem rank_two_errors_complex (Z A E : F.ComplexCutMatrix S) {b q : ℕ} {ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hsum : F.complexTarget S = Z + A + E)
    (hz : ∀ i j, ∃ z : ℤ, Z i j = z / (2 : ℂ) ^ b)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℂ) ^ q * z)
    (herr : ‖E‖ ≤ ε * ‖F.complexTarget S‖) :
    (1 - ε ^ 2) * (F.capacity S : ℝ) *
      (q - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / (q + (b : ℝ)) ≤ Z.rank := by
  obtain ⟨ar, ha', haa⟩ := F.divisible_lift S A ha
  choose z hz' using hz
  let zr : F.CutMatrix S := Matrix.of fun i j => (z i j : ℝ) / (2 : ℝ) ^ b
  have hzmap : zr.map Complex.ofRealHom = Z := by
    ext i j : 1
    simp [zr, hz']
  let er := F.target S - (zr + ar)
  have hsumr : F.target S = zr + ar + er := by simp [er]
  have he : er.map Complex.ofRealHom = E := by
    rw [show E = F.complexTarget S - (Z + A) from by rw [hsum, add_sub_cancel_left],
      ← F.complexTarget_ofReal S, ← hzmap, ← ha']
    ext i j : 1
    simp [er]
  rw [← he, ← F.complexTarget_ofReal S, norm_ofReal_map, norm_ofReal_map] at herr
  rw [← hzmap, Matrix.rank_map]
  exact F.rank_two_errors S zr ar er hq hε hε' hsumr (fun i j => ⟨z i j, rfl⟩) haa herr

theorem rank_divisible_error_complex (Z A : F.ComplexCutMatrix S) {q : ℕ} (hq : 1 ≤ q)
    (hsum : F.complexTarget S = Z + A)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℂ) ^ q * z) :
    F.capacity S ≤ Z.rank := by
  obtain ⟨ar, ha', haa⟩ := F.divisible_lift S A ha
  let zr := F.target S - ar
  have hzmap : zr.map Complex.ofRealHom = Z := by
    rw [show Z = F.complexTarget S - A from by rw [hsum, add_sub_cancel_right],
      ← F.complexTarget_ofReal S, ← ha']
    ext i j : 1
    simp [zr]
  rw [← hzmap, Matrix.rank_map]
  exact F.rank_divisible_error S zr ar hq (by simp [zr]) haa

private theorem frobenius_map_norm {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) :
    ‖M.map (fun x => ‖x‖)‖ = ‖M‖ :=
  Matrix.frobenius_norm_map_eq M _ norm_norm

/-- The norm-only bound allows arbitrary complex entries in both matrices. -/
theorem rank_norm_error_complex (Z E : F.ComplexCutMatrix S) {ε : ℝ} (hε : 0 ≤ ε)
    (hsum : F.complexTarget S = Z + E) (herr : ‖E‖ ≤ ε * ‖F.complexTarget S‖) :
    (1 - ε ^ 2) * (F.capacity S : ℝ) ≤ Z.rank := by
  rw [← F.complexTarget_ofReal S, norm_ofReal_map, ← frobenius_map_norm E] at herr
  obtain ⟨l, r, he⟩ := F.good_block S _ hε herr
  have hi := F.identity_block S ℂ l r
  change (F.complexTarget S).submatrix (F.row S l) (F.col S r) = 1 at hi
  rw [hsum, Matrix.submatrix_add] at hi
  change ‖(E.submatrix (F.row S l) (F.col S r)).map (fun x => ‖x‖)‖ ≤ _ at he
  rw [frobenius_map_norm] at he
  rw [← F.card_across]
  exact (NATG.rank_norm_error _ _ hi.symm he).trans
    (Nat.cast_le.mpr (Z.rank_submatrix_le _ _))

end NATG.SharedFamily

#print axioms NATG.SharedFamily.rank_divisible_error_complex
#print axioms NATG.SharedFamily.rank_norm_error_complex
#print axioms NATG.SharedFamily.rank_two_errors_complex
