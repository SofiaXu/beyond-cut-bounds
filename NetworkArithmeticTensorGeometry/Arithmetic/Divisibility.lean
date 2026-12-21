import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Determinants under unrestricted divisible errors

This is the arithmetic part of *Arithmetic tensor geometry*, §2.  After clearing
denominators, expand by rows. If a mixed determinant is nonzero, all the rows
taken from the low rank matrix must be independent. All other rows bring a
factor of the modulus, with no hypothesis on the size or rank of the error.

Related work: W. Nilsson, *Rank with unrestricted divisible errors*, § on
minor divisibility (certXiv 2612.00081).
-/

namespace NATG

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private lemma rank_ge_of_matching_rows {Z M : Matrix ι ι ℝ} (S : Finset ι)
    (hagrees : ∀ i ∈ S, M i = Z i) (hne : M.det ≠ 0) : S.card ≤ Z.rank := by
  have hrow : (Z.submatrix (Subtype.val : ↥S → ι) id).row =
      (fun i => M i) ∘ (Subtype.val : ↥S → ι) := by
    funext i
    exact (hagrees i i.property).symm
  have hi := (Matrix.linearIndependent_rows_of_det_ne_zero hne).comp
    (Subtype.val : ↥S → ι) Subtype.val_injective
  rw [← hrow] at hi
  have hl := Z.rank_submatrix_le (Subtype.val : ↥S → ι) id
  rwa [hi.rank_matrix, Fintype.card_coe] at hl

/-- Divisibility of the determinant when `G` may be arbitrarily large.
The loss in the exponent is controlled by the real rank of `Z`. -/
theorem det_dvd_of_rank (Z G : Matrix ι ι ℤ) (N : ℤ) :
    N ^ (Fintype.card ι - (Z.map ((↑) : ℤ → ℝ)).rank) ∣ (Z + N • G).det := by
  let D := (detRowAlternating : (ι → ℤ) [⋀^ι]→ₗ[ℤ] ℤ)
  rw [add_comm]
  change _ ∣ D ((fun i => (N • G) i) + (fun i => Z i))
  rw [D.map_add_univ]
  apply Finset.dvd_sum
  intro S _
  let M := Matrix.of (S.piecewise G Z)
  have term : D (S.piecewise (fun i => (N • G) i) (fun i => Z i)) =
      N ^ S.card * M.det := by
    change (Matrix.of (S.piecewise (fun i => (N • G) i) (fun i => Z i))).det = _
    have he : Matrix.of (S.piecewise (fun i => (N • G) i) (fun i => Z i)) =
        Matrix.of (fun i j => (if i ∈ S then N else 1) * M i j) := by
      ext i j
      by_cases h : i ∈ S <;>
        simp only [M, Matrix.of_apply, Finset.piecewise, h, ↓reduceIte, Matrix.smul_apply,
          smul_eq_mul, one_mul]
    rw [he, Matrix.det_mul_column (fun i => if i ∈ S then N else 1) M,
      Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [term]
  by_cases hm : M.det = 0
  · simp [hm]
  have hmr : (M.map ((↑) : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hm
  have hr := rank_ge_of_matching_rows (Z := Z.map ((↑) : ℤ → ℝ)) Sᶜ (fun i hi => by
    have hi' : i ∉ S := Finset.mem_compl.mp hi
    funext j
    simp [M, Finset.piecewise, hi']) hmr
  rw [Finset.card_compl] at hr
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

/-- Clearing the denominator gives the absolute lower bound on a nonzero
determinant. This form only uses natural exponents, including when the
rank budget exceeds the order of the minor. -/
theorem det_lower_of_two_errors (Z A : Matrix ι ι ℝ) {b q : ℕ}
    (hz : ∀ i j, ∃ z : ℤ, Z i j = z / (2 : ℝ) ^ b)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℝ) ^ q * z)
    (hne : (Z + A).det ≠ 0) :
    ((2 : ℝ) ^ (q + b)) ^ (Fintype.card ι - Z.rank) ≤
      (2 ^ b : ℝ) ^ Fintype.card ι * |(Z + A).det| := by
  choose z hZ using hz
  choose a hA using ha
  let Z' : Matrix ι ι ℤ := Matrix.of z
  let A' : Matrix ι ι ℤ := Matrix.of a
  let M := Z' + (2 : ℤ) ^ (q + b) • A'
  have hs : Z'.map ((↑) : ℤ → ℝ) = (2 : ℝ) ^ b • Z := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hZ, Z', Matrix.of_apply]
    field_simp
  have hm : M.map ((↑) : ℤ → ℝ) = (2 : ℝ) ^ b • (Z + A) := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Z', A', Matrix.of_apply, hZ, hA]
    rw [pow_add]
    field_simp
  have hd : (M.det : ℝ) = (2 ^ b : ℝ) ^ Fintype.card ι * (Z + A).det := by
    rw [Int.cast_det, hm, Matrix.det_smul]
  have hn : M.det ≠ 0 := by
    intro h
    have hv := mul_ne_zero (show ((2 : ℝ) ^ b) ^ Fintype.card ι ≠ 0 by positivity) hne
    exact hv (hd.symm.trans (by simp [h]))
  have hdiv := det_dvd_of_rank Z' A' ((2 : ℤ) ^ (q + b))
  rw [hs, Matrix.rank_smul_of_mem_nonZeroDivisors Z
    (mem_nonZeroDivisors_of_ne_zero (by positivity))] at hdiv
  have hb := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hdiv)
  have hb' : ((2 : ℝ) ^ (q + b)) ^ (Fintype.card ι - Z.rank) ≤ |(M.det : ℝ)| := by
    exact_mod_cast hb
  rwa [hd, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ b) ^ Fintype.card ι)] at hb'

/-- With no norm error, an arbitrary real approximation congruent to the
identity modulo `2^q` is automatically integral and has full rank. -/
theorem rank_divisible_error (Z A : Matrix ι ι ℝ) {q : ℕ} (hq : 1 ≤ q)
    (hsum : (1 : Matrix ι ι ℝ) = Z + A)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℝ) ^ q * z) :
    Z.rank = Fintype.card ι := by
  have hz : ∀ i j, ∃ z : ℤ, Z i j = z / (2 : ℝ) ^ 0 := by
    intro i j
    obtain ⟨a, haij⟩ := ha i j
    refine ⟨(1 : Matrix ι ι ℤ) i j - (2 : ℤ) ^ q * a, ?_⟩
    have he : Z = 1 - A := (eq_sub_iff_add_eq).mpr hsum.symm
    simp [he, Matrix.one_apply, haij]
  have hd := det_lower_of_two_errors Z A hz ha (by rw [← hsum, Matrix.det_one]; norm_num)
  rw [← hsum, Matrix.det_one, pow_zero, one_pow, abs_one, mul_one, Nat.add_zero] at hd
  by_contra h
  have hlt := lt_of_le_of_ne Z.rank_le_card_width h
  exact (not_lt_of_ge hd) (one_lt_pow₀ (one_lt_pow₀ (by norm_num) (by omega)) (by omega))

#print axioms det_dvd_of_rank
#print axioms det_lower_of_two_errors
#print axioms rank_divisible_error

end NATG
