import NetworkArithmeticTensorGeometry.Arithmetic.Divisibility
import NetworkArithmeticTensorGeometry.Arithmetic.Norm
import OAI.NumberTheory.Transcendence.Shared.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Simultaneous norm and divisibility errors on an identity block

Matrix core of OpenAI, *Arithmetic tensor geometry* (11 December 2026),
Theorem 2.1.  The two errors are simultaneous. In particular the proof never
assumes a norm or rank bound on the divisible summand.
-/

namespace NATG

open Matrix
open scoped Matrix.Norms.Frobenius

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- Compare the two determinant estimates at a nonzero minor. -/
private theorem minor_rank_bound (Z A : Matrix ι ι ℝ) {b q : ℕ} {t : ℝ}
    (hz : ∀ i j, ∃ z : ℤ, Z i j = z / (2 : ℝ) ^ b)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℝ) ^ q * z)
    (hne : (Z + A).det ≠ 0) (ht : 0 < t)
    (hm : ‖Z + A‖ ≤ t * Real.sqrt (Fintype.card ι)) :
    (Fintype.card ι : ℝ) * (q - Real.logb 2 t) ≤ Z.rank * ((q : ℝ) + b) := by
  have hu := det_le_of_frobenius (Z + A) ht.le hm
  have h := (det_lower_of_two_errors Z A hz ha hne).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  have hh := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity)] at hh
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    Nat.cast_sub Z.rank_le_card_width, Nat.cast_add, mul_one] at hh
  linarith

omit [Nonempty ι] [Nonempty κ] in
private theorem minor_norm_bound (E : Matrix ι ι ℝ) (f g : κ ↪ ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hδ : 0 < 1 - ε ^ 2)
    (herr : ‖E‖ ≤ ε * Real.sqrt (Fintype.card ι))
    (hr : (1 - ε ^ 2) * (Fintype.card ι : ℝ) ≤ Fintype.card κ) :
    ‖((1 : Matrix ι ι ℝ) - E).submatrix f g‖ ≤
      (1 + ε / Real.sqrt (1 - ε ^ 2)) * Real.sqrt (Fintype.card κ) := by
  have hroot : Real.sqrt (Fintype.card ι) ≤
      Real.sqrt (Fintype.card κ) / Real.sqrt (1 - ε ^ 2) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hδ), mul_comm, ← Real.sqrt_mul hδ.le]
    exact Real.sqrt_le_sqrt hr
  rw [Matrix.submatrix_sub]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (frobenius_identity_minor_le f g)
    ((frobenius_submatrix_le E f g).trans (herr.trans
      (mul_le_mul_of_nonneg_left hroot hε)))).trans ?_
  exact le_of_eq (by ring)

/-- Full finite two-error rank estimate for a real identity block. -/
theorem rank_two_errors (Z A E : Matrix ι ι ℝ) {b q : ℕ} {ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hsum : (1 : Matrix ι ι ℝ) = Z + A + E)
    (hz : ∀ i j, ∃ z : ℤ, Z i j = z / (2 : ℝ) ^ b)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℝ) ^ q * z)
    (herr : ‖E‖ ≤ ε * Real.sqrt (Fintype.card ι)) :
    (1 - ε ^ 2) * (Fintype.card ι : ℝ) *
      (q - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / (q + (b : ℝ)) ≤ Z.rank := by
  have hδ : 0 < 1 - ε ^ 2 := by nlinarith
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) + b)]
  let t := 1 + ε / Real.sqrt (1 - ε ^ 2)
  by_cases ht : 0 ≤ (q : ℝ) - Real.logb 2 t
  · have hs := rank_norm_error (Z + A) E hsum herr
    have hpos : 0 < (Z + A).rank := by
      have hpos' : (0 : ℝ) < (Z + A).rank := lt_of_lt_of_le (by positivity) hs
      exact_mod_cast hpos'
    let κ := Fin (Z + A).rank
    have hc : Fintype.card κ = (Z + A).rank := Fintype.card_fin _
    have : Nonempty κ := Fintype.card_pos_iff.mp (by rwa [hc])
    obtain ⟨f, g, hn⟩ := (Z + A).exists_submatrix_det_ne_zero hc.le
    have hr : (1 - ε ^ 2) * (Fintype.card ι : ℝ) ≤ Fintype.card κ := by rwa [hc]
    have hm := minor_norm_bound E f g hε hδ herr hr
    rw [show (1 : Matrix ι ι ℝ) - E = Z + A from sub_eq_of_eq_add hsum,
      Matrix.submatrix_add] at hm
    rw [Matrix.submatrix_add] at hn
    have hi := minor_rank_bound (Z.submatrix f g) (A.submatrix f g)
      (b := b) (q := q) (t := t) (fun i j => hz (f i) (g j)) (fun i j => ha (f i) (g j))
      hn (by unfold t; positivity) hm
    exact (mul_le_mul_of_nonneg_right hr ht).trans (hi.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Z.rank_submatrix_le f g)) (by positivity)))
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp ht).le)
      (by positivity)

#print axioms rank_two_errors

end NATG
