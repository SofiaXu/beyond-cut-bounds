import NetworkArithmeticTensorGeometry.Arithmetic.Norm
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uncontrolled dyadic denominators can destroy even the exponential rank rate

On two sites the `n`-fold shared binary label is the identity of order `2^n`,
after indexing the binary strings by `Fin (2^n)`. Take the outer product with
entries `(2^n)^i / (2^n)^j`, cancel the lower triangle by multiples of `2^n`
and the upper triangle by a small Frobenius perturbation.
-/

namespace NATG.DyadicCollapse

open Matrix Filter
open scoped Matrix.Norms.Frobenius Topology

noncomputable section

abbrev Index (n : ℕ) := Fin (2 ^ n)

def bits (n : ℕ) : ℕ := n * (2 ^ n - 1)

def Z (n : ℕ) : Matrix (Index n) (Index n) ℝ :=
  Matrix.of fun i j => ((2 : ℝ) ^ n) ^ i.val / ((2 : ℝ) ^ n) ^ j.val

def A (n : ℕ) : Matrix (Index n) (Index n) ℝ :=
  Matrix.of fun i j => if j.val < i.val then -Z n i j else 0

def E (n : ℕ) : Matrix (Index n) (Index n) ℝ :=
  Matrix.of fun i j => if i.val < j.val then -Z n i j else 0

theorem decomposition (n : ℕ) :
    (1 : Matrix (Index n) (Index n) ℝ) = Z n + A n + E n := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [E, A, h, h.not_gt, h.ne]
  · obtain rfl := h
    simp [Z, A, E]
  · simp [E, A, h, h.not_gt, h.ne']

theorem dyadic (n : ℕ) (i j : Index n) :
    ∃ z : ℤ, Z n i j = z / (2 : ℝ) ^ bits n := by
  refine ⟨((2 : ℤ) ^ n) ^ (i.val + (2 ^ n - 1) - j.val), ?_⟩
  simp only [Z, Matrix.of_apply, bits, Int.cast_pow, Int.cast_ofNat, pow_mul]
  have hj : j.val ≤ i.val + (2 ^ n - 1) := by have := j.isLt; omega
  rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add,
    Nat.sub_add_cancel hj]

theorem divisible (n : ℕ) (i j : Index n) :
    ∃ z : ℤ, A n i j = (2 : ℝ) ^ n * z := by
  by_cases h : j.val < i.val
  · refine ⟨-((2 : ℤ) ^ n) ^ (i.val - j.val - 1), ?_⟩
    simp only [A, Matrix.of_apply, h, ↓reduceIte, Z, Int.cast_neg, Int.cast_pow, Int.cast_ofNat,
      mul_neg, neg_inj]
    rw [div_eq_iff (by positivity), ← pow_succ', ← pow_add]
    congr 1
    omega
  · exact ⟨0, by simp only [A, Matrix.of_apply, h, ↓reduceIte, Int.cast_zero, mul_zero]⟩

theorem rank_one (n : ℕ) : (Z n).rank = 1 := by
  apply le_antisymm
  · have hh : Z n = Matrix.vecMulVec (fun i : Index n => ((2 : ℝ) ^ n) ^ i.val)
        (fun j : Index n => (((2 : ℝ) ^ n) ^ j.val)⁻¹) := by
      ext i j
      simp [Z, Matrix.vecMulVec, div_eq_mul_inv]
    rw [hh]
    exact Matrix.rank_vecMulVec_le _ _
  · let f : Unit → Index n := fun _ => ⟨0, by positivity⟩
    have hh : (Z n).submatrix f f = 1 := by
      ext i j
      simp [f, Z]
    simpa [hh] using (Z n).rank_submatrix_le f f

theorem column_sq (n : ℕ) (hn : 1 ≤ n) (j : Index n) :
    ∑ i, E n i j ^ 2 ≤ 1 / ((4 : ℝ) ^ n - 1) := by
  have hd : 1 < (4 : ℝ) ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have hentry (i : Index n) : E n i j ^ 2 =
      if i.val < j.val then ((4 : ℝ) ^ n) ^ i.val / ((4 : ℝ) ^ n) ^ j.val else 0 := by
    by_cases h : i.val < j.val
    · simp only [E, Z, Matrix.of_apply, h, ↓reduceIte, neg_sq, div_pow]
      rw [pow_right_comm _ i.val, pow_right_comm _ j.val, pow_right_comm (2 : ℝ) n 2]
      norm_num
    · simp only [E, Matrix.of_apply, h, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hfilter : (Finset.range (2 ^ n)).filter (fun i => i < j.val) = Finset.range j.val := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans j.isLt, h⟩⟩
  simp_rw [hentry]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if i < j.val then ((4 : ℝ) ^ n) ^ i / ((4 : ℝ) ^ n) ^ j.val else 0),
    ← Finset.sum_filter, hfilter, ← Finset.sum_div]
  rw [div_le_div_iff₀ (by positivity) (by linarith), geom_sum_mul, one_mul]
  exact sub_le_self _ zero_le_one

theorem identity_energy (n : ℕ) :
    ‖(1 : Matrix (Index n) (Index n) ℝ)‖ ^ 2 = (2 : ℝ) ^ n := by
  simp [frobenius_sq_trace, Index]

theorem relative_error_sq_le (n : ℕ) (hn : 1 ≤ n) :
    (‖E n‖ / ‖(1 : Matrix (Index n) (Index n) ℝ)‖) ^ 2 ≤ 1 / ((4 : ℝ) ^ n - 1) := by
  rw [div_pow, identity_energy, div_le_iff₀ (by positivity), frobenius_sq_entries, Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => column_sq n hn i).trans ?_
  simp [Index, mul_comm]

theorem relative_error_tendsto :
    Tendsto (fun n => ‖E n‖ / ‖(1 : Matrix (Index n) (Index n) ℝ)‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (4 : ℝ) ^ n - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 4 by norm_num))
  have hs : Tendsto (fun n => (‖E n‖ / ‖(1 : Matrix (Index n) (Index n) ℝ)‖) ^ 2)
      atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
        ((eventually_ge_atTop 1).mono fun n hn => relative_error_sq_le n hn)
        (tendsto_const_nhds.div_atTop ht)
  have hpos (n : ℕ) : 0 ≤ ‖E n‖ / ‖(1 : Matrix (Index n) (Index n) ℝ)‖ := by positivity
  simpa [Real.sqrt_sq (hpos _)] using hs.sqrt

theorem denominator_ratio_diverges :
    Tendsto (fun n => (bits n : ℝ) / n) atTop atTop := by
  have ht := tendsto_atTop_add_const_right atTop (-1 : ℝ)
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_pow n 2 (by decide)
  simp only [bits, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [mul_comm (n : ℝ), mul_div_cancel_right₀ _ (by positivity), sub_eq_add_neg]

theorem relative_rank_tendsto :
    Tendsto (fun n => ((Z n).rank : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  simp only [rank_one, Nat.cast_one]
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem log_rank_rate_zero (n : ℕ) : Real.logb 2 (Z n).rank / n = 0 := by
  simp [rank_one]

#print axioms decomposition
#print axioms dyadic
#print axioms divisible
#print axioms rank_one
#print axioms relative_error_sq_le
#print axioms relative_error_tendsto
#print axioms denominator_ratio_diverges
#print axioms relative_rank_tendsto
#print axioms log_rank_rate_zero

end

end NATG.DyadicCollapse
