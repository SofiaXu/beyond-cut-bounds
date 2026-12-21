import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# From the finite two-error estimate to asymptotic lower bounds

Keep the normalized denominator separate. Vanishing denominator loss gives
the full relative-rank bound. A denominator factor with exponential rate
`α` reduces the guaranteed log rank by at most `α` bits per copy.
-/

namespace NATG

open Filter
open scoped Topology

variable {r : ℕ} {R b q : ℕ → ℕ} {ε : ℕ → ℝ}

private noncomputable def numerator (ε : ℕ → ℝ) (q : ℕ → ℕ) (n : ℕ) : ℝ :=
  (1 - ε n ^ 2) * (1 - Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2)) / q n)

private theorem numerator_tendsto (hq : ∀ᶠ n in atTop, 1 ≤ q n) (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n < 1)
    (he : Tendsto ε atTop (𝓝 0)) :
    Tendsto (numerator ε q) atTop (𝓝 1) := by
  have hsq : Tendsto (fun n => 1 - ε n ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (he.pow 2)
  have hv : Tendsto (fun n => 1 + ε n / Real.sqrt (1 - ε n ^ 2)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (he.div hsq.sqrt (by simp))
  let L (n : ℕ) := Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))
  have hl : Tendsto L atTop (𝓝 0) := by simpa [L] using hv.logb (b := 2) one_ne_zero
  have hpos (n : ℕ) (hn : 0 ≤ ε n) : 0 ≤ L n := Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (div_nonneg hn (Real.sqrt_nonneg _)))
  have hdiv : Tendsto (fun n => L n / q n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hl
    · filter_upwards [hε] with n hn
      exact div_nonneg (hpos n hn.1) (by positivity)
    · filter_upwards [hε, hq] with n he' hq'
      exact div_le_self (hpos n he'.1) (by exact_mod_cast hq')
  unfold numerator
  simpa [L] using hsq.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)

private theorem normalize_finite (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (hfin : ∀ᶠ n in atTop, (1 - ε n ^ 2) * (r : ℝ) ^ n *
      (q n - Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))) /
        (q n + (b n : ℝ)) ≤ R n) :
    ∀ᶠ n in atTop, numerator ε q n / (1 + (b n : ℝ) / q n) * (r : ℝ) ^ n ≤ R n := by
  filter_upwards [hfin, hq] with n hn hqn
  have hq' : 0 < (q n : ℝ) := by exact_mod_cast hqn
  refine le_trans (le_of_eq ?_) hn
  unfold numerator
  field_simp

/-- The relative-rank guarantee for a finite asymptotic bit ratio. -/
theorem relative_rank_eventually_of_ratio {β : ℝ} (hr : 0 < r) (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n < 1) (he : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 β))
    (hfin : ∀ᶠ n in atTop, (1 - ε n ^ 2) * (r : ℝ) ^ n *
      (q n - Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))) /
        (q n + (b n : ℝ)) ≤ R n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 / (1 + β) - δ ≤ (R n : ℝ) / (r : ℝ) ^ n := by
  have hβ : 0 ≤ β := ge_of_tendsto' hb (fun _ => by positivity)
  have hratio : Tendsto (fun n => numerator ε q n / (1 + (b n : ℝ) / q n)) atTop
      (𝓝 (1 / (1 + β))) :=
    (numerator_tendsto hq hε he).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hb) (by positivity)
  filter_upwards [hratio.eventually (lt_mem_nhds (sub_lt_self _ hδ)), normalize_finite hq hfin]
    with n hn hbnd
  exact le_trans (le_of_lt hn) ((le_div_iff₀ (by positivity)).mpr hbnd)

/-- Relative rank has lower limit at least one. It need not converge to one. -/
theorem relative_rank_eventually (hr : 0 < r) (hq : ∀ n, 1 ≤ q n)
    (hε : ∀ n, 0 ≤ ε n ∧ ε n < 1) (he : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (hfin : ∀ᶠ n in atTop, (1 - ε n ^ 2) * (r : ℝ) ^ n *
      (q n - Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))) /
        (q n + (b n : ℝ)) ≤ R n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 - δ ≤ (R n : ℝ) / (r : ℝ) ^ n := by
  simpa only [add_zero, div_one] using relative_rank_eventually_of_ratio hr
    (Eventually.of_forall hq) (Eventually.of_forall hε) he hb hfin δ hδ

/-- The guaranteed logarithmic rank rate loses at most the normalized log
of the denominator factor. -/
theorem log_rank_eventually_of_loss_rate {α : ℝ} (hr : 0 < r) (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n < 1) (he : Tendsto ε atTop (𝓝 0))
    (hlog : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 α))
    (hfin : ∀ᶠ n in atTop, (1 - ε n ^ 2) * (r : ℝ) ^ n *
      (q n - Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))) /
        (q n + (b n : ℝ)) ≤ R n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Real.logb 2 r - α - δ ≤ Real.logb 2 (R n) / n := by
  have hloss : Tendsto (fun n => (1 + Real.logb 2 (1 + (b n : ℝ) / q n)) / n)
      atTop (𝓝 α) := by
    simpa only [add_div, zero_add] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add hlog
  have hhalf : ∀ᶠ n in atTop, (1 : ℝ) / 2 < numerator ε q n :=
    (numerator_tendsto hq hε he).eventually (lt_mem_nhds (by norm_num))
  filter_upwards [normalize_finite hq hfin, hhalf, hloss.eventually (gt_mem_nhds (lt_add_of_pos_right α hδ)),
    eventually_gt_atTop 0] with n hbnd hh hsmall hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let d := 1 + (b n : ℝ) / q n
  have hd : 0 < d := by unfold d; positivity
  have hlow : (r : ℝ) ^ n / (2 * d) ≤ R n := by
    refine le_trans ?_ hbnd
    rw [show (r : ℝ) ^ n / (2 * d) = (1 / 2) / d * (r : ℝ) ^ n by field_simp]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hh.le hd.le) (by positivity)
  have hbits := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) hlow
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by norm_num) hd.ne',
    Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hbits
  change (1 + Real.logb 2 d) / n < α + δ at hsmall
  rw [le_div_iff₀ hn']
  linarith only [hbits, (div_lt_iff₀ hn').mp hsmall]

/-- The per-copy binary logarithm retains its lower bound even when the loss
factor `1 + b/q` is only known to grow subexponentially. -/
theorem log_rank_eventually_of_subexponential (hr : 0 < r) (hq : ∀ n, 1 ≤ q n)
    (hε : ∀ n, 0 ≤ ε n ∧ ε n < 1) (he : Tendsto ε atTop (𝓝 0))
    (hlog : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0))
    (hfin : ∀ᶠ n in atTop, (1 - ε n ^ 2) * (r : ℝ) ^ n *
      (q n - Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))) /
        (q n + (b n : ℝ)) ≤ R n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Real.logb 2 r - δ ≤ Real.logb 2 (R n) / n := by
  simpa only [sub_zero] using log_rank_eventually_of_loss_rate hr
    (Eventually.of_forall hq) (Eventually.of_forall hε) he hlog hfin δ hδ

/-- In particular the original `b/q → 0` regime preserves log rank per copy. -/
theorem log_rank_eventually (hr : 0 < r) (hq : ∀ n, 1 ≤ q n)
    (hε : ∀ n, 0 ≤ ε n ∧ ε n < 1) (he : Tendsto ε atTop (𝓝 0))
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (hfin : ∀ᶠ n in atTop, (1 - ε n ^ 2) * (r : ℝ) ^ n *
      (q n - Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))) /
        (q n + (b n : ℝ)) ≤ R n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Real.logb 2 r - δ ≤ Real.logb 2 (R n) / n := by
  refine log_rank_eventually_of_subexponential hr hq hε he ?_ hfin δ hδ
  have hd : Tendsto (fun n => 1 + (b n : ℝ) / q n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hb
  simpa only [div_eq_mul_inv, mul_zero] using
    (hd.logb (b := 2) one_ne_zero).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))

#print axioms relative_rank_eventually_of_ratio
#print axioms log_rank_eventually_of_loss_rate
#print axioms relative_rank_eventually
#print axioms log_rank_eventually_of_subexponential
#print axioms log_rank_eventually

end NATG
