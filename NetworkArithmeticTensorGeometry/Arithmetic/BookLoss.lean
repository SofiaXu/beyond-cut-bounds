import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The scalar loss in a conditional entropy estimate for the three-page book

Amplify a block of size `n` with `n` copies, keeping the modulus fixed. The
denominator exponent then grows by a factor of `n`. Even when the denominator
ratio itself is unbounded, a sublinear log loss suffices for the entropy
overhead per copy to vanish. All logarithmic costs are in bits.

The finite tensor inequality in `K23_ARITHMETIC.md` is an open input. The final
theorem uses its scalar consequence after amplification. In applications
`q n ≥ 1` as required by the arithmetic model.
-/

noncomputable section

namespace NATG.BookLoss

open Filter
open scoped Topology

/-- The fraction left by the denominator loss after amplification. -/
def retained (b q : ℕ → ℕ) (n : ℕ) : ℝ :=
  (1 + (n : ℝ) * ((b n : ℝ) / q n))⁻¹

/-- The amplified Frobenius loss as a fraction of the retained mass. -/
def errorFraction (ε : ℕ → ℝ) (b q : ℕ → ℕ) (n : ℕ) : ℝ :=
  Real.logb 2 (1 + 3 * ε n ^ n) / retained b q n

/-- Entropy of the three masses `t*(1-u), t*u, 1-t` by the chain rule. -/
def entropyBits (t u : ℝ) : ℝ :=
  (Real.binEntropy t + t * Real.binEntropy u) / Real.log 2

/-- Logarithmic selector cost plus the entropy loss per unit of good mass. -/
def overhead (ε : ℕ → ℝ) (b q : ℕ → ℕ) (n : ℕ) : ℝ :=
  let t := retained b q n
  let u := errorFraction ε b q n
  Real.logb 2 n + entropyBits t u / (t * (1 - u))

variable {b q : ℕ → ℕ} {ε : ℕ → ℝ} {ρ : ℝ}

private theorem retained_pos (b q : ℕ → ℕ) (n : ℕ) : 0 < retained b q n := by
  unfold retained
  positivity

private theorem retained_le_one (b q : ℕ → ℕ) (n : ℕ) : retained b q n ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

private theorem errorFraction_nonneg (b q : ℕ → ℕ) {n : ℕ} (he : 0 ≤ ε n) :
    0 ≤ errorFraction ε b q n :=
  div_nonneg (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (by positivity)))
    (retained_pos b q n).le

private theorem log_rate :
    Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) :=
  (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

/-- Multiplication of the denominator exponent by `n` preserves zero log loss. -/
theorem log_retained_inv_tendsto
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0)) :
    Tendsto (fun n => Real.logb 2 (retained b q n)⁻¹ / n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (by simpa only [add_zero] using log_rate.add hb)
  · filter_upwards with n
    simp only [retained, inv_inv]
    exact div_nonneg (Real.logb_nonneg (by norm_num)
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn'
    have h : (retained b q n)⁻¹ ≤ (n : ℝ) * (1 + (b n : ℝ) / q n) := by
      simp only [retained, inv_inv, mul_add, mul_one]
      exact add_le_add hn' le_rfl
    have ht := retained_pos b q n
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h
    rw [Real.logb_mul (by positivity) (by positivity)] at hl
    rw [← add_div]
    exact div_le_div_of_nonneg_right hl hn₀.le

/-- An eventual error cap strictly below one suffices, even if the original
errors stay bounded away from zero. -/
theorem errorFraction_tendsto (hρ : ρ < 1)
    (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ ρ)
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0)) :
    Tendsto (errorFraction ε b q) atTop (𝓝 0) := by
  obtain ⟨r, hr, hr₁⟩ := exists_between hρ
  obtain ⟨s, hrs, hs⟩ := exists_between hr₁
  obtain ⟨_, he₀, he₁⟩ := hε.exists
  have hr₀ : 0 < r := (he₀.trans he₁).trans_lt hr
  have hs₀ : 0 < s := hr₀.trans hrs
  have hc : 0 < Real.logb 2 s - Real.logb 2 r :=
    sub_pos.mpr (Real.logb_lt_logb (by norm_num) hr₀ hrs)
  have hlim : Tendsto (fun n : ℕ => 3 / Real.log 2 * s ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hs₀.le hs).const_mul (3 / Real.log 2)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hε] with n he
    exact errorFraction_nonneg b q he.1
  filter_upwards [hε, (log_retained_inv_tendsto hb).eventually (gt_mem_nhds hc),
    eventually_gt_atTop 0] with n he hsmall hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := retained_pos b q n
  have hpow : r ^ n * (retained b q n)⁻¹ ≤ s ^ n := by
    by_contra! contra
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (pow_pos hs₀ n) contra
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow] at h
    linarith only [h, (div_lt_iff₀ hn').mp hsmall]
  have hep := he.1
  have hlog : Real.log (1 + 3 * ε n ^ n) ≤ 3 * ε n ^ n := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + 3 * ε n ^ n by positivity)]
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : ε n ^ n * (retained b q n)⁻¹ ≤ s ^ n :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hep (he.2.trans hr.le) n)
      (by positivity)) hpow
  rw [errorFraction, div_eq_mul_inv, Real.logb]
  calc
    _ ≤ (3 * ε n ^ n / Real.log 2) * (retained b q n)⁻¹ :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlog hlog₂.le) (by positivity)
    _ = 3 / Real.log 2 * (ε n ^ n * (retained b q n)⁻¹) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

/-- Retaining the factor `t` avoids an exponential loss when `t` is small. -/
theorem entropyBits_le {t u : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    entropyBits t u ≤ t * (Real.logb 2 t⁻¹ + 1 / Real.log 2 + 1) := by
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.binEntropy t ≤ -t * Real.log t + t := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have hm : Real.negMulLog (1 - t) ≤ t := by
      linarith only [Real.negMulLog_le_one_sub_self (sub_nonneg.mpr ht₁)]
    exact add_le_add (by simp [Real.negMulLog_def]) hm
  calc
    _ ≤ (-t * Real.log t + t + t * Real.log 2) / Real.log 2 :=
      div_le_div_of_nonneg_right
        (add_le_add h (mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two ht₀)) hlog₂.le
    _ = _ := by
      rw [Real.logb, Real.log_inv]
      field_simp

/-- The complete scalar overhead of the amplified entropy estimate is sublinear. -/
theorem overhead_tendsto (hρ : ρ < 1) (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ ρ)
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0)) :
    Tendsto (fun n => overhead ε b q n / n) atTop (𝓝 0) := by
  have hu := errorFraction_tendsto hρ hε hb
  have hc (c : ℝ) : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun n =>
      (Real.logb 2 (retained b q n)⁻¹ + 1 / Real.log 2 + 1) / n) atTop (𝓝 0) := by
    simpa only [add_div, add_zero] using
      ((log_retained_inv_tendsto hb).add (hc (1 / Real.log 2))).add (hc 1)
  have hden : Tendsto (fun n => 1 - errorFraction ε b q n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu
  have hlim := log_rate.add (hnum.div hden one_ne_zero)
  rw [zero_div, add_zero] at hlim
  have hu₁ := hu.eventually (gt_mem_nhds zero_lt_one)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hε, hu₁, eventually_ge_atTop 1] with n he hu' hn
    have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    have ht := retained_pos b q n
    have ht' := Real.binEntropy_nonneg ht.le (retained_le_one b q n)
    have he' := Real.binEntropy_nonneg (errorFraction_nonneg b q he.1) hu'.le
    have hd := sub_pos.mpr hu'
    have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold overhead entropyBits
    dsimp only
    positivity
  filter_upwards [hu₁] with n hu'
  have ht := retained_pos b q n
  have hd := sub_pos.mpr hu'
  unfold overhead
  dsimp only
  rw [add_div]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ (retained b q n * (Real.logb 2 (retained b q n)⁻¹ + 1 / Real.log 2 + 1) /
        (retained b q n * (1 - errorFraction ε b q n))) / n :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (entropyBits_le ht.le (retained_le_one b q n)) (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_div_mul_left _ _ ht.ne', div_right_comm, Pi.div_apply]

/-- Conditional passage to a per-copy price lower bound. The input is the
finite entropy estimate after amplification and the selector bound. -/
theorem rate_of_entropy_bound {w Δ : ℝ} {cost : ℕ → ℝ}
    (hρ : ρ < 1) (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ ρ)
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0))
    (hfinite : ∀ᶠ n in atTop,
      let t := retained b q n
      let u := errorFraction ε b q n
      u < 1 → t * (1 - u) * (n * w - cost n - Δ * Real.logb 2 n) ≤ Δ * entropyBits t u)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, w - δ ≤ cost n / n := by
  have hlim := (overhead_tendsto hρ hε hb).const_mul Δ
  rw [mul_zero] at hlim
  filter_upwards [hfinite, hlim.eventually (gt_mem_nhds hδ),
    (errorFraction_tendsto hρ hε hb).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with n hf hsmall hu hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos := mul_pos (retained_pos b q n) (sub_pos.mpr hu)
  have h := (le_div_iff₀ hpos).mpr ((mul_comm _ _).le.trans (hf hu))
  rw [mul_div_assoc] at h
  rw [← mul_div_assoc] at hsmall
  have hs := (div_lt_iff₀ hn').mp hsmall
  unfold overhead at hs
  dsimp only at hs
  exact (le_div_iff₀ hn').mpr (by linarith only [h, hs])

#print axioms log_retained_inv_tendsto
#print axioms errorFraction_tendsto
#print axioms entropyBits_le
#print axioms overhead_tendsto
#print axioms rate_of_entropy_bound

end NATG.BookLoss
