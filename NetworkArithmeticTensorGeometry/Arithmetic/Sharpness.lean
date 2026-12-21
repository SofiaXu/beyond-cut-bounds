import NetworkArithmeticTensorGeometry.Arithmetic.Counterexample
import OAI.LinearAlgebra.SpectralBooks.KroneckerRank

/-!
# How the denominator budget can reduce rank

Take `m` identical diagonal blocks of order `t`. Each has entries `(2^q)^(i-j)`
and rank one. Its lower triangle is divisible by `2^q`, and the upper triangle
has small norm uniformly in the order. The order-two case is equivalent up to
signs and transpose to P. Feng, *Arithmetic Tensor Geometry and the Cost of
Sharing Information*, §4.2 (arXiv:2612.21913).
-/

noncomputable section
open Matrix Filter OAI.LinearAlgebra.SpectralBooks
open scoped Matrix.Norms.Frobenius Kronecker Topology

namespace NATG.DyadicBlocks

abbrev Index (m t : ℕ) := Fin m × Fin t

def bits (q t : ℕ) : ℕ := q * (t - 1)

variable (m : ℕ) {t q : ℕ} (h : t ≤ 2 ^ q)

def Z : Matrix (Index m t) (Index m t) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ
    (DyadicCollapse.Z q).submatrix (Fin.castLEEmb h) (Fin.castLEEmb h)

def A : Matrix (Index m t) (Index m t) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ
    (DyadicCollapse.A q).submatrix (Fin.castLEEmb h) (Fin.castLEEmb h)

def E : Matrix (Index m t) (Index m t) ℝ :=
  (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ
    (DyadicCollapse.E q).submatrix (Fin.castLEEmb h) (Fin.castLEEmb h)

theorem decomposition : (1 : Matrix (Index m t) (Index m t) ℝ) = Z m h + A m h + E m h := by
  unfold Z A E
  rw [← kronecker_add, ← kronecker_add]
  change _ = (1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ
    (DyadicCollapse.Z q + DyadicCollapse.A q + DyadicCollapse.E q).submatrix
      (Fin.castLEEmb h) (Fin.castLEEmb h)
  rw [← DyadicCollapse.decomposition, submatrix_one_embedding, one_kronecker_one]

theorem dyadic (i j : Index m t) :
    ∃ z : ℤ, Z m h i j = z / (2 : ℝ) ^ bits q t := by
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  by_cases hab : a = b
  · refine ⟨((2 : ℤ) ^ q) ^ (i.val + (t - 1) - j.val), ?_⟩
    simp only [Z, kronecker_apply, hab, one_apply_eq, one_mul, submatrix_apply,
      DyadicCollapse.Z, Matrix.of_apply, Fin.coe_castLEEmb, Fin.val_castLE, bits,
      Int.cast_pow, Int.cast_ofNat, pow_mul]
    have hj : j.val ≤ i.val + (t - 1) := by omega
    rw [div_eq_div_iff (by positivity) (by positivity), ← pow_add, ← pow_add,
      Nat.sub_add_cancel hj]
  · exact ⟨0, by simp [Z, one_apply, hab]⟩

theorem divisible (i j : Index m t) :
    ∃ z : ℤ, A m h i j = (2 : ℝ) ^ q * z := by
  obtain ⟨a, i⟩ := i
  obtain ⟨b, j⟩ := j
  by_cases hab : a = b
  · rw [A, kronecker_apply, hab, one_apply_eq, one_mul, submatrix_apply]
    exact DyadicCollapse.divisible _ _ _
  · exact ⟨0, by simp [A, one_apply, hab]⟩

theorem rank_eq (ht : 0 < t) : (Z m h).rank = m := by
  let B := (DyadicCollapse.Z q).submatrix (Fin.castLEEmb h) (Fin.castLEEmb h)
  have hr : B.rank = 1 := by
    apply le_antisymm
    · exact ((DyadicCollapse.Z q).rank_submatrix_le _ _).trans (DyadicCollapse.rank_one q).le
    · let f : Unit → Fin t := fun _ => ⟨0, ht⟩
      have hh : B.submatrix f f = 1 := by
        ext i j
        simp [B, f, DyadicCollapse.Z]
      simpa [hh] using B.rank_submatrix_le f f
  rw [Z, rank_kronecker, hr, rank_one, Fintype.card_fin, mul_one]

private theorem error_energy (hq : 1 ≤ q) :
    ‖E m h‖ ^ 2 ≤ (m : ℝ) * (t * (1 / ((4 : ℝ) ^ q - 1))) := by
  let f := Fin.castLEEmb h
  let B := (DyadicCollapse.E q).submatrix f f
  have hc (j : Fin t) : ∑ i, B i j ^ 2 ≤ 1 / ((4 : ℝ) ^ q - 1) := by
    refine le_trans ?_ (DyadicCollapse.column_sq q hq (f j))
    change (∑ i, DyadicCollapse.E q (f i) (f j) ^ 2) ≤ _
    rw [← Finset.sum_map Finset.univ f (fun i => DyadicCollapse.E q i (f j) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  change ‖(1 : Matrix (Fin m) (Fin m) ℝ) ⊗ₖ B‖ ^ 2 ≤ _
  rw [frobenius_sq_trace, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one,
    one_mul, trace_kronecker, trace_one, Fintype.card_fin, ← frobenius_sq_trace,
    frobenius_sq_entries, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hc j)

def error : ℝ := ‖E m h‖ / ‖(1 : Matrix (Index m t) (Index m t) ℝ)‖

theorem relative_error_sq_le (hm : 0 < m) (ht : 0 < t) (hq : 1 ≤ q) :
    error m h ^ 2 ≤ 1 / ((4 : ℝ) ^ q - 1) := by
  have hi : ‖(1 : Matrix (Index m t) (Index m t) ℝ)‖ ^ 2 = (m : ℝ) * t := by
    simp [frobenius_sq_trace, Index]
  rw [error, div_pow, hi, div_le_iff₀ (by positivity), mul_comm, mul_assoc]
  exact error_energy m h hq

theorem denominator_factor (ht : 0 < t) (hq : 0 < q) :
    1 + (bits q t : ℝ) / q = t := by
  rw [bits, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_one, mul_comm,
    mul_div_cancel_right₀ _ (by positivity), add_sub_cancel]

theorem relative_rank (hm : 0 < m) (ht : 0 < t) (hq : 0 < q) :
    ((Z m h).rank : ℝ) / Fintype.card (Index m t) = 1 / (1 + (bits q t : ℝ) / q) := by
  rw [denominator_factor ht hq, rank_eq m h ht, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_mul]
  field_simp

/-- Choosing a different block size at each stage preserves the norm estimate. -/
theorem error_tendsto {M T Q : ℕ → ℕ} (h : ∀ n, T n ≤ 2 ^ Q n)
    (hm : ∀ n, 0 < M n) (ht : ∀ n, 0 < T n) (hq : Tendsto Q atTop atTop) :
    Tendsto (fun n => error (M n) (h n)) atTop (𝓝 0) := by
  have hd : Tendsto (fun n => (4 : ℝ) ^ Q n - 1) atTop atTop := by
    simpa only [sub_eq_add_neg, Function.comp_apply] using tendsto_atTop_add_const_right atTop (-1 : ℝ)
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 4 by norm_num)).comp hq)
  have hs : Tendsto (fun n => error (M n) (h n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd)
    filter_upwards [hq.eventually (eventually_ge_atTop 1)] with n hn
    exact relative_error_sq_le _ (h n) (hm n) (ht n) hn
  have hpos (n : ℕ) : 0 ≤ error (M n) (h n) := by unfold error; positivity
  simpa [Real.sqrt_sq (hpos _)] using hs.sqrt

theorem fixed_size_le (t n : ℕ) : t ≤ 2 ^ (t + n) :=
  (Nat.le_add_right t n).trans (Nat.lt_two_pow_self).le

/-- For a shared label with `t` values take `n+1` copies and `q=t+n`.
The ratio `b/q` equals `t−1` and the relative rank stays exactly `1/t`. -/
theorem fixed_size (ht : 0 < t) :
    Tendsto (fun n => error (t ^ n) (fixed_size_le t n)) atTop (𝓝 0) ∧
    ∀ n : ℕ, Fintype.card (Index (t ^ n) t) = t ^ (n + 1) ∧
      1 + (bits (t + n) t : ℝ) / (t + n : ℕ) = t ∧
      ((Z (t ^ n) (fixed_size_le t n)).rank : ℝ) / (t : ℝ) ^ (n + 1) = 1 / t := by
  refine ⟨error_tendsto _ (fun n => pow_pos ht n) (fun _ => ht) ?_, ?_⟩
  · exact tendsto_atTop_mono (fun n => Nat.le_add_left n t) tendsto_id
  · intro n
    have hc : Fintype.card (Index (t ^ n) t) = t ^ (n + 1) := by simp [Index, pow_succ]
    have hd := denominator_factor ht (show 0 < t + n by omega)
    refine ⟨hc, hd, ?_⟩
    simpa only [hd, hc, Nat.cast_pow] using
      relative_rank (t ^ n) (fixed_size_le t n) (pow_pos ht _) ht (by omega)

theorem binary_size_le {k n : ℕ} (hk : k ≤ n) : 2 ^ k ≤ (2 : ℕ) ^ n :=
  Nat.pow_le_pow_right (by decide) hk

theorem binary_card {k n : ℕ} (hk : k ≤ n) :
    Fintype.card (Index (2 ^ (n - k)) (2 ^ k)) = 2 ^ n := by
  simp only [Index, Fintype.card_prod, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel hk]

/-- Order `2^n`, with exactly `k` of the `n` rank bits lost. -/
theorem binary_loss {k n : ℕ} (hk : k ≤ n) (hn : 0 < n) :
    Real.logb 2 (1 + (bits n (2 ^ k) : ℝ) / n) = k ∧
    Real.logb 2 (Z (2 ^ (n - k)) (binary_size_le hk)).rank = (n : ℝ) - k := by
  rw [denominator_factor (by positivity) hn, rank_eq _ _ (by positivity)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Nat.cast_sub hk,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one, and_self]

def lostBits (α : ℝ) (n : ℕ) := ⌊α * n⌋₊

theorem lostBits_le {α : ℝ} (hα : α ≤ 1) (n : ℕ) : lostBits α n ≤ n := by
  have hl : α * n ≤ (n : ℝ) := mul_le_of_le_one_left (by positivity) hα
  simpa [lostBits] using Nat.floor_mono hl

/-- Every loss rate between 0 and 1 is attained for `n` shared binary labels.
The normalized log denominator factor and normalized log rank sum to one
for each positive `n` by `binary_loss`. -/
theorem binary_tradeoff {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1) :
    Tendsto (fun n => error (2 ^ (n - lostBits α n)) (binary_size_le (lostBits_le hb n)))
      atTop (𝓝 0) ∧
    Tendsto (fun n => Real.logb 2 (1 + (bits n (2 ^ lostBits α n) : ℝ) / n) / n)
      atTop (𝓝 α) ∧
    Tendsto (fun n => Real.logb 2
      (Z (2 ^ (n - lostBits α n)) (binary_size_le (lostBits_le hb n))).rank / n)
      atTop (𝓝 (1 - α)) := by
  have hk : Tendsto (fun n => (lostBits α n : ℝ) / n) atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop ha).comp tendsto_natCast_atTop_atTop
  refine ⟨error_tendsto _ (fun _ => by positivity) (fun _ => by positivity) tendsto_id,
    hk.congr' ?_, ((tendsto_const_nhds (x := (1 : ℝ))).sub hk).congr' ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(binary_loss (lostBits_le hb n) hn).1]
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [(binary_loss (lostBits_le hb n) hn).2, sub_div, div_self (by positivity)]

#print axioms decomposition
#print axioms dyadic
#print axioms divisible
#print axioms rank_eq
#print axioms relative_error_sq_le
#print axioms relative_rank
#print axioms fixed_size
#print axioms binary_card
#print axioms binary_loss
#print axioms binary_tradeoff

end NATG.DyadicBlocks
