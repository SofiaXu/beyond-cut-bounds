import NetworkArithmeticTensorGeometry.SpectralPacking

/-! # Exact asymptotic rate region for a single network resource

The operational side allows arbitrary positive block lengths and arbitrary
local linear restrictions. No bound on coefficient heights is imposed.
-/
noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped NNReal

namespace NATG.Network
variable {V E K : Type} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
  [Field K] (N : Network V E) (X : Raw.{0} V K)

def Realizes (m : ℕ) (D : E → ℕ) (hd : ∀ e, 0 < D e) :=
  ofRaw X ^ m ≤ ofRaw (N.resource K D hd)

/-- A single resource for each approximating block. The tolerance is per link. -/
def AchievableRate (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧
    ∃ (D : E → ℕ) (hd : ∀ e, 0 < D e), N.Realizes X m D hd ∧
      ∀ e, bits (D e) ≤ m * (x e + δ)

def wirePrice (φ : SpectralPoint V K) (e : E) : ℝ :=
  φ.diversity 1 {N.left e, N.right e}

/-- Simultaneous inequalities for all normalized monotone homomorphisms. -/
def SpectralFeasible (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ φ : SpectralPoint V K,
    rawLogPrice φ 1 X ≤ ∑ e, N.wirePrice φ e * x e

theorem wirePrice_nonneg (φ : SpectralPoint V K) (e : E) : 0 ≤ N.wirePrice φ e :=
  maskDiagonalPrice_nonneg φ zero_le_one _

theorem wirePrice_sum (φ : SpectralPoint V K) : 1 ≤ ∑ e, N.wirePrice φ e := by
  have h := φ.diversity_le_wires N zero_le_one (N.connects_univ Finset.univ)
  rw [φ.diversity_univ] at h
  exact h

theorem resource_price (φ : SpectralPoint V K) {D : E → ℕ} (hd : ∀ e, 0 < D e) :
    Real.logb 2 (φ.val (ofRaw (N.resource K D hd)) : ℝ) =
      ∑ e, N.wirePrice φ e * bits (D e) := by
  simpa only [rawLogPrice, one_mul] using! φ.price_shared 1 (N.wires D hd)

omit [Fintype E] [DecidableEq V] in
private theorem log_power (φ : SpectralPoint V K) (m : ℕ) :
    Real.logb 2 (φ.val (ofRaw X ^ m) : ℝ) = m * rawLogPrice φ 1 X := by
  have he : φ.val (ofRaw X ^ m) = φ.val (ofRaw X) ^ m :=
    map_pow (normalizedSpectrum.toRingHom φ) (ofRaw X) m
  rw [he, NNReal.coe_pow, Real.logb_pow, rawLogPrice, one_mul]

theorem power_price_le (hx : X.coeff ≠ 0) {D : E → ℕ} {hd : ∀ e, 0 < D e} {m : ℕ}
    (hr : N.Realizes X m D hd) (φ : SpectralPoint V K) :
    m * rawLogPrice φ 1 X ≤ ∑ e, N.wirePrice φ e * bits (D e) := by
  rw [← N.resource_price φ hd, ← log_power X]
  apply Real.logb_le_logb_of_le (by norm_num)
  · have h : 0 < φ.val (ofRaw X ^ m) := zero_lt_one.trans_le
      (one_le_spectral_value φ (one_le_of_ne_zero (pow_ne_zero _ ((ofRaw_eq_zero_iff X).not.mpr hx))))
    exact_mod_cast h
  · exact_mod_cast φ.property.2.2.2.2 _ _ hr

theorem spectral_of_realizes (hx : X.coeff ≠ 0) {D : E → ℕ} {hd : ∀ e, 0 < D e} {m : ℕ}
    (hm : 0 < m) (hr : N.Realizes X m D hd) :
    N.SpectralFeasible X (fun e => bits (D e) / m) := by
  refine ⟨fun e => div_nonneg (bits_nonneg (hd e)) (by positivity), fun φ => ?_⟩
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact N.power_price_le X hx hr φ

private theorem scaled_sum (φ : SpectralPoint V K) (x : E → ℝ) (m δ : ℝ) :
    (∑ e, N.wirePrice φ e * (m * (x e + δ))) =
      m * ((∑ e, N.wirePrice φ e * x e) + (∑ e, N.wirePrice φ e) * δ) := by
  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem spectral_of_achievable (hx : X.coeff ≠ 0) {x : E → ℝ} (h : N.AchievableRate X x) :
    N.SpectralFeasible X x := by
  refine ⟨h.1, fun φ => ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hw : 0 < ∑ e, N.wirePrice φ e := zero_lt_one.trans_le (N.wirePrice_sum φ)
  obtain ⟨m,hm,D,hd,hr,he⟩ := h.2 (ε / ∑ e, N.wirePrice φ e) (by positivity)
  have hu := (N.power_price_le X hx hr φ).trans (Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (he e) (N.wirePrice_nonneg φ e))
  rw [N.scaled_sum, mul_div_cancel₀ _ hw.ne'] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

private theorem strict_gap {x : E → ℝ} (h : N.SpectralFeasible X x) {m : ℕ} {D : E → ℕ}
    (hd : ∀ e, 0 < D e) (hup : ∀ e, m * x e < bits (D e)) (φ : SpectralPoint V K) :
    φ.val (ofRaw X ^ m) < φ.val (ofRaw (N.resource K D hd)) := by
  have hw : ∃ e, 0 < N.wirePrice φ e := by
    by_contra! hn
    have hl := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hn i)
    exact (not_lt_of_ge hl) (zero_lt_one.trans_le (N.wirePrice_sum φ))
  obtain ⟨i,hi⟩ := hw
  have hlt : Real.logb 2 (φ.val (ofRaw X ^ m) : ℝ) <
      Real.logb 2 (φ.val (ofRaw (N.resource K D hd)) : ℝ) := by
    rw [log_power, N.resource_price]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.2 φ) (Nat.cast_nonneg _)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum (fun e _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hup e).le (N.wirePrice_nonneg φ e)
    · rw [mul_left_comm]
      exact mul_lt_mul_of_pos_left (hup i) hi
  by_contra! hn
  have hp : 0 < φ.val (ofRaw (N.resource K D hd)) :=
    φ.positive_value ⟨_, (N.wires D hd).nonzero K⟩
  exact hlt.not_ge (Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hp)
    (by exact_mod_cast hn))

private theorem round_dim {a : ℝ} (ha : 0 ≤ a) :
    a < bits (2 ^ (⌊a⌋₊ + 1)) ∧ bits (2 ^ (⌊a⌋₊ + 1)) ≤ a + 1 := by
  simp only [bits, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one
    (by norm_num : (1 : ℝ) < 2), mul_one, Nat.cast_add, Nat.cast_one]
  exact ⟨Nat.lt_floor_add_one _, add_le_add_left (Nat.floor_le ha) _⟩

theorem achievable_of_spectral (hx : X.coeff ≠ 0) {x : E → ℝ} (h : N.SpectralFeasible X x) :
    N.AchievableRate X x := by
  refine ⟨h.1, fun δ hδ => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / δ)
  have hm' : 0 < m := by exact_mod_cast (show (0 : ℝ) < m from lt_trans (by positivity) hm)
  let D : E → ℕ := fun e => 2 ^ (⌊(m : ℝ) * x e⌋₊ + 1)
  have hd : ∀ e, 0 < D e := fun e => by unfold D; positivity
  have hu (e : E) : m * x e < bits (D e) ∧ bits (D e) ≤ m * x e + 1 :=
    round_dim (mul_nonneg (Nat.cast_nonneg _) (h.1 e))
  obtain ⟨c,hc,hp⟩ := N.amplify (pow_ne_zero m ((ofRaw_eq_zero_iff X).not.mpr hx)) hd
    (N.strict_gap X h hd (fun e => (hu e).1))
  obtain ⟨n,hn⟩ := exists_nat_gt (bits c)
  have hn' : 0 < n := by exact_mod_cast (bits_nonneg hc).trans_lt hn
  refine ⟨m * n, Nat.mul_pos hm' hn', fun e => c * D e ^ n,
    fun e => Nat.mul_pos hc (pow_pos (hd e) _), ?_, fun e => ?_⟩
  · rw [Realizes, pow_mul]
    exact hp n hn'
  · unfold bits
    rw [Nat.cast_mul, Nat.cast_pow, Real.logb_mul (by positivity) (by have := hd e; positivity),
        Real.logb_pow, Nat.cast_mul]
    change bits c + n * bits (D e) ≤ _
    have h1 := mul_le_mul_of_nonneg_left (hu e).2 (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    have h2 := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hδ).mp hm).le
      (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    linarith only [h1, h2, hn]

/-- The spectral inequalities describe precisely the closed upper rate region. -/
theorem rate_iff_spectral (hx : X.coeff ≠ 0) (x : E → ℝ) :
    N.AchievableRate X x ↔ N.SpectralFeasible X x :=
  ⟨N.spectral_of_achievable X hx, N.achievable_of_spectral X hx⟩

end NATG.Network

#print axioms NATG.Network.power_price_le
#print axioms NATG.Network.achievable_of_spectral
#print axioms NATG.Network.rate_iff_spectral
