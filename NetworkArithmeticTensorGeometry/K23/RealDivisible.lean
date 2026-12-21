import NetworkArithmeticTensorGeometry.Arithmetic.Robust
import NetworkArithmeticTensorGeometry.K23.GridCost
import NetworkArithmeticTensorGeometry.K23.GridStretch
import NetworkArithmeticTensorGeometry.K23.GridTransfer
import NetworkArithmeticTensorGeometry.SpectralPacking

/-! # Pure divisibility with arbitrary real local maps on K₂,₃

Only the output in the target coordinates is reduced modulo two. Neither
the resource maps nor the real summands in the stretch need integral
entries. This file covers both single-resource bounds and ordinary sums
of unrestricted real restrictions of distinct resources.
-/

noncomputable section
open Filter OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Classical

namespace NATG.K23

variable {n q : ℕ} {D : Edge → ℕ} {hd : ∀ e, 0 < D e}

/-- One lift suffices. The constructed spectral prices can depend on it. -/
theorem cost_of_lift
    (h : Lift (ofRaw ((target.copies n).tensor (ZMod 2))) (ofRaw (net.resource ℝ D hd))) :
    2 * Real.sqrt 10 * n ≤ net.cost D := by
  let : RobustPrice := robustPrice
  apply grid_cost_lower (hd := hd)
  intro l σ
  refine grid_pair (grid_bound l) ?_ (h.group σ)
  exact fun he => (Raw.group_ne_zero_iff _ σ).mpr ((target.copies n).nonzero (ZMod 2))
    ((ofRaw_eq_zero_iff _).mp he)

/-- The finite-block bound holds for every positive divisibility exponent,
with no height or norm bound. It also includes the empty block. -/
theorem real_divisible_lower {Z A : (target.copies n).ArrayAt}
    (hr : Restricts ((target.copies n).arrayTensor Z) (net.resource ℝ D hd))
    (hq : 1 ≤ q) (hs : ((target.copies n).tensor ℝ).coeff = Z + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    2 * Real.sqrt 10 * n ≤ net.cost D :=
  cost_of_lift ((target.copies n).lift_of_divisible hr hq hs ha)

/-- An empty ordinary sum cannot leave a `2^q`-divisible residual from the
target power `Y_n` (for any `n ≥ 0` and `q ≥ 1`), because `Y_n` has a diagonal
entry equal to `1 ∉ 2^q ℤ`. Nonemptiness of the index type is therefore
automatic. -/
theorem nonempty_of_divisible_sum {ι : Type*} [Fintype ι] {n q : ℕ}
    {Z : ι → (target.copies n).ArrayAt} {A : (target.copies n).ArrayAt}
    (hq : 1 ≤ q) (hs : ((target.copies n).tensor ℝ).coeff = (∑ i, Z i) + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    Nonempty ι := by
  by_contra h
  have : IsEmpty ι := not_nonempty_iff.mp h
  let x₀ := (target.copies n).term (target.copies n).defaultAssignment
  have h1 : ((target.copies n).tensor ℝ).coeff x₀ = 1 :=
    (target.copies n).coeff_term ℝ _
  have h2 := congrFun hs x₀
  simp only [Fintype.sum_empty, Pi.add_apply, Pi.zero_apply, zero_add] at h2
  obtain ⟨z, hz⟩ := ha x₀
  have hreal : ((1 : ℤ) : ℝ) = (((2 : ℤ) ^ q * z : ℤ) : ℝ) := by
    push_cast
    linarith [h1, h2, hz]
  have hint : (1 : ℤ) = (2 : ℤ) ^ q * z := by exact_mod_cast hreal
  have hdvd : (2 : ℤ) ∣ 1 := by
    rw [hint]
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) z
  omega

private theorem sum_mono_tensor {ι : Type*} {s : Finset ι}
    {f g : ι → TensorClass.{0} Site ℝ} (h : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact add_mono (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- An ordinary coefficient sum of real restrictions restricts from the local
direct sum of the resources, producing a single lift into that direct sum. -/
theorem lift_of_divisible_sum {ι : Type*} [Fintype ι] {n q : ℕ}
    {X : ι → Raw.{0} Site ℝ} {Z : ι → (target.copies n).ArrayAt}
    {A : (target.copies n).ArrayAt}
    (hr : ∀ i, Restricts ((target.copies n).arrayTensor (Z i)) (X i))
    (hq : 1 ≤ q) (hs : ((target.copies n).tensor ℝ).coeff = (∑ i, Z i) + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    Lift (ofRaw ((target.copies n).tensor (ZMod 2))) (∑ i : ι, ofRaw (X i)) := by
  let S : TensorClass.{0} Site ℝ := ∑ i : ι, ofRaw (X i)
  obtain ⟨T, hT⟩ := Quotient.exists_rep S
  change ofRaw T = ∑ i : ι, ofRaw (X i) at hT
  have hle : ofRaw ((target.copies n).arrayTensor (∑ i, Z i)) ≤ ofRaw T := by
    rw [hT]
    refine (ordinary_sum_le Z).trans ?_
    exact sum_mono_tensor fun i _ => ofRaw_le_iff.mpr (hr i)
  rw [← hT]
  exact (target.copies n).lift_of_divisible (ofRaw_le_iff.mp hle) hq hs ha

/-- One lift into a finite direct sum of resources suffices. Nonemptiness of
the index type follows automatically because the binary target is nonzero
(including `n = 0`). -/
theorem cost_of_lift_sum {ι : Type*} [Fintype ι] {n : ℕ}
    {D : ι → Edge → ℕ} {hd : ∀ i e, 0 < D i e}
    (h : Lift (ofRaw ((target.copies n).tensor (ZMod 2)))
      (∑ i : ι, ofRaw (net.resource ℝ (D i) (hd i)))) :
    ∃ i : ι, 2 * Real.sqrt 10 * n - 4 * Real.logb 2 (Fintype.card ι) ≤ net.cost (D i) := by
  have : Nonempty ι := by
    by_contra hempty
    have : IsEmpty ι := not_nonempty_iff.mp hempty
    have h0 : (∑ i : ι, ofRaw (net.resource ℝ (D i) (hd i))) = 0 := Fintype.sum_empty _
    exact h.nonzero
      ((ofRaw_eq_zero_iff _).not.mpr ((target.copies n).nonzero (ZMod 2))) h0
  let : RobustPrice := robustPrice
  apply grid_cost_sum_lower (hd := hd)
  intro l σ
  refine grid_pair (grid_bound l) ?_ (h.group σ)
  exact fun he => (Raw.group_ne_zero_iff _ σ).mpr ((target.copies n).nonzero (ZMod 2))
    ((ofRaw_eq_zero_iff _).mp he)

/-- Finite-block pure-divisibility lower bound for ordinary sums of
unrestricted real single-resource restrictions on `K₂,₃`. Valid for every
`n ≥ 0` and `q ≥ 1`, allowing distinct resources `D i` per summand with no
integrality, height, norm, or nonemptiness hypothesis on `ι`. -/
theorem real_divisible_sum_lower {ι : Type*} [Fintype ι] {n q : ℕ}
    {D : ι → Edge → ℕ} {hd : ∀ i e, 0 < D i e}
    {Z : ι → (target.copies n).ArrayAt} {A : (target.copies n).ArrayAt}
    (hr : ∀ i, Restricts ((target.copies n).arrayTensor (Z i))
      (net.resource ℝ (D i) (hd i)))
    (hq : 1 ≤ q) (hs : ((target.copies n).tensor ℝ).coeff = (∑ i, Z i) + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    ∃ i : ι, 2 * Real.sqrt 10 * n - 4 * Real.logb 2 (Fintype.card ι) ≤ net.cost (D i) :=
  cost_of_lift_sum (lift_of_divisible_sum hr hq hs ha)

/-- Uniform-budget form of `real_divisible_sum_lower`: if every summand's
resource costs at most `M`, then `2√10 · n - 4 log₂ |ι| ≤ M`. Still requires
no `Nonempty ι` hypothesis. -/
theorem real_divisible_sum_lower_le {ι : Type*} [Fintype ι] {n q : ℕ}
    {D : ι → Edge → ℕ} {hd : ∀ i e, 0 < D i e}
    {Z : ι → (target.copies n).ArrayAt} {A : (target.copies n).ArrayAt} {M : ℝ}
    (hr : ∀ i, Restricts ((target.copies n).arrayTensor (Z i))
      (net.resource ℝ (D i) (hd i)))
    (hq : 1 ≤ q) (hs : ((target.copies n).tensor ℝ).coeff = (∑ i, Z i) + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z)
    (hM : ∀ i, net.cost (D i) ≤ M) :
    2 * Real.sqrt 10 * n - 4 * Real.logb 2 (Fintype.card ι) ≤ M := by
  obtain ⟨i, hi⟩ := real_divisible_sum_lower hr hq hs ha
  exact hi.trans (hM i)

/-- At `|ι| = 1`, `real_divisible_sum_lower` recovers the exact single-resource
bound `2√10 · n ≤ net.cost D` with zero overhead (`log₂ 1 = 0`). -/
theorem real_divisible_sum_lower_single {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 1) {n q : ℕ}
    {D : ι → Edge → ℕ} {hd : ∀ i e, 0 < D i e}
    {Z : ι → (target.copies n).ArrayAt} {A : (target.copies n).ArrayAt}
    (hr : ∀ i, Restricts ((target.copies n).arrayTensor (Z i))
      (net.resource ℝ (D i) (hd i)))
    (hq : 1 ≤ q) (hs : ((target.copies n).tensor ℝ).coeff = (∑ i, Z i) + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    ∃ i : ι, 2 * Real.sqrt 10 * n ≤ net.cost (D i) := by
  obtain ⟨i, hi⟩ := real_divisible_sum_lower hr hq hs ha
  refine ⟨i, ?_⟩
  simpa [hcard] using hi

/-- Asymptotic pure-divisibility rate for ordinary sums whose summand count
grows at exponential rate `γ` (`log₂ |I n| / n → γ`). -/
theorem real_divisible_sum_rate_of_loss {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {D : ∀ n, I n → Edge → ℕ} {hd : ∀ n i e, 0 < D n i e}
    {Z : ∀ n, I n → (target.copies n).ArrayAt} {A : target.Sequence} {q : ℕ → ℕ} {γ : ℝ}
    (hr : ∀ᶠ n in atTop, ∀ i, Restricts ((target.copies n).arrayTensor (Z n i))
      (net.resource ℝ (D n i) (hd n i)))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (hs : ∀ᶠ n in atTop, ((target.copies n).tensor ℝ).coeff = (∑ i, Z n i) + A n)
    (ha : ∀ᶠ n in atTop, ∀ x, ∃ z : ℤ, A n x = (2 : ℝ) ^ (q n) * z)
    (hc : Tendsto (fun n => Real.logb 2 (Fintype.card (I n)) / n) atTop (𝓝 γ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i : I n, 2 * Real.sqrt 10 - 4 * γ - δ ≤ net.cost (D n i) / n := by
  have hδ4 : 0 < δ / 4 := by positivity
  filter_upwards [hr, hq, hs, ha, eventually_gt_atTop 0,
    hc.eventually (gt_mem_nhds (lt_add_of_pos_right γ hδ4))] with n hr' hq' hs' ha' hn hc'
  obtain ⟨i, hi⟩ := real_divisible_sum_lower hr' hq' hs' ha'
  refine ⟨i, ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv := div_le_div_of_nonneg_right hi hn_pos.le
  rw [sub_div, mul_div_cancel_right₀ _ hn_pos.ne', mul_div_assoc] at hdiv
  change Real.logb 2 (Fintype.card (I n)) / n < γ + δ / 4 at hc'
  linarith only [hdiv, hc']

/-- Subexponential ordinary-sum rate under pure divisibility: whenever
`log₂ |I n| / n → 0`, some summand per block attains the full spectral rate
`2√10`. -/
theorem real_divisible_sum_rate {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {D : ∀ n, I n → Edge → ℕ} {hd : ∀ n i e, 0 < D n i e}
    {Z : ∀ n, I n → (target.copies n).ArrayAt} {A : target.Sequence} {q : ℕ → ℕ}
    (hr : ∀ᶠ n in atTop, ∀ i, Restricts ((target.copies n).arrayTensor (Z n i))
      (net.resource ℝ (D n i) (hd n i)))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (hs : ∀ᶠ n in atTop, ((target.copies n).tensor ℝ).coeff = (∑ i, Z n i) + A n)
    (ha : ∀ᶠ n in atTop, ∀ x, ∃ z : ℤ, A n x = (2 : ℝ) ^ (q n) * z)
    (hc : Tendsto (fun n => Real.logb 2 (Fintype.card (I n)) / n) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i : I n, 2 * Real.sqrt 10 - δ ≤ net.cost (D n i) / n := by
  simpa only [mul_zero, sub_zero] using
    real_divisible_sum_rate_of_loss hr hq hs ha hc δ hδ

/-- Uniform-budget form of `real_divisible_sum_rate`: if `net.cost (D n i) ≤ M n`
for all summands eventually and `log₂ |I n| / n → 0`, then `M n / n` is
eventually at least `2√10 - δ`. -/
theorem real_divisible_sum_rate_le {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {D : ∀ n, I n → Edge → ℕ} {hd : ∀ n i e, 0 < D n i e}
    {Z : ∀ n, I n → (target.copies n).ArrayAt} {A : target.Sequence} {q : ℕ → ℕ}
    {M : ℕ → ℝ}
    (hr : ∀ᶠ n in atTop, ∀ i, Restricts ((target.copies n).arrayTensor (Z n i))
      (net.resource ℝ (D n i) (hd n i)))
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (hs : ∀ᶠ n in atTop, ((target.copies n).tensor ℝ).coeff = (∑ i, Z n i) + A n)
    (ha : ∀ᶠ n in atTop, ∀ x, ∃ z : ℤ, A n x = (2 : ℝ) ^ (q n) * z)
    (hc : Tendsto (fun n => Real.logb 2 (Fintype.card (I n)) / n) atTop (𝓝 0))
    (hM : ∀ᶠ n in atTop, ∀ i, net.cost (D n i) ≤ M n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 2 * Real.sqrt 10 - δ ≤ M n / n := by
  filter_upwards [real_divisible_sum_rate hr hq hs ha hc δ hδ, hM] with n ⟨i, hi⟩ hMn
  exact hi.trans (div_le_div_of_nonneg_right (hMn i) (Nat.cast_nonneg n))

#print axioms cost_of_lift
#print axioms real_divisible_lower
#print axioms nonempty_of_divisible_sum
#print axioms lift_of_divisible_sum
#print axioms cost_of_lift_sum
#print axioms real_divisible_sum_lower
#print axioms real_divisible_sum_lower_le
#print axioms real_divisible_sum_lower_single
#print axioms real_divisible_sum_rate_of_loss
#print axioms real_divisible_sum_rate
#print axioms real_divisible_sum_rate_le
end NATG.K23
