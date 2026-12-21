import NetworkArithmeticTensorGeometry.Arithmetic.Network
import NetworkArithmeticTensorGeometry.Arithmetic.Complex

/-!
# Error regimes for a sequence of single-resource restrictions

A finite limiting ratio of fractional to protected bits may lower relative
rank by a constant factor. A positive exponential growth rate of the denominator
factor can decrease the required cut rates. With only one error we obtain a
full rate, even for arbitrary complex approximants in the norm-only model.
-/

noncomputable section
open Filter OAI.LinearAlgebra.SpectralBooks
open scoped Classical Topology Matrix.Norms.Frobenius
namespace NATG

variable {V J K E : Type} [Fintype V] [Fintype J] [Fintype E]

namespace SharedFamily

section Joint
variable {F : SharedFamily V J} {Z A R : F.Sequence} {b q : ℕ → ℕ} {ε : ℕ → ℝ}
  (h : F.StableApprox Z A R b q ε)
include h

theorem StableApprox.relative_of_ratio {β : ℝ} (S : Finset V)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 β)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 / (1 + β) - δ ≤
      (flatRank S ((F.copies n).arrayTensor (Z n)) : ℝ) / (F.capacity S : ℝ) ^ n :=
  relative_rank_eventually_of_ratio (F.capacity_pos S)
    (Eventually.of_forall h.precision) (Eventually.of_forall h.range) h.small hb
    (h.finite_bound S) δ hδ

theorem StableApprox.rate_of_loss_rate {α : ℝ} (S : Finset V)
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 α))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.demand S - α - δ ≤
      bits (flatRank S ((F.copies n).arrayTensor (Z n))) / n := by
  rw [F.demand_eq]
  exact log_rank_eventually_of_loss_rate (F.capacity_pos S)
    (Eventually.of_forall h.precision) (Eventually.of_forall h.range) h.small hb
    (h.finite_bound S) δ hδ

theorem StableApprox.rate_of_ratio {β : ℝ} (S : Finset V)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 β)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.demand S - δ ≤ bits (flatRank S ((F.copies n).arrayTensor (Z n))) / n := by
  have hβ : 0 ≤ β := ge_of_tendsto' hb (fun _ => by positivity)
  refine h.rate S ?_ δ hδ
  have hd := (tendsto_const_nhds (x := (1 : ℝ))).add hb
  simpa only [div_eq_mul_inv, mul_zero] using
    (hd.logb (b := 2) (by positivity)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))

end Joint

variable (F : SharedFamily V J) [RCLike K]

/-- The coordinate format used by `ArrayAt`, allowing real or complex entries. -/
abbrev ArrayK (K : Type) := (∀ v, F.Leg v) → K
abbrev SequenceK (K : Type) := ∀ n, (F.copies n).ArrayK K

def arrayTensorK (Z : F.ArrayK K) : SiteTensor.Raw.{0} V K := ⟨F.Leg, F.finiteLeg, Z⟩
def frobeniusK (Z : F.ArrayK K) : ℝ := Real.sqrt (∑ x, ‖Z x‖ ^ 2)

@[simp] theorem frobeniusK_real (Z : F.ArrayAt) : F.frobeniusK Z = F.frobenius Z := by
  simp [frobeniusK, frobenius, Real.norm_eq_abs, sq_abs]

private theorem embed_complex (K : Type) [RCLike K] : ∃ ι : K →+* ℂ, ∀ x, ‖ι x‖ = ‖x‖ := by
  obtain h | h := RCLike.I_eq_zero_or_im_I_eq_one (K := K)
  · refine ⟨Complex.ofRealHom.comp (RCLike.realRingEquiv h).toRingHom, fun x => ?_⟩
    exact (Complex.norm_real _).trans ((RCLike.realLinearIsometryEquiv h).norm_map x)
  · exact ⟨(RCLike.complexRingEquiv h).toRingHom, (RCLike.complexLinearIsometryEquiv h).norm_map⟩

private theorem map_target (S : Finset V) (ι : K →+* ℂ) :
    (flatten S (F.tensor K)).map ι = F.complexTarget S := by
  ext i j : 1
  let x := (Crossing.cutEquiv (· ∈ S) F.Leg).symm (i, j)
  change ι ((F.tensor K).coeff x) = (F.tensor ℂ).coeff x
  rw [F.coeff_eq, F.coeff_eq]
  split <;> simp

private theorem norm_map (S : Finset V) (ι : K →+* ℂ) (hi : ∀ x, ‖ι x‖ = ‖x‖)
    (Z : F.ArrayK K) :
    ‖(flatten S (F.arrayTensorK Z)).map ι‖ = F.frobeniusK Z := by
  rw [Matrix.frobenius_norm_map_eq _ _ hi, ← Real.sqrt_sq (norm_nonneg _),
    frobenius_sq_entries_norm, ← Fintype.sum_prod_type']
  exact congrArg Real.sqrt ((Crossing.cutEquiv (· ∈ S) F.Leg).symm.sum_comp (fun x => ‖Z x‖ ^ 2))

/-- Only the Frobenius error is constrained. The approximating coefficients
need no arithmetic description. -/
theorem norm_only_rank (S : Finset V) {Z R : F.ArrayK K} {ε : ℝ} (hε : 0 ≤ ε)
    (hsum : (F.tensor K).coeff = Z + R)
    (he : F.frobeniusK R ≤ ε * F.frobeniusK (F.tensor K).coeff) :
    (1 - ε ^ 2) * (F.capacity S : ℝ) ≤ flatRank S (F.arrayTensorK Z) := by
  obtain ⟨ι, hi⟩ := embed_complex K
  unfold flatRank
  rw [← Matrix.rank_map _ ι]
  refine F.rank_norm_error_complex S _ ((flatten S (F.arrayTensorK R)).map ι) hε ?_ ?_
  · rw [← F.map_target S ι]
    ext i j : 1
    let x := (Crossing.cutEquiv (· ∈ S) F.Leg).symm (i, j)
    change ι ((F.tensor K).coeff x) = ι (Z x) + ι (R x)
    rw [hsum, Pi.add_apply, map_add]
  · erw [← F.map_target S ι, F.norm_map S ι hi]
    exact he.trans_eq (congrArg (ε * ·) (F.norm_map S ι hi (F.tensor K).coeff).symm)

/-- With only the divisibility error there is no hypothesis on the number of
fractional bits of the approximant. -/
theorem divisible_only_rank (S : Finset V) {Z A : F.ArrayK K} {q : ℕ} (hq : 1 ≤ q)
    (hsum : (F.tensor K).coeff = Z + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : K) ^ q * z) :
    F.capacity S ≤ flatRank S (F.arrayTensorK Z) := by
  obtain ⟨ι, -⟩ := embed_complex K
  unfold flatRank
  rw [← Matrix.rank_map _ ι]
  refine F.rank_divisible_error_complex S _ ((flatten S (F.arrayTensorK A)).map ι) hq ?_ ?_
  · rw [← F.map_target S ι]
    ext i j : 1
    let x := (Crossing.cutEquiv (· ∈ S) F.Leg).symm (i, j)
    change ι ((F.tensor K).coeff x) = ι (Z x) + ι (A x)
    rw [hsum, Pi.add_apply, map_add]
  · intro i j
    let x := (Crossing.cutEquiv (· ∈ S) F.Leg).symm (i, j)
    obtain ⟨z, hz⟩ := ha x
    refine ⟨z, ?_⟩
    change ι (A x) = _
    rw [hz, map_mul, map_pow, map_intCast, ← one_add_one_eq_two, map_add, map_one,
      one_add_one_eq_two]

omit [Fintype V] in
private theorem rate_of_fraction (S : Finset V) {R : ℕ → ℕ} {a : ℝ} (ha : 0 < a)
    (hr : ∀ᶠ n in atTop, a * (F.capacity S : ℝ) ^ n ≤ (R n : ℝ)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.demand S - δ ≤ bits (R n) / n := by
  have hc := F.capacity_pos S
  have hl : Tendsto (fun n : ℕ => Real.logb 2 a / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := Real.logb 2 a)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hr, hl.eventually (lt_mem_nhds (neg_lt_zero.mpr hδ)),
    eventually_gt_atTop 0] with n hn hh hn'
  have hb := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) hn
  rw [Real.logb_mul ha.ne' (by positivity), Real.logb_pow] at hb
  change -δ < Real.logb 2 a / n at hh
  rw [F.demand_eq, le_div_iff₀ (by positivity)]
  unfold bits
  linarith only [hb, (lt_div_iff₀ (by positivity)).mp hh]

variable {F} {Z A R : F.SequenceK K}

theorem norm_only_rate (S : Finset V) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hs : ∀ᶠ n in atTop, ((F.copies n).tensor K).coeff = Z n + R n)
    (he : ∀ᶠ n in atTop, (F.copies n).frobeniusK (R n) ≤
      ε * (F.copies n).frobeniusK ((F.copies n).tensor K).coeff)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.demand S - δ ≤ bits (flatRank S ((F.copies n).arrayTensorK (Z n))) / n := by
  refine F.rate_of_fraction S (show 0 < 1 - ε ^ 2 by nlinarith) ?_ δ hδ
  filter_upwards [hs, he] with n hn he'
  have hb := (F.copies n).norm_only_rank S hε hn he'
  rwa [F.capacity_copies, Nat.cast_pow] at hb

theorem divisible_only_rate (S : Finset V) {q : ℕ → ℕ}
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (hs : ∀ᶠ n in atTop, ((F.copies n).tensor K).coeff = Z n + A n)
    (ha : ∀ᶠ n in atTop, ∀ x, ∃ z : ℤ, A n x = (2 : K) ^ q n * z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.demand S - δ ≤ bits (flatRank S ((F.copies n).arrayTensorK (Z n))) / n := by
  refine F.rate_of_fraction S (show (0 : ℝ) < 1 from zero_lt_one) ?_ δ hδ
  filter_upwards [hs, ha, hq] with n hn ha' hq'
  have hb := (F.copies n).divisible_only_rank S hq' hn ha'
  rw [F.capacity_copies] at hb
  rw [one_mul]
  exact_mod_cast hb

end SharedFamily

namespace Network

variable [DecidableEq V] (N : Network V E) {D : ℕ → E → ℕ} {hp : ∀ n e, 0 < D n e}
  {F : SharedFamily V J}

private theorem cost_rate_of_rank [Field K] {X : ℕ → SiteTensor.Raw.{0} V K}
    (hr : ∀ᶠ n in atTop, Restricts (X n) (N.resource K (D n) (hp n)))
    (d : Finset V → ℝ)
    (hc : ∀ S : Finset V, ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, d S - η ≤ bits (flatRank S (X n)) / n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => d c.val) - δ ≤ N.cost (D n) / n := by
  refine N.cost_rate_of_cuts hp _ ?_ δ hδ
  intro c η hη
  filter_upwards [hc c.val η hη, N.resource_rate hr c.val] with n hn hb
  exact hn.trans hb

section Joint

variable {Z A R : F.Sequence} {b q : ℕ → ℕ} {ε : ℕ → ℝ} (h : F.StableApprox Z A R b q ε)
  (hr : ∀ᶠ n in atTop, Restricts ((F.copies n).arrayTensor (Z n)) (N.resource ℝ (D n) (hp n)))
include h hr

/-- Each cut can lose up to `α` bits per copy. Negative demands are redundant
in the cut program because its primal capacities are nonnegative. -/
theorem stable_cost_rate_of_loss_rate {α : ℝ}
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 α))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val - α) - δ ≤ N.cost (D n) / n :=
  N.cost_rate_of_rank hr (fun S => F.demand S - α) (fun S => h.rate_of_loss_rate S hb) δ hδ

theorem stable_cost_rate_of_ratio {β : ℝ}
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 β)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val) - δ ≤ N.cost (D n) / n :=
  N.cost_rate_of_rank hr F.demand (fun S => h.rate_of_ratio S hb) δ hδ

end Joint

variable [RCLike K] {Z A R : F.SequenceK K}
  (hr : ∀ᶠ n in atTop, Restricts ((F.copies n).arrayTensorK (Z n)) (N.resource K (D n) (hp n)))
include hr

/-- A uniform relative error strictly below one suffices in the norm-only regime. -/
theorem norm_only_cost_rate {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hs : ∀ᶠ n in atTop, ((F.copies n).tensor K).coeff = Z n + R n)
    (he : ∀ᶠ n in atTop, (F.copies n).frobeniusK (R n) ≤
      ε * (F.copies n).frobeniusK ((F.copies n).tensor K).coeff)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val) - δ ≤ N.cost (D n) / n :=
  N.cost_rate_of_rank hr F.demand (fun S => SharedFamily.norm_only_rate S hε hε' hs he) δ hδ

theorem vanishing_norm_cost_rate {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hs : ∀ᶠ n in atTop, ((F.copies n).tensor K).coeff = Z n + R n)
    (he : ∀ᶠ n in atTop, (F.copies n).frobeniusK (R n) ≤
      ε n * (F.copies n).frobeniusK ((F.copies n).tensor K).coeff)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val) - δ ≤ N.cost (D n) / n := by
  refine N.norm_only_cost_rate hr (ε := 1 / 2) (by norm_num) (by norm_num) hs ?_ δ hδ
  filter_upwards [he, hε.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with n hn hsmall
  exact hn.trans (mul_le_mul_of_nonneg_right hsmall.le (Real.sqrt_nonneg _))

theorem divisible_only_cost_rate {q : ℕ → ℕ}
    (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (hs : ∀ᶠ n in atTop, ((F.copies n).tensor K).coeff = Z n + A n)
    (ha : ∀ᶠ n in atTop, ∀ x, ∃ z : ℤ, A n x = (2 : K) ^ q n * z)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val) - δ ≤ N.cost (D n) / n :=
  N.cost_rate_of_rank hr F.demand (fun S => SharedFamily.divisible_only_rate S hq hs ha) δ hδ

end Network
end NATG

#print axioms NATG.SharedFamily.StableApprox.relative_of_ratio
#print axioms NATG.SharedFamily.StableApprox.rate_of_ratio
#print axioms NATG.SharedFamily.StableApprox.rate_of_loss_rate
#print axioms NATG.SharedFamily.norm_only_rank
#print axioms NATG.SharedFamily.divisible_only_rank
#print axioms NATG.Network.stable_cost_rate_of_ratio
#print axioms NATG.Network.stable_cost_rate_of_loss_rate
#print axioms NATG.Network.norm_only_cost_rate
#print axioms NATG.Network.vanishing_norm_cost_rate
#print axioms NATG.Network.divisible_only_cost_rate
