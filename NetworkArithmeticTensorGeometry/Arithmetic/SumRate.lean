import NetworkArithmeticTensorGeometry.Arithmetic.Refinement
import NetworkArithmeticTensorGeometry.Sums

/-!
# Cut rates for ordinary sums of single-resource restrictions

All summands have the same coefficient format. For each cut and each
sufficiently large block there is a summand with enough capacity across
that cut. The choice may vary with both the cut and the block. An LP cost
bound therefore applies to a common vector of dimensions or to a componentwise
upper bound. This does not give a single summand that serves every cut, or a
protocol interpretation of the coefficient sum.
-/

noncomputable section
open Filter
open scoped Classical Topology

namespace NATG.Network

variable {V J E : Type} [Fintype V] [Fintype J] [Fintype E] [DecidableEq V]

private theorem bits_card_bound {r d m : ℕ} (hm : 0 < m) (h : r ≤ m * d) :
    bits r ≤ bits m + bits d := by
  by_cases hd : d = 0
  · have hr : r = 0 := Nat.eq_zero_of_le_zero (by simpa [hd] using h)
    rw [hd, hr]
    exact le_add_of_nonneg_left (bits_nonneg hm)
  have hd' := Nat.pos_of_ne_zero hd
  refine (bits_le_of_le h (Nat.mul_pos hm hd')).trans_eq ?_
  unfold bits
  rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)]

section Finite

variable {T K : Type} [Field K] [Fintype T] [Nonempty T] {B : V → Type} [∀ v, Fintype (B v)]
  (N : Network V E) {D : T → E → ℕ} {hp : ∀ i e, 0 < D i e} {Z : T → (∀ v, B v) → K}

theorem sum_capacity_bits_witness
    (hr : ∀ i, Restricts (rawArray (Z i)) (N.resource K (D i) (hp i))) (S : Finset V) :
    ∃ i, bits (flatRank S (rawArray (∑ t, Z t))) ≤
      bits (Fintype.card T) + ∑ e ∈ N.boundary S, bits (D i e) := by
  obtain ⟨i, hi⟩ := N.sum_capacity_witness hr S
  refine ⟨i, ?_⟩
  rw [← bits_prod _ _ (hp i)]
  exact bits_card_bound Fintype.card_pos hi

omit [DecidableEq V] in
private theorem sum_rank_bits_witness (Z : T → (∀ v, B v) → K) (S : Finset V) :
    ∃ i, bits (flatRank S (rawArray (∑ t, Z t))) ≤
      bits (Fintype.card T) + bits (flatRank S (rawArray (Z i))) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ
    (fun t => flatRank S (rawArray (Z t))) Finset.univ_nonempty
  refine ⟨i, bits_card_bound Fintype.card_pos ((flatRank_sum_le S Z).trans ?_)⟩
  simpa using Finset.sum_le_sum hi

end Finite

variable {I : ℕ → Type} [∀ n, Fintype (I n)]

private theorem witness_rate {rank : ℕ → ℕ} {u : ∀ n, I n → ℝ} {d γ : ℝ}
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, d - δ ≤ bits (rank n) / n)
    (hc : Tendsto (fun n => bits (Fintype.card (I n)) / n) atTop (𝓝 γ))
    (hw : ∀ᶠ n in atTop, ∃ i, bits (rank n) ≤ bits (Fintype.card (I n)) + u n i)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i, d - γ - δ ≤ u n i / n := by
  have hp := half_pos hδ
  filter_upwards [hr (δ / 2) hp, hc.eventually (gt_mem_nhds (lt_add_of_pos_right γ hp)),
    hw] with n hn hc' ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hh := div_le_div_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) n)
  rw [add_div] at hh
  change bits (Fintype.card (I n)) / n < γ + δ / 2 at hc'
  linarith only [hn, hc', hh]

variable (N : Network V E) {F : SharedFamily V J}
  {Z : ∀ n, I n → (F.copies n).ArrayAt} {A R : F.Sequence} {b q : ℕ → ℕ} {ε : ℕ → ℝ}
  {D : ∀ n, I n → E → ℕ} {hp : ∀ n i e, 0 < D n i e} {α γ : ℝ}
  (h : F.StableApprox (fun n => ∑ i, Z n i) A R b q ε)
  (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 α))
  (hc : Tendsto (fun n => bits (Fintype.card (I n)) / n) atTop (𝓝 γ))
  (hr : ∀ᶠ n in atTop, ∀ i, Restricts ((F.copies n).arrayTensor (Z n i))
    (N.resource ℝ (D n i) (hp n i)))

include h

omit [DecidableEq V] in
/-- Eventual nonemptiness is a consequence of the approximation hypotheses. -/
theorem stable_sum_nonempty : ∀ᶠ n in atTop, Nonempty (I n) := by
  filter_upwards [h.approximation] with n hn
  obtain ⟨hε, hε'⟩ := h.range n
  have hq := h.precision n
  have hl := (F.copies n).approx_rank_refined ∅ hn hq hε hε'
  have h1 : 0 < 1 - ε n ^ 2 := by nlinarith
  have h2 := (F.copies n).capacity_pos ∅
  have h3 := refined_factor_pos hq hε hε'
  have h4 : 0 < q n := hq
  have ht : 0 < (flatRank ∅ ((F.copies n).arrayTensor (∑ i, Z n i)) : ℝ) :=
    lt_of_lt_of_le (by positivity) hl
  by_contra! hi
  have hu := flatRank_sum_le ∅ (Z n)
  conv_rhs at hu => rw [Fintype.sum_empty]
  exact ht.not_ge (Nat.cast_nonpos.mpr (Nat.eq_zero_of_le_zero hu))

include hb hc hr

/-- A single cut loses at most the denominator rate and the term-count rate. -/
theorem sum_cut_rate_of_loss (S : Finset V) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i, F.demand S - α - γ - δ ≤
      (∑ e ∈ N.boundary S, bits (D n i e)) / n := by
  refine witness_rate (h.rate_of_loss_rate S hb) hc ?_ δ hδ
  filter_upwards [stable_sum_nonempty h, hr] with n hn hr'
  exact N.sum_capacity_bits_witness (Z := Z n) (D := D n) (hp := hp n) hr' S

/-- We can even select a term of large flattening rank, which then forces
the capacity of its own resource across the same cut. -/
theorem sum_term_rate_of_loss (S : Finset V) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i, F.demand S - α - γ - δ ≤
      bits (flatRank S ((F.copies n).arrayTensor (Z n i))) / n ∧
      bits (flatRank S ((F.copies n).arrayTensor (Z n i))) / n ≤
        (∑ e ∈ N.boundary S, bits (D n i e)) / n := by
  have hw : ∀ᶠ n in atTop, ∃ i, F.demand S - α - γ - δ ≤
      bits (flatRank S ((F.copies n).arrayTensor (Z n i))) / n := by
    refine witness_rate (h.rate_of_loss_rate S hb) hc ?_ δ hδ
    filter_upwards [stable_sum_nonempty h] with n hn
    exact sum_rank_bits_witness (Z n) S
  filter_upwards [hw, hr] with n ⟨i, hi⟩ hn
  refine ⟨i, hi, ?_⟩
  rw [← bits_prod _ _ (hp n i)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact bits_le_of_le ((rank_flatten_mono S (hn i)).trans_eq
    (N.rank_resource (D := D n i) (hD := hp n i) (K := ℝ) S))
      (Finset.prod_pos fun e _ => hp n i e)

/-- This is the cost of a common upper bound on the link dimensions. -/
theorem sum_cost_rate_of_loss {U : ℕ → E → ℕ} (hu : ∀ n e, 0 < U n e)
    (hU : ∀ᶠ n in atTop, ∀ i e, D n i e ≤ U n e) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val - α - γ) - δ ≤ N.cost (U n) / n := by
  refine N.cost_rate_of_cuts hu _ ?_ δ hδ
  intro c η hη
  filter_upwards [N.sum_cut_rate_of_loss h hb hc hr c.val η hη, hU] with n ⟨i, hi⟩ hn
  exact hi.trans (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun e _ => bits_mono (hp n i e) (hn i e)) (Nat.cast_nonneg _))

omit hb hc hr

variable (hb₀ : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0))
  (hc₀ : Tendsto (fun n => bits (Fintype.card (I n)) / n) atTop (𝓝 0))
include hb₀ hc₀

include hr in
theorem sum_cut_rate (S : Finset V) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i, F.demand S - δ ≤
      (∑ e ∈ N.boundary S, bits (D n i e)) / n := by
  simpa only [sub_zero] using N.sum_cut_rate_of_loss h hb₀ hc₀ hr S δ hδ

include hr in
theorem sum_term_rate (S : Finset V) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i, F.demand S - δ ≤
      bits (flatRank S ((F.copies n).arrayTensor (Z n i))) / n ∧
      bits (flatRank S ((F.copies n).arrayTensor (Z n i))) / n ≤
        (∑ e ∈ N.boundary S, bits (D n i e)) / n := by
  simpa only [sub_zero] using N.sum_term_rate_of_loss h hb₀ hc₀ hr S δ hδ

include hr in
theorem sum_cost_rate {U : ℕ → E → ℕ} (hu : ∀ n e, 0 < U n e)
    (hU : ∀ᶠ n in atTop, ∀ i e, D n i e ≤ U n e) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val) - δ ≤ N.cost (U n) / n := by
  simpa only [sub_zero] using N.sum_cost_rate_of_loss h hb₀ hc₀ hr hu hU δ hδ

/-- Every term can use a different restriction of the same resource. -/
theorem common_sum_cost_rate {U : ℕ → E → ℕ} {hu : ∀ n e, 0 < U n e}
    (hr' : ∀ᶠ n in atTop, ∀ i, Restricts ((F.copies n).arrayTensor (Z n i))
      (N.resource ℝ (U n) (hu n))) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val) - δ ≤ N.cost (U n) / n :=
  N.sum_cost_rate (D := fun n _ => U n) (hp := fun n _ => hu n)
    h hr' hb₀ hc₀ hu (Eventually.of_forall fun _ _ _ => le_rfl) δ hδ

end NATG.Network

#print axioms NATG.Network.sum_capacity_bits_witness
#print axioms NATG.Network.stable_sum_nonempty
#print axioms NATG.Network.sum_cut_rate_of_loss
#print axioms NATG.Network.sum_term_rate_of_loss
#print axioms NATG.Network.sum_cost_rate_of_loss
#print axioms NATG.Network.sum_cut_rate
#print axioms NATG.Network.sum_term_rate
#print axioms NATG.Network.sum_cost_rate
#print axioms NATG.Network.common_sum_cost_rate
