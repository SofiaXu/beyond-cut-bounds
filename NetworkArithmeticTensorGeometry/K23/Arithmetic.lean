import NetworkArithmeticTensorGeometry.Arithmetic.Modes
import NetworkArithmeticTensorGeometry.Arithmetic.Refinement
import NetworkArithmeticTensorGeometry.Arithmetic.Lift
import NetworkArithmeticTensorGeometry.Arithmetic.BookLoss
import NetworkArithmeticTensorGeometry.K23.Cost
import NetworkArithmeticTensorGeometry.K23.AmplifiedPrice

/-! # Error regimes for K₂,₃

The atom of cost is one resource per block. The finite cut estimates allow
arbitrary local real matrices. A stronger conclusion at the end of the file
is conditional on an entropy estimate for the actual output sequences.
-/

noncomputable section
open Filter OAI.LinearAlgebra.SpectralBooks
open scoped Topology

namespace NATG.K23

section Finite

variable {K : Type} [RCLike K] {D : Edge → ℕ} {hd : ∀ e, 0 < D e}
  {n : ℕ} {Z A R : (target.copies n).ArrayK K}
  (hr : Restricts ((target.copies n).arrayTensorK Z) (net.resource K D hd))

private theorem capacity_singleton (j : Fin 3) :
    target.capacity {.inr j} = 4 := by
  change ∏ _ ∈ target.crossing {.inr j}, (2 : ℕ) = 4
  rw [Finset.prod_const, singleton_crossing]
  norm_num

private theorem crossing_eq (S : Finset Site) :
    target.crossing S =
      Finset.univ.filter (fun j : Fin 4 => ¬ (![a, u, v, w] j ∈ S ↔ ![b, v, w, u] j ∈ S)) := by
  ext j
  simp only [SharedFamily.crossing, Finset.mem_filter, Finset.mem_univ, true_and, Splits,
    target, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
  tauto

private theorem mixed_crossing : ∀ i : Fin 2, ∀ j : Fin 3,
    (target.crossing {Sum.inl i, Sum.inr j}).card = 3 := by
  simp only [crossing_eq]
  decide

private theorem capacity_mixed (i : Fin 2) (j : Fin 3) :
    target.capacity {Sum.inl i, Sum.inr j} = 8 := by
  change ∏ _ ∈ target.crossing {Sum.inl i, Sum.inr j}, (2 : ℕ) = 8
  rw [Finset.prod_const, mixed_crossing]
  norm_num

private theorem mixed_boundary_sum (f : Edge → ℝ) :
    (∑ p : Edge, ∑ e ∈ net.boundary {Sum.inl p.1, Sum.inr p.2}, f e) = 3 * ∑ e : Edge, f e := by
  have hcnt : ∀ e : Edge,
      (Finset.univ.filter fun p : Edge => e ∈ net.boundary {Sum.inl p.1, Sum.inr p.2}).card = 3 := by
    decide
  calc
    ∑ p : Edge, ∑ e ∈ net.boundary {Sum.inl p.1, Sum.inr p.2}, f e
        = ∑ p : Edge, ∑ e : Edge,
            if e ∈ net.boundary {Sum.inl p.1, Sum.inr p.2} then f e else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ e : Edge, ∑ p : Edge,
          if e ∈ net.boundary {Sum.inl p.1, Sum.inr p.2} then f e else 0 := Finset.sum_comm
    _ = ∑ e : Edge, 3 * f e := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, hcnt e, nsmul_eq_mul]
          norm_num
    _ = 3 * ∑ e : Edge, f e := by rw [Finset.mul_sum]

include hr

/-- Sum the three singleton cuts whenever a positive fraction of each
flattening rank survives. The fraction need not be constant in n. -/
private theorem finite_of_fraction {t : ℝ} (ht : 0 < t)
    (h : ∀ j : Fin 3, t * ((target.copies n).capacity {.inr j} : ℝ) ≤
      flatRank {.inr j} ((target.copies n).arrayTensorK Z)) :
    6 * n + 3 * Real.logb 2 t ≤ net.cost D := by
  have bound (j : Fin 3) : Real.logb 2 t + n * 2 ≤ bits (D (0, j)) + bits (D (1, j)) := by
    have hu := (rank_flatten_mono {.inr j} hr).trans_eq
      (net.rank_resource (D := D) (hD := hd) (K := K) {.inr j})
    have he := (h j).trans (Nat.cast_le.mpr hu)
    rw [SharedFamily.capacity_copies, capacity_singleton, Nat.cast_pow, Nat.cast_ofNat] at he
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) he
    have h4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow]
      norm_num
    rw [Real.logb_mul ht.ne' (by positivity), Real.logb_pow, h4] at hl
    change _ ≤ bits _ at hl
    rw [bits_prod _ D hd] at hl
    simpa [singleton_boundary] using hl
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => bound j
  simp only [Network.cost, net, one_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [Finset.sum_add_distrib] at hsum
  linarith only [hsum]

/-- Pure divisibility, including unrestricted real local maps. -/
theorem divisible_lower {q : ℕ} (hq : 1 ≤ q)
    (hs : ((target.copies n).tensor K).coeff = Z + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : K) ^ q * z) : 6 * n ≤ net.cost D := by
  have h := finite_of_fraction hr zero_lt_one (fun j => by
    rw [one_mul]
    exact Nat.cast_le.mpr ((target.copies n).divisible_only_rank _ hq hs ha))
  simpa using h

/-- A uniform relative Frobenius error below one costs only a constant
in the lower bound. No dyadic condition is imposed on Z. -/
theorem norm_lower {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hs : ((target.copies n).tensor K).coeff = Z + R)
    (he : (target.copies n).frobeniusK R ≤
      ε * (target.copies n).frobeniusK ((target.copies n).tensor K).coeff) :
    6 * n + 3 * Real.logb 2 (1 - ε ^ 2) ≤ net.cost D :=
  finite_of_fraction hr (by nlinarith) (fun _ =>
    (target.copies n).norm_only_rank _ hε hs he)

/-- Sum the six mixed cuts `{.inl i, .inr j}` whenever a positive fraction of each
flattening rank survives. Each physical edge lies in the boundary of exactly three
of these cuts, improving the constant loss from `3 log₂ t` to `2 log₂ t`. -/
private theorem finite_of_fraction_mixed {t : ℝ} (ht : 0 < t)
    (h : ∀ (i : Fin 2) (j : Fin 3),
      t * ((target.copies n).capacity {Sum.inl i, Sum.inr j} : ℝ) ≤
        flatRank {Sum.inl i, Sum.inr j} ((target.copies n).arrayTensorK Z)) :
    6 * (n : ℝ) + 2 * Real.logb 2 t ≤ net.cost D := by
  have bound_cut (S : Finset Site) (hcap : target.capacity S = 8)
      (hS : t * ((target.copies n).capacity S : ℝ) ≤
        flatRank S ((target.copies n).arrayTensorK Z)) :
      Real.logb 2 t + (n : ℝ) * 3 ≤ ∑ e ∈ net.boundary S, bits (D e) := by
    have hu := (rank_flatten_mono S hr).trans_eq
      (net.rank_resource (D := D) (hD := hd) (K := K) S)
    have he := hS.trans (Nat.cast_le.mpr hu)
    rw [SharedFamily.capacity_copies, hcap, Nat.cast_pow, Nat.cast_ofNat] at he
    have hl := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) he
    have h8 : Real.logb 2 8 = 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_pow]
      norm_num
    rw [Real.logb_mul ht.ne' (by positivity), Real.logb_pow, h8] at hl
    change _ ≤ bits _ at hl
    rwa [bits_prod _ D hd] at hl
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun p : Edge => fun _ =>
    bound_cut {Sum.inl p.1, Sum.inr p.2} (capacity_mixed p.1 p.2) (h p.1 p.2)
  have hlhs :
      (∑ _p : Edge, (Real.logb 2 t + (n : ℝ) * 3)) = 6 * Real.logb 2 t + 18 * (n : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
      Fintype.card_fin]
    ring
  rw [hlhs, mixed_boundary_sum] at hsum
  simp only [Network.cost, net, one_mul]
  linarith only [hsum]

/-- Sharper finite-block norm-only lower bound on K₂,₃ via the six mixed cuts.
Valid over both `ℝ` and `ℂ` and for all `n : ℕ` (including `n = 0`). -/
theorem norm_lower_mixed {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 1)
    (hs : ((target.copies n).tensor K).coeff = Z + R)
    (he : (target.copies n).frobeniusK R ≤
      ε * (target.copies n).frobeniusK ((target.copies n).tensor K).coeff) :
    6 * (n : ℝ) + 2 * Real.logb 2 (1 - ε ^ 2) ≤ net.cost D :=
  finite_of_fraction_mixed hr (by nlinarith) (fun _ _ =>
    (target.copies n).norm_only_rank _ hε hs he)

end Finite

/-- Finite-block two-error cut lower bound on K₂,₃ via the refined real
rank estimate on the three singleton B-cuts. Includes the empty block `n = 0`. -/
theorem two_error_lower {D : Edge → ℕ} {hd : ∀ e, 0 < D e}
    {n b q : ℕ} {ε : ℝ} {Z A E : (target.copies n).ArrayAt}
    (hr : Restricts ((target.copies n).arrayTensor Z) (net.resource ℝ D hd))
    (ha : (target.copies n).Approx Z A E b q ε)
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1) :
    6 * (n : ℝ) +
        3 * Real.logb 2 ((1 - ε ^ 2) * ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q : ℝ) + (b : ℝ))) ≤
      net.cost D := by
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith
  have h2 : 0 < (q : ℝ) - Real.logb 2 (1 + ε) := refined_factor_pos hq hε hε'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : 0 < (1 - ε ^ 2) * ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q : ℝ) + (b : ℝ)) := by
    positivity
  refine finite_of_fraction (K := ℝ) hr ht fun j => ?_
  have href := (target.copies n).approx_rank_refined {.inr j} ha hq hε hε'
  have hmul :
      (1 - ε ^ 2) * ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q : ℝ) + (b : ℝ)) *
          ((target.copies n).capacity {.inr j} : ℝ) =
        (1 - ε ^ 2) * ((target.copies n).capacity {.inr j} : ℝ) *
          ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q : ℝ) + (b : ℝ)) := by ring
  rw [hmul]
  exact href

/-- Sharper finite-block two-error cut lower bound on K₂,₃ via the refined real
rank estimate on the six mixed cuts `{.inl i, .inr j}`. Includes `n = 0`. -/
theorem two_error_lower_mixed {D : Edge → ℕ} {hd : ∀ e, 0 < D e}
    {n b q : ℕ} {ε : ℝ} {Z A E : (target.copies n).ArrayAt}
    (hr : Restricts ((target.copies n).arrayTensor Z) (net.resource ℝ D hd))
    (ha : (target.copies n).Approx Z A E b q ε)
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1) :
    6 * (n : ℝ) +
        2 * Real.logb 2 ((1 - ε ^ 2) * ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q : ℝ) + (b : ℝ))) ≤
      net.cost D := by
  have h1 : 0 < 1 - ε ^ 2 := by nlinarith
  have h2 : 0 < (q : ℝ) - Real.logb 2 (1 + ε) := refined_factor_pos hq hε hε'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have ht : 0 < (1 - ε ^ 2) * ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q : ℝ) + (b : ℝ)) := by
    positivity
  refine finite_of_fraction_mixed (K := ℝ) hr ht fun i j => ?_
  have href := (target.copies n).approx_rank_refined {Sum.inl i, Sum.inr j} ha hq hε hε'
  have hmul :
      (1 - ε ^ 2) * ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q : ℝ) + (b : ℝ)) *
          ((target.copies n).capacity {Sum.inl i, Sum.inr j} : ℝ) =
        (1 - ε ^ 2) * ((target.copies n).capacity {Sum.inl i, Sum.inr j} : ℝ) *
          ((q : ℝ) - Real.logb 2 (1 + ε)) / ((q : ℝ) + (b : ℝ)) := by ring
  rw [hmul]
  exact href

/-- Nonzero Frobenius error does not logically forbid an integer lift on K₂,₃:
for any `0 < δ` (in particular `0 < δ < 1`), scaling `Y_n` by `1 - δ` gives
`E = δ • Y_n` with `‖E‖_F = δ ‖Y_n‖_F > 0`, yet any resource realizing `Y_n`
also realizes `Z = (1 - δ) • Y_n` and admits a `Lift` for `Y_n`. -/
theorem nonzero_error_with_lift {D : Edge → ℕ} {hd : ∀ e, 0 < D e}
    {n : ℕ} (hr : Restricts ((target.copies n).tensor ℝ) (net.resource ℝ D hd))
    {δ : ℝ} (hδ : 0 < δ) :
    let Z : (target.copies n).ArrayAt := fun x => (1 - δ) * ((target.copies n).tensor ℝ).coeff x
    let A : (target.copies n).ArrayAt := 0
    let E : (target.copies n).ArrayAt := fun x => δ * ((target.copies n).tensor ℝ).coeff x
    ((target.copies n).tensor ℝ).coeff = Z + A + E ∧
      (target.copies n).frobenius E =
        δ * (target.copies n).frobenius ((target.copies n).tensor ℝ).coeff ∧
      0 < (target.copies n).frobenius E ∧
      E ≠ 0 ∧
      Restricts ((target.copies n).arrayTensor Z) (net.resource ℝ D hd) ∧
      Lift (SiteTensor.ofRaw ((target.copies n).tensor (ZMod 2)))
        (SiteTensor.ofRaw (net.resource ℝ D hd)) :=
  (target.copies n).nonzero_error_with_lift hr hδ

section Rates

variable {D : ℕ → Edge → ℕ} {hd : ∀ n e, 0 < D n e}

theorem norm_rate {Z R : target.Sequence} {ε : ℝ}
    (hr : ∀ᶠ n in atTop, Restricts ((target.copies n).arrayTensor (Z n))
      (net.resource ℝ (D n) (hd n)))
    (hε : 0 ≤ ε) (hε' : ε < 1)
    (hs : ∀ᶠ n in atTop, ((target.copies n).tensor ℝ).coeff = Z n + R n)
    (he : ∀ᶠ n in atTop, (target.copies n).frobenius (R n) ≤
      ε * (target.copies n).frobenius ((target.copies n).tensor ℝ).coeff)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, 6 - δ ≤ net.cost (D n) / n := by
  simpa only [cutBound] using
    net.norm_only_cost_rate (F := target) (Z := Z) (R := R) hr hε hε' hs
      (by simpa only [SharedFamily.frobeniusK, SharedFamily.frobenius, Real.norm_eq_abs,
        sq_abs] using he) δ hδ

variable {Z A R : target.Sequence} {b q : ℕ → ℕ} {ε : ℕ → ℝ}
  (h : target.StableApprox Z A R b q ε)
  (hr : ∀ᶠ n in atTop, Restricts ((target.copies n).arrayTensor (Z n))
    (net.resource ℝ (D n) (hd n)))

include h hr

theorem stable_rate
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, 6 - δ ≤ net.cost (D n) / n := by
  simpa only [cutBound] using net.stable_cost_rate h hb hr δ hδ

theorem stable_rate_of_ratio {β : ℝ}
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 β))
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, 6 - δ ≤ net.cost (D n) / n := by
  simpa only [cutBound] using net.stable_cost_rate_of_ratio h hr hb δ hδ

end Rates

theorem arithmetic_bounds : 6 ≤ net.arithmeticCost target ∧
    net.arithmeticCost target ≤ 2 * Real.sqrt 10 := by
  obtain ⟨hl, hu⟩ := net.arithmetic_bounds target
  rw [cutBound] at hl
  rw [net.asymptoticCost_eq_spectralCost _ (target.nonzero ℝ)] at hu
  exact ⟨hl, hu.trans (csInf_le (net.spectralPrices_bddBelow _) (uniform_mem ℝ))⟩

open BookLoss

/-- The entropy comparison uses unscaled prices. Divide by the common
wire length only after bounding the selector and taking the limit. -/
private theorem rate_of_book_estimate {b q : ℕ → ℕ} {ε : ℕ → ℝ} {ρ : ℝ}
    {D : ℕ → Edge → ℕ}
    (hρ : ρ < 1) (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ ρ)
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop,
      let t := retained b q n
      let u := errorFraction ε b q n
      u < 1 → t * (1 - u) * (n * (20 * (n : ℝ)) -
        ((n - 1 : ℝ) * (20 * n) + Real.sqrt 10 * net.cost (D n) + 11 * Real.logb 2 n))
        ≤ 11 * entropyBits t u)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, 2 * Real.sqrt 10 - δ ≤ net.cost (D n) / n := by
  have hs : 0 < Real.sqrt 10 := by positivity
  have hrate := rate_of_entropy_bound (w := 20) (Δ := 11)
    (cost := fun n => Real.sqrt 10 * net.cost (D n)) hρ hε hb (by
      filter_upwards [hf] with n hn
      dsimp only at hn ⊢
      intro hu
      convert hn hu using 2
      ring) (Real.sqrt 10 * δ) (by positivity)
  filter_upwards [hrate] with n hn
  apply (mul_le_mul_iff_right₀ hs).mp
  have he : Real.sqrt 10 * (2 * Real.sqrt 10) = 20 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  rwa [mul_sub, he, ← mul_div_assoc]

/-- Conditional norm-only result. The finite hypothesis concerns arbitrary
arrays, with no dyadic lattice and no assumption about a generating network. -/
theorem norm_rate_of_entropy_bound
    (hfinite : ∀ n k : ℕ, 0 < n → 0 < k →
      let F := (target.copies n).copies k
      ∀ (Y E : F.ArrayAt) (η : ℝ), 0 ≤ η → η < 1 → F.idealArray = Y + E →
      F.frobenius E ≤ η * F.frobenius F.idealArray →
      ∀ M : ℝ, (∀ P : SpectralPlacementPrices ℝ (Book ℝ), P.price (F.arrayTensor Y) place ≤ M) →
      let u := Real.logb 2 (1 + 3 * η)
      u < 1 → (1 - u) * (k * (20 * (n : ℝ)) - M) ≤ 11 * entropyBits 1 u)
    {D : ℕ → Edge → ℕ} {hd : ∀ n e, 0 < D n e} {Z R : target.Sequence} {ε : ℝ}
    (hr : ∀ᶠ n in atTop, Restricts ((target.copies n).arrayTensor (Z n))
      (net.resource ℝ (D n) (hd n)))
    (hε : 0 ≤ ε) (hε' : ε < 1)
    (hs : ∀ᶠ n in atTop, (target.copies n).idealArray = Z n + R n)
    (he : ∀ᶠ n in atTop, (target.copies n).frobenius (R n) ≤
      ε * (target.copies n).frobenius (target.copies n).idealArray)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 2 * Real.sqrt 10 - δ ≤ net.cost (D n) / n := by
  refine rate_of_book_estimate (b := 0) (q := fun _ => 1) (ε := fun _ => ε) hε'
    (Eventually.of_forall fun _ => ⟨hε, le_rfl⟩) (by simp) ?_ δ hδ
  filter_upwards [hr, hs, he, eventually_gt_atTop 0] with n hr' hs' he' hn
  let F := target.copies n
  have eq : (F.copies n).idealArray = F.arrayPower n F.idealArray := funext (F.copies_coeff n)
  have h := hfinite n n hn hn _ _ (ε ^ n) (pow_nonneg hε n)
    (pow_lt_one₀ hε hε' hn.ne') (eq.trans (sub_add_cancel _ _).symm)
    (F.amplify_norm he' n) _ (fun P => amplified_price P hn hr' hs')
  simpa [retained, errorFraction] using h

/-- Conditional double-error result. The hypothesis is the finite entropy
inequality on a book, before amplification. No arithmetic bound is assumed
for the local matrices. -/
theorem arithmetic_eq_of_entropy_bound
    (hfinite : ∀ n k : ℕ, 0 < n → 0 < k →
      let F := (target.copies n).copies k
      ∀ (Y A E : F.ArrayAt) (b q : ℕ) (η : ℝ),
      F.Approx Y A E b q η → 1 ≤ q → 0 ≤ η → η < 1 →
      ∀ M : ℝ, (∀ P : SpectralPlacementPrices ℝ (Book ℝ), P.price (F.arrayTensor Y) place ≤ M) →
      let t := (1 + (b : ℝ) / q)⁻¹
      let u := Real.logb 2 (1 + 3 * η) / t
      u < 1 → t * (1 - u) * (k * (20 * (n : ℝ)) - M) ≤ 11 * entropyBits t u) :
    net.arithmeticCost target = 2 * Real.sqrt 10 := by
  refine le_antisymm arithmetic_bounds.2 (le_csInf
    ((net.blockPrices_nonempty _).mono (net.block_to_arithmetic target)) ?_)
  rintro r ⟨Z, A, R, b, q, ε, h, hb, D, hd, hr, hu⟩
  have hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ 1/2 := by
    filter_upwards [h.small.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))]
      with n hn
    exact ⟨(h.range n).1, hn.le⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hl := rate_of_book_estimate (D := D) (by norm_num) hε hb (by
    filter_upwards [h.approximation, hr, eventually_gt_atTop 0] with n ha hr' hn
    let F := target.copies n
    have hw : F.idealArray - A n = Z n + R n := by
      have hs : F.idealArray = Z n + A n + R n := ha.decomp
      rw [hs]
      abel
    have hu' := hfinite n n hn hn _ _ _ _ _ _ (ha.amplify n) (h.precision n)
      (pow_nonneg (h.range n).1 n) (pow_lt_one₀ (h.range n).1 (h.range n).2 hn.ne')
      _ (fun P => amplified_price P hn hr' hw)
    simpa only [retained, errorFraction, Nat.cast_mul, mul_div_assoc] using hu')
    (δ / 2) (half_pos hδ)
  obtain ⟨n, hlo, hhi⟩ := (hl.and (hu _ (half_pos hδ))).exists
  linarith only [hlo, hhi]

#print axioms divisible_lower
#print axioms norm_lower
#print axioms norm_lower_mixed
#print axioms two_error_lower
#print axioms two_error_lower_mixed
#print axioms nonzero_error_with_lift
#print axioms norm_rate
#print axioms stable_rate
#print axioms stable_rate_of_ratio
#print axioms arithmetic_bounds
#print axioms norm_rate_of_entropy_bound
#print axioms arithmetic_eq_of_entropy_bound

end NATG.K23
