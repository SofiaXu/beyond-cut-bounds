import NetworkArithmeticTensorGeometry.K23

/-! # Asymmetric weighted K₂,₃ demand cost and phase-transition bounds

We study unit `K₂,₃` where the two-site demand `ab` carries weight `α ≥ 0`
(alphabet `k ≥ 1`, `α = log₂ k`) and each of the three triangle demands
`uv, vw, wu` carries weight `β ≥ 0` (alphabet `m ≥ 1`, `β = log₂ m`),
with relative ratio `λ = α / β`.

Main results:
1. For `β ≥ 0` and `8 α² ≤ 9 β²` (i.e. `0 ≤ λ ≤ 3 / √8`), every pseudometric
   space with CAT(0) segments satisfies the weighted five-point inequality
   `3 (α d(a,b) + β (d(u,v) + d(v,w) + d(w,u))) ≤ √(9 β² + α²) · W`,
   together with a quantitative imbalance bound `(√(9 β² + α²) - 3 α) Δ_max² ≤ d(a,b) · slack`.
2. Matching 3-page book single-price certificates (`α, β > 0`) and singleton-cut
   bounds (`α = 0`) yield the exact asymptotic and spectral cost
   `C_∞ = C_sp = 2 √(α² + 9 β²)` over every field `K` whenever `8 α² ≤ 9 β²`,
   with strict separation `L_N < C_∞ < U` whenever `k > 1, m > 1, 8 (bits k)² ≤ 9 (bits m)²`.
3. For all `k, m ≥ 1`, the exact cut relaxation equals `max (6 bits m) (4 bits m + 2 bits k)`
   and the exact routing cost equals `6 bits m + 2 bits k`.
4. For every `λ > 5 / 4` (`1 < m` and `5 β < 4 α`), both the weighted CAT(0) inequality
   and the formula `2 √(α² + 9 β²)` strictly fail: a 1-dimensional mixed-cut
   configuration on `ℝ` violates `3 (λ D + S) ≤ √(9 + λ²) W`, and the mixed-cut
   lower bound `4 β + 2 α` strictly exceeds `2 √(α² + 9 β²)`.
-/

noncomputable section

namespace NATG.K23

open OAI.Computability.VPVNP.SpectralGeometry
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped NNReal

private theorem three_alpha_le_sqrt {α β : ℝ} (hlam : 8 * α ^ 2 ≤ 9 * β ^ 2) :
    3 * α ≤ Real.sqrt (9 * β ^ 2 + α ^ 2) := by
  have hnn : 0 ≤ 9 * β ^ 2 + α ^ 2 := by positivity
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hnn]
  nlinarith only [hlam]

section WeightedSegments

variable {X : Type*} [PseudoMetricSpace X] (h : HasCATZeroSegments X)

include h

/-- Weighted CAT(0) segment estimate using Cauchy-Schwarz vector `(3 β, α)`. -/
private theorem weighted_segment_bound (α β : ℝ) (a b : X) (t : ℝ) (ht : |t| ≤ 1) :
    ∃ z : X, ∀ x : X, (dist a x - dist b x) ^ 2 ≤ (dist a b * t) ^ 2 →
      6 * β * dist x z + α * dist a b * (1 - t ^ 2) ≤
        Real.sqrt (9 * β ^ 2 + α ^ 2) * ((1 - t) * dist a x + (1 + t) * dist b x) := by
  obtain ⟨hl, hr⟩ := abs_le.mp ht
  have hm : 0 ≤ 1 - t := by linarith
  have hp : 0 ≤ 1 + t := by linarith
  obtain ⟨z, hz⟩ := h a b ((1 + t) / 2) (by linarith) (by linarith)
  refine ⟨z, fun x hx => ?_⟩
  have hc := hz x
  rw [dist_comm x a, dist_comm x b] at hc
  have ht' : 0 ≤ 1 - t ^ 2 := by linarith only [mul_nonneg hm hp]
  have hd : 0 ≤ (1 - t) * dist a x + (1 + t) * dist b x :=
    add_nonneg (mul_nonneg hm dist_nonneg) (mul_nonneg hp dist_nonneg)
  have hsq_nonneg : 0 ≤ 9 * β ^ 2 + α ^ 2 := by positivity
  have hcore : 4 * dist x z ^ 2 + dist a b ^ 2 * (1 - t ^ 2) ^ 2 ≤
      ((1 - t) * dist a x + (1 + t) * dist b x) ^ 2 := by
    have hxt := mul_le_mul_of_nonneg_right hx ht'
    nlinarith only [hc, hxt]
  have hmul := mul_le_mul_of_nonneg_left hcore hsq_nonneg
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hd)
  rw [mul_pow, Real.sq_sqrt hsq_nonneg]
  have hcs : (6 * β * dist x z + α * dist a b * (1 - t ^ 2)) ^ 2 ≤
      (9 * β ^ 2 + α ^ 2) * (4 * dist x z ^ 2 + dist a b ^ 2 * (1 - t ^ 2) ^ 2) := by
    have hrem : 0 ≤ (2 * α * dist x z - 3 * β * (dist a b * (1 - t ^ 2))) ^ 2 := sq_nonneg _
    nlinarith only [hrem]
  exact hcs.trans hmul

/-- Core weighted two-point CAT(0) bound when `u` has the largest absolute
imbalance `|dist a u - dist b u|`. -/
private theorem weighted_five_point_first_slack_homog {α β : ℝ} (hβ : 0 ≤ β)
    (hlam : 8 * α ^ 2 ≤ 9 * β ^ 2) (a b u v w : X)
    (hv : (dist a v - dist b v) ^ 2 ≤ (dist a u - dist b u) ^ 2)
    (hw : (dist a w - dist b w) ^ 2 ≤ (dist a u - dist b u) ^ 2) :
    3 * (α * dist a b + β * (dist u v + dist v w + dist w u)) ≤
      Real.sqrt (9 * β ^ 2 + α ^ 2) *
        (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) ∧
    (Real.sqrt (9 * β ^ 2 + α ^ 2) - 3 * α) * (dist a u - dist b u) ^ 2 ≤
      dist a b *
        (Real.sqrt (9 * β ^ 2 + α ^ 2) *
          (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (α * dist a b + β * (dist u v + dist v w + dist w u))) := by
  obtain ⟨t, he, ht⟩ : ∃ t : ℝ, dist a b * t = dist a u - dist b u ∧ |t| ≤ 1 := by
    have hd := abs_dist_sub_le a b u
    rcases dist_nonneg (x := a) (y := b) |>.eq_or_lt with hab | hab
    · rw [← hab] at hd
      exact ⟨0, by rw [mul_zero, abs_nonpos_iff.mp hd], by norm_num⟩
    · refine ⟨(dist a u - dist b u) / dist a b, mul_div_cancel₀ _ hab.ne', ?_⟩
      rw [abs_div, abs_of_pos hab, div_le_iff₀ hab, one_mul]
      exact hd
  obtain ⟨p, hp⟩ := weighted_segment_bound h α β a b t ht
  obtain ⟨q, hq⟩ := weighted_segment_bound h α β a b (-t) (by rwa [abs_neg])
  rw [he] at hp
  simp only [mul_neg, neg_sq, he] at hq
  have htu := mul_le_mul_of_nonneg_left (dist_triangle_right u v p) hβ
  have htv := mul_le_mul_of_nonneg_left (dist_triangle_right v w q) hβ
  have htw := mul_le_mul_of_nonneg_left (dist_triangle_right w u p) hβ
  have hraw :
      (Real.sqrt (9 * β ^ 2 + α ^ 2) - 3 * α) * (dist a b * t ^ 2) ≤
        Real.sqrt (9 * β ^ 2 + α ^ 2) *
          (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (α * dist a b + β * (dist u v + dist v w + dist w u)) := by
    have hmul : 2 * Real.sqrt (9 * β ^ 2 + α ^ 2) * t * (dist a u - dist b u) =
        2 * Real.sqrt (9 * β ^ 2 + α ^ 2) * (dist a b * t ^ 2) := by
      rw [← he]; ring
    linarith only [hp u le_rfl, hp v hv, hp w hw, hq v hv, hq w hw, hmul, htu, htv, htw]
  have hs : 0 ≤ Real.sqrt (9 * β ^ 2 + α ^ 2) - 3 * α :=
    sub_nonneg.mpr (three_alpha_le_sqrt hlam)
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (Real.sqrt (9 * β ^ 2 + α ^ 2) - 3 * α) * (dist a b * t ^ 2) :=
      mul_nonneg hs (mul_nonneg dist_nonneg (sq_nonneg t))
    linarith only [hraw, hnn]
  · have hmul := mul_le_mul_of_nonneg_left hraw (dist_nonneg (x := a) (y := b))
    have hsq : dist a b * ((Real.sqrt (9 * β ^ 2 + α ^ 2) - 3 * α) * (dist a b * t ^ 2)) =
        (Real.sqrt (9 * β ^ 2 + α ^ 2) - 3 * α) * (dist a u - dist b u) ^ 2 := by
      rw [← he]; ring
    linarith only [hmul, hsq]

/-- Homogeneous weighted five-point inequality in any pseudometric space with
CAT(0) segments, valid for all `β ≥ 0` and `8 α² ≤ 9 β²` (including `α = 0` or `β = 0`). -/
theorem weighted_five_point_homog {α β : ℝ} (hβ : 0 ≤ β) (hlam : 8 * α ^ 2 ≤ 9 * β ^ 2)
    (a b u v w : X) :
    3 * (α * dist a b + β * (dist u v + dist v w + dist w u)) ≤
      Real.sqrt (9 * β ^ 2 + α ^ 2) *
        (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) := by
  rcases le_total ((dist a v - dist b v) ^ 2) ((dist a u - dist b u) ^ 2) with hv | hu
  · rcases le_total ((dist a w - dist b w) ^ 2) ((dist a u - dist b u) ^ 2) with hw | hu
    · exact (weighted_five_point_first_slack_homog h hβ hlam a b u v w hv hw).1
    · linarith only [(weighted_five_point_first_slack_homog h hβ hlam a b w u v hu (hv.trans hu)).1]
  · rcases le_total ((dist a w - dist b w) ^ 2) ((dist a v - dist b v) ^ 2) with hw | hv
    · linarith only [(weighted_five_point_first_slack_homog h hβ hlam a b v w u hw hu).1]
    · linarith only [(weighted_five_point_first_slack_homog h hβ hlam a b w u v (hu.trans hv) hv).1]

/-- Quantitative weighted imbalance stability bound in division-free form. -/
theorem weighted_five_point_quantitative_homog {α β : ℝ} (hβ : 0 ≤ β)
    (hlam : 8 * α ^ 2 ≤ 9 * β ^ 2) (a b u v w : X) :
    (Real.sqrt (9 * β ^ 2 + α ^ 2) - 3 * α) *
        (max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|)) ^ 2 ≤
      dist a b *
        (Real.sqrt (9 * β ^ 2 + α ^ 2) *
          (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (α * dist a b + β * (dist u v + dist v w + dist w u))) := by
  have hsq_iff (x y : ℝ) : |x| ≤ |y| ↔ x ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs x, ← sq_abs y]
    exact (sq_le_sq₀ (abs_nonneg x) (abs_nonneg y)).symm
  rcases le_total |dist a v - dist b v| |dist a u - dist b u| with hvu | huv
  · rcases le_total |dist a w - dist b w| |dist a u - dist b u| with hwu | huw
    · have hmax : max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|) =
          |dist a u - dist b u| := max_eq_left (max_le hvu hwu)
      rw [hmax, sq_abs]
      exact (weighted_five_point_first_slack_homog h hβ hlam a b u v w
        ((hsq_iff _ _).mp hvu) ((hsq_iff _ _).mp hwu)).2
    · have hmax : max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|) =
          |dist a w - dist b w| := by
        rw [max_eq_right (hvu.trans huw), max_eq_right huw]
      rw [hmax, sq_abs]
      have h1 := (weighted_five_point_first_slack_homog h hβ hlam a b w u v
        ((hsq_iff _ _).mp huw) ((hsq_iff _ _).mp (hvu.trans huw))).2
      have hS : dist w u + dist u v + dist v w = dist u v + dist v w + dist w u := by ring
      have hW : dist a w + dist a u + dist a v + dist b w + dist b u + dist b v =
          dist a u + dist a v + dist a w + dist b u + dist b v + dist b w := by ring
      rwa [hS, hW] at h1
  · rcases le_total |dist a w - dist b w| |dist a v - dist b v| with hwv | hvw
    · have hmax : max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|) =
          |dist a v - dist b v| := by
        rw [max_eq_left hwv, max_eq_right huv]
      rw [hmax, sq_abs]
      have h1 := (weighted_five_point_first_slack_homog h hβ hlam a b v w u
        ((hsq_iff _ _).mp hwv) ((hsq_iff _ _).mp huv)).2
      have hS : dist v w + dist w u + dist u v = dist u v + dist v w + dist w u := by ring
      have hW : dist a v + dist a w + dist a u + dist b v + dist b w + dist b u =
          dist a u + dist a v + dist a w + dist b u + dist b v + dist b w := by ring
      rwa [hS, hW] at h1
    · have hmax : max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|) =
          |dist a w - dist b w| := by
        rw [max_eq_right hvw, max_eq_right (huv.trans hvw)]
      rw [hmax, sq_abs]
      have h1 := (weighted_five_point_first_slack_homog h hβ hlam a b w u v
        ((hsq_iff _ _).mp (huv.trans hvw)) ((hsq_iff _ _).mp hvw)).2
      have hS : dist w u + dist u v + dist v w = dist u v + dist v w + dist w u := by ring
      have hW : dist a w + dist a u + dist a v + dist b w + dist b u + dist b v =
          dist a u + dist a v + dist a w + dist b u + dist b v + dist b w := by ring
      rwa [hS, hW] at h1

/-- Normalized weighted five-point inequality for `0 ≤ λ ≤ 3 / √8` (`8 λ² ≤ 9`). -/
theorem weighted_five_point_of_segments {lam : ℝ} (_h0 : 0 ≤ lam) (hlam : 8 * lam ^ 2 ≤ 9)
    (a b u v w : X) :
    3 * (lam * dist a b + dist u v + dist v w + dist w u) ≤
      Real.sqrt (9 + lam ^ 2) *
        (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) := by
  have h1 := weighted_five_point_homog h zero_le_one (by linarith only [hlam] : 8 * lam ^ 2 ≤ 9 * 1 ^ 2)
    a b u v w
  simpa only [one_pow, mul_one, one_mul, add_assoc] using h1

/-- Normalized quantitative weighted imbalance stability bound for `0 ≤ λ ≤ 3 / √8`. -/
theorem weighted_five_point_quantitative {lam : ℝ} (_h0 : 0 ≤ lam) (hlam : 8 * lam ^ 2 ≤ 9)
    (a b u v w : X) :
    (Real.sqrt (9 + lam ^ 2) - 3 * lam) *
        (max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|)) ^ 2 ≤
      dist a b *
        (Real.sqrt (9 + lam ^ 2) *
          (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (lam * dist a b + dist u v + dist v w + dist w u)) := by
  have h1 := weighted_five_point_quantitative_homog h zero_le_one
    (by linarith only [hlam] : 8 * lam ^ 2 ≤ 9 * 1 ^ 2) a b u v w
  simpa only [one_pow, mul_one, one_mul, add_assoc] using h1

end WeightedSegments

/-- Explicit 1-dimensional mixed-cut counterexample showing that the inequality
`3 (λ d(a,b) + d(u,v) + d(v,w) + d(w,u)) ≤ √(9 + λ²) W` fails strictly for every
`λ > 5 / 4` (even on the real line `ℝ`, a CAT(0) space). -/
theorem weighted_five_point_fails_of_gt_five_fourths {lam : ℝ} (hlam : (5 : ℝ) / 4 < lam) :
    ∃ a b u v w : ℝ,
      Real.sqrt (9 + lam ^ 2) *
        (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) <
      3 * (lam * dist a b + dist u v + dist v w + dist w u) := by
  refine ⟨0, 1, 0, 0, 1, ?_⟩
  have hpos : 0 < lam + 2 := by linarith
  have hsq : Real.sqrt (9 + lam ^ 2) < lam + 2 := by
    rw [Real.sqrt_lt' hpos]
    nlinarith only [hlam]
  simp only [Real.dist_eq]
  norm_num
  linarith only [hsq]

section WeightedDemand

/-- Asymmetric demand on `K₂,₃`: alphabet size `k` on `ab` and `m` on each of
`uv`, `vw`, `wu`. -/
def weightedTarget (k m : ℕ) (hk : 0 < k) (hm : 0 < m) : SharedFamily Site (Fin 4) where
  support j := {![a, u, v, w] j, ![b, v, w, u] j}
  occupied _ := Finset.insert_nonempty _ _
  dim j := if j = 0 then k else m
  positive j := by split_ifs <;> assumption

private theorem target_crossing_eq (S : Finset Site) :
    target.crossing S =
      Finset.univ.filter (fun j : Fin 4 => ¬ (![a, u, v, w] j ∈ S ↔ ![b, v, w, u] j ∈ S)) := by
  ext j
  simp only [SharedFamily.crossing, Finset.mem_filter, Finset.mem_univ, true_and, Splits,
    target, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
  tauto

private theorem weighted_crossing_eq (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (S : Finset Site) :
    (weightedTarget k m hk hm).crossing S = target.crossing S := by
  ext j
  simp only [SharedFamily.crossing, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem weighted_demand_eq {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (S : Finset Site) :
    (weightedTarget k m hk hm).demand S =
      (if (0 : Fin 4) ∈ target.crossing S then bits k else 0) +
      ((target.crossing S \ {0}).card : ℝ) * bits m := by
  unfold SharedFamily.demand
  rw [weighted_crossing_eq]
  by_cases h0 : (0 : Fin 4) ∈ target.crossing S
  · rw [if_pos h0, ← Finset.add_sum_erase _ _ h0, ← Finset.sdiff_singleton_eq_erase]
    have hrest : ∑ j ∈ target.crossing S \ {0}, bits ((weightedTarget k m hk hm).dim j) =
        ∑ _j ∈ target.crossing S \ {0}, bits m := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := by
        intro heq
        exact (Finset.mem_sdiff.mp hj).2 (by simp [heq])
      simp [weightedTarget, hj0]
    rw [hrest, Finset.sum_const, nsmul_eq_mul]
    simp [weightedTarget]
  · rw [if_neg h0, zero_add, Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem h0]
    have hrest : ∑ j ∈ target.crossing S, bits ((weightedTarget k m hk hm).dim j) =
        ∑ _j ∈ target.crossing S, bits m := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj0 : j ≠ 0 := fun heq => h0 (heq ▸ hj)
      simp [weightedTarget, hj0]
    rw [hrest, Finset.sum_const, nsmul_eq_mul]

private theorem weighted_cut_cases (S : Finset Site) :
    (((0 : Fin 4) ∈ target.crossing S ∧ (target.crossing S \ {0}).card = 0 ∧ 3 ≤ (net.boundary S).card) ∨
     ((0 : Fin 4) ∈ target.crossing S ∧ (target.crossing S \ {0}).card = 2 ∧ 3 ≤ (net.boundary S).card) ∨
     ((0 : Fin 4) ∉ target.crossing S ∧ (target.crossing S \ {0}).card = 2 ∧ 2 ≤ (net.boundary S).card) ∨
     ((0 : Fin 4) ∉ target.crossing S ∧ (target.crossing S \ {0}).card = 0)) := by
  revert S
  simp only [target_crossing_eq]
  decide

private theorem weighted_singleton_demand {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (j : Fin 3) :
    (weightedTarget k m hk hm).demand {.inr j} = 2 * bits m := by
  rw [weighted_demand_eq]
  have h1 : (0 : Fin 4) ∉ target.crossing {.inr j} := by
    revert j; simp only [target_crossing_eq]; decide
  have h2 : (target.crossing {.inr j} \ {0}).card = 2 := by
    revert j; simp only [target_crossing_eq]; decide
  simp [h1, h2]

private theorem weighted_mixed_demand {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (i : Fin 2) (j : Fin 3) :
    (weightedTarget k m hk hm).demand {.inl i, .inr j} = bits k + 2 * bits m := by
  rw [weighted_demand_eq]
  have h1 : (0 : Fin 4) ∈ target.crossing {.inl i, .inr j} := by
    revert i j; simp only [target_crossing_eq]; decide
  have h2 : (target.crossing {.inl i, .inr j} \ {0}).card = 2 := by
    revert i j; simp only [target_crossing_eq]; decide
  simp [h1, h2]

private theorem mixed_cut_edge_count (e : Edge) :
    (Finset.univ.filter fun p : Fin 2 × Fin 3 => e ∈ net.boundary {.inl p.1, .inr p.2}).card = 3 := by
  revert e
  decide

/-- Exact continuous cut-LP relaxation for asymmetric `K₂,₃` demands:
`L_N(k, m) = max (6 bits m) (4 bits m + 2 bits k)`, valid for all `k, m ≥ 1`. -/
theorem weighted_cutBound {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    net.cutBound (fun c => (weightedTarget k m hk hm).demand c.val) =
      max (6 * bits m) (4 * bits m + 2 * bits k) := by
  have hα : 0 ≤ bits k := bits_nonneg hk
  have hβ : 0 ≤ bits m := bits_nonneg hm
  let r : ℝ := max (bits m) ((2 * bits m + bits k) / 3)
  have hr_β : bits m ≤ r := le_max_left _ _
  have hr_mix : (2 * bits m + bits k) / 3 ≤ r := le_max_right _ _
  have hr_nonneg : 0 ≤ r := hβ.trans hr_β
  have hfeas : CutLP.Primal net.cutBoundary
      (fun c => (weightedTarget k m hk hm).demand c.val) (fun _ => r) := by
    refine ⟨fun _ => hr_nonneg, fun c => ?_⟩
    dsimp only
    rw [weighted_demand_eq, Network.cutBoundary, Finset.sum_const, nsmul_eq_mul]
    rcases weighted_cut_cases c.val with ⟨h0, hc, hb⟩ | ⟨h0, hc, hb⟩ | ⟨h0, hc, hb⟩ | ⟨h0, hc⟩
    · have hb' : (3 : ℝ) ≤ (net.boundary c.val).card := by exact_mod_cast hb
      simp only [h0, hc, ite_true, Nat.cast_zero, zero_mul, add_zero]
      nlinarith
    · have hb' : (3 : ℝ) ≤ (net.boundary c.val).card := by exact_mod_cast hb
      simp only [h0, hc, ite_true, Nat.cast_ofNat]
      nlinarith
    · have hb' : (2 : ℝ) ≤ (net.boundary c.val).card := by exact_mod_cast hb
      simp only [h0, hc, ite_false, zero_add, Nat.cast_ofNat]
      nlinarith
    · simp only [h0, hc, ite_false, Nat.cast_zero, zero_mul, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hr_nonneg
  unfold Network.cutBound
  apply IsLeast.csInf_eq
  refine ⟨⟨fun _ => r, hfeas, ?_⟩, ?_⟩
  · simp only [net, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul]
    show (6 : ℝ) * max (bits m) ((2 * bits m + bits k) / 3) =
      max (6 * bits m) (4 * bits m + 2 * bits k)
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6)]
    congr 1; ring
  · rintro _ ⟨x, hx, rfl⟩
    have hsing : 6 * bits m ≤ ∑ e, net.price e * x e := by
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun j : Fin 3 => fun _ =>
        hx.2 ⟨{.inr j}, Finset.singleton_nonempty _, ⟨a, by simp [a]⟩⟩
      simp only [weighted_singleton_demand, Network.cutBoundary, singleton_boundary,
        Finset.sum_pair (show ((0 : Fin 2), _) ≠ (1, _) by simp)] at hsum
      simp only [net, one_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
      norm_num [Finset.sum_add_distrib] at hsum
      linarith
    have hmix : 4 * bits m + 2 * bits k ≤ ∑ e, net.price e * x e := by
      have hcut (p : Fin 2 × Fin 3) :
          bits k + 2 * bits m ≤ ∑ e ∈ net.boundary {.inl p.1, .inr p.2}, x e := by
        rcases p with ⟨i, j⟩
        have hproper : ({.inl i, .inr j} : Finset Site).Nonempty ∧
            ({.inl i, .inr j} : Finset Site)ᶜ.Nonempty := by
          refine ⟨Finset.insert_nonempty _ _, ⟨.inl (1 - i), ?_⟩⟩
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq,
            reduceCtorEq, or_false]
          fin_cases i <;> decide
        simpa [weighted_mixed_demand, Network.cutBoundary] using hx.2 ⟨_, hproper⟩
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun p _ => hcut p
      have hswap :
          ∑ p : Fin 2 × Fin 3, ∑ e ∈ net.boundary {.inl p.1, .inr p.2}, x e =
            3 * ∑ e : Edge, x e := by
        calc
          ∑ p : Fin 2 × Fin 3, ∑ e ∈ net.boundary {.inl p.1, .inr p.2}, x e
              = ∑ p : Fin 2 × Fin 3, ∑ e : Edge,
                  if e ∈ net.boundary {.inl p.1, .inr p.2} then x e else 0 := by
                simp only [Finset.sum_ite_mem, Finset.univ_inter]
          _ = ∑ e : Edge, ∑ p : Fin 2 × Fin 3,
                if e ∈ net.boundary {.inl p.1, .inr p.2} then x e else 0 := Finset.sum_comm
          _ = ∑ e : Edge, (3 : ℝ) * x e := by
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [← Finset.sum_filter, Finset.sum_const, mixed_cut_edge_count e, nsmul_eq_mul]
                norm_num
          _ = 3 * ∑ e : Edge, x e := by rw [Finset.mul_sum]
      rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul] at hsum
      simp only [net, one_mul]
      norm_num at hsum
      linarith
    exact max_le hsing hmix

/-- Exact single-shot routing cost on unit `K₂,₃`: `6 bits m + 2 bits k`. -/
theorem weighted_routingCost {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    net.routingCost (weightedTarget k m hk hm) = 6 * bits m + 2 * bits k := by
  have hroute (j : Fin 4) : net.steiner net.price ((weightedTarget k m hk hm).support j) = 2 := by
    have hsup : (weightedTarget k m hk hm).support j = target.support j := rfl
    rw [hsup]
    have hr := routingCost
    unfold Network.routingCost at hr
    have hle (j' : Fin 4) : net.steiner net.price (target.support j') ≤ 2 := by
      have cross (i : Fin 2) (l : Fin 3) : net.dist (.inl i) (.inr l) ≤ 1 :=
        net.dist_le_length (i, l)
      have pair_le (x y z : Site) (hx : net.dist x z ≤ 1) (hy : net.dist y z ≤ 1) :
          net.steiner net.price {x, y} ≤ 2 := by
        rw [show net.price = net.length from rfl, net.steiner_pair]
        linarith only [net.dist_triangle x z y, net.dist_comm z y, hx, hy]
      fin_cases j'
      · exact pair_le a b u (cross 0 0) (cross 1 0)
      · exact pair_le u v a (by rw [net.dist_comm]; exact cross 0 0)
          (by rw [net.dist_comm]; exact cross 0 1)
      · exact pair_le v w a (by rw [net.dist_comm]; exact cross 0 1)
          (by rw [net.dist_comm]; exact cross 0 2)
      · exact pair_le w u a (by rw [net.dist_comm]; exact cross 0 2)
          (by rw [net.dist_comm]; exact cross 0 0)
    have hsum : net.steiner net.price (target.support 0) +
        net.steiner net.price (target.support 1) +
        net.steiner net.price (target.support 2) +
        net.steiner net.price (target.support 3) = 8 := by
      have hb (j' : Fin 4) : bits (target.dim j') = 1 := by norm_num [target, bits]
      have h8 : ∑ j' : Fin 4, net.steiner net.price (target.support j') = 8 := by
        simpa [hb] using hr
      simpa [Fin.sum_univ_four] using h8
    have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
    fin_cases j
    · show net.steiner net.price (target.support 0) = 2; linarith only [hsum, h0, h1, h2, h3]
    · show net.steiner net.price (target.support 1) = 2; linarith only [hsum, h0, h1, h2, h3]
    · show net.steiner net.price (target.support 2) = 2; linarith only [hsum, h0, h1, h2, h3]
    · show net.steiner net.price (target.support 3) = 2; linarith only [hsum, h0, h1, h2, h3]
  rw [Network.routingCost]
  simp_rw [hroute]
  simp only [Fin.sum_univ_four, weightedTarget]
  norm_num
  ring

theorem price_weightedTarget (K : Type) [Field K] (φ : SpectralPoint Site K) (c : ℝ)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    rawLogPrice φ c ((weightedTarget k m hk hm).tensor K) =
      bits k * φ.diversity c {a, b} +
      bits m * (φ.diversity c {u, v} + φ.diversity c {v, w} + φ.diversity c {w, u}) := by
  rw [φ.price_shared]
  simp only [weightedTarget, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  norm_num
  ring

/-- Uniform rate vector `√(9 (bits m)² + (bits k)²) / 3` on all six links is
spectrally feasible whenever `8 (bits k)² ≤ 9 (bits m)²`. -/
theorem weighted_uniform_feasible (K : Type) [Field K] {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hlam : 8 * bits k ^ 2 ≤ 9 * bits m ^ 2) :
    net.SpectralFeasible ((weightedTarget k m hk hm).tensor K)
      (fun _ => Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) / 3) := by
  refine ⟨fun _ => by positivity, fun φ => ?_⟩
  obtain ⟨X, _, _, f, hf, h⟩ := φ.catZero_realization
  have hi := weighted_five_point_homog h (bits_nonneg hm) hlam (f a) (f b) (f u) (f v) (f w)
  simp only [hf] at hi
  rw [price_weightedTarget, ← Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Network.wirePrice, net]
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num), mul_comm _ (3 : ℝ),
    mul_comm _ (Real.sqrt (9 * bits m ^ 2 + bits k ^ 2))]
  simp only [add_assoc] at hi ⊢
  exact hi

theorem weighted_uniform_cost (k m : ℕ) :
    ∑ e, net.price e * (Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) / 3) =
      2 * Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) := by
  simp [net, Edge]
  ring

theorem weighted_uniform_mem (K : Type) [Field K] {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hlam : 8 * bits k ^ 2 ≤ 9 * bits m ^ 2) :
    2 * Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) ∈
      net.spectralPrices ((weightedTarget k m hk hm).tensor K) :=
  ⟨_, weighted_uniform_feasible K hk hm hlam, weighted_uniform_cost k m⟩

private def tipHeight (β : ℝ) (hβ : 0 ≤ β) : Fin 3 → ℝ≥0 :=
  fun _ => ⟨3 * β, by linarith⟩

/-- Three-page book placement matched to weights `(α, β)`: spine endpoints at
`± α` and three tips at height `3 β` on distinct pages. -/
def weightedPlace (α β : ℝ) (hβ : 0 ≤ β) : Site → Book ℝ
  | .inl i => bookSpine (if i = 0 then -α else α)
  | .inr j => bookTip (tipHeight β hβ) j

theorem weighted_cross_dist {α β : ℝ} (hβ : 0 ≤ β) (i : Fin 2) (j : Fin 3) :
    dist (weightedPlace α β hβ (.inl i)) (weightedPlace α β hβ (.inr j)) =
      Real.sqrt (9 * β ^ 2 + α ^ 2) := by
  have h3β : 0 ≤ 3 * β := by linarith
  have htip : (tipHeight β hβ j : ℝ) = 3 * β := rfl
  fin_cases i <;> by_cases hj : 0 = j <;>
    simp only [weightedPlace, bookSpine, bookTip, book_dist, hj, ↓reduceIte,
      Fin.isValue, NNReal.coe_zero, htip,
      zero_sub, zero_add, abs_neg, abs_of_nonneg h3β, Real.dist_eq, sub_zero, sq_abs]
  all_goals congr 1; split_ifs <;> ring

theorem weighted_base_dist {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    dist (weightedPlace α β hβ a) (weightedPlace α β hβ b) = 2 * α := by
  simp only [weightedPlace, bookSpine, book_dist, ↓reduceIte, Fin.isValue, Fin.reduceEq,
    NNReal.coe_zero, sub_self, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Real.dist_eq]
  rw [show -α - α = -(2 * α) by ring, abs_neg, abs_of_nonneg (by linarith),
    Real.sqrt_sq (by linarith)]

theorem weighted_tip_dist {α β : ℝ} (hβ : 0 ≤ β) {i j : Fin 3} (h : i ≠ j) :
    dist (weightedPlace α β hβ (.inr i)) (weightedPlace α β hβ (.inr j)) = 6 * β := by
  rw [weightedPlace, weightedPlace, bookTip_dist (tipHeight β hβ) h]
  change 3 * β + 3 * β = 6 * β
  ring

theorem weightedPlace_injective {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Function.Injective (weightedPlace α β hβ.le) := by
  have hcross (i : Fin 2) (j : Fin 3) :
      weightedPlace α β hβ.le (.inl i) ≠ weightedPlace α β hβ.le (.inr j) :=
    dist_pos.mp (by rw [weighted_cross_dist]; positivity)
  have hbase : weightedPlace α β hβ.le a ≠ weightedPlace α β hβ.le b :=
    dist_pos.mp (by rw [weighted_base_dist hα.le hβ.le]; positivity)
  rintro (i | i) (j | j) h
  · fin_cases i <;> fin_cases j
    · rfl
    · exact (hbase h).elim
    · exact (hbase h.symm).elim
    · rfl
  · exact (hcross _ _ h).elim
  · exact (hcross _ _ h.symm).elim
  · by_cases hij : i = j
    · rw [hij]
    · have he := weighted_tip_dist (α := α) hβ.le hij
      rw [h, dist_self] at he
      linarith

/-- Single-price book certificate saturating all six wire budgets when `k > 1`
and `m > 1` (so both `bits k > 0` and `bits m > 0`). -/
theorem weighted_certificate_of_book {K : Type} [Field K]
    (P : SpectralPlacementPrices K (Book ℝ))
    {k m : ℕ} (hk : 1 < k) (hm : 1 < m) :
    ∃ φ : SpectralPoint Site K, ∃ c : ℝ, 0 ≤ c ∧
      (∀ e, φ.diversity c {net.left e, net.right e} = 1) ∧
      rawLogPrice φ c ((weightedTarget k m (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hm)).tensor K) =
        2 * Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) := by
  have hα : 0 < bits k := Real.logb_pos (by norm_num) (by exact_mod_cast hk)
  have hβ : 0 < bits m := Real.logb_pos (by norm_num) (by exact_mod_cast hm)
  let s := Real.sqrt (9 * bits m ^ 2 + bits k ^ 2)
  have hs_pos : 0 < s := by unfold s; positivity
  have hs_sq : s ^ 2 = 9 * bits m ^ 2 + bits k ^ 2 := Real.sq_sqrt (by positivity)
  obtain ⟨φ, c, hc, hp⟩ :=
    placement_pair_prices P ⟨weightedPlace (bits k) (bits m) hβ.le, weightedPlace_injective hα hβ⟩
  change ∀ i j, φ.diversity c {i, j} =
    dist (weightedPlace (bits k) (bits m) hβ.le i) (weightedPlace (bits k) (bits m) hβ.le j) at hp
  have scale (S : Finset Site) : φ.diversity (c / s) S = φ.diversity c S / s := by
    unfold SpectralPoint.diversity maskDiagonalPrice rawLogPrice
    ring
  refine ⟨φ, c / s, by positivity, fun e => ?_, ?_⟩
  · rw [scale, hp]
    change dist (weightedPlace (bits k) (bits m) hβ.le (.inl e.1))
      (weightedPlace (bits k) (bits m) hβ.le (.inr e.2)) / s = 1
    rw [weighted_cross_dist, div_self hs_pos.ne']
  · change rawLogPrice φ (c / s) _ = 2 * s
    rw [price_weightedTarget]
    simp only [scale, hp, weighted_base_dist hα.le hβ.le, u, v, w]
    rw [weighted_tip_dist (α := bits k) hβ.le (i := 0) (j := 1) (by decide),
      weighted_tip_dist (α := bits k) hβ.le (i := 1) (j := 2) (by decide),
      weighted_tip_dist (α := bits k) hβ.le (i := 2) (j := 0) (by decide)]
    field_simp [hs_pos.ne']
    nlinarith only [hs_sq]

/-- Single-price scores for asymmetric demands `(k, m)` on unit `K₂,₃`. -/
def weightedSinglePrices (K : Type) [Field K] {k m : ℕ} (hk : 0 < k) (hm : 0 < m) : Set ℝ :=
  {r | ∃ φ : SpectralPoint Site K, ∃ c : ℝ, 0 ≤ c ∧
    (∀ e, φ.diversity c {net.left e, net.right e} ≤ net.price e) ∧
    rawLogPrice φ c ((weightedTarget k m hk hm).tensor K) = r}

theorem weighted_single_le_total {K : Type} [Field K] {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {s t : ℝ} (hs : s ∈ weightedSinglePrices K hk hm)
    (ht : t ∈ net.spectralPrices ((weightedTarget k m hk hm).tensor K)) : s ≤ t := by
  obtain ⟨φ, c, hc, he, rfl⟩ := hs
  obtain ⟨x, hx, rfl⟩ := ht
  exact net.price_le_of_spectralFeasible hx φ hc he

theorem weighted_single_price_maximum (K : Type) [Field K] {k m : ℕ} (hk : 1 < k) (hm : 1 < m)
    (hlam : 8 * bits k ^ 2 ≤ 9 * bits m ^ 2) :
    IsGreatest (weightedSinglePrices K (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hm))
      (2 * Real.sqrt (9 * bits m ^ 2 + bits k ^ 2)) := by
  obtain ⟨φ, c, hc, he, h⟩ := (book_exists K).elim fun P => weighted_certificate_of_book P hk hm
  refine ⟨⟨φ, c, hc, fun e => (he e).le, h⟩, fun _ hs =>
    weighted_single_le_total _ _ hs
      (weighted_uniform_mem K (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hm) hlam)⟩

/-- Exact spectral minimum for ALL positive integer alphabets `k, m ≥ 1`
satisfying `8 (bits k)² ≤ 9 (bits m)²` (including degenerate `k = 1` and `m = 1`). -/
theorem weighted_spectral_minimum_general (K : Type) [Field K] {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hlam : 8 * bits k ^ 2 ≤ 9 * bits m ^ 2) :
    IsLeast (net.spectralPrices ((weightedTarget k m hk hm).tensor K))
      (2 * Real.sqrt (9 * bits m ^ 2 + bits k ^ 2)) := by
  refine ⟨weighted_uniform_mem K hk hm hlam, ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    have hbk : bits 1 = 0 := by simp [bits]
    have hval : 2 * Real.sqrt (9 * bits m ^ 2 + bits 1 ^ 2) = 6 * bits m := by
      rw [hbk]
      have h3 : 0 ≤ 3 * bits m := by linarith [bits_nonneg hm]
      rw [show 9 * bits m ^ 2 + 0 ^ 2 = (3 * bits m) ^ 2 by ring, Real.sqrt_sq h3]
      ring
    rw [hval]
    rintro _ ⟨x, hx, rfl⟩
    have hcut := net.cutBound_le (net.shared_spectral_cut (weightedTarget 1 m hk hm) hx)
    rw [weighted_cutBound] at hcut
    exact (le_max_left _ _).trans hcut
  · have hk' : 1 < k := by omega
    have hα : 0 < bits k := Real.logb_pos (by norm_num) (by exact_mod_cast hk')
    have hm1 : m ≠ 1 := by
      intro heq; subst heq
      have hbm : bits 1 = 0 := by simp [bits]
      rw [hbm] at hlam
      nlinarith only [hlam, hα]
    have hm' : 1 < m := by omega
    obtain ⟨φ, c, hc, he, h⟩ := (book_exists K).elim fun P => weighted_certificate_of_book P hk' hm'
    have hl : 2 * Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) ∈ weightedSinglePrices K hk hm :=
      ⟨φ, c, hc, fun e => (he e).le, h⟩
    exact fun _ ht => weighted_single_le_total hk hm hl ht

theorem weighted_spectral_price_general (K : Type) [Field K] {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hlam : 8 * bits k ^ 2 ≤ 9 * bits m ^ 2) :
    net.spectralCost ((weightedTarget k m hk hm).tensor K) =
      2 * Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) :=
  (weighted_spectral_minimum_general K hk hm hlam).csInf_eq

theorem weighted_asymptotic_price_general (K : Type) [Field K] {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hlam : 8 * bits k ^ 2 ≤ 9 * bits m ^ 2) :
    net.asymptoticCost ((weightedTarget k m hk hm).tensor K) =
      2 * Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) :=
  (net.asymptoticCost_eq_spectralCost _ ((weightedTarget k m hk hm).nonzero K)).trans
    (weighted_spectral_price_general K hk hm hlam)

/-- Exact spectral cost for alphabet `k ≥ 1` on `ab` and `2^n` (`n` binary bits)
on each of `uv, vw, wu`, over every field `K`, whenever `8 (bits k)² ≤ 9 n²`. -/
theorem weighted_spectral_price (K : Type) [Field K] {k n : ℕ} (hk : 0 < k)
    (hlam : 8 * bits k ^ 2 ≤ 9 * (n : ℝ) ^ 2) :
    net.spectralCost ((weightedTarget k (2 ^ n) hk (by positivity)).tensor K) =
      2 * Real.sqrt (bits k ^ 2 + 9 * (n : ℝ) ^ 2) := by
  have hbn : bits (2 ^ n) = (n : ℝ) := by
    unfold bits
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlam' : 8 * bits k ^ 2 ≤ 9 * bits (2 ^ n) ^ 2 := by rwa [hbn]
  rw [weighted_spectral_price_general K hk (by positivity) hlam', hbn, add_comm]

/-- Exact asymptotic cost for alphabet `k ≥ 1` on `ab` and `2^n` (`n` binary bits)
on each of `uv, vw, wu`, over every field `K`, whenever `8 (bits k)² ≤ 9 n²`. -/
theorem weighted_asymptotic_price (K : Type) [Field K] {k n : ℕ} (hk : 0 < k)
    (hlam : 8 * bits k ^ 2 ≤ 9 * (n : ℝ) ^ 2) :
    net.asymptoticCost ((weightedTarget k (2 ^ n) hk (by positivity)).tensor K) =
      2 * Real.sqrt (bits k ^ 2 + 9 * (n : ℝ) ^ 2) := by
  have hbn : bits (2 ^ n) = (n : ℝ) := by
    unfold bits
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hlam' : 8 * bits k ^ 2 ≤ 9 * bits (2 ^ n) ^ 2 := by rwa [hbn]
  rw [weighted_asymptotic_price_general K hk (by positivity) hlam', hbn, add_comm]

/-- Strict separation `L_N < C_∞ < U` across the entire nondegenerate regime
`k > 1, m > 1, 8 (bits k)² ≤ 9 (bits m)²`. -/
theorem weighted_strict_gap (K : Type) [Field K] {k m : ℕ} (hk : 1 < k) (hm : 1 < m)
    (hlam : 8 * bits k ^ 2 ≤ 9 * bits m ^ 2) :
    net.cutBound (fun c => (weightedTarget k m (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hm)).demand c.val) <
      net.asymptoticCost ((weightedTarget k m (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hm)).tensor K) ∧
    net.asymptoticCost ((weightedTarget k m (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hm)).tensor K) <
      net.routingCost (weightedTarget k m (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hm)) := by
  have hα : 0 < bits k := Real.logb_pos (by norm_num) (by exact_mod_cast hk)
  have hβ : 0 < bits m := Real.logb_pos (by norm_num) (by exact_mod_cast hm)
  rw [weighted_cutBound,
    weighted_asymptotic_price_general K (Nat.zero_lt_of_lt hk) (Nat.zero_lt_of_lt hm) hlam,
    weighted_routingCost]
  have hsq : Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) ^ 2 = 9 * bits m ^ 2 + bits k ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsr : 0 ≤ Real.sqrt (9 * bits m ^ 2 + bits k ^ 2) := Real.sqrt_nonneg _
  constructor
  · apply max_lt
    · nlinarith only [hsq, hsr, hα, hβ]
    · have h5 : 4 * bits k < 5 * bits m := by nlinarith only [hlam, hα, hβ]
      nlinarith only [hsq, hsr, h5, hα, hβ]
  · nlinarith only [hsq, hsr, hα, hβ]

/-- Beyond the cut-vs-book crossover `λ > 5 / 4` (`1 < m` and `5 bits m < 4 bits k`),
the book formula `2 √(bits k² + 9 bits m²)` strictly underestimates the cut lower
bound and hence the asymptotic cost over every field `K`. -/
theorem weighted_asymptotic_gt_book_of_gt_five_fourths (K : Type) [Field K]
    {k m : ℕ} (hk : 0 < k) (hm : 1 < m) (hgt : 5 * bits m < 4 * bits k) :
    2 * Real.sqrt (bits k ^ 2 + 9 * bits m ^ 2) <
      net.asymptoticCost ((weightedTarget k m hk (Nat.zero_lt_of_lt hm)).tensor K) := by
  have hα : 0 ≤ bits k := bits_nonneg hk
  have hβ : 0 < bits m := Real.logb_pos (by norm_num) (by exact_mod_cast hm)
  have hsq : Real.sqrt (bits k ^ 2 + 9 * bits m ^ 2) ^ 2 = bits k ^ 2 + 9 * bits m ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hsr : 0 ≤ Real.sqrt (bits k ^ 2 + 9 * bits m ^ 2) := Real.sqrt_nonneg _
  have hlt : 2 * Real.sqrt (bits k ^ 2 + 9 * bits m ^ 2) < 4 * bits m + 2 * bits k := by
    have hdiff : 0 < 4 * bits m * (4 * bits k - 5 * bits m) := mul_pos (by linarith) (by linarith)
    nlinarith only [hsq, hsr, hdiff, hα, hβ]
  have hcb : 4 * bits m + 2 * bits k ≤
      net.cutBound (fun c => (weightedTarget k m hk (Nat.zero_lt_of_lt hm)).demand c.val) := by
    rw [weighted_cutBound]
    exact le_max_right _ _
  exact (hlt.trans_le hcb).trans_le
    (net.asymptotic_bounds (weightedTarget k m hk (Nat.zero_lt_of_lt hm)) K).1

end WeightedDemand

#print axioms weighted_five_point_homog
#print axioms weighted_five_point_quantitative_homog
#print axioms weighted_five_point_of_segments
#print axioms weighted_five_point_quantitative
#print axioms weighted_five_point_fails_of_gt_five_fourths
#print axioms weighted_cutBound
#print axioms weighted_routingCost
#print axioms weighted_single_price_maximum
#print axioms weighted_spectral_minimum_general
#print axioms weighted_spectral_price_general
#print axioms weighted_asymptotic_price_general
#print axioms weighted_spectral_price
#print axioms weighted_asymptotic_price
#print axioms weighted_strict_gap
#print axioms weighted_asymptotic_gt_book_of_gt_five_fourths

end NATG.K23
