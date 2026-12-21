import NetworkArithmeticTensorGeometry.K23.Geometry
import NetworkArithmeticTensorGeometry.K23.Book
import NetworkArithmeticTensorGeometry.K23.Cost

/-! # Extremal distance-matrix rigidity and optimal single-price rigidity on K₂,₃

Equality in the homogeneous five-point inequality `3 * T = √10 * W` in any
pseudometric space with CAT(0) segments forces all ten pairwise distances
among `{a, b, u, v, w}` to be an exact nonnegative scalar multiple of the
three-page book configuration `K23.place`. For unit-budget optimal single-price
certificates (`T = 2√10`), all six cross-edge budgets saturate and all ten
pairwise distances are uniquely determined.
-/

noncomputable section

namespace NATG.K23

open OAI.Computability.VPVNP.SpectralGeometry
open OAI.LinearAlgebra.SpectralBooks SiteTensor

private theorem sqrt_ten_sq : Real.sqrt 10 ^ 2 = 10 :=
  Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)

private theorem three_lt_sqrt_ten' : (3 : ℝ) < Real.sqrt 10 := by
  nlinarith [sqrt_ten_sq, Real.sqrt_nonneg 10]

section ExtremalRigidity

variable {X : Type*} [PseudoMetricSpace X]

/-- Equality in `3 * T = √10 * W` forces `u, v, w` to be equidistant from `a`
and `b`. Valid for all five-tuples (including `dist a b = 0`). -/
theorem five_point_equality_balanced (h : HasCATZeroSegments X) (a b u v w : X)
    (heq : 3 * (dist a b + dist u v + dist v w + dist w u) =
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w)) :
    dist a u = dist b u ∧ dist a v = dist b v ∧ dist a w = dist b w := by
  obtain ⟨hu, hv, hw⟩ := five_point_imbalance_bound h a b u v w
  have hpos : 0 < Real.sqrt 10 - 3 := sub_pos.mpr three_lt_sqrt_ten'
  have zero_of {z : ℝ} (hz : (Real.sqrt 10 - 3) * z ^ 2 ≤
      dist a b *
        (Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (dist a b + dist u v + dist v w + dist w u))) : z = 0 := by
    rw [heq, sub_self, mul_zero] at hz
    have hsq : z ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg z))
  exact ⟨sub_eq_zero.mp (zero_of hu), sub_eq_zero.mp (zero_of hv), sub_eq_zero.mp (zero_of hw)⟩

/-- Core algebraic step at a CAT(0) midpoint `m` of `a` and `b` when
`dist a x = dist b x`: the identity `10 * (4 * s^2 + D^2) - (6 * s + D)^2 = (2 * s - 3 * D)^2`
gives `6 * dist x m + dist a b ≤ √10 * (dist a x + dist b x)` with equality
forcing `dist x m = 3 * dist a b / 2` and `dist a x = √10 * dist a b / 2`. -/
private theorem midpoint_linear_bound (a b m x : X)
    (hm : dist x m ^ 2 ≤
      (1 / 2) * dist x a ^ 2 + (1 / 2) * dist x b ^ 2 - (1 / 4) * dist a b ^ 2)
    (hbal : dist a x = dist b x) :
    6 * dist x m + dist a b ≤ Real.sqrt 10 * (dist a x + dist b x) := by
  rw [dist_comm x a, dist_comm x b, ← hbal] at hm
  have h10 := sqrt_ten_sq
  have hnn : 0 ≤ Real.sqrt 10 * (dist a x + dist b x) :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg dist_nonneg dist_nonneg)
  apply le_of_sq_le_sq _ hnn
  rw [← hbal, mul_pow, h10]
  linarith only [hm, sq_nonneg (2 * dist x m - 3 * dist a b)]

/-- Any CAT(0) midpoint `m` of `a, b` satisfies `dist a m = dist b m = dist a b / 2`. -/
private theorem midpoint_endpoints (a b m : X)
    (hm : ∀ z : X, dist z m ^ 2 ≤
      (1 / 2) * dist z a ^ 2 + (1 / 2) * dist z b ^ 2 - (1 / 4) * dist a b ^ 2) :
    dist a m = dist a b / 2 ∧ dist b m = dist a b / 2 := by
  have ha : dist a m ≤ dist a b / 2 := by
    have hma := hm a
    rw [dist_self] at hma
    apply le_of_sq_le_sq _ (by linarith only [dist_nonneg (x := a) (y := b)])
    linarith only [hma]
  have hb : dist b m ≤ dist a b / 2 := by
    have hmb := hm b
    rw [dist_self, dist_comm b a] at hmb
    apply le_of_sq_le_sq _ (by linarith only [dist_nonneg (x := a) (y := b)])
    linarith only [hmb]
  have htri : dist a b ≤ dist a m + dist b m := by
    simpa only [dist_comm m b] using dist_triangle a m b
  exact ⟨by linarith only [ha, hb, htri], by linarith only [ha, hb, htri]⟩

/-- Internal extraction of all midpoint, cross, and triangle distances from
any CAT(0) midpoint `m` of `a, b` at equality. -/
private theorem five_point_equality_core (h : HasCATZeroSegments X) (a b u v w m : X)
    (hm : ∀ z : X, dist z m ^ 2 ≤
      (1 / 2) * dist z a ^ 2 + (1 / 2) * dist z b ^ 2 - (1 / 4) * dist a b ^ 2)
    (heq : 3 * (dist a b + dist u v + dist v w + dist w u) =
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w)) :
    (dist a m = dist a b / 2 ∧ dist b m = dist a b / 2 ∧
      dist u m = 3 * dist a b / 2 ∧ dist v m = 3 * dist a b / 2 ∧ dist w m = 3 * dist a b / 2) ∧
    (dist a u = Real.sqrt 10 * dist a b / 2 ∧ dist a v = Real.sqrt 10 * dist a b / 2 ∧
      dist a w = Real.sqrt 10 * dist a b / 2 ∧ dist b u = Real.sqrt 10 * dist a b / 2 ∧
      dist b v = Real.sqrt 10 * dist a b / 2 ∧ dist b w = Real.sqrt 10 * dist a b / 2) ∧
    (dist u v = 3 * dist a b ∧ dist v w = 3 * dist a b ∧ dist w u = 3 * dist a b) := by
  obtain ⟨hbu, hbv, hbw⟩ := five_point_equality_balanced h a b u v w heq
  obtain ⟨ham, hbm⟩ := midpoint_endpoints a b m hm
  have hlu := midpoint_linear_bound a b m u (hm u) hbu
  have hlv := midpoint_linear_bound a b m v (hm v) hbv
  have hlw := midpoint_linear_bound a b m w (hm w) hbw
  have huv : dist u v ≤ dist u m + dist v m := dist_triangle_right u v m
  have hvw : dist v w ≤ dist v m + dist w m := dist_triangle_right v w m
  have hwu : dist w u ≤ dist w m + dist u m := dist_triangle_right w u m
  have heu : 6 * dist u m + dist a b = Real.sqrt 10 * (dist a u + dist b u) := by
    linarith only [heq, hlu, hlv, hlw, huv, hvw, hwu]
  have hev : 6 * dist v m + dist a b = Real.sqrt 10 * (dist a v + dist b v) := by
    linarith only [heq, hlu, hlv, hlw, huv, hvw, hwu]
  have hew : 6 * dist w m + dist a b = Real.sqrt 10 * (dist a w + dist b w) := by
    linarith only [heq, hlu, hlv, hlw, huv, hvw, hwu]
  have extract (x : X) (hbal : dist a x = dist b x)
      (hex : 6 * dist x m + dist a b = Real.sqrt 10 * (dist a x + dist b x)) :
      dist x m = 3 * dist a b / 2 ∧ dist a x = Real.sqrt 10 * dist a b / 2 ∧
        dist b x = Real.sqrt 10 * dist a b / 2 := by
    have hmx := hm x
    rw [dist_comm x a, dist_comm x b, ← hbal] at hmx
    have h10 := sqrt_ten_sq
    have hsq_eq : (6 * dist x m + dist a b) ^ 2 = 40 * dist a x ^ 2 := by
      rw [hex, ← hbal]
      nlinarith only [h10]
    have hsq_le : (2 * dist x m - 3 * dist a b) ^ 2 ≤ 0 := by
      linarith only [hsq_eq, hmx]
    have hxm : dist x m = 3 * dist a b / 2 := by
      have hz := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
      linarith only [hz]
    have hax : dist a x = Real.sqrt 10 * dist a b / 2 := by
      have hspos : (0 : ℝ) < Real.sqrt 10 := by positivity
      have hlin : 2 * Real.sqrt 10 * dist a x = 10 * dist a b := by
        rw [hxm, ← hbal] at hex
        have hring : Real.sqrt 10 * (dist a x + dist a x) = 2 * Real.sqrt 10 * dist a x := by ring
        linarith only [hex, hring]
      have hmul : 2 * Real.sqrt 10 * dist a x =
          2 * Real.sqrt 10 * (Real.sqrt 10 * dist a b / 2) := by
        rw [hlin]
        have hr : 2 * Real.sqrt 10 * (Real.sqrt 10 * dist a b / 2) =
            Real.sqrt 10 ^ 2 * dist a b := by ring
        rw [hr, h10]
      exact mul_left_cancel₀ (by positivity : (2 * Real.sqrt 10 : ℝ) ≠ 0) hmul
    exact ⟨hxm, hax, hbal.symm.trans hax⟩
  obtain ⟨hum, hau, hbu'⟩ := extract u hbu heu
  obtain ⟨hvm, hav, hbv'⟩ := extract v hbv hev
  obtain ⟨hwm, haw, hbw'⟩ := extract w hbw hew
  have huv_eq : dist u v = 3 * dist a b := by
    linarith only [heq, hlu, hlv, hlw, huv, hvw, hwu, hum, hvm, hwm]
  have hvw_eq : dist v w = 3 * dist a b := by
    linarith only [heq, hlu, hlv, hlw, huv, hvw, hwu, hum, hvm, hwm]
  have hwu_eq : dist w u = 3 * dist a b := by
    linarith only [heq, hlu, hlv, hlw, huv, hvw, hwu, hum, hvm, hwm]
  exact ⟨⟨ham, hbm, hum, hvm, hwm⟩, ⟨hau, hav, haw, hbu', hbv', hbw'⟩, ⟨huv_eq, hvw_eq, hwu_eq⟩⟩

/-- At equality `3 * T = √10 * W`, any CAT(0) midpoint `m` of `a, b` has
`dist a m = dist b m = dist a b / 2` and `dist x m = 3 * dist a b / 2` for
`x ∈ {u, v, w}`. -/
theorem five_point_equality_midpoint (h : HasCATZeroSegments X) (a b u v w m : X)
    (hm : ∀ z : X, dist z m ^ 2 ≤
      (1 / 2) * dist z a ^ 2 + (1 / 2) * dist z b ^ 2 - (1 / 4) * dist a b ^ 2)
    (heq : 3 * (dist a b + dist u v + dist v w + dist w u) =
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w)) :
    dist a m = dist a b / 2 ∧ dist b m = dist a b / 2 ∧
      dist u m = 3 * dist a b / 2 ∧ dist v m = 3 * dist a b / 2 ∧ dist w m = 3 * dist a b / 2 :=
  (five_point_equality_core h a b u v w m hm heq).1

private theorem exists_catZero_midpoint (h : HasCATZeroSegments X) (a b : X) :
    ∃ m : X, ∀ z : X, dist z m ^ 2 ≤
      (1 / 2) * dist z a ^ 2 + (1 / 2) * dist z b ^ 2 - (1 / 4) * dist a b ^ 2 := by
  obtain ⟨m, hm⟩ := h a b (1 / 2) (by norm_num) (by norm_num)
  refine ⟨m, fun z => ?_⟩
  have hz := hm z
  linarith only [hz]

/-- At equality `3 * T = √10 * W`, all six cross distances equal
`√10 * dist a b / 2`. -/
theorem five_point_equality_cross_distances (h : HasCATZeroSegments X) (a b u v w : X)
    (heq : 3 * (dist a b + dist u v + dist v w + dist w u) =
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w)) :
    dist a u = Real.sqrt 10 * dist a b / 2 ∧ dist a v = Real.sqrt 10 * dist a b / 2 ∧
      dist a w = Real.sqrt 10 * dist a b / 2 ∧ dist b u = Real.sqrt 10 * dist a b / 2 ∧
      dist b v = Real.sqrt 10 * dist a b / 2 ∧ dist b w = Real.sqrt 10 * dist a b / 2 := by
  obtain ⟨m, hm⟩ := exists_catZero_midpoint h a b
  exact (five_point_equality_core h a b u v w m hm heq).2.1

/-- At equality `3 * T = √10 * W`, all three triangle distances equal
`3 * dist a b`. -/
theorem five_point_equality_triangle_distances (h : HasCATZeroSegments X) (a b u v w : X)
    (heq : 3 * (dist a b + dist u v + dist v w + dist w u) =
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w)) :
    dist u v = 3 * dist a b ∧ dist v w = 3 * dist a b ∧ dist w u = 3 * dist a b := by
  obtain ⟨m, hm⟩ := exists_catZero_midpoint h a b
  exact (five_point_equality_core h a b u v w m hm heq).2.2

/-- Degenerate equality case (`dist a b = 0`): holds in ANY pseudometric space
(without CAT(0) segments) and forces `W = 0` together with all pairwise
distances vanishing. -/
theorem five_point_equality_degenerate (a b u v w : X)
    (hab : dist a b = 0)
    (heq : 3 * (dist a b + dist u v + dist v w + dist w u) =
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w)) :
    (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w = 0) ∧
      dist a u = 0 ∧ dist a v = 0 ∧ dist a w = 0 ∧
      dist b u = 0 ∧ dist b v = 0 ∧ dist b w = 0 ∧
      dist u v = 0 ∧ dist v w = 0 ∧ dist w u = 0 := by
  have eq_ab (x : X) : dist a x = dist b x := by
    have h1 : dist a x ≤ dist a b + dist b x := dist_triangle a b x
    have h2 : dist b x ≤ dist b a + dist a x := dist_triangle b a x
    rw [dist_comm b a, hab] at h2
    linarith only [h1, h2, hab]
  have huv : dist u v ≤ dist a u + dist a v := dist_triangle_left u v a
  have hvw : dist v w ≤ dist a v + dist a w := dist_triangle_left v w a
  have hwu : dist w u ≤ dist a w + dist a u := dist_triangle_left w u a
  have hTW : dist u v + dist v w + dist w u ≤
      dist a u + dist a v + dist a w + dist b u + dist b v + dist b w := by
    linarith only [huv, hvw, hwu, eq_ab u, eq_ab v, eq_ab w]
  have hW_nn : 0 ≤ dist a u + dist a v + dist a w + dist b u + dist b v + dist b w := by
    linarith only [dist_nonneg (x := a) (y := u), dist_nonneg (x := a) (y := v),
      dist_nonneg (x := a) (y := w), dist_nonneg (x := b) (y := u),
      dist_nonneg (x := b) (y := v), dist_nonneg (x := b) (y := w)]
  have hW : dist a u + dist a v + dist a w + dist b u + dist b v + dist b w = 0 := by
    have hs := three_lt_sqrt_ten'
    nlinarith only [heq, hab, hTW, hW_nn, hs]
  have hT : dist u v + dist v w + dist w u = 0 := by
    rw [hab, hW, zero_add, mul_zero] at heq
    linarith only [heq]
  refine ⟨hW, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hW, hT,
      dist_nonneg (x := a) (y := u), dist_nonneg (x := a) (y := v),
      dist_nonneg (x := a) (y := w), dist_nonneg (x := b) (y := u),
      dist_nonneg (x := b) (y := v), dist_nonneg (x := b) (y := w),
      dist_nonneg (x := u) (y := v), dist_nonneg (x := v) (y := w),
      dist_nonneg (x := w) (y := u)]

/-- Complete characterization of equality in the homogeneous five-point
inequality for spaces with CAT(0) segments. -/
theorem five_point_equality_iff (h : HasCATZeroSegments X) (a b u v w : X) :
    3 * (dist a b + dist u v + dist v w + dist w u) =
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) ↔
    ∃ D : ℝ, 0 ≤ D ∧
      dist a b = D ∧
      dist u v = 3 * D ∧ dist v w = 3 * D ∧ dist w u = 3 * D ∧
      dist a u = Real.sqrt 10 * D / 2 ∧ dist a v = Real.sqrt 10 * D / 2 ∧
      dist a w = Real.sqrt 10 * D / 2 ∧ dist b u = Real.sqrt 10 * D / 2 ∧
      dist b v = Real.sqrt 10 * D / 2 ∧ dist b w = Real.sqrt 10 * D / 2 := by
  constructor
  · intro heq
    obtain ⟨hau, hav, haw, hbu, hbv, hbw⟩ := five_point_equality_cross_distances h a b u v w heq
    obtain ⟨huv, hvw, hwu⟩ := five_point_equality_triangle_distances h a b u v w heq
    exact ⟨dist a b, dist_nonneg, rfl, huv, hvw, hwu, hau, hav, haw, hbu, hbv, hbw⟩
  · rintro ⟨D, _, hab, huv, hvw, hwu, hau, hav, haw, hbu, hbv, hbw⟩
    rw [hab, huv, hvw, hwu, hau, hav, haw, hbu, hbv, hbw]
    have hrhs : Real.sqrt 10 * (Real.sqrt 10 * D / 2 + Real.sqrt 10 * D / 2 +
        Real.sqrt 10 * D / 2 + Real.sqrt 10 * D / 2 + Real.sqrt 10 * D / 2 +
        Real.sqrt 10 * D / 2) = 3 * Real.sqrt 10 ^ 2 * D := by ring
    rw [hrhs, sqrt_ten_sq]
    ring

private theorem site_cases (i : Site) : i = a ∨ i = b ∨ i = u ∨ i = v ∨ i = w := by
  rcases i with i | j
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · fin_cases j
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- Full distance-matrix rigidity: equality `3 * T = √10 * W` holds if and only
if the five-point configuration is isometric up to a single nonnegative global
scale `c` to the canonical three-page book placement `K23.place`. -/
theorem five_point_extremal_metric_rigidity (h : HasCATZeroSegments X) (pt : Site → X) :
    3 * (dist (pt a) (pt b) + dist (pt u) (pt v) + dist (pt v) (pt w) + dist (pt w) (pt u)) =
      Real.sqrt 10 * (dist (pt a) (pt u) + dist (pt a) (pt v) + dist (pt a) (pt w) +
        dist (pt b) (pt u) + dist (pt b) (pt v) + dist (pt b) (pt w)) ↔
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i j : Site, dist (pt i) (pt j) = c * dist (place i) (place j) := by
  have hab_place : dist (place a) (place b) = 2 := bookSpine_dist
  constructor
  · intro heq
    obtain ⟨D, hD, hab, huv, hvw, hwu, hau, hav, haw, hbu, hbv, hbw⟩ :=
      (five_point_equality_iff h (pt a) (pt b) (pt u) (pt v) (pt w)).mp heq
    refine ⟨D / 2, by positivity, fun i j => ?_⟩
    rcases site_cases i with rfl | rfl | rfl | rfl | rfl <;>
      rcases site_cases j with rfl | rfl | rfl | rfl | rfl
    · simp
    · rw [hab, hab_place]; ring
    · rw [hau, cross_dist]; ring
    · rw [hav, cross_dist]; ring
    · rw [haw, cross_dist]; ring
    · rw [dist_comm (pt b) (pt a), dist_comm (place b) (place a), hab, hab_place]; ring
    · simp
    · rw [hbu, cross_dist]; ring
    · rw [hbv, cross_dist]; ring
    · rw [hbw, cross_dist]; ring
    · rw [dist_comm (pt u) (pt a), dist_comm (place u) (place a), hau, cross_dist]; ring
    · rw [dist_comm (pt u) (pt b), dist_comm (place u) (place b), hbu, cross_dist]; ring
    · simp
    · rw [huv, tip_dist (by decide : (0 : Fin 3) ≠ 1)]; ring
    · rw [dist_comm (pt u) (pt w), dist_comm (place u) (place w), hwu,
        tip_dist (by decide : (2 : Fin 3) ≠ 0)]; ring
    · rw [dist_comm (pt v) (pt a), dist_comm (place v) (place a), hav, cross_dist]; ring
    · rw [dist_comm (pt v) (pt b), dist_comm (place v) (place b), hbv, cross_dist]; ring
    · rw [dist_comm (pt v) (pt u), dist_comm (place v) (place u), huv,
        tip_dist (by decide : (0 : Fin 3) ≠ 1)]; ring
    · simp
    · rw [hvw, tip_dist (by decide : (1 : Fin 3) ≠ 2)]; ring
    · rw [dist_comm (pt w) (pt a), dist_comm (place w) (place a), haw, cross_dist]; ring
    · rw [dist_comm (pt w) (pt b), dist_comm (place w) (place b), hbw, cross_dist]; ring
    · rw [hwu, tip_dist (by decide : (2 : Fin 3) ≠ 0)]; ring
    · rw [dist_comm (pt w) (pt v), dist_comm (place w) (place v), hvw,
        tip_dist (by decide : (1 : Fin 3) ≠ 2)]; ring
    · simp
  · rintro ⟨c, _, hiso⟩
    simp only [hiso, hab_place, cross_dist,
      tip_dist (by decide : (0 : Fin 3) ≠ 1),
      tip_dist (by decide : (1 : Fin 3) ≠ 2),
      tip_dist (by decide : (2 : Fin 3) ≠ 0)]
    have hrhs : Real.sqrt 10 * (c * Real.sqrt 10 + c * Real.sqrt 10 + c * Real.sqrt 10 +
        c * Real.sqrt 10 + c * Real.sqrt 10 + c * Real.sqrt 10) =
        6 * c * Real.sqrt 10 ^ 2 := by ring
    rw [hrhs, sqrt_ten_sq]
    ring

end ExtremalRigidity

section OptimalSinglePrice

/-- Optimal single-price certificate distance rigidity for any CAT(0) placement
on `K₂,₃`: attaining the sharp single-price value `2√10` under unit cross-edge
budgets saturates every cross edge and uniquely fixes all pairwise distances. -/
theorem optimal_single_price_catZero_rigidity {X : Type*} [PseudoMetricSpace X]
    (h : HasCATZeroSegments X) (pt : Site → X)
    (he : ∀ e : Edge, dist (pt (net.left e)) (pt (net.right e)) ≤ 1)
    (ht : dist (pt a) (pt b) + dist (pt u) (pt v) + dist (pt v) (pt w) + dist (pt w) (pt u) =
      2 * Real.sqrt 10) :
    (∀ e : Edge, dist (pt (net.left e)) (pt (net.right e)) = 1) ∧
      dist (pt a) (pt b) = 2 / Real.sqrt 10 ∧
      dist (pt u) (pt v) = 6 / Real.sqrt 10 ∧
      dist (pt v) (pt w) = 6 / Real.sqrt 10 ∧
      dist (pt w) (pt u) = 6 / Real.sqrt 10 ∧
      (∀ i j : Site, dist (pt i) (pt j) = (1 / Real.sqrt 10) * dist (place i) (place j)) := by
  have hau : dist (pt a) (pt u) ≤ 1 := he (0, 0)
  have hav : dist (pt a) (pt v) ≤ 1 := he (0, 1)
  have haw : dist (pt a) (pt w) ≤ 1 := he (0, 2)
  have hbu : dist (pt b) (pt u) ≤ 1 := he (1, 0)
  have hbv : dist (pt b) (pt v) ≤ 1 := he (1, 1)
  have hbw : dist (pt b) (pt w) ≤ 1 := he (1, 2)
  have hfp := five_point_of_segments h (pt a) (pt b) (pt u) (pt v) (pt w)
  rw [ht] at hfp
  have hspos : (0 : ℝ) < Real.sqrt 10 := by positivity
  have hW_ge : 6 ≤ dist (pt a) (pt u) + dist (pt a) (pt v) + dist (pt a) (pt w) +
      dist (pt b) (pt u) + dist (pt b) (pt v) + dist (pt b) (pt w) := by
    nlinarith only [hfp, hspos]
  have hW_eq : dist (pt a) (pt u) + dist (pt a) (pt v) + dist (pt a) (pt w) +
      dist (pt b) (pt u) + dist (pt b) (pt v) + dist (pt b) (pt w) = 6 := by
    linarith only [hW_ge, hau, hav, haw, hbu, hbv, hbw]
  have hsat : ∀ e : Edge, dist (pt (net.left e)) (pt (net.right e)) = 1 := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · change dist (pt a) (pt u) = 1; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw]
    · change dist (pt a) (pt v) = 1; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw]
    · change dist (pt a) (pt w) = 1; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw]
    · change dist (pt b) (pt u) = 1; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw]
    · change dist (pt b) (pt v) = 1; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw]
    · change dist (pt b) (pt w) = 1; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw]
  have heq : 3 * (dist (pt a) (pt b) + dist (pt u) (pt v) + dist (pt v) (pt w) + dist (pt w) (pt u)) =
      Real.sqrt 10 * (dist (pt a) (pt u) + dist (pt a) (pt v) + dist (pt a) (pt w) +
        dist (pt b) (pt u) + dist (pt b) (pt v) + dist (pt b) (pt w)) := by
    rw [ht, hW_eq]; ring
  obtain ⟨c, _, hiso⟩ := (five_point_extremal_metric_rigidity h pt).mp heq
  have hc : c = 1 / Real.sqrt 10 := by
    have h1 := hsat (0, 0)
    dsimp only [net] at h1
    rw [hiso, cross_dist] at h1
    field_simp [hspos.ne'] at h1 ⊢
    linarith only [h1]
  have hab_place : dist (place a) (place b) = 2 := bookSpine_dist
  refine ⟨hsat, ?_, ?_, ?_, ?_, fun i j => by rw [hiso i j, hc]⟩
  · rw [hiso, hc, hab_place]; ring
  · rw [hiso, hc, tip_dist (by decide : (0 : Fin 3) ≠ 1)]; ring
  · rw [hiso, hc, tip_dist (by decide : (1 : Fin 3) ≠ 2)]; ring
  · rw [hiso, hc, tip_dist (by decide : (2 : Fin 3) ≠ 0)]; ring

/-- Optimal single-price certificate distance rigidity for any rescaled
normalized spectral point over any field `K`. -/
theorem optimal_single_price_spectral_rigidity {K : Type} [Field K]
    (φ : SpectralPoint Site K) {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ e : Edge, φ.diversity c {net.left e, net.right e} ≤ 1)
    (ht : rawLogPrice φ c (target.tensor K) = 2 * Real.sqrt 10) :
    (∀ e : Edge, φ.diversity c {net.left e, net.right e} = 1) ∧
      φ.diversity c {a, b} = 2 / Real.sqrt 10 ∧
      φ.diversity c {u, v} = 6 / Real.sqrt 10 ∧
      φ.diversity c {v, w} = 6 / Real.sqrt 10 ∧
      φ.diversity c {w, u} = 6 / Real.sqrt 10 ∧
      (∀ i j : Site, φ.diversity c {i, j} = (1 / Real.sqrt 10) * dist (place i) (place j)) := by
  obtain ⟨X, _, _, f, hf, hcat⟩ := φ.catZero_realization
  have hscale (i j : Site) : φ.diversity c {i, j} = c * dist (f i) (f j) := by
    rw [hf]
    unfold SpectralPoint.diversity maskDiagonalPrice rawLogPrice
    rw [one_mul]
  rw [price_target] at ht
  have hspos : (0 : ℝ) < Real.sqrt 10 := by positivity
  have hc_pos : 0 < c := by
    rcases hc.eq_or_lt with rfl | hpos
    · simp only [hscale, zero_mul, add_zero] at ht
      linarith only [ht, hspos]
    · exact hpos
  have he' : ∀ e : Edge, dist (f (net.left e)) (f (net.right e)) ≤ 1 / c := by
    intro e
    have h1 := he e
    rw [hscale] at h1
    rw [le_div_iff₀ hc_pos]
    linarith only [h1]
  have ht' : dist (f a) (f b) + dist (f u) (f v) + dist (f v) (f w) + dist (f w) (f u) =
      2 * Real.sqrt 10 / c := by
    rw [eq_div_iff hc_pos.ne']
    simp only [hscale] at ht
    linarith only [ht]
  have hau : dist (f a) (f u) ≤ 1 / c := he' (0, 0)
  have hav : dist (f a) (f v) ≤ 1 / c := he' (0, 1)
  have haw : dist (f a) (f w) ≤ 1 / c := he' (0, 2)
  have hbu : dist (f b) (f u) ≤ 1 / c := he' (1, 0)
  have hbv : dist (f b) (f v) ≤ 1 / c := he' (1, 1)
  have hbw : dist (f b) (f w) ≤ 1 / c := he' (1, 2)
  have hfp := five_point_of_segments hcat (f a) (f b) (f u) (f v) (f w)
  rw [ht'] at hfp
  have hW_ge : 6 / c ≤ dist (f a) (f u) + dist (f a) (f v) + dist (f a) (f w) +
      dist (f b) (f u) + dist (f b) (f v) + dist (f b) (f w) := by
    have hmul : Real.sqrt 10 * (6 / c) ≤ Real.sqrt 10 *
        (dist (f a) (f u) + dist (f a) (f v) + dist (f a) (f w) +
          dist (f b) (f u) + dist (f b) (f v) + dist (f b) (f w)) := by
      have hlhs : 3 * (2 * Real.sqrt 10 / c) = Real.sqrt 10 * (6 / c) := by ring
      linarith only [hfp, hlhs]
    exact (mul_le_mul_iff_right₀ hspos).mp hmul
  have hsix : (6 : ℝ) / c = 1 / c + 1 / c + 1 / c + 1 / c + 1 / c + 1 / c := by ring
  have hW_eq : dist (f a) (f u) + dist (f a) (f v) + dist (f a) (f w) +
      dist (f b) (f u) + dist (f b) (f v) + dist (f b) (f w) = 6 / c := by
    linarith only [hW_ge, hau, hav, haw, hbu, hbv, hbw, hsix]
  have hsat' : ∀ e : Edge, dist (f (net.left e)) (f (net.right e)) = 1 / c := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · change dist (f a) (f u) = 1 / c; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw, hsix]
    · change dist (f a) (f v) = 1 / c; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw, hsix]
    · change dist (f a) (f w) = 1 / c; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw, hsix]
    · change dist (f b) (f u) = 1 / c; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw, hsix]
    · change dist (f b) (f v) = 1 / c; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw, hsix]
    · change dist (f b) (f w) = 1 / c; linarith only [hW_eq, hau, hav, haw, hbu, hbv, hbw, hsix]
  have heq : 3 * (dist (f a) (f b) + dist (f u) (f v) + dist (f v) (f w) + dist (f w) (f u)) =
      Real.sqrt 10 * (dist (f a) (f u) + dist (f a) (f v) + dist (f a) (f w) +
        dist (f b) (f u) + dist (f b) (f v) + dist (f b) (f w)) := by
    rw [ht', hW_eq]; ring
  obtain ⟨r, _, hiso⟩ := (five_point_extremal_metric_rigidity hcat f).mp heq
  have hcr : c * r = 1 / Real.sqrt 10 := by
    have h1 := hsat' (0, 0)
    dsimp only [net] at h1
    rw [hiso, cross_dist] at h1
    have h2 : c * (r * Real.sqrt 10) = 1 := by
      rw [h1]; exact mul_one_div_cancel hc_pos.ne'
    field_simp [hspos.ne']
    linarith only [h2]
  have hdiv (i j : Site) : φ.diversity c {i, j} = (1 / Real.sqrt 10) * dist (place i) (place j) := by
    rw [hscale, hiso, ← mul_assoc, hcr]
  have hab_place : dist (place a) (place b) = 2 := bookSpine_dist
  refine ⟨fun e => ?_, ?_, ?_, ?_, ?_, hdiv⟩
  · rw [hscale, hsat', mul_one_div_cancel hc_pos.ne']
  · rw [hdiv, hab_place]; ring
  · rw [hdiv, tip_dist (by decide : (0 : Fin 3) ≠ 1)]; ring
  · rw [hdiv, tip_dist (by decide : (1 : Fin 3) ≠ 2)]; ring
  · rw [hdiv, tip_dist (by decide : (2 : Fin 3) ≠ 0)]; ring

end OptimalSinglePrice

#print axioms five_point_equality_balanced
#print axioms five_point_equality_midpoint
#print axioms five_point_equality_cross_distances
#print axioms five_point_equality_triangle_distances
#print axioms five_point_equality_degenerate
#print axioms five_point_equality_iff
#print axioms five_point_extremal_metric_rigidity
#print axioms optimal_single_price_catZero_rigidity
#print axioms optimal_single_price_spectral_rigidity

end NATG.K23
