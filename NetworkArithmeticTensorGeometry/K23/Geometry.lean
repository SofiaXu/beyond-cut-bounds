import NetworkArithmeticTensorGeometry.CATZero

/-! # The five-point inequality and the Hilbert comparison for K₂,₃

The CAT(0) argument bounds the objective by a multiple of the **sum** of the
six cross distances. This gives one feasible rate vector for every spectrum.
The Hilbert comparison instead imposes a unit budget on each cross distance.
-/

noncomputable section

namespace NATG.K23

open OAI.Computability.VPVNP.SpectralGeometry

/-- The homogeneous linear five-point inequality, formulated for an arbitrary
distance function. -/
def FivePointInequality {V : Type*} (d : V → V → ℝ) : Prop :=
  ∀ a b u v w,
    3 * (d a b + d u v + d v w + d w u) ≤
      Real.sqrt 10 * (d a u + d a v + d a w + d b u + d b v + d b w)

private theorem three_lt_sqrt_ten : (3 : ℝ) < Real.sqrt 10 := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  nlinarith [Real.sqrt_nonneg 10]

section Segments

variable {X : Type*} [PseudoMetricSpace X] (h : HasCATZeroSegments X)

include h

/-- Use the point at fraction `(1+t)/2` on the base. The difference of the
two distances to the endpoints controls the loss in the linear estimate. -/
private theorem segment_bound (a b : X) (t : ℝ) (ht : |t| ≤ 1) :
    ∃ z : X, ∀ x : X, (dist a x - dist b x) ^ 2 ≤ (dist a b * t) ^ 2 →
      6 * dist x z + dist a b * (1 - t ^ 2) ≤
        Real.sqrt 10 * ((1 - t) * dist a x + (1 + t) * dist b x) := by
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
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hd)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  linarith only [hc, mul_le_mul_of_nonneg_right hx ht',
    sq_nonneg (2 * dist x z - 3 * (dist a b * (1 - t ^ 2)))]

/-- When `u` has the largest absolute distance difference, route the two
pairs incident to `u` via the same point and the last pair via its reflection.
Retaining the positive slack `(√10 - 3) * dist a b * t^2` yields both the
homogeneous inequality and the quantitative imbalance bound simultaneously. -/
private theorem five_point_first_slack (a b u v w : X)
    (hv : (dist a v - dist b v) ^ 2 ≤ (dist a u - dist b u) ^ 2)
    (hw : (dist a w - dist b w) ^ 2 ≤ (dist a u - dist b u) ^ 2) :
    3 * (dist a b + dist u v + dist v w + dist w u) ≤
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) ∧
    (Real.sqrt 10 - 3) * (dist a u - dist b u) ^ 2 ≤
      dist a b *
        (Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (dist a b + dist u v + dist v w + dist w u)) := by
  obtain ⟨t, he, ht⟩ : ∃ t : ℝ, dist a b * t = dist a u - dist b u ∧ |t| ≤ 1 := by
    have hd := abs_dist_sub_le a b u
    rcases dist_nonneg (x := a) (y := b) |>.eq_or_lt with hab | hab
    · rw [← hab] at hd
      exact ⟨0, by rw [mul_zero, abs_nonpos_iff.mp hd], by norm_num⟩
    · refine ⟨(dist a u - dist b u) / dist a b, mul_div_cancel₀ _ hab.ne', ?_⟩
      rw [abs_div, abs_of_pos hab, div_le_iff₀ hab, one_mul]
      exact hd
  obtain ⟨p, hp⟩ := segment_bound h a b t ht
  obtain ⟨q, hq⟩ := segment_bound h a b (-t) (by rwa [abs_neg])
  rw [he] at hp
  simp only [mul_neg, neg_sq, he] at hq
  have hraw :
      (Real.sqrt 10 - 3) * (dist a b * t ^ 2) ≤
        Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (dist a b + dist u v + dist v w + dist w u) := by
    have hmul : 2 * Real.sqrt 10 * t * (dist a u - dist b u) =
        2 * Real.sqrt 10 * (dist a b * t ^ 2) := by
      rw [← he]; ring
    linarith only [hp u le_rfl, hp v hv, hp w hw, hq v hv, hq w hw, hmul,
      dist_triangle_right u v p, dist_triangle_right v w q, dist_triangle_right w u p]
  have hs : 0 ≤ Real.sqrt 10 - 3 := by linarith only [three_lt_sqrt_ten]
  refine ⟨?_, ?_⟩
  · have hnn : 0 ≤ (Real.sqrt 10 - 3) * (dist a b * t ^ 2) :=
      mul_nonneg hs (mul_nonneg dist_nonneg (sq_nonneg t))
    linarith only [hraw, hnn]
  · have hmul := mul_le_mul_of_nonneg_left hraw (dist_nonneg (x := a) (y := b))
    have hsq : dist a b * ((Real.sqrt 10 - 3) * (dist a b * t ^ 2)) =
        (Real.sqrt 10 - 3) * (dist a u - dist b u) ^ 2 := by
      rw [← he]; ring
    linarith only [hmul, hsq]

/-- Sharp homogeneous bound on all five-point configurations in any space
with CAT(0) segments. Coincident points, including `a = b`, are allowed. -/
theorem five_point_of_segments (a b u v w : X) :
    3 * (dist a b + dist u v + dist v w + dist w u) ≤
      Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) := by
  rcases le_total ((dist a v - dist b v) ^ 2) ((dist a u - dist b u) ^ 2) with hv | hu
  · rcases le_total ((dist a w - dist b w) ^ 2) ((dist a u - dist b u) ^ 2) with hw | hu
    · exact (five_point_first_slack h a b u v w hv hw).1
    · linarith only [(five_point_first_slack h a b w u v hu (hv.trans hu)).1]
  · rcases le_total ((dist a w - dist b w) ^ 2) ((dist a v - dist b v) ^ 2) with hw | hv
    · linarith only [(five_point_first_slack h a b v w u hw hu).1]
    · linarith only [(five_point_first_slack h a b w u v (hu.trans hv) hv).1]

/-- Quantitative stability bound in division-free form: the squared maximum
imbalance across `{u, v, w}` is controlled by `dist a b` times the linear
five-point slack. Valid for all five-tuples, including `dist a b = 0` and
coincident points. -/
theorem five_point_quantitative (a b u v w : X) :
    (Real.sqrt 10 - 3) *
        (max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|)) ^ 2 ≤
      dist a b *
        (Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (dist a b + dist u v + dist v w + dist w u)) := by
  have hsq_iff (x y : ℝ) : |x| ≤ |y| ↔ x ^ 2 ≤ y ^ 2 := by
    rw [← sq_abs x, ← sq_abs y]
    exact (sq_le_sq₀ (abs_nonneg x) (abs_nonneg y)).symm
  rcases le_total |dist a v - dist b v| |dist a u - dist b u| with hvu | huv
  · rcases le_total |dist a w - dist b w| |dist a u - dist b u| with hwu | huw
    · have hmax : max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|) =
          |dist a u - dist b u| := max_eq_left (max_le hvu hwu)
      rw [hmax, sq_abs]
      exact (five_point_first_slack h a b u v w ((hsq_iff _ _).mp hvu) ((hsq_iff _ _).mp hwu)).2
    · have hmax : max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|) =
          |dist a w - dist b w| := by
        rw [max_eq_right (hvu.trans huw), max_eq_right huw]
      rw [hmax, sq_abs]
      have hvw : (dist a v - dist b v) ^ 2 ≤ (dist a w - dist b w) ^ 2 :=
        (hsq_iff _ _).mp (hvu.trans huw)
      have h1 := (five_point_first_slack h a b w u v ((hsq_iff _ _).mp huw) hvw).2
      have hT : dist a b + dist w u + dist u v + dist v w =
          dist a b + dist u v + dist v w + dist w u := by ring
      have hW : dist a w + dist a u + dist a v + dist b w + dist b u + dist b v =
          dist a u + dist a v + dist a w + dist b u + dist b v + dist b w := by ring
      rwa [hT, hW] at h1
  · rcases le_total |dist a w - dist b w| |dist a v - dist b v| with hwv | hvw
    · have hmax : max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|) =
          |dist a v - dist b v| := by
        rw [max_eq_left hwv, max_eq_right huv]
      rw [hmax, sq_abs]
      have h1 := (five_point_first_slack h a b v w u ((hsq_iff _ _).mp hwv) ((hsq_iff _ _).mp huv)).2
      have hT : dist a b + dist v w + dist w u + dist u v =
          dist a b + dist u v + dist v w + dist w u := by ring
      have hW : dist a v + dist a w + dist a u + dist b v + dist b w + dist b u =
          dist a u + dist a v + dist a w + dist b u + dist b v + dist b w := by ring
      rwa [hT, hW] at h1
    · have hmax : max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|) =
          |dist a w - dist b w| := by
        rw [max_eq_right hvw, max_eq_right (huv.trans hvw)]
      rw [hmax, sq_abs]
      have huw : (dist a u - dist b u) ^ 2 ≤ (dist a w - dist b w) ^ 2 :=
        (hsq_iff _ _).mp (huv.trans hvw)
      have h1 := (five_point_first_slack h a b w u v huw ((hsq_iff _ _).mp hvw)).2
      have hT : dist a b + dist w u + dist u v + dist v w =
          dist a b + dist u v + dist v w + dist w u := by ring
      have hW : dist a w + dist a u + dist a v + dist b w + dist b u + dist b v =
          dist a u + dist a v + dist a w + dist b u + dist b v + dist b w := by ring
      rwa [hT, hW] at h1

/-- Pointwise imbalance stability bound for each of `u, v, w`. -/
theorem five_point_imbalance_bound (a b u v w : X) :
    (Real.sqrt 10 - 3) * (dist a u - dist b u) ^ 2 ≤
      dist a b *
        (Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (dist a b + dist u v + dist v w + dist w u)) ∧
    (Real.sqrt 10 - 3) * (dist a v - dist b v) ^ 2 ≤
      dist a b *
        (Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (dist a b + dist u v + dist v w + dist w u)) ∧
    (Real.sqrt 10 - 3) * (dist a w - dist b w) ^ 2 ≤
      dist a b *
        (Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (dist a b + dist u v + dist v w + dist w u)) := by
  have hq := five_point_quantitative h a b u v w
  have hs : 0 ≤ Real.sqrt 10 - 3 := by linarith only [three_lt_sqrt_ten]
  let M := max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|)
  have bound {z : ℝ} (hz : |z| ≤ M) : (Real.sqrt 10 - 3) * z ^ 2 ≤
      dist a b *
        (Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
          3 * (dist a b + dist u v + dist v w + dist w u)) := by
    have hsq : z ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs z]
      exact pow_le_pow_left₀ (abs_nonneg z) hz 2
    exact (mul_le_mul_of_nonneg_left hsq hs).trans hq
  exact ⟨bound (le_max_left _ _),
    bound (le_max_of_le_right (le_max_left _ _)),
    bound (le_max_of_le_right (le_max_right _ _))⟩

/-- Near-extremizer corollary: small additive five-point slack forces every
imbalance `(dist a x - dist b x)^2` to be proportionally small. -/
theorem five_point_near_extremizer (a b u v w : X) {ε : ℝ}
    (hε : Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
      3 * (dist a b + dist u v + dist v w + dist w u) ≤ ε) :
    (max |dist a u - dist b u| (max |dist a v - dist b v| |dist a w - dist b w|)) ^ 2 ≤
      dist a b * ε / (Real.sqrt 10 - 3) := by
  have hpos : 0 < Real.sqrt 10 - 3 := sub_pos.mpr three_lt_sqrt_ten
  rw [le_div_iff₀ hpos, mul_comm _ (Real.sqrt 10 - 3)]
  exact (five_point_quantitative h a b u v w).trans
    (mul_le_mul_of_nonneg_left hε dist_nonneg)

theorem five_point_near_extremizer_imbalance (a b u v w : X) {ε : ℝ}
    (hε : Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
      3 * (dist a b + dist u v + dist v w + dist w u) ≤ ε) :
    (dist a u - dist b u) ^ 2 ≤ dist a b * ε / (Real.sqrt 10 - 3) ∧
    (dist a v - dist b v) ^ 2 ≤ dist a b * ε / (Real.sqrt 10 - 3) ∧
    (dist a w - dist b w) ^ 2 ≤ dist a b * ε / (Real.sqrt 10 - 3) := by
  have hpos : 0 < Real.sqrt 10 - 3 := sub_pos.mpr three_lt_sqrt_ten
  obtain ⟨hu, hv, hw⟩ := five_point_imbalance_bound h a b u v w
  have step {z : ℝ}
      (hz : (Real.sqrt 10 - 3) * z ^ 2 ≤
        dist a b *
          (Real.sqrt 10 * (dist a u + dist a v + dist a w + dist b u + dist b v + dist b w) -
            3 * (dist a b + dist u v + dist v w + dist w u))) :
      z ^ 2 ≤ dist a b * ε / (Real.sqrt 10 - 3) := by
    rw [le_div_iff₀ hpos, mul_comm _ (Real.sqrt 10 - 3)]
    exact hz.trans (mul_le_mul_of_nonneg_left hε dist_nonneg)
  exact ⟨step hu, step hv, step hw⟩

end Segments

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The difference of the two sides is the squared norm of six times the
difference of the centroids of the two groups. -/
private theorem hilbert_energy (a b u v w : H) :
    9 * dist a b ^ 2 + 4 * (dist u v ^ 2 + dist v w ^ 2 + dist w u ^ 2) ≤
      6 * (dist a u ^ 2 + dist a v ^ 2 + dist a w ^ 2 +
        dist b u ^ 2 + dist b v ^ 2 + dist b w ^ 2) := by
  have h := sq_nonneg ‖(3 : ℝ) • (a + b) - (2 : ℝ) • (u + v + w)‖
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_right, real_inner_comm] at h ⊢
  linarith only [h]

/-- The upper bound only uses the real inner product and the six link budgets. -/
theorem hilbert_le (a b u v w : H) (hau : dist a u ≤ 1) (hav : dist a v ≤ 1)
    (haw : dist a w ≤ 1) (hbu : dist b u ≤ 1) (hbv : dist b v ≤ 1) (hbw : dist b w ≤ 1) :
    dist a b + dist u v + dist v w + dist w u ≤ Real.sqrt 31 := by
  have unit {x y : H} (h : dist x y ≤ 1) : dist x y ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ dist_nonneg h 2
  have energy : 9 * dist a b ^ 2 + 4 * (dist u v ^ 2 + dist v w ^ 2 + dist w u ^ 2) ≤ 36 := by
    linarith only [hilbert_energy a b u v w, unit hau, unit hav, unit haw, unit hbu, unit hbv, unit hbw]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)]
  linarith only [energy, sq_nonneg (9 * dist a b - 4 * dist u v),
    sq_nonneg (9 * dist a b - 4 * dist v w), sq_nonneg (9 * dist a b - 4 * dist w u),
    sq_nonneg (dist u v - dist v w), sq_nonneg (dist v w - dist w u),
    sq_nonneg (dist w u - dist u v)]

private theorem dist_three_sq (x y z x' y' z' : ℝ) :
    dist (!₂[x,y,z] : EuclideanSpace ℝ (Fin 3)) !₂[x',y',z'] ^ 2 =
      (x - x') ^ 2 + (y - y') ^ 2 + (z - z') ^ 2 := by
  norm_num [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs, Fin.sum_univ_succ, add_assoc]

/-- An equilateral triangle in the perpendicular bisector plane realizes
equality in the Hilbert bound, with all six cross distances exactly one. -/
theorem hilbert_attains :
    ∃ a b u v w : EuclideanSpace ℝ (Fin 3),
      dist a u = 1 ∧ dist a v = 1 ∧ dist a w = 1 ∧
      dist b u = 1 ∧ dist b v = 1 ∧ dist b w = 1 ∧
      dist a b + dist u v + dist v w + dist w u = Real.sqrt 31 := by
  let r := Real.sqrt 31 / 31
  let s := Real.sqrt (27 / 124)
  have hr : r ^ 2 = 1 / 31 := by
    unfold r
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)]
    norm_num
  have hs : s ^ 2 = 27 / 124 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := by unfold r; positivity
  let a : EuclideanSpace ℝ (Fin 3) := !₂[-2 * r, 0, 0]
  let b : EuclideanSpace ℝ (Fin 3) := !₂[2 * r, 0, 0]
  let u : EuclideanSpace ℝ (Fin 3) := !₂[0, 2 * s, 0]
  let v : EuclideanSpace ℝ (Fin 3) := !₂[0, -s, 9 * r / 2]
  let w : EuclideanSpace ℝ (Fin 3) := !₂[0, -s, -9 * r / 2]
  have edges : dist a b = 4 * r ∧ dist u v = 9 * r ∧ dist v w = 9 * r ∧ dist w u = 9 * r := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
      rw [dist_three_sq]
      linarith only [hr, hs]
  obtain ⟨hab, huv, hvw, hwu⟩ := edges
  refine ⟨a, b, u, v, w, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hab, huv, hvw, hwu]; unfold r; ring⟩
  all_goals
    apply (sq_eq_sq₀ dist_nonneg zero_le_one).mp
    rw [dist_three_sq]
    linarith only [hr, hs]

/-- Scores of five points in a single real Hilbert space with unit cross budgets. -/
def hilbertScores : Set ℝ :=
  {r | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (a b u v w : H),
    dist a u ≤ 1 ∧ dist a v ≤ 1 ∧ dist a w ≤ 1 ∧
    dist b u ≤ 1 ∧ dist b v ≤ 1 ∧ dist b w ≤ 1 ∧
    dist a b + dist u v + dist v w + dist w u = r}

theorem hilbert_maximum : IsGreatest hilbertScores (Real.sqrt 31) := by
  obtain ⟨a, b, u, v, w, au, av, aw, bu, bv, bw, score⟩ := hilbert_attains
  refine ⟨⟨EuclideanSpace ℝ (Fin 3), inferInstance, inferInstance, inferInstance,
    a, b, u, v, w, au.le, av.le, aw.le, bu.le, bv.le, bw.le, score⟩, ?_⟩
  rintro _ ⟨H, g, ip, complete, a, b, u, v, w, hau, hav, haw, hbu, hbv, hbw, rfl⟩
  exact hilbert_le a b u v w hau hav haw hbu hbv hbw

end Hilbert

#print axioms five_point_of_segments
#print axioms five_point_quantitative
#print axioms five_point_imbalance_bound
#print axioms five_point_near_extremizer
#print axioms five_point_near_extremizer_imbalance
#print axioms hilbert_le
#print axioms hilbert_attains
#print axioms hilbert_maximum

end NATG.K23
