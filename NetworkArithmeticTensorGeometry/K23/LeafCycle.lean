import NetworkArithmeticTensorGeometry.K23.Quadrilateral

/-! # Reverse counterexample (CE19): leaf-augmented 4-cycle C₄⁺

The shortest-path metric on the 5-vertex leaf-augmented 4-cycle decomposes as a
sum of three elementary cuts, so it satisfies the strong five-point inequality
`T ≤ W` (and hence `3 * T ≤ √10 * W`) on all ordered 5-tuples, including
repetitions. Yet its embedded 4-cycle violates the unweighted squared
quadrilateral inequality. Combined with `Quadrilateral` (CE8), the two
inequalities are logically incomparable on five-point metric spaces.
-/

noncomputable section

namespace NATG.K23.LeafCycle

open OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- Elementary cut pseudometric associated with a boolean shore indicator. -/
def cutDist {α : Type*} (S : α → Bool) (x y : α) : ℝ :=
  if S x = S y then 0 else 1

/-- Exact integer slack identity for any cut pseudometric on any ordered
5-tuple (including repetitions): `W - T = (r - s) * (r - s + 1)`. -/
theorem cutDist_five_point_slack {α : Type*} (S : α → Bool) (a b u v w : α) :
    (cutDist S a u + cutDist S a v + cutDist S a w +
      cutDist S b u + cutDist S b v + cutDist S b w) -
    (cutDist S a b + cutDist S u v + cutDist S v w + cutDist S w u) =
      ((((if S a then (1 : ℤ) else 0) + (if S b then 1 else 0) -
          ((if S u then 1 else 0) + (if S v then 1 else 0) + (if S w then 1 else 0))) *
        ((if S a then (1 : ℤ) else 0) + (if S b then 1 else 0) -
          ((if S u then 1 else 0) + (if S v then 1 else 0) + (if S w then 1 else 0)) + 1) : ℤ) : ℝ) := by
  unfold cutDist
  cases S a <;> cases S b <;> cases S u <;> cases S v <;> cases S w <;> norm_num

/-- Every elementary cut pseudometric satisfies `T ≤ W` on all ordered
5-tuples, including repetitions. -/
theorem cutDist_five_point_le {α : Type*} (S : α → Bool) (a b u v w : α) :
    cutDist S a b + cutDist S u v + cutDist S v w + cutDist S w u ≤
      cutDist S a u + cutDist S a v + cutDist S a w +
      cutDist S b u + cutDist S b v + cutDist S b w := by
  rw [← sub_nonneg, cutDist_five_point_slack]
  set d : ℤ := (if S a then (1 : ℤ) else 0) + (if S b then 1 else 0) -
    ((if S u then 1 else 0) + (if S v then 1 else 0) + (if S w then 1 else 0))
  have hd : (0 : ℤ) ≤ d * (d + 1) := by
    rcases le_or_gt 0 d with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
  exact_mod_cast hd

theorem cutDist_nonneg {α : Type*} (S : α → Bool) (x y : α) : 0 ≤ cutDist S x y := by
  unfold cutDist
  split_ifs <;> norm_num

/-- Any finite nonnegative linear combination of cut pseudometrics satisfies
`T ≤ W` on all ordered 5-tuples. -/
theorem cutCone_five_point_le {α ι : Type*} (s : Finset ι) (S : ι → α → Bool)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (a b u v w' : α) :
    let d := fun x y => ∑ i ∈ s, w i * cutDist (S i) x y
    d a b + d u v + d v w' + d w' u ≤
      d a u + d a v + d a w' + d b u + d b v + d b w' := by
  dsimp only
  simp only [← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (cutDist_five_point_le (S i) a b u v w') (hw i hi)

/-- Any finite nonnegative linear combination of cut pseudometrics satisfies
the homogeneous linear five-point inequality `3 * T ≤ √10 * W`. -/
theorem cutCone_five_point {α ι : Type*} (s : Finset ι) (S : ι → α → Bool)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    FivePointInequality (fun x y => ∑ i ∈ s, w i * cutDist (S i) x y) := by
  intro a b u v w'
  have hle := cutCone_five_point_le s S w hw a b u v w'
  have hd_nonneg (x y : α) : 0 ≤ ∑ i ∈ s, w i * cutDist (S i) x y :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (cutDist_nonneg (S i) x y)
  have hW : 0 ≤ (∑ i ∈ s, w i * cutDist (S i) a u) + (∑ i ∈ s, w i * cutDist (S i) a v) +
      (∑ i ∈ s, w i * cutDist (S i) a w') + (∑ i ∈ s, w i * cutDist (S i) b u) +
      (∑ i ∈ s, w i * cutDist (S i) b v) + (∑ i ∈ s, w i * cutDist (S i) b w') := by
    linarith only [hd_nonneg a u, hd_nonneg a v, hd_nonneg a w',
      hd_nonneg b u, hd_nonneg b v, hd_nonneg b w']
  have hs : (3 : ℝ) ≤ Real.sqrt 10 := by
    have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
    nlinarith [Real.sqrt_nonneg 10]
  nlinarith only [hle, hW, hs]

/-- Shortest-path distance matrix of the leaf-augmented 4-cycle C₄⁺ on `Fin 5`,
with 4-cycle `0 - 1 - 2 - 3 - 0` and pendant edge `0 - 4`. -/
def length : Fin 5 → Fin 5 → ℕ :=
  ![![0, 1, 2, 1, 1],
    ![1, 0, 1, 2, 2],
    ![2, 1, 0, 1, 3],
    ![1, 2, 1, 0, 2],
    ![1, 2, 3, 2, 0]]

@[instance_reducible] def metric : MetricSpace (Fin 5) where
  dist x y := length x y
  dist_self x := by
    exact_mod_cast (show ∀ i : Fin 5, length i i = 0 by decide) x
  dist_comm x y := by
    exact_mod_cast (show ∀ i j : Fin 5, length i j = length j i by decide) x y
  dist_triangle x y z := by
    exact_mod_cast (show ∀ i j k : Fin 5, length i k ≤ length i j + length j k by decide) x y z
  eq_of_dist_eq_zero {x y} h := by
    exact (show ∀ i j : Fin 5, length i j = 0 → i = j by decide) x y (by exact_mod_cast h)

/-- The three unit-weight cuts `S₁ = {1, 2}`, `S₂ = {2, 3}`, `S₃ = {4}`. -/
def cut1 (x : Fin 5) : Bool := x == 1 || x == 2
def cut2 (x : Fin 5) : Bool := x == 2 || x == 3
def cut3 (x : Fin 5) : Bool := x == 4

private def cutNat (S : Fin 5 → Bool) (x y : Fin 5) : ℕ :=
  if S x = S y then 0 else 1

private theorem cutNat_cast (S : Fin 5 → Bool) (x y : Fin 5) :
    (cutNat S x y : ℝ) = cutDist S x y := by
  unfold cutNat cutDist
  split_ifs <;> simp

/-- Exact cut decomposition `d(x, y) = δ_{S₁}(x, y) + δ_{S₂}(x, y) + δ_{S₃}(x, y)`. -/
theorem cut_decomposition (x y : Fin 5) :
    metric.dist x y = cutDist cut1 x y + cutDist cut2 x y + cutDist cut3 x y := by
  have hnat : ∀ i j : Fin 5, length i j = cutNat cut1 i j + cutNat cut2 i j + cutNat cut3 i j := by
    decide
  change (length x y : ℝ) = _
  rw [hnat x y]
  push_cast
  rw [cutNat_cast, cutNat_cast, cutNat_cast]

/-- C₄⁺ satisfies the strong linear five-point inequality `T ≤ W` on every
ordered 5-tuple (including repetitions). -/
theorem five_point_strong (a b u v w : Fin 5) :
    metric.dist a b + metric.dist u v + metric.dist v w + metric.dist w u ≤
      metric.dist a u + metric.dist a v + metric.dist a w +
      metric.dist b u + metric.dist b v + metric.dist b w := by
  simp only [cut_decomposition]
  linarith only [cutDist_five_point_le cut1 a b u v w,
    cutDist_five_point_le cut2 a b u v w,
    cutDist_five_point_le cut3 a b u v w]

/-- C₄⁺ satisfies the homogeneous linear five-point inequality `3 * T ≤ √10 * W`
on every ordered 5-tuple. -/
theorem five_point : FivePointInequality metric.dist := by
  intro a b u v w
  have hle := five_point_strong a b u v w
  have hnn (x y : Fin 5) : 0 ≤ metric.dist x y := Nat.cast_nonneg (length x y)
  have hW : 0 ≤ metric.dist a u + metric.dist a v + metric.dist a w +
      metric.dist b u + metric.dist b v + metric.dist b w := by
    linarith only [hnn a u, hnn a v, hnn a w, hnn b u, hnn b v, hnn b w]
  have hs : (3 : ℝ) ≤ Real.sqrt 10 := by
    have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
    nlinarith [Real.sqrt_nonneg 10]
  nlinarith only [hle, hW, hs]

/-- The embedded 4-cycle `(0, 1, 2, 3)` violates the unweighted squared
quadrilateral inequality: `2² + 2² = 8 > 4 = 1² + 1² + 1² + 1²`. -/
theorem violates_quadrilateral : ¬ SquaredQuadrilateral metric.dist := by
  intro hq
  have h := hq 0 1 2 3
  have hv : length 0 2 = 2 ∧ length 1 3 = 2 ∧ length 0 1 = 1 ∧
      length 1 2 = 1 ∧ length 2 3 = 1 ∧ length 3 0 = 1 := by decide
  change (length 0 2 : ℝ) ^ 2 + (length 1 3 : ℝ) ^ 2 ≤
    (length 0 1 : ℝ) ^ 2 + (length 1 2 : ℝ) ^ 2 + (length 2 3 : ℝ) ^ 2 + (length 3 0 : ℝ) ^ 2 at h
  rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2] at h
  norm_num at h

/-- C₄⁺ cannot be realized by any rescaled normalized spectral point over any
field (for any real scale `c`, since `φ.quadrilateral c` holds unconditionally). -/
theorem no_spectral_realization {K : Type} [Field K] (φ : SpectralPoint (Fin 5) K)
    (c : ℝ) : ¬ ∀ i j, φ.diversity c {i, j} = metric.dist i j := by
  intro he
  apply violates_quadrilateral
  simpa only [SquaredQuadrilateral, he] using φ.quadrilateral c

/-- On five-point metric spaces, the unweighted squared quadrilateral
inequality and the linear five-point inequality are logically incomparable:
CE8 (`Quadrilateral.metric`) passes the first and fails the second, while
CE19 (`LeafCycle.metric`) passes the second and fails the first. -/
theorem incomparable :
    (∃ (V : Type) (_ : Fintype V) (M : MetricSpace V), Fintype.card V = 5 ∧
      SquaredQuadrilateral M.dist ∧ ¬ FivePointInequality M.dist) ∧
    (∃ (V : Type) (_ : Fintype V) (M : MetricSpace V), Fintype.card V = 5 ∧
      FivePointInequality M.dist ∧ ¬ SquaredQuadrilateral M.dist) :=
  ⟨⟨Site, inferInstance, Quadrilateral.metric, by decide,
      Quadrilateral.passes, fun hf => Quadrilateral.violates.not_ge (hf a b u v w)⟩,
   ⟨Fin 5, inferInstance, metric, Fintype.card_fin 5, five_point, violates_quadrilateral⟩⟩

#print axioms cutDist_five_point_slack
#print axioms cutDist_five_point_le
#print axioms cutCone_five_point_le
#print axioms cutCone_five_point
#print axioms cut_decomposition
#print axioms five_point_strong
#print axioms five_point
#print axioms violates_quadrilateral
#print axioms no_spectral_realization
#print axioms incomparable

end NATG.K23.LeafCycle
