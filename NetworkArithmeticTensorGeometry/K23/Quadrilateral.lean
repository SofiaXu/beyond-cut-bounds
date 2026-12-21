import NetworkArithmeticTensorGeometry.K23.Basic
import NetworkArithmeticTensorGeometry.K23.Geometry

/-! # The squared quadrilateral condition alone is too weak

An integer metric passes every quadrilateral test but violates the sharp
linear five-point inequality. Thus the CAT(0) segment input matters.
-/

noncomputable section
namespace NATG.K23.Quadrilateral
open OAI.LinearAlgebra.SpectralBooks.SiteTensor

/-- The within-group distances are 12 and 34. The cross distances from
a and b are respectively 19 and 17. -/
def length (x y : Site) : ℕ :=
  if x = y then 0 else
  match x, y with
  | .inl _, .inl _ => 12
  | .inr _, .inr _ => 34
  | .inl i, .inr _ | .inr _, .inl i => if i = 0 then 19 else 17

@[instance_reducible] def metric : MetricSpace Site where
  dist x y := length x y
  dist_self x := by simp [length]
  dist_comm x y := by
    exact_mod_cast (show ∀ i j, length i j = length j i by decide) x y
  dist_triangle x y z := by
    exact_mod_cast (show ∀ i j k, length i k ≤ length i j + length j k by decide) x y z
  eq_of_dist_eq_zero {x y} h := by
    exact (show ∀ i j, length i j = 0 → i = j by decide) x y (by exact_mod_cast h)

theorem passes : SquaredQuadrilateral metric.dist := by
  have hall : ∀ i j k l, length i k ^ 2 + length j l ^ 2 ≤
      length i j ^ 2 + length j k ^ 2 + length k l ^ 2 + length l i ^ 2 := by decide
  intro i j k l
  change (length i k : ℝ) ^ 2 + (length j l : ℝ) ^ 2 ≤
    (length i j : ℝ) ^ 2 + (length j k : ℝ) ^ 2 + (length k l : ℝ) ^ 2 + (length l i : ℝ) ^ 2
  exact_mod_cast hall i j k l

theorem violates :
    Real.sqrt 10 * (metric.dist a u + metric.dist a v + metric.dist a w +
      metric.dist b u + metric.dist b v + metric.dist b w) <
    3 * (metric.dist a b + metric.dist u v + metric.dist v w + metric.dist w u) := by
  change Real.sqrt 10 * (19 + 19 + 19 + 17 + 17 + 17) < 3 * (12 + 34 + 34 + 34)
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

theorem no_spectral_realization {K : Type} [Field K] (φ : SpectralPoint Site K)
    {c : ℝ} (hc : 0 ≤ c) : ¬∀ i j, φ.diversity c {i, j} = metric.dist i j := by
  intro he
  obtain ⟨X, _, _, f, hf, h⟩ := φ.catZero_realization
  have hd (i j : Site) : c * dist (f i) (f j) = metric.dist i j := by
    rw [hf, ← he]
    simp only [SpectralPoint.diversity, maskDiagonalPrice, rawLogPrice, one_mul]
  have hl := mul_le_mul_of_nonneg_left (five_point_of_segments h (f a) (f b) (f u) (f v) (f w)) hc
  rw [mul_left_comm c, mul_left_comm c (Real.sqrt 10)] at hl
  simp only [mul_add c, hd] at hl
  exact violates.not_ge hl

#print axioms passes
#print axioms violates
#print axioms no_spectral_realization

end NATG.K23.Quadrilateral
