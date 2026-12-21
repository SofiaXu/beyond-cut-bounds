import NetworkArithmeticTensorGeometry.WireBridge
import NetworkArithmeticTensorGeometry.Arithmetic.Optimal
import OAI.Computability.VPVNP.WireCATZero

/-! # CAT(0) constraint and the difference between one price and all prices -/

open OAI.Computability.VPVNP SpectralGeometry
open OAI.LinearAlgebra.SpectralBooks SiteTensor
namespace NATG

theorem quadrilateral_of_segments {X : Type*} {V : Type} [MetricSpace X] (h : HasCATZeroSegments X)
    (f : V → X) : SquaredQuadrilateral (fun x y => dist (f x) (f y)) := by
  intro a b u v
  obtain ⟨m,hm⟩ := h (f a) (f u) (1/2) (by norm_num) (by norm_num)
  have hb := hm (f b)
  have hv := hm (f v)
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle (f b) m (f v)) 2
  rw [dist_comm (f b) (f a)] at hb
  rw [dist_comm (f v) (f u)] at hv
  rw [dist_comm m (f v)] at ht
  nlinarith only [hb, hv, ht, sq_nonneg (dist (f b) m - dist (f v) m)]

namespace SpectralPoint
variable {V K : Type} [Fintype V] [Nonempty V] [Field K] [DecidableEq V]
  (φ : SpectralPoint V K)

/-- The map need not be injective. The metric quotient is realized isometrically. -/
theorem catZero_realization :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (f : V → X),
      (∀ i j, dist (f i) (f j) = φ.diversity 1 {i,j}) ∧ HasCATZeroSegments X := by
  have : Nontrivial V := (nonempty_iff V K).mp ⟨φ⟩
  obtain ⟨X,hX,hc,f,hf,_,hg⟩ := φ.toWire.exists_catZero_completion
  exact ⟨X,hX,hc,f,fun i j => (hf i j).trans (φ.wire_distance i j),hg⟩

theorem quadrilateral (c : ℝ) : SquaredQuadrilateral (fun i j => φ.diversity c {i,j}) := by
  obtain ⟨X,_,_,f,hf,h⟩ := φ.catZero_realization
  intro a b u v
  have hq := quadrilateral_of_segments h f a b u v
  simp only [hf] at hq
  have scale (i j : V) : φ.diversity c {i,j} = c * φ.diversity 1 {i,j} := by
    unfold diversity maskDiagonalPrice rawLogPrice
    rw [one_mul]
  simp only [scale, mul_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left hq (sq_nonneg _)

end SpectralPoint

namespace SquareGap
open Network
variable {K : Type} [Field K] (φ : SpectralPoint (Fin 4) K)

theorem no_cycle_metric (c : ℝ) : ¬∀ i j, φ.diversity c {i,j} = unitCycle4.dist i j := by
  intro h
  apply unitCycle4.not_squaredQuadrilateral
  simpa only [SquaredQuadrilateral, h] using φ.quadrilateral c

theorem spectral_distortion {c D : ℝ}
    (lower : ∀ i j, unitCycle4.dist i j ≤ φ.diversity c {i,j})
    (upper : ∀ i j, φ.diversity c {i,j} ≤ D * unitCycle4.dist i j) : 2 ≤ D ^ 2 :=
  unitCycle4.distortion_sq_ge_two (φ.quadrilateral c) lower upper

theorem single_price_bound {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ i, φ.diversity c {i,i+1} ≤ 1) :
    rawLogPrice φ c (diagonals.tensor K) ≤ 2 * Real.sqrt 2 :=
  spectral_le_of_quadrilateral φ hc (φ.quadrilateral c) he

theorem single_price_gap {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ i, φ.diversity c {i,i+1} ≤ 1) :
    rawLogPrice φ c (diagonals.tensor K) < unitCycle4.spectralCost (diagonals.tensor K) := by
  rw [spectral_price]
  exact (single_price_bound φ hc he).trans_lt two_sqrt_two_lt_four

end SquareGap
end NATG

#print axioms OAI.Computability.VPVNP.WireTensor.SpectralPoint.exists_catZero_completion
#print axioms NATG.SpectralPoint.catZero_realization
#print axioms NATG.SpectralPoint.quadrilateral
#print axioms NATG.SquareGap.no_cycle_metric
#print axioms NATG.SquareGap.spectral_distortion
#print axioms NATG.SquareGap.single_price_gap
