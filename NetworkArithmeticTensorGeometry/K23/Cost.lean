import NetworkArithmeticTensorGeometry.K23.Book
import NetworkArithmeticTensorGeometry.K23.Geometry

/-! # Matching primal and single spectral prices for the five-point problem -/

noncomputable section

open OAI.LinearAlgebra.SpectralBooks SiteTensor
namespace NATG

/-- Weak duality for any one rescaled point against a simultaneous rate vector. -/
theorem Network.price_le_of_spectralFeasible {V E K : Type} [Fintype V] [Nonempty V]
    [DecidableEq V] [Fintype E] [Field K] (N : Network V E) {T : Raw.{0} V K}
    {x : E → ℝ} (hx : N.SpectralFeasible T x) (φ : SpectralPoint V K) {c : ℝ}
    (hc : 0 ≤ c) (he : ∀ e, φ.diversity c {N.left e, N.right e} ≤ N.price e) :
    rawLogPrice φ c T ≤ ∑ e, N.price e * x e := by
  have h := mul_le_mul_of_nonneg_left (hx.2 φ) hc
  rw [Finset.mul_sum] at h
  simp only [wirePrice, SpectralPoint.diversity, maskDiagonalPrice, rawLogPrice, one_mul,
    ← mul_assoc] at h
  exact h.trans (Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (he e) (hx.1 e))

namespace K23

variable (K : Type) [Field K]

/-- One and the same vector works against every normalized spectral point,
including those that identify sites in the metric quotient. -/
theorem uniform_feasible :
    net.SpectralFeasible (target.tensor K) (fun _ => Real.sqrt 10 / 3) := by
  refine ⟨fun _ => by positivity, fun φ => ?_⟩
  obtain ⟨X, _, _, f, hf, h⟩ := φ.catZero_realization
  have hi := five_point_of_segments h (f a) (f b) (f u) (f v) (f w)
  simp only [hf] at hi
  rw [price_target, ← Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Network.wirePrice, net]
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num), mul_comm _ (3 : ℝ), mul_comm _ (Real.sqrt 10)]
  simp only [add_assoc] at hi ⊢
  exact hi

theorem uniform_cost : ∑ e, net.price e * (Real.sqrt 10 / 3) = 2 * Real.sqrt 10 := by
  simp [net, Edge]
  ring

theorem uniform_mem : 2 * Real.sqrt 10 ∈ net.spectralPrices (target.tensor K) :=
  ⟨_, uniform_feasible K, uniform_cost⟩

/-- Arbitrarily fine exact block rates, without a coefficient height bound. -/
theorem uniform_achievable :
    net.AchievableRate (target.tensor K) (fun _ => Real.sqrt 10 / 3) :=
  net.achievable_of_spectral _ (target.nonzero K) (uniform_feasible K)

/-- One price with a common nonnegative scale and the six unit budgets. -/
def singlePrices : Set ℝ :=
  {r | ∃ φ : SpectralPoint Site K, ∃ c : ℝ, 0 ≤ c ∧
    (∀ e, φ.diversity c {net.left e, net.right e} ≤ net.price e) ∧
    rawLogPrice φ c (target.tensor K) = r}

variable {K}

/-- Every single-price lower bound is bounded by every feasible total. -/
theorem single_le_total {s t : ℝ} (hs : s ∈ singlePrices K)
    (ht : t ∈ net.spectralPrices (target.tensor K)) : s ≤ t := by
  obtain ⟨φ, c, hc, he, rfl⟩ := hs
  obtain ⟨x, hx, rfl⟩ := ht
  exact net.price_le_of_spectralFeasible hx φ hc he

theorem optima_of_book (P : SpectralPlacementPrices K (Book ℝ)) :
    IsGreatest (singlePrices K) (2 * Real.sqrt 10) ∧
    IsLeast (net.spectralPrices (target.tensor K)) (2 * Real.sqrt 10) := by
  obtain ⟨φ, c, hc, he, h⟩ := certificate_of_book P
  have hl : 2 * Real.sqrt 10 ∈ singlePrices K := ⟨φ, c, hc, fun e => (he e).le, h⟩
  exact ⟨⟨hl, fun _ hs => single_le_total hs (uniform_mem K)⟩,
    ⟨uniform_mem K, fun _ ht => single_le_total hl ht⟩⟩

end K23
end NATG

#print axioms NATG.Network.price_le_of_spectralFeasible
#print axioms NATG.K23.uniform_feasible
#print axioms NATG.K23.uniform_achievable
#print axioms NATG.K23.single_le_total
#print axioms NATG.K23.optima_of_book
