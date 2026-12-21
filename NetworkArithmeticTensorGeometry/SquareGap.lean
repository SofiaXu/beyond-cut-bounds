import NetworkArithmeticTensorGeometry.Routing
import NetworkArithmeticTensorGeometry.Spectrum
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Opposite-pair traffic on the unit four-cycle

Two cuts with disjoint boundaries certify the full cost of two independent
binary labels. One real inner product space with unit edge budgets can certify
at most 2√2 by the squared quadrilateral inequality. The theorem about
individual spectral points below explicitly requires that inequality.
-/

noncomputable section

namespace NATG.SquareGap

open Network (unitCycle4)
open OAI.LinearAlgebra.SpectralBooks SiteTensor

/-- Independent binary labels on opposite vertex pairs. -/
def diagonals : SharedFamily (Fin 4) Bool where
  support j := if j then {0, 2} else {1, 3}
  occupied j := by cases j <;> exact Finset.insert_nonempty _ _
  dim _ := 2
  positive _ := by decide

def first : ProperCut (Fin 4) := ⟨{0, 1}, by decide⟩
def second : ProperCut (Fin 4) := ⟨{1, 2}, by decide⟩

theorem first_boundary : unitCycle4.cutBoundary first = {1, 3} := by decide
theorem second_boundary : unitCycle4.cutBoundary second = {0, 2} := by decide

private theorem demand_two (s : ProperCut (Fin 4))
    (h : ∀ j, Splits s.val (diagonals.support j)) : diagonals.demand s.val = 2 := by
  simp [SharedFamily.demand, SharedFamily.crossing, h]
  norm_num [diagonals, bits]

theorem first_demand : diagonals.demand first.val = 2 := by
  apply demand_two
  intro j
  cases j <;> simp [Splits, first, diagonals]

theorem second_demand : diagonals.demand second.val = 2 := by
  apply demand_two
  intro j
  cases j <;> simp [Splits, second, diagonals]

/-- Adding the two cut inequalities charges each physical edge once. -/
theorem cut_lower : 4 ≤ unitCycle4.cutBound (fun s => diagonals.demand s.val) := by
  obtain ⟨x, y, h⟩ := unitCycle4.cutLP_strong_duality (fun s => diagonals.demand s.val)
  rw [unitCycle4.cutBound_eq_of_optimal h]
  have ha := h.primal.2 first
  have hb := h.primal.2 second
  dsimp only at ha hb
  rw [first_demand, first_boundary] at ha
  rw [second_demand, second_boundary] at hb
  calc
    (4 : ℝ) = 2 + 2 := by norm_num
    _ ≤ (∑ e ∈ ({1, 3} : Finset (Fin 4)), x e) + ∑ e ∈ ({0, 2} : Finset (Fin 4)), x e :=
      add_le_add ha hb
    _ = ∑ e, x e := by
      rw [← Finset.sum_union (by decide), show ({1, 3} : Finset (Fin 4)) ∪ {0, 2} = .univ by decide]
    _ = _ := by simp [unitCycle4]

/-- For both pairs, network price and length coincide and the shortest path costs two. -/
theorem routingCost : unitCycle4.routingCost diagonals = 4 := by
  have h02 : unitCycle4.steiner unitCycle4.price {0, 2} = 2 :=
    (unitCycle4.steiner_pair 0 2).trans (unitCycle4.diagonal 0)
  have h13 : unitCycle4.steiner unitCycle4.price {1, 3} = 2 :=
    (unitCycle4.steiner_pair 1 3).trans (unitCycle4.diagonal 1)
  norm_num [Network.routingCost, diagonals, bits, h02, h13]

theorem cutBound : unitCycle4.cutBound (fun s => diagonals.demand s.val) = 4 := by
  have h := unitCycle4.bounds diagonals ℚ
  exact le_antisymm ((h.1.trans h.2).trans_eq routingCost) cut_lower

theorem minimum (K : Type) [Field K] : IsLeast (unitCycle4.achievable diagonals K) 4 := by
  refine ⟨routingCost ▸ unitCycle4.routingCost_mem diagonals K, ?_⟩
  rintro _ ⟨D, hD, hr, rfl⟩
  exact cut_lower.trans (unitCycle4.cut_bound_le_cost hr)

/-- The objective at any individual spectral point is the sum of its diagonal prices. -/
theorem price_diagonals {K : Type} [Field K] (φ : SpectralPoint (Fin 4) K) (c : ℝ) :
    rawLogPrice φ c (diagonals.tensor K) =
      φ.diversity c {0, 2} + φ.diversity c {1, 3} := by
  rw [φ.price_shared]
  simp [diagonals, bits]

theorem quadrilateral_le {d : Fin 4 → Fin 4 → ℝ} (hq : SquaredQuadrilateral d)
    (hn : ∀ i, 0 ≤ d i (i + 1)) (he : ∀ i, d i (i + 1) ≤ 1) :
    d 0 2 + d 1 3 ≤ 2 * Real.sqrt 2 := by
  have edge (i : Fin 4) : d i (i + 1) ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (hn i) (he i) 2
  have h01 : d 0 1 ^ 2 ≤ 1 := edge 0
  have h12 : d 1 2 ^ 2 ≤ 1 := edge 1
  have h23 : d 2 3 ^ 2 ≤ 1 := edge 2
  have h30 : d 3 0 ^ 2 ≤ 1 := edge 3
  have hsum : d 0 2 ^ 2 + d 1 3 ^ 2 ≤ 4 := by linarith [hq 0 1 2 3]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith [sq_nonneg (d 0 2 - d 1 3)]

theorem two_sqrt_two_lt_four : 2 * Real.sqrt 2 < 4 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- This implication requires the squared inequality for the chosen point. -/
theorem spectral_le_of_quadrilateral {K : Type} [Field K] (φ : SpectralPoint (Fin 4) K)
    {c : ℝ} (hc : 0 ≤ c) (hq : SquaredQuadrilateral (fun i j => φ.diversity c {i, j}))
    (he : ∀ i, φ.diversity c {i, i + 1} ≤ 1) :
    rawLogPrice φ c (diagonals.tensor K) ≤ 2 * Real.sqrt 2 := by
  rw [price_diagonals]
  exact quadrilateral_le hq (fun _ => (φ.diversity_isPseudoDiversity hc).nonneg _) he

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem hilbert_le (f : Fin 4 → H) (h : ∀ i, dist (f i) (f (i + 1)) ≤ 1) :
    dist (f 0) (f 2) + dist (f 1) (f 3) ≤ 2 * Real.sqrt 2 :=
  quadrilateral_le (innerProduct_quadrilateral f) (fun _ => dist_nonneg) h

theorem hilbert_gap (K : Type) [Field K] (f : Fin 4 → H)
    (h : ∀ i, dist (f i) (f (i + 1)) ≤ 1) :
    dist (f 0) (f 2) + dist (f 1) (f 3) < sInf (unitCycle4.achievable diagonals K) := by
  rw [(minimum K).csInf_eq]
  exact (hilbert_le f h).trans_lt two_sqrt_two_lt_four

/-- In the Euclidean plane the ordinary unit square attains the bound. -/
def square : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

theorem square_sides : ∀ i, dist (square i) (square (i + 1)) = 1 := by
  norm_num [Fin.forall_fin_succ, square, EuclideanSpace.dist_eq, Real.dist_eq, Fin.sum_univ_succ]

theorem square_attains :
    dist (square 0) (square 2) + dist (square 1) (square 3) = 2 * Real.sqrt 2 := by
  norm_num [square, EuclideanSpace.dist_eq, Real.dist_eq, Fin.sum_univ_succ, two_mul]

/-- Scores obtained by choosing a single arbitrary real Hilbert space, a
configuration of the four sites in it, and respecting every link budget. -/
def hilbertScores : Set ℝ :=
  {r | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H) (f : Fin 4 → H),
      (∀ i, dist (f i) (f (i + 1)) ≤ 1) ∧ dist (f 0) (f 2) + dist (f 1) (f 3) = r}

theorem hilbert_maximum : IsGreatest hilbertScores (2 * Real.sqrt 2) := by
  refine ⟨⟨EuclideanSpace ℝ (Fin 2), inferInstance, inferInstance, inferInstance,
    square, fun i => (square_sides i).le, square_attains⟩, ?_⟩
  rintro _ ⟨H, g, ip, complete, f, h, rfl⟩
  exact hilbert_le f h

theorem hilbert_strict_gap (K : Type) [Field K] :
    sSup hilbertScores < sInf (unitCycle4.achievable diagonals K) := by
  rw [hilbert_maximum.csSup_eq, (minimum K).csInf_eq]
  exact two_sqrt_two_lt_four

/-- One spectral price with a common nonnegative scale and the four unit edge budgets. -/
def singlePrices (K : Type) [Field K] : Set ℝ :=
  {r | ∃ φ : SpectralPoint (Fin 4) K, ∃ c : ℝ, 0 ≤ c ∧
    (∀ i, φ.diversity c {i, i + 1} ≤ 1) ∧
    rawLogPrice φ c (diagonals.tensor K) = r}

theorem square_injective : Function.Injective square := by
  intro i j h
  have h0 : square i 0 = square j 0 := congrFun (congrArg WithLp.ofLp h) 0
  have h1 : square i 1 = square j 1 := congrFun (congrArg WithLp.ofLp h) 1
  fin_cases i <;> fin_cases j <;> simp_all [square]

/-- Any spectral placement on the Euclidean plane realizes the unit square as a
single normalized spectral point saturating all four unit edge budgets of
`unitCycle4` and attaining diagonal score `2√2`. -/
theorem certificate_of_plane {K : Type} [Field K]
    (P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) :
    ∃ φ : SpectralPoint (Fin 4) K, ∃ c : ℝ, 0 ≤ c ∧
      (∀ i, φ.diversity c {i, i + 1} = 1) ∧
      rawLogPrice φ c (diagonals.tensor K) = 2 * Real.sqrt 2 := by
  classical
  let e : Fin 4 ↪ EuclideanSpace ℝ (Fin 2) := ⟨square, square_injective⟩
  obtain ⟨φ, c, hc, h⟩ := P.exists_point_diagonal_map e
  let φ' : SpectralPoint (Fin 4) K := φ
  have hp (i j : Fin 4) : φ'.diversity c {i, j} = dist (square i) (square j) := by
    change c * Real.logb 2 (φ.val (ofRaw (Raw.maskDiagonal K {i, j} (Fin 2))) : ℝ) = _
    rw [← h {i, j} (Finset.insert_nonempty _ _), Finset.map_insert, Finset.map_singleton]
    convert P.diagonal_pair (e i) (e j)
  refine ⟨φ', c, hc, fun i => (hp i (i + 1)).trans (square_sides i), ?_⟩
  rw [price_diagonals, hp, hp, square_attains]

theorem two_sqrt_two_mem_singlePrices_of_plane {K : Type} [Field K]
    (P : SpectralPlacementPrices K (EuclideanSpace ℝ (Fin 2))) :
    2 * Real.sqrt 2 ∈ singlePrices K := by
  obtain ⟨φ, c, hc, he, hp⟩ := certificate_of_plane P
  exact ⟨φ, c, hc, fun i => (he i).le, hp⟩

#print axioms cut_lower
#print axioms routingCost
#print axioms cutBound
#print axioms minimum
#print axioms price_diagonals
#print axioms quadrilateral_le
#print axioms spectral_le_of_quadrilateral
#print axioms hilbert_le
#print axioms hilbert_gap
#print axioms square_attains
#print axioms hilbert_maximum
#print axioms hilbert_strict_gap
#print axioms square_injective
#print axioms certificate_of_plane
#print axioms two_sqrt_two_mem_singlePrices_of_plane

end NATG.SquareGap
