import NetworkArithmeticTensorGeometry.K23.Basic
import NetworkArithmeticTensorGeometry.Spectrum
import OAI.LinearAlgebra.SpectralBooks.Book
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal

/-! # A single price certificate from the three-page book

The same embedding, normalized homomorphism and scale are used for every
wire and every demand. The existence of book prices is supplied separately.
-/

noncomputable section

namespace NATG
open OAI.LinearAlgebra.SpectralBooks SiteTensor

variable {K : Type} [Field K]

/-- All pair prices on an injective placement come from one spectral point. -/
theorem placement_pair_prices {I : Type} [Fintype I] [Nontrivial I] [DecidableEq I]
    {X : Type*} [PseudoMetricSpace X] (P : SpectralPlacementPrices K X) (x : I ↪ X) :
    ∃ φ : SpectralPoint I K, ∃ c : ℝ, 0 ≤ c ∧
      ∀ i j, φ.diversity c {i, j} = dist (x i) (x j) := by
  classical
  obtain ⟨φ, c, hc, h⟩ := P.exists_point_diagonal_map x
  refine ⟨φ, c, hc, fun i j => ?_⟩
  simpa only [Finset.map_insert, Finset.map_singleton, P.diagonal_pair] using!
    (h {i, j} (Finset.insert_nonempty _ _)).symm

namespace K23

def place : Site → Book ℝ
  | .inl i => bookSpine (if i = 0 then -1 else 1)
  | .inr j => bookTip (fun _ => 3) j

theorem cross_dist (i : Fin 2) (j : Fin 3) :
    dist (place (.inl i)) (place (.inr j)) = Real.sqrt 10 := by
  fin_cases i <;> by_cases hj : 0 = j <;>
    norm_num [place, bookSpine, bookTip, book_dist, Real.dist_eq, hj]

theorem tip_dist {i j : Fin 3} (h : i ≠ j) :
    dist (place (.inr i)) (place (.inr j)) = 6 := by
  rw [place, place, bookTip_dist _ h]
  norm_num

theorem place_injective : Function.Injective place := by
  have hcross (i : Fin 2) (j : Fin 3) : place (.inl i) ≠ place (.inr j) :=
    dist_pos.mp (by rw [cross_dist]; positivity)
  have hbase : place a ≠ place b := dist_pos.mp (show (0 : ℝ) <
      dist (bookSpine (-1)) (bookSpine 1) by rw [bookSpine_dist]; norm_num)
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
    · have he := tip_dist hij
      rw [h, dist_self] at he
      norm_num at he

theorem price_target (φ : SpectralPoint Site K) (c : ℝ) :
    rawLogPrice φ c (target.tensor K) =
      φ.diversity c {a, b} + φ.diversity c {u, v} +
      φ.diversity c {v, w} + φ.diversity c {w, u} := by
  rw [φ.price_shared]
  simp [target, bits, Fin.sum_univ_succ, add_assoc]

/-- The six wire budgets are all saturated at scale c / √10. -/
theorem certificate_of_book (P : SpectralPlacementPrices K (Book ℝ)) :
    ∃ φ : SpectralPoint Site K, ∃ c : ℝ, 0 ≤ c ∧
      (∀ e, φ.diversity c {net.left e, net.right e} = 1) ∧
      rawLogPrice φ c (target.tensor K) = 2 * Real.sqrt 10 := by
  obtain ⟨φ, c, hc, hp⟩ := placement_pair_prices P ⟨place, place_injective⟩
  change ∀ i j, φ.diversity c {i, j} = dist (place i) (place j) at hp
  have scale (S : Finset Site) :
      φ.diversity (c / Real.sqrt 10) S = φ.diversity c S / Real.sqrt 10 := by
    unfold SpectralPoint.diversity maskDiagonalPrice rawLogPrice
    ring
  have hd : dist (place a) (place b) = 2 := bookSpine_dist
  refine ⟨φ, c / Real.sqrt 10, by positivity, fun e => ?_, ?_⟩
  · rw [scale, hp]
    change dist (place (.inl e.1)) (place (.inr e.2)) / Real.sqrt 10 = 1
    rw [cross_dist, div_self (by positivity)]
  · rw [price_target]
    simp only [scale, hp, hd, u, v, w]
    rw [tip_dist (i := 0) (j := 1) (by decide), tip_dist (i := 1) (j := 2) (by decide),
      tip_dist (i := 2) (j := 0) (by decide), ← add_div, ← add_div, ← add_div,
      div_eq_iff (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]

end K23
end NATG

#print axioms OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.exists_point_diagonal_map
#print axioms NATG.placement_pair_prices
#print axioms NATG.K23.place_injective
#print axioms NATG.K23.price_target
#print axioms NATG.K23.certificate_of_book
