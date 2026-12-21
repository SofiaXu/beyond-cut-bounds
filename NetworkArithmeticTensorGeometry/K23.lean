import NetworkArithmeticTensorGeometry.K23.Arithmetic
import NetworkArithmeticTensorGeometry.K23.Quadrilateral
import NetworkArithmeticTensorGeometry.K23.LeafCycle
import NetworkArithmeticTensorGeometry.K23.Rigidity
import NetworkArithmeticTensorGeometry.Arithmetic.IntegralRestriction
import OAI.LinearAlgebra.SpectralBooks.Theorem
import OAI.LinearAlgebra.SpectralBooks.SpectralBookTheorem
import OAI.LinearAlgebra.SpectralBooks.EveryField

/-! # Exact five-site separation over every field

An upstream spectral Euclidean plane and the CAT(0) theorem give a book.
The five-site price certificate attains the bound from the uniform rate
vector. Exact block costs are infimized over positive block lengths.
-/

noncomputable section

open OAI.LinearAlgebra.SpectralBooks SiteTensor
namespace NATG.K23

variable (K : Type) [Field K]

theorem book_exists : Nonempty (SpectralPlacementPrices K (Book ℝ)) := by
  obtain ⟨plane, _⟩ := matrix_spectral_plane K
  let e : Option Unit ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  exact exists_planarBook_prices_of_plane (plane.pullback E E.isometry)
    (fun _ _ _ Q hg => Q.catZero hg)

theorem certificate :
    ∃ φ : SpectralPoint Site K, ∃ c : ℝ, 0 ≤ c ∧
      (∀ e, φ.diversity c {net.left e, net.right e} = 1) ∧
      rawLogPrice φ c (target.tensor K) = 2 * Real.sqrt 10 :=
  (book_exists K).elim certificate_of_book

theorem single_price_maximum : IsGreatest (singlePrices K) (2 * Real.sqrt 10) :=
  (book_exists K).elim fun P => (optima_of_book P).1

theorem spectral_minimum :
    IsLeast (net.spectralPrices (target.tensor K)) (2 * Real.sqrt 10) :=
  (book_exists K).elim fun P => (optima_of_book P).2

theorem spectral_price : net.spectralCost (target.tensor K) = 2 * Real.sqrt 10 :=
  (spectral_minimum K).csInf_eq

theorem asymptotic_price : net.asymptoticCost (target.tensor K) = 2 * Real.sqrt 10 :=
  (net.asymptoticCost_eq_spectralCost _ (target.nonzero K)).trans (spectral_price K)

/-- The Hilbert, cut, exact asymptotic and routing values are all distinct. -/
theorem strict_gap :
    sSup hilbertScores < net.cutBound (fun c => target.demand c.val) ∧
    net.cutBound (fun c => target.demand c.val) < net.asymptoticCost (target.tensor K) ∧
    net.asymptoticCost (target.tensor K) < net.routingCost target := by
  rw [hilbert_maximum.csSup_eq, cutBound, asymptotic_price, routingCost]
  have h₁ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 31)
  have h₂ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Real.sqrt_nonneg 10]

/-- A special case of pure divisibility. Integrality of local maps is an
extra assumption here, independent of the output lattice condition. -/
theorem integral_divisible_lower {n q : ℕ} {D : Edge → ℕ} {hd : ∀ e, 0 < D e}
    {Z A : (target.copies n).ArrayAt} (hn : 0 < n) (hq : 1 ≤ q)
    (hr : (target.copies n).IntegralRestriction (net.wires D hd) Z)
    (hs : ((target.copies n).tensor ℝ).coeff = Z + A)
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) :
    2 * Real.sqrt 10 ≤ net.cost D / n := by
  rw [← asymptotic_price (ZMod 2)]
  exact net.asymptoticCost_le_of_integral_restriction (F := target) hn hq hr hs ha

#print axioms OAI.LinearAlgebra.SpectralBooks.matrix_spectral_plane
#print axioms OAI.LinearAlgebra.SpectralBooks.SpectralPlacementPrices.catZero
#print axioms OAI.LinearAlgebra.SpectralBooks.exists_planarBook_prices_of_plane
#print axioms book_exists
#print axioms certificate
#print axioms single_price_maximum
#print axioms spectral_minimum
#print axioms spectral_price
#print axioms asymptotic_price
#print axioms strict_gap
#print axioms integral_divisible_lower

end NATG.K23

namespace NATG

/-- Over every field `K`, a single spectral point realizes the Euclidean unit
square on `unitCycle4` and attains the exact single-price maximum `2√2`. -/
theorem SquareGap.single_price_maximum (K : Type) [Field K] :
    IsGreatest (SquareGap.singlePrices K) (2 * Real.sqrt 2) := by
  refine ⟨SquareGap.two_sqrt_two_mem_singlePrices_of_plane (matrix_spectral_plane K).choose, ?_⟩
  rintro _ ⟨φ, c, hc, he, rfl⟩
  exact SquareGap.single_price_bound φ hc he

#print axioms SquareGap.single_price_maximum

end NATG
