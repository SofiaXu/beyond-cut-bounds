import NetworkArithmeticTensorGeometry.Arithmetic.Lift
import NetworkArithmeticTensorGeometry.Arithmetic.TransferComparison

/-! # Formal products shared between the binary field and the reals -/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor

namespace NATG

/-- A formal product records both realizations and its prescribed cost. Only
the targets in `exactOn` require the ordinary sum estimate. The constant
`loss` is uniform in the number of terms and the multiplicities. -/
structure PriceTransfer (I M : Type) [Fintype I] [Nontrivial I] [AddCommMonoid M] where
  two : M →+ NonzeroProduct.{0} I (ZMod 2)
  real : M →+ NonzeroProduct.{0} I ℝ
  price : M →+ ℝ
  exactOn : AddSubmonoid M
  nonneg : ∀ x, 0 ≤ price x
  lift : ∀ x, Lift (classOfProduct (two x)) (classOfProduct (real x))
  anchor : M
  mem : anchor ∈ exactOn
  pos : 0 < price anchor
  cut : ∃ f, logPoint f (real anchor) = 0
  full : M
  full_two : 2 ≤ classOfProduct (two full)
  full_real : 2 ≤ classOfProduct (real full)
  loss : ℝ
  bound : ∀ x ∈ exactOn, ∀ (L : ℕ) (y : Fin L → M), 0 < L →
    Lift (classOfProduct (two x)) (∑ i, classOfProduct (real (y i))) →
    ∃ i, price x ≤ price (y i) + loss * Real.logb 2 L

end NATG
