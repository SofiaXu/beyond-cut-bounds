import NetworkArithmeticTensorGeometry.Arithmetic.PlaneWire
import NetworkArithmeticTensorGeometry.Arithmetic.TransferData
import NetworkArithmeticTensorGeometry.Arithmetic.WireLayout
import OAI.LinearAlgebra.SpectralBooks.PriceBlowup

/-! # Preserving a price comparison on the whole plane

Every finite placement has two auxiliary points a positive distance apart
and an extra label for a proper cut. The two metric realizations may depend
on the placement. A common ultrafilter retains the inequality for the two
specified tensors while giving spectral prices on the entire plane.
-/

noncomputable section
open Filter OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.NumberTheory.Transcendence.Tensor (RobustPrice)
open scoped Topology Classical

namespace NATG.PlaneWire

local notation "E" => EuclideanSpace ℝ (Option Unit)

/-- Exactness is required on all the binary wire products. -/
def data [RobustPrice] {V : Type} [Fintype V] [Nontrivial V] [DecidableEq V] (p : V → E)
    (a b c : V) (hp : p a ≠ p b) (ha : c ≠ a) (hb : c ≠ b) :
    PriceTransfer V (V × V → ℕ) where
  two := eval (ZMod 2)
  real := eval ℝ
  price := price p
  exactOn := ⊤
  nonneg := nonneg p
  lift := wireClass_lift
  anchor := single a b
  mem := AddSubmonoid.mem_top _
  pos := by rw [price_single]; exact dist_pos.mpr hp
  cut := anchor_cut a b c ha hb
  full := star a
  full_two := full _ _
  full_real := full _ _
  loss := (plane_wire_obstruction p).choose
  bound x _ _ y _ := (plane_wire_obstruction p).choose_spec.2 x y

private theorem dist_limit {K : Type} [Field K] (P : Finset E → FinitePriceSpace K)
    (f : ∀ S, E → (P S).carrier)
    (hf : ∀ S, ∀ x ∈ S, ∀ y ∈ S, dist (f S x) (f S y) = dist x y) (x y : E) :
    Tendsto (fun S => dist (f S x) (f S y) / 1)
      (Ultrafilter.of (atTop : Filter (Finset E)) : Filter (Finset E)) (𝓝 (dist x y)) := by
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({x,y} : Finset E)] with S hS
  rw [div_one, hf S x (hS (by simp)) y (hS (by simp))]

theorem of_finite {I : Type} [Fintype I] (A : Raw.{0} I (ZMod 2)) (B : Raw.{0} I ℝ)
    (p : I → E)
    (finite : ∀ (V : Type) [Fintype V] [Nontrivial V] (z : V → E) (a b c : V),
      z a ≠ z b → c ≠ a → c ≠ b → ∀ σ : I → V,
      ∃ (P : FinitePriceSpace (ZMod 2)) (R : FinitePriceSpace ℝ)
        (q : V → P.carrier) (r : V → R.carrier),
        (∀ x y, dist (q x) (q y) = dist (z x) (z y)) ∧
        (∀ x y, dist (r x) (r y) = dist (z x) (z y)) ∧
        P.prices.price A (q ∘ σ) ≤ R.prices.price B (r ∘ σ)) :
    ∃ (H₂ : SpectralPlacementPrices (ZMod 2) E) (Hℝ : SpectralPlacementPrices ℝ E),
      H₂.price A p ≤ Hℝ.price B p := by
  have patch (S : Finset E) :
      ∃ (P : FinitePriceSpace (ZMod 2)) (R : FinitePriceSpace ℝ)
        (q : E → P.carrier) (r : E → R.carrier),
        (∀ x ∈ S, ∀ y ∈ S, dist (q x) (q y) = dist x y) ∧
        (∀ x ∈ S, ∀ y ∈ S, dist (r x) (r y) = dist x y) ∧
        P.prices.price A (q ∘ p) ≤ R.prices.price B (r ∘ p) := by
    let V := Fin 3 ⊕ S
    let z : V → E := Sum.elim (fun i => EuclideanSpace.single none (i.val : ℝ)) Subtype.val
    let j : E → V := fun x => if hx : x ∈ S then .inr ⟨x, hx⟩ else .inl 0
    have hz (x) (hx : x ∈ S) : z (j x) = x := by simp [j, hx, z]
    have hp : z (.inl 0) ≠ z (.inl 1) := by
      intro h
      have hh := congrArg (fun x : E => x none) h
      norm_num [z] at hh
    obtain ⟨P, R, q, r, hq, hr, h⟩ :=
      finite V z (.inl 0) (.inl 1) (.inl 2) hp
        (fun h => (by decide : (2 : Fin 3) ≠ 0) (Sum.inl.inj h))
        (fun h => (by decide : (2 : Fin 3) ≠ 1) (Sum.inl.inj h)) (j ∘ p)
    refine ⟨P, R, q ∘ j, r ∘ j, ?_, ?_, h⟩
    · intro x hx y hy
      rw [Function.comp_apply, Function.comp_apply, hq, hz x hx, hz y hy]
    · intro x hx y hy
      rw [Function.comp_apply, Function.comp_apply, hr, hz x hx, hz y hy]
  choose P R q r hq hr h using patch
  let ω := Ultrafilter.of (atTop : Filter (Finset E))
  have ht := SpectralPlacementPrices.tendsto_blowupFamily_price
    (fun S => (P S).prices) ω (fun _ => 1) (fun _ => zero_lt_one) q 0 (dist_limit P q hq) A p
  have hu := SpectralPlacementPrices.tendsto_blowupFamily_price
    (fun S => (R S).prices) ω (fun _ => 1) (fun _ => zero_lt_one) r 0 (dist_limit R r hr) B p
  exact ⟨_, _, le_of_tendsto_of_tendsto ht hu (Eventually.of_forall fun S =>
    div_le_div_of_nonneg_right (h S) zero_le_one)⟩

#print axioms data
#print axioms of_finite

end NATG.PlaneWire
