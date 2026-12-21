import NetworkArithmeticTensorGeometry.Arithmetic.Wires
import OAI.LinearAlgebra.SpectralBooks.GridPriceRealization
import OAI.LinearAlgebra.SpectralBooks.PlacementDiagonal

/-! # From wire products to finite spectral metric spaces

The binary diagonal on all sites is supplied by a star, giving a bound on
the scale of a price even when the generators are restricted to wires.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor

namespace NATG

variable {V K : Type} [Field K] [Fintype V] [Nonempty V]

/-- The binary label on a subset costs the diagonal of the occupied points.
The placement is allowed to identify sites. -/
theorem placement_mask_price {X : Type} [MetricSpace X] [DecidableEq X]
    (P : SpectralPlacementPrices K X) (S : Finset V) (hS : S.Nonempty) (p : V → X) :
    P.price (Raw.maskDiagonal K S (Fin 2)) p = P.diagonal (S.image p) := by
  classical
  let σ : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let : Nonempty S := hS.to_subtype
  have he := Raw.ofRaw_group_diagonal_eq_mask (K := K) σ S
    (fun i => by simp [σ]) (Fin 2)
  obtain ⟨g, _, hg⟩ := P.exists_spectralPrice_of_placement p
  rw [hg, ← he, ← hg, ← P.group, P.price_binaryDiagonal_eq]
  congr 1
  ext x
  simp [σ]

namespace PlaneWire

local notation "E" => EuclideanSpace ℝ (Option Unit)

omit [Nonempty V] in
def price (p : V → E) : (V × V → ℕ) →+ ℝ where
  toFun := planeWireCost p
  map_zero' := by simp [planeWireCost]
  map_add' w u := by simp [planeWireCost, add_mul, Finset.sum_add_distrib]

omit [Nonempty V] in
theorem nonneg (p : V → E) (w : V × V → ℕ) : 0 ≤ price p w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) dist_nonneg

variable [DecidableEq V]

def eval (K : Type) [Field K] : (V × V → ℕ) →+ NonzeroProduct.{0} V K where
  toFun w := Additive.ofMul ⟨wireClass K w, wireClass_ne_zero K w⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change wireClass K (0 : V × V → ℕ) = 1
    simp [wireClass]
  map_add' w u := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change wireClass K (w + u) = wireClass K w * wireClass K u
    simp [wireClass, pow_add, Finset.prod_mul_distrib]

theorem class_eval (K : Type) [Field K] (w : V × V → ℕ) :
    classOfProduct (eval K w) = wireClass K w := rfl

def single (a b : V) (e : V × V) : ℕ := if e = (a,b) then 1 else 0

omit [Nonempty V] in
theorem price_single (p : V → E) (a b : V) : price p (single a b) = dist (p a) (p b) := by
  change planeWireCost p (single a b) = _
  simp [planeWireCost, single, ite_mul]

theorem class_single (K : Type) [Field K] (a b : V) :
    classOfProduct (eval K (single a b)) = ofRaw (Raw.maskDiagonal K {a, b} (Fin 2)) := by
  rw [class_eval, wireClass, Finset.prod_eq_single (a,b)]
  · simp [single]
  · intro e _ h
    simp [single, h]
  · simp

/-- The cut isolating an extra point leaves the anchor wire uncut. -/
theorem anchor_cut (a b c : V) (ha : c ≠ a) (hb : c ≠ b) :
    ∃ f, logPoint f (eval ℝ (single a b)) = 0 := by
  let s : ProperCut V := ⟨{c}, Finset.singleton_nonempty _, a, by simp [Ne.symm ha]⟩
  refine ⟨SpectralPoint.cut ℝ s, ?_⟩
  have hn : ¬ Splits s.val {a, b} := by simp [Splits, s, ha, hb]
  have h := SpectralPoint.cut_diversity ℝ s zero_le_one {a,b}
  rw [ite_eq_right hn, SpectralPoint.diversity, maskDiagonalPrice, rawLogPrice, one_mul,
    ← class_single] at h
  exact h

def star (o : V) (e : V × V) : ℕ := if e.1 = o then 1 else 0

private theorem star_subset (K : Type) [Field K] (o : V) (S : Finset V) :
    ofRaw (Raw.maskDiagonal K (insert o S) (Fin 2)) ≤
      ∏ v ∈ S, ofRaw (Raw.maskDiagonal K {o, v} (Fin 2)) := by
  induction S using Finset.induction_on with
  | empty => simp [ofRaw_maskDiagonal_singleton]
  | insert v S hv ih =>
    have he : {o,v} ∪ insert o S = insert o (insert v S) := by ext i; simp
    rw [Finset.prod_insert hv, ← he]
    exact (ofRaw_le_iff.mpr (Raw.maskDiagonal_union_restricts_mul _ _
      ⟨o, by simp⟩ (Fin 2))).trans (mul_mono le_rfl ih)

theorem full (K : Type) [Field K] (o : V) :
    2 ≤ classOfProduct (eval K (star o)) := by
  have h := star_subset K o Finset.univ
  rw [Finset.insert_eq_of_mem (Finset.mem_univ _), SpectralPoint.full_diagonal,
    one_add_one_eq_two] at h
  rw [class_eval, wireClass, Fintype.prod_prod_type, Finset.prod_eq_single o]
  · simpa [star] using h
  · intro v _ hv
    simp [star, hv]
  · simp

/-- Every wire equation is read on the same finite realization of the price. -/
theorem realize [Nontrivial V] (p : V → E) (g : NonzeroProduct.{0} V K →+ ℝ)
    (hg : IsSpectralPrice unit_le_nonzeroClass g) (he : ∀ w, g (eval K w) = price p w) :
    ∃ (A : FinitePriceSpace K) (q : V → A.carrier),
      (∀ a b, dist (q a) (q b) = dist (p a) (p b)) ∧
      ∀ T : Raw.{0} V K, A.prices.price T q = classPrice g (ofRaw T) := by
  classical
  obtain ⟨A, q, _, hq⟩ := hg.exists_finite_metric_realization
  refine ⟨A, q, fun a b => ?_, hq⟩
  have h := placement_mask_price A.prices {a,b} (Finset.insert_nonempty ..) q
  rw [hq, ← class_single, classPrice_eq, Finset.image_insert, Finset.image_singleton,
    A.prices.diagonal_pair, he, price_single] at h
  exact h.symm

end PlaneWire
end NATG

#print axioms NATG.placement_mask_price
#print axioms NATG.PlaneWire.anchor_cut
#print axioms NATG.PlaneWire.full
#print axioms NATG.PlaneWire.realize
