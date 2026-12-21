import NetworkArithmeticTensorGeometry.Arithmetic.RealSelection

/-! # Paired spectral prices for one integral lift

Maximize the price of the real supply on the compact set of admissible
prices. Adjoining the binary target at that cost gives another finite
comparison problem. Each sum in this second comparison needs only one
real price, selected after the sum has been formed.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

namespace NATG.PriceTransfer

variable {I M : Type} [Fintype I] [Nontrivial I] [AddCommMonoid M]

private def adjoin {N : Type*} [AddCommMonoid N] (h : M →+ N) (a : N) : M × ℕ →+ N where
  toFun x := h x.1 + x.2 • a
  map_zero' := by simp
  map_add' x y := by simp [add_nsmul]; abel

variable (D : PriceTransfer I M)

private theorem appended_bound {a : NonzeroProduct.{0} I (ZMod 2)}
    {b : NonzeroProduct.{0} I ℝ} (h : Lift (classOfProduct a) (classOfProduct b))
    {w : ℝ} (hw : ∀ p ∈ D.good, p.2 * logPoint p.1 b ≤ w)
    {x : M} (hx : x ∈ D.exactOn) {L : ℕ} (z : Fin L → M × ℕ) (hL : 0 < L)
    (hz : classOfProduct (D.two x) ≤ ∑ i, classOfProduct (adjoin D.two a (z i))) :
    ∃ i, D.price x ≤ adjoin D.price w (z i) + D.price D.full * Real.logb 2 L := by
  let y i := adjoin D.real b (z i)
  have ht : Lift (classOfProduct (D.two x)) (∑ i, classOfProduct (y i)) := by
    apply Lift.mono_left _ hz
    apply Lift.sum
    intro i _
    exact (D.lift (z i).1).mul (h.pow (z i).2)
  let T : NonzeroProduct.{0} I ℝ :=
    Additive.ofMul ⟨_, ht.nonzero (D.two x).toMul.property⟩
  obtain ⟨p, hp, hprice⟩ := D.protect (T := T) hx ht
  obtain ⟨i, hi⟩ := log_sum p.1 hL y (x := T) rfl
  refine ⟨i, hprice.trans ((mul_le_mul_of_nonneg_left hi hp.1).trans ?_)⟩
  rw [mul_add]
  apply add_le_add
  · change p.2 * logPoint p.1 (D.real (z i).1 + (z i).2 • b) ≤
      D.price (z i).1 + (z i).2 • w
    rw [map_add, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_add, mul_left_comm p.2]
    exact add_le_add (hp.2.1 _) (mul_le_mul_of_nonneg_left (hw p hp) (Nat.cast_nonneg _))
  · exact mul_le_mul_of_nonneg_right (D.scale_le hp)
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_iff.mpr hL))

private theorem select_two {a : NonzeroProduct.{0} I (ZMod 2)}
    {b : NonzeroProduct.{0} I ℝ} (h : Lift (classOfProduct a) (classOfProduct b))
    {w : ℝ} (hpos : 0 ≤ w) (hw : ∀ p ∈ D.good, p.2 * logPoint p.1 b ≤ w) :
    ∃ g : NonzeroProduct.{0} I (ZMod 2) →+ ℝ, IsSpectralPrice unit_le_nonzeroClass g ∧
      (∀ x, g (D.two x) ≤ D.price x) ∧ (∀ x ∈ D.exactOn, g (D.two x) = D.price x) ∧
      g a ≤ w := by
  let : CompactSpace (Point I (ZMod 2)) := isCompact_iff_compactSpace.mp isCompact_spectrum
  have : Nonempty (Point I (ZMod 2)) := (spectrum_nonempty.{0} I (ZMod 2)).to_subtype
  let e := adjoin D.two a
  let cost := adjoin D.price w
  let G := D.exactOn.prod (⊥ : AddSubmonoid ℕ)
  have hm (x : M) (hx : x ∈ D.exactOn) : (x, 0) ∈ G := ⟨hx, rfl⟩
  have cm (x : M) : cost (x, 0) = D.price x := by simp [cost, adjoin]
  have em (x : M) : e (x, 0) = D.two x := by simp [e, adjoin]
  have hc (z : M × ℕ) : 0 ≤ cost z := add_nonneg (D.nonneg _) (nsmul_nonneg hpos _)
  obtain ⟨f, c, hp, hle, heq⟩ := select_spectral_price_of_finite_comparison
    (fun f : Point I (ZMod 2) => (logPoint f).comp e) cost G 0 (D.anchor,0)
    (fun _ => continuous_log _) (fun _ _ => log_nonneg _ _) hc (hm _ D.mem)
    (by rw [cm]; exact D.pos)
    (fun f => ⟨(D.full,0), by
      rw [AddMonoidHom.comp_apply, em]
      exact zero_lt_one.trans_le (log_full f D.full_two)⟩)
    (by
      rintro ⟨x, n⟩ ⟨hx, hn⟩ J y cover
      change n = 0 at hn
      subst n
      simp only [zero_add, AddMonoidHom.comp_apply, em, cm] at cover ⊢
      refine compare e cost (D.two x) (D.price x) (D.price D.full) ?_ y cover
      intro m L z _ hL hz
      rw [← map_nsmul] at hz
      simpa only [map_nsmul, nsmul_eq_mul] using
        D.appended_bound h hw (D.exactOn.nsmul_mem hx m) z hL hz)
  refine ⟨c • logPoint f, Or.inr ⟨f, c, hp, rfl⟩, fun x => ?_, fun x hx => ?_, ?_⟩
  · simpa only [AddMonoidHom.comp_apply, em, cm] using! hle (x,0)
  · simpa only [AddMonoidHom.comp_apply, em, cm] using! heq (x,0) (hm _ hx)
  · simpa [e, cost, adjoin] using hle (0,1)

/-- The two prices depend on the given lift. All formal products share
the upper budget and both prices are exact on the specified submonoid. -/
theorem pair {A : TensorClass.{0} I (ZMod 2)} {B : TensorClass.{0} I ℝ}
    (hA : A ≠ 0) (h : Lift A B) :
    ∃ (g₂ : NonzeroProduct.{0} I (ZMod 2) →+ ℝ) (gR : NonzeroProduct.{0} I ℝ →+ ℝ),
      IsSpectralPrice unit_le_nonzeroClass g₂ ∧ IsSpectralPrice unit_le_nonzeroClass gR ∧
      (∀ x, g₂ (D.two x) ≤ D.price x) ∧ (∀ x, gR (D.real x) ≤ D.price x) ∧
      (∀ x ∈ D.exactOn, g₂ (D.two x) = D.price x) ∧
      (∀ x ∈ D.exactOn, gR (D.real x) = D.price x) ∧ classPrice g₂ A ≤ classPrice gR B := by
  let a : NonzeroProduct.{0} I (ZMod 2) := Additive.ofMul ⟨A, hA⟩
  let b : NonzeroProduct.{0} I ℝ := Additive.ofMul ⟨B, h.nonzero hA⟩
  obtain ⟨p₀, hp₀, _⟩ := D.protect D.exactOn.zero_mem (D.lift 0)
  have hc : Continuous (fun p : Point I ℝ × ℝ => p.2 * logPoint p.1 b) :=
    continuous_snd.mul ((continuous_log b).comp continuous_fst)
  obtain ⟨p, hp, hmax⟩ := D.compact_good.exists_isMaxOn ⟨p₀, hp₀⟩ hc.continuousOn
  obtain ⟨g, hg, hu, he, hle⟩ := D.select_two (a := a) (b := b) h
    (mul_nonneg hp.1 (log_nonneg p.1 b)) (fun _ hq => hmax hq)
  have hpos : 0 < p.2 := by
    have ht := D.pos
    rw [← hp.2.2 D.anchor D.mem] at ht
    exact pos_of_mul_pos_left ht (log_nonneg _ _)
  refine ⟨g, p.2 • logPoint p.1, hg, Or.inr ⟨p.1, p.2, hpos, rfl⟩, hu, hp.2.1,
    he, hp.2.2, ?_⟩
  change classPrice g (classOfProduct a) ≤ classPrice _ (classOfProduct b)
  rw [classPrice_eq, classPrice_eq]
  exact hle

#print axioms pair
end NATG.PriceTransfer
