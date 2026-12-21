import OAI.LinearAlgebra.SpectralBooks.WireClassComparison
import OAI.LinearAlgebra.SpectralBooks.GroundFieldComparison
import OAI.LinearAlgebra.SpectralBooks.CutSpectrum
import OAI.LinearAlgebra.SpectralBooks.StretchClassPrice
import OAI.LinearAlgebra.SpectralBooks.SubadditiveSpectralBound

/-! # Comparing a tensor with a finite family of formal products

A budget on the formal products need not descend to the restriction quotient.
In particular, the target can be an arbitrary lift, with its budget prescribed
by a different tensor over the binary field.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical NNReal

namespace NATG.PriceTransfer

abbrev Point (I K : Type) [Fintype I] [Nonempty I] [Field K] :=
  ↥(normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I K → _ → Prop))

variable {I M K : Type} [Fintype I] [Nontrivial I] [Field K] [AddCommMonoid M]

theorem log_full (f : Point I K) {u : NonzeroProduct.{0} I K}
    (hu : 2 ≤ classOfProduct u) : 1 ≤ logPoint f u := by
  have he : f.val 2 = 2 := map_ofNat (normalizedSpectrum.toRingHom f) 2
  have h := f.property.2.2.2.2 2 _ hu
  rw [he] at h
  have ht := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ f.val (classOfProduct u) by exact_mod_cast h)
  change 1 ≤ Real.logb 2 (f.val (classOfProduct u) : ℝ)
  simpa only [Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)] using! ht

theorem log_sum (f : Point I K) {L : ℕ} (hL : 0 < L) (y : Fin L → NonzeroProduct.{0} I K)
    {x : NonzeroProduct.{0} I K} (h : classOfProduct x = ∑ i, classOfProduct (y i)) :
    ∃ i, logPoint f x ≤ logPoint f (y i) + Real.logb 2 L := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  let v := normalizedSpectrum.toRingHom f
  have hp : 0 < v (∑ i, classOfProduct (y i)) := by
    rw [← h]
    exact spectral_value_pos f x.toMul.property
  obtain ⟨i, _, hi⟩ := subadditiveSpectral_exists_logb_summand v.toMonoidHom
    (p := 1) zero_le_one (fun a b => (map_add v a b).le) (fun n _ => by simp)
    (fun i => classOfProduct (y i)) hp
  rw [← h, Fintype.card_fin, one_mul] at hi
  exact ⟨i, hi⟩

private theorem eliminate {a b c : ℝ}
    (h : ∀ k : ℕ, 0 < k → k * a ≤ k * b + c) : a ≤ b := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr hlt) c
  have h' := h (n+1) (Nat.succ_pos _)
  rw [nsmul_eq_mul] at hn
  push_cast at h'
  linarith

/-- Amplify the preferred supplies before applying strict comparison. The copy
count can depend on this first power. Distribute the second power into words
before invoking the budget bound, in the actual restriction order. -/
theorem compare (eval : M →+ NonzeroProduct.{0} I K) (price : M →+ ℝ)
    (X : NonzeroProduct.{0} I K) (a C : ℝ)
    (bound : ∀ (m L : ℕ) (z : Fin L → M), 0 < m → 0 < L →
      classOfProduct (m • X) ≤ ∑ i, classOfProduct (eval (z i)) →
      ∃ i, m * a ≤ price (z i) + C * Real.logb 2 L)
    {J : ℕ} (y : Fin J → M)
    (cover : ∀ f : Point I K, ∃ i, logPoint f X < logPoint f (eval (y i))) :
    ∃ i, a ≤ price (y i) := by
  obtain ⟨f, hf⟩ := spectrum_nonempty.{0} I K
  obtain ⟨i₀, _⟩ := cover ⟨f, hf⟩
  have : Nonempty (Fin J) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (fun j => price (y j))
  refine ⟨i, eliminate (c := C * Real.logb 2 J) fun k hk => ?_⟩
  let Y (j) := classOfProduct (eval (y j))
  obtain ⟨r, hr, hcmp⟩ := strict_comparison_of_log_power_cover (strictSpectralComparison I K)
    Y X.toMul.property (fun j => (eval (y j)).toMul.property) k (fun _ => k) (by
      intro φ
      obtain ⟨j, hj⟩ := cover φ
      exact ⟨j, mul_lt_mul_of_pos_left hj (by positivity)⟩)
  apply eliminate (c := C * Real.logb 2 r)
  intro n hn
  let P := Fin r × (Fin n → Fin J)
  let w (p : P) := ∑ t, k • y (p.2 t)
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have prod (u : Fin n → Fin J) : classOfProduct (eval (∑ t, k • y (u t))) =
      ∏ t, Y (u t)^k := by
    simp [classOfProduct, toMul_sum, Y]
  have distrib : r • (∑ j, Y j ^ k)^n = ∑ p : P, classOfProduct (eval (w p)) := by
    change _ = ∑ p : Fin r × (Fin n → Fin J), classOfProduct (eval (∑ t, k • y (p.2 t)))
    rw [Fintype.sum_prod_type]
    simp only [prod, Finset.card_univ, Fintype.card_fin,
      Finset.sum_const]
    rw [← Fintype.prod_sum (fun (_ : Fin n) j => Y j ^ k)]
    simp
  let e := Fintype.equivFin P
  have hz : classOfProduct ((k*n) • X) ≤ ∑ l, classOfProduct (eval (w (e.symm l))) := by
    rw [e.symm.sum_comp (fun p => classOfProduct (eval (w p))), ← distrib]
    change classOfProduct X ^ (k*n) ≤ _
    rw [pow_mul]
    exact hcmp n hn
  obtain ⟨l, hl⟩ := bound (k*n) (Fintype.card P) (w ∘ e.symm) (Nat.mul_pos hk hn)
    Fintype.card_pos hz
  have hu : price (w (e.symm l)) ≤ n * (k * price (y i)) := by
    simp only [w, map_sum, map_nsmul, nsmul_eq_mul]
    apply (Finset.sum_le_sum (s := Finset.univ) fun t _ =>
      mul_le_mul_of_nonneg_left (hi ((e.symm l).2 t)) (Nat.cast_nonneg k)).trans
    simp
  have hj := Fin.pos i₀
  simp only [Function.comp_apply, P, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Real.logb_mul (show (r:ℝ) ≠ 0 by positivity)
      (show (J:ℝ)^n ≠ 0 by positivity), Real.logb_pow] at hl
  linarith only [hl, hu]

#print axioms compare
end NATG.PriceTransfer
