import NetworkArithmeticTensorGeometry.Arithmetic.TransferData

/-! # Protecting a binary target in the real spectrum

Select a real price above the prescribed value of a *single* lifted target.
The admissible normalized points form a closed set. On its complement
inside a failed finite comparison, a uniform rational separation trades
copies of the lift for copies of the anchor.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

namespace NATG.PriceTransfer

variable {I M : Type} [Fintype I] [Nontrivial I] [AddCommMonoid M]

theorem continuous_log {K : Type} [Field K] (X : NonzeroProduct.{0} I K) :
    Continuous (fun f : Point I K => logPoint f X) :=
  continuous_spectralLogHom unit_le_nonzeroClass X

theorem log_nonneg {K : Type} [Field K] (f : Point I K) (X : NonzeroProduct.{0} I K) :
    0 ≤ logPoint f X := spectralLogHom_nonneg unit_le_nonzeroClass f X

variable (D : PriceTransfer I M)

/-- Include the scale in the compact maximization. A point alone need
not determine the scale continuously outside the exact constraints. -/
def good : Set (Point I ℝ × ℝ) :=
  {p | 0 ≤ p.2 ∧ (∀ x, p.2 * logPoint p.1 (D.real x) ≤ D.price x) ∧
    ∀ x ∈ D.exactOn, p.2 * logPoint p.1 (D.real x) = D.price x}

theorem scale_le {p} (hp : p ∈ D.good) : p.2 ≤ D.price D.full :=
  (le_mul_of_one_le_right hp.1 (log_full _ D.full_real)).trans (hp.2.1 D.full)

theorem compact_good : IsCompact D.good := by
  let : CompactSpace (Point I ℝ) := isCompact_iff_compactSpace.mp isCompact_spectrum
  apply (isCompact_univ.prod (isCompact_Icc (a := 0) (b := D.price D.full))).of_isClosed_subset
  · have cont (x : M) : Continuous (fun p : Point I ℝ × ℝ => p.2 * logPoint p.1 (D.real x)) :=
      continuous_snd.mul ((continuous_log _).comp continuous_fst)
    unfold good
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_iInter fun x => isClosed_le (cont x) continuous_const).inter
        (isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq (cont x) continuous_const))
  · exact fun p hp => ⟨Set.mem_univ _, hp.1, D.scale_le hp⟩

private theorem real_compare {x : M} (hx : x ∈ D.exactOn) {T : NonzeroProduct.{0} I ℝ}
    (hT : Lift (classOfProduct (D.two x)) (classOfProduct T))
    {J : ℕ} (y : Fin J → M)
    (cover : ∀ f : Point I ℝ, ∃ i, logPoint f T < logPoint f (D.real (y i))) :
    ∃ i, D.price x ≤ D.price (y i) := by
  refine compare D.real D.price T (D.price x) D.loss ?_ y cover
  intro m L z _ hL h
  have ht : Lift (classOfProduct (D.two (m • x))) (∑ i, classOfProduct (D.real (z i))) := by
    rw [map_nsmul]
    exact (hT.pow m).mono_right h
  simpa only [map_nsmul, nsmul_eq_mul] using D.bound _ (D.exactOn.nsmul_mem hx m) L z hL ht

private theorem log_ceiling (T : NonzeroProduct.{0} I ℝ) :
    ∃ v : M, ∀ f : Point I ℝ, logPoint f T ≤ logPoint f (D.real v) := by
  let : CompactSpace (Point I ℝ) := isCompact_iff_compactSpace.mp isCompact_spectrum
  obtain ⟨b, hb⟩ := (isCompact_univ.image (continuous_log T)).bddAbove
  obtain ⟨k, hk⟩ := exists_nat_gt b
  refine ⟨k • D.full, fun f => ?_⟩
  rw [map_nsmul, map_nsmul, nsmul_eq_mul]
  exact (hb (Set.mem_image_of_mem _ (Set.mem_univ f))).trans
    (hk.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (log_full _ D.full_real)))

private theorem separate (T : NonzeroProduct.{0} I ℝ) (t : M)
    {K : Set (Point I ℝ)} (hc : IsCompact K) (hne : K.Nonempty)
    (hlt : ∀ f ∈ K, D.price D.anchor * logPoint f T < D.price t * logPoint f (D.real D.anchor)) :
    ∃ r s : ℕ, s * D.price D.anchor < r * D.price t ∧
      ∀ f ∈ K, r * logPoint f T < s * logPoint f (D.real D.anchor) := by
  let U := D.real D.anchor
  have hu (f) (hf : f ∈ K) : 0 < logPoint f U :=
    pos_of_mul_pos_right ((mul_nonneg D.pos.le (log_nonneg f T)).trans_lt (hlt f hf)) (D.nonneg t)
  obtain ⟨f, hf, hmax⟩ := hc.exists_isMaxOn hne
    ((continuous_log T).continuousOn.div (continuous_log U).continuousOn
      (fun g hg => (hu g hg).ne'))
  have gap : logPoint f T / logPoint f U < D.price t / D.price D.anchor :=
    (div_lt_div_iff₀ (hu f hf) D.pos).mpr (by rw [mul_comm]; exact hlt f hf)
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn gap
  have hpos : (0 : ℝ) < q := (div_nonneg (log_nonneg f _) (hu f hf).le).trans_lt hq
  have hnum := Rat.num_nonneg.mpr (show 0 ≤ q by exact_mod_cast hpos.le)
  have hcast : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, ← Int.cast_natCast q.num.natAbs, Int.natCast_natAbs, abs_of_nonneg hnum]
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [hcast] at hq hq'
  refine ⟨q.den, q.num.natAbs, ?_, fun g hg => ?_⟩
  · rw [mul_comm (q.den : ℝ)]
    exact (div_lt_div_iff₀ hd D.pos).mp hq'
  · rw [mul_comm (q.den : ℝ)]
    exact (div_lt_div_iff₀ (hu g hg) hd).mp (lt_of_le_of_lt (hmax hg) hq)

private theorem restricted_comparison {t x : M} (ht : t ∈ D.exactOn)
    {T : NonzeroProduct.{0} I ℝ} (hT : Lift (classOfProduct (D.two t)) (classOfProduct T))
    (hx : x ∈ D.exactOn) {J : ℕ} (y : Fin J → M)
    (cover : ∀ f : Point I ℝ, D.price t * logPoint f (D.real D.anchor) ≤
        D.price D.anchor * logPoint f T →
      ∃ i, logPoint f (D.real x) < logPoint f (D.real (y i))) :
    ∃ i, D.price x ≤ D.price (y i) := by
  let : CompactSpace (Point I ℝ) := isCompact_iff_compactSpace.mp isCompact_spectrum
  let K := {f : Point I ℝ | ∀ i, logPoint f (D.real (y i)) ≤ logPoint f (D.real x)}
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    unfold K
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_log _) (continuous_log _)
  have outside (f : Point I ℝ) (hf : f ∉ K) :
      ∃ i, logPoint f (D.real x) < logPoint f (D.real (y i)) := by
    simpa [K] using hf
  by_cases he : K.Nonempty
  · obtain ⟨r, s, hrs, hsep⟩ := D.separate T t hK he (by
      intro f hf
      by_contra! h
      obtain ⟨i, hi⟩ := cover f h
      exact hi.not_ge (hf i))
    obtain ⟨v, hv⟩ := D.log_ceiling T
    obtain ⟨φ, hφ⟩ := D.cut
    obtain ⟨i₀, _⟩ := cover φ (by rw [hφ, mul_zero]; exact mul_nonneg D.pos.le (log_nonneg _ _))
    have : Nonempty (Fin J) := ⟨i₀⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun j => D.price (y j)
    by_contra! fail
    obtain ⟨n, hn⟩ := exists_lt_nsmul (sub_pos.mpr (fail i)) ((r:ℝ) * D.price v)
    rw [nsmul_eq_mul] at hn
    let d := n + 1
    have hd : (0:ℝ) < d := by unfold d; positivity
    let z : Fin (J+1) → M :=
      Fin.cons (d • x + s • D.anchor) (fun j => d • y j + r • v)
    have hb : Lift (classOfProduct (D.two (d • x + r • t)))
        (classOfProduct (d • D.real x + r • T)) := by
      rw [map_add, map_nsmul, map_nsmul]
      exact ((D.lift x).pow d).mul (hT.pow r)
    have hc (f : Point I ℝ) :
        ∃ j, logPoint f (d • D.real x + r • T) < logPoint f (D.real (z j)) := by
      by_cases h : f ∈ K
      · exact ⟨0, by simpa [z, nsmul_eq_mul] using hsep f h⟩
      · obtain ⟨j, hj⟩ := outside f h
        refine ⟨j.succ, ?_⟩
        simpa [z, nsmul_eq_mul] using add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hj hd)
          (mul_le_mul_of_nonneg_left (hv f) (Nat.cast_nonneg r))
    obtain ⟨j, hj⟩ := D.real_compare (D.exactOn.add_mem (D.exactOn.nsmul_mem hx d)
      (D.exactOn.nsmul_mem ht r)) hb z hc
    cases j using Fin.cases with
    | zero => simp [z, nsmul_eq_mul, hrs.not_ge] at hj
    | succ j =>
      simp only [z, Fin.cons_succ, map_add, map_nsmul, nsmul_eq_mul] at hj
      have hdiff : (r : ℝ) * D.price v < d * (D.price x - D.price (y i)) := by
        unfold d; push_cast; linarith [fail i]
      linarith only [hj, hdiff, mul_le_mul_of_nonneg_left (hi j) hd.le,
        mul_nonneg (Nat.cast_nonneg r) (D.nonneg t)]
  · exact D.real_compare hx (D.lift x) y (fun f => outside f fun hf => he ⟨f, hf⟩)

/-- An exact product lifted into a single real supply can be protected while
satisfying *all* the prices, including exactness on the target monoid. -/
theorem protect {t : M} (ht : t ∈ D.exactOn) {T : NonzeroProduct.{0} I ℝ}
    (hT : Lift (classOfProduct (D.two t)) (classOfProduct T)) :
    ∃ p ∈ D.good, D.price t ≤ p.2 * logPoint p.1 T := by
  let : CompactSpace (Point I ℝ) := isCompact_iff_compactSpace.mp isCompact_spectrum
  let S := {f : Point I ℝ | D.price t * logPoint f (D.real D.anchor) ≤
      D.price D.anchor * logPoint f T}
  have hc : IsClosed S := isClosed_le (continuous_const.mul (continuous_log _))
    (continuous_const.mul (continuous_log _))
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨f, hf⟩ := D.cut
  have : Nonempty S := ⟨f, by
    change D.price t * logPoint f _ ≤ _
    rw [hf, mul_zero]
    exact mul_nonneg D.pos.le (log_nonneg _ _)⟩
  obtain ⟨s, c, hpos, hle, heq⟩ := select_spectral_price_of_finite_comparison
    (fun s : S => (logPoint s.val).comp D.real) D.price D.exactOn 0 D.anchor
    (fun _ => (continuous_log _).comp continuous_subtype_val)
    (fun _ _ => log_nonneg _ _) D.nonneg D.mem D.pos
    (fun s => ⟨D.full, zero_lt_one.trans_le (log_full s.val D.full_real)⟩)
    (by
      intro x hx J y cover
      simp only [zero_add] at cover ⊢
      exact D.restricted_comparison ht hT hx y (fun f hf => cover ⟨f, hf⟩))
  refine ⟨(s.val, c), ⟨hpos.le, hle, heq⟩, ?_⟩
  have he : c * logPoint s.val (D.real D.anchor) = D.price D.anchor := heq _ D.mem
  apply le_of_mul_le_mul_left _ D.pos
  change D.price D.anchor * D.price t ≤ D.price D.anchor * (c * logPoint s.val T)
  have hs := mul_le_mul_of_nonneg_left s.property hpos.le
  linarith only [hs, congrArg (fun b => b * D.price t) he]

#print axioms protect
end NATG.PriceTransfer
