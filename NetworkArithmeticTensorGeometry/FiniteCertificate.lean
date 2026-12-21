import NetworkArithmeticTensorGeometry.Asymptotic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Exact finite spectral certificates of size at most `|E|`

For any finite connected network `N : Network V E` with nonnegative link prices
(including zero prices), any ground field `K`, and any finite tensor `X`, the
semi-infinite spectral optimization problem `N.spectralCost X` admits an exact
finite dual certificate supported on at most `Fintype.card E` normalized spectral
points with linearly independent edge-price vectors.

No attainment assumption on the primal infimum is required; indeed, when some
edge prices vanish, the primal feasible region can be unbounded in zero-price
directions. When all link prices are strictly positive, primal attainment holds
as well and pairs with the finite dual certificate via complementary slackness.
-/

noncomputable section

open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped NNReal

namespace NATG.Network

section General

variable {V E K : Type} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
  [Field K] (N : Network V E) (X : Raw.{0} V K)

/-- When the normalized spectrum is empty (a single-site network), the zero
capacity vector is trivially spectrally feasible. -/
theorem spectralFeasible_zero_of_isEmpty [IsEmpty (SpectralPoint V K)] :
    N.SpectralFeasible X 0 :=
  ⟨fun _ => le_rfl, fun φ => (IsEmpty.false φ).elim⟩

/-- The zero tensor has zero spectral price at every point, so the zero
capacity vector is spectrally feasible. -/
theorem spectralFeasible_zero_of_coeff_eq_zero (hx : X.coeff = 0) :
    N.SpectralFeasible X 0 := by
  refine ⟨fun _ => le_rfl, fun φ => ?_⟩
  simp [rawLogPrice_zero φ 1 X hx]

/-- The primal spectral feasible set is always nonempty, without requiring
`X.coeff ≠ 0` or `Nontrivial V`. -/
theorem spectralPrices_nonempty : (N.spectralPrices X).Nonempty := by
  by_cases hx : X.coeff = 0
  · exact ⟨0, 0, N.spectralFeasible_zero_of_coeff_eq_zero X hx, by simp⟩
  · exact (N.blockPrices_nonempty X).mono (N.blockPrices_subset X hx)

/-- The spectral cost is always nonnegative. -/
theorem spectralCost_nonneg : 0 ≤ N.spectralCost X := by
  refine le_csInf (N.spectralPrices_nonempty X) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Finset.sum_nonneg fun e _ => mul_nonneg (N.price_nonneg e) (hx.1 e)

/-- Any spectrally feasible link allocation upper-bounds `N.spectralCost X`. -/
theorem spectralCost_le_of_spectralFeasible {x : E → ℝ} (hx : N.SpectralFeasible X x) :
    N.spectralCost X ≤ ∑ e, N.price e * x e :=
  csInf_le (N.spectralPrices_bddBelow X) ⟨x, hx, rfl⟩

theorem spectralCost_eq_zero_of_isEmpty [IsEmpty (SpectralPoint V K)] :
    N.spectralCost X = 0 :=
  le_antisymm
    ((N.spectralCost_le_of_spectralFeasible X (N.spectralFeasible_zero_of_isEmpty X)).trans_eq
      (by simp))
    (N.spectralCost_nonneg X)

theorem spectralCost_eq_zero_of_coeff_eq_zero (hx : X.coeff = 0) :
    N.spectralCost X = 0 :=
  le_antisymm
    ((N.spectralCost_le_of_spectralFeasible X
      (N.spectralFeasible_zero_of_coeff_eq_zero X hx)).trans_eq (by simp))
    (N.spectralCost_nonneg X)

/-- Weak duality for any finite nonnegative combination of normalized spectral
points whose weighted wire prices stay within every link's unit price budget. -/
theorem finite_spectral_weak_duality {k : ℕ}
    (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbud : ∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e)
    {x : E → ℝ} (hx : N.SpectralFeasible X x) :
    ∑ i, w i * rawLogPrice (φ i) 1 X ≤ ∑ e, N.price e * x e := by
  calc
    ∑ i, w i * rawLogPrice (φ i) 1 X
      ≤ ∑ i, w i * ∑ e, N.wirePrice (φ i) e * x e :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx.2 (φ i)) (hw i)
    _ = ∑ e, (∑ i, w i * N.wirePrice (φ i) e) * x e := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
        exact Finset.sum_comm
    _ ≤ ∑ e, N.price e * x e :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hbud e) (hx.1 e)

/-- Every finite dual-feasible spectral weighting lower-bounds `N.spectralCost X`. -/
theorem finite_spectral_le_spectralCost {k : ℕ}
    (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbud : ∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e) :
    ∑ i, w i * rawLogPrice (φ i) 1 X ≤ N.spectralCost X := by
  refine le_csInf (N.spectralPrices_nonempty X) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact N.finite_spectral_weak_duality X φ w hw hbud hx

/-- For a nonzero target tensor, every finite dual-feasible spectral weighting
lower-bounds the operational `N.asymptoticCost X`. -/
theorem finite_spectral_le_asymptoticCost (hx : X.coeff ≠ 0) {k : ℕ}
    (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbud : ∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e) :
    ∑ i, w i * rawLogPrice (φ i) 1 X ≤ N.asymptoticCost X := by
  rw [N.asymptoticCost_eq_spectralCost X hx]
  exact N.finite_spectral_le_spectralCost X φ w hw hbud

/-- Direct operational lower bound on every finite-block realization. -/
theorem finite_spectral_le_blockCost (hx : X.coeff ≠ 0) {k : ℕ}
    (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbud : ∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e)
    {m : ℕ} (hm : 0 < m) {D : E → ℕ} {hd : ∀ e, 0 < D e}
    (hr : N.Realizes X m D hd) :
    ∑ i, w i * rawLogPrice (φ i) 1 X ≤ N.cost D / m := by
  have h := N.finite_spectral_weak_duality X φ w hw hbud (N.spectral_of_realizes X hx hm hr)
  simpa only [cost, ← mul_div_assoc, Finset.sum_div] using h

end General

section ConvexAnalysis

/-- Finite-dimensional Carathéodory compactness: the convex hull of the
continuous image of a nonempty compact space in a finite-dimensional real
normed space is compact. -/
private theorem isCompact_convexHull_range_of_compact
    {X : Type*} {F : Type} [TopologicalSpace X] [CompactSpace X] (hne : Nonempty X)
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    [ContinuousAdd F] [ContinuousSMul ℝ F] [FiniteDimensional ℝ F]
    {f : X → F} (hf : Continuous f) :
    IsCompact (convexHull ℝ (Set.range f)) := by
  classical
  let d : ℕ := Module.finrank ℝ F
  let Δ : Set (Fin (d + 1) → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_closed : IsClosed Δ := by
    have hΔ_eq : Δ = (⋂ i : Fin (d + 1), {w : Fin (d + 1) → ℝ | 0 ≤ w i}) ∩
        {w : Fin (d + 1) → ℝ | ∑ i, w i = 1} := by
      ext w; simp [Δ]
    rw [hΔ_eq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : Fin (d + 1) => Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc
      w i ≤ ∑ j, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2
  have hΔ_compact : IsCompact Δ :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hΔ_closed hΔ_sub
  let : CompactSpace Δ := isCompact_iff_compactSpace.mp hΔ_compact
  let Φ : Δ × (Fin (d + 1) → X) → F :=
    fun p => ∑ i : Fin (d + 1), p.1.1 i • f (p.2 i)
  have hΦ_cont : Continuous Φ :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        (hf.comp ((continuous_apply i).comp continuous_snd))
  have hrange : convexHull ℝ (Set.range f) = Set.range Φ := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, hfin, z, w, hz_sub, hind, hw_pos, hw_sum, hw_eq⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ d + 1 :=
        hind.card_le_finrank_succ.trans
          (Nat.add_le_add_right (Submodule.finrank_le (vectorSpan ℝ (Set.range z))) 1)
      let m : ℕ := Fintype.card ι
      let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
      have hpre : ∀ i : ι, ∃ s : X, f s = z i := fun i =>
        Set.mem_range.mp (hz_sub (Set.mem_range_self i))
      choose g hg using hpre
      let x₀ : X := Classical.choice hne
      let w' : Fin (d + 1) → ℝ := fun j => if h : j.1 < m then w (e ⟨j.1, h⟩) else 0
      let ψ : Fin (d + 1) → X := fun j => if h : j.1 < m then g (e ⟨j.1, h⟩) else x₀
      have hsum_cast : ∀ (α : Type) [AddCommMonoid α] (u : Fin m → α),
          ∑ j : Fin (d + 1), (if h : j.1 < m then u ⟨j.1, h⟩ else 0) = ∑ k : Fin m, u k := by
        intro α _ u
        let emb : Fin m ↪ Fin (d + 1) := Fin.castLEEmb hcard
        have h1 : ∑ j : Fin (d + 1), (if h : j.1 < m then u ⟨j.1, h⟩ else 0) =
            ∑ j ∈ Finset.univ.map emb, (if h : j.1 < m then u ⟨j.1, h⟩ else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) ?_
          intro j _ hj
          have hnot : ¬ j.1 < m := by
            intro hlt
            apply hj
            exact Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          simp [hnot]
        rw [h1, Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [emb]
      have hw'_mem : w' ∈ Δ := by
        refine ⟨fun j => ?_, ?_⟩
        · dsimp only [w']
          split_ifs with h
          · exact (hw_pos _).le
          · exact le_rfl
        · calc
            ∑ j : Fin (d + 1), w' j = ∑ k : Fin m, w (e k) := hsum_cast ℝ (fun k => w (e k))
            _ = ∑ i : ι, w i := e.sum_comp w
            _ = 1 := hw_sum
      refine ⟨(⟨w', hw'_mem⟩, ψ), ?_⟩
      change ∑ j : Fin (d + 1), w' j • f (ψ j) = x
      have hterm : ∀ j : Fin (d + 1),
          w' j • f (ψ j) = if h : j.1 < m then w (e ⟨j.1, h⟩) • z (e ⟨j.1, h⟩) else 0 := by
        intro j
        dsimp only [w', ψ]
        split_ifs with h
        · rw [hg]
        · simp
      simp_rw [hterm]
      calc
        ∑ j : Fin (d + 1), (if h : j.1 < m then w (e ⟨j.1, h⟩) • z (e ⟨j.1, h⟩) else 0)
          = ∑ k : Fin m, w (e k) • z (e k) := hsum_cast F (fun k => w (e k) • z (e k))
        _ = ∑ i : ι, w i • z i := e.sum_comp (fun i => w i • z i)
        _ = x := hw_eq
    · rintro _ ⟨⟨⟨w, hw⟩, ψ⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w (fun i => f (ψ i)) hw.1 hw.2
        (fun i => Set.mem_range_self (ψ i)) rfl
  rw [hrange]
  exact isCompact_range hΦ_cont

variable {V E K : Type} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
  [Field K] (N : Network V E) (X : Raw.{0} V K)

private def specPointVec (φ : SpectralPoint V K) : (E → ℝ) × ℝ :=
  (N.wirePrice φ, rawLogPrice φ 1 X)

private theorem continuous_wirePrice :
    Continuous (fun φ : SpectralPoint V K => N.wirePrice φ) := by
  refine continuous_pi fun e => ?_
  have hne : (Raw.maskDiagonal K {N.left e, N.right e} (Fin 2)).coeff ≠ 0 :=
    Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty _ _) (Fin 2)
  have h1 : (1 : TensorClass.{0} V K) ≤ ofRaw (Raw.maskDiagonal K {N.left e, N.right e} (Fin 2)) :=
    ofRaw_one_le_of_nonzero _ hne
  simpa only [wirePrice, SpectralPoint.diversity, maskDiagonalPrice, rawLogPrice, one_mul] using
    (continuous_log_price h1)

omit [DecidableEq V] in
private theorem continuous_rawLogPrice (hx : X.coeff ≠ 0) :
    Continuous (fun φ : SpectralPoint V K => rawLogPrice φ 1 X) := by
  have h1 : (1 : TensorClass.{0} V K) ≤ ofRaw X := ofRaw_one_le_of_nonzero X hx
  simpa only [rawLogPrice, one_mul] using (continuous_log_price h1)

private theorem continuous_specPointVec (hx : X.coeff ≠ 0) :
    Continuous (specPointVec N X) :=
  (continuous_wirePrice N).prodMk (continuous_rawLogPrice X hx)

/-- The epigraph-like convex cone generated by the spectral price image
`Set.range (specPointVec N X)` together with nonnegative edge-budget slack
and nonnegative objective slack. -/
private def dualCone : Set ((E → ℝ) × ℝ) :=
  { z | ∃ (c : (E → ℝ) × ℝ) (t : ℝ),
      c ∈ convexHull ℝ (Set.range (specPointVec N X)) ∧ 0 ≤ t ∧
      (∀ e, t * c.1 e ≤ z.1 e) ∧ z.2 ≤ t * c.2 }

private theorem zero_mem_dualCone (hne : Nonempty (SpectralPoint V K)) :
    (0 : (E → ℝ) × ℝ) ∈ dualCone N X := by
  obtain ⟨φ₀⟩ := hne
  exact ⟨specPointVec N X φ₀, 0, subset_convexHull _ _ (Set.mem_range_self φ₀), le_rfl,
    fun _ => by simp, by simp⟩

private theorem smul_mem_dualCone {r : ℝ} (hr : 0 ≤ r) {z : (E → ℝ) × ℝ}
    (hz : z ∈ dualCone N X) : r • z ∈ dualCone N X := by
  obtain ⟨c, t, hc, ht, h1, h2⟩ := hz
  refine ⟨c, r * t, hc, mul_nonneg hr ht, fun e => ?_, ?_⟩
  · simpa only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left (h1 e) hr
  · simpa only [Prod.smul_snd, smul_eq_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left h2 hr

private theorem convex_dualCone (hne : Nonempty (SpectralPoint V K)) :
    Convex ℝ (dualCone N X) := by
  rintro z₁ ⟨c₁, t₁, hc₁, ht₁, h₁a, h₁b⟩ z₂ ⟨c₂, t₂, hc₂, ht₂, h₂a, h₂b⟩ α β hα hβ _
  let t : ℝ := α * t₁ + β * t₂
  have ht : 0 ≤ t := add_nonneg (mul_nonneg hα ht₁) (mul_nonneg hβ ht₂)
  rcases eq_or_lt_of_le ht with ht0 | htpos
  · have h10 : α * t₁ = 0 := by
      have : 0 ≤ α * t₁ := mul_nonneg hα ht₁
      have : 0 ≤ β * t₂ := mul_nonneg hβ ht₂
      linarith
    have h20 : β * t₂ = 0 := by linarith
    obtain ⟨φ₀⟩ := hne
    refine ⟨specPointVec N X φ₀, 0, subset_convexHull _ _ (Set.mem_range_self φ₀), le_rfl,
      fun e => ?_, ?_⟩
    · simp only [zero_mul, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha := mul_le_mul_of_nonneg_left (h₁a e) hα
      have hb := mul_le_mul_of_nonneg_left (h₂a e) hβ
      rw [← mul_assoc, h10, zero_mul] at ha
      rw [← mul_assoc, h20, zero_mul] at hb
      linarith
    · simp only [zero_mul, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have ha := mul_le_mul_of_nonneg_left h₁b hα
      have hb := mul_le_mul_of_nonneg_left h₂b hβ
      rw [← mul_assoc, h10, zero_mul] at ha
      rw [← mul_assoc, h20, zero_mul] at hb
      linarith
  · let μ₁ : ℝ := α * t₁ / t
    let μ₂ : ℝ := β * t₂ / t
    have hμ₁ : 0 ≤ μ₁ := div_nonneg (mul_nonneg hα ht₁) htpos.le
    have hμ₂ : 0 ≤ μ₂ := div_nonneg (mul_nonneg hβ ht₂) htpos.le
    have hμsum : μ₁ + μ₂ = 1 := by
      dsimp only [μ₁, μ₂]
      rw [← add_div, div_self htpos.ne']
    let c : (E → ℝ) × ℝ := μ₁ • c₁ + μ₂ • c₂
    have hc : c ∈ convexHull ℝ (Set.range (specPointVec N X)) :=
      (convex_convexHull ℝ _) hc₁ hc₂ hμ₁ hμ₂ hμsum
    refine ⟨c, t, hc, htpos.le, fun e => ?_, ?_⟩
    · have hcomb : t * c.1 e = α * (t₁ * c₁.1 e) + β * (t₂ * c₂.1 e) := by
        dsimp only [c, μ₁, μ₂]
        simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [htpos.ne']
      rw [hcomb]
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h₁a e) hα) (mul_le_mul_of_nonneg_left (h₂a e) hβ)
    · have hcomb : t * c.2 = α * (t₁ * c₁.2) + β * (t₂ * c₂.2) := by
        dsimp only [c, μ₁, μ₂]
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp [htpos.ne']
      rw [hcomb]
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁b hα) (mul_le_mul_of_nonneg_left h₂b hβ)

private theorem one_le_sum_of_mem_convexHull {c : (E → ℝ) × ℝ}
    (hc : c ∈ convexHull ℝ (Set.range (specPointVec N X))) :
    1 ≤ ∑ e, c.1 e := by
  let H : Set ((E → ℝ) × ℝ) := { p | 1 ≤ ∑ e, p.1 e }
  have hsub : Set.range (specPointVec N X) ⊆ H := by
    rintro _ ⟨φ, rfl⟩
    exact N.wirePrice_sum φ
  have hconv : Convex ℝ H := by
    intro p hp q hq a b ha hb hab
    change 1 ≤ ∑ e, (a * p.1 e + b * q.1 e)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : a * 1 ≤ a * ∑ e, p.1 e := mul_le_mul_of_nonneg_left hp ha
    have h2 : b * 1 ≤ b * ∑ e, q.1 e := mul_le_mul_of_nonneg_left hq hb
    linarith
  exact convexHull_min hsub hconv hc

private theorem isClosed_dualCone (hne : Nonempty (SpectralPoint V K)) (hx : X.coeff ≠ 0) :
    IsClosed (dualCone N X) := by
  have : CompactSpace (SpectralPoint V K) := isCompact_iff_compactSpace.mp isCompact_spectrum
  have hC_compact : IsCompact (convexHull ℝ (Set.range (specPointVec N X))) :=
    isCompact_convexHull_range_of_compact hne (continuous_specPointVec N X hx)
  refine IsSeqClosed.isClosed fun z_seq z hmem htend => ?_
  choose c_seq t_seq hc_seq ht_seq h1_seq h2_seq using hmem
  have hsum_tend : Filter.Tendsto (fun n => ∑ e, (z_seq n).1 e) Filter.atTop
      (nhds (∑ e, z.1 e)) :=
    tendsto_finsetSum _ fun e _ =>
      ((continuous_apply e).comp continuous_fst).continuousAt.tendsto.comp htend
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∑ e, (z_seq n).1 e ≤ M := by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hsum_tend).subset_closedBall 0
    refine ⟨max 0 B, le_max_left _ _, fun n => ?_⟩
    have hn : Dist.dist (∑ e, (z_seq n).1 e) 0 ≤ B := hB (Set.mem_range_self n)
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans (hn.trans (le_max_right _ _))
  obtain ⟨M, hM0, hM⟩ := hbdd
  have ht_le : ∀ n, t_seq n ≤ M := fun n => by
    have h1 : 1 ≤ ∑ e, (c_seq n).1 e := one_le_sum_of_mem_convexHull N X (hc_seq n)
    calc
      t_seq n = t_seq n * 1 := (mul_one _).symm
      _ ≤ t_seq n * ∑ e, (c_seq n).1 e := mul_le_mul_of_nonneg_left h1 (ht_seq n)
      _ = ∑ e, t_seq n * (c_seq n).1 e := Finset.mul_sum _ _ _
      _ ≤ ∑ e, (z_seq n).1 e := Finset.sum_le_sum fun e _ => h1_seq n e
      _ ≤ M := hM n
  have hprod_compact :
      IsCompact (convexHull ℝ (Set.range (specPointVec N X)) ×ˢ Set.Icc (0 : ℝ) M) :=
    hC_compact.prod isCompact_Icc
  have hpair_mem : ∀ n, (c_seq n, t_seq n) ∈
      convexHull ℝ (Set.range (specPointVec N X)) ×ˢ Set.Icc (0 : ℝ) M :=
    fun n => ⟨hc_seq n, ht_seq n, ht_le n⟩
  obtain ⟨⟨c, t⟩, ⟨hc, ht0, _⟩, ψ, hψ_mono, hψ_tend⟩ :=
    hprod_compact.tendsto_subseq hpair_mem
  have hc_tend : Filter.Tendsto (c_seq ∘ ψ) Filter.atTop (nhds c) :=
    continuous_fst.continuousAt.tendsto.comp hψ_tend
  have ht_tend : Filter.Tendsto (t_seq ∘ ψ) Filter.atTop (nhds t) :=
    continuous_snd.continuousAt.tendsto.comp hψ_tend
  have hz_sub : Filter.Tendsto (z_seq ∘ ψ) Filter.atTop (nhds z) :=
    htend.comp hψ_mono.tendsto_atTop
  refine ⟨c, t, hc, ht0, fun e => ?_, ?_⟩
  · have hlhs : Filter.Tendsto (fun n => t_seq (ψ n) * (c_seq (ψ n)).1 e) Filter.atTop
        (nhds (t * c.1 e)) :=
      ht_tend.mul (((continuous_apply e).comp continuous_fst).continuousAt.tendsto.comp hc_tend)
    have hrhs : Filter.Tendsto (fun n => (z_seq (ψ n)).1 e) Filter.atTop (nhds (z.1 e)) :=
      ((continuous_apply e).comp continuous_fst).continuousAt.tendsto.comp hz_sub
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => h1_seq (ψ n) e)
  · have hlhs : Filter.Tendsto (fun n => (z_seq (ψ n)).2) Filter.atTop (nhds z.2) :=
      continuous_snd.continuousAt.tendsto.comp hz_sub
    have hrhs : Filter.Tendsto (fun n => t_seq (ψ n) * (c_seq (ψ n)).2) Filter.atTop
        (nhds (t * c.2)) :=
      ht_tend.mul (continuous_snd.continuousAt.tendsto.comp hc_tend)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall fun n => h2_seq (ψ n))

/-- Separating `(N.price, N.spectralCost X)` from the closed convex cone
`dualCone N X` would produce a spectrally feasible allocation strictly cheaper
than `N.spectralCost X`. -/
private theorem mem_dualCone_spectralCost
    (hne : Nonempty (SpectralPoint V K)) (hx : X.coeff ≠ 0) :
    (N.price, N.spectralCost X) ∈ dualCone N X := by
  classical
  by_contra hnot
  obtain ⟨L, u, hLu, hK⟩ := geometric_hahn_banach_point_closed
    (convex_dualCone N X hne) (isClosed_dualCone N X hne hx) hnot
  have hu_neg : u < 0 := by
    have h0 := hK 0 (zero_mem_dualCone N X hne)
    simpa using h0
  have hL_target_neg : L (N.price, N.spectralCost X) < 0 := hLu.trans hu_neg
  have hL_nonneg : ∀ z ∈ dualCone N X, 0 ≤ L z := by
    intro z hz
    by_contra! hneg
    let r : ℝ := (|u| + 1) / (-L z)
    have hr : 0 ≤ r := div_nonneg (by positivity) (neg_pos.mpr hneg).le
    have hrz := hK (r • z) (smul_mem_dualCone N X hr hz)
    rw [map_smul, smul_eq_mul] at hrz
    have hval : r * L z = -(|u| + 1) := by
      dsimp only [r]
      have hne0 : L z ≠ 0 := hneg.ne
      field_simp [hne0]
    rw [hval] at hrz
    have habs : -|u| ≤ u := neg_abs_le u
    linarith
  let x : E → ℝ := fun e => L (Pi.single e 1, 0)
  let μ : ℝ := L (0, -1)
  have hL_eval : ∀ a : E → ℝ, ∀ b : ℝ, L (a, b) = (∑ e, a e * x e) - μ * b := by
    intro a b
    have hdecomp : (a, b) = (∑ e : E, a e • ((Pi.single e (1 : ℝ), (0 : ℝ)))) +
        (-b) • ((0 : E → ℝ), (-1 : ℝ)) := by
      ext e
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
        rw [Finset.sum_eq_single e]
        · simp
        · intro e' _ hne'
          simp [Pi.single_eq_of_ne (Ne.symm hne')]
        · intro h
          exact (h (Finset.mem_univ e)).elim
      · simp [Prod.snd_add, Prod.snd_sum]
    conv_lhs => rw [hdecomp]
    rw [map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul, x, μ]
    ring
  have hx_nonneg : ∀ e, 0 ≤ x e := by
    intro e
    apply hL_nonneg
    obtain ⟨φ₀⟩ := hne
    refine ⟨specPointVec N X φ₀, 0, subset_convexHull _ _ (Set.mem_range_self φ₀), le_rfl,
      fun e' => ?_, by simp⟩
    simp only [zero_mul]
    by_cases h : e' = e
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hμ_nonneg : 0 ≤ μ := by
    apply hL_nonneg
    obtain ⟨φ₀⟩ := hne
    exact ⟨specPointVec N X φ₀, 0, subset_convexHull _ _ (Set.mem_range_self φ₀), le_rfl,
      fun _ => by simp, by norm_num⟩
  have hstrict : ∑ e, N.price e * x e < μ * N.spectralCost X := by
    have h := hL_target_neg
    rw [hL_eval] at h
    linarith
  have hsum_nonneg : 0 ≤ ∑ e, N.price e * x e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (N.price_nonneg e) (hx_nonneg e)
  have hμ_pos : 0 < μ := by
    rcases eq_or_lt_of_le hμ_nonneg with h0 | hpos
    · rw [← h0, zero_mul] at hstrict
      linarith
    · exact hpos
  have hfeas : N.SpectralFeasible X (fun e => x e / μ) := by
    refine ⟨fun e => div_nonneg (hx_nonneg e) hμ_pos.le, fun φ => ?_⟩
    have hmem : specPointVec N X φ ∈ dualCone N X :=
      ⟨specPointVec N X φ, 1, subset_convexHull _ _ (Set.mem_range_self φ), zero_le_one,
        fun _ => by simp, by simp⟩
    have hval := hL_nonneg _ hmem
    rw [specPointVec, hL_eval] at hval
    have hmul : μ * rawLogPrice φ 1 X ≤ ∑ e, N.wirePrice φ e * x e := by linarith
    calc
      rawLogPrice φ 1 X ≤ (∑ e, N.wirePrice φ e * x e) / μ :=
        (le_div_iff₀' hμ_pos).mpr hmul
      _ = ∑ e, N.wirePrice φ e * (x e / μ) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun e _ => by ring
  have hcost_lt : ∑ e, N.price e * (x e / μ) < N.spectralCost X := by
    have heq : ∑ e, N.price e * (x e / μ) = (∑ e, N.price e * x e) / μ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun e _ => by ring
    rw [heq, div_lt_iff₀' hμ_pos]
    exact hstrict
  exact (N.spectralCost_le_of_spectralFeasible X hfeas).not_gt hcost_lt

/-- Unbounded-size finite exact spectral certificate, covering all edge cases
(`IsEmpty (SpectralPoint V K)`, `X.coeff = 0`, and zero edge prices). -/
private theorem exists_finite_certificate_unbounded :
    ∃ (k : ℕ) (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e) ∧
      ∑ i, w i * rawLogPrice (φ i) 1 X = N.spectralCost X := by
  by_cases hne : Nonempty (SpectralPoint V K)
  · by_cases hx : X.coeff = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun e => ?_, ?_⟩
      · simpa using N.price_nonneg e
      · simp [N.spectralCost_eq_zero_of_coeff_eq_zero X hx]
    · obtain ⟨c, t, hc, ht, h1, h2⟩ := mem_dualCone_spectralCost N X hne hx
      obtain ⟨ι, hfin, lam, z, hlam0, hlam1, hz_mem, hz_eq⟩ :=
        mem_convexHull_iff_exists_fintype.mp hc
      choose φ hφ using fun i : ι => Set.mem_range.mp (hz_mem i)
      let k : ℕ := Fintype.card ι
      let eqv : Fin k ≃ ι := (Fintype.equivFin ι).symm
      let φ' : Fin k → SpectralPoint V K := fun i => φ (eqv i)
      let w' : Fin k → ℝ := fun i => t * lam (eqv i)
      have hw' : ∀ i, 0 ≤ w' i := fun i => mul_nonneg ht (hlam0 (eqv i))
      have hcoord1 : ∀ e, ∑ i : Fin k, w' i * N.wirePrice (φ' i) e = t * c.1 e := by
        intro e
        have hc1 : c.1 e = ∑ i : ι, lam i * N.wirePrice (φ i) e := by
          rw [← hz_eq]
          simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hφ i, specPointVec]
        rw [hc1, Finset.mul_sum]
        calc
          ∑ i : Fin k, w' i * N.wirePrice (φ' i) e
            = ∑ i : Fin k, t * (lam (eqv i) * N.wirePrice (φ (eqv i)) e) :=
              Finset.sum_congr rfl fun i _ => by dsimp only [w', φ']; ring
          _ = ∑ i : ι, t * (lam i * N.wirePrice (φ i) e) :=
              eqv.sum_comp (fun i => t * (lam i * N.wirePrice (φ i) e))
      have hcoord2 : ∑ i : Fin k, w' i * rawLogPrice (φ' i) 1 X = t * c.2 := by
        have hc2 : c.2 = ∑ i : ι, lam i * rawLogPrice (φ i) 1 X := by
          rw [← hz_eq]
          simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hφ i, specPointVec]
        rw [hc2, Finset.mul_sum]
        calc
          ∑ i : Fin k, w' i * rawLogPrice (φ' i) 1 X
            = ∑ i : Fin k, t * (lam (eqv i) * rawLogPrice (φ (eqv i)) 1 X) :=
              Finset.sum_congr rfl fun i _ => by dsimp only [w', φ']; ring
          _ = ∑ i : ι, t * (lam i * rawLogPrice (φ i) 1 X) :=
              eqv.sum_comp (fun i => t * (lam i * rawLogPrice (φ i) 1 X))
      have hbud : ∀ e, ∑ i : Fin k, w' i * N.wirePrice (φ' i) e ≤ N.price e := fun e => by
        rw [hcoord1 e]
        exact h1 e
      have hval : ∑ i : Fin k, w' i * rawLogPrice (φ' i) 1 X = N.spectralCost X := by
        apply le_antisymm
        · exact N.finite_spectral_le_spectralCost X φ' w' hw' hbud
        · rw [hcoord2]
          exact h2
      exact ⟨k, φ', w', hw', hbud, hval⟩
  · have : IsEmpty (SpectralPoint V K) := not_nonempty_iff.mp hne
    refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun e => ?_, ?_⟩
    · simpa using N.price_nonneg e
    · simp [N.spectralCost_eq_zero_of_isEmpty X]

end ConvexAnalysis

section SupportReduction

variable {V E K : Type} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
  [Field K] (N : Network V E) (X : Raw.{0} V K)

/-- Any nontrivial linear relation among wire-price vectors must have both
strictly negative and strictly positive coefficients, since every wire-price
vector has coordinate sum at least `1`. -/
private theorem exists_neg_of_wirePrice_relation {k : ℕ}
    (φ : Fin k → SpectralPoint V K) {c : Fin k → ℝ}
    (hrel : ∑ i, c i • N.wirePrice (φ i) = 0) (hne : ∃ i, c i ≠ 0) :
    ∃ i, c i < 0 := by
  by_contra! hnonneg
  obtain ⟨i₀, hi₀⟩ := hne
  have hi₀_pos : 0 < c i₀ := lt_of_le_of_ne (hnonneg i₀) hi₀.symm
  have hsum_zero : ∑ i, c i * ∑ e, N.wirePrice (φ i) e = 0 := by
    calc
      ∑ i, c i * ∑ e, N.wirePrice (φ i) e
        = ∑ i, ∑ e, c i * N.wirePrice (φ i) e := by
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ e, ∑ i, c i * N.wirePrice (φ i) e := Finset.sum_comm
      _ = ∑ e, (0 : ℝ) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          have he := congrFun hrel e
          simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he
      _ = 0 := Finset.sum_const_zero
  have hsum_pos : 0 < ∑ i, c i * ∑ e, N.wirePrice (φ i) e := by
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hnonneg i) (zero_le_one.trans (N.wirePrice_sum (φ i))))
      ⟨i₀, Finset.mem_univ _, mul_pos hi₀_pos (zero_lt_one.trans_le (N.wirePrice_sum (φ i₀)))⟩
  exact hsum_pos.ne' hsum_zero

/-- Dropping an index with weight `0` preserves edge feasibility and exact
certification while shrinking the support size by `1`. -/
private theorem drop_zero_weight {n : ℕ}
    (φ : Fin (n + 1) → SpectralPoint V K) (w : Fin (n + 1) → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbud : ∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e)
    (heq : ∑ i, w i * rawLogPrice (φ i) 1 X = N.spectralCost X)
    {i₀ : Fin (n + 1)} (hz : w i₀ = 0) :
    (∀ j : Fin n, 0 ≤ w (i₀.succAbove j)) ∧
    (∀ e, ∑ j : Fin n, w (i₀.succAbove j) * N.wirePrice (φ (i₀.succAbove j)) e ≤ N.price e) ∧
    ∑ j : Fin n, w (i₀.succAbove j) * rawLogPrice (φ (i₀.succAbove j)) 1 X = N.spectralCost X := by
  refine ⟨fun j => hw _, fun e => ?_, ?_⟩
  · have hsum := Fin.sum_univ_succAbove (fun i => w i * N.wirePrice (φ i) e) i₀
    rw [hz, zero_mul, zero_add] at hsum
    rw [← hsum]
    exact hbud e
  · have hsum := Fin.sum_univ_succAbove (fun i => w i * rawLogPrice (φ i) 1 X) i₀
    rw [hz, zero_mul, zero_add] at hsum
    rw [← hsum]
    exact heq

/-- Pivoting along any linear dependence among the wire-price vectors reduces
an exact finite spectral certificate to one with strictly positive weights and
linearly independent edge-price vectors (hence cardinality at most `|E|`). -/
private theorem reduce_certificate_support :
    ∀ k : ℕ, ∀ (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ),
      (∀ i, 0 ≤ w i) →
      (∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e) →
      ∑ i, w i * rawLogPrice (φ i) 1 X = N.spectralCost X →
      ∃ (m : ℕ) (φ' : Fin m → SpectralPoint V K) (w' : Fin m → ℝ),
        (∀ i, 0 < w' i) ∧
        LinearIndependent ℝ (fun i => N.wirePrice (φ' i)) ∧
        (∀ e, ∑ i, w' i * N.wirePrice (φ' i) e ≤ N.price e) ∧
        ∑ i, w' i * rawLogPrice (φ' i) 1 X = N.spectralCost X
  | 0, φ, w, _, hbud, heq =>
      ⟨0, φ, w, fun i => i.elim0, linearIndependent_empty_type, hbud, heq⟩
  | n + 1, φ, w, hw, hbud, heq => by
      classical
      by_cases hzero : ∃ i₀ : Fin (n + 1), w i₀ = 0
      · obtain ⟨i₀, hi₀⟩ := hzero
        obtain ⟨hw', hbud', heq'⟩ := drop_zero_weight N X φ w hw hbud heq hi₀
        exact reduce_certificate_support n (fun j => φ (i₀.succAbove j))
          (fun j => w (i₀.succAbove j)) hw' hbud' heq'
      · push Not at hzero
        have hw_pos : ∀ i, 0 < w i := fun i => lt_of_le_of_ne (hw i) (hzero i).symm
        by_cases hind : LinearIndependent ℝ (fun i => N.wirePrice (φ i))
        · exact ⟨n + 1, φ, w, hw_pos, hind, hbud, heq⟩
        · have hdep : ∃ c : Fin (n + 1) → ℝ,
              ∑ i, c i • N.wirePrice (φ i) = 0 ∧ ∃ i, c i ≠ 0 := by
            rw [Fintype.linearIndependent_iff] at hind
            push Not at hind
            obtain ⟨c, hsum, i, hi⟩ := hind
            exact ⟨c, hsum, i, hi⟩
          obtain ⟨c₀, hrel₀, hne₀⟩ := hdep
          -- Orient the dependence so that its directional change in objective is nonnegative.
          let B₀ : ℝ := ∑ i, c₀ i * rawLogPrice (φ i) 1 X
          let c : Fin (n + 1) → ℝ := if 0 ≤ B₀ then c₀ else -c₀
          have hrel : ∑ i, c i • N.wirePrice (φ i) = 0 := by
            dsimp only [c]
            split_ifs
            · exact hrel₀
            · simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hrel₀, neg_zero]
          have hne : ∃ i, c i ≠ 0 := by
            obtain ⟨i, hi⟩ := hne₀
            refine ⟨i, ?_⟩
            dsimp only [c]
            split_ifs
            · exact hi
            · exact neg_ne_zero.mpr hi
          have hB : 0 ≤ ∑ i, c i * rawLogPrice (φ i) 1 X := by
            dsimp only [c]
            split_ifs with h
            · exact h
            · simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
              linarith [show B₀ < 0 from lt_of_not_ge h]
          obtain ⟨i_neg, hi_neg⟩ := exists_neg_of_wirePrice_relation N φ hrel hne
          let negSet : Finset (Fin (n + 1)) := Finset.univ.filter fun i => c i < 0
          have hneg_nonempty : negSet.Nonempty :=
            ⟨i_neg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_neg⟩⟩
          obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
            negSet.exists_min_image (fun i => w i / (-c i)) hneg_nonempty
          have hc₀_neg : c i₀ < 0 := (Finset.mem_filter.mp hi₀_mem).2
          let t : ℝ := w i₀ / (-c i₀)
          have ht_pos : 0 < t := div_pos (hw_pos i₀) (neg_pos.mpr hc₀_neg)
          let w₁ : Fin (n + 1) → ℝ := fun i => w i + t * c i
          have hw₁ : ∀ i, 0 ≤ w₁ i := by
            intro i
            dsimp only [w₁]
            by_cases hci : c i < 0
            · have hi_mem : i ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
              have hle : t ≤ w i / (-c i) := hi₀_min i hi_mem
              have hmul : t * (-c i) ≤ w i := (le_div_iff₀ (neg_pos.mpr hci)).mp hle
              linarith
            · have hci0 : 0 ≤ c i := le_of_not_gt hci
              linarith [hw_pos i, mul_nonneg ht_pos.le hci0]
          have hw₁_zero : w₁ i₀ = 0 := by
            dsimp only [w₁, t]
            have hne_c : c i₀ ≠ 0 := hc₀_neg.ne
            field_simp [hne_c]
            ring
          have hrel_e : ∀ e, ∑ i, c i * N.wirePrice (φ i) e = 0 := fun e => by
            have he := congrFun hrel e
            simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using he
          have hbud₁ : ∀ e, ∑ i, w₁ i * N.wirePrice (φ i) e ≤ N.price e := fun e => by
            have hsum : ∑ i, w₁ i * N.wirePrice (φ i) e =
                (∑ i, w i * N.wirePrice (φ i) e) + t * ∑ i, c i * N.wirePrice (φ i) e := by
              simp_rw [w₁, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            rw [hsum, hrel_e e, mul_zero, add_zero]
            exact hbud e
          have heq₁ : ∑ i, w₁ i * rawLogPrice (φ i) 1 X = N.spectralCost X := by
            apply le_antisymm
            · exact N.finite_spectral_le_spectralCost X φ w₁ hw₁ hbud₁
            · have hsum : ∑ i, w₁ i * rawLogPrice (φ i) 1 X =
                  (∑ i, w i * rawLogPrice (φ i) 1 X) + t * ∑ i, c i * rawLogPrice (φ i) 1 X := by
                simp_rw [w₁, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              rw [hsum, heq]
              linarith [mul_nonneg ht_pos.le hB]
          obtain ⟨hw', hbud', heq'⟩ := drop_zero_weight N X φ w₁ hw₁ hbud₁ heq₁ hw₁_zero
          exact reduce_certificate_support n (fun j => φ (i₀.succAbove j))
            (fun j => w₁ (i₀.succAbove j)) hw' hbud' heq'

end SupportReduction

section MainTheorems

variable {V E K : Type} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
  [Field K] (N : Network V E) (X : Raw.{0} V K)

/-- Strong form of the finite spectral certificate theorem: every network
(with nonnegative link prices, allowing zeros) and every raw tensor over any
field admits an exact dual certificate with strictly positive weights and
linearly independent edge-price vectors, hence at most `|E|` distinct spectral
points. -/
theorem exists_finite_spectral_certificate_independent :
    ∃ (k : ℕ) (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ),
      k ≤ Fintype.card E ∧
      (∀ i, 0 < w i) ∧
      LinearIndependent ℝ (fun i => N.wirePrice (φ i)) ∧
      Function.Injective φ ∧
      (∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e) ∧
      ∑ i, w i * rawLogPrice (φ i) 1 X = N.spectralCost X := by
  obtain ⟨k₀, φ₀, w₀, hw₀, hbud₀, heq₀⟩ := exists_finite_certificate_unbounded N X
  obtain ⟨k, φ, w, hw_pos, hind, hbud, heq⟩ :=
    reduce_certificate_support N X k₀ φ₀ w₀ hw₀ hbud₀ heq₀
  have hk : k ≤ Fintype.card E := by
    have h1 := hind.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card] at h1
  have hinj : Function.Injective φ := fun i j hij =>
    hind.injective (by simp [hij])
  exact ⟨k, φ, w, hk, hw_pos, hind, hinj, hbud, heq⟩

/-- Existence of an exact finite dual spectral certificate of size at most `|E|`.
No positivity assumption on edge prices, no `X.coeff ≠ 0` hypothesis, and no
primal attainment assumption are needed. -/
theorem exists_finite_spectral_certificate :
    ∃ (k : ℕ) (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ),
      k ≤ Fintype.card E ∧
      (∀ i, 0 ≤ w i) ∧
      (∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e) ∧
      ∑ i, w i * rawLogPrice (φ i) 1 X = N.spectralCost X := by
  obtain ⟨k, φ, w, hk, hw_pos, _, _, hbud, heq⟩ :=
    N.exists_finite_spectral_certificate_independent X
  exact ⟨k, φ, w, hk, fun i => (hw_pos i).le, hbud, heq⟩

/-- For any nonzero target tensor, `N.asymptoticCost X` is exactly certified by
a finite dual weighting of at most `|E|` normalized spectral points. -/
theorem exists_finite_asymptotic_certificate (hx : X.coeff ≠ 0) :
    ∃ (k : ℕ) (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ),
      k ≤ Fintype.card E ∧
      (∀ i, 0 ≤ w i) ∧
      (∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e) ∧
      ∑ i, w i * rawLogPrice (φ i) 1 X = N.asymptoticCost X := by
  rw [N.asymptoticCost_eq_spectralCost X hx]
  exact N.exists_finite_spectral_certificate X

/-- Values achievable by finite dual spectral certificates of support at most `|E|`. -/
def finiteDualPrices : Set ℝ :=
  { r | ∃ (k : ℕ) (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ),
      k ≤ Fintype.card E ∧
      (∀ i, 0 ≤ w i) ∧
      (∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e) ∧
      ∑ i, w i * rawLogPrice (φ i) 1 X = r }

/-- Exact strong duality between the semi-infinite spectral LP `N.spectralCost X`
and finite dual certificates of cardinality at most `|E|`. -/
theorem spectralCost_eq_sSup_finiteDual :
    N.spectralCost X = sSup (N.finiteDualPrices X) := by
  symm
  apply IsGreatest.csSup_eq
  refine ⟨?_, ?_⟩
  · obtain ⟨k, φ, w, hk, hw, hbud, heq⟩ := N.exists_finite_spectral_certificate X
    exact ⟨k, φ, w, hk, hw, hbud, heq⟩
  · rintro _ ⟨k, φ, w, _, hw, hbud, rfl⟩
    exact N.finite_spectral_le_spectralCost X φ w hw hbud

/-- Exact strong duality for `N.asymptoticCost X` when `X.coeff ≠ 0`. -/
theorem asymptoticCost_eq_sSup_finiteDual (hx : X.coeff ≠ 0) :
    N.asymptoticCost X = sSup (N.finiteDualPrices X) := by
  rw [N.asymptoticCost_eq_spectralCost X hx]
  exact N.spectralCost_eq_sSup_finiteDual X

/-- When all edge prices are strictly positive, the primal infimum
`N.spectralCost X` is attained by a spectrally feasible capacity vector. -/
theorem spectralCost_attained_of_price_pos (hp : ∀ e, 0 < N.price e) :
    ∃ x : E → ℝ, N.SpectralFeasible X x ∧ ∑ e, N.price e * x e = N.spectralCost X := by
  obtain ⟨r₀, x₀, hx₀, hr₀⟩ := N.spectralPrices_nonempty X
  let S : Set (E → ℝ) := { x | N.SpectralFeasible X x ∧ ∑ e, N.price e * x e ≤ r₀ }
  have hS_nonempty : S.Nonempty := ⟨x₀, hx₀, hr₀.le⟩
  have hfeas_closed : IsClosed { x : E → ℝ | N.SpectralFeasible X x } := by
    have h1 : IsClosed { x : E → ℝ | ∀ e, 0 ≤ x e } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun e : E =>
          isClosed_le (continuous_const : Continuous fun _ : E → ℝ => (0 : ℝ)) (continuous_apply e)
    have h2 : IsClosed { x : E → ℝ | ∀ φ : SpectralPoint V K,
        rawLogPrice φ 1 X ≤ ∑ e, N.wirePrice φ e * x e } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun φ : SpectralPoint V K =>
          isClosed_le continuous_const
            (continuous_finsetSum Finset.univ fun e _ =>
              continuous_const.mul (continuous_apply e) :
                Continuous fun x : E → ℝ => ∑ e, N.wirePrice φ e * x e)
    exact h1.inter h2
  have hcost_cont : Continuous (fun x : E → ℝ => ∑ e, N.price e * x e) :=
    continuous_finsetSum Finset.univ fun e _ => continuous_const.mul (continuous_apply e)
  have hS_closed : IsClosed S :=
    hfeas_closed.inter (isClosed_le hcost_cont continuous_const)
  have hS_sub : S ⊆ Set.univ.pi (fun e => Set.Icc (0 : ℝ) (r₀ / N.price e)) := by
    intro x hx e _
    refine ⟨hx.1.1 e, (le_div_iff₀' (hp e)).mpr ?_⟩
    calc
      N.price e * x e ≤ ∑ e', N.price e' * x e' :=
        Finset.single_le_sum (fun e' _ => mul_nonneg (N.price_nonneg e') (hx.1.1 e'))
          (Finset.mem_univ e)
      _ ≤ r₀ := hx.2
  have hS_compact : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_Icc) hS_closed hS_sub
  obtain ⟨x_opt, hx_opt_mem, hx_opt_min⟩ :=
    hS_compact.exists_isMinOn hS_nonempty hcost_cont.continuousOn
  refine ⟨x_opt, hx_opt_mem.1, le_antisymm ?_ (N.spectralCost_le_of_spectralFeasible X hx_opt_mem.1)⟩
  refine le_csInf (N.spectralPrices_nonempty X) ?_
  rintro r ⟨x, hx, rfl⟩
  by_cases hle : ∑ e, N.price e * x e ≤ r₀
  · exact hx_opt_min ⟨hx, hle⟩
  · exact hx_opt_mem.2.trans (le_of_not_ge hle)

/-- Complementary slackness for any primal-optimal allocation and exact finite
dual spectral certificate: every active spectral point (`0 < w i`) is tight on
`x`, and every active link (`0 < x e`) exhausts its unit price budget. -/
theorem complementary_slackness {k : ℕ}
    (φ : Fin k → SpectralPoint V K) (w : Fin k → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hbud : ∀ e, ∑ i, w i * N.wirePrice (φ i) e ≤ N.price e)
    {x : E → ℝ} (hx : N.SpectralFeasible X x)
    (heq : ∑ i, w i * rawLogPrice (φ i) 1 X = ∑ e, N.price e * x e) :
    (∀ i, 0 < w i → rawLogPrice (φ i) 1 X = ∑ e, N.wirePrice (φ i) e * x e) ∧
    (∀ e, 0 < x e → ∑ i, w i * N.wirePrice (φ i) e = N.price e) := by
  have hmid1 : ∑ i, w i * rawLogPrice (φ i) 1 X ≤
      ∑ i, w i * ∑ e, N.wirePrice (φ i) e * x e :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx.2 (φ i)) (hw i)
  have hswap : (∑ i, w i * ∑ e, N.wirePrice (φ i) e * x e) =
      ∑ e, (∑ i, w i * N.wirePrice (φ i) e) * x e := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
    exact Finset.sum_comm
  have hmid2 : ∑ e, (∑ i, w i * N.wirePrice (φ i) e) * x e ≤ ∑ e, N.price e * x e :=
    Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hbud e) (hx.1 e)
  have heq1 : ∑ i, w i * rawLogPrice (φ i) 1 X =
      ∑ i, w i * ∑ e, N.wirePrice (φ i) e * x e :=
    le_antisymm hmid1 (heq.symm ▸ (hswap ▸ hmid2))
  have heq2 : ∑ e, (∑ i, w i * N.wirePrice (φ i) e) * x e = ∑ e, N.price e * x e :=
    le_antisymm hmid2 (by linarith [hmid1, hswap, heq])
  constructor
  · intro i hwi
    have hterm := (Finset.sum_eq_sum_iff_of_le
      (fun j _ => mul_le_mul_of_nonneg_left (hx.2 (φ j)) (hw j))).mp heq1 i (Finset.mem_univ i)
    exact mul_left_cancel₀ hwi.ne' hterm
  · intro e hxe
    have hterm := (Finset.sum_eq_sum_iff_of_le
      (fun e' _ => mul_le_mul_of_nonneg_right (hbud e') (hx.1 e'))).mp heq2 e (Finset.mem_univ e)
    exact mul_right_cancel₀ hxe.ne' hterm

end MainTheorems

end NATG.Network

#print axioms NATG.Network.finite_spectral_weak_duality
#print axioms NATG.Network.finite_spectral_le_spectralCost
#print axioms NATG.Network.finite_spectral_le_asymptoticCost
#print axioms NATG.Network.exists_finite_spectral_certificate_independent
#print axioms NATG.Network.exists_finite_spectral_certificate
#print axioms NATG.Network.exists_finite_asymptotic_certificate
#print axioms NATG.Network.spectralCost_eq_sSup_finiteDual
#print axioms NATG.Network.asymptoticCost_eq_sSup_finiteDual
#print axioms NATG.Network.spectralCost_attained_of_price_pos
#print axioms NATG.Network.complementary_slackness
