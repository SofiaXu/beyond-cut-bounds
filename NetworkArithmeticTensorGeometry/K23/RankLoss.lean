import NetworkArithmeticTensorGeometry.K23.Basic
import NetworkArithmeticTensorGeometry.Arithmetic.Modes
import NetworkArithmeticTensorGeometry.Arithmetic.Optimal

/-! # A loss of relative rank on the actual five-site array

Replace one uv identity by the outer product (1, 2^q) ⊗ (1, 2^(-q)).
All other labels are unchanged. This loses one bit on the u cut while
satisfying the weaker denominator condition and tending to zero error.
-/

noncomputable section
open Filter OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical Topology
namespace NATG.K23.RankLoss

variable {n : ℕ} (i : Fin n)

private abbrev F (n : ℕ) := target.copies n
private abbrev Coord (n : ℕ) := ∀ s, (F n).Leg s
private abbrev rest := (F n).pull (fun j : {j : Fin n × Fin 4 // j ≠ (i, 1)} => j.val)

private def erase (s : Site) (x : (F n).Leg s) : (rest i).Leg s := fun j => x j.val

private def fill (s : Site) (x : (rest i).Leg s) : (F n).Leg s :=
  fun j h => if hj : j = (i, 1) then (0 : Fin 2) else x ⟨j, hj⟩ h

private def bit (s : Site) (x : (F n).Leg s) : Fin 2 :=
  if h : s ∈ (F n).support (i, 1) then x (i, 1) h else 0

private def base (x : Coord n) : ℝ :=
  ((rest i).tensor ℝ).coeff (fun s => erase i s (x s))

private theorem coeff (x : Coord n) :
    ((F n).tensor ℝ).coeff x =
      if bit i u (x u) = bit i v (x v) then base i x else 0 := by
  have hs : (F n).support (i, 1) = {u, v} := rfl
  have ha : (F n).agrees x (i, 1) ↔ bit i u (x u) = bit i v (x v) := by
    have hu : u ∈ (F n).support (i, 1) := by simp [hs]
    have hv : v ∈ (F n).support (i, 1) := by simp [hs]
    constructor
    · rintro ⟨t, ht⟩
      exact (ht u hu).trans (ht v hv).symm
    · intro h
      refine ⟨x v (i, 1) hv, fun s hmem => ?_⟩
      rcases (show s = u ∨ s = v by simpa [hs] using hmem) with rfl | rfl
      · exact h
      · rfl
  have he : (∀ j, (F n).agrees x j) ↔ (F n).agrees x (i, 1) ∧
      ∀ j, (rest i).agrees (fun s => erase i s (x s)) j := by
    refine ⟨fun h => ⟨h _, fun j => h j.val⟩, fun h j => ?_⟩
    by_cases hj : j = (i, 1)
    · exact hj.symm ▸ h.1
    · exact h.2 ⟨j, hj⟩
  simp only [SharedFamily.coeff_agrees, he, ha, base, ite_and]

private theorem fill_base (x : ∀ s, (rest i).Leg s) :
    base i (fun s => fill i s (x s)) = ((rest i).tensor ℝ).coeff x := by
  unfold base
  congr 1
  funext s j h
  simp [erase, fill, j.property]

private theorem weighted {X Y : Raw Site ℝ} (f : ∀ s, X.Leg s → Y.Leg s)
    (w : ∀ s, X.Leg s → ℝ)
    (h : ∀ x, X.coeff x = Y.coeff (fun s => f s (x s)) * ∏ s, w s (x s)) :
    Restricts X Y := by
  refine ⟨fun s a b => w s a * (if b = f s a then 1 else 0), fun x => ?_⟩
  rw [h x]
  simp only [Finset.prod_mul_distrib, Fintype.prod_boole, ← funext_iff]
  simp [mul_ite]

variable (q : ℕ)

private def Z (x : Coord n) : ℝ :=
  base i x * ((if bit i u (x u) = 0 then 1 else (2 : ℝ) ^ q) *
    (if bit i v (x v) = 0 then 1 else ((2 : ℝ) ^ q)⁻¹))

private theorem equiv :
    ((F n).arrayTensor (Z i q)).Equivalent ((rest i).tensor ℝ) := by
  constructor
  · let w (s : Site) (x : (F n).Leg s) : ℝ :=
      (if s = u then (if bit i s x = 0 then 1 else (2 : ℝ) ^ q) else 1) *
      (if s = v then (if bit i s x = 0 then 1 else ((2 : ℝ) ^ q)⁻¹) else 1)
    apply weighted (erase i) w
    intro x
    change Z i q x = base i x * ∏ s, w s (x s)
    simp only [w, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, Z]
  · apply weighted (fill i) (fun _ _ => 1)
    intro x
    change ∀ s, (rest i).Leg s at x
    change _ = Z i q (fun s => fill i s (x s)) * ∏ _ : Site, (1 : ℝ)
    rw [Z, fill_base i x]
    simp [bit, fill]

private theorem restricts : Restricts ((F n).arrayTensor (Z i q)) ((F n).tensor ℝ) := by
  refine restrict_trans (equiv i q).1 ?_
  apply weighted (fill i) (fun _ _ => 1)
  intro x
  change ∀ s, (rest i).Leg s at x
  change _ = ((F n).tensor ℝ).coeff (fun s => fill i s (x s)) * ∏ _ : Site, (1 : ℝ)
  rw [coeff i, fill_base i x]
  simp [bit, fill]

private theorem rank :
    2 * flatRank {u} ((F n).arrayTensor (Z i q)) = (F n).capacity {u} := by
  have he := equiv i q
  have hr := le_antisymm (rank_flatten_mono {u} he.1) (rank_flatten_mono {u} he.2)
  rw [flatRank, hr, SharedFamily.rank_flatten]
  let f (j : Fin n × Fin 4) := if Splits {u} ((F n).support j) then (2 : ℕ) else 1
  rw [SharedFamily.crossing, Finset.prod_filter, SharedFamily.capacity,
    SharedFamily.crossing, Finset.prod_filter]
  change 2 * (∏ j : {j // j ≠ (i, (1 : Fin 4))}, f j.val) = ∏ j, f j
  have h : f (i, 1) = 2 := by
    apply ite_eq_left
    exact ⟨⟨u, by change u ∈ ({u,v} : Finset Site); simp, by simp⟩,
      ⟨v, by change v ∈ ({u,v} : Finset Site); simp, by decide⟩⟩
  rw [← Finset.prod_subtype (Finset.univ.erase (i, (1 : Fin 4))) (by simp) f,
    ← Finset.mul_prod_erase _ f (Finset.mem_univ (i, (1 : Fin 4))), h]

private def A (x : Coord n) : ℝ :=
  if bit i u (x u) ≠ 0 ∧ bit i v (x v) = 0 then -(2 : ℝ) ^ q * base i x else 0

private def E (x : Coord n) : ℝ :=
  if bit i u (x u) = 0 ∧ bit i v (x v) ≠ 0 then -base i x / 2 ^ q else 0

/-- Flipping only the selected u coordinate embeds the small off-diagonal
entries into ideal entries without collisions. -/
private def flip : Equiv.Perm (Coord n) :=
  let f : Coord n → Coord n := fun x s j h =>
    if s = u ∧ j = (i, 1) then Equiv.swap (0 : Fin 2) 1 (x s j h) else x s j h
  have hf : Function.Involutive f := by
    intro x
    funext s j h
    have hm (p : Prop) [Decidable p] (t : Fin 2) :
        (if p then Equiv.swap 0 1 (if p then Equiv.swap 0 1 t else t)
         else if p then Equiv.swap 0 1 t else t) = t := by
      by_cases h : p <;> simp [h]
    exact hm (s = u ∧ j = (i, 1)) (x s j h)
  ⟨f, f, hf, hf⟩

private theorem error_le :
    (F n).frobenius (E i q) ≤ (1 / 2 ^ q) * (F n).frobenius ((F n).tensor ℝ).coeff := by
  let : DecidableEq Site := fun a b => Classical.propDecidable (a = b)
  unfold SharedFamily.frobenius
  rw [← Real.sqrt_sq (show 0 ≤ (1 : ℝ) / 2 ^ q by positivity),
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  conv_rhs => rw [← Equiv.sum_comp (flip i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  clear hx this
  rw [E]
  split
  · rename_i h
    have he : base i (flip i x) = base i x := by
      unfold base
      congr 1
      funext s j hs
      simp [erase, flip, j.property]
      rfl
    have hb : bit i u (flip i x u) = bit i v (flip i x v) := by
      have hv : bit i v (x v) = 1 := by
        have := h.2
        omega
      have hu : bit i u (flip i x u) = Equiv.swap (0 : Fin 2) 1 (bit i u (x u)) := by
        simp [bit, flip, show (F n).support (i, 1) = {u, v} from rfl]
      rw [hu, h.1, Equiv.swap_apply_left, ← hv]
      simp [bit, flip, show v ≠ u by decide]
    erw [coeff i, ite_eq_left hb, he]
    simp [div_eq_mul_inv, mul_pow, mul_comm]
  · rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem approximation : (F n).Approx (Z i q) (A i q) (E i q) q q (1 / 2 ^ q) := by
  have hb (x : Coord n) : base i x = 0 ∨ base i x = 1 := by
    rw [base, SharedFamily.coeff_agrees]
    split <;> simp
  refine ⟨?_, fun x => ?_, fun x => ?_, error_le i q⟩
  · funext x
    change Coord n at x
    change ((F n).tensor ℝ).coeff x = Z i q x + A i q x + E i q x
    rw [coeff i, A, E, Z]
    generalize bit i u (x u) = r
    generalize bit i v (x v) = s
    fin_cases r <;> fin_cases s <;> norm_num [div_eq_mul_inv]
    ring
  · rcases hb x with hx | hx
    · exact ⟨0, by simp [Z, hx]⟩
    · refine ⟨(if bit i u (x u) = 0 then 1 else (2 : ℤ) ^ q) *
          (if bit i v (x v) = 0 then (2 : ℤ) ^ q else 1), ?_⟩
      simp only [Z, hx, Int.cast_mul, Int.cast_ite, Int.cast_one, Int.cast_pow, Int.cast_ofNat]
      split_ifs <;> field_simp
  · rcases hb x with hx | hx
    · exact ⟨0, by simp [A, hx]⟩
    · exact ⟨if bit i u (x u) ≠ 0 ∧ bit i v (x v) = 0 then -1 else 0, by simp [A, hx]⟩

private theorem price (φ : SpectralPoint Site ℝ) (c : ℝ) :
    φ.diversity c {u, v} + rawLogPrice φ c ((F n).arrayTensor (Z i q)) =
      n * rawLogPrice φ c (target.tensor ℝ) := by
  have he := ofRaw_eq_iff.mpr (equiv i q)
  have hp : rawLogPrice φ c ((F n).arrayTensor (Z i q)) =
      rawLogPrice φ c ((rest i).tensor ℝ) := by rw [rawLogPrice, rawLogPrice, he]
  let f (j : Fin n × Fin 4) := φ.diversity c (target.support j.2) * bits (target.dim j.2)
  have huv : f (i, 1) = φ.diversity c {u, v} := by
    change φ.diversity c {u, v} * bits 2 = _
    norm_num [bits]
  have total : ∑ j, f j = n * rawLogPrice φ c (target.tensor ℝ) := by
    rw [φ.price_shared, Fintype.sum_prod_type]
    simp [f]
  rw [hp, φ.price_shared, ← total, ← huv]
  change _ + (∑ j : {j // j ≠ (i, (1 : Fin 4))}, f j.val) = _
  rw [← Finset.sum_subtype (Finset.univ.erase (i, (1 : Fin 4))) (by simp) f,
    Finset.add_sum_erase _ f (Finset.mem_univ (i, (1 : Fin 4)))]

/-- The approximant follows by local maps from the exact target itself.
Any network resource realizing that target therefore suffices. Every
spectral price loses exactly the contribution of one uv label. -/
theorem half_rank (hn : 0 < n) (q : ℕ) :
    ∃ Y B R : (target.copies n).ArrayAt,
      (target.copies n).Approx Y B R q q (1 / 2 ^ q) ∧
      Restricts ((target.copies n).arrayTensor Y) ((target.copies n).tensor ℝ) ∧
      2 * flatRank {u} ((target.copies n).arrayTensor Y) = 4 ^ n ∧
      ∀ (φ : SpectralPoint Site ℝ) (c : ℝ),
        φ.diversity c {u, v} + rawLogPrice φ c ((target.copies n).arrayTensor Y) =
          n * rawLogPrice φ c (target.tensor ℝ) := by
  let j : Fin n := ⟨0, hn⟩
  refine ⟨Z j q, A j q, E j q, approximation j q, restricts j q, ?_, price j q⟩
  have hc : target.capacity {u} = 4 := by
    change ∏ _ ∈ target.crossing {u}, (2 : ℕ) = 4
    rw [Finset.prod_const, singleton_crossing]
    norm_num
  rw [rank j q, SharedFamily.capacity_copies, hc]

/-- Equal denominator and precision exponents have zero logarithmic loss
rate. The relative u-cut rank stays exactly one half at every positive n. -/
theorem weak_denominator :
    Tendsto (fun n : ℕ => Real.logb 2 (1 + (n.succ : ℝ) / n.succ) / n) atTop (𝓝 0) ∧
    ∃ Y B R : target.Sequence,
      target.StableApprox Y B R Nat.succ Nat.succ (fun n => 1 / 2 ^ n.succ) ∧
      ∀ n : ℕ, 0 < n →
        Restricts ((target.copies n).arrayTensor (Y n)) ((target.copies n).tensor ℝ) ∧
        2 * flatRank {u} ((target.copies n).arrayTensor (Y n)) = 4 ^ n ∧
        ∀ (φ : SpectralPoint Site ℝ) (c : ℝ),
          φ.diversity c {u, v} + rawLogPrice φ c ((target.copies n).arrayTensor (Y n)) =
            n * rawLogPrice φ c (target.tensor ℝ) := by
  constructor
  · have hr (n : ℕ) : Real.logb 2 (1 + (n.succ : ℝ) / n.succ) = 1 := by
      rw [div_self (by positivity)]
      norm_num
    simp only [hr]
    exact tendsto_one_div_atTop_nhds_zero_nat
  choose! Y B R h using fun n hn => half_rank (n := n) hn (n + 1)
  refine ⟨Y, B, R, ⟨fun _ => Nat.succ_pos _, fun n => ⟨by positivity, ?_⟩, ?_, ?_⟩,
    fun n hn => (h n hn).2⟩
  · exact (div_lt_self zero_lt_one (one_lt_pow₀ (by norm_num) n.succ_ne_zero))
  · exact tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).comp
        (tendsto_add_atTop_nat 1))
  · filter_upwards [eventually_gt_atTop 0] with n hn using (h n hn).1

#print axioms half_rank
#print axioms weak_denominator

end NATG.K23.RankLoss
