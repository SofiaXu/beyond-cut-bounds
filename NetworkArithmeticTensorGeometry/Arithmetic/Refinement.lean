import NetworkArithmeticTensorGeometry.Arithmetic.Modes

/-!
# A sharper estimate under simultaneous arithmetic and norm errors

P. Feng, *Arithmetic Tensor Geometry and the Cost of Sharing Information*,
§4.3 (arXiv:2612.21913), gives the factor `q - log₂(1+ε)`. We work in an
orthonormal eigenbasis for the Gram matrix. Removing the kernel columns from
the identity isolates the error that is still available on the other columns.
-/

noncomputable section
open Matrix Filter
open scoped Matrix.Norms.Frobenius Topology
namespace NATG

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Frobenius norm of an approximate identity, scaled by its actual rank. -/
theorem frobenius_le_of_identity_error (B E : Matrix ι ι ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε < 1) (hsum : (1 : Matrix ι ι ℝ) = B + E)
    (herr : ‖E‖ ≤ ε * Real.sqrt (Fintype.card ι)) :
    ‖B‖ ≤ (1 + ε) * Real.sqrt B.rank := by
  let h := isHermitian_conjTranspose_mul_self B
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hnorm (M : Matrix ι ι ℝ) : ‖M * U‖ = ‖M‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_sq_trace, frobenius_sq_trace,
      conjTranspose_mul, trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hu', Matrix.one_mul, trace_mul_comm]
  let P : Matrix ι ι ℝ := Matrix.of fun i j => if h.eigenvalues j ≠ 0 then U i j else 0
  have hp : ‖P‖ ^ 2 = (B.rank : ℝ) := by
    have hcount : (B.rank : ℝ) = ∑ j, if h.eigenvalues j ≠ 0 then (1 : ℝ) else 0 := by
      rw [← Matrix.rank_conjTranspose_mul_self B, h.rank_eq_card_non_zero_eigs,
        Fintype.card_subtype, Finset.sum_boole]
    rw [hcount, frobenius_sq_entries, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : h.eigenvalues j ≠ 0
    · simp only [P, Matrix.of_apply, ite_eq_left hj]
      have hjj : (Uᴴ * U) j j = 1 := by rw [hu, one_apply_eq]
      simpa [Matrix.mul_apply, pow_two] using hjj
    · simp only [P, Matrix.of_apply, ite_eq_right hj]
      simp
  have henergy : ‖P - B * U‖ ^ 2 + ‖U‖ ^ 2 = ‖E * U‖ ^ 2 + ‖P‖ ^ 2 := by
    have heq : E = 1 - B := by rw [hsum, add_sub_cancel_left]
    rw [heq, Matrix.sub_mul, Matrix.one_mul]
    simp only [frobenius_sq_entries, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : h.eigenvalues j ≠ 0
    · simp only [P, Matrix.of_apply, Matrix.sub_apply, ite_eq_left hj]
    have hz : B *ᵥ U.col j = 0 := by
      apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero B _).mp
      change (Bᴴ * B) *ᵥ ⇑(h.eigenvectorBasis j) = 0
      rw [h.mulVec_eigenvectorBasis, not_ne_iff.mp hj, zero_smul]
    have hzero : (B * U) i j = 0 := by
      change (B * U).col j i = 0
      rw [Matrix.col_mul_eq_mulVec_col, hz]
      rfl
    simp [P, hzero, add_comm]
  have hu₂ : ‖U‖ ^ 2 = (Fintype.card ι : ℝ) := by rw [frobenius_sq_trace, hu, trace_one]
  rw [hu₂, hnorm, hp] at henergy
  have hbudget : ‖P - B * U‖ ≤ ε * Real.sqrt B.rank := by
    have he := pow_le_pow_left₀ (norm_nonneg _) herr 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at he
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have hcard : (B.rank : ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr B.rank_le_card_width
    linarith only [henergy, he, mul_le_mul_of_nonneg_right hcard (show 0 ≤ 1 - ε ^ 2 by nlinarith)]
  have hpn : ‖P‖ = Real.sqrt B.rank := by rw [← hp, Real.sqrt_sq (norm_nonneg _)]
  rw [← hnorm B, add_mul, one_mul]
  exact le_trans (by simpa using norm_sub_le P (P - B * U))
    (add_le_add hpn.le hbudget)

theorem refined_factor_pos {q : ℕ} {ε : ℝ} (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1) :
    0 < (q : ℝ) - Real.logb 2 (1 + ε) := by
  have h := Real.logb_lt_logb (show (1 : ℝ) < 2 by norm_num) (by positivity)
    (show 1 + ε < 2 by linarith)
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h
  exact sub_pos.mpr (h.trans_le (by exact_mod_cast hq))

/-- The rank estimate of Feng §4.3 on a single identity block. -/
theorem rank_two_errors_refined [Nonempty ι] (Z A E : Matrix ι ι ℝ) {b q : ℕ} {ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hsum : (1 : Matrix ι ι ℝ) = Z + A + E)
    (hz : ∀ i j, ∃ z : ℤ, Z i j = z / (2 : ℝ) ^ b)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℝ) ^ q * z)
    (herr : ‖E‖ ≤ ε * Real.sqrt (Fintype.card ι)) :
    (1 - ε ^ 2) * (Fintype.card ι : ℝ) *
      (q - Real.logb 2 (1 + ε)) / (q + (b : ℝ)) ≤ Z.rank := by
  have hs := rank_norm_error (Z + A) E hsum herr
  have hpos : 0 < (Z + A).rank := by
    have hδ : 0 < 1 - ε ^ 2 := by nlinarith
    have hpos' : (0 : ℝ) < (Z + A).rank := lt_of_lt_of_le (by positivity) hs
    exact_mod_cast hpos'
  let κ := Fin (Z + A).rank
  have hc : Fintype.card κ = (Z + A).rank := Fintype.card_fin _
  have : Nonempty κ := Fintype.card_pos_iff.mp (by rwa [hc])
  obtain ⟨f, g, hn⟩ := (Z + A).exists_submatrix_det_ne_zero hc.le
  have hm := (frobenius_submatrix_le (Z + A) f g).trans
    (frobenius_le_of_identity_error (Z + A) E hε hε' hsum herr)
  conv_rhs at hm => rw [← hc]
  rw [Matrix.submatrix_add] at hm
  rw [Matrix.submatrix_add] at hn
  have hu := det_le_of_frobenius _ (by positivity : 0 ≤ 1 + ε) hm
  have hd := (det_lower_of_two_errors (Z.submatrix f g) (A.submatrix f g)
    (b := b) (q := q) (fun i j => hz (f i) (g j)) (fun i j => ha (f i) (g j)) hn).trans
    (mul_le_mul_of_nonneg_left hu (by positivity))
  have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) hd
  rw [Real.logb_mul (by positivity) (by positivity)] at hl
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    Nat.cast_sub (Z.submatrix f g).rank_le_card_width, Nat.cast_add, mul_one] at hl
  rw [hc] at hl
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) + b)]
  refine (mul_le_mul_of_nonneg_right hs (refined_factor_pos hq hε hε').le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Z.rank_submatrix_le f g))
    (by positivity : 0 ≤ (q : ℝ) + b))
  linarith only [hl]

namespace SharedFamily

open scoped Classical
variable {V J : Type} [Fintype V] [Fintype J] (F : SharedFamily V J) (S : Finset V)

/-- The refined estimate at an arbitrary cut of a product of shared indices. -/
theorem rank_two_errors_refined (Z A E : F.CutMatrix S) {b q : ℕ} {ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hsum : F.target S = Z + A + E)
    (hz : ∀ i j, ∃ z : ℤ, Z i j = z / (2 : ℝ) ^ b)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℝ) ^ q * z)
    (herr : ‖E‖ ≤ ε * ‖F.target S‖) :
    (1 - ε ^ 2) * (F.capacity S : ℝ) *
      (q - Real.logb 2 (1 + ε)) / (q + (b : ℝ)) ≤ Z.rank := by
  obtain ⟨l,r,he⟩ := F.good_block S E hε herr
  let f := F.row S l
  let g := F.col S r
  have hi := F.identity_block S ℝ l r
  change (F.target S).submatrix f g = 1 at hi
  rw [hsum, Matrix.submatrix_add, Matrix.submatrix_add] at hi
  have : Nonempty (F.Across S) := ⟨fun j => F.defaultAssignment j⟩
  rw [← F.card_across]
  exact (NATG.rank_two_errors_refined (Z.submatrix f g) (A.submatrix f g) (E.submatrix f g)
    hq hε hε' hi.symm (fun i j => hz (f i) (g j)) (fun i j => ha (f i) (g j)) he).trans
      (Nat.cast_le.mpr (Z.rank_submatrix_le f g))

theorem approx_rank_refined {Z A E : F.ArrayAt} {b q : ℕ} {ε : ℝ}
    (h : F.Approx Z A E b q ε) (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1) :
    (1 - ε ^ 2) * (F.capacity S : ℝ) *
      (q - Real.logb 2 (1 + ε)) / (q + (b : ℝ)) ≤
      flatRank S (F.arrayTensor Z) := by
  refine F.rank_two_errors_refined S (F.flat S Z) (F.flat S A) (F.flat S E) hq hε hε' ?_
    (fun _ _ => h.dyadic _) (fun _ _ => h.divisible _) ?_
  · exact congrArg (F.flat S) h.decomp
  · change ‖F.flat S E‖ ≤ ε * ‖F.flat S (F.tensor ℝ).coeff‖
    erw [F.flat_norm, F.flat_norm]
    exact h.error

/-- A positive multiplicative factor independent of the number of protected bits. -/
theorem approx_rank_uniform {Z A E : F.ArrayAt} {b q : ℕ} {ε : ℝ}
    (h : F.Approx Z A E b q ε) (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1) :
    (1 - ε ^ 2) * (1 - Real.logb 2 (1 + ε)) * (F.capacity S : ℝ) /
      (1 + (b : ℝ) / q) ≤ flatRank S (F.arrayTensor Z) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq' : (0 : ℝ) < q := by linarith
  have hl : 0 ≤ Real.logb 2 (1 + ε) := Real.logb_nonneg (by norm_num) (by linarith)
  apply le_trans _ (F.approx_rank_refined S h hq hε hε')
  rw [show 1 + (b : ℝ) / q = (q + (b : ℝ)) / q by field_simp, div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hx : 0 ≤ 1 - ε ^ 2 := by nlinarith
  have hm : (1 - Real.logb 2 (1 + ε)) * q ≤ q - Real.logb 2 (1 + ε) := by
    linarith only [mul_le_mul_of_nonneg_right hq1 hl]
  convert mul_le_mul_of_nonneg_left hm (show 0 ≤ (1 - ε ^ 2) * F.capacity S by positivity)
    using 1
  ring

variable {F} {Z A R : F.Sequence} {b q : ℕ → ℕ} {ε α : ℝ}

/-- With a fixed relative error strictly below one the same log-rank rate
survives. Only the relative rank guarantee changes. -/
theorem bounded_error_rate (hε : 0 ≤ ε) (hε' : ε < 1) (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (h : ∀ᶠ n in atTop, (F.copies n).Approx (Z n) (A n) (R n) (b n) (q n) ε)
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 α))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.demand S - α - δ ≤
      bits (flatRank S ((F.copies n).arrayTensor (Z n))) / n := by
  let c := (1 - ε ^ 2) * (1 - Real.logb 2 (1 + ε))
  have hc : 0 < c := by
    have hp : 0 < 1 - Real.logb 2 (1 + ε) := by
      simpa using refined_factor_pos (q := 1) le_rfl hε hε'
    exact mul_pos (by nlinarith) hp
  have hl : Tendsto (fun n : ℕ => Real.logb 2 c / n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_const_nhds (x := Real.logb 2 c)).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim : Tendsto (fun n => (Real.logb 2 (1 + (b n : ℝ) / q n) - Real.logb 2 c) / n)
      atTop (𝓝 α) := by simpa only [sub_div, sub_zero] using hb.sub hl
  filter_upwards [h, hq, hlim.eventually (gt_mem_nhds (lt_add_of_pos_right α hδ)),
    eventually_gt_atTop 0] with n hn hqn hsmall hn'
  have hcap := F.capacity_pos S
  have hi := (F.copies n).approx_rank_uniform S hn hqn hε hε'
  rw [F.capacity_copies, Nat.cast_pow] at hi
  change c * (F.capacity S : ℝ) ^ n / (1 + (b n : ℝ) / q n) ≤ _ at hi
  have hlog := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) (by positivity) hi
  rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul hc.ne' (by positivity),
    Real.logb_pow] at hlog
  change (Real.logb 2 (1 + (b n : ℝ) / q n) - Real.logb 2 c) / n < α + δ at hsmall
  rw [F.demand_eq, le_div_iff₀ (by positivity)]
  unfold bits
  linarith only [hlog, (div_lt_iff₀ (by positivity)).mp hsmall]

end SharedFamily

namespace Network

variable {V J E : Type} [Fintype V] [Fintype J] [Fintype E] [DecidableEq V]
  (N : Network V E) {F : SharedFamily V J} {Z A R : F.Sequence} {b q : ℕ → ℕ}
  {ε α : ℝ} {D : ℕ → E → ℕ} {hp : ∀ n e, 0 < D n e}

/-- The per-copy LP lower bound holds for a uniformly bounded relative error.
No convergence of the relative norm error to zero is needed here. -/
theorem bounded_error_cost_rate (hε : 0 ≤ ε) (hε' : ε < 1) (hq : ∀ᶠ n in atTop, 1 ≤ q n)
    (h : ∀ᶠ n in atTop, (F.copies n).Approx (Z n) (A n) (R n) (b n) (q n) ε)
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 α))
    (hr : ∀ᶠ n in atTop, Restricts ((F.copies n).arrayTensor (Z n)) (N.resource ℝ (D n) (hp n)))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, N.cutBound (fun c => F.demand c.val - α) - δ ≤ N.cost (D n) / n := by
  refine N.cost_rate_of_cuts hp _ ?_ δ hδ
  intro c η hη
  filter_upwards [SharedFamily.bounded_error_rate c.val hε hε' hq h hb η hη,
    N.resource_rate hr c.val] with n hn hn'
  exact hn.trans hn'

end Network
end NATG

#print axioms NATG.frobenius_le_of_identity_error
#print axioms NATG.refined_factor_pos
#print axioms NATG.rank_two_errors_refined
#print axioms NATG.SharedFamily.rank_two_errors_refined
#print axioms NATG.SharedFamily.approx_rank_refined
#print axioms NATG.SharedFamily.approx_rank_uniform
#print axioms NATG.SharedFamily.bounded_error_rate
#print axioms NATG.Network.bounded_error_cost_rate
