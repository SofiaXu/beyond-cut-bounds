import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Frobenius estimates for identity blocks

A rank loss of one costs at least one unit of squared Frobenius error.
For a nonzero minor we will also need the determinant estimate obtained by applying
AM–GM to the eigenvalues of the Gram matrix.
-/

namespace NATG

open Matrix
open scoped Matrix.Norms.Frobenius

variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

variable {K : Type*} [RCLike K]

theorem frobenius_sq_entries_norm (A : Matrix ι κ K) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem frobenius_sq_entries (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simpa only [Real.norm_eq_abs, sq_abs] using frobenius_sq_entries_norm A

private lemma sum_embedding_le (f : μ ↪ ι) (u : ι → ℝ) (h : ∀ i, 0 ≤ u i) :
    ∑ i, u (f i) ≤ ∑ i, u i := by
  rw [← Finset.sum_map Finset.univ f u]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => h i

theorem frobenius_submatrix_le (A : Matrix ι κ ℝ) (f : μ ↪ ι) (g : ν ↪ κ) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), frobenius_sq_entries, frobenius_sq_entries]
  refine le_trans ?_ (sum_embedding_le f (fun i => ∑ j, A i j ^ 2)
    (fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  exact Finset.sum_le_sum fun i _ => sum_embedding_le g (fun j => A (f i) j ^ 2)
    (fun _ => sq_nonneg _)

theorem frobenius_identity_minor_le [DecidableEq ι] (f g : μ ↪ ι) :
    ‖(1 : Matrix ι ι ℝ).submatrix f g‖ ≤ Real.sqrt (Fintype.card μ) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity),
    frobenius_sq_entries]
  calc
    _ ≤ ∑ _i : μ, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine (sum_embedding_le g (fun j => (1 : Matrix ι ι ℝ) (f i) j ^ 2)
        (fun _ => sq_nonneg _)).trans ?_
      simp [Matrix.one_apply, ite_pow]
    _ = _ := by simp

omit [Fintype κ] in
private lemma col_energy (A : Matrix ι κ K) (j : κ) :
    (Aᴴ * A) j j = ((∑ i, ‖A i j‖ ^ 2 : ℝ) : K) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, RCLike.conj_mul,
    RCLike.ofReal_sum, RCLike.ofReal_pow]

theorem frobenius_sq_trace_ofReal (A : Matrix ι κ K) :
    ((‖A‖ ^ 2 : ℝ) : K) = (Aᴴ * A).trace := by
  rw [frobenius_sq_entries_norm, Finset.sum_comm, RCLike.ofReal_sum]
  simp only [Matrix.trace, Matrix.diag_apply, col_energy]

theorem frobenius_sq_trace (A : Matrix ι κ ℝ) :
    ‖A‖ ^ 2 = (Aᴴ * A).trace := frobenius_sq_trace_ofReal A

open scoped ComplexOrder
variable [DecidableEq ι]

/-- Use an orthonormal basis of eigenvectors of the Gram matrix of `Z`.
For each zero eigenvalue the corresponding column of the rotated error matrix
is a unit vector. -/
theorem rank_add_frobenius_sq (Z E : Matrix ι ι K) (hsum : (1 : Matrix ι ι K) = Z + E) :
    (Fintype.card ι : ℝ) ≤ Z.rank + ‖E‖ ^ 2 := by
  classical
  let h := isHermitian_conjTranspose_mul_self Z
  let U : Matrix ι ι K := h.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  have hnorm : ‖E * U‖ ^ 2 = ‖E‖ ^ 2 := by
    apply RCLike.ofReal_injective (K := K)
    rw [frobenius_sq_trace_ofReal, frobenius_sq_trace_ofReal, Matrix.conjTranspose_mul,
      Matrix.trace_mul_comm, Matrix.mul_assoc, ← Matrix.mul_assoc U,
      hu', Matrix.one_mul, Matrix.trace_mul_comm]
  have hcount : (Z.rank : ℝ) = ∑ i, if h.eigenvalues i ≠ 0 then (1 : ℝ) else 0 := by
    rw [← Matrix.rank_conjTranspose_mul_self Z, h.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype, Finset.sum_boole]
  rw [hcount, ← hnorm, frobenius_sq_entries_norm,
    Finset.sum_comm (f := fun i j => ‖(E * U) i j‖ ^ 2),
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ _j : ι, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : h.eigenvalues j ≠ 0
      · rw [ite_eq_left hj]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · rw [ite_eq_right hj, zero_add]
        have hz : Z *ᵥ U.col j = 0 := by
          apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero Z _).mp
          change (Zᴴ * Z) *ᵥ ⇑(h.eigenvectorBasis j) = 0
          rw [h.mulVec_eigenvectorBasis, not_ne_iff.mp hj, zero_smul]
        have he : (E * U).col j = U.col j := by
          have hm := congrArg (fun M : Matrix ι ι K => M *ᵥ U.col j) hsum
          rw [Matrix.col_mul_eq_mulVec_col]
          simpa only [Matrix.one_mulVec, Matrix.add_mulVec, hz, zero_add] using hm.symm
        have he' (i : ι) : (E * U) i j = U i j := congrFun he i
        simp_rw [he']
        apply le_of_eq
        apply RCLike.ofReal_injective (K := K)
        rw [← col_energy, hu, Matrix.one_apply_eq, RCLike.ofReal_one]

/-- Sharp rank lower bound with just the relative Frobenius error. -/
theorem rank_norm_error (Z E : Matrix ι ι K) {ε : ℝ}
    (hsum : (1 : Matrix ι ι K) = Z + E)
    (herr : ‖E‖ ≤ ε * Real.sqrt (Fintype.card ι)) :
    (1 - ε ^ 2) * (Fintype.card ι : ℝ) ≤ Z.rank := by
  have he := pow_le_pow_left₀ (norm_nonneg _) herr 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at he
  linarith [rank_add_frobenius_sq Z E hsum]

omit [DecidableEq ι] in
/-- A convenient integer-power version of AM–GM for nonnegative real values. -/
private lemma prod_le_pow_of_sum_le [Nonempty ι] (z : ι → ℝ) (h : ∀ i, 0 ≤ z i)
    {a : ℝ} (ha : ∑ i, z i ≤ a * (Fintype.card ι : ℝ)) :
    ∏ i, z i ≤ a ^ Fintype.card ι := by
  have hc : 0 < (Fintype.card ι : ℝ) := by positivity
  have hp : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ => h i
  have hg := Real.geom_mean_le_arith_mean Finset.univ (fun _ => 1) z
    (by simp) (by simpa using hc) (fun i _ => h i)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_univ] at hg
  have hi := pow_le_pow_left₀ (Real.rpow_nonneg hp _) (hg.trans ((div_le_iff₀ hc).mpr ha))
    (Fintype.card ι)
  rwa [Real.rpow_inv_natCast_pow hp Fintype.card_ne_zero] at hi

/-- The absolute determinant is bounded by the root mean square singular value
raised to the order of the matrix. -/
theorem det_le_of_frobenius [Nonempty ι] (M : Matrix ι ι ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hm : ‖M‖ ≤ t * Real.sqrt (Fintype.card ι)) :
    |M.det| ≤ t ^ Fintype.card ι := by
  have hg := Matrix.posSemidef_conjTranspose_mul_self M
  have hs := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [mul_pow, Real.sq_sqrt (by positivity), frobenius_sq_trace,
    hg.1.trace_eq_sum_eigenvalues] at hs
  have hp := prod_le_pow_of_sum_le hg.1.eigenvalues hg.eigenvalues_nonneg hs
  rw [← sq_le_sq₀ (abs_nonneg _) (pow_nonneg ht _), sq_abs, ← pow_mul, mul_comm, pow_mul]
  calc
    M.det ^ 2 = (Mᴴ * M).det := by
      rw [Matrix.det_mul, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.det_transpose,
        pow_two]
    _ = _ := hg.1.det_eq_prod_eigenvalues
    _ ≤ _ := hp

#print axioms rank_norm_error
#print axioms det_le_of_frobenius

end NATG
