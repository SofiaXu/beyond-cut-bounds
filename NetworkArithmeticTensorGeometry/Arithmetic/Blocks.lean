import NetworkArithmeticTensorGeometry.Flattening
import NetworkArithmeticTensorGeometry.Arithmetic.Stability

/-! # Selecting the good identity block in ATG §2
The errors can also occupy rows and columns on which the target vanishes.
Only an inequality is used when restricting the error to the valid blocks. -/

noncomputable section
open scoped Matrix.Norms.Frobenius Classical
open OAI.LinearAlgebra.SpectralBooks
namespace NATG.SharedFamily

variable {V J : Type} [Fintype V] [Fintype J] (F : SharedFamily V J) (S : Finset V)

abbrev CutMatrix := Matrix (F.Row S) (F.Col S) ℝ
abbrev target : F.CutMatrix S := flatten S (F.tensor ℝ)

theorem energy :
    ‖F.target S‖ ^ 2 = (Fintype.card (F.Assignment) : ℝ) := by
  let p := Crossing.cutEquiv (· ∈ S) F.Leg
  have sq (x : ∀ v, F.Leg v) : (F.tensor ℝ).coeff x ^ 2 = (F.tensor ℝ).coeff x := by
    rw [F.coeff_eq]
    split <;> norm_num
  rw [frobenius_sq_entries, ← Fintype.sum_prod_type']
  change ∑ u : F.Row S × F.Col S, (F.tensor ℝ).coeff (p.symm u) ^ 2 = _
  rw [p.symm.sum_comp (fun x => (F.tensor ℝ).coeff x ^ 2)]
  simp only [sq]
  simp only [tensor, Crossing.basisTensor]
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ _ : F.Assignment, (1 : ℝ)) ?_ (by simp)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (F.term a)]
  · simp
  · exact fun b _ h => ite_eq_right h
  · simp

/-- The rows and columns of separate blocks can overlap, their pairs cannot. -/
def blockEmbedding : (F.Left S × F.Right S) × (F.Across S × F.Across S) ↪
    F.Row S × F.Col S where
  toFun t := (F.row S t.1.1 t.2.1, F.col S t.1.2 t.2.2)
  inj' := by
    rintro ⟨⟨l,r⟩,z,w⟩ ⟨⟨l',r'⟩,z',w'⟩ h
    simp only [Prod.mk.injEq, F.row_eq, F.col_eq] at h ⊢
    tauto

theorem blocks_energy_le (E : F.CutMatrix S) :
    ∑ p : F.Left S × F.Right S, ‖E.submatrix (F.row S p.1) (F.col S p.2)‖ ^ 2 ≤ ‖E‖ ^ 2 := by
  let u (t : F.Row S × F.Col S) : ℝ := E t.1 t.2 ^ 2
  have h : ∑ i, u (F.blockEmbedding S i) ≤ ∑ j, u j := by
    rw [← Finset.sum_map Finset.univ (F.blockEmbedding S) u]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (f := u)] at h
  simp only [frobenius_sq_entries]
  convert h using 1
  apply Finset.sum_congr rfl
  intro p _
  rw [Fintype.sum_prod_type]
  rfl

theorem good_block (E : F.CutMatrix S) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ‖E‖ ≤ ε * ‖F.target S‖) :
    ∃ (l : F.Left S) (r : F.Right S),
      ‖E.submatrix (F.row S l) (F.col S r)‖ ≤ ε * Real.sqrt (Fintype.card (F.Across S)) := by
  have hne : Nonempty (F.Left S × F.Right S) :=
    ⟨fun j => F.defaultAssignment j, fun j => F.defaultAssignment j⟩
  by_contra! h
  have hlt : (∑ _ : F.Left S × F.Right S,
      (ε * Real.sqrt (Fintype.card (F.Across S))) ^ 2) < ‖E‖ ^ 2 := by
    refine lt_of_lt_of_le ?_ (F.blocks_energy_le S E)
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ =>
      pow_lt_pow_left₀ (h p.1 p.2) (by positivity) (by decide)
  have ht := hlt.trans_le (pow_le_pow_left₀ (norm_nonneg _) he 2)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity),
    mul_pow, F.energy, ← Fintype.card_congr (F.join S)] at ht
  simp only [Fintype.card_prod, Nat.cast_mul] at ht
  linarith only [ht]

/-- ATG, Theorem 2.1, over the reals and for all bipartitions. -/
theorem rank_two_errors (Z A E : F.CutMatrix S) {b q : ℕ} {ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1)
    (hsum : F.target S = Z + A + E)
    (hz : ∀ i j, ∃ z : ℤ, Z i j = z / (2 : ℝ) ^ b)
    (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℝ) ^ q * z)
    (herr : ‖E‖ ≤ ε * ‖F.target S‖) :
    (1 - ε ^ 2) * (F.capacity S : ℝ) *
      (q - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / (q + (b : ℝ)) ≤ Z.rank := by
  obtain ⟨l,r,he⟩ := F.good_block S E hε herr
  let f := F.row S l
  let g := F.col S r
  have hi := F.identity_block S ℝ l r
  change (F.target S).submatrix f g = 1 at hi
  rw [hsum, Matrix.submatrix_add, Matrix.submatrix_add] at hi
  have : Nonempty (F.Across S) := ⟨fun j => F.defaultAssignment j⟩
  rw [← F.card_across]
  exact (NATG.rank_two_errors (Z.submatrix f g) (A.submatrix f g) (E.submatrix f g)
    hq hε hε' hi.symm (fun i j => hz (f i) (g j)) (fun i j => ha (f i) (g j)) he).trans
      (Nat.cast_le.mpr (Z.rank_submatrix_le f g))

theorem rank_norm_error (Z E : F.CutMatrix S) {ε : ℝ} (hε : 0 ≤ ε)
    (hsum : F.target S = Z + E) (herr : ‖E‖ ≤ ε * ‖F.target S‖) :
    (1 - ε ^ 2) * (F.capacity S : ℝ) ≤ Z.rank := by
  obtain ⟨l,r,he⟩ := F.good_block S E hε herr
  have hi := F.identity_block S ℝ l r
  change (F.target S).submatrix (F.row S l) (F.col S r) = 1 at hi
  rw [hsum, Matrix.submatrix_add] at hi
  rw [← F.card_across]
  exact (NATG.rank_norm_error _ _ hi.symm he).trans
    (Nat.cast_le.mpr (Z.rank_submatrix_le _ _))

theorem rank_divisible_error (Z A : F.CutMatrix S) {q : ℕ} (hq : 1 ≤ q)
    (hsum : F.target S = Z + A) (ha : ∀ i j, ∃ z : ℤ, A i j = (2 : ℝ) ^ q * z) :
    F.capacity S ≤ Z.rank := by
  let f := F.row S (fun j => F.defaultAssignment j)
  let g := F.col S (fun j => F.defaultAssignment j)
  have hi : (F.target S).submatrix f g = 1 := F.identity_block S ℝ _ _
  rw [hsum, Matrix.submatrix_add] at hi
  rw [← F.card_across]
  have : Nonempty (F.Across S) := ⟨fun j => F.defaultAssignment j⟩
  exact le_trans (NATG.rank_divisible_error _ _ hq hi.symm
    (fun i j => ha (f i) (g j))).symm.le (Z.rank_submatrix_le f g)

end NATG.SharedFamily

#print axioms NATG.SharedFamily.identity_block
#print axioms NATG.SharedFamily.good_block
#print axioms NATG.SharedFamily.rank_divisible_error
#print axioms NATG.SharedFamily.rank_norm_error
#print axioms NATG.SharedFamily.rank_two_errors
