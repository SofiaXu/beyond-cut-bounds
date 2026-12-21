import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import OAI.Optimization.LinearProgramming.PrimalDual.Finite

/-!
# Cut covering and cut packing

The index type `C` may list any finite family of cuts. The primal variables are real
capacities. In particular, this is a relaxation of log dimensions of integer resources.
The dual variables weight cuts, subject to a separate price budget on each edge.
-/

namespace NATG.CutLP

noncomputable section
open Matrix

variable {C E : Type}

/-- A nonnegative link allocation covering every specified cut demand. -/
def Primal (boundary : C → Finset E) (d : C → ℝ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ c, d c ≤ ∑ e ∈ boundary c, x e

/-- A nonnegative weighting of cuts respecting each link's unit price. -/
def Dual [Fintype C] [DecidableEq E] (boundary : C → Finset E) (p : E → ℝ) (y : C → ℝ) : Prop :=
  (∀ c, 0 ≤ y c) ∧ ∀ e, (∑ c, if e ∈ boundary c then y c else 0) ≤ p e

variable [Fintype C] [Fintype E] [DecidableEq E]
variable {boundary : C → Finset E} {p x : E → ℝ} {d y : C → ℝ}

/-- Any admissible weighted sum of demands lower-bounds the price of a feasible allocation. -/
theorem weak_duality (hx : Primal boundary d x) (hy : Dual boundary p y) :
    ∑ c, d c * y c ≤ ∑ e, p e * x e := by
  calc
    _ ≤ ∑ c, y c * (∑ e ∈ boundary c, x e) := by
      exact Finset.sum_le_sum fun c _ =>
        (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left (hx.2 c) (hy.1 c))
    _ = ∑ e, (∑ c, if e ∈ boundary c then y c else 0) * x e := by
      symm
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      simp only [Fintype.sum_ite_mem, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hy.2 e) (hx.1 e)

/-- Both optima are attained. The witnesses can be checked by feasibility and equal values. -/
structure OptimalPair (boundary : C → Finset E) (p : E → ℝ) (d : C → ℝ)
    (x : E → ℝ) (y : C → ℝ) : Prop where
  primal : Primal boundary d x
  dual : Dual boundary p y
  value_eq : ∑ e, p e * x e = ∑ c, d c * y c
  minimum : ∀ x', Primal boundary d x' → ∑ e, p e * x e ≤ ∑ e, p e * x' e
  maximum : ∀ y', Dual boundary p y' → ∑ c, d c * y' c ≤ ∑ c, d c * y c

theorem optimalPair_of_eq (hx : Primal boundary d x) (hy : Dual boundary p y)
    (h : ∑ e, p e * x e = ∑ c, d c * y c) :
    OptimalPair boundary p d x y :=
  ⟨hx, hy, h, fun _ hx' => h.trans_le (weak_duality hx' hy),
    fun _ hy' => (weak_duality hx hy').trans_eq h⟩

/-- Transport the ordered-field optimality theorem from numbered rows and columns.
Feasibility excludes a Farkas certificate and the ray bound excludes unboundedness. -/
private theorem matrix_optimum {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    (feasible : ∃ x, A *ᵥ x ≤ b) (ray : ∀ v, A *ᵥ v ≤ 0 → c ⬝ᵥ v ≤ 0) :
    ∃ x y, A *ᵥ x ≤ b ∧ 0 ≤ y ∧ Aᵀ *ᵥ y = c ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  let i := Fintype.equivFin I
  let j := Fintype.equivFin J
  obtain ⟨reply⟩ := OAI.Optimization.LinearProgramming.PrimalDual.optimizationReply_nonempty
    (A.submatrix i.symm j.symm) (b ∘ i.symm) (c ∘ j.symm)
  cases reply with
  | infeasible _ hy =>
    obtain ⟨x, hx⟩ := feasible
    exact (hy.excludes (x ∘ j.symm) (fun a => by
      simpa [submatrix_mulVec_equiv, Function.comp_assoc] using hx (i.symm a))).elim
  | unbounded _ v _ hv hg =>
    have h := ray (v ∘ j) (fun a => by
      simpa [submatrix_mulVec_equiv] using hv (i a))
    rw [comp_equiv_symm_dotProduct] at hg
    exact (one_pos.not_ge (hg ▸ h : (1 : ℝ) ≤ 0)).elim
  | optimal x y _ hx hy hd hxp hyp _ _ =>
    refine ⟨x ∘ j, y ∘ i, fun a => ?_, fun a => hy (i a), ?_, ?_⟩
    · simpa [submatrix_mulVec_equiv] using hx (i a)
    · change Aᵀ.submatrix j.symm i.symm *ᵥ y = _ at hd
      rw [submatrix_mulVec_equiv] at hd
      funext a
      simpa using congrFun hd (j a)
    · simpa only [comp_equiv_symm_dotProduct] using hxp.trans hyp.symm

/-- Negated incidence rows cover the cuts. The remaining rows enforce nonnegativity. -/
private def constraints (B : C → Finset E) : Matrix (C ⊕ E) E ℝ
  | .inl c, e => -(if e ∈ B c then 1 else 0)
  | .inr i, e => -(if e = i then 1 else 0)

private def rhs (d : C → ℝ) : C ⊕ E → ℝ := Sum.elim (-d) 0

omit [Fintype C] in
private theorem constraints_iff (B : C → Finset E) (d : C → ℝ) (x : E → ℝ) :
    constraints B *ᵥ x ≤ rhs d ↔ Primal B d x := by
  simp only [Primal, Pi.le_def, Sum.forall, constraints, rhs, Matrix.mulVec, dotProduct,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.neg_apply, neg_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_neg_distrib, Fintype.sum_ite_mem, Fintype.sum_ite_eq',
    neg_nonpos, neg_le_neg_iff, and_comm]

private theorem dual_of_multipliers (B : C → Finset E) (p : E → ℝ) (w : C ⊕ E → ℝ)
    (hw : 0 ≤ w) (hd : (constraints B)ᵀ *ᵥ w = -p) :
    Dual B p (w ∘ Sum.inl) := by
  refine ⟨fun c => hw (.inl c), fun e => ?_⟩
  have h := congrFun hd e
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.transpose_apply,
    constraints, neg_mul, ite_mul, one_mul, zero_mul, Finset.sum_neg_distrib,
    Fintype.sum_ite_eq, Pi.neg_apply] at h
  have hs : 0 ≤ w (.inr e) := hw _
  simp only [Function.comp_apply]
  linarith

omit [Fintype E] [DecidableEq E] in
private theorem primal_exists (B : C → Finset E) (d : C → ℝ)
    (hne : ∀ c, (B c).Nonempty) : ∃ x, Primal B d x := by
  let M := ∑ c, |d c|
  have hm : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨fun _ => M, fun _ => hm, fun c => ?_⟩
  obtain ⟨e, he⟩ := hne c
  calc
    d c ≤ |d c| := le_abs_self _
    _ ≤ M := Finset.single_le_sum (fun i _ => abs_nonneg (d i)) (Finset.mem_univ c)
    _ ≤ ∑ _ ∈ B c, M := Finset.single_le_sum (f := fun _ => M) (fun _ _ => hm) he

/-- Exact continuous LP duality, including zero prices and an empty family of cuts. -/
theorem strong_duality (boundary : C → Finset E) (p : E → ℝ) (d : C → ℝ)
    (hne : ∀ c, (boundary c).Nonempty) (hp : ∀ e, 0 ≤ p e) :
    ∃ x y, OptimalPair boundary p d x y := by
  obtain ⟨x₀, hx₀⟩ := primal_exists boundary d hne
  have hray (v : E → ℝ) (h : constraints boundary *ᵥ v ≤ 0) : (-p) ⬝ᵥ v ≤ 0 := by
    have hv : Primal boundary 0 v := (constraints_iff boundary 0 _).mp (by
      simpa [rhs] using h)
    rw [neg_dotProduct]
    exact neg_nonpos.mpr (dotProduct_nonneg_of_nonneg hp hv.1)
  obtain ⟨x, w, hx, hw, hd, hv⟩ := matrix_optimum (constraints boundary) (rhs d) (-p)
    ⟨x₀, (constraints_iff _ _ _).mpr hx₀⟩ hray
  refine ⟨x, w ∘ Sum.inl, optimalPair_of_eq ((constraints_iff _ _ _).mp hx)
    (dual_of_multipliers _ _ _ hw hd) ?_⟩
  simpa [dotProduct, rhs, Fintype.sum_sum_type] using hv

#print axioms weak_duality
#print axioms strong_duality

end

end NATG.CutLP
