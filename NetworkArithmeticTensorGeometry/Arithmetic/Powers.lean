import NetworkArithmeticTensorGeometry.Arithmetic.Blocks
import NetworkArithmeticTensorGeometry.Arithmetic.Limit
import NetworkArithmeticTensorGeometry.Factorization
import NetworkArithmeticTensorGeometry.NetworkTensor

/-! # Tensor powers and asymptotic stability at every network cut

The decomposition is given on the entire coefficient array independently of a cut.
Flattening is a bijection on coordinates, so it preserves the error norm.
-/

noncomputable section
open Filter OAI.LinearAlgebra.SpectralBooks
open scoped Classical Topology Matrix.Norms.Frobenius
namespace NATG.SharedFamily

variable {V J : Type} [Fintype V] [Fintype J] (F : SharedFamily V J)

def copies (n : ℕ) := F.pull (Prod.snd : Fin n × J → J)

abbrev ArrayAt := (∀ v, F.Leg v) → ℝ
def arrayTensor (Z : F.ArrayAt) : SiteTensor.Raw.{0} V ℝ := ⟨F.Leg, F.finiteLeg, Z⟩

theorem copies_coeff (n : ℕ) (x : ∀ v, (F.copies n).Leg v) :
    ((F.copies n).tensor ℝ).coeff x =
      ∏ t : Fin n, (F.tensor ℝ).coeff (fun v j => x v (t,j)) := by
  erw [(F.copies n).coeff_agrees]
  have h : (∀ i, (F.copies n).agrees x i) ↔
      ∀ t : Fin n, ∀ j, F.agrees (fun v j => x v (t,j)) j :=
    ⟨fun ha t j => ha (t,j), fun ha i => ha i.1 i.2⟩
  simp only [h]
  symm
  refine Eq.trans (Finset.prod_congr rfl (fun t _ => F.coeff_agrees ℝ (fun v j => x v (t,j)))) ?_
  rw [Fintype.prod_boole]
  split_ifs <;> rfl

omit [Fintype V] in
private theorem cap_prod (S : Finset V) :
    F.capacity S = ∏ j, if Splits S (F.support j) then F.dim j else 1 :=
  Finset.prod_filter _ _

omit [Fintype V] in
theorem capacity_copies (S : Finset V) (n : ℕ) :
    (F.copies n).capacity S = F.capacity S ^ n := by
  rw [cap_prod, cap_prod, Fintype.prod_prod_type]
  change (∏ _ : Fin n, ∏ j, if Splits S (F.support j) then F.dim j else 1) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def frobenius (Z : F.ArrayAt) := Real.sqrt (∑ x, Z x ^ 2)

def flat (S : Finset V) (Z : F.ArrayAt) : F.CutMatrix S :=
  Crossing.cutMatrix (· ∈ S) Z

theorem flat_norm (S : Finset V) (Z : F.ArrayAt) :
    ‖F.flat S Z‖ = F.frobenius Z := by
  rw [← Real.sqrt_sq (norm_nonneg _), frobenius_sq_entries, ← Fintype.sum_prod_type']
  exact congrArg Real.sqrt ((Crossing.cutEquiv (· ∈ S) F.Leg).symm.sum_comp (fun x => Z x ^ 2))

theorem target_norm : F.frobenius (F.tensor ℝ).coeff = Real.sqrt (Fintype.card F.Assignment) := by
  erw [← F.flat_norm ∅ (F.tensor ℝ).coeff]
  change ‖F.target ∅‖ = _
  rw [← Real.sqrt_sq (norm_nonneg _), F.energy]

omit [Fintype V] in
private theorem card_assign : Fintype.card F.Assignment = ∏ j, F.dim j := by
  rw [Fintype.card_pi]
  simp

private theorem norm_prod :
    F.frobenius (F.tensor ℝ).coeff = Real.sqrt ((∏ j, F.dim j : ℕ) : ℝ) := by
  rw [target_norm, card_assign]

theorem copies_norm (n : ℕ) :
    (F.copies n).frobenius ((F.copies n).tensor ℝ).coeff =
      (F.frobenius (F.tensor ℝ).coeff) ^ n := by
  rw [norm_prod, norm_prod, Fintype.prod_prod_type]
  change Real.sqrt ((∏ _ : Fin n, ∏ j, F.dim j : ℕ) : ℝ) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  conv_rhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt _ ) ^ n), pow_right_comm,
    Real.sq_sqrt (by positivity)]

/-- Simultaneous approximation in the specified coordinate bases. -/
structure Approx (Z A E : F.ArrayAt) (b q : ℕ) (ε : ℝ) : Prop where
  decomp : (F.tensor ℝ).coeff = Z + A + E
  dyadic : ∀ x, ∃ z : ℤ, Z x = z / (2 : ℝ) ^ b
  divisible : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z
  error : F.frobenius E ≤ ε * F.frobenius (F.tensor ℝ).coeff

theorem approx_rank (S : Finset V) {Z A E : F.ArrayAt} {b q : ℕ} {ε : ℝ}
    (h : F.Approx Z A E b q ε) (hq : 1 ≤ q) (hε : 0 ≤ ε) (hε' : ε < 1) :
    (1 - ε ^ 2) * (F.capacity S : ℝ) *
      (q - Real.logb 2 (1 + ε / Real.sqrt (1 - ε ^ 2))) / (q + (b : ℝ)) ≤
      flatRank S (F.arrayTensor Z) := by
  refine F.rank_two_errors S (F.flat S Z) (F.flat S A) (F.flat S E) hq hε hε' ?_
    (fun _ _ => h.dyadic _) (fun _ _ => h.divisible _) ?_
  · exact congrArg (F.flat S) h.decomp
  · change ‖F.flat S E‖ ≤ ε * ‖F.flat S (F.tensor ℝ).coeff‖
    erw [F.flat_norm, F.flat_norm]
    exact h.error

/-- A sequence of arrays on the coordinate formats of the true tensor powers. -/
abbrev Sequence := ∀ n, (F.copies n).ArrayAt

structure StableApprox (Z A E : F.Sequence) (b q : ℕ → ℕ) (ε : ℕ → ℝ) : Prop where
  precision : ∀ n, 1 ≤ q n
  range : ∀ n, 0 ≤ ε n ∧ ε n < 1
  small : Tendsto ε atTop (𝓝 0)
  approximation : ∀ᶠ n in atTop, (F.copies n).Approx (Z n) (A n) (E n) (b n) (q n) (ε n)

variable {F} {Z A E : F.Sequence} {b q : ℕ → ℕ} {ε : ℕ → ℝ}
variable (h : F.StableApprox Z A E b q ε)
include h

theorem StableApprox.finite_bound (S : Finset V) :
    ∀ᶠ n in atTop, (1 - ε n ^ 2) * (F.capacity S : ℝ) ^ n *
      (q n - Real.logb 2 (1 + ε n / Real.sqrt (1 - ε n ^ 2))) / (q n + (b n : ℝ)) ≤
      flatRank S ((F.copies n).arrayTensor (Z n)) := by
  filter_upwards [h.approximation] with n hn
  have ht := (F.copies n).approx_rank S hn (h.precision n) (h.range n).1 (h.range n).2
  rwa [F.capacity_copies, Nat.cast_pow] at ht

/-- T9. Relative stability, in the eventually formulation of a liminf bound. -/
theorem StableApprox.relative (S : Finset V)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, 1 - δ ≤
      (flatRank S ((F.copies n).arrayTensor (Z n)) : ℝ) / (F.capacity S : ℝ) ^ n :=
  relative_rank_eventually (F.capacity_pos S) h.precision h.range h.small hb
    (h.finite_bound S) δ hδ

/-- Subexponential denominator loss suffices for the per-copy logarithmic bound. -/
theorem StableApprox.rate (S : Finset V)
    (hb : Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, F.demand S - δ ≤ bits (flatRank S ((F.copies n).arrayTensor (Z n))) / n := by
  rw [F.demand_eq]
  exact log_rank_eventually_of_subexponential (F.capacity_pos S) h.precision h.range h.small hb
    (h.finite_bound S) δ hδ

end NATG.SharedFamily

#print axioms NATG.SharedFamily.copies_coeff
#print axioms NATG.SharedFamily.copies_norm
#print axioms NATG.SharedFamily.approx_rank
#print axioms NATG.SharedFamily.StableApprox.relative
#print axioms NATG.SharedFamily.StableApprox.rate
