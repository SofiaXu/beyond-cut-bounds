import NetworkArithmeticTensorGeometry.Arithmetic.Network
import NetworkArithmeticTensorGeometry.Asymptotic
import NetworkArithmeticTensorGeometry.SquareGap

/-! # Optimal prices with two arithmetic errors

Exact block protocols are padded to supply approximations at every large
power. The converse follows when the continuous cut relaxation is sharp.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor Filter
open scoped Topology
namespace NATG
variable {V J E K : Type} [Fintype V] [Fintype J] [Fintype E] [DecidableEq V]

namespace SharedFamily
variable (F : SharedFamily V J)

theorem copies_class [Nonempty V] (K : Type) [Field K] (n : ℕ) :
    ofRaw ((F.copies n).tensor K) = ofRaw (F.tensor K) ^ n := by
  rw [ofRaw_tensor, ofRaw_tensor, Fintype.prod_prod_type]
  change (∏ _ : Fin n, ∏ j, ofRaw (Raw.maskDiagonal K (F.support j) (Fin (F.dim j)))) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

def exactSequence : F.Sequence := fun n => ((F.copies n).tensor ℝ).coeff

omit [DecidableEq V] in
theorem exact_approx :
    F.StableApprox F.exactSequence 0 0 0 (fun n => n + 1) 0 := by
  refine ⟨fun n => Nat.succ_pos _, fun n => ⟨le_rfl,zero_lt_one⟩,
    tendsto_const_nhds, Eventually.of_forall fun n => ?_⟩
  change (F.copies n).Approx ((F.copies n).tensor ℝ).coeff 0 0 0 (n + 1) 0
  refine ⟨?_, fun x => ?_, fun x => ⟨0, by simp⟩, by simp [frobenius]⟩
  · let z : (F.copies n).ArrayAt := ((F.copies n).tensor ℝ).coeff
    change z = z + 0 + 0
    simp
  rw [coeff_eq]
  split
  · exact ⟨1,by simp⟩
  · exact ⟨0,by simp⟩

end SharedFamily

namespace Network
variable (N : Network V E) (F : SharedFamily V J)

/-- Arithmetic rate budgets concern one resource per power, with no bound
on coefficients of local linear maps. Heights constrain the *output* Z. -/
def arithmeticPrices : Set ℝ := {r | ∃ (Z A R : F.Sequence) (b q : ℕ → ℕ) (ε : ℕ → ℝ),
  F.StableApprox Z A R b q ε ∧
  Tendsto (fun n => Real.logb 2 (1 + (b n : ℝ) / q n) / n) atTop (𝓝 0) ∧
  ∃ (D : ℕ → E → ℕ) (hd : ∀ n e, 0 < D n e),
    (∀ᶠ n in atTop, Restricts ((F.copies n).arrayTensor (Z n)) (N.resource ℝ (D n) (hd n))) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, N.cost (D n) / n ≤ r + δ}

def arithmeticCost := sInf (N.arithmeticPrices F)

theorem arithmetic_lower {r : ℝ} (hr : r ∈ N.arithmeticPrices F) :
    N.cutBound (fun c => F.demand c.val) ≤ r := by
  obtain ⟨Z,A,R,b,q,ε,h,hb,D,hd,hr,hu⟩ := hr
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨n,h1,h2⟩ := ((N.stable_cost_rate h hb hr _ (half_pos hδ)).and
    (hu _ (half_pos hδ))).exists
  linarith

variable [Nonempty V]

omit [Nonempty V] in
private theorem cost_power {D : E → ℕ} (k : ℕ) :
    N.cost (fun e => D e ^ k) = k * N.cost D := by
  unfold cost bits
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [Nat.cast_pow, Real.logb_pow, mul_left_comm]

/-- A final partly used block costs at most one extra block, even at
non-multiple block lengths. -/
theorem block_to_arithmetic :
    N.blockPrices (F.tensor ℝ) ⊆ N.arithmeticPrices F := by
  rintro _ ⟨m,hm,D,hd,hr,rfl⟩
  let k := fun n : ℕ => n / m + 1
  refine ⟨_,_,_,_,_,_,F.exact_approx,?_,fun n e => D e ^ k n,fun n e => pow_pos (hd e) _,
    Eventually.of_forall fun n => ?_, fun δ hδ => ?_⟩
  · simp
  · change Restricts ((F.copies n).tensor ℝ) _
    rw [Restricts, ← ofRaw_le_iff, F.copies_class]
    have hn : n ≤ m * k n := by
      have h := Nat.mod_lt n hm
      have h' := Nat.mod_add_div n m
      unfold k
      rw [Nat.mul_add, mul_one]
      omega
    have h1 : 1 ≤ ofRaw (F.tensor ℝ) :=
      one_le_of_ne_zero ((ofRaw_eq_zero_iff _).not.mpr (F.nonzero ℝ))
    refine (pow_le_pow_right' h1 hn).trans ?_
    rw [pow_mul]
    refine (pow_le_pow_left' hr (k n)).trans ?_
    simpa only [one_smul, one_mul] using N.pack_power ℝ (c := 1) one_pos (k n) hd
  · have hp : 0 ≤ N.cost D :=
      Finset.sum_nonneg fun e _ => mul_nonneg (N.price_nonneg e) (bits_nonneg (hd e))
    have hlim : Tendsto (fun n : ℕ => N.cost D / n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := N.cost D)).mul
        (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hlim.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with n hl hn
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hk : (k n : ℝ) ≤ n / (m : ℝ) + 1 := by
      unfold k
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left ((le_div_iff₀ hm').mpr (by exact_mod_cast Nat.div_mul_le_self n m)) 1
    rw [N.cost_power, div_le_iff₀ hn']
    refine (mul_le_mul_of_nonneg_right hk hp).trans ?_
    have h1 : (n / (m : ℝ) + 1) * N.cost D = N.cost D / m * n + N.cost D := by ring
    rw [h1, add_mul]
    exact add_le_add_right ((div_lt_iff₀ hn').mp hl).le _

theorem arithmetic_bounds :
    N.cutBound (fun c => F.demand c.val) ≤ N.arithmeticCost F ∧
    N.arithmeticCost F ≤ N.asymptoticCost (F.tensor ℝ) := by
  have hsub := N.block_to_arithmetic F
  have hl := fun r hr => N.arithmetic_lower F (r := r) hr
  have hne := N.blockPrices_nonempty (F.tensor ℝ)
  exact ⟨le_csInf (hne.mono hsub) hl, csInf_le_csInf ⟨_,fun _ => hl _⟩ hne hsub⟩

theorem arithmetic_tree (ht : N.skeleton.IsTree) :
    N.arithmeticCost F = N.routingCost F := by
  classical
  obtain ⟨hl,hu⟩ := N.arithmetic_bounds F
  rw [N.tree_cutBound F ht] at hl
  exact le_antisymm (hu.trans_eq (N.tree_asymptotic_cost F ℝ ht)) hl

end Network

namespace SquareGap
open Network

theorem asymptotic_price (K : Type) [Field K] :
    unitCycle4.asymptoticCost (diagonals.tensor K) = 4 := by
  obtain ⟨hl,hu⟩ := unitCycle4.asymptotic_bounds diagonals K
  exact le_antisymm (hu.trans_eq routingCost) (cutBound.symm.trans_le hl)

theorem spectral_price (K : Type) [Field K] :
    unitCycle4.spectralCost (diagonals.tensor K) = 4 :=
  (unitCycle4.asymptoticCost_eq_spectralCost _ (diagonals.nonzero K)).symm.trans (asymptotic_price K)

theorem arithmetic_price : unitCycle4.arithmeticCost diagonals = 4 := by
  obtain ⟨hl,hu⟩ := unitCycle4.arithmetic_bounds diagonals
  exact le_antisymm (hu.trans_eq (asymptotic_price ℝ)) (cutBound.symm.trans_le hl)

theorem hilbert_lt_spectral (K : Type) [Field K] :
    sSup hilbertScores < unitCycle4.spectralCost (diagonals.tensor K) := by
  rw [hilbert_maximum.csSup_eq, spectral_price]
  exact two_sqrt_two_lt_four

end SquareGap
end NATG

#print axioms NATG.SharedFamily.copies_class
#print axioms NATG.Network.block_to_arithmetic
#print axioms NATG.Network.arithmetic_bounds
#print axioms NATG.Network.arithmetic_tree
#print axioms NATG.SquareGap.spectral_price
#print axioms NATG.SquareGap.arithmetic_price
#print axioms NATG.SquareGap.hilbert_lt_spectral
