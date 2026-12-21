import NetworkArithmeticTensorGeometry.SpectralCost
import NetworkArithmeticTensorGeometry.TreeCost

/-! # Infimum of normalized block costs and the spectral optimization problem -/
noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
namespace NATG.Network

variable {V E J K : Type} [Fintype V] [Nonempty V] [Fintype E] [DecidableEq V]
  [Field K] (N : Network V E) (X : Raw.{0} V K)

def blockPrices : Set ℝ := {r | ∃ m : ℕ, 0 < m ∧ ∃ (D : E → ℕ) (hd : ∀ e, 0 < D e),
    N.Realizes X m D hd ∧ N.cost D / m = r}

def spectralPrices : Set ℝ := {r | ∃ x, N.SpectralFeasible X x ∧ ∑ e, N.price e * x e = r}

def asymptoticCost := sInf (N.blockPrices X)
def spectralCost := sInf (N.spectralPrices X)

theorem blockPrices_nonempty : (N.blockPrices X).Nonempty := by
  obtain ⟨c,hc,h⟩ := exists_le_natCast_mul_of_ne_zero (ofRaw X) 1 one_ne_zero
  rw [mul_one] at h
  refine ⟨_,1,one_pos,fun _ => c,fun _ => hc,?_,rfl⟩
  rw [Realizes, pow_one]
  exact h.trans (N.nat_le_resource K hc)

theorem blockPrices_subset (hx : X.coeff ≠ 0) : N.blockPrices X ⊆ N.spectralPrices X := by
  rintro _ ⟨m,hm,D,hd,hr,rfl⟩
  exact ⟨_,N.spectral_of_realizes X hx hm hr, by simp only [cost, ← mul_div_assoc, Finset.sum_div]⟩

theorem spectralPrices_bddBelow : BddBelow (N.spectralPrices X) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact Finset.sum_nonneg fun e _ => mul_nonneg (N.price_nonneg e) (hx.1 e)

theorem block_near_spectral (hx : X.coeff ≠ 0) {r : ℝ} (hr : r ∈ N.spectralPrices X)
    {ε : ℝ} (he : 0 < ε) : ∃ a ∈ N.blockPrices X, a ≤ r + ε := by
  obtain ⟨x,h,rfl⟩ := hr
  have hp : 0 ≤ ∑ e, N.price e := Finset.sum_nonneg (fun e _ => N.price_nonneg e)
  let δ := ε / ((∑ e, N.price e) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨m,hm,D,hd,ha,hu⟩ := (N.achievable_of_spectral X hx h).2 δ hδ
  refine ⟨_, ⟨m,hm,D,hd,ha,rfl⟩,?_⟩
  have hsmall : (∑ e, N.price e) * δ ≤ ε := by
    have heq : ((∑ e, N.price e) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
    linarith
  refine le_trans ?_ (add_le_add_right hsmall _)
  rw [div_le_iff₀ (by positivity), Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  exact (mul_le_mul_of_nonneg_left (hu e) (N.price_nonneg e)).trans_eq (by ring)

/-- No duality or attainment assumption about the infinite family of spectra. -/
theorem asymptoticCost_eq_spectralCost (hx : X.coeff ≠ 0) :
    N.asymptoticCost X = N.spectralCost X := by
  have hsub := N.blockPrices_subset X hx
  have hb := N.spectralPrices_bddBelow X
  unfold asymptoticCost spectralCost
  apply le_antisymm
  · refine le_csInf ((N.blockPrices_nonempty X).mono hsub) ?_
    intro r hr
    apply le_of_forall_pos_le_add
    intro ε he
    obtain ⟨a,ha,hu⟩ := N.block_near_spectral X hx hr he
    exact (csInf_le (hb.mono hsub) ha).trans hu
  · exact csInf_le_csInf hb (N.blockPrices_nonempty X) hsub

variable [Fintype J] (F : SharedFamily V J)

theorem shared_spectral_cut {x : E → ℝ} (h : N.SpectralFeasible (F.tensor K) x) :
    CutLP.Primal N.cutBoundary (fun c => F.demand c.val) x := by
  classical
  refine ⟨h.1, fun c => ?_⟩
  have hp := h.2 (SpectralPoint.cut K c)
  rw [SpectralPoint.cut_price_shared, one_mul] at hp
  rw [cutBoundary, ← N.crossing_wires (D := fun _ => 2) (hD := fun _ => by decide),
    SharedFamily.crossing, Finset.sum_filter]
  refine hp.trans_eq (Finset.sum_congr rfl fun e _ => ?_)
  rw [wirePrice, SpectralPoint.cut_diversity K c zero_le_one]
  simp only [wires, ite_mul, one_mul, zero_mul]
  split
  · symm; apply ite_eq_left; assumption
  · symm; apply ite_eq_right; assumption

theorem asymptotic_bounds (K : Type) [Field K] :
    N.cutBound (fun c => F.demand c.val) ≤ N.asymptoticCost (F.tensor K) ∧
    N.asymptoticCost (F.tensor K) ≤ N.routingCost F := by
  have hsub := N.blockPrices_subset _ (F.nonzero K)
  constructor
  · apply le_csInf (N.blockPrices_nonempty _)
    intro a ha
    obtain ⟨x,hx,rfl⟩ := hsub ha
    exact N.cutBound_le (N.shared_spectral_cut F hx)
  · apply csInf_le ((N.spectralPrices_bddBelow _).mono hsub)
    obtain ⟨D,hd,h,he⟩ := N.routingCost_mem F K
    exact ⟨1,one_pos,D,hd,by rw [Realizes,pow_one]; exact ofRaw_le_iff.mpr h,by simpa using he⟩

theorem tree_asymptotic_cost (K : Type) [Field K] (ht : N.skeleton.IsTree) :
    N.asymptoticCost (F.tensor K) = N.routingCost F := by
  classical
  exact le_antisymm (N.asymptotic_bounds F K).2
    ((N.tree_cutBound F ht).symm.trans_le (N.asymptotic_bounds F K).1)

end NATG.Network

#print axioms NATG.Network.asymptoticCost_eq_spectralCost
#print axioms NATG.Network.asymptotic_bounds
#print axioms NATG.Network.tree_asymptotic_cost
