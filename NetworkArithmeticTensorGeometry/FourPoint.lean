import NetworkArithmeticTensorGeometry.Arithmetic.Optimal

/-! # Pair demands on at most four sites

Every pseudometric on four sites is a nonnegative combination of the four
singleton cuts and the three unordered two-against-two cuts. Pulling back
along an embedding also handles fewer sites and may produce trivial cuts.
-/

noncomputable section
namespace NATG.FourPoint

variable {V : Type}

private def shores : Fin 7 → Finset (Fin 4) :=
  ![{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}]

/-- Subtract the largest opposite-pair sum from each row sum for the
singleton cuts. Subtract each opposite-pair sum from that maximum for the
two-against-two cuts. Both differences are halved. -/
private theorem four_slots [PseudoMetricSpace V] (f : Fin 4 → V) :
    ∃ w : Fin 7 → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ u v,
      dist (f u) (f v) = ∑ i, if ¬(u ∈ shores i ↔ v ∈ shores i) then w i else 0 := by
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let A := dist a b + dist c d
  let B := dist a c + dist b d
  let C := dist a d + dist b c
  let M := max A (max B C)
  let w : Fin 7 → ℝ :=
    ![(dist a b + dist a c + dist a d - M) / 2,
      (dist a b + dist b c + dist b d - M) / 2,
      (dist a c + dist b c + dist c d - M) / 2,
      (dist a d + dist b d + dist c d - M) / 2,
      (M - A) / 2, (M - B) / 2, (M - C) / 2]
  refine ⟨w, ?_, ?_⟩
  · have row (r : ℝ) (ha : A ≤ r) (hb : B ≤ r) (hc : C ≤ r) : 0 ≤ (r - M) / 2 :=
      div_nonneg (sub_nonneg.mpr (max_le ha (max_le hb hc))) (by norm_num)
    have hA : A ≤ M := le_max_left _ _
    have hB : B ≤ M := le_max_of_le_right (le_max_left _ _)
    have hC : C ≤ M := le_max_of_le_right (le_max_right _ _)
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    refine ⟨row _ ?_ ?_ ?_, row _ ?_ ?_ ?_, row _ ?_ ?_ ?_, row _ ?_ ?_ ?_,
      div_nonneg (sub_nonneg.mpr hA) (by norm_num), div_nonneg (sub_nonneg.mpr hB) (by norm_num),
      div_nonneg (sub_nonneg.mpr hC) (by norm_num)⟩
    all_goals dsimp only [A, B, C]
    · linarith only [dist_triangle_left c d a]
    · linarith only [dist_triangle_left b d a]
    · linarith only [dist_triangle_left b c a]
    · linarith only [dist_triangle_left c d b]
    · linarith only [dist_triangle a b c]
    · linarith only [dist_triangle a b d]
    · linarith only [dist_triangle_right a b c]
    · linarith only [dist_triangle b c d]
    · linarith only [dist_triangle a c d]
    · linarith only [dist_triangle_right a b d]
    · linarith only [dist_triangle_right a c d]
    · linarith only [dist_triangle_right b c d]
  · intro u v
    fin_cases u <;> fin_cases v <;>
      norm_num [Fin.sum_univ_succ, shores, w, A, B, C, a, b, c, d] <;>
      ring_nf <;> exact dist_comm _ _

variable [Fintype V] [Nonempty V] [DecidableEq V]

/-- No separation or positivity assumption is needed on the pseudometric.
The embedding and its retraction are used only for this existence theorem. -/
theorem cut_decomposition [PseudoMetricSpace V] (hV : Fintype.card V ≤ 4) :
    ∃ (S : Fin 7 → Finset V) (w : Fin 7 → ℝ), (∀ i, 0 ≤ w i) ∧ ∀ u v,
      dist u v = ∑ i, if ¬(u ∈ S i ↔ v ∈ S i) then w i else 0 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin 4) by simpa using hV)
  obtain ⟨w, hw, h⟩ := four_slots (Function.invFun e)
  refine ⟨fun i => Finset.univ.filter (fun v => e v ∈ shores i), w, hw, fun u v => ?_⟩
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
    Function.leftInverse_invFun e.injective u, Function.leftInverse_invFun e.injective v]
    using h (e u) (e v)

end NATG.FourPoint

namespace NATG.Network
open scoped Classical

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J] [DecidableEq V]
  (N : Network V E) (F : SharedFamily V J)

/-- A shore can become trivial when pulled back to fewer than four sites. -/
private theorem cut_bound_all {x : E → ℝ}
    (h : CutLP.Primal N.cutBoundary (fun s => F.demand s.val) x) (S : Finset V) :
    F.demand S ≤ ∑ e ∈ N.boundary S, x e := by
  by_cases hs : S.Nonempty ∧ Sᶜ.Nonempty
  · exact h.2 ⟨S, hs⟩
  have hn (U : Finset V) : ¬ Splits S U := by
    rintro ⟨⟨u, _, hu⟩, v, _, hv⟩
    exact hs ⟨⟨u, hu⟩, v, Finset.mem_compl.mpr hv⟩
  simp only [SharedFamily.demand, SharedFamily.crossing, Finset.sum_filter, hn, ite_false,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun e _ => h.1 e

private theorem support_eq_pair {j : J} (hF : ∀ j, (F.support j).card ≤ 2) :
    ∃ u v : V, F.support j = {u, v} := by
  have hlo := Finset.card_pos.mpr (F.occupied j)
  have hhi := hF j
  by_cases h1 : (F.support j).card = 1
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    exact ⟨u, u, by simp [hu]⟩
  · obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp (show (F.support j).card = 2 by omega)
    exact ⟨u, v, huv⟩

/-- On a network with at most four sites, the Steiner pair pseudometric induced
by nonnegative edge prices decomposes into cuts, so every cut-feasible rate
vector pays at least the routing cost of any pairwise demand family. -/
theorem primal_lower_of_card_le_four
    (hV : Fintype.card V ≤ 4) (hF : ∀ j, (F.support j).card ≤ 2)
    {x : E → ℝ} (hx : CutLP.Primal N.cutBoundary (fun s => F.demand s.val) x) :
    N.routingCost F ≤ ∑ e, N.price e * x e := by
  have : Nonempty V := N.connected.nonempty
  let : PseudoMetricSpace V := (N.steiner_isPseudoDiversity N.price_nonneg).pseudoMetricSpace
  obtain ⟨S, w, hw, hd⟩ := FourPoint.cut_decomposition hV
  have hp (u v : V) : N.steiner N.price {u, v} =
      ∑ i, if ¬(u ∈ S i ↔ v ∈ S i) then w i else 0 := hd u v
  have hf (j : J) : N.steiner N.price (F.support j) =
      ∑ i, if Splits (S i) (F.support j) then w i else 0 := by
    obtain ⟨u, v, huv⟩ := support_eq_pair F hF
    rw [huv, hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ S i <;> by_cases hv : v ∈ S i <;> simp [Splits, hu, hv]
  have hedge (e : E) : N.steiner N.price {N.left e, N.right e} ≤ N.price e := by
    have hadj : (N.selected {e}).Adj (N.left e) (N.right e) :=
      (N.selected_adj_iff _).mpr ⟨e, by simp, rfl⟩
    simpa using N.steiner_le N.price ((N.connects_pair _ _ _).mpr hadj.reachable)
  calc
    N.routingCost F
        = ∑ j, (∑ i, if Splits (S i) (F.support j) then w i else 0) * bits (F.dim j) := by
          simp only [routingCost, hf]
    _ = ∑ i, w i * F.demand (S i) := by
          simp only [SharedFamily.demand, SharedFamily.crossing, Finset.sum_filter,
            Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
          rw [Finset.sum_comm]
    _ ≤ ∑ i, w i * ∑ e ∈ N.boundary (S i), x e :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (N.cut_bound_all F hx (S i)) (hw i)
    _ = ∑ e, N.steiner N.price {N.left e, N.right e} * x e := by
          simp only [hp, boundary, Finset.sum_filter, Finset.mul_sum, Finset.sum_mul,
            mul_ite, ite_mul, mul_zero, zero_mul]
          rw [Finset.sum_comm]
    _ ≤ ∑ e, N.price e * x e :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hedge e) (hx.1 e)

/-- The continuous cut bound equals the shortest-path routing cost on at most four
sites for every pairwise demand family and nonnegative edge prices. -/
theorem cutBound_eq_routingCost_of_card_le_four
    (hV : Fintype.card V ≤ 4) (hF : ∀ j, (F.support j).card ≤ 2) :
    N.cutBound (fun s => F.demand s.val) = N.routingCost F := by
  have : Nonempty V := N.connected.nonempty
  obtain ⟨_, _, h⟩ := N.cutLP_strong_duality (fun s => F.demand s.val)
  apply le_antisymm
  · have h' := N.bounds F ℚ
    exact h'.1.trans h'.2
  · rw [N.cutBound_eq_of_optimal h]
    exact N.primal_lower_of_card_le_four F hV hF h.primal

/-- Single-shot routing optimality on at most four sites: over any field `K`, the
routing cost is attained by a single-shot network resource and is the minimum over
all positive integer edge dimensions and all local linear maps. -/
theorem singleShot_exact_of_card_le_four (K : Type) [Field K]
    (hV : Fintype.card V ≤ 4) (hF : ∀ j, (F.support j).card ≤ 2) :
    IsLeast (N.achievable F K) (N.routingCost F) := by
  have : Nonempty V := N.connected.nonempty
  refine ⟨N.routingCost_mem F K, ?_⟩
  rintro _ ⟨D, hD, h, rfl⟩
  exact N.primal_lower_of_card_le_four F hV hF (N.cut_feasible h)

variable [Nonempty V] (K : Type) [Field K]
  (hV : Fintype.card V ≤ 4) (hF : ∀ j, (F.support j).card ≤ 2)

include hV hF

/-- The cut constraints describe the whole spectral rate region for labels
with at most two users on networks with at most four vertices. -/
theorem spectralFeasible_iff_cut_of_card_le_four (x : E → ℝ) :
    N.SpectralFeasible (F.tensor K) x ↔
      CutLP.Primal N.cutBoundary (fun s => F.demand s.val) x := by
  refine ⟨N.shared_spectral_cut F, fun h => ⟨h.1, fun φ => ?_⟩⟩
  let : PseudoMetricSpace V := φ.pseudoMetricSpace zero_le_one
  obtain ⟨S, w, hw, hd⟩ := FourPoint.cut_decomposition hV
  have hp (u v : V) : φ.diversity 1 {u, v} =
      ∑ i, if ¬(u ∈ S i ↔ v ∈ S i) then w i else 0 := hd u v
  have hf (j : J) : φ.diversity 1 (F.support j) =
      ∑ i, if Splits (S i) (F.support j) then w i else 0 := by
    obtain ⟨u, v, huv⟩ : ∃ u v, F.support j = {u, v} := by
      have hlo := Finset.card_pos.mpr (F.occupied j)
      have hhi := hF j
      by_cases h1 : (F.support j).card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        exact ⟨u, u, by simp [hu]⟩
      · obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp (show (F.support j).card = 2 by omega)
        exact ⟨u, v, huv⟩
    rw [huv, hp]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hu : u ∈ S i <;> by_cases hv : v ∈ S i <;> simp [Splits, hu, hv]
  rw [φ.price_shared]
  simp only [hf, wirePrice, hp, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [SharedFamily.demand, SharedFamily.crossing, boundary, Finset.sum_filter,
    Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero] using
      mul_le_mul_of_nonneg_left (N.cut_bound_all F h (S i)) (hw i)

theorem spectralCost_eq_cutBound_of_card_le_four :
    N.spectralCost (F.tensor K) = N.cutBound (fun s => F.demand s.val) := by
  unfold spectralCost spectralPrices cutBound
  simp only [N.spectralFeasible_iff_cut_of_card_le_four F K hV hF]

theorem asymptoticCost_eq_cutBound_of_card_le_four :
    N.asymptoticCost (F.tensor K) = N.cutBound (fun s => F.demand s.val) :=
  (N.asymptoticCost_eq_spectralCost _ (F.nonzero K)).trans
    (N.spectralCost_eq_cutBound_of_card_le_four F K hV hF)

theorem arithmeticCost_eq_cutBound_of_card_le_four :
    N.arithmeticCost F = N.cutBound (fun s => F.demand s.val) := by
  obtain ⟨hl, hu⟩ := N.arithmetic_bounds F
  exact le_antisymm (hu.trans_eq (N.asymptoticCost_eq_cutBound_of_card_le_four F ℝ hV hF)) hl

theorem spectralCost_eq_routingCost_of_card_le_four :
    N.spectralCost (F.tensor K) = N.routingCost F :=
  (N.spectralCost_eq_cutBound_of_card_le_four F K hV hF).trans
    (N.cutBound_eq_routingCost_of_card_le_four F hV hF)

theorem asymptoticCost_eq_routingCost_of_card_le_four :
    N.asymptoticCost (F.tensor K) = N.routingCost F :=
  (N.asymptoticCost_eq_cutBound_of_card_le_four F K hV hF).trans
    (N.cutBound_eq_routingCost_of_card_le_four F hV hF)

theorem arithmeticCost_eq_routingCost_of_card_le_four :
    N.arithmeticCost F = N.routingCost F :=
  (N.arithmeticCost_eq_cutBound_of_card_le_four F hV hF).trans
    (N.cutBound_eq_routingCost_of_card_le_four F hV hF)

end NATG.Network

#print axioms NATG.FourPoint.cut_decomposition
#print axioms NATG.Network.primal_lower_of_card_le_four
#print axioms NATG.Network.cutBound_eq_routingCost_of_card_le_four
#print axioms NATG.Network.singleShot_exact_of_card_le_four
#print axioms NATG.Network.spectralFeasible_iff_cut_of_card_le_four
#print axioms NATG.Network.spectralCost_eq_cutBound_of_card_le_four
#print axioms NATG.Network.asymptoticCost_eq_cutBound_of_card_le_four
#print axioms NATG.Network.arithmeticCost_eq_cutBound_of_card_le_four
#print axioms NATG.Network.spectralCost_eq_routingCost_of_card_le_four
#print axioms NATG.Network.asymptoticCost_eq_routingCost_of_card_le_four
#print axioms NATG.Network.arithmeticCost_eq_routingCost_of_card_le_four
