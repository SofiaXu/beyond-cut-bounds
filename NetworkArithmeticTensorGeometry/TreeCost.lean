import NetworkArithmeticTensorGeometry.Routing

/-! # Exact single-resource cost on a tree with parallel physical links
Selecting a cheapest member of each bundle is optimal for this volume cost.
This argument makes no claim of optimality for a bandwidth-limited schedule. -/

open scoped Classical
noncomputable section

namespace NATG.Network
variable {V E J : Type} [Fintype V] [Fintype E] [DecidableEq V] (N : Network V E)

private theorem bundle_self (e : E) : (N.bundle (N.ends e)).Nonempty :=
  ⟨e, (N.mem_bundle_iff _ _).mpr rfl⟩

def cheapest (e : E) : E :=
  ((N.bundle _).exists_min_image N.price (N.bundle_self e)).choose

theorem ends_cheapest (e : E) : N.ends (N.cheapest e) = N.ends e :=
  (N.mem_bundle_iff _ _).mp
    ((N.bundle _).exists_min_image N.price (N.bundle_self e)).choose_spec.1

theorem cheapest_le (e : E) : N.price (N.cheapest e) ≤ N.price e :=
  ((N.bundle _).exists_min_image N.price (N.bundle_self e)).choose_spec.2 e
    ((N.mem_bundle_iff _ _).mpr rfl)

theorem cheapest_congr {e f : E} (h : N.ends e = N.ends f) : N.cheapest e = N.cheapest f := by
  unfold cheapest
  congr 2
  all_goals simp [h]

def representatives : Finset E := Finset.univ.image N.cheapest

theorem rep_mem (e : E) : N.cheapest e ∈ N.representatives :=
  Finset.mem_image.mpr ⟨_, Finset.mem_univ e, rfl⟩

theorem fiber_eq_bundle {e : E} (he : e ∈ N.representatives) :
    Finset.univ.filter (fun f => N.cheapest f = e) = N.bundle (N.ends e) := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bundle_iff, N.ends_cheapest]
  exact ⟨fun h => (N.ends_cheapest f).symm.trans
    ((congrArg N.ends h).trans (N.ends_cheapest i)), N.cheapest_congr⟩

/-- The cheapest representative of each necessary bundle still connects the terminals. -/
theorem representatives_connect (ht : N.skeleton.IsTree) (A : Finset V) :
    N.Connects A (N.representatives.filter (fun e => Splits (N.cuts e) A)) := by
  intro a ha b hb
  refine N.reachable_of_covers_bundles ht ?_ ha hb
  intro e he
  refine ⟨N.cheapest e, Finset.mem_filter.mpr ⟨N.rep_mem e, ?_⟩, N.ends_cheapest e⟩
  obtain ⟨⟨u,hu,hs⟩,⟨v,hv,ht'⟩⟩ := (N.mem_route_iff _ _).mp he
  obtain ⟨p,hp⟩ := N.connected.exists_isPath u v
  have hsep : ¬ (u ∈ N.cuts (N.cheapest e) ↔ v ∈ N.cuts (N.cheapest e)) := by
    rw [← N.mem_edges_iff_separated ht _ p hp.isTrail, N.ends_cheapest,
      N.mem_edges_iff_separated ht _ p hp.isTrail]
    exact fun h => ht' (h.mp hs)
  by_cases hx : u ∈ N.cuts (N.cheapest e)
  · exact ⟨⟨u,hu,hx⟩,⟨v,hv,fun hy => hsep (iff_of_true hx hy)⟩⟩
  · exact ⟨⟨v,hv,Classical.byContradiction fun hy => hsep (iff_of_false hx hy)⟩,⟨u,hu,hx⟩⟩

variable [Fintype J] (F : SharedFamily V J)

/-- The tree lower bound holds even for the continuous relaxation. -/
theorem tree_primal_lower (ht : N.skeleton.IsTree) {x : E → ℝ}
    (hx : CutLP.Primal N.cutBoundary (fun s => F.demand s.val) x) :
    N.routingCost F ≤ ∑ e, N.price e * x e := by
  calc
    N.routingCost F ≤ ∑ j, (∑ e ∈ N.representatives with Splits (N.cuts e) (F.support j),
        N.price e) * bits (F.dim j) := by
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (N.steiner_le _ (N.representatives_connect ht _))
          (bits_nonneg (F.positive j))
    _ = ∑ e ∈ N.representatives, N.price e * F.demand (N.cuts e) := by
      simp only [SharedFamily.demand, SharedFamily.crossing, Finset.sum_filter, Finset.sum_mul,
        Finset.mul_sum, mul_ite, ite_mul, zero_mul, mul_zero]
      rw [Finset.sum_comm]
    _ ≤ ∑ e ∈ N.representatives, ∑ f ∈ N.bundle (N.ends e), N.price f * x f := by
      apply Finset.sum_le_sum
      intro e he
      have hc := hx.2 ⟨N.cuts e, ⟨_,N.left_mem_cuts e⟩,
        ⟨_, Finset.mem_compl.mpr (N.right_notMem_cuts ht e)⟩⟩
      change F.demand (N.cuts e) ≤ ∑ f ∈ N.boundary (N.cuts e), x f at hc
      rw [N.boundary_cuts_bundle ht] at hc
      refine (mul_le_mul_of_nonneg_left hc (N.price_nonneg e)).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro f hf
      rw [← N.fiber_eq_bundle he] at hf
      exact mul_le_mul_of_nonneg_right
        (by rw [← (Finset.mem_filter.mp hf).2]; exact N.cheapest_le f) (hx.1 f)
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := N.representatives)
        (g := N.cheapest) (fun i _ => N.rep_mem i) (fun e => N.price e * x e)]
      exact Finset.sum_congr rfl fun e he => by rw [N.fiber_eq_bundle he]

theorem tree_cutBound (ht : N.skeleton.IsTree) :
    N.cutBound (fun s => F.demand s.val) = N.routingCost F := by
  have : Nonempty V := N.connected.nonempty
  obtain ⟨_, _, h⟩ := N.cutLP_strong_duality (fun s => F.demand s.val)
  apply le_antisymm
  · have h' := N.bounds F ℚ
    exact h'.1.trans h'.2
  · rw [N.cutBound_eq_of_optimal h]
    exact N.tree_primal_lower F ht h.primal

/-- T5. This is an attained minimum over all positive integer edge dimensions
and all local linear maps, including maps that mix the different labels. -/
theorem tree_exact_cost (K : Type) [Field K] (ht : N.skeleton.IsTree) :
    IsLeast (N.achievable F K) (∑ j, N.steiner N.price (F.support j) * bits (F.dim j)) := by
  have : Nonempty V := N.connected.nonempty
  refine ⟨N.routingCost_mem F K, ?_⟩
  rintro _ ⟨D,hD,h,rfl⟩
  exact N.tree_primal_lower F ht (N.cut_feasible h)

end NATG.Network

#print axioms NATG.Network.tree_primal_lower
#print axioms NATG.Network.tree_cutBound
#print axioms NATG.Network.tree_exact_cost
