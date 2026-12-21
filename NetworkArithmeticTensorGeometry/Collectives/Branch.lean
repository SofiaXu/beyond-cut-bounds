import NetworkArithmeticTensorGeometry.Protocol.TreeOrder

/-!
# Branch partitions for aggregation on a tree

For a relay, the incoming components are pairwise disjoint. Within any
outgoing component they partition all sites other than the relay, and every
corresponding message arrives before that relay sends.
-/

noncomputable section
open scoped Classical

namespace NATG.Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (N : Network V E)

private theorem rep_fixed (e : ↥N.representatives) : N.cheapest e = e := by
  have h : e.val ∈ N.bundle (N.ends e) := (N.mem_bundle_iff _ _).mpr rfl
  rw [← N.fiber_eq_bundle e.property] at h
  exact (Finset.mem_filter.mp h).2

private theorem arc_eq {a b : N.Arc} (h : N.ends a.1 = N.ends b.1)
    (hd : N.destination a = N.destination b) : a = b := by
  have he : a.1 = b.1 := Subtype.ext ((N.rep_fixed _).symm.trans
    ((N.cheapest_congr h).trans (N.rep_fixed _)))
  rcases a with ⟨e, d⟩
  rcases b with ⟨f, d'⟩
  change e = f at he
  subst f
  cases d <;> cases d' <;> simp [destination, N.distinct, Ne.symm (N.distinct _)] at hd ⊢

/-- On a simple path the only edge incident with the starting vertex is the
first edge. This identifies the unique incoming branch of any remote site. -/
theorem incoming_unique (ht : N.skeleton.IsTree) {u v : V} {a b : N.Arc}
    (ha : N.destination a = v) (hb : N.destination b = v)
    (hua : u ∈ N.shore a) (hub : u ∈ N.shore b) : a = b := by
  obtain ⟨p, hp⟩ := N.connected.exists_isPath v u
  cases p with
  | nil => exact (N.destination_notMem_shore ht a (ha ▸ hua)).elim
  | @cons v z u h q =>
    have first (c : N.Arc) (hc : N.destination c = v) (hu : u ∈ N.shore c) :
        N.ends c.1 = s(v, z) := by
      have he := (N.edge_iff_shore ht c _ hp.isTrail).mpr
        (fun he => N.destination_notMem_shore ht c (hc ▸ he.mpr hu))
      change N.ends c.1 ∈ s(v, z) :: q.edges at he
      rcases List.mem_cons.mp he with h' | h'
      · exact h'
      exfalso
      apply ((SimpleGraph.Walk.cons_isPath_iff h q).mp hp).2
      rw [← hc]
      unfold destination
      split
      · exact q.snd_mem_support_of_mem_edges h'
      · exact q.fst_mem_support_of_mem_edges h'
    exact N.arc_eq ((first a ha hua).trans (first b hb hub).symm) (ha.trans hb.symm)

def branches (v : V) (A : Finset V) : Finset (Fin N.eventCount) :=
  Finset.univ.filter (fun i => N.destination (N.arcOrder i) = v ∧ N.senderSide i ⊆ A)

theorem mem_branches {v : V} {A : Finset V} {i : Fin N.eventCount} :
    i ∈ N.branches v A ↔ N.destination (N.arcOrder i) = v ∧ N.senderSide i ⊆ A := by
  simp [branches]

theorem branch_lt (ht : N.skeleton.IsTree) {v : V} {i j : Fin N.eventCount}
    (hv : N.origin (N.arcOrder j) = v) (hi : i ∈ N.branches v (N.senderSide j)) : i < j := by
  obtain ⟨hd, hs⟩ := N.mem_branches.mp hi
  have h := N.origin_mem_shore ht (N.arcOrder i)
  exact (N.relay_order ht (hd.trans hv.symm) h (hs h)).1

/-- A site is either the root of the whole network, or the sender on the
boundary of its own component. -/
def Rooted (v : V) (A : Finset V) : Prop :=
  A = Finset.univ ∨ ∃ i, N.origin (N.arcOrder i) = v ∧ A = N.senderSide i

theorem sum_branches (ht : N.skeleton.IsTree) {v : V} {A : Finset V}
    (hr : N.Rooted v A) {α : Type} [AddCommMonoid α] (x : V → α) :
    ∑ u ∈ A, x u = x v + ∑ i ∈ (N.branches v A).attach, ∑ u ∈ N.senderSide i.val, x u := by
  have hv : v ∈ A := by
    rcases hr with rfl | ⟨i, rfl, rfl⟩
    · exact Finset.mem_univ _
    · exact N.origin_mem_shore ht _
  have hp : A.erase v = (N.branches v A).biUnion N.senderSide := by
    ext u
    rw [Finset.mem_erase, Finset.mem_biUnion]
    constructor
    · rintro ⟨hne, hu⟩
      obtain ⟨i, hd, hi⟩ := N.incoming_event ht hne
      refine ⟨i, N.mem_branches.mpr ⟨hd, ?_⟩, hi⟩
      rcases hr with rfl | ⟨j, h, rfl⟩
      · exact Finset.subset_univ _
      · exact (N.relay_order ht (hd.trans h.symm) hi hu).2
    · rintro ⟨i, hi, hu⟩
      obtain ⟨hd, hs⟩ := N.mem_branches.mp hi
      exact ⟨fun he => N.destination_notMem_shore ht (N.arcOrder i)
        ((hd.trans he.symm) ▸ hu), hs hu⟩
  have hdis : Set.PairwiseDisjoint (↑(N.branches v A)) N.senderSide := by
    intro i hi j hj hne
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact hne (N.arcOrder.injective (N.incoming_unique ht
      (N.mem_branches.mp hi).1 (N.mem_branches.mp hj).1 hui huj))
  calc
    _ = x v + ∑ u ∈ A.erase v, x u := (Finset.add_sum_erase _ _ hv).symm
    _ = _ := by rw [hp, Finset.sum_biUnion hdis, ← Finset.sum_attach]

#print axioms incoming_unique
#print axioms branch_lt
#print axioms sum_branches

end NATG.Network
