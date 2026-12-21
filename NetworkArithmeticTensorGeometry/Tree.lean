import NetworkArithmeticTensorGeometry.Network
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Fundamental cuts and the links needed to span a set of terminals

Deleting a skeleton edge removes the entire parallel bundle. For every
separated pair of terminals a connecting network must use that bundle.
On a tree skeleton, one physical link from each required bundle suffices.
-/

namespace NATG.Network

open SimpleGraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (N : Network V E)

/-- An ordinary tree has no parallel links. -/
def IsTree : Prop := N.skeleton.IsTree ∧ Function.Injective N.ends

/-- The graph on all sites using a specified set of physical links. -/
def selected (L : Finset E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (N.ends '' (L : Set E))

theorem selected_adj_iff (L : Finset E) {u v : V} :
    (N.selected L).Adj u v ↔ ∃ e ∈ L, N.ends e = s(u, v) := by
  refine ⟨fun h => h.1, ?_⟩
  rintro ⟨e, he, huv⟩
  exact ⟨⟨e, he, huv⟩, (N.skeleton_adj_iff.mpr ⟨e, huv⟩).ne⟩

@[simp] theorem selected_univ : N.selected Finset.univ = N.skeleton := by
  simp [selected, skeleton]

/-- The component of the reference left endpoint after deleting a bundle. -/
noncomputable def cuts (e : E) : Finset V := by
  classical
  exact Finset.univ.filter ((N.skeleton.deleteEdges {N.ends e}).Reachable (N.left e))

theorem mem_cuts_iff (e : E) (x : V) :
    x ∈ N.cuts e ↔ (N.skeleton.deleteEdges {N.ends e}).Reachable (N.left e) x := by
  classical
  simp [cuts]

@[simp] theorem left_mem_cuts (e : E) : N.left e ∈ N.cuts e :=
  (N.mem_cuts_iff e _).mpr .rfl

theorem right_notMem_cuts (ht : N.skeleton.IsTree) (e : E) : N.right e ∉ N.cuts e := by
  rw [mem_cuts_iff]
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.isAcyclic (N.adj_ends e))

theorem boundary_cuts_bundle (ht : N.skeleton.IsTree) (e : E) :
    N.boundary (N.cuts e) = N.bundle (N.ends e) := by
  ext f
  rw [N.mem_bundle_iff]
  constructor
  · intro hf
    by_contra hne
    have h : (N.skeleton.deleteEdges {N.ends e}).Adj (N.left f) (N.right f) :=
      deleteEdges_adj.mpr ⟨N.adj_ends f, hne⟩
    apply (N.mem_boundary_iff _ _).mp hf
    rw [mem_cuts_iff, mem_cuts_iff]
    exact ⟨fun h' => h'.trans h.reachable, fun h' => h'.trans h.reachable.symm⟩
  · intro he
    apply (N.mem_boundary_iff_of_ends_eq _ (show N.ends f = s(N.left e, N.right e) from he)).mpr
    exact fun h => N.right_notMem_cuts ht e (h.mp (N.left_mem_cuts e))

theorem boundary_cuts [DecidableEq E] (ht : N.IsTree) (e : E) :
    N.boundary (N.cuts e) = {e} := by
  ext f
  rw [N.boundary_cuts_bundle ht.1, N.mem_bundle_iff, Finset.mem_singleton]
  exact ht.2.eq_iff

/-- A trail uses a given tree edge exactly when it crosses the corresponding cut.
The head and tail cannot both use that edge. -/
theorem mem_edges_iff_separated (ht : N.skeleton.IsTree) (e : E) {u v : V}
    (p : N.skeleton.Walk u v) (hp : p.IsTrail) :
    N.ends e ∈ p.edges ↔ ¬ (u ∈ N.cuts e ↔ v ∈ N.cuts e) := by
  induction p with
  | nil => simp
  | @cons x y z hadj q ih =>
    obtain ⟨hq, hno⟩ := (Walk.isTrail_cons ..).mp hp
    obtain ⟨f, hf⟩ := N.skeleton_adj_iff.mp hadj
    have hhead := N.mem_boundary_iff_of_ends_eq (N.cuts e) hf
    rw [N.boundary_cuts_bundle ht, N.mem_bundle_iff, hf, eq_comm] at hhead
    rw [Walk.edges_cons, List.mem_cons, ih hq]
    by_cases he : N.ends e = s(x, y)
    · have htail := (ih hq).not.mp (show N.ends e ∉ q.edges from he.symm ▸ hno)
      tauto
    · tauto

/-- Physical links whose bundle is needed to connect the terminal set.
In the presence of parallel edges all members of the bundle are included. -/
noncomputable def route (S : Finset V) : Finset E :=
  Finset.univ.filter fun e =>
    (∃ u ∈ S, u ∈ N.cuts e) ∧ (∃ v ∈ S, v ∉ N.cuts e)

theorem mem_route_iff (S : Finset V) (e : E) :
    e ∈ N.route S ↔ (∃ u ∈ S, u ∈ N.cuts e) ∧ (∃ v ∈ S, v ∉ N.cuts e) := by
  simp only [route, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every connecting subnetwork crosses the separating bundles. -/
theorem necessary_bundle {S : Finset V} {L : Finset E}
    (connects : ∀ u ∈ S, ∀ v ∈ S, (N.selected L).Reachable u v)
    {e : E} (he : e ∈ N.route S) : ∃ f ∈ L, N.ends f = N.ends e := by
  obtain ⟨⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩⟩ := (N.mem_route_iff S e).mp he
  by_contra hn
  have sub : N.selected L ≤ N.skeleton.deleteEdges {N.ends e} := by
    intro x y hxy
    obtain ⟨f, hf, hf'⟩ := (N.selected_adj_iff L).mp hxy
    exact deleteEdges_adj.mpr ⟨N.skeleton_adj_iff.mpr ⟨f, hf'⟩,
      fun h => hn ⟨f, hf, hf'.trans h⟩⟩
  rw [N.mem_cuts_iff] at hu' hv'
  exact hv' (hu'.trans ((connects u hu v hv).mono sub))

/-- On a tree skeleton, one link per separating bundle connects the terminals. -/
theorem reachable_of_covers_bundles (ht : N.skeleton.IsTree) {S : Finset V} {L : Finset E}
    (covers : ∀ e ∈ N.route S, ∃ f ∈ L, N.ends f = N.ends e)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : (N.selected L).Reachable u v := by
  obtain ⟨p, hp⟩ := N.connected.exists_isPath u v
  refine (p.transfer (N.selected L) ?_).reachable
  intro a ha
  obtain ⟨x, y⟩ := a
  obtain ⟨e, he⟩ := N.skeleton_adj_iff.mp (p.adj_of_mem_edges ha)
  have split := (N.mem_edges_iff_separated ht e p hp.isTrail).mp (he.symm ▸ ha)
  have hroute : e ∈ N.route S := by
    apply (N.mem_route_iff _ _).mpr
    by_cases hx : u ∈ N.cuts e
    · exact ⟨⟨u, hu, hx⟩, ⟨v, hv, fun hy => split (iff_of_true hx hy)⟩⟩
    · exact ⟨⟨v, hv, Classical.byContradiction fun hy => split (iff_of_false hx hy)⟩,
        ⟨u, hu, hx⟩⟩
  obtain ⟨f, hf, hf'⟩ := covers e hroute
  exact (N.selected_adj_iff L).mpr ⟨f, hf, hf'.trans he⟩

theorem route_reachable (ht : N.skeleton.IsTree) {S : Finset V} {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : (N.selected (N.route S)).Reachable u v :=
  N.reachable_of_covers_bundles ht (fun e he => ⟨e, he, rfl⟩) hu hv

/-- In a simple tree the route is the least link set connecting the terminals. -/
theorem connects_iff_route_subset (ht : N.IsTree) (S : Finset V) (L : Finset E) :
    (∀ u ∈ S, ∀ v ∈ S, (N.selected L).Reachable u v) ↔ N.route S ⊆ L := by
  constructor
  · intro h e he
    obtain ⟨f, hf, hf'⟩ := N.necessary_bundle h he
    exact ht.2 hf' ▸ hf
  · exact fun h _ hu _ hv =>
      N.reachable_of_covers_bundles ht.1 (fun e he => ⟨e, h he, rfl⟩) hu hv

#print axioms boundary_cuts_bundle
#print axioms boundary_cuts
#print axioms mem_edges_iff_separated
#print axioms necessary_bundle
#print axioms reachable_of_covers_bundles
#print axioms route_reachable
#print axioms connects_iff_route_subset

end NATG.Network
