import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Combinatorics.Graph.Connected.EdgeCut
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Data.Fintype.Lattice
import Mathlib.Topology.MetricSpace.Defs

/-! # Finite undirected networks

The endpoint order records the reference direction of a link's two bandwidths.
Cuts count physical links, including parallel links. A walk may use any link
between consecutive vertices, so its minimum length uses the lightest one.
-/

namespace NATG

/-- All vertices and links are active. A network may consist of a single vertex. -/
structure Network (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] where
  left : E → V
  right : E → V
  distinct : ∀ e, left e ≠ right e
  connected : (SimpleGraph.fromEdgeSet (Set.range (fun e => s(left e, right e)))).Connected
  length : E → ℝ
  length_pos : ∀ e, 0 < length e
  price : E → ℝ
  price_nonneg : ∀ e, 0 ≤ price e
  bandwidthLR : E → ℝ
  bandwidthLR_pos : ∀ e, 0 < bandwidthLR e
  bandwidthRL : E → ℝ
  bandwidthRL_pos : ∀ e, 0 < bandwidthRL e

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (N : Network V E)

/-- The unordered pair of endpoints of a physical link. -/
def ends (e : E) : Sym2 V := s(N.left e, N.right e)

/-- The multigraph in Mathlib, retaining the edge ID. -/
def graph : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := N.ends e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ h => h.trans Sym2.eq_swap⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h k :=
    (Sym2.eq_iff.mp (h.symm.trans k)).imp And.left And.left
  edge_mem_iff_exists_isLink e := ⟨fun _ => ⟨N.left e, N.right e, rfl⟩, fun _ => trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

instance : N.graph.Loopless where
  not_isLoopAt e x h := by
    have h' : s(N.left e, N.right e) = s(x, x) := h
    rcases Sym2.eq_iff.mp h' with h | h <;> exact N.distinct e (h.1.trans h.2.symm)

/-- Forgetting edge IDs gives the simple graph on the original vertex type. -/
abbrev skeleton : SimpleGraph V := SimpleGraph.fromEdgeSet (Set.range N.ends)

theorem skeleton_adj_iff {u v : V} :
    N.skeleton.Adj u v ↔ ∃ e, N.ends e = s(u, v) := by
  refine ⟨fun h => h.1, ?_⟩
  rintro ⟨e, he⟩
  have h : N.graph.IsLink e u v := he
  exact ⟨⟨e, he⟩, h.ne⟩

theorem adj_ends (e : E) : N.skeleton.Adj (N.left e) (N.right e) :=
  N.skeleton_adj_iff.mpr ⟨e, rfl⟩

/-- Each crossing link occurs once, independently of its reference direction. -/
def boundary (S : Finset V) : Finset E :=
  Finset.univ.filter fun e => ¬(N.left e ∈ S ↔ N.right e ∈ S)

theorem mem_boundary_iff (S : Finset V) (e : E) :
    e ∈ N.boundary S ↔ ¬(N.left e ∈ S ↔ N.right e ∈ S) := by
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]

theorem coe_boundary (S : Finset V) :
    (N.boundary S : Set E) = N.graph.edgeCut S := by
  ext e
  have h : N.graph.IsLink e (N.left e) (N.right e) := rfl
  rw [Finset.mem_coe, mem_boundary_iff, h.mem_edgeCut_iff]
  simp only [Finset.mem_coe]
  tauto

theorem mem_boundary_iff_of_ends_eq (S : Finset V) {e : E} {u v : V}
    (he : N.ends e = s(u, v)) : e ∈ N.boundary S ↔ ¬(u ∈ S ↔ v ∈ S) := by
  have h : N.graph.IsLink e u v := he
  rw [← Finset.mem_coe, coe_boundary, h.mem_edgeCut_iff]
  simp only [Finset.mem_coe]
  tauto

@[simp] theorem boundary_compl (S : Finset V) : N.boundary Sᶜ = N.boundary S := by
  ext e
  simp only [mem_boundary_iff, Finset.mem_compl]
  tauto

theorem boundary_nonempty (S : Finset V) (hs : S.Nonempty) (ht : Sᶜ.Nonempty) :
    (N.boundary S).Nonempty := by
  by_contra hn
  have same : ∀ {x y}, N.skeleton.Walk x y → (x ∈ S ↔ y ∈ S) := by
    intro x y p
    induction p with
    | nil => rfl
    | cons h _ ih =>
      obtain ⟨e, he⟩ := N.skeleton_adj_iff.mp h
      exact Iff.trans (Classical.byContradiction fun hne =>
        hn ⟨e, (N.mem_boundary_iff_of_ends_eq S he).mpr hne⟩) ih
  obtain ⟨x, hx⟩ := hs
  obtain ⟨y, hy⟩ := ht
  obtain ⟨p⟩ := N.connected x y
  exact Finset.mem_compl.mp hy ((same p).mp hx)

/-- Links with the specified pair of endpoints. -/
def bundle (a : Sym2 V) : Finset E := Finset.univ.filter (fun e => N.ends e = a)

@[simp] theorem mem_bundle_iff (e : E) (a : Sym2 V) :
    e ∈ N.bundle a ↔ N.ends e = a := by simp [bundle]

theorem bundle_nonempty {u v : V} (h : N.skeleton.Adj u v) :
    (N.bundle s(u, v)).Nonempty := by
  obtain ⟨e, he⟩ := N.skeleton_adj_iff.mp h
  exact ⟨e, (N.mem_bundle_iff _ _).mpr he⟩

noncomputable section

/-- The value on an absent edge is unused since lengths are summed over graph walks. -/
def stepLength (a : Sym2 V) : ℝ :=
  if h : (N.bundle a).Nonempty then
    N.length ((N.bundle a).exists_min_image N.length h).choose
  else 0

theorem stepLength_spec {a : Sym2 V} (h : (N.bundle a).Nonempty) :
    (∃ e ∈ N.bundle a, N.stepLength a = N.length e) ∧
      ∀ e ∈ N.bundle a, N.stepLength a ≤ N.length e := by
  rw [stepLength, dite_eq_left h]
  have hm := ((N.bundle a).exists_min_image N.length h).choose_spec
  exact ⟨⟨_, hm.1, rfl⟩, hm.2⟩

theorem stepLength_nonneg (a : Sym2 V) : 0 ≤ N.stepLength a := by
  unfold stepLength
  split
  · exact (N.length_pos _).le
  · exact le_rfl

theorem stepLength_pos {u v : V} (h : N.skeleton.Adj u v) : 0 < N.stepLength s(u, v) := by
  obtain ⟨e, _, he⟩ := (N.stepLength_spec (N.bundle_nonempty h)).1
  exact he.symm ▸ N.length_pos e

variable {x y : V}

def walkLength (p : N.skeleton.Walk x y) : ℝ := (p.edges.map N.stepLength).sum

private theorem weights_nonneg (p : N.skeleton.Walk x y) :
    ∀ a ∈ p.edges.map N.stepLength, 0 ≤ a := by
  intro a ha
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
  exact N.stepLength_nonneg e

theorem walkLength_nonneg (p : N.skeleton.Walk x y) : 0 ≤ N.walkLength p :=
  List.sum_nonneg (N.weights_nonneg p)

theorem walkLength_pos (p : N.skeleton.Walk x y) (hne : x ≠ y) : 0 < N.walkLength p := by
  obtain ⟨w, h, q, rfl⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne p
  simpa only [walkLength, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons] using
    add_pos_of_pos_of_nonneg (N.stepLength_pos h) (N.walkLength_nonneg q)

/-- A minimizing simple path exists. Deleting loops does not increase length. -/
theorem exists_shortestPath (u v : V) :
    ∃ p : N.skeleton.Path u v, ∀ q : N.skeleton.Walk u v,
      N.walkLength p.val ≤ N.walkLength q := by
  classical
  obtain ⟨p, hp⟩ := N.connected.exists_isPath u v
  let : Nonempty (N.skeleton.Path u v) := ⟨⟨p, hp⟩⟩
  obtain ⟨r, hr⟩ := Finite.exists_min (fun w : N.skeleton.Path u v => N.walkLength w.val)
  refine ⟨r, fun q => (hr q.toPath).trans ?_⟩
  exact (q.edges_bypass_sublist_edges.map N.stepLength).sum_le_sum (N.weights_nonneg q)

def shortestPath (u v : V) : N.skeleton.Path u v := (N.exists_shortestPath u v).choose

/-- Minimum weighted path length in this particular network. -/
def dist (u v : V) : ℝ := N.walkLength (N.shortestPath u v).val

theorem dist_le_walkLength (p : N.skeleton.Walk x y) : N.dist x y ≤ N.walkLength p :=
  (N.exists_shortestPath x y).choose_spec p

theorem dist_le_length (e : E) : N.dist (N.left e) (N.right e) ≤ N.length e := by
  have h : N.dist (N.left e) (N.right e) ≤ N.stepLength (N.ends e) := by
    simpa [walkLength, SimpleGraph.Adj.toWalk, ends] using
      N.dist_le_walkLength (N.adj_ends e).toWalk
  exact h.trans ((N.stepLength_spec (N.bundle_nonempty (N.adj_ends e))).2 e
    ((N.mem_bundle_iff _ _).mpr rfl))

theorem dist_nonneg (u v : V) : 0 ≤ N.dist u v := N.walkLength_nonneg _

theorem dist_pos (hne : x ≠ y) : 0 < N.dist x y := N.walkLength_pos _ hne

@[simp] theorem dist_self (u : V) : N.dist u u = 0 := by
  apply le_antisymm _ (N.dist_nonneg _ _)
  simpa [walkLength] using N.dist_le_walkLength (.nil : N.skeleton.Walk u u)

@[simp] theorem dist_eq_zero_iff : N.dist x y = 0 ↔ x = y := by
  constructor
  · exact fun h => Classical.byContradiction fun hne => (N.dist_pos hne).ne' h
  · rintro rfl
    exact N.dist_self _

private theorem dist_le_reverse (u v : V) : N.dist u v ≤ N.dist v u := by
  simpa only [dist, walkLength, SimpleGraph.Walk.edges_reverse, List.map_reverse,
    List.sum_reverse] using N.dist_le_walkLength (N.shortestPath v u).val.reverse

theorem dist_comm (u v : V) : N.dist u v = N.dist v u :=
  le_antisymm (N.dist_le_reverse u v) (N.dist_le_reverse v u)

theorem dist_triangle (u v w : V) : N.dist u w ≤ N.dist u v + N.dist v w := by
  simpa only [dist, walkLength, SimpleGraph.Walk.edges_append, List.map_append,
    List.sum_append] using N.dist_le_walkLength
      ((N.shortestPath u v).val.append (N.shortestPath v w).val)

/-- Opt in locally to avoid a global instance depending on a choice of network. -/
@[instance_reducible] def metricSpace : MetricSpace V where
  dist := N.dist
  dist_self := N.dist_self
  dist_comm := N.dist_comm
  dist_triangle := N.dist_triangle
  eq_of_dist_eq_zero := N.dist_eq_zero_iff.mp

end

#print axioms coe_boundary
#print axioms boundary_nonempty
#print axioms stepLength_spec
#print axioms exists_shortestPath
#print axioms dist_le_length
#print axioms dist_triangle
#print axioms metricSpace

end Network
end NATG
