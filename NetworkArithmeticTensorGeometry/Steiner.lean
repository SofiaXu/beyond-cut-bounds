import NetworkArithmeticTensorGeometry.Tree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Steiner diversity

Terminals may be joined through any vertices. Summing over the chosen edge IDs
charges a link once, irrespective of how many terminal pairs use it.
-/

namespace NATG

variable {V E : Type}

/-- The diversity axioms allowing different vertices at zero distance. -/
structure IsPseudoDiversity [DecidableEq V] (δ : Finset V → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ δ A
  zero_of_small : ∀ A, A.card ≤ 1 → δ A = 0
  mono : Monotone δ
  triangle : ∀ A B C, B.Nonempty → δ (A ∪ C) ≤ δ (A ∪ B) + δ (B ∪ C)

/-- Zero cost characterizes the empty set and singletons. -/
structure IsDiversity [DecidableEq V] (δ : Finset V → ℝ) : Prop
    extends IsPseudoDiversity δ where
  small_of_zero : ∀ A, δ A = 0 → A.card ≤ 1

namespace Network

open SimpleGraph
noncomputable section
variable [Fintype V] [Fintype E] [DecidableEq V] (N : Network V E)

/-- Paths may use relay sites outside the terminal set. -/
def Connects (A : Finset V) (L : Finset E) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, (N.selected L).Reachable u v

theorem selected_mono : Monotone N.selected := by
  intro L M h u v huv
  obtain ⟨e, he, he'⟩ := (N.selected_adj_iff L).mp huv
  exact (N.selected_adj_iff M).mpr ⟨e, h he, he'⟩

theorem connects_univ (A : Finset V) : N.Connects A Finset.univ := by
  intro x _ y _
  rw [N.selected_univ]
  exact N.connected x y

theorem connects_pair (L : Finset E) (u v : V) :
    N.Connects {u, v} L ↔ (N.selected L).Reachable u v := by
  refine ⟨fun h => h u (by simp) v (by simp), ?_⟩
  intro huv x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact .rfl
  · exact huv
  · exact huv.symm
  · exact .rfl

theorem exists_steiner (w : E → ℝ) (A : Finset V) :
    ∃ L, N.Connects A L ∧ ∀ M, N.Connects A M → ∑ e ∈ L, w e ≤ ∑ e ∈ M, w e := by
  let : Nonempty {L // N.Connects A L} := ⟨⟨_, N.connects_univ A⟩⟩
  obtain ⟨L, hL⟩ := Finite.exists_min (fun L : {L // N.Connects A L} => ∑ e ∈ L.val, w e)
  exact ⟨L.val, L.property, fun M hM => hL ⟨M, hM⟩⟩

/-- A minimizer exists over the finite family of all connecting edge sets. -/
def steinerLinks (w : E → ℝ) (A : Finset V) := (N.exists_steiner w A).choose

def steiner (w : E → ℝ) (A : Finset V) : ℝ := ∑ e ∈ N.steinerLinks w A, w e

theorem connects_steinerLinks (w : E → ℝ) (A : Finset V) :
    N.Connects A (N.steinerLinks w A) :=
  (N.exists_steiner w A).choose_spec.1

theorem steiner_le (w : E → ℝ) {A : Finset V} {L : Finset E} (h : N.Connects A L) :
    N.steiner w A ≤ ∑ e ∈ L, w e :=
  (N.exists_steiner w A).choose_spec.2 L h

theorem steiner_mono (w : E → ℝ) : Monotone (N.steiner w) := by
  intro A B hab
  exact N.steiner_le w (L := N.steinerLinks w B)
    (fun u hu v hv => N.connects_steinerLinks w B u (hab hu) v (hab hv))

variable {w : E → ℝ}

theorem steiner_nonneg (hw : ∀ e, 0 ≤ w e) (A : Finset V) : 0 ≤ N.steiner w A :=
  Finset.sum_nonneg fun e _ => hw e

theorem steiner_zero_of_small (hw : ∀ e, 0 ≤ w e) (A : Finset V) (hA : A.card ≤ 1) :
    N.steiner w A = 0 := by
  have small : N.Connects A ∅ := by
    intro u hu v hv
    rw [Finset.card_le_one.mp hA u hu v hv]
  exact le_antisymm (by simpa using N.steiner_le w small) (N.steiner_nonneg hw A)

theorem steiner_triangle (hw : ∀ e, 0 ≤ w e) (A B C : Finset V) (hb : B.Nonempty) :
    N.steiner w (A ∪ C) ≤ N.steiner w (A ∪ B) + N.steiner w (B ∪ C) := by
  classical
  obtain ⟨b, h⟩ := hb
  let L := N.steinerLinks w (A ∪ B)
  let M := N.steinerLinks w (B ∪ C)
  have hub : ∀ x ∈ A ∪ C, (N.selected (L ∪ M)).Reachable b x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (N.connects_steinerLinks w (A ∪ B) b (Finset.mem_union_right _ h) x
        (Finset.mem_union_left _ hx)).mono (N.selected_mono Finset.subset_union_left)
    · exact (N.connects_steinerLinks w (B ∪ C) b (Finset.mem_union_left _ h) x
        (Finset.mem_union_right _ hx)).mono (N.selected_mono Finset.subset_union_right)
  have joins : N.Connects (A ∪ C) (L ∪ M) :=
    fun x hx y hy => (hub x hx).symm.trans (hub y hy)
  refine (N.steiner_le w joins).trans ?_
  have hi : 0 ≤ ∑ e ∈ L ∩ M, w e := Finset.sum_nonneg (fun e _ => hw e)
  exact (le_add_of_nonneg_right hi).trans_eq Finset.sum_union_inter

theorem steiner_isPseudoDiversity (hw : ∀ e, 0 ≤ w e) : IsPseudoDiversity (N.steiner w) :=
  ⟨N.steiner_nonneg hw, N.steiner_zero_of_small hw, N.steiner_mono w, N.steiner_triangle hw⟩

/-- The simple-tree optimum charges exactly the links separating the terminals. -/
theorem steiner_eq_route (ht : N.IsTree) (hw : ∀ e, 0 ≤ w e) (A : Finset V) :
    N.steiner w A = ∑ e ∈ N.route A, w e := by
  refine le_antisymm (N.steiner_le w ((N.connects_iff_route_subset ht A _).mpr le_rfl)) ?_
  have sub := (N.connects_iff_route_subset ht A _).mp (N.connects_steinerLinks w A)
  exact Finset.sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => hw e)

private theorem steiner_pair_adj {x y : V} (h : N.skeleton.Adj x y) :
    N.steiner N.length {x, y} ≤ N.stepLength s(x, y) := by
  obtain ⟨e, he, he'⟩ := (N.stepLength_spec (N.bundle_nonempty h)).1
  have hadj : (N.selected {e}).Adj x y :=
    (N.selected_adj_iff _).mpr ⟨e, by simp, (N.mem_bundle_iff _ _).mp he⟩
  rw [he']
  simpa using N.steiner_le N.length ((N.connects_pair _ _ _).mpr hadj.reachable)

theorem steiner_pair_le_walkLength {x y : V} (p : N.skeleton.Walk x y) :
    N.steiner N.length {x, y} ≤ N.walkLength p := by
  have hw := fun e => (N.length_pos e).le
  induction p with
  | nil =>
    rw [N.steiner_zero_of_small hw _ (by simp)]
    exact N.walkLength_nonneg _
  | @cons u v w h p ih =>
    have htri := N.steiner_triangle hw {u} {v} {w} (Finset.singleton_nonempty v)
    simp only [Finset.singleton_union] at htri
    simpa only [walkLength, Walk.edges_cons, List.map_cons, List.sum_cons] using
      htri.trans (add_le_add (N.steiner_pair_adj h) ih)

/-- Removing repeated vertices yields a path charging each unordered pair once.
At least one link of the subnetwork realizes each such pair. -/
theorem dist_le_link_sum {L : Finset E} {u v : V} (h : (N.selected L).Reachable u v) :
    N.dist u v ≤ ∑ e ∈ L, N.length e := by
  have sub : N.selected L ≤ N.skeleton := by
    rw [← N.selected_univ]
    exact N.selected_mono (Finset.subset_univ _)
  obtain ⟨p, hp⟩ := h.exists_isPath
  have edges : p.edges.toFinset ⊆ L.image N.ends := by
    intro a ha
    obtain ⟨x, y⟩ := a
    exact Finset.mem_image.mpr ((N.selected_adj_iff L).mp
      (p.adj_of_mem_edges (List.mem_toFinset.mp ha)))
  calc
    _ ≤ N.walkLength (p.mapLe sub) := N.dist_le_walkLength _
    _ = ∑ a ∈ p.edges.toFinset, N.stepLength a := by
      rw [walkLength, Walk.edges_mapLe_eq_edges, List.sum_toFinset _ hp.isTrail.edges_nodup]
    _ ≤ ∑ a ∈ L.image N.ends, N.stepLength a :=
      Finset.sum_le_sum_of_subset_of_nonneg edges (fun a _ _ => N.stepLength_nonneg a)
    _ ≤ ∑ e ∈ L, N.stepLength (N.ends e) :=
      Finset.sum_image_le_of_nonneg (fun a _ => N.stepLength_nonneg a)
    _ ≤ _ := Finset.sum_le_sum fun e _ =>
      (N.stepLength_spec (N.bundle_nonempty (N.adj_ends e))).2 e
        ((N.mem_bundle_iff _ _).mpr rfl)

/-- The two-site part of the Steiner diversity recovers shortest-path distance. -/
theorem steiner_pair (u v : V) : N.steiner N.length {u, v} = N.dist u v := by
  refine le_antisymm (N.steiner_pair_le_walkLength (N.shortestPath u v).val) ?_
  exact N.dist_le_link_sum ((N.connects_pair _ _ _).mp (N.connects_steinerLinks _ _))

theorem steiner_isDiversity : IsDiversity (N.steiner N.length) := by
  refine ⟨N.steiner_isPseudoDiversity (fun e => (N.length_pos e).le), ?_⟩
  intro A ha
  refine Finset.card_le_one.mpr ?_
  intro u hu v hv
  have sub : ({u, v} : Finset V) ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩
  apply N.dist_eq_zero_iff.mp
  apply le_antisymm _ (N.dist_nonneg u v)
  rw [← N.steiner_pair]
  exact (N.steiner_mono _ sub).trans_eq ha

#print axioms exists_steiner
#print axioms steiner_isPseudoDiversity
#print axioms steiner_eq_route
#print axioms steiner_pair
#print axioms steiner_isDiversity

end
end Network
end NATG
