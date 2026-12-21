import NetworkArithmeticTensorGeometry.Protocol.TreePrice
import Mathlib.Data.Fin.Tuple.Sort

/-!
# An order for the directed edges of a tree

Choose one cheapest physical link per bundle. For each directed use, consider
the component of its sender after deleting that bundle. Sorting by the number
of sites in the component ensures that data can always reach a relay before
the relay must forward it.
-/

noncomputable section
open scoped Classical

namespace NATG.Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (N : Network V E)

abbrev Arc := ↥N.representatives × Bool

def origin (a : N.Arc) := if a.2 then N.left a.1 else N.right a.1

def destination (a : N.Arc) := if a.2 then N.right a.1 else N.left a.1

def shore (a : N.Arc) := if a.2 then N.cuts a.1 else (N.cuts a.1)ᶜ

theorem origin_mem_shore (ht : N.skeleton.IsTree) (a : N.Arc) : N.origin a ∈ N.shore a := by
  rcases a with ⟨e, _ | _⟩ <;> simp [origin, shore, N.right_notMem_cuts ht]

theorem destination_notMem_shore (ht : N.skeleton.IsTree) (a : N.Arc) :
    N.destination a ∉ N.shore a := by
  rcases a with ⟨e, _ | _⟩ <;> simp [destination, shore, N.right_notMem_cuts ht]

theorem edge_iff_shore (ht : N.skeleton.IsTree) (a : N.Arc) {u v : V}
    (p : N.skeleton.Walk u v) (hp : p.IsTrail) :
    N.ends a.1 ∈ p.edges ↔ ¬ (u ∈ N.shore a ↔ v ∈ N.shore a) := by
  rw [N.mem_edges_iff_separated ht _ p hp]
  rcases a with ⟨e, _ | _⟩ <;> simp [shore]
  tauto

/-- The first edge on the path from a receiver to the source, used in reverse. -/
theorem incoming (ht : N.skeleton.IsTree) {u v : V} (hne : u ≠ v) :
    ∃ a : N.Arc, N.destination a = v ∧ u ∈ N.shore a := by
  obtain ⟨p, hp⟩ := N.connected.exists_isPath v u
  cases p with
  | nil => exact (hne rfl).elim
  | @cons v z u hadj q =>
    obtain ⟨e, he⟩ := N.skeleton_adj_iff.mp hadj
    let f : ↥N.representatives := ⟨N.cheapest e, N.rep_mem e⟩
    have hf : N.ends f = s(v, z) := (N.ends_cheapest e).trans he
    have hd : ∃ a : N.Arc, N.destination a = v ∧ N.ends a.1 = s(v, z) := by
      rcases Sym2.eq_iff.mp hf with ⟨h, _⟩ | ⟨_, h⟩
      · exact ⟨(f, false), h, hf⟩
      · exact ⟨(f, true), h, hf⟩
    obtain ⟨a, hav, ha⟩ := hd
    refine ⟨a, hav, ?_⟩
    have hsep := (N.edge_iff_shore ht a _ hp.isTrail).mp (by
      rw [ha]
      change s(v, z) ∈ s(v, z) :: q.edges
      exact List.mem_cons_self)
    have hv : v ∉ N.shore a := hav ▸ N.destination_notMem_shore ht a
    exact Classical.byContradiction fun hu => hsep (iff_of_false hv hu)

/-- Consecutive transmissions carrying the same source data have strictly
nested sender components. -/
theorem shore_ssubset (ht : N.skeleton.IsTree) {a b : N.Arc}
    (hrelay : N.destination a = N.origin b) {u : V}
    (ha : u ∈ N.shore a) (hb : u ∈ N.shore b) : N.shore a ⊂ N.shore b := by
  refine ⟨?_, fun h => N.destination_notMem_shore ht a (hrelay ▸ h (N.origin_mem_shore ht b))⟩
  intro x hx
  by_contra hxb
  obtain ⟨p, hp⟩ := N.connected.exists_isPath u x
  have hmem := (N.edge_iff_shore ht b p hp.isTrail).mpr (fun h => hxb (h.mp hb))
  have hrelay' : N.destination a ∈ p.support := by
    rw [hrelay]
    unfold origin
    split
    · exact p.fst_mem_support_of_mem_edges hmem
    · exact p.snd_mem_support_of_mem_edges hmem
  have hpre := (N.edge_iff_shore ht a _ (hp.isTrail.takeUntil hrelay')).mpr
    (fun h => N.destination_notMem_shore ht a (h.mp ha))
  exact (N.edge_iff_shore ht a p hp.isTrail).mp (p.edges_takeUntil_subset_edges hrelay' hpre)
    (iff_of_true ha hx)

abbrev eventCount := Fintype.card N.Arc

/-- Ties between equal-sized components can be resolved arbitrarily. -/
def arcOrder : Fin N.eventCount ≃ N.Arc :=
  let e := (Fintype.equivFin N.Arc).symm
  (Tuple.sort (fun i => (N.shore (e i)).card)).trans e

abbrev senderSide (i : Fin N.eventCount) := N.shore (N.arcOrder i)

theorem senderSide_mono : Monotone (fun i => (N.senderSide i).card) :=
  Tuple.monotone_sort (fun i => (N.shore ((Fintype.equivFin N.Arc).symm i)).card)

theorem incoming_event (ht : N.skeleton.IsTree) {u v : V} (hne : u ≠ v) :
    ∃ i, N.destination (N.arcOrder i) = v ∧ u ∈ N.senderSide i := by
  obtain ⟨a, hav, hau⟩ := N.incoming ht hne
  refine ⟨N.arcOrder.symm a, ?_⟩
  simpa only [senderSide, Equiv.apply_symm_apply] using And.intro hav hau

theorem relay_order (ht : N.skeleton.IsTree) {i j : Fin N.eventCount}
    (hrelay : N.destination (N.arcOrder i) = N.origin (N.arcOrder j)) {u : V}
    (hi : u ∈ N.senderSide i) (hj : u ∈ N.senderSide j) :
    i < j ∧ N.senderSide i ⊆ N.senderSide j := by
  have h := N.shore_ssubset ht hrelay hi hj
  exact ⟨lt_of_not_ge fun hle => (Finset.card_lt_card h).not_ge (N.senderSide_mono hle), h.1⟩

#print axioms incoming_event
#print axioms relay_order

end NATG.Network
