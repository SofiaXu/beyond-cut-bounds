import NetworkArithmeticTensorGeometry.Steiner
import OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice

/-! # Sharing a label via a connected set of links

Start at one terminal and append an unused link from the current set to a new
vertex. The tensor map at the old endpoint equates the incoming labels.
Maximality gives a set containing every terminal. Restricting away relay sites
and ignoring unused wires leaves the requested diagonal.
-/

namespace NATG.Network

open OAI.LinearAlgebra.SpectralBooks SiteTensor

private theorem mem_of_reachable {V : Type} {G : SimpleGraph V} {S : Finset V}
    (closed : ∀ {u v}, u ∈ S → G.Adj u v → v ∈ S)
    {x y : V} (h : G.Reachable x y) : x ∈ S → y ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hu => ih (closed hu h)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (N : Network V E)
variable [Nonempty V] (K α : Type) [Field K] [Fintype α] [Nonempty α]

/-- A wire not used by the construction can be contracted onto a unit coefficient. -/
theorem wires_mono {M L : Finset E} (h : M ⊆ L) :
    (∏ e ∈ M, ofRaw (Raw.maskDiagonal K {N.left e, N.right e} α)) ≤
      ∏ e ∈ L, ofRaw (Raw.maskDiagonal K {N.left e, N.right e} α) := by
  classical
  let wire := fun e => ofRaw (Raw.maskDiagonal K {N.left e, N.right e} α)
  have h1 : (1 : TensorClass.{0} V K) ≤ ∏ e ∈ L \ M, wire e := by
    refine one_le_of_ne_zero (Finset.prod_ne_zero_iff.mpr ?_)
    intro e _
    exact (ofRaw_eq_zero_iff _).not.mpr
      (Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty _ _) α)
  calc
    _ = 1 * ∏ e ∈ M, wire e := (one_mul _).symm
    _ ≤ (∏ e ∈ L \ M, wire e) * ∏ e ∈ M, wire e := SiteTensor.mul_mono h1 le_rfl
    _ = _ := Finset.prod_sdiff h

/-- Any physical subnetwork connecting the occupied sites supplies one copy of
the label per selected edge. No acyclicity or optimality assumption is needed. -/
theorem maskDiagonal_le_wires {A : Finset V} {L : Finset E} (ha : A.Nonempty)
    (hc : N.Connects A L) :
    ofRaw (Raw.maskDiagonal K A α) ≤
      ∏ e ∈ L, ofRaw (Raw.maskDiagonal K {N.left e, N.right e} α) := by
  classical
  obtain ⟨x, hx⟩ := ha
  let endsSet := fun e => ({N.left e, N.right e} : Finset V)
  let diag := fun S : Finset V => ofRaw (Raw.maskDiagonal K S α)
  let feasible := fun S : Finset V => x ∈ S ∧ ∃ M ⊆ L,
    (∀ f ∈ M, endsSet f ⊆ S) ∧ diag S ≤ ∏ f ∈ M, diag (endsSet f)
  have init : feasible {x} := by
    refine ⟨by simp, ∅, Finset.empty_subset _, by simp, ?_⟩
    simp [diag, ofRaw_maskDiagonal_singleton]
  let : Nonempty {S // feasible S} := ⟨⟨_, init⟩⟩
  obtain ⟨⟨S, hs, M, hm, hin, hdiag⟩, hmax⟩ :=
    Finite.exists_max (fun S : {S // feasible S} => S.val.card)
  have closed : ∀ {u v}, u ∈ S → (N.selected L).Adj u v → v ∈ S := by
    intro u v hu hadj
    obtain ⟨e, he, hp⟩ := (N.selected_adj_iff L).mp hadj
    have huv : u ∈ endsSet e ∧ v ∈ endsSet e := by
      rcases Sym2.eq_iff.mp hp with h | h <;> simp [endsSet, h.1, h.2]
    by_contra hv
    have hnew : e ∉ M := fun h => hv (hin e h huv.2)
    have grow : feasible (S ∪ endsSet e) := by
      refine ⟨Finset.mem_union_left _ hs, insert e M, Finset.insert_subset_iff.mpr ⟨he, hm⟩,
        ?_, ?_⟩
      · intro f hf
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact Finset.subset_union_right
        exact (hin f hf).trans Finset.subset_union_left
      · rw [Finset.prod_insert hnew, mul_comm]
        have hjoin : diag (S ∪ endsSet e) ≤ diag S * diag (endsSet e) :=
          Raw.maskDiagonal_union_restricts_mul S (endsSet e)
            ⟨u, Finset.mem_inter.mpr ⟨hu, huv.1⟩⟩ α
        exact hjoin.trans (SiteTensor.mul_mono hdiag le_rfl)
    have strict : S ⊂ S ∪ endsSet e := (Finset.ssubset_iff_of_subset
      Finset.subset_union_left).mpr ⟨v, Finset.mem_union_right _ huv.2, hv⟩
    exact (Finset.card_lt_card strict).not_ge (hmax ⟨_, grow⟩)
  have sub : A ⊆ S := fun y hy => mem_of_reachable closed (hc x hx y hy) hs
  have trim : diag A ≤ diag S := Raw.maskDiagonal_restricts_of_subset sub α
  exact trim.trans (hdiag.trans (N.wires_mono K α hm))

#print axioms wires_mono
#print axioms maskDiagonal_le_wires

end NATG.Network
