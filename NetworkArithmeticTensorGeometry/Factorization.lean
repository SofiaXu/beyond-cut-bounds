import NetworkArithmeticTensorGeometry.Shared
import OAI.LinearAlgebra.SpectralBooks.MaskDiagonalPrice

/-! # Passing to restriction classes

This links the concrete array used to measure Frobenius errors to the
semiring product used for routing and evaluating spectral points. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks SiteTensor

namespace NATG.SharedFamily

variable {V J I : Type} [Fintype V] [Fintype J] (F : SharedFamily V J) (K : Type) [Field K]

def pull (e : I → J) : SharedFamily V I where
  support i := F.support (e i)
  occupied i := F.occupied (e i)
  dim i := F.dim (e i)
  positive i := F.positive (e i)

def agrees (x : ∀ v, F.Leg v) (j : J) : Prop :=
  ∃ a : Fin (F.dim j), ∀ v (h : v ∈ F.support j), x v j h = a

theorem coeff_agrees (x : ∀ v, F.Leg v) :
    (F.tensor K).coeff x = if ∀ j, F.agrees x j then 1 else 0 := by
  rw [F.coeff_eq]
  have equiv : (∃ a, x = F.term a) ↔ ∀ j, F.agrees x j := by
    constructor
    · rintro ⟨a, rfl⟩ j
      exact ⟨a j, fun _ _ => rfl⟩
    · intro h
      unfold agrees at h
      choose a ha using h
      exact ⟨a, funext fun v => funext fun j => funext fun hv => ha j v hv⟩
  simp only [equiv]

theorem ofRaw_pull [Fintype I] (e : I ≃ J) :
    ofRaw (F.tensor K) = ofRaw ((F.pull e).tensor K) := by
  apply ofRaw_eq_iff.mpr
  let E (v : V) : F.Leg v ≃ (F.pull e).Leg v :=
    (Equiv.piCongrLeft (fun j => MaskLeg (F.support j) (Fin (F.dim j)) v) e).symm
  apply Raw.reindex_equivalent E
  intro x
  erw [F.coeff_agrees, (F.pull e).coeff_agrees]
  have h : (∀ j, F.agrees x j) ↔
      ∀ i, (F.pull e).agrees (fun v => E v (x v)) i := e.forall_congr_right.symm
  simp only [h]
  rfl

variable [DecidableEq V] [Nonempty V]

omit [Nonempty V] in
private theorem option_split (G : SharedFamily V (Option I)) [Fintype I] :
    ofRaw (G.tensor K) =
      ofRaw (Raw.maskDiagonal K (G.support none) (Fin (G.dim none))) *
      ofRaw ((G.pull some).tensor K) := by
  rw [← ofRaw_mul, ofRaw_eq_iff]
  apply Raw.reindex_equivalent (fun v => Equiv.piOptionEquivProd
    (β := fun i => MaskLeg (G.support i) (Fin (G.dim i)) v))
  intro x
  change (G.tensor K).coeff x =
    (Raw.maskDiagonal K (G.support none) (Fin (G.dim none))).coeff (fun v => x v none) *
    ((G.pull some).tensor K).coeff (fun v i => x v (some i))
  obtain ⟨v,hv⟩ := G.occupied none
  erw [G.coeff_agrees, Raw.maskDiagonal_coeff_at _ hv, (G.pull some).coeff_agrees]
  have he : (∀ i, G.agrees x i) ↔
      (∀ u (hu : u ∈ G.support none), x u none hu = x v none hv) ∧
      (∀ i, (G.pull some).agrees (fun u i => x u (some i)) i) := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := h none
      exact ⟨fun u hu => (ha u hu).trans (ha v hv).symm, fun i => h (some i)⟩
    · rintro ⟨h1, h2⟩ (_ | i)
      · exact ⟨_, h1⟩
      · exact h2 i
  simp only [he, ite_and, ite_mul, one_mul, zero_mul]

/-- No site order is chosen in the resulting tensor class. -/
theorem ofRaw_tensor :
    ofRaw (F.tensor K) = ∏ j, ofRaw (Raw.maskDiagonal K (F.support j) (Fin (F.dim j))) := by
  revert F
  refine Fintype.induction_empty_option
    (P := fun L [Fintype L] => ∀ G : SharedFamily V L,
      ofRaw (G.tensor K) = ∏ j, ofRaw (Raw.maskDiagonal K (G.support j) (Fin (G.dim j))))
    ?_ ?_ ?_ J
  · intro α β _ e ih G
    let := Fintype.ofEquiv β e.symm
    rw [G.ofRaw_pull K e, ih]
    exact e.prod_comp (fun j => ofRaw (Raw.maskDiagonal K (G.support j) (Fin (G.dim j))))
  · intro G
    rw [Fintype.prod_empty, ← ofRaw_one.{0} (I := V) (K := K), ofRaw_eq_iff]
    apply Raw.reindex_equivalent (fun v => Equiv.ofUnique (G.Leg v) PUnit)
    intro x
    erw [G.coeff_agrees, ite_eq_left (by simp)]
    rfl
  · intro α _ ih G
    rw [Fintype.prod_option, option_split K G, ih]
    rfl

end NATG.SharedFamily
#print axioms NATG.SharedFamily.ofRaw_tensor
