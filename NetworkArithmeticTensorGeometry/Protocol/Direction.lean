import NetworkArithmeticTensorGeometry.ProtocolCost
import Mathlib.Data.Nat.Log

/-!
# Information leaving one side of a cut

Condition on all initial data outside a cut. The ordered list of messages sent
across it in the outward direction determines every outside output, even for
interactive protocols. This gives a one-way counting bound in physical bits.
-/

noncomputable section

namespace NATG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {N : Network V E} {n : ℕ}

/-- On a boundary edge, the direction from the specified shore to its complement. -/
def Network.outDir (N : Network V E) (A : Finset V) (e : E) : Bool :=
  decide (N.left e ∈ A)

namespace Schedule

variable (S : Schedule N n)

def outgoing (A : Finset V) : Finset (Fin n) :=
  Finset.univ.filter fun i => S.sender i ∈ A ∧ S.receiver i ∉ A

@[simp] theorem mem_outgoing {A : Finset V} {i : Fin n} :
    i ∈ S.outgoing A ↔ S.sender i ∈ A ∧ S.receiver i ∉ A := by simp [outgoing]

def outBits (A : Finset V) := ∑ i ∈ S.outgoing A, S.bits i

abbrev OutTrace (A : Finset V) := ∀ i : ↥(S.outgoing A), S.Word i.val

theorem card_outTrace (A : Finset V) : Fintype.card (S.OutTrace A) = 2 ^ S.outBits A := by
  rw [Fintype.card_pi]
  simp only [Word, Fintype.card_fin]
  rw [outBits, ← Finset.prod_pow_eq_pow_sum]
  exact (Finset.prod_subtype (S.outgoing A) (by simp) (fun i => 2 ^ S.bits i)).symm

variable [DecidableEq E]

theorem outBits_eq (A : Finset V) :
    S.outBits A = ∑ e ∈ N.boundary A, S.directedBits e (N.outDir A e) := by
  have h : Set.MapsTo S.edge (S.outgoing A) (N.boundary A) := by
    intro i hi
    obtain ⟨hs, hr⟩ := S.mem_outgoing.mp hi
    rw [Finset.mem_coe, N.mem_boundary_iff]
    cases hf : S.forward i <;> simp [sender, receiver, hf] at hs hr <;> tauto
  rw [outBits, ← Finset.sum_fiberwise_of_maps_to h S.bits]
  refine Finset.sum_congr rfl fun e he => ?_
  unfold directedBits
  congr 1
  ext i
  rw [Finset.mem_filter, S.mem_outgoing, S.mem_directed]
  by_cases he' : S.edge i = e
  · rw [N.mem_boundary_iff] at he
    cases hf : S.forward i <;>
      simp [sender, receiver, hf, he', Network.outDir] <;> tauto
  · simp [he']

/-- Only the bandwidths pointing out of the cut enter this inequality. -/
theorem outBits_time_bound {τ : Fin n → ℝ} (h : S.Timing τ) (A : Finset V) :
    (S.outBits A : ℝ) ≤ (∑ k, τ k) * ∑ e ∈ N.boundary A, N.rate e (N.outDir A e) := by
  rw [S.outBits_eq, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ =>
    (div_le_iff₀ (N.rate_pos e _)).mp (S.directed_time_bound h e _)

end Schedule

namespace Protocol

variable {S : Schedule N n} {X Y : V → Type} (P : Protocol S X Y)

def outTrace (A : Finset V) (x : ∀ v, X v) : S.OutTrace A := fun i => P.transcript x i.val

theorem compute_eq_of_trace (A : Finset V) (x y : ∀ v, X v)
    (hinput : ∀ v ∉ A, x v = y v) (htrace : P.outTrace A x = P.outTrace A y) :
    ∀ v ∉ A, P.compute x v = P.compute y v := by
  have hmsg : ∀ i, S.receiver i ∉ A → P.transcript x i = P.transcript y i := by
    intro i
    induction i using (measure fun j => (S.slot j).val).wf.induction with
    | _ i ih =>
      intro hrecv
      by_cases hi : S.sender i ∈ A
      · exact congrFun htrace ⟨i, S.mem_outgoing.mpr ⟨hi, hrecv⟩⟩
      rw [P.transcript_consistent x i, P.transcript_consistent y i, hinput _ hi]
      apply congrArg
      funext j hj hslot
      exact ih j hslot (by rw [hj]; exact hi)
  intro v hv
  unfold compute
  rw [hinput v hv]
  apply congrArg
  funext j hj
  exact hmsg j (by rw [hj]; exact hv)

/-- A family of inputs distinguishable by outside outputs requires distinct
outgoing traces. Only the varying input family must be finite. -/
theorem directional_bound (A : Finset V) {α : Type} [Fintype α] (enc : α → ∀ v, X v)
    (outside : ∀ a b, ∀ v ∉ A, enc a v = enc b v)
    (separates : ∀ a b, (∀ v ∉ A, P.compute (enc a) v = P.compute (enc b) v) → a = b) :
    Nat.clog 2 (Fintype.card α) ≤ S.outBits A := by
  have hinj : Function.Injective (fun a => P.outTrace A (enc a)) := fun a b h =>
    separates a b (P.compute_eq_of_trace A _ _ (outside a b) h)
  exact Nat.clog_le_of_le_pow
    ((Fintype.card_le_of_injective _ hinj).trans_eq (S.card_outTrace A))

end Protocol

#print axioms Protocol.compute_eq_of_trace
#print axioms Protocol.directional_bound
#print axioms Schedule.outBits_time_bound

end NATG
