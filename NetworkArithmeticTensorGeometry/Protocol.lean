import NetworkArithmeticTensorGeometry.Network
import NetworkArithmeticTensorGeometry.Shared

/-!
# Fixed-schedule deterministic communication

A slot can carry messages in parallel, including opposite directions of a link.
Only messages delivered in strictly earlier slots can affect a send. The protocol
has no access to input-dependent timing, message sizes, or link selection.

At each site the tensor leg consists of a local input paired with a local output.
The restriction matrix checks the outgoing messages and the output against the
site's local rules. Exactly one global transcript passes all send checks.
-/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks

namespace NATG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- The events of a schedule are numbered in chronological order. Empty slots are allowed.
Simultaneous transmissions on a directed link are grouped into one word. -/
structure Schedule (N : Network V E) (n : ℕ) where
  edge : Fin n → E
  forward : Fin n → Bool
  bits : Fin n → ℕ
  slot : Fin n → Fin n
  ordered : Monotone slot
  separate : ∀ i j, slot i = slot j → edge i = edge j → forward i = forward j → i = j

variable {N : Network V E} {n : ℕ}

namespace Schedule

variable (S : Schedule N n)

def sender (i : Fin n) : V :=
  if S.forward i then N.left (S.edge i) else N.right (S.edge i)

def receiver (i : Fin n) : V :=
  if S.forward i then N.right (S.edge i) else N.left (S.edge i)

theorem sender_ne_receiver (i : Fin n) : S.sender i ≠ S.receiver i := by
  unfold sender receiver
  split
  · exact N.distinct _
  · exact (N.distinct _).symm

/-- A word of precisely the scheduled bit length, including the unique empty word. -/
abbrev Word (i : Fin n) := Fin (2 ^ S.bits i)

/-- Each event is one independent wire of dimension equal to the message alphabet size. -/
def wires : SharedFamily V (Fin n) where
  support i := {S.sender i, S.receiver i}
  occupied _ := Finset.insert_nonempty _ _
  dim i := 2 ^ S.bits i
  positive _ := pow_pos (by decide) _

theorem sender_mem {v : V} {i : Fin n} (h : S.sender i = v) : v ∈ S.wires.support i := by
  simp [wires, h]

theorem receiver_mem {v : V} {i : Fin n} (h : S.receiver i = v) : v ∈ S.wires.support i := by
  simp [wires, h]

abbrev Transcript := ∀ i, S.Word i

abbrev Inbox (v : V) := ∀ j, S.receiver j = v → S.Word j

abbrev History (v : V) (i : Fin n) :=
  ∀ j, S.receiver j = v → S.slot j < S.slot i → S.Word j

/-- One site's deterministic local tables, with a causal domain built into the send maps. -/
structure Rules (v : V) (X Y : Type) where
  send : ∀ i, S.sender i = v → X → S.History v i → S.Word i
  read : X → S.Inbox v → Y

variable {S} {v : V} {I O : Type}

/-- The local rule checks only the messages on incident wires. -/
def Rules.accepts (r : S.Rules v I O) (z : I × O) (a : S.wires.Leg v) : Prop :=
  (∀ i (hi : S.sender i = v),
    a i (S.sender_mem hi) = r.send i hi z.1 (fun j hj _ => a j (S.receiver_mem hj))) ∧
  r.read z.1 (fun j hj => a j (S.receiver_mem hj)) = z.2

def Rules.table (r : S.Rules v I O) (K : Type) [Field K] (z : I × O) (a : S.wires.Leg v) : K :=
  if r.accepts z a then 1 else 0

end Schedule

/-- The execution model uses a separate local rule at each vertex. -/
structure Protocol (S : Schedule N n) (X Y : V → Type) where
  rule : ∀ v, S.Rules v (X v) (Y v)

namespace Protocol

variable {S : Schedule N n} {X Y : V → Type} (P : Protocol S X Y)

/-- Evaluate each event by well-founded recursion on its slot. -/
def transcript (x : ∀ v, X v) : S.Transcript :=
  (measure fun i => (S.slot i).val).wf.fix (C := S.Word)
    fun i prev => (P.rule (S.sender i)).send i rfl (x _) (fun j _ h => prev j h)

def Consistent (x : ∀ v, X v) (t : S.Transcript) : Prop :=
  ∀ i, t i = (P.rule (S.sender i)).send i rfl (x _) (fun j _ _ => t j)

theorem transcript_consistent (x : ∀ v, X v) : P.Consistent x (P.transcript x) := by
  intro i
  rw [transcript, WellFounded.fix_eq]

theorem consistent_iff (x : ∀ v, X v) (t : S.Transcript) :
    P.Consistent x t ↔ t = P.transcript x := by
  refine ⟨fun ht => ?_, fun h => h.symm ▸ P.transcript_consistent x⟩
  funext i
  induction i using (measure fun j => (S.slot j).val).wf.induction with
  | _ i ih =>
    rw [ht i, P.transcript_consistent x i]
    apply congrArg
    funext j _ h
    exact ih j h

theorem existsUnique_transcript (x : ∀ v, X v) : ∃! t, P.Consistent x t :=
  ⟨P.transcript x, P.transcript_consistent x, fun t => (P.consistent_iff x t).mp⟩

def compute (x : ∀ v, X v) (v : V) : Y v :=
  (P.rule v).read (x v) (fun j _ => P.transcript x j)

theorem accepts_iff (z : ∀ v, X v × Y v) (t : S.Transcript) :
    (∀ v, (P.rule v).accepts (z v) (S.wires.term t v)) ↔
      t = P.transcript (fun v => (z v).1) ∧ P.compute (fun v => (z v).1) = (fun v => (z v).2) := by
  constructor
  · intro h
    have ht := (P.consistent_iff (fun v => (z v).1) t).mp (fun i => (h _).1 i rfl)
    subst t
    exact ⟨rfl, funext fun v => (h v).2⟩
  · rintro ⟨rfl, h⟩ v
    refine ⟨?_, congrFun h v⟩
    rintro i rfl
    exact P.transcript_consistent _ i

variable [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (K : Type) [Field K]

/-- Indicator tensor of a task's graph. One leg holds both arguments local to that vertex. -/
def graphTensor (f : (∀ v, X v) → ∀ v, Y v) : SiteTensor.Raw.{0} V K where
  Leg v := X v × Y v
  finiteLeg _ := inferInstance
  coeff z := if f (fun v => (z v).1) = (fun v => (z v).2) then 1 else 0

/-- Expanding the wire product, exactly the executed transcript can contribute. -/
theorem contraction (z : ∀ v, X v × Y v) :
    (graphTensor K P.compute).coeff z =
      ∑ t : S.Transcript, ∏ v, (P.rule v).table K (z v) (S.wires.term t v) := by
  simp only [Schedule.Rules.table, Fintype.prod_boole, P.accepts_iff]
  rw [Finset.sum_eq_single (P.transcript (fun v => (z v).1))]
  · simp [graphTensor]
  · intro t _ hne
    simp [hne]
  · simp

/-- A protocol gives a restriction of one joint resource, over any field. -/
theorem graph_restricts :
    (graphTensor K P.compute).Restricts (S.wires.tensor K) := by
  have h : (S.wires.tensor K).coeff = Crossing.basisTensor (F := K) S.wires.term := by
    unfold SharedFamily.tensor
    dsimp only
    congr 1
    exact Subsingleton.elim _ _
  unfold SiteTensor.Raw.Restricts
  rw [h]
  exact (@Crossing.restriction_basisTensor_iff V _ K _ S.wires.Leg
    (fun v => X v × Y v) S.wires.finiteLeg S.wires.Assignment _
    S.wires.term (graphTensor K P.compute).coeff).mpr
      ⟨fun v => (P.rule v).table K, P.contraction K⟩

omit [DecidableEq V] in
theorem graph_injective {f g : (∀ v, X v) → ∀ v, Y v}
    (he : ∀ z : ∀ v, X v × Y v, (graphTensor K f).coeff z = (graphTensor K g).coeff z) :
    f = g := by
  funext x
  have h := he (fun v => (x v, f x v))
  change (if f x = f x then (1 : K) else 0) = (if g x = f x then 1 else 0) at h
  by_contra hne
  simp [Ne.symm hne] at h

/-- A converse with a local, checkable condition on the shape of each matrix.
There is no claim that an arbitrary field-valued restriction is executable. -/
theorem realizable_iff_causal_tables (S : Schedule N n) (f : (∀ v, X v) → ∀ v, Y v) :
    (∃ P : Protocol S X Y, P.compute = f) ↔
    ∃ M : ∀ v, X v × Y v → S.wires.Leg v → K,
      (∀ v, ∃ r : S.Rules v (X v) (Y v), M v = r.table K) ∧
      ∀ z, (graphTensor K f).coeff z =
        ∑ t : S.Transcript, ∏ v, M v (z v) (S.wires.term t v) := by
  constructor
  · rintro ⟨Q, rfl⟩
    exact ⟨fun v => (Q.rule v).table K, fun v => ⟨Q.rule v, rfl⟩, Q.contraction K⟩
  · rintro ⟨M, hM, h⟩
    choose r hr using hM
    let Q : Protocol S X Y := ⟨r⟩
    refine ⟨Q, graph_injective K ?_⟩
    intro z
    rw [Q.contraction K z, h z]
    simp only [hr, Q]

#print axioms existsUnique_transcript
#print axioms graph_restricts
#print axioms realizable_iff_causal_tables

end Protocol
end NATG
