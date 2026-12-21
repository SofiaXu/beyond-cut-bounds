import NetworkArithmeticTensorGeometry.Protocol.TreeOrder

/-!
# Exact fixed-length distribution on a tree with parallel links

In each direction of each cheapest representative, send a single jointly
encoded tuple of all required labels. The local rules take a label either from
the sender's own input or from a strictly earlier incoming message. The ideal
transcript used in the proof is a witness to consistency, and is unavailable
to the local rules.
-/

noncomputable section
open scoped Classical

namespace NATG.Distribution

variable {V E J : Type} [Fintype V] [Fintype E] [Fintype J] [DecidableEq V]
variable (D : Distribution V J) (N : Network V E) (k : ℕ)

/-- Serializing the events suffices for a minimum-price protocol. -/
def treeSchedule : Schedule N N.eventCount where
  edge i := (N.arcOrder i).1
  forward i := (N.arcOrder i).2
  bits i := D.required k (N.senderSide i)
  slot := id
  ordered := monotone_id
  separate _ _ h _ _ := h

theorem treeSchedule_cost [DecidableEq E] :
    (D.treeSchedule N k).cost = D.blockCost N k := by
  rw [Schedule.cost_eq_events]
  let fee := fun a : N.Arc => N.price a.1 * (D.required k (N.shore a) : ℝ)
  change (∑ i, fee (N.arcOrder i)) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, fee, Network.shore, Bool.false_eq_true, ite_false, ite_true, ← mul_add]
  exact (Finset.sum_subtype N.representatives (by simp)
    (fun e => N.price e * ((D.required k (N.cuts e) : ℝ) + D.required k (N.cuts e)ᶜ))).symm

/-- A fixed-length encoder. Unused binary words are permitted. -/
def pack (i : Fin N.eventCount) :
    D.Payload k (N.senderSide i) ↪ (D.treeSchedule N k).Word i :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [D.card_payload, Fintype.card_fin]
    exact Nat.le_pow_clog (by decide : 1 < 2) _))

/-- A label can be recovered locally by this point in the schedule. -/
def Available (v : V) (j : J) (allow : Fin N.eventCount → Prop) : Prop :=
  D.source j = v ∨ ∃ i, N.destination (N.arcOrder i) = v ∧ allow i ∧ j ∈ D.needed (N.senderSide i)

theorem available_send (ht : N.skeleton.IsTree) {v : V} {t : Fin N.eventCount}
    (hs : N.origin (N.arcOrder t) = v) (j : ↥(D.needed (N.senderSide t))) :
    D.Available N v j (· < t) := by
  by_cases h : D.source j = v
  · exact Or.inl h
  obtain ⟨i, hiv, hi⟩ := N.incoming_event ht h
  obtain ⟨htj, w, hw, hwt⟩ := D.mem_needed.mp j.property
  obtain ⟨hlt, hsub⟩ := N.relay_order ht (hiv.trans hs.symm) hi htj
  exact Or.inr ⟨i, hiv, hlt, D.mem_needed.mpr ⟨hi, w, hw, fun hwi => hwt (hsub hwi)⟩⟩

theorem available_read (ht : N.skeleton.IsTree) {v : V} {j : J} (hv : v ∈ D.support j) :
    D.Available N v j (fun _ => True) := by
  by_cases h : D.source j = v
  · exact Or.inl h
  obtain ⟨i, hiv, hi⟩ := N.incoming_event ht h
  have hv' : v ∉ N.senderSide i := hiv ▸ N.destination_notMem_shore ht (N.arcOrder i)
  exact Or.inr ⟨i, hiv, trivial, D.mem_needed.mpr ⟨hi, v, hv, hv'⟩⟩

/-- Look up a single symbol. The domain of messages enforces locality and time. -/
def lookup {v : V} {j : J} {allow : Fin N.eventCount → Prop}
    (x : D.Input k v)
    (inbox : ∀ i, N.destination (N.arcOrder i) = v → allow i → (D.treeSchedule N k).Word i)
    (h : D.Available N v j allow) : Fin (D.dim j ^ k) :=
  if hs : D.source j = v then x j hs
  else
    let inc := h.resolve_left hs
    Function.invFun (D.pack N k inc.choose)
      (inbox inc.choose inc.choose_spec.1 inc.choose_spec.2.1) ⟨j, inc.choose_spec.2.2⟩

def treeProtocol (ht : N.skeleton.IsTree) :
    Protocol (D.treeSchedule N k) (D.Input k) (D.Output k) where
  rule _ := {
    send := fun i hi x hist =>
      D.pack N k i (fun j => D.lookup N k x hist (D.available_send N ht hi j))
    read := fun x inbox _ hj =>
      D.lookup N k x (fun i hi _ => inbox i hi) (D.available_read N ht hj)
  }

def idealTrace (x : ∀ v, D.Input k v) : (D.treeSchedule N k).Transcript :=
  fun i => D.pack N k i (fun j => x (D.source j) j rfl)

theorem lookup_ideal {v : V} {j : J} {allow : Fin N.eventCount → Prop}
    (x : ∀ w, D.Input k w) (h : D.Available N v j allow) :
    D.lookup N k (x v) (fun i _ _ => D.idealTrace N k x i) h = x (D.source j) j rfl := by
  unfold lookup
  split
  · subst v
    rfl
  · rename_i hs
    let inc := h.resolve_left hs
    exact congrFun (Function.leftInverse_invFun (D.pack N k inc.choose).injective
      (fun t => x (D.source t) t rfl)) ⟨j, inc.choose_spec.2.2⟩

theorem treeProtocol_trace (ht : N.skeleton.IsTree) (x : ∀ v, D.Input k v) :
    D.idealTrace N k x = (D.treeProtocol N k ht).transcript x := by
  apply ((D.treeProtocol N k ht).consistent_iff x _).mp
  intro i
  unfold idealTrace treeProtocol
  apply congrArg (D.pack N k i)
  funext j
  exact (D.lookup_ideal N k x (D.available_send N ht (t := i) rfl j)).symm

theorem treeProtocol_correct (ht : N.skeleton.IsTree) :
    (D.treeProtocol N k ht).compute = D.deliver k := by
  funext x v j hj
  unfold Protocol.compute
  rw [← D.treeProtocol_trace N k ht x]
  exact D.lookup_ideal N k x (D.available_read N ht hj)

/-- Achievable prices across all finite deterministic schedules and local rules. -/
def protocolCosts [DecidableEq E] : Set ℝ :=
  {c | ∃ (n : ℕ) (S : Schedule N n) (P : Protocol S (D.Input k) (D.Output k)),
    P.compute = D.deliver k ∧ S.cost = c}

/-- Optimality includes interaction and arbitrary deterministic local coding. -/
theorem exact_blockCost [DecidableEq E] (ht : N.skeleton.IsTree) :
    IsLeast (D.protocolCosts N k) (D.blockCost N k) := by
  refine ⟨⟨_, _, D.treeProtocol N k ht, D.treeProtocol_correct N k ht, D.treeSchedule_cost N k⟩, ?_⟩
  rintro _ ⟨_, _, P, hP, rfl⟩
  exact D.blockCost_le ht P hP

/-- The schedule can be run at the given positive directional line rates.
Its duration is an upper bound for the price-optimal protocols. -/
theorem treeSchedule_timing :
    let S := D.treeSchedule N k
    S.Timing (fun i => (S.bits i : ℝ) / N.rate (S.edge i) (S.forward i)) := by
  intro S
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (N.rate_pos _ _).le, fun i => ?_⟩
  exact le_of_eq (div_mul_cancel₀ _ (N.rate_pos _ _).ne').symm

open Filter Topology in
/-- The asymptotic optimal physical price per copy equals the algebraic price. -/
theorem protocolCosts_limit [DecidableEq E] (ht : N.skeleton.IsTree) :
    Tendsto (fun m : ℕ => sInf (D.protocolCosts N m) / m) atTop
      (𝓝 (N.routingCost D.toSharedFamily)) := by
  simp_rw [fun m => (D.exact_blockCost N m ht).csInf_eq]
  exact D.blockCost_limit ht

#print axioms treeSchedule_cost
#print axioms treeSchedule_timing
#print axioms treeProtocol_trace
#print axioms treeProtocol_correct
#print axioms exact_blockCost
#print axioms protocolCosts_limit

end NATG.Distribution
