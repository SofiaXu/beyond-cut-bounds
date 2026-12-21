import NetworkArithmeticTensorGeometry.ProtocolCost

/-!
# Causal influence and elapsed time

If changing only one input changes a remote output, some chain of changed
messages connects the two sites. Its successive events occupy strictly
increasing slots, even on full-duplex links. This yields a time bound without
any relation between network distances and bandwidths. A separate corollary
uses the shortest-path metric under an explicit length comparison.
-/

noncomputable section

namespace NATG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {N : Network V E} {n : ℕ} {S : Schedule N n}

namespace Schedule

/-- Events are stored last first, so that the last transmission can be
removed without reindexing the rest of the chain. -/
inductive EventPath (S : Schedule N n) (u : V) : V → List (Fin n) → Prop
  | nil : EventPath S u u []
  | step (i : Fin n) {p : List (Fin n)}
      (prev : EventPath S u (S.sender i) p)
      (earlier : ∀ j ∈ p, S.slot j < S.slot i) :
      EventPath S u (S.receiver i) (i :: p)

namespace EventPath

variable {u v : V} {p : List (Fin n)}

theorem before {i : Fin n} (h : S.EventPath u v (i :: p)) :
    ∀ j ∈ p, S.slot j < S.slot i := by
  cases h with
  | step _ _ earlier => exact earlier

theorem slot_injOn (h : S.EventPath u v p) :
    Set.InjOn S.slot p.toFinset := by
  induction h with
  | nil => simp
  | step i _ earlier ih =>
    intro a ha b hb hab
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact ((earlier _ hb).ne hab.symm).elim
    · exact ((earlier _ ha).ne hab).elim
    · exact ih (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) hab

/-- Sum a bound on potential differences in the actual transmission
directions. The potential need not arise from a symmetric metric. -/
theorem potential_le (h : S.EventPath u v p) (φ : V → ℝ)
    (hφ : ∀ i, φ (S.receiver i) ≤ φ (S.sender i) + 1 / N.rate (S.edge i) (S.forward i))
    (hpos : ∀ i ∈ p, 0 < S.bits i) :
    φ v ≤ φ u + ∑ i ∈ p.toFinset, (S.bits i : ℝ) / N.rate (S.edge i) (S.forward i) := by
  induction h with
  | nil => simp
  | @step i p _ earlier ih =>
    have hnot : i ∉ p.toFinset := fun hi =>
      (lt_irrefl _ (earlier i (List.mem_toFinset.mp hi)))
    have hbit : (1 : ℝ) ≤ S.bits i := Nat.one_le_cast.mpr (hpos i List.mem_cons_self)
    rw [List.toFinset_cons, Finset.sum_insert hnot, add_comm (_ / _), ← add_assoc]
    exact (hφ i).trans (add_le_add (ih (fun j hj => hpos j (List.mem_cons_of_mem _ hj)))
      (div_le_div_of_nonneg_right hbit (N.rate_pos _ _).le))

end EventPath
end Schedule

namespace Protocol

variable {X Y : V → Type} (P : Protocol S X Y) {u v : V} {x y : ∀ v, X v}

private theorem changed_pos {i : Fin n} (h : P.transcript x i ≠ P.transcript y i) :
    0 < S.bits i := by
  by_contra hn
  have hzero := Nat.eq_zero_of_not_pos hn
  have hval (z : ∀ v, X v) : (P.transcript z i).val = 0 := by
    have hv : (P.transcript z i).val < 2 ^ S.bits i := (P.transcript z i).isLt
    have hbound : 2 ^ S.bits i = (1 : ℕ) := by rw [hzero, pow_zero]
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hv.trans_eq hbound))
  exact h (Fin.ext ((hval x).trans (hval y).symm))

/-- Every changed send has a causal path of changed messages from the
only site whose input was allowed to change. -/
theorem changed_send (hx : ∀ w, w ≠ u → x w = y w)
    (i : Fin n) (hi : P.transcript x i ≠ P.transcript y i) :
    ∃ p, S.EventPath u (S.receiver i) (i :: p) ∧
      ∀ j ∈ i :: p, P.transcript x j ≠ P.transcript y j := by
  induction i using (measure fun j => (S.slot j).val).wf.induction with
  | _ i ih =>
    by_cases hs : S.sender i = u
    · refine ⟨[], .step i (by rw [hs]; exact .nil) (by simp), ?_⟩
      simpa using hi
    have predecessor : ∃ j, S.receiver j = S.sender i ∧ S.slot j < S.slot i ∧
        P.transcript x j ≠ P.transcript y j := by
      by_contra! hn
      apply hi
      rw [P.transcript_consistent x i, P.transcript_consistent y i, hx _ hs]
      apply congrArg
      funext j hj ht
      exact hn j hj ht
    obtain ⟨j, hj, hjt, hne⟩ := predecessor
    obtain ⟨p, hp, hchanged⟩ := ih j hjt hne
    refine ⟨j :: p, .step i (hj ▸ hp) ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hjt
      · exact lt_trans (hp.before a ha) hjt
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hi
      · exact hchanged a ha

theorem influence_path (hx : ∀ w, w ≠ u → x w = y w) (hout : P.compute x v ≠ P.compute y v) :
    ∃ p, S.EventPath u v p ∧ ∀ i ∈ p, P.transcript x i ≠ P.transcript y i := by
  by_cases hv : v = u
  · exact ⟨[], hv ▸ .nil, by simp⟩
  have incoming : ∃ i, S.receiver i = v ∧ P.transcript x i ≠ P.transcript y i := by
    by_contra! hn
    apply hout
    unfold compute
    rw [hx _ hv]
    apply congrArg
    funext j hj
    exact hn j hj
  obtain ⟨i, rfl, hi⟩ := incoming
  obtain ⟨p, hp, hchange⟩ := P.changed_send hx i hi
  exact ⟨_, hp, hchange⟩

/-- At least one causal path must fit in the elapsed time. Every event on
this path transmits a nonempty word and changes between the two runs. -/
theorem influence_time {τ : Fin n → ℝ} (ht : S.Timing τ)
    (hx : ∀ w, w ≠ u → x w = y w) (hout : P.compute x v ≠ P.compute y v) :
    ∃ p, S.EventPath u v p ∧
      (∀ i ∈ p, 0 < S.bits i ∧ P.transcript x i ≠ P.transcript y i) ∧
      ∑ i ∈ p.toFinset, (S.bits i : ℝ) / N.rate (S.edge i) (S.forward i) ≤ ∑ t, τ t := by
  obtain ⟨p, hp, hchange⟩ := P.influence_path hx hout
  exact ⟨p, hp, fun i hi => ⟨P.changed_pos (hchange i hi), hchange i hi⟩,
    S.serialization_bound ht _ hp.slot_injOn⟩

/-- A directional potential bound on latency, independent of edge lengths. -/
theorem potential_time {τ : Fin n → ℝ} (ht : S.Timing τ)
    (hx : ∀ w, w ≠ u → x w = y w) (hout : P.compute x v ≠ P.compute y v)
    (φ : V → ℝ)
    (hφ : ∀ i, φ (S.receiver i) ≤ φ (S.sender i) + 1 / N.rate (S.edge i) (S.forward i)) :
    φ v ≤ φ u + ∑ t, τ t := by
  obtain ⟨p, hp, hc, htime⟩ := P.influence_time ht hx hout
  exact (hp.potential_le φ hφ (fun i hi => (hc i hi).1)).trans (add_le_add_right htime _)

/-- If edge lengths are lower bounds on the time of one bit in either
direction, the original network metric gives a latency lower bound. -/
theorem distance_time {τ : Fin n → ℝ} (ht : S.Timing τ)
    (hx : ∀ w, w ≠ u → x w = y w) (hout : P.compute x v ≠ P.compute y v)
    (hlen : ∀ e d, N.length e ≤ 1 / N.rate e d) :
    N.dist u v ≤ ∑ t, τ t := by
  have hφ (i : Fin n) : N.dist u (S.receiver i) ≤
      N.dist u (S.sender i) + 1 / N.rate (S.edge i) (S.forward i) := by
    refine (N.dist_triangle u (S.sender i) _).trans (add_le_add_right ?_ _)
    refine le_trans ?_ (hlen (S.edge i) (S.forward i))
    unfold Schedule.sender Schedule.receiver
    split
    · exact N.dist_le_length _
    · rw [N.dist_comm]
      exact N.dist_le_length _
  simpa using P.potential_time ht hx hout (N.dist u) hφ

#print axioms changed_send
#print axioms influence_path
#print axioms influence_time
#print axioms potential_time
#print axioms distance_time

end Protocol
end NATG
