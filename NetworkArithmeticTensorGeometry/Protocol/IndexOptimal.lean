import NetworkArithmeticTensorGeometry.Protocol.Separation
import NetworkArithmeticTensorGeometry.Collectives.TreeExchange

/-!
# Exact price of the blocked indexing task

Bob sends his entire tuple of ternary queries in one fixed-length word.
Alice replies with the requested bits. The resulting price attains the
transcript counting bound, including rounding at every finite block size.
-/

noncomputable section
open scoped Classical Topology
open Filter

namespace NATG.Separation

variable (k : ℕ)

def querySchedule : Schedule net 2 where
  edge _ := ()
  forward i := decide (i = 1)
  bits i := if i = 0 then Nat.clog 2 (3 ^ k) else k
  slot := id
  ordered := monotone_id
  separate _ _ h _ _ := h

def query : (Fin k → Fin 3) ↪ (querySchedule k).Word 0 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    change Fintype.card (Fin k → Fin 3) ≤ 2 ^ Nat.clog 2 (3 ^ k)
    simpa using Nat.le_pow_clog (by decide : 1 < 2) (3 ^ k)))

def reply : (Fin k → Bool) ↪ (querySchedule k).Word 1 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    change Fintype.card (Fin k → Bool) ≤ 2 ^ k
    simp))

private def aliceSend : ∀ i, (querySchedule k).sender i = true →
    Input k true → (querySchedule k).History true i → (querySchedule k).Word i
  | ⟨0, _⟩, h => by contradiction
  | ⟨1, _⟩, _ => fun x hist => reply k
      (fun t => x t (Function.invFun (query k) (hist 0 rfl (show (0 : Fin 2) < 1 by decide)) t))

private def bobSend : ∀ i, (querySchedule k).sender i = false →
    Input k false → (querySchedule k).History false i → (querySchedule k).Word i
  | ⟨0, _⟩, _ => fun x _ => query k x
  | ⟨1, _⟩, h => by contradiction

def queryProtocol : Protocol (querySchedule k) (Input k) (Output k) where
  rule
    | true => { send := aliceSend k, read := fun _ _ => () }
    | false => { send := bobSend k, read := fun _ inbox =>
        (show Fin k → Bool from Function.invFun (reply k) (inbox 1 rfl)) }

theorem queryProtocol_correct : (queryProtocol k).compute = index k := by
  let P := queryProtocol k
  funext x v
  have hq : P.transcript x 0 = query k (x false) := P.transcript_consistent x 0
  have hr : P.transcript x 1 = reply k (index k x false) := by
    rw [P.transcript_consistent x 1]
    change reply k (fun t => x true t (Function.invFun (query k) (P.transcript x 0) t)) = _
    rw [hq]
    exact congrArg (fun r : Fin k → Fin 3 => reply k (fun t => x true t (r t)))
      (Function.leftInverse_invFun (query k).injective (x false))
  cases v
  · change Function.invFun (reply k) (P.transcript x 1) = _
    rw [hr]
    exact Function.leftInverse_invFun (reply k).injective _
  · rfl

theorem querySchedule_bits : (querySchedule k).linkBits () = Nat.clog 2 (6 ^ k) := by
  apply le_antisymm
  · have he := (querySchedule k).linkBits_sum
    rw [Fintype.sum_unique, Fin.sum_univ_two] at he
    rw [he]
    change Nat.clog 2 (3 ^ k) + k ≤ Nat.clog 2 (6 ^ k)
    have h := Nat.le_pow_clog (by decide : 1 < 2) (6 ^ k)
    have hk : k ≤ Nat.clog 2 (6 ^ k) :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.pow_le_pow_left (by decide : 2 ≤ 6) k).trans h)
    apply (Nat.le_sub_iff_add_le hk).mp
    apply Nat.clog_le_of_le_pow
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by decide : 0 < 2) k)
    rw [← mul_pow, ← pow_add, Nat.sub_add_cancel hk]
    exact h
  · exact Nat.clog_le_of_le_pow (protocol_lower k (queryProtocol k) (queryProtocol_correct k))

theorem cost_eq_bits {n : ℕ} (S : Schedule net n) : S.cost = S.linkBits () := by
  simp [Schedule.cost, show net.price () = 1 from rfl]

theorem index_optimal :
    IsLeast (Protocol.prices net (index k)) (Nat.clog 2 (6 ^ k) : ℝ) := by
  refine ⟨⟨_, _, queryProtocol k, queryProtocol_correct k, ?_⟩, ?_⟩
  · rw [cost_eq_bits, querySchedule_bits]
  · rintro _ ⟨_, S, P, hP, rfl⟩
    rw [cost_eq_bits]
    exact Nat.cast_le.mpr (Nat.clog_le_of_le_pow (protocol_lower k P hP))

theorem index_limit :
    Tendsto (fun m : ℕ => sInf (Protocol.prices net (index m)) / m) atTop (𝓝 (bits 6)) := by
  have h (m : ℕ) : Nat.clog 2 (6 ^ m) = ⌈bits 6 * (m : ℝ)⌉₊ := by
    rw [← Real.natCeil_logb_natCast, Nat.cast_pow, Real.logb_pow, mul_comm, bits, Nat.cast_ofNat]
  simp_rw [fun m => (index_optimal m).csInf_eq, h]
  exact (tendsto_nat_ceil_mul_div_atTop (bits_nonneg (by decide : 0 < 6))).comp
    tendsto_natCast_atTop_atTop

#print axioms queryProtocol_correct
#print axioms querySchedule_bits
#print axioms index_optimal
#print axioms index_limit

end NATG.Separation
