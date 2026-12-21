import NetworkArithmeticTensorGeometry.Protocol
import Mathlib.Algebra.BigOperators.Field

/-!
# Physical bits and full-duplex time

Slot lengths are nonnegative reals, independent of the input. An event must fit
at the line rate in its slot. Two opposite directions have independent budgets.
-/

noncomputable section

namespace NATG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {N : Network V E} {n : ℕ}

def Network.rate (N : Network V E) (e : E) (d : Bool) : ℝ :=
  if d then N.bandwidthLR e else N.bandwidthRL e

theorem Network.rate_pos (N : Network V E) (e : E) (d : Bool) : 0 < N.rate e d := by
  cases d
  · exact N.bandwidthRL_pos e
  · exact N.bandwidthLR_pos e

namespace Schedule

variable (S : Schedule N n)

/-- Elapsed time is the sum of the slot durations, even when many links are active. -/
structure Timing (τ : Fin n → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ τ k
  fits : ∀ i, (S.bits i : ℝ) ≤ τ (S.slot i) * N.rate (S.edge i) (S.forward i)

/-- Transmissions in distinct slots incur additive serialization times. This
includes any chain in which each message depends on the preceding delivery. -/
theorem serialization_bound {τ : Fin n → ℝ} (h : S.Timing τ)
    (w : Finset (Fin n)) (hw : Set.InjOn S.slot w) :
    ∑ i ∈ w, (S.bits i : ℝ) / N.rate (S.edge i) (S.forward i) ≤ ∑ k, τ k := by
  calc
    _ ≤ ∑ i ∈ w, τ (S.slot i) :=
      Finset.sum_le_sum fun i _ => (div_le_iff₀ (N.rate_pos _ _)).mpr (h.fits i)
    _ = ∑ k ∈ w.image S.slot, τ k := (Finset.sum_image hw).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => h.nonneg k)

variable [DecidableEq E]

def events (e : E) : Finset (Fin n) := Finset.univ.filter fun i => S.edge i = e

def directed (e : E) (d : Bool) : Finset (Fin n) :=
  (S.events e).filter fun i => S.forward i = d

@[simp] theorem mem_events {e : E} {i : Fin n} : i ∈ S.events e ↔ S.edge i = e := by
  simp [events]

@[simp] theorem mem_directed {e : E} {d : Bool} {i : Fin n} :
    i ∈ S.directed e d ↔ S.edge i = e ∧ S.forward i = d := by
  simp [directed]

def linkBits (e : E) : ℕ := ∑ i ∈ S.events e, S.bits i

def directedBits (e : E) (d : Bool) : ℕ := ∑ i ∈ S.directed e d, S.bits i

/-- A fixed-length bit is charged once on the physical link carrying it. -/
def cost : ℝ := ∑ e, N.price e * S.linkBits e

theorem linkBits_split (e : E) :
    S.linkBits e = S.directedBits e true + S.directedBits e false := by
  simpa [linkBits, directedBits, directed] using
    (Finset.sum_filter_add_sum_filter_not (S.events e) (fun i => S.forward i = true) S.bits).symm

theorem linkBits_sum : ∑ e, S.linkBits e = ∑ i, S.bits i :=
  Finset.sum_fiberwise Finset.univ S.edge S.bits

theorem cost_eq_events : S.cost = ∑ i, N.price (S.edge i) * S.bits i := by
  rw [cost, ← Finset.sum_fiberwise Finset.univ S.edge (fun i => N.price (S.edge i) * S.bits i)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [linkBits, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(S.mem_events.mp hi)]

theorem slot_injOn_directed (e : E) (d : Bool) : Set.InjOn S.slot (S.directed e d) := by
  intro i hi j hj h
  obtain ⟨he, hd⟩ := S.mem_directed.mp hi
  obtain ⟨he', hd'⟩ := S.mem_directed.mp hj
  exact S.separate i j h (he.trans he'.symm) (hd.trans hd'.symm)

theorem directed_time_bound {τ : Fin n → ℝ} (h : S.Timing τ) (e : E) (d : Bool) :
    (S.directedBits e d : ℝ) / N.rate e d ≤ ∑ k, τ k := by
  rw [directedBits, Nat.cast_sum, Finset.sum_div]
  refine le_trans (le_of_eq ?_) (S.serialization_bound h _ (S.slot_injOn_directed e d))
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨he, hd⟩ := S.mem_directed.mp hi
  rw [he, hd]

/-- Both orientations may overlap in time. The slower directional load bounds the duration. -/
theorem full_duplex_bound {τ : Fin n → ℝ} (h : S.Timing τ) (e : E) :
    max ((S.directedBits e true : ℝ) / N.bandwidthLR e)
      ((S.directedBits e false : ℝ) / N.bandwidthRL e) ≤ ∑ k, τ k :=
  max_le (S.directed_time_bound h e true) (S.directed_time_bound h e false)

#print axioms serialization_bound
#print axioms full_duplex_bound
#print axioms cost_eq_events

end Schedule
end NATG
