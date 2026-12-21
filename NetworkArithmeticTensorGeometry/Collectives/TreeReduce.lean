import NetworkArithmeticTensorGeometry.Collectives.Basic
import NetworkArithmeticTensorGeometry.Collectives.Branch

/-!
# Exact AllReduce price on a tree with parallel links

Send a single partial sum per orientation of each cheapest representative.
A finite commutative monoid suffices. In particular the local rule never
subtracts the contribution of one branch from a total.
-/

noncomputable section
open scoped Classical

namespace NATG.Collectives

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (N : Network V E) (α : Type) [Fintype α]

def wordLength := Nat.clog 2 (Fintype.card α)

def reduceSchedule : Schedule N N.eventCount where
  edge i := (N.arcOrder i).1
  forward i := (N.arcOrder i).2
  bits _ := wordLength α
  slot := id
  ordered := monotone_id
  separate _ _ h _ _ := h

def reducePrice : ℝ :=
  ∑ e ∈ N.representatives, N.price e * ((wordLength α : ℝ) + wordLength α)

theorem reduceSchedule_cost [DecidableEq E] :
    (reduceSchedule N α).cost = reducePrice N α := by
  rw [Schedule.cost_eq_events]
  let fee := fun a : N.Arc => N.price a.1 * (wordLength α : ℝ)
  change (∑ i, fee (N.arcOrder i)) = _
  rw [Equiv.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, fee, ← mul_add]
  exact (Finset.sum_subtype N.representatives (by simp)
    (fun e => N.price e * ((wordLength α : ℝ) + wordLength α))).symm

def pack : α ↪ Fin (2 ^ wordLength α) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin]; exact Nat.le_pow_clog (by decide : 1 < 2) _))

variable [AddCommMonoid α]

def unpack : Fin (2 ^ wordLength α) → α := Function.invFun (pack α)

theorem unpack_pack (a : α) : unpack α (pack α a) = a :=
  Function.leftInverse_invFun (pack α).injective a

def treeReduce (ht : N.skeleton.IsTree) :
    Protocol (reduceSchedule N α) (fun _ => α) (fun _ => α) where
  rule v := {
    send := fun i hi x hist =>
      pack α (x + ∑ j ∈ (N.branches v (N.senderSide i)).attach,
        unpack α (hist j.val (N.mem_branches.mp j.property).1 (N.branch_lt ht hi j.property)))
    read := fun x inbox =>
      x + ∑ j ∈ (N.branches v Finset.univ).attach,
        unpack α (inbox j.val (N.mem_branches.mp j.property).1)
  }

def partialSums (x : V → α) : (reduceSchedule N α).Transcript :=
  fun i => pack α (∑ u ∈ N.senderSide i, x u)

theorem treeReduce_trace (ht : N.skeleton.IsTree) (x : V → α) :
    partialSums N α x = (treeReduce N α ht).transcript x := by
  apply ((treeReduce N α ht).consistent_iff x _).mp
  intro i
  simp only [treeReduce, partialSums, unpack_pack]
  exact congrArg (pack α) (N.sum_branches ht (Or.inr ⟨i, rfl, rfl⟩) x)

theorem treeReduce_correct (ht : N.skeleton.IsTree) :
    (treeReduce N α ht).compute = allReduce := by
  funext x v
  unfold Protocol.compute
  rw [← treeReduce_trace N α ht x]
  simp only [treeReduce, partialSums, unpack_pack, allReduce]
  exact (N.sum_branches ht (v := v) (Or.inl rfl) x).symm

variable [DecidableEq E]

theorem reducePrice_le (ht : N.skeleton.IsTree) {n : ℕ} {S : Schedule N n}
    (P : Protocol S (fun _ => α) (fun _ => α)) (hP : P.compute = allReduce) :
    reducePrice N α ≤ S.cost := by
  let q := fun A : Finset V => if A.Nonempty ∧ Aᶜ.Nonempty
    then (wordLength α : ℝ) + wordLength α else 0
  have hq (A : Finset V) : q A ≤ ∑ e ∈ N.boundary A, (S.linkBits e : ℝ) := by
    rw [← Nat.cast_sum, ← S.outBits_pair]
    unfold q
    split
    · rename_i h
      rw [← Nat.cast_add]
      exact Nat.cast_le.mpr (Nat.add_le_add (allReduce_bound P hP A h.1 h.2)
        (allReduce_bound P hP Aᶜ h.2 (by simpa using h.1)))
    · exact Nat.cast_nonneg _
  refine le_trans (le_of_eq ?_)
    (Network.bundle_lower ht (x := fun e => S.linkBits e) (fun _ => Nat.cast_nonneg _) hq)
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : (N.cuts e).Nonempty ∧ (N.cuts e)ᶜ.Nonempty := ⟨⟨_, N.left_mem_cuts e⟩,
    ⟨_, Finset.mem_compl.mpr (N.right_notMem_cuts ht e)⟩⟩
  rw [show q (N.cuts e) = _ from ite_eq_left h]

def reduceCosts : Set ℝ :=
  {c | ∃ (n : ℕ) (S : Schedule N n) (P : Protocol S (fun _ => α) (fun _ => α)),
    P.compute = allReduce ∧ S.cost = c}

/-- Exactly two fixed-length monoid words per skeleton edge at the cheapest
price in its bundle. This optimizes total price with no deadline. -/
theorem treeReduce_optimal (ht : N.skeleton.IsTree) :
    IsLeast (reduceCosts N α) (reducePrice N α) := by
  refine ⟨⟨_, _, treeReduce N α ht, treeReduce_correct N α ht, reduceSchedule_cost N α⟩, ?_⟩
  rintro _ ⟨_, _, P, hP, rfl⟩
  exact reducePrice_le N α ht P hP

#print axioms reduceSchedule_cost
#print axioms treeReduce_trace
#print axioms treeReduce_correct
#print axioms reducePrice_le
#print axioms treeReduce_optimal

end NATG.Collectives
