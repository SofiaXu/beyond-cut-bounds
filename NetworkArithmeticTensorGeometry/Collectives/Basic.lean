import NetworkArithmeticTensorGeometry.Protocol.Direction

/-!
# Directed cut bounds for deterministic collective communication

All bounds use independent inputs at the sites and apply to an arbitrary cut
of an arbitrary network. An element of α can itself be a vector. AllReduce
uses an exact commutative monoid operation, including modular addition.
-/

noncomputable section

namespace NATG.Collectives

variable {V E α : Type} [Fintype V]

def allGather (x : V → α) : V → V → α := fun _ => x

def allToAll (x : V → V → α) : V → V → α := fun v u => x u v

def allReduce [AddCommMonoid α] (x : V → α) : V → α := fun _ => ∑ v, x v

variable [Fintype E] [DecidableEq V] [Fintype α]
variable {N : Network V E} {n : ℕ} {S : Schedule N n}

theorem allGather_bound [Nonempty α] (P : Protocol S (fun _ => α) (fun _ => V → α))
    (hP : P.compute = allGather) (A : Finset V) (hout : Aᶜ.Nonempty) :
    Nat.clog 2 (Fintype.card α ^ A.card) ≤ S.outBits A := by
  obtain ⟨v, hv⟩ := hout
  let a₀ := Classical.arbitrary α
  let enc : (↥A → α) → V → α := fun w u => if h : u ∈ A then w ⟨u,h⟩ else a₀
  have h := P.directional_bound A enc
    (fun _ _ u hu => by simp [enc, hu]) (by
      intro a b heq
      have h := heq v (Finset.mem_compl.mp hv)
      rw [hP] at h
      funext u
      simpa [allGather, enc, u.property] using congrFun h u.val)
  simpa [Fintype.card_fun] using h

theorem allToAll_bound [Nonempty α]
    (P : Protocol S (fun _ => V → α) (fun _ => V → α))
    (hP : P.compute = allToAll) (A : Finset V) :
    Nat.clog 2 (Fintype.card α ^ (A.card * Aᶜ.card)) ≤ S.outBits A := by
  let a₀ := Classical.arbitrary α
  let enc : (↥A → ↥Aᶜ → α) → V → V → α := fun w u v =>
    if hu : u ∈ A then
      if hv : v ∈ Aᶜ then w ⟨u, hu⟩ ⟨v, hv⟩ else a₀
    else a₀
  have h := P.directional_bound A enc
    (fun _ _ u hu => by funext v; simp [enc, hu]) (by
      intro a b heq
      funext u v
      have h := heq v.val (Finset.mem_compl.mp v.property)
      rw [hP] at h
      simpa [allToAll, enc, u.property, Finset.mem_compl.mp v.property] using congrFun h u.val)
  simpa only [Fintype.card_fun, Fintype.card_coe, ← pow_mul, Nat.mul_comm] using h

theorem allReduce_bound [AddCommMonoid α] (P : Protocol S (fun _ => α) (fun _ => α))
    (hP : P.compute = allReduce) (A : Finset V) (hin : A.Nonempty) (hout : Aᶜ.Nonempty) :
    Nat.clog 2 (Fintype.card α) ≤ S.outBits A := by
  obtain ⟨u, hu⟩ := hin
  obtain ⟨v, hv⟩ := hout
  let enc : α → V → α := fun a w => if w = u then a else 0
  apply P.directional_bound A enc
  · intro a b w hw
    simp [enc, show w ≠ u by rintro rfl; exact hw hu]
  · intro a b heq
    have h := heq v (Finset.mem_compl.mp hv)
    rw [hP] at h
    simpa [allReduce, enc] using h

#print axioms allGather_bound
#print axioms allToAll_bound
#print axioms allReduce_bound

end NATG.Collectives
