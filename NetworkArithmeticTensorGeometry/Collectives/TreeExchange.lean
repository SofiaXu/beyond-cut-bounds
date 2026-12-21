import NetworkArithmeticTensorGeometry.Collectives.Basic
import NetworkArithmeticTensorGeometry.Protocol.TreeForward

/-!
# AllGather and AlltoAll as independent label distribution

At every block size the same schedules work for both formulations.
In AlltoAll the distribution task also gives the source its own sent labels.
A local output rule can reconstruct these directly from its input.
-/

noncomputable section
open scoped Classical Topology
open Filter

namespace NATG

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {N : Network V E} {n : ℕ} {S : Schedule N n}

namespace Protocol

variable {X Y X' Y' : V → Type}

/-- Input conversion and local output conversion preserve all message lengths
and all causal dependencies. -/
def adapt (P : Protocol S X Y) (encode : ∀ v, X' v → X v) (read : ∀ v, X' v → Y v → Y' v) :
    Protocol S X' Y' where
  rule v := {
    send := fun i h x => (P.rule v).send i h (encode v x)
    read := fun x t => read v x ((P.rule v).read (encode v x) t)
  }

theorem adapt_compute (P : Protocol S X Y) (encode : ∀ v, X' v → X v)
    (read : ∀ v, X' v → Y v → Y' v) (x : ∀ v, X' v) (v : V) :
    (P.adapt encode read).compute x v =
      read v (x v) (P.compute (fun u => encode u (x u)) v) := by
  have h : P.transcript (fun u => encode u (x u)) = (P.adapt encode read).transcript x :=
    ((P.adapt encode read).consistent_iff x _).mp (P.transcript_consistent _)
  unfold compute
  rw [← h]
  rfl

def prices [DecidableEq E] (N : Network V E) (f : (∀ v, X v) → ∀ v, Y v) : Set ℝ :=
  {c | ∃ (m : ℕ) (T : Schedule N m) (P : Protocol T X Y), P.compute = f ∧ T.cost = c}

theorem prices_eq_distribution [DecidableEq E] {J : Type} [Fintype J]
    (f : (∀ v, X v) → ∀ v, Y v) (D : Distribution V J) (k : ℕ)
    (h : ∀ {m} (T : Schedule N m), (∃ P : Protocol T X Y, P.compute = f) ↔
      ∃ Q : Protocol T (D.Input k) (D.Output k), Q.compute = D.deliver k) :
    prices N f = D.protocolCosts N k := by
  ext c
  constructor
  · rintro ⟨m, T, P, hP, rfl⟩
    obtain ⟨Q, hQ⟩ := (h T).mp ⟨P, hP⟩
    exact ⟨m, T, Q, hQ, rfl⟩
  · rintro ⟨m, T, Q, hQ, rfl⟩
    obtain ⟨P, hP⟩ := (h T).mpr ⟨Q, hQ⟩
    exact ⟨m, T, P, hP, rfl⟩

end Protocol

namespace Collectives

variable (V) (α : Type) [Fintype α] [Nonempty α]

def gatherSpec : Distribution V V where
  support _ := Finset.univ
  occupied j := ⟨j, Finset.mem_univ j⟩
  dim _ := Fintype.card α
  positive _ := Fintype.card_pos
  source := id
  member _ := Finset.mem_univ _

def exchangeSpec : Distribution V (V × V) where
  support j := {j.1, j.2}
  occupied j := ⟨j.1, by simp⟩
  dim _ := Fintype.card α
  positive _ := Fintype.card_pos
  source := Prod.fst
  member _ := by simp

variable {V} (k : ℕ)

omit [Nonempty α] in
def blockCode : (Fin k → α) ≃ Fin (Fintype.card α ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

theorem gather_required (A : Finset V) (h : Aᶜ.Nonempty) :
    (gatherSpec V α).required k A = Nat.clog 2 (Fintype.card α ^ (A.card * k)) := by
  have he : (gatherSpec V α).needed A = A := by
    ext j
    rw [Distribution.mem_needed]
    obtain ⟨v, hv⟩ := h
    exact ⟨And.left, fun hj => ⟨hj, v, Finset.mem_univ _, Finset.mem_compl.mp hv⟩⟩
  rw [Distribution.required, Distribution.volume, he]
  simp [gatherSpec, pow_mul]

theorem exchange_required (A : Finset V) :
    (exchangeSpec V α).required k A =
      Nat.clog 2 (Fintype.card α ^ (A.card * Aᶜ.card * k)) := by
  have he : (exchangeSpec V α).needed A = A ×ˢ Aᶜ := by
    ext j
    rw [Distribution.mem_needed, Finset.mem_product, Finset.mem_compl]
    simp only [exchangeSpec, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
    tauto
  rw [Distribution.required, Distribution.volume, he]
  simp only [exchangeSpec, Finset.prod_const, Finset.card_product, pow_mul]

theorem gather_iff (T : Schedule N n) :
    (∃ P : Protocol T (fun _ => Fin k → α) (fun _ => V → Fin k → α),
      P.compute = allGather) ↔
    ∃ Q : Protocol T ((gatherSpec V α).Input k) ((gatherSpec V α).Output k),
      Q.compute = (gatherSpec V α).deliver k := by
  let D := gatherSpec V α
  let e := blockCode α k
  constructor
  · rintro ⟨P, hP⟩
    let enc : ∀ v, D.Input k v → (Fin k → α) := fun v x => e.symm (x v rfl)
    let dec : ∀ v, D.Input k v → (V → Fin k → α) → D.Output k v :=
      fun _ _ y j _ => e (y j)
    refine ⟨P.adapt enc dec, ?_⟩
    funext x v
    rw [Protocol.adapt_compute, hP]
    funext j hj
    exact e.apply_symm_apply _
  · rintro ⟨Q, hQ⟩
    let enc : ∀ v, (Fin k → α) → D.Input k v := fun _ x _ _ => e x
    let dec : ∀ v, (Fin k → α) → D.Output k v → (V → Fin k → α) :=
      fun _ _ y j => e.symm (y j (Finset.mem_univ _))
    refine ⟨Q.adapt enc dec, ?_⟩
    funext x v
    rw [Protocol.adapt_compute, hQ]
    funext j
    exact e.symm_apply_apply _

theorem exchange_iff (T : Schedule N n) :
    (∃ P : Protocol T (fun _ => V → Fin k → α) (fun _ => V → Fin k → α),
      P.compute = allToAll) ↔
    ∃ Q : Protocol T ((exchangeSpec V α).Input k) ((exchangeSpec V α).Output k),
      Q.compute = (exchangeSpec V α).deliver k := by
  let D := exchangeSpec V α
  let e := blockCode α k
  constructor
  · rintro ⟨P, hP⟩
    let enc : ∀ v, D.Input k v → (V → Fin k → α) :=
      fun v x u => e.symm (x (v, u) rfl)
    let dec : ∀ v, D.Input k v → (V → Fin k → α) → D.Output k v :=
      fun v x y j _ => if h : j.1 = v then x j h else e (y j.1)
    refine ⟨P.adapt enc dec, ?_⟩
    funext x v
    rw [Protocol.adapt_compute, hP]
    funext j hj
    rcases j with ⟨a,b⟩
    change v ∈ ({a,b} : Finset V) at hj
    rcases Finset.mem_insert.mp hj with rfl | hv
    · simp [dec, Distribution.deliver, exchangeSpec]
    · obtain rfl := Finset.mem_singleton.mp hv
      by_cases h : a = v
      · subst a
        simp [dec, Distribution.deliver, exchangeSpec]
      · simp [dec, Distribution.deliver, exchangeSpec, h, allToAll, enc]
        exact e.apply_symm_apply _
  · rintro ⟨Q, hQ⟩
    let enc : ∀ v, (V → Fin k → α) → D.Input k v := fun _ x j _ => e (x j.2)
    let dec : ∀ v, (V → Fin k → α) → D.Output k v → (V → Fin k → α) :=
      fun v _ y u => e.symm (y (u, v) (by simp [D, exchangeSpec]))
    refine ⟨Q.adapt enc dec, ?_⟩
    funext x v
    rw [Protocol.adapt_compute, hQ]
    funext j
    exact e.symm_apply_apply _

variable [DecidableEq E]

theorem gather_prices (N : Network V E) :
    Protocol.prices N (allGather (α := Fin k → α)) = (gatherSpec V α).protocolCosts N k :=
  Protocol.prices_eq_distribution _ _ _ (fun T => gather_iff α k T)

theorem exchange_prices (N : Network V E) :
    Protocol.prices N (allToAll (α := Fin k → α)) = (exchangeSpec V α).protocolCosts N k :=
  Protocol.prices_eq_distribution _ _ _ (fun T => exchange_iff α k T)

theorem treeGather_optimal (ht : N.skeleton.IsTree) :
    IsLeast (Protocol.prices N (allGather (α := Fin k → α))) ((gatherSpec V α).blockCost N k) := by
  rw [gather_prices]
  exact Distribution.exact_blockCost _ _ _ ht

theorem treeExchange_optimal (ht : N.skeleton.IsTree) :
    IsLeast (Protocol.prices N (allToAll (α := Fin k → α))) ((exchangeSpec V α).blockCost N k) := by
  rw [exchange_prices]
  exact Distribution.exact_blockCost _ _ _ ht

theorem treeGather_limit (ht : N.skeleton.IsTree) :
    Tendsto (fun m : ℕ => sInf (Protocol.prices N (allGather (α := Fin m → α))) / m)
      atTop (𝓝 (N.routingCost (gatherSpec V α).toSharedFamily)) := by
  simp_rw [gather_prices]
  exact Distribution.protocolCosts_limit _ _ ht

theorem treeExchange_limit (ht : N.skeleton.IsTree) :
    Tendsto (fun m : ℕ => sInf (Protocol.prices N (allToAll (α := Fin m → α))) / m)
      atTop (𝓝 (N.routingCost (exchangeSpec V α).toSharedFamily)) := by
  simp_rw [exchange_prices]
  exact Distribution.protocolCosts_limit _ _ ht

#print axioms Protocol.adapt_compute
#print axioms gather_required
#print axioms exchange_required
#print axioms gather_iff
#print axioms exchange_iff
#print axioms treeGather_optimal
#print axioms treeExchange_optimal
#print axioms treeGather_limit
#print axioms treeExchange_limit

end Collectives
end NATG
