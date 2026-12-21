import NetworkArithmeticTensorGeometry.Protocol.Direction
import NetworkArithmeticTensorGeometry.NetworkTensor
import Mathlib.Algebra.BigOperators.Fin

/-!
# An algebraic restriction is not an executable protocol

Alice holds a three-bit word and Bob requests one coordinate. Four field
coordinates suffice for the graph tensor, with one constant coordinate and
three linear coordinates. Six special input pairs force distinct transcripts.
Both constructions work independently in every coordinate of a block.
-/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks

namespace NATG.Separation

/-- Alice is true and Bob is false. The sole link has unit price and unit rates. -/
def net : Network Bool Unit where
  left _ := true
  right _ := false
  distinct _ := by decide
  connected := by
    let G := SimpleGraph.fromEdgeSet (Set.range (fun _ : Unit => s(true, false)))
    have h : G.Adj true false := ⟨⟨(), rfl⟩, by decide⟩
    refine G.connected_iff_exists_forall_reachable.mpr ⟨true, ?_⟩
    rintro (_ | _)
    · exact h.reachable
    · exact .rfl
  length _ := 1
  length_pos _ := zero_lt_one
  price _ := 1
  price_nonneg _ := zero_le_one
  bandwidthLR _ := 1
  bandwidthLR_pos _ := zero_lt_one
  bandwidthRL _ := 1
  bandwidthRL_pos _ := zero_lt_one

section General

variable {X Y : Bool → Type} {n : ℕ} {S : Schedule net n}

/-- Equal transcripts persist when Alice's input comes from the first run
and Bob's input comes from the second run. Bob's output is unchanged. -/
theorem cross (P : Protocol S X Y) {x y z : ∀ v, X v} (h : P.transcript x = P.transcript y)
    (ha : z true = x true) (hb : z false = y false) :
    P.compute z false = P.compute y false := by
  have ht : P.transcript y = P.transcript z := by
    apply (P.consistent_iff z _).mp
    intro i
    by_cases hi : S.sender i = true
    · have he : z (S.sender i) = x (S.sender i) := by rw [hi]; exact ha
      rw [← h, P.transcript_consistent x i, he]
    · have he : z (S.sender i) = y (S.sender i) := by rw [Bool.eq_false_iff.mpr hi]; exact hb
      rw [P.transcript_consistent y i, he]
  unfold Protocol.compute
  rw [hb, ht]

theorem card_transcript (S : Schedule net n) :
    Fintype.card S.Transcript = 2 ^ S.linkBits () := by
  have he := S.linkBits_sum
  rw [Fintype.sum_unique] at he
  rw [Fintype.card_pi, he]
  simp only [Schedule.Word, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]

variable [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
variable (K : Type) [Field K]

/-- A separated expansion of length q gives an actual pair of local matrices
for the resource on the single link. -/
theorem restriction_of_sum {q : ℕ} (hq : 0 < q) (f : (∀ v, X v) → ∀ v, Y v)
    (a : X true × Y true → Fin q → K) (b : X false × Y false → Fin q → K)
    (h : ∀ z : ∀ v, X v × Y v, (Protocol.graphTensor K f).coeff z =
      ∑ t, a (z true) t * b (z false) t) :
    Restricts (Protocol.graphTensor K f) (net.resource K (fun _ => q) (fun _ => hq)) := by
  let R := net.wires (fun _ => q) (fun _ => hq)
  have hs : (R.tensor K).coeff = Crossing.basisTensor (F := K) R.term := by
    unfold SharedFamily.tensor
    dsimp only
    congr 1
    exact Subsingleton.elim _ _
  let e : R.Assignment ≃ Fin q :=
    { toFun := fun t => t ()
      invFun := fun i _ => i
      left_inv := fun t => by funext u; cases u; rfl
      right_inv := fun _ => rfl }
  have hm (v : Bool) : v ∈ R.support () := by cases v <;> simp [R, Network.wires, net]
  let M : ∀ v, X v × Y v → R.Leg v → K
    | true => fun z r => a z (r () (hm true))
    | false => fun z r => b z (r () (hm false))
  change (Protocol.graphTensor K f).Restricts (R.tensor K)
  unfold SiteTensor.Raw.Restricts
  rw [hs]
  apply (@Crossing.restriction_basisTensor_iff Bool _ K _ R.Leg (fun v => X v × Y v)
    R.finiteLeg R.Assignment _ R.term (Protocol.graphTensor K f).coeff).mpr
  refine ⟨M, fun z => ?_⟩
  rw [h, ← e.sum_comp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.prod_bool]
  rfl

end General

/-- A block contains k independent instances of the indexing problem. -/
def Input (k : ℕ) : Bool → Type
  | true => Fin k → Fin 3 → Bool
  | false => Fin k → Fin 3

def Output (k : ℕ) : Bool → Type
  | true => Unit
  | false => Fin k → Bool

instance (k : ℕ) (v : Bool) : Fintype (Input k v) := by
  cases v <;> unfold Input <;> infer_instance

instance (k : ℕ) (v : Bool) : Fintype (Output k v) := by
  cases v <;> unfold Output <;> infer_instance

variable (k : ℕ)

def index (x : ∀ v, Input k v) : ∀ v, Output k v
  | true => ()
  | false => fun t => x true t (x false t)

abbrev Label := Fin 3 × Bool

/-- The bit at the queried position is the label's second component. -/
def stairs (a : Label) (i : Fin 3) : Bool := if a.1 ≤ i then a.2 else !a.2

theorem stairs_cross {a b : Label} (h : stairs a b.1 = b.2) (g : stairs b a.1 = a.2) :
    a = b := by
  exact (by decide : ∀ x y : Label, stairs x y.1 = y.2 → stairs y x.1 = x.2 → x = y) a b h g

def mixed (a b : Fin k → Label) : ∀ v, Input k v
  | true => fun t => stairs (a t)
  | false => fun t => (b t).1

theorem transcript_injective {n : ℕ} {S : Schedule net n}
    (P : Protocol S (Input k) (Output k)) (hP : P.compute = index k) :
    Function.Injective (fun a => P.transcript (mixed k a a)) := by
  intro a b h
  have hc (x y : Fin k → Label)
      (he : P.transcript (mixed k x x) = P.transcript (mixed k y y)) (t : Fin k) :
      stairs (x t) (y t).1 = (y t).2 := by
    have h' := cross P (z := mixed k x y) he rfl rfl
    rw [hP] at h'
    change (fun s => stairs (x s) (y s).1) = (fun s => stairs (y s) (y s).1) at h'
    simpa [stairs] using congrFun h' t
  funext t
  exact stairs_cross (hc a b h t) (hc b a h.symm t)

/-- A six-element fooling set in each coordinate forces at least 6^k
different transcripts. This bound applies to arbitrary interaction. -/
theorem protocol_lower {n : ℕ} {S : Schedule net n}
    (P : Protocol S (Input k) (Output k)) (hP : P.compute = index k) :
    6 ^ k ≤ 2 ^ S.linkBits () := by
  have h := Fintype.card_le_of_injective _ (transcript_injective k P hP)
  rw [card_transcript] at h
  simpa [Label, Fintype.card_fun] using h

variable (K : Type) [Field K]

def alice (x : Fin 3 → Bool) : Fin 4 → K :=
  Fin.cons 1 (fun i => if x i then 1 else 0)

def bob (i : Fin 3) (y : Bool) : Fin 4 → K :=
  Fin.cons (if y then 0 else 1) (fun j => if j = i then (if y then 1 else -1) else 0)

/-- The constant term and the three bit columns work over every field. -/
theorem index_expansion (x : Fin 3 → Bool) (i : Fin 3) (y : Bool) :
    (if x i = y then (1 : K) else 0) = ∑ j, alice K x j * bob K i y j := by
  rw [Fin.sum_univ_succ]
  simp only [alice, bob, Fin.cons_zero, Fin.cons_succ, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases y <;> cases x i <;> simp

theorem index_restricts :
    Restricts (Protocol.graphTensor K (index k))
      (net.resource K (fun _ => 4 ^ k) (fun _ => pow_pos (by decide) _)) := by
  let e := Fintype.equivFinOfCardEq (α := Fin k → Fin 4)
    (show Fintype.card (Fin k → Fin 4) = 4 ^ k by simp)
  let a (z : Input k true × Output k true) (j : Fin (4 ^ k)) :=
    ∏ t, alice K (z.1 t) (e.symm j t)
  let b (z : Input k false × Output k false) (j : Fin (4 ^ k)) :=
    ∏ t, bob K (z.1 t) (z.2 t) (e.symm j t)
  apply restriction_of_sum K _ (index k) a b
  intro z
  have he : index k (fun v => (z v).1) = (fun v => (z v).2) ↔
      ∀ t, (z true).1 t ((z false).1 t) = (z false).2 t := by
    constructor
    · intro h t
      exact congrFun (congrFun h false) t
    · intro h
      funext v
      cases v
      · exact funext h
      · exact @Subsingleton.elim Unit _ _ _
  rw [← e.sum_comp]
  simp only [Protocol.graphTensor, he, a, b, Equiv.symm_apply_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin 4)
    (fun t j => alice K ((z true).1 t) j * bob K ((z false).1 t) ((z false).2 t) j)]
  simp only [← index_expansion]
  split
  · rename_i hall
    simp [hall]
  · rename_i hnot
    obtain ⟨t, ht⟩ := not_forall.mp hnot
    exact (Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)).symm

theorem physical_cost_lower {n : ℕ} {S : Schedule net n}
    (P : Protocol S (Input k) (Output k)) (hP : P.compute = index k) :
    (k : ℝ) * bits 6 ≤ S.cost := by
  have h := bits_mono (pow_pos (by decide : 0 < 6) k) (protocol_lower k P hP)
  simpa [bits, Real.logb_pow, Schedule.cost, Fintype.sum_unique,
    show net.price () = 1 from rfl] using h

theorem bits_four : bits 4 = 2 := by
  rw [show 4 = (2 : ℕ) ^ 2 by decide, bits, Nat.cast_pow, Real.logb_pow]
  simp

theorem resource_cost : net.cost (fun _ => 4 ^ k) = (k : ℝ) * 2 := by
  simp only [Network.cost, Fintype.sum_unique, show net.price default = 1 from rfl, one_mul]
  rw [bits, Nat.cast_pow, Real.logb_pow]
  exact congrArg (fun t => (k : ℝ) * t) bits_four

/-- The gap survives blocking. Every correct deterministic protocol has
cost at least k log₂ 6, while an algebraic resource costs only 2k. -/
theorem index_separation (hk : 0 < k) :
    Restricts (Protocol.graphTensor K (index k))
      (net.resource K (fun _ => 4 ^ k) (fun _ => pow_pos (by decide) _)) ∧
    ∀ {n : ℕ} {S : Schedule net n} (P : Protocol S (Input k) (Output k)),
      P.compute = index k → net.cost (fun _ => 4 ^ k) < S.cost := by
  refine ⟨index_restricts k K, fun P hP => ?_⟩
  rw [resource_cost, ← bits_four]
  apply lt_of_lt_of_le _ (physical_cost_lower k P hP)
  apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr hk)
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

theorem one_copy {n : ℕ} {S : Schedule net n}
    (P : Protocol S (Input 1) (Output 1)) (hP : P.compute = index 1) :
    3 ≤ S.linkBits () := by
  have h := Nat.clog_le_of_le_pow (protocol_lower 1 P hP)
  exact (by decide : 3 ≤ Nat.clog 2 (6 ^ 1)).trans h

#print axioms cross
#print axioms transcript_injective
#print axioms protocol_lower
#print axioms index_expansion
#print axioms index_restricts
#print axioms physical_cost_lower
#print axioms index_separation
#print axioms one_copy

end NATG.Separation
