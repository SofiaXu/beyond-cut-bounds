import NetworkArithmeticTensorGeometry.Protocol.Direction
import NetworkArithmeticTensorGeometry.NetworkTensor

/-!
# Independent labels with specified sources

Each label starts at exactly one of its users. A block of k independent copies
of a d-letter symbol uses the alphabet Fin (d^k). A cut imposes two integer
constraints because its two directions have separate fixed message lengths.
-/

noncomputable section
open scoped Classical

namespace NATG

/-- An independent family of labels with one designated source per label. -/
structure Distribution (V J : Type) extends SharedFamily V J where
  source : J → V
  member : ∀ j, source j ∈ support j

namespace Distribution

variable {V J E : Type} (D : Distribution V J) (k : ℕ)

abbrev Input (v : V) := ∀ j, D.source j = v → Fin (D.dim j ^ k)

abbrev Output (v : V) := ∀ j, v ∈ D.support j → Fin (D.dim j ^ k)

def deliver (x : ∀ v, D.Input k v) (v : V) : D.Output k v :=
  fun j _ => x (D.source j) j rfl

variable [Fintype J] [DecidableEq V]

def needed (A : Finset V) : Finset J :=
  (D.crossing A).filter fun j => D.source j ∈ A

theorem mem_needed {A : Finset V} {j : J} :
    j ∈ D.needed A ↔ D.source j ∈ A ∧ ∃ v ∈ D.support j, v ∉ A := by
  simp only [needed, SharedFamily.crossing, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Splits
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨_, D.member j, h.1⟩, h.2⟩, h.1⟩⟩

def volume (A : Finset V) := ∏ j ∈ D.needed A, D.dim j

theorem volume_pos (A : Finset V) : 0 < D.volume A :=
  Finset.prod_pos fun j _ => D.positive j

def required (A : Finset V) := Nat.clog 2 (D.volume A ^ k)

abbrev Payload (A : Finset V) := ∀ j : ↥(D.needed A), Fin (D.dim j ^ k)

theorem card_payload (A : Finset V) : Fintype.card (D.Payload k A) = D.volume A ^ k := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [volume, ← Finset.prod_pow]
  exact (Finset.prod_subtype (D.needed A) (by simp) (fun j => D.dim j ^ k)).symm

instance payload_nonempty (A : Finset V) : Nonempty (D.Payload k A) :=
  ⟨fun j => ⟨0, pow_pos (D.positive j) k⟩⟩

variable [Fintype V]

/-- Each crossing label contributes in exactly one direction. -/
theorem volume_mul (A : Finset V) : D.volume A * D.volume Aᶜ = D.capacity A := by
  have h : D.needed Aᶜ = (D.crossing A).filter fun j => D.source j ∉ A := by
    ext j
    simp only [needed, SharedFamily.crossing, Finset.mem_filter, Finset.mem_compl]
    simp only [Splits, Finset.mem_compl, not_not, and_comm]
  rw [volume, volume, h]
  exact Finset.prod_filter_mul_prod_filter_not _ _ _

theorem demand_split (A : Finset V) :
    bits (D.volume A) + bits (D.volume Aᶜ) = D.demand A := by
  rw [SharedFamily.demand_eq, ← D.volume_mul, bits, bits, bits, Nat.cast_mul,
    Real.logb_mul (Nat.cast_ne_zero.mpr (D.volume_pos A).ne')
      (Nat.cast_ne_zero.mpr (D.volume_pos Aᶜ).ne')]

variable [Fintype E] {N : Network V E} {n : ℕ} {S : Schedule N n}

/-- No distribution strategy, including interactive coding across labels,
can use fewer outward bits than the joint payload requires. -/
theorem required_le_outBits (P : Protocol S (D.Input k) (D.Output k))
    (hP : P.compute = D.deliver k) (A : Finset V) : D.required k A ≤ S.outBits A := by
  let enc : D.Payload k A → ∀ v, D.Input k v := fun w _ j _ =>
    if hj : j ∈ D.needed A then w ⟨j, hj⟩ else ⟨0, pow_pos (D.positive j) k⟩
  rw [required, ← D.card_payload]
  apply P.directional_bound A enc
  · intro a b v hv
    funext j hj
    have h : j ∉ D.needed A := fun h' => hv (hj ▸ (D.mem_needed.mp h').1)
    simp [enc, h]
  · intro a b h
    funext j
    obtain ⟨v, hvj, hv⟩ := (D.mem_needed.mp j.property).2
    have heq := congrFun (congrFun (h v hv) j.val) hvj
    rw [hP] at heq
    simpa [deliver, enc, j.property] using heq

end Distribution

#print axioms Distribution.required_le_outBits
#print axioms Distribution.demand_split

end NATG
