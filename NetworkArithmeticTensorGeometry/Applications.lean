import NetworkArithmeticTensorGeometry.Protocol.Sharing
import Mathlib.Data.Matrix.Mul

/-! # Applications of directional bit bounds

The statements are for fixed schedules and deterministic local rules.
Matrix multiplication uses specified owners, resharding and dispatch require
delivery of independent data, and approximation is a worst-case guarantee.
-/

noncomputable section

namespace NATG.Applications

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable {N : Network V E} {n : ℕ} {S : Schedule N n}

section Matmul

variable {I J L R : Type} [Fintype I] [Fintype J] [Fintype L] [Semiring R] [Fintype R]

/-- Site u owns the left matrix, and v owns the right matrix and must output
their product. Other local data may be arbitrary. Fixing the right matrix to a
coordinate selector recovers min(|J|,|L|) independent columns of the left matrix. -/
theorem matmul_bound
    (P : Protocol S (fun _ => Matrix I J R × Matrix J L R) (fun _ => Matrix I L R))
    (A : Finset V) {u v : V} (hu : u ∈ A) (hv : v ∉ A)
    (correct : ∀ x, P.compute x v = (x u).1 * (x v).2) :
    Nat.clog 2 (Fintype.card R ^ (Fintype.card I * min (Fintype.card J) (Fintype.card L))) ≤
      S.outBits A := by
  classical
  let d := min (Fintype.card J) (Fintype.card L)
  obtain ⟨ι⟩ : Nonempty (Fin d ↪ J) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact min_le_left _ _)
  obtain ⟨κ⟩ : Nonempty (Fin d ↪ L) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact min_le_right _ _)
  let left (a : I → Fin d → R) : Matrix I J R :=
    Matrix.of fun i j => ∑ t, if j = ι t then a i t else 0
  let right : Matrix J L R :=
    Matrix.of fun j l => ∑ t, if l = κ t then (if j = ι t then 1 else 0) else 0
  have recover (a : I → Fin d → R) (i : I) (t : Fin d) :
      (left a * right) i (κ t) = a i t := by
    simp [Matrix.mul_apply, left, right, ι.injective.eq_iff, κ.injective.eq_iff, mul_ite]
  let enc := fun (a : I → Fin d → R) (w : V) => (if w = u then left a else 0, right)
  have h := P.directional_bound A enc (by
    intro a b w hw
    simp [enc, show w ≠ u by rintro rfl; exact hw hu]) (by
    intro a b he
    have eq := he v hv
    rw [correct, correct] at eq
    funext i t
    simpa [enc, recover] using congrArg (fun M : Matrix I L R => M i (κ t)) eq)
  simpa [d, Fintype.card_fun, ← pow_mul, Nat.mul_comm] using h

end Matmul

section Reshard

variable {R C : Type}

/-- Each row owner holds every column in that row. Each column owner must
receive every row in that column. Sources retain their own data. -/
def reshard (row : R → V) (col : C → V) (q : ℕ) (hq : 0 < q) : Distribution V (R × C) where
  source p := row p.1
  support p := {row p.1, col p.2}
  occupied _ := Finset.insert_nonempty _ _
  member _ := Finset.mem_insert_self _ _
  dim _ := q
  positive _ := hq

variable [Fintype R] [Fintype C] (row : R → V) (col : C → V) {q : ℕ} (hq : 0 < q)

omit [Fintype V] in
theorem reshard_needed (A : Finset V) :
    (reshard row col q hq).needed A =
      (Finset.univ.filter (fun i => row i ∈ A)) ×ˢ (Finset.univ.filter (fun j => col j ∉ A)) := by
  ext p
  rw [Distribution.mem_needed]
  simp [reshard]
  tauto

/-- For row-to-column GPU tensor parallel resharding, each crossing cell
contains b independent q-ary values. No hardware overlap or kernel cost is counted. -/
theorem reshard_bound (b : ℕ)
    (P : Protocol S ((reshard row col q hq).Input b) ((reshard row col q hq).Output b))
    (correct : P.compute = (reshard row col q hq).deliver b) (A : Finset V) :
    Nat.clog 2 (q ^ (((Finset.univ.filter (fun i => row i ∈ A)).card *
      (Finset.univ.filter (fun j => col j ∉ A)).card) * b)) ≤ S.outBits A := by
  have h := (reshard row col q hq).required_le_outBits b P correct A
  rw [Distribution.required, Distribution.volume, reshard_needed] at h
  simpa [reshard, ← pow_mul] using h

end Reshard

section Dispatch

variable {T Expert : Type}

/-- A fixed expert assignment. The same token may be requested by many experts.
Every participating site needs one copy even if it hosts several such experts. -/
def dispatch (source : T → V) (owner : Expert → V) (gate : T → Finset Expert)
    (q : ℕ) (hq : 0 < q) : Distribution V T where
  source := source
  support t := insert (source t) ((gate t).image owner)
  occupied _ := Finset.insert_nonempty _ _
  member _ := Finset.mem_insert_self _ _
  dim _ := q
  positive _ := hq

variable [Fintype T] (source : T → V) (owner : Expert → V) (gate : T → Finset Expert)
variable {q : ℕ} (hq : 0 < q)

open scoped Classical in
/-- Distinct outgoing tokens, irrespective of the number of external users. -/
def outgoingTokens (A : Finset V) : Finset T :=
  Finset.univ.filter fun t => source t ∈ A ∧ ∃ e ∈ gate t, owner e ∉ A

omit [Fintype V] in
theorem dispatch_needed (A : Finset V) :
    (dispatch source owner gate q hq).needed A = outgoingTokens source owner gate A := by
  ext t
  rw [Distribution.mem_needed]
  simp [dispatch, outgoingTokens]
  tauto

/-- An MoE dispatch bound for b-component token payloads and a predetermined
gate. It says nothing about the cost of computing gates or returning expert outputs. -/
theorem dispatch_bound (b : ℕ)
    (P : Protocol S ((dispatch source owner gate q hq).Input b)
      ((dispatch source owner gate q hq).Output b))
    (correct : P.compute = (dispatch source owner gate q hq).deliver b) (A : Finset V) :
    Nat.clog 2 (q ^ ((outgoingTokens source owner gate A).card * b)) ≤ S.outBits A := by
  have h := (dispatch source owner gate q hq).required_le_outBits b P correct A
  rw [Distribution.required, Distribution.volume, dispatch_needed] at h
  simpa [dispatch, ← pow_mul] using h

end Dispatch

section Approximation

variable {Λ B Z I : Type} [PseudoMetricSpace Z]

/-- A uniform coordinatewise error guarantee forces distinct output codes for
targets separated in some coordinate by strictly more than twice the error. -/
theorem packed_outputs_injective (target : Λ → I → Z) (code : Λ → B) (decode : B → I → Z)
    {ε : ℝ} (accurate : ∀ a i, dist (decode (code a) i) (target a i) ≤ ε)
    (separated : ∀ a b, a ≠ b → ∃ i, 2 * ε < dist (target a i) (target b i)) :
    Function.Injective code := by
  intro a b hab
  by_contra hne
  obtain ⟨i, hi⟩ := separated a b hne
  have ha := accurate a i
  rw [hab, dist_comm] at ha
  exact hi.not_ge ((dist_triangle _ (decode (code b) i) _).trans
    ((add_le_add ha (accurate b i)).trans_eq (two_mul ε).symm))

/-- The outgoing bit lower bound and the local output alphabet lower bound
are different statements. Local inputs outside the cut are held fixed. -/
theorem packing_bound [Fintype Λ] {X Y : V → Type} (P : Protocol S X Y)
    (A : Finset V) {v : V} (hv : v ∉ A) [Fintype (Y v)]
    (enc : Λ → ∀ u, X u) (outside : ∀ a b, ∀ u ∉ A, enc a u = enc b u)
    (target : Λ → I → Z) (decode : Y v → I → Z) {ε : ℝ}
    (accurate : ∀ a i, dist (decode (P.compute (enc a) v) i) (target a i) ≤ ε)
    (separated : ∀ a b, a ≠ b → ∃ i, 2 * ε < dist (target a i) (target b i)) :
    Nat.clog 2 (Fintype.card Λ) ≤ S.outBits A ∧ Fintype.card Λ ≤ Fintype.card (Y v) := by
  have hinj := packed_outputs_injective target (fun a => P.compute (enc a) v) decode
    accurate separated
  exact ⟨P.directional_bound A enc outside (fun _ _ h => hinj (h v hv)),
    Fintype.card_le_of_injective _ hinj⟩

/-- The grid has m possible integer values per coordinate, with the decoder
allowed to output real numbers. Take k levels spaced r apart in each coordinate.
The b bits of the local result are separate from the bits sent over the network. -/
theorem grid_bound [Fintype I] {m k r b : ℕ} {ε : ℝ}
    (P : Protocol S (fun _ => I → Fin m) (fun _ => Fin (2 ^ b)))
    (A : Finset V) {u v : V} (hu : u ∈ A) (hv : v ∉ A)
    (decode : Fin (2 ^ b) → I → ℝ)
    (accurate : ∀ x i, |decode (P.compute x v) i - ((x u i).val : ℝ)| ≤ ε)
    (fits : (k - 1) * r < m) (gap : 2 * ε < r) :
    Nat.clog 2 (k ^ Fintype.card I) ≤ S.outBits A ∧ Nat.clog 2 (k ^ Fintype.card I) ≤ b := by
  classical
  let sample (j : Fin k) : Fin m :=
    ⟨j.val * r, lt_of_le_of_lt (Nat.mul_le_mul_right r (by omega : j.val ≤ k - 1)) fits⟩
  let enc (a : I → Fin k) (w : V) (i : I) : Fin m :=
    if w = u then sample (a i) else ⟨0, (Nat.zero_le _).trans_lt fits⟩
  let target (a : I → Fin k) (i : I) : ℝ := (a i).val * (r : ℝ)
  have sep : ∀ a b, a ≠ b → ∃ i, 2 * ε < dist (target a i) (target b i) := by
    intro a b hab
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    have hdiff : (1 : ℝ) ≤ |((a i).val : ℝ) - (b i).val| := by
      have aux {m n : ℕ} (h : m < n) : (1 : ℝ) ≤ |(n : ℝ) - m| := by
        refine le_trans ?_ (le_abs_self _)
        rw [le_sub_iff_add_le, add_comm]
        exact_mod_cast Nat.succ_le_of_lt h
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with h | h
      · rw [abs_sub_comm]
        exact aux h
      · exact aux h
    refine ⟨i, ?_⟩
    unfold target
    rw [Real.dist_eq, ← sub_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ r from Nat.cast_nonneg r)]
    exact gap.trans_le (le_mul_of_one_le_left (Nat.cast_nonneg _) hdiff)
  have h := packing_bound P A hv enc (by
    intro a b w hw
    funext i
    simp [enc, show w ≠ u by rintro rfl; exact hw hu]) target decode (ε := ε) (by
      intro a i
      simpa [target, Real.dist_eq, enc, sample] using accurate (enc a) i) sep
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  exact ⟨h.1, Nat.clog_le_of_le_pow h.2⟩

/-- For p-bit integer coordinates and a uniform error smaller than half a unit,
every coordinate requires its full p bits both across the cut and in the output. -/
theorem fixed_precision_bound [Fintype I] {p b : ℕ} {ε : ℝ}
    (P : Protocol S (fun _ => I → Fin (2 ^ p)) (fun _ => Fin (2 ^ b)))
    (A : Finset V) {u v : V} (hu : u ∈ A) (hv : v ∉ A)
    (decode : Fin (2 ^ b) → I → ℝ)
    (accurate : ∀ x i, |decode (P.compute x v) i - ((x u i).val : ℝ)| ≤ ε)
    (gap : 2 * ε < 1) :
    p * Fintype.card I ≤ S.outBits A ∧ p * Fintype.card I ≤ b := by
  have fits : (2 ^ p - 1) * 1 < (2 : ℕ) ^ p := by
    rw [mul_one]
    exact Nat.sub_lt (pow_pos (by decide) _) (by decide)
  have h := grid_bound P A hu hv decode accurate fits (by simpa using gap)
  simpa only [← pow_mul, Nat.clog_pow _ _ (by decide : 1 < 2)] using h

/-- Strict separation is necessary. The targets 0 and 1 are exactly 2ε
apart when ε = 1/2, and the constant midpoint uses no messages or output bits. -/
theorem midpoint_example (N : Network V E) (A : Finset V) (u v : V) :
    ∃ (S : Schedule N 0) (P : Protocol S (fun _ => Fin 2) (fun _ => Fin 1))
      (decode : Fin 1 → ℝ), S.outBits A = 0 ∧
      ∀ x, |decode (P.compute x v) - ((x u).val : ℝ)| ≤ 1 / 2 := by
  let S : Schedule N 0 :=
    ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  let P : Protocol S (fun _ => Fin 2) (fun _ => Fin 1) :=
    ⟨fun _ => ⟨fun i => i.elim0, fun _ _ => 0⟩⟩
  refine ⟨S, P, fun _ => 1 / 2, ?_, ?_⟩
  · exact Finset.sum_eq_zero fun i _ => i.elim0
  · intro x
    rcases (show (x u).val = 0 ∨ (x u).val = 1 by omega) with h | h <;> norm_num [h]

end Approximation

#print axioms matmul_bound
#print axioms reshard_needed
#print axioms reshard_bound
#print axioms dispatch_needed
#print axioms dispatch_bound
#print axioms packed_outputs_injective
#print axioms packing_bound
#print axioms grid_bound
#print axioms fixed_precision_bound
#print axioms midpoint_example

end NATG.Applications
