import NetworkArithmeticTensorGeometry.Spectrum
import OAI.Computability.VPVNP.WireSpectrum

/-! # Transporting SpectralBooks points to the VPVNP wire formalism
The two developments use opposite argument orders for restriction. Direct
sums are implemented by coordinate pushforwards and local injections respectively.
-/
open OAI.LinearAlgebra.SpectralBooks SiteTensor OAI.Computability.VPVNP
open scoped Classical
noncomputable section
namespace NATG.SpectralPoint

variable {V K : Type} [Fintype V] [Nonempty V] [Field K]

def asRaw (T : WireTensor.Tensor.{0,0,0} K V) : Raw.{0} V K :=
  ⟨T.Basis, T.finiteBasis, T.coeff⟩

omit [Nonempty V] in
theorem transport_restriction {X Y : WireTensor.Tensor.{0,0,0} K V} (h : WireTensor.Restricts Y X) :
    ofRaw (asRaw X) ≤ ofRaw (asRaw Y) := by
  obtain ⟨L,hl⟩ := h
  refine ofRaw_le_iff.mpr ⟨L, fun x => ?_⟩
  refine (congrFun hl x).symm.trans ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Nonempty V] in
private theorem local_push {B C : V → Type} [∀ v, Fintype (B v)] [∀ v, DecidableEq (C v)] (f : ∀ v, B v → C v)
    (T : (∀ v, B v) → K) :
    WireTensor.applyLocal (fun v i b => if i = f v b then 1 else 0) T =
    pushCoeff (fun x i => f i (x i)) T := by
  funext y
  unfold WireTensor.applyLocal pushCoeff
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_boole]
  have h : (∀ i, y i = f i (x i)) ↔ (fun i => f i (x i)) = y :=
    ⟨fun e => (funext e).symm, fun e i => congrFun e.symm i⟩
  split_ifs <;> simp_all

omit [Nonempty V] in
theorem transport_directSum (T U : WireTensor.Tensor.{0,0,0} K V) :
    ofRaw (asRaw (WireTensor.directSum T U)) = ofRaw (asRaw T) + ofRaw (asRaw U) := by
  rw [← ofRaw_add]
  have hl := local_push (C := fun i => T.Basis i ⊕ U.Basis i) (fun _ x => Sum.inl x) T.coeff
  have hr := local_push (C := fun i => T.Basis i ⊕ U.Basis i) (fun _ x => Sum.inr x) U.coeff
  unfold asRaw WireTensor.directSum Raw.add sumCoeff
  dsimp only
  erw [hl, hr]
  rfl

def toWire (φ : SpectralPoint V K) : WireTensor.SpectralPoint K V where
  value T := φ.val (ofRaw (asRaw T))
  monotone h := φ.property.2.2.2.2 _ _ (transport_restriction h)
  value_unit := by
    change φ.val (ofRaw (Raw.one V K)) = 1
    rw [ofRaw_one, φ.property.2.1]
  value_zero T h := by
    rw [(ofRaw_eq_zero_iff _).mpr h, φ.property.1]
  value_directSum T U := by rw [transport_directSum, φ.property.2.2.1]
  value_tensorProduct T U := by
    change φ.val (ofRaw ((asRaw T).mul (asRaw U))) = _
    rw [ofRaw_mul, φ.property.2.2.2.1]

variable [DecidableEq V]

private def wireLeg {u v : V} (h : u ≠ v) (i : V) :
    MaskLeg {u,v} (Fin 2) i ≃ ((i = u → Fin 2) × (i = v → Fin 2)) where
  toFun x := (fun hu => x (by simp [hu]), fun hv => x (by simp [hv]))
  invFun y hi := if hu : i = u then y.1 hu else y.2 (by simpa [hu] using hi)
  left_inv x := by funext hi; split <;> rfl
  right_inv y := by
    apply Prod.ext
    · funext hi
      subst i
      simp
    · funext hi
      subst i
      simp [Ne.symm h]

omit [Nonempty V] in
theorem mask_eq_wire {u v : V} (h : u ≠ v) :
    ofRaw (Raw.maskDiagonal K {u,v} (Fin 2)) =
      ofRaw (asRaw (WireTensor.wire (k := K) u v (Fin 2))) := by
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (wireLeg h)
  intro x
  erw [Raw.maskDiagonal_coeff_at _ (show u ∈ ({u,v} : Finset V) by simp)]
  change ∀ i, MaskLeg {u,v} (Fin 2) i at x
  have he : (∀ i (hi : i ∈ ({u,v} : Finset V)), x i hi = x u (by simp)) ↔
      x u (by simp) = x v (by simp) := by
    refine ⟨fun e => (e v (by simp)).symm, fun e i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with h' | h'
    · subst i; rfl
    · obtain rfl := Finset.mem_singleton.mp h'
      exact e.symm
  simp only [he, asRaw, WireTensor.wire]
  split
  · symm; apply ite_eq_left; assumption
  · symm; apply ite_eq_right; assumption

theorem wire_distance (φ : SpectralPoint V K) (u v : V) :
    φ.toWire.wireDistance u v = φ.diversity 1 {u,v} := by
  by_cases h : u = v
  · subst u
    simp [WireTensor.SpectralPoint.wireDistance_self, diversity, maskDiagonalPrice_singleton]
  unfold diversity maskDiagonalPrice rawLogPrice
  rw [mask_eq_wire h, one_mul]
  rfl
end NATG.SpectralPoint

#print axioms NATG.SpectralPoint.transport_restriction
#print axioms NATG.SpectralPoint.transport_directSum
#print axioms NATG.SpectralPoint.toWire
#print axioms NATG.SpectralPoint.wire_distance
