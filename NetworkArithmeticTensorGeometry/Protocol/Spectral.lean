import NetworkArithmeticTensorGeometry.ProtocolResource
import NetworkArithmeticTensorGeometry.Asymptotic

/-! # Physical lower bounds from the entire network spectrum
A protocol may jointly encode all copies of a task. Its graph tensor is still
the tensor power of the one-copy graph, after a local change of coordinates. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks SiteTensor
namespace NATG.Protocol

variable {V E : Type} {X Y : V → Type} (f : (∀ v, X v) → ∀ v, Y v)

def batch (m : ℕ) (x : ∀ v, Fin m → X v) (v : V) (i : Fin m) :=
  f (fun u => x u i) v

variable [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (K : Type) [Field K]

theorem graph_nonzero [Fintype V] [∀ v, Nonempty (X v)] : (graphTensor K f).coeff ≠ 0 := by
  let x : ∀ v, X v := fun _ => Classical.choice inferInstance
  intro h
  have hl := congrFun h (fun v => (x v, f x v))
  simp [graphTensor] at hl
  exact (one_ne_zero : (1 : K) ≠ 0) hl

private def splitLeg (m : ℕ) (v : V) :
    ((Fin (m+1) → X v) × (Fin (m+1) → Y v)) ≃
      (X v × Y v) × (Fin m → X v) × (Fin m → Y v) :=
  (Equiv.prodCongr (Fin.consEquiv (fun _ => X v)).symm
    (Fin.consEquiv (fun _ => Y v)).symm).trans (Equiv.prodProdProdComm _ _ _ _)

variable [Fintype V] [Nonempty V]

theorem graph_batch (m : ℕ) :
    ofRaw (graphTensor K (batch f m)) = ofRaw (graphTensor K f) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, ← ofRaw_one, ofRaw_eq_iff]
    let e (v : V) : ((Fin 0 → X v) × (Fin 0 → Y v)) ≃ PUnit.{1} :=
      ⟨fun _ => PUnit.unit, fun _ => (Fin.elim0, Fin.elim0),
        fun _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0), fun _ => rfl⟩
    apply Raw.reindex_equivalent e
    intro z
    simp [graphTensor, Raw.one, funext_iff]
  | succ m ih =>
    rw [pow_succ', ← ih, ← ofRaw_mul, ofRaw_eq_iff]
    apply Raw.reindex_equivalent (splitLeg m)
    intro z
    change ∀ v, (Fin (m+1) → X v) × (Fin (m+1) → Y v) at z
    have eq : batch f (m+1) (fun v => (z v).1) = (fun v => (z v).2) ↔
        f (fun v => (z v).1 0) = (fun v => (z v).2 0) ∧
        batch f m (fun v => Fin.tail (z v).1) = (fun v => Fin.tail (z v).2) := by
      refine ⟨fun h => ⟨funext fun v => congrFun (congrFun h v) 0,
        funext fun v => funext fun i => congrFun (congrFun h v) i.succ⟩, ?_⟩
      rintro ⟨h0,ht⟩
      funext v i
      cases i using Fin.cases with
      | zero => exact congrFun h0 v
      | succ i => exact congrFun (congrFun ht v) i
    simp only [graphTensor, Raw.mul]
    split_ifs <;> simp only [one_mul, zero_mul] <;> try rfl
    all_goals
      first
      | rename_i a b c; exact (c ((eq.mp a).2)).elim
      | rename_i a b c; exact (b ((eq.mp a).1)).elim
      | rename_i a b c; exact (a (eq.mpr ⟨b,c⟩)).elim

variable [Fintype E] [DecidableEq V] [DecidableEq E] {N : Network V E}
    {n m : ℕ} {S : Schedule N n}
    (P : Protocol S (fun v => Fin m → X v) (fun v => Fin m → Y v))
    (correct : P.compute = batch f m)
include correct

theorem batch_realizes : N.Realizes (graphTensor K f) m S.dimension S.dimension_pos := by
  rw [Network.Realizes, ← graph_batch, ← correct]
  exact ofRaw_le_iff.mpr (P.restricts_resource K)

variable [∀ v, Nonempty (X v)]

theorem batch_cost (hm : 0 < m) :
    N.spectralCost (graphTensor K f) ≤ S.cost / m := by
  have h := N.blockPrices_subset (graphTensor K f) (graph_nonzero f K)
  apply csInf_le (N.spectralPrices_bddBelow _)
  exact h ⟨m,hm,S.dimension,S.dimension_pos,batch_realizes f K P correct,
    by rw [S.resource_cost]⟩

theorem batch_time (φ : SpectralPoint V K) {τ : Fin n → ℝ} (ht : S.Timing τ) :
    m * rawLogPrice φ 1 (graphTensor K f) ≤
      (∑ t, τ t) * ∑ e, N.wirePrice φ e * (N.bandwidthLR e + N.bandwidthRL e) := by
  refine (N.power_price_le _ (graph_nonzero f K) (batch_realizes f K P correct) φ).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [S.bits_dimension, mul_left_comm (∑ t, τ t)]
  exact mul_le_mul_of_nonneg_left (S.linkBits_le ht e) (N.wirePrice_nonneg φ e)

end NATG.Protocol

#print axioms NATG.Protocol.graph_batch
#print axioms NATG.Protocol.batch_cost
#print axioms NATG.Protocol.batch_time
