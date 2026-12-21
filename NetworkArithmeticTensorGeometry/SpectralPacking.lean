import NetworkArithmeticTensorGeometry.Spectrum
import OAI.LinearAlgebra.SpectralBooks.GroundFieldComparison

/-! # Absorbing constant direct-sum overhead in a single connected resource -/
noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped NNReal
namespace NATG
variable {V E K J : Type} [Fintype V] [Nonempty V] [Fintype E] [Field K]

omit [Nonempty V] in
theorem SharedFamily.nonzero [Fintype J] (F : SharedFamily V J) (K : Type) [Field K] :
    (F.tensor K).coeff ≠ 0 := by
  intro h
  exact one_ne_zero ((F.coeff_term K F.defaultAssignment).symm.trans (congrFun h _))

theorem full_mask_nat (V K : Type) [Fintype V] [Nonempty V] [Field K] (c : ℕ) :
    ofRaw (Raw.maskDiagonal K (Finset.univ : Finset V) (Fin c)) =
      (c : TensorClass.{0} V K) := by
  classical
  rw [← ofRaw_diagonal_fin_eq_natCast, ofRaw_eq_iff]
  let e (v : V) : MaskLeg Finset.univ (Fin c) v ≃ Fin c :=
    ⟨fun x => x (Finset.mem_univ v), fun a _ => a, fun _ => rfl, fun _ => rfl⟩
  apply Raw.reindex_equivalent e
  intro x
  change ∀ v, MaskLeg Finset.univ (Fin c) v at x
  simp only [Raw.maskDiagonal, Raw.diagonal, Crossing.basisTensor]
  have heq (a : Fin c) :
      x = (fun _ _ => a) ↔ (fun i => e i (x i)) = fun _ => a :=
    ⟨fun h => funext fun i => congrFun (congrFun h i) _,
      fun h => funext fun i => funext fun _ => congrFun h i⟩
  simp only [heq]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs <;> first | rfl | contradiction

namespace Network
variable [DecidableEq V] (N : Network V E)

theorem nat_le_resource (K : Type) [Field K] {c : ℕ} (hc : 0 < c) :
    (c : TensorClass.{0} V K) ≤ ofRaw (N.resource K (fun _ => c) (fun _ => hc)) := by
  let : NeZero c := ⟨hc.ne'⟩
  rw [← full_mask_nat, resource, SharedFamily.ofRaw_tensor]
  exact N.maskDiagonal_le_wires K (Fin c) Finset.univ_nonempty (N.connects_univ _)

theorem pack_power (K : Type) [Field K] {c : ℕ} (hc : 0 < c) (n : ℕ)
    {D : E → ℕ} (hd : ∀ e, 0 < D e) :
    c • ofRaw (N.resource K D hd) ^ n ≤
      ofRaw (N.resource K (fun e => c * D e ^ n) (fun e => Nat.mul_pos hc (pow_pos (hd e) _))) := by
  rw [nsmul_eq_mul]
  refine (SiteTensor.mul_mono (N.nat_le_resource K hc) le_rfl).trans ?_
  unfold resource
  rw [SharedFamily.ofRaw_tensor, SharedFamily.ofRaw_tensor, SharedFamily.ofRaw_tensor]
  let f := fun e => maskDiagonalHom K {N.left e, N.right e} (Finset.insert_nonempty _ _)
  change (∏ e, f e c) * (∏ e, f e (D e)) ^ n ≤ ∏ e, f e (c * D e ^ n)
  simp only [map_mul, map_pow, Finset.prod_mul_distrib, Finset.prod_pow]
  exact le_rfl

/-- The strict comparison theorem has no additional spectral or fixed-point hypothesis. -/
theorem amplify {X : TensorClass.{0} V K} (hx : X ≠ 0)
    {D : E → ℕ} (hd : ∀ e, 0 < D e)
    (hg : ∀ φ : SpectralPoint V K, φ.val X < φ.val (ofRaw (N.resource K D hd))) :
    ∃ c : ℕ, ∃ hc : 0 < c, ∀ n : ℕ, 0 < n →
      X ^ n ≤ ofRaw (N.resource K (fun e => c * D e ^ n)
        (fun e => Nat.mul_pos hc (pow_pos (hd e) _))) := by
  have hy : ofRaw (N.resource K D hd) ≠ 0 :=
    (ofRaw_eq_zero_iff _).not.mpr ((N.wires D hd).nonzero K)
  obtain ⟨c,hc,h⟩ := strictSpectralComparison V K _ _ hx hy hg
  exact ⟨c,hc,fun n hn => (h n hn).trans (N.pack_power K hc n hd)⟩

end Network
end NATG

#print axioms OAI.LinearAlgebra.SpectralBooks.SiteTensor.strictSpectralComparison
#print axioms NATG.full_mask_nat
#print axioms NATG.Network.pack_power
#print axioms NATG.Network.amplify
