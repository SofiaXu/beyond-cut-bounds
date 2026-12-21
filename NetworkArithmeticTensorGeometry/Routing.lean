import NetworkArithmeticTensorGeometry.Factorization
import NetworkArithmeticTensorGeometry.TreeSharing
import NetworkArithmeticTensorGeometry.NetworkTensor

/-! # Packing independent labels on a connected subnetwork

One alphabet per label is routed along its chosen connecting subgraph. All
uses of a physical link are combined by multiplying their dimensions. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks SiteTensor

namespace NATG

variable {V E J K : Type} [Fintype V] [Nonempty V] [Field K]

theorem prod_restricts {f g : J → TensorClass.{0} V K} (h : ∀ j, f j ≤ g j) (s : Finset J) :
    ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact SiteTensor.mul_mono (h j) ih

namespace SharedFamily
variable [Fintype J] (F : SharedFamily V J) (L : J → Finset E)

/-- Alphabet dimension on a link, including dimension one on unused links. -/
def load (e : E) := ∏ j with e ∈ L j, F.dim j

omit [Fintype V] [Nonempty V] in
theorem load_pos (e : E) : 0 < F.load L e := Finset.prod_pos fun j _ => F.positive j

end SharedFamily

namespace Network
variable [Fintype J] [Fintype E] [DecidableEq V] (N : Network V E)
  (F : SharedFamily V J) (L : J → Finset E)

theorem pack (K : Type) [Field K] :
    ofRaw (N.resource K (F.load L) (F.load_pos L)) =
    ∏ j, ∏ e ∈ L j, ofRaw (Raw.maskDiagonal K {N.left e, N.right e} (Fin (F.dim j))) := by
  rw [resource, SharedFamily.ofRaw_tensor]
  let φ := fun e => maskDiagonalHom K {N.left e, N.right e} (Finset.insert_nonempty _ _)
  change (∏ e, φ e (∏ j with e ∈ L j, F.dim j)) = ∏ j, ∏ e ∈ L j, φ e (F.dim j)
  simp_rw [map_prod, Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Finset.prod_filter]
  simp

/-- Feasibility is proved by constructing local restrictions, independently of all cuts. -/
theorem route_restriction (K : Type) [Field K] (hc : ∀ j, N.Connects (F.support j) (L j)) :
    Restricts (F.tensor K) (N.resource K (F.load L) (F.load_pos L)) := by
  rw [Restricts, ← ofRaw_le_iff, F.ofRaw_tensor, N.pack]
  apply prod_restricts
  intro j
  have : Nonempty (Fin (F.dim j)) := ⟨F.defaultAssignment j⟩
  exact N.maskDiagonal_le_wires K _ (F.occupied j) (hc j)

omit [Nonempty V] in
theorem cost_load :
    N.cost (F.load L) = ∑ j, (∑ e ∈ L j, N.price e) * bits (F.dim j) := by
  unfold cost SharedFamily.load
  simp_rw [bits_prod _ _ F.positive, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_filter, Finset.sum_mul]
  simp

/-- Attainable algebraic costs, without integer bit rounding. -/
def achievable (K : Type) [Field K] : Set ℝ :=
  {a | ∃ (D : E → ℕ) (hD : ∀ e, 0 < D e),
    Restricts (F.tensor K) (N.resource K D hD) ∧ N.cost D = a}

def routingCost := ∑ j, N.steiner N.price (F.support j) * bits (F.dim j)

theorem routingCost_mem (K : Type) [Field K] : N.routingCost F ∈ N.achievable F K := by
  let L := fun j => N.steinerLinks N.price (F.support j)
  exact ⟨_, F.load_pos L, N.route_restriction F L K (fun j => N.connects_steinerLinks _ _),
    N.cost_load F L⟩

theorem bounds (K : Type) [Field K] :
    N.cutBound (fun s => F.demand s.val) ≤ sInf (N.achievable F K) ∧
    sInf (N.achievable F K) ≤ N.routingCost F := by
  have hl : N.cutBound (fun s => F.demand s.val) ∈ lowerBounds (N.achievable F K) := by
    rintro _ ⟨D,hD,h,rfl⟩
    exact N.cut_bound_le_cost h
  have he := N.routingCost_mem F K
  exact ⟨le_csInf ⟨_,he⟩ hl, csInf_le ⟨_,hl⟩ he⟩

end Network
end NATG

#print axioms NATG.Network.route_restriction
#print axioms NATG.Network.routingCost_mem
#print axioms NATG.Network.bounds
