import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Powerset
import NetworkArithmeticTensorGeometry.CutLP
import NetworkArithmeticTensorGeometry.Network

/-!
# Optimal cut lower bound for a connected network

Both orientations of a proper cut are indexed. Each has its own multiplier,
and both use the same price budget on any crossing physical link.
-/

namespace NATG

abbrev ProperCut (V : Type) [Fintype V] [DecidableEq V] :=
  {S : Finset V // S.Nonempty ∧ Sᶜ.Nonempty}

namespace Network

noncomputable section

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (N : Network V E)

def cutBoundary (c : ProperCut V) : Finset E := N.boundary c.val

/-- Continuous minimum over feasible link capacities for the specified demands. -/
def cutBound (d : ProperCut V → ℝ) : ℝ :=
  sInf {a : ℝ | ∃ x, CutLP.Primal N.cutBoundary d x ∧ (∑ e, N.price e * x e) = a}

variable [DecidableEq E]

/-- Connectivity provides a nonempty boundary for every proper cut. -/
theorem cutLP_strong_duality (d : ProperCut V → ℝ) :
    ∃ x y, CutLP.OptimalPair N.cutBoundary N.price d x y :=
  CutLP.strong_duality _ _ _ (fun c => N.boundary_nonempty _ c.property.1 c.property.2)
    N.price_nonneg

theorem cutBound_eq_of_optimal {d : ProperCut V → ℝ} {x : E → ℝ} {y : ProperCut V → ℝ}
    (h : CutLP.OptimalPair N.cutBoundary N.price d x y) :
    N.cutBound d = ∑ e, N.price e * x e := by
  unfold cutBound
  apply IsLeast.csInf_eq
  refine ⟨⟨x, h.primal, rfl⟩, ?_⟩
  rintro _ ⟨x', hx', rfl⟩
  exact h.minimum _ hx'

omit [DecidableEq E] in
/-- Any link allocation covering every cut has at least the optimal continuous cost. -/
theorem cutBound_le {d : ProperCut V → ℝ} {x : E → ℝ}
    (hx : CutLP.Primal N.cutBoundary d x) :
    N.cutBound d ≤ ∑ e, N.price e * x e := by
  classical
  obtain ⟨_, _, h⟩ := N.cutLP_strong_duality d
  rw [N.cutBound_eq_of_optimal h]
  exact h.minimum _ hx

/-- Every feasible weighting provides a lower bound, with no positivity assumption on demand. -/
theorem le_cutBound {d y : ProperCut V → ℝ} (hy : CutLP.Dual N.cutBoundary N.price y) :
    ∑ c, d c * y c ≤ N.cutBound d := by
  obtain ⟨_, _, h⟩ := N.cutLP_strong_duality d
  rw [N.cutBound_eq_of_optimal h]
  exact CutLP.weak_duality h.primal hy

/-- The best weighted-cut certificate is sharp for the continuous relaxation. -/
theorem cutBound_eq_dual (d : ProperCut V → ℝ) :
    N.cutBound d =
      sSup {a : ℝ | ∃ y, CutLP.Dual N.cutBoundary N.price y ∧ (∑ c, d c * y c) = a} := by
  obtain ⟨x, y, h⟩ := N.cutLP_strong_duality d
  rw [N.cutBound_eq_of_optimal h, h.value_eq, eq_comm]
  apply IsGreatest.csSup_eq
  refine ⟨⟨y, h.dual, rfl⟩, ?_⟩
  rintro _ ⟨y', hy', rfl⟩
  exact h.maximum _ hy'

#print axioms cutLP_strong_duality
#print axioms cutBound_eq_dual

end

end Network
end NATG
