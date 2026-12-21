import NetworkArithmeticTensorGeometry.Flattening
import NetworkArithmeticTensorGeometry.CutOptimization
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Algebraic resources and cut lower bounds

A physical link has one independent shared alphabet. The edge dimension is
a positive integer. Its logarithm need not be an integer bit count. -/

open OAI.LinearAlgebra.SpectralBooks
open scoped Classical
noncomputable section

namespace NATG
variable {V J E K : Type} [Fintype V] [Fintype E] [Fintype J] [DecidableEq V]

def bits (d : ℕ) : ℝ := Real.logb 2 d

theorem bits_nonneg {d : ℕ} (hd : 0 < d) : 0 ≤ bits d :=
  Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hd)

theorem bits_mono {d d' : ℕ} (hd : 0 < d) (h : d ≤ d') : bits d ≤ bits d' :=
  Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hd) (by exact_mod_cast h)

theorem bits_prod {I : Type} (s : Finset I) (d : I → ℕ) (hd : ∀ i, 0 < d i) :
    bits (∏ i ∈ s, d i) = ∑ i ∈ s, bits (d i) := by
  unfold bits
  rw [Nat.cast_prod, Real.logb_prod]
  exact fun i _ => Nat.cast_ne_zero.mpr (hd i).ne'

def SharedFamily.demand (F : SharedFamily V J) (S : Finset V) : ℝ :=
  ∑ j ∈ F.crossing S, bits (F.dim j)

omit [Fintype V] [DecidableEq V] in
theorem SharedFamily.demand_eq (F : SharedFamily V J) (S : Finset V) :
    F.demand S = bits (F.capacity S) := (bits_prod _ _ F.positive).symm

namespace Network
variable (N : Network V E)

/-- A single resource in the model, with one independent label per physical link. -/
def wires (D : E → ℕ) (hD : ∀ e, 0 < D e) : SharedFamily V E where
  support e := {N.left e, N.right e}
  occupied e := ⟨N.left e, by simp⟩
  dim := D
  positive := hD

abbrev resource (K : Type) [Field K] (D : E → ℕ) (hD : ∀ e, 0 < D e) :=
  (N.wires D hD).tensor K

def cost (D : E → ℕ) : ℝ := ∑ e, N.price e * bits (D e)

variable {D : E → ℕ} {hD : ∀ e, 0 < D e} {F : SharedFamily V J} [Field K]

theorem crossing_wires (S : Finset V) :
    (N.wires D hD).crossing S = N.boundary S := by
  ext e
  rw [mem_boundary_iff]
  simp only [SharedFamily.crossing, Finset.mem_filter, Finset.mem_univ, true_and, Splits,
    wires, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
  tauto

theorem rank_resource (S : Finset V) :
    flatRank S (N.resource K D hD) = ∏ e ∈ N.boundary S, D e := by
  have hr := (N.wires D hD).rank_flatten S K
  rw [N.crossing_wires] at hr
  exact hr

/-- T4, in integer units. No logarithm of zero is taken. -/
theorem cut_capacity (h : Restricts (F.tensor K) (N.resource K D hD)) (S : Finset V) :
    F.capacity S ≤ ∏ e ∈ N.boundary S, D e := by
  have hm := rank_flatten_mono S h
  rw [F.rank_flatten] at hm
  exact hm.trans_eq (N.rank_resource (D := D) (hD := hD) (K := K) S)

theorem cut_bits (h : Restricts (F.tensor K) (N.resource K D hD)) (S : Finset V) :
    F.demand S ≤ ∑ e ∈ N.boundary S, bits (D e) := by
  rw [F.demand_eq, ← bits_prod _ D hD]
  exact bits_mono (F.capacity_pos S) (N.cut_capacity h S)

theorem cut_feasible (h : Restricts (F.tensor K) (N.resource K D hD)) :
    CutLP.Primal N.cutBoundary (fun s => F.demand s.val) (bits ∘ D) :=
  ⟨fun e => bits_nonneg (hD e), fun s => N.cut_bits h s.val⟩

/-- T6, using the optimal continuous cut relaxation. -/
theorem cut_bound_le_cost (h : Restricts (F.tensor K) (N.resource K D hD)) :
    N.cutBound (fun s => F.demand s.val) ≤ N.cost D :=
  N.cutBound_le (N.cut_feasible h)

theorem weighted_cut [DecidableEq E] (h : Restricts (F.tensor K) (N.resource K D hD))
    {y : ProperCut V → ℝ} (hy : CutLP.Dual N.cutBoundary N.price y) :
    ∑ s, F.demand s.val * y s ≤ N.cost D :=
  CutLP.weak_duality (N.cut_feasible h) hy

end Network
end NATG

#print axioms NATG.Network.rank_resource
#print axioms NATG.Network.cut_capacity
#print axioms NATG.Network.cut_bits
#print axioms NATG.Network.weighted_cut
#print axioms NATG.Network.cut_bound_le_cost
