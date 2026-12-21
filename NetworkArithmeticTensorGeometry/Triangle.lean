import NetworkArithmeticTensorGeometry.Routing
import Mathlib.Data.Nat.Sqrt

/-! # A one-resource gap on the unit triangle

Every label is shared by all three vertices. The continuous cut relaxation
splits each demand equally across its two boundary edges. Integer dimensions
can obstruct equality. For a single binary label the minimum is exactly two.
This example concerns one resource, with no claim about asymptotic rates.
-/

noncomputable section

namespace NATG.Triangle

/-- The three physical links are 01, 12 and 20, in this order. -/
def net : Network (Fin 3) (Fin 3) where
  left := id
  right i := i + 1
  distinct := by decide
  connected := by
    let G := SimpleGraph.fromEdgeSet (Set.range (fun i : Fin 3 => s(i, i + 1)))
    have adj (i : Fin 3) : G.Adj i (i + 1) :=
      ⟨⟨i, rfl⟩, (by decide : ∀ i : Fin 3, i ≠ i + 1) i⟩
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨.rfl, (adj 0).reachable, (adj 2).reachable.symm⟩
  length _ := 1
  length_pos _ := zero_lt_one
  price _ := 1
  price_nonneg _ := zero_le_one
  bandwidthLR _ := 1
  bandwidthLR_pos _ := zero_lt_one
  bandwidthRL _ := 1
  bandwidthRL_pos _ := zero_lt_one

private def single (i : Fin 3) : ProperCut (Fin 3) :=
  ⟨{i}, Finset.singleton_nonempty i, (by decide : ∀ i : Fin 3, ({i} : Finset (Fin 3))ᶜ.Nonempty) i⟩

private theorem boundary_zero : net.boundary {0} = {0, 2} := by decide
private theorem boundary_one : net.boundary {1} = {0, 1} := by decide
private theorem boundary_two : net.boundary {2} = {1, 2} := by decide

theorem boundary_card : ∀ s : ProperCut (Fin 3), (net.cutBoundary s).card = 2 := by decide

private theorem path_connects : net.Connects Finset.univ {0, 1} := by
  have h01 : (net.selected {0, 1}).Adj 0 1 :=
    (net.selected_adj_iff _).mpr ⟨0, by decide, rfl⟩
  have h12 : (net.selected {0, 1}).Adj 1 2 :=
    (net.selected_adj_iff _).mpr ⟨1, by decide, rfl⟩
  have h : ∀ v, (net.selected {0, 1}).Reachable 0 v := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨.rfl, h01.reachable, h01.reachable.trans h12.reachable⟩
  exact fun x _ y _ => (h x).symm.trans (h y)

variable {J K : Type} [Fintype J] {F : SharedFamily (Fin 3) J}

/-- Total number of joint assignments of the independent labels. -/
def dimension (F : SharedFamily (Fin 3) J) : ℕ := ∏ j, F.dim j

theorem dimension_pos (F : SharedFamily (Fin 3) J) : 0 < dimension F :=
  Finset.prod_pos fun j _ => F.positive j

section Families

variable (full : ∀ j, F.support j = Finset.univ)
include full

theorem capacity (s : ProperCut (Fin 3)) : F.capacity s.val = dimension F := by
  obtain ⟨u, hu⟩ := s.property.1
  obtain ⟨v, hv⟩ := s.property.2
  have h : Splits s.val Finset.univ :=
    ⟨⟨u, Finset.mem_univ _, hu⟩, ⟨v, Finset.mem_univ _, Finset.mem_compl.mp hv⟩⟩
  simp [SharedFamily.capacity, SharedFamily.crossing, full, h, dimension]

theorem demand (s : ProperCut (Fin 3)) : F.demand s.val = bits (dimension F) := by
  rw [F.demand_eq, capacity full]

/-- Half the logarithmic demand on every edge is feasible and optimal. -/
theorem continuous_optimum :
    net.cutBound (fun s => F.demand s.val) = 3 / 2 * bits (dimension F) := by
  unfold Network.cutBound
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨fun _ => bits (dimension F) / 2, ⟨fun _ =>
      div_nonneg (bits_nonneg (dimension_pos F)) (by norm_num), ?_⟩, ?_⟩
    · intro s
      dsimp
      rw [demand full, Finset.sum_const, boundary_card]
      simp
      linarith
    · simp [net]
      ring
  · rintro _ ⟨x, hx, rfl⟩
    have h (i : Fin 3) : bits (dimension F) ≤ ∑ e ∈ net.boundary {i}, x e := by
      rw [← demand full (single i)]
      exact hx.2 _
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [boundary_zero] at h0
    rw [boundary_one] at h1
    rw [boundary_two] at h2
    simp at h0 h1 h2
    simp [net, Fin.sum_univ_succ]
    linarith

/-- Sending the common labels along 01 and 12 realizes the tree upper bound. -/
theorem path_cost_mem (K : Type) [Field K] :
    2 * bits (dimension F) ∈ net.achievable F K := by
  let L := fun _ : J => ({0, 1} : Finset (Fin 3))
  have hc : ∀ j, net.Connects (F.support j) (L j) := by
    intro j
    rw [full]
    exact path_connects
  refine ⟨_, F.load_pos L, net.route_restriction F L K hc, ?_⟩
  rw [net.cost_load, dimension, bits_prod _ _ F.positive, Finset.mul_sum]
  simp [L, net, one_add_one_eq_two]

section Resource

variable [Field K] {D : Fin 3 → ℕ} {hD : ∀ i, 0 < D i}
variable (h : Restricts (F.tensor K) (net.resource K D hD))
include h

/-- The three cuts impose simultaneous constraints on the same three integers. -/
theorem pair_products :
    dimension F ≤ D 0 * D 2 ∧ dimension F ≤ D 0 * D 1 ∧ dimension F ≤ D 1 * D 2 := by
  have hp (i : Fin 3) : dimension F ≤ ∏ e ∈ net.boundary {i}, D e := by
    rw [← capacity full (single i)]
    exact net.cut_capacity h _
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  rw [boundary_zero] at h0
  rw [boundary_one] at h1
  rw [boundary_two] at h2
  simpa using And.intro h0 (And.intro h1 h2)

theorem two_nontrivial_edges (hd : 2 ≤ dimension F) :
    ∃ e f, e ≠ f ∧ 2 ≤ D e ∧ 2 ≤ D f := by
  have large {a b : ℕ} (hp : dimension F ≤ a * b) : 2 ≤ a ∨ 2 ≤ b := by
    by_contra! hn
    have hle : a * b ≤ 1 * 1 := Nat.mul_le_mul (by omega) (by omega)
    omega
  obtain ⟨h02, h01, h12⟩ := pair_products full h
  rcases large h01 with h0 | h1
  · rcases large h12 with h1 | h2
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨0, 2, by decide, h0, h2⟩
  · rcases large h02 with h0 | h2
    · exact ⟨0, 1, by decide, h0, h1⟩
    · exact ⟨1, 2, by decide, h1, h2⟩

/-- One of edges 0 and 1 must exceed k. The product on the other two
edges must still cover a full demand. -/
theorem product_lower {k : ℕ} (hk : k ^ 2 < dimension F) :
    dimension F * (k + 1) ≤ ∏ i, D i := by
  obtain ⟨h02, h01, h12⟩ := pair_products full h
  have large : k + 1 ≤ D 0 ∨ k + 1 ≤ D 1 := by
    by_contra! hn
    rw [pow_two] at hk
    exact hk.not_ge (h01.trans (Nat.mul_le_mul (by omega) (by omega)))
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change dimension F * (k + 1) ≤ D 0 * (D 1 * D 2)
  rcases large with h0 | h1
  · exact (Nat.mul_le_mul h12 h0).trans_eq (by ring)
  · exact (Nat.mul_le_mul h02 h1).trans_eq (by ring)

theorem integer_lower {k : ℕ} (hk : k ^ 2 < dimension F) :
    bits (dimension F * (k + 1)) ≤ net.cost D := by
  have hp : 0 < dimension F * (k + 1) := Nat.mul_pos (dimension_pos F) (by omega)
  have hm := bits_mono hp (product_lower full h hk)
  rw [bits_prod _ _ hD] at hm
  simpa [Network.cost, net] using hm

end Resource

/-- Unit prices turn minimization of cost into minimization of a positive
integer, so the one-resource infimum is attained for every full-support family. -/
theorem minimum_exists (K : Type) [Field K] :
    ∃ p : ℕ, 0 < p ∧ IsLeast (net.achievable F K) (bits p) := by
  classical
  let possible (p : ℕ) := ∃ (D : Fin 3 → ℕ) (hD : ∀ i, 0 < D i),
    Restricts (F.tensor K) (net.resource K D hD) ∧ (∏ i, D i) = p
  have h : ∃ p, possible p := by
    obtain ⟨D, hD, hr, _⟩ := path_cost_mem full K
    exact ⟨_, D, hD, hr, rfl⟩
  have cost_eq (D : Fin 3 → ℕ) (hD : ∀ i, 0 < D i) : net.cost D = bits (∏ i, D i) := by
    rw [bits_prod _ _ hD]
    simp [Network.cost, net]
  obtain ⟨D, hD, hr, hp⟩ := Nat.find_spec h
  have pos : 0 < Nat.find h := hp ▸ Finset.prod_pos (fun i _ => hD i)
  refine ⟨_, pos, ⟨D, hD, hr, (cost_eq D hD).trans (congrArg bits hp)⟩, ?_⟩
  rintro _ ⟨D', hD', hr', rfl⟩
  rw [cost_eq D' hD']
  exact bits_mono pos (Nat.find_min' h ⟨D', hD', hr', rfl⟩)

/-- Every nonsquare total dimension gives a strict one-resource gap over any field. -/
theorem nonsquare_gap (K : Type) [Field K] (hn : ∀ k : ℕ, k ^ 2 ≠ dimension F) :
    net.cutBound (fun s => F.demand s.val) < sInf (net.achievable F K) := by
  let k := Nat.sqrt (dimension F)
  have hlo : k ^ 2 < dimension F := lt_of_le_of_ne (Nat.sqrt_le' _) (hn _)
  have hhi : dimension F < (k + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have hlog : bits (dimension F) < bits ((k + 1) ^ 2) :=
    Real.logb_lt_logb (by norm_num) (by exact_mod_cast dimension_pos F) (by exact_mod_cast hhi)
  rw [continuous_optimum full]
  refine lt_of_lt_of_le (b := bits (dimension F * (k + 1))) ?_
    (le_csInf ⟨_, path_cost_mem full K⟩ ?_)
  · have he : bits (dimension F * (k + 1)) = bits (dimension F) + bits (k + 1) := by
      unfold bits
      rw [Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.mpr (dimension_pos F).ne')
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))]
    rw [he]
    have : bits (dimension F) < 2 * bits (k + 1) := by
      simpa [bits, Real.logb_pow] using hlog
    linarith
  · rintro _ ⟨D, hD, hr, rfl⟩
    exact integer_lower full hr hlo

end Families

/-- One common binary symbol at all three sites. -/
def binary : SharedFamily (Fin 3) Unit where
  support _ := Finset.univ
  occupied _ := Finset.univ_nonempty
  dim _ := 2
  positive _ := by decide

theorem binary_cutBound : net.cutBound (fun s => binary.demand s.val) = 3 / 2 := by
  simpa [dimension, binary, bits] using continuous_optimum (F := binary) (fun _ => rfl)

theorem binary_minimum (K : Type) [Field K] : IsLeast (net.achievable binary K) 2 := by
  have hf : ∀ j, binary.support j = Finset.univ := fun _ => rfl
  have hd : dimension binary = 2 := by simp [dimension, binary]
  refine ⟨by simpa [hd, bits] using path_cost_mem hf K, ?_⟩
  rintro _ ⟨D, hD, hr, rfl⟩
  have he : bits (dimension binary * (1 + 1)) = 2 := by
    rw [hd, bits, Nat.cast_mul, Real.logb_mul] <;> norm_num
  rw [← he]
  exact integer_lower hf hr (by rw [hd]; norm_num)

/-- The continuous cut LP cannot in general be substituted for the minimum
algebraic cost of a single network resource. -/
theorem binary_gap (K : Type) [Field K] :
    net.cutBound (fun s => binary.demand s.val) < sInf (net.achievable binary K) := by
  rw [binary_cutBound, (binary_minimum K).csInf_eq]
  norm_num

#print axioms continuous_optimum
#print axioms path_cost_mem
#print axioms pair_products
#print axioms two_nontrivial_edges
#print axioms product_lower
#print axioms integer_lower
#print axioms minimum_exists
#print axioms nonsquare_gap
#print axioms binary_cutBound
#print axioms binary_minimum
#print axioms binary_gap

end NATG.Triangle
