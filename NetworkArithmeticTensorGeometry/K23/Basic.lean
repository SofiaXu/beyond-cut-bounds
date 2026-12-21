import NetworkArithmeticTensorGeometry.Routing

/-! # Unit K₂,₃ with one binary demand on every within-group pair

Unit edge capacities cover every cut. Summing the three singleton cuts in
the larger group charges each edge once. Routing uses two edges per label.
-/

noncomputable section

namespace NATG.K23

abbrev Site := Fin 2 ⊕ Fin 3
abbrev Edge := Fin 2 × Fin 3

abbrev a : Site := .inl 0
abbrev b : Site := .inl 1
abbrev u : Site := .inr 0
abbrev v : Site := .inr 1
abbrev w : Site := .inr 2

/-- Unit prices, lengths and bandwidths. The left endpoint is in the two-site group. -/
def net : Network Site Edge where
  left e := .inl e.1
  right e := .inr e.2
  distinct _ := by simp
  connected := by
    let G : SimpleGraph Site := SimpleGraph.fromEdgeSet
      (Set.range (fun e : Edge => s(Sum.inl e.1, Sum.inr e.2)))
    have adj (i : Fin 2) (j : Fin 3) : G.Adj (.inl i) (.inr j) := ⟨⟨(i, j), rfl⟩, by simp⟩
    refine G.connected_iff_exists_forall_reachable.mpr ⟨a, ?_⟩
    rintro (i | j)
    · exact (adj 0 0).reachable.trans (adj i 0).reachable.symm
    · exact (adj 0 j).reachable
  length _ := 1
  length_pos _ := zero_lt_one
  price _ := 1
  price_nonneg _ := zero_le_one
  bandwidthLR _ := 1
  bandwidthLR_pos _ := zero_lt_one
  bandwidthRL _ := 1
  bandwidthRL_pos _ := zero_lt_one

/-- Four independent bits on `ab`, `uv`, `vw` and `wu`, respectively. -/
def target : SharedFamily Site (Fin 4) where
  support j := {![a, u, v, w] j, ![b, v, w, u] j}
  occupied _ := Finset.insert_nonempty _ _
  dim _ := 2
  positive _ := by decide

private theorem crossing_eq (S : Finset Site) :
    target.crossing S =
      Finset.univ.filter (fun j : Fin 4 => ¬ (![a, u, v, w] j ∈ S ↔ ![b, v, w, u] j ∈ S)) := by
  ext j
  simp only [SharedFamily.crossing, Finset.mem_filter, Finset.mem_univ, true_and, Splits,
    target, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]
  tauto

theorem demand_eq_card (S : Finset Site) :
    target.demand S = (target.crossing S).card := by
  have hd (j : Fin 4) : bits (target.dim j) = 1 := by norm_num [target, bits]
  simp [SharedFamily.demand, hd]

/-- With one bit on every edge the slack is `(r-s)(r-s+1)` over the integers.
Here `r` and `s` count the two groups on shore `S`. Includes both trivial cuts. -/
theorem cut_slack (S : Finset Site) :
    ((net.boundary S).card : ℤ) - (target.crossing S).card =
      ((S.toLeft.card : ℤ) - S.toRight.card) * ((S.toLeft.card : ℤ) - S.toRight.card + 1) := by
  revert S
  simp only [crossing_eq]
  decide

/-- Every integer and its successor have nonnegative product. -/
theorem unit_feasible :
    CutLP.Primal net.cutBoundary (fun c => target.demand c.val) (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun c => ?_⟩
  have hc : ((target.crossing c.val).card : ℤ) ≤ (net.boundary c.val).card := by
    rw [← sub_nonneg, cut_slack]
    generalize (c.val.toLeft.card : ℤ) - c.val.toRight.card = d
    rcases le_or_gt 0 d with hd | hd
    · exact mul_nonneg hd (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos hd.le (by omega)
  simp only [Network.cutBoundary, demand_eq_card, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

theorem singleton_crossing : ∀ k : Fin 3, (target.crossing {.inr k}).card = 2 := by
  simp only [crossing_eq]
  decide

theorem singleton_boundary : ∀ k : Fin 3, net.boundary {.inr k} = {(0, k), (1, k)} := by decide

private theorem singleton_bound {x : Edge → ℝ}
    (hx : CutLP.Primal net.cutBoundary (fun c => target.demand c.val) x) (j : Fin 3) :
    2 ≤ x (0, j) + x (1, j) := by
  have h := hx.2 ⟨{.inr j}, Finset.singleton_nonempty _, ⟨a, by simp [a]⟩⟩
  simpa [Network.cutBoundary, demand_eq_card, singleton_crossing, singleton_boundary] using h

/-- The three singleton cuts at `u,v,w` have disjoint boundaries covering every link. -/
theorem cutBound : net.cutBound (fun c => target.demand c.val) = 6 := by
  unfold Network.cutBound
  apply IsLeast.csInf_eq
  refine ⟨⟨_, unit_feasible, ?_⟩, ?_⟩
  · norm_num [net, Edge]
  · rintro _ ⟨x, hx, rfl⟩
    have h := Finset.sum_le_sum (s := Finset.univ) fun j _ => singleton_bound hx j
    simp only [net, one_mul, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [Finset.sum_add_distrib] at h
    exact h

private theorem unit_step {x y : Site} (h : net.skeleton.Adj x y) :
    net.stepLength s(x, y) = 1 := by
  obtain ⟨_, _, he⟩ := (net.stepLength_spec (net.bundle_nonempty h)).1
  exact he

/-- With no direct link and a common neighbor, exactly two unit links suffice. -/
private theorem two_hops (x y z : Site) (hne : x ≠ y) (hna : ¬net.skeleton.Adj x y)
    (hx : net.dist x z ≤ 1) (hy : net.dist y z ≤ 1) :
    net.steiner net.price {x, y} = 2 := by
  rw [show net.price = net.length from rfl, net.steiner_pair]
  apply le_antisymm
  · linarith only [net.dist_triangle x z y, net.dist_comm z y, hx, hy]
  · obtain ⟨i, hi, p, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne (net.shortestPath x y).val
    have hiy : i ≠ y := by rintro rfl; exact hna hi
    obtain ⟨j, hj, q, hq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hiy p
    rw [Network.dist, hp, hq]
    simpa [Network.walkLength, unit_step hi, unit_step hj, ← add_assoc, one_add_one_eq_two] using
      add_le_add_right (net.walkLength_nonneg q) 2

theorem routingCost : net.routingCost target = 8 := by
  have cross (i : Fin 2) (j : Fin 3) : net.dist (.inl i) (.inr j) ≤ 1 :=
    net.dist_le_length (i, j)
  have right (i j : Fin 3) (hne : i ≠ j) : net.steiner net.price {.inr i, .inr j} = 2 := by
    apply two_hops _ _ a (by simp [hne])
    · simp [Network.ends, net]
    · rw [net.dist_comm]; exact cross 0 i
    · rw [net.dist_comm]; exact cross 0 j
  have route (j : Fin 4) : net.steiner net.price (target.support j) = 2 := by
    fin_cases j
    · exact two_hops a b u (by decide)
        (by simp [Network.ends, net, a, b])
        (cross 0 0) (cross 1 0)
    · exact right 0 1 (by decide)
    · exact right 1 2 (by decide)
    · exact right 2 0 (by decide)
  simp only [Network.routingCost, route]
  norm_num [target, bits]

/-- This is an attainable single-resource price over any field. -/
theorem routing_mem (K : Type) [Field K] : 8 ∈ net.achievable target K :=
  routingCost ▸ net.routingCost_mem target K

#print axioms demand_eq_card
#print axioms cut_slack
#print axioms unit_feasible
#print axioms cutBound
#print axioms routingCost
#print axioms routing_mem

end NATG.K23
