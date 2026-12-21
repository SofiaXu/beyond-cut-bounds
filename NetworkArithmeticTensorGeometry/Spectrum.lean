import NetworkArithmeticTensorGeometry.Factorization
import NetworkArithmeticTensorGeometry.NetworkTensor
import NetworkArithmeticTensorGeometry.TreeSharing
import OAI.LinearAlgebra.SpectralBooks.WireCutRank
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Spectral prices on a fixed site set

All prices in a single bound use one normalized spectral point and one scale.
Zero distances are allowed between different sites. No four-point inequality
for arbitrary spectral points is assumed here.
-/

namespace NATG

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped NNReal

variable {V E J K : Type}

/-- Restrict a pseudodiversity to pairs, without imposing a global distance instance. -/
@[instance_reducible] def IsPseudoDiversity.pseudoMetricSpace [DecidableEq V]
    {δ : Finset V → ℝ} (h : IsPseudoDiversity δ) : PseudoMetricSpace V where
  dist x y := δ {x, y}
  dist_self x := h.zero_of_small _ (by simp)
  dist_comm x y := congrArg δ (Finset.pair_comm x y)
  dist_triangle x y z := by
    simpa only [Finset.singleton_union] using
      h.triangle {x} {y} {z} (Finset.singleton_nonempty y)

/-- Normalized, restriction-monotone semiring homomorphisms on the fixed site set. -/
abbrev SpectralPoint (V K : Type) [Fintype V] [Nonempty V] [Field K] :=
  ↥(normalizedSpectrum ((· ≤ ·) : TensorClass.{0} V K → _ → Prop))

namespace SpectralPoint

variable [Fintype V] [Nonempty V] [Field K] (φ : SpectralPoint V K)

/-- Nonzero tensors take values at least one, so this logarithm is well-defined. -/
def price (c : ℝ) (X : {X : Raw.{0} V K // X.coeff ≠ 0}) : ℝ := rawLogPrice φ c X.val

theorem positive_value (X : {X : Raw.{0} V K // X.coeff ≠ 0}) :
    0 < φ.val (ofRaw X.val) :=
  zero_lt_one.trans_le (one_le_raw_spectralValue φ X.val X.property)

theorem price_mono {c : ℝ} (hc : 0 ≤ c) {X Y : {X : Raw.{0} V K // X.coeff ≠ 0}}
    (h : X.val.Restricts Y.val) : φ.price c X ≤ φ.price c Y :=
  rawLogPrice_mono φ hc h

/-- The price of the common binary label. -/
abbrev diversity (c : ℝ) : Finset V → ℝ := maskDiagonalPrice φ c

variable [DecidableEq V] {c : ℝ}

/-- This includes empty support, even when the binary diagonal there is zero
in the ground field. Monotonicity and a singleton bound suffice. -/
theorem diversity_isPseudoDiversity (hc : 0 ≤ c) : IsPseudoDiversity (φ.diversity c) := by
  have mono := maskDiagonalPrice_mono φ hc
  refine ⟨maskDiagonalPrice_nonneg φ hc, ?_, mono, ?_⟩
  · intro A ha
    obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.mp ha
    exact le_antisymm ((mono hx).trans_eq (maskDiagonalPrice_singleton φ c x))
      (maskDiagonalPrice_nonneg φ hc A)
  · intro A B C hb
    obtain ⟨b, h⟩ := hb
    have sub : A ∪ C ⊆ (A ∪ B) ∪ (B ∪ C) :=
      Finset.union_subset_union Finset.subset_union_left Finset.subset_union_right
    exact (mono sub).trans (maskDiagonalPrice_union_le φ hc _ _
      ⟨b, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ h, Finset.mem_union_left _ h⟩⟩)

@[instance_reducible] def pseudoMetricSpace (hc : 0 ≤ c) : PseudoMetricSpace V :=
  (φ.diversity_isPseudoDiversity hc).pseudoMetricSpace

theorem dist_eq (hc : 0 ≤ c) (x y : V) :
    (φ.pseudoMetricSpace hc).dist x y = φ.diversity c {x, y} := rfl

/-- When all sites participate, the binary tensor is a sum of two scalar units. -/
theorem full_diagonal (V K : Type) [Fintype V] [Nonempty V] [Field K] :
    ofRaw (Raw.maskDiagonal K (Finset.univ : Finset V) (Fin 2)) = 1 + 1 := by
  classical
  let f : Fin 2 ≃ PUnit.{1} ⊕ PUnit.{1} := Fintype.equivOfCardEq (by simp)
  rw [ofRaw_maskDiagonal_equiv _ Finset.univ_nonempty f,
    ← ofRaw_one.{0} (K := K) (I := V), ← ofRaw_add, ofRaw_eq_iff]
  let e (i : V) : MaskLeg Finset.univ (PUnit.{1} ⊕ PUnit.{1}) i ≃ PUnit.{1} ⊕ PUnit.{1} :=
    ⟨fun x => x (Finset.mem_univ i), fun a _ => a, fun _ => rfl, fun _ => rfl⟩
  apply Raw.reindex_equivalent e
  intro x
  change ∀ i, MaskLeg Finset.univ (PUnit.{1} ⊕ PUnit.{1}) i at x
  simp only [Raw.maskDiagonal, Crossing.basisTensor, Fintype.sum_sum_type, Raw.one, Raw.add, sumCoeff,
    pushCoeff, Fintype.sum_unique]
  have heq (a : PUnit.{1} ⊕ PUnit.{1}) :
      x = (fun _ _ => a) ↔ (fun _ => a) = fun i => e i (x i) :=
    ⟨fun h => funext fun i => (congrFun (congrFun h i) _).symm,
      fun h => funext fun i => funext fun _ => (congrFun h i).symm⟩
  simp only [heq]
  all_goals rfl

omit [DecidableEq V] in
theorem diversity_univ (c : ℝ) : φ.diversity c Finset.univ = c := by
  simp [diversity, maskDiagonalPrice, rawLogPrice, full_diagonal, φ.property.2.2.1,
    φ.property.2.1, ← one_add_one_eq_two]

omit [DecidableEq V] in
/-- A normalized point exists exactly when there are at least two sites. -/
theorem nonempty_iff (V K : Type) [Fintype V] [Nonempty V] [Field K] :
    Nonempty (SpectralPoint V K) ↔ Nontrivial V := by
  classical
  constructor
  · rintro ⟨ψ⟩
    by_contra h
    let : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    have h0 := (ψ.diversity_isPseudoDiversity zero_le_one).zero_of_small Finset.univ
      (by simpa using Fintype.card_le_one_iff_subsingleton.mpr this)
    exact one_ne_zero ((ψ.diversity_univ 1).symm.trans h0)
  · intro h
    exact Set.nonempty_coe_sort.mpr (spectrum_nonempty V K)

omit [DecidableEq V] in
/-- Taking a logarithm turns independent products into sums of prices. -/
theorem logPrice_prod (c : ℝ) (s : Finset J) (f : J → Raw.{0} V K)
    (hf : ∀ j ∈ s, (f j).coeff ≠ 0) :
    c * Real.logb 2 (φ.val (∏ j ∈ s, ofRaw (f j)) : ℝ) = ∑ j ∈ s, rawLogPrice φ c (f j) := by
  have he : φ.val (∏ j ∈ s, ofRaw (f j)) = ∏ j ∈ s, φ.val (ofRaw (f j)) :=
    map_prod (normalizedSpectrum.toRingHom φ) (fun j => ofRaw (f j)) s
  rw [he, NNReal.coe_prod, Real.logb_prod, Finset.mul_sum]
  · rfl
  · intro j hj
    exact_mod_cast (φ.positive_value ⟨f j, hf j hj⟩).ne'

/-- The logarithmic price of independent labels, at one common spectral point. -/
theorem price_shared [Fintype J] (c : ℝ) (F : SharedFamily V J) :
    rawLogPrice φ c (F.tensor K) =
      ∑ j, φ.diversity c (F.support j) * bits (F.dim j) := by
  unfold rawLogPrice
  rw [F.ofRaw_tensor, φ.logPrice_prod]
  · exact Finset.sum_congr rfl fun j _ =>
      rawLogPrice_maskDiagonal φ c _ (F.occupied j) (F.positive j)
  · intro j _
    let : NeZero (F.dim j) := ⟨(F.positive j).ne'⟩
    exact Raw.maskDiagonal_ne_zero _ (F.occupied j) _

variable [Fintype E] (N : Network V E)

/-- The unit wire prices pay for one common binary label on every connecting subnetwork. -/
theorem diversity_le_wires (hc : 0 ≤ c) {A : Finset V} {L : Finset E}
    (h : N.Connects A L) :
    φ.diversity c A ≤ ∑ e ∈ L, φ.diversity c {N.left e, N.right e} := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · rw [(φ.diversity_isPseudoDiversity hc).zero_of_small _ (by simp)]
    exact Finset.sum_nonneg fun _ _ => maskDiagonalPrice_nonneg φ hc _
  let wire := fun e => Raw.maskDiagonal K {N.left e, N.right e} (Fin 2)
  have hne : ∀ e ∈ L, (wire e).coeff ≠ 0 := fun _ _ =>
    Raw.maskDiagonal_ne_zero _ (Finset.insert_nonempty _ _) _
  refine le_trans ?_ (φ.logPrice_prod c L wire hne).le
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.logb_le_logb_of_le (by norm_num)
  · exact_mod_cast φ.positive_value ⟨_, Raw.maskDiagonal_ne_zero _ ha (Fin 2)⟩
  · exact_mod_cast φ.property.2.2.2.2 _ _ (N.maskDiagonal_le_wires K (Fin 2) ha h)

/-- Edgewise domination at any scale implies domination on all terminal sets. -/
theorem diversity_le_steiner (hc : 0 ≤ c) {w : E → ℝ}
    (hw : ∀ e, φ.diversity c {N.left e, N.right e} ≤ w e) (A : Finset V) :
    φ.diversity c A ≤ N.steiner w A :=
  (φ.diversity_le_wires N hc (N.connects_steinerLinks w A)).trans
    (Finset.sum_le_sum fun e _ => hw e)

/-- The constraints on physical links and domination by all Steiner costs are equivalent. -/
theorem edge_domination_iff (hc : 0 ≤ c) (w : E → ℝ) :
    (∀ e, φ.diversity c {N.left e, N.right e} ≤ w e) ↔
      ∀ A, φ.diversity c A ≤ N.steiner w A := by
  refine ⟨fun hw => φ.diversity_le_steiner N hc hw, ?_⟩
  intro h e
  have adj : (N.selected {e}).Adj (N.left e) (N.right e) :=
    (N.selected_adj_iff _).mpr ⟨e, by simp, rfl⟩
  exact (h _).trans (by simpa using N.steiner_le w ((N.connects_pair _ _ _).mpr adj.reachable))

theorem pair_le_dist (hc : 0 ≤ c)
    (hw : ∀ e, φ.diversity c {N.left e, N.right e} ≤ N.length e) (u v : V) :
    φ.diversity c {u, v} ≤ N.dist u v :=
  (φ.diversity_le_steiner N hc hw _).trans_eq (N.steiner_pair _ _)

/-- A spectral certificate for any nonzero target supplied by one resource.
The edge budget here is the unit price, independent of the path lengths. -/
theorem price_le_cost (hc : 0 ≤ c)
    (hw : ∀ e, φ.diversity c {N.left e, N.right e} ≤ N.price e)
    {D : E → ℕ} {hd : ∀ e, 0 < D e} (X : {X : Raw.{0} V K // X.coeff ≠ 0})
    (h : X.val.Restricts (N.resource K D hd)) : φ.price c X ≤ N.cost D := by
  refine (rawLogPrice_mono φ hc h).trans ?_
  rw [Network.resource, φ.price_shared]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hw e) (bits_nonneg (hd e))

open scoped Classical in
private def cutOfSides (V K : Type) [Fintype V] [Nonempty V] [Field K] (S : Finset V)
    [Nonempty {v // v ∈ S}] [Nonempty {v // v ∉ S}] : SpectralPoint V K :=
  cutSpectrum (· ∈ S) K

open scoped Classical in
/-- A proper cut supplies an actual normalized point over every field. -/
def cut (K : Type) [Field K] (s : ProperCut V) : SpectralPoint V K := by
  let : Nonempty {v // v ∈ s.val} := s.property.1.to_subtype
  let : Nonempty {v // v ∉ s.val} := by
    obtain ⟨v, hv⟩ := s.property.2
    exact ⟨⟨v, Finset.mem_compl.mp hv⟩⟩
  exact cutOfSides V K s.val

theorem cut_price_shared [Fintype J] (K : Type) [Field K] (s : ProperCut V) (c : ℝ)
    (F : SharedFamily V J) :
    rawLogPrice (cut K s) c (F.tensor K) = c * F.demand s.val := by
  rw [rawLogPrice, F.demand_eq]
  have he : (cut K s).val (ofRaw (F.tensor K)) = (F.capacity s.val : ℝ≥0) := by
    rw [cut, cutOfSides, cutSpectrum_ofRaw]
    exact congrArg Nat.cast (F.rank_flatten s.val K)
  rw [he, NNReal.coe_natCast]
  rfl

open scoped Classical in
/-- Coincident sides give zero distance, even for distinct vertices. -/
theorem cut_diversity (K : Type) [Field K] (s : ProperCut V) {c : ℝ} (hc : 0 ≤ c)
    (A : Finset V) : (cut K s).diversity c A = if Splits s.val A then c else 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ha
  · rw [((cut K s).diversity_isPseudoDiversity hc).zero_of_small _ (by simp)]
    simp [Splits]
  let F : SharedFamily V Unit := ⟨fun _ => A, fun _ => ha, fun _ => 2, fun _ => by decide⟩
  have he := (cut K s).price_shared c F
  rw [cut_price_shared] at he
  by_cases h : Splits s.val A <;>
    simpa [F, SharedFamily.demand, SharedFamily.crossing, bits, h] using he.symm

end SpectralPoint

/-- The squared quadrilateral inequality, formulated for an arbitrary distance function. -/
def SquaredQuadrilateral (d : V → V → ℝ) : Prop :=
  ∀ a b u v, d a u ^ 2 + d b v ^ 2 ≤ d a b ^ 2 + d b u ^ 2 + d u v ^ 2 + d v a ^ 2

/-- A sum of four squared sides minus both squared diagonals is a squared norm. -/
theorem innerProduct_quadrilateral {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : V → H) : SquaredQuadrilateral (fun a b => dist (f a) (f b)) := by
  intro a b u v
  have h : 0 ≤ ‖(f a - f b) + (f u - f v)‖ ^ 2 := sq_nonneg _
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_comm] at h ⊢
  linarith

namespace Network

/-- Four vertices in cyclic order. The link indexed by i leads to i+1 modulo four. -/
def unitCycle4 : Network (Fin 4) (Fin 4) where
  left := id
  right i := i + 1
  distinct := by decide
  connected := by
    let G := SimpleGraph.fromEdgeSet (Set.range (fun i : Fin 4 => s(i, i + 1)))
    have adj (i : Fin 4) : G.Adj i (i + 1) :=
      ⟨⟨i, rfl⟩, (by decide : ∀ i : Fin 4, i ≠ i + 1) i⟩
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0, ?_⟩
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨.rfl, (adj 0).reachable, (adj 0).reachable.trans (adj 1).reachable,
      (adj 3).reachable.symm⟩
  length _ := 1
  length_pos _ := zero_lt_one
  price _ := 1
  price_nonneg _ := zero_le_one
  bandwidthLR _ := 1
  bandwidthLR_pos _ := zero_lt_one
  bandwidthRL _ := 1
  bandwidthRL_pos _ := zero_lt_one

namespace unitCycle4

variable {x y : Fin 4}

private theorem step (h : unitCycle4.skeleton.Adj x y) :
    unitCycle4.stepLength s(x, y) = 1 := by
  obtain ⟨_, _, he⟩ := (unitCycle4.stepLength_spec (unitCycle4.bundle_nonempty h)).1
  exact he

private theorem one_le (hne : x ≠ y) : 1 ≤ unitCycle4.dist x y := by
  obtain ⟨z, h, p, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne
    (unitCycle4.shortestPath x y).val
  rw [Network.dist, hp]
  simpa [walkLength, step h] using unitCycle4.walkLength_nonneg p

private theorem two_le (hne : x ≠ y) (hna : ¬unitCycle4.skeleton.Adj x y) :
    2 ≤ unitCycle4.dist x y := by
  obtain ⟨z, h, p, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne
    (unitCycle4.shortestPath x y).val
  have hzy : z ≠ y := by rintro rfl; exact hna h
  have h1 := (one_le hzy).trans (unitCycle4.dist_le_walkLength p)
  rw [Network.dist, hp]
  simpa [walkLength, step h, one_add_one_eq_two] using add_le_add_right h1 1

theorem side (i : Fin 4) : unitCycle4.dist i (i + 1) = 1 :=
  le_antisymm (unitCycle4.dist_le_length i) (one_le (unitCycle4.distinct i))

theorem diagonal (i : Fin 4) : unitCycle4.dist i (i + 1 + 1) = 2 := by
  apply le_antisymm
  · simpa only [side, one_add_one_eq_two] using unitCycle4.dist_triangle i (i + 1) (i + 1 + 1)
  · apply two_le ((by decide : ∀ i : Fin 4, i ≠ i + 1 + 1) i)
    rw [skeleton_adj_iff]
    simp only [ends, Sym2.eq_iff]
    exact (by decide : ∀ i : Fin 4, ¬∃ e : Fin 4,
      (e = i ∧ e + 1 = i + 1 + 1) ∨ (e = i + 1 + 1 ∧ e + 1 = i)) i

/-- The actual shortest-path metric on the unit four-cycle has 8 > 4. -/
theorem not_squaredQuadrilateral : ¬SquaredQuadrilateral unitCycle4.dist := by
  intro h
  have bad := h 0 1 2 3
  rw [show unitCycle4.dist 0 2 = 2 from diagonal 0,
    show unitCycle4.dist 1 3 = 2 from diagonal 1,
    show unitCycle4.dist 0 1 = 1 from side 0,
    show unitCycle4.dist 1 2 = 1 from side 1,
    show unitCycle4.dist 2 3 = 1 from side 2,
    show unitCycle4.dist 3 0 = 1 from side 3] at bad
  norm_num at bad


/-- Once contraction has been removed by scaling, the distortion of any
embedding into a space obeying the squared inequality is at least √2. -/
theorem distortion_sq_ge_two {d : Fin 4 → Fin 4 → ℝ} (hq : SquaredQuadrilateral d)
    {D : ℝ} (lower : ∀ x y, unitCycle4.dist x y ≤ d x y)
    (upper : ∀ x y, d x y ≤ D * unitCycle4.dist x y) : 2 ≤ D ^ 2 := by
  have diag (i : Fin 4) : (2 : ℝ) ^ 2 ≤ d i (i + 1 + 1) ^ 2 := by
    have h := lower i (i + 1 + 1)
    rw [diagonal] at h
    exact pow_le_pow_left₀ (by norm_num) h _
  have edge (i : Fin 4) : d i (i + 1) ^ 2 ≤ D ^ 2 := by
    have h := upper i (i + 1)
    rw [side, mul_one] at h
    exact pow_le_pow_left₀ ((unitCycle4.dist_nonneg _ _).trans (lower _ _)) h _
  have h02 : (2 : ℝ) ^ 2 ≤ d 0 2 ^ 2 := diag 0
  have h13 : (2 : ℝ) ^ 2 ≤ d 1 3 ^ 2 := diag 1
  have h01 : d 0 1 ^ 2 ≤ D ^ 2 := edge 0
  have h12 : d 1 2 ^ 2 ≤ D ^ 2 := edge 1
  have h23 : d 2 3 ^ 2 ≤ D ^ 2 := edge 2
  have h30 : d 3 0 ^ 2 ≤ D ^ 2 := edge 3
  linarith [hq 0 1 2 3]

theorem no_isometry_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : Fin 4 → H) : ¬∀ x y, Dist.dist (f x) (f y) = unitCycle4.dist x y := by
  intro h
  apply not_squaredQuadrilateral
  simpa only [SquaredQuadrilateral, h] using innerProduct_quadrilateral f

end unitCycle4
end Network

#print axioms SpectralPoint.price_mono
#print axioms SpectralPoint.diversity_isPseudoDiversity
#print axioms SpectralPoint.pseudoMetricSpace
#print axioms SpectralPoint.diversity_univ
#print axioms SpectralPoint.nonempty_iff
#print axioms SpectralPoint.price_shared
#print axioms SpectralPoint.diversity_le_steiner
#print axioms SpectralPoint.edge_domination_iff
#print axioms SpectralPoint.pair_le_dist
#print axioms SpectralPoint.price_le_cost
#print axioms SpectralPoint.cut_price_shared
#print axioms SpectralPoint.cut_diversity
#print axioms innerProduct_quadrilateral
#print axioms Network.unitCycle4.not_squaredQuadrilateral
#print axioms Network.unitCycle4.distortion_sq_ge_two
#print axioms Network.unitCycle4.no_isometry_real

end
end NATG
