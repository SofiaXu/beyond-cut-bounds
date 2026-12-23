import NetworkArithmeticTensorGeometry.K23.GridLimit
import NetworkArithmeticTensorGeometry.K23.Book
import NetworkArithmeticTensorGeometry.Arithmetic.Powers

/-! # Finite-block costs from paired prices on the doubled grids

Apply the two metric limits to one fixed block and its one resource.
The mesh index is independent of the block length. All five labels are
selected before either price, and their images may coincide on coarse grids.
-/

noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.HyperbolicObstruction Filter
open scoped Topology Classical

namespace NATG.K23

local notation "E" => EuclideanSpace ℝ (Option Unit)

private def page : Site → Bool
  | .inl _ => false
  | .inr j => decide (j = 2)

private def coord : Site → E
  | .inl i => gridXY 1 (if i = 0 then -1 / 3 else 1 / 3)
  | .inr j => gridXY (if j = 0 then 0 else 2) 0

private theorem coord_mem (s : Site) : coord s ∈ coordinateCube (Option Unit) 2 := by
  intro j
  rcases s with i | i <;> cases j <;> fin_cases i <;> norm_num [coord, gridXY]

section

variable {K Y : Type} [Field K] [MetricSpace Y] {Q : SpectralPlacementPrices K Y}
    (C : SpectralCubeCharts (Option Unit) Q)

private def atSite (s : Site) := C.chart (page s) (coord s)

/-- For the spine points and the center we can use either private square. -/
private theorem dist_inner_sq (s t : Site) (hs : coord s ∈ coordinateCube (Option Unit) 1) :
    dist (atSite C s) (atSite C t) ^ 2 = dist (coord s) (coord t) ^ 2 := by
  have he : atSite C s = C.chart (page t) (coord s) := by
    unfold atSite
    cases page s <;> cases page t
    · rfl
    · exact C.agree hs
    · exact (C.agree hs).symm
    · rfl
  rw [he, atSite, C.dist_eq _ _ (coord_mem s) _ (coord_mem t)]

private theorem grid_edge (e : Edge) :
    dist (atSite C (net.left e)) (atSite C (net.right e)) = Real.sqrt 10 / 3 := by
  rcases e with ⟨i, j⟩
  have hi : coord (.inl i) ∈ coordinateCube (Option Unit) 1 := by
    intro k
    cases k <;> fin_cases i <;> norm_num [coord, gridXY]
  change dist (atSite C (.inl i)) (atSite C (.inr j)) = _
  apply (sq_eq_sq₀ dist_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 10 / 3)).mp
  rw [dist_inner_sq C _ _ hi, div_pow, Real.sq_sqrt (by norm_num)]
  fin_cases i <;> fin_cases j <;>
    norm_num [coord, gridXY, MetricProduct.dist_sq, Fintype.sum_option, Real.dist_eq]

private theorem grid_demand (hY : CATZero Y) :
    dist (atSite C a) (atSite C b) + dist (atSite C u) (atSite C v) +
      dist (atSite C v) (atSite C w) + dist (atSite C w) (atSite C u) = 20 / 3 := by
  have ha : coord a ∈ coordinateCube (Option Unit) 1 := by
    intro k
    cases k <;> norm_num [a, coord, gridXY]
  have hu : coord u ∈ coordinateCube (Option Unit) 1 := by
    intro k
    cases k <;> norm_num [u, coord, gridXY]
  have hab : dist (atSite C a) (atSite C b) = 2 / 3 := by
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)).mp
    rw [dist_inner_sq C _ _ ha]
    norm_num [a, b, coord, gridXY, MetricProduct.dist_sq, Fintype.sum_option, Real.dist_eq]
  have huv : dist (atSite C u) (atSite C v) = 2 := by
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
    rw [dist_inner_sq C _ _ hu]
    norm_num [u, v, coord, gridXY, MetricProduct.dist_sq, Fintype.sum_option, Real.dist_eq]
  have huw : dist (atSite C u) (atSite C w) = 2 := by
    apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
    rw [dist_inner_sq C _ _ hu]
    norm_num [u, w, coord, gridXY, MetricProduct.dist_sq, Fintype.sum_option, Real.dist_eq]
  have hvw : dist (atSite C v) (atSite C w) = 2 := grid_tip_distance C hY
  rw [hab, huv, hvw, dist_comm, huw]
  norm_num

/-- Evaluate every tensor and every binary pair at one price on the five
original sites. The placement itself is allowed to have repetitions. -/
private theorem placed_point (P : SpectralPlacementPrices K Y) (f : Site → Y) :
    ∃ (φ : SpectralPoint Site K) (c : ℝ), 0 ≤ c ∧
      (∀ T : Raw.{0} Site K, P.price T f = rawLogPrice φ c T) ∧
      ∀ i j : Site, i ≠ j → φ.diversity c {i, j} = dist (f i) (f j) := by
  obtain ⟨g, hg, hp⟩ := P.exists_spectralPrice_of_placement f
  have hex : ∃ (φ : SpectralPoint Site K) (c : ℝ), 0 ≤ c ∧
      ∀ T : Raw.{0} Site K, P.price T f = rawLogPrice φ c T := by
    rcases hg with rfl | ⟨φ, c, hc, rfl⟩
    · exact ⟨(spectrum_nonempty Site K).to_subtype.some, 0, le_rfl, fun T => by
        rw [hp, classPrice_zero, rawLogPrice, zero_mul]⟩
    · exact ⟨φ, c, hc.le, fun T => (hp T).trans (classPrice_scaled_log φ c _)⟩
  obtain ⟨φ, c, hc, h⟩ := hex
  refine ⟨φ, c, hc, h, ?_⟩
  intro i j hij
  let y : Fin 2 ↪ Site := ⟨![i, j], by
    intro p q
    fin_cases p <;> fin_cases q <;> simp [hij, hij.symm]⟩
  have hy : ∀ s, s ∈ ({i, j} : Finset Site) ↔ ∃ k, y k = s := by
    intro s
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_two]
    exact or_congr eq_comm eq_comm
  have he := h ((Raw.diagonal (Fin 2) K (Fin 2)).group y)
  rw [← P.group, P.wire, rawLogPrice, Raw.ofRaw_group_diagonal_eq_mask y _ hy] at he
  exact he.symm

private theorem grid_target_price (hY : CATZero Y) (n : ℕ) :
    Q.price ((target.copies n).tensor K) (atSite C) = (n : ℝ) * (20 / 3) := by
  obtain ⟨φ, c, _, hp, hd⟩ := placed_point Q (atSite C)
  rw [hp, φ.price_shared, Fintype.sum_prod_type]
  change (∑ _ : Fin n, ∑ j, φ.diversity c (target.support j) * bits (target.dim j)) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← φ.price_shared, price_target, hd a b (by decide), hd u v (by decide),
    hd v w (by decide), hd w u (by decide), grid_demand C hY]

private theorem grid_resource_rawLogPrice (φ : SpectralPoint Site K) (c : ℝ)
    (hw : ∀ i j : Site, i ≠ j → φ.diversity c {i, j} = dist (atSite C i) (atSite C j))
    (D : Edge → ℕ) (hd : ∀ e, 0 < D e) :
    rawLogPrice φ c (net.resource K D hd) = Real.sqrt 10 / 3 * net.cost D := by
  rw [Network.resource, φ.price_shared, Network.cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change φ.diversity c {net.left e, net.right e} * bits (D e) = _ * (1 * bits (D e))
  rw [hw _ _ (net.distinct e), grid_edge, one_mul]

private theorem grid_resource_price (D : Edge → ℕ) (hd : ∀ e, 0 < D e) :
    Q.price (net.resource K D hd) (atSite C) = Real.sqrt 10 / 3 * net.cost D := by
  obtain ⟨φ, c, _, hp, hw⟩ := placed_point Q (atSite C)
  rw [hp, grid_resource_rawLogPrice C φ c hw D hd]

/-- The two charts agree at the facet midpoint. Gathering there moves the
two spine labels by 1/3 each and the three remaining labels by 1 each. -/
private theorem grid_dist_midpoint (s : Site) :
    dist (atSite C s) (C.chart false (gridXY 1 0)) =
      Sum.elim (fun _ => (1 : ℝ) / 3) (fun _ => 1) s := by
  have h₁ : gridXY 1 0 ∈ coordinateCube (Option Unit) 1 := by
    intro k
    cases k <;> norm_num [gridXY]
  have h₂ : gridXY 1 0 ∈ coordinateCube (Option Unit) 2 := by
    intro k
    cases k <;> norm_num [gridXY]
  have he : C.chart false (gridXY 1 0) = C.chart (page s) (gridXY 1 0) := by
    cases page s
    · rfl
    · exact C.agree h₁
  rw [he, atSite, C.dist_eq _ _ (coord_mem s) _ h₂]
  have hn : 0 ≤ Sum.elim (fun _ => (1 : ℝ) / 3) (fun _ => 1) s := by
    cases s <;> norm_num
  apply (sq_eq_sq₀ dist_nonneg hn).mp
  rcases s with i | j
  · fin_cases i <;> norm_num [coord, gridXY, MetricProduct.dist_sq, Fintype.sum_option,
      Real.dist_eq]
  · fin_cases j <;> norm_num [coord, gridXY, MetricProduct.dist_sq, Fintype.sum_option,
      Real.dist_eq]

/-- The scale is the full binary diagonal price. Its five legs each cost one
bit per unit distance. The gathering point need not be an original site. -/
private theorem grid_scale_le (φ : SpectralPoint Site K) {c : ℝ}
    (hp : ∀ T : Raw.{0} Site K, Q.price T (atSite C) = rawLogPrice φ c T) :
    c ≤ 11 / 3 := by
  have hdiag : Q.price (Raw.diagonal Site K (Fin 2)) (atSite C) = c := by
    rw [hp]
    simpa only [SpectralPoint.diversity, maskDiagonalPrice, rawLogPrice,
      SpectralPoint.full_diagonal, ofRaw_diagonal_fin_eq_natCast, Nat.cast_ofNat,
      one_add_one_eq_two] using φ.diversity_univ c
  have h := Q.transport (Raw.diagonal Site K (Fin 2)) (atSite C)
    (fun _ => C.chart false (gridXY 1 0))
  rw [hdiag, Q.collapsed, Real.dist_eq, sub_zero] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  change ∑ s, dist (atSite C s) (C.chart false (gridXY 1 0)) *
    Real.logb 2 (Fintype.card (Fin 2)) = _
  norm_num [grid_dist_midpoint, Fintype.sum_sum_type]

/-- Evaluating the limiting price on a finite direct sum of resources selects a
maximizing summand and pays at most `(11 / 3) · log₂ |ι|` overhead. -/
private theorem grid_sum_resource_price {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : ι → Edge → ℕ) (hd : ∀ i e, 0 < D i e)
    (T : Raw.{0} Site K) (hT : ofRaw T = ∑ i : ι, ofRaw (net.resource K (D i) (hd i))) :
    ∃ i : ι, Q.price T (atSite C) ≤
      11 / 3 * Real.logb 2 (Fintype.card ι) +
        Real.sqrt 10 / 3 * net.cost (D i) := by
  obtain ⟨φ, c, hc, hp, hw⟩ := placed_point Q (atSite C)
  let R (i : ι) : Raw.{0} Site K := net.resource K (D i) (hd i)
  let v (i : ι) : ℝ := (φ.val (ofRaw (R i)) : ℝ)
  have hv_pos (i : ι) : 0 < v i := by
    have hnz : (R i).coeff ≠ 0 := fun h =>
      one_ne_zero (((net.wires (D i) (hd i)).coeff_term K
        (net.wires (D i) (hd i)).defaultAssignment).symm.trans (congrFun h _))
    exact_mod_cast φ.positive_value ⟨R i, hnz⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max v
  have hval : (φ.val (ofRaw T) : ℝ) = ∑ i : ι, v i := by
    have hsum : φ.val (ofRaw T) = ∑ i : ι, φ.val (ofRaw (R i)) := by
      rw [hT]
      exact map_sum (normalizedSpectrum.toRingHom φ) (fun i => ofRaw (R i)) Finset.univ
    rw [hsum, NNReal.coe_sum]
  have hsum_pos : 0 < ∑ i : ι, v i :=
    Finset.sum_pos (fun i _ => hv_pos i) Finset.univ_nonempty
  have hsum_le : ∑ i : ι, v i ≤ (Fintype.card ι : ℝ) * v i₀ := by
    calc
      ∑ i : ι, v i ≤ ∑ _i : ι, v i₀ := Finset.sum_le_sum fun i _ => hi₀ i
      _ = (Fintype.card ι : ℝ) * v i₀ := by simp
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hlog : Real.logb 2 (∑ i : ι, v i) ≤
      Real.logb 2 (Fintype.card ι) + Real.logb 2 (v i₀) := by
    refine (Real.logb_le_logb_of_le (by norm_num) hsum_pos hsum_le).trans_eq ?_
    exact Real.logb_mul hcard_pos.ne' (hv_pos i₀).ne'
  have hlog_card_nonneg : 0 ≤ Real.logb 2 (Fintype.card ι) :=
    Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr Fintype.card_pos)
  have hc_le : c ≤ 11 / 3 := grid_scale_le C φ hp
  refine ⟨i₀, ?_⟩
  rw [hp T, rawLogPrice, hval]
  calc
    c * Real.logb 2 (∑ i : ι, v i)
        ≤ c * (Real.logb 2 (Fintype.card ι) + Real.logb 2 (v i₀)) :=
      mul_le_mul_of_nonneg_left hlog hc
    _ = c * Real.logb 2 (Fintype.card ι) + rawLogPrice φ c (R i₀) := by
      rw [mul_add]; rfl
    _ = c * Real.logb 2 (Fintype.card ι) + Real.sqrt 10 / 3 * net.cost (D i₀) := by
      rw [grid_resource_rawLogPrice C φ c hw (D i₀) (hd i₀)]
    _ ≤ 11 / 3 * Real.logb 2 (Fintype.card ι) +
          Real.sqrt 10 / 3 * net.cost (D i₀) :=
      add_le_add (mul_le_mul_of_nonneg_right hc_le hlog_card_nonneg) le_rfl

end

/-- A comparison at every mesh implies the finite-block lower bound. Both
fields use the same mesh labels and the same limit of the mesh index. -/
theorem grid_cost_lower {n : ℕ} {D : Edge → ℕ} {hd : ∀ e, 0 < D e}
    (h : ∀ l : ℕ, ∀ σ : Site → DoubledGridSite (Option Unit) l,
      ∃ g₂ gR, Qualified (K := ZMod 2) (l := l) g₂ ∧ Qualified (K := ℝ) (l := l) gR ∧
        classPrice g₂ (ofRaw (((target.copies n).tensor (ZMod 2)).group σ)) ≤
          classPrice gR (ofRaw ((net.resource ℝ D hd).group σ))) :
    2 * Real.sqrt 10 * n ≤ net.cost D := by
  let σ := fun (l : ℕ) (i : Site) => gridLabel (page i) ⟨_, gridPoint_mem l (coord i)⟩
  choose g₂ gR hg₂ hgR hle using fun l => h l (σ l)
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨X, m, P, B, hX, hP⟩ := qualified_grid_limit hg₂ U hU
  obtain ⟨Y, m', Q, C, _, hQ⟩ := qualified_grid_limit hgR U hU
  have hlim : P.price ((target.copies n).tensor (ZMod 2)) (atSite B) ≤
      Q.price (net.resource ℝ D hd) (atSite C) :=
    le_of_tendsto_of_tendsto' (hP _ page coord) (hQ _ page coord) hle
  rw [grid_target_price B hX, grid_resource_price C] at hlim
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Real.sqrt 10 / 3)
  linarith only [hlim, congrArg (fun x : ℝ => x * n)
    (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10))]

/-- A comparison at every mesh against a nonempty finite direct sum of
resources implies that some summand pays at least `2√10 · n - (11 / √10) log₂ |ι|`. -/
theorem grid_cost_sum_lower {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {D : ι → Edge → ℕ} {hd : ∀ i e, 0 < D i e}
    (h : ∀ l : ℕ, ∀ σ : Site → DoubledGridSite (Option Unit) l,
      ∃ g₂ gR, Qualified (K := ZMod 2) (l := l) g₂ ∧ Qualified (K := ℝ) (l := l) gR ∧
        classPrice g₂ (ofRaw (((target.copies n).tensor (ZMod 2)).group σ)) ≤
          classPrice gR (groupClass σ (∑ i : ι, ofRaw (net.resource ℝ (D i) (hd i))))) :
    ∃ i : ι, 2 * Real.sqrt 10 * n - (11 / Real.sqrt 10) * Real.logb 2 (Fintype.card ι) ≤ net.cost (D i) := by
  let S : TensorClass.{0} Site ℝ := ∑ i : ι, ofRaw (net.resource ℝ (D i) (hd i))
  obtain ⟨T, hT⟩ := Quotient.exists_rep S
  change ofRaw T = ∑ i : ι, ofRaw (net.resource ℝ (D i) (hd i)) at hT
  let σ := fun (l : ℕ) (i : Site) => gridLabel (page i) ⟨_, gridPoint_mem l (coord i)⟩
  choose g₂ gR hg₂ hgR hle using fun l => h l (σ l)
  have hle' : ∀ l,
      classPrice (g₂ l) (ofRaw (((target.copies n).tensor (ZMod 2)).group (σ l))) ≤
        classPrice (gR l) (ofRaw (T.group (σ l))) := by
    intro l
    simpa only [← hT, groupClass_ofRaw] using hle l
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨X, m, P, B, hX, hP⟩ := qualified_grid_limit hg₂ U hU
  obtain ⟨Y, m', Q, C, _, hQ⟩ := qualified_grid_limit hgR U hU
  have hlim : P.price ((target.copies n).tensor (ZMod 2)) (atSite B) ≤
      Q.price T (atSite C) :=
    le_of_tendsto_of_tendsto' (hP _ page coord) (hQ T page coord) hle'
  obtain ⟨i, hi⟩ := grid_sum_resource_price C D hd T hT
  rw [grid_target_price B hX] at hlim
  refine ⟨i, ?_⟩
  have hcomb := hlim.trans hi
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Real.sqrt 10 / 3)
  have hsq : Real.sqrt 10 / 3 * (2 * Real.sqrt 10 * n) = (n : ℝ) * (20 / 3) := by
    have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
    ring_nf
    linarith [congrArg (fun x : ℝ => x * n) h10]
  have hscale : Real.sqrt 10 / 3 * (11 / Real.sqrt 10) = 11 / 3 := by
    have hpos : 0 < Real.sqrt 10 := by positivity
    field_simp
  rw [mul_sub, hsq, ← mul_assoc (Real.sqrt 10 / 3) (11 / Real.sqrt 10), hscale]
  linarith only [hcomb]

#print axioms grid_scale_le
#print axioms grid_cost_lower
#print axioms grid_cost_sum_lower

end NATG.K23
