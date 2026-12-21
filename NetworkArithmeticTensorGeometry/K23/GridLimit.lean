import NetworkArithmeticTensorGeometry.K23.GridQualified
import OAI.LinearAlgebra.SpectralBooks.GridPriceRealization
import OAI.LinearAlgebra.SpectralBooks.GridSpectralLimit
import OAI.LinearAlgebra.SpectralBooks.BinaryJointConvexity
import OAI.LinearAlgebra.SpectralBooks.CrossDistance
import OAI.LinearAlgebra.SpectralBooks.Theorem

/-! # From diagonal constraints on planar grids to the two limiting squares

The placement of any fixed tensor uses grid labels determined by its page
and coordinates alone. The two ground fields can therefore use the same
representatives and ultrafilter, even when their spectral prices differ.
-/

noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.HyperbolicObstruction Filter Set
open scoped Topology Classical

namespace NATG.K23

local notation "E" => EuclideanSpace ℝ (Option Unit)
variable {K : Type} [Field K]

/-- Give the finite price a metric realization and retain all its evaluations
in the CAT(0) extension. Several labels can represent the same point. -/
private theorem Qualified.realize {l : ℕ}
    {g : NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K →+ ℝ} (hg : Qualified g) :
    ∃ (X : Type) (_ : MetricSpace X) (P : SpectralPlacementPrices K X)
        (p : DoubledGridSite (Option Unit) l → X), CATZero X ∧
      ∀ T : Raw.{0} (DoubledGridSite (Option Unit) l) K,
        P.price T p = classPrice g (ofRaw T) := by
  have : Nonempty (coordinateCubeCorners (Option Unit) 1) :=
    (coordinateCubeCorners_nonempty _ _).to_subtype
  obtain ⟨A, j, _, hj⟩ := hg.spectral.exists_finite_metric_realization
  obtain ⟨X, m, P, ⟨e⟩, _, hX⟩ := A.prices.exists_complete_catZero_extension
  exact ⟨X, m, P, e.map ∘ j, hX, fun T => (e.price T j).trans (hj T)⟩

/-- Any sequence of qualified prices yields doubled spectral squares. Only
the diagonal hypotheses enter the construction of the charts. -/
theorem qualified_grid_limit
    {g : ∀ l : ℕ, NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) K →+ ℝ}
    (hg : ∀ l, Qualified (g l)) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ (Y : Type) (_ : MetricSpace Y) (Q : SpectralPlacementPrices K Y)
        (C : SpectralCubeCharts (Option Unit) Q), CATZero Y ∧
      ∀ {I : Type} [Fintype I] (T : Raw.{0} I K) (page : I → Bool) (x : I → E),
        Tendsto (fun l => classPrice (g l)
          (ofRaw (T.group fun i => gridLabel (page i) ⟨_, gridPoint_mem l (x i)⟩)))
          (U : Filter ℕ) (𝓝 (Q.price T fun i => C.chart (page i) (x i))) := by
  choose X m P p hX hp using fun l => (hg l).realize
  have hδ (l : ℕ) (S : Finset (DoubledGridSite (Option Unit) l)) (hS : S.Nonempty) :
      (P l).diagonal (S.image (p l)) = classPrice (g l) (ofRaw (gridSupportDiagonal K S)) :=
    (gridSupport_price (P l) S hS (p l)).symm.trans (hp l _)
  let G : DoubledGridPrices (Option Unit) X := {
    place := p
    diagonal := fun l => (P l).diagonal
    wire := fun l => (P l).diagonal_pair
    mono := fun l _ _ _ h => (P l).diagonal_mono h
    submod := fun l => (P l).intersectingSubmodular
    upper := fun l S hS => (hδ l S hS).trans_le ((hg l).upper S hS)
    private_eq := fun l k S hS hs => (hδ l S hS).trans ((hg l).private_eq k S hS hs)
    joint_eq := fun l => (hδ l _ ((gridLabels_nonempty (Option Unit) l false).mono
      Finset.subset_union_left)).trans (hg l).joint_eq }
  let o := fun l => p l gridCenter
  let Q := SpectralPlacementPrices.metricLimit (o := o) U P
  let C : SpectralCubeCharts (Option Unit) Q := {
    chart := G.family.chart U
    dist_eq := fun k _ hx _ hy => G.family.chart_dist U hU k hx hy
    agree := G.family.charts_agree U hU hX
    width := fun k S hS hc => (SpectralPlacementPrices.metricLimit_diagonal U P _).trans
      (G.chart_width hU k S hS hc)
    corner_union := (SpectralPlacementPrices.metricLimit_diagonal U P _).trans
      (G.chart_corner_union_price U) }
  refine ⟨_, _, Q, C, MetricLimit.catZero hX, ?_⟩
  intro I _ T page x
  let r := fun i => G.family.gridSection U (page i) (x i)
  apply (SpectralPlacementPrices.metricLimit_price_tendsto U P T r).congr
  intro l
  let σ := fun i => gridLabel (page i) ⟨_, gridPoint_mem l (x i)⟩
  exact ((P l).group T σ (p l)).trans (hp l _)

/-- The normal coordinate is indexed by `none`, the spine by `some ()`. -/
def gridXY (x y : ℝ) : E := WithLp.toLp 2 (fun i => Option.elim i x (fun _ => y))

open Book in
/-- The two outer tips have a common foot on the upper facet. The mixed
corner price gives the outward comparison for these very charts. -/
theorem grid_tip_distance {Y : Type} [MetricSpace Y] {Q : SpectralPlacementPrices K Y}
    (C : SpectralCubeCharts (Option Unit) Q) (hY : CATZero Y) :
    dist (C.chart false (gridXY 2 0)) (C.chart true (gridXY 2 0)) = 2 := by
  let e : E := EuclideanSpace.single none 1
  let v₀ : LiftSphere E := ⟨horizontal e, mem_sphere_zero_iff_norm.mpr (by simp [e, horizontal])⟩
  have hj : Q.JointlyConvexDiagonal hY :=
    Q.jointlyConvexDiagonal_of_raw hY (rawDiagonalJointConvexity K)
  have hcmp (p : E) (hp : p ∈ upperUnitCubeFacet none)
      (_ : ∀ j, j ≠ none → p j ∈ Ioo (-1 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      FacetOutwardComparison (widthSphereMeasure v₀) none
        (fun x => dist (C.chart true x) (C.chart false (p + r • e))) :=
    spectral_facetOutwardComparison (z := p + r • e) Q hY hj _ _ none v₀
      (C.dist_eq false) (C.dist_eq true) C.agree C.corner_union (Ultrafilter.of atTop)
      (Ultrafilter.of_le atTop) (fun n => 1 / ((n : ℝ) + 1)) (fun n => by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
      (outward_tip_mem_coordinateCube_two hp ⟨hr.1.le, hr.2⟩)
  have hf : gridXY 1 0 ∈ upperUnitCubeFacet none := by
    refine ⟨?_, rfl⟩
    rintro (_ | _) <;> norm_num [gridXY]
  have ht : gridXY 1 0 + (1 : ℝ) • e = gridXY 2 0 := by
    ext j
    cases j <;> norm_num [gridXY, e, PiLp.single_apply]
  have hd := doubled_cube_cross_distance (widthSphereMeasure v₀) (isCAT0_of_catZero hY)
    (C.dist_eq false) (C.dist_eq true) C.agree hcmp hf hf (r := 1) (s := 1)
    (by norm_num) (by norm_num)
  rw [ht, dist_self] at hd
  simpa [one_add_one_eq_two] using hd

#print axioms qualified_grid_limit
#print axioms grid_tip_distance

end NATG.K23
