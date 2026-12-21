import NetworkArithmeticTensorGeometry.Arithmetic.BookLift
import NetworkArithmeticTensorGeometry.Arithmetic.Plane
import NetworkArithmeticTensorGeometry.Arithmetic.StretchLimit
import NetworkArithmeticTensorGeometry.Arithmetic.StretchValues
import NetworkArithmeticTensorGeometry.K23.GridEval

/-! # Congruence stretch on the doubled grid

An integer lift is chosen in the shared target's format. Only the sum of
the real outputs is integral. We compare the independent binary target
with the entire tagged real sum on the shared page, then use the other two
pages to bound the very same word selected in that sum.
-/

noncomputable section
open OAI.MatrixMultiplication OAI.LinearAlgebra.SpectralBooks SiteTensor SiteTensor.BookFactors
open OAI.MatrixMultiplication.Foundation PermutationStretch OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace NATG.K23

local notation "E" => EuclideanSpace ℝ (Option Unit)
local notation "B" => NoncentralGrid (Option Unit)
local notation "O" => coordinateCubeCorners (Option Unit) 1
local notation "D" => innerCubeWidth (Option Unit)

variable {l : ℕ}

private theorem grid_value {K : Type} [Field K] (H : SpectralPlacementPrices K E)
    {U : Type} {X Y : B l → Type} [Fintype U] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (T : Tensor K U (∀ i, X i) (∀ i, Y i)) (ht : T ≠ 0) :
    gridEvaluation H (bookProduct O T ht) = (pageEval H none).value T +
      (pageEval H (some false)).value T + (pageEval H (some true)).value T := by
  rw [gridEvaluation_eq H (Raw.withTrivial O (bookRaw T)) _ rfl, sumGridTensorPrices]
  simp only [pageEval_value]

private theorem grid_mono {x y : NonzeroProduct.{0} (DoubledGridSite (Option Unit) l) ℝ}
    (H : SpectralPlacementPrices ℝ E) (h : classOfProduct x ≤ classOfProduct y) :
    gridEvaluation H x ≤ gridEvaluation H y := by
  have hle (p) : gridPagePrice H p x ≤ gridPagePrice H p y :=
    (H.exists_spectralPrice_of_placement (gridPlacement (n := l) p)).choose_spec.1.mono h
  exact add_le_add (add_le_add (hle _) (hle _)) (hle _)

variable [RobustPrice]

/-- The prices obtained from the plane may vary with the cover. Uniformity
of the total budget on the three placements is sufficient. -/
private theorem cover_bound {R L J W Tag : Type}
    [Fintype R] [Nonempty R] [Fintype L] [Nonempty L] [Fintype J] [DecidableEq J]
    [Fintype W] [Nonempty W] [Fintype Tag] [Nonempty Tag] {A C : ℝ}
    (P Q : PrivateData (ZMod 2) (B l))
    (Tz : Tensor ℤ (R × P.Center × Q.Center) (∀ i, R × P.Leg i) (∀ i, R × Q.Leg i))
    (T : L → Tensor ℝ (R × P.Center × Q.Center) (∀ i, R × P.Leg i) (∀ i, R × Q.Leg i))
    (hmod : ∀ u x y, (Tz u x y : ZMod 2) = sharedTarget (R := R) P.coeff Q.coeff u x y)
    (hsum : ∀ u x y, (Tz u x y : ℝ) = ∑ i, T i u x y) (hT : ∀ i, T i ≠ 0)
    (ha : ∀ H : SpectralPlacementPrices (ZMod 2) E,
      A ≤ gridEvaluation H (bookProduct O (sharedTarget (R := R) P.coeff Q.coeff)
        (sharedTarget_ne_zero P.coeff_ne Q.coeff_ne)))
    (hc : ∀ H : SpectralPlacementPrices ℝ E, ∀ i, gridEvaluation H (bookProduct O (T i) (hT i)) ≤ C)
    (word : W ↪ (J → R)) (perm : Tag → Equiv.Perm J)
    (hcover : ∀ i j, ∃ t, word j ∘ perm t = word i) :
    (Fintype.card J : ℝ) * (A - 3 * D * Real.logb 2 (Fintype.card R)) +
        4 * D * Real.logb 2 (Fintype.card W) ≤
      Fintype.card J * C + D * Real.logb 2 (Fintype.card Tag) +
        3 * D * Fintype.card J * Real.logb 2 (Fintype.card L) := by
  have hl := Lift.independent O word perm hcover P.coeff Q.coeff Tz T hmod hsum
  have hn := independent_ne_zero (W := W) (J := J) P.coeff_ne Q.coeff_ne
  obtain ⟨F, H, h⟩ := hl.plane ((Raw.withTrivial_coeff_ne_zero_iff O _).mpr
    ((bookRaw_coeff_ne_zero_iff _).mpr hn)) (gridPlacement (n := l) none)
  rw [← pageEval_value, ← pageEval_value] at h
  obtain ⟨fa, fb, fc, _, _, fbc, fcb, fB, fC, fd, fdB, fdC⟩ := pageEval_laws F l
  obtain ⟨ga, gb, gc, gs, gs', gbc, gcb, gB, gC, _, _, gdC⟩ := pageEval_laws H l
  have hf := ha F
  rw [grid_value] at hf
  refine (stretch_lower (R := R) (J := J) (W := W) _ _ _ fa fb fc fbc fcb fB fC fd fdB fdC
    P.coeff_ne Q.coeff_ne hf).trans ((mul_le_mul_of_nonneg_left h (by norm_num)).trans ?_)
  refine stretch_upper _ _ _ ga gb gc gs gs' gbc gcb gB gC gdC T hT ?_ perm
  intro i
  simpa only [grid_value] using hc H i

/-- Uniform arithmetic ordinary-sum estimate, including the case of a
trivial shared alphabet (no joint diagonal factors). -/
theorem grid_bound (l : ℕ) : GridBound l := by
  intro x hx L y hL A b h₂ hR hLift
  obtain ⟨k, P, Q, rfl⟩ := hx
  rw [← bookProduct_sharedTarget] at hLift h₂
  let R := 2 ^ k
  have hpos : 0 < R := by unfold R; positivity
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  obtain ⟨j, hj⟩ := Finite.exists_max b
  obtain ⟨N, hN, hNL, Tz, T, hm, hs, ht⟩ := Lift.book_sum hLift
    (sharedTarget_ne_zero (R := Fin R) P.coeff_ne Q.coeff_ne)
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hu (H : SpectralPlacementPrices ℝ E) (i : Fin N) :
      gridEvaluation H (bookProduct O (T i) (ht i).1) ≤ b j := by
    obtain ⟨r, hr⟩ := (ht i).2
    exact (grid_mono H (x := bookProduct O (T i) (ht i).1) (y := y r) hr).trans
      ((hR H r).trans (hj r))
  have bound : A ≤ b j + 3 * D * Real.logb 2 N := by
    apply stretch_limit hpos
    intro m _ tags htags
    let W := BalancedWords R m
    have : Nonempty W := Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_right
      ((card_balancedWords_mul_factorial R m) ▸ Nat.factorial_pos _))
    let word : W ↪ (Fin (R * m) → Fin R) := ⟨Subtype.val, Subtype.val_injective⟩
    let perm : tags → Equiv.Perm (Fin (R * m)) := Subtype.val
    have cover (i j : W) : ∃ t, word j ∘ perm t = word i := by
      obtain ⟨t, ht, he⟩ := htags i j
      exact ⟨⟨t, ht⟩, he⟩
    have : Nonempty tags :=
      (cover (Classical.arbitrary W) (Classical.arbitrary W)).elim (fun t _ => ⟨t⟩)
    simpa only [Fintype.card_fin, Fintype.card_coe, Nat.cast_mul] using
      cover_bound P Q Tz T hm hs (fun i => (ht i).1) h₂ hu word perm cover
  refine ⟨j, bound.trans (add_le_add le_rfl ?_)⟩
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (by positivity) (Nat.cast_le.mpr hNL))
    (mul_nonneg (by norm_num) innerCubeWidth_pos.le)

#print axioms grid_bound
end NATG.K23
