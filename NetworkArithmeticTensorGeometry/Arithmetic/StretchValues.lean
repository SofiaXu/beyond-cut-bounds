import OAI.LinearAlgebra.SpectralBooks.StretchEstimate

/-! # The two sides of an arithmetic permutation stretch

Only the *total* of the three page prices needs a uniform bound. This
allows the two evaluations to come from different fields and to depend
on the balanced-word cover.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks OAI.MatrixMultiplication.Foundation
open PermutationStretch PermutationControl
open scoped Classical

namespace NATG

variable {K : Type} [Field K] {B C U V J : Type} [Fintype B] [Fintype C]
    {X : B → Type} {Y : C → Type} [Fintype U] [Fintype V]
    [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)] [Fintype J] [DecidableEq J]

omit [Fintype B] [Fintype C] [Fintype U] [Fintype V] [∀ b, Fintype (X b)]
  [∀ c, Fintype (Y c)] [DecidableEq J] in
theorem independent_ne_zero {W : Type} [Nonempty W]
    {P : U → (∀ b, X b) → K} {Q : V → (∀ c, Y c) → K} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    independent (W := W) (M := J) P Q ≠ 0 := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hP
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hu
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hQ
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hv
  let w := Classical.arbitrary W
  intro h
  have he := congrFun (congrFun (congrFun h (w,w,fun _ => u,fun _ => v))
    (fun b => (w,fun _ => x b))) (fun c => (w,fun _ => y c))
  change P u x ≠ 0 at hx
  change Q v y ≠ 0 at hy
  simp [independent, privatePower, diagonalCoeff, hx, hy] at he

theorem stretch_lower {R W : Type} [Fintype R] [Nonempty R] [Fintype W] [Nonempty W]
    {D A : ℝ} (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (hbc : b.MonoGroupedC) (hcb : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hd : a.value (diagAll (K := K) B C (Fin 2)) = D)
    (hdB : a.value (diagB (K := K) B C (Fin 2)) = D)
    (hdC : a.value (diagC (K := K) B C (Fin 2)) = D)
    {P : U → (∀ i, X i) → K} {Q : V → (∀ i, Y i) → K} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hA : let S := sharedTarget (R := R) P Q
      A ≤ a.value S + b.value S + c.value S) :
    (Fintype.card J : ℝ) * (A - 3 * D * Real.logb 2 (Fintype.card R)) +
        4 * D * Real.logb 2 (Fintype.card W) ≤
      2 * a.value (independent (W := W) (M := J) P Q) := by
  have nz {I : Type} : diagonalCoeff (K := K) (B := I) (W := R) ≠ 0 := by
    intro hz
    let w := Classical.arbitrary R
    simpa [diagonalCoeff] using congrFun (congrFun hz w) (fun _ => w)
  have had := value_diagAll_eq_logb a ha R
  have hbd := (hbc.value_diagAll_eq_diagB R).trans ((hagB _ nz).trans (value_diagB_eq_logb a ha R))
  have hcd := (hcb.value_diagAll_eq_diagC R).trans ((hagC _ nz).trans (value_diagC_eq_logb a ha R))
  rw [hd] at had
  rw [hdB] at hbd
  rw [hdC] at hcd
  have hi := sharedTarget_increment (R := R) a b c ha hb hc P Q hP hQ had hbd hcd
    (hagB P hP) (hbc.value_placeC_eq_zero hb Q hQ) (hcb.value_placeB_eq_zero hc P hP) (hagC Q hQ)
  have he := value_independent_eq_sharedTarget_sub (M := J) (W := W)
    a ha (a.wordProductAdditive_of_binaryProductAdditive ha) P Q hP hQ had
    (by rw [value_diagB_eq_logb a ha, hdB]) (value_diagC_eq_logb a ha W)
  rw [hdC] at he
  rw [he]
  dsimp only at hA
  rw [add_assoc, hi] at hA
  linarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]

private theorem slice_le (a b c : SitePriceEval K B C) (ha : a.BinaryProductAdditive)
    (hb : b.MonoGroupedC) (hc : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (T : Tensor K U (∀ b, X b) (∀ c, Y c)) (h : T ≠ 0) : a.value T ≤ b.value T + c.value T := by
  refine collapsed_slice_price_le a b c ha hb hc T h ?_ ?_
  · exact (hagB (fun (p : U × (∀ c, Y c)) x => T p.1 x p.2) (fun hz =>
      h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,y)) x))).symm
  · exact (hagC (fun (p : U × (∀ b, X b)) y => T p.1 p.2 y) (fun hz =>
      h (funext fun u => funext fun x => funext fun y => congrFun (congrFun hz (u,x)) y))).symm

/-- Use the same word for the two upper estimates. Its letters may be
bounded after adding the three prices. -/
theorem stretch_upper {L Tag : Type} [Fintype L] [Nonempty L] [Fintype Tag] [Nonempty Tag]
    {D A : ℝ} (a b c : SitePriceEval K B C)
    (ha : a.BinaryProductAdditive) (hb : b.BinaryProductAdditive) (hc : c.BinaryProductAdditive)
    (hs : a.OrdinarySumBound D) (hs' : c.OrdinarySumBound D)
    (hbc : b.MonoGroupedC) (hcb : c.MonoGroupedB) (hagB : b.AgreesB a) (hagC : c.AgreesC a)
    (hdC : a.value (diagC (K := K) B C (Fin 2)) = D)
    (T : L → Tensor K U (∀ i, X i) (∀ i, Y i)) (hT : ∀ i, T i ≠ 0)
    (hA : ∀ i, a.value (T i) + b.value (T i) + c.value (T i) ≤ A)
    (perm : Tag → Equiv.Perm J) :
    2 * a.value (fun u x y => ∑ s : J → L,
      PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u x y) ≤
      Fintype.card J * A + D * Real.logb 2 (Fintype.card Tag) +
        3 * D * Fintype.card J * Real.logb 2 (Fintype.card L) := by
  let Z (s : J → L) := PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s)
  obtain ⟨s, hz⟩ := hs Z
  have hD := hdC ▸ value_diagC_two_nonneg a ha
  have hcontrol : a.DiagonalControlBound D :=
    a.diagonalControlBound_of_product ha hD (fun W _ _ => by rw [value_diagC_eq_logb a ha, hdC])
  have hua := taggedWord_price_upper_a a hcontrol T s perm
  have hub := taggedWord_price_upper_bc a b c hbc hcb hs' T s perm
    (slice_le a b c ha hbc hcb hagB hagC _
      (tagged_permutations_ne_zero perm _ (wordProduct_ne_zero T hT s)))
  have hword : a.value (wordProduct T s) + b.value (wordProduct T s) +
      c.value (wordProduct T s) ≤ Fintype.card J * A := by
    rw [a.wordProductAdditive_of_binaryProductAdditive ha T hT,
      b.wordProductAdditive_of_binaryProductAdditive hb T hT,
      c.wordProductAdditive_of_binaryProductAdditive hc T hT, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum (s := Finset.univ) fun j _ => hA (s j)).trans_eq (by simp)
  simp only [Z, Fintype.card_fun, Nat.cast_pow, Real.logb_pow] at hz
  linarith only [hz, hua, hub, hword]

#print axioms stretch_lower
#print axioms stretch_upper
end NATG
