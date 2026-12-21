import NetworkArithmeticTensorGeometry.Arithmetic.Lift
import OAI.LinearAlgebra.SpectralBooks.ClassComparison
import OAI.LinearAlgebra.SpectralBooks.BookRaw
import OAI.LinearAlgebra.SpectralBooks.TrivialSlots
import OAI.LinearAlgebra.SpectralBooks.StretchSelection
import OAI.LinearAlgebra.SpectralBooks.StretchProducts

/-! # Integer lifts in the permutation stretch

First choose integer coefficients in the format of the binary book. Only
the real image is split into summands. The tagged power of these same
integer coefficients then relates the binary independent diagonals to a
single ordinary sum over real product words.
-/

noncomputable section

open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.MatrixMultiplication.Foundation
open scoped Classical
open PermutationStretch PermutationControl

namespace NATG.Lift

variable {B C : Type} [Fintype B] [Fintype C]
  {X : B → Type} {Y : C → Type} [∀ b, Fintype (X b)] [∀ c, Fintype (Y c)]

/-- Realize a lift in book coordinates, retaining the nonzero local images
of the real supplies. Each auxiliary site has one basis element. -/
theorem book_sum {O U : Type} [Fintype O] [Fintype U] {L : ℕ}
    {y : Fin L → NonzeroProduct.{0} (BookSite B C ⊕ O) ℝ}
    {S : Tensor (ZMod 2) U (∀ b, X b) (∀ c, Y c)}
    (h : Lift (ofRaw (Raw.withTrivial O (bookRaw S))) (∑ i, classOfProduct (y i)))
    (hS : S ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ N ≤ L ∧
      ∃ (Tz : Tensor ℤ U (∀ b, X b) (∀ c, Y c)) (T : Fin N → Tensor ℝ U (∀ b, X b) (∀ c, Y c)),
        (∀ u x y, (Tz u x y : ZMod 2) = S u x y) ∧
        (∀ u x y, (Tz u x y : ℝ) = ∑ i, T i u x y) ∧
        ∀ i, T i ≠ 0 ∧ ∃ j, ofRaw (Raw.withTrivial O (bookRaw (T i))) ≤ classOfProduct (y j) := by
  let R := Raw.withTrivial O (bookRaw S)
  let e : (∀ i, R.Leg i) ≃ U × (∀ b, X b) × (∀ c, Y c) :=
    (Raw.withTrivialIndex O (bookRaw S)).trans bookCoordinates
  obtain ⟨z, hz, hle⟩ := h.in_format R rfl
  let Tz (u : U) (x : ∀ b, X b) (y : ∀ c, Y c) := z (e.symm (u, x, y))
  have hmod (u x y) : (Tz u x y : ZMod 2) = S u x y := hz (e.symm (u, x, y))
  let A : Raw.{0} (BookSite B C ⊕ O) ℝ := ⟨R.Leg, R.finiteLeg, fun a => (z a : ℝ)⟩
  have hn : A.coeff ≠ 0 := by
    intro hzero
    apply hS
    funext u x y
    have he : (Tz u x y : ℝ) = 0 := congrFun hzero (e.symm (u, x, y))
    have hz0 : Tz u x y = 0 := by exact_mod_cast he
    simp only [Pi.zero_apply, ← hmod, hz0, Int.cast_zero]
  obtain ⟨t, ht, hlocal⟩ := images_of_le_sum A (fun i => classOfProduct (y i)) hle
  obtain ⟨N, hN, hNL, idx, hnz, he⟩ := ComparisonExpansion.nonzero_terms_of_sum hn t ht
  let T (i : Fin N) (u : U) (x : ∀ b, X b) (y : ∀ c, Y c) := t (idx i) (e.symm (u, x, y))
  refine ⟨N, hN, hNL.trans_eq (Fintype.card_fin L), Tz, T, hmod, ?_, fun i => ⟨?_, idx i, ?_⟩⟩
  · intro u x y
    simpa only [Finset.sum_apply] using! congrFun he (e.symm (u, x, y))
  · intro hzero
    apply hnz i
    funext a
    have ha := congrFun (congrFun (congrFun hzero (e a).1) (e a).2.1) (e a).2.2
    change t (idx i) (e.symm (e a)) = 0 at ha
    simpa only [Equiv.symm_apply_apply] using! ha
  · have hc : (Raw.withTrivial O (bookRaw (T i))).coeff = t (idx i) := by
      funext a
      exact congrArg (t (idx i)) (e.symm_apply_apply a)
    have hr := congrArg (fun f : (∀ i, A.Leg i) → ℝ => { A with coeff := f }) hc
    exact le_trans (congrArg ofRaw hr).le (hlocal (idx i))

private theorem of_book_coeff (O : Type) [Fintype O] {U : Type} [Fintype U]
    {S : Tensor (ZMod 2) U (∀ b, X b) (∀ c, Y c)}
    {T : Tensor ℝ U (∀ b, X b) (∀ c, Y c)}
    (Tz : Tensor ℤ U (∀ b, X b) (∀ c, Y c))
    (hs : ∀ u x y, (Tz u x y : ZMod 2) = S u x y)
    (ht : ∀ u x y, (Tz u x y : ℝ) = T u x y) :
    Lift (ofRaw (Raw.withTrivial O (bookRaw S))) (ofRaw (Raw.withTrivial O (bookRaw T))) :=
  Lift.of_coeff (L := (Raw.withTrivial O (bookRaw Tz)).Leg)
    (X := (Raw.withTrivial O (bookRaw S)).coeff) (Y := (Raw.withTrivial O (bookRaw T)).coeff)
    (Raw.withTrivial O (bookRaw Tz)).coeff (fun _ => hs _ _ _) (fun _ => ht _ _ _)

/-- Lift the independent diagonals from a tagged power. We apply the
permutation restriction to the reduction modulo two, and expand the real
power only after casting the integer coefficients. -/
theorem independent (O : Type) [Fintype O] {R UB UC J W L Tag : Type}
    [Fintype R] [Fintype UB] [Fintype UC] [Fintype J] [DecidableEq J]
    [Fintype W] [Fintype L] [Fintype Tag]
    (word : W ↪ (J → R)) (perm : Tag → Equiv.Perm J) (hcover : ∀ i j, ∃ t, word j ∘ perm t = word i)
    (P : UB → (∀ h, X h) → ZMod 2) (Q : UC → (∀ i, Y i) → ZMod 2)
    (Tz : Tensor ℤ (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (T : L → Tensor ℝ (R × UB × UC) (∀ h, R × X h) (∀ i, R × Y i))
    (hmod : ∀ u x y, (Tz u x y : ZMod 2) = sharedTarget (R := R) P Q u x y)
    (hsum : ∀ u x y, (Tz u x y : ℝ) = ∑ i, T i u x y) :
    Lift (ofRaw (Raw.withTrivial O (bookRaw (PermutationStretch.independent (W := W) (M := J) P Q))))
      (ofRaw (Raw.withTrivial O (bookRaw (fun u b c => ∑ s : J → L,
        PermutationControl.tagged (fun t d i => d i ∘ perm t) (wordProduct T s) u b c)))) := by
  let S := sharedTarget (R := R) P Q
  let readC (t : Tag) (d : ∀ i, J → R × Y i) (i : C) := d i ∘ perm t
  let Z := PermutationControl.tagged readC (wordProduct (fun _ : Unit => Tz) (fun _ : J => ()))
  have hr := independent_restriction word perm hcover P Q
  have he := tagged_expansion_restriction perm P Q (fun _ : Unit => S)
    (fun w u v b c => by simp [S, sharedTarget])
  refine Lift.mono_left ?_ (ofRaw_le_iff.mpr (Raw.withTrivial_restricts O
    (restrict_trans ((bookRaw_restricts_iff _ _).mpr hr) ((bookRaw_restricts_iff _ _).mpr he))))
  refine of_book_coeff O Z ?_ ?_
  · intro u b c
    simp only [Z, PermutationControl.tagged, wordProduct, Int.cast_prod, hmod, S, readC,
      Fintype.sum_unique]
  · intro u b c
    simp only [Z, PermutationControl.tagged, wordProduct, Int.cast_prod, hsum]
    exact power_sum_eq_sum_wordProduct T u.2 b (readC u.1 c)

end NATG.Lift

#print axioms NATG.Lift.book_sum
#print axioms NATG.Lift.independent
