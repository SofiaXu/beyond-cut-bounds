import OAI.LinearAlgebra.SpectralBooks.StretchLimit

/-! # Removing the permutation overhead in the arithmetic stretch -/

open OAI.LinearAlgebra.SpectralBooks
open Filter Real

namespace NATG

/-- Balanced words and their permutation covers have the same logarithmic
growth per letter. The two contributions cancel the diagonal increment. -/
theorem stretch_limit {R L : ℕ} (hR : 0 < R) {A B D : ℝ}
    (h : ∀ k : ℕ, 0 < k → ∀ P : Finset (Equiv.Perm (Fin (R * k))),
      (∀ i j : BalancedWords R k, ∃ perm ∈ P, j.1 ∘ perm = i.1) →
      let m := (R : ℝ) * k
      m * (A - 3 * D * logb 2 R) + 4 * D * logb 2 (Fintype.card (BalancedWords R k)) ≤
        m * B + D * logb 2 P.card + 3 * D * m * logb 2 L) :
    A ≤ B + 3 * D * logb 2 L := by
  obtain ⟨P, hcover, hP⟩ := exists_balanced_permutation_covers hR
  have hW := tendsto_logb_card_balancedWords_div_length hR
  have hb : A - 3 * D * logb 2 R + 4 * D * logb 2 R ≤
      B + D * logb 2 R + 3 * D * logb 2 L := by
    apply le_of_tendsto_of_tendsto ((hW.const_mul (4 * D)).const_add (A - 3 * D * logb 2 R))
      (((hP.const_mul D).const_add B).add_const (3 * D * logb 2 L))
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hm : 0 < (R : ℝ) * k := by positivity
    apply (mul_le_mul_iff_left₀ hm).mp
    simp only [add_mul, mul_assoc, div_mul_cancel₀ _ hm.ne']
    linarith only [h k hk (P k) (hcover k)]
  linarith only [hb]

end NATG

#print axioms NATG.stretch_limit
