import NetworkArithmeticTensorGeometry.Arithmetic.Powers

/-! # Amplification at a fixed modulus

Work in the actual coordinates of the shared labels. Writing V = Y - A,
the new approximant is V^k - E^k. A telescoping sum exposes one Z = V - E
in every term. This construction alone does not bound an arithmetic price.
-/

noncomputable section
namespace NATG.SharedFamily

open scoped Classical

variable {V J : Type} [Fintype V] [Fintype J] (F : SharedFamily V J)

/-- Different factors in the same coordinate format, grouped locally by site. -/
def mixedArray {k : ℕ} (Z : Fin k → F.ArrayAt) : (F.copies k).ArrayAt :=
  fun x => ∏ i, Z i (fun v j => x v (i, j))

def arrayPower (k : ℕ) (Z : F.ArrayAt) : (F.copies k).ArrayAt :=
  F.mixedArray (fun _ => Z)

theorem frobenius_power (k : ℕ) (Z : F.ArrayAt) :
    (F.copies k).frobenius (F.arrayPower k Z) = F.frobenius Z ^ k := by
  let e : (∀ v, (F.copies k).Leg v) ≃ (Fin k → ∀ v, F.Leg v) :=
    ⟨fun x i v j => x v (i,j), fun y v p => y p.1 v p.2, fun _ => rfl, fun _ => rfl⟩
  have h : (∑ x, F.arrayPower k Z x ^ 2) = (∑ x, Z x ^ 2) ^ k := by
    rw [← e.symm.sum_comp]
    simp only [arrayPower, mixedArray, ← Finset.prod_pow]
    change (∑ x : Fin k → ∀ v, F.Leg v, ∏ t, Z (x t) ^ 2) = _
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => ∀ v, F.Leg v)
      (fun _ j => Z j ^ 2), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold frobenius
  rw [h]
  conv_rhs => rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt _ ^ k), pow_right_comm,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

omit [Fintype V] [Fintype J] in
/-- Expand a difference of tensor powers without expanding each factor in Z + E. -/
theorem power_telescope (k : ℕ) (W E Z : F.ArrayAt) (he : W = Z + E) :
    F.arrayPower k W - F.arrayPower k E =
      ∑ i : Fin k, F.mixedArray (fun j => if j < i then W else if j = i then Z else E) := by
  funext x
  let p (m : ℕ) (i : Fin k) := (if i.val < m then W else E) (fun v j => x v (i,j))
  let s (m : ℕ) := ∏ i, p m i
  have hl : s k = F.arrayPower k W x := by simp [s, p, arrayPower, mixedArray]
  have hr : s 0 = F.arrayPower k E x := by simp [s, p, arrayPower, mixedArray]
  rw [Pi.sub_apply, ← hl, ← hr, ← Finset.sum_range_sub s, ← Fin.sum_univ_eq_sum_range,
    Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let f (j : Fin k) :=
    (if j < i then W else if j = i then Z else E) (fun v a => x v (j,a))
  change (∏ j, p (i.val + 1) j) - (∏ j, p i.val j) = ∏ j, f j
  have hrest (m : ℕ) (hm : m = i.val ∨ m = i.val + 1) :
      ∏ j ∈ Finset.univ.erase i, p m j = ∏ j ∈ Finset.univ.erase i, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    simp only [p, f, ite_eq_right hji, show j.val < m ↔ j < i by omega]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (p i.val) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ f (Finset.mem_univ i), hrest _ (Or.inr rfl),
    hrest _ (Or.inl rfl), ← sub_mul]
  congr 1
  simp only [p, f, lt_add_one, ite_true, lt_self_iff_false, ite_false]
  exact congrFun (show W - E = Z by rw [he]; abel) (fun v j => x v (i,j))

omit [Fintype V] [Fintype J] in
private theorem power_dyadic {Z : F.ArrayAt} {b : ℕ}
    (hz : ∀ x, ∃ z : ℤ, Z x = z / (2 : ℝ) ^ b) (k : ℕ) (x : ∀ v, (F.copies k).Leg v) :
    ∃ z : ℤ, F.arrayPower k Z x = z / (2 : ℝ) ^ (k * b) := by
  choose a ha using hz
  refine ⟨∏ i : Fin k, a (fun v j => x v (i,j)), ?_⟩
  rw [Nat.mul_comm k b, pow_mul, Int.cast_prod]
  unfold arrayPower mixedArray
  calc
    _ = ∏ i : Fin k, ((a (fun v j => x v (i,j)) : ℝ) / 2^b) :=
      Finset.prod_congr rfl (fun i _ => ha _)
    _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The true array at the specified site coordinates. -/
abbrev idealArray : F.ArrayAt := (F.tensor ℝ).coeff

private theorem power_divisible {A : F.ArrayAt} {q : ℕ}
    (ha : ∀ x, ∃ z : ℤ, A x = (2 : ℝ) ^ q * z) (k : ℕ) (x : ∀ v, (F.copies k).Leg v) :
    ∃ z : ℤ, ((F.copies k).tensor ℝ).coeff x -
      F.arrayPower k (F.idealArray - A) x = (2 : ℝ) ^ q * z := by
  let y (i : Fin k) := (F.tensor ℝ).coeff (fun v j => x v (i,j))
  let a (i : Fin k) := A (fun v j => x v (i,j))
  have h (s : Finset (Fin k)) : ∃ r z : ℤ, (∏ i ∈ s, y i) = r ∧
      (∏ i ∈ s, y i) - (∏ i ∈ s, (y i - a i)) = (2 : ℝ) ^ q * z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨r, z, hy, hz⟩ := ih
      obtain ⟨c, hc⟩ : ∃ c : ℤ, y i = c := by
        unfold y
        erw [coeff_eq]
        split
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      obtain ⟨d, hd⟩ : ∃ d : ℤ, a i = (2 : ℝ) ^ q * d := ha _
      refine ⟨c * r, c * z + d * (r - 2 ^ q * z), ?_, ?_⟩
      · rw [Finset.prod_insert hi, Int.cast_mul, hc, hy]
      · have hp : ∏ i ∈ s, (y i - a i) = (r : ℝ) - 2 ^ q * z := by linarith only [hy, hz]
        rw [Finset.prod_insert hi, Finset.prod_insert hi, hc, hd, hy, hp]
        push_cast
        ring
  erw [copies_coeff]
  obtain ⟨_, z, _, hz⟩ := h Finset.univ
  exact ⟨z, hz⟩

/-- Norm-only amplification requires no conditions on the coefficients of the error. -/
theorem amplify_norm {E : F.ArrayAt} {ε : ℝ}
    (h : F.frobenius E ≤ ε * F.frobenius F.idealArray) (k : ℕ) :
    (F.copies k).frobenius (F.arrayPower k E) ≤
      ε ^ k * (F.copies k).frobenius (F.copies k).idealArray := by
  rw [frobenius_power, idealArray, copies_norm, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h k

/-- Amplifying a double-error approximation costs at most k times the
denominator exponent. The protected exponent q is unchanged. -/
theorem Approx.amplify {F : SharedFamily V J} {Z A E : F.ArrayAt} {b q : ℕ} {ε : ℝ}
    (h : F.Approx Z A E b q ε) (k : ℕ) :
    let W := F.idealArray - A
    (F.copies k).Approx (F.arrayPower k W - F.arrayPower k E)
      ((F.copies k).idealArray - F.arrayPower k W)
      (F.arrayPower k E) (k * b) q (ε ^ k) := by
  let W := F.idealArray - A
  have hw (x) : ∃ c : ℤ, W x = c := by
    obtain ⟨r, hr⟩ := h.divisible x
    change ∃ c : ℤ, (F.tensor ℝ).coeff x - A x = c
    rw [coeff_eq, hr]
    split
    · exact ⟨1 - 2 ^ q * r, by push_cast; rfl⟩
    · exact ⟨0 - 2 ^ q * r, by push_cast; rfl⟩
  have hW : ∀ x, ∃ c : ℤ, W x = c / (2 : ℝ)^b := by
    intro x
    obtain ⟨c, hc⟩ := hw x
    exact ⟨c * 2^b, by rw [hc, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      mul_div_cancel_right₀ _ (by positivity)]⟩
  have hE : ∀ x, ∃ c : ℤ, E x = c / (2 : ℝ)^b := by
    intro x
    obtain ⟨r, hr⟩ := hW x
    obtain ⟨s, hs⟩ := h.dyadic x
    have hsum : F.idealArray = Z + A + E := h.decomp
    have he : E = W - Z := by unfold W; rw [hsum]; abel
    exact ⟨r - s, by rw [he, Pi.sub_apply, hr, hs, Int.cast_sub, sub_div]⟩
  refine ⟨by change (F.copies k).idealArray = _; abel, fun x => ?_,
    F.power_divisible h.divisible k, ?_⟩
  · obtain ⟨r, hr⟩ := F.power_dyadic hW k x
    obtain ⟨s, hs⟩ := F.power_dyadic hE k x
    exact ⟨r - s, by rw [Pi.sub_apply, hr, hs, Int.cast_sub, sub_div]⟩
  · exact F.amplify_norm h.error k

#print axioms frobenius_power
#print axioms power_telescope
#print axioms amplify_norm
#print axioms Approx.amplify

end NATG.SharedFamily
