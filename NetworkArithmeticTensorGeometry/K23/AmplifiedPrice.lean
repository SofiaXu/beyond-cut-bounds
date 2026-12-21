import NetworkArithmeticTensorGeometry.Arithmetic.Amplification
import NetworkArithmeticTensorGeometry.K23.Book
import OAI.LinearAlgebra.SpectralBooks.CrossingWireClass
import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary

/-! # Ordinary prices of the amplified approximant on a book

Use the unscaled book, so the four demand lengths sum to 20. All estimates
are uniform in its ordinary price system. No entropy inequality is used.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical

namespace NATG

namespace SharedFamily

variable {V J : Type} [Fintype V] [Nonempty V] [Fintype J] (F : SharedFamily V J)

/-- Grouping by site preserves the product of the restriction classes, even
when the factors are different arrays. -/
theorem mixed_class {k : ℕ} (Y : Fin k → F.ArrayAt) :
    ofRaw ((F.copies k).arrayTensor (F.mixedArray Y)) =
      ∏ i, ofRaw (F.arrayTensor (Y i)) := by
  rw [← ofRaw_finProduct (fun i => F.arrayTensor (Y i)), ofRaw_eq_iff]
  let e (v : V) : (F.copies k).Leg v ≃ (Fin k → F.Leg v) :=
    ⟨fun x i j => x (i,j), fun y p => y p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  exact Raw.reindex_equivalent e (fun _ => rfl)

theorem mixed_price (φ : SpectralPoint V ℝ) (c : ℝ) {k : ℕ} (Y : Fin k → F.ArrayAt)
    (h : F.mixedArray Y ≠ 0) :
    rawLogPrice φ c ((F.copies k).arrayTensor (F.mixedArray Y)) =
      ∑ i, rawLogPrice φ c (F.arrayTensor (Y i)) := by
  unfold rawLogPrice
  rw [mixed_class]
  refine φ.logPrice_prod c _ (fun i => F.arrayTensor (Y i)) ?_
  intro i hi hz
  apply h
  funext x
  exact Finset.prod_eq_zero hi (congrFun hz _)

end SharedFamily

namespace K23

private theorem distance_origin (s : Site) :
    dist (place s) (bookSpine 0) = Sum.elim (fun _ => (1 : ℝ)) (fun _ => 3) s := by
  rcases s with i | j
  · fin_cases i <;> norm_num [place, bookSpine, book_dist, Real.dist_eq]
  · by_cases hj : j = 0 <;> norm_num [place, bookSpine, bookTip, book_dist, Real.dist_eq, hj]

private theorem leg_card (s : Site) (n : ℕ) :
    Fintype.card ((target.copies n).Leg s) =
      (2 ^ Sum.elim (fun _ => 1) (fun _ => 2) s) ^ n := by
  let e : (target.copies n).Leg s ≃ (Fin n → target.Leg s) :=
    ⟨fun x i j => x (i,j), fun y p => y p.1 p.2, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  congr 1
  have hcard (j : Fin 4) :
      Fintype.card (MaskLeg (target.support j) (Fin (target.dim j)) s) =
        if s ∈ target.support j then 2 else 1 := by
    by_cases h : s ∈ target.support j
    · let f : MaskLeg (target.support j) (Fin (target.dim j)) s ≃ Fin 2 :=
        ⟨fun x => x h, fun i _ => i, fun _ => rfl, fun _ => rfl⟩
      rw [Fintype.card_congr f, Fintype.card_fin, ite_eq_left h]
    · let f : MaskLeg (target.support j) (Fin (target.dim j)) s ≃ Unit :=
        ⟨fun _ => (), fun _ he => (h he).elim, fun x => funext fun he => (h he).elim,
          fun _ => rfl⟩
      rw [Fintype.card_congr f, Fintype.card_unit, ite_eq_right h]
  have hprod := Fintype.card_pi
    (α := fun j : Fin 4 => MaskLeg (target.support j) (Fin (target.dim j)) s)
  refine Eq.trans ?_ (hprod.trans ?_)
  · exact congrArg (@Fintype.card (target.Leg s)) (Subsingleton.elim _ _)
  simp only [hcard]
  revert s
  decide

variable (P : SpectralPlacementPrices ℝ (Book ℝ))

/-- Gathering every leg at the spine origin costs exactly the target's budget
as an upper bound, including arbitrary errors in the same format. -/
theorem gather_price (n : ℕ) (Y : (target.copies n).ArrayAt) :
    P.price ((target.copies n).arrayTensor Y) place ≤ 20 * n := by
  have h := P.transport ((target.copies n).arrayTensor Y) place (fun _ => bookSpine 0)
  rw [P.collapsed, Real.dist_eq, sub_zero] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  change ∑ s, dist (place s) (bookSpine 0) *
    Real.logb 2 (Fintype.card ((target.copies n).Leg s)) = _
  simp only [leg_card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, distance_origin,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num [Fintype.sum_sum_type]
  ring

abbrev selector := Raw.diagonal Site ℝ (Fin 2)

/-- The selector only uses one leg per site. -/
theorem selector_price : P.price selector place ≤ 11 := by
  have h := P.transport selector place (fun _ => bookSpine 0)
  rw [P.collapsed, Real.dist_eq, sub_zero] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  change ∑ s, dist (place s) (bookSpine 0) * Real.logb 2 (Fintype.card (Fin 2)) = _
  norm_num [distance_origin, Fintype.sum_sum_type]

private theorem point_of_book :
    ∃ φ : SpectralPoint Site ℝ, ∃ c : ℝ, 0 ≤ c ∧ c ≤ 11 ∧
      (∀ T : Raw.{0} Site ℝ, P.price T place = rawLogPrice φ c T) ∧
      ∀ e, φ.diversity c {net.left e, net.right e} = Real.sqrt 10 := by
  let x : Site ↪ Book ℝ := ⟨place, place_injective⟩
  obtain ⟨φ, hp⟩ := P.normalized x
  let c := P.price selector place
  have hall (T : Raw.{0} Site ℝ) : P.price T place = rawLogPrice φ c T := by
    by_cases hz : T.coeff = 0
    · rw [P.zero_tensor T hz, rawLogPrice, (ofRaw_eq_zero_iff _).mpr hz, φ.property.1]
      simp
    exact hp T hz
  refine ⟨φ, c, (P.diagonal_pos x).le, selector_price P, hall, fun e => ?_⟩
  let y : Fin 2 ↪ Site := ⟨![net.left e, net.right e], by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [net]⟩
  have hy : ∀ i, i ∈ ({net.left e, net.right e} : Finset Site) ↔ ∃ j, y j = i := by
    intro i
    simp [y, Fin.exists_fin_two, eq_comm]
    rfl
  have hm := P.price_eq_of_class_eq x
    (Raw.ofRaw_group_diagonal_eq_mask y _ hy (Fin 2))
  unfold SpectralPoint.diversity maskDiagonalPrice
  rw [← hall]
  exact hm.symm.trans ((P.group _ y place).symm.trans
    ((P.wire (place ∘ y)).trans (cross_dist e.1 e.2)))

/-- Uniform upper bound for any ordinary book system, prior to dividing
all prices by √10. -/
theorem amplified_price {n k : ℕ} (hk : 0 < k)
    {D : Edge → ℕ} {hd : ∀ e, 0 < D e} {Z W E : (target.copies n).ArrayAt}
    (hr : Restricts ((target.copies n).arrayTensor Z) (net.resource ℝ D hd))
    (he : W = Z + E) :
    let F := target.copies n
    P.price ((F.copies k).arrayTensor (F.arrayPower k W - F.arrayPower k E)) place ≤
      (k - 1 : ℝ) * (20 * n) + Real.sqrt 10 * net.cost D + 11 * Real.logb 2 k := by
  let F := target.copies n
  obtain ⟨φ, c, hc, hc', hp, hw⟩ := point_of_book P
  have priceZ : rawLogPrice φ c (F.arrayTensor Z) ≤ Real.sqrt 10 * net.cost D := by
    apply (rawLogPrice_mono φ hc hr).trans_eq
    rw [Network.resource, φ.price_shared, Network.cost, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ =>
      show φ.diversity c {net.left e, net.right e} * bits (D e) = Real.sqrt 10 * (1 * bits (D e))
      by rw [hw, one_mul]
  have cost0 : 0 ≤ net.cost D :=
    Finset.sum_nonneg fun e _ => mul_nonneg (net.price_nonneg e) (bits_nonneg (hd e))
  have hlog := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  let g (i j : Fin k) : F.ArrayAt := if j < i then W else if j = i then Z else E
  let T (i : Fin k) := F.mixedArray (g i)
  dsimp only
  rw [F.power_telescope k W E Z he]
  change P.price ((F.copies k).arrayTensor (∑ i, T i)) place ≤ _
  by_cases hz : ∑ i, T i = 0
  · rw [P.zero_tensor _ hz]
    have hk' : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hk)
    positivity
  rw [hp]
  obtain ⟨i, hi, h⟩ := ordinary_sum_logb_le (A := (F.copies k).Leg) φ T hz hc
  rw [Fintype.card_fin] at h
  have ht : rawLogPrice φ c ((F.copies k).arrayTensor (∑ i, T i)) ≤
      rawLogPrice φ c ((F.copies k).arrayTensor (T i)) + c * Real.logb 2 k := h
  refine ht.trans (add_le_add ?_ (mul_le_mul_of_nonneg_right hc' hlog))
  unfold T at hi ⊢
  rw [F.mixed_price φ c (g i) hi, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hg : g i i = Z := by simp [g]
  rw [hg]
  refine add_le_add ?_ priceZ
  have bound (j : Fin k) : rawLogPrice φ c (F.arrayTensor (g i j)) ≤ 20 * n :=
    (hp _).symm.trans_le (gather_price P n _)
  have hrest := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ => bound j
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub hk, Nat.cast_one] at hrest
  exact hrest

end K23
end NATG

#print axioms NATG.SharedFamily.mixed_class
#print axioms NATG.SharedFamily.mixed_price
#print axioms NATG.K23.gather_price
#print axioms NATG.K23.selector_price
#print axioms NATG.K23.amplified_price
