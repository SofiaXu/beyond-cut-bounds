import OAI.NumberTheory.Transcendence.Tensor.Robust.TargetPrice
import OAI.NumberTheory.Transcendence.Tensor.Price.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite prices from the asymptotic obstruction for planar labels

An integral lift congruent to a target modulo two cannot be supplied at a
strict discount. Pairing two blocks makes the expensive remainder divisible
by four. In a power of these pairs, at least half the blocks have to be
cheap unless the term is already divisible by the required power of two.
-/

noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open Filter

namespace NATG
namespace WireObstruction

variable {X : Type} {L : Layout Plane X}
  {Y T G H : X → ℂ} {w p q C : ℝ}

private theorem target_int (hY : IsTarget L Y w) (x : X) :
    ∃ z : ℤ, Y x = z := by
  rcases hY.zero_or_one x with h | h
  · exact ⟨0, by simp [h]⟩
  · exact ⟨1, by simp [h]⟩

/-- Tensor powers preserve the congruence without constraining a local map. -/
private theorem even_power (hY : IsTarget L Y w)
    (he : ∀ x, ∃ z : ℤ, Y x - T x = 2 * z) (k : ℕ) (x : Fin k → X) :
    ∃ z : ℤ, tpow Y k x - tpow T k x = 2 * z := by
  have aux (s : Finset (Fin k)) : ∃ a b : ℤ,
      (∏ i ∈ s, Y (x i)) = a ∧ (∏ i ∈ s, T (x i)) = (a : ℂ) - 2 * b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a, b, ha, hb⟩ := ih
      obtain ⟨u, hu⟩ := target_int hY (x i)
      obtain ⟨v, hv⟩ := he (x i)
      have ht : T (x i) = (u : ℂ) - 2 * v := by rw [← hu, ← hv, sub_sub_cancel]
      refine ⟨u * a, u * b + v * a - 2 * v * b, ?_, ?_⟩
      · rw [Finset.prod_insert hi, hu, ha, Int.cast_mul]
      · rw [Finset.prod_insert hi, ht, hb]
        push_cast
        ring
  obtain ⟨a, b, ha, hb⟩ := aux Finset.univ
  exact ⟨b, by rw [tpow_apply, tpow_apply, ha, hb, sub_sub_cancel]⟩

private def exponent (b : Bool) : ℕ := if b then 2 else 0

private def order {n : ℕ} (f : Fin n → Bool) : ℕ := ∑ i, exponent (f i)

private def term (G H : X → ℂ) {n : ℕ} (f : Fin n → Bool) : (Fin n → X) → ℂ :=
  tpi fun i => if f i then H else G

private theorem expansion (h : Y = G + H) (n : ℕ) (x : Fin n → X) :
    tpow Y n x = ∑ f : Fin n → Bool, term G H f x := by
  rw [tpow_apply]
  refine Eq.trans ?_ (Fintype.prod_sum fun (i : Fin n) (b : Bool) => (if b then H else G) (x i))
  apply Finset.prod_congr rfl
  intro i _
  simp [h, add_comm]

private theorem divisible_term (hY : IsTarget L Y w) (h : Y = G + H)
    (h₄ : ∀ x, ∃ z : ℤ, H x = 2 ^ 2 * z)
    {n : ℕ} (f : Fin n → Bool) (x : Fin n → X) (hf : n ≤ order f) :
    ∃ z : ℤ, term G H f x = 2 ^ n * z := by
  have fac (b : Bool) (y : X) :
      ∃ z : ℤ, (if b then H else G) y = 2 ^ exponent b * z := by
    cases b
    · obtain ⟨a, ha⟩ := target_int hY y
      obtain ⟨u, hu⟩ := h₄ y
      have he : G y = Y y - H y := by rw [h, Pi.add_apply, add_sub_cancel_right]
      refine ⟨a - 2 ^ 2 * u, ?_⟩
      norm_num [exponent, he, ha, hu]
    · exact h₄ y
  choose a ha using fun i => fac (f i) (x i)
  refine ⟨2 ^ (order f - n) * ∏ i, a i, ?_⟩
  simp only [term, tpi_apply, ha, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_prod]
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hf]
  rfl

variable [Fintype X]

private theorem cheap_term (hG : TP L G p) (hH : TP L H q) (hpq : p ≤ q)
    {n : ℕ} (f : Fin n → Bool) (hf : order f < n) :
    TP (L.pow n) (term G H f) (((p + q) / 2) * n) := by
  have factor (b : Bool) :
      TP L (if b then H else G) (p + exponent b * ((q-p)/2)) := by
    cases b
    · simpa [exponent] using hG
    · exact hH.mono (by simp [exponent]; linarith)
  refine (TP.tpi (fun i => factor (f i))).mono ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have he : (∑ i, exponent (f i) : ℕ) ≤ n := hf.le
  have hreal : ((∑ i, exponent (f i) : ℕ) : ℝ) ≤ n := by exact_mod_cast he
  linarith only [mul_le_mul_of_nonneg_right hreal (sub_nonneg.mpr hpq)]

/-- A four-divisible expensive term can account for at most half the factors
before the whole word is absorbed into the divisible error. -/
private theorem paired_bound [RobustPrice] (hY : IsTarget L Y w)
    (h : Y = G + H) (h₄ : ∀ x, ∃ z : ℤ, H x = 2 ^ 2 * z)
    (hG : TP L G p) (hH : TP L H q) (hpq : p ≤ q) (hw : Width L.supp C) :
    w ≤ (p + q) / 2 + C := by
  by_contra! hdisc
  let g := w - ((p + q) / 2 + C)
  have hg : 0 < g := sub_pos.mpr hdisc
  obtain ⟨n, hno, hn⟩ := ((RobustPrice.obstruction hY (u := 0) (v := 1) hg hw.nonneg
    (by simpa using hg)).and (eventually_ge_atTop 1)).exists
  let Z (x : Fin n → X) := ∑ f : Fin n → Bool, if order f < n then term G H f x else 0
  let D := tpow Y n - Z
  have cut := hw.subset (L.supp_pow n)
  have hZ : TP (L.pow n) Z ((w - g) * n) := by
    let part (f : Fin n → Bool) := if order f < n then term G H f else 0
    have hpart (f : Fin n → Bool) : TP (L.pow n) (part f) (((p + q) / 2) * n) := by
      unfold part
      split
      · exact cheap_term hG hH hpq f (by assumption)
      · exact TP.zero (L.pow n) _
    refine ((TP.sum cut hpart).mono ?_).congr (fun x => by simp [part, Z, ite_apply])
    rw [bits_fun, bits_bool, Nat.card_fin]
    dsimp [g]
    exact le_of_eq (by ring)
  have hD : TP (L.pow n) D ((w + C) * n) := by
    apply ((hY.tp.tpow n).sub hZ cut).mono
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [max_eq_left (by linarith only [mul_nonneg hg.le (Nat.cast_nonneg n)])]
    linarith only [mul_le_mul_of_nonneg_left hn' hw.nonneg]
  have hdiv (x : Fin n → X) : ∃ z : ℤ, D x = 2 ^ n * z := by
    have aux (f : Fin n → Bool) : ∃ z : ℤ,
        term G H f x - (if order f < n then term G H f x else 0) = 2 ^ n * z := by
      by_cases hf : order f < n
      · exact ⟨0, by simp [hf]⟩
      · rw [ite_eq_right hf, sub_zero]
        exact divisible_term hY h h₄ f x (le_of_not_gt hf)
    choose c hc using aux
    refine ⟨∑ f, c f, ?_⟩
    simp only [D, Pi.sub_apply, Z, expansion h n x, ← Finset.sum_sub_distrib, hc,
      ← Finset.mul_sum, Int.cast_sum]
  apply hno
  refine ⟨Z, D, hZ, hD, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := target_int (hY.pow n) x
    obtain ⟨b, hb⟩ := hdiv x
    have eq : Z x = tpow Y n x - D x := by simp [D]
    exact ⟨a - 2 ^ n * b, by rw [eq, ha, hb]; simp⟩
  · simpa using hdiv
  · simp [D]

end WireObstruction

open WireObstruction

/-- For planar targets made from wires and triples, an arbitrary integral
lift congruent modulo two has no strict price discount. Only the complete
array is assumed integral. -/
theorem target_le_of_even_lift [RobustPrice] {X : Type} [Fintype X]
    {L : Layout Plane X} {Y T : X → ℂ} {w p : ℝ} (hY : IsTarget L Y w)
    (he : ∀ x, ∃ z : ℤ, Y x - T x = 2 * z) (ht : TP L T p) :
    w ≤ p := by
  by_contra! h
  obtain ⟨C, hc⟩ := L.exists_width
  obtain ⟨k, hk⟩ := exists_nat_gt (6 * C / (w - p))
  have hgap := (div_lt_iff₀ (sub_pos.mpr h)).mp hk
  let U := tpow Y k
  let A := tpow T k
  let B := U - A
  have hU := hY.tp.tpow k
  have hA := ht.tpow k
  have hc' := hc.subset (L.supp_pow k)
  have hB : TP (L.pow k) B (k * w + C) := by
    simpa only [B, U, A, max_eq_left (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg k))]
      using hU.sub hA hc'
  have hpair := (hY.pow k).prod (hY.pow k)
  have hw := hc'.subset ((Layout.supp_prod (L.pow k) (L.pow k)).trans
    (Set.union_subset Set.Subset.rfl Set.Subset.rfl))
  have hG := ((hA.tmul hU).add (hB.tmul hA) hw).mono
    (show _ ≤ k * p + k * w + 2 * C by
      rw [max_eq_right (by linarith only [hc.nonneg])]
      linarith)
  have hH := hB.tmul hB
  have eq : tmul U U = tmul A U + tmul B A + tmul B B := by
    funext x
    simp only [tmul_apply, Pi.add_apply, B, Pi.sub_apply]
    ring
  have h₄ (x : (Fin k → X) × (Fin k → X)) :
      ∃ z : ℤ, tmul B B x = 2 ^ 2 * z := by
    obtain ⟨a, ha⟩ := even_power hY he k x.1
    obtain ⟨b, hb⟩ := even_power hY he k x.2
    refine ⟨a * b, ?_⟩
    simp only [tmul_apply, B, U, A, Pi.sub_apply, ha, hb, Int.cast_mul]
    ring
  have ha := paired_bound hpair eq h₄
    hG hH (by linarith only [mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg k)]) hw
  linarith only [ha, hgap]

end NATG

#print axioms NATG.target_le_of_even_lift
