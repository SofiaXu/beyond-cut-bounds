import NetworkArithmeticTensorGeometry.Protocol.IndexOptimal

/-!
# Matching algebraic lower bound for indexing

Select the rows 000 and the three unit vectors. Select the columns asking
for zero at coordinate 0, or for one at any coordinate. The resulting
four by four matrix has a left inverse over any field. The product of
these inverses works for every block length.
-/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks

namespace NATG.Separation

private abbrev Pick := Option (Fin 3)

private def bitAt (r : Pick) (i : Fin 3) : Bool := decide (r = some i)

variable (K : Type) [Field K]

private def entry (r c : Pick) : K :=
  if bitAt r (c.getD 0) = c.isSome then 1 else 0

private def undo (r c : Pick) : K :=
  if c = none then (if r = none then 1 else if r = some 0 then 0 else -1)
  else if r = c then 1 else 0

private theorem inverse_entry (r c : Pick) :
    ∑ t, undo K r t * entry K t c = if r = c then (1 : K) else 0 := by
  rw [Fintype.sum_option]
  cases r <;> cases c <;> simp [undo, entry, bitAt]
  rename_i j
  rw [Finset.sum_eq_single j]
  · by_cases h : j = 0 <;> simp [h]
  · intro i _ hne
    simp [hne.symm]
  · simp

variable (k : ℕ)

private def config (a b : Fin k → Pick) : ∀ v, Input k v × Output k v
  | true => (fun t => bitAt (a t), ())
  | false => (fun t => (b t).getD 0, fun t => (b t).isSome)

private theorem config_coeff (a b : Fin k → Pick) :
    (Protocol.graphTensor K (index k)).coeff (config k a b) =
      ∏ t, entry K (a t) (b t) := by
  have he : index k (fun v => (config k a b v).1) = (fun v => (config k a b v).2) ↔
      ∀ t, bitAt (a t) ((b t).getD 0) = (b t).isSome := by
    constructor
    · intro h t
      exact congrFun (congrFun h false) t
    · intro h
      funext v
      cases v
      · exact funext h
      · rfl
  simp only [Protocol.graphTensor, he, entry]
  split
  · rename_i hall
    simp [hall]
  · rename_i hn
    obtain ⟨i, hi⟩ := not_forall.mp hn
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem index_rank_lower : 4 ^ k ≤ flatRank {true} (Protocol.graphTensor K (index k)) := by
  let : DecidableEq Bool := fun _ _ => Classical.propDecidable _
  let T := Protocol.graphTensor K (index k)
  let e := Crossing.cutEquiv (· ∈ ({true} : Finset Bool)) T.Leg
  let r := fun a => (e (config k a a)).1
  let c := fun b => (e (config k b b)).2
  let M := (flatten {true} T).submatrix r c
  have hm (a b : Fin k → Pick) : M a b = ∏ i, entry K (a i) (b i) := by
    have he : (r a, c b) = e (config k a b) := by
      apply Prod.ext
      · funext ⟨v, hv⟩
        obtain rfl := Finset.mem_singleton.mp hv
        rfl
      · funext ⟨v, hv⟩
        cases v
        · rfl
        · exact (hv (Finset.mem_singleton.mpr rfl)).elim
    change T.coeff (e.symm (r a, c b)) = _
    rw [he, e.symm_apply_apply (config k a b)]
    exact config_coeff K k a b
  let L : Matrix (Fin k → Pick) (Fin k → Pick) K := fun a b => ∏ i, undo K (a i) (b i)
  have hleft : L * M = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [L, hm, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => Pick)
      (fun i t => undo K (a i) t * entry K t (b i))]
    simp only [inverse_entry]
    by_cases hab : a = b
    · simp [hab]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [ite_eq_right hab]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have h := (Matrix.rank_mul_le_right L M).trans ((flatten {true} T).rank_submatrix_le r c)
  rw [hleft, Matrix.rank_one] at h
  rw [show Fintype.card (Fin k → Pick) = 4 ^ k by simp [Pick]] at h
  exact h

private theorem resource_rank (D : Unit → ℕ) (hD : ∀ u, 0 < D u) :
    flatRank {true} (net.resource K D hD) = D () := by
  rw [net.rank_resource, show net.boundary {true} = {()} from by decide, Finset.prod_singleton]

theorem index_rank : flatRank {true} (Protocol.graphTensor K (index k)) = 4 ^ k := by
  refine le_antisymm ?_ (index_rank_lower K k)
  exact (rank_flatten_mono {true} (index_restricts k K)).trans_eq (resource_rank K _ _)

/-- An optimum in the full set of local linear restrictions, with no
integrality condition on the logarithm of the resource dimension. -/
theorem index_algebraic_optimal :
    IsLeast {c : ℝ | ∃ (D : Unit → ℕ) (hD : ∀ u, 0 < D u),
      Restricts (Protocol.graphTensor K (index k)) (net.resource K D hD) ∧ net.cost D = c}
      ((k : ℝ) * 2) := by
  refine ⟨⟨_, _, index_restricts k K, resource_cost k⟩, ?_⟩
  rintro _ ⟨D, hD, h, rfl⟩
  have hd : 4 ^ k ≤ D () := (index_rank K k).symm.le.trans
    ((rank_flatten_mono {true} h).trans_eq (resource_rank K D hD))
  rw [← resource_cost k]
  exact Finset.sum_le_sum fun u _ =>
    mul_le_mul_of_nonneg_left (bits_mono (pow_pos (by decide : 0 < 4) k) (by cases u; exact hd))
      (net.price_nonneg u)

#print axioms index_rank_lower
#print axioms index_rank
#print axioms index_algebraic_optimal

end NATG.Separation
