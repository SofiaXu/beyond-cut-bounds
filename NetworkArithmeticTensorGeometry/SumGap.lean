import NetworkArithmeticTensorGeometry.Sums
import OAI.LinearAlgebra.SpectralBooks.SiteFlatteningOperations

/-! # The three-site ordinary sum obstruction from ATG
Two different threshold cuts select different branches. The summands
are placed in disjoint local blocks of one and the same format. -/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open scoped Classical
namespace NATG.SumGap

variable {V K : Type} [Fintype V] [Field K]

def blank (T : Raw.{0} V K) : Raw.{0} V K := ⟨T.Leg, T.finiteLeg, 0⟩

theorem blank_rank (S : Finset V) (T : Raw.{0} V K) :
    flatRank S (blank T) = 0 := by
  have h : flatten S (blank T) = 0 := by ext; rfl
  rw [flatRank, h, Matrix.rank_zero]

theorem add_rank (S : Finset V) (h : S.Nonempty) (g : ∃ v, v ∉ S) (T U : Raw.{0} V K) :
    flatRank S (T.add U) = flatRank S T + flatRank S U := by
  let : Nonempty {v // v ∈ S} := h.to_subtype
  let : Nonempty {v // v ∉ S} := by obtain ⟨v,hv⟩ := g; exact ⟨⟨v,hv⟩⟩
  exact cutMatrix_rank_sumCoeff (· ∈ S) T.coeff U.coeff

theorem ordinary_sum (T U : Raw.{0} V K) :
    (∀ y, (T.add U).coeff y = (T.add (blank U)).coeff y + ((blank T).add U).coeff y) := by
  intro y
  simp [Raw.add, blank, sumCoeff, pushCoeff]

abbrev Sites := Fin 3
def chain (i : Sites) {d : ℕ} (hd : 1 < d) : SharedFamily Sites Unit where
  support _ := {i,1}
  occupied _ := Finset.insert_nonempty _ _
  dim _ := d
  positive _ := lt_trans zero_lt_one hd

def score (T : Raw.{0} Sites K) :=
  bits (flatRank {0} T) + bits (flatRank {2} T)

theorem score_add (T U : Raw.{0} Sites K) :
    score (T.add U) = bits (flatRank {0} T + flatRank {0} U) +
      bits (flatRank {2} T + flatRank {2} U) := by
  unfold score
  rw [add_rank _ (Finset.singleton_nonempty _) ⟨1,by decide⟩,
      add_rank _ (Finset.singleton_nonempty _) ⟨1,by decide⟩]

theorem excess {d : ℕ} (hd : 1 < d) : bits d + 2 < bits (d + 1) + bits (d + 1) := by
  have hd' : (1 : ℝ) < d := by exact_mod_cast hd
  have h : (d : ℝ) * (2 * 2) < (d + 1 : ℝ) * (d + 1) := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hd')]
  have hl := Real.logb_lt_logb (show (1 : ℝ) < 2 by norm_num) (by positivity) h
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) (by norm_num),
    Real.logb_mul (by positivity) (by positivity), Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    at hl
  unfold bits
  rw [Nat.cast_add, Nat.cast_one]
  linarith

theorem ordinary_gap (K : Type) [Field K] {d : ℕ} (hd : 1 < d) :
    let T := (chain 0 hd).tensor K
    let U := (chain 2 hd).tensor K
    (∀ y, (T.add U).coeff y = (T.add (blank U)).coeff y + ((blank T).add U).coeff y) ∧
    max (score (T.add (blank U))) (score ((blank T).add U)) + 2 < score (T.add U) := by
  dsimp only
  refine ⟨ordinary_sum _ _, ?_⟩
  rw [score_add, score_add, score_add]
  simp only [blank_rank, zero_add, add_zero, flatRank, SharedFamily.rank_flatten]
  have h1 : bits 1 = 0 := by simp [bits]
  have hs := excess hd
  simp [SharedFamily.crossing, Splits, chain, h1, show 1 + d = d + 1 from Nat.add_comm _ _]
  exact hs

end NATG.SumGap

#print axioms NATG.SumGap.ordinary_gap
