import OAI.LinearAlgebra.SpectralBooks.MaskDiagonal
import OAI.LinearAlgebra.SpectralBooks.SiteFlattening

/-! Independent shared indices in finite coordinate spaces. A family is indexed by
`J`, so equal supports still describe independent labels. -/

noncomputable section
open scoped Classical
open OAI.LinearAlgebra.SpectralBooks

namespace NATG

/-- An alphabet has positive cardinality and is read by at least one vertex. -/
structure SharedFamily (V J : Type) where
  support : J → Finset V
  occupied : ∀ j, (support j).Nonempty
  dim : J → ℕ
  positive : ∀ j, 0 < dim j

variable {V J : Type}

/-- A nonempty set of users of a label meets both shores. -/
def Splits (S U : Finset V) : Prop :=
  (∃ v ∈ U, v ∈ S) ∧ (∃ v ∈ U, v ∉ S)

namespace SharedFamily
variable (F : SharedFamily V J)

/-- All independent choices of the labels. -/
abbrev Assignment := ∀ j, Fin (F.dim j)

/-- At vertex v a label outside its support contributes a singleton factor. -/
abbrev Leg (v : V) := ∀ j, SiteTensor.MaskLeg (F.support j) (Fin (F.dim j)) v

def term (a : F.Assignment) (v : V) : F.Leg v := fun j _ => a j

theorem term_injective : Function.Injective F.term := by
  intro a b h
  funext j
  obtain ⟨v, hv⟩ := F.occupied j
  exact congrFun (congrFun (congrFun h v) j) hv

section
variable [Fintype J] [Fintype V]

instance finiteLeg (v : V) : Fintype (F.Leg v) := Fintype.ofFinite _

/-- Sum of the coordinate basis tensors, one per global assignment. -/
def tensor (K : Type) [Field K] : SiteTensor.Raw.{0} V K :=
  ⟨F.Leg, F.finiteLeg, Crossing.basisTensor F.term⟩

theorem coeff_term (K : Type) [Field K] (a : F.Assignment) :
    (F.tensor K).coeff (F.term a) = 1 := by
  simp [tensor, Crossing.basisTensor, F.term_injective.eq_iff]

theorem coeff_eq (K : Type) [Field K] (x : ∀ v, F.Leg v) :
    (F.tensor K).coeff x = if ∃ a, x = F.term a then 1 else 0 := by
  split
  · obtain ⟨a, rfl⟩ := ‹∃ a, x = F.term a›
    exact F.coeff_term K a
  · have h : ∀ a, x ≠ F.term a := not_exists.mp ‹¬ ∃ a, x = F.term a›
    simp [tensor, Crossing.basisTensor, h]

end

/-- Labels visible on exactly one shore, and labels visible on both. -/
abbrev Left (S : Finset V) :=
  ∀ j : {j // ¬ ∃ v ∈ F.support j, v ∉ S}, Fin (F.dim j)
abbrev Right (S : Finset V) :=
  ∀ j : {j // ¬ ∃ v ∈ F.support j, v ∈ S}, Fin (F.dim j)
abbrev Across (S : Finset V) :=
  ∀ j : {j // Splits S (F.support j)}, Fin (F.dim j)

def defaultAssignment : F.Assignment := fun j => ⟨0, F.positive j⟩

variable (S : Finset V)

theorem onLeft {j : J} (h : ¬ ∃ v ∈ F.support j, v ∉ S) :
    ∃ v ∈ F.support j, v ∈ S := by
  obtain ⟨v,hv⟩ := F.occupied j
  exact ⟨v, hv, Classical.byContradiction fun hn => h ⟨v, hv, hn⟩⟩

theorem onRight {j : J} (h : ¬ ∃ v ∈ F.support j, v ∈ S) :
    ∃ v ∈ F.support j, v ∉ S := by
  obtain ⟨v,hv⟩ := F.occupied j
  exact ⟨v, hv, fun hn => h ⟨v, hv, hn⟩⟩

/-- Split the assignment once, before forming any tensor or choosing a field. -/
def join : F.Across S × F.Left S × F.Right S ≃ F.Assignment where
  toFun t j :=
    if hr : ∃ v ∈ F.support j, v ∉ S then
      if hl : ∃ v ∈ F.support j, v ∈ S then t.1 ⟨j,hl,hr⟩ else t.2.2 ⟨j,hl⟩
    else t.2.1 ⟨j,hr⟩
  invFun a := (fun j => a j, fun j => a j, fun j => a j)
  left_inv := by
    rintro ⟨z,l,r⟩
    refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
    · simp [j.property.1, j.property.2]
    · simp [j.property]
    · simp [j.property, F.onRight S j.property]
  right_inv := by
    intro a
    funext j
    dsimp
    split_ifs <;> rfl

abbrev Row := ∀ v : {v // v ∈ S}, F.Leg v
abbrev Col := ∀ v : {v // v ∉ S}, F.Leg v

def row (l : F.Left S) (z : F.Across S) : F.Row S :=
  fun v j h =>
    if hr : ∃ u ∈ F.support j, u ∉ S then z ⟨j,⟨v,h,v.property⟩,hr⟩
    else l ⟨j,hr⟩

def col (r : F.Right S) (z : F.Across S) : F.Col S :=
  fun v j h =>
    if hl : ∃ u ∈ F.support j, u ∈ S then z ⟨j,hl,⟨v,h,v.property⟩⟩
    else r ⟨j,hl⟩

theorem row_eq {l l' : F.Left S} {z z' : F.Across S} :
    F.row S l z = F.row S l' z' ↔ l = l' ∧ z = z' := by
  constructor
  · intro h
    constructor
    · funext j
      obtain ⟨v,hv,hs⟩ := F.onLeft S j.property
      have he := congrFun (congrFun (congrFun h ⟨v,hs⟩) j.val) hv
      simpa [row,j.property] using he
    · funext j
      obtain ⟨v,hv,hs⟩ := j.property.1
      have he := congrFun (congrFun (congrFun h ⟨v,hs⟩) j.val) hv
      simpa [row,j.property.2] using he
  · rintro ⟨rfl,rfl⟩
    rfl

theorem col_eq {r r' : F.Right S} {z z' : F.Across S} :
    F.col S r z = F.col S r' z' ↔ r = r' ∧ z = z' := by
  constructor
  · intro h
    constructor
    · funext j
      obtain ⟨v,hv,hs⟩ := F.onRight S j.property
      have he := congrFun (congrFun (congrFun h ⟨v,hs⟩) j.val) hv
      simpa [col,j.property] using he
    · funext j
      obtain ⟨v,hv,hs⟩ := j.property.2
      have he := congrFun (congrFun (congrFun h ⟨v,hs⟩) j.val) hv
      simpa [col,j.property.1] using he
  · rintro ⟨rfl,rfl⟩
    rfl

theorem cut_term (z : F.Across S) (l : F.Left S) (r : F.Right S) :
    Crossing.cutEquiv (· ∈ S) F.Leg (F.term (F.join S (z,l,r))) =
    (F.row S l z, F.col S r z) := by
  apply Prod.ext
  · funext v j hj
    change F.join S (z,l,r) j = F.row S l z v j hj
    have hl : ∃ u ∈ F.support j, u ∈ S := ⟨v, hj, v.property⟩
    simp [join, row, hl]
  · funext v j hj
    change F.join S (z,l,r) j = F.col S r z v j hj
    have hr : ∃ u ∈ F.support j, u ∉ S := ⟨v, hj, v.property⟩
    simp [join, col, hr]

end SharedFamily
end NATG
