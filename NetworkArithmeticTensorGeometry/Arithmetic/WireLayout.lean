import NetworkArithmeticTensorGeometry.Arithmetic.Wires
import NetworkArithmeticTensorGeometry.Arithmetic.WireObstruction
import OAI.LinearAlgebra.SpectralBooks.ClassComparison

/-! # Planar arithmetic obstruction for finite products of binary wires

An integer representative records the same target in the binary and real
restriction semirings. The planar layout groups all legs at each position
without identifying their coordinates. A real restriction transports to a
complex layout restriction, even when several sites coincide.
-/

noncomputable section
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.NumberTheory.Transcendence.Tensor
open scoped Classical

namespace NATG
namespace WireLayout

variable {V : Type} {p : V → Plane}

private def layout (p : V → Plane) (A : V → Type) : Layout Plane (∀ i, A i) :=
  Layout.pi fun i => Layout.atom (p i) (A i)

private theorem layout_supp (p : V → Plane) (A : V → Type) :
    (layout p A).supp ⊆ Set.range p := by
  rintro s ⟨x, y, h⟩
  by_contra hn
  exact h fun i hi => (hn ⟨i, hi.symm⟩).elim

variable [Fintype V]

private theorem res (p : V → Plane) {X Y : Raw.{0} V ℝ} (h : X.Restricts Y) :
    (layout p Y.Leg).Res (fun y => (Y.coeff y : ℂ)) (layout p X.Leg)
      (fun x => (X.coeff x : ℂ)) := by
  obtain ⟨m, hm⟩ := h
  let factor (i : V) (yx : (∀ j, Y.Leg j) × (∀ j, X.Leg j)) : ℂ :=
    m i (yx.2 i) (yx.1 i)
  rw [Layout.res_iff]
  refine ⟨fun yx => ∏ i, factor i yx, Layout.pure_prod (T := factor) ?_, ?_⟩
  · intro i _
    apply Layout.At.pure (s := p i)
    intro a b hab
    unfold factor
    rw [hab.1 i rfl, hab.2 i rfl]
  · intro x
    simp only [hm x, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod, factor]

variable [Nonempty V]

/-- The coefficient array, its two field images and the layout use one
fixed set of local bases. -/
private def Model (p : V → Plane) (A : TensorClass.{0} V (ZMod 2))
    (B : TensorClass.{0} V ℝ) (w : ℝ) : Prop :=
  ∃ R : Raw.{0} V ℤ, ofRaw (R.mapScalars (Int.castRingHom (ZMod 2))) = A ∧
    ofRaw (R.mapScalars (Int.castRingHom ℝ)) = B ∧
    IsTarget (layout p R.Leg) (fun x => (R.coeff x : ℂ)) w

private theorem Model.unit (p : V → Plane) : Model p 1 1 0 := by
  refine ⟨Raw.one V ℤ, map_one (mapScalars (Int.castRingHom (ZMod 2))),
    map_one (mapScalars (Int.castRingHom ℝ)), ?_⟩
  have h : IsTarget (Layout.wire (0 : Plane) 0 Unit) (wire Unit ℂ) 0 := by
    simpa using IsTarget.wire (0 : Plane) 0 Unit
  let e := (Equiv.ofUnique (V → PUnit) Unit).trans (Equiv.prodUnique Unit Unit).symm
  refine h.reindex e ?_ ?_
  · intro s x y
    constructor
    · exact fun _ => ⟨fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩
    · exact fun _ _ _ => Subsingleton.elim (α := PUnit) ..
  · intro z
    simp [Raw.one, wire]

variable {A A' : TensorClass.{0} V (ZMod 2)} {B B' : TensorClass.{0} V ℝ} {w w' : ℝ}

private theorem Model.mul (h : Model p A B w) (g : Model p A' B' w') :
    Model p (A * A') (B * B') (w + w') := by
  obtain ⟨X, rfl, rfl, hx⟩ := h
  obtain ⟨Y, rfl, rfl, hy⟩ := g
  refine ⟨X.mul Y, map_mul (mapScalars (Int.castRingHom (ZMod 2))) (ofRaw X) (ofRaw Y),
    map_mul (mapScalars (Int.castRingHom ℝ)) (ofRaw X) (ofRaw Y), ?_⟩
  refine (hx.prod hy).reindex (Equiv.arrowProdEquivProdArrow V X.Leg Y.Leg) ?_ ?_
  · intro s x y
    constructor
    · intro e
      exact ⟨fun i hi => congrArg Prod.fst (e i hi), fun i hi => congrArg Prod.snd (e i hi)⟩
    · exact fun e i hi => Prod.ext (e.1 i hi) (e.2 i hi)
  · intro z
    exact Int.cast_mul _ _

private theorem Model.pow (h : Model p A B w) (n : ℕ) :
    Model p (A ^ n) (B ^ n) (n * w) := by
  induction n with
  | zero => simpa using Model.unit p
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul h

variable [DecidableEq V]

private def read (a b : V) (x : ∀ i, MaskLeg {a,b} (Fin 2) i) : Fin 2 × Fin 2 :=
  (x a (by simp), x b (by simp))

omit [Fintype V] [Nonempty V] in
private theorem read_bijective {a b : V} (hab : a ≠ b) : Function.Bijective (read a b) := by
  constructor
  · intro x y h
    funext i hi
    rcases Finset.mem_insert.mp hi with rfl | h'
    · exact congrArg Prod.fst h
    · obtain rfl := Finset.mem_singleton.mp h'
      exact congrArg Prod.snd h
  · intro z
    exact ⟨fun i _ => if i = a then z.1 else z.2, by simp [read, hab.symm]⟩

private def edge (a b : V) : Raw.{0} V ℤ :=
  ⟨MaskLeg {a,b} (Fin 2), fun _ => Fintype.ofFinite _, fun x => wire (Fin 2) ℤ (read a b x)⟩

omit [Nonempty V] in
private theorem cast_edge (a b : V) (K : Type) [Field K] :
    (edge a b).mapScalars (Int.castRingHom K) = Raw.maskDiagonal K {a,b} (Fin 2) := by
  have hc (x : ∀ i, MaskLeg {a,b} (Fin 2) i) :
      (wire (Fin 2) ℤ (read a b x) : K) = (Raw.maskDiagonal K {a,b} (Fin 2)).coeff x := by
    have ha : a ∈ ({a,b} : Finset V) := by simp
    have he : (∀ i (hi : i ∈ ({a,b} : Finset V)), x i hi = x a ha) ↔
        (read a b x).1 = (read a b x).2 := by
      constructor
      · exact fun h => (h b (by simp)).symm
      · intro h i hi
        rcases Finset.mem_insert.mp hi with rfl | hb
        · rfl
        · obtain rfl := Finset.mem_singleton.mp hb
          exact h.symm
    rw [Raw.maskDiagonal_coeff_at _ ha]
    simp only [he]
    simp [wire]
  exact congrArg (fun f => (⟨MaskLeg {a,b} (Fin 2), fun _ => Fintype.ofFinite _, f⟩ :
    Raw.{0} V K)) (funext hc)

private theorem Model.pair (p : V → Plane) (a b : V) :
    Model p (ofRaw (Raw.maskDiagonal (ZMod 2) {a,b} (Fin 2)))
      (ofRaw (Raw.maskDiagonal ℝ {a,b} (Fin 2))) (dist (p a) (p b)) := by
  by_cases hab : a = b
  · subst b
    simpa [ofRaw_maskDiagonal_singleton] using Model.unit p
  refine ⟨edge a b, congrArg ofRaw (cast_edge a b _), congrArg ofRaw (cast_edge a b _), ?_⟩
  have hw : IsTarget (Layout.wire (p a) (p b) (Fin 2)) (wire (Fin 2) ℂ)
      (dist (p a) (p b)) := by
    simpa [bits_eq] using IsTarget.wire (p a) (p b) (Fin 2)
  refine hw.reindex (Equiv.ofBijective _ (read_bijective hab)) ?_ ?_
  · intro s x y
    constructor
    · intro e
      exact ⟨fun hs => congrFun (e a hs) _, fun hs => congrFun (e b hs) _⟩
    · intro e i hi
      funext h
      rcases Finset.mem_insert.mp h with rfl | hb
      · exact e.1 hi
      · obtain rfl := Finset.mem_singleton.mp hb
        exact e.2 hi
  · intro z
    change (wire (Fin 2) ℤ (read a b z) : ℂ) = wire (Fin 2) ℂ (read a b z)
    simp [wire]

private theorem model (p : V → Plane) (x : V × V → ℕ) :
    Model p (wireClass (ZMod 2) x) (wireClass ℝ x)
      (∑ e : V × V, (x e : ℝ) * dist (p e.1) (p e.2)) := by
  unfold wireClass
  generalize (Finset.univ : Finset (V × V)) = s
  induction s using Finset.induction_on with
  | empty => simpa using Model.unit p
  | insert e s he ih =>
    simp only [Finset.prod_insert he, Finset.sum_insert he]
    exact ((Model.pair p e.1 e.2).pow (x e)).mul ih

private theorem model_price (p : V → EuclideanSpace ℝ (Option Unit))
    (r : V → Plane) (hr : ∀ i j, dist (r i) (r j) = dist (p i) (p j)) (x : V × V → ℕ) :
    Model r (wireClass (ZMod 2) x) (wireClass ℝ x) (planeWireCost p x) := by
  simpa only [hr, planeWireCost] using model r x

omit [DecidableEq V] [Nonempty V] in
private theorem Model.supply (h : Model p A B w) {R : Raw.{0} V ℝ}
    (hr : ofRaw R ≤ B) : TP (layout p R.Leg) (fun x => (R.coeff x : ℂ)) w := by
  obtain ⟨X, _, rfl, hx⟩ := h
  have hp : TP (layout p X.Leg) (fun x => ((X.coeff x : ℝ) : ℂ)) w := by
    simpa only [Complex.ofReal_intCast] using hx.tp
  exact hp.res (res p (ofRaw_le_iff.mp hr))

end WireLayout
open WireLayout

/-- For a fixed finite planar placement the same constant works for every
target wire product and every finite local direct sum of supplies. The
integer hypothesis concerns only the overall lifting tensor. -/
theorem plane_wire_obstruction [RobustPrice] {V : Type} [Fintype V] [Nonempty V]
    [DecidableEq V] (p : V → EuclideanSpace ℝ (Option Unit)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : V × V → ℕ) {L : ℕ} (Y : Fin L → V × V → ℕ),
      Lift (wireClass (ZMod 2) X) (∑ i, wireClass ℝ (Y i)) →
        ∃ i, planeWireCost p X ≤ planeWireCost p (Y i) + C * Real.logb 2 L := by
  let e : Option Unit ≃ Fin 2 := Fintype.equivOfCardEq (by simp)
  let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let r : V → Plane := E ∘ p
  have hr (i j : V) : dist (r i) (r j) = dist (p i) (p j) := E.isometry.dist_eq _ _
  obtain ⟨C, hc⟩ := exists_width (Set.finite_range r)
  refine ⟨C, hc.nonneg, ?_⟩
  intro X L Y h
  have hL : 0 < L := by
    by_contra! hzero
    have hn := h.nonzero (wireClass_ne_zero _ X)
    have h0 : L = 0 := Nat.eq_zero_of_le_zero hzero
    subst L
    exact hn (by simp)
  let : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun i => planeWireCost p (Y i))
    Finset.univ_nonempty
  obtain ⟨R, hR, _, htarget⟩ := model_price p r hr X
  obtain ⟨T, hT, ht⟩ := h.in_format _ hR
  let S : Raw.{0} V ℝ := ⟨R.Leg, R.finiteLeg, fun x => (T x : ℝ)⟩
  obtain ⟨z, hz, hle⟩ := images_of_le_sum S (fun j => wireClass ℝ (Y j)) ht
  have hpart (j : Fin L) : TP (layout r R.Leg) (fun x => (z j x : ℂ))
      (planeWireCost p (Y i)) :=
    ((model_price p r hr (Y j)).supply (R := {S with coeff := z j}) (hle j)).mono
      (hi j (Finset.mem_univ _))
  refine ⟨i, target_le_of_even_lift (T := fun x => (T x : ℂ)) htarget ?_ ?_⟩
  · intro x
    obtain ⟨a, ha⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (T x) (R.coeff x) 2).mp (hT x)
    exact ⟨a, by exact_mod_cast ha⟩
  · have hs := TP.sum (hc.subset (layout_supp r R.Leg)) hpart
    rw [bits_eq, Fintype.card_fin] at hs
    refine hs.congr fun x => ?_
    have eq : (T x : ℝ) = ∑ j, z j x := by simpa only [Finset.sum_apply] using congrFun hz x
    rw [← Complex.ofReal_sum, ← eq, Complex.ofReal_intCast]

end NATG

#print axioms NATG.plane_wire_obstruction
