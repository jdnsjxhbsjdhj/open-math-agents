import Mathlib.Topology.CompactOpen
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Constructions
import Mathlib.Data.Nat.Prime.Basic

/-!
# Question on the fiber of the double suspension

Source: https://mathoverflow.net/questions/487670
Credit: @592pmp4wyd-dot

Let `p` be an odd prime and localize all spaces at `p`.  Write `W^n` for
the homotopy fiber of the double suspension `E^2 : S^n → Ω^2 S^(n+2)`, and
`X{p}` for the homotopy fiber of the degree-`p` map `X → X`.  The first map
in the composite
  `(*)  W^(2np-1) → W^(2np-1){p} → S^(2np-1){p}`
is a section of `W^(2np-1){p} → W^(2np-1)` (it exists because
`W^(2np-1)` has exponent `p`, by Cohen–Moore–Neisendorfer), and the second
map is induced by `W^(2np-1) → S^(2np-1)`.  The question is whether the
homotopy fiber of `(*)` is equivalent to `W^(2n-1)`; equivalently, whether
`(*)` is the map `(**)` in Gray's fiber sequence
`W^(2np-1) → S^(2np-1){p} → B W^(2n-1)`.

Formalization choices, made explicit because the source leaves them open:

* Pointed spaces, pointed maps, pointed homotopies, loop spaces, (reduced)
  suspensions, spheres (iterated suspensions of `S^0`), the canonical
  suspension map `E`, homotopy fibers, path concatenation, the section
  built from a null-homotopy of the `p`-th power map, the induced map of
  homotopy fibers, and the composite `(*)` are all defined concretely
  below from Mathlib topology.
* `p`-local spheres are recorded as data (`PLocSphere`): a pointed space
  with a spheroid from the ordinary sphere, path-connected, `p`-local in
  the sense that multiplication by every prime `q ≠ p` is bijective on
  `π₀` of every iterated loop space, and universal for pointed maps into
  `p`-local spaces.  The double suspension on a `p`-local sphere is a
  pointed map carrying the spheroid to the double loop of the spheroid
  composed with the canonical `E^2`, which pins it down up to homotopy.
* The source says "*a* section".  `main` quantifies over *every*
  H-structure on `W^(2np-1)`, every null-homotopy of its `p`-th power map
  (equivalently every section), every co-H-structure on `S^(2np-1)`
  (giving the degree-`p` map), and every compatibility homotopy between
  the two degree-`p` maps.  This is the universal reading; it implies the
  existential reading, since a section exists.  The dimension parameter
  `n ≥ 1` is quantified explicitly.
-/

namespace OMA.S_mo_487670

open Topology unitInterval

/-- A pointed topological space. -/
structure PTop where
  carrier : Type
  [top : TopologicalSpace carrier]
  pt : carrier

instance (X : PTop) : TopologicalSpace X.carrier := X.top

/-- A pointed continuous map. -/
structure PMap (X Y : PTop) where
  toFun : X.carrier → Y.carrier
  cont : Continuous toFun
  pt_map : toFun X.pt = Y.pt

namespace PMap

def id (X : PTop) : PMap X X where
  toFun := _root_.id
  cont := continuous_id
  pt_map := rfl

def const (X Y : PTop) : PMap X Y where
  toFun := fun _ => Y.pt
  cont := continuous_const
  pt_map := rfl

def comp {X Y Z : PTop} (g : PMap Y Z) (f : PMap X Y) : PMap X Z where
  toFun := g.toFun ∘ f.toFun
  cont := g.cont.comp f.cont
  pt_map := by simp [f.pt_map, g.pt_map]

end PMap

/-- A pointed homotopy between pointed maps. -/
structure PHomotopy {X Y : PTop} (f g : PMap X Y) where
  H : X.carrier × I → Y.carrier
  cont : Continuous H
  zero : ∀ x, H (x, 0) = f.toFun x
  one : ∀ x, H (x, 1) = g.toFun x
  pt_h : ∀ t, H (X.pt, t) = Y.pt

/-- Pointed homotopy equivalence of pointed spaces. -/
structure HEquiv (X Y : PTop) where
  f : PMap X Y
  g : PMap Y X
  left : PHomotopy (g.comp f) (PMap.id X)
  right : PHomotopy (f.comp g) (PMap.id Y)

/-- The product of pointed spaces. -/
def prod (X Y : PTop) : PTop where
  carrier := X.carrier × Y.carrier
  pt := (X.pt, Y.pt)

def pairMap {X Y Z : PTop} (f : PMap X Y) (g : PMap X Z) : PMap X (prod Y Z) where
  toFun := fun x => (f.toFun x, g.toFun x)
  cont := f.cont.prodMk g.cont
  pt_map := by simp [prod, f.pt_map, g.pt_map]

def fstMap (X Y : PTop) : PMap (prod X Y) X where
  toFun := Prod.fst
  cont := continuous_fst
  pt_map := rfl

def sndMap (X Y : PTop) : PMap (prod X Y) Y where
  toFun := Prod.snd
  cont := continuous_snd
  pt_map := rfl

/-- Paths in a pointed space between two points. -/
def PathIn (Y : PTop) (a b : Y.carrier) : Type :=
  { γ : C(I, Y.carrier) // γ 0 = a ∧ γ 1 = b }

/-- The homotopy fiber of a pointed map, as a pointed space. -/
def hofib {X Y : PTop} (f : PMap X Y) : PTop where
  carrier := { p : X.carrier × C(I, Y.carrier) // p.2 0 = f.toFun p.1 ∧ p.2 1 = Y.pt }
  pt := ⟨(X.pt, ContinuousMap.const I Y.pt), by simp [f.pt_map]⟩

/-- Projection from a homotopy fiber to the source. -/
def hofibProj {X Y : PTop} (f : PMap X Y) : PMap (hofib f) X where
  toFun := fun p => p.1.1
  cont := continuous_fst.comp continuous_subtype_val
  pt_map := rfl

/-- The loop space of a pointed space. -/
def Loop (X : PTop) : PTop where
  carrier := { γ : C(I, X.carrier) // γ 0 = X.pt ∧ γ 1 = X.pt }
  pt := ⟨ContinuousMap.const I X.pt, by simp⟩

/-- Iterated loop spaces. -/
def LoopN : ℕ → PTop → PTop
  | 0, X => X
  | k + 1, X => Loop (LoopN k X)

/-- Postcomposition on loop spaces. -/
def loopMap {X Y : PTop} (f : PMap X Y) : PMap (Loop X) (Loop Y) where
  toFun := fun γ => ⟨⟨f.toFun ∘ γ.1, f.cont.comp γ.1.continuous⟩, by
    constructor <;> simp [γ.2.1, γ.2.2, f.pt_map]⟩
  cont := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact f.cont.comp (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  pt_map := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    show f.toFun X.pt = Y.pt; exact f.pt_map

/-- The setoid collapsing the ends and the basepoint line of `X × I`. -/
def suspSetoid (X : PTop) : Setoid (X.carrier × I) where
  r a b := a = b ∨ ((a.2 = 0 ∨ a.2 = 1 ∨ a.1 = X.pt) ∧ (b.2 = 0 ∨ b.2 = 1 ∨ b.1 = X.pt))
  iseqv := by
    constructor
    · intro a; exact Or.inl rfl
    · intro a b h
      rcases h with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha⟩
    · intro a b c hab hbc
      rcases hab with rfl | ⟨ha, hb⟩
      · exact hbc
      · rcases hbc with rfl | ⟨hb', hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩

/-- The reduced suspension of a pointed space. -/
def Susp (X : PTop) : PTop where
  carrier := Quotient (suspSetoid X)
  pt := Quotient.mk _ (X.pt, 0)

def suspMk (X : PTop) (x : X.carrier) (t : I) : (Susp X).carrier :=
  Quotient.mk _ (x, t)

/-- The canonical map `E : X → Ω Σ X`. -/
def suspUnit (X : PTop) : PMap X (Loop (Susp X)) where
  toFun := fun x => ⟨⟨fun t => suspMk X x t,
    continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩, by
    constructor
    · apply Quotient.sound
      exact Or.inr ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · apply Quotient.sound
      exact Or.inr ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩⟩
  cont := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_quotient_mk'.comp (continuous_fst.prodMk continuous_snd)
  pt_map := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    apply Quotient.sound
    exact Or.inr ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl)⟩

/-- Spheres as iterated reduced suspensions of `S^0`. -/
def Sphere : ℕ → PTop
  | 0 => { carrier := Bool, pt := false }
  | n + 1 => Susp (Sphere n)

/-- The canonical double suspension `E^2 : S^n → Ω^2 S^(n+2)`. -/
def doubleSusp (n : ℕ) : PMap (Sphere n) (Loop (Loop (Sphere (n + 2)))) :=
  (loopMap (suspUnit (Sphere (n + 1)))).comp (suspUnit (Sphere n))

/-- Concatenation of paths, reparametrized on the two halves of `I`. -/
noncomputable def pathConcat {Y : PTop} {a b c : Y.carrier}
    (α : PathIn Y a b) (β : PathIn Y b c) : PathIn Y a c :=
  ⟨⟨fun t => if (t : ℝ) ≤ 1 / 2
      then α.1 ⟨min 1 (2 * t), by
        have ht := t.2
        simp only [unitInterval, Set.mem_Icc] at ht ⊢
        exact ⟨le_min (by norm_num) (by linarith [ht.1]), min_le_left _ _⟩⟩
      else β.1 ⟨max 0 (2 * t - 1), by
        have ht := t.2
        simp only [unitInterval, Set.mem_Icc] at ht ⊢
        exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [ht.2])⟩⟩, by
      apply Continuous.if_le
      · exact α.1.continuous.comp (by fun_prop)
      · exact β.1.continuous.comp (by fun_prop)
      · exact continuous_subtype_val
      · exact continuous_const
      · intro t ht
        have h1 : (2 : ℝ) * t = 1 := by linarith [ht]
        simp [h1, α.2.2, β.2.1]⟩, by
    constructor
    · simp [α.2.1]
    · norm_num [β.2.2]⟩

/-- Iterated concatenation of loops: the `q`-th power in the loop space. -/
noncomputable def loopPow {X : PTop} : ℕ → (Loop X).carrier → (Loop X).carrier
  | 0, _ => (Loop X).pt
  | q + 1, γ => pathConcat (loopPow q γ) γ

/-- `p`-locality: multiplication by every prime `q ≠ p` is bijective on
`π₀` of every iterated loop space (stated without forming the quotient). -/
def IsPLocal (p : ℕ) (Y : PTop) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ p → ∀ k : ℕ, ∀ γ : (Loop (LoopN k Y)).carrier,
    ∃ δ : (Loop (LoopN k Y)).carrier,
      Nonempty (PathIn (Loop (LoopN k Y)) (loopPow q δ) γ) ∧
      ∀ δ' : (Loop (LoopN k Y)).carrier,
        Nonempty (PathIn (Loop (LoopN k Y)) (loopPow q δ') γ) →
        Nonempty (PathIn (Loop (LoopN k Y)) δ' δ)

/-- A `p`-local sphere of a given dimension, recorded by its spheroid,
path-connectedness, `p`-locality, and universal property for maps into
`p`-local spaces. -/
structure PLocSphere (p dim : ℕ) where
  space : PTop
  spheroid : PMap (Sphere dim) space
  connected : ∀ y : space.carrier, Nonempty (PathIn space space.pt y)
  isLocal : IsPLocal p space
  universal : ∀ (Y : PTop), IsPLocal p Y → ∀ f : PMap (Sphere dim) Y,
    ∃ g : PMap space Y, Nonempty (PHomotopy (g.comp spheroid) f) ∧
      ∀ g' : PMap space Y, Nonempty (PHomotopy (g'.comp spheroid) f) →
        Nonempty (PHomotopy g' g)

/-- The double suspension on `p`-local spheres, pinned down by requiring
it to carry the spheroid to the double loop of the spheroid composed with
the canonical `E^2`. -/
structure PLocDoubleSusp {p dim : ℕ} (A : PLocSphere p dim)
    (B : PLocSphere p (dim + 2)) where
  E2 : PMap A.space (Loop (Loop B.space))
  compat : PHomotopy (E2.comp A.spheroid)
    ((loopMap (loopMap B.spheroid)).comp (doubleSusp dim))

/-- An H-space structure: multiplication with homotopy unit and
associativity laws. -/
structure HStructure (X : PTop) where
  mul : PMap (prod X X) X
  unitL : PHomotopy (mul.comp (pairMap (PMap.const X X) (PMap.id X))) (PMap.id X)
  unitR : PHomotopy (mul.comp (pairMap (PMap.id X) (PMap.const X X))) (PMap.id X)
  assoc : PHomotopy
    (mul.comp (pairMap (mul.comp (pairMap
      ((fstMap X X).comp (fstMap (prod X X) X))
      ((sndMap X X).comp (fstMap (prod X X) X)))) (sndMap (prod X X) X)))
    (mul.comp (pairMap ((fstMap X X).comp (fstMap (prod X X) X))
      (mul.comp (pairMap ((sndMap X X).comp (fstMap (prod X X) X))
        (sndMap (prod X X) X)))))

/-- The `q`-th power map of an H-space. -/
def powMap {X : PTop} (H : HStructure X) : ℕ → PMap X X
  | 0 => PMap.const X X
  | q + 1 => H.mul.comp (pairMap (powMap H q) (PMap.id X))

/-- The wedge of pointed spaces. -/
def wedgeSetoid (X Y : PTop) : Setoid (X.carrier ⊕ Y.carrier) where
  r a b := a = b ∨ ((a = Sum.inl X.pt ∨ a = Sum.inr Y.pt) ∧
    (b = Sum.inl X.pt ∨ b = Sum.inr Y.pt))
  iseqv := by
    constructor
    · intro a; exact Or.inl rfl
    · intro a b h
      rcases h with rfl | ⟨ha, hb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha⟩
    · intro a b c hab hbc
      rcases hab with rfl | ⟨ha, hb⟩
      · exact hbc
      · rcases hbc with rfl | ⟨hb', hc⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hc⟩

def Wedge (X Y : PTop) : PTop where
  carrier := Quotient (wedgeSetoid X Y)
  pt := Quotient.mk _ (Sum.inl X.pt)

def wedgeInl (X Y : PTop) : PMap X (Wedge X Y) where
  toFun := fun x => Quotient.mk _ (Sum.inl x)
  cont := continuous_quotient_mk'.comp continuous_inl
  pt_map := rfl

def wedgeInr (X Y : PTop) : PMap Y (Wedge X Y) where
  toFun := fun y => Quotient.mk _ (Sum.inr y)
  cont := continuous_quotient_mk'.comp continuous_inr
  pt_map := by
    apply Quotient.sound
    exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩

/-- Maps out of a wedge. -/
def wedgeMap {X Y Z : PTop} (f : PMap X Z) (g : PMap Y Z) :
    PMap (Wedge X Y) Z where
  toFun := Quotient.lift (Sum.elim f.toFun g.toFun) (by
    intro a b h
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [f.pt_map, g.pt_map])
  cont := Continuous.quotient_lift (f.cont.sumElim g.cont) _
  pt_map := f.pt_map

/-- The fold map out of a wedge. -/
def wedgeFold (X : PTop) : PMap (Wedge X X) X :=
  wedgeMap (PMap.id X) (PMap.id X)

/-- A co-H-space structure: a pinch map with homotopy counit laws. -/
structure CoHStructure (X : PTop) where
  pinch : PMap X (Wedge X X)
  counitL : PHomotopy ((wedgeMap (PMap.id X) (PMap.const X X)).comp pinch)
    (PMap.id X)
  counitR : PHomotopy ((wedgeMap (PMap.const X X) (PMap.id X)).comp pinch)
    (PMap.id X)

/-- The degree-`q` map of a co-H-space. -/
def degCoH {X : PTop} (C : CoHStructure X) : ℕ → PMap X X
  | 0 => PMap.const X X
  | q + 1 => (wedgeMap (degCoH C q) (PMap.id X)).comp C.pinch

/-- The section of `W{p} → W` built from a null-homotopy of the `p`-th
power map of the H-space `W`. -/
def sectionMap {W : PTop} (H : HStructure W) {p : ℕ}
    (null : PHomotopy (powMap H p) (PMap.const W W)) :
    PMap W (hofib (powMap H p)) where
  toFun := fun w => ⟨(w, ⟨fun t => null.H (w, t),
    null.cont.comp (continuous_const.prodMk continuous_id)⟩),
    null.zero w, null.one w⟩
  cont := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_id
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact null.cont
  pt_map := by
    apply Subtype.ext
    show (W.pt, _) = (hofib (powMap H p)).pt.1
    refine Prod.ext rfl ?_
    apply ContinuousMap.ext
    intro t
    exact null.pt_h t

/-- The map of homotopy fibers induced by `W → S`, given a compatibility
homotopy between the degree-`p` maps. -/
noncomputable def inducedMap {W S : PTop} (H : HStructure W) {p : ℕ}
    (proj : PMap W S) (degS : PMap S S)
    (compat : PHomotopy (degS.comp proj) (proj.comp (powMap H p))) :
    PMap (hofib (powMap H p)) (hofib degS) where
  toFun := fun wα => ⟨(proj.toFun wα.1.1,
    (pathConcat
      (⟨⟨fun t => compat.H (wα.1.1, t),
        compat.cont.comp (continuous_const.prodMk continuous_id)⟩,
        compat.zero wα.1.1, compat.one wα.1.1⟩ :
        PathIn S (degS.toFun (proj.toFun wα.1.1))
          (proj.toFun ((powMap H p).toFun wα.1.1)))
      (⟨⟨proj.toFun ∘ wα.1.2, proj.cont.comp wα.1.2.continuous⟩,
        by simp [wα.2.1], by simp [wα.2.2, proj.pt_map]⟩ :
        PathIn S (proj.toFun ((powMap H p).toFun wα.1.1)) S.pt)).1),
    by
      constructor
      · simp [pathConcat, compat.zero, PMap.comp]
      · norm_num [pathConcat, wα.2.2, proj.pt_map]⟩
  cont := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact proj.cont.comp (continuous_fst.comp continuous_subtype_val)
    · apply ContinuousMap.continuous_of_continuous_uncurry
      apply Continuous.if_le
      · exact compat.cont.comp
          ((continuous_fst.comp continuous_subtype_val |>.comp continuous_fst).prodMk
            (by fun_prop : Continuous fun p : (hofib (powMap H p)).carrier × I =>
              (⟨min 1 (2 * p.2), by
                have ht := p.2.2
                simp only [unitInterval, Set.mem_Icc] at ht ⊢
                exact ⟨le_min (by norm_num) (by linarith [ht.1]), min_le_left _ _⟩⟩ : I)))
      · exact proj.cont.comp (continuous_eval.comp
          (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
            (by fun_prop : Continuous fun p : (hofib (powMap H p)).carrier × I =>
              (⟨max 0 (2 * p.2 - 1), by
                have ht := p.2.2
                simp only [unitInterval, Set.mem_Icc] at ht ⊢
                exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [ht.2])⟩⟩ : I))))
      · exact continuous_subtype_val.comp continuous_snd
      · exact continuous_const
      · intro p hp
        have h1 : (2 : ℝ) * p.2 = 1 := by linarith [hp]
        simp only [pathConcat]
        simp [h1, compat.one, p.1.2.1, PMap.comp]
  pt_map := by
    apply Subtype.ext
    show (proj.toFun (hofib (powMap H p)).pt.1.1, _) = (hofib degS).pt.1
    refine Prod.ext proj.pt_map ?_
    apply ContinuousMap.ext
    intro t
    show (if (t : ℝ) ≤ 1 / 2 then compat.H (W.pt, _) else proj.toFun W.pt) = S.pt
    split_ifs
    · exact compat.pt_h _
    · exact proj.pt_map

/-- The question on the fiber of the double suspension: for an odd prime
`p` and `n ≥ 1`, with all spaces localized at `p`, the homotopy fiber of
the composite `(*) W^(2np-1) → W^(2np-1){p} → S^(2np-1){p}` is homotopy
equivalent to `W^(2n-1)`, for every choice of H-structure, section
(null-homotopy), co-H-structure, and compatibility homotopy. -/
theorem main : ∀ (p n : ℕ), p.Prime → p ≠ 2 → 1 ≤ n →
    ∀ (Sbig : PLocSphere p (2 * n * p - 1))
      (Sbig2 : PLocSphere p (2 * n * p - 1 + 2))
      (Ssmall : PLocSphere p (2 * n - 1))
      (Ssmall2 : PLocSphere p (2 * n - 1 + 2))
      (Ebig : PLocDoubleSusp Sbig Sbig2)
      (Esmall : PLocDoubleSusp Ssmall Ssmall2)
      (H : HStructure (hofib Ebig.E2))
      (coH : CoHStructure Sbig.space)
      (null : PHomotopy (powMap H p) (PMap.const _ _))
      (compat : PHomotopy ((degCoH coH p).comp (hofibProj Ebig.E2))
        ((hofibProj Ebig.E2).comp (powMap H p))),
      Nonempty (HEquiv
        (hofib ((inducedMap H (hofibProj Ebig.E2) (degCoH coH p) compat).comp
          (sectionMap H null)))
        (hofib Esmall.E2)) := by
  sorry

end OMA.S_mo_487670
