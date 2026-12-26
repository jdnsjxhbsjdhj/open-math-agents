import Mathlib

/-!
# An `∞`-action of an affine group scheme that cannot be strictified

Source: https://mathoverflow.net/questions/368809

Conventions. A profinite group `G` is regarded as the affine group scheme `Spec C(G, ℤ)`, where
`C(G, ℤ)` is the ring of locally constant functions. The scheme `BG_m = G ^ m` is written as
`G ^ (m + 1) / G`, so its ring of functions `baseFn G m` consists of the locally constant functions
on `G ^ (m + 1)` invariant under the diagonal translation; `base G` is this cosimplicial ring.

An `∞`-action of `G` on a derived affine scheme `Spec A` is a cosimplicial diagram `D` of simplicial
commutative rings under `base G`, with `D^0 = A`, such that all maps `A ⊗ C(G^m, ℤ) → D^m` are weak
equivalences (that is, `Spec D^m = X × G ^ m`). Every diagram in the `∞`-category of simplicial
commutative rings is represented by such a strictly commutative cosimplicial diagram.

A strict action is a levelwise coaction of `C(G, ℤ)` on a simplicial commutative ring `A'`, that is
an action of `G` on `A'` by automorphisms with open stabilizers. Its cobar diagram has
`A'_q ⊗ C(G^m, ℤ)` in bidegree `(m, q)`, written as the ring of locally constant maps
`f : G ^ (m + 1) → A'_q` with `f (g h) = g (f h)`. An `∞`-action is strictifiable if it is connected
with the cobar diagram of a strict action by a zigzag of levelwise weak equivalences.

The theorem: for `G = (ℤ/2)^ℕ` there is an `∞`-action on a derived affine scheme which is not
strictifiable. So the answer to the question is negative.
-/

namespace OMA.S_mo_368809

open CategoryTheory Opposite TensorProduct

/-- Simplicial commutative rings. -/
abbrev SRing := SimplexCategoryᵒᵖ ⥤ CommRingCat.{0}

/-- The alternating sum of the face maps. -/
def bd (X : SRing) (q : ℕ) : X.obj (op (.mk (q + 1))) →+ X.obj (op (.mk q)) :=
  ∑ i : Fin (q + 2), (-1 : ℤ) ^ (i : ℕ) • (X.map (SimplexCategory.δ i).op).hom.toAddMonoidHom

/-- The cycles of the complex with differential `bd`. -/
def IsCycle (X : SRing) : (q : ℕ) → X.obj (op (.mk q)) → Prop
  | 0, _ => True
  | q + 1, a => bd X q a = 0

/-- Weak equivalences of simplicial commutative rings: maps that are surjective and injective on
the homology of the alternating sum complex, which computes the homotopy groups. -/
def IsWeakEquiv {X Y : SRing} (f : X ⟶ Y) : Prop :=
  ∀ q : ℕ,
    (∀ y, IsCycle Y q y → ∃ x, IsCycle X q x ∧ ∃ z, y = (f.app (op (.mk q))).hom x + bd Y q z) ∧
    (∀ x, IsCycle X q x → (∃ z, (f.app (op (.mk q))).hom x = bd Y q z) → ∃ w, x = bd X q w)

section Group

variable (G : Type) [Group G] [TopologicalSpace G]

/-- Functions on `BG_m`: locally constant functions on `G ^ (m + 1)` invariant under `G`. -/
def baseFn (m : SimplexCategory) : Subring ((Fin (m.len + 1) → G) → ℤ) where
  carrier := {f | IsLocallyConstant f ∧ ∀ (g : G) h, f (fun i => g * h i) = f h}
  mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, fun g h => by
    simp only [Pi.mul_apply, ha.2 g h, hb.2 g h]⟩
  one_mem' := ⟨IsLocallyConstant.const 1, fun _ _ => rfl⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, fun g h => by
    simp only [Pi.add_apply, ha.2 g h, hb.2 g h]⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ => rfl⟩
  neg_mem' := fun ha => ⟨ha.1.neg, fun g h => by simp only [Pi.neg_apply, ha.2 g h]⟩

/-- Reindexing of tuples along a map of simplices, as a map on functions. -/
def reindex (R : Type) [CommRing R] {m m' : SimplexCategory} (α : m ⟶ m') :
    ((Fin (m.len + 1) → G) → R) →+* ((Fin (m'.len + 1) → G) → R) :=
  Pi.ringHom fun h => Pi.evalRingHom (fun _ => R) (fun i => h (α.toOrderHom i))

/-- The cosimplicial ring of functions on `BG`, discrete in the simplicial direction. -/
def base : SimplexCategory ⥤ SRing where
  obj m := (Functor.const _).obj (CommRingCat.of (baseFn G m))
  map {m m'} α := (Functor.const _).map (CommRingCat.ofHom
    ((reindex G ℤ α).restrict (baseFn G _) (baseFn G _)
      fun _ hf => ⟨(hf.1.comp_continuous
          (f := fun (h : Fin (m'.len + 1) → G) (i : Fin (m.len + 1)) => h (α.toOrderHom i))
          (continuous_pi fun _ => continuous_apply _)),
        fun g h => hf.2 g _⟩))
  map_id _ := rfl
  map_comp _ _ := rfl

variable {G}

/-- A simplicial ring tensored with a ring. -/
def tens (X : SRing) (R : Type) [CommRing R] : SRing where
  obj q := CommRingCat.of (X.obj q ⊗[ℤ] R)
  map θ := CommRingCat.ofHom
    (Algebra.TensorProduct.map (X.map θ).hom.toIntAlgHom (AlgHom.id ℤ R)).toRingHom
  map_id q := CommRingCat.hom_ext (RingHom.ext fun x => TensorProduct.induction_on x
    ((RingHom.map_zero _).trans (RingHom.map_zero _).symm) (fun a b => by simp)
    fun a b ha hb => (RingHom.map_add _ a b).trans
      ((congrArg₂ (· + ·) ha hb).trans (RingHom.map_add _ a b).symm))
  map_comp θ θ' := CommRingCat.hom_ext (RingHom.ext fun x => TensorProduct.induction_on x
    ((RingHom.map_zero _).trans (RingHom.map_zero _).symm) (fun a b => by simp)
    fun a b ha hb => (RingHom.map_add _ a b).trans
      ((congrArg₂ (· + ·) ha hb).trans (RingHom.map_add _ a b).symm))

/-- The functions on `BG_m`, mapped to the bidegree `(m, q)` of a diagram under `base G`. -/
def unitHom (D : Under (base G)) (m : SimplexCategory) (q : SimplexCategoryᵒᵖ) :
    baseFn G m →+* (D.right.obj m).obj q :=
  ((D.hom.app m).app q).hom

/-- The map `D^0 ⊗ C(BG_m, ℤ) → D^m` given by the vertex `0` of the simplex `m`. -/
def segal (D : Under (base G)) (m : SimplexCategory) :
    tens (D.right.obj (.mk 0)) (baseFn G m) ⟶ D.right.obj m where
  app q := CommRingCat.ofHom (Algebra.TensorProduct.productMap
    ((D.right.map (SimplexCategory.const (.mk 0) m 0)).app q).hom.toIntAlgHom
    (unitHom D m q).toIntAlgHom).toRingHom
  naturality q q' θ := CommRingCat.hom_ext (RingHom.ext fun x => TensorProduct.induction_on x
    ((RingHom.map_zero _).trans (RingHom.map_zero _).symm) (fun a b => by
    have h1 := congrArg (fun φ => φ.hom a)
      ((D.right.map (SimplexCategory.const (.mk 0) m 0)).naturality θ)
    have h2 := congrArg (fun φ => φ.hom b) ((D.hom.app m).naturality θ)
    exact (congrArg₂ (· * ·) h1 h2).trans (map_mul ((D.right.obj m).map θ).hom _ _).symm)
    fun a b ha hb => (RingHom.map_add _ a b).trans
      ((congrArg₂ (· + ·) ha hb).trans (RingHom.map_add _ a b).symm))

variable (G) in
/-- An `∞`-action of `G` on the derived affine scheme with ring `D^0`. -/
structure InfinityAction where
  /-- the cosimplicial diagram, under the functions on `BG` -/
  D : Under (base G)
  /-- the degree `m` part is `D^0 ⊗ C(G ^ m, ℤ)` -/
  isWeakEquiv_segal : ∀ m, IsWeakEquiv (segal D m)

variable (G) in
/-- A strict action: `G` acts on a simplicial commutative ring with open stabilizers. -/
structure StrictAction where
  /-- the simplicial ring -/
  A : SRing
  /-- the action -/
  ρ : G →* Aut A
  isOpen_stabilizer : ∀ q (a : A.obj q), IsOpen {g : G | ((ρ g).hom.app q).hom a = a}

namespace StrictAction

variable (S : StrictAction G)

/-- The ring in bidegree `(m, q)` of the cobar diagram. -/
def fn (m : SimplexCategory) (q : SimplexCategoryᵒᵖ) :
    Subring ((Fin (m.len + 1) → G) → S.A.obj q) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (g : G) h, f (fun i => g * h i) = ((S.ρ g).hom.app q).hom (f h)}
  mul_mem' := fun ha hb => ⟨ha.1.mul hb.1, fun g h => by
    simp only [Pi.mul_apply, ha.2 g h, hb.2 g h, map_mul]⟩
  one_mem' := ⟨IsLocallyConstant.const 1, fun g h => by simp only [Pi.one_apply, map_one]⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, fun g h => by
    simp only [Pi.add_apply, ha.2 g h, hb.2 g h, map_add]⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, fun g h => by simp only [Pi.zero_apply, map_zero]⟩
  neg_mem' := fun ha => ⟨ha.1.neg, fun g h => by simp only [Pi.neg_apply, ha.2 g h, map_neg]⟩

/-- The cobar diagram of a strict action. -/
def cobar : SimplexCategory ⥤ SRing where
  obj m :=
    { obj := fun q => CommRingCat.of (S.fn m q)
      map := fun {q q'} θ => CommRingCat.ofHom
        (((S.A.map θ).hom.compLeft (Fin (m.len + 1) → G)).restrict (S.fn m q) (S.fn m q')
          fun f hf => ⟨hf.1.comp _, fun g h => by
            have h1 := congrArg (fun φ => φ.hom (f h)) ((S.ρ g).hom.naturality θ)
            simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
            simp only [RingHom.compLeft_apply, Function.comp_apply, hf.2 g h, h1]⟩)
      map_id := fun q => CommRingCat.hom_ext (RingHom.ext fun f => Subtype.ext (funext fun h =>
        congrArg (fun φ => φ.hom (f.1 h)) (S.A.map_id q)))
      map_comp := fun θ θ' => CommRingCat.hom_ext (RingHom.ext fun f => Subtype.ext (funext fun h =>
        congrArg (fun φ => φ.hom (f.1 h)) (S.A.map_comp θ θ'))) }
  map {m m'} α :=
    { app := fun q => CommRingCat.ofHom ((reindex G (S.A.obj q) α).restrict (S.fn m q) (S.fn m' q)
        fun f hf => ⟨(hf.1.comp_continuous
          (f := fun (h : Fin (m'.len + 1) → G) (i : Fin (m.len + 1)) => h (α.toOrderHom i))
          (continuous_pi fun _ => continuous_apply _)),
          fun g h => hf.2 g _⟩)
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cobar diagram under the functions on `BG`. -/
def under : Under (base G) := Under.mk (Y := S.cobar)
  { app := fun m =>
      { app := fun q => CommRingCat.ofHom
          (((Int.castRingHom (S.A.obj q)).compLeft (Fin (m.len + 1) → G)).restrict
            (baseFn G m) (S.fn m q) fun f hf => ⟨hf.1.comp _, fun g h => by
              simp only [RingHom.compLeft_apply, Function.comp_apply, hf.2 g h, eq_intCast,
                map_intCast]⟩)
        naturality := fun q q' θ => CommRingCat.hom_ext (RingHom.ext fun f =>
          Subtype.ext (funext fun h => (map_intCast (S.A.map θ).hom _).symm)) }
    naturality := fun _ _ _ => rfl }

end StrictAction

/-- One levelwise weak equivalence between cosimplicial diagrams under the functions on `BG`. -/
def LevelwiseEquiv (D D' : Under (base G)) : Prop :=
  ∃ f : D ⟶ D', ∀ m, IsWeakEquiv (f.right.app m)

/-- `D` is connected with the cobar diagram of a strict action by a zigzag of levelwise weak
equivalences. -/
def IsStrictifiable (D : InfinityAction G) : Prop :=
  ∃ S : StrictAction G, Relation.EqvGen LevelwiseEquiv D.D S.under

end Group

/-- See the header of the file. -/
theorem main :
    ∃ D : InfinityAction (ℕ → Multiplicative (ZMod 2)), ¬ IsStrictifiable D := by
  sorry

end OMA.S_mo_368809
