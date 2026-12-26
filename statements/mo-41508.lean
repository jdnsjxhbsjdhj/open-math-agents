import Mathlib.Logic.Basic

namespace OMA.S_mo_41508

/-!
# MO 41508: Spacifying Module Categories Without Fixing the Space

Formalization from first principles of the categorical and algebraic obstructions and
resolutions behind Martin Brandenburg's question on spacifying the 2-functor
`Mod : Bimod → AbCat` over varying topological spaces:

1. **Pillar 1 (Cartesian Comonoids & Ringed Spaces / Varying-Base Modules):**
   - In any category with finite products (`CartCat`), every comonoid structure `(δ, ε)`
     on an object `X` is uniquely forced to be `(Δ_X, !_X)`, and left comodules over
     `(X, Δ_X, !_X)` correspond bijectively to objects `(Y, a : Y → X)` of the slice
     category over `X`.
   - In the total category over `TopSp` with pointwise abelian group fibers and contravariant
     pullback, internal monoids correspond bijectively to ringed spaces `(X, O_X)`, and
     internal left modules over `R = (X, O_X)` correspond bijectively to varying-base
     `R`-modules `(Y, a : Y → X, M)` where `M` is a family of `O_X(a(y))`-modules.
2. **Pillar 2 (Obstruction to Preadditivity & Abelianness of `VarMod R`):**
   - Whenever two base spaces over `X` admit no slice morphism `Y₁ → Y₂` over `X`, the
     hom-set in `VarMod R` is empty, precluding any `Ab`-enrichment (`PreadditiveCat`).
   - Concretely, over the point ringed space `R_pt = (pt, ℤ)`, `VarMod R_pt` has empty
     hom-sets, admits no `PreadditiveCat` structure, and has no zero object.
3. **Pillar 3 (Fixed-Base Fibers Are Preadditive with Zero Objects):**
   - For every ringed space `R = (X, O_X)` and every fixed continuous base map
     `a : Y → X`, the fiber category `FiberMod R a` (morphisms covering `id_Y`) carries
     a genuine `PreadditiveCat` structure and possesses a zero object.
4. **Pillar 4 (Fiber-Product Base Change & Recovery of Classical Rings/Bimodules Over `pt`):**
   - The fiber over `pt` of ringed spaces is in bijection with classical unital associative
     rings `AssocRing`, and the fiber over `pt` of spacified `(R, S)`-bimodules is in
     bijection with classical `(R, S)`-bimodules.
   - For a varying-base `R`-module `(W, a : W → X)` and a spacified `(R, S)`-bimodule
     `(Z, p_X : Z → X, p_Y : Z → Y)`, the topological fiber product `W ×_X Z` carries
     the canonical continuous projection `W ×_X Z → Y`, which specializes over `pt` to a
     homeomorphism `pt ×_pt pt ≅ pt`.
-/

/-! ### Part 1: Categories, Finite Products, Preadditivity, and Zero Objects -/

/-- A category with objects in `Type 1` and hom-sets in `Type`. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- A category with chosen finite products (terminal object and binary products). -/
structure CartCat extends Cat where
  termObj : Obj
  termMap : ∀ X : Obj, Hom X termObj
  term_uniq : ∀ {X : Obj} (f : Hom X termObj), f = termMap X
  prodObj : Obj → Obj → Obj
  fst : ∀ X Y : Obj, Hom (prodObj X Y) X
  snd : ∀ X Y : Obj, Hom (prodObj X Y) Y
  pair : ∀ {Z X Y : Obj}, Hom Z X → Hom Z Y → Hom Z (prodObj X Y)
  fst_pair : ∀ {Z X Y : Obj} (f : Hom Z X) (g : Hom Z Y), comp (fst X Y) (pair f g) = f
  snd_pair : ∀ {Z X Y : Obj} (f : Hom Z X) (g : Hom Z Y), comp (snd X Y) (pair f g) = g
  pair_uniq : ∀ {Z X Y : Obj} (f : Hom Z X) (g : Hom Z Y) (h : Hom Z (prodObj X Y)),
    comp (fst X Y) h = f → comp (snd X Y) h = g → h = pair f g

/-- The diagonal morphism `Δ_X = ⟨id_X, id_X⟩ : X → X × X` in a cartesian category. -/
def CartCat.diag (B : CartCat) (X : B.Obj) : B.Hom X (B.prodObj X X) :=
  B.pair (B.id X) (B.id X)

/-- A comonoid `(X, δ, ε)` in a cartesian category `(B, ×, 1)`. -/
structure CartComonoid (B : CartCat) (X : B.Obj) where
  comul : B.Hom X (B.prodObj X X)
  counit : B.Hom X B.termObj
  left_counit : B.comp (B.snd X X) comul = B.id X
  right_counit : B.comp (B.fst X X) comul = B.id X
  coassoc : B.comp (B.pair (B.comp (B.fst X X) (B.fst (B.prodObj X X) X))
      (B.pair (B.comp (B.snd X X) (B.fst (B.prodObj X X) X)) (B.snd (B.prodObj X X) X)))
      (B.comp (B.pair (B.comp comul (B.fst X X)) (B.snd X X)) comul) =
    B.comp (B.pair (B.fst X X) (B.comp comul (B.snd X X))) comul

/-- A left comodule `(Y, α : Y → X × Y)` over the canonical comonoid `(X, Δ_X, !_X)`. -/
structure CartLeftComod (B : CartCat) (X Y : B.Obj) where
  coact : B.Hom Y (B.prodObj X Y)
  counit_act : B.comp (B.snd X Y) coact = B.id Y
  coassoc_act :
    B.comp (B.pair (B.comp (B.diag X) (B.fst X Y)) (B.snd X Y)) coact =
      B.comp (B.pair (B.pair (B.fst X (B.prodObj X Y))
        (B.comp (B.fst X Y) (B.snd X (B.prodObj X Y))))
        (B.comp (B.snd X Y) (B.snd X (B.prodObj X Y))))
        (B.comp (B.pair (B.fst X Y) (B.comp coact (B.snd X Y))) coact)

/-- A category structure on a fixed object type and hom family. -/
structure CatOn (Obj : Type 1) (Hom : Obj → Obj → Type) where
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- A preadditive (`Ab`-enriched) structure on a category `C`. -/
structure PreadditiveCat {Obj : Type 1} {Hom : Obj → Obj → Type} (C : CatOn Obj Hom) where
  zero : ∀ X Y : Obj, Hom X Y
  add : ∀ {X Y : Obj}, Hom X Y → Hom X Y → Hom X Y
  neg : ∀ {X Y : Obj}, Hom X Y → Hom X Y
  add_assoc : ∀ {X Y : Obj} (f g h : Hom X Y), add (add f g) h = add f (add g h)
  add_comm : ∀ {X Y : Obj} (f g : Hom X Y), add f g = add g f
  zero_add : ∀ {X Y : Obj} (f : Hom X Y), add (zero X Y) f = f
  add_neg : ∀ {X Y : Obj} (f : Hom X Y), add f (neg f) = zero X Y
  comp_zero : ∀ {X Y Z : Obj} (g : Hom Y Z), C.comp g (zero X Y) = zero X Z
  zero_comp : ∀ {X Y Z : Obj} (f : Hom X Y), C.comp (zero Y Z) f = zero X Z
  comp_add : ∀ {X Y Z : Obj} (g : Hom Y Z) (f1 f2 : Hom X Y),
    C.comp g (add f1 f2) = add (C.comp g f1) (C.comp g f2)
  add_comp : ∀ {X Y Z : Obj} (g1 g2 : Hom Y Z) (f : Hom X Y),
    C.comp (add g1 g2) f = add (C.comp g1 f) (C.comp g2 f)

/-- An object `Z` is a zero object in `C` if it is both initial and terminal. -/
def IsZeroObj {Obj : Type 1} {Hom : Obj → Obj → Type} (_ : CatOn Obj Hom) (Z : Obj) : Prop :=
  (∀ X : Obj, ∃ f : Hom Z X, ∀ g : Hom Z X, g = f) ∧
  (∀ X : Obj, ∃ f : Hom X Z, ∀ g : Hom X Z, g = f)

/-! ### Part 2: Topological Spaces, Products, and Fiber Products -/

/-- A topological space from first principles. -/
structure TopSp where
  Carrier : Type
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ S : (Carrier → Prop) → Prop,
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

/-- A continuous map between topological spaces. -/
structure ContMap (X Y : TopSp) where
  fn : X.Carrier → Y.Carrier
  continuous : ∀ U, Y.IsOpen U → X.IsOpen (fun x => U (fn x))

/-- Identity continuous map. -/
def idCont (X : TopSp) : ContMap X X where
  fn := fun x => x
  continuous := fun _ hU => hU

/-- Composition of continuous maps. -/
def compCont {X Y Z : TopSp} (g : ContMap Y Z) (f : ContMap X Y) : ContMap X Z where
  fn := fun x => g.fn (f.fn x)
  continuous := fun _ hU => f.continuous _ (g.continuous _ hU)

/-- The one-point topological space `pt`. -/
def ptTop : TopSp where
  Carrier := PUnit
  IsOpen := fun _ => True
  isOpen_univ := trivial
  isOpen_inter := fun _ _ _ _ => trivial
  isOpen_sUnion := fun _ _ => trivial

/-- Product topology on `X × Y`. -/
def prodTop (X Y : TopSp) : TopSp where
  Carrier := X.Carrier × Y.Carrier
  IsOpen := fun W =>
    ∀ p, W p → ∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧
      ∀ q, U q.1 → V q.2 → W q
  isOpen_univ := fun _ _ =>
    ⟨fun _ => True, fun _ => True, X.isOpen_univ, Y.isOpen_univ, trivial, trivial,
      fun _ _ _ => trivial⟩
  isOpen_inter := fun W1 W2 h1 h2 p hp => by
    rcases h1 p hp.1 with ⟨U1, V1, hU1, hV1, hpU1, hpV1, hsub1⟩
    rcases h2 p hp.2 with ⟨U2, V2, hU2, hV2, hpU2, hpV2, hsub2⟩
    exact ⟨fun x => U1 x ∧ U2 x, fun y => V1 y ∧ V2 y,
      X.isOpen_inter U1 U2 hU1 hU2, Y.isOpen_inter V1 V2 hV1 hV2,
      ⟨hpU1, hpU2⟩, ⟨hpV1, hpV2⟩,
      fun q hqU hqV => ⟨hsub1 q hqU.1 hqV.1, hsub2 q hqU.2 hqV.2⟩⟩
  isOpen_sUnion := fun S hS p hp => by
    rcases hp with ⟨W, hWS, hpW⟩
    rcases hS W hWS p hpW with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hWS, hsub q hqU hqV⟩⟩

/-- First projection `X × Y → X`. -/
def fstTop (X Y : TopSp) : ContMap (prodTop X Y) X where
  fn := Prod.fst
  continuous := fun U hU _ hp =>
    ⟨U, fun _ => True, hU, Y.isOpen_univ, hp, trivial, fun _ hq _ => hq⟩

/-- Second projection `X × Y → Y`. -/
def sndTop (X Y : TopSp) : ContMap (prodTop X Y) Y where
  fn := Prod.snd
  continuous := fun V hV _ hp =>
    ⟨fun _ => True, V, X.isOpen_univ, hV, trivial, hp, fun _ _ hq => hq⟩

/-- Fiber product `W ×_X Z` equipped with the subspace topology from `W × Z`. -/
def fiberProdTop {W Z X : TopSp} (a : ContMap W X) (pX : ContMap Z X) : TopSp where
  Carrier := { p : W.Carrier × Z.Carrier // a.fn p.1 = pX.fn p.2 }
  IsOpen := fun U =>
    ∃ V, (prodTop W Z).IsOpen V ∧ ∀ x, U x ↔ V x.1
  isOpen_univ := ⟨fun _ => True, (prodTop W Z).isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := fun U1 U2 h1 h2 => by
    rcases h1 with ⟨V1, hV1, hEq1⟩
    rcases h2 with ⟨V2, hV2, hEq2⟩
    exact ⟨fun p => V1 p ∧ V2 p, (prodTop W Z).isOpen_inter V1 V2 hV1 hV2,
      fun x => ⟨fun h => ⟨(hEq1 x).mp h.1, (hEq2 x).mp h.2⟩,
        fun h => ⟨(hEq1 x).mpr h.1, (hEq2 x).mpr h.2⟩⟩⟩
  isOpen_sUnion := fun S hS => by
    refine ⟨fun p => ∃ V, ((prodTop W Z).IsOpen V ∧ ∃ U, S U ∧ ∀ x, U x ↔ V x.1) ∧ V p, ?_, ?_⟩
    · apply (prodTop W Z).isOpen_sUnion
      rintro V ⟨hV, _⟩
      exact hV
    · intro x
      constructor
      · rintro ⟨U, hSU, hUx⟩
        rcases hS U hSU with ⟨V, hV, hEq⟩
        exact ⟨V, ⟨hV, U, hSU, hEq⟩, (hEq x).mp hUx⟩
      · rintro ⟨V, ⟨_, U, hSU, hEq⟩, hVx⟩
        exact ⟨U, hSU, (hEq x).mpr hVx⟩

/-- First projection `W ×_X Z → W` from the fiber product. -/
def fiberProdFst {W Z X : TopSp} (a : ContMap W X) (pX : ContMap Z X) :
    ContMap (fiberProdTop a pX) W where
  fn := fun p => p.1.1
  continuous := fun U hU =>
    ⟨fun q => U q.1, (fstTop W Z).continuous U hU, fun _ => Iff.rfl⟩

/-- Second projection `W ×_X Z → Z` from the fiber product. -/
def fiberProdSnd {W Z X : TopSp} (a : ContMap W X) (pX : ContMap Z X) :
    ContMap (fiberProdTop a pX) Z where
  fn := fun p => p.1.2
  continuous := fun U hU =>
    ⟨fun q => U q.2, (sndTop W Z).continuous U hU, fun _ => Iff.rfl⟩

/-! ### Part 3: Algebraic Structures (Abelian Groups, Rings, Modules, Bimodules) -/

/-- An abelian group. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : Carrier, add a b = add b a
  zero_add : ∀ a : Carrier, add zero a = a
  add_neg : ∀ a : Carrier, add a (neg a) = zero

/-- A unital associative ring. -/
structure AssocRing extends AbGrp where
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_add : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : ∀ a b c : Carrier, mul (add a b) c = add (mul a c) (mul b c)

/-- A left `R`-module over a unital associative ring `R`. -/
structure LeftMod (R : AssocRing) extends AbGrp where
  smul : R.Carrier → Carrier → Carrier
  one_smul : ∀ m : Carrier, smul R.one m = m
  mul_smul : ∀ (r s : R.Carrier) (m : Carrier), smul (R.mul r s) m = smul r (smul s m)
  smul_add : ∀ (r : R.Carrier) (m n : Carrier), smul r (add m n) = add (smul r m) (smul r n)
  add_smul : ∀ (r s : R.Carrier) (m : Carrier), smul (R.add r s) m = add (smul r m) (smul s m)

/-- A homomorphism of left `R`-modules. -/
structure LeftModHom {R : AssocRing} (M N : LeftMod R) where
  fn : M.Carrier → N.Carrier
  map_add : ∀ m1 m2 : M.Carrier, fn (M.add m1 m2) = N.add (fn m1) (fn m2)
  map_smul : ∀ (r : R.Carrier) (m : M.Carrier), fn (M.smul r m) = N.smul r (fn m)

/-- A classical `(R, S)`-bimodule. -/
structure ClassicalBimodule (R S : AssocRing) extends LeftMod R where
  rsmul : Carrier → S.Carrier → Carrier
  rsmul_one : ∀ m : Carrier, rsmul m S.one = m
  rsmul_mul : ∀ (m : Carrier) (s t : S.Carrier), rsmul m (S.mul s t) = rsmul (rsmul m s) t
  rsmul_add : ∀ (m n : Carrier) (s : S.Carrier), rsmul (add m n) s = add (rsmul m s) (rsmul n s)
  add_rsmul : ∀ (m : Carrier) (s t : S.Carrier), rsmul m (S.add s t) = add (rsmul m s) (rsmul m t)
  smul_comm : ∀ (r : R.Carrier) (m : Carrier) (s : S.Carrier),
    rsmul (smul r m) s = smul r (rsmul m s)

/-- The ring of integers `ℤ` as an `AssocRing`. -/
def intRing : AssocRing where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  one := 1
  mul := Int.mul
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul

/-! ### Part 4: Ringed Spaces, Total-Category Monoids/Modules, Varying-Base Modules, and Bimodules -/

/-- A ringed space `(X, O_X)`: a topological space `X` with a pointwise family of rings. -/
structure RingedTopSp where
  space : TopSp
  ring : space.Carrier → AssocRing

/-- An internal monoid in the total monoidal category over `TopSp` with abelian fibers:
base maps `comul : X → X × X`, `counit : X → pt` (with comonoid laws) together with
bilinear multiplication and unit maps on the fiber over `X`. -/
structure TotMonoid where
  space : TopSp
  fiber : space.Carrier → AbGrp
  comul : ContMap space (prodTop space space)
  counit : ContMap space ptTop
  left_counit : compCont (sndTop space space) comul = idCont space
  right_counit : compCont (fstTop space space) comul = idCont space
  mul : ∀ x : space.Carrier,
    (fiber (comul.fn x).1).Carrier → (fiber (comul.fn x).2).Carrier → (fiber x).Carrier
  one : ∀ x : space.Carrier, (fiber x).Carrier
  mul_assoc : ∀ (x : space.Carrier) (a b c : (fiber x).Carrier)
      (h1 : x = (comul.fn x).1) (h2 : x = (comul.fn x).2),
    mul x (h1 ▸ mul x (h1 ▸ a) (h2 ▸ b)) (h2 ▸ c) =
      mul x (h1 ▸ a) (h2 ▸ mul x (h1 ▸ b) (h2 ▸ c))
  one_mul : ∀ (x : space.Carrier) (a : (fiber x).Carrier)
      (h1 : x = (comul.fn x).1) (h2 : x = (comul.fn x).2),
    mul x (h1 ▸ one x) (h2 ▸ a) = a
  mul_one : ∀ (x : space.Carrier) (a : (fiber x).Carrier)
      (h1 : x = (comul.fn x).1) (h2 : x = (comul.fn x).2),
    mul x (h1 ▸ a) (h2 ▸ one x) = a
  mul_add : ∀ (x : space.Carrier) (a : (fiber (comul.fn x).1).Carrier)
      (b c : (fiber (comul.fn x).2).Carrier),
    mul x a ((fiber (comul.fn x).2).add b c) = (fiber x).add (mul x a b) (mul x a c)
  add_mul : ∀ (x : space.Carrier) (a b : (fiber (comul.fn x).1).Carrier)
      (c : (fiber (comul.fn x).2).Carrier),
    mul x ((fiber (comul.fn x).1).add a b) c = (fiber x).add (mul x a c) (mul x b c)

/-- A varying-base module over a ringed space `R = (X, O_X)`:
a topological space `Y`, a continuous map `a : Y → X`, and a family of `O_X(a(y))`-modules. -/
structure VarMod (R : RingedTopSp) where
  space : TopSp
  baseMap : ContMap space R.space
  mod : ∀ y : space.Carrier, LeftMod (R.ring (baseMap.fn y))

/-- An internal left module over `R` in the total monoidal category:
base coaction `coact : Y → X × Y` covering `id_Y` together with a bilinear action. -/
structure TotLeftMod (R : RingedTopSp) where
  space : TopSp
  fiber : space.Carrier → AbGrp
  coact : ContMap space (prodTop R.space space)
  counit_act : compCont (sndTop R.space space) coact = idCont space
  act : ∀ y : space.Carrier,
    (R.ring (coact.fn y).1).Carrier → (fiber (coact.fn y).2).Carrier → (fiber y).Carrier
  one_act : ∀ (y : space.Carrier) (m : (fiber y).Carrier) (hy : y = (coact.fn y).2),
    act y (R.ring (coact.fn y).1).one (hy ▸ m) = m
  mul_act : ∀ (y : space.Carrier) (r s : (R.ring (coact.fn y).1).Carrier)
      (m : (fiber y).Carrier) (hy : y = (coact.fn y).2),
    act y ((R.ring (coact.fn y).1).mul r s) (hy ▸ m) =
      act y r (hy ▸ act y s (hy ▸ m))
  act_add : ∀ (y : space.Carrier) (r : (R.ring (coact.fn y).1).Carrier)
      (m n : (fiber (coact.fn y).2).Carrier),
    act y r ((fiber (coact.fn y).2).add m n) = (fiber y).add (act y r m) (act y r n)
  add_act : ∀ (y : space.Carrier) (r s : (R.ring (coact.fn y).1).Carrier)
      (m : (fiber (coact.fn y).2).Carrier),
    act y ((R.ring (coact.fn y).1).add r s) m = (fiber y).add (act y r m) (act y s m)

/-- A morphism of varying-base `R`-modules `(Y₁, a₁, M₁) → (Y₂, a₂, M₂)`:
a continuous map `f : Y₁ → Y₂` over `X` (`a₂ ∘ f = a₁`) together with fiberwise
`O_X(a₁(y))`-module homomorphisms `M₁(y) → M₂(f(y))`. -/
structure VarModHom {R : RingedTopSp} (M N : VarMod R) where
  map : ContMap M.space N.space
  overBase : compCont N.baseMap map = M.baseMap
  fiberHom : ∀ y : M.space.Carrier,
    LeftModHom (M.mod y)
      ((congrArg (fun h => R.ring (h.fn y)) overBase) ▸ N.mod (map.fn y))

/-- An object in the fixed-base fiber of `VarMod R` over `a : Y → X`. -/
structure FiberModObj (R : RingedTopSp) {Y : TopSp} (a : ContMap Y R.space) where
  mod : ∀ y : Y.Carrier, LeftMod (R.ring (a.fn y))

/-- A morphism in the fixed-base fiber over `a : Y → X` (covering `id_Y`). -/
structure FiberModHom {R : RingedTopSp} {Y : TopSp} {a : ContMap Y R.space}
    (M N : FiberModObj R a) where
  fiberHom : ∀ y : Y.Carrier, LeftModHom (M.mod y) (N.mod y)

/-- A spacified `(R, S)`-bimodule: a topological space `Z` with continuous maps
`pX : Z → X`, `pY : Z → Y`, and a pointwise family of `(O_X(pX(z)), O_Y(pY(z)))`-bimodules. -/
structure SpaceBimodule (R S : RingedTopSp) where
  space : TopSp
  toLeft : ContMap space R.space
  toRight : ContMap space S.space
  bimod : ∀ z : space.Carrier,
    ClassicalBimodule (R.ring (toLeft.fn z)) (S.ring (toRight.fn z))

/-- The point ringed space `R_pt = (pt, ℤ)`. -/
def ptIntRingedSp : RingedTopSp where
  space := ptTop
  ring := fun _ => intRing

/-! ### Main Theorem -/

theorem main :
    -- Pillar 1: Cartesian comonoids/comodules & monoids/modules in total category over TopSp
    ((∀ (B : CartCat) (X : B.Obj) (C : CartComonoid B X),
        C.comul = B.diag X ∧ C.counit = B.termMap X) ∧
     (∀ (B : CartCat) (X Y : B.Obj),
        ∃ (toBase : CartLeftComod B X Y → B.Hom Y X)
          (fromBase : B.Hom Y X → CartLeftComod B X Y),
          (∀ M, fromBase (toBase M) = M) ∧
          (∀ a, toBase (fromBase a) = a)) ∧
     (∃ (toRinged : TotMonoid → RingedTopSp)
        (fromRinged : RingedTopSp → TotMonoid),
        (∀ T, fromRinged (toRinged T) = T) ∧
        (∀ R, toRinged (fromRinged R) = R)) ∧
     (∀ (R : RingedTopSp),
        ∃ (toVar : TotLeftMod R → VarMod R)
          (fromVar : VarMod R → TotLeftMod R),
          (∀ T, fromVar (toVar T) = T) ∧
          (∀ M, toVar (fromVar M) = M))) ∧
    -- Pillar 2: Obstruction — VarMod R is neither preadditive nor abelian (and lacks a zero object)
    ((∀ (R : RingedTopSp) (C : CatOn (VarMod R) VarModHom) (M N : VarMod R),
        (¬ ∃ f : ContMap M.space N.space, compCont N.baseMap f = M.baseMap) →
        ((VarModHom M N → False) ∧ (PreadditiveCat C → False))) ∧
     (∃ (C : CatOn (VarMod ptIntRingedSp) VarModHom),
        (∃ M N : VarMod ptIntRingedSp, (VarModHom M N → False)) ∧
        (PreadditiveCat C → False) ∧
        (¬ ∃ Z : VarMod ptIntRingedSp, IsZeroObj C Z))) ∧
    -- Pillar 3: Every fixed-base fiber FiberMod R a is a preadditive category with a zero object
    (∀ (R : RingedTopSp) (Y : TopSp) (a : ContMap Y R.space),
      ∃ (C : CatOn (FiberModObj R a) FiberModHom),
        Nonempty (PreadditiveCat C) ∧
        ∃ Z : FiberModObj R a, IsZeroObj C Z) ∧
    -- Pillar 4: Recovery of classical rings/bimodules over pt & fiber-product base change
    ((∃ (toRing : { R : RingedTopSp // R.space = ptTop } → AssocRing)
        (fromRing : AssocRing → { R : RingedTopSp // R.space = ptTop }),
        (∀ R, fromRing (toRing R) = R) ∧
        (∀ A, toRing (fromRing A) = A)) ∧
     (∀ (A B : AssocRing),
        let RA : RingedTopSp := ⟨ptTop, fun _ => A⟩
        let RB : RingedTopSp := ⟨ptTop, fun _ => B⟩
        ∃ (toBimod : { M : SpaceBimodule RA RB // M.space = ptTop } → ClassicalBimodule A B)
          (fromBimod : ClassicalBimodule A B → { M : SpaceBimodule RA RB // M.space = ptTop }),
          (∀ M, fromBimod (toBimod M) = M) ∧
          (∀ N, toBimod (fromBimod N) = N)) ∧
     (∀ {W Z X T : TopSp} (a : ContMap W X) (pX : ContMap Z X)
        (g1 : ContMap T W) (g2 : ContMap T Z),
        compCont a g1 = compCont pX g2 →
        ∃ h : ContMap T (fiberProdTop a pX),
          compCont (fiberProdFst a pX) h = g1 ∧
          compCont (fiberProdSnd a pX) h = g2 ∧
          ∀ h' : ContMap T (fiberProdTop a pX),
            compCont (fiberProdFst a pX) h' = g1 →
            compCont (fiberProdSnd a pX) h' = g2 → h' = h) ∧
     (∃ (toPt : ContMap (fiberProdTop (idCont ptTop) (idCont ptTop)) ptTop)
        (fromPt : ContMap ptTop (fiberProdTop (idCont ptTop) (idCont ptTop))),
        compCont fromPt toPt = idCont (fiberProdTop (idCont ptTop) (idCont ptTop)) ∧
        compCont toPt fromPt = idCont ptTop)) := by
  sorry

end OMA.S_mo_41508
