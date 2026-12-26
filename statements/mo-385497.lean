import Mathlib

/-!
# Thiébaud's Self-Dual Structure-Semantics: Promonads, Kleisli, and Eilenberg–Moore Categories (MO 385497)

This file formalizes the core categorical theorems of Michel Thiébaud's 1971 Dalhousie thesis
*"Self-Dual Structure-Semantics and Algebraic Categories"* (MathOverflow 385497), connecting
monads in $\mathbf{Prof}$ (promonads), identity-on-objects functors, the Kleisli construction,
self-duality, and the structure-semantics bracketing $\mathcal{C}_T \hookrightarrow \mathcal{D} \to \mathcal{C}^T$:

1. **Promonad $\leftrightarrow$ Identity-on-Objects Functor Equivalence:**
   - Every promonad $P$ on a small category $\mathcal{C}$ defines a Kleisli category $\mathrm{Kl}(P)$
     with an identity-on-objects functor $J_P : \mathcal{C} \to \mathrm{Kl}(P)$.
   - Every identity-on-objects functor $J : \mathcal{C} \to \mathcal{B}$ induces a hom-promonad
     $P_J(a, b) = \mathrm{Hom}_{\mathcal{B}}(J a, J b)$.
   - Round-trip identities: $P_{J_P} = P$ identically, and $\mathrm{Kl}(P_J) \cong \mathcal{B}$
     via mutually inverse functors $\Phi, \Psi$ ($\Phi \circ \Psi = \mathrm{Id}$, $\Psi \circ \Phi = \mathrm{Id}$)
     with $J_{P_J} \circ \Phi = J$.
2. **Self-Duality:**
   Every promonad $P$ on $\mathcal{C}$ has a dual promonad $P^{\mathrm{op}}$ on $\mathcal{C}^{\mathrm{op}}$
   satisfying $\mathrm{Kl}(P^{\mathrm{op}}) \cong \mathrm{Kl}(P)^{\mathrm{op}}$ via mutually inverse functors.
3. **Monads as Promonads & Full Faithfulness of Kleisli $\hookrightarrow$ Eilenberg–Moore:**
   Every monad $T$ on $\mathcal{C}$ induces a promonad $P_T(a, b) = (a \longrightarrow T b)$, and the
   canonical comparison functor $K_T : \mathrm{Kl}(P_T) \to \mathcal{C}^T$ is fully faithful.
4. **Structure-Semantics Bracketing for Any Adjunction $F \dashv U$:**
   For any adjunction $F \dashv U$ inducing monad $T = U F$, there exist canonical functors
   $L : \mathrm{Kl}(P_T) \to \mathcal{D}$ and $R : \mathcal{D} \to \mathcal{C}^T$ satisfying
   $J_{P_T} \ggg L = F$, $R \ggg U^T = U$, $L \ggg R = K_T$, together with the Kleisli
   initiality uniqueness characterization of $L$.

Source: https://mathoverflow.net/questions/385497
-/

open CategoryTheory

namespace OMA.S_mo_385497

/-! ### Part 1: Promonads (Monads in `Prof`) and the Kleisli Category -/

/-- A promonad (monad in `Prof`) on a small category `C`. -/
structure Promonad (C : Type) [SmallCategory C] where
  P : C → C → Type
  lmap : ∀ {a b c : C}, (a ⟶ b) → P b c → P a c
  rmap : ∀ {a b c : C}, P a b → (b ⟶ c) → P a c
  lmap_id : ∀ {a b : C} (x : P a b), lmap (𝟙 a) x = x
  rmap_id : ∀ {a b : C} (x : P a b), rmap x (𝟙 b) = x
  lmap_comp : ∀ {a b c d : C} (f : a ⟶ b) (g : b ⟶ c) (x : P c d),
    lmap (f ≫ g) x = lmap f (lmap g x)
  rmap_comp : ∀ {a b c d : C} (x : P a b) (f : b ⟶ c) (g : c ⟶ d),
    rmap x (f ≫ g) = rmap (rmap x f) g
  lmap_rmap : ∀ {a b c d : C} (f : a ⟶ b) (x : P b c) (g : c ⟶ d),
    rmap (lmap f x) g = lmap f (rmap x g)
  unit : ∀ {a b : C}, (a ⟶ b) → P a b
  mul : ∀ {a b c : C}, P a b → P b c → P a c
  unit_lmap : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c), unit (f ≫ g) = lmap f (unit g)
  unit_rmap : ∀ {a b c : C} (f : a ⟶ b) (g : b ⟶ c), unit (f ≫ g) = rmap (unit f) g
  mul_dinat : ∀ {a b c d : C} (x : P a b) (f : b ⟶ c) (y : P c d),
    mul (rmap x f) y = mul x (lmap f y)
  mul_lmap : ∀ {a b c d : C} (f : a ⟶ b) (x : P b c) (y : P c d),
    mul (lmap f x) y = lmap f (mul x y)
  mul_rmap : ∀ {a b c d : C} (x : P a b) (y : P b c) (f : c ⟶ d),
    mul x (rmap y f) = rmap (mul x y) f
  mul_assoc : ∀ {a b c d : C} (x : P a b) (y : P b c) (z : P c d),
    mul (mul x y) z = mul x (mul y z)
  unit_mul : ∀ {a b : C} (x : P a b), mul (unit (𝟙 a)) x = x
  mul_unit : ∀ {a b : C} (x : P a b), mul x (unit (𝟙 b)) = x

/-- Object type of the Kleisli category `Kl(P)` of a promonad `P` on `C`. -/
structure KlObj {C : Type} [SmallCategory C] (P : Promonad C) where
  obj : C

/-- The Kleisli small category structure on `KlObj P`, with `Hom(a, b) = P.P a b`. -/
instance klCategory {C : Type} [SmallCategory C] (P : Promonad C) : SmallCategory (KlObj P) where
  Hom a b := P.P a.obj b.obj
  id a := P.unit (𝟙 a.obj)
  comp f g := P.mul f g
  id_comp f := P.unit_mul f
  comp_id f := P.mul_unit f
  assoc f g h := P.mul_assoc f g h

/-- The canonical identity-on-objects functor `J_P : C ⥤ KlObj P`. -/
def klFunctor {C : Type} [SmallCategory C] (P : Promonad C) : C ⥤ KlObj P where
  obj a := ⟨a⟩
  map f := P.unit f
  map_id _ := rfl
  map_comp f g := by
    change P.unit (f ≫ g) = P.mul (P.unit f) (P.unit g)
    rw [P.unit_rmap f g, ← P.mul_unit (P.unit f), ← P.mul_rmap, ← P.unit_rmap, Category.id_comp,
      P.mul_unit]

/-! ### Part 2: Identity-on-Objects Functors and Thiébaud's Correspondence -/

/-- A bijective-on-objects functor `J : C ⥤ B` (abstract algebraic theory / Kleisli category). -/
structure IOOFunctor (C : Type) [SmallCategory C] where
  B : Type
  [catB : SmallCategory B]
  objEquiv : C ≃ B
  F : C ⥤ B
  obj_eq : ∀ a : C, F.obj a = objEquiv a

instance iooCat {C : Type} [SmallCategory C] (J : IOOFunctor C) : SmallCategory J.B := J.catB

/-- The hom-promonad `P_J(a, b) = Hom_B(J a, J b)` associated to `J`. -/
def promonadOfIOO {C : Type} [SmallCategory C] (J : IOOFunctor C) : Promonad C where
  P a b := J.F.obj a ⟶ J.F.obj b
  lmap f x := J.F.map f ≫ x
  rmap x g := x ≫ J.F.map g
  lmap_id x := by rw [J.F.map_id, Category.id_comp]
  rmap_id x := by rw [J.F.map_id, Category.comp_id]
  lmap_comp f g x := by rw [J.F.map_comp, Category.assoc]
  rmap_comp x f g := by rw [J.F.map_comp, Category.assoc]
  lmap_rmap f x g := by rw [Category.assoc]
  unit f := J.F.map f
  mul x y := x ≫ y
  unit_lmap f g := J.F.map_comp f g
  unit_rmap f g := J.F.map_comp f g
  mul_dinat x f y := by rw [Category.assoc]
  mul_lmap f x y := by rw [Category.assoc]
  mul_rmap x y f := by rw [Category.assoc]
  mul_assoc x y z := Category.assoc x y z
  unit_mul x := by rw [J.F.map_id, Category.id_comp]
  mul_unit x := by rw [J.F.map_id, Category.comp_id]

/-- Packaging `klFunctor P` as an `IOOFunctor C`. -/
def klIOO {C : Type} [SmallCategory C] (P : Promonad C) : IOOFunctor C where
  B := KlObj P
  objEquiv := ⟨KlObj.mk, KlObj.obj, fun _ => rfl, fun _ => rfl⟩
  F := klFunctor P
  obj_eq _ := rfl

/-! ### Part 3: Self-Duality of Promonads -/

/-- The opposite promonad `Pᵒᵖ` on `Cᵒᵖ`: `Pᵒᵖ(a, b) = P(b.unop, a.unop)`. -/
def Promonad.op {C : Type} [SmallCategory C] (P : Promonad C) : Promonad Cᵒᵖ where
  P a b := P.P b.unop a.unop
  lmap f x := P.rmap x f.unop
  rmap x g := P.lmap g.unop x
  lmap_id x := P.rmap_id x
  rmap_id x := P.lmap_id x
  lmap_comp f g x := P.rmap_comp x g.unop f.unop
  rmap_comp x f g := P.lmap_comp g.unop f.unop x
  lmap_rmap f x g := (P.lmap_rmap g.unop x f.unop).symm
  unit f := P.unit f.unop
  mul x y := P.mul y x
  unit_lmap f g := P.unit_rmap g.unop f.unop
  unit_rmap f g := P.unit_lmap g.unop f.unop
  mul_dinat x f y := (P.mul_dinat y f.unop x).symm
  mul_lmap f x y := P.mul_rmap y x f.unop
  mul_rmap x y f := P.mul_lmap f.unop y x
  mul_assoc x y z := (P.mul_assoc z y x).symm
  unit_mul x := P.mul_unit x
  mul_unit x := P.unit_mul x

/-! ### Part 4: Monads as Promonads, Eilenberg–Moore Algebras, and Structure-Semantics -/

/-- The Kleisli promonad `P_T(a, b) = (a ⟶ T.obj b)` associated to a monad `T` on `C`. -/
def promonadOfMonad {C : Type} [SmallCategory C] (T : Monad C) : Promonad C where
  P a b := a ⟶ T.obj b
  lmap f x := f ≫ x
  rmap x g := x ≫ T.map g
  lmap_id x := Category.id_comp x
  rmap_id x := by rw [T.map_id, Category.comp_id]
  lmap_comp f g x := Category.assoc f g x
  rmap_comp x f g := by rw [T.map_comp, Category.assoc]
  lmap_rmap f x g := Category.assoc f x (T.map g)
  unit f := f ≫ T.η.app _
  mul x y := x ≫ T.map y ≫ T.μ.app _
  unit_lmap f g := Category.assoc f g (T.η.app _)
  unit_rmap f g := by
    rw [Category.assoc, show g ≫ T.η.app _ = T.η.app _ ≫ T.map g from T.η.naturality g, Category.assoc]
  mul_dinat x f y := by simp [T.map_comp, Category.assoc]
  mul_lmap f x y := Category.assoc f x _
  mul_rmap x y f := by
    simp only [T.map_comp, Category.assoc]
    congr 2
    exact T.μ.naturality f
  mul_assoc x y z := by
    simp only [Category.assoc, T.map_comp]
    congr 2
    rw [← Category.assoc, ← T.μ.naturality z, Category.assoc, T.assoc]
    rfl
  unit_mul x := by
    rw [Category.id_comp, ← Category.assoc, ← T.η.naturality x, Category.assoc,
      T.left_unit, Category.comp_id]
    rfl
  mul_unit x := by
    simp only [Category.id_comp, T.right_unit]
    exact Category.comp_id x

/-- An Eilenberg–Moore `T`-algebra `(A, a : T A → A)`. -/
structure EMAlg {C : Type} [SmallCategory C] (T : Monad C) where
  A : C
  a : T.obj A ⟶ A
  unit : T.η.app A ≫ a = 𝟙 A
  assoc : T.μ.app A ≫ a = T.map a ≫ a

/-- A homomorphism of Eilenberg–Moore `T`-algebras. -/
structure EMHom {C : Type} [SmallCategory C] {T : Monad C} (X Y : EMAlg T) where
  f : X.A ⟶ Y.A
  h : X.a ≫ f = T.map f ≫ Y.a

/-- Small category structure on Eilenberg–Moore `T`-algebras `C^T`. -/
instance emCategory {C : Type} [SmallCategory C] (T : Monad C) : SmallCategory (EMAlg T) where
  Hom X Y := EMHom X Y
  id X := ⟨𝟙 X.A, by rw [Category.comp_id, T.map_id, Category.id_comp]⟩
  comp g₁ g₂ := ⟨g₁.f ≫ g₂.f, by
    rw [← Category.assoc, g₁.h, Category.assoc, g₂.h, ← Category.assoc, ← T.map_comp]⟩
  id_comp g := by cases g; simp
  comp_id g := by cases g; simp
  assoc g₁ g₂ g₃ := by cases g₁; cases g₂; cases g₃; simp [Category.assoc]

/-- The forgetful functor `U^T : C^T ⥤ C`. -/
def emForget {C : Type} [SmallCategory C] (T : Monad C) : EMAlg T ⥤ C where
  obj X := X.A
  map g := g.f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free `T`-algebra `(T X, μ_X)`. -/
def freeEMAlg {C : Type} [SmallCategory C] (T : Monad C) (X : C) : EMAlg T where
  A := T.obj X
  a := T.μ.app X
  unit := T.left_unit X
  assoc := (T.assoc X).symm

/-- Canonical comparison functor `K_T : Kl(P_T) ⥤ C^T`. -/
def kleisliToEM {C : Type} [SmallCategory C] (T : Monad C) :
    KlObj (promonadOfMonad T) ⥤ EMAlg T where
  obj x := freeEMAlg T x.obj
  map {x y} f :=
    let f' : x.obj ⟶ T.obj y.obj := f
    ⟨T.map f' ≫ T.μ.app y.obj, by
      show T.μ.app x.obj ≫ (T.map f' ≫ T.μ.app y.obj) =
        T.map (T.map f' ≫ T.μ.app y.obj) ≫ T.μ.app y.obj
      rw [T.map_comp, Category.assoc, T.assoc, ← Category.assoc (T.map (T.map f')),
        show T.map (T.map f') ≫ T.μ.app (T.obj y.obj) = T.μ.app x.obj ≫ T.map f' from
          T.μ.naturality f', Category.assoc]⟩
  map_id x := by
    have h : T.map (𝟙 x.obj ≫ T.η.app x.obj) ≫ T.μ.app x.obj = 𝟙 (T.obj x.obj) := by
      rw [Category.id_comp, T.right_unit]; rfl
    have hmk : ∀ {a b : (freeEMAlg T x.obj).A ⟶ (freeEMAlg T x.obj).A} {ha hb},
        a = b → (EMHom.mk a ha : EMHom (freeEMAlg T x.obj) (freeEMAlg T x.obj)) = EMHom.mk b hb := by
      rintro a _ ha hb rfl; rfl
    exact hmk h
  map_comp {x y z} f g := by
    let f' : x.obj ⟶ T.obj y.obj := f
    let g' : y.obj ⟶ T.obj z.obj := g
    have h : T.map (f' ≫ T.map g' ≫ T.μ.app z.obj) ≫ T.μ.app z.obj =
        (T.map f' ≫ T.μ.app y.obj) ≫ (T.map g' ≫ T.μ.app z.obj) := by
      rw [T.map_comp, T.map_comp, Category.assoc, Category.assoc, T.assoc,
        ← Category.assoc (T.map (T.map g')),
        show T.map (T.map g') ≫ T.μ.app (T.obj z.obj) = T.μ.app y.obj ≫ T.map g' from
          T.μ.naturality g', Category.assoc, Category.assoc]
    have hmk : ∀ {a b : (freeEMAlg T x.obj).A ⟶ (freeEMAlg T z.obj).A} {ha hb},
        a = b → (EMHom.mk a ha : EMHom (freeEMAlg T x.obj) (freeEMAlg T z.obj)) = EMHom.mk b hb := by
      rintro a _ ha hb rfl; rfl
    exact hmk h

/-- **Main Theorem (mo-385497):**
Core categorical theorems of Thiébaud's *Self-Dual Structure-Semantics and Algebraic Categories*:

1. **Promonad $\leftrightarrow$ Identity-on-Objects Functor Equivalence:**
   - Exact round-trip on promonads: `promonadOfIOO (klIOO P) = P`;
   - Exact category isomorphism `Kl(P_J) ≅ B` via mutually inverse functors `Φ, Ψ`
     (`Φ ⋙ Ψ = 𝟭 _`, `Ψ ⋙ Φ = 𝟭 _`, and `klFunctor (promonadOfIOO J) ⋙ Φ = J.F`).
2. **Self-Duality:**
   For every promonad `P` on `C`, `Kl(Pᵒᵖ) ≅ Kl(P)ᵒᵖ` via mutually inverse functors
   `Φ : KlObj P.op ⥤ (KlObj P)ᵒᵖ` and `Ψ : (KlObj P)ᵒᵖ ⥤ KlObj P.op`
   (`Φ ⋙ Ψ = 𝟭 _` and `Ψ ⋙ Φ = 𝟭 _`).
3. **Full Faithfulness of Kleisli $\hookrightarrow$ Eilenberg–Moore:**
   For every monad `T` on `C`, `(kleisliToEM T).map` is bijective on every hom-set.
4. **Structure-Semantics Bracketing for Any Adjunction $F \dashv U$:**
   For any adjunction `adj : F ⊣ U` (inducing `T := adj.toMonad`), there exist functors
   `L : KlObj (promonadOfMonad T) ⥤ D` and `R : D ⥤ EMAlg T` such that:
   - `klFunctor (promonadOfMonad T) ⋙ L = F` (Kleisli comparison commutes with `F`);
   - `R ⋙ emForget T = U` (Eilenberg–Moore comparison commutes with `U`);
   - `L ⋙ R = kleisliToEM T` (canonical factorization of the full-and-faithful comparison);
   - **Initiality uniqueness of `L`:** any functor `L' : KlObj (promonadOfMonad T) ⥤ D` with
     `hobj : ∀ a, L'.obj ⟨a⟩ = F.obj a` and satisfying the unit condition
     `adj.unit.app a ≫ U.map (eqToHom (hobj a).symm ≫ L'.map f ≫ eqToHom (hobj b)) = f`
     satisfies `L' = L`! -/
theorem main :
    -- (1a) Exact round-trip on promonads: P_{Kl(P)} = P
    (∀ (C : Type) [SmallCategory C] (P : Promonad C),
      promonadOfIOO (klIOO P) = P) ∧
    -- (1b) Exact category isomorphism Kl(P_J) ≅ B commuting with J
    (∀ (C : Type) [SmallCategory C] (J : IOOFunctor C),
      ∃ (Φ : KlObj (promonadOfIOO J) ⥤ J.B) (Ψ : J.B ⥤ KlObj (promonadOfIOO J)),
        Φ ⋙ Ψ = 𝟭 (KlObj (promonadOfIOO J)) ∧
        Ψ ⋙ Φ = 𝟭 J.B ∧
        klFunctor (promonadOfIOO J) ⋙ Φ = J.F) ∧
    -- (2) Self-duality: exact category isomorphism Kl(Pᵒᵖ) ≅ Kl(P)ᵒᵖ
    (∀ (C : Type) [SmallCategory C] (P : Promonad C),
      ∃ (Φ : KlObj P.op ⥤ (KlObj P)ᵒᵖ) (Ψ : (KlObj P)ᵒᵖ ⥤ KlObj P.op),
        Φ ⋙ Ψ = 𝟭 (KlObj P.op) ∧
        Ψ ⋙ Φ = 𝟭 (KlObj P)ᵒᵖ) ∧
    -- (3) Full faithfulness of Kleisli ↪ Eilenberg-Moore
    (∀ (C : Type) [SmallCategory C] (T : Monad C) (x y : KlObj (promonadOfMonad T)),
      Function.Bijective (fun f : x ⟶ y => (kleisliToEM T).map f)) ∧
    -- (4) Structure-Semantics Bracketing Kl(P_T) ⥤ D ⥤ C^T for any adjunction F ⊣ U
    (∀ (C D : Type) [SmallCategory C] [SmallCategory D]
        (F : C ⥤ D) (U : D ⥤ C) (adj : F ⊣ U),
      ∃ (L : KlObj (promonadOfMonad adj.toMonad) ⥤ D)
        (R : D ⥤ EMAlg adj.toMonad),
        klFunctor (promonadOfMonad adj.toMonad) ⋙ L = F ∧
        R ⋙ emForget adj.toMonad = U ∧
        L ⋙ R = kleisliToEM adj.toMonad ∧
        (∀ (L' : KlObj (promonadOfMonad adj.toMonad) ⥤ D)
           (hobj : ∀ a : C, L'.obj ⟨a⟩ = F.obj a),
           (∀ {a b : C} (f : a ⟶ U.obj (F.obj b)),
             adj.unit.app a ≫ U.map (eqToHom (hobj a).symm ≫
               L'.map (X := (⟨a⟩ : KlObj (promonadOfMonad adj.toMonad)))
                      (Y := (⟨b⟩ : KlObj (promonadOfMonad adj.toMonad))) f ≫
               eqToHom (hobj b)) = f) →
           L' = L)) := by
  sorry

end OMA.S_mo_385497
