import Mathlib

/-!
# Inverse limit of chains of Eilenberg-MacLane spaces

Source: https://mathoverflow.net/questions/422903

Let `... → G₂ → G₁` be an inverse system of abelian groups with inverse limit `G`, let `n ≥ 2`,
and let `F` be a field. Consider the induced inverse system of conilpotent coassociative
dg-coalgebras over `F` given by simplicial chains with `F`-coefficients and Alexander-Whitney
comultiplication:

  `... → C_*(K(G₂, n); F) → C_*(K(G₁, n); F)`.

This file states the question of MO 422903: whether there exists a (homological, e.g.
left-induced from chain complexes with quasi-isomorphisms) model structure on the category of
conilpotent coassociative dg-coalgebras over `F` in which `C_*(K(G, n); F)` is the homotopy
inverse limit of this diagram.
-/

open CategoryTheory Simplicial Opposite
open scoped TensorProduct

namespace OMA.S_mo_422903

section DGCoalg

variable (F : Type) [Field F]

/-- Underlying graded vector space, differential, comultiplication, counit, and coaugmentation
of a non-negatively graded coaugmented dg-coalgebra over `F`. -/
structure RawDGCoalg where
  carrier : ℕ → ModuleCat.{0} F
  d : ∀ k, (carrier (k + 1) : Type) →ₗ[F] (carrier k : Type)
  comul : ∀ p q, (carrier (p + q) : Type) →ₗ[F] ((carrier p : Type) ⊗[F] (carrier q : Type))
  counit : (carrier 0 : Type) →ₗ[F] F
  unit : (carrier 0 : Type)

/-- Degree cast linear map along an equality of degrees. -/
def castCarrier {F : Type} [Field F] (C : RawDGCoalg F) {a b : ℕ} (h : a = b) :
    (C.carrier a : Type) →ₗ[F] (C.carrier b : Type) :=
  h ▸ LinearMap.id

/-- The `(p, q)`-component of the reduced comultiplication on a coaugmented graded coalgebra. -/
noncomputable def reducedComul {F : Type} [Field F] (C : RawDGCoalg F) (p q : ℕ) :
    (C.carrier (p + q) : Type) →ₗ[F] ((C.carrier p : Type) ⊗[F] (C.carrier q : Type)) :=
  match p, q with
  | 0, 0 =>
      C.comul 0 0
      - (TensorProduct.mk F (C.carrier 0) (C.carrier 0)).flip C.unit
      - TensorProduct.mk F (C.carrier 0) (C.carrier 0) C.unit
      + LinearMap.smulRight C.counit (C.unit ⊗ₜ[F] C.unit)
  | 0, q + 1 =>
      C.comul 0 (q + 1)
      - (TensorProduct.mk F (C.carrier 0) (C.carrier (q + 1)) C.unit).comp
          (castCarrier C (Nat.zero_add (q + 1)))
  | p + 1, 0 =>
      C.comul (p + 1) 0 - (TensorProduct.mk F (C.carrier (p + 1)) (C.carrier 0)).flip C.unit
  | p + 1, q + 1 =>
      C.comul (p + 1) (q + 1)

/-- The coradical filtration `F_r C` in degree `k` (Loday-Vallette §1.2.4):
`F_0 C_0 = F · unit`, `F_0 C_{k+1} = 0`, and `x ∈ F_{r+1} C_k` iff every `(p, q)`-component
(`p + q = k`) of the reduced comultiplication lands in `F_r C_p ⊗ F_r C_q`. -/
noncomputable def coradical {F : Type} [Field F] (C : RawDGCoalg F) (r k : ℕ) :
    Submodule F (C.carrier k) :=
  match r, k with
  | 0, 0 => Submodule.span F {C.unit}
  | 0, _ + 1 => ⊥
  | r + 1, k =>
      ⨅ (p : ℕ) (q : ℕ) (h : p + q = k),
        Submodule.comap
          ((reducedComul C p q).comp (castCarrier C h.symm))
          (LinearMap.range
            (TensorProduct.map (coradical C r p).subtype (coradical C r q).subtype))

/-- A non-negatively graded conilpotent coassociative dg-coalgebra over `F`. -/
structure ConilDGCoalg extends RawDGCoalg F where
  d_comp_d : ∀ k x, d k (d (k + 1) x) = 0
  counit_unit : counit unit = 1
  comul_unit : comul 0 0 unit = unit ⊗ₜ[F] unit
  counit_d : ∀ x, counit (d 0 x) = 0
  counit_left : ∀ k (x : carrier k),
    TensorProduct.lid F (carrier k)
      (counit.rTensor (carrier k)
        (comul 0 k (castCarrier toRawDGCoalg (Nat.zero_add k).symm x))) = x
  counit_right : ∀ k (x : carrier k),
    TensorProduct.rid F (carrier k) (counit.lTensor (carrier k) (comul k 0 x)) = x
  coassoc : ∀ p q r (x : carrier ((p + q) + r)),
    (TensorProduct.assoc F (carrier p) (carrier q) (carrier r))
      ((comul p q).rTensor (carrier r) (comul (p + q) r x)) =
    (comul q r).lTensor (carrier p)
      (comul p (q + r) (castCarrier toRawDGCoalg (Nat.add_assoc p q r) x))
  d_comul : ∀ p q (x : carrier (p + q + 1)),
    comul p q (d (p + q) x) =
      (d p).rTensor (carrier q)
        (comul (p + 1) q (castCarrier toRawDGCoalg (Nat.add_right_comm p 1 q).symm x)) +
      ((-1 : F) ^ p) • (d q).lTensor (carrier p) (comul p (q + 1) x)
  conilpotent : ∀ k (x : carrier k), ∃ r, x ∈ coradical toRawDGCoalg r k

/-- Morphism of conilpotent coassociative dg-coalgebras over `F`. -/
structure ConilDGCoalgHom {F : Type} [Field F] (C D : ConilDGCoalg F) where
  toFun : ∀ k, (C.carrier k : Type) →ₗ[F] (D.carrier k : Type)
  comm_d : ∀ k x, toFun k (C.d k x) = D.d k (toFun (k + 1) x)
  comm_comul : ∀ p q x,
    D.comul p q (toFun (p + q) x) = TensorProduct.map (toFun p) (toFun q) (C.comul p q x)
  comm_counit : ∀ x, D.counit (toFun 0 x) = C.counit x
  map_unit : toFun 0 C.unit = D.unit

/-- Identity morphism of a conilpotent dg-coalgebra. -/
def ConilDGCoalgHom.id {F : Type} [Field F] (C : ConilDGCoalg F) : ConilDGCoalgHom C C where
  toFun _ := LinearMap.id
  comm_d _ _ := rfl
  comm_comul p q x := Eq.symm (congrArg (fun φ => φ (C.comul p q x)) TensorProduct.map_id)
  comm_counit _ := rfl
  map_unit := rfl

/-- Composition of morphisms of conilpotent dg-coalgebras. -/
def ConilDGCoalgHom.comp {F : Type} [Field F] {C D E : ConilDGCoalg F}
    (g : ConilDGCoalgHom D E) (f : ConilDGCoalgHom C D) : ConilDGCoalgHom C E where
  toFun k := (g.toFun k).comp (f.toFun k)
  comm_d k x := Eq.trans (congrArg (g.toFun k) (f.comm_d k x)) (g.comm_d k (f.toFun (k + 1) x))
  comm_comul p q x :=
    Eq.trans (g.comm_comul p q (f.toFun (p + q) x))
      (Eq.trans
        (congrArg (TensorProduct.map (g.toFun p) (g.toFun q)) (f.comm_comul p q x))
        (Eq.symm (congrArg (fun φ => φ (C.comul p q x))
          (TensorProduct.map_comp (g.toFun p) (g.toFun q) (f.toFun p) (f.toFun q)))))
  comm_counit x := Eq.trans (g.comm_counit (f.toFun 0 x)) (f.comm_counit x)
  map_unit := Eq.trans (congrArg (g.toFun 0) f.map_unit) g.map_unit

instance instCategoryConilDGCoalg : Category (ConilDGCoalg F) where
  Hom := ConilDGCoalgHom
  id := ConilDGCoalgHom.id
  comp f g := ConilDGCoalgHom.comp g f
  id_comp f := match f with | ⟨_, _, _, _, _⟩ => rfl
  comp_id f := match f with | ⟨_, _, _, _, _⟩ => rfl
  assoc _ _ _ := rfl

/-- Cycles submodule in degree `k`. -/
def cyclesSubmodule {F : Type} [Field F] (C : ConilDGCoalg F) (k : ℕ) :
    Submodule F (C.carrier k) :=
  match k with
  | 0 => ⊤
  | k + 1 => LinearMap.ker (C.d k)

/-- Boundaries submodule in degree `k`. -/
def boundariesSubmodule {F : Type} [Field F] (C : ConilDGCoalg F) (k : ℕ) :
    Submodule F (C.carrier k) :=
  LinearMap.range (C.d k)

/-- Boundaries viewed as a submodule of cycles in degree `k`. -/
def boundariesInCycles {F : Type} [Field F] (C : ConilDGCoalg F) (k : ℕ) :
    Submodule F (cyclesSubmodule C k) :=
  Submodule.comap (cyclesSubmodule C k).subtype (boundariesSubmodule C k)

/-- Degree-`k` homology `H_k(C)` of a conilpotent dg-coalgebra `C`. -/
abbrev Homology {F : Type} [Field F] (C : ConilDGCoalg F) (k : ℕ) : Type :=
  cyclesSubmodule C k ⧸ boundariesInCycles C k

/-- Induced linear map on cycles in degree `k`. -/
def mapCycles {F : Type} [Field F] {C D : ConilDGCoalg F} (f : C ⟶ D) (k : ℕ) :
    cyclesSubmodule C k →ₗ[F] cyclesSubmodule D k :=
  match k with
  | 0 =>
      LinearMap.codRestrict (cyclesSubmodule D 0)
        ((ConilDGCoalgHom.toFun f 0).comp (cyclesSubmodule C 0).subtype) (fun _ => trivial)
  | k + 1 =>
      LinearMap.codRestrict (cyclesSubmodule D (k + 1))
        ((ConilDGCoalgHom.toFun f (k + 1)).comp (cyclesSubmodule C (k + 1)).subtype)
        (fun x =>
          Eq.trans (Eq.symm (ConilDGCoalgHom.comm_d f k x.1))
            (Eq.trans (congrArg (ConilDGCoalgHom.toFun f k) x.2)
              (LinearMap.map_zero (ConilDGCoalgHom.toFun f k))))

/-- Induced linear map on degree-`k` homology `H_k(f) : H_k(C) → H_k(D)`. -/
def mapHomology {F : Type} [Field F] {C D : ConilDGCoalg F} (f : C ⟶ D) (k : ℕ) :
    Homology C k →ₗ[F] Homology D k :=
  match k with
  | 0 =>
      Submodule.mapQ (boundariesInCycles C 0) (boundariesInCycles D 0) (mapCycles f 0)
        (fun _ ⟨y, hy⟩ =>
          ⟨ConilDGCoalgHom.toFun f 1 y,
            Eq.trans (Eq.symm (ConilDGCoalgHom.comm_d f 0 y))
              (congrArg (ConilDGCoalgHom.toFun f 0) hy)⟩)
  | k + 1 =>
      Submodule.mapQ (boundariesInCycles C (k + 1)) (boundariesInCycles D (k + 1))
        (mapCycles f (k + 1))
        (fun _ ⟨y, hy⟩ =>
          ⟨ConilDGCoalgHom.toFun f (k + 2) y,
            Eq.trans (Eq.symm (ConilDGCoalgHom.comm_d f (k + 1) y))
              (congrArg (ConilDGCoalgHom.toFun f (k + 1)) hy)⟩)

/-- A morphism of conilpotent dg-coalgebras is a quasi-isomorphism if it induces a linear
isomorphism on homology in every degree `k : ℕ`. -/
def IsQuasiIso {F : Type} [Field F] {C D : ConilDGCoalg F} (f : C ⟶ D) : Prop :=
  ∀ k : ℕ, Function.Bijective (mapHomology f k)

/-- Predicate characterizing the terminal conilpotent dg-coalgebra `F` (concentrated in
degree `0` with `C_0 ≃ F`). -/
def IsTerminalCoalg {F : Type} [Field F] (T : ConilDGCoalg F) : Prop :=
  (∀ C : ConilDGCoalg F, Nonempty (C ⟶ T) ∧ Subsingleton (C ⟶ T)) ∧
  (∀ k : ℕ, Subsingleton (T.carrier (k + 1))) ∧
  Nonempty ((T.carrier 0 : Type) ≃ₗ[F] F)

end DGCoalg

section EilenbergMacLane

/-- A normalized `n`-cocycle on the standard `q`-simplex with coefficients in an abelian group
`G`, i.e., a `q`-simplex of the simplicial Eilenberg-MacLane space `K(G, n)` (May §23). -/
structure EMSimplex (G : Type) [AddCommGroup G] (n q : ℕ) where
  val : (⦋n⦌ ⟶ ⦋q⦌) → G
  map_degen : ∀ a : ⦋n⦌ ⟶ ⦋q⦌,
    (∃ i j : Fin (n + 1), i < j ∧ a.toOrderHom i = a.toOrderHom j) → val a = 0
  cocycle : ∀ b : ⦋n + 1⦌ ⟶ ⦋q⦌,
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • val (SimplexCategory.δ j ≫ b) = 0

/-- Pullback of a normalized `n`-cocycle along a morphism in `SimplexCategory`. -/
def EMSimplex.pullback {G : Type} [AddCommGroup G] {n p q : ℕ}
    (θ : ⦋p⦌ ⟶ ⦋q⦌) (c : EMSimplex G n q) : EMSimplex G n p where
  val a := c.val (a ≫ θ)
  map_degen a h :=
    match h with
    | ⟨i, j, hij, heq⟩ => c.map_degen (a ≫ θ) ⟨i, j, hij, congrArg θ.toOrderHom heq⟩
  cocycle b :=
    Eq.trans
      (Finset.sum_congr rfl fun j _ =>
        congrArg (fun g => ((-1 : ℤ) ^ (j : ℕ)) • g)
          (congrArg c.val (Category.assoc (SimplexCategory.δ j) b θ)))
      (c.cocycle (b ≫ θ))

/-- The simplicial Eilenberg-MacLane space `K(G, n)` as a simplicial set. -/
def eilenbergMacLane (G : Type) [AddCommGroup G] (n : ℕ) : SSet.{0} where
  obj Δ := EMSimplex G n Δ.unop.len
  map θ := TypeCat.ofHom (EMSimplex.pullback θ.unop)
  map_id Δ :=
    let mkEq : ∀ {c₁ c₂ : EMSimplex G n Δ.unop.len}, c₁.val = c₂.val → c₁ = c₂ :=
      fun {c₁ c₂} h => match c₁, c₂, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun c =>
      mkEq (funext fun a => congrArg c.val (Category.comp_id a))))
  map_comp {_ _ Δ₃} f g :=
    let mkEq : ∀ {c₁ c₂ : EMSimplex G n Δ₃.unop.len}, c₁.val = c₂.val → c₁ = c₂ :=
      fun {c₁ c₂} h => match c₁, c₂, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun c =>
      mkEq (funext fun a => congrArg c.val (Eq.symm (Category.assoc a g.unop f.unop)))))

/-- Pushforward of a normalized `n`-cocycle along a group homomorphism `f : G →+ H`. -/
def EMSimplex.pushforward {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) {n q : ℕ} (c : EMSimplex G n q) : EMSimplex H n q where
  val a := f (c.val a)
  map_degen a ha := Eq.trans (congrArg f (c.map_degen a ha)) f.map_zero
  cocycle b :=
    Eq.trans
      (Finset.sum_congr rfl fun j _ =>
        Eq.symm (map_zsmul f ((-1 : ℤ) ^ (j : ℕ)) (c.val (SimplexCategory.δ j ≫ b))))
      (Eq.trans (Eq.symm (map_sum f _ _))
        (Eq.trans (congrArg f (c.cocycle b)) f.map_zero))

/-- Simplicial map `K(f, n) : K(G, n) ⟶ K(H, n)` induced by a group homomorphism `f : G →+ H`. -/
def eilenbergMacLaneMap {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (n : ℕ) : eilenbergMacLane G n ⟶ eilenbergMacLane H n where
  app _ := TypeCat.ofHom (EMSimplex.pushforward f)
  naturality {_ Δ₂} _ :=
    let mkEq : ∀ {c₁ c₂ : EMSimplex H n Δ₂.unop.len}, c₁.val = c₂.val → c₁ = c₂ :=
      fun {c₁ c₂} h => match c₁, c₂, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
    TypeCat.Hom.ext (TypeCat.Fun.ext (funext fun _ => mkEq rfl))

/-- The front `p`-face inclusion `⦋p⦌ ⟶ ⦋p + q⦌`. -/
def frontFace (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right (Nat.le_add_right p q) 1)⟩,
      fun _ _ h => h⟩

/-- The back `q`-face inclusion `⦋q⦌ ⟶ ⦋p + q⦌`. -/
def backFace (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun j => ⟨p + j.val, Nat.add_assoc p q 1 ▸ Nat.add_lt_add_left j.isLt p⟩,
      fun _ _ h => Nat.add_le_add_left h p⟩

/-- Simplicial alternating face differential on `F`-chains `C_{k+1}(X; F) → C_k(X; F)`. -/
noncomputable def simplicialDiff (F : Type) [Field F] (X : SSet.{0}) (k : ℕ) :
    (X _⦋k + 1⦌ →₀ F) →ₗ[F] (X _⦋k⦌ →₀ F) :=
  Finsupp.lsum F fun σ =>
    LinearMap.smulRight (LinearMap.id : F →ₗ[F] F)
      (∑ i : Fin (k + 2), ((-1 : F) ^ (i : ℕ)) • Finsupp.single (X.δ i σ) (1 : F))

/-- Alexander-Whitney comultiplication `C_{p+q}(X; F) → C_p(X; F) ⊗_F C_q(X; F)`. -/
noncomputable def alexanderWhitneyComul (F : Type) [Field F] (X : SSet.{0}) (p q : ℕ) :
    (X _⦋p + q⦌ →₀ F) →ₗ[F] ((X _⦋p⦌ →₀ F) ⊗[F] (X _⦋q⦌ →₀ F)) :=
  Finsupp.lsum F fun σ =>
    LinearMap.smulRight (LinearMap.id : F →ₗ[F] F)
      (Finsupp.single (X.map (frontFace p q).op σ) (1 : F) ⊗ₜ[F]
       Finsupp.single (X.map (backFace p q).op σ) (1 : F))

/-- Augmentation (counit) `C_0(X; F) → F`. -/
noncomputable def simplicialCounit (F : Type) [Field F] (X : SSet.{0}) :
    (X _⦋0⦌ →₀ F) →ₗ[F] F :=
  Finsupp.lsum F fun _ => (LinearMap.id : F →ₗ[F] F)

/-- `C` realizes the simplicial chain dg-coalgebra `C_*(X; F)` of a reduced simplicial set `X`
(with unique `0`-simplex `pt`) via a graded linear isomorphism `e`. -/
def IsChainsCoalg (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌)
    (C : ConilDGCoalg F) (e : ∀ k, (C.carrier k : Type) ≃ₗ[F] (X _⦋k⦌ →₀ F)) : Prop :=
  (∀ x : X _⦋0⦌, x = pt) ∧
  (∀ k x, e k (C.d k x) = simplicialDiff F X k (e (k + 1) x)) ∧
  (∀ p q x,
    TensorProduct.map (e p).toLinearMap (e q).toLinearMap (C.comul p q x) =
      alexanderWhitneyComul F X p q (e (p + q) x)) ∧
  (∀ x, C.counit x = simplicialCounit F X (e 0 x)) ∧
  (e 0 C.unit = Finsupp.single pt 1)

/-- `φ : C ⟶ D` realizes the induced chain coalgebra map `C_*(f; F)` of `f : X ⟶ Y`. -/
def IsChainsMap {F : Type} [Field F] {X Y : SSet.{0}} (f : X ⟶ Y)
    {C D : ConilDGCoalg F}
    (eC : ∀ k, (C.carrier k : Type) ≃ₗ[F] (X _⦋k⦌ →₀ F))
    (eD : ∀ k, (D.carrier k : Type) ≃ₗ[F] (Y _⦋k⦌ →₀ F))
    (φ : C ⟶ D) : Prop :=
  ∀ k x, eD k (ConilDGCoalgHom.toFun φ k x) = Finsupp.mapDomain (f.app (op ⦋k⦌)) (eC k x)

end EilenbergMacLane

section TowersAndHolim

/-- The inverse limit subgroup of an inverse system `... → G₂ → G₁` of abelian groups. -/
def invLimitSubgroup (G : ℕ → Type) [∀ k, AddCommGroup (G k)]
    (trans : ∀ k, G (k + 1) →+ G k) : AddSubgroup (∀ k, G k) where
  carrier := { s | ∀ k, trans k (s (k + 1)) = s k }
  add_mem' := fun {a b} ha hb k =>
    Eq.trans (map_add (trans k) (a (k + 1)) (b (k + 1))) (congrArg₂ (· + ·) (ha k) (hb k))
  zero_mem' k := (trans k).map_zero
  neg_mem' hs k := Eq.trans (map_neg (trans k) _) (congrArg Neg.neg (hs k))

/-- The inverse limit of an inverse system `... → G₂ → G₁` of abelian groups. -/
abbrev InvLimit (G : ℕ → Type) [∀ k, AddCommGroup (G k)]
    (trans : ∀ k, G (k + 1) →+ G k) : Type :=
  invLimitSubgroup G trans

/-- A sequential inverse system (tower) `... → X₂ → X₁ → X₀` in a category `C`. -/
structure Tower (C : Type*) [Category* C] where
  obj : ℕ → C
  map : ∀ k, obj (k + 1) ⟶ obj k

/-- A morphism of towers `X → Y`. -/
structure TowerHom {C : Type*} [Category* C] (X Y : Tower C) where
  app : ∀ k, X.obj k ⟶ Y.obj k
  comm : ∀ k, X.map k ≫ app k = app (k + 1) ≫ Y.map k

/-- A cone over a tower `Y` with vertex `H`. -/
structure TowerCone {C : Type*} [Category* C] (H : C) (Y : Tower C) where
  app : ∀ k, H ⟶ Y.obj k
  comm : ∀ k, app (k + 1) ≫ Y.map k = app k

/-- Universal property of an inverse limit cone over a tower `Y`. -/
def IsTowerLimit {C : Type*} [Category* C] (Y : Tower C) (H : C) (π : TowerCone H Y) : Prop :=
  ∀ (B : C) (l : TowerCone B Y), ∃! (L : B ⟶ H), ∀ k, L ≫ π.app k = l.app k

/-- A tower `Y` is Reedy fibrant in a model category `M` (with terminal object `T`) if
`Y₀ → T` and every transition map `Y_{k+1} → Y_k` are fibrations. -/
def IsReedyFibrant {C : Type*} [Category* C] [HomotopicalAlgebra.ModelCategory C]
    (T : C) (Y : Tower C) : Prop :=
  (∃ p₀ : Y.obj 0 ⟶ T, HomotopicalAlgebra.Fibration p₀) ∧
  (∀ k, HomotopicalAlgebra.Fibration (Y.map k))

/-- Two objects in a model category are weakly equivalent if they are connected by a finite
zig-zag of weak equivalences. -/
def WeaklyEquiv {C : Type*} [Category* C] [HomotopicalAlgebra.ModelCategory C] (A B : C) : Prop :=
  Relation.EqvGen
    (fun X Y : C => ∃ f : X ⟶ Y, HomotopicalAlgebra.WeakEquivalence f) A B

/-- `L` is the homotopy inverse limit of a tower `X` in a model category `M` (with terminal
object `T`) if there exists a Reedy fibrant replacement `α : X → Y` (objectwise weak
equivalence) whose ordinary inverse limit `H` is weakly equivalent to `L`. -/
def IsHomotopyInvLimit {C : Type*} [Category* C] [HomotopicalAlgebra.ModelCategory C]
    (T : C) (X : Tower C) (L : C) : Prop :=
  ∃ (Y : Tower C) (α : TowerHom X Y),
    IsReedyFibrant T Y ∧
    (∀ k, HomotopicalAlgebra.WeakEquivalence (α.app k)) ∧
    ∃ (H : C) (π : TowerCone H Y),
      IsTowerLimit Y H π ∧ WeaklyEquiv L H

/-- A model structure on `ConilDGCoalg F` is homologically left-induced (from a model structure
on chain complexes over `F` whose weak equivalences are quasi-isomorphisms) if its weak
equivalences are precisely the quasi-isomorphisms. More generally, we only require the weaker
condition that every weak equivalence is a quasi-isomorphism and every quasi-isomorphism to a
terminal coalgebra is a weak equivalence. -/
def IsHomologicalLeftInduced {F : Type} [Field F]
    (M : HomotopicalAlgebra.ModelCategory (ConilDGCoalg F)) : Prop :=
  letI := M
  (∀ {C D : ConilDGCoalg F} (f : C ⟶ D),
    HomotopicalAlgebra.WeakEquivalence f → IsQuasiIso f) ∧
  (∀ {C T : ConilDGCoalg F} (f : C ⟶ T),
    IsTerminalCoalg T → IsQuasiIso f → HomotopicalAlgebra.WeakEquivalence f)

end TowersAndHolim

/-- MO 422903: Does there exist a (homological left-induced) model structure on the category of
conilpotent coassociative dg-coalgebras over `F` such that for every inverse system
`... → G₂ → G₁` of abelian groups with inverse limit `G` and every `n ≥ 2`, `C_*(K(G, n); F)`
is the homotopy inverse limit of `... → C_*(K(G₂, n); F) → C_*(K(G₁, n); F)`? -/
theorem main :
    ∀ (F : Type) [Field F] (n : ℕ), 2 ≤ n →
    ∀ (G : ℕ → Type) [∀ k, AddCommGroup (G k)] (trans : ∀ k, G (k + 1) →+ G k)
      (T : ConilDGCoalg F), IsTerminalCoalg T →
    ∀ (X : Tower (ConilDGCoalg F))
      (eX : ∀ k m, ((X.obj k).carrier m : Type) ≃ₗ[F] ((eilenbergMacLane (G k) n) _⦋m⦌ →₀ F))
      (ptX : ∀ k, (eilenbergMacLane (G k) n) _⦋0⦌),
      (∀ k, IsChainsCoalg F (eilenbergMacLane (G k) n) (ptX k) (X.obj k) (eX k)) →
      (∀ k, IsChainsMap (eilenbergMacLaneMap (trans k) n) (eX (k + 1)) (eX k) (X.map k)) →
    ∀ (L : ConilDGCoalg F)
      (eL : ∀ m, (L.carrier m : Type) ≃ₗ[F] ((eilenbergMacLane (InvLimit G trans) n) _⦋m⦌ →₀ F))
      (ptL : (eilenbergMacLane (InvLimit G trans) n) _⦋0⦌),
      IsChainsCoalg F (eilenbergMacLane (InvLimit G trans) n) ptL L eL →
    ∃ (M : HomotopicalAlgebra.ModelCategory (ConilDGCoalg F)),
      IsHomologicalLeftInduced M ∧
      @IsHomotopyInvLimit (ConilDGCoalg F) _ M T X L := by
  sorry

end OMA.S_mo_422903
