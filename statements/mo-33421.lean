import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.DirectSum.Internal
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# A smooth twisted tensor product of dg algebras?

Source: https://mathoverflow.net/questions/33421

Consider the `ℤ/2ℤ`-graded differential graded algebra `A` over `ℚ` generated as a unital
associative `ℚ`-algebra by an even element `x` and an odd element `e` subject to the relations
`x * e = e * x` and `e ^ 2 = 1`, with differential `d` satisfying the standard graded Leibniz
rule `d(a * b) = d(a) * b + (-1)^|a| * a * d(b)` and given on generators by `d(e) = x ^ n` and
`d(x) = 0`. Question 1 asks whether `A` is homologically smooth, meaning that `A` is perfect as
a differential graded module over `A ⊗_ℚ Aᵒᵖ` (lies in the smallest strictly full triangulated
subcategory of the derived category `D(A ⊗_ℚ Aᵒᵖ)` containing `A ⊗_ℚ Aᵒᵖ` and closed under
retracts).
-/

open CategoryTheory

namespace OMA.S_mo_33421

universe u v w

/-- The Koszul sign `(-1)^i ∈ {1, -1}` associated to a degree `i ∈ ℤ/2ℤ`. -/
def koszulSign (i : ZMod 2) : ℤ :=
  if i = 0 then 1 else -1

/-- The Koszul pairing sign `(-1)^(i * j) ∈ {1, -1}` for degrees `i, j ∈ ℤ/2ℤ`. -/
def koszulPairSign (i j : ZMod 2) : ℤ :=
  if i = 0 ∨ j = 0 then 1 else -1

/-- A `ℤ/2ℤ`-graded associative unital differential graded algebra over a commutative ring `k`,
with degree-`1` differential obeying `d² = 0` and `d(a * b) = d(a) * b + (-1)^|a| • (a * d(b))`. -/
structure Z2DGAlgebra (k : Type u) [CommRing k] where
  Carrier : Type v
  [ring : Ring Carrier]
  [algebra : Algebra k Carrier]
  part : ZMod 2 → Submodule k Carrier
  isInternal : DirectSum.IsInternal part
  one_mem : (1 : Carrier) ∈ part 0
  mul_mem : ∀ {i j : ZMod 2} {a b : Carrier},
    a ∈ part i → b ∈ part j → a * b ∈ part (i + j)
  d : Carrier →ₗ[k] Carrier
  d_mem : ∀ {i : ZMod 2} {a : Carrier}, a ∈ part i → d a ∈ part (i + 1)
  d_sq : ∀ a : Carrier, d (d a) = 0
  d_mul : ∀ {i : ZMod 2} {a : Carrier} (b : Carrier),
    a ∈ part i → d (a * b) = d a * b + koszulSign i • (a * d b)

instance instRingZ2DGAlgebra {k : Type u} [CommRing k] (A : Z2DGAlgebra.{u, v} k) :
    Ring A.Carrier :=
  A.ring

instance instAlgebraZ2DGAlgebra {k : Type u} [CommRing k] (A : Z2DGAlgebra.{u, v} k) :
    Algebra k A.Carrier :=
  A.algebra

/-- A left `ℤ/2ℤ`-graded differential graded module over a `ℤ/2ℤ`-graded dg `k`-algebra `R`. -/
structure Z2DGModule {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k) where
  Carrier : Type w
  [addCommGroup : AddCommGroup Carrier]
  [moduleBase : Module k Carrier]
  [module : Module R.Carrier Carrier]
  [isScalarTower : IsScalarTower k R.Carrier Carrier]
  part : ZMod 2 → Submodule k Carrier
  isInternal : DirectSum.IsInternal part
  smul_mem : ∀ {i j : ZMod 2} {r : R.Carrier} {m : Carrier},
    r ∈ R.part i → m ∈ part j → r • m ∈ part (i + j)
  d : Carrier →ₗ[k] Carrier
  d_mem : ∀ {i : ZMod 2} {m : Carrier}, m ∈ part i → d m ∈ part (i + 1)
  d_sq : ∀ m : Carrier, d (d m) = 0
  d_smul : ∀ {i : ZMod 2} {r : R.Carrier} (m : Carrier),
    r ∈ R.part i → d (r • m) = R.d r • m + koszulSign i • (r • d m)

instance instAddCommGroupZ2DGModule {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}
    (M : Z2DGModule.{u, v, w} R) : AddCommGroup M.Carrier :=
  M.addCommGroup

instance instModuleBaseZ2DGModule {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}
    (M : Z2DGModule.{u, v, w} R) : Module k M.Carrier :=
  M.moduleBase

instance instModuleZ2DGModule {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}
    (M : Z2DGModule.{u, v, w} R) : Module R.Carrier M.Carrier :=
  M.module

instance instScalarTowerZ2DGModule {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}
    (M : Z2DGModule.{u, v, w} R) : IsScalarTower k R.Carrier M.Carrier :=
  M.isScalarTower

/-- A closed degree-`0` morphism of left `ℤ/2ℤ`-graded dg `R`-modules. -/
structure Z2DGMorphism {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}
    (M N : Z2DGModule.{u, v, w} R) where
  toLinearMap : M.Carrier →ₗ[R.Carrier] N.Carrier
  map_mem : ∀ {i : ZMod 2} {m : M.Carrier}, m ∈ M.part i → toLinearMap m ∈ N.part i
  comm_d : ∀ m : M.Carrier, toLinearMap (M.d m) = N.d (toLinearMap m)

instance instCategoryZ2DGModule {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k) :
    Category (Z2DGModule.{u, v, w} R) where
  Hom := Z2DGMorphism
  id _ :=
    { toLinearMap := LinearMap.id
      map_mem := fun h => h
      comm_d := fun _ => rfl }
  comp f g :=
    { toLinearMap := g.toLinearMap.comp f.toLinearMap
      map_mem := fun h => g.map_mem (f.map_mem h)
      comm_d := fun m =>
        (congrArg g.toLinearMap (f.comm_d m)).trans (g.comm_d (f.toLinearMap m)) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The free rank-`1` left dg `R`-module `R`. -/
def regularDGMod {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k) :
    Z2DGModule.{u, v, v} R where
  Carrier := R.Carrier
  part := R.part
  isInternal := R.isInternal
  smul_mem := R.mul_mem
  d := R.d
  d_mem := R.d_mem
  d_sq := R.d_sq
  d_smul := R.d_mul

/-- A morphism `f : M ⟶ N` of `ℤ/2ℤ`-graded dg `R`-modules is a quasi-isomorphism if the
induced map on cohomology `H^i(M) → H^i(N)` is surjective and injective for every `i ∈ ℤ/2ℤ`. -/
def IsQuasiIso {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}
    {M N : Z2DGModule.{u, v, w} R} (f : M ⟶ N) : Prop :=
  (∀ (i : ZMod 2) (y : N.Carrier), y ∈ N.part i → N.d y = 0 →
    ∃ x : M.Carrier, x ∈ M.part i ∧ M.d x = 0 ∧
      ∃ b : N.Carrier, b ∈ N.part (i - 1) ∧ f.toLinearMap x - y = N.d b) ∧
  (∀ (i : ZMod 2) (x : M.Carrier), x ∈ M.part i → M.d x = 0 →
    (∃ b : N.Carrier, b ∈ N.part (i - 1) ∧ f.toLinearMap x = N.d b) →
    ∃ a : M.Carrier, a ∈ M.part (i - 1) ∧ x = M.d a)

/-- The morphism property of quasi-isomorphisms in `Z2DGModule R`, whose localization is the
unbounded derived category `D(R)`. -/
def quasiIso {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k) :
    MorphismProperty (Z2DGModule.{u, v, v} R) :=
  fun _ _ f => IsQuasiIso f

/-- `S` realizes the shifted dg `R`-module `M[1]` via `lin : M ≃ₗ[k] S`, with `S_i = M_{i + 1}`,
negated differential `d_S = -d_M`, and Koszul-signed action `r •_S m = (-1)^|r| • (r •_M m)`. -/
structure IsShiftDGMod {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}
    (M S : Z2DGModule.{u, v, v} R) (lin : M.Carrier ≃ₗ[k] S.Carrier) : Prop where
  part_iff : ∀ (i : ZMod 2) (m : M.Carrier), m ∈ M.part (i + 1) ↔ lin m ∈ S.part i
  d_eq : ∀ m : M.Carrier, S.d (lin m) = -lin (M.d m)
  smul_eq : ∀ {i : ZMod 2} {r : R.Carrier} (m : M.Carrier),
    r ∈ R.part i → r • lin m = koszulSign i • lin (r • m)

/-- `C` realizes the mapping cone `Cone(f) = M[1] ⊕ N` of `f : M ⟶ N` via `lin : M × N ≃ₗ[k] C`,
with differential `d_C(m, n) = (-d_M m, f(m) + d_N n)` and signed left `R`-action on `M[1]`. -/
structure IsConeDGMod {k : Type u} [CommRing k] {R : Z2DGAlgebra.{u, v} k}
    {M N : Z2DGModule.{u, v, v} R} (f : M ⟶ N) (C : Z2DGModule.{u, v, v} R)
    (lin : (M.Carrier × N.Carrier) ≃ₗ[k] C.Carrier) : Prop where
  part_iff : ∀ (i : ZMod 2) (mn : M.Carrier × N.Carrier),
    (mn.1 ∈ M.part (i + 1) ∧ mn.2 ∈ N.part i) ↔ lin mn ∈ C.part i
  d_eq : ∀ mn : M.Carrier × N.Carrier,
    C.d (lin mn) = lin (-M.d mn.1, f.toLinearMap mn.1 + N.d mn.2)
  smul_eq : ∀ {i : ZMod 2} {r : R.Carrier} (mn : M.Carrier × N.Carrier),
    r ∈ R.part i → r • lin mn = lin (koszulSign i • (r • mn.1), r • mn.2)

/-- Perfect objects of the derived category `D(R) = (quasiIso R).Localization`: the smallest
strictly full subcategory containing `R` and closed under shifts, mapping cones (distinguished
triangles), and retracts (direct summands). -/
inductive IsPerfectObj {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k) :
    (quasiIso R).Localization → Prop
  | base : IsPerfectObj R ((quasiIso R).Q.obj (regularDGMod R))
  | of_iso {X Y : (quasiIso R).Localization} :
      Nonempty (X ≅ Y) → IsPerfectObj R X → IsPerfectObj R Y
  | shift {M S : Z2DGModule.{u, v, v} R} (lin : M.Carrier ≃ₗ[k] S.Carrier) :
      IsShiftDGMod M S lin →
      IsPerfectObj R ((quasiIso R).Q.obj M) →
      IsPerfectObj R ((quasiIso R).Q.obj S)
  | cone {M N C : Z2DGModule.{u, v, v} R} (f : M ⟶ N)
      (lin : (M.Carrier × N.Carrier) ≃ₗ[k] C.Carrier) :
      IsConeDGMod f C lin →
      IsPerfectObj R ((quasiIso R).Q.obj M) →
      IsPerfectObj R ((quasiIso R).Q.obj N) →
      IsPerfectObj R ((quasiIso R).Q.obj C)
  | retract {X Y : (quasiIso R).Localization} (i : X ⟶ Y) (r : Y ⟶ X) :
      i ≫ r = 𝟙 X → IsPerfectObj R Y → IsPerfectObj R X

/-- A left `ℤ/2ℤ`-graded dg `R`-module `M` is perfect if its image in `D(R)` is perfect. -/
def IsPerfectDGModule {k : Type u} [CommRing k] (R : Z2DGAlgebra.{u, v} k)
    (M : Z2DGModule.{u, v, v} R) : Prop :=
  IsPerfectObj R ((quasiIso R).Q.obj M)

/-- `(E, emb)` realizes the enveloping `ℤ/2ℤ`-graded dg `k`-algebra `A ⊗_k Aᵒᵖ`, with graded
tensor-opposite product `(a₁ ⊗ b₁)(a₂ ⊗ b₂) = (-1)^(|b₁||a₂| + |b₁||b₂|) (a₁ a₂) ⊗ (b₂ b₁)` and
differential `d(a ⊗ b) = d(a) ⊗ b + (-1)^|a| a ⊗ d(b)`. -/
structure IsEnvelopingAlgebra {k : Type u} [CommRing k]
    (A E : Z2DGAlgebra.{u, v} k)
    (emb : A.Carrier →ₗ[k] A.Carrier →ₗ[k] E.Carrier) : Prop where
  lift_bijective : Function.Bijective (TensorProduct.lift emb)
  part_eq : ∀ m : ZMod 2,
    E.part m = ⨆ i : ZMod 2, Submodule.map₂ emb (A.part i) (A.part (m - i))
  one_eq : emb 1 1 = 1
  mul_eq : ∀ {i₁ j₁ i₂ j₂ : ZMod 2} {a₁ b₁ a₂ b₂ : A.Carrier},
    a₁ ∈ A.part i₁ → b₁ ∈ A.part j₁ → a₂ ∈ A.part i₂ → b₂ ∈ A.part j₂ →
    emb a₁ b₁ * emb a₂ b₂ =
      (koszulPairSign j₁ i₂ * koszulPairSign j₁ j₂) • emb (a₁ * a₂) (b₂ * b₁)
  d_eq : ∀ {i j : ZMod 2} {a b : A.Carrier},
    a ∈ A.part i → b ∈ A.part j →
    E.d (emb a b) = emb (A.d a) b + koszulSign i • emb a (A.d b)

/-- `(M, lin)` realizes the diagonal dg `(A ⊗_k Aᵒᵖ)`-module `A`, with Koszul-signed bimodule
action `(a ⊗ b) • m = (-1)^(|b||m|) (a * m * b)`. -/
structure IsDiagonalBimodule {k : Type u} [CommRing k]
    {A E : Z2DGAlgebra.{u, v} k} (emb : A.Carrier →ₗ[k] A.Carrier →ₗ[k] E.Carrier)
    (M : Z2DGModule.{u, v, v} E) (lin : A.Carrier ≃ₗ[k] M.Carrier) : Prop where
  part_iff : ∀ (i : ZMod 2) (a : A.Carrier), a ∈ A.part i ↔ lin a ∈ M.part i
  d_eq : ∀ a : A.Carrier, M.d (lin a) = lin (A.d a)
  smul_eq : ∀ {i j l : ZMod 2} {a b m : A.Carrier},
    a ∈ A.part i → b ∈ A.part j → m ∈ A.part l →
    emb a b • lin m = koszulPairSign j l • lin (a * m * b)

/-- A `ℤ/2ℤ`-graded dg `k`-algebra `A` is homologically smooth if its enveloping dg algebra
`A ⊗_k Aᵒᵖ` and diagonal bimodule `A` exist and `A` is perfect in `D(A ⊗_k Aᵒᵖ)`. -/
def IsHomologicallySmooth {k : Type u} [CommRing k] (A : Z2DGAlgebra.{u, v} k) : Prop :=
  (∃ (E : Z2DGAlgebra.{u, v} k) (emb : A.Carrier →ₗ[k] A.Carrier →ₗ[k] E.Carrier)
    (M : Z2DGModule.{u, v, v} E) (lin : A.Carrier ≃ₗ[k] M.Carrier),
    IsEnvelopingAlgebra A E emb ∧ IsDiagonalBimodule emb M lin) ∧
  ∀ (E : Z2DGAlgebra.{u, v} k) (emb : A.Carrier →ₗ[k] A.Carrier →ₗ[k] E.Carrier)
    (M : Z2DGModule.{u, v, v} E) (lin : A.Carrier ≃ₗ[k] M.Carrier),
    IsEnvelopingAlgebra A E emb → IsDiagonalBimodule emb M lin →
    IsPerfectDGModule E M

/-- `(A, x, e)` presents the `ℤ/2ℤ`-graded dg algebra over `ℚ` generated as an associative unital
`ℚ`-algebra by an even element `x` and an odd element `e` subject to `x * e = e * x` and
`e ^ 2 = 1`, with differential determined by `d(x) = 0` and `d(e) = x ^ n`. -/
structure IsTwistedCliffordPolyDGA (n : ℕ) (A : Z2DGAlgebra.{0, 0} ℚ)
    (x e : A.Carrier) : Prop where
  x_mem : x ∈ A.part 0
  e_mem : e ∈ A.part 1
  comm_xe : x * e = e * x
  e_sq : e ^ 2 = 1
  universal : ∀ (B : Type) [Ring B] [Algebra ℚ B] (x' e' : B),
    x' * e' = e' * x' → e' ^ 2 = 1 →
    ∃! φ : A.Carrier →ₐ[ℚ] B, φ x = x' ∧ φ e = e'
  d_x : A.d x = 0
  d_e : A.d e = x ^ n

/-- For every `n : ℕ`, the `ℤ/2ℤ`-graded dg algebra over `ℚ` generated by an even element `x` and
an odd element `e` with relations `x * e = e * x` and `e ^ 2 = 1` and differential `d(x) = 0`,
`d(e) = x ^ n` exists and is homologically smooth. -/
theorem main :
    ∀ n : ℕ,
      (∃ (A : Z2DGAlgebra.{0, 0} ℚ) (x e : A.Carrier), IsTwistedCliffordPolyDGA n A x e) ∧
      ∀ (A : Z2DGAlgebra.{0, 0} ℚ) (x e : A.Carrier),
        IsTwistedCliffordPolyDGA n A x e → IsHomologicallySmooth A := by
  sorry

end OMA.S_mo_33421
