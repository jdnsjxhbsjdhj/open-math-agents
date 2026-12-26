import Mathlib

/-!
# Self-Equivalences Fixing a Generator: `-Id`, `R`-Linear Rigidity, and Conjugation

Source: https://mathoverflow.net/questions/271521

In MathOverflow question 271521, the author considers a `π_*^s`-linear
triangulated self-equivalence `F` of the stable homotopy category `Ho(Sp)` with
`F(S) ≅ S` and asks whether `F ≅ Id`. A comment on the question asks:
"What is `-Id_S`?"

This statement formalizes three exact categorical and module-theoretic facts
directly addressing the question and comment:
1. For any preadditive category `C`, the assignment `X ↦ X`, `f ↦ -f` defines a
   functor (preserves identities and compositions) if and only if every morphism
   satisfies `f + f = 0` (so in characteristic `≠ 2`, naive `-Id` is not even a
   functor).
2. `R`-linear rigidity on finitely presented modules (Eilenberg–Watts core):
   for any commutative ring `R`, any `R`-linear endofunctor `F` of `R`-modules
   equipped with an `R`-linear equivalence `e : R ≃ₗ[R] F(R)` admits a canonical
   natural transformation `η_M : M →ₗ[R] F(M)` given by
   `η_M(m) = F(r ↦ r • m)(e 1)`. If `F` sends finite coordinate projections
   `Fin n → R` to bijections via `η` (equivalently preserves finite direct sums)
   and preserves right exact sequences `R^m → R^n → M → 0`, then `η_M` is
   bijective on every finitely presented `R`-module `M`.
3. `R`-linearity is indispensable: restriction of scalars along complex
   conjugation defines an additive self-equivalence `F` of `ℂ`-vector spaces
   satisfying `F(ℂ) ≃ₗ[ℂ] ℂ`, yet there is no natural family of `ℂ`-linear
   isomorphisms `α_V : V ≃ₗ[ℂ] F(V)` (naturality on `i • id_ℂ` forces
   `α_ℂ(1) = 0`).

What is not stated: the full question for the stable homotopy category `Ho(Sp)`
itself (which requires constructing triangulated functors on spectra and the
Schwede–Shipley uniqueness theorem).

Credit: @yhay81
-/

namespace OMA.S_mo_271521

open CategoryTheory

universe u v

/-- Predicate asserting that `X ↦ X`, `f ↦ -f` preserves identities and compositions. -/
def NegIdIsFunctor (C : Type u) [Category.{v} C] [Preadditive C] : Prop :=
  (∀ X : C, -(𝟙 X) = 𝟙 X) ∧
  (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), -(f ≫ g) = (-f) ≫ (-g))

/-- An `R`-linear endofunctor on the category of `R`-modules in universe `u`. -/
structure LinEndo (R : Type u) [CommRing R] where
  obj : ∀ (M : Type u) [AddCommGroup M] [Module R M], Type u
  [instAdd : ∀ (M : Type u) [AddCommGroup M] [Module R M], AddCommGroup (obj M)]
  [instMod : ∀ (M : Type u) [AddCommGroup M] [Module R M], Module R (obj M)]
  map : ∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N],
    (M →ₗ[R] N) → (obj M →ₗ[R] obj N)
  map_id : ∀ (M : Type u) [AddCommGroup M] [Module R M],
    map (LinearMap.id : M →ₗ[R] M) = LinearMap.id
  map_comp : ∀ {M N P : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P),
    map (g.comp f) = (map g).comp (map f)
  map_add : ∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f g : M →ₗ[R] N), map (f + g) = map f + map g
  map_smul : ∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (r : R) (f : M →ₗ[R] N), map (r • f) = r • map f

instance linEndoAdd {R : Type u} [CommRing R] (F : LinEndo R)
    (M : Type u) [AddCommGroup M] [Module R M] : AddCommGroup (F.obj M) := F.instAdd M

instance linEndoMod {R : Type u} [CommRing R] (F : LinEndo R)
    (M : Type u) [AddCommGroup M] [Module R M] : Module R (F.obj M) := F.instMod M

/-- Canonical natural transformation `η_M : M →ₗ[R] F(M)` induced by `e : R ≃ₗ[R] F(R)`. -/
def eta {R : Type u} [CommRing R] (F : LinEndo R) (e : R ≃ₗ[R] F.obj R)
    (M : Type u) [AddCommGroup M] [Module R M] : M →ₗ[R] F.obj M where
  toFun m := F.map (LinearMap.toSpanSingleton R M m) (e 1)
  map_add' m₁ m₂ := by
    have h : LinearMap.toSpanSingleton R M (m₁ + m₂) =
        LinearMap.toSpanSingleton R M m₁ + LinearMap.toSpanSingleton R M m₂ := by
      ext; simp
    rw [h, F.map_add, LinearMap.add_apply]
  map_smul' r m := by
    have h : LinearMap.toSpanSingleton R M (r • m) =
        r • LinearMap.toSpanSingleton R M m := by
      ext; simp
    rw [h, F.map_smul, LinearMap.smul_apply]; rfl

/-- Complex-conjugation twist of a `ℂ`-vector space. -/
def ConjVec (V : Type u) : Type u := V

/-- Wrap a vector into `ConjVec V`. -/
def ConjVec.ofV {V : Type u} (v : V) : ConjVec V := v

/-- Unwrap a vector from `ConjVec V`. -/
def ConjVec.toV {V : Type u} (v : ConjVec V) : V := v

instance conjVecAdd (V : Type u) [AddCommGroup V] : AddCommGroup (ConjVec V) :=
  inferInstanceAs (AddCommGroup V)

instance conjVecMod (V : Type u) [AddCommGroup V] [Module ℂ V] : Module ℂ (ConjVec V) where
  smul c v := ConjVec.ofV ((starRingEnd ℂ c) • ConjVec.toV v)
  one_smul v := by show ConjVec.ofV ((starRingEnd ℂ 1) • ConjVec.toV v) = v; simp; rfl
  mul_smul c₁ c₂ v := by
    show ConjVec.ofV ((starRingEnd ℂ (c₁ * c₂)) • ConjVec.toV v) =
      ConjVec.ofV ((starRingEnd ℂ c₁) • ((starRingEnd ℂ c₂) • ConjVec.toV v))
    rw [map_mul, mul_smul]
  smul_zero c := show ConjVec.ofV ((starRingEnd ℂ c) • (0 : V)) = ConjVec.ofV 0 by rw [smul_zero]
  smul_add c v w := show ConjVec.ofV ((starRingEnd ℂ c) • (ConjVec.toV v + ConjVec.toV w)) =
      ConjVec.ofV ((starRingEnd ℂ c) • ConjVec.toV v + (starRingEnd ℂ c) • ConjVec.toV w) by
    rw [smul_add]
  add_smul c₁ c₂ v := by
    show ConjVec.ofV ((starRingEnd ℂ (c₁ + c₂)) • ConjVec.toV v) =
      ConjVec.ofV ((starRingEnd ℂ c₁) • ConjVec.toV v + (starRingEnd ℂ c₂) • ConjVec.toV v)
    rw [map_add, add_smul]
  zero_smul v := by show ConjVec.ofV ((starRingEnd ℂ 0) • ConjVec.toV v) = ConjVec.ofV 0; simp

/-- Additive self-equivalence of `ℂ`-vector spaces given by complex conjugation. -/
def conjEndo {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) : ConjVec V →ₗ[ℂ] ConjVec W where
  toFun v := ConjVec.ofV (f (ConjVec.toV v))
  map_add' v w := f.map_add (ConjVec.toV v) (ConjVec.toV w)
  map_smul' c v := by
    show ConjVec.ofV (f ((starRingEnd ℂ c) • ConjVec.toV v)) =
      ConjVec.ofV ((starRingEnd ℂ c) • f (ConjVec.toV v))
    rw [f.map_smul]

theorem main : (∀ (C : Type u) [Category.{v} C] [Preadditive C], NegIdIsFunctor C ↔ ∀ {X Y : C} (f : X ⟶ Y), f + f = 0) ∧ (∀ {R : Type u} [CommRing R] (F : LinEndo R) (e : R ≃ₗ[R] F.obj R), (∀ {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N), (eta F e N).comp f = (F.map f).comp (eta F e M)) ∧ Function.Bijective (eta F e R) ∧ ((∀ n : ℕ, Function.Bijective (fun x : F.obj (Fin n → R) => fun i : Fin n => F.map (LinearMap.proj i : (Fin n → R) →ₗ[R] R) x)) → (∀ {m n : ℕ} {M : Type u} [AddCommGroup M] [Module R M] (g : (Fin m → R) →ₗ[R] (Fin n → R)) (p : (Fin n → R) →ₗ[R] M), Function.Surjective p → LinearMap.ker p = LinearMap.range g → Function.Surjective (F.map p) ∧ LinearMap.ker (F.map p) = LinearMap.range (F.map g)) → ∀ {M : Type u} [AddCommGroup M] [Module R M], (∃ (m n : ℕ) (g : (Fin m → R) →ₗ[R] (Fin n → R)) (p : (Fin n → R) →ₗ[R] M), Function.Surjective p ∧ LinearMap.ker p = LinearMap.range g) → Function.Bijective (eta F e M))) ∧ (Nonempty (ℂ ≃ₗ[ℂ] ConjVec ℂ) ∧ ¬ ∃ (α : ∀ (V : Type 0) [AddCommGroup V] [Module ℂ V], V ≃ₗ[ℂ] ConjVec V), ∀ {V W : Type 0} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (v : V), α W (f v) = conjEndo f (α V v)) := by sorry

end OMA.S_mo_271521
