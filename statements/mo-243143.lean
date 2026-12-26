import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.RingQuot
import Mathlib.CategoryTheory.Quotient
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Realisation of preprojective algebras of type D and E as F(Delta)/T

Source: https://mathoverflow.net/questions/243143

For `n >= 2`, Dlab and Ringel showed in *The module theoretical approach to quasi-hereditary
algebras* that the category of finite-dimensional modules over the preprojective algebra of Dynkin
type `A_{n-1}` over a field `K` is equivalent to the quotient category `F(Delta) / T` of standardly
filtered modules modulo morphisms factoring through the characteristic tilting module `T` for the
Auslander algebra of `K[x] / (x^n)`.

The MathOverflow question asks whether there is an analogue for the other simply laced Dynkin
preprojective algebras of types `D` and `E`: can their categories of finite-dimensional modules be
realised as `F(Delta) / T` for some finite-dimensional quasi-hereditary `K`-algebra `A`?

We formalize:
* Simply laced Dynkin diagrams `DynkinDE` of types `D_n` (`n >= 4`), `E_6`, `E_7`, and `E_8`, with
  arbitrary edge orientations, and the associated preprojective algebra `PreprojectiveAlgebra` over
  a field `K` (the path algebra of the doubled quiver modulo the Gelfand-Ponomarev mesh relation).
* Finite-dimensional quasi-hereditary `K`-algebras `(A, I, <=)` via the module-theoretic definition
  of Dlab and Ringel: standard modules `stdMod` as maximal quotients of projective covers with
  composition factors `<= i`, costandard modules `costdMod` as maximal submodules of injective hulls
  with composition factors `<= i`, standard- and costandard-filtered modules `IsFilteredBy`,
  characteristic tilting modules `T` satisfying `add(T) = F(Delta) ∩ F(nabla)`, and the quotient
  category `FDeltaModTilting` of `F(Delta)` modulo morphisms factoring through `add(T)`.
* `main` asserts the existence of such a realisation for some preprojective algebra of type `D` or
  `E` (so its negation rules out every `D_n` with `n >= 4`, `E_6`, `E_7`, and `E_8`, every edge
  orientation, every base field `K`, and every finite-dimensional quasi-hereditary `K`-algebra `A`,
  in particular every Auslander algebra).
-/

namespace OMA.S_mo_243143

open CategoryTheory

/-- Generators of the path algebra of a doubled quiver with vertices `V` and edges `E`: vertex
idempotents, forward arrows `src x -> tgt x`, and reverse arrows `tgt x -> src x`. -/
inductive DoubleQuiverGen (V E : Type) : Type
  | idemp : V → DoubleQuiverGen V E
  | arrow : E → DoubleQuiverGen V E
  | opArrow : E → DoubleQuiverGen V E

/-- Defining relations of the preprojective algebra `K Q_bar / (sum_x (x* x - x x*))` over `K`.
In `u * v`, the arrow `v` is traversed first and `u` second. -/
inductive PreprojRel (K : Type) [Field K] {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) :
    FreeAlgebra K (DoubleQuiverGen V E) → FreeAlgebra K (DoubleQuiverGen V E) → Prop
  | sum_idemp :
      PreprojRel K src tgt (∑ v : V, FreeAlgebra.ι K (DoubleQuiverGen.idemp v)) 1
  | idemp_mul (v w : V) :
      PreprojRel K src tgt
        (FreeAlgebra.ι K (DoubleQuiverGen.idemp v) * FreeAlgebra.ι K (DoubleQuiverGen.idemp w))
        (if v = w then FreeAlgebra.ι K (DoubleQuiverGen.idemp v) else 0)
  | arrow_tgt (x : E) :
      PreprojRel K src tgt
        (FreeAlgebra.ι K (DoubleQuiverGen.idemp (tgt x)) *
          FreeAlgebra.ι K (DoubleQuiverGen.arrow x))
        (FreeAlgebra.ι K (DoubleQuiverGen.arrow x))
  | arrow_src (x : E) :
      PreprojRel K src tgt
        (FreeAlgebra.ι K (DoubleQuiverGen.arrow x) *
          FreeAlgebra.ι K (DoubleQuiverGen.idemp (src x)))
        (FreeAlgebra.ι K (DoubleQuiverGen.arrow x))
  | opArrow_src (x : E) :
      PreprojRel K src tgt
        (FreeAlgebra.ι K (DoubleQuiverGen.idemp (src x)) *
          FreeAlgebra.ι K (DoubleQuiverGen.opArrow x))
        (FreeAlgebra.ι K (DoubleQuiverGen.opArrow x))
  | opArrow_tgt (x : E) :
      PreprojRel K src tgt
        (FreeAlgebra.ι K (DoubleQuiverGen.opArrow x) *
          FreeAlgebra.ι K (DoubleQuiverGen.idemp (tgt x)))
        (FreeAlgebra.ι K (DoubleQuiverGen.opArrow x))
  | mesh :
      PreprojRel K src tgt
        (∑ x : E,
          (FreeAlgebra.ι K (DoubleQuiverGen.opArrow x) *
              FreeAlgebra.ι K (DoubleQuiverGen.arrow x) -
            FreeAlgebra.ι K (DoubleQuiverGen.arrow x) *
              FreeAlgebra.ι K (DoubleQuiverGen.opArrow x)))
        0

/-- The preprojective algebra of the finite quiver `(src, tgt : E -> V)` over `K`. -/
abbrev PreprojectiveAlgebra (K : Type) [Field K] {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] (src tgt : E → V) : Type :=
  RingQuot (PreprojRel K src tgt)

/-- Simply laced Dynkin diagrams of types `D_n` (`n >= 4`), `E_6`, `E_7`, and `E_8`. -/
inductive DynkinDE : Type
  | D (n : ℕ) (h : 4 ≤ n)
  | E6
  | E7
  | E8

/-- Number of vertices (rank) of a Dynkin diagram of type `D` or `E`. -/
def DynkinDE.rank : DynkinDE → ℕ
  | .D n _ => n
  | .E6 => 6
  | .E7 => 7
  | .E8 => 8

/-- Unordered endpoints `(u, v)` of the `e`-th edge of a Dynkin diagram of type `D` or `E`:
for `D_n`, the chain `0 - 1 - ... - (n - 3)` with branch vertex `n - 3` joined to `n - 2` and
`n - 1`; for `E_r` (`r` in `{6, 7, 8}`), the chain `0 - 1 - ... - (r - 2)` with branch vertex `2`
joined to `r - 1`. -/
def DynkinDE.edgeEndpoints : (G : DynkinDE) → Fin (G.rank - 1) → Fin G.rank × Fin G.rank
  | .D n h, e =>
      if e.1 + 1 < n - 1 then
        (⟨e.1, Nat.lt_of_lt_of_le e.2 (Nat.sub_le n 1)⟩,
         ⟨e.1 + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right e.2 1)
           (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (Nat.succ_pos 3) h)))⟩)
      else
        (⟨n - 3, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 3) h) (Nat.succ_pos 2)⟩,
         ⟨n - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 3) h) Nat.one_pos⟩)
  | .E6, e =>
      if h : e.1 < 4 then
        (⟨e.1, Nat.lt_trans h (Nat.lt_add_of_pos_right Nat.zero_lt_two)⟩,
         ⟨e.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right h 1)⟩)
      else
        (⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 3))⟩, ⟨5, Nat.lt_succ_self 5⟩)
  | .E7, e =>
      if h : e.1 < 5 then
        (⟨e.1, Nat.lt_trans h (Nat.lt_add_of_pos_right Nat.zero_lt_two)⟩,
         ⟨e.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right h 1)⟩)
      else
        (⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 4))⟩, ⟨6, Nat.lt_succ_self 6⟩)
  | .E8, e =>
      if h : e.1 < 6 then
        (⟨e.1, Nat.lt_trans h (Nat.lt_add_of_pos_right Nat.zero_lt_two)⟩,
         ⟨e.1 + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right h 1)⟩)
      else
        (⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 5))⟩, ⟨7, Nat.lt_succ_self 7⟩)

/-- `(src, tgt)` is a valid orientation of the edges of the Dynkin diagram `G`. -/
def DynkinDE.IsOrientation (G : DynkinDE) (src tgt : Fin (G.rank - 1) → Fin G.rank) : Prop :=
  ∀ e : Fin (G.rank - 1),
    (src e = (G.edgeEndpoints e).1 ∧ tgt e = (G.edgeEndpoints e).2) ∨
    (src e = (G.edgeEndpoints e).2 ∧ tgt e = (G.edgeEndpoints e).1)

/-- A left `A`-module `M` has a finite filtration whose successive quotients are isomorphic to
members of `{F i | i in s}`. -/
def IsFilteredBy (A : Type) {I : Type} [Ring A] (F : I → Type) [∀ i, AddCommGroup (F i)]
    [∀ i, Module A (F i)] (s : Set I) (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  ∃ (r : ℕ) (C : Fin (r + 1) → Submodule A M),
    C 0 = ⊥ ∧ C (Fin.last r) = ⊤ ∧ (∀ t : Fin r, C t.castSucc ≤ C t.succ) ∧
    ∀ t : Fin r, ∃ i ∈ s,
      Nonempty ((↥(C t.succ) ⧸ (C t.castSucc).submoduleOf (C t.succ)) ≃ₗ[A] F i)

/-- Minimum submodule `U(i)` of the projective cover `P(i)` whose quotient `Delta(i) = P(i) / U(i)`
has all composition factors in `{S(j) | j <= i}`. -/
def rejectSub {A I : Type} [Ring A] [PartialOrder I] (S P : I → FGModuleCat A) (i : I) :
    Submodule A (P i) :=
  sInf {N : Submodule A (P i) | IsFilteredBy A (fun j => (S j : Type)) {j | j ≤ i} (P i ⧸ N)}

/-- The standard module `Delta(i) = P(i) / U(i)`. -/
abbrev stdMod {A I : Type} [Ring A] [PartialOrder I] (S P : I → FGModuleCat A) (i : I) : Type :=
  P i ⧸ rejectSub S P i

/-- Radical `(ker p_i) / U(i)` of the standard module `Delta(i)`. -/
def stdRad {A I : Type} [Ring A] [PartialOrder I] (S P : I → FGModuleCat A)
    (p : ∀ i, P i ⟶ S i) (i : I) : Submodule A (stdMod S P i) :=
  (LinearMap.ker (p i).hom.hom).map (rejectSub S P i).mkQ

/-- Maximum submodule `nabla(i)` of the injective hull `E(i)` whose composition factors all lie in
`{S(j) | j <= i}`. -/
def costdSub {A I : Type} [Ring A] [PartialOrder I] (S E : I → FGModuleCat A) (i : I) :
    Submodule A (E i) :=
  sSup {N : Submodule A (E i) | IsFilteredBy A (fun j => (S j : Type)) {j | j ≤ i} ↥N}

/-- The costandard module `nabla(i) <= E(i)`. -/
abbrev costdMod {A I : Type} [Ring A] [PartialOrder I] (S E : I → FGModuleCat A) (i : I) : Type :=
  ↥(costdSub S E i)

/-- Dlab-Ringel module-theoretic structure witnessing that an `A`-module category is
quasi-hereditary with respect to a finite weight poset `(I, <=)`. -/
structure QuasiHereditaryData (A I : Type) [Ring A] [Fintype I] [PartialOrder I] where
  simple : I → FGModuleCat A
  simple_isSimple : ∀ i, IsSimpleModule A (simple i)
  simple_inj : ∀ i j, Nonempty ((simple i : Type) ≃ₗ[A] simple j) → i = j
  simple_complete : ∀ M : FGModuleCat A, IsSimpleModule A M →
    ∃ i, Nonempty ((M : Type) ≃ₗ[A] simple i)
  projCover : I → FGModuleCat A
  projMap : ∀ i, projCover i ⟶ simple i
  projCover_proj : ∀ i, Module.Projective A (projCover i)
  projMap_surj : ∀ i, Function.Surjective (projMap i).hom.hom
  projMap_superfluous : ∀ i (N : Submodule A (projCover i)),
    N ⊔ LinearMap.ker (projMap i).hom.hom = ⊤ → N = ⊤
  injHull : I → FGModuleCat A
  injMap : ∀ i, simple i ⟶ injHull i
  injHull_inj : ∀ i, Module.Injective A (injHull i)
  injMap_inj : ∀ i, Function.Injective (injMap i).hom.hom
  injMap_essential : ∀ i (N : Submodule A (injHull i)),
    N ≠ ⊥ → N ⊓ LinearMap.range (injMap i).hom.hom ≠ ⊥
  std_rad_factors : ∀ i,
    IsFilteredBy A (fun j => (simple j : Type)) {j | j < i} ↥(stdRad simple projCover projMap i)
  reject_filtered : ∀ i,
    IsFilteredBy A (stdMod simple projCover) {j | i < j} ↥(rejectSub simple projCover i)

/-- The object property defining the full subcategory `F(Delta)` of `Delta`-filtered finitely
generated `A`-modules. -/
def QuasiHereditaryData.inFDelta {A I : Type} [Ring A] [Fintype I] [PartialOrder I]
    (Q : QuasiHereditaryData A I) : ObjectProperty (FGModuleCat A) :=
  fun M => IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ M

/-- The object property defining `F(nabla)` of `nabla`-filtered finitely generated `A`-modules. -/
def QuasiHereditaryData.inFNabla {A I : Type} [Ring A] [Fintype I] [PartialOrder I]
    (Q : QuasiHereditaryData A I) : ObjectProperty (FGModuleCat A) :=
  fun M => IsFilteredBy A (costdMod Q.simple Q.injHull) Set.univ M

/-- Membership in `add(T)`: `M` is isomorphic to a direct summand of a finite direct sum `T^m`. -/
def InAdd {A : Type} [Ring A] (T M : FGModuleCat A) : Prop :=
  ∃ (m : ℕ) (f : (M : Type) →ₗ[A] (Fin m → (T : Type)))
    (g : (Fin m → (T : Type)) →ₗ[A] (M : Type)), g.comp f = LinearMap.id

/-- `T` is a characteristic tilting module for `Q`, i.e., `add(T) = F(Delta) ∩ F(nabla)`. -/
def QuasiHereditaryData.IsCharTilting {A I : Type} [Ring A] [Fintype I] [PartialOrder I]
    (Q : QuasiHereditaryData A I) (T : FGModuleCat A) : Prop :=
  ∀ M : FGModuleCat A, InAdd T M ↔ Q.inFDelta M ∧ Q.inFNabla M

/-- Two morphisms in `F(Delta)` are identified modulo `T` when their difference factors through a
finite direct sum of copies of `T` (equivalently, through an object of `add(T)`). -/
def QuasiHereditaryData.modTiltingRel {A I : Type} [Ring A] [Fintype I] [PartialOrder I]
    (Q : QuasiHereditaryData A I) (T : FGModuleCat A) : HomRel Q.inFDelta.FullSubcategory :=
  fun X Y f g =>
    ∃ (m : ℕ) (u : (X.obj : Type) →ₗ[A] (Fin m → (T : Type)))
      (v : (Fin m → (T : Type)) →ₗ[A] (Y.obj : Type)),
      f.hom.hom.hom - g.hom.hom.hom = v.comp u

/-- The quotient category `F(Delta) / T` of standardly filtered `A`-modules modulo `add(T)`. -/
abbrev QuasiHereditaryData.FDeltaModTilting {A I : Type} [Ring A] [Fintype I] [PartialOrder I]
    (Q : QuasiHereditaryData A I) (T : FGModuleCat A) : Type _ :=
  Quotient (Q.modTiltingRel T)

/-- `FGModuleCat.{0} B` is realised as `F(Delta) / T` over a finite-dimensional quasi-hereditary
`K`-algebra `A`. -/
def IsRealisedAsFDeltaModTilting (K : Type) [Field K] (B : Type) [Ring B] : Prop :=
  ∃ (A : Type) (_ : Ring A) (_ : Algebra K A) (_ : Module.Finite K A)
    (I : Type) (_ : Fintype I) (_ : PartialOrder I)
    (Q : QuasiHereditaryData A I) (T : FGModuleCat A),
    Q.IsCharTilting T ∧ Nonempty (Q.FDeltaModTilting T ≌ FGModuleCat.{0} B)

theorem main :
    ∃ (K : Type) (_ : Field K) (G : DynkinDE) (src tgt : Fin (G.rank - 1) → Fin G.rank),
      G.IsOrientation src tgt ∧
        IsRealisedAsFDeltaModTilting K (PreprojectiveAlgebra K src tgt) := by
  sorry

end OMA.S_mo_243143
