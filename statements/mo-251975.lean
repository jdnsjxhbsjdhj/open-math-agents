import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Induction from the Borel subalgebra to BGG category O

Source: https://mathoverflow.net/questions/251975
Author: Julian Kuelshammer, 2016-10-12

Let `g` be a finite-dimensional complex semisimple Lie algebra with a choice of Cartan subalgebra
`h`, Borel subalgebra `b`, and nilpotent radical `n` of `b`. Let `O` denote the BGG category, let
`C(b)` denote the category of finite-dimensional `h`-weight modules for `b`, and consider the exact
induction functor
  `U(g) ⊗_{U(b)} - : C(b) → O`.
For each `λ ∈ h*`, the Verma module is `Δ(λ) = U(g) ⊗_{U(b)} ℂ_λ`, and the image of the induction
functor lies in the subcategory `F(Δ)` of modules in `O` admitting a finite Verma flag. The
question asks:
1. Is the functor `U(g) ⊗_{U(b)} - : C(b) → F(Δ)` dense (essentially surjective)?
2. Does this functor preserve `Ext`-groups for `i ≥ 2` (or even `i ≥ 1`), i.e. is
   `Ext^i_{C(b)}(M, N) ≅ Ext^i_O(U(g) ⊗_{U(b)} M, U(g) ⊗_{U(b)} N)`?
-/

namespace OMA.S_mo_251975

open scoped TensorProduct
open CategoryTheory

universe u

/-- Underlying complex vector space of a module over a `ℂ`-algebra `R` (via restriction of scalars
along `algebraMap ℂ R`). -/
structure ComplexSpace (R : Type u) (V : Type u) where
  val : V

instance instComplexSpaceAddCommGroup (R V : Type u) [AddCommGroup V] :
    AddCommGroup (ComplexSpace R V) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul k x := ⟨k • x.val⟩
  zsmul k x := ⟨k • x.val⟩
  add_assoc x y z := congrArg ComplexSpace.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg ComplexSpace.mk (zero_add x.val)
  add_zero x := congrArg ComplexSpace.mk (add_zero x.val)
  add_comm x y := congrArg ComplexSpace.mk (add_comm x.val y.val)
  neg_add_cancel x := congrArg ComplexSpace.mk (neg_add_cancel x.val)
  sub_eq_add_neg x y := congrArg ComplexSpace.mk (sub_eq_add_neg x.val y.val)
  nsmul_zero x := congrArg ComplexSpace.mk (zero_nsmul x.val)
  nsmul_succ k x := congrArg ComplexSpace.mk (succ_nsmul x.val k)
  zsmul_zero' x := congrArg ComplexSpace.mk (zero_zsmul x.val)
  zsmul_succ' k x := congrArg ComplexSpace.mk (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := congrArg ComplexSpace.mk (SubNegMonoid.zsmul_neg' k x.val)

instance instComplexSpaceModule (R V : Type u) [Ring R] [Algebra ℂ R]
    [AddCommGroup V] [Module R V] :
    Module ℂ (ComplexSpace R V) where
  smul c x := ⟨algebraMap ℂ R c • x.val⟩
  one_smul x := congrArg ComplexSpace.mk
    ((congrArg (· • x.val) (map_one (algebraMap ℂ R))).trans (one_smul R x.val))
  mul_smul c d x := congrArg ComplexSpace.mk
    ((congrArg (· • x.val) (map_mul (algebraMap ℂ R) c d)).trans
      (mul_smul (algebraMap ℂ R c) (algebraMap ℂ R d) x.val))
  smul_zero c := congrArg ComplexSpace.mk (smul_zero (algebraMap ℂ R c))
  smul_add c x y := congrArg ComplexSpace.mk (smul_add (algebraMap ℂ R c) x.val y.val)
  add_smul c d x := congrArg ComplexSpace.mk
    ((congrArg (· • x.val) (map_add (algebraMap ℂ R) c d)).trans
      (add_smul (algebraMap ℂ R c) (algebraMap ℂ R d) x.val))
  zero_smul x := congrArg ComplexSpace.mk
    ((congrArg (· • x.val) (map_zero (algebraMap ℂ R))).trans (zero_smul R x.val))

/-- A Borel subalgebra `b` of a complex Lie algebra `g`: a maximal solvable Lie subalgebra. -/
def IsBorelSubalgebra {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    (b : LieSubalgebra ℂ g) : Prop :=
  LieAlgebra.IsSolvable b ∧
    ∀ b' : LieSubalgebra ℂ g, b ≤ b' → LieAlgebra.IsSolvable b' → b' = b

/-- The Lie subalgebra `n` is the nilpotent radical (unique maximal nilpotent ideal) of `b`. -/
def IsNilpotentRadical {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    (b n : LieSubalgebra ℂ g) : Prop :=
  n ≤ b ∧
    (∀ x ∈ b, ∀ y ∈ n, ⁅x, y⁆ ∈ n) ∧
    LieModule.IsNilpotent n n ∧
    ∀ I : LieIdeal ℂ b, LieModule.IsNilpotent I I → ∀ x : b, x ∈ I → (x : g) ∈ n

/-- Compatible choice of Cartan subalgebra `h`, Borel subalgebra `b` containing `h`, and nilpotent
radical `n` of `b`. -/
def IsCartanBorelNilrad {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    (h b n : LieSubalgebra ℂ g) : Prop :=
  h.IsCartanSubalgebra ∧ h ≤ b ∧ IsBorelSubalgebra b ∧ IsNilpotentRadical b n

/-- Canonical `ℂ`-algebra homomorphism `U(s) →ₐ[ℂ] U(g)` induced by a Lie subalgebra `s ≤ g`. -/
noncomputable def ueaSubIncl {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    (s : LieSubalgebra ℂ g) :
    UniversalEnvelopingAlgebra ℂ s →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ g :=
  let _ : LieRing (UniversalEnvelopingAlgebra ℂ g) := LieRing.ofAssociativeRing
  let _ : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ g) := LieAlgebra.ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp s.incl)

/-- Embedding `x ↦ ι_b(x)` of an element `x ∈ h` into `U(b)` when `h ≤ b`. -/
noncomputable def ueaBorelOfCartan {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    {h b : LieSubalgebra ℂ g} (hhb : h ≤ b) (x : h) :
    UniversalEnvelopingAlgebra ℂ b :=
  UniversalEnvelopingAlgebra.ι ℂ ⟨(x : g), hhb x.2⟩

/-- Left `U(g)`-submodule of `U(g) ⊗_ℂ V` generated by the `U(b)`-balancing relations
`ι(r) ⊗ v - 1 ⊗ (r • v)` for `r ∈ U(b)` and `v ∈ V`, whose quotient is `U(g) ⊗_{U(b)} V`. -/
noncomputable def balancedRelSubmodule (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    (b : LieSubalgebra ℂ g) (V : Type u) [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra ℂ b) V] :
    Submodule (UniversalEnvelopingAlgebra ℂ g)
      (UniversalEnvelopingAlgebra ℂ g ⊗[ℂ]
        ComplexSpace (UniversalEnvelopingAlgebra ℂ b) V) :=
  Submodule.span (UniversalEnvelopingAlgebra ℂ g)
    { z | ∃ (r : UniversalEnvelopingAlgebra ℂ b) (v : V),
        z = (ueaSubIncl b r) ⊗ₜ[ℂ] (⟨v⟩ : ComplexSpace (UniversalEnvelopingAlgebra ℂ b) V) -
            (1 : UniversalEnvelopingAlgebra ℂ g) ⊗ₜ[ℂ]
              (⟨r • v⟩ : ComplexSpace (UniversalEnvelopingAlgebra ℂ b) V) }

/-- The induced left `U(g)`-module `U(g) ⊗_{U(b)} V` of a left `U(b)`-module `V`. -/
noncomputable def InducedModule (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    (b : LieSubalgebra ℂ g) (V : Type u) [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra ℂ b) V] : Type u :=
  (UniversalEnvelopingAlgebra ℂ g ⊗[ℂ]
    ComplexSpace (UniversalEnvelopingAlgebra ℂ b) V) ⧸
    balancedRelSubmodule g b V

noncomputable instance instInducedAddCommGroup (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    (b : LieSubalgebra ℂ g) (V : Type u) [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra ℂ b) V] :
    AddCommGroup (InducedModule g b V) :=
  Submodule.Quotient.addCommGroup (balancedRelSubmodule g b V)

noncomputable instance instInducedModule (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    (b : LieSubalgebra ℂ g) (V : Type u) [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra ℂ b) V] :
    Module (UniversalEnvelopingAlgebra ℂ g) (InducedModule g b V) :=
  Submodule.Quotient.module (balancedRelSubmodule g b V)

/-- A `ℂ`-algebra character `χ : U(b) →ₐ[ℂ] ℂ` extending `λ ∈ h*` trivially across `n`. -/
def IsBorelWeightChar {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    {h b n : LieSubalgebra ℂ g} (hhb : h ≤ b) (hnb : n ≤ b)
    (lam : Module.Dual ℂ h) (χ : UniversalEnvelopingAlgebra ℂ b →ₐ[ℂ] ℂ) : Prop :=
  (∀ x : h, χ (ueaBorelOfCartan hhb x) = lam x) ∧
  (∀ y : n, χ (UniversalEnvelopingAlgebra.ι ℂ ⟨(y : g), hnb y.2⟩) = 0)

/-- The one-dimensional `U(b)`-module `ℂ_λ` (in `Type u`) attached to a character `χ` of `U(b)`. -/
def OneDimBorelMod {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    {b : LieSubalgebra ℂ g} (_ : UniversalEnvelopingAlgebra ℂ b →ₐ[ℂ] ℂ) : Type u :=
  ULift.{u} ℂ

instance instOneDimAddCommGroup {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    {b : LieSubalgebra ℂ g} (χ : UniversalEnvelopingAlgebra ℂ b →ₐ[ℂ] ℂ) :
    AddCommGroup (OneDimBorelMod χ) :=
  ULift.addCommGroup

noncomputable instance instOneDimModule {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    {b : LieSubalgebra ℂ g} (χ : UniversalEnvelopingAlgebra ℂ b →ₐ[ℂ] ℂ) :
    Module (UniversalEnvelopingAlgebra ℂ b) (OneDimBorelMod χ) where
  smul r z := ULift.up (χ r * z.down)
  one_smul z := ULift.ext _ _ ((congrArg (· * z.down) (map_one χ)).trans (one_mul z.down))
  mul_smul r s z := ULift.ext _ _
    ((congrArg (· * z.down) (map_mul χ r s)).trans (mul_assoc (χ r) (χ s) z.down))
  smul_zero r := ULift.ext _ _ (mul_zero (χ r))
  smul_add r z w := ULift.ext _ _ (mul_add (χ r) z.down w.down)
  add_smul r s z := ULift.ext _ _
    ((congrArg (· * z.down) (map_add χ r s)).trans (add_mul (χ r) (χ s) z.down))
  zero_smul z := ULift.ext _ _ ((congrArg (· * z.down) (map_zero χ)).trans (zero_mul z.down))

/-- Membership in `C(b)`: finite-dimensional over `ℂ` and semisimple over `h` (spanned by its
`h`-weight spaces). -/
def MemCatCB {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    {h b : LieSubalgebra ℂ g} (hhb : h ≤ b)
    (V : Type u) [AddCommGroup V] [Module (UniversalEnvelopingAlgebra ℂ b) V] : Prop :=
  FiniteDimensional ℂ (ComplexSpace (UniversalEnvelopingAlgebra ℂ b) V) ∧
    Submodule.span ℂ
      { v : ComplexSpace (UniversalEnvelopingAlgebra ℂ b) V |
          ∃ μ : Module.Dual ℂ h, ∀ x : h,
            ueaBorelOfCartan hhb x • v.val =
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ b) (μ x) • v.val } = ⊤

/-- Membership in BGG category `O` (Humphreys, Section 1.1):
(O1) finitely generated as a `U(g)`-module,
(O2) semisimple over `h` (spanned by its `h`-weight spaces), and
(O3) locally `n`-finite (every cyclic `U(n)`-submodule is finite-dimensional over `ℂ`). -/
def MemCatO (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    (h n : LieSubalgebra ℂ g)
    (M : Type u) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra ℂ g) M] : Prop :=
  Module.Finite (UniversalEnvelopingAlgebra ℂ g) M ∧
    Submodule.span ℂ
      { m : ComplexSpace (UniversalEnvelopingAlgebra ℂ g) M |
          ∃ μ : Module.Dual ℂ h, ∀ x : h,
            UniversalEnvelopingAlgebra.ι ℂ (x : g) • m.val =
              algebraMap ℂ (UniversalEnvelopingAlgebra ℂ g) (μ x) • m.val } = ⊤ ∧
    ∀ m : M, FiniteDimensional ℂ
      (Submodule.span ℂ
        { y : ComplexSpace (UniversalEnvelopingAlgebra ℂ g) M |
            ∃ u : UniversalEnvelopingAlgebra ℂ n, y.val = ueaSubIncl n u • m })

/-- Membership in `F(Δ)`: `M` admits a finite filtration `0 = F_0 ≤ F_1 ≤ ... ≤ F_r = M` by
`U(g)`-submodules whose successive quotients `F_{k+1} / F_k` are isomorphic to Verma modules
`Δ(λ_k) = U(g) ⊗_{U(b)} ℂ_{λ_k}` with `λ_k ∈ h*`. -/
def HasVermaFlag (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    {h b n : LieSubalgebra ℂ g} (hhb : h ≤ b) (hnb : n ≤ b)
    (M : Type u) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra ℂ g) M] : Prop :=
  ∃ (r : ℕ) (F : Fin (r + 1) → Submodule (UniversalEnvelopingAlgebra ℂ g) M),
    F 0 = ⊥ ∧
    F (Fin.last r) = ⊤ ∧
    Monotone F ∧
    ∀ k : Fin r, ∃ (lam : Module.Dual ℂ h) (χ : UniversalEnvelopingAlgebra ℂ b →ₐ[ℂ] ℂ),
      IsBorelWeightChar hhb hnb lam χ ∧
      Nonempty ((↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).subtype)
        ≃ₗ[UniversalEnvelopingAlgebra ℂ g] InducedModule g b (OneDimBorelMod χ))

/-- Question 1: essential surjectivity (density) of `U(g) ⊗_{U(b)} - : C(b) → F(Δ)`. -/
def IsInductionDense (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    {h b n : LieSubalgebra ℂ g} (hhb : h ≤ b) (hnb : n ≤ b) : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra ℂ g) M],
    MemCatO g h n M → HasVermaFlag g hhb hnb M →
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (UniversalEnvelopingAlgebra ℂ b) V),
      MemCatCB hhb V ∧
      Nonempty (InducedModule g b V ≃ₗ[UniversalEnvelopingAlgebra ℂ g] M)

/-- The full subcategory `C(b)` of `ModuleCat (U(b))`. -/
def CatCB (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    {h b : LieSubalgebra ℂ g} (hhb : h ≤ b) : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun V : ModuleCat.{u} (UniversalEnvelopingAlgebra ℂ b) => MemCatCB hhb V)

noncomputable instance instCatCBCategory (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    {h b : LieSubalgebra ℂ g} (hhb : h ≤ b) :
    Category.{u, u + 1} (CatCB g hhb) :=
  ObjectProperty.FullSubcategory.category _

/-- The full subcategory `O` of `ModuleCat (U(g))`. -/
def CatO (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    (h n : LieSubalgebra ℂ g) : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun M : ModuleCat.{u} (UniversalEnvelopingAlgebra ℂ g) => MemCatO g h n M)

noncomputable instance instCatOCategory (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    (h n : LieSubalgebra ℂ g) :
    Category.{u, u + 1} (CatO g h n) :=
  ObjectProperty.FullSubcategory.category _

/-- Canonical inclusion functor `C(b) ⥤ ModuleCat (U(b))`. -/
def catCBIncl (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    {h b : LieSubalgebra ℂ g} (hhb : h ≤ b) :
    CatCB g hhb ⥤ ModuleCat.{u} (UniversalEnvelopingAlgebra ℂ b) :=
  ObjectProperty.ι _

/-- Canonical inclusion functor `O ⥤ ModuleCat (U(g))`. -/
def catOIncl (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    (h n : LieSubalgebra ℂ g) :
    CatO g h n ⥤ ModuleCat.{u} (UniversalEnvelopingAlgebra ℂ g) :=
  ObjectProperty.ι _

/-- Object of `O` obtained by inducing `V ∈ C(b)` along `U(b) → U(g)`. -/
noncomputable def inducedCatOObj (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    {h b n : LieSubalgebra ℂ g} {hhb : h ≤ b} (V : CatCB g hhb)
    (hV : MemCatO g h n (InducedModule g b V.obj)) : CatO g h n :=
  ⟨ModuleCat.of (UniversalEnvelopingAlgebra ℂ g) (InducedModule g b V.obj), hV⟩

/-- Question 2: preservation of `Ext^i` groups by `U(g) ⊗_{U(b)} - : C(b) → O` for all `i ≥ i₀`. -/
def PreservesExtFrom (g : Type u) [LieRing g] [LieAlgebra ℂ g]
    {h b n : LieSubalgebra ℂ g} (hhb : h ≤ b) (i₀ : ℕ) : Prop :=
  ∀ [Abelian (CatCB g hhb)] [HasExt.{u + 1} (CatCB g hhb)]
    [(catCBIncl g hhb).Additive]
    [Limits.PreservesFiniteLimits (catCBIncl g hhb)]
    [Limits.PreservesFiniteColimits (catCBIncl g hhb)]
    [Abelian (CatO g h n)] [HasExt.{u + 1} (CatO g h n)]
    [(catOIncl g h n).Additive]
    [Limits.PreservesFiniteLimits (catOIncl g h n)]
    [Limits.PreservesFiniteColimits (catOIncl g h n)]
    (hInd : ∀ V : CatCB g hhb, MemCatO g h n (InducedModule g b V.obj))
    (i : ℕ), i₀ ≤ i →
    ∀ (M N : CatCB g hhb),
      Nonempty
        (CategoryTheory.Abelian.Ext.{u + 1} M N i ≃+
          CategoryTheory.Abelian.Ext.{u + 1}
            (inducedCatOObj g M (hInd M)) (inducedCatOObj g N (hInd N)) i)

theorem main :
    (∀ (g : Type u) [LieRing g] [LieAlgebra ℂ g] [Nontrivial g] [FiniteDimensional ℂ g],
      LieAlgebra.HasTrivialRadical ℂ g →
      ∀ (h b n : LieSubalgebra ℂ g) (hc : IsCartanBorelNilrad h b n),
        IsInductionDense g hc.2.1 hc.2.2.2.1) ∨
    (∀ (g : Type u) [LieRing g] [LieAlgebra ℂ g] [Nontrivial g] [FiniteDimensional ℂ g],
      LieAlgebra.HasTrivialRadical ℂ g →
      ∀ (h b n : LieSubalgebra ℂ g) (hc : IsCartanBorelNilrad h b n),
        PreservesExtFrom g (n := n) hc.2.1 2) := by
  sorry

end OMA.S_mo_251975
