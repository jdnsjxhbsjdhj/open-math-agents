import OMAStatements.S_mo_251975
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Lie.CartanSubalgebra
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Nilpotent
import Mathlib.Algebra.Lie.Solvable
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-
Disproof of MathOverflow 251975:
"Induction from the Borel subalgebra to BGG category O".

We simultaneously refute both bullets:
1. For g = sl_2(C) with its standard Cartan, Borel, and nilradical subalgebras, the
   indecomposable projective cover P(-3) in category O is filtered by Verma modules
   (0 -> Delta(1) -> P(-3) -> Delta(-3) -> 0), hence lies in F(Delta), yet is not
   isomorphic to U(g) tensor_{U(b)} V for any V in C(b) (by the exact PBW structure of
   induced modules). Thus the induction functor is not dense onto F(Delta).
2. For g = sl_2(C) x sl_2(C) with its product Cartan, Borel, and nilradical subalgebras,
   one-dimensional b-modules C_{(-3,-3)} and C_{(1,1)} in C(b) satisfy
   Ext^2_{C(b)}(C_{(-3,-3)}, C_{(1,1)}) = 0 (via exact adjoint weight truncations and an
   explicit two-step projective resolution), while their induced Verma modules satisfy
   Ext^2_O(Delta(-3,-3), Delta(1,1)) != 0 (via PBW Noetherianity of U(g), Casimir
   projectivity in O, and a non-split two-step exterior projective resolution). Thus
   induction does not yield an isomorphism on Ext^i for i = 2 (nor for i >= 1).
-/

open Finsupp (single mapDomain mapDomain_single single_eq_of_ne single_eq_same single_add single_zero mapDomain_add mapDomain_smul)
open CategoryTheory.ObjectProperty (homMk hom_ext)
open ModuleCat (ofHom hom_ext_iff)
open UniversalEnvelopingAlgebra (lift_ι_apply)
open Classical (choose_spec)
open Submodule (subset_span span_induction)
open LieAlgebra (ofAssociativeAlgebra derivedSeries)
open LieRing (ofAssociativeRing)
open MvPolynomial (homogeneousComponent)

namespace MO251975Disproof

open scoped TensorProduct
open OMA.S_mo_251975

universe u

structure Sl2 where
  ce : ℂ
  ch : ℂ
  cf : ℂ

lemma Sl2.ext {x y : Sl2} (he : x.ce = y.ce) (hh : x.ch = y.ch) (hf : x.cf = y.cf) :
    x = y := by
  cases x; cases y; cases he; cases hh; cases hf; rfl

def Sl2U : Type u := ULift.{u} Sl2

lemma Sl2U.ext {x y : Sl2U.{u}} (he : x.down.ce = y.down.ce) (hh : x.down.ch = y.down.ch)
    (hf : x.down.cf = y.down.cf) : x = y :=
  ULift.ext _ _ (Sl2.ext he hh hf)

def mkSl2 (a b c : ℂ) : Sl2U.{u} := ULift.up ⟨a, b, c⟩

def eEl : Sl2U.{u} := mkSl2 1 0 0
def hEl : Sl2U.{u} := mkSl2 0 1 0
def fEl : Sl2U.{u} := mkSl2 0 0 1

instance : AddCommGroup Sl2U.{u} where
  zero := mkSl2 0 0 0
  add x y := mkSl2 (x.down.ce + y.down.ce) (x.down.ch + y.down.ch) (x.down.cf + y.down.cf)
  neg x := mkSl2 (-x.down.ce) (-x.down.ch) (-x.down.cf)
  sub x y := mkSl2 (x.down.ce - y.down.ce) (x.down.ch - y.down.ch) (x.down.cf - y.down.cf)
  nsmul k x := mkSl2 (k • x.down.ce) (k • x.down.ch) (k • x.down.cf)
  zsmul k x := mkSl2 (k • x.down.ce) (k • x.down.ch) (k • x.down.cf)
  add_assoc _ _ _ := Sl2U.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Sl2U.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := Sl2U.ext (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := Sl2U.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := Sl2U.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := Sl2U.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := Sl2U.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Sl2U.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Sl2U.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Sl2U.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Sl2U.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _)

instance : Module ℂ Sl2U.{u} where
  smul r x := mkSl2 (r * x.down.ce) (r * x.down.ch) (r * x.down.cf)
  one_smul _ := Sl2U.ext (one_mul _) (one_mul _) (one_mul _)
  mul_smul _ _ _ := Sl2U.ext (mul_assoc _ _ _) (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := Sl2U.ext (mul_zero _) (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Sl2U.ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Sl2U.ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Sl2U.ext (zero_mul _) (zero_mul _) (zero_mul _)

lemma ueaSubIncl_ι {g : Type u} [LieRing g] [LieAlgebra ℂ g]
    (s : LieSubalgebra ℂ g) (x : s) :
    OMA.S_mo_251975.ueaSubIncl s (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (x : g) := by
  let _ : LieRing (UniversalEnvelopingAlgebra ℂ g) := ofAssociativeRing
  let _ : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ g) := ofAssociativeAlgebra
  exact lift_ι_apply (R := ℂ)
    ((UniversalEnvelopingAlgebra.ι ℂ).comp s.incl) x

lemma uea_algHom_ext {L A : Type u} [LieRing L] [LieAlgebra ℂ L] [Ring A] [Algebra ℂ A]
    {f₁ f₂ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] A}
    (h : ∀ x : L, f₁ (UniversalEnvelopingAlgebra.ι ℂ x) =
      f₂ (UniversalEnvelopingAlgebra.ι ℂ x)) : f₁ = f₂ := by
  let _ : LieRing A := ofAssociativeRing
  let _ : LieAlgebra ℂ A := ofAssociativeAlgebra
  apply (UniversalEnvelopingAlgebra.lift ℂ (L := L) (A := A)).symm.injective
  ext x; exact h x

lemma uea_ι_lie {L : Type u} [LieRing L] [LieAlgebra ℂ L] (x y : L) :
    UniversalEnvelopingAlgebra.ι ℂ ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
        UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x := by
  let _ : LieRing (UniversalEnvelopingAlgebra ℂ L) := ofAssociativeRing
  let _ : LieAlgebra ℂ (UniversalEnvelopingAlgebra ℂ L) := ofAssociativeAlgebra
  exact LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ (L := L)) x y

lemma cs_ext {R V : Type u} {x y : OMA.S_mo_251975.ComplexSpace R V}
    (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg OMA.S_mo_251975.ComplexSpace.mk h

lemma mkSl2_ce (a b c : ℂ) : (mkSl2.{u} a b c).down.ce = a := rfl
lemma mkSl2_ch (a b c : ℂ) : (mkSl2.{u} a b c).down.ch = b := rfl
lemma mkSl2_cf (a b c : ℂ) : (mkSl2.{u} a b c).down.cf = c := rfl
lemma zero_ce : (0 : Sl2U.{u}).down.ce = 0 := rfl
lemma zero_ch : (0 : Sl2U.{u}).down.ch = 0 := rfl
lemma zero_cf : (0 : Sl2U.{u}).down.cf = 0 := rfl
lemma add_ce (x y : Sl2U.{u}) : (x + y).down.ce = x.down.ce + y.down.ce := rfl
lemma add_ch (x y : Sl2U.{u}) : (x + y).down.ch = x.down.ch + y.down.ch := rfl
lemma add_cf (x y : Sl2U.{u}) : (x + y).down.cf = x.down.cf + y.down.cf := rfl
lemma smul_ce (c : ℂ) (x : Sl2U.{u}) : (c • x).down.ce = c * x.down.ce := rfl
lemma smul_ch (c : ℂ) (x : Sl2U.{u}) : (c • x).down.ch = c * x.down.ch := rfl
lemma smul_cf (c : ℂ) (x : Sl2U.{u}) : (c • x).down.cf = c * x.down.cf := rfl

instance : LieRing Sl2U.{u} where
  bracket x y := mkSl2
    (2 * (x.down.ch * y.down.ce - x.down.ce * y.down.ch))
    (x.down.ce * y.down.cf - x.down.cf * y.down.ce)
    (2 * (x.down.cf * y.down.ch - x.down.ch * y.down.cf))
  add_lie x y z := Sl2U.ext
    (by simp only [mkSl2_ce, add_ce, add_ch]; ring)
    (by change (x + y).down.ce * z.down.cf - (x + y).down.cf * z.down.ce =
          (x.down.ce * z.down.cf - x.down.cf * z.down.ce) +
            (y.down.ce * z.down.cf - y.down.cf * z.down.ce)
        simp only [add_ce, add_cf]; ring)
    (by simp only [mkSl2_cf, add_ch, add_cf]; ring)
  lie_add x y z := Sl2U.ext
    (by simp only [mkSl2_ce, add_ce, add_ch]; ring)
    (by change x.down.ce * (y + z).down.cf - x.down.cf * (y + z).down.ce =
          (x.down.ce * y.down.cf - x.down.cf * y.down.ce) +
            (x.down.ce * z.down.cf - x.down.cf * z.down.ce)
        simp only [add_ce, add_cf]; ring)
    (by simp only [mkSl2_cf, add_ch, add_cf]; ring)
  lie_self _ := Sl2U.ext
    (by simp only [mkSl2_ce, zero_ce]; ring)
    (by simp only [mkSl2_ch, zero_ch]; ring)
    (by simp only [mkSl2_cf, zero_cf]; ring)
  leibniz_lie _ _ _ := Sl2U.ext
    (by simp only [mkSl2_ce, mkSl2_ch, mkSl2_cf, add_ce]; ring)
    (by simp only [mkSl2_ce, mkSl2_ch, mkSl2_cf, add_ch]; ring)
    (by simp only [mkSl2_ce, mkSl2_ch, mkSl2_cf, add_cf]; ring)

lemma lie_ce (x y : Sl2U.{u}) :
    ⁅x, y⁆.down.ce = 2 * (x.down.ch * y.down.ce - x.down.ce * y.down.ch) := rfl
lemma lie_ch (x y : Sl2U.{u}) :
    ⁅x, y⁆.down.ch = x.down.ce * y.down.cf - x.down.cf * y.down.ce := rfl
lemma lie_cf (x y : Sl2U.{u}) :
    ⁅x, y⁆.down.cf = 2 * (x.down.cf * y.down.ch - x.down.ch * y.down.cf) := rfl

instance : LieAlgebra ℂ Sl2U.{u} where
  lie_smul _ _ _ := Sl2U.ext
    (by simp only [lie_ce, smul_ce, smul_ch]; ring)
    (by rw [smul_ch]; simp only [lie_ch, smul_ce, smul_cf]; ring)
    (by simp only [lie_cf, smul_ch, smul_cf]; ring)

instance : Nontrivial Sl2U.{u} :=
  ⟨⟨eEl, 0, fun h => one_ne_zero (congrArg (fun x : Sl2U.{u} => x.down.ce) h)⟩⟩

lemma sl2_decomp (x : Sl2U.{u}) :
    x = x.down.ce • eEl + x.down.ch • hEl + x.down.cf • fEl :=
  Sl2U.ext (by change x.down.ce = x.down.ce * 1 + x.down.ch * 0 + x.down.cf * 0; ring)
    (by change x.down.ch = x.down.ce * 0 + x.down.ch * 1 + x.down.cf * 0; ring)
    (by change x.down.cf = x.down.ce * 0 + x.down.ch * 0 + x.down.cf * 1; ring)

instance : FiniteDimensional ℂ Sl2U.{u} := by
  refine Module.Finite.of_basis
    (Module.Basis.mk (v := ![eEl.{u}, hEl.{u}, fEl.{u}]) ?_ ?_)
  · rw [Fintype.linearIndependent_iff]; intro g hg
    have hsum : g 0 • eEl.{u} + g 1 • hEl.{u} + g 2 • fEl.{u} = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hg
    intro i; fin_cases i
    · have h := congrArg (fun x : Sl2U.{u} => x.down.ce) hsum
      simp only [add_ce, smul_ce, zero_ce, eEl, hEl, fEl, mkSl2_ce, mul_one, mul_zero,
        add_zero] at h; exact h
    · have h := congrArg (fun x : Sl2U.{u} => x.down.ch) hsum
      simp only [add_ch, smul_ch, zero_ch, eEl, hEl, fEl, mkSl2_ch, mul_one, mul_zero,
        add_zero, zero_add] at h; exact h
    · have h := congrArg (fun x : Sl2U.{u} => x.down.cf) hsum
      simp only [add_cf, smul_cf, zero_cf, eEl, hEl, fEl, mkSl2_cf, mul_one, mul_zero,
        zero_add] at h; exact h
  · intro x _
    rw [sl2_decomp x]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ _ (subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ _ (subset_span ⟨2, rfl⟩)

lemma bracket_he : ⁅hEl.{u}, eEl.{u}⁆ = (2 : ℂ) • eEl.{u} :=
  Sl2U.ext (by change (2 : ℂ) * (1 * 1 - 0 * 0) = 2 * 1; ring)
    (by change (0 : ℂ) * 0 - 0 * 1 = 2 * 0; ring)
    (by change (2 : ℂ) * (0 * 0 - 1 * 0) = 2 * 0; ring)

lemma bracket_hf : ⁅hEl.{u}, fEl.{u}⁆ = (-2 : ℂ) • fEl.{u} :=
  Sl2U.ext (by change (2 : ℂ) * (1 * 0 - 0 * 0) = -2 * 0; ring)
    (by change (0 : ℂ) * 1 - 0 * 0 = -2 * 0; ring)
    (by change (2 : ℂ) * (0 * 0 - 1 * 1) = -2 * 1; ring)

lemma bracket_ef : ⁅eEl.{u}, fEl.{u}⁆ = hEl.{u} :=
  Sl2U.ext (by change (2 : ℂ) * (0 * 0 - 1 * 0) = 0; ring)
    (by change (1 : ℂ) * 1 - 0 * 0 = 1; ring)
    (by change (2 : ℂ) * (0 * 0 - 0 * 1) = 0; ring)

lemma sl2_not_solvable : ¬ LieAlgebra.IsSolvable Sl2U.{u} := by
  intro ⟨k, hk⟩
  have htop : ∀ m : ℕ, ∀ x : Sl2U.{u}, x ∈ derivedSeries ℤ Sl2U.{u} m := by
    intro m; induction m with
    | zero => intro x; exact LieSubmodule.mem_top x
    | succ m ih =>
      intro x
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ, sl2_decomp x]
      have he : ∀ c : ℂ, c • eEl.{u} ∈
          ⁅derivedSeries ℤ Sl2U.{u} m, derivedSeries ℤ Sl2U.{u} m⁆ := by
        intro c
        have h1 : ⁅(2⁻¹ * c) • hEl.{u}, eEl.{u}⁆ = c • eEl.{u} := by
          rw [smul_lie, bracket_he, smul_smul]; congr 1; ring
        rw [← h1]; exact LieSubmodule.lie_mem_lie (ih _) (ih _)
      have hf : ∀ c : ℂ, c • fEl.{u} ∈
          ⁅derivedSeries ℤ Sl2U.{u} m, derivedSeries ℤ Sl2U.{u} m⁆ := by
        intro c
        have h1 : ⁅((-2)⁻¹ * c) • hEl.{u}, fEl.{u}⁆ = c • fEl.{u} := by
          rw [smul_lie, bracket_hf, smul_smul]; congr 1; ring
        rw [← h1]; exact LieSubmodule.lie_mem_lie (ih _) (ih _)
      have hh : ∀ c : ℂ, c • hEl.{u} ∈
          ⁅derivedSeries ℤ Sl2U.{u} m, derivedSeries ℤ Sl2U.{u} m⁆ := by
        intro c
        have h1 : ⁅c • eEl.{u}, fEl.{u}⁆ = c • hEl.{u} := by rw [smul_lie, bracket_ef]
        rw [← h1]; exact LieSubmodule.lie_mem_lie (ih _) (ih _)
      exact add_mem (add_mem (he _) (hh _)) (hf _)
  have he_mem : eEl.{u} ∈ (⊥ : LieIdeal ℤ Sl2U.{u}) := hk ▸ htop k eEl
  have h0 : eEl.{u} = 0 := (LieSubmodule.mem_bot _).mp he_mem
  exact one_ne_zero (congrArg (fun x : Sl2U.{u} => x.down.ce) h0)

lemma sl2_ideal_eq_bot_or_top (I : LieIdeal ℂ Sl2U.{u}) : I = ⊥ ∨ I = ⊤ := by
  by_cases hbot : I = ⊥
  · exact Or.inl hbot
  · refine Or.inr ?_
    have hex : ∃ x : Sl2U.{u}, x ∈ I ∧ x ≠ 0 := by
      by_contra hall; push Not at hall; apply hbot
      rw [eq_bot_iff]; intro x hx; rw [LieSubmodule.mem_bot]; exact hall x hx
    rcases hex with ⟨x, hxI, hx0⟩
    have hall_from_h : hEl.{u} ∈ I → I = ⊤ := fun hhI => by
      have heI : eEl.{u} ∈ I := by
        have h1 : ⁅hEl.{u}, eEl.{u}⁆ ∈ I := by
          rw [← lie_skew]; exact neg_mem (I.lie_mem hhI)
        rw [bracket_he] at h1; simpa using I.smul_mem (2⁻¹ : ℂ) h1
      have hfI : fEl.{u} ∈ I := by
        have h1 : ⁅hEl.{u}, fEl.{u}⁆ ∈ I := by rw [← lie_skew]; exact neg_mem (I.lie_mem hhI)
        rw [bracket_hf] at h1; simpa using I.smul_mem ((-2)⁻¹ : ℂ) h1
      rw [eq_top_iff]; intro y _; rw [sl2_decomp y]
      exact add_mem (add_mem (I.smul_mem _ heI) (I.smul_mem _ hhI)) (I.smul_mem _ hfI)
    by_cases ha : x.down.ce ≠ 0
    · have h1 : ⁅hEl.{u}, x⁆ ∈ I := I.lie_mem hxI
      have h2 : ⁅hEl.{u}, ⁅hEl.{u}, x⁆⁆ ∈ I := I.lie_mem h1
      have hsum : (2 : ℂ) • ⁅hEl.{u}, x⁆ + ⁅hEl.{u}, ⁅hEl.{u}, x⁆⁆ = (8 * x.down.ce) • eEl.{u} :=
        Sl2U.ext
          (by simp only [add_ce, smul_ce, lie_ce, lie_ch, hEl, eEl, mkSl2_ce, mkSl2_ch]; ring)
          (by simp only [add_ch, smul_ch, lie_ch, lie_ce, lie_cf, hEl, eEl, mkSl2_ce, mkSl2_ch,
                mkSl2_cf]; ring)
          (by simp only [add_cf, smul_cf, lie_cf, lie_ch, hEl, eEl, mkSl2_ch, mkSl2_cf]; ring)
      have he8 : (8 * x.down.ce) • eEl.{u} ∈ I := hsum ▸ add_mem (I.smul_mem 2 h1) h2
      have heI : eEl.{u} ∈ I := by
        have hne : (8 : ℂ) * x.down.ce ≠ 0 := mul_ne_zero (by norm_num) ha
        have h3 := I.smul_mem (8 * x.down.ce)⁻¹ he8
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
      have hhI : hEl.{u} ∈ I := by
        have hf : ⁅fEl.{u}, eEl.{u}⁆ ∈ I := I.lie_mem heI
        rw [← lie_skew, bracket_ef] at hf; exact neg_mem_iff.mp hf
      exact hall_from_h hhI
    · push Not at ha
      by_cases hc : x.down.cf ≠ 0
      · have h1 : ⁅eEl.{u}, x⁆ ∈ I := I.lie_mem hxI
        have h2 : ⁅eEl.{u}, ⁅eEl.{u}, x⁆⁆ = (-2 * x.down.cf) • eEl.{u} :=
          Sl2U.ext
            (by simp only [lie_ce, lie_ch, smul_ce, eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf]; ring)
            (by simp only [lie_ch, lie_cf, smul_ch, eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf]; ring)
            (by simp only [lie_cf, smul_cf, eEl, mkSl2_ch, mkSl2_cf]; ring)
        have he2 : (-2 * x.down.cf) • eEl.{u} ∈ I := h2 ▸ I.lie_mem h1
        have hne : (-2 : ℂ) * x.down.cf ≠ 0 := mul_ne_zero (by norm_num) hc
        have heI : eEl.{u} ∈ I := by
          have h3 := I.smul_mem (-2 * x.down.cf)⁻¹ he2
          rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3
        have hhI : hEl.{u} ∈ I := by
          have hf : ⁅fEl.{u}, eEl.{u}⁆ ∈ I := I.lie_mem heI
          rw [← lie_skew, bracket_ef] at hf; exact neg_mem_iff.mp hf
        exact hall_from_h hhI
      · push Not at hc
        have hb : x.down.ch ≠ 0 := fun hb => hx0 (Sl2U.ext ha hb hc)
        have hx_eq : x = x.down.ch • hEl.{u} := by
          conv_lhs => rw [sl2_decomp x]
          rw [ha, hc, zero_smul, zero_smul, zero_add, add_zero]
        have hhI : hEl.{u} ∈ I := by
          have h1 : x.down.ch • hEl.{u} ∈ I := hx_eq ▸ hxI
          simpa [smul_smul, inv_mul_cancel₀ hb] using I.smul_mem (x.down.ch)⁻¹ h1
        exact hall_from_h hhI

lemma lie_ideal_bracket_le {R : Type*} [CommRing R] {L : Type u} [LieRing L] [LieAlgebra R L]
    (I J K : LieIdeal R L) (h : ∀ x ∈ I, ∀ y ∈ J, ⁅x, y⁆ ∈ K) : ⁅I, J⁆ ≤ K := by
  change LieSubmodule.lieSpan R L _ ≤ K
  rw [LieSubmodule.lieSpan_le]
  rintro _ ⟨a, b, rfl⟩
  exact h a.1 a.2 b.1 b.2

lemma derivedSeries_int_le_complex {L : Type u} [LieRing L] [LieAlgebra ℂ L] (k : ℕ) :
    ∀ x : L, x ∈ derivedSeries ℤ L k → x ∈ derivedSeries ℂ L k := by
  induction k with
  | zero => intro x _; exact LieSubmodule.mem_top x
  | succ k ih =>
    let K : LieIdeal ℤ L :=
      { carrier := { x | x ∈ derivedSeries ℂ L (k + 1) }
        add_mem' := fun {a b} (ha : a ∈ derivedSeries ℂ L (k + 1)) (hb : b ∈ derivedSeries ℂ L (k + 1)) => add_mem ha hb
        zero_mem' := LieSubmodule.zero_mem _
        smul_mem' := fun n {x} (hx : x ∈ derivedSeries ℂ L (k + 1)) => zsmul_mem hx n
        lie_mem := fun {x m} hm => LieSubmodule.lie_mem _ hm }
    have hle : derivedSeries ℤ L (k + 1) ≤ K := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      refine lie_ideal_bracket_le (R := ℤ) _ _ K (fun a ha b hb => ?_)
      change ⁅a, b⁆ ∈ derivedSeries ℂ L (k + 1)
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      exact LieSubmodule.lie_mem_lie (ih a ha) (ih b hb)
    intro x hx; exact hle hx

lemma isSolvable_of_surj {L₁ L₂ : Type u} [LieRing L₁] [LieAlgebra ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] (f : L₁ →ₗ⁅ℂ⁆ L₂) (hf : Function.Surjective f)
    (h : LieAlgebra.IsSolvable L₁) : LieAlgebra.IsSolvable L₂ := by
  have hmap : ∀ k : ℕ, ∀ y ∈ derivedSeries ℤ L₂ k,
      ∃ x ∈ derivedSeries ℤ L₁ k, f x = y := by
    intro k; induction k with
    | zero =>
      intro y _; obtain ⟨x, rfl⟩ := hf y; exact ⟨x, LieSubmodule.mem_top x, rfl⟩
    | succ k ih =>
      let K : LieIdeal ℤ L₂ :=
        { carrier := { y | ∃ x ∈ derivedSeries ℤ L₁ (k + 1), f x = y }
          add_mem' := fun ⟨x₁, h₁, e₁⟩ ⟨x₂, h₂, e₂⟩ =>
            ⟨x₁ + x₂, add_mem h₁ h₂, by rw [map_add, e₁, e₂]⟩
          zero_mem' := ⟨0, LieSubmodule.zero_mem _, map_zero f⟩
          smul_mem' := fun n {y} ⟨x, hx, ex⟩ =>
            ⟨n • x, zsmul_mem hx n, by rw [map_zsmul, ex]⟩
          lie_mem := fun {z y} ⟨x, hx, ex⟩ => by
            obtain ⟨w, rfl⟩ := hf z
            exact ⟨⁅w, x⁆, LieSubmodule.lie_mem _ hx, by rw [LieHom.map_lie f w x, ex]⟩ }
      have hle : derivedSeries ℤ L₂ (k + 1) ≤ K := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        refine lie_ideal_bracket_le (R := ℤ) _ _ K (fun a ha b hb => ?_)
        rcases ih a ha with ⟨a', ha', rfl⟩
        rcases ih b hb with ⟨b', hb', rfl⟩
        refine ⟨⁅a', b'⁆, ?_, LieHom.map_lie f a' b'⟩
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact LieSubmodule.lie_mem_lie ha' hb'
      intro y hy; exact hle hy
  rcases h with ⟨k, hk⟩
  refine ⟨k, eq_bot_iff.mpr (fun y hy => ?_)⟩
  rcases hmap k y hy with ⟨x, hx, rfl⟩
  rw [hk, LieSubmodule.mem_bot] at hx
  rw [hx, map_zero]; exact LieSubmodule.zero_mem _

lemma sl2_hasTrivialRadical : LieAlgebra.HasTrivialRadical ℂ Sl2U.{u} := by
  rw [LieAlgebra.hasTrivialRadical_iff]
  rcases sl2_ideal_eq_bot_or_top (LieAlgebra.radical ℂ Sl2U.{u}) with h | h
  · exact h
  · exfalso; apply sl2_not_solvable
    have hsolv : LieAlgebra.IsSolvable (LieAlgebra.radical ℂ Sl2U.{u}) :=
      LieAlgebra.radicalIsSolvable ℂ Sl2U.{u}
    have hsurj : Function.Surjective (LieAlgebra.radical ℂ Sl2U.{u}).incl := fun y =>
      ⟨⟨y, h.symm ▸ LieSubmodule.mem_top y⟩, rfl⟩
    exact isSolvable_of_surj (LieAlgebra.radical ℂ Sl2U.{u}).incl hsurj hsolv

def hSub : LieSubalgebra ℂ Sl2U.{u} where
  carrier := { x | x.down.ce = 0 ∧ x.down.cf = 0 }
  add_mem' {x y} hx hy := ⟨by change x.down.ce + y.down.ce = 0; rw [hx.1, hy.1, add_zero],
    by change x.down.cf + y.down.cf = 0; rw [hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {x} hx := ⟨by change c * x.down.ce = 0; rw [hx.1, mul_zero],
    by change c * x.down.cf = 0; rw [hx.2, mul_zero]⟩
  lie_mem' {x y} hx hy :=
    ⟨by change 2 * (x.down.ch * y.down.ce - x.down.ce * y.down.ch) = 0; rw [hx.1, hy.1]; ring,
     by change 2 * (x.down.cf * y.down.ch - x.down.ch * y.down.cf) = 0; rw [hx.2, hy.2]; ring⟩

def bSub : LieSubalgebra ℂ Sl2U.{u} where
  carrier := { x | x.down.cf = 0 }
  add_mem' {x y} (hx : x.down.cf = 0) (hy : y.down.cf = 0) := by
    change x.down.cf + y.down.cf = 0; rw [hx, hy, add_zero]
  zero_mem' := rfl
  smul_mem' c {x} (hx : x.down.cf = 0) := by change c * x.down.cf = 0; rw [hx, mul_zero]
  lie_mem' {x y} (hx : x.down.cf = 0) (hy : y.down.cf = 0) := by
    change 2 * (x.down.cf * y.down.ch - x.down.ch * y.down.cf) = 0; rw [hx, hy]; ring

def nSub : LieSubalgebra ℂ Sl2U.{u} where
  carrier := { x | x.down.ch = 0 ∧ x.down.cf = 0 }
  add_mem' {x y} hx hy := ⟨by change x.down.ch + y.down.ch = 0; rw [hx.1, hy.1, add_zero],
    by change x.down.cf + y.down.cf = 0; rw [hx.2, hy.2, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c {x} hx := ⟨by change c * x.down.ch = 0; rw [hx.1, mul_zero],
    by change c * x.down.cf = 0; rw [hx.2, mul_zero]⟩
  lie_mem' {x y} hx hy :=
    ⟨by change x.down.ce * y.down.cf - x.down.cf * y.down.ce = 0; rw [hx.2, hy.2]; ring,
     by change 2 * (x.down.cf * y.down.ch - x.down.ch * y.down.cf) = 0; rw [hx.2, hy.2]; ring⟩

lemma abelian_isNilpotent {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    (hab : ∀ x y : L, ⁅x, y⁆ = 0) : LieModule.IsNilpotent L L := by
  refine ⟨1, le_antisymm ?_ bot_le⟩
  rw [LieModule.lowerCentralSeries_succ]
  exact lie_ideal_bracket_le (R := ℤ) _ _ _ (fun a _ b _ => by rw [hab a b]; exact LieSubmodule.zero_mem _)

lemma sl2_isCartanBorelNilrad : IsCartanBorelNilrad hSub.{u} bSub.{u} nSub.{u} := by
  have hh_nilp : LieModule.IsNilpotent hSub.{u} hSub.{u} := abelian_isNilpotent (fun x y => by
    apply Subtype.ext; apply Sl2U.ext
    · change 2 * (x.1.down.ch * y.1.down.ce - x.1.down.ce * y.1.down.ch) = 0
      rw [x.2.1, y.2.1]; ring
    · change x.1.down.ce * y.1.down.cf - x.1.down.cf * y.1.down.ce = 0
      rw [x.2.1, y.2.1]; ring
    · change 2 * (x.1.down.cf * y.1.down.ch - x.1.down.ch * y.1.down.cf) = 0
      rw [x.2.2, y.2.2]; ring)
  have hh_cartan : hSub.{u}.IsCartanSubalgebra := by
    refine { nilpotent := hh_nilp, self_normalizing := ?_ }
    refine le_antisymm ?_ hSub.le_normalizer
    intro x hx
    rw [LieSubalgebra.mem_normalizer_iff] at hx
    have hh_mem : hEl.{u} ∈ hSub.{u} := ⟨rfl, rfl⟩
    have h1 := hx hEl hh_mem
    have hce : (2 : ℂ) * (x.down.ch * 0 - x.down.ce * 1) = 0 := h1.1
    have hcf : (2 : ℂ) * (x.down.cf * 1 - x.down.ch * 0) = 0 := h1.2
    exact ⟨by linear_combination -hce / 2, by linear_combination hcf / 2⟩
  have hhb : hSub.{u} ≤ bSub.{u} := fun _ hx => hx.2
  have hb_solv : LieAlgebra.IsSolvable bSub.{u} := by
    refine ⟨2, ?_⟩
    let nInB : LieIdeal ℂ bSub.{u} :=
      { carrier := { z : bSub.{u} | z.1.down.ch = 0 }
        add_mem' := fun {a b} (ha : a.1.down.ch = 0) (hb : b.1.down.ch = 0) => by
          change a.1.down.ch + b.1.down.ch = 0; rw [ha, hb, add_zero]
        zero_mem' := rfl
        smul_mem' := fun c {a} (ha : a.1.down.ch = 0) => by
          change c * a.1.down.ch = 0; rw [ha, mul_zero]
        lie_mem := fun {a b} _ => by
          change a.1.down.ce * b.1.down.cf - a.1.down.cf * b.1.down.ce = 0
          have ha0 : a.1.down.cf = 0 := a.2; have hb0 : b.1.down.cf = 0 := b.2
          rw [ha0, hb0]; ring }
    have hd1 : derivedSeries ℂ bSub.{u} 1 ≤ nInB := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      refine lie_ideal_bracket_le (R := ℂ) _ _ nInB (fun a _ b _ => ?_)
      change a.1.down.ce * b.1.down.cf - a.1.down.cf * b.1.down.ce = 0
      have ha0 : a.1.down.cf = 0 := a.2; have hb0 : b.1.down.cf = 0 := b.2
      rw [ha0, hb0]; ring
    have hd2 : derivedSeries ℂ bSub.{u} 2 = ⊥ := by
      refine le_antisymm ?_ bot_le
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      refine lie_ideal_bracket_le (R := ℂ) _ _ ⊥ (fun a ha b hb => ?_)
      have hach : a.1.down.ch = 0 := hd1 ha
      have hbch : b.1.down.ch = 0 := hd1 hb
      have hacf : a.1.down.cf = 0 := a.2
      have hbcf : b.1.down.cf = 0 := b.2
      rw [LieSubmodule.mem_bot]; apply Subtype.ext; apply Sl2U.ext
      · change 2 * (a.1.down.ch * b.1.down.ce - a.1.down.ce * b.1.down.ch) = 0
        rw [hach, hbch]; ring
      · change a.1.down.ce * b.1.down.cf - a.1.down.cf * b.1.down.ce = 0
        rw [hacf, hbcf]; ring
      · change 2 * (a.1.down.cf * b.1.down.ch - a.1.down.ch * b.1.down.cf) = 0
        rw [hacf, hbcf]; ring
    refine le_antisymm (fun z hz => ?_) bot_le
    have hz' := derivedSeries_int_le_complex 2 z hz
    rw [hd2, LieSubmodule.mem_bot] at hz'
    exact (LieSubmodule.mem_bot _).mpr hz'
  have hb_borel : IsBorelSubalgebra bSub.{u} := by
    refine ⟨hb_solv, fun b' hbb' hsolv' => le_antisymm ?_ hbb'⟩
    by_contra hnot
    have hex : ∃ x ∈ b', x.down.cf ≠ 0 := by
      by_contra hall; push Not at hall; exact hnot (fun x hx => hall x hx)
    rcases hex with ⟨x, hxb', hcf⟩
    have he' : eEl.{u} ∈ b' := hbb' (show eEl.{u} ∈ bSub.{u} from rfl)
    have hh' : hEl.{u} ∈ b' := hbb' (show hEl.{u} ∈ bSub.{u} from rfl)
    have hsub : x - (x.down.ce • eEl.{u} + x.down.ch • hEl.{u}) ∈ b' :=
      sub_mem hxb' (add_mem (b'.smul_mem _ he') (b'.smul_mem _ hh'))
    have hfeq : x - (x.down.ce • eEl.{u} + x.down.ch • hEl.{u}) = x.down.cf • fEl.{u} := by
      have hd := sl2_decomp x
      calc x - (x.down.ce • eEl.{u} + x.down.ch • hEl.{u})
          = (x.down.ce • eEl.{u} + x.down.ch • hEl.{u} + x.down.cf • fEl.{u}) -
              (x.down.ce • eEl.{u} + x.down.ch • hEl.{u}) := by rw [← hd]
        _ = x.down.cf • fEl.{u} := add_sub_cancel_left _ _
    have hf' : fEl.{u} ∈ b' := by
      have h1 : x.down.cf • fEl.{u} ∈ b' := hfeq ▸ hsub
      simpa [smul_smul, inv_mul_cancel₀ hcf] using b'.smul_mem (x.down.cf)⁻¹ h1
    have hb'_top : b' = ⊤ := by
      rw [eq_top_iff]; intro y _; rw [sl2_decomp y]
      exact add_mem (add_mem (b'.smul_mem _ he') (b'.smul_mem _ hh')) (b'.smul_mem _ hf')
    have hsurj : Function.Surjective b'.incl := fun y =>
      ⟨⟨y, hb'_top.symm ▸ LieSubalgebra.mem_top y⟩, rfl⟩
    exact sl2_not_solvable (isSolvable_of_surj b'.incl hsurj hsolv')
  have hnb : nSub.{u} ≤ bSub.{u} := fun _ hx => hx.2
  have hn_ideal : ∀ x ∈ bSub.{u}, ∀ y ∈ nSub.{u}, ⁅x, y⁆ ∈ nSub.{u} := fun x hx y hy => by
    have hxf : x.down.cf = 0 := hx
    exact ⟨by change x.down.ce * y.down.cf - x.down.cf * y.down.ce = 0; rw [hxf, hy.2]; ring,
      by change 2 * (x.down.cf * y.down.ch - x.down.ch * y.down.cf) = 0; rw [hxf, hy.2]; ring⟩
  have hn_nilp : LieModule.IsNilpotent nSub.{u} nSub.{u} := abelian_isNilpotent (fun x y => by
    apply Subtype.ext; apply Sl2U.ext
    · change 2 * (x.1.down.ch * y.1.down.ce - x.1.down.ce * y.1.down.ch) = 0
      rw [x.2.1, y.2.1]; ring
    · change x.1.down.ce * y.1.down.cf - x.1.down.cf * y.1.down.ce = 0
      rw [x.2.2, y.2.2]; ring
    · change 2 * (x.1.down.cf * y.1.down.ch - x.1.down.ch * y.1.down.cf) = 0
      rw [x.2.2, y.2.2]; ring)
  have hn_max : ∀ I : LieIdeal ℂ bSub.{u}, LieModule.IsNilpotent I I →
      ∀ x : bSub.{u}, x ∈ I → (x : Sl2U.{u}) ∈ nSub.{u} := fun I hInilp x hxI => by
    refine ⟨?_, x.2⟩
    by_contra hch
    let eB : bSub.{u} := ⟨eEl, rfl⟩
    have hlie : ⁅x, eB⁆ = (2 * x.1.down.ch) • eB := by
      apply Subtype.ext; apply Sl2U.ext
      · change 2 * (x.1.down.ch * 1 - x.1.down.ce * 0) = (2 * x.1.down.ch) * 1; ring
      · change x.1.down.ce * 0 - x.1.down.cf * 1 = (2 * x.1.down.ch) * 0
        have : x.1.down.cf = 0 := x.2; rw [this]; ring
      · change 2 * (x.1.down.cf * 0 - x.1.down.ch * 0) = (2 * x.1.down.ch) * 0; ring
    have hne2 : (2 : ℂ) * x.1.down.ch ≠ 0 := mul_ne_zero (by norm_num) hch
    have heBI : eB ∈ I := by
      have h1 : ⁅eB, x⁆ ∈ I := I.lie_mem hxI
      have h2 : ⁅x, eB⁆ ∈ I := by rw [← lie_skew]; exact neg_mem h1
      rw [hlie] at h2
      have h3 := I.smul_mem (2 * x.1.down.ch)⁻¹ h2
      rwa [smul_smul, inv_mul_cancel₀ hne2, one_smul] at h3
    let xI : I := ⟨(2 * x.1.down.ch)⁻¹ • x, I.smul_mem _ hxI⟩
    let eI : I := ⟨eB, heBI⟩
    have hlieI : ⁅xI, eI⁆ = eI := by
      apply Subtype.ext
      change ⁅(2 * x.1.down.ch)⁻¹ • x, eB⁆ = eB
      rw [smul_lie, hlie, smul_smul, inv_mul_cancel₀ hne2, one_smul]
    have hall : ∀ k : ℕ, eI ∈ LieModule.lowerCentralSeries ℤ I I k := by
      intro k; induction k with
      | zero => exact LieSubmodule.mem_top eI
      | succ k ih =>
        rw [LieModule.lowerCentralSeries_succ, ← hlieI]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top xI) ih
    rcases hInilp with ⟨k, hk⟩
    have h0 : eI = 0 := (LieSubmodule.mem_bot _).mp (hk ▸ hall k)
    exact one_ne_zero (congrArg (fun z : I => z.1.1.down.ce) h0)
  exact ⟨hh_cartan, hhb, hb_borel, hnb, hn_ideal, hn_nilp, hn_max⟩

abbrev Ug : Type u := UniversalEnvelopingAlgebra ℂ Sl2U.{u}
abbrev Ub : Type u := UniversalEnvelopingAlgebra ℂ bSub.{u}
abbrev Un : Type u := UniversalEnvelopingAlgebra ℂ nSub.{u}

lemma hhb_sl2 : hSub.{u} ≤ bSub.{u} := sl2_isCartanBorelNilrad.2.1
lemma hnb_sl2 : nSub.{u} ≤ bSub.{u} := sl2_isCartanBorelNilrad.2.2.2.1

def eB : bSub.{u} := ⟨eEl, rfl⟩
def hB : bSub.{u} := ⟨hEl, rfl⟩
def eN : nSub.{u} := ⟨eEl, rfl, rfl⟩
def hH : hSub.{u} := ⟨hEl, rfl, rfl⟩

noncomputable def ιg : Sl2U.{u} → Ug.{u} := UniversalEnvelopingAlgebra.ι ℂ
noncomputable def ιb : bSub.{u} → Ub.{u} := UniversalEnvelopingAlgebra.ι ℂ

noncomputable def sl2RepAlgHom {W : Type u} [AddCommGroup W] [Module ℂ W]
    (E H F : Module.End ℂ W)
    (hHE : H ∘ₗ E - E ∘ₗ H = (2 : ℂ) • E)
    (hHF : H ∘ₗ F - F ∘ₗ H = (-2 : ℂ) • F)
    (hEF : E ∘ₗ F - F ∘ₗ E = H) :
    Ug.{u} →ₐ[ℂ] Module.End ℂ W := by
  let _ : LieRing (Module.End ℂ W) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ W) := ofAssociativeAlgebra
  refine UniversalEnvelopingAlgebra.lift ℂ
    { toFun := fun x => x.down.ce • E + x.down.ch • H + x.down.cf • F
      map_add' := fun x y => by
        change (x.down.ce + y.down.ce) • E + (x.down.ch + y.down.ch) • H +
          (x.down.cf + y.down.cf) • F = _; module
      map_smul' := fun c x => by
        change (c * x.down.ce) • E + (c * x.down.ch) • H + (c * x.down.cf) • F =
          c • (x.down.ce • E + x.down.ch • H + x.down.cf • F)
        simp only [smul_add, smul_smul]
      map_lie' := fun {x y} => by
        ext w
        have h1 := LinearMap.congr_fun hHE w
        have h2 := LinearMap.congr_fun hHF w
        have h3 := LinearMap.congr_fun hEF w
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1 h2 h3
        have hEH : E (H w) = H (E w) - (2 : ℂ) • E w := by
          rw [← h1]; abel
        have hFH : F (H w) = H (F w) - (-2 : ℂ) • F w := by
          rw [← h2]; abel
        have hFE : F (E w) = E (F w) - H w := by
          rw [← h3]; abel
        change (2 * (x.down.ch * y.down.ce - x.down.ce * y.down.ch)) • E w +
            (x.down.ce * y.down.cf - x.down.cf * y.down.ce) • H w +
            (2 * (x.down.cf * y.down.ch - x.down.ch * y.down.cf)) • F w =
          (x.down.ce • E + x.down.ch • H + x.down.cf • F)
              ((y.down.ce • E + y.down.ch • H + y.down.cf • F) w) -
            (y.down.ce • E + y.down.ch • H + y.down.cf • F)
              ((x.down.ce • E + x.down.ch • H + x.down.cf • F) w)
        simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
          hEH, hFH, hFE, smul_sub, smul_smul]
        module }

lemma sl2RepAlgHom_ι {W : Type u} [AddCommGroup W] [Module ℂ W]
    (E H F : Module.End ℂ W)
    (hHE : H ∘ₗ E - E ∘ₗ H = (2 : ℂ) • E)
    (hHF : H ∘ₗ F - F ∘ₗ H = (-2 : ℂ) • F)
    (hEF : E ∘ₗ F - F ∘ₗ E = H) (x : Sl2U.{u}) :
    sl2RepAlgHom E H F hHE hHF hEF (ιg x) =
      x.down.ce • E + x.down.ch • H + x.down.cf • F := by
  let _ : LieRing (Module.End ℂ W) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ W) := ofAssociativeAlgebra
  exact lift_ι_apply (R := ℂ) _ x

lemma uea_top {L : Type u} [LieRing L] [LieAlgebra ℂ L]
    (S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ L))
    (hι : ∀ x : L, UniversalEnvelopingAlgebra.ι ℂ x ∈ S) : S = ⊤ := by
  let _ : LieRing S := ofAssociativeRing
  let _ : LieAlgebra ℂ S := ofAssociativeAlgebra
  let j : L →ₗ⁅ℂ⁆ S :=
    { toFun := fun x => ⟨UniversalEnvelopingAlgebra.ι ℂ x, hι x⟩
      map_add' := fun x y => Subtype.ext (map_add (UniversalEnvelopingAlgebra.ι ℂ) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (UniversalEnvelopingAlgebra.ι ℂ) c x)
      map_lie' := fun {x y} => Subtype.ext (uea_ι_lie x y) }
  let φ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] S := UniversalEnvelopingAlgebra.lift ℂ j
  have hcomp : S.val.comp φ = AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ L) :=
    uea_algHom_ext (fun x => congrArg Subtype.val
      (lift_ι_apply (R := ℂ) j x))
  rw [eq_top_iff]; intro u _
  have hu : (φ u : UniversalEnvelopingAlgebra ℂ L) = u := AlgHom.congr_fun hcomp u
  rw [← hu]; exact (φ u).2

def ubEnd {V : Type u} [AddCommGroup V] [Module Ub.{u} V] (r : Ub.{u}) :
    Module.End ℂ (ComplexSpace Ub.{u} V) where
  toFun v := ⟨r • v.val⟩
  map_add' x y := congrArg ComplexSpace.mk (smul_add r x.val y.val)
  map_smul' c x := congrArg ComplexSpace.mk (by
    change r • (algebraMap ℂ Ub.{u} c • x.val) = algebraMap ℂ Ub.{u} c • (r • x.val)
    rw [← mul_smul, ← mul_smul, Algebra.commutes])

lemma ub_commutator_HE {V : Type u} [AddCommGroup V] [Module Ub.{u} V] :
    (ubEnd (V := V) (ιb hB)) ∘ₗ (ubEnd (ιb eB)) -
      (ubEnd (ιb eB)) ∘ₗ (ubEnd (ιb hB)) = (2 : ℂ) • ubEnd (ιb eB) := by
  have hbr : ⁅hB.{u}, eB.{u}⁆ = (2 : ℂ) • eB.{u} := Subtype.ext bracket_he
  have hmap : ιb ⁅hB.{u}, eB.{u}⁆ = ιb hB * ιb eB - ιb eB * ιb hB := uea_ι_lie hB eB
  have hsm : ιb ((2 : ℂ) • eB.{u}) = (2 : ℂ) • ιb eB.{u} :=
    (UniversalEnvelopingAlgebra.ι ℂ (L := bSub.{u})).map_smul 2 eB
  rw [hbr, hsm] at hmap
  ext v; apply congrArg ComplexSpace.mk
  change ιb hB • (ιb eB • v.val) - ιb eB • (ιb hB • v.val) =
    algebraMap ℂ Ub.{u} 2 • (ιb eB • v.val)
  rw [← mul_smul, ← mul_smul, ← sub_smul, ← hmap, Algebra.smul_def, mul_smul]

abbrev PbwSpace (V : Type u) [AddCommGroup V] : Type u :=
  ℕ →₀ ComplexSpace Ub.{u} V

noncomputable def pbwF (V : Type u) [AddCommGroup V] [Module Ub.{u} V] :
    Module.End ℂ (PbwSpace V) :=
  Finsupp.lsum ℂ (fun k : ℕ => Finsupp.lsingle (R := ℂ) (k + 1))

noncomputable def pbwH (V : Type u) [AddCommGroup V] [Module Ub.{u} V] :
    Module.End ℂ (PbwSpace V) :=
  Finsupp.lsum ℂ (fun k : ℕ =>
    (Finsupp.lsingle (R := ℂ) k).comp
      (ubEnd (V := V) (ιb hB) - (2 * (k : ℂ)) • LinearMap.id))

noncomputable def pbwE (V : Type u) [AddCommGroup V] [Module Ub.{u} V] :
    Module.End ℂ (PbwSpace V) :=
  Finsupp.lsum ℂ (fun k : ℕ =>
    match k with
    | 0 => (Finsupp.lsingle (R := ℂ) 0).comp (ubEnd (V := V) (ιb eB))
    | m + 1 =>
        (Finsupp.lsingle (R := ℂ) (m + 1)).comp (ubEnd (V := V) (ιb eB)) +
          ((m + 1 : ℂ)) • ((Finsupp.lsingle (R := ℂ) m).comp
            (ubEnd (V := V) (ιb hB) - (m : ℂ) • LinearMap.id)))

lemma pbwE_zero (V : Type u) [AddCommGroup V] [Module Ub.{u} V] (w : ComplexSpace Ub.{u} V) :
    pbwE V (single 0 w) = single 0 (ubEnd (V := V) (ιb eB) w) := by
  simp [pbwE]

lemma pbwE_succ (V : Type u) [AddCommGroup V] [Module Ub.{u} V]
    (m : ℕ) (w : ComplexSpace Ub.{u} V) :
    pbwE V (single (m + 1) w) =
      single (m + 1) (ubEnd (V := V) (ιb eB) w) +
        ((m : ℂ) + 1) • single m (ubEnd (V := V) (ιb hB) w - (m : ℂ) • w) := by
  simp [pbwE]

lemma pbwH_single (V : Type u) [AddCommGroup V] [Module Ub.{u} V]
    (k : ℕ) (w : ComplexSpace Ub.{u} V) :
    pbwH V (single k w) =
      single k (ubEnd (V := V) (ιb hB) w - (2 * (k : ℂ)) • w) := by
  simp [pbwH]

lemma pbwF_single (V : Type u) [AddCommGroup V] [Module Ub.{u} V]
    (k : ℕ) (w : ComplexSpace Ub.{u} V) :
    pbwF V (single k w) = single (k + 1) w := by
  simp [pbwF]

lemma pbw_sl2_rels (V : Type u) [AddCommGroup V] [Module Ub.{u} V] :
    (pbwH V ∘ₗ pbwE V - pbwE V ∘ₗ pbwH V = (2 : ℂ) • pbwE V) ∧
    (pbwH V ∘ₗ pbwF V - pbwF V ∘ₗ pbwH V = (-2 : ℂ) • pbwF V) ∧
    (pbwE V ∘ₗ pbwF V - pbwF V ∘ₗ pbwE V = pbwH V) := by
  have hHEv' : ∀ v : ComplexSpace Ub.{u} V,
      ubEnd (ιb eB) (ubEnd (ιb hB) v) = ubEnd (ιb hB) (ubEnd (ιb eB) v) -
        (2 : ℂ) • ubEnd (ιb eB) v := fun v => by
    have h := LinearMap.congr_fun (ub_commutator_HE (V := V)) v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [← h]; abel
  have hsc : ∀ (j : ℕ) (c : ℂ) (w : ComplexSpace Ub.{u} V),
      single j (c • w) = c • single j w :=
    fun j c w => (Finsupp.smul_single c j w).symm
  refine ⟨?_, ?_, ?_⟩
  · apply Finsupp.lhom_ext'; intro k; apply LinearMap.ext; intro v
    cases k with
    | zero =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        Finsupp.lsingle_apply, pbwE_zero, pbwH_single, Nat.cast_zero, mul_zero, zero_smul,
        sub_zero, hHEv', Finsupp.single_sub, hsc]
      module
    | succ m =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        Finsupp.lsingle_apply, pbwE_succ, pbwH_single, map_add, map_smul, map_sub, hHEv',
        Nat.cast_add, Nat.cast_one, Finsupp.single_sub, hsc, smul_sub, smul_add, smul_smul]
      module
  · apply Finsupp.lhom_ext'; intro k; apply LinearMap.ext; intro v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      Finsupp.lsingle_apply, pbwF_single, pbwH_single, Nat.cast_add, Nat.cast_one,
      Finsupp.single_sub, hsc]
    rw [show (2 : ℂ) * ((k : ℂ) + 1) = 2 * (k : ℂ) + 2 by ring, add_smul, map_sub,
      LinearMap.map_smul, pbwF_single, pbwF_single]
    module
  · apply Finsupp.lhom_ext'; intro k; apply LinearMap.ext; intro v
    cases k with
    | zero =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
        pbwF_single, pbwE_zero, pbwE_succ V 0, pbwH_single,
        Nat.cast_zero, zero_add, one_smul, zero_smul, sub_zero, mul_zero]
      abel
    | succ m =>
      change pbwE V (pbwF V (single (m + 1) v)) -
        pbwF V (pbwE V (single (m + 1) v)) = pbwH V (single (m + 1) v)
      rw [pbwF_single, pbwE_succ V (m + 1), pbwE_succ V m, map_add, LinearMap.map_smul,
        pbwF_single, pbwF_single, pbwH_single]
      simp only [Finsupp.single_sub, hsc, smul_sub, smul_smul, Nat.cast_add, Nat.cast_one]
      module

noncomputable def pbwRep (V : Type u) [AddCommGroup V] [Module Ub.{u} V] :
    Ug.{u} →ₐ[ℂ] Module.End ℂ (PbwSpace V) :=
  sl2RepAlgHom (pbwE V) (pbwH V) (pbwF V)
    (pbw_sl2_rels V).1 (pbw_sl2_rels V).2.1 (pbw_sl2_rels V).2.2

lemma pbwRep_ι (V : Type u) [AddCommGroup V] [Module Ub.{u} V] (x : Sl2U.{u}) :
    pbwRep V (ιg x) = x.down.ce • pbwE V + x.down.ch • pbwH V + x.down.cf • pbwF V :=
  sl2RepAlgHom_ι _ _ _ _ _ _ x

structure PbwMod (V : Type u) [AddCommGroup V] where
  ofFinsupp :: toFinsupp : PbwSpace V

noncomputable instance (V : Type u) [AddCommGroup V] : AddCommGroup (PbwMod V) where
  zero := ⟨0⟩
  add x y := ⟨x.1 + y.1⟩
  neg x := ⟨-x.1⟩
  sub x y := ⟨x.1 - y.1⟩
  nsmul k x := ⟨k • x.1⟩
  zsmul k x := ⟨k • x.1⟩
  add_assoc _ _ _ := congrArg PbwMod.ofFinsupp (add_assoc _ _ _)
  zero_add _ := congrArg PbwMod.ofFinsupp (zero_add _)
  add_zero _ := congrArg PbwMod.ofFinsupp (add_zero _)
  add_comm _ _ := congrArg PbwMod.ofFinsupp (add_comm _ _)
  neg_add_cancel _ := congrArg PbwMod.ofFinsupp (neg_add_cancel _)
  sub_eq_add_neg _ _ := congrArg PbwMod.ofFinsupp (sub_eq_add_neg _ _)
  nsmul_zero _ := congrArg PbwMod.ofFinsupp (zero_nsmul _)
  nsmul_succ _ _ := congrArg PbwMod.ofFinsupp (succ_nsmul _ _)
  zsmul_zero' _ := congrArg PbwMod.ofFinsupp (zero_zsmul _)
  zsmul_succ' _ _ := congrArg PbwMod.ofFinsupp (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := congrArg PbwMod.ofFinsupp (SubNegMonoid.zsmul_neg' _ _)

noncomputable instance (V : Type u) [AddCommGroup V] [Module Ub.{u} V] :
    Module Ug.{u} (PbwMod V) where
  smul u x := ⟨pbwRep V u x.1⟩
  one_smul x := congrArg PbwMod.ofFinsupp (by rw [map_one]; rfl)
  mul_smul u₁ u₂ x := congrArg PbwMod.ofFinsupp (by rw [map_mul]; rfl)
  smul_zero u := congrArg PbwMod.ofFinsupp (map_zero _)
  smul_add u x y := congrArg PbwMod.ofFinsupp (map_add _ _ _)
  add_smul u₁ u₂ x := congrArg PbwMod.ofFinsupp (by rw [map_add]; rfl)
  zero_smul x := congrArg PbwMod.ofFinsupp (by rw [map_zero]; rfl)

noncomputable def inducedEquivPbw (V : Type u) [AddCommGroup V] [Module Ub.{u} V] :
    InducedModule Sl2U.{u} bSub.{u} V ≃ₗ[Ug.{u}] PbwMod V := by
  letI : Module ℂ (PbwMod V) :=
    Module.compHom (PbwMod V) (algebraMap ℂ Ug.{u})
  have hsmul_c : ∀ (c : ℂ) (x : PbwMod V), c • x = ⟨c • x.1⟩ := fun c x =>
    congrArg PbwMod.ofFinsupp (by
      change pbwRep V (algebraMap ℂ Ug.{u} c) x.1 = c • x.1
      rw [AlgHom.commutes]; rfl)

  let bilin : Ug.{u} →ₗ[ℂ] ComplexSpace Ub.{u} V →ₗ[ℂ] PbwMod V :=
    { toFun := fun u =>
        { toFun := fun v => ⟨pbwRep V u (single 0 v)⟩
          map_add' := fun v₁ v₂ => congrArg PbwMod.ofFinsupp (by rw [single_add, map_add])
          map_smul' := fun c v => by
            change _ = c • (⟨_⟩ : PbwMod V); rw [hsmul_c]
            exact congrArg PbwMod.ofFinsupp (by rw [← Finsupp.smul_single, map_smul]) }
      map_add' := fun u₁ u₂ => by
        ext v; exact congrArg PbwMod.ofFinsupp (by rw [map_add]; rfl)
      map_smul' := fun c u => by
        ext v; change _ = c • (⟨_⟩ : PbwMod V); rw [hsmul_c]
        exact congrArg PbwMod.ofFinsupp (by rw [map_smul]; rfl) }
  let rawC : (Ug.{u} ⊗[ℂ] ComplexSpace Ub.{u} V) →ₗ[ℂ] PbwMod V := TensorProduct.lift bilin
  let raw : (Ug.{u} ⊗[ℂ] ComplexSpace Ub.{u} V) →ₗ[Ug.{u}] PbwMod V :=
    { toFun := rawC
      map_add' := rawC.map_add
      map_smul' := fun u z => by
        refine TensorProduct.induction_on z (by simp [rawC]) (fun u' v => ?_)
          (fun x y hx hy => by rw [smul_add, map_add, hx, hy, map_add, smul_add])
        change PbwMod.ofFinsupp (pbwRep V (u * u') (single 0 v)) =
          PbwMod.ofFinsupp (pbwRep V u (pbwRep V u' (single 0 v)))
        rw [map_mul]; rfl }

  have hbal : ∀ r : Ub.{u}, ∀ v : V,
      pbwRep V (ueaSubIncl bSub.{u} r) (single 0 (⟨v⟩ : ComplexSpace Ub.{u} V)) =
        single 0 (⟨r • v⟩ : ComplexSpace Ub.{u} V) := by
    let S : Subalgebra ℂ Ub.{u} :=
      { carrier := { r | ∀ v : V,
            pbwRep V (ueaSubIncl bSub.{u} r) (single 0 (⟨v⟩ : ComplexSpace Ub.{u} V)) =
              single 0 (⟨r • v⟩ : ComplexSpace Ub.{u} V) }
        mul_mem' := fun {r₁ r₂} h₁ h₂ v => by
          rw [map_mul, map_mul, Module.End.mul_apply, h₂ v, h₁ (r₂ • v), mul_smul]
        one_mem' := fun v => by rw [map_one, map_one, one_smul]; rfl
        add_mem' := fun {r₁ r₂} h₁ h₂ v => by
          rw [map_add, map_add, LinearMap.add_apply, h₁ v, h₂ v, add_smul]
          exact (single_add 0 (⟨r₁ • v⟩ : ComplexSpace Ub.{u} V) ⟨r₂ • v⟩).symm
        algebraMap_mem' := fun c v => by
          rw [AlgHom.commutes, AlgHom.commutes]
          change c • single 0 (⟨v⟩ : ComplexSpace Ub.{u} V) = _
          rw [Finsupp.smul_single]; rfl }
    have htop : S = ⊤ := uea_top S (fun x v => by
      have hu : ueaSubIncl bSub.{u} (UniversalEnvelopingAlgebra.ι ℂ x) = ιg x.1 :=
        ueaSubIncl_ι bSub.{u} x
      have hx_eq : x = x.1.down.ce • eB.{u} + x.1.down.ch • hB.{u} := by
        apply Subtype.ext; have hd := sl2_decomp x.1
        have hcf : x.1.down.cf = 0 := x.2
        rw [hcf, zero_smul, add_zero] at hd; exact hd
      have hcf : x.1.down.cf = 0 := x.2
      rw [hu, pbwRep_ι, hcf, zero_smul, add_zero]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, pbwE_zero, pbwH_single,
        Nat.cast_zero, mul_zero, zero_smul, sub_zero, Finsupp.smul_single,
        ← single_add]
      congr 1
      apply congrArg ComplexSpace.mk
      conv_rhs => rw [hx_eq]
      have hmap_x : UniversalEnvelopingAlgebra.ι ℂ (x.1.down.ce • eB.{u} + x.1.down.ch • hB.{u}) =
          algebraMap ℂ Ub.{u} x.1.down.ce * ιb eB + algebraMap ℂ Ub.{u} x.1.down.ch * ιb hB := by
        rw [map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def]; rfl
      rw [hmap_x, add_smul, mul_smul, mul_smul]; rfl)
    intro r; exact (eq_top_iff.mp htop (Algebra.mem_top (x := r)))
  have hker : balancedRelSubmodule Sl2U.{u} bSub.{u} V ≤ LinearMap.ker raw := by
    intro z hz
    refine span_induction (fun _ ⟨r, v, e⟩ => ?_) (by simp)
      (fun _ _ _ _ hx hy => LinearMap.mem_ker.mpr (by rw [map_add, LinearMap.mem_ker.mp hx,
        LinearMap.mem_ker.mp hy, add_zero]))
      (fun a _ _ hx => LinearMap.mem_ker.mpr (by rw [map_smul, LinearMap.mem_ker.mp hx,
        smul_zero])) hz
    rw [e, LinearMap.mem_ker, map_sub]
    change (⟨pbwRep V (ueaSubIncl bSub.{u} r) (single 0 ⟨v⟩)⟩ : PbwMod V) -
      ⟨pbwRep V 1 (single 0 ⟨r • v⟩)⟩ = 0
    rw [hbal r v, map_one, Module.End.one_apply, sub_self]
  let fwd : InducedModule Sl2U.{u} bSub.{u} V →ₗ[Ug.{u}] PbwMod V :=
    Submodule.liftQ (balancedRelSubmodule Sl2U.{u} bSub.{u} V) raw hker

  let mk0 : ComplexSpace Ub.{u} V →ₗ[ℂ]
      ComplexSpace Ug.{u} (InducedModule Sl2U.{u} bSub.{u} V) :=
    { toFun := fun v => ⟨Submodule.Quotient.mk ((1 : Ug.{u}) ⊗ₜ[ℂ] v)⟩
      map_add' := fun v₁ v₂ => congrArg ComplexSpace.mk
        (by rw [TensorProduct.tmul_add]; rfl)
      map_smul' := fun c v => congrArg ComplexSpace.mk (by
        rw [← TensorProduct.smul_tmul]
        change Submodule.Quotient.mk ((c • (1 : Ug.{u})) ⊗ₜ[ℂ] v) =
          Submodule.Quotient.mk ((algebraMap ℂ Ug.{u} c * 1) ⊗ₜ[ℂ] v)
        rw [Algebra.smul_def]) }
  let smulUg : Ug.{u} → Module.End ℂ (ComplexSpace Ug.{u} (InducedModule Sl2U.{u} bSub.{u} V)) :=
    fun u =>
      { toFun := fun m => ⟨u • m.val⟩
        map_add' := fun x y => congrArg ComplexSpace.mk (smul_add u x.val y.val)
        map_smul' := fun c x => congrArg ComplexSpace.mk (by
          change u • (algebraMap ℂ Ug.{u} c • x.val) = algebraMap ℂ Ug.{u} c • (u • x.val)
          rw [← mul_smul, ← mul_smul, Algebra.commutes]) }
  let bwdF : PbwSpace V →ₗ[ℂ] ComplexSpace Ug.{u} (InducedModule Sl2U.{u} bSub.{u} V) :=
    Finsupp.lsum ℂ (fun k : ℕ => (smulUg ((ιg fEl.{u}) ^ k)).comp mk0)
  have hbwdF_single : ∀ (k : ℕ) (w : ComplexSpace Ub.{u} V),
      (bwdF (single k w)).val = (ιg fEl.{u}) ^ k • (mk0 w).val := fun k w => by
    have h : bwdF (single k w) = smulUg ((ιg fEl.{u}) ^ k) (mk0 w) := by simp [bwdF]
    rw [h]; rfl
  have hmk0_bal : ∀ (r : Ub.{u}) (v : ComplexSpace Ub.{u} V),
      ueaSubIncl bSub.{u} r • (mk0 v).val = (mk0 (ubEnd r v)).val := fun r v => by
    have hq : (Submodule.Quotient.mk (p := balancedRelSubmodule Sl2U.{u} bSub.{u} V)
          ((ueaSubIncl bSub.{u} r * 1) ⊗ₜ[ℂ] v) : InducedModule Sl2U.{u} bSub.{u} V) =
        Submodule.Quotient.mk ((1 : Ug.{u}) ⊗ₜ[ℂ] (⟨r • v.val⟩ : ComplexSpace Ub.{u} V)) := by
      rw [mul_one, Submodule.Quotient.eq]
      exact subset_span ⟨r, v.val, by cases v; rfl⟩
    exact hq

  have hpowF : ∀ (k : ℕ) (v : ComplexSpace Ub.{u} V),
      pbwRep V ((ιg fEl.{u}) ^ k) (single 0 v) = single k v := by
    intro k v; induction k with
    | zero => rw [pow_zero, map_one]; rfl
    | succ k ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih]
      rw [pbwRep_ι]
      change ((0 : ℂ) • pbwE V + (0 : ℂ) • pbwH V + (1 : ℂ) • pbwF V) (single k v) = _
      simp [pbwF]
  have hfwd_bwd : ∀ w : PbwMod V, fwd (bwdF w.1).val = w := fun w => by
    refine congrArg PbwMod.ofFinsupp ?_
    change (fwd (bwdF w.1).val).1 = w.1
    refine Finsupp.induction w.1 (by rw [map_zero]; exact congrArg PbwMod.toFinsupp (map_zero fwd))
      (fun k v s _ _ ih => ?_)
    have hadd : (bwdF (single k v + s)).val =
        (bwdF (single k v)).val + (bwdF s).val :=
      congrArg ComplexSpace.val (bwdF.map_add _ _)
    rw [hadd, map_add, hbwdF_single]
    change (fwd ((ιg fEl.{u}) ^ k • (mk0 v).val)).1 + (fwd (bwdF s).val).1 = _
    rw [ih, map_smul]
    change pbwRep V ((ιg fEl.{u}) ^ k) (pbwRep V 1 (single 0 v)) + s = _
    rw [map_one, Module.End.one_apply, hpowF k v]

  have hcomm_hf : ιg hEl.{u} * ιg fEl.{u} =
      ιg fEl.{u} * ιg hEl.{u} + algebraMap ℂ Ug.{u} (-2) * ιg fEl.{u} := by
    have h1 : ιg ((-2 : ℂ) • fEl.{u}) = ιg hEl * ιg fEl - ιg fEl * ιg hEl :=
      bracket_hf ▸ uea_ι_lie hEl.{u} fEl.{u}
    have hsm : ιg ((-2 : ℂ) • fEl.{u}) = algebraMap ℂ Ug.{u} (-2) * ιg fEl.{u} := by
      unfold ιg; rw [map_smul, Algebra.smul_def]
    rw [hsm] at h1
    calc ιg hEl.{u} * ιg fEl.{u}
        = ιg fEl.{u} * ιg hEl.{u} + (ιg hEl.{u} * ιg fEl.{u} - ιg fEl.{u} * ιg hEl.{u}) := by abel
      _ = _ := by rw [← h1]
  have hcomm_ef : ιg eEl.{u} * ιg fEl.{u} = ιg fEl.{u} * ιg eEl.{u} + ιg hEl.{u} := by
    have h2 : ιg hEl.{u} = ιg eEl * ιg fEl - ιg fEl * ιg eEl :=
      bracket_ef ▸ uea_ι_lie eEl.{u} fEl.{u}
    rw [h2]; abel
  have hbwd_H : ∀ (k : ℕ) (v : ComplexSpace Ub.{u} V),
      smulUg (ιg hEl.{u}) (bwdF (single k v)) = bwdF (pbwH V (single k v)) := by
    intro k v; induction k with
    | zero =>
      simp only [bwdF, pbwH, Finsupp.lsum_single, pow_zero, LinearMap.comp_apply,
        Nat.cast_zero, mul_zero, zero_smul, sub_zero, Finsupp.lsingle_apply]
      apply congrArg ComplexSpace.mk
      have hu : ιg hEl.{u} = ueaSubIncl bSub.{u} (ιb hB) := (ueaSubIncl_ι bSub.{u} hB).symm
      exact (congrArg (ιg hEl.{u} • ·) (one_smul Ug.{u} (mk0 v).val)).trans
        ((by rw [hu, hmk0_bal] : ιg hEl.{u} • (mk0 v).val = (mk0 (ubEnd (ιb hB) v)).val).trans
          (one_smul Ug.{u} _).symm)
    | succ k ih =>
      have ihv : ιg hEl.{u} • ((ιg fEl.{u}) ^ k • (mk0 v).val) =
          (ιg fEl.{u}) ^ k • (mk0 (ubEnd (ιb hB) v - (2 * (k : ℂ)) • v)).val := by
        have h0 := congrArg ComplexSpace.val ih
        change ιg hEl.{u} • (bwdF (single k v)).val = _ at h0
        rwa [hbwdF_single, pbwH_single, hbwdF_single] at h0
      apply cs_ext
      change ιg hEl.{u} • (bwdF (single (k + 1) v)).val =
        (bwdF (pbwH V (single (k + 1) v))).val
      rw [hbwdF_single]
      have hrhs : (bwdF (pbwH V (single (k + 1) v))).val =
          (ιg fEl.{u}) ^ (k + 1) • (mk0 (ubEnd (ιb hB) v - (2 * ((k + 1 : ℕ) : ℂ)) • v)).val := by
        rw [pbwH_single, hbwdF_single]
      rw [hrhs]
      have hsc : ∀ (c : ℂ) (w : ComplexSpace Ub.{u} V),
          algebraMap ℂ Ug.{u} c • (mk0 w).val = (mk0 (c • w)).val :=
        fun c w => (congrArg ComplexSpace.val (LinearMap.map_smul mk0 c w)).symm
      have hadd0 : ∀ w₁ w₂, (mk0 w₁).val + (mk0 w₂).val = (mk0 (w₁ + w₂)).val :=
        fun w₁ w₂ => (congrArg ComplexSpace.val (mk0.map_add w₁ w₂)).symm
      have ht1 : (ιg fEl.{u} * (ιg hEl.{u} * (ιg fEl.{u}) ^ k)) • (mk0 v).val =
          (ιg fEl.{u}) ^ (k + 1) • (mk0 (ubEnd (ιb hB) v - (2 * (k : ℂ)) • v)).val := by
        rw [mul_smul, mul_smul, ihv, ← mul_smul, ← pow_succ']
      have ht2 : (algebraMap ℂ Ug.{u} (-2) * (ιg fEl.{u} * (ιg fEl.{u}) ^ k)) • (mk0 v).val =
          (ιg fEl.{u}) ^ (k + 1) • (mk0 ((-2 : ℂ) • v)).val := by
        rw [Algebra.commutes (-2 : ℂ), mul_smul, hsc, ← pow_succ']
      conv_lhs => rw [pow_succ']
      rw [← mul_smul, ← mul_assoc, hcomm_hf, add_mul, mul_assoc, mul_assoc,
        add_smul, ht1, ht2, ← smul_add, hadd0]
      refine congrArg ((ιg fEl.{u}) ^ (k + 1) • ·) (congrArg ComplexSpace.val (congrArg mk0 ?_))
      push_cast; module
  have hbwd_E : ∀ (k : ℕ) (v : ComplexSpace Ub.{u} V),
      smulUg (ιg eEl.{u}) (bwdF (single k v)) = bwdF (pbwE V (single k v)) := by
    intro k v; induction k with
    | zero =>
      have hu : ιg eEl.{u} = ueaSubIncl bSub.{u} (ιb eB) := (ueaSubIncl_ι bSub.{u} eB).symm
      simp only [bwdF, pbwE, Finsupp.lsum_single, pow_zero, LinearMap.comp_apply,
        Finsupp.lsingle_apply]
      apply congrArg ComplexSpace.mk
      exact (congrArg (ιg eEl.{u} • ·) (one_smul Ug.{u} (mk0 v).val)).trans
        ((by rw [hu, hmk0_bal] : ιg eEl.{u} • (mk0 v).val = (mk0 (ubEnd (ιb eB) v)).val).trans
          (one_smul Ug.{u} _).symm)
    | succ k ih =>
      have hHv : ιg hEl.{u} • ((ιg fEl.{u}) ^ k • (mk0 v).val) =
          (ιg fEl.{u}) ^ k • (mk0 (ubEnd (ιb hB) v - (2 * (k : ℂ)) • v)).val := by
        have h0 := congrArg ComplexSpace.val (hbwd_H k v)
        change ιg hEl.{u} • (bwdF (single k v)).val = _ at h0
        rwa [hbwdF_single, pbwH_single, hbwdF_single] at h0
      have hsc : ∀ (c : ℂ) (u : Ug.{u}) (w : ComplexSpace Ub.{u} V),
          algebraMap ℂ Ug.{u} c • (u • (mk0 w).val) = u • (mk0 (c • w)).val := fun c u w => by
        rw [← mul_smul, Algebra.commutes, mul_smul]
        exact congrArg (u • ·) (congrArg ComplexSpace.val (LinearMap.map_smul mk0 c w)).symm
      have hadd0 : ∀ w₁ w₂, (mk0 w₁).val + (mk0 w₂).val = (mk0 (w₁ + w₂)).val :=
        fun w₁ w₂ => (congrArg ComplexSpace.val (mk0.map_add w₁ w₂)).symm
      cases k with
      | zero =>
        have ih0 : ιg eEl.{u} • (mk0 v).val = (mk0 (ubEnd (ιb eB) v)).val := by
          have h0 := congrArg ComplexSpace.val ih
          change ιg eEl.{u} • (bwdF (single 0 v)).val = _ at h0
          rw [hbwdF_single, pow_zero, one_smul] at h0
          simpa [pbwE, hbwdF_single] using h0
        have hH0 : ιg hEl.{u} • (mk0 v).val = (mk0 (ubEnd (ιb hB) v)).val := by
          simpa using hHv
        have hval : (smulUg (ιg eEl.{u}) (bwdF (single 1 v))).val =
            (bwdF (pbwE V (single 1 v))).val := by
          change ιg eEl.{u} • (bwdF (single 1 v)).val = _
          rw [hbwdF_single, pow_one, ← mul_smul, hcomm_ef, add_smul, mul_smul, ih0, hH0]
          rw [pbwE_succ V 0]; simp only [Nat.cast_zero, zero_add, one_smul, zero_smul, sub_zero, map_add]
          have hadd_val : ∀ a b : ComplexSpace Ug.{u} (InducedModule Sl2U.{u} bSub.{u} V), (a + b).val = a.val + b.val := fun _ _ => rfl
          rw [hadd_val]
          rw [hbwdF_single, hbwdF_single, pow_one, pow_zero, one_smul]
        exact cs_ext hval
      | succ m =>
        have ihm : ιg eEl.{u} • ((ιg fEl.{u}) ^ (m + 1) • (mk0 v).val) =
            (ιg fEl.{u}) ^ (m + 1) • (mk0 (ubEnd (ιb eB) v)).val +
              (ιg fEl.{u}) ^ m • (mk0 (((m : ℂ) + 1) • (ubEnd (ιb hB) v - (m : ℂ) • v))).val := by
          have h0 := congrArg ComplexSpace.val ih
          change ιg eEl.{u} • (bwdF (single (m + 1) v)).val = _ at h0
          rw [hbwdF_single] at h0
          have hr : (bwdF (pbwE V (single (m + 1) v))).val =
              (bwdF (single (m + 1) (ubEnd (ιb eB) v))).val +
                algebraMap ℂ Ug.{u} ((m : ℂ) + 1) •
                  (bwdF (single m (ubEnd (ιb hB) v - (m : ℂ) • v))).val := by
            rw [pbwE_succ, map_add, map_smul]; rfl
          rw [h0, hr, hbwdF_single, hbwdF_single, hsc]
        have hval : (smulUg (ιg eEl.{u}) (bwdF (single (m + 2) v))).val =
            (bwdF (pbwE V (single (m + 2) v))).val := by
          change ιg eEl.{u} • (bwdF (single (m + 2) v)).val = _
          have hr : (bwdF (pbwE V (single (m + 2) v))).val =
              (ιg fEl.{u}) ^ (m + 2) • (mk0 (ubEnd (ιb eB) v)).val +
                (ιg fEl.{u}) ^ (m + 1) •
                  (mk0 ((((m + 1 : ℕ) : ℂ) + 1) •
                    (ubEnd (ιb hB) v - ((m + 1 : ℕ) : ℂ) • v))).val := by
            have h1 : (bwdF (pbwE V (single ((m + 1) + 1) v))).val =
                (bwdF (single (m + 2) (ubEnd (ιb eB) v))).val +
                  algebraMap ℂ Ug.{u} (((m + 1 : ℕ) : ℂ) + 1) •
                    (bwdF (single (m + 1)
                      (ubEnd (ιb hB) v - ((m + 1 : ℕ) : ℂ) • v))).val := by
              rw [pbwE_succ V (m + 1), map_add, map_smul]; rfl
            rw [h1, hbwdF_single, hbwdF_single, hsc]
          calc ιg eEl.{u} • (bwdF (single (m + 2) v)).val
              = ((ιg eEl.{u} * ιg fEl.{u}) * (ιg fEl.{u}) ^ (m + 1)) • (mk0 v).val := by
                  rw [hbwdF_single, show (m + 2 : ℕ) = (m + 1) + 1 from rfl, pow_succ',
                    ← mul_smul, ← mul_assoc]
            _ = ιg fEl.{u} • (ιg eEl.{u} • ((ιg fEl.{u}) ^ (m + 1) • (mk0 v).val)) +
                  ιg hEl.{u} • ((ιg fEl.{u}) ^ (m + 1) • (mk0 v).val) := by
                  rw [hcomm_ef, add_mul, add_smul, mul_smul, mul_smul, mul_smul]
            _ = (ιg fEl.{u}) ^ (m + 2) • (mk0 (ubEnd (ιb eB) v)).val +
                  ((ιg fEl.{u}) ^ (m + 1) •
                    (mk0 (((m : ℂ) + 1) • (ubEnd (ιb hB) v - (m : ℂ) • v))).val +
                   (ιg fEl.{u}) ^ (m + 1) •
                    (mk0 (ubEnd (ιb hB) v - (2 * ((m + 1 : ℕ) : ℂ)) • v)).val) := by
                  rw [ihm, smul_add, ← mul_smul, ← pow_succ', ← mul_smul, ← pow_succ', hHv,
                    add_assoc]
            _ = (bwdF (pbwE V (single (m + 2) v))).val := by
                  rw [hr, ← smul_add, hadd0]
                  refine congrArg (_ + ·) (congrArg ((ιg fEl.{u}) ^ (m + 1) • ·)
                    (congrArg ComplexSpace.val (congrArg mk0 ?_)))
                  push_cast; module
        exact cs_ext hval
  have hbwd_F : ∀ (k : ℕ) (v : ComplexSpace Ub.{u} V),
      smulUg (ιg fEl.{u}) (bwdF (single k v)) = bwdF (pbwF V (single k v)) := by
    intro k v
    have hval : (smulUg (ιg fEl.{u}) (bwdF (single k v))).val =
        (bwdF (pbwF V (single k v))).val := by
      change ιg fEl.{u} • (bwdF (single k v)).val = _
      simp only [pbwF, Finsupp.lsum_single, Finsupp.lsingle_apply, hbwdF_single]
      rw [pow_succ', mul_smul]
    exact cs_ext hval
  have hbwd_intertwine : ∀ (u : Ug.{u}) (w : PbwSpace V),
      bwdF (pbwRep V u w) = smulUg u (bwdF w) := by
    let S : Subalgebra ℂ Ug.{u} :=
      { carrier := { u | ∀ w, bwdF (pbwRep V u w) = smulUg u (bwdF w) }
        mul_mem' := fun {u₁ u₂} h₁ h₂ w => by
          rw [map_mul, Module.End.mul_apply, h₁, h₂]; apply congrArg ComplexSpace.mk
          exact (mul_smul u₁ u₂ _).symm
        one_mem' := fun w => by
          rw [map_one, Module.End.one_apply]; apply congrArg ComplexSpace.mk
          exact (one_smul _ _).symm
        add_mem' := fun {u₁ u₂} h₁ h₂ w => by
          rw [map_add, LinearMap.add_apply, map_add, h₁, h₂]
          exact congrArg ComplexSpace.mk (add_smul u₁ u₂ _).symm
        algebraMap_mem' := fun c w => by
          rw [AlgHom.commutes]; change bwdF (c • w) = _; rw [map_smul]; rfl }
    have htop : S = ⊤ := uea_top S (fun x w => by
      have hlin : bwdF.comp (pbwRep V (ιg x)) = (smulUg (ιg x)).comp bwdF := by
        apply Finsupp.lhom_ext'; intro k; apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
        have hd : pbwRep V (ιg x) (single k v) =
            x.down.ce • pbwE V (single k v) +
              x.down.ch • pbwH V (single k v) +
              x.down.cf • pbwF V (single k v) := by
          rw [pbwRep_ι]; rfl
        rw [hd, map_add, map_add, map_smul, map_smul, map_smul,
          ← hbwd_E k v, ← hbwd_H k v, ← hbwd_F k v]
        have hval : (smulUg (ιg x) (bwdF (single k v))).val =
            (x.down.ce • smulUg (ιg eEl) (bwdF (single k v)) +
              x.down.ch • smulUg (ιg hEl) (bwdF (single k v)) +
              x.down.cf • smulUg (ιg fEl) (bwdF (single k v))).val := by
          have hix : ιg x = algebraMap ℂ Ug.{u} x.down.ce * ιg eEl +
              algebraMap ℂ Ug.{u} x.down.ch * ιg hEl +
              algebraMap ℂ Ug.{u} x.down.cf * ιg fEl := by
            conv_lhs => rw [sl2_decomp x]
            unfold ιg; simp only [map_add, map_smul, Algebra.smul_def]
          change ιg x • _ = _; rw [hix, add_smul, add_smul, mul_smul, mul_smul, mul_smul]; rfl
        exact (cs_ext hval).symm
      exact LinearMap.congr_fun hlin w)
    intro u; exact eq_top_iff.mp htop (Algebra.mem_top (x := u))
  have hbwd_fwd : ∀ q : InducedModule Sl2U.{u} bSub.{u} V, (bwdF (fwd q).1).val = q := by
    intro q; refine Submodule.Quotient.induction_on _ q (fun z => ?_)
    refine TensorProduct.induction_on z
      (by
        have h0 : fwd (0 : InducedModule Sl2U.{u} bSub.{u} V) = 0 := map_zero fwd
        change (bwdF (fwd 0).1).val = 0; rw [h0]
        change (bwdF 0).val = 0; rw [map_zero]; rfl)
      (fun u v => ?_)
      (fun x y hx hy => by
        let qx : InducedModule Sl2U.{u} bSub.{u} V := Submodule.Quotient.mk x
        let qy : InducedModule Sl2U.{u} bSub.{u} V := Submodule.Quotient.mk y
        change (bwdF (fwd (qx + qy)).1).val = qx + qy
        have hfadd : (fwd (qx + qy)).1 = (fwd qx).1 + (fwd qy).1 :=
          congrArg PbwMod.toFinsupp (fwd.map_add qx qy)
        have ha : (bwdF ((fwd qx).1 + (fwd qy).1)).val =
            (bwdF (fwd qx).1).val + (bwdF (fwd qy).1).val :=
          congrArg ComplexSpace.val (bwdF.map_add _ _)
        rw [hfadd, ha]; exact congrArg₂ (· + ·) hx hy)
    change (bwdF (pbwRep V u (single 0 v))).val = Submodule.Quotient.mk (u ⊗ₜ[ℂ] v)
    rw [hbwd_intertwine u]
    change u • (bwdF (single 0 v)).val = _
    rw [hbwdF_single, pow_zero, one_smul]
    change Submodule.Quotient.mk ((u * 1) ⊗ₜ[ℂ] v) = _; rw [mul_one]
  exact LinearEquiv.ofBijective fwd
    ⟨fun q₁ q₂ h => by rw [← hbwd_fwd q₁, ← hbwd_fwd q₂, h],
     fun w => ⟨(bwdF w.1).val, hfwd_bwd w⟩⟩

def cartanWeight (μ : ℂ) : Module.Dual ℂ hSub.{u} where
  toFun x := μ * x.1.down.ch
  map_add' x y := by change μ * (x.1.down.ch + y.1.down.ch) = _; ring
  map_smul' c x := by change μ * (c * x.1.down.ch) = c * (μ * x.1.down.ch); ring

noncomputable def borelChar (μ : ℂ) : Ub.{u} →ₐ[ℂ] ℂ :=
  let _ : LieRing ℂ := ofAssociativeRing
  let _ : LieAlgebra ℂ ℂ := ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun := fun x => μ * x.1.down.ch
      map_add' := fun x y => by change μ * (x.1.down.ch + y.1.down.ch) = _; ring
      map_smul' := fun c x => by change μ * (c * x.1.down.ch) = c * (μ * x.1.down.ch); ring
      map_lie' := fun {x y} => by
        have hx : x.1.down.cf = 0 := x.2
        have hy : y.1.down.cf = 0 := y.2
        change μ * (x.1.down.ce * y.1.down.cf - x.1.down.cf * y.1.down.ce) =
          (μ * x.1.down.ch) * (μ * y.1.down.ch) - (μ * y.1.down.ch) * (μ * x.1.down.ch)
        rw [hx, hy]; ring }

lemma borelChar_apply_ι (μ : ℂ) (z : bSub.{u}) :
    borelChar.{u} μ (UniversalEnvelopingAlgebra.ι ℂ z) = μ * z.1.down.ch := by
  let _ : LieRing ℂ := ofAssociativeRing
  let _ : LieAlgebra ℂ ℂ := ofAssociativeAlgebra
  exact lift_ι_apply (R := ℂ) _ z

lemma borelChar_isWeight (μ : ℂ) :
    IsBorelWeightChar hhb_sl2.{u} hnb_sl2.{u} (cartanWeight μ) (borelChar μ) :=
  ⟨fun x => borelChar_apply_ι μ ⟨(x : Sl2U.{u}), hhb_sl2 x.2⟩,
   fun y => (borelChar_apply_ι μ ⟨(y : Sl2U.{u}), hnb_sl2 y.2⟩).trans
     (by rw [y.2.1, mul_zero])⟩

abbrev PVec : Type := (ℕ →₀ ℂ) × (ℕ →₀ ℂ)

noncomputable def aVec (k : ℕ) : PVec := (single k 1, 0)
noncomputable def bVec (m : ℕ) : PVec := (0, single m 1)

noncomputable def mkPOp (fa fb : ℕ → PVec) : Module.End ℂ PVec :=
  (Finsupp.lsum ℂ (fun k : ℕ => LinearMap.toSpanSingleton ℂ PVec (fa k))).coprod
    (Finsupp.lsum ℂ (fun m : ℕ => LinearMap.toSpanSingleton ℂ PVec (fb m)))

lemma mkPOp_a (fa fb : ℕ → PVec) (k : ℕ) : mkPOp fa fb (aVec k) = fa k := by
  simp [mkPOp, aVec]

lemma mkPOp_b (fa fb : ℕ → PVec) (m : ℕ) : mkPOp fa fb (bVec m) = fb m := by
  simp [mkPOp, bVec]

lemma pvec_lhom_ext {T₁ T₂ : Module.End ℂ PVec}
    (ha : ∀ k, T₁ (aVec k) = T₂ (aVec k)) (hb : ∀ m, T₁ (bVec m) = T₂ (bVec m)) :
    T₁ = T₂ := by
  apply LinearMap.prod_ext
  · apply Finsupp.lhom_ext'; intro k; apply LinearMap.ext_ring; exact ha k
  · apply Finsupp.lhom_ext'; intro m; apply LinearMap.ext_ring; exact hb m

noncomputable def pF : Module.End ℂ PVec :=
  mkPOp (fun k => aVec (k + 1)) (fun m => bVec (m + 1))

noncomputable def pH : Module.End ℂ PVec :=
  mkPOp (fun k => (1 - 2 * (k : ℂ)) • aVec k) (fun m => (-3 - 2 * (m : ℂ)) • bVec m)

noncomputable def pE : Module.End ℂ PVec :=
  mkPOp
    (fun k => match k with
      | 0 => 0
      | r + 1 => (((r : ℂ) + 1) * (1 - (r : ℂ))) • aVec r)
    (fun m => match m with
      | 0 => aVec 1
      | r + 1 => aVec (r + 2) + (((r : ℂ) + 1) * (-3 - (r : ℂ))) • bVec r)

lemma p_sl2_rels :
    (pH ∘ₗ pE - pE ∘ₗ pH = (2 : ℂ) • pE) ∧
    (pH ∘ₗ pF - pF ∘ₗ pH = (-2 : ℂ) • pF) ∧
    (pE ∘ₗ pF - pF ∘ₗ pE = pH) := by
  refine ⟨pvec_lhom_ext (fun k => ?_) (fun m => ?_),
    pvec_lhom_ext (fun k => ?_) (fun m => ?_),
    pvec_lhom_ext (fun k => ?_) (fun m => ?_)⟩
  · cases k with
    | zero => simp [pE, pH, mkPOp_a]
    | succ r => simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        pE, pH, mkPOp_a, map_smul, smul_smul, Nat.cast_add, Nat.cast_one]; module
  · cases m with
    | zero =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        pE, pH, mkPOp_b, mkPOp_a, map_smul, Nat.cast_zero, Nat.cast_one]
      module
    | succ r =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        pE, pH, mkPOp_b, mkPOp_a, map_add, map_smul, smul_add, smul_smul,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      module
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      pF, pH, mkPOp_a, map_smul, Nat.cast_add, Nat.cast_one]; module
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      pF, pH, mkPOp_b, map_smul, Nat.cast_add, Nat.cast_one]; module
  · cases k with
    | zero => simp [pE, pF, pH, mkPOp_a]
    | succ r =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, pE, pF, pH, mkPOp_a,
        map_smul, Nat.cast_add, Nat.cast_one]; module
  · cases m with
    | zero =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, pE, pF, pH, mkPOp_b, mkPOp_a,
        Nat.cast_zero]; module
    | succ r =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, pE, pF, pH, mkPOp_b, mkPOp_a,
        map_add, map_smul, Nat.cast_add, Nat.cast_one]; module

def PMod : Type u := ULift.{u} PVec

def upP (v : PVec) : PMod.{u} := ULift.up v

noncomputable instance : AddCommGroup PMod.{u} := ULift.addCommGroup

noncomputable instance instPModComplex : Module ℂ PMod.{u} := ULift.module'

noncomputable def liftEnd (T : Module.End ℂ PVec) : Module.End ℂ PMod.{u} where
  toFun p := upP (T p.down)
  map_add' p q := ULift.ext _ _ (T.map_add p.down q.down)
  map_smul' c p := ULift.ext _ _ (T.map_smul c p.down)

noncomputable def pRep : Ug.{u} →ₐ[ℂ] Module.End ℂ PMod.{u} :=
  sl2RepAlgHom (liftEnd pE) (liftEnd pH) (liftEnd pF)
    (by ext p; exact ULift.ext _ _ (LinearMap.congr_fun p_sl2_rels.1 p.down))
    (by ext p; exact ULift.ext _ _ (LinearMap.congr_fun p_sl2_rels.2.1 p.down))
    (by ext p; exact ULift.ext _ _ (LinearMap.congr_fun p_sl2_rels.2.2 p.down))

noncomputable instance instPModUg : Module Ug.{u} PMod.{u} where
  smul u p := pRep u p
  one_smul p := by change pRep 1 p = p; rw [map_one]; rfl
  mul_smul u₁ u₂ p := by change pRep (u₁ * u₂) p = _; rw [map_mul]; rfl
  smul_zero u := map_zero (pRep u)
  smul_add u p q := map_add (pRep u) p q
  add_smul u₁ u₂ p := by change pRep (u₁ + u₂) p = _; rw [map_add]; rfl
  zero_smul p := by change pRep 0 p = 0; rw [map_zero]; rfl

lemma pRep_algMap (c : ℂ) (p : PMod.{u}) :
    (algebraMap ℂ Ug.{u} c) • p = upP.{u} (c • p.down) := by
  change pRep (algebraMap ℂ Ug.{u} c) p = _; rw [AlgHom.commutes]; rfl

lemma pRep_ι (x : Sl2U.{u}) (p : PMod.{u}) :
    (ιg x) • p = upP.{u} (x.down.ce • pE p.down + x.down.ch • pH p.down +
      x.down.cf • pF p.down) := by
  change pRep (ιg x) p = _; unfold pRep; rw [sl2RepAlgHom_ι]; rfl

lemma upP_down (v : PVec) : (upP.{u} v).down = v := rfl

lemma pRep_f_pow_a (k : ℕ) :
    ((ιg fEl.{u}) ^ k) • upP.{u} (aVec 0) = upP.{u} (aVec k) := by
  induction k with
  | zero => rw [pow_zero, one_smul]
  | succ k ih =>
    rw [pow_succ', mul_smul, ih, pRep_ι]
    exact congrArg upP.{u} (by simp [fEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, pF, mkPOp_a])

lemma pRep_f_pow_b (m : ℕ) :
    ((ιg fEl.{u}) ^ m) • upP.{u} (bVec 0) = upP.{u} (bVec m) := by
  induction m with
  | zero => rw [pow_zero, one_smul]
  | succ m ih =>
    rw [pow_succ', mul_smul, ih, pRep_ι]
    exact congrArg upP.{u} (by simp [fEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, pF, mkPOp_b])

lemma pmod_memCatO : MemCatO Sl2U.{u} hSub.{u} nSub.{u} PMod.{u} := by

  let eC : ComplexSpace Ug.{u} PMod.{u} ≃ₗ[ℂ] PVec :=
    { toFun := fun z => z.val.down
      invFun := fun p => ⟨upP.{u} p⟩
      left_inv := fun z => rfl
      right_inv := fun p => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun c z => by
        change ((algebraMap ℂ Ug.{u} c) • z.val).down = c • z.val.down
        rw [pRep_algMap, upP_down] }
  let _ : DecidableEq PMod.{u} := Classical.decEq _
  let _ : DecidableEq (ComplexSpace Ug.{u} PMod.{u}) := Classical.decEq _
  refine ⟨?_, ?_, ?_⟩
  ·
    refine ⟨⟨{upP.{u} (aVec 0), upP.{u} (bVec 0)}, ?_⟩⟩
    rw [eq_top_iff]; intro p _; simp only [Finset.coe_insert, Finset.coe_singleton]
    let S := Submodule.span Ug.{u} ({upP.{u} (aVec 0), upP.{u} (bVec 0)} : Set PMod.{u})
    have ha : ∀ k, (upP.{u} (aVec k) : PMod.{u}) ∈ S := fun k => by
      rw [← pRep_f_pow_a k]; exact S.smul_mem _ (subset_span (Or.inl rfl))
    have hb : ∀ m, (upP.{u} (bVec m) : PMod.{u}) ∈ S := fun m => by
      rw [← pRep_f_pow_b m]; exact S.smul_mem _ (subset_span (Or.inr rfl))
    have hsplit : p = upP.{u} (p.down.1, 0) + upP.{u} (0, p.down.2) :=
      ULift.ext _ _ (Prod.ext (add_zero _).symm (zero_add _).symm)
    rw [hsplit]; refine S.add_mem ?_ ?_
    · refine Finsupp.induction p.down.1 (S.zero_mem) (fun k c s _ _ ih => ?_)
      have : (upP.{u} (single k c + s, (0 : ℕ →₀ ℂ)) : PMod.{u}) =
          (algebraMap ℂ Ug.{u} c) • upP.{u} (aVec k) + upP.{u} (s, 0) := by
        rw [pRep_algMap]; exact congrArg upP.{u} (Prod.ext (by simp [aVec, upP_down]) (by simp [aVec, upP_down]))
      rw [this]; exact S.add_mem (S.smul_mem _ (ha k)) ih
    · refine Finsupp.induction p.down.2 (S.zero_mem) (fun m c s _ _ ih => ?_)
      have : (upP.{u} ((0 : ℕ →₀ ℂ), single m c + s) : PMod.{u}) =
          (algebraMap ℂ Ug.{u} c) • upP.{u} (bVec m) + upP.{u} (0, s) := by
        rw [pRep_algMap]; exact congrArg upP.{u} (Prod.ext (by simp [bVec, upP_down]) (by simp [bVec, upP_down]))
      rw [this]; exact S.add_mem (S.smul_mem _ (hb m)) ih
  ·
    rw [eq_top_iff]; intro z _
    let W := Submodule.span ℂ
      { m : ComplexSpace Ug.{u} PMod.{u} |
          ∃ μ : Module.Dual ℂ hSub.{u}, ∀ x : hSub.{u},
            UniversalEnvelopingAlgebra.ι ℂ (x : Sl2U.{u}) • m.val =
              algebraMap ℂ Ug.{u} (μ x) • m.val }
    have ha : ∀ k, (⟨upP.{u} (aVec k)⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ W := fun k =>
      subset_span ⟨cartanWeight (1 - 2 * (k : ℂ)), fun x => by
        change (ιg x.1) • upP.{u} (aVec k) = _
        rw [pRep_ι, pRep_algMap, x.2.1, x.2.2, zero_smul, zero_smul, zero_add, add_zero]
        exact congrArg upP.{u} (by simp only [pH, mkPOp_a, cartanWeight, upP_down, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]; congr 1; ring)⟩
    have hb : ∀ m, (⟨upP.{u} (bVec m)⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ W := fun m =>
      subset_span ⟨cartanWeight (-3 - 2 * (m : ℂ)), fun x => by
        change (ιg x.1) • upP.{u} (bVec m) = _
        rw [pRep_ι, pRep_algMap, x.2.1, x.2.2, zero_smul, zero_smul, zero_add, add_zero]
        exact congrArg upP.{u} (by simp only [pH, mkPOp_b, cartanWeight, upP_down, LinearMap.coe_mk, AddHom.coe_mk, smul_smul]; congr 1; ring)⟩
    have hsp : z = (⟨upP.{u} (z.val.down.1, 0)⟩ : ComplexSpace Ug.{u} PMod.{u}) +
        ⟨upP.{u} (0, z.val.down.2)⟩ :=
      congrArg (fun p => (⟨upP.{u} p⟩ : ComplexSpace Ug.{u} PMod.{u}))
        (Prod.ext (add_zero _).symm (zero_add _).symm)
    rw [hsp]; refine W.add_mem ?_ ?_
    · refine Finsupp.induction z.val.down.1 W.zero_mem (fun k c s _ _ ih => ?_)
      have heq : (⟨upP.{u} (single k c + s, (0 : ℕ →₀ ℂ))⟩ :
          ComplexSpace Ug.{u} PMod.{u}) = c • ⟨upP.{u} (aVec k)⟩ + ⟨upP.{u} (s, 0)⟩ := by
        apply cs_ext; change upP.{u} _ = (algebraMap ℂ Ug.{u} c) • upP.{u} _ + upP.{u} _; rw [pRep_algMap]; exact congrArg upP.{u} (Prod.ext (by simp [aVec, upP_down]) (by simp [aVec, upP_down]))
      rw [heq]; exact W.add_mem (W.smul_mem c (ha k)) ih
    · refine Finsupp.induction z.val.down.2 W.zero_mem (fun m c s _ _ ih => ?_)
      have heq : (⟨upP.{u} ((0 : ℕ →₀ ℂ), single m c + s)⟩ :
          ComplexSpace Ug.{u} PMod.{u}) = c • ⟨upP.{u} (bVec m)⟩ + ⟨upP.{u} (0, s)⟩ := by
        apply cs_ext; change upP.{u} _ = (algebraMap ℂ Ug.{u} c) • upP.{u} _ + upP.{u} _; rw [pRep_algMap]; exact congrArg upP.{u} (Prod.ext (by simp [bVec, upP_down]) (by simp [bVec, upP_down]))
      rw [heq]; exact W.add_mem (W.smul_mem c (hb m)) ih
  ·
    intro p
    let K : ℕ := max (p.down.1.support.sup id) (p.down.2.support.sup id)
    let gens : Finset (ComplexSpace Ug.{u} PMod.{u}) :=
      (Finset.range (K + 2)).image (fun k => ⟨upP.{u} (aVec k)⟩) ∪
        (Finset.range (K + 1)).image (fun m => ⟨upP.{u} (bVec m)⟩)
    let SK : Submodule ℂ (ComplexSpace Ug.{u} PMod.{u}) := Submodule.span ℂ (gens : Set _)
    have haK : ∀ k ≤ K + 1, (⟨upP.{u} (aVec k)⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK :=
      fun k hk => subset_span (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)))
    have hbK : ∀ m ≤ K, (⟨upP.{u} (bVec m)⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK :=
      fun m hm => subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), rfl⟩)))
    have hE_stab : ∀ z ∈ SK, (⟨upP.{u} (pE z.val.down)⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK := by
      intro z hz
      refine span_induction ?_ (by change (⟨upP.{u} (pE 0)⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK; rw [map_zero]; exact SK.zero_mem)
        (fun x y _ _ hx hy => by
          have hxy : (⟨upP.{u} (pE (x + y).val.down)⟩ : ComplexSpace Ug.{u} PMod.{u}) =
              ⟨upP.{u} (pE x.val.down)⟩ + ⟨upP.{u} (pE y.val.down)⟩ := by
            exact cs_ext (congrArg upP.{u} (pE.map_add x.val.down y.val.down))
          exact hxy.symm ▸ SK.add_mem hx hy)
        (fun c x _ hx => by
          have : (⟨upP.{u} (pE ((c • x).val.down))⟩ : ComplexSpace Ug.{u} PMod.{u}) =
              c • ⟨upP.{u} (pE x.val.down)⟩ := by
            apply cs_ext; change upP.{u} (pE (algebraMap ℂ Ug.{u} c • x.val).down) = algebraMap ℂ Ug.{u} c • upP.{u} (pE x.val.down); rw [pRep_algMap, pRep_algMap, upP_down, upP_down, map_smul]
          exact this.symm ▸ SK.smul_mem c hx) hz
      intro g hg
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hg) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
        have hkle : k ≤ K + 1 := by have := Finset.mem_range.mp hk; omega
        cases k with
        | zero => change (⟨upP.{u} (pE (aVec 0))⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK; rw [pE, mkPOp_a]; exact SK.zero_mem
        | succ r =>
          have heq : (⟨upP.{u} (pE (aVec (r + 1)))⟩ : ComplexSpace Ug.{u} PMod.{u}) =
              (((r : ℂ) + 1) * (1 - (r : ℂ))) • ⟨upP.{u} (aVec r)⟩ := by
            apply cs_ext; change upP.{u} (pE (aVec (r + 1))) = algebraMap ℂ Ug.{u} _ • upP.{u} (aVec r); rw [pE, mkPOp_a, pRep_algMap, upP_down]
          exact heq.symm ▸ SK.smul_mem _ (haK r (by omega))
      · rcases Finset.mem_image.mp h2 with ⟨m, hm, rfl⟩
        have hmle : m ≤ K := by have := Finset.mem_range.mp hm; omega
        cases m with
        | zero => change (⟨upP.{u} (pE (bVec 0))⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK; rw [pE, mkPOp_b]; exact haK 1 (by omega)
        | succ r =>
          have heq : (⟨upP.{u} (pE (bVec (r + 1)))⟩ : ComplexSpace Ug.{u} PMod.{u}) =
              ⟨upP.{u} (aVec (r + 2))⟩ +
                (((r : ℂ) + 1) * (-3 - (r : ℂ))) • ⟨upP.{u} (bVec r)⟩ := by
            apply cs_ext; change upP.{u} (pE (bVec (r + 1))) = upP.{u} (aVec (r + 2)) + algebraMap ℂ Ug.{u} _ • upP.{u} (bVec r); rw [pE, mkPOp_b, pRep_algMap, upP_down]; rfl
          exact heq.symm ▸ SK.add_mem (haK (r + 2) (by omega)) (SK.smul_mem _ (hbK r (by omega)))
    have hUn_stab : ∀ u : Un.{u}, ∀ z ∈ SK,
        (⟨ueaSubIncl nSub.{u} u • z.val⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK := by
      let A : Subalgebra ℂ Un.{u} :=
        { carrier := { u | ∀ z ∈ SK,
              (⟨ueaSubIncl nSub.{u} u • z.val⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK }
          mul_mem' := fun {u₁ u₂} h₁ h₂ z hz => by
            rw [map_mul, mul_smul]; exact h₁ _ (h₂ z hz)
          one_mem' := fun z hz => by rw [map_one, one_smul]; exact hz
          add_mem' := fun {u₁ u₂} h₁ h₂ z hz => by
            rw [map_add, add_smul]; exact SK.add_mem (h₁ z hz) (h₂ z hz)
          algebraMap_mem' := fun c z hz => by
            rw [AlgHom.commutes]; exact SK.smul_mem c hz }
      have htop : A = ⊤ := uea_top A (fun y z hz => by
        have hu : ueaSubIncl nSub.{u} (UniversalEnvelopingAlgebra.ι ℂ y) = ιg y.1 :=
          ueaSubIncl_ι nSub.{u} y
        rw [hu, pRep_ι, y.2.1, y.2.2, zero_smul, zero_smul, add_zero, add_zero]
        have heq : (⟨upP.{u} (y.1.down.ce • pE z.val.down)⟩ : ComplexSpace Ug.{u} PMod.{u}) =
            y.1.down.ce • ⟨upP.{u} (pE z.val.down)⟩ := by apply cs_ext; change _ = algebraMap ℂ Ug.{u} y.1.down.ce • upP.{u} (pE z.val.down); rw [pRep_algMap, upP_down]
        rw [heq]; exact SK.smul_mem _ (hE_stab z hz))
      intro u; exact eq_top_iff.mp htop (Algebra.mem_top (x := u))
    have hp_mem : (⟨p⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK := by
      have hf1 : ∀ s : ℕ →₀ ℂ, (∀ k ∈ s.support, k ≤ K) →
          (⟨upP.{u} (s, 0)⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK := fun s =>
        Finsupp.induction s (fun _ => SK.zero_mem) (fun k c s hks _ ih hle => by
          by_cases hc : c = 0
          · subst hc; simp only [single_zero, zero_add]
            exact ih (fun j hj => hle j (by simpa using hj))
          · have hkK' : k ≤ K := hle k (Finsupp.mem_support_iff.mpr
              (by simp [Finsupp.notMem_support_iff.mp hks, hc]))
            have heq : (⟨upP.{u} (single k c + s, (0 : ℕ →₀ ℂ))⟩ :
                ComplexSpace Ug.{u} PMod.{u}) = c • ⟨upP.{u} (aVec k)⟩ + ⟨upP.{u} (s, 0)⟩ := by
              apply cs_ext; change upP.{u} _ = (algebraMap ℂ Ug.{u} c) • upP.{u} _ + upP.{u} _; rw [pRep_algMap]; exact congrArg upP.{u} (Prod.ext (by simp [aVec, upP_down]) (by simp [aVec, upP_down]))
            rw [heq]; exact SK.add_mem (SK.smul_mem c (haK k (by omega)))
              (ih (fun j hj => hle j (Finsupp.mem_support_iff.mpr (by
                by_cases hjk : j = k
                · subst hjk; exact (hks hj).elim
                · simpa [single_eq_of_ne hjk] using Finsupp.mem_support_iff.mp hj)))))
      have hf2 : ∀ s : ℕ →₀ ℂ, (∀ m ∈ s.support, m ≤ K) →
          (⟨upP.{u} (0, s)⟩ : ComplexSpace Ug.{u} PMod.{u}) ∈ SK := fun s =>
        Finsupp.induction s (fun _ => SK.zero_mem) (fun m c s hms _ ih hle => by
          by_cases hc : c = 0
          · subst hc; simp only [single_zero, zero_add]
            exact ih (fun j hj => hle j (by simpa using hj))
          · have hmK : m ≤ K := hle m (Finsupp.mem_support_iff.mpr
              (by simp [Finsupp.notMem_support_iff.mp hms, hc]))
            have heq : (⟨upP.{u} ((0 : ℕ →₀ ℂ), single m c + s)⟩ :
                ComplexSpace Ug.{u} PMod.{u}) = c • ⟨upP.{u} (bVec m)⟩ + ⟨upP.{u} (0, s)⟩ := by
              apply cs_ext; change upP.{u} _ = (algebraMap ℂ Ug.{u} c) • upP.{u} _ + upP.{u} _; rw [pRep_algMap]; exact congrArg upP.{u} (Prod.ext (by simp [bVec, upP_down]) (by simp [bVec, upP_down]))
            rw [heq]; exact SK.add_mem (SK.smul_mem c (hbK m hmK))
              (ih (fun j hj => hle j (Finsupp.mem_support_iff.mpr (by
                by_cases hjm : j = m
                · subst hjm; exact (hms hj).elim
                · simpa [single_eq_of_ne hjm] using Finsupp.mem_support_iff.mp hj)))))
      have hsp : (⟨p⟩ : ComplexSpace Ug.{u} PMod.{u}) =
          ⟨upP.{u} (p.down.1, 0)⟩ + ⟨upP.{u} (0, p.down.2)⟩ := by
        exact cs_ext (ULift.ext _ _ (Prod.ext (add_zero _).symm (zero_add _).symm))
      rw [hsp]
      exact SK.add_mem
        (hf1 p.down.1 (fun k hk => (Finset.le_sup (f := id) hk).trans (le_max_left _ _)))
        (hf2 p.down.2 (fun m hm => (Finset.le_sup (f := id) hm).trans (le_max_right _ _)))
    have hsub : Submodule.span ℂ
        { y : ComplexSpace Ug.{u} PMod.{u} | ∃ u : Un.{u}, y.val = ueaSubIncl nSub.{u} u • p } ≤
        SK := by
      rw [Submodule.span_le]; rintro y ⟨u, hy⟩
      have : y = ⟨ueaSubIncl nSub.{u} u • p⟩ := by cases y; exact congrArg ComplexSpace.mk hy
      rw [this]; exact hUn_stab u ⟨p⟩ hp_mem
    have : FiniteDimensional ℂ SK := FiniteDimensional.span_of_finite ℂ gens.finite_toSet
    exact Submodule.finiteDimensional_of_le hsub

noncomputable def deltaOneSub : Submodule Ug.{u} PMod.{u} where
  carrier := { p | p.down.2 = 0 }
  add_mem' {p q} (hp : p.down.2 = 0) (hq : q.down.2 = 0) := by
    change p.down.2 + q.down.2 = 0; rw [hp, hq, add_zero]
  zero_mem' := rfl
  smul_mem' u := by
    let S : Subalgebra ℂ Ug.{u} :=
      { carrier := { u | ∀ p : PMod.{u}, p.down.2 = 0 → (u • p).down.2 = 0 }
        mul_mem' := fun {u₁ u₂} h₁ h₂ p hp => by rw [mul_smul]; exact h₁ _ (h₂ p hp)
        one_mem' := fun p hp => by rw [one_smul]; exact hp
        add_mem' := fun {u₁ u₂} h₁ h₂ p hp => by
          rw [add_smul]; change (u₁ • p).down.2 + (u₂ • p).down.2 = 0
          rw [h₁ p hp, h₂ p hp, add_zero]
        algebraMap_mem' := fun c p hp => by
          rw [pRep_algMap]; change c • p.down.2 = 0; rw [hp, smul_zero] }
    have hstab : ∀ T ∈ ({pE, pH, pF} : Set (Module.End ℂ PVec)),
        ∀ x : ℕ →₀ ℂ, (T (x, 0)).2 = 0 := by
      intro T hT x
      refine Finsupp.induction x (by change (T 0).2 = 0; rw [map_zero]; rfl) (fun k c s _ _ ih => ?_)
      have : (single k c + s, (0 : ℕ →₀ ℂ)) = c • aVec k + (s, 0) := by simp [aVec]
      rw [this, map_add, map_smul, Prod.snd_add, Prod.smul_snd, ih, add_zero]
      rcases hT with rfl | rfl | rfl
      · cases k
        · rw [pE, mkPOp_a]; exact smul_zero c
        · rw [pE, mkPOp_a]; simp [aVec]
      · rw [pH, mkPOp_a]; simp [aVec]
      · rw [pF, mkPOp_a]; simp [aVec]
    have htop : S = ⊤ := uea_top S (fun y p (hp : p.down.2 = 0) => by
      have hpeq : p.down = (p.down.1, 0) := Prod.ext rfl hp
      change ((ιg y) • p).down.2 = 0
      rw [pRep_ι, upP_down, hpeq]
      simp [hstab pE (Or.inl rfl), hstab pH (Or.inr (Or.inl rfl)),
        hstab pF (Or.inr (Or.inr rfl))])
    intro p hp; exact eq_top_iff.mp htop (Algebra.mem_top (x := u)) p hp

lemma pbw_verma_smul_check (μ : ℂ) {M : Type u} [AddCommGroup M] [Module Ug.{u} M]
    (f : (ℕ →₀ ℂ) ≃+ M)
    (hc : ∀ (c : ℂ) (s : ℕ →₀ ℂ), f (c • s) = algebraMap ℂ Ug.{u} c • f s)
    (hE : ∀ k : ℕ, ιg eEl.{u} • f (single k 1) =
      match k with
      | 0 => 0
      | r + 1 => f (single r (((r : ℂ) + 1) * (μ - (r : ℂ)))))
    (hH : ∀ k : ℕ, ιg hEl.{u} • f (single k 1) =
      f (single k (μ - 2 * (k : ℂ))))
    (hF : ∀ k : ℕ, ιg fEl.{u} • f (single k 1) = f (single (k + 1) 1)) :
    Nonempty (M ≃ₗ[Ug.{u}] InducedModule Sl2U.{u} bSub.{u} (OneDimBorelMod (borelChar μ))) := by
  let V1 := OneDimBorelMod (borelChar.{u} μ)

  let e1 : (ℕ →₀ ℂ) ≃+ PbwMod V1 :=
    { toFun := fun s => ⟨s.mapRange (fun c => (⟨ULift.up c⟩ : ComplexSpace Ub.{u} V1)) rfl⟩
      invFun := fun w => w.1.mapRange (fun z => z.val.down) rfl
      left_inv := fun s => by ext k; rfl
      right_inv := fun w => congrArg PbwMod.ofFinsupp (by ext k; rfl)
      map_add' := fun s₁ s₂ => congrArg PbwMod.ofFinsupp
        (Finsupp.mapRange_add (fun _ _ => rfl) s₁ s₂) }
  have he1_c : ∀ (c : ℂ) (s : ℕ →₀ ℂ), e1 (c • s) = algebraMap ℂ Ug.{u} c • e1 s := fun c s => by
    refine congrArg PbwMod.ofFinsupp ?_
    change (e1 (c • s)).1 = pbwRep V1 (algebraMap ℂ Ug.{u} c) (e1 s).1
    rw [AlgHom.commutes]; ext k
    change (⟨ULift.up (c * s k)⟩ : ComplexSpace Ub.{u} V1) = c • ⟨ULift.up (s k)⟩
    apply congrArg ComplexSpace.mk; apply ULift.ext
    change c * s k = borelChar μ (algebraMap ℂ Ub.{u} c) * s k
    rw [AlgHom.commutes]; rfl
  have he1_single : ∀ (k : ℕ) (c : ℂ),
      (e1 (single k c)).1 = single k ⟨ULift.up c⟩ :=
    fun k c => Finsupp.mapRange_single (hf := rfl)
  have hub_e : ∀ z : ComplexSpace Ub.{u} V1, ubEnd (ιb eB) z = 0 := fun z => by
    apply congrArg ComplexSpace.mk; apply ULift.ext
    change borelChar μ (ιb eB) * z.val.down = 0
    have : borelChar μ (ιb eB) = 0 :=
      (borelChar_apply_ι μ eB).trans (mul_zero μ)
    rw [this, zero_mul]
  have hub_h : ∀ z : ComplexSpace Ub.{u} V1, ubEnd (ιb hB) z = μ • z := fun z => by
    apply congrArg ComplexSpace.mk; apply ULift.ext
    change borelChar μ (ιb hB) * z.val.down = borelChar μ (algebraMap ℂ Ub.{u} μ) * z.val.down
    have h1 : borelChar μ (ιb hB) = μ :=
      (borelChar_apply_ι μ hB).trans (mul_one μ)
    rw [h1, AlgHom.commutes]; rfl
  let ψ : PbwMod V1 ≃+ M := e1.symm.trans f
  have hψ_smul : ∀ (u : Ug.{u}) (w : PbwMod V1), ψ (u • w) = u • ψ w := by
    have hψ_c : ∀ (c : ℂ) (s : ℕ →₀ ℂ), f (c • s) = algebraMap ℂ Ug.{u} c • f s := hc
    let S : Subalgebra ℂ Ug.{u} :=
      { carrier := { u | ∀ w, ψ (u • w) = u • ψ w }
        mul_mem' := fun {u₁ u₂} h₁ h₂ w => by rw [mul_smul, h₁, h₂, mul_smul]
        one_mem' := fun w => by rw [one_smul, one_smul]
        add_mem' := fun {u₁ u₂} h₁ h₂ w => by rw [add_smul, map_add, h₁, h₂, add_smul]
        algebraMap_mem' := fun c w => by
          obtain ⟨s, rfl⟩ := e1.surjective w
          rw [← he1_c]; simp only [ψ, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
          exact hψ_c c s }
    have htop : S = ⊤ := uea_top S (fun x w => by
      obtain ⟨s, rfl⟩ := e1.surjective w
      refine Finsupp.induction s (by simp) (fun k c t _ _ ih => ?_)
      rw [map_add, smul_add, map_add, map_add, smul_add, ih]; congr 1
      have hsc : single k c = c • single k (1 : ℂ) := by simp
      have hcomm_x : ∀ (r : ℂ) (q : PbwMod V1),
          ιg x • (algebraMap ℂ Ug.{u} r • q) = algebraMap ℂ Ug.{u} r • (ιg x • q) :=
        fun r q => by rw [← mul_smul, ← mul_smul, Algebra.commutes]
      have hcomm_m : ∀ (r : ℂ) (q : M),
          ιg x • (algebraMap ℂ Ug.{u} r • q) = algebraMap ℂ Ug.{u} r • (ιg x • q) :=
        fun r q => by rw [← mul_smul, ← mul_smul, Algebra.commutes]
      change ψ (ιg x • e1 _) = ιg x • ψ (e1 _)
      rw [hsc, he1_c, hcomm_x]
      have hpull : ∀ q : PbwMod V1, ψ (algebraMap ℂ Ug.{u} c • q) = algebraMap ℂ Ug.{u} c • ψ q :=
        S.algebraMap_mem c
      rw [hpull, hpull, hcomm_m]; congr 1

      have h1_eq : ψ (e1 (single k 1)) = f (single k 1) := by simp [ψ]
      rw [h1_eq]
      have he_k : ψ (⟨pbwE V1 (e1 (single k 1)).1⟩) =
          ιg eEl.{u} • f (single k 1) := by
        rw [hE k, he1_single]
        cases k with
        | zero =>
          have hz : (⟨pbwE V1 (single 0 ⟨ULift.up 1⟩)⟩ : PbwMod V1) = 0 :=
            congrArg PbwMod.ofFinsupp (by rw [pbwE_zero, hub_e, single_zero])
          rw [hz, map_zero]
        | succ r =>
          have hpb : (⟨pbwE V1 (single (r + 1) ⟨ULift.up 1⟩)⟩ : PbwMod V1) =
              e1 (single r (((r : ℂ) + 1) * (μ - (r : ℂ)))) := by
            apply congrArg PbwMod.ofFinsupp
            change _ = (e1 _).1; rw [he1_single]
            simp only [pbwE, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.comp_apply,
              LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
              Finsupp.lsingle_apply, hub_e, hub_h, single_zero, zero_add,
              Finsupp.smul_single, ← sub_smul, smul_smul]
            congr 1; apply congrArg ComplexSpace.mk; apply ULift.ext
            change borelChar μ (algebraMap ℂ Ub.{u} (((r : ℂ) + 1) * (μ - (r : ℂ)))) * 1 = _
            rw [AlgHom.commutes, mul_one]; rfl
          rw [hpb]; simp [ψ]
      have hh_k : ψ (⟨pbwH V1 (e1 (single k 1)).1⟩) =
          ιg hEl.{u} • f (single k 1) := by
        rw [hH k, he1_single]
        have hpb : (⟨pbwH V1 (single k ⟨ULift.up 1⟩)⟩ : PbwMod V1) =
            e1 (single k (μ - 2 * (k : ℂ))) := by
          apply congrArg PbwMod.ofFinsupp; change _ = (e1 _).1; rw [he1_single]
          simp only [pbwH, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, LinearMap.id_apply, Finsupp.lsingle_apply, hub_h, ← sub_smul]
          congr 1; apply congrArg ComplexSpace.mk; apply ULift.ext
          change borelChar μ (algebraMap ℂ Ub.{u} (μ - 2 * (k : ℂ))) * 1 = _
          rw [AlgHom.commutes, mul_one]; rfl
        rw [hpb]; simp [ψ]
      have hf_k : ψ (⟨pbwF V1 (e1 (single k 1)).1⟩) =
          ιg fEl.{u} • f (single k 1) := by
        rw [hF k, he1_single]
        have hpb : (⟨pbwF V1 (single k ⟨ULift.up 1⟩)⟩ : PbwMod V1) =
            e1 (single (k + 1) 1) := by
          apply congrArg PbwMod.ofFinsupp; change _ = (e1 _).1; rw [he1_single]; simp [pbwF]
        rw [hpb]; simp [ψ]
      have hdecomp_u : ιg x • e1 (single k 1) =
          algebraMap ℂ Ug.{u} x.down.ce • ⟨pbwE V1 (e1 (single k 1)).1⟩ +
            algebraMap ℂ Ug.{u} x.down.ch • ⟨pbwH V1 (e1 (single k 1)).1⟩ +
            algebraMap ℂ Ug.{u} x.down.cf • ⟨pbwF V1 (e1 (single k 1)).1⟩ := by
        apply congrArg PbwMod.ofFinsupp
        change pbwRep V1 (ιg x) _ =
          pbwRep V1 (algebraMap ℂ Ug.{u} x.down.ce) _ +
            pbwRep V1 (algebraMap ℂ Ug.{u} x.down.ch) _ +
            pbwRep V1 (algebraMap ℂ Ug.{u} x.down.cf) _
        simp only [AlgHom.commutes]; rw [pbwRep_ι]; rfl
      rw [hdecomp_u, map_add, map_add, S.algebraMap_mem, S.algebraMap_mem, S.algebraMap_mem,
        he_k, hh_k, hf_k]
      have hix : ιg x = algebraMap ℂ Ug.{u} x.down.ce * ιg eEl +
          algebraMap ℂ Ug.{u} x.down.ch * ιg hEl +
          algebraMap ℂ Ug.{u} x.down.cf * ιg fEl := by
        conv_lhs => rw [sl2_decomp x]
        unfold ιg; simp only [map_add, map_smul, Algebra.smul_def]
      rw [hix, add_smul, add_smul, mul_smul, mul_smul, mul_smul])
    intro u; exact eq_top_iff.mp htop (Algebra.mem_top (x := u))
  let ψL : PbwMod V1 ≃ₗ[Ug.{u}] M :=
    { ψ with map_smul' := hψ_smul }
  exact ⟨ψL.symm.trans (inducedEquivPbw V1).symm⟩

lemma pmod_hasVermaFlag : HasVermaFlag Sl2U.{u} hhb_sl2.{u} hnb_sl2.{u} PMod.{u} := by
  let F : Fin 3 → Submodule Ug.{u} PMod.{u} := ![⊥, deltaOneSub.{u}, ⊤]
  refine ⟨2, F, rfl, rfl, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact le_rfl | exact bot_le | exact le_top |
      exact (absurd (Fin.le_def.mp hij) (by norm_num))
  · intro k; fin_cases k
    ·
      refine ⟨cartanWeight 1, borelChar 1, borelChar_isWeight 1, ?_⟩
      let Q0 := ↥(F 1) ⧸ (F 0).comap (F 1).subtype
      have hF1 : F 1 = deltaOneSub.{u} := rfl
      let f0 : (ℕ →₀ ℂ) ≃+ Q0 :=
        { toFun := fun s => Submodule.Quotient.mk ⟨upP.{u} (s, 0), rfl⟩
          invFun := QuotientAddGroup.lift ((F 0).comap (F 1).subtype).toAddSubgroup
            { toFun := fun p => p.1.down.1
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
            (fun p hp => by
              have h0 : p.1 = 0 := (Submodule.mem_bot Ug.{u}).mp hp
              change p.1.down.1 = 0; rw [h0]; rfl)
          left_inv := fun s => rfl
          right_inv := fun q => Submodule.Quotient.induction_on _ q (fun p => by
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext; apply ULift.ext
            exact Prod.ext rfl p.2.symm)
          map_add' := fun s₁ s₂ => by
            rw [← Submodule.Quotient.mk_add]
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext
            exact congrArg upP.{u} (Prod.ext rfl (add_zero 0).symm) }
      refine pbw_verma_smul_check (M := Q0) 1 f0 (fun c s => ?_) (fun r => ?_)
        (fun r => ?_) (fun r => ?_)
      · change Submodule.Quotient.mk _ = Submodule.Quotient.mk (algebraMap ℂ Ug.{u} c • _)
        apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change upP.{u} (c • s, 0) = algebraMap ℂ Ug.{u} c • upP.{u} (s, 0)
        rw [pRep_algMap]; exact congrArg upP.{u} (Prod.ext rfl (smul_zero c).symm)
      · have ha_mem : upP.{u} (aVec r) ∈ F 1 := rfl
        change Submodule.Quotient.mk (⟨ιg eEl.{u} • upP.{u} (aVec r), (F 1).smul_mem _ ha_mem⟩ : ↥(F 1)) = _
        cases r with
        | zero =>
          have : ιg eEl.{u} • (upP.{u} (aVec 0) : PMod.{u}) = 0 := by
            rw [pRep_ι]; exact congrArg upP.{u} (by simp [eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, pE, mkPOp_a, upP_down])
          simp [this]
        | succ r =>
          apply congrArg Submodule.Quotient.mk; apply Subtype.ext
          change ιg eEl.{u} • upP.{u} (aVec (r + 1)) = _
          rw [pRep_ι]; exact congrArg upP.{u} (by simp only [eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, one_smul, zero_smul, add_zero]; rw [pE, mkPOp_a]; simp [aVec])
      · apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change ιg hEl.{u} • upP.{u} (aVec r) = _
        rw [pRep_ι]; exact congrArg upP.{u} (by simp only [hEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, zero_smul, one_smul, zero_add, add_zero]; rw [pH, mkPOp_a]; simp [aVec])
      · apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change ιg fEl.{u} • upP.{u} (aVec r) = _
        rw [pRep_ι]; exact congrArg upP.{u} (by simp only [fEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, zero_smul, one_smul, zero_add]; rw [pF, mkPOp_a]; rfl)
    ·
      refine ⟨cartanWeight (-3), borelChar (-3), borelChar_isWeight (-3), ?_⟩
      let Q1 := ↥(F 2) ⧸ (F 1).comap (F 2).subtype
      let f1 : (ℕ →₀ ℂ) ≃+ Q1 :=
        { toFun := fun s => Submodule.Quotient.mk ⟨upP.{u} (0, s), trivial⟩
          invFun := QuotientAddGroup.lift ((F 1).comap (F 2).subtype).toAddSubgroup
            { toFun := fun p => p.1.down.2
              map_zero' := rfl
              map_add' := fun _ _ => rfl }
            (fun _ hp => hp)
          left_inv := fun _ => rfl
          right_inv := fun q => Submodule.Quotient.induction_on _ q (fun p => by
            rw [Submodule.Quotient.eq]
            show ((⟨upP.{u} (0, p.1.down.2), trivial⟩ : ↥(F 2)) - p).1.down.2 = 0
            exact sub_self p.1.down.2)
          map_add' := fun s₁ s₂ => by
            rw [← Submodule.Quotient.mk_add]
            apply congrArg Submodule.Quotient.mk; apply Subtype.ext
            exact congrArg upP.{u} (Prod.ext (add_zero 0).symm rfl) }
      refine pbw_verma_smul_check (M := Q1) (-3) f1 (fun c s => ?_) (fun r => ?_)
        (fun r => ?_) (fun r => ?_)
      · apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change upP.{u} (0, c • s) = algebraMap ℂ Ug.{u} c • upP.{u} (0, s)
        rw [pRep_algMap]; exact congrArg upP.{u} (Prod.ext (smul_zero c).symm rfl)
      · have hb_mem : ιg eEl.{u} • upP.{u} (bVec r) ∈ F 2 := trivial
        change Submodule.Quotient.mk (⟨ιg eEl.{u} • upP.{u} (bVec r), hb_mem⟩ : ↥(F 2)) = _
        cases r with
        | zero =>
          exact (Submodule.Quotient.mk_eq_zero _).mpr (by
            show (ιg eEl.{u} • upP.{u} (bVec 0)).down.2 = 0
            rw [pRep_ι]; simp only [eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, one_smul, zero_smul, add_zero]; rw [pE, mkPOp_b]; rfl)
        | succ r =>
          have h0_mem : upP.{u} (0, single r (((r : ℂ) + 1) * (-3 - (r : ℂ)))) ∈ F 2 := trivial
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk (⟨_, h0_mem⟩ : ↥(F 2))
          rw [Submodule.Quotient.eq]
          show (ιg eEl.{u} • (upP.{u} (bVec (r + 1)) : PMod.{u}) -
            upP.{u} (0, single r (((r : ℂ) + 1) * (-3 - (r : ℂ))))).down.2 = 0
          rw [pRep_ι]; simp only [eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, one_smul, zero_smul, add_zero]; rw [pE, mkPOp_b]; change (aVec (r + 2) + _).2 - _ = 0; simp [aVec, bVec, upP_down]
      · apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change ιg hEl.{u} • upP.{u} (bVec r) = _
        rw [pRep_ι]; exact congrArg upP.{u} (by simp only [hEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, zero_smul, one_smul, zero_add, add_zero]; rw [pH, mkPOp_b]; simp [bVec])
      · apply congrArg Submodule.Quotient.mk; apply Subtype.ext
        change ιg fEl.{u} • upP.{u} (bVec r) = _
        rw [pRep_ι]; exact congrArg upP.{u} (by simp only [fEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down, zero_smul, one_smul, zero_add]; rw [pF, mkPOp_b]; rfl)

def eigSub {W : Type*} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W) (μ : ℂ) :
    Submodule ℂ W where
  carrier := { w | T w = μ • w }
  add_mem' {x y} (hx : T x = μ • x) (hy : T y = μ • y) := by
    change T (x + y) = μ • (x + y); rw [map_add, hx, hy, smul_add]
  zero_mem' := by change T 0 = μ • 0; rw [map_zero, smul_zero]
  smul_mem' c {x} (hx : T x = μ • x) := by
    change T (c • x) = μ • (c • x); rw [map_smul, hx, smul_comm]

lemma pH_apply_coords (p : PVec) :
    (∀ k, (pH p).1 k = (1 - 2 * (k : ℂ)) * p.1 k) ∧
    (∀ m, (pH p).2 m = (-3 - 2 * (m : ℂ)) * p.2 m) := by
  have h1 : ∀ x : ℕ →₀ ℂ, ∀ k, (pH (x, 0)).1 k = (1 - 2 * (k : ℂ)) * x k ∧
      (pH (x, 0)).2 k = 0 := fun x =>
    Finsupp.induction x (fun k => by have h0 : pH (0, 0) = 0 := map_zero pH; rw [h0]; simp)
      (fun j c s _ _ ih k => by
        have hsp : (single j c + s, (0 : ℕ →₀ ℂ)) = c • aVec j + (s, 0) := by simp [aVec]
        rw [hsp, map_add, map_smul]
        have ha_j : pH (aVec j) = (1 - 2 * (j : ℂ)) • aVec j := mkPOp_a _ _ j
        rw [ha_j]
        refine ⟨?_, by simp [aVec, (ih k).2]⟩
        change c * ((1 - 2 * (j : ℂ)) * (single j (1 : ℂ)) k) + (pH (s, 0)).1 k =
          (1 - 2 * (k : ℂ)) * ((single j c) k + s k)
        rw [(ih k).1]
        by_cases hkj : k = j
        · subst hkj; simp; ring
        · simp [single_eq_of_ne hkj])
  have h2 : ∀ y : ℕ →₀ ℂ, ∀ m, (pH (0, y)).1 m = 0 ∧
      (pH (0, y)).2 m = (-3 - 2 * (m : ℂ)) * y m := fun y =>
    Finsupp.induction y (fun m => by have h0 : pH (0, 0) = 0 := map_zero pH; rw [h0]; simp)
      (fun j c s _ _ ih m => by
        have hsp : ((0 : ℕ →₀ ℂ), single j c + s) = c • bVec j + (0, s) := by simp [bVec]
        rw [hsp, map_add, map_smul]
        have hb_j : pH (bVec j) = (-3 - 2 * (j : ℂ)) • bVec j := mkPOp_b _ _ j
        rw [hb_j]
        refine ⟨by simp [bVec, (ih m).1], ?_⟩
        change c * ((-3 - 2 * (j : ℂ)) * (single j (1 : ℂ)) m) + (pH (0, s)).2 m =
          (-3 - 2 * (m : ℂ)) * ((single j c) m + s m)
        rw [(ih m).2]
        by_cases hmj : m = j
        · subst hmj; simp; ring
        · simp [single_eq_of_ne hmj])
  have hsp : p = (p.1, 0) + (0, p.2) := Prod.ext (add_zero _).symm (zero_add _).symm
  refine ⟨fun k => ?_, fun m => ?_⟩
  · conv_lhs => rw [hsp, map_add]
    simp [(h1 p.1 k).1, (h2 p.2 k).1]
  · conv_lhs => rw [hsp, map_add]
    simp [(h1 p.1 m).2, (h2 p.2 m).2]

lemma eigSub_pH_above_one (r : ℕ) : eigSub pH (1 + 2 * ((r : ℂ) + 1)) = ⊥ := by
  rw [eq_bot_iff]; intro p (hp : pH p = _)
  obtain ⟨h1, h2⟩ := pH_apply_coords p
  refine Prod.ext (Finsupp.ext (fun k => ?_)) (Finsupp.ext (fun m => ?_))
  · have hk : (1 - 2 * (k : ℂ)) * p.1 k = (1 + 2 * ((r : ℂ) + 1)) * p.1 k := by
      rw [← h1 k, hp]; rfl
    have hne : (1 - 2 * (k : ℂ)) - (1 + 2 * ((r : ℂ) + 1)) ≠ 0 := by
      have hre : ((1 - 2 * (k : ℂ)) - (1 + 2 * ((r : ℂ) + 1))).re ≠ 0 := by
        simp; linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]
      exact fun h => hre (by rw [h, Complex.zero_re])
    exact (mul_eq_zero.mp (by linear_combination hk : ((1 - 2 * (k : ℂ)) - (1 + 2 * ((r : ℂ) + 1))) * p.1 k = 0)).resolve_left hne
  · have hm : (-3 - 2 * (m : ℂ)) * p.2 m = (1 + 2 * ((r : ℂ) + 1)) * p.2 m := by
      rw [← h2 m, hp]; rfl
    have hne : (-3 - 2 * (m : ℂ)) - (1 + 2 * ((r : ℂ) + 1)) ≠ 0 := by
      have hre : ((-3 - 2 * (m : ℂ)) - (1 + 2 * ((r : ℂ) + 1))).re ≠ 0 := by
        simp; linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) r]
      exact fun h => hre (by rw [h, Complex.zero_re])
    exact (mul_eq_zero.mp (by linear_combination hm : ((-3 - 2 * (m : ℂ)) - (1 + 2 * ((r : ℂ) + 1))) * p.2 m = 0)).resolve_left hne

lemma eigSub_pH_eq_span_a (k₀ : Fin 2) :
    eigSub pH (1 - 2 * ((k₀ : ℕ) : ℂ)) = Submodule.span ℂ {aVec k₀} := by
  apply le_antisymm
  · intro p (hp : pH p = _)
    obtain ⟨h1, h2⟩ := pH_apply_coords p
    have hp_eq : p = (p.1 k₀) • aVec k₀ := by
      refine Prod.ext (Finsupp.ext (fun k => ?_)) (Finsupp.ext (fun m => ?_))
      · by_cases hk : k = k₀
        · subst hk; simp [aVec]
        · simp only [aVec, Prod.smul_fst, Finsupp.smul_single, smul_eq_mul, mul_one,
            single_eq_of_ne hk]
          have he : (1 - 2 * (k : ℂ)) * p.1 k = (1 - 2 * ((k₀ : ℕ) : ℂ)) * p.1 k := by
            rw [← h1 k, hp]; rfl
          have hne : (1 - 2 * (k : ℂ)) - (1 - 2 * ((k₀ : ℕ) : ℂ)) ≠ 0 := by
            intro h
            have hre := congrArg Complex.re h
            simp at hre
            have : (k : ℝ) = ((k₀ : ℕ) : ℝ) := by linarith
            exact hk (Nat.cast_injective this)
          exact (mul_eq_zero.mp (by linear_combination he :
            ((1 - 2 * (k : ℂ)) - (1 - 2 * ((k₀ : ℕ) : ℂ))) * p.1 k = 0)).resolve_left hne
      · simp only [aVec, Prod.smul_snd, smul_zero, Finsupp.coe_zero, Pi.zero_apply]
        have he : (-3 - 2 * (m : ℂ)) * p.2 m = (1 - 2 * ((k₀ : ℕ) : ℂ)) * p.2 m := by
          rw [← h2 m, hp]; rfl
        have hne : (-3 - 2 * (m : ℂ)) - (1 - 2 * ((k₀ : ℕ) : ℂ)) ≠ 0 := by
          intro h
          have hre := congrArg Complex.re h
          simp at hre
          have hk0 : ((k₀ : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ k₀.2
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact (mul_eq_zero.mp (by linear_combination he :
          ((-3 - 2 * (m : ℂ)) - (1 - 2 * ((k₀ : ℕ) : ℂ))) * p.2 m = 0)).resolve_left hne
    rw [hp_eq]; exact Submodule.smul_mem _ _ (subset_span rfl)
  · rw [Submodule.span_singleton_le_iff_mem]; change pH (aVec k₀) = _; rw [pH, mkPOp_a]

lemma pbwH_coeff {V : Type u} [AddCommGroup V] [Module Ub.{u} V]
    (w : PbwSpace V) (k : ℕ) :
    (pbwH V w) k = ubEnd (ιb hB) (w k) - (2 * (k : ℂ)) • w k := by
  refine Finsupp.induction w (by simp) (fun j v s _ _ ih => ?_)
  rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ih, map_add, smul_add]
  simp only [pbwH, Finsupp.lsum_single, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.id_apply, Finsupp.lsingle_apply]
  by_cases hkj : k = j
  · subst hkj; simp; abel
  · simp [single_eq_of_ne hkj]

lemma mem_eigSub_pbwH_iff {V : Type u} [AddCommGroup V] [Module Ub.{u} V]
    (w : PbwSpace V) (μ : ℂ) :
    w ∈ eigSub (pbwH V) μ ↔ ∀ k : ℕ, w k ∈ eigSub (ubEnd (V := V) (ιb hB)) (μ + 2 * (k : ℂ)) := by
  refine ⟨fun (hw : pbwH V w = μ • w) k => ?_, fun hk => Finsupp.ext (fun k => ?_)⟩
  · have := congrArg (fun f : PbwSpace V => f k) hw
    rw [pbwH_coeff, Finsupp.smul_apply] at this
    change ubEnd (ιb hB) (w k) = (μ + 2 * (k : ℂ)) • w k
    rw [add_smul, ← this]; abel
  · rw [pbwH_coeff, Finsupp.smul_apply]
    have h := hk k; change ubEnd (ιb hB) (w k) = (μ + 2 * (k : ℂ)) • w k at h
    rw [h, add_smul, add_sub_cancel_right]

lemma ubEnd_eB_shift {V : Type u} [AddCommGroup V] [Module Ub.{u} V]
    {μ : ℂ} {v : ComplexSpace Ub.{u} V} (hv : v ∈ eigSub (ubEnd (V := V) (ιb hB)) μ) :
    ubEnd (ιb eB) v ∈ eigSub (ubEnd (V := V) (ιb hB)) (μ + 2) := by
  change ubEnd (ιb hB) (ubEnd (ιb eB) v) = (μ + 2) • ubEnd (ιb eB) v
  have h1 := LinearMap.congr_fun (ub_commutator_HE (V := V)) v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at h1
  have hv' : ubEnd (ιb hB) v = μ • v := hv
  rw [show ubEnd (ιb hB) (ubEnd (ιb eB) v) = ubEnd (ιb eB) (ubEnd (ιb hB) v) +
    (2 : ℂ) • ubEnd (ιb eB) v by rw [← h1]; abel, hv', map_smul, add_smul]

theorem sl2_not_inductionDense : ¬ IsInductionDense Sl2U.{u} hhb_sl2.{u} hnb_sl2.{u} := by
  intro hdense
  obtain ⟨V, instAG, instMod, hVcb, ⟨Θ⟩⟩ :=
    hdense PMod.{u} pmod_memCatO.{u} pmod_hasVermaFlag.{u}
  let _ : AddCommGroup V := instAG
  let _ : Module Ub.{u} V := instMod
  have _ : FiniteDimensional ℂ (ComplexSpace Ub.{u} V) := hVcb.1
  let Ξ : PbwMod V ≃ₗ[Ug.{u}] PMod.{u} := (inducedEquivPbw V).symm.trans Θ

  let Φ : PbwSpace V ≃ₗ[ℂ] PVec :=
    { toFun := fun w => (Ξ ⟨w⟩).down
      invFun := fun p => (Ξ.symm (upP.{u} p)).1
      left_inv := fun w => congrArg PbwMod.toFinsupp (Ξ.symm_apply_apply ⟨w⟩)
      right_inv := fun p => congrArg ULift.down (Ξ.apply_symm_apply (upP.{u} p))
      map_add' := fun w₁ w₂ => congrArg ULift.down (Ξ.map_add ⟨w₁⟩ ⟨w₂⟩)
      map_smul' := fun c w => by
        have hc : (⟨c • w⟩ : PbwMod V) = algebraMap ℂ Ug.{u} c • ⟨w⟩ :=
          congrArg PbwMod.ofFinsupp (by
            change c • w = pbwRep V (algebraMap ℂ Ug.{u} c) w; rw [AlgHom.commutes]; rfl)
        change (Ξ ⟨c • w⟩).down = c • (Ξ ⟨w⟩).down
        rw [hc, Ξ.map_smul, pRep_algMap, upP_down] }
  have hΦ_E : ∀ w : PbwSpace V, Φ (pbwE V w) = pE (Φ w) := fun w => by
    have he : (⟨pbwE V w⟩ : PbwMod V) = ιg eEl.{u} • ⟨w⟩ :=
      congrArg PbwMod.ofFinsupp (by
        change _ = pbwRep V (ιg eEl.{u}) w; rw [pbwRep_ι]
        change _ = ((1 : ℂ) • pbwE V + (0 : ℂ) • pbwH V + (0 : ℂ) • pbwF V) w; simp)
    change (Ξ ⟨pbwE V w⟩).down = pE (Ξ ⟨w⟩).down
    rw [he, Ξ.map_smul, pRep_ι]; simp [eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down]
  have hΦ_H : ∀ w : PbwSpace V, Φ (pbwH V w) = pH (Φ w) := fun w => by
    have hh : (⟨pbwH V w⟩ : PbwMod V) = ιg hEl.{u} • ⟨w⟩ :=
      congrArg PbwMod.ofFinsupp (by
        change _ = pbwRep V (ιg hEl.{u}) w; rw [pbwRep_ι]
        change _ = ((0 : ℂ) • pbwE V + (1 : ℂ) • pbwH V + (0 : ℂ) • pbwF V) w; simp)
    change (Ξ ⟨pbwH V w⟩).down = pH (Ξ ⟨w⟩).down
    rw [hh, Ξ.map_smul, pRep_ι]; simp [hEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, upP_down]
  have hΦ_eig : ∀ μ : ℂ, Nonempty (↥(eigSub (pbwH V) μ) ≃ₗ[ℂ] ↥(eigSub pH μ)) := fun μ =>
    ⟨LinearEquiv.ofBijective
      { toFun := fun w => ⟨Φ w.1, by change pH (Φ w.1) = μ • Φ w.1; rw [← hΦ_H, w.2, map_smul]⟩
        map_add' := fun x y => Subtype.ext (Φ.map_add x.1 y.1)
        map_smul' := fun c x => Subtype.ext (Φ.map_smul c x.1) }
      ⟨fun x y h => Subtype.ext (Φ.injective (congrArg Subtype.val h)),
       fun p => ⟨⟨Φ.symm p.1, by
          change pbwH V (Φ.symm p.1) = μ • Φ.symm p.1
          apply Φ.injective; rw [hΦ_H, map_smul, Φ.apply_symm_apply]; exact p.2⟩,
        Subtype.ext (Φ.apply_symm_apply p.1)⟩⟩⟩
  let HV := ubEnd (V := V) (ιb hB)

  have hV_above : ∀ r : ℕ, eigSub HV (1 + 2 * ((r : ℂ) + 1)) = ⊥ := fun r => by
    rw [eq_bot_iff]; intro v hv
    have hw : single 0 v ∈ eigSub (pbwH V) (1 + 2 * ((r : ℂ) + 1)) := by
      rw [mem_eigSub_pbwH_iff]; intro k
      by_cases hk : k = 0
      · subst hk; simpa using hv
      · rw [single_eq_of_ne hk]; exact Submodule.zero_mem _
    obtain ⟨eμ⟩ := hΦ_eig (1 + 2 * ((r : ℂ) + 1))
    have hp : (eμ ⟨single 0 v, hw⟩).1 ∈ (⊥ : Submodule ℂ PVec) := by
      rw [← eigSub_pH_above_one r]; exact (eμ _).2
    have h0 : (⟨single 0 v, hw⟩ : ↥(eigSub (pbwH V) _)) = 0 :=
      eμ.injective (by rw [map_zero]; exact Subtype.ext ((Submodule.mem_bot _).mp hp))
    simpa using congrArg (fun f : PbwSpace V => f 0) (congrArg Subtype.val h0)

  have ha_ne : ∀ k : ℕ, aVec k ≠ 0 := fun k h =>
    (one_ne_zero (α := ℂ)) (by simpa [aVec] using congrArg (fun p : PVec => p.1 k) h)
  have hfr_p1 : Module.finrank ℂ ↥(eigSub pH 1) = 1 := by
    have h1 := eigSub_pH_eq_span_a 0
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero] at h1
    rw [h1, finrank_span_singleton (ha_ne 0)]
  have hfr_pm1 : Module.finrank ℂ ↥(eigSub pH (-1)) = 1 := by
    have h1 := eigSub_pH_eq_span_a 1
    simp only [Fin.val_one, Nat.cast_one] at h1
    rw [show (1 : ℂ) - 2 * 1 = -1 by norm_num] at h1
    rw [h1, finrank_span_singleton (ha_ne 1)]
  have heq_V1 : Nonempty (↥(eigSub HV 1) ≃ₗ[ℂ] ↥(eigSub (pbwH V) 1)) := by
    refine ⟨LinearEquiv.ofBijective
      { toFun := fun v => ⟨single 0 v.1, (mem_eigSub_pbwH_iff _ 1).mpr (fun k => by
            by_cases hk : k = 0
            · subst hk; simpa only [single_eq_same, Nat.cast_zero, mul_zero, add_zero] using v.2
            · rw [single_eq_of_ne hk]; exact Submodule.zero_mem _)⟩
        map_add' := fun x y => Subtype.ext (single_add 0 x.1 y.1)
        map_smul' := fun c x => Subtype.ext ((Finsupp.smul_single c 0 x.1).symm) }
      ⟨fun x y h => Subtype.ext (by
          simpa using congrArg (fun f : PbwSpace V => f 0) (congrArg Subtype.val h)),
       fun w => ⟨⟨w.1 0, by simpa using (mem_eigSub_pbwH_iff w.1 1).mp w.2 0⟩, by
          apply Subtype.ext; apply Finsupp.ext; intro k
          cases k with
          | zero => exact single_eq_same
          | succ r =>
            change (single 0 (w.1 0)) (r + 1) = w.1 (r + 1)
            rw [single_eq_of_ne (Nat.succ_ne_zero r)]
            have hwk := (mem_eigSub_pbwH_iff w.1 1).mp w.2 (r + 1)
            rw [Nat.cast_add, Nat.cast_one, hV_above r] at hwk
            exact ((Submodule.mem_bot _).mp hwk).symm⟩⟩⟩
  have hfr_V1 : Module.finrank ℂ ↥(eigSub HV 1) = 1 := by
    obtain ⟨eV1⟩ := heq_V1; obtain ⟨e1⟩ := hΦ_eig 1
    rw [(eV1.trans e1).finrank_eq, hfr_p1]

  have hV_m1 : eigSub HV (-1) = ⊥ := by
    obtain ⟨em1⟩ := hΦ_eig (-1)
    have hfr_wm1 : Module.finrank ℂ ↥(eigSub (pbwH V) (-1)) = 1 := by
      rw [em1.finrank_eq, hfr_pm1]
    have : FiniteDimensional ℂ ↥(eigSub (pbwH V) (-1)) :=
      Module.finite_of_finrank_pos (by omega)
    let j1 : ↥(eigSub HV 1) →ₗ[ℂ] ↥(eigSub (pbwH V) (-1)) :=
      { toFun := fun v => ⟨single 1 v.1, (mem_eigSub_pbwH_iff _ (-1)).mpr (fun k => by
            by_cases hk : k = 1
            · subst hk; rw [single_eq_same, show (-1 : ℂ) + 2 * ((1 : ℕ) : ℂ) = 1 by norm_num]; exact v.2
            · rw [single_eq_of_ne hk]; exact Submodule.zero_mem _)⟩
        map_add' := fun x y => Subtype.ext (single_add 1 x.1 y.1)
        map_smul' := fun c x => Subtype.ext ((Finsupp.smul_single c 1 x.1).symm) }
    have hj1_inj : Function.Injective j1 := fun x y h => Subtype.ext
      (by simpa [j1] using congrArg (fun f : PbwSpace V => f 1) (congrArg Subtype.val h))
    have hrange_fr : Module.finrank ℂ (LinearMap.range j1) = 1 := by
      rw [LinearMap.finrank_range_of_inj hj1_inj, hfr_V1]
    have hrange_top : LinearMap.range j1 = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrange_fr.trans hfr_wm1.symm)
    rw [eq_bot_iff]; intro v hv
    let w0 : ↥(eigSub (pbwH V) (-1)) := ⟨single 0 v,
      (mem_eigSub_pbwH_iff _ (-1)).mpr (fun k => by
        by_cases hk : k = 0
        · subst hk; simpa using hv
        · rw [single_eq_of_ne hk]; exact Submodule.zero_mem _)⟩
    obtain ⟨u, hu⟩ : w0 ∈ LinearMap.range j1 := by rw [hrange_top]; trivial
    have h0 := congrArg (fun f : PbwSpace V => f 0) (congrArg Subtype.val hu)
    simpa [j1, w0] using h0.symm

  let w : PbwSpace V := Φ.symm (bVec 0)
  have hw_eig : w ∈ eigSub (pbwH V) (-3) := by
    change pbwH V (Φ.symm (bVec 0)) = (-3 : ℂ) • Φ.symm (bVec 0)
    apply Φ.injective; rw [hΦ_H, map_smul, Φ.apply_symm_apply, pH, mkPOp_b]; simp
  have hwk_all := (mem_eigSub_pbwH_iff w (-3)).mp hw_eig
  have hEw_single : ∀ k : ℕ, pbwE V (single k (w k)) = 0 := by
    intro k
    match k with
    | 0 =>
      have h0 : w 0 ∈ eigSub HV (-3) := by simpa using hwk_all 0
      have he0 : ubEnd (ιb eB) (w 0) = 0 := by
        have := ubEnd_eB_shift h0
        rw [show (-3 : ℂ) + 2 = -1 by ring, hV_m1] at this
        exact (Submodule.mem_bot _).mp this
      rw [pbwE_zero, he0, single_zero]
    | 1 =>
      have h1 : w 1 = 0 := by
        have := hwk_all 1
        rw [show (-3 : ℂ) + 2 * ((1 : ℕ) : ℂ) = -1 by norm_num, hV_m1] at this
        exact (Submodule.mem_bot _).mp this
      rw [h1, single_zero, map_zero]
    | 2 =>
      have h2 : w 2 ∈ eigSub HV 1 := by
        have := hwk_all 2
        rwa [show (-3 : ℂ) + 2 * ((2 : ℕ) : ℂ) = 1 by norm_num] at this
      have he2 : ubEnd (ιb eB) (w 2) = 0 := by
        have := ubEnd_eB_shift h2
        have hV3 : eigSub HV 3 = ⊥ := by
          have h0 := hV_above 0
          rwa [show (1 : ℂ) + 2 * (((0 : ℕ) : ℂ) + 1) = 3 by norm_num] at h0
        rw [show (1 : ℂ) + 2 = 3 by norm_num, hV3] at this
        exact (Submodule.mem_bot _).mp this
      have hh2 : HV (w 2) - (1 : ℂ) • w 2 = 0 := by
        change HV (w 2) = (1 : ℂ) • w 2 at h2; rw [h2, sub_self]
      rw [pbwE_succ V 1, Nat.cast_one]
      rw [he2, hh2, single_zero, single_zero, smul_zero, add_zero]
    | r + 3 =>
      have hr : w (r + 3) = 0 := by
        have := hwk_all (r + 3)
        have heq : (-3 : ℂ) + 2 * (((r + 3 : ℕ) : ℂ)) = 1 + 2 * ((r : ℂ) + 1) := by
          push_cast; ring
        rw [heq, hV_above r] at this
        exact (Submodule.mem_bot _).mp this
      rw [hr, single_zero, map_zero]
  have hEw : pbwE V w = 0 := by
    have hsum : ∀ s : PbwSpace V, (∀ k, pbwE V (single k (s k)) = 0) → pbwE V s = 0 := by
      intro s; refine Finsupp.induction s (fun _ => map_zero _) (fun k v t hkt _ ih hall => ?_)
      have hk0 : pbwE V (single k v) = 0 := by
        have := hall k
        rwa [Finsupp.add_apply, single_eq_same, Finsupp.notMem_support_iff.mp hkt,
          add_zero] at this
      rw [map_add, hk0, zero_add]
      refine ih (fun j => ?_)
      by_cases hjk : j = k
      · subst hjk; rw [Finsupp.notMem_support_iff.mp hkt, single_zero, map_zero]
      · have := hall j
        rwa [Finsupp.add_apply, single_eq_of_ne hjk, zero_add] at this
    exact hsum w hEw_single
  have hcontra : aVec 1 = 0 := by
    calc aVec 1 = pE (bVec 0) := by rw [pE, mkPOp_b]
      _ = pE (Φ w) := by rw [Φ.apply_symm_apply]
      _ = Φ (pbwE V w) := (hΦ_E w).symm
      _ = 0 := by rw [hEw, map_zero]
  exact ha_ne 1 hcontra

end MO251975Disproof

namespace MO251975Noeth

open scoped BigOperators

universe u

def ordMonAux {U : Type u} [Ring U] {d : ℕ} (x : Fin d → U) (α : Fin d →₀ ℕ) :
    List (Fin d) → U
  | [] => 1
  | i :: l => (x i) ^ (α i) * ordMonAux x α l

def ordMon {U : Type u} [Ring U] {d : ℕ} (x : Fin d → U) (α : Fin d →₀ ℕ) : U :=
  ordMonAux x α (List.finRange d)

def mdeg {d : ℕ} (α : Fin d →₀ ℕ) : ℕ :=
  Finset.univ.sum (fun i => α i)

lemma mdeg_zero {d : ℕ} : mdeg (0 : Fin d →₀ ℕ) = 0 := by simp [mdeg]

lemma mdeg_add {d : ℕ} (α β : Fin d →₀ ℕ) : mdeg (α + β) = mdeg α + mdeg β := by
  simp [mdeg, Finset.sum_add_distrib]

lemma mdeg_single {d : ℕ} (i : Fin d) (n : ℕ) : mdeg (single i n) = n := by
  simp [mdeg, Finsupp.single_apply]

lemma ordMon_zero {U : Type u} [Ring U] {d : ℕ} (x : Fin d → U) :
    ordMon x 0 = 1 := by
  unfold ordMon
  induction (List.finRange d) with
  | nil => rfl
  | cons i l ih => simp [ordMonAux, ih]

lemma ordMon_single_one {U : Type u} [Ring U] {d : ℕ} (x : Fin d → U) (i : Fin d) :
    ordMon x (single i 1) = x i := by
  have haux : ∀ l : List (Fin d), l.Nodup →
      ordMonAux x (single i 1) l = if i ∈ l then x i else 1 := by
    intro l; induction l with
    | nil => intro _; simp [ordMonAux]
    | cons j l ih =>
      intro hnd
      rcases List.nodup_cons.mp hnd with ⟨hjl, hndl⟩
      simp only [ordMonAux, ih hndl, List.mem_cons]
      by_cases hij : i = j
      · subst hij; simp [hjl]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, single_eq_of_ne hji]
  simpa [ordMon, List.mem_finRange] using haux (List.finRange d) (List.nodup_finRange d)

def pbwFilt {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U) (k : ℕ) :
    Submodule ℂ U :=
  Submodule.span ℂ { u | ∃ α : Fin d →₀ ℕ, mdeg α ≤ k ∧ u = ordMon x α }

lemma ordMon_mem_pbwFilt {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    {α : Fin d →₀ ℕ} {k : ℕ} (h : mdeg α ≤ k) : ordMon x α ∈ pbwFilt x k :=
  subset_span ⟨α, h, rfl⟩

lemma one_mem_pbwFilt {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U) (k : ℕ) :
    (1 : U) ∈ pbwFilt x k := by
  rw [← ordMon_zero x]; exact ordMon_mem_pbwFilt x (by simp [mdeg_zero])

lemma pbwFilt_mono {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    {j k : ℕ} (h : j ≤ k) : pbwFilt x j ≤ pbwFilt x k :=
  Submodule.span_mono (fun _ ⟨α, hα, e⟩ => ⟨α, hα.trans h, e⟩)

lemma gen_mem_pbwFilt_one {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    (i : Fin d) : x i ∈ pbwFilt x 1 := by
  rw [← ordMon_single_one x i]; exact ordMon_mem_pbwFilt x (by simp [mdeg_single])

lemma gen_mul_ordMon_sub_mem {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    (hcomm : ∀ i j : Fin d, x i * x j - x j * x i ∈ pbwFilt x 1) :
    ∀ (k : ℕ) (i : Fin d) (α : Fin d →₀ ℕ), mdeg α = k →
      x i * ordMon x α - ordMon x (α + single i 1) ∈ pbwFilt x k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>

    have hgen_mul : ∀ m < k, ∀ (j : Fin d) (u : U), u ∈ pbwFilt x m →
        x j * u ∈ pbwFilt x (m + 1) := by
      intro m hmk j u hu
      refine span_induction (fun _ ⟨β, hβ, e⟩ => ?_)
        (by rw [mul_zero]; exact (pbwFilt x (m + 1)).zero_mem)
        (fun a b _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
        (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hu
      rw [e]
      have hsub := pbwFilt_mono x (hβ.trans (Nat.le_succ m)) (ih (mdeg β) (lt_of_le_of_lt hβ hmk)
        j β rfl)
      have hord : ordMon x (β + single j 1) ∈ pbwFilt x (m + 1) :=
        ordMon_mem_pbwFilt x (by rw [mdeg_add, mdeg_single]; omega)
      have hsum := add_mem hsub hord
      rwa [sub_add_cancel] at hsum
    have hf1_mul : ∀ m < k, ∀ v ∈ pbwFilt x 1, ∀ u ∈ pbwFilt x m,
        v * u ∈ pbwFilt x (m + 1) := by
      intro m hmk v hv u hu
      refine span_induction (fun _ ⟨γ, hγ, e⟩ => ?_)
        (by rw [zero_mul]; exact (pbwFilt x (m + 1)).zero_mem)
        (fun a b _ _ ha hb => by rw [add_mul]; exact add_mem ha hb)
        (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hv
      rw [e]
      by_cases h0 : mdeg γ = 0
      · have hγ0 : γ = 0 := by
          ext r; simp only [Finsupp.coe_zero, Pi.zero_apply]
          exact Finset.sum_eq_zero_iff.mp h0 r (Finset.mem_univ r)
        rw [hγ0, ordMon_zero, one_mul]; exact pbwFilt_mono x (Nat.le_succ m) hu
      · have h1 : mdeg γ = 1 := by omega
        obtain ⟨j, hj1⟩ : ∃ j : Fin d, γ j = 1 := by
          by_contra hall; push Not at hall
          have hex : ∃ j : Fin d, γ j ≠ 0 := by
            by_contra hzero; push Not at hzero; apply h0
            exact Finset.sum_eq_zero (fun r _ => hzero r)
          rcases hex with ⟨j, hj0⟩
          have hj2 : 2 ≤ γ j := by have := hall j; omega
          have hle : γ j ≤ mdeg γ := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
          omega
        have hγ_eq : γ = single j 1 := by
          ext r
          by_cases hrj : r = j
          · subst hrj; simpa using hj1
          · simp only [single_eq_of_ne hrj]
            by_contra hne
            have hsum2 : γ j + γ r ≤ mdeg γ := by
              rw [← Finset.sum_pair (Ne.symm hrj)]
              exact Finset.sum_le_sum_of_subset (fun _ _ => Finset.mem_univ _)
            omega
        rw [hγ_eq, ordMon_single_one]
        exact hgen_mul m hmk j u hu
    intro i α hα

    have hpow_comm : ∀ (j : Fin d) (n : ℕ) (w : U) (mw : ℕ),
        n + mw ≤ k → w ∈ pbwFilt x mw →
        x i * ((x j) ^ n * w) - (x j) ^ n * (x i * w) ∈ pbwFilt x (n + mw) := by
      intro j n; induction n with
      | zero => intro w mw _ _; simp [(pbwFilt x _).zero_mem]
      | succ n ihn =>
        intro w mw hle hw
        have hpow_mem : ∀ r : ℕ, r + mw < k → (x j) ^ r * w ∈ pbwFilt x (r + mw) := by
          intro r; induction r with
          | zero => intro _; simpa using hw
          | succ r ihr =>
            intro hlt
            rw [pow_succ', mul_assoc, show r + 1 + mw = (r + mw) + 1 by omega]
            exact hgen_mul (r + mw) (by omega) j _ (ihr (by omega))
        have hlt : n + mw < k := by omega
        have ht1 : (x i * x j - x j * x i) * ((x j) ^ n * w) ∈ pbwFilt x (n + 1 + mw) := by
          rw [show n + 1 + mw = (n + mw) + 1 by omega]
          exact hf1_mul (n + mw) hlt _ (hcomm i j) _ (hpow_mem n hlt)
        have ht2 : x j * (x i * ((x j) ^ n * w) - (x j) ^ n * (x i * w)) ∈
            pbwFilt x (n + 1 + mw) := by
          rw [show n + 1 + mw = (n + mw) + 1 by omega]
          exact hgen_mul (n + mw) hlt j _ (ihn w mw (by omega) hw)
        have hdiff : x i * ((x j) ^ (n + 1) * w) - (x j) ^ (n + 1) * (x i * w) =
            (x i * x j - x j * x i) * ((x j) ^ n * w) +
              x j * (x i * ((x j) ^ n * w) - (x j) ^ n * (x i * w)) := by
          simp only [pow_succ', sub_mul, mul_sub, mul_assoc]; abel
        rw [hdiff]; exact add_mem ht1 ht2

    have hlist : ∀ l : List (Fin d), l.Sublist (List.finRange d) → l.Nodup → i ∈ l →
        (l.map (fun r => α r)).sum ≤ k →
        x i * ordMonAux x α l - ordMonAux x (α + single i 1) l ∈
          pbwFilt x (l.map (fun r => α r)).sum := by
      intro l; induction l with
      | nil => intro _ _ hi; exact (List.not_mem_nil hi).elim
      | cons j l ihl =>
        intro hsubl hnd hil hsum
        rcases List.nodup_cons.mp hnd with ⟨hjl, hndl⟩
        by_cases hij : i = j
        · subst hij
          have htail : ordMonAux x (α + single i 1) l = ordMonAux x α l := by
            clear hsum hil ihl hnd hsubl
            induction l with
            | nil => rfl
            | cons r l ihr =>
              have hne : r ≠ i := fun e => hjl (e ▸ List.mem_cons_self)
              have hnl : i ∉ l := fun m => hjl (List.mem_cons_of_mem r m)
              rcases List.nodup_cons.mp hndl with ⟨_, hndl'⟩
              simp [ordMonAux, single_eq_of_ne hne, ihr hndl' hnl]
          simp only [ordMonAux, Finsupp.add_apply, single_eq_same, htail, pow_succ',
            mul_assoc, sub_self]
          exact Submodule.zero_mem _
        · have hil' : i ∈ l := (List.mem_cons.mp hil).resolve_left hij
          have hji : j ≠ i := Ne.symm hij
          simp only [ordMonAux, List.map_cons, List.sum_cons, Finsupp.add_apply,
            single_eq_of_ne hji, add_zero]
          let mw := (l.map (fun r => α r)).sum
          have hw_mem : ordMonAux x α l ∈ pbwFilt x mw := by
            let β : Fin d →₀ ℕ :=
              Finsupp.equivFunOnFinite.symm (fun r => if r ∈ l then α r else 0)
            have hsub_eq : ∀ (s big : List (Fin d)), s.Sublist big → big.Nodup →
                (∀ r ∈ big, r ∉ s → β r = 0) → ordMonAux x β big = ordMonAux x β s := by
              intro s big hsb; induction hsb with
              | slnil => intro _ _; rfl
              | cons a hsb ihs =>
                intro hnb h0
                rcases List.nodup_cons.mp hnb with ⟨hab, hnb'⟩
                have ha0 : β a = 0 := h0 a List.mem_cons_self (fun m => hab (hsb.subset m))
                simp [ordMonAux, ha0, ihs hnb' (fun r hr hrs => h0 r (List.mem_cons_of_mem a hr) hrs)]
              | cons_cons a hsb ihs =>
                intro hnb h0
                rcases List.nodup_cons.mp hnb with ⟨hab, hnb'⟩
                simp only [ordMonAux]; congr 1
                exact ihs hnb' (fun r hr hrs => h0 r (List.mem_cons_of_mem a hr) (fun m =>
                  hrs ((List.mem_cons.mp m).resolve_left (fun e => hab (e ▸ hr)))))
            have hon : ∀ s : List (Fin d), (∀ r ∈ s, r ∈ l) →
                ordMonAux x α s = ordMonAux x β s := by
              intro s; induction s with
              | nil => intro _; rfl
              | cons r s ihs =>
                intro hs
                have hβr : β r = α r := by simp [β, hs r List.mem_cons_self]
                simp [ordMonAux, hβr, ihs (fun t ht => hs t (List.mem_cons_of_mem r ht))]
            have hord_eq : ordMonAux x α l = ordMon x β :=
              (hon l (fun _ h => h)).trans
                (hsub_eq l (List.finRange d) (((List.sublist_cons_self j l).trans hsubl))
                  (List.nodup_finRange d) (fun r _ hrs => by simp [β, hrs])).symm
            have hdegβ : mdeg β = mw := by
              unfold mdeg mw
              rw [← List.sum_toFinset _ hndl]
              calc Finset.univ.sum (fun r => if r ∈ l then α r else 0)
                  = (Finset.univ.filter (fun r => r ∈ l)).sum (fun r => α r) :=
                      (Finset.sum_filter _ _).symm
                _ = l.toFinset.sum (fun r => α r) := by
                      congr 1; ext r; simp
            rw [hord_eq]; exact ordMon_mem_pbwFilt x (le_of_eq hdegβ)
          have hc1 := hpow_comm j (α j) (ordMonAux x α l) mw hsum hw_mem
          have hsum' : α j + mw ≤ k := hsum
          have hsub_l := ihl ((List.sublist_cons_self j l).trans hsubl) hndl hil' (by omega)
          have hpow_sub : ∀ n : ℕ, n + mw ≤ k →
              ∀ u ∈ pbwFilt x mw, (x j) ^ n * u ∈ pbwFilt x (n + mw) := by
            intro n; induction n with
            | zero => intro _ u hu; simpa using hu
            | succ n ihn =>
              intro hle u hu
              by_cases hn0 : n + mw < k
              · rw [pow_succ', mul_assoc, show n + 1 + mw = (n + mw) + 1 by omega]
                exact hgen_mul (n + mw) hn0 j _ (ihn (by omega) u hu)
              · omega
          have hc2 : (x j) ^ (α j) *
              (x i * ordMonAux x α l - ordMonAux x (α + single i 1) l) ∈
              pbwFilt x (α j + mw) := hpow_sub (α j) hsum _ hsub_l
          have htot := add_mem hc1 hc2
          have hid : (x i * ((x j) ^ (α j) * ordMonAux x α l) -
                (x j) ^ (α j) * (x i * ordMonAux x α l)) +
              (x j) ^ (α j) * (x i * ordMonAux x α l - ordMonAux x (α + single i 1) l) =
              x i * ((x j) ^ (α j) * ordMonAux x α l) -
                (x j) ^ (α j) * ordMonAux x (α + single i 1) l := by
            rw [mul_sub]; abel
          rwa [hid] at htot
    have hsum_all : ((List.finRange d).map (fun r => α r)).sum = k := by
      rw [← hα]; unfold mdeg
      exact (Fin.sum_univ_def (fun r => α r)).symm
    have hres := hlist (List.finRange d) (List.Sublist.refl _) (List.nodup_finRange d) (List.mem_finRange i)
      (le_of_eq hsum_all)
    rwa [hsum_all] at hres

lemma gen_mul_pbwFilt {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    (hcomm : ∀ i j : Fin d, x i * x j - x j * x i ∈ pbwFilt x 1)
    (i : Fin d) (k : ℕ) {u : U} (hu : u ∈ pbwFilt x k) :
    x i * u ∈ pbwFilt x (k + 1) := by
  refine span_induction (fun _ ⟨α, hα, e⟩ => ?_)
    (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun a b _ _ ha hb => by rw [mul_add]; exact add_mem ha hb)
    (fun c a _ ha => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha) hu
  rw [e]
  have h1 := pbwFilt_mono x (hα.trans (Nat.le_succ k)) (gen_mul_ordMon_sub_mem x hcomm _ i α rfl)
  have h2 : ordMon x (α + single i 1) ∈ pbwFilt x (k + 1) :=
    ordMon_mem_pbwFilt x (by rw [mdeg_add, mdeg_single]; omega)
  have h3 := add_mem h1 h2
  rwa [sub_add_cancel] at h3

lemma ordMon_mul_ordMon_sub_mem {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    (hcomm : ∀ i j : Fin d, x i * x j - x j * x i ∈ pbwFilt x 1) :
    ∀ (p : ℕ) (α β : Fin d →₀ ℕ), mdeg α = p →
      ∀ m : ℕ, p + mdeg β = m + 1 →
        ordMon x α * ordMon x β - ordMon x (α + β) ∈ pbwFilt x m := by
  intro p; induction p with
  | zero =>
    intro α β hα m _
    have hα0 : α = 0 := by
      ext r; exact Finset.sum_eq_zero_iff.mp hα r (Finset.mem_univ r)
    rw [hα0, ordMon_zero, one_mul, zero_add, sub_self]; exact Submodule.zero_mem _
  | succ p ihp =>
    intro α β hα m hm

    have hex : ∃ i : Fin d, 0 < α i := by
      by_contra hall; push Not at hall
      have : mdeg α = 0 := Finset.sum_eq_zero (fun r _ => Nat.eq_zero_of_le_zero (hall r))
      omega
    let P : Fin d → Prop := fun i => 0 < α i
    let _ : DecidablePred P := fun i => inferInstanceAs (Decidable (0 < α i))
    have hex_nat : ∃ n : ℕ, ∃ hn : n < d, 0 < α ⟨n, hn⟩ := by
      rcases hex with ⟨⟨n, hn⟩, h⟩; exact ⟨n, hn, h⟩
    let n₀ := Nat.find hex_nat
    obtain ⟨hn₀, hpos₀⟩ := Nat.find_spec hex_nat
    let i₀ : Fin d := ⟨n₀, hn₀⟩
    have hpos₀' : 0 < α i₀ := hpos₀
    have hmin : ∀ j : Fin d, j < i₀ → α j = 0 := fun j hj => by
      by_contra hne
      exact Nat.find_min hex_nat hj ⟨j.2, Nat.pos_of_ne_zero hne⟩
    let α' : Fin d →₀ ℕ := α - single i₀ 1
    have hα_eq : α = α' + single i₀ 1 := by
      ext r; by_cases h : r = i₀
      · subst h; simp only [α', Finsupp.tsub_apply, Finsupp.add_apply, single_eq_same]; omega
      · simp [α', single_eq_of_ne h]
    have hdeg' : mdeg α' = p := by
      have := congrArg mdeg hα_eq; rw [mdeg_add, mdeg_single] at this; omega
    have hfac : ordMon x α = x i₀ * ordMon x α' := by
      have haux : ∀ l : List (Fin d), l.Pairwise (· < ·) →
          (∀ j ∈ l, j < i₀ → α j = 0) → i₀ ∈ l →
          ordMonAux x α l = x i₀ * ordMonAux x α' l := by
        intro l; induction l with
        | nil => intro _ _ h; exact (List.not_mem_nil h).elim
        | cons j l ihl =>
          intro hpw hlt hil
          rcases List.pairwise_cons.mp hpw with ⟨hjl, hpw'⟩
          by_cases hij : i₀ = j
          · subst hij
            have htail : ordMonAux x α' l = ordMonAux x α l := by
              clear ihl hil hlt hpw
              induction l with
              | nil => rfl
              | cons r l ihr =>
                have hne : r ≠ i₀ := ne_of_gt (hjl r List.mem_cons_self)
                rcases List.pairwise_cons.mp hpw' with ⟨_, hpw''⟩
                simp [ordMonAux, α', single_eq_of_ne hne,
                  ihr hpw'' (fun t ht => hjl t (List.mem_cons_of_mem r ht))]
            have hsub1 : α i₀ = α' i₀ + 1 := by
              simp only [α', Finsupp.tsub_apply, single_eq_same]; omega
            simp only [ordMonAux, htail]; rw [hsub1, pow_succ', mul_assoc]
          · have hil' : i₀ ∈ l := (List.mem_cons.mp hil).resolve_left hij
            have hjlt : j < i₀ := hjl i₀ hil'
            have hj0 : α j = 0 := hlt j List.mem_cons_self hjlt
            have hj0' : α' j = 0 := by simp [α', hj0]
            simp [ordMonAux, hj0, hj0', ihl hpw'
              (fun t ht => hlt t (List.mem_cons_of_mem j ht)) hil']
      exact haux (List.finRange d) (List.pairwise_lt_finRange d) (fun j _ => hmin j)
        (List.mem_finRange i₀)
    by_cases hm0 : p + mdeg β = 0
    · have hp0 : p = 0 := by omega
      have hβ0 : mdeg β = 0 := by omega
      have hα'0 : α' = 0 := by ext r; exact Finset.sum_eq_zero_iff.mp (hdeg'.trans hp0) r (Finset.mem_univ r)
      have hβ_eq : β = 0 := by ext r; exact Finset.sum_eq_zero_iff.mp hβ0 r (Finset.mem_univ r)
      rw [hα_eq, hα'0, hβ_eq, zero_add, add_zero, ordMon_zero, mul_one, sub_self]
      exact Submodule.zero_mem _
    · have hm_pos : ∃ m' : ℕ, p + mdeg β = m' + 1 := ⟨p + mdeg β - 1, by omega⟩
      rcases hm_pos with ⟨m', hm'⟩
      have hm_eq : m = m' + 1 := by omega
      have ht1 : x i₀ * (ordMon x α' * ordMon x β - ordMon x (α' + β)) ∈ pbwFilt x m := by
        rw [hm_eq]; exact gen_mul_pbwFilt x hcomm i₀ m' (ihp α' β hdeg' m' hm')
      have ht2 : x i₀ * ordMon x (α' + β) - ordMon x ((α' + β) + single i₀ 1) ∈
          pbwFilt x m :=
        gen_mul_ordMon_sub_mem x hcomm m i₀ (α' + β) (by rw [mdeg_add, hdeg']; omega)
      have hadd_eq : (α' + β) + single i₀ 1 = α + β := by
        rw [hα_eq]; ext r; simp [add_comm, add_left_comm]
      rw [hadd_eq] at ht2
      have htot := add_mem ht1 ht2
      have hid : x i₀ * (ordMon x α' * ordMon x β - ordMon x (α' + β)) +
          (x i₀ * ordMon x (α' + β) - ordMon x (α + β)) =
          ordMon x α * ordMon x β - ordMon x (α + β) := by
        rw [hfac, mul_sub, mul_assoc]; abel
      rwa [hid] at htot

noncomputable def pbwSym {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U) :
    MvPolynomial (Fin d) ℂ →ₗ[ℂ] U where
  toFun p := p.support.sum (fun α => MvPolynomial.coeff α p • ordMon x α)
  map_add' p q := by
    classical
    let S := p.support ∪ q.support
    have hsub1 : (p + q).support ⊆ S := Finsupp.support_add
    have hp : p.support.sum (fun α => MvPolynomial.coeff α p • ordMon x α) =
        S.sum (fun α => MvPolynomial.coeff α p • ordMon x α) :=
      Finset.sum_subset Finset.subset_union_left (fun α _ h => by
        rw [show MvPolynomial.coeff α p = 0 from Finsupp.notMem_support_iff.mp h, zero_smul])
    have hq : q.support.sum (fun α => MvPolynomial.coeff α q • ordMon x α) =
        S.sum (fun α => MvPolynomial.coeff α q • ordMon x α) :=
      Finset.sum_subset Finset.subset_union_right (fun α _ h => by
        rw [show MvPolynomial.coeff α q = 0 from Finsupp.notMem_support_iff.mp h, zero_smul])
    have hpq : (p + q).support.sum (fun α => MvPolynomial.coeff α (p + q) • ordMon x α) =
        S.sum (fun α => MvPolynomial.coeff α (p + q) • ordMon x α) :=
      Finset.sum_subset hsub1 (fun α _ h => by
        rw [show MvPolynomial.coeff α (p + q) = 0 from Finsupp.notMem_support_iff.mp h, zero_smul])
    rw [hpq, hp, hq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun α _ => by rw [MvPolynomial.coeff_add, add_smul])
  map_smul' r p := by
    classical
    change (r • p).support.sum _ = r • p.support.sum _; rw [Finset.smul_sum]
    refine (Finset.sum_subset Finsupp.support_smul (fun α _ h => by
      rw [show MvPolynomial.coeff α (r • p) = 0 from Finsupp.notMem_support_iff.mp h,
        zero_smul])).trans ?_
    exact Finset.sum_congr rfl (fun α _ => by rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul])

lemma pbwSym_monomial {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    (α : Fin d →₀ ℕ) (c : ℂ) :
    pbwSym x (MvPolynomial.monomial α c) = c • ordMon x α := by
  classical
  change (MvPolynomial.monomial α c).support.sum _ = _
  refine (Finset.sum_subset Finsupp.support_single_subset (fun β _ h => by
    rw [show MvPolynomial.coeff β (MvPolynomial.monomial α c) = 0 from
      Finsupp.notMem_support_iff.mp h, zero_smul])).trans ?_
  simp [MvPolynomial.coeff_monomial]

lemma pbwSym_C {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U) (c : ℂ) :
    pbwSym x (MvPolynomial.C c) = algebraMap ℂ U c := by
  rw [← MvPolynomial.monomial_zero', pbwSym_monomial, ordMon_zero, Algebra.algebraMap_eq_smul_one]

lemma pbwSym_homog_mem {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    {p : MvPolynomial (Fin d) ℂ} {k : ℕ} (hp : p.IsHomogeneous k) :
    pbwSym x p ∈ pbwFilt x k := by
  classical
  rw [p.as_sum, map_sum]
  refine Submodule.sum_mem _ (fun α hα => ?_)
  rw [pbwSym_monomial]
  have hdeg : mdeg α = k := by
    have h1 : (α.weight 1 : ℕ) = k := hp (Finsupp.mem_support_iff.mp hα)
    rw [← h1]; rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp [mdeg]
  exact Submodule.smul_mem _ _ (ordMon_mem_pbwFilt x (le_of_eq hdeg))

lemma pbwSym_mul_sub_mem {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    (hcomm : ∀ i j : Fin d, x i * x j - x j * x i ∈ pbwFilt x 1)
    {p q : MvPolynomial (Fin d) ℂ} {a b m : ℕ}
    (hp : p.IsHomogeneous a) (hq : q.IsHomogeneous b) (hab : a + b = m + 1) :
    pbwSym x p * pbwSym x q - pbwSym x (p * q) ∈ pbwFilt x m := by
  classical
  have hdeg_of : ∀ {r : MvPolynomial (Fin d) ℂ} {n : ℕ}, r.IsHomogeneous n →
      ∀ α ∈ r.support, mdeg α = n := fun hr α hα => by
    have h1 : (α.weight 1 : ℕ) = _ := hr (Finsupp.mem_support_iff.mp hα)
    rw [← h1]; rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]; simp [mdeg]
  have hpeq : pbwSym x p * pbwSym x q - pbwSym x (p * q) =
      p.support.sum (fun α => q.support.sum (fun β =>
        pbwSym x (MvPolynomial.monomial α (MvPolynomial.coeff α p)) *
          pbwSym x (MvPolynomial.monomial β (MvPolynomial.coeff β q)) -
        pbwSym x (MvPolynomial.monomial α (MvPolynomial.coeff α p) *
          MvPolynomial.monomial β (MvPolynomial.coeff β q)))) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_comm
  rw [hpeq]
  refine Submodule.sum_mem _ (fun α hα => Submodule.sum_mem _ (fun β hβ => ?_))
  rw [MvPolynomial.monomial_mul, pbwSym_monomial, pbwSym_monomial, pbwSym_monomial,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← smul_sub]
  exact Submodule.smul_mem _ _
    (ordMon_mul_ordMon_sub_mem x hcomm a α β (hdeg_of hp α hα) m
      (by rw [hdeg_of hq β hβ, hab]))

lemma pbwFilt_succ_decomp {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    {k : ℕ} {u : U} (hu : u ∈ pbwFilt x (k + 1)) :
    ∃ p : MvPolynomial (Fin d) ℂ, p.IsHomogeneous (k + 1) ∧ u - pbwSym x p ∈ pbwFilt x k := by
  refine span_induction (fun _ ⟨α, hα, e⟩ => ?_)
    ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simp [Submodule.zero_mem _]⟩
    (fun a b _ _ ⟨pa, hpa, ha⟩ ⟨pb, hpb, hb⟩ =>
      ⟨pa + pb, hpa.add hpb, by
        have h := add_mem ha hb
        have hid : (a - pbwSym x pa) + (b - pbwSym x pb) = (a + b) - pbwSym x (pa + pb) := by
          rw [map_add]; abel
        rwa [hid] at h⟩)
    (fun c a _ ⟨pa, hpa, ha⟩ =>
      ⟨c • pa, by rw [Algebra.smul_def, ← zero_add (k + 1)]; exact (MvPolynomial.isHomogeneous_C _ c).mul hpa, by
        have h := Submodule.smul_mem _ c ha
        rwa [smul_sub, ← map_smul] at h⟩) hu
  rw [e]
  by_cases hle : mdeg α ≤ k
  · exact ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, by simpa using ordMon_mem_pbwFilt x hle⟩
  · have heq : mdeg α = k + 1 := by omega
    refine ⟨MvPolynomial.monomial α 1, MvPolynomial.isHomogeneous_monomial 1 (by
      rw [← heq, Finsupp.degree_eq_sum]; simp [mdeg]), ?_⟩
    rw [pbwSym_monomial, one_smul, sub_self]; exact Submodule.zero_mem _

lemma homComp_self {d k : ℕ} {p : MvPolynomial (Fin d) ℂ} (hp : p.IsHomogeneous k) :
    homogeneousComponent k p = p := by
  simp [MvPolynomial.homogeneousComponent_of_mem hp]

lemma homComp_ne {d k n : ℕ} {p : MvPolynomial (Fin d) ℂ} (hp : p.IsHomogeneous k) (h : n ≠ k) :
    homogeneousComponent n p = 0 := by
  simp [MvPolynomial.homogeneousComponent_of_mem hp, h]

theorem isNoetherianRing_of_pbw {U : Type u} [Ring U] [Algebra ℂ U] {d : ℕ} (x : Fin d → U)
    (hcomm : ∀ i j : Fin d, x i * x j - x j * x i ∈ pbwFilt x 1)
    (hexh : ∀ u : U, ∃ k : ℕ, u ∈ pbwFilt x k) :
    IsNoetherianRing U := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let leadRel (k : ℕ) (p : MvPolynomial (Fin d) ℂ) (y : U) : Prop :=
    p.IsHomogeneous k ∧ y ∈ I ∧
      ((k = 0 ∧ y = pbwSym x p) ∨ (∃ m : ℕ, k = m + 1 ∧ y - pbwSym x p ∈ pbwFilt x m))
  let S : Set (MvPolynomial (Fin d) ℂ) := { p | ∃ k y, leadRel k p y }
  have hfgJ : (Ideal.span S).FG := IsNoetherian.noetherian (Ideal.span S)
  rcases hfgJ with ⟨G, hG⟩

  have hG_sub : ∀ g ∈ G, ∃ Fg : Finset (MvPolynomial (Fin d) ℂ),
      (↑Fg : Set _) ⊆ S ∧ g ∈ Ideal.span (↑Fg : Set _) := fun g hg => by
    have hgS : g ∈ Ideal.span S := hG ▸ subset_span hg
    refine span_induction (fun s hs => ⟨{s}, by simpa using hs,
        subset_span (by simp)⟩)
      ⟨∅, by simp, Submodule.zero_mem _⟩
      (fun a b _ _ ⟨Fa, hFa, ha⟩ ⟨Fb, hFb, hb⟩ =>
        ⟨Fa ∪ Fb, by simp [Finset.coe_union, hFa, hFb],
          add_mem (Ideal.span_mono (by simp [Finset.coe_union]) ha)
            (Ideal.span_mono (by simp [Finset.coe_union]) hb)⟩)
      (fun r a _ ⟨Fa, hFa, ha⟩ => ⟨Fa, hFa, Submodule.smul_mem _ r ha⟩) hgS
  choose Fg hFgS hFg_mem using fun g : G => hG_sub g.1 g.2
  let F : Finset (MvPolynomial (Fin d) ℂ) := G.attach.biUnion Fg
  have hFS : (↑F : Set (MvPolynomial (Fin d) ℂ)) ⊆ S := by
    intro p hp
    simp only [F, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.iUnion_true,
      Set.mem_iUnion] at hp
    rcases hp with ⟨g, hpg⟩; exact hFgS g hpg
  have hS_le : S ⊆ (Ideal.span (↑F : Set (MvPolynomial (Fin d) ℂ)) : Set _) := by
    have hGle : Ideal.span (↑G : Set _) ≤ Ideal.span ((F : Set (MvPolynomial (Fin d) ℂ))) := by
      rw [Ideal.span_le]; intro g hg
      refine Ideal.span_mono ?_ (hFg_mem ⟨g, hg⟩)
      intro p hp; exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⟨g, hg⟩, Finset.mem_attach _ _, hp⟩)
    intro s hs; exact hGle (hG.symm ▸ subset_span hs)
  choose kf yf hrel using fun f : ↥F => hFS (Finset.mem_coe.mpr f.2)
  let gens : Finset U := Finset.univ.image yf
  let I₀ : Ideal U := Ideal.span (↑gens : Set U)
  have hI₀_le : I₀ ≤ I := by
    rw [Ideal.span_le]; intro u hu
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨f, _, rfl⟩
    exact (hrel f).2.1
  have hyf_mem : ∀ f : F, yf f ∈ I₀ := fun f =>
    subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem yf (Finset.mem_univ f)))

  have hspanF : ∀ p ∈ Ideal.span (↑F : Set (MvPolynomial (Fin d) ℂ)),
      ∃ q : F → MvPolynomial (Fin d) ℂ, p = Finset.univ.sum (fun f : F => q f * f.1) := by
    intro p hp
    refine span_induction
      (fun s hs => ⟨fun f => if f = ⟨s, hs⟩ then 1 else 0, by simp⟩)
      ⟨0, by simp⟩
      (fun a b _ _ ⟨qa, ha⟩ ⟨qb, hb⟩ =>
        ⟨qa + qb, by simp [ha, hb, add_mul, Finset.sum_add_distrib]⟩)
      (fun r a _ ⟨qa, ha⟩ =>
        ⟨fun f => r * qa f, by simp [ha, mul_assoc, Finset.mul_sum]⟩) hp

  have hind : ∀ (k : ℕ) (y : U), y ∈ I → y ∈ pbwFilt x k → y ∈ I₀ := by
    intro k; induction k with
    | zero =>
      intro y hy hy0
      have h0c : ∃ c : ℂ, y = algebraMap ℂ U c := by
        refine span_induction (fun _ ⟨α, hα, e⟩ => ?_)
          ⟨0, (map_zero _).symm⟩
          (fun a b _ _ ⟨ca, ha⟩ ⟨cb, hb⟩ => ⟨ca + cb, by rw [ha, hb, map_add]⟩)
          (fun c a _ ⟨ca, ha⟩ => ⟨c * ca, by rw [ha, map_mul, Algebra.smul_def]⟩) hy0
        have hα0 : α = 0 := by
          ext r; exact Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hα) r (Finset.mem_univ r)
        exact ⟨1, by rw [e, hα0, ordMon_zero, map_one]⟩
      rcases h0c with ⟨c, rfl⟩
      have hCS : MvPolynomial.C (σ := Fin d) c ∈ S :=
        ⟨0, algebraMap ℂ U c, MvPolynomial.isHomogeneous_C _ c, hy,
          Or.inl ⟨rfl, (pbwSym_C x c).symm⟩⟩
      obtain ⟨q, hq⟩ := hspanF _ (hS_le hCS)
      have hhom0 := congrArg (homogeneousComponent 0) hq
      rw [homComp_self (MvPolynomial.isHomogeneous_C (Fin d) c), map_sum] at hhom0
      have hterm0 : ∀ f : F, homogeneousComponent 0 (q f * f.1) =
          if kf f = 0 then homogeneousComponent 0 (q f) * f.1 else 0 := fun f => by
        by_cases hkf : kf f = 0
        · simp only [hkf, ↓reduceIte]
          have hf0 : f.1.IsHomogeneous 0 := hkf ▸ (hrel f).1
          obtain ⟨cf, hcf⟩ : ∃ cf : ℂ, f.1 = MvPolynomial.C cf :=
            ⟨MvPolynomial.coeff 0 f.1, by
              conv_lhs => rw [f.1.as_sum]
              rw [Finset.sum_eq_single 0]
              · rw [MvPolynomial.monomial_zero']
              · intro α hα hne
                exfalso; apply hne; ext r
                have h1 : (α.weight 1 : ℕ) = 0 := hf0 (Finsupp.mem_support_iff.mp hα)
                rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
                simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
                exact Finset.sum_eq_zero_iff.mp h1 r (Finset.mem_univ r)
              · intro h0
                have hc0 : MvPolynomial.coeff 0 f.1 = 0 := Finsupp.notMem_support_iff.mp h0
                rw [hc0, map_zero]⟩
          rw [hcf, mul_comm, MvPolynomial.homogeneousComponent_C_mul, mul_comm]
        · simp only [hkf, ↓reduceIte]
          rw [(q f).as_sum, Finset.sum_mul, map_sum]
          refine Finset.sum_eq_zero (fun α hα => ?_)
          have hhom_prod : (MvPolynomial.monomial α (MvPolynomial.coeff α (q f)) * f.1).IsHomogeneous
              (α.degree + kf f) :=
            (MvPolynomial.isHomogeneous_monomial (MvPolynomial.coeff α (q f)) rfl).mul (hrel f).1
          exact homComp_ne hhom_prod (by omega)
      simp only [hterm0] at hhom0
      have hsym := congrArg (pbwSym x) hhom0
      rw [pbwSym_C, map_sum] at hsym
      rw [hsym]
      refine Submodule.sum_mem _ (fun f _ => ?_)
      by_cases hkf : kf f = 0
      · simp only [hkf, ↓reduceIte]
        have hq0 : ∃ cq : ℂ, homogeneousComponent 0 (q f) = MvPolynomial.C cq := by
          have hh := MvPolynomial.homogeneousComponent_isHomogeneous 0 (q f)
          refine ⟨MvPolynomial.coeff 0 (homogeneousComponent 0 (q f)), ?_⟩
          conv_lhs => rw [(homogeneousComponent 0 (q f)).as_sum]
          rw [Finset.sum_eq_single 0]
          · rw [MvPolynomial.monomial_zero']
          · intro α hα hne; exfalso; apply hne; ext r
            have h1 : (α.weight 1 : ℕ) = 0 := hh (Finsupp.mem_support_iff.mp hα)
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
            simp only [Pi.one_apply, smul_eq_mul, mul_one] at h1
            exact Finset.sum_eq_zero_iff.mp h1 r (Finset.mem_univ r)
          · intro h0
            have hc0 : MvPolynomial.coeff 0 (homogeneousComponent 0 (q f)) = 0 :=
              Finsupp.notMem_support_iff.mp h0
            rw [hc0, map_zero]
        rcases hq0 with ⟨cq, hcq⟩
        have hyf_eq : yf f = pbwSym x f.1 := by
          rcases (hrel f).2.2 with ⟨_, e⟩ | ⟨m, hm, _⟩
          · exact e
          · omega
        rw [hcq, MvPolynomial.C_mul', map_smul, ← hyf_eq, Algebra.smul_def]
        exact I₀.smul_mem (algebraMap ℂ U cq) (hyf_mem f)
      · simp [hkf, Submodule.zero_mem _]
    | succ m ihm =>
      intro y hy hym
      obtain ⟨p, hp_hom, hyp⟩ := pbwFilt_succ_decomp x hym
      have hpS : p ∈ S := ⟨m + 1, y, hp_hom, hy, Or.inr ⟨m, rfl, hyp⟩⟩
      obtain ⟨q, hq⟩ := hspanF _ (hS_le hpS)
      have hhom := congrArg (homogeneousComponent (m + 1)) hq
      rw [homComp_self hp_hom, map_sum] at hhom
      have hterm : ∀ f : F, homogeneousComponent (m + 1) (q f * f.1) =
          if kf f ≤ m + 1 then
            homogeneousComponent (m + 1 - kf f) (q f) * f.1
          else 0 := fun f => by
        conv_lhs => rw [(q f).as_sum]
        rw [Finset.sum_mul, map_sum]
        by_cases hle : kf f ≤ m + 1
        · simp only [hle, ↓reduceIte]
          conv_rhs => rw [(q f).as_sum]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun α _ => ?_)
          have hh : (MvPolynomial.monomial α (MvPolynomial.coeff α (q f)) * f.1).IsHomogeneous
              (α.degree + kf f) :=
            (MvPolynomial.isHomogeneous_monomial (MvPolynomial.coeff α (q f)) rfl).mul (hrel f).1
          have hma : (MvPolynomial.monomial α (MvPolynomial.coeff α (q f))).IsHomogeneous α.degree :=
            MvPolynomial.isHomogeneous_monomial (MvPolynomial.coeff α (q f)) rfl
          by_cases hd : α.degree = m + 1 - kf f
          · rw [show homogeneousComponent (m + 1 - kf f)
                (MvPolynomial.monomial α (MvPolynomial.coeff α (q f))) =
                MvPolynomial.monomial α (MvPolynomial.coeff α (q f)) from
                hd ▸ homComp_self hma]
            have hsum : α.degree + kf f = m + 1 := by omega
            rw [hsum] at hh; exact homComp_self hh
          · rw [homComp_ne hma (Ne.symm hd), zero_mul]
            exact homComp_ne hh (by omega)
        · simp only [hle, ↓reduceIte]
          refine Finset.sum_eq_zero (fun α _ => ?_)
          have hh : (MvPolynomial.monomial α (MvPolynomial.coeff α (q f)) * f.1).IsHomogeneous
              (α.degree + kf f) :=
            (MvPolynomial.isHomogeneous_monomial (MvPolynomial.coeff α (q f)) rfl).mul (hrel f).1
          exact homComp_ne hh (by omega)
      simp only [hterm] at hhom
      let uComb : U := Finset.univ.sum (fun f : F =>
        if kf f ≤ m + 1 then
          pbwSym x (homogeneousComponent (m + 1 - kf f) (q f)) * yf f
        else 0)
      have huComb_I₀ : uComb ∈ I₀ := Submodule.sum_mem _ (fun f _ => by
        by_cases hle : kf f ≤ m + 1
        · simp only [hle, ↓reduceIte]; exact I₀.smul_mem _ (hyf_mem f)
        · simp [hle, Submodule.zero_mem _])
      have hdiff_m : y - uComb ∈ pbwFilt x m := by
        have h1 : y - uComb = (y - pbwSym x p) - (uComb - pbwSym x p) := by abel
        rw [h1]; refine sub_mem hyp ?_
        have hsym := congrArg (pbwSym x) hhom
        rw [map_sum] at hsym
        dsimp only [uComb]; rw [hsym, ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ (fun f _ => ?_)
        by_cases hle : kf f ≤ m + 1
        · simp only [hle, ↓reduceIte]
          let qh := homogeneousComponent (m + 1 - kf f) (q f)
          have hqh : qh.IsHomogeneous (m + 1 - kf f) :=
            MvPolynomial.homogeneousComponent_isHomogeneous _ _
          have hsplit : pbwSym x qh * yf f - pbwSym x (qh * f.1) =
              pbwSym x qh * (yf f - pbwSym x f.1) +
                (pbwSym x qh * pbwSym x f.1 - pbwSym x (qh * f.1)) := by
            rw [mul_sub]; abel
          rw [hsplit]; refine add_mem ?_
            (pbwSym_mul_sub_mem x hcomm hqh (hrel f).1 (by omega))
          rcases (hrel f).2.2 with ⟨_, e⟩ | ⟨mf, hmf, hmf_mem⟩
          · rw [e, sub_self, mul_zero]; exact Submodule.zero_mem _
          ·
            have hmul_filt : ∀ (a b : ℕ) (v w : U),
                v ∈ pbwFilt x a → w ∈ pbwFilt x b → v * w ∈ pbwFilt x (a + b) := by
              intro a b v w hv hw
              refine span_induction (fun _ ⟨α, hα, ea⟩ => ?_)
                (by rw [zero_mul]; exact Submodule.zero_mem _)
                (fun v₁ v₂ _ _ h₁ h₂ => by rw [add_mul]; exact add_mem h₁ h₂)
                (fun c v₁ _ h₁ => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁) hv
              refine span_induction (fun _ ⟨β, hβ, eb⟩ => ?_)
                (by rw [mul_zero]; exact Submodule.zero_mem _)
                (fun w₁ w₂ _ _ h₁ h₂ => by rw [mul_add]; exact add_mem h₁ h₂)
                (fun c w₁ _ h₁ => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁) hw
              rw [ea, eb]
              by_cases h0 : mdeg α + mdeg β = 0
              · have hα0 : α = 0 := by ext r; exact Finset.sum_eq_zero_iff.mp (by omega : mdeg α = 0) r (Finset.mem_univ r)
                rw [hα0, ordMon_zero, one_mul]; exact ordMon_mem_pbwFilt x (by omega)
              · have hsub := pbwFilt_mono x (show mdeg α + mdeg β - 1 ≤ a + b by omega)
                  (ordMon_mul_ordMon_sub_mem x hcomm (mdeg α) α β rfl (mdeg α + mdeg β - 1) (by omega))
                have hord : ordMon x (α + β) ∈ pbwFilt x (a + b) :=
                  ordMon_mem_pbwFilt x (by rw [mdeg_add]; omega)
                have htot := add_mem hsub hord; rwa [sub_add_cancel] at htot
            rw [show m = (m + 1 - kf f) + mf by omega]
            exact hmul_filt _ _ _ _ (pbwSym_homog_mem x hqh) hmf_mem
        · simp [hle, Submodule.zero_mem _]
      have hrec := ihm (y - uComb) (sub_mem hy (hI₀_le huComb_I₀)) hdiff_m
      have htot := add_mem hrec huComb_I₀
      rwa [sub_add_cancel] at htot
  refine ⟨gens, le_antisymm hI₀_le ?_⟩
  intro y hy; obtain ⟨k, hk⟩ := hexh y; exact hind k y hy hk

theorem uea_isNoetherianRing (L : Type u) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    IsNoetherianRing (UniversalEnvelopingAlgebra ℂ L) := by
  let U := UniversalEnvelopingAlgebra ℂ L
  let d := Module.finrank ℂ L
  let b : Module.Basis (Fin d) ℂ L := Module.finBasis ℂ L
  let x : Fin d → U := fun i => UniversalEnvelopingAlgebra.ι ℂ (b i)
  have hι_mem : ∀ z : L, UniversalEnvelopingAlgebra.ι ℂ z ∈ pbwFilt x 1 := fun z => by
    rw [← b.sum_repr z, map_sum]
    exact Submodule.sum_mem _ (fun i _ => by
      rw [map_smul]; exact Submodule.smul_mem _ _ (gen_mem_pbwFilt_one x i))
  have hcomm : ∀ i j : Fin d, x i * x j - x j * x i ∈ pbwFilt x 1 := fun i j => by
    let _ : LieRing U := ofAssociativeRing
    let _ : LieAlgebra ℂ U := ofAssociativeAlgebra
    have hlie : UniversalEnvelopingAlgebra.ι ℂ ⁅b i, b j⁆ = x i * x j - x j * x i :=
      LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ (L := L)) (b i) (b j)
    rw [← hlie]; exact hι_mem ⁅b i, b j⁆
  have hexh : ∀ u : U, ∃ k : ℕ, u ∈ pbwFilt x k := by
    let A : Subalgebra ℂ U :=
      { carrier := { u | ∀ (k : ℕ) (w : U), w ∈ pbwFilt x k → ∃ m : ℕ, u * w ∈ pbwFilt x m }
        mul_mem' := fun {u₁ u₂} h₁ h₂ k w hw => by
          obtain ⟨m₁, hm₁⟩ := h₂ k w hw
          obtain ⟨m₂, hm₂⟩ := h₁ m₁ (u₂ * w) hm₁
          exact ⟨m₂, by rwa [← mul_assoc] at hm₂⟩
        one_mem' := fun k w hw => ⟨k, by rwa [one_mul]⟩
        add_mem' := fun {u₁ u₂} h₁ h₂ k w hw => by
          obtain ⟨m₁, hm₁⟩ := h₁ k w hw
          obtain ⟨m₂, hm₂⟩ := h₂ k w hw
          exact ⟨max m₁ m₂, by
            rw [add_mul]
            exact add_mem (pbwFilt_mono x (le_max_left _ _) hm₁)
              (pbwFilt_mono x (le_max_right _ _) hm₂)⟩
        algebraMap_mem' := fun c k w hw =>
          ⟨k, by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c hw⟩ }
    have hA_ι : ∀ z : L, UniversalEnvelopingAlgebra.ι ℂ z ∈ A := fun z k w hw => by
      refine ⟨k + 1, ?_⟩
      rw [← b.sum_repr z, map_sum, Finset.sum_mul]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      rw [map_smul, smul_mul_assoc]
      exact Submodule.smul_mem _ _ (gen_mul_pbwFilt x hcomm i k hw)
    let _ : LieRing A := ofAssociativeRing
    let _ : LieAlgebra ℂ A := ofAssociativeAlgebra
    let _ : LieRing U := ofAssociativeRing
    let _ : LieAlgebra ℂ U := ofAssociativeAlgebra
    let jL : L →ₗ⁅ℂ⁆ A :=
      { toFun := fun z => ⟨UniversalEnvelopingAlgebra.ι ℂ z, hA_ι z⟩
        map_add' := fun a c => Subtype.ext (map_add _ a c)
        map_smul' := fun c a => Subtype.ext (map_smul _ c a)
        map_lie' := fun {a c} => Subtype.ext
          (LieHom.map_lie (UniversalEnvelopingAlgebra.ι ℂ (L := L)) a c) }
    let φ : U →ₐ[ℂ] A := UniversalEnvelopingAlgebra.lift ℂ jL
    have hcomp : A.val.comp φ = AlgHom.id ℂ U := by
      apply (UniversalEnvelopingAlgebra.lift ℂ (L := L) (A := U)).symm.injective
      ext z; exact congrArg Subtype.val (lift_ι_apply (R := ℂ) jL z)
    intro u
    have huA : u ∈ A := by
      have h : (φ u : U) = u := AlgHom.congr_fun hcomp u
      rw [← h]; exact (φ u).2
    obtain ⟨m, hm⟩ := huA 0 1 (one_mem_pbwFilt x 0)
    exact ⟨m, by rwa [mul_one] at hm⟩
  exact isNoetherianRing_of_pbw x hcomm hexh

end MO251975Noeth

namespace MO251975Q2Cat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

private lemma isIso_natTrans_of_iso {C : Type (u + 1)} [Category.{u, u + 1} C]
    {F G : C ⥤ C} (α : F ⟶ G) {A B : C} (s : A ≅ B) [IsIso (α.app B)] :
    IsIso (α.app A) :=
  ⟨G.map s.hom ≫ inv (α.app B) ≫ F.map s.inv,
   by rw [← Category.assoc, ← α.naturality, Category.assoc, IsIso.hom_inv_id_assoc,
        ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id],
   by rw [Category.assoc, Category.assoc, α.naturality, IsIso.inv_hom_id_assoc,
        ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]⟩

lemma ext_eq_zero_of_exact_counit
    {C₀ C₁ : Type (u + 1)} [Category.{u, u + 1} C₀] [Category.{u, u + 1} C₁]
    [Abelian C₀] [Abelian C₁]
    [HasDerivedCategory.{u + 1} C₀] [HasDerivedCategory.{u + 1} C₁]
    [HasExt.{u + 1} C₀] [HasExt.{u + 1} C₁]
    (R : C₁ ⥤ C₀) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (I : C₀ ⥤ C₁) [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
    (ε : R ⋙ I ⟶ 𝟭 C₁) {X Y : C₁} (hX : IsIso (ε.app X)) {n : ℕ}
    (hsub : ∀ z : Ext.{u + 1} (R.obj X) (R.obj Y) n, z = 0)
    (e : Ext.{u + 1} X Y n) : e = 0 := by
  let F₁ : CochainComplex C₁ ℤ ⥤ DerivedCategory C₁ :=
    (R.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      I.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q
  let F₂ : CochainComplex C₁ ℤ ⥤ DerivedCategory C₁ :=
    DerivedCategory.Q ⋙ 𝟭 (DerivedCategory C₁)
  let F₁' : DerivedCategory C₁ ⥤ DerivedCategory C₁ :=
    R.mapDerivedCategory ⋙ I.mapDerivedCategory
  let F₂' : DerivedCategory C₁ ⥤ DerivedCategory C₁ := 𝟭 (DerivedCategory C₁)
  let iso₁ : DerivedCategory.Q ⋙ F₁' ≅ F₁ :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight R.mapDerivedCategoryFactors I.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ I.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) F₁ F₁' := ⟨iso₁⟩
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) F₂ F₂' := ⟨Iso.refl _⟩
  let αC : F₁ ⟶ F₂ :=
    { app := fun K => DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex ε (ComplexShape.up ℤ)).app K)
      naturality := fun K L f => by
        change DerivedCategory.Q.map (((R ⋙ I).mapHomologicalComplex _).map f) ≫
            DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex ε _).app L) =
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex ε _).app K) ≫
            DerivedCategory.Q.map (((𝟭 C₁).mapHomologicalComplex _).map f)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex ε _).naturality f) }
  let εD : F₁' ⟶ F₂' :=
    Localization.liftNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) F₁ F₂ F₁' F₂' αC
  have hR0 : R.mapDerivedCategory.map e.hom = 0 := by
    let sX := (R.mapDerivedCategorySingleFunctor 0).app X
    let sY := (R.mapDerivedCategorySingleFunctor 0).app Y
    let shY : R.mapDerivedCategory.obj (((DerivedCategory.singleFunctor C₁ 0).obj Y)⟦(n : ℤ)⟧) ≅
        ((DerivedCategory.singleFunctor C₀ 0).obj (R.obj Y))⟦(n : ℤ)⟧ :=
      (R.mapDerivedCategory.commShiftIso (n : ℤ)).app _ ≪≫
        (shiftFunctor (DerivedCategory C₀) (n : ℤ)).mapIso sY
    let f₀ : (DerivedCategory.singleFunctor C₀ 0).obj (R.obj X) ⟶
        ((DerivedCategory.singleFunctor C₀ 0).obj (R.obj Y))⟦(n : ℤ)⟧ :=
      sX.inv ≫ R.mapDerivedCategory.map e.hom ≫ shY.hom
    have hf₀ : f₀ = 0 := by
      have hz := hsub (Ext.homEquiv.symm f₀)
      simpa using congrArg Ext.hom hz
    have hfac : R.mapDerivedCategory.map e.hom = sX.hom ≫ f₀ ≫ shY.inv := by simp [f₀]
    rw [hfac, hf₀, zero_comp, comp_zero]
  have hnat := εD.naturality e.hom
  change I.mapDerivedCategory.map (R.mapDerivedCategory.map e.hom) ≫ εD.app _ =
    εD.app _ ≫ e.hom at hnat
  rw [hR0, Functor.map_zero, zero_comp] at hnat
  have hεX : IsIso (εD.app ((DerivedCategory.singleFunctor C₁ 0).obj X)) := by
    let KX : CochainComplex C₁ ℤ := (CochainComplex.singleFunctor C₁ 0).obj X
    change IsIso (εD.app (DerivedCategory.Q.obj KX))
    have happ := Localization.liftNatTrans_app DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) F₁ F₂ F₁' F₂' αC KX
    have hmap : IsIso ((NatTrans.mapHomologicalComplex ε (ComplexShape.up ℤ)).app KX) := by
      have _ : ∀ k : ℤ,
          IsIso (((NatTrans.mapHomologicalComplex ε (ComplexShape.up ℤ)).app KX).f k) := fun k => by
        by_cases hk : k = 0
        · subst hk
          exact isIso_natTrans_of_iso ε
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X)
        · exact IsZero.isIso
            ((R ⋙ I).map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _ hk))
            (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _ hk) _
      exact HomologicalComplex.Hom.isIso_of_components _
    have _ : IsIso (αC.app KX) := Functor.map_isIso DerivedCategory.Q
      ((NatTrans.mapHomologicalComplex ε (ComplexShape.up ℤ)).app KX)
    have heq : εD.app (DerivedCategory.Q.obj KX) = iso₁.hom.app KX ≫ αC.app KX := by
      change εD.app (DerivedCategory.Q.obj KX) =
        iso₁.hom.app KX ≫ αC.app KX ≫ 𝟙 (DerivedCategory.Q.obj KX) at happ
      exact happ.trans (congrArg _ (Category.comp_id _))
    rw [heq]; infer_instance
  rw [Ext.ext_iff, Ext.zero_hom]
  exact (cancel_epi (εD.app ((DerivedCategory.singleFunctor C₁ 0).obj X))).mp
    (by rw [comp_zero]; exact hnat.symm)

lemma ext_eq_zero_of_exact_unit
    {C₀ C₁ : Type (u + 1)} [Category.{u, u + 1} C₀] [Category.{u, u + 1} C₁]
    [Abelian C₀] [Abelian C₁]
    [HasDerivedCategory.{u + 1} C₀] [HasDerivedCategory.{u + 1} C₁]
    [HasExt.{u + 1} C₀] [HasExt.{u + 1} C₁]
    (L : C₁ ⥤ C₀) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (I : C₀ ⥤ C₁) [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
    (η : 𝟭 C₁ ⟶ L ⋙ I) {X Y : C₁} (hY : IsIso (η.app Y)) {n : ℕ}
    (hsub : ∀ z : Ext.{u + 1} (L.obj X) (L.obj Y) n, z = 0)
    (e : Ext.{u + 1} X Y n) : e = 0 := by
  let F₁ : CochainComplex C₁ ℤ ⥤ DerivedCategory C₁ :=
    DerivedCategory.Q ⋙ 𝟭 (DerivedCategory C₁)
  let F₂ : CochainComplex C₁ ℤ ⥤ DerivedCategory C₁ :=
    (L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      I.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ DerivedCategory.Q
  let F₁' : DerivedCategory C₁ ⥤ DerivedCategory C₁ := 𝟭 (DerivedCategory C₁)
  let F₂' : DerivedCategory C₁ ⥤ DerivedCategory C₁ :=
    L.mapDerivedCategory ⋙ I.mapDerivedCategory
  let iso₂ : DerivedCategory.Q ⋙ F₂' ≅ F₂ :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight L.mapDerivedCategoryFactors I.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ I.mapDerivedCategoryFactors ≪≫
      (Functor.associator _ _ _).symm
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) F₁ F₁' := ⟨Iso.refl _⟩
  let _ : Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) F₂ F₂' := ⟨iso₂⟩
  let αC : F₁ ⟶ F₂ :=
    { app := fun K => DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app K)
      naturality := fun K M f => by
        change DerivedCategory.Q.map (((𝟭 C₁).mapHomologicalComplex _).map f) ≫
            DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex η _).app M) =
          DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex η _).app K) ≫
            DerivedCategory.Q.map (((L ⋙ I).mapHomologicalComplex _).map f)
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex η _).naturality f) }
  let ηD : F₁' ⟶ F₂' :=
    Localization.liftNatTrans DerivedCategory.Q
      (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) F₁ F₂ F₁' F₂' αC
  have hL0 : L.mapDerivedCategory.map e.hom = 0 := by
    let sX := (L.mapDerivedCategorySingleFunctor 0).app X
    let sY := (L.mapDerivedCategorySingleFunctor 0).app Y
    let shY : L.mapDerivedCategory.obj (((DerivedCategory.singleFunctor C₁ 0).obj Y)⟦(n : ℤ)⟧) ≅
        ((DerivedCategory.singleFunctor C₀ 0).obj (L.obj Y))⟦(n : ℤ)⟧ :=
      (L.mapDerivedCategory.commShiftIso (n : ℤ)).app _ ≪≫
        (shiftFunctor (DerivedCategory C₀) (n : ℤ)).mapIso sY
    let f₀ : (DerivedCategory.singleFunctor C₀ 0).obj (L.obj X) ⟶
        ((DerivedCategory.singleFunctor C₀ 0).obj (L.obj Y))⟦(n : ℤ)⟧ :=
      sX.inv ≫ L.mapDerivedCategory.map e.hom ≫ shY.hom
    have hf₀ : f₀ = 0 := by
      have hz := hsub (Ext.homEquiv.symm f₀)
      simpa using congrArg Ext.hom hz
    have hfac : L.mapDerivedCategory.map e.hom = sX.hom ≫ f₀ ≫ shY.inv := by simp [f₀]
    rw [hfac, hf₀, zero_comp, comp_zero]
  have hnat := ηD.naturality e.hom
  change e.hom ≫ ηD.app _ =
    ηD.app _ ≫ I.mapDerivedCategory.map (L.mapDerivedCategory.map e.hom) at hnat
  rw [hL0, Functor.map_zero, comp_zero] at hnat
  have hηY : IsIso (ηD.app (((DerivedCategory.singleFunctor C₁ 0).obj Y)⟦(n : ℤ)⟧)) := by
    let KY : CochainComplex C₁ ℤ := ((CochainComplex.singleFunctor C₁ 0).obj Y)⟦(n : ℤ)⟧
    let qIso : DerivedCategory.Q.obj KY ≅ ((DerivedCategory.singleFunctor C₁ 0).obj Y)⟦(n : ℤ)⟧ :=
      (DerivedCategory.Q.commShiftIso (n : ℤ)).app ((CochainComplex.singleFunctor C₁ 0).obj Y)
    have hKY : IsIso (ηD.app (DerivedCategory.Q.obj KY)) := by
      have happ := Localization.liftNatTrans_app DerivedCategory.Q
        (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ)) F₁ F₂ F₁' F₂' αC KY
      have hmap : IsIso ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app KY) := by
        have _ : ∀ k : ℤ,
            IsIso (((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app KY).f k) :=
          fun k => by
            change IsIso (η.app (((CochainComplex.singleFunctor C₁ 0).obj Y).X (k + (n : ℤ))))
            by_cases hk : k + (n : ℤ) = 0
            · exact isIso_natTrans_of_iso η
                (eqToIso (by rw [hk]; rfl) ≪≫
                  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) Y)
            · exact IsZero.isIso
                (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _ hk)
                ((L ⋙ I).map_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ _ hk)) _
        exact HomologicalComplex.Hom.isIso_of_components _
      have _ : IsIso (αC.app KY) := Functor.map_isIso DerivedCategory.Q
        ((NatTrans.mapHomologicalComplex η (ComplexShape.up ℤ)).app KY)
      have heq : ηD.app (DerivedCategory.Q.obj KY) = αC.app KY ≫ iso₂.inv.app KY := by
        change ηD.app (DerivedCategory.Q.obj KY) =
          𝟙 (DerivedCategory.Q.obj KY) ≫ αC.app KY ≫ iso₂.inv.app KY at happ
        rwa [Category.id_comp] at happ
      rw [heq]; infer_instance
    have htr : ηD.app (((DerivedCategory.singleFunctor C₁ 0).obj Y)⟦(n : ℤ)⟧) =
        qIso.inv ≫ ηD.app (DerivedCategory.Q.obj KY) ≫ F₂'.map qIso.hom := by
      have hn := ηD.naturality qIso.hom
      change qIso.hom ≫ ηD.app _ = ηD.app (DerivedCategory.Q.obj KY) ≫ F₂'.map qIso.hom at hn
      rw [← hn, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [htr]; infer_instance
  rw [Ext.ext_iff, Ext.zero_hom]
  exact (cancel_mono (ηD.app (((DerivedCategory.singleFunctor C₁ 0).obj Y)⟦(n : ℤ)⟧))).mp
    (by rw [zero_comp]; exact hnat)

lemma ext2_eq_zero_of_two_step_proj
    {C : Type (u + 1)} [Category.{u, u + 1} C] [Abelian C] [HasExt.{u + 1} C]
    {P₂ P₁ K P₀ X Y : C} [Projective P₀] [Projective P₁]
    {f₀ : K ⟶ P₀} {g₀ : P₀ ⟶ X} (w₀ : f₀ ≫ g₀ = 0)
    (hS₀ : (ShortComplex.mk f₀ g₀ w₀).ShortExact)
    {f₁ : P₂ ⟶ P₁} {g₁ : P₁ ⟶ K} (w₁ : f₁ ≫ g₁ = 0)
    (hS₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact)
    (hhom0 : ∀ φ : P₂ ⟶ Y, φ = 0)
    (e : Ext.{u + 1} X Y 2) : e = 0 := by
  have hg0 : (Ext.mk₀ g₀).comp e (zero_add 2) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨e₁, rfl⟩ := Ext.contravariant_sequence_exact₃ hS₀ Y e hg0 (show 1 + 1 = 2 from rfl)
  have hg1 : (Ext.mk₀ g₁).comp e₁ (zero_add 1) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨e₀, rfl⟩ := Ext.contravariant_sequence_exact₃ hS₁ Y e₁ hg1 (show 1 + 0 = 1 from rfl)
  have he₀ : e₀ = 0 := Ext.addEquiv₀.injective ((hhom0 _).trans (map_zero _).symm)
  rw [he₀, Ext.comp_zero, Ext.comp_zero]

lemma ext2_ne_zero_of_two_step_proj
    {C : Type (u + 1)} [Category.{u, u + 1} C] [Abelian C] [HasExt.{u + 1} C]
    {Y P₁ K P₀ X : C} [Projective P₀] [Projective P₁]
    {f₀ : K ⟶ P₀} {g₀ : P₀ ⟶ X} (w₀ : f₀ ≫ g₀ = 0)
    (hS₀ : (ShortComplex.mk f₀ g₀ w₀).ShortExact)
    {f₁ : Y ⟶ P₁} {g₁ : P₁ ⟶ K} (w₁ : f₁ ≫ g₁ = 0)
    (hS₁ : (ShortComplex.mk f₁ g₁ w₁).ShortExact)
    (hno_retract : ∀ φ : P₁ ⟶ Y, f₁ ≫ φ = 0)
    (hne : (𝟙 Y : Y ⟶ Y) ≠ 0) :
    ∃ e : Ext.{u + 1} X Y 2, e ≠ 0 := by
  let e₁ : Ext.{u + 1} K Y 1 := hS₁.extClass.comp (Ext.mk₀ (𝟙 Y)) (show 1 + 0 = 1 from rfl)
  refine ⟨hS₀.extClass.comp e₁ (show 1 + 1 = 2 from rfl), fun h0 => ?_⟩
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS₀ Y e₁ (show 1 + 1 = 2 from rfl) h0
  rw [Ext.eq_zero_of_projective x₂, Ext.comp_zero] at hx₂
  obtain ⟨y₂, hy₂⟩ := Ext.contravariant_sequence_exact₁ hS₁ Y (Ext.mk₀ (𝟙 Y))
    (show 1 + 0 = 1 from rfl) hx₂.symm
  obtain ⟨φ, rfl⟩ : ∃ φ : P₁ ⟶ Y, Ext.mk₀ φ = y₂ :=
    ⟨Ext.homEquiv₀ y₂, Ext.mk₀_addEquiv₀_apply y₂⟩
  rw [Ext.mk₀_comp_mk₀, hno_retract φ, Ext.mk₀_zero] at hy₂
  exact hne ((Ext.mk₀_eq_zero_iff (𝟙 Y)).mp hy₂.symm)

section FullAbelian

variable {R : Type u} [Ring R]

private lemma shortExact_of_mono_epi_kernel {C : Type (u + 1)} [Category.{u, u + 1} C] [Abelian C]
    {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} (w : f ≫ g = 0)
    (hm : Mono f) (he : Epi g) (hl : IsLimit (KernelFork.ofι f w)) :
    (ShortComplex.mk f g w).ShortExact :=
  { exact := (ShortComplex.mk f g w).exact_of_f_is_kernel hl, mono_f := hm, epi_g := he }

private lemma preservesFinLimColim_of_ker_coker {C₁ C₂ : Type (u + 1)}
    [Category.{u, u + 1} C₁] [Category.{u, u + 1} C₂] [Abelian C₁] [Abelian C₂]
    (F : C₁ ⥤ C₂) [Functor.Additive F]
    [∀ (X Y : C₁) (f : X ⟶ Y), PreservesLimit (parallelPair f 0) F]
    [∀ (X Y : C₁) (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F] :
    Nonempty (PreservesFiniteLimits F) ∧ Nonempty (PreservesFiniteColimits F) :=
  ⟨⟨Functor.preservesFiniteLimits_of_preservesKernels F⟩,
   ⟨Functor.preservesFiniteColimits_of_preservesCokernels F⟩⟩

private def parallelPairCompIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {X Y : C} (f : X ⟶ Y) :
    parallelPair f 0 ⋙ F ≅ parallelPair (F.map f) 0 :=
  NatIso.ofComponents (fun j => match j with
    | WalkingParallelPair.zero => Iso.refl _
    | WalkingParallelPair.one => Iso.refl _)
    (fun {j k} u => by cases u <;> simp)

structure IsAbelianSubcat (P : ObjectProperty (ModuleCat.{u} R)) : Prop where
  zero : P (ModuleCat.of R PUnit.{u + 1})
  sub : ∀ {M N : ModuleCat.{u} R} (f : M →ₗ[R] N), Function.Injective f → P N → P M
  quot : ∀ {M N : ModuleCat.{u} R} (f : M →ₗ[R] N), Function.Surjective f → P M → P N
  prod : ∀ {M N : ModuleCat.{u} R}, P M → P N → P (ModuleCat.of R (M × N))

structure AbelianSubcatPkg (P : ObjectProperty (ModuleCat.{u} R)) where
  abelian : Abelian P.FullSubcategory
  hasDC : @HasDerivedCategory.{u + 1} _ _ abelian
  hasExt : @HasExt.{u + 1} _ _ abelian
  additive : @Functor.Additive _ _ _ _ abelian.toPreadditive _ P.ι
  presLim : PreservesFiniteLimits P.ι
  presColim : PreservesFiniteColimits P.ι

noncomputable def mkAbPkg {P : ObjectProperty (ModuleCat.{u} R)}
    (hP : IsAbelianSubcat P) : AbelianSubcatPkg P := by
  letI instPre : Preadditive P.FullSubcategory := inferInstance
  haveI instAdd : P.ι.Additive := { map_add := fun {_ _ _ _} => rfl }

  let Z : P.FullSubcategory := ⟨ModuleCat.of R PUnit.{u + 1}, hP.zero⟩
  have hZ : IsZero Z :=
    { unique_to := fun X => ⟨⟨homMk 0⟩, fun f =>
        hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun x => by
          have hx : x = 0 := Subsingleton.elim x 0
          rw [hx, map_zero]; rfl)))⟩
      unique_from := fun X => ⟨⟨homMk 0⟩, fun f =>
        hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ =>
          Subsingleton.elim _ _)))⟩ }
  haveI instHasZeroObj : HasZeroObject P.FullSubcategory := ⟨Z, hZ⟩

  let mkKer : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), LimitCone (parallelPair f 0) :=
    fun {X Y} f =>
      let Kmod : ModuleCat.{u} R := ModuleCat.of R ↥(LinearMap.ker f.hom.hom)
      have hK : P Kmod := hP.sub (LinearMap.ker f.hom.hom).subtype Subtype.val_injective X.2
      let K : P.FullSubcategory := ⟨Kmod, hK⟩
      let ιK : K ⟶ X := homMk (ofHom (LinearMap.ker f.hom.hom).subtype)
      have hw : ιK ≫ f = 0 := hom_ext _
        (ModuleCat.hom_ext (LinearMap.ext (fun z => z.2)))
      { cone := KernelFork.ofι ιK hw
        isLimit := KernelFork.IsLimit.ofι ιK hw
          (fun {W} g hg => homMk (ofHom
            (LinearMap.codRestrict (LinearMap.ker f.hom.hom) g.hom.hom (fun w =>
              LinearMap.congr_fun (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hg)) w))))
          (fun {_ _ _} => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))))
          (fun {_ _ _} m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun w =>
            Subtype.ext (LinearMap.congr_fun
              (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hm)) w))))) }
  haveI instHasKer : HasKernels P.FullSubcategory := ⟨fun f => HasLimit.mk (mkKer f)⟩

  let mkCoker : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), ColimitCocone (parallelPair f 0) :=
    fun {X Y} f =>
      let Qmod : ModuleCat.{u} R := ModuleCat.of R (Y.obj ⧸ LinearMap.range f.hom.hom)
      have hQ : P Qmod := hP.quot (LinearMap.range f.hom.hom).mkQ
        (Submodule.mkQ_surjective _) Y.2
      let Q : P.FullSubcategory := ⟨Qmod, hQ⟩
      let πQ : Y ⟶ Q := homMk (ofHom (LinearMap.range f.hom.hom).mkQ)
      have hw : f ≫ πQ = 0 := hom_ext _
        (ModuleCat.hom_ext (LinearMap.ext (fun x =>
          (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)))
      { cocone := CokernelCofork.ofπ πQ hw
        isColimit := CokernelCofork.IsColimit.ofπ πQ hw
          (fun {W} g hg => homMk (ofHom
            ((LinearMap.range f.hom.hom).liftQ g.hom.hom (by
              rintro _ ⟨x, rfl⟩
              exact LinearMap.congr_fun
                (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hg)) x))))
          (fun {_ _ _} => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))))
          (fun {_ _ _} m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun q =>
            Submodule.Quotient.induction_on _ q (fun y => LinearMap.congr_fun
              (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hm)) y))))) }
  haveI instHasCoker : HasCokernels P.FullSubcategory := ⟨fun f => HasColimit.mk (mkCoker f)⟩

  haveI instHasBinBiprod : HasBinaryBiproducts P.FullSubcategory :=
    ⟨fun X Y => ⟨⟨
      { bicone :=
          { pt := ⟨ModuleCat.of R (X.obj × Y.obj), hP.prod X.2 Y.2⟩
            fst := homMk (ofHom (LinearMap.fst R X.obj Y.obj))
            snd := homMk (ofHom (LinearMap.snd R X.obj Y.obj))
            inl := homMk (ofHom (LinearMap.inl R X.obj Y.obj))
            inr := homMk (ofHom (LinearMap.inr R X.obj Y.obj))
            inl_fst := hom_ext _ rfl
            inl_snd := hom_ext _ rfl
            inr_fst := hom_ext _ rfl
            inr_snd := hom_ext _ rfl }
        isBilimit :=
          { isLimit := BinaryFan.IsLimit.mk _
              (fun u v => homMk (ofHom (u.hom.hom.prod v.hom.hom)))
              (fun _ _ => rfl) (fun _ _ => rfl)
              (fun _ _ m h1 h2 => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
                (fun w => Prod.ext
                  (LinearMap.congr_fun (hom_ext_iff.mp
                    (congrArg InducedCategory.Hom.hom h1)) w)
                  (LinearMap.congr_fun (hom_ext_iff.mp
                    (congrArg InducedCategory.Hom.hom h2)) w)))))
            isColimit := BinaryCofan.IsColimit.mk _
              (fun u v => homMk (ofHom (u.hom.hom.coprod v.hom.hom)))
              (fun u v => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun x => by
                change u.hom.hom x + v.hom.hom 0 = u.hom.hom x; rw [map_zero, add_zero]))))
              (fun u v => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun y => by
                change u.hom.hom 0 + v.hom.hom y = v.hom.hom y; rw [map_zero, zero_add]))))
              (fun u v m h1 h2 => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
                (fun p => by
                  have e1 := LinearMap.congr_fun (hom_ext_iff.mp
                    (congrArg InducedCategory.Hom.hom h1)) p.1
                  have e2 := LinearMap.congr_fun (hom_ext_iff.mp
                    (congrArg InducedCategory.Hom.hom h2)) p.2
                  have hp : p = (p.1, 0) + (0, p.2) :=
                    Prod.ext (add_zero p.1).symm (zero_add p.2).symm
                  change m.hom.hom p = u.hom.hom p.1 + v.hom.hom p.2
                  exact (congrArg m.hom.hom hp).trans ((m.hom.hom.map_add _ _).trans (congrArg₂ (· + ·) e1 e2)))))) } }⟩⟩⟩
  haveI instFinProd : HasFiniteProducts P.FullSubcategory := hasFiniteProducts_of_has_binary_and_terminal
  letI instAb : Abelian P.FullSubcategory :=
    { normalMonoOfMono := fun {X Y} f hf => by
        have hinj : Function.Injective f.hom.hom := fun a b hab => by
          have hK : P (ModuleCat.of R ↥(LinearMap.ker f.hom.hom)) :=
            hP.sub (LinearMap.ker f.hom.hom).subtype Subtype.val_injective X.2
          let K : P.FullSubcategory := ⟨ModuleCat.of R ↥(LinearMap.ker f.hom.hom), hK⟩
          let ιK : K ⟶ X := homMk (ofHom (LinearMap.ker f.hom.hom).subtype)
          have h0 : ιK ≫ f = 0 ≫ f := by
            rw [zero_comp]
            exact hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun z => z.2)))
          have hι0 : ιK = 0 := (cancel_mono f).mp h0
          have hsub : a - b ∈ LinearMap.ker f.hom.hom := by
            rw [LinearMap.mem_ker, map_sub, hab, sub_self]
          have hval : a - b = 0 := LinearMap.congr_fun
            (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hι0)) ⟨a - b, hsub⟩
          exact sub_eq_zero.mp hval
        let ck := mkCoker f
        let πQ : Y ⟶ ck.cocone.pt :=
          homMk (ofHom (LinearMap.range f.hom.hom).mkQ)
        have hw : f ≫ πQ = 0 := hom_ext _
          (ModuleCat.hom_ext (LinearMap.ext (fun x =>
            (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)))
        exact ⟨
          { Z := ck.cocone.pt
            g := πQ
            w := hw
            isLimit := KernelFork.IsLimit.ofι f hw
              (fun {W} u hu => homMk (ofHom
                { toFun := fun w => Classical.choose
                    ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun
                      (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hu)) w))
                  map_add' := fun w₁ w₂ => hinj (by
                    have h1 := choose_spec ((Submodule.Quotient.mk_eq_zero _).mp
                      (LinearMap.congr_fun (hom_ext_iff.mp
                        (congrArg InducedCategory.Hom.hom hu)) w₁))
                    have h2 := choose_spec ((Submodule.Quotient.mk_eq_zero _).mp
                      (LinearMap.congr_fun (hom_ext_iff.mp
                        (congrArg InducedCategory.Hom.hom hu)) w₂))
                    have h12 := choose_spec ((Submodule.Quotient.mk_eq_zero _).mp
                      (LinearMap.congr_fun (hom_ext_iff.mp
                        (congrArg InducedCategory.Hom.hom hu)) (w₁ + w₂)))
                    exact h12.trans ((u.hom.hom.map_add w₁ w₂).trans ((congrArg₂ (· + ·) h1.symm h2.symm).trans (f.hom.hom.map_add _ _).symm)))
                  map_smul' := fun r w => hinj (by
                    have h1 := choose_spec ((Submodule.Quotient.mk_eq_zero _).mp
                      (LinearMap.congr_fun (hom_ext_iff.mp
                        (congrArg InducedCategory.Hom.hom hu)) w))
                    have hr := choose_spec ((Submodule.Quotient.mk_eq_zero _).mp
                      (LinearMap.congr_fun (hom_ext_iff.mp
                        (congrArg InducedCategory.Hom.hom hu)) (r • w)))
                    exact hr.trans ((u.hom.hom.map_smul r w).trans ((congrArg (r • ·) h1.symm).trans (f.hom.hom.map_smul r _).symm))) }))
              (fun {W} u hu => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun w =>
                choose_spec ((Submodule.Quotient.mk_eq_zero _).mp
                  (LinearMap.congr_fun (hom_ext_iff.mp
                    (congrArg InducedCategory.Hom.hom hu)) w))))))
              (fun {W} u hu m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
                (fun w => hinj (by
                  have h1 := LinearMap.congr_fun
                    (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hm)) w
                  have h2 := choose_spec ((Submodule.Quotient.mk_eq_zero _).mp
                    (LinearMap.congr_fun (hom_ext_iff.mp
                      (congrArg InducedCategory.Hom.hom hu)) w))
                  exact h1.trans h2.symm))))) }⟩
      normalEpiOfEpi := fun {X Y} f hf => by
        have hsurj : Function.Surjective f.hom.hom := fun y => by
          have hQ : P (ModuleCat.of R (Y.obj ⧸ LinearMap.range f.hom.hom)) :=
            hP.quot (LinearMap.range f.hom.hom).mkQ (Submodule.mkQ_surjective _) Y.2
          let Q : P.FullSubcategory := ⟨ModuleCat.of R (Y.obj ⧸ LinearMap.range f.hom.hom), hQ⟩
          let πQ : Y ⟶ Q := homMk (ofHom (LinearMap.range f.hom.hom).mkQ)
          have h0 : f ≫ πQ = f ≫ 0 := by
            rw [comp_zero]
            exact hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun x =>
              (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)))
          have hπ0 : πQ = 0 := (cancel_epi f).mp h0
          exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun
            (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hπ0)) y)
        let kr := mkKer f
        let ιK : kr.cone.pt ⟶ X :=
          homMk (ofHom (LinearMap.ker f.hom.hom).subtype)
        have hw : ιK ≫ f = 0 := hom_ext _
          (ModuleCat.hom_ext (LinearMap.ext (fun z => z.2)))
        exact ⟨
          { W := kr.cone.pt
            g := ιK
            w := hw
            isColimit := CokernelCofork.IsColimit.ofπ f hw
              (fun {T} u hu => homMk (ofHom
                { toFun := fun y => u.hom.hom (Classical.choose (hsurj y))
                  map_add' := fun y₁ y₂ => by
                    have hsub : Classical.choose (hsurj (y₁ + y₂)) -
                        (Classical.choose (hsurj y₁) + Classical.choose (hsurj y₂)) ∈
                        LinearMap.ker f.hom.hom := by
                      rw [LinearMap.mem_ker, map_sub, map_add,
                        choose_spec (hsurj (y₁ + y₂)),
                        choose_spec (hsurj y₁),
                        choose_spec (hsurj y₂), sub_self]
                    have h0 := LinearMap.congr_fun
                      (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hu)) ⟨_, hsub⟩
                    change u.hom.hom (_ - (_ + _)) = 0 at h0
                    rw [map_sub, map_add] at h0; exact sub_eq_zero.mp h0
                  map_smul' := fun r y => by
                    have hsub : Classical.choose (hsurj (r • y)) - r • Classical.choose (hsurj y) ∈
                        LinearMap.ker f.hom.hom := by
                      rw [LinearMap.mem_ker, map_sub, map_smul,
                        choose_spec (hsurj (r • y)),
                        choose_spec (hsurj y), sub_self]
                    have h0 := LinearMap.congr_fun
                      (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hu)) ⟨_, hsub⟩
                    change u.hom.hom (_ - r • _) = 0 at h0
                    rw [map_sub, map_smul] at h0; exact sub_eq_zero.mp h0 }))
              (fun {T} u hu => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun x => by
                have hsub : x - Classical.choose (hsurj (f.hom.hom x)) ∈ LinearMap.ker f.hom.hom := by
                  rw [LinearMap.mem_ker, map_sub, choose_spec (hsurj (f.hom.hom x)),
                    sub_self]
                have h0 := LinearMap.congr_fun
                  (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hu)) ⟨_, hsub⟩
                change u.hom.hom (x - _) = 0 at h0
                rw [map_sub] at h0; exact (sub_eq_zero.mp h0).symm))))
              (fun {T} u hu m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
                (fun y => by
                  have h1 := LinearMap.congr_fun
                    (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hm))
                    (Classical.choose (hsurj y))
                  change m.hom.hom (f.hom.hom _) = u.hom.hom _ at h1
                  rwa [choose_spec (hsurj y)] at h1)))) }⟩ }

  haveI instPresKer : ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y),
      PreservesLimit (parallelPair f 0) P.ι := fun X Y f =>
    preservesLimit_of_preserves_limit_cone (mkKer f).isLimit
      ((IsLimit.postcomposeHomEquiv (parallelPairCompIso P.ι f) (P.ι.mapCone (mkKer f).cone))
        (IsLimit.ofIsoLimit
          (KernelFork.IsLimit.ofι (ofHom (LinearMap.ker f.hom.hom).subtype)
            (ModuleCat.hom_ext (LinearMap.ext (fun z => z.2)))
            (fun {W} g hg => ofHom (LinearMap.codRestrict (LinearMap.ker f.hom.hom) g.hom
              (fun w => LinearMap.congr_fun (hom_ext_iff.mp hg) w)))
            (fun {_ _ _} => ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl)))
            (fun {_ _ _} m hm => ModuleCat.hom_ext (LinearMap.ext (fun w =>
              Subtype.ext (LinearMap.congr_fun (hom_ext_iff.mp hm) w)))))
          (Fork.ext (Iso.refl _) (by dsimp [mkKer, parallelPairCompIso, Fork.ι]; simp))))
  haveI instPresCoker : ∀ (X Y : P.FullSubcategory) (f : X ⟶ Y),
      PreservesColimit (parallelPair f 0) P.ι := fun X Y f =>
    preservesColimit_of_preserves_colimit_cocone (mkCoker f).isColimit
      ((IsColimit.precomposeInvEquiv (parallelPairCompIso P.ι f) (P.ι.mapCocone (mkCoker f).cocone))
        (IsColimit.ofIsoColimit
          (CokernelCofork.IsColimit.ofπ (ofHom (LinearMap.range f.hom.hom).mkQ)
            (ModuleCat.hom_ext (LinearMap.ext (fun x =>
              (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)))
            (fun {W} g hg => ofHom ((LinearMap.range f.hom.hom).liftQ g.hom (by
              rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun (hom_ext_iff.mp hg) x)))
            (fun {_ _ _} => ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl)))
            (fun {_ _ _} m hm => ModuleCat.hom_ext (LinearMap.ext (fun q =>
              Submodule.Quotient.induction_on _ q (fun y =>
                LinearMap.congr_fun (hom_ext_iff.mp hm) y)))))
          (Cofork.ext (Iso.refl _) (by dsimp [mkCoker, parallelPairCompIso, Cofork.π]; simp))))
  haveI instDC : HasDerivedCategory.{u + 1} P.FullSubcategory := HasDerivedCategory.standard _
  haveI instExt : HasExt.{u + 1} P.FullSubcategory := hasExt_of_hasDerivedCategory _
  exact
    { abelian := instAb
      hasDC := instDC
      hasExt := instExt
      additive := instAdd
      presLim := Functor.preservesFiniteLimits_of_preservesKernels P.ι
      presColim := Functor.preservesFiniteColimits_of_preservesCokernels P.ι }

lemma shortExact_in_subcat {P : ObjectProperty (ModuleCat.{u} R)} (hP : IsAbelianSubcat P)
    {X₁ X₂ X₃ : P.FullSubcategory} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃)
    (hinj : Function.Injective f.hom.hom)
    (hsurj : Function.Surjective g.hom.hom)
    (hex : ∀ x₂ : X₂.obj, g.hom.hom x₂ = 0 ↔ ∃ x₁ : X₁.obj, f.hom.hom x₁ = x₂) :
    let _ : Abelian P.FullSubcategory := (mkAbPkg hP).abelian
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  let _ : Abelian P.FullSubcategory := (mkAbPkg hP).abelian
  have hw : f ≫ g = 0 := hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext (fun x₁ => (hex (f.hom.hom x₁)).mpr ⟨x₁, rfl⟩)))
  refine ⟨hw, ?_⟩
  have hmono : Mono f := ⟨fun {Z} u v huv => hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext (fun z => hinj (LinearMap.congr_fun
      (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom huv)) z))))⟩
  have hepi : Epi g := ⟨fun {Z} u v huv => hom_ext _ (ModuleCat.hom_ext
    (LinearMap.ext (fun x₃ => by
      obtain ⟨x₂, rfl⟩ := hsurj x₃
      exact LinearMap.congr_fun
        (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom huv)) x₂)))⟩
  have hzero_ap : ∀ {W : P.FullSubcategory} (u : W ⟶ X₂), u ≫ g = 0 →
      ∀ w : W.obj, g.hom.hom (u.hom.hom w) = 0 := fun u hu w =>
    LinearMap.congr_fun (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hu)) w
  have hlim : IsLimit (KernelFork.ofι f hw) :=
    KernelFork.IsLimit.ofι f hw
      (fun {W} u hu => homMk (ofHom
        { toFun := fun w => Classical.choose ((hex (u.hom.hom w)).mp (hzero_ap u hu w))
          map_add' := fun w₁ w₂ => hinj (by
            have e1 := choose_spec ((hex (u.hom.hom w₁)).mp (hzero_ap u hu w₁))
            have e2 := choose_spec ((hex (u.hom.hom w₂)).mp (hzero_ap u hu w₂))
            have e12 := choose_spec
              ((hex (u.hom.hom (w₁ + w₂))).mp (hzero_ap u hu (w₁ + w₂)))
            exact e12.trans ((u.hom.hom.map_add w₁ w₂).trans
              ((congrArg₂ (· + ·) e1.symm e2.symm).trans (f.hom.hom.map_add _ _).symm)))
          map_smul' := fun r w => hinj (by
            have e1 := choose_spec ((hex (u.hom.hom w)).mp (hzero_ap u hu w))
            have er := choose_spec
              ((hex (u.hom.hom (r • w))).mp (hzero_ap u hu (r • w)))
            exact er.trans ((u.hom.hom.map_smul r w).trans
              ((congrArg (r • ·) e1.symm).trans (f.hom.hom.map_smul r _).symm))) }))
      (fun {W} u hu => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun w =>
        choose_spec ((hex (u.hom.hom w)).mp (hzero_ap u hu w))))))
      (fun {W} u hu m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun w =>
        hinj ((LinearMap.congr_fun (hom_ext_iff.mp
          (congrArg InducedCategory.Hom.hom hm)) w).trans
          (choose_spec ((hex (u.hom.hom w)).mp (hzero_ap u hu w))).symm)))))
  exact shortExact_of_mono_epi_kernel hw hmono hepi hlim

lemma surjective_of_epi_in_subcat {P : ObjectProperty (ModuleCat.{u} R)} (hP : IsAbelianSubcat P)
    {X Y : P.FullSubcategory} (f : X ⟶ Y)
    (hepi : @Epi P.FullSubcategory _ X Y f) :
    Function.Surjective f.hom.hom := by
  let _ : Abelian P.FullSubcategory := (mkAbPkg hP).abelian
  intro y
  have hQ : P (ModuleCat.of R (Y.obj ⧸ LinearMap.range f.hom.hom)) :=
    hP.quot (LinearMap.range f.hom.hom).mkQ (Submodule.mkQ_surjective _) Y.2
  let Q : P.FullSubcategory := ⟨ModuleCat.of R (Y.obj ⧸ LinearMap.range f.hom.hom), hQ⟩
  let πQ : Y ⟶ Q := homMk (ofHom (LinearMap.range f.hom.hom).mkQ)
  have h0 : f ≫ πQ = f ≫ 0 := by
    rw [comp_zero]
    exact hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun x =>
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩)))
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun
    (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom ((cancel_epi f).mp h0))) y)

lemma exact_functor_between_subcats {R₁ R₂ : Type u} [Ring R₁] [Ring R₂]
    {P₁ : ObjectProperty (ModuleCat.{u} R₁)} {P₂ : ObjectProperty (ModuleCat.{u} R₂)}
    (hP₁ : IsAbelianSubcat P₁) (hP₂ : IsAbelianSubcat P₂)
    (F : P₁.FullSubcategory ⥤ P₂.FullSubcategory)
    (hadd : ∀ {X Y : P₁.FullSubcategory} (f g : X ⟶ Y),
      (F.map (f + g)).hom = (F.map f).hom + (F.map g).hom)
    (hker : ∀ {X Y : P₁.FullSubcategory} (f : X ⟶ Y) (K : P₁.FullSubcategory) (ι : K ⟶ X),
      Function.Injective ι.hom.hom →
      (∀ x : X.obj, f.hom.hom x = 0 ↔ ∃ k : K.obj, ι.hom.hom k = x) →
      Function.Injective (F.map ι).hom.hom ∧
        ∀ x' : (F.obj X).obj, (F.map f).hom.hom x' = 0 ↔
          ∃ k' : (F.obj K).obj, (F.map ι).hom.hom k' = x')
    (hcoker : ∀ {X Y : P₁.FullSubcategory} (f : X ⟶ Y) (Q : P₁.FullSubcategory) (π : Y ⟶ Q),
      Function.Surjective π.hom.hom →
      (∀ y : Y.obj, π.hom.hom y = 0 ↔ ∃ x : X.obj, f.hom.hom x = y) →
      Function.Surjective (F.map π).hom.hom ∧
        ∀ y' : (F.obj Y).obj, (F.map π).hom.hom y' = 0 ↔
          ∃ x' : (F.obj X).obj, (F.map f).hom.hom x' = y') :
    let _ : Abelian P₁.FullSubcategory := (mkAbPkg hP₁).abelian
    let _ : Abelian P₂.FullSubcategory := (mkAbPkg hP₂).abelian
    Functor.Additive F ∧ Nonempty (PreservesFiniteLimits F) ∧
      Nonempty (PreservesFiniteColimits F) := by
  let _ : Abelian P₁.FullSubcategory := (mkAbPkg hP₁).abelian
  let _ : Abelian P₂.FullSubcategory := (mkAbPkg hP₂).abelian
  have hAdd : Functor.Additive F :=
    { map_add := fun {_ _ f g} => hom_ext P₂ (hadd f g) }
  have hKer : ∀ (X Y : P₁.FullSubcategory) (f : X ⟶ Y), PreservesLimit (parallelPair f 0) F := by
    intro X Y f
    let K : P₁.FullSubcategory :=
      ⟨ModuleCat.of R₁ ↥(LinearMap.ker f.hom.hom),
        hP₁.sub (LinearMap.ker f.hom.hom).subtype Subtype.val_injective X.2⟩
    let ι : K ⟶ X := homMk (ofHom (LinearMap.ker f.hom.hom).subtype)
    have hw : ι ≫ f = 0 := hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext (fun z : ↥(LinearMap.ker f.hom.hom) => z.2)))
    have hlim₁ : IsLimit (KernelFork.ofι ι hw) :=
      KernelFork.IsLimit.ofι ι hw
        (fun {W} g hg => homMk (ofHom
          (LinearMap.codRestrict (LinearMap.ker f.hom.hom) g.hom.hom (fun w =>
            LinearMap.congr_fun (hom_ext_iff.mp
              (congrArg InducedCategory.Hom.hom hg)) w))))
        (fun {_ _ _} => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))))
        (fun {_ _ _} m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun w =>
          Subtype.ext (LinearMap.congr_fun
            (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hm)) w)))))
    obtain ⟨hinjF, hexF⟩ := hker f K ι Subtype.val_injective
      (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩)
    have hwF : F.map ι ≫ F.map f = 0 := by rw [← F.map_comp, hw, Functor.map_zero]
    have hzF : ∀ {W : P₂.FullSubcategory} (u : W ⟶ F.obj X), u ≫ F.map f = 0 →
        ∀ w : W.obj, (F.map f).hom.hom (u.hom.hom w) = 0 := fun u hu w =>
      LinearMap.congr_fun (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hu)) w
    have hlim₂ : IsLimit (KernelFork.ofι (F.map ι) hwF) :=
      KernelFork.IsLimit.ofι (F.map ι) hwF
        (fun {W} u hu => homMk (ofHom
          { toFun := fun w => Classical.choose ((hexF (u.hom.hom w)).mp (hzF u hu w))
            map_add' := fun w₁ w₂ => hinjF (by
              have e1 := choose_spec ((hexF (u.hom.hom w₁)).mp (hzF u hu w₁))
              have e2 := choose_spec ((hexF (u.hom.hom w₂)).mp (hzF u hu w₂))
              have e12 := choose_spec
                ((hexF (u.hom.hom (w₁ + w₂))).mp (hzF u hu (w₁ + w₂)))
              exact e12.trans ((u.hom.hom.map_add w₁ w₂).trans
                ((congrArg₂ (· + ·) e1.symm e2.symm).trans ((F.map ι).hom.hom.map_add _ _).symm)))
            map_smul' := fun r w => hinjF (by
              have e1 := choose_spec ((hexF (u.hom.hom w)).mp (hzF u hu w))
              have er := choose_spec
                ((hexF (u.hom.hom (r • w))).mp (hzF u hu (r • w)))
              exact er.trans ((u.hom.hom.map_smul r w).trans
                ((congrArg (r • ·) e1.symm).trans ((F.map ι).hom.hom.map_smul r _).symm))) }))
        (fun {W} u hu => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun w =>
          choose_spec ((hexF (u.hom.hom w)).mp (hzF u hu w))))))
        (fun {W} u hu m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun w =>
          hinjF ((LinearMap.congr_fun (hom_ext_iff.mp
            (congrArg InducedCategory.Hom.hom hm)) w).trans
            (choose_spec ((hexF (u.hom.hom w)).mp (hzF u hu w))).symm)))))
    exact preservesLimit_of_preserves_limit_cone hlim₁
      ((IsLimit.postcomposeHomEquiv (parallelPairCompIso F f)
          (F.mapCone (KernelFork.ofι ι hw)))
        (IsLimit.ofIsoLimit hlim₂ (Fork.ext (Iso.refl _)
          (by dsimp [parallelPairCompIso, Fork.ι]; simp))))
  have hCoker : ∀ (X Y : P₁.FullSubcategory) (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F := by
    intro X Y f
    let Q : P₁.FullSubcategory :=
      ⟨ModuleCat.of R₁ (Y.obj ⧸ LinearMap.range f.hom.hom),
        hP₁.quot (LinearMap.range f.hom.hom).mkQ (Submodule.mkQ_surjective _) Y.2⟩
    let π : Y ⟶ Q := homMk (ofHom (LinearMap.range f.hom.hom).mkQ)
    have hw : f ≫ π = 0 := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun x =>
      (Submodule.Quotient.mk_eq_zero (LinearMap.range f.hom.hom)).mpr ⟨x, rfl⟩)))
    have hcol₁ : IsColimit (CokernelCofork.ofπ π hw) :=
      CokernelCofork.IsColimit.ofπ π hw
        (fun {W} g hg => homMk (ofHom
          ((LinearMap.range f.hom.hom).liftQ g.hom.hom (by
            rintro _ ⟨x, rfl⟩; exact LinearMap.congr_fun
              (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hg)) x))))
        (fun {_ _ _} => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))))
        (fun {_ _ _} m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun q =>
          Submodule.Quotient.induction_on _ q (fun y => LinearMap.congr_fun
            (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hm)) y)))))
    obtain ⟨hsurjF, hexF⟩ := hcoker f Q π (Submodule.mkQ_surjective _)
      (fun y => Submodule.Quotient.mk_eq_zero _)
    have hwF : F.map f ≫ F.map π = 0 := by rw [← F.map_comp, hw, Functor.map_zero]
    have hcol₂ : IsColimit (CokernelCofork.ofπ (F.map π) hwF) :=
      CokernelCofork.IsColimit.ofπ (F.map π) hwF
        (fun {T} u hu => homMk (ofHom
          { toFun := fun q => u.hom.hom (Classical.choose (hsurjF q))
            map_add' := fun q₁ q₂ => by
              obtain ⟨x', hx'⟩ := (hexF (Classical.choose (hsurjF (q₁ + q₂)) -
                (Classical.choose (hsurjF q₁) + Classical.choose (hsurjF q₂)))).mp (by
                  rw [map_sub, map_add, choose_spec (hsurjF (q₁ + q₂)),
                    choose_spec (hsurjF q₁), choose_spec (hsurjF q₂), sub_self])
              have h0 := LinearMap.congr_fun (hom_ext_iff.mp
                (congrArg InducedCategory.Hom.hom hu)) x'
              change u.hom.hom ((F.map f).hom.hom x') = 0 at h0
              rw [hx', map_sub, map_add] at h0; exact sub_eq_zero.mp h0
            map_smul' := fun r q => by
              obtain ⟨x', hx'⟩ := (hexF (Classical.choose (hsurjF (r • q)) -
                r • Classical.choose (hsurjF q))).mp (by
                  rw [map_sub, map_smul, choose_spec (hsurjF (r • q)),
                    choose_spec (hsurjF q), sub_self])
              have h0 := LinearMap.congr_fun (hom_ext_iff.mp
                (congrArg InducedCategory.Hom.hom hu)) x'
              change u.hom.hom ((F.map f).hom.hom x') = 0 at h0
              rw [hx', map_sub, map_smul] at h0; exact sub_eq_zero.mp h0 }))
        (fun {T} u hu => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun y' => by
          obtain ⟨x', hx'⟩ := (hexF (y' - Classical.choose (hsurjF ((F.map π).hom.hom y')))).mp
            (by rw [map_sub, choose_spec (hsurjF _), sub_self])
          have h0 := LinearMap.congr_fun (hom_ext_iff.mp
            (congrArg InducedCategory.Hom.hom hu)) x'
          change u.hom.hom ((F.map f).hom.hom x') = 0 at h0
          rw [hx', map_sub] at h0; exact (sub_eq_zero.mp h0).symm))))
        (fun {T} u hu m hm => hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun q => by
          have h1 := LinearMap.congr_fun (hom_ext_iff.mp
            (congrArg InducedCategory.Hom.hom hm)) (Classical.choose (hsurjF q))
          change m.hom.hom ((F.map π).hom.hom _) = u.hom.hom _ at h1
          rwa [choose_spec (hsurjF q)] at h1))))
    exact preservesColimit_of_preserves_colimit_cocone hcol₁
      ((IsColimit.precomposeInvEquiv (parallelPairCompIso F f)
          (F.mapCocone (CokernelCofork.ofπ π hw)))
        (IsColimit.ofIsoColimit hcol₂ (Cofork.ext (Iso.refl _)
          (by dsimp [parallelPairCompIso, Cofork.π]; simp))))
  exact ⟨hAdd, @preservesFinLimColim_of_ker_coker _ _ _ _ _ _ F hAdd hKer hCoker⟩

end FullAbelian

end MO251975Q2Cat

namespace MO251975Q2

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open OMA.S_mo_251975 MO251975Disproof MO251975Noeth MO251975Q2Cat

universe u

abbrev G2 : Type u := Sl2U.{u} × Sl2U.{u}

instance instG2LieRing : LieRing G2.{u} where
  bracket x y := (⁅x.1, y.1⁆, ⁅x.2, y.2⁆)
  add_lie x y z := Prod.ext (add_lie x.1 y.1 z.1) (add_lie x.2 y.2 z.2)
  lie_add x y z := Prod.ext (lie_add x.1 y.1 z.1) (lie_add x.2 y.2 z.2)
  lie_self x := Prod.ext (lie_self x.1) (lie_self x.2)
  leibniz_lie x y z := Prod.ext (leibniz_lie x.1 y.1 z.1) (leibniz_lie x.2 y.2 z.2)

instance instG2LieAlgebra : LieAlgebra ℂ G2.{u} where
  lie_smul c x y := Prod.ext (lie_smul c x.1 y.1) (lie_smul c x.2 y.2)

def e1G : G2.{u} := (eEl, 0)
def h1G : G2.{u} := (hEl, 0)
def f1G : G2.{u} := (fEl, 0)
def e2G : G2.{u} := (0, eEl)
def h2G : G2.{u} := (0, hEl)
def f2G : G2.{u} := (0, fEl)

lemma g2_decomp (x : G2.{u}) :
    x = x.1.down.ce • e1G.{u} + x.1.down.ch • h1G.{u} + x.1.down.cf • f1G.{u} +
        x.2.down.ce • e2G.{u} + x.2.down.ch • h2G.{u} + x.2.down.cf • f2G.{u} := by
  refine Prod.ext ?_ ?_
  · apply Sl2U.ext <;> simp [e1G, h1G, f1G, e2G, h2G, f2G, eEl, hEl, fEl,
      add_ce, add_ch, add_cf, smul_ce, smul_ch, smul_cf, mkSl2_ce, mkSl2_ch, mkSl2_cf]
  · apply Sl2U.ext <;> simp [e1G, h1G, f1G, e2G, h2G, f2G, eEl, hEl, fEl,
      add_ce, add_ch, add_cf, smul_ce, smul_ch, smul_cf, mkSl2_ce, mkSl2_ch, mkSl2_cf]

def fstLieHom : G2.{u} →ₗ⁅ℂ⁆ Sl2U.{u} where
  toFun := Prod.fst
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

def sndLieHom : G2.{u} →ₗ⁅ℂ⁆ Sl2U.{u} where
  toFun := Prod.snd
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

lemma g2_hasTrivialRadical : LieAlgebra.HasTrivialRadical ℂ G2.{u} := by
  rw [LieAlgebra.hasTrivialRadical_iff]
  let R := LieAlgebra.radical ℂ G2.{u}
  have hsolv : LieAlgebra.IsSolvable R := inferInstance
  have hproj : ∀ (π : G2.{u} →ₗ⁅ℂ⁆ Sl2U.{u}), Function.Surjective π →
      ∀ x ∈ R, π x = 0 := by
    intro π hπ
    let J : LieIdeal ℂ Sl2U.{u} :=
      { carrier := { y | ∃ x ∈ R, π x = y }
        add_mem' := by
          rintro _ _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
          exact ⟨x₁ + x₂, R.add_mem hx₁ hx₂, map_add π x₁ x₂⟩
        zero_mem' := ⟨0, R.zero_mem, map_zero π⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          exact ⟨c • x, R.smul_mem c hx, map_smul π c x⟩
        lie_mem := by
          rintro s _ ⟨x, hx, rfl⟩
          obtain ⟨g, rfl⟩ := hπ s
          exact ⟨⁅g, x⁆, R.lie_mem hx, π.map_lie g x⟩ }
    rcases sl2_ideal_eq_bot_or_top J with hbot | htop
    · intro x hx
      have hm : π x ∈ J := ⟨x, hx, rfl⟩
      rw [hbot] at hm; exact hm
    · exfalso; apply sl2_not_solvable.{u}
      let φ : R →ₗ⁅ℂ⁆ Sl2U.{u} :=
        { toFun := fun r => π r.1
          map_add' := fun r₁ r₂ => map_add π r₁.1 r₂.1
          map_smul' := fun c r => map_smul π c r.1
          map_lie' := fun {r₁ r₂} => π.map_lie r₁.1 r₂.1 }
      refine isSolvable_of_surj φ (fun y => ?_) hsolv
      have hy : y ∈ J := by rw [htop]; trivial
      obtain ⟨x, hx, rfl⟩ := hy; exact ⟨⟨x, hx⟩, rfl⟩
  have h1 := hproj fstLieHom (fun y => ⟨(y, 0), rfl⟩)
  have h2 := hproj sndLieHom (fun y => ⟨(0, y), rfl⟩)
  ext x; constructor
  · intro hx; exact Prod.ext (h1 x hx) (h2 x hx)
  · intro hx; rw [hx]; exact R.zero_mem

def h2Sub : LieSubalgebra ℂ G2.{u} where
  carrier := { x | x.1 ∈ hSub.{u} ∧ x.2 ∈ hSub.{u} }
  add_mem' hx hy := ⟨hSub.add_mem hx.1 hy.1, hSub.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨hSub.{u}.zero_mem, hSub.{u}.zero_mem⟩
  smul_mem' c _ hx := ⟨hSub.smul_mem c hx.1, hSub.smul_mem c hx.2⟩
  lie_mem' hx hy := ⟨hSub.lie_mem hx.1 hy.1, hSub.lie_mem hx.2 hy.2⟩

def b2Sub : LieSubalgebra ℂ G2.{u} where
  carrier := { x | x.1 ∈ bSub.{u} ∧ x.2 ∈ bSub.{u} }
  add_mem' hx hy := ⟨bSub.add_mem hx.1 hy.1, bSub.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨bSub.{u}.zero_mem, bSub.{u}.zero_mem⟩
  smul_mem' c _ hx := ⟨bSub.smul_mem c hx.1, bSub.smul_mem c hx.2⟩
  lie_mem' hx hy := ⟨bSub.lie_mem hx.1 hy.1, bSub.lie_mem hx.2 hy.2⟩

def n2Sub : LieSubalgebra ℂ G2.{u} where
  carrier := { x | x.1 ∈ nSub.{u} ∧ x.2 ∈ nSub.{u} }
  add_mem' hx hy := ⟨nSub.add_mem hx.1 hy.1, nSub.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨nSub.{u}.zero_mem, nSub.{u}.zero_mem⟩
  smul_mem' c _ hx := ⟨nSub.smul_mem c hx.1, nSub.smul_mem c hx.2⟩
  lie_mem' hx hy := ⟨nSub.lie_mem hx.1 hy.1, nSub.lie_mem hx.2 hy.2⟩

lemma h1G_mem_h2 : h1G.{u} ∈ h2Sub.{u} := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
lemma h2G_mem_h2 : h2G.{u} ∈ h2Sub.{u} := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
lemma h1G_mem_b2 : h1G.{u} ∈ b2Sub.{u} := ⟨rfl, rfl⟩
lemma h2G_mem_b2 : h2G.{u} ∈ b2Sub.{u} := ⟨rfl, rfl⟩
lemma e1G_mem_b2 : e1G.{u} ∈ b2Sub.{u} := ⟨rfl, rfl⟩
lemma e2G_mem_b2 : e2G.{u} ∈ b2Sub.{u} := ⟨rfl, rfl⟩
lemma e1G_mem_n2 : e1G.{u} ∈ n2Sub.{u} := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
lemma e2G_mem_n2 : e2G.{u} ∈ n2Sub.{u} := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

lemma g2_lie_fst (x y : G2.{u}) : ⁅x, y⁆.1 = ⁅x.1, y.1⁆ := rfl
lemma g2_lie_snd (x y : G2.{u}) : ⁅x, y⁆.2 = ⁅x.2, y.2⁆ := rfl

lemma h2Sub_lie_eq_zero (x y : h2Sub.{u}) : ⁅x, y⁆ = 0 := by
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · obtain ⟨hxe, hxf⟩ := x.2.1; obtain ⟨hye, hyf⟩ := y.2.1
    apply Sl2U.ext <;> simp [g2_lie_fst, lie_ce, lie_ch, lie_cf, hxe, hxf, hye, hyf,
      zero_ce, zero_ch, zero_cf]
  · obtain ⟨hxe, hxf⟩ := x.2.2; obtain ⟨hye, hyf⟩ := y.2.2
    apply Sl2U.ext <;> simp [g2_lie_snd, lie_ce, lie_ch, lie_cf, hxe, hxf, hye, hyf,
      zero_ce, zero_ch, zero_cf]

lemma n2Sub_lie_eq_zero (x y : n2Sub.{u}) : ⁅x, y⁆ = 0 := by
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · obtain ⟨hxh, hxf⟩ := x.2.1; obtain ⟨hyh, hyf⟩ := y.2.1
    apply Sl2U.ext <;> simp [g2_lie_fst, lie_ce, lie_ch, lie_cf, hxh, hxf, hyh, hyf,
      zero_ce, zero_ch, zero_cf]
  · obtain ⟨hxh, hxf⟩ := x.2.2; obtain ⟨hyh, hyf⟩ := y.2.2
    apply Sl2U.ext <;> simp [g2_lie_snd, lie_ce, lie_ch, lie_cf, hxh, hxf, hyh, hyf,
      zero_ce, zero_ch, zero_cf]

lemma b2Sub_lie_mem_n2 (x y : b2Sub.{u}) : (⁅x, y⁆ : G2.{u}) ∈ n2Sub.{u} := by
  obtain ⟨hxf1, hxf2⟩ := x.2; obtain ⟨hyf1, hyf2⟩ := y.2
  exact ⟨⟨by change (⁅x.1.1, y.1.1⁆).down.ch = 0; rw [lie_ch, hxf1, hyf1]; ring,
          by change (⁅x.1.1, y.1.1⁆).down.cf = 0; rw [lie_cf, hxf1, hyf1]; ring⟩,
         ⟨by change (⁅x.1.2, y.1.2⁆).down.ch = 0; rw [lie_ch, hxf2, hyf2]; ring,
          by change (⁅x.1.2, y.1.2⁆).down.cf = 0; rw [lie_cf, hxf2, hyf2]; ring⟩⟩

lemma g2_isCartanBorelNilrad : IsCartanBorelNilrad h2Sub.{u} b2Sub.{u} n2Sub.{u} := by
  have hhc : h2Sub.{u}.IsCartanSubalgebra :=
    { nilpotent := abelian_isNilpotent h2Sub_lie_eq_zero
      self_normalizing := le_antisymm (fun x hx => by
        rw [LieSubalgebra.mem_normalizer_iff] at hx
        have h1 := hx h1G.{u} h1G_mem_h2.{u}
        have h2 := hx h2G.{u} h2G_mem_h2.{u}
        have h1e : (2 : ℂ) * (x.1.down.ch * 0 - x.1.down.ce * 1) = 0 := h1.1.1
        have h1f : (2 : ℂ) * (x.1.down.cf * 1 - x.1.down.ch * 0) = 0 := h1.1.2
        have h2e : (2 : ℂ) * (x.2.down.ch * 0 - x.2.down.ce * 1) = 0 := h2.2.1
        have h2f : (2 : ℂ) * (x.2.down.cf * 1 - x.2.down.ch * 0) = 0 := h2.2.2
        exact ⟨⟨by linear_combination -h1e / 2, by linear_combination h1f / 2⟩,
               ⟨by linear_combination -h2e / 2, by linear_combination h2f / 2⟩⟩)
        h2Sub.le_normalizer }
  have hhb : h2Sub.{u} ≤ b2Sub.{u} := fun _ hx => ⟨hx.1.2, hx.2.2⟩
  have hbor : IsBorelSubalgebra b2Sub.{u} := by
    refine ⟨⟨2, ?_⟩, fun b' hbb' hsolv' => le_antisymm ?_ hbb'⟩
    · let nInB : LieIdeal ℂ b2Sub.{u} :=
        { carrier := { z : b2Sub.{u} | (z : G2.{u}) ∈ n2Sub.{u} }
          add_mem' := fun ha hb => n2Sub.add_mem ha hb
          zero_mem' := n2Sub.{u}.zero_mem
          smul_mem' := fun c _ ha => n2Sub.smul_mem c ha
          lie_mem := fun {a b} _ => b2Sub_lie_mem_n2 a b }
      have hd1 : derivedSeries ℂ b2Sub.{u} 1 ≤ nInB := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        exact lie_ideal_bracket_le (R := ℂ) _ _ nInB (fun a _ b _ => b2Sub_lie_mem_n2 a b)
      have hd2 : derivedSeries ℂ b2Sub.{u} 2 = ⊥ := le_antisymm (by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
        refine lie_ideal_bracket_le (R := ℂ) _ _ ⊥ (fun a ha b hb => ?_)
        rw [LieSubmodule.mem_bot]; apply Subtype.ext
        change (⁅a.1, b.1⁆ : G2.{u}) = 0
        exact congrArg Subtype.val (n2Sub_lie_eq_zero ⟨a.1, hd1 ha⟩ ⟨b.1, hd1 hb⟩)) bot_le
      exact le_antisymm (fun z hz => by
        have hz' := derivedSeries_int_le_complex 2 z hz; rwa [hd2] at hz') bot_le
    · have hmax1 := sl2_isCartanBorelNilrad.{u}.2.2.1.2
      let b1 : LieSubalgebra ℂ Sl2U.{u} := b'.map fstLieHom
      let b2 : LieSubalgebra ℂ Sl2U.{u} := b'.map sndLieHom
      have hb1 : bSub.{u} ≤ b1 := fun s hs => ⟨(s, 0), hbb' ⟨hs, rfl⟩, rfl⟩
      have hb2 : bSub.{u} ≤ b2 := fun s hs => ⟨(0, s), hbb' ⟨rfl, hs⟩, rfl⟩
      have hs1 : LieAlgebra.IsSolvable b1 := by
        let φ : b' →ₗ⁅ℂ⁆ b1 :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := fun {_ _} => rfl }
        exact isSolvable_of_surj φ (fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩) hsolv'
      have hs2 : LieAlgebra.IsSolvable b2 := by
        let φ : b' →ₗ⁅ℂ⁆ b2 :=
          { toFun := fun x => ⟨x.1.2, ⟨x.1, x.2, rfl⟩⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl
            map_lie' := fun {_ _} => rfl }
        exact isSolvable_of_surj φ (fun ⟨_, x, hx, h⟩ => ⟨⟨x, hx⟩, Subtype.ext h⟩) hsolv'
      have he1 := hmax1 b1 hb1 hs1
      have he2 := hmax1 b2 hb2 hs2
      intro x hx
      have hx1 : x.1 ∈ b1 := ⟨x, hx, rfl⟩
      have hx2 : x.2 ∈ b2 := ⟨x, hx, rfl⟩
      rw [he1] at hx1; rw [he2] at hx2
      exact ⟨hx1, hx2⟩
  have hnil : IsNilpotentRadical b2Sub.{u} n2Sub.{u} := by
    refine ⟨fun _ hx => ⟨hx.1.2, hx.2.2⟩, ?_, ?_, ?_⟩
    · intro x hx y hy
      exact b2Sub_lie_mem_n2 ⟨x, hx⟩ ⟨y, ⟨hy.1.2, hy.2.2⟩⟩
    · exact abelian_isNilpotent n2Sub_lie_eq_zero
    · intro I hInil x hxI
      obtain ⟨k, hk⟩ := hInil
      have hch0 : ∀ (y : b2Sub.{u}) (c : ℂ), ⁅x, y⁆ = c • y → (y : G2.{u}) ≠ 0 → c = 0 := by
        intro y c hxy hyne
        by_contra hc2
        have hyI : y ∈ I := by
          have h1 : c • y ∈ I := by
            rw [← hxy, ← lie_skew]; exact I.neg_mem (I.lie_mem hxI)
          simpa [smul_smul, inv_mul_cancel₀ hc2] using I.smul_mem c⁻¹ h1
        let yI : I := ⟨y, hyI⟩
        let xI : I := ⟨x, hxI⟩
        have hmem : ∀ m : ℕ, c ^ m • yI ∈ LieModule.lowerCentralSeries ℤ I I m := by
          intro m; induction m with
          | zero => exact LieSubmodule.mem_top _
          | succ m ih =>
            have hbr : ⁅xI, c ^ m • yI⁆ = c ^ (m + 1) • yI := by
              apply Subtype.ext
              change ⁅x, c ^ m • y⁆ = c ^ (m + 1) • y
              rw [lie_smul, hxy, smul_smul, pow_succ', mul_comm]
            rw [← hbr, LieModule.lowerCentralSeries_succ]
            exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top xI) ih
        have h0 : c ^ k • yI = 0 := by
          have hm := hmem k; rw [hk] at hm; exact hm
        have h0' : c ^ k • (y : G2.{u}) = 0 := congrArg (fun z : I => (z.1 : G2.{u})) h0
        exact hyne ((smul_eq_zero.mp h0').resolve_left (pow_ne_zero k hc2))
      have hc1 : 2 * x.1.1.down.ch = 0 := by
        refine hch0 ⟨e1G.{u}, e1G_mem_b2.{u}⟩ (2 * x.1.1.down.ch) ?_ ?_
        · apply Subtype.ext; refine Prod.ext ?_ ?_
          · have hxf : x.1.1.down.cf = 0 := x.2.1
            apply Sl2U.ext <;> simp [g2_lie_fst, e1G, eEl, lie_ce, lie_ch, lie_cf,
              smul_ce, smul_ch, smul_cf, mkSl2_ce, mkSl2_ch, mkSl2_cf, hxf]
          · apply Sl2U.ext <;> simp [g2_lie_snd, e1G, zero_ce, zero_ch, zero_cf]
        · intro h
          exact one_ne_zero (congrArg (fun z : G2.{u} => z.1.down.ce) h)
      have hc2 : 2 * x.1.2.down.ch = 0 := by
        refine hch0 ⟨e2G.{u}, e2G_mem_b2.{u}⟩ (2 * x.1.2.down.ch) ?_ ?_
        · apply Subtype.ext; refine Prod.ext ?_ ?_
          · apply Sl2U.ext <;> simp [g2_lie_fst, e2G, zero_ce, zero_ch, zero_cf]
          · have hxf : x.1.2.down.cf = 0 := x.2.2
            apply Sl2U.ext <;> simp [g2_lie_snd, e2G, eEl, lie_ce, lie_ch, lie_cf,
              smul_ce, smul_ch, smul_cf, mkSl2_ce, mkSl2_ch, mkSl2_cf, hxf]
        · intro h
          exact one_ne_zero (congrArg (fun z : G2.{u} => z.2.down.ce) h)
      exact ⟨⟨(mul_eq_zero.mp hc1).resolve_left two_ne_zero, x.2.1⟩,
             ⟨(mul_eq_zero.mp hc2).resolve_left two_ne_zero, x.2.2⟩⟩
  exact ⟨hhc, hhb, hbor, hnil⟩

lemma hhb2 : h2Sub.{u} ≤ b2Sub.{u} := g2_isCartanBorelNilrad.2.1
lemma hnb2 : n2Sub.{u} ≤ b2Sub.{u} := g2_isCartanBorelNilrad.2.2.2.1

abbrev Ug2 : Type u := UniversalEnvelopingAlgebra ℂ G2.{u}
abbrev Ub2 : Type u := UniversalEnvelopingAlgebra ℂ b2Sub.{u}
abbrev Un2 : Type u := UniversalEnvelopingAlgebra ℂ n2Sub.{u}

section JointWeight

variable {R : Type u} [Ring R] [Algebra ℂ R]

def IsJE (t₁ t₂ : R) (μ : ℂ × ℂ) {M : Type u} [AddCommGroup M] [Module R M]
    (m : M) : Prop :=
  t₁ • m = algebraMap ℂ R μ.1 • m ∧ t₂ • m = algebraMap ℂ R μ.2 • m

lemma isJointEig_zero (t₁ t₂ : R) (μ : ℂ × ℂ) {M : Type u} [AddCommGroup M] [Module R M] :
    IsJE t₁ t₂ μ (0 : M) := by
  simp [IsJE]

lemma isJointEig_add {t₁ t₂ : R} {μ : ℂ × ℂ} {M : Type u} [AddCommGroup M] [Module R M]
    {x y : M} (hx : IsJE t₁ t₂ μ x) (hy : IsJE t₁ t₂ μ y) :
    IsJE t₁ t₂ μ (x + y) :=
  ⟨by rw [smul_add, hx.1, hy.1, smul_add], by rw [smul_add, hx.2, hy.2, smul_add]⟩

lemma isJointEig_csmul {t₁ t₂ : R} {μ : ℂ × ℂ} {M : Type u} [AddCommGroup M] [Module R M]
    (c : ℂ) {x : M} (hx : IsJE t₁ t₂ μ x) :
    IsJE t₁ t₂ μ (algebraMap ℂ R c • x) :=
  ⟨by rw [← mul_smul, ← Algebra.commutes, mul_smul, hx.1, ← mul_smul, Algebra.commutes, mul_smul],
   by rw [← mul_smul, ← Algebra.commutes, mul_smul, hx.2, ← mul_smul, Algebra.commutes, mul_smul]⟩

lemma isJointEig_map {t₁ t₂ : R} {μ : ℂ × ℂ}
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : M₁ →ₗ[R] M₂) {x : M₁} (hx : IsJE t₁ t₂ μ x) :
    IsJE t₁ t₂ μ (φ x) :=
  ⟨by rw [← map_smul, hx.1, map_smul], by rw [← map_smul, hx.2, map_smul]⟩

lemma isJointEig_shift {t₁ t₂ u : R} {δ μ : ℂ × ℂ}
    (h₁ : t₁ * u - u * t₁ = algebraMap ℂ R δ.1 * u)
    (h₂ : t₂ * u - u * t₂ = algebraMap ℂ R δ.2 * u)
    {M : Type u} [AddCommGroup M] [Module R M] {x : M} (hx : IsJE t₁ t₂ μ x) :
    IsJE t₁ t₂ (μ + δ) (u • x) := by
  have e₁ : t₁ * u = u * t₁ + algebraMap ℂ R δ.1 * u := eq_add_of_sub_eq' h₁
  have e₂ : t₂ * u = u * t₂ + algebraMap ℂ R δ.2 * u := eq_add_of_sub_eq' h₂
  refine ⟨?_, ?_⟩
  · show t₁ • (u • x) = algebraMap ℂ R (μ.1 + δ.1) • (u • x)
    rw [← mul_smul, e₁, add_smul, mul_smul, hx.1, ← mul_smul, ← Algebra.commutes, mul_smul,
      mul_smul, ← add_smul, ← map_add]
  · show t₂ • (u • x) = algebraMap ℂ R (μ.2 + δ.2) • (u • x)
    rw [← mul_smul, e₂, add_smul, mul_smul, hx.2, ← mul_smul, ← Algebra.commutes, mul_smul,
      mul_smul, ← add_smul, ← map_add]

def IsJSS (t₁ t₂ : R) (M : Type u) [AddCommGroup M] [Module R M] : Prop :=
  ∀ m : M, ∃ (S : Finset (ℂ × ℂ)) (f : ℂ × ℂ → M),
    (∀ μ ∈ S, IsJE t₁ t₂ μ (f μ)) ∧ S.sum f = m

noncomputable def lagrangeOp (t : R) (c : ℂ) {M : Type u} [AddCommGroup M] [Module R M] :
    List ℂ → M →+ M
  | [] => AddMonoidHom.id M
  | a :: l =>
    let rest := lagrangeOp t c l
    if a = c then rest
    else
      { toFun := fun m => algebraMap ℂ R (c - a)⁻¹ • (t • rest m - algebraMap ℂ R a • rest m)
        map_zero' := by simp
        map_add' := fun x y => by rw [map_add, smul_add, smul_add, add_sub_add_comm, smul_add] }

lemma lagrangeOp_eig_same (t : R) (c : ℂ) {M : Type u} [AddCommGroup M] [Module R M]
    (l : List ℂ) {m : M} (hm : t • m = algebraMap ℂ R c • m) :
    lagrangeOp t c l m = m := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = c
    · simp [lagrangeOp, h, ih]
    · simp only [lagrangeOp, h, ↓reduceIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ih, hm]
      rw [← sub_smul, ← map_sub, ← mul_smul, ← map_mul,
        inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm h)), map_one, one_smul]

lemma lagrangeOp_eig_other (t : R) (c μ : ℂ) {M : Type u} [AddCommGroup M] [Module R M]
    (l : List ℂ) {m : M} (hm : t • m = algebraMap ℂ R μ • m) (hne : μ ≠ c) (hmem : μ ∈ l) :
    lagrangeOp t c l m = 0 := by
  induction l with
  | nil => cases hmem
  | cons a l ih =>
    by_cases hac : a = c
    · have hml : μ ∈ l := (List.mem_cons.mp hmem).resolve_left (fun h => hne (h.trans hac))
      simp [lagrangeOp, hac, ih hml]
    · simp only [lagrangeOp, hac, ↓reduceIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rcases List.mem_cons.mp hmem with rfl | hml
      · have hrest : ∀ l' : List ℂ, t • lagrangeOp t c l' m = algebraMap ℂ R μ • lagrangeOp t c l' m := by
          intro l'; induction l' with
          | nil => exact hm
          | cons b l' ih' =>
            by_cases hbc : b = c
            · simp [lagrangeOp, hbc, ih']
            · simp only [lagrangeOp, hbc, ↓reduceIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ih']
              rw [← sub_smul, ← map_sub, ← mul_smul t, ← Algebra.commutes (c - b)⁻¹ t, mul_smul,
                ← mul_smul t, ← Algebra.commutes (μ - b) t, mul_smul, ih',
                ← mul_smul, ← map_mul, ← mul_smul, ← map_mul,
                ← mul_smul (algebraMap ℂ R μ), ← map_mul, ← mul_smul, ← map_mul]
              congr 2; ring
        rw [hrest l, sub_self, smul_zero]
      · rw [ih hml, smul_zero, smul_zero, sub_self, smul_zero]

lemma lagrangeOp_preserves_eig2 (t₁ t₂ : R) (c μ₂ : ℂ) {M : Type u} [AddCommGroup M] [Module R M]
    (l : List ℂ) {m : M} (h1 : t₁ • m = algebraMap ℂ R c • m)
    (h2 : t₂ • m = algebraMap ℂ R μ₂ • m) :
    t₂ • lagrangeOp t₁ c l m = algebraMap ℂ R μ₂ • lagrangeOp t₁ c l m := by
  rw [lagrangeOp_eig_same t₁ c l h1]; exact h2

lemma lagrangeOp_mem_inv (t : R) (c : ℂ) {M : Type u} [AddCommGroup M] [Module R M]
    (N : Set M) (hsub : ∀ x ∈ N, ∀ y ∈ N, x - y ∈ N)
    (hc : ∀ d : ℂ, ∀ x ∈ N, algebraMap ℂ R d • x ∈ N)
    (ht : ∀ x ∈ N, t • x ∈ N) (l : List ℂ) {m : M} (hm : m ∈ N) :
    lagrangeOp t c l m ∈ N := by
  induction l with
  | nil => exact hm
  | cons a l ih =>
    by_cases h : a = c
    · simp [lagrangeOp, h, ih]
    · simp only [lagrangeOp, h, ↓reduceIte, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      exact hc _ _ (hsub _ (ht _ ih) _ (hc _ _ ih))

lemma joint_decomp_extract {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    {S U : Finset (ℂ × ℂ)} {f : ℂ × ℂ → M} (hSU : S ⊆ U)
    (hf : ∀ μ ∈ S, IsJE t₁ t₂ μ (f μ))
    (l₁ l₂ : List ℂ)
    (hl₁ : ∀ μ ∈ U, μ.1 ∈ l₁) (hl₂ : ∀ μ ∈ U, μ.2 ∈ l₂) (ν : ℂ × ℂ) :
    haveI := Classical.decEq (ℂ × ℂ)
    lagrangeOp t₂ ν.2 l₂ (lagrangeOp t₁ ν.1 l₁ (S.sum f)) =
      if ν ∈ S then f ν else 0 := by
  classical
  rw [map_sum, map_sum]
  have hterm : ∀ μ ∈ S,
      lagrangeOp t₂ ν.2 l₂ (lagrangeOp t₁ ν.1 l₁ (f μ)) = if μ = ν then f μ else 0 := by
    intro μ hμ
    by_cases h1 : μ.1 = ν.1
    · rw [lagrangeOp_eig_same t₁ ν.1 l₁ (h1 ▸ (hf μ hμ).1)]
      by_cases h2 : μ.2 = ν.2
      · have heq : μ = ν := Prod.ext h1 h2
        rw [if_pos heq, lagrangeOp_eig_same t₂ ν.2 l₂ (h2 ▸ (hf μ hμ).2)]
      · have hne : μ ≠ ν := fun h => h2 (congrArg Prod.snd h)
        rw [if_neg hne, lagrangeOp_eig_other t₂ ν.2 μ.2 l₂ (hf μ hμ).2 h2 (hl₂ μ (hSU hμ))]
    · have hne : μ ≠ ν := fun h => h1 (congrArg Prod.fst h)
      rw [if_neg hne, lagrangeOp_eig_other t₁ ν.1 μ.1 l₁ (hf μ hμ).1 h1 (hl₁ μ (hSU hμ)),
        map_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hν : ν ∈ S
  · rw [if_pos hν, Finset.sum_eq_single ν (fun μ _ hne => if_neg hne)
      (fun h => absurd hν h), if_pos rfl]
  · rw [if_neg hν]; exact Finset.sum_eq_zero (fun μ hμ => if_neg (fun h => by subst h; exact hν hμ))

noncomputable def wtProj {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) (m : M) : M :=
  let S := Classical.choose (hss m)
  let f := Classical.choose (choose_spec (hss m))
  @ite M (ν ∈ S) (Classical.propDecidable _) (f ν) 0

lemma wtProj_of_decomp {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) {m : M} {S : Finset (ℂ × ℂ)} {f : ℂ × ℂ → M}
    (hf : ∀ μ ∈ S, IsJE t₁ t₂ μ (f μ)) (hsum : S.sum f = m) (ν : ℂ × ℂ) :
    wtProj hss ν m = @ite M (ν ∈ S) (Classical.propDecidable _) (f ν) 0 := by
  classical
  let S₀ := Classical.choose (hss m)
  let f₀ := Classical.choose (choose_spec (hss m))
  obtain ⟨hf₀, hsum₀⟩ := choose_spec (choose_spec (hss m))
  let U := S₀ ∪ S
  let l₁ := (U.image Prod.fst).toList
  let l₂ := (U.image Prod.snd).toList
  have hl₁ : ∀ μ ∈ U, μ.1 ∈ l₁ := fun μ hμ =>
    Finset.mem_toList.mpr (Finset.mem_image_of_mem Prod.fst hμ)
  have hl₂ : ∀ μ ∈ U, μ.2 ∈ l₂ := fun μ hμ =>
    Finset.mem_toList.mpr (Finset.mem_image_of_mem Prod.snd hμ)
  have e₀ := joint_decomp_extract Finset.subset_union_left hf₀ l₁ l₂ hl₁ hl₂ ν
  have e₁ := joint_decomp_extract Finset.subset_union_right hf l₁ l₂ hl₁ hl₂ ν
  rw [hsum₀] at e₀; rw [hsum] at e₁
  have h1 : wtProj hss ν m = lagrangeOp t₂ ν.2 l₂ (lagrangeOp t₁ ν.1 l₁ m) := by
    rw [e₀]; change @ite M (ν ∈ S₀) (Classical.propDecidable _) (f₀ ν) 0 = _; split_ifs <;> rfl
  rw [h1, e₁]; split_ifs <;> rfl

lemma wtProj_isJointEig {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) (m : M) :
    IsJE t₁ t₂ ν (wtProj hss ν m) := by
  let S₀ := Classical.choose (hss m)
  let f₀ := Classical.choose (choose_spec (hss m))
  obtain ⟨hf₀, _⟩ := choose_spec (choose_spec (hss m))
  simp only [wtProj]
  split_ifs with h
  · exact hf₀ ν h
  · exact isJointEig_zero t₁ t₂ ν

lemma wtProj_zero {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) :
    wtProj hss ν (0 : M) = 0 := by
  classical
  have h := wtProj_of_decomp hss (m := 0) (S := ∅) (f := fun _ => 0)
    (fun _ h => absurd h (Finset.notMem_empty _)) Finset.sum_empty ν
  simpa using h

lemma wtProj_add {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) (x y : M) :
    wtProj hss ν (x + y) = wtProj hss ν x + wtProj hss ν y := by
  classical
  obtain ⟨Sx, fx, hfx, rfl⟩ := hss x
  obtain ⟨Sy, fy, hfy, rfl⟩ := hss y
  let U := Sx ∪ Sy
  let g : ℂ × ℂ → M := fun μ => (if μ ∈ Sx then fx μ else 0) + (if μ ∈ Sy then fy μ else 0)
  have hg : ∀ μ ∈ U, IsJE t₁ t₂ μ (g μ) := fun μ _ => by
    refine isJointEig_add ?_ ?_
    · by_cases h : μ ∈ Sx
      · rw [if_pos h]; exact hfx μ h
      · rw [if_neg h]; exact isJointEig_zero t₁ t₂ μ
    · by_cases h : μ ∈ Sy
      · rw [if_pos h]; exact hfy μ h
      · rw [if_neg h]; exact isJointEig_zero t₁ t₂ μ
  have hsum : U.sum g = Sx.sum fx + Sy.sum fy := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left
        (fun μ _ h => if_neg h)]
      exact Finset.sum_congr rfl (fun μ h => if_pos h)
    · rw [← Finset.sum_subset Finset.subset_union_right
        (fun μ _ h => if_neg h)]
      exact Finset.sum_congr rfl (fun μ h => if_pos h)
  rw [wtProj_of_decomp hss hg hsum ν, wtProj_of_decomp hss hfx rfl ν,
    wtProj_of_decomp hss hfy rfl ν]
  by_cases h : ν ∈ U
  · rw [if_pos h]; simp only [g]; congr 2
  · rw [if_neg h, if_neg (fun hx => h (Finset.mem_union_left _ hx)),
      if_neg (fun hy => h (Finset.mem_union_right _ hy)), add_zero]

lemma wtProj_neg {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) (x : M) :
    wtProj hss ν (-x) = -wtProj hss ν x :=
  eq_neg_of_add_eq_zero_left (by rw [← wtProj_add, neg_add_cancel, wtProj_zero])

lemma wtProj_sub {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) (x y : M) :
    wtProj hss ν (x - y) = wtProj hss ν x - wtProj hss ν y := by
  rw [sub_eq_add_neg, wtProj_add, wtProj_neg, sub_eq_add_neg]

lemma wtProj_csmul {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) (c : ℂ) (x : M) :
    wtProj hss ν (algebraMap ℂ R c • x) = algebraMap ℂ R c • wtProj hss ν x := by
  classical
  obtain ⟨S, f, hf, rfl⟩ := hss x
  have hsum : S.sum (fun μ => algebraMap ℂ R c • f μ) = algebraMap ℂ R c • S.sum f :=
    (Finset.smul_sum).symm
  rw [wtProj_of_decomp hss (fun μ hμ => isJointEig_csmul c (hf μ hμ)) hsum ν,
    wtProj_of_decomp hss hf rfl ν]
  by_cases h : ν ∈ S <;> simp [h]

lemma wtProj_sum {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M] {ι : Type*}
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) (s : Finset ι) (g : ι → M) :
    wtProj hss ν (s.sum g) = s.sum (fun i => wtProj hss ν (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wtProj_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wtProj_add, ih]

lemma wtProj_eq_self {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) {ν : ℂ × ℂ} {m : M} (hm : IsJE t₁ t₂ ν m) :
    wtProj hss ν m = m := by
  classical
  have h := wtProj_of_decomp hss (S := {ν}) (f := fun _ => m)
    (fun μ hμ => by rw [Finset.mem_singleton.mp hμ]; exact hm) (Finset.sum_singleton _ _) ν
  simpa using h

lemma wtProj_eq_zero_of_ne {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) {μ ν : ℂ × ℂ} {m : M}
    (hm : IsJE t₁ t₂ μ m) (hne : ν ≠ μ) :
    wtProj hss ν m = 0 := by
  classical
  have h := wtProj_of_decomp hss (S := {μ}) (f := fun _ => m)
    (fun κ hκ => by rw [Finset.mem_singleton.mp hκ]; exact hm) (Finset.sum_singleton _ _) ν
  simpa [hne] using h

lemma wtProj_idem {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (μ ν : ℂ × ℂ) (m : M) :
    haveI := Classical.decEq (ℂ × ℂ)
    wtProj hss ν (wtProj hss μ m) = if ν = μ then wtProj hss μ m else 0 := by
  classical
  by_cases h : ν = μ
  · rw [if_pos h, h]; exact wtProj_eq_self hss (wtProj_isJointEig hss μ m)
  · rw [if_neg h]; exact wtProj_eq_zero_of_ne hss (wtProj_isJointEig hss μ m) h

lemma wtProj_finset_sum {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (m : M) :
    ∃ S : Finset (ℂ × ℂ), (∀ ν ∉ S, wtProj hss ν m = 0) ∧ S.sum (fun ν => wtProj hss ν m) = m := by
  classical
  obtain ⟨S, f, hf, hsum⟩ := hss m
  refine ⟨S, fun ν hν => by rw [wtProj_of_decomp hss hf hsum ν, if_neg hν], ?_⟩
  refine (Finset.sum_congr rfl (fun ν hν => ?_)).trans hsum
  rw [wtProj_of_decomp hss hf hsum ν, if_pos hν]

lemma wtProj_ext {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) {x y : M}
    (h : ∀ ν : ℂ × ℂ, wtProj hss ν x = wtProj hss ν y) : x = y := by
  obtain ⟨S, _, hS⟩ := wtProj_finset_sum hss (x - y)
  have h0 : x - y = 0 := by
    rw [← hS]; exact Finset.sum_eq_zero (fun ν _ => by
      rw [wtProj_sub, h ν, sub_self])
  exact sub_eq_zero.mp h0

lemma wtP_int {t₁ t₂ : R}
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (hss₁ : IsJSS t₁ t₂ M₁) (hss₂ : IsJSS t₁ t₂ M₂)
    (φ : M₁ →ₗ[R] M₂) (ν : ℂ × ℂ) (m : M₁) :
    φ (wtProj hss₁ ν m) = wtProj hss₂ ν (φ m) := by
  classical
  obtain ⟨S, f, hf, rfl⟩ := hss₁ m
  have hsum₂ : S.sum (fun μ => φ (f μ)) = φ (S.sum f) := (map_sum φ f S).symm
  rw [wtProj_of_decomp hss₁ hf rfl ν,
    wtProj_of_decomp hss₂ (fun μ hμ => isJointEig_map φ (hf μ hμ)) hsum₂ ν]
  by_cases h : ν ∈ S <;> simp [h]

lemma wtProj_shift {t₁ t₂ u : R} {δ : ℂ × ℂ}
    (h₁ : t₁ * u - u * t₁ = algebraMap ℂ R δ.1 * u)
    (h₂ : t₂ * u - u * t₂ = algebraMap ℂ R δ.2 * u)
    {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (ν : ℂ × ℂ) (m : M) :
    wtProj hss (ν + δ) (u • m) = u • wtProj hss ν m := by
  classical
  obtain ⟨S, _, hsum⟩ := wtProj_finset_sum hss m
  conv_lhs => rw [← hsum, Finset.smul_sum, wtProj_sum]
  have hterm : ∀ μ ∈ S, wtProj hss (ν + δ) (u • wtProj hss μ m) =
      if μ = ν then u • wtProj hss ν m else 0 := by
    intro μ _
    have heig := isJointEig_shift h₁ h₂ (wtProj_isJointEig hss μ m)
    by_cases h : μ = ν
    · rw [if_pos h, h]; exact wtProj_eq_self hss (h ▸ heig)
    · rw [if_neg h]; exact wtProj_eq_zero_of_ne hss heig (fun e => h (add_right_cancel e).symm)
  rw [Finset.sum_congr rfl hterm]
  by_cases hν : ν ∈ S
  · rw [Finset.sum_eq_single ν (fun μ _ h => by rw [if_neg h]) (fun h => absurd hν h), if_pos rfl]
  · rw [Finset.sum_eq_zero (fun μ hμ => if_neg (fun e => by subst e; exact hν hμ))]
    have h0 : wtProj hss ν m = 0 := by
      conv_lhs => rw [← hsum]
      rw [wtProj_sum]
      exact Finset.sum_eq_zero (fun μ hμ => by
        rw [wtProj_idem, if_neg (fun e => by subst e; exact hν hμ)])
    rw [h0, smul_zero]

lemma wtProj_mem_inv {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) (N : Set M)
    (hsub : ∀ x ∈ N, ∀ y ∈ N, x - y ∈ N)
    (hc : ∀ c : ℂ, ∀ x ∈ N, algebraMap ℂ R c • x ∈ N)
    (ht₁ : ∀ x ∈ N, t₁ • x ∈ N) (ht₂ : ∀ x ∈ N, t₂ • x ∈ N)
    {m : M} (hm : m ∈ N) (ν : ℂ × ℂ) :
    wtProj hss ν m ∈ N := by
  classical
  let S₀ := Classical.choose (hss m)
  let f₀ := Classical.choose (choose_spec (hss m))
  obtain ⟨hf₀, hsum₀⟩ := choose_spec (choose_spec (hss m))
  let l₁ := (S₀.image Prod.fst).toList
  let l₂ := (S₀.image Prod.snd).toList
  have e := joint_decomp_extract (Finset.Subset.refl S₀) hf₀ l₁ l₂
    (fun μ hμ => Finset.mem_toList.mpr (Finset.mem_image_of_mem Prod.fst hμ))
    (fun μ hμ => Finset.mem_toList.mpr (Finset.mem_image_of_mem Prod.snd hμ)) ν
  rw [hsum₀] at e
  have h1 : wtProj hss ν m = lagrangeOp t₂ ν.2 l₂ (lagrangeOp t₁ ν.1 l₁ m) := by
    rw [e]; change @ite M (ν ∈ S₀) (Classical.propDecidable _) (f₀ ν) 0 = _
    split_ifs <;> rfl
  rw [h1]
  exact lagrangeOp_mem_inv t₂ ν.2 N hsub hc ht₂ l₂
    (lagrangeOp_mem_inv t₁ ν.1 N hsub hc ht₁ l₁ hm)

lemma isJointSemisimple_zero (t₁ t₂ : R) :
    IsJSS t₁ t₂ PUnit.{u + 1} :=
  fun _ => ⟨∅, fun _ => PUnit.unit, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩

lemma isJointSemisimple_of_inj {t₁ t₂ : R}
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : M₁ →ₗ[R] M₂) (hinj : Function.Injective φ)
    (hss₂ : IsJSS t₁ t₂ M₂) :
    IsJSS t₁ t₂ M₁ := by
  intro m
  obtain ⟨S, _, hsum⟩ := wtProj_finset_sum hss₂ (φ m)
  have hmem : ∀ ν : ℂ × ℂ, ∃ x : M₁, φ x = wtProj hss₂ ν (φ m) := fun ν =>
    wtProj_mem_inv hss₂ (Set.range φ)
      (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a - b, map_sub φ a b⟩)
      (by rintro c _ ⟨a, rfl⟩; exact ⟨algebraMap ℂ R c • a, map_smul φ _ a⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨t₁ • a, map_smul φ t₁ a⟩)
      (by rintro _ ⟨a, rfl⟩; exact ⟨t₂ • a, map_smul φ t₂ a⟩)
      ⟨m, rfl⟩ ν
  refine ⟨S, fun ν => Classical.choose (hmem ν), fun ν _ => ?_, ?_⟩
  · have hx := choose_spec (hmem ν)
    obtain ⟨e1, e2⟩ := wtProj_isJointEig hss₂ ν (φ m)
    rw [← hx] at e1 e2
    exact ⟨hinj (by rw [map_smul, e1, map_smul]), hinj (by rw [map_smul, e2, map_smul])⟩
  · apply hinj; rw [map_sum]
    exact (Finset.sum_congr rfl (fun ν _ => choose_spec (hmem ν))).trans hsum

lemma isJointSemisimple_of_surj {t₁ t₂ : R}
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : M₁ →ₗ[R] M₂) (hsurj : Function.Surjective φ)
    (hss₁ : IsJSS t₁ t₂ M₁) :
    IsJSS t₁ t₂ M₂ := by
  intro m₂
  obtain ⟨m₁, rfl⟩ := hsurj m₂
  obtain ⟨S, f, hf, rfl⟩ := hss₁ m₁
  exact ⟨S, fun μ => φ (f μ), fun μ hμ => isJointEig_map φ (hf μ hμ), (map_sum φ f S).symm⟩

lemma isJointSemisimple_prod {t₁ t₂ : R}
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (hss₁ : IsJSS t₁ t₂ M₁) (hss₂ : IsJSS t₁ t₂ M₂) :
    IsJSS t₁ t₂ (M₁ × M₂) := by
  classical
  intro ⟨m₁, m₂⟩
  obtain ⟨S₁, _, h₁⟩ := wtProj_finset_sum hss₁ m₁
  obtain ⟨S₂, _, h₂⟩ := wtProj_finset_sum hss₂ m₂
  refine ⟨S₁ ∪ S₂, fun ν => (wtProj hss₁ ν m₁, wtProj hss₂ ν m₂), fun ν _ => ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := wtProj_isJointEig hss₁ ν m₁
    obtain ⟨b1, b2⟩ := wtProj_isJointEig hss₂ ν m₂
    exact ⟨Prod.ext a1 b1, Prod.ext a2 b2⟩
  · have hps : ∀ (T : Finset (ℂ × ℂ)) (g₁ : ℂ × ℂ → M₁) (g₂ : ℂ × ℂ → M₂),
        T.sum (fun ν => (g₁ ν, g₂ ν)) = (T.sum g₁, T.sum g₂) := fun T g₁ g₂ =>
      Finset.induction_on T rfl (fun a s ha ih => by
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih]; rfl)
    rw [hps]; refine Prod.ext ?_ ?_
    · refine (Finset.sum_subset Finset.subset_union_left (fun ν _ h => ?_)).symm.trans h₁
      have h0 : wtProj hss₁ ν (S₁.sum (fun μ => wtProj hss₁ μ m₁)) = 0 := by
        rw [wtProj_sum]; exact Finset.sum_eq_zero (fun μ hμ => by
          rw [wtProj_idem, if_neg (fun e => by subst e; exact h hμ)])
      rwa [h₁] at h0
    · refine (Finset.sum_subset Finset.subset_union_right (fun ν _ h => ?_)).symm.trans h₂
      have h0 : wtProj hss₂ ν (S₂.sum (fun μ => wtProj hss₂ μ m₂)) = 0 := by
        rw [wtProj_sum]; exact Finset.sum_eq_zero (fun μ hμ => by
          rw [wtProj_idem, if_neg (fun e => by subst e; exact h hμ)])
      rwa [h₂] at h0

lemma isJointSemisimple_of_span {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (S : Set M) (heig : ∀ m ∈ S, ∃ μ : ℂ × ℂ, IsJE t₁ t₂ μ m)
    (hspan : Submodule.span ℂ { x : ComplexSpace R M | x.val ∈ S } = ⊤) :
    IsJSS t₁ t₂ M := by
  classical
  have hadd : ∀ {x y : M},
      (∃ (A : Finset (ℂ × ℂ)) (f : ℂ × ℂ → M), (∀ μ ∈ A, IsJE t₁ t₂ μ (f μ)) ∧ A.sum f = x) →
      (∃ (A : Finset (ℂ × ℂ)) (f : ℂ × ℂ → M), (∀ μ ∈ A, IsJE t₁ t₂ μ (f μ)) ∧ A.sum f = y) →
      ∃ (A : Finset (ℂ × ℂ)) (f : ℂ × ℂ → M),
        (∀ μ ∈ A, IsJE t₁ t₂ μ (f μ)) ∧ A.sum f = x + y := by
    rintro x y ⟨Ax, fx, hfx, rfl⟩ ⟨Ay, fy, hfy, rfl⟩
    refine ⟨Ax ∪ Ay, fun μ => (if μ ∈ Ax then fx μ else 0) + (if μ ∈ Ay then fy μ else 0),
      fun μ _ => isJointEig_add
        (by by_cases h : μ ∈ Ax; · rw [if_pos h]; exact hfx μ h
            · rw [if_neg h]; exact isJointEig_zero t₁ t₂ μ)
        (by by_cases h : μ ∈ Ay; · rw [if_pos h]; exact hfy μ h
            · rw [if_neg h]; exact isJointEig_zero t₁ t₂ μ), ?_⟩
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ h => if_neg h)]
      exact Finset.sum_congr rfl (fun _ h => if_pos h)
    · rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ h => if_neg h)]
      exact Finset.sum_congr rfl (fun _ h => if_pos h)
  intro m
  have hm : (⟨m⟩ : ComplexSpace R M) ∈ Submodule.span ℂ { x : ComplexSpace R M | x.val ∈ S } := by
    rw [hspan]; trivial
  refine span_induction
    (p := fun z _ => ∃ (A : Finset (ℂ × ℂ)) (f : ℂ × ℂ → M),
      (∀ μ ∈ A, IsJE t₁ t₂ μ (f μ)) ∧ A.sum f = z.val)
    (fun z hz => by
      obtain ⟨μ, hμ⟩ := heig z.val hz
      exact ⟨{μ}, fun _ => z.val, fun κ hκ => by rw [Finset.mem_singleton.mp hκ]; exact hμ,
        Finset.sum_singleton _ _⟩)
    ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), rfl⟩
    (fun _ _ _ _ hx hy => hadd hx hy)
    (fun c _ _ ⟨A, f, hf, hsum⟩ => ⟨A, fun μ => algebraMap ℂ R c • f μ,
      fun μ hμ => isJointEig_csmul c (hf μ hμ),
      by rw [← Finset.smul_sum, hsum]; rfl⟩) hm

lemma linIndep_of_distinct_weights {t₁ t₂ : R} {M : Type u} [AddCommGroup M] [Module R M]
    (hss : IsJSS t₁ t₂ M) {ι : Type*} (μ : ι → ℂ × ℂ) (hμ : Function.Injective μ)
    (v : ι → M) (heig : ∀ i, IsJE t₁ t₂ (μ i) (v i)) (hne : ∀ i, v i ≠ 0) :
    LinearIndependent ℂ (fun i => (⟨v i⟩ : ComplexSpace R M)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hrel i hi
  have hval : s.sum (fun j => algebraMap ℂ R (c j) • v j) = 0 := by
    have := congrArg ComplexSpace.val hrel
    have hcs : ∀ (t : Finset ι) (g : ι → ComplexSpace R M),
        (t.sum g).val = t.sum (fun j => (g j).val) := by
      intro t g; induction t using Finset.induction_on with
      | empty => rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((g a).val + ·) ih
    rw [hcs] at this; exact this
  have hp := congrArg (wtProj hss (μ i)) hval
  rw [wtProj_zero, wtProj_sum] at hp
  have hterm : ∀ j ∈ s, wtProj hss (μ i) (algebraMap ℂ R (c j) • v j) =
      if j = i then algebraMap ℂ R (c i) • v i else 0 := by
    intro j _
    rw [wtProj_csmul]
    by_cases h : j = i
    · rw [if_pos h, h, wtProj_eq_self hss (heig i)]
    · rw [if_neg h, wtProj_eq_zero_of_ne hss (heig j) (fun e => h (hμ e.symm)), smul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single i (fun _ _ h => if_neg h)
    (fun h => absurd hi h), if_pos rfl] at hp
  by_contra hci
  have : v i = 0 := by
    have := congrArg (algebraMap ℂ R (c i)⁻¹ • ·) hp
    simpa [← mul_smul, ← map_mul, inv_mul_cancel₀ hci] using this
  exact hne i this

end JointWeight

noncomputable def h1B : Ub2.{u} := ueaBorelOfCartan hhb2.{u} ⟨h1G.{u}, h1G_mem_h2.{u}⟩
noncomputable def h2B : Ub2.{u} := ueaBorelOfCartan hhb2.{u} ⟨h2G.{u}, h2G_mem_h2.{u}⟩
noncomputable def e1B : Ub2.{u} := UniversalEnvelopingAlgebra.ι ℂ ⟨e1G.{u}, e1G_mem_b2.{u}⟩
noncomputable def e2B : Ub2.{u} := UniversalEnvelopingAlgebra.ι ℂ ⟨e2G.{u}, e2G_mem_b2.{u}⟩

noncomputable def h1U : Ug2.{u} := UniversalEnvelopingAlgebra.ι ℂ h1G.{u}
noncomputable def h2U : Ug2.{u} := UniversalEnvelopingAlgebra.ι ℂ h2G.{u}
noncomputable def e1U : Ug2.{u} := UniversalEnvelopingAlgebra.ι ℂ e1G.{u}
noncomputable def e2U : Ug2.{u} := UniversalEnvelopingAlgebra.ι ℂ e2G.{u}
noncomputable def f1U : Ug2.{u} := UniversalEnvelopingAlgebra.ι ℂ f1G.{u}
noncomputable def f2U : Ug2.{u} := UniversalEnvelopingAlgebra.ι ℂ f2G.{u}

def dualH2 (μ : ℂ × ℂ) : Module.Dual ℂ h2Sub.{u} where
  toFun x := μ.1 * x.1.1.down.ch + μ.2 * x.1.2.down.ch
  map_add' x y := by
    change μ.1 * (x.1.1.down.ch + y.1.1.down.ch) + μ.2 * (x.1.2.down.ch + y.1.2.down.ch) = _
    ring
  map_smul' c x := by
    change μ.1 * (c * x.1.1.down.ch) + μ.2 * (c * x.1.2.down.ch) = c * _
    ring

lemma h2Sub_decomp (x : h2Sub.{u}) :
    x = x.1.1.down.ch • (⟨h1G.{u}, h1G_mem_h2.{u}⟩ : h2Sub.{u}) +
        x.1.2.down.ch • (⟨h2G.{u}, h2G_mem_h2.{u}⟩ : h2Sub.{u}) := by
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · obtain ⟨he, hf⟩ := x.2.1
    apply Sl2U.ext <;> simp [h1G, h2G, hEl, he, hf, smul_ce, smul_ch, smul_cf,
      mkSl2_ce, mkSl2_ch, mkSl2_cf]
  · obtain ⟨he, hf⟩ := x.2.2
    apply Sl2U.ext <;> simp [h1G, h2G, hEl, he, hf, smul_ce, smul_ch, smul_cf,
      mkSl2_ce, mkSl2_ch, mkSl2_cf]

lemma b2Sub_decomp (x : b2Sub.{u}) :
    x = x.1.1.down.ce • (⟨e1G.{u}, e1G_mem_b2.{u}⟩ : b2Sub.{u}) +
        x.1.1.down.ch • (⟨h1G.{u}, h1G_mem_b2.{u}⟩ : b2Sub.{u}) +
        x.1.2.down.ce • (⟨e2G.{u}, e2G_mem_b2.{u}⟩ : b2Sub.{u}) +
        x.1.2.down.ch • (⟨h2G.{u}, h2G_mem_b2.{u}⟩ : b2Sub.{u}) := by
  apply Subtype.ext; refine Prod.ext ?_ ?_
  · have hf : x.1.1.down.cf = 0 := x.2.1
    apply Sl2U.ext <;> simp [e1G, h1G, e2G, h2G, eEl, hEl, hf, add_ce, add_ch, add_cf,
      smul_ce, smul_ch, smul_cf, mkSl2_ce, mkSl2_ch, mkSl2_cf]
  · have hf : x.1.2.down.cf = 0 := x.2.2
    apply Sl2U.ext <;> simp [e1G, h1G, e2G, h2G, eEl, hEl, hf, add_ce, add_ch, add_cf,
      smul_ce, smul_ch, smul_cf, mkSl2_ce, mkSl2_ch, mkSl2_cf]

lemma memCatCB_h2_iff (V : Type u) [AddCommGroup V] [Module Ub2.{u} V] :
    MemCatCB hhb2 V ↔
      FiniteDimensional ℂ (ComplexSpace Ub2.{u} V) ∧ IsJSS h1B.{u} h2B.{u} V := by
  refine and_congr_right (fun _ => ⟨fun hsp => ?_, fun hss => ?_⟩)
  · refine isJointSemisimple_of_span
      { v : V | ∃ μ : Module.Dual ℂ h2Sub.{u}, ∀ x : h2Sub.{u},
          ueaBorelOfCartan hhb2 x • v = algebraMap ℂ Ub2.{u} (μ x) • v }
      (fun v ⟨μ, hμ⟩ => ⟨(μ ⟨h1G.{u}, h1G_mem_h2.{u}⟩, μ ⟨h2G.{u}, h2G_mem_h2.{u}⟩),
        hμ ⟨h1G.{u}, h1G_mem_h2.{u}⟩, hμ ⟨h2G.{u}, h2G_mem_h2.{u}⟩⟩) hsp
  · rw [eq_top_iff]; rintro ⟨v⟩ _
    obtain ⟨S, f, hf, rfl⟩ := hss v
    have hcs : ∀ T : Finset (ℂ × ℂ),
        (⟨T.sum f⟩ : ComplexSpace Ub2.{u} V) = T.sum (fun μ => (⟨f μ⟩ : ComplexSpace Ub2.{u} V)) := by
      classical
      intro T; induction T using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact congrArg ((⟨f a⟩ : ComplexSpace Ub2.{u} V) + ·) ih
    rw [hcs S]
    refine Submodule.sum_mem _ (fun μ hμ => subset_span ⟨dualH2 μ, fun x => ?_⟩)
    have hx : ueaBorelOfCartan hhb2 x =
        algebraMap ℂ Ub2.{u} x.1.1.down.ch * h1B.{u} +
        algebraMap ℂ Ub2.{u} x.1.2.down.ch * h2B.{u} := by
      have : (⟨(x : G2.{u}), hhb2 x.2⟩ : b2Sub.{u}) =
          x.1.1.down.ch • ⟨h1G.{u}, h1G_mem_b2.{u}⟩ + x.1.2.down.ch • ⟨h2G.{u}, h2G_mem_b2.{u}⟩ :=
        Subtype.ext (show (x : G2.{u}) = _ from congrArg Subtype.val (h2Sub_decomp.{u} x))
      rw [ueaBorelOfCartan, this, map_add, map_smul, map_smul,
        Algebra.smul_def, Algebra.smul_def]; rfl
    rw [hx, add_smul, mul_smul, (hf μ hμ).1, mul_smul, (hf μ hμ).2,
      ← mul_smul, ← map_mul, ← mul_smul, ← map_mul, ← add_smul, ← map_add]
    congr 2; change _ = μ.1 * x.1.1.down.ch + μ.2 * x.1.2.down.ch; ring

lemma catO_O2_iff (M : Type u) [AddCommGroup M] [Module Ug2.{u} M] :
    (Submodule.span ℂ
      { m : ComplexSpace Ug2.{u} M |
          ∃ μ : Module.Dual ℂ h2Sub.{u}, ∀ x : h2Sub.{u},
            UniversalEnvelopingAlgebra.ι ℂ (x : G2.{u}) • m.val =
              algebraMap ℂ Ug2.{u} (μ x) • m.val } = ⊤) ↔
      IsJSS h1U.{u} h2U.{u} M := by
  refine ⟨fun hsp => isJointSemisimple_of_span
    { m : M | ∃ μ : Module.Dual ℂ h2Sub.{u}, ∀ x : h2Sub.{u},
        UniversalEnvelopingAlgebra.ι ℂ (x : G2.{u}) • m =
          algebraMap ℂ Ug2.{u} (μ x) • m }
    (fun m ⟨μ, hμ⟩ => ⟨(μ ⟨h1G.{u}, h1G_mem_h2.{u}⟩, μ ⟨h2G.{u}, h2G_mem_h2.{u}⟩),
      hμ ⟨h1G.{u}, h1G_mem_h2.{u}⟩, hμ ⟨h2G.{u}, h2G_mem_h2.{u}⟩⟩) hsp, fun hss => ?_⟩
  rw [eq_top_iff]; rintro ⟨m⟩ _
  obtain ⟨S, f, hf, rfl⟩ := hss m
  have hcs : ∀ T : Finset (ℂ × ℂ),
      (⟨T.sum f⟩ : ComplexSpace Ug2.{u} M) = T.sum (fun μ => (⟨f μ⟩ : ComplexSpace Ug2.{u} M)) := by
    classical
    intro T; induction T using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((⟨f a⟩ : ComplexSpace Ug2.{u} M) + ·) ih
  rw [hcs S]
  refine Submodule.sum_mem _ (fun μ hμ => subset_span ⟨dualH2 μ, fun x => ?_⟩)
  dsimp only
  have hx : (x : G2.{u}) = x.1.1.down.ch • h1G.{u} + x.1.2.down.ch • h2G.{u} :=
    congrArg Subtype.val (h2Sub_decomp.{u} x)
  have e1 : UniversalEnvelopingAlgebra.ι ℂ h1G.{u} • f μ = _ := (hf μ hμ).1
  have e2 : UniversalEnvelopingAlgebra.ι ℂ h2G.{u} • f μ = _ := (hf μ hμ).2
  rw [hx, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
    add_smul, mul_smul, e1, mul_smul, e2,
    ← mul_smul, ← map_mul, ← mul_smul, ← map_mul, ← add_smul, ← map_add]
  congr 2; change _ = μ.1 * x.1.1.down.ch + μ.2 * x.1.2.down.ch; ring

def csLinearMap {R : Type u} [Ring R] [Algebra ℂ R]
    {M₁ M₂ : Type u} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (φ : M₁ →ₗ[R] M₂) : ComplexSpace R M₁ →ₗ[ℂ] ComplexSpace R M₂ where
  toFun x := ⟨φ x.val⟩
  map_add' x y := congrArg ComplexSpace.mk (map_add φ x.val y.val)
  map_smul' c x := congrArg ComplexSpace.mk (map_smul φ (algebraMap ℂ R c) x.val)

def csProdEquiv {R : Type u} [Ring R] [Algebra ℂ R]
    (M₁ M₂ : Type u) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] :
    ComplexSpace R (M₁ × M₂) ≃ₗ[ℂ] ComplexSpace R M₁ × ComplexSpace R M₂ where
  toFun x := (⟨x.val.1⟩, ⟨x.val.2⟩)
  invFun p := ⟨(p.1.val, p.2.val)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def propCB : ObjectProperty (ModuleCat.{u} Ub2.{u}) :=
  fun V => MemCatCB hhb2 V

lemma isAb_propCB : IsAbelianSubcat propCB.{u} where
  zero := by
    rw [propCB, memCatCB_h2_iff]
    refine ⟨?_, isJointSemisimple_zero _ _⟩
    refine (@Module.finite_def ℂ (ComplexSpace Ub2.{u} PUnit.{u + 1}) _ _ _).mpr
      ⟨(∅ : Finset _), eq_top_iff.mpr (fun x _ => ?_)⟩
    rw [show x = 0 from cs_ext rfl]; exact Submodule.zero_mem _
  sub {M N} f hinj hN := by
    rw [propCB, memCatCB_h2_iff] at hN ⊢
    have _ : FiniteDimensional ℂ (ComplexSpace Ub2.{u} N) := hN.1
    exact ⟨FiniteDimensional.of_injective (csLinearMap f)
      (fun a b h => cs_ext (hinj (congrArg ComplexSpace.val h))),
      isJointSemisimple_of_inj f hinj hN.2⟩
  quot {M N} f hsurj hM := by
    rw [propCB, memCatCB_h2_iff] at hM ⊢
    have _ : FiniteDimensional ℂ (ComplexSpace Ub2.{u} M) := hM.1
    exact ⟨Module.Finite.of_surjective (csLinearMap f)
      (fun ⟨y⟩ => let ⟨x, hx⟩ := hsurj y; ⟨⟨x⟩, cs_ext hx⟩),
      isJointSemisimple_of_surj f hsurj hM.2⟩
  prod {M N} hM hN := by
    rw [propCB, memCatCB_h2_iff] at hM hN ⊢
    have _ : FiniteDimensional ℂ (ComplexSpace Ub2.{u} M) := hM.1
    have _ : FiniteDimensional ℂ (ComplexSpace Ub2.{u} N) := hN.1
    exact ⟨Module.Finite.equiv (csProdEquiv M N).symm,
      isJointSemisimple_prod hM.2 hN.2⟩

def propCBIn (A : Set (ℂ × ℂ)) : ObjectProperty (ModuleCat.{u} Ub2.{u}) :=
  fun V => MemCatCB hhb2 V ∧
    ∀ (hss : IsJSS h1B.{u} h2B.{u} V) (v : V) (ν : ℂ × ℂ),
      ν ∉ A → wtProj hss ν v = 0

lemma cb_hss {A : Set (ℂ × ℂ)} (V : (propCBIn.{u} A).FullSubcategory) :
    IsJSS h1B.{u} h2B.{u} V.obj :=
  ((memCatCB_h2_iff V.obj).mp V.2.1).2

lemma propCB_hss (V : propCB.{u}.FullSubcategory) :
    IsJSS h1B.{u} h2B.{u} V.obj :=
  ((memCatCB_h2_iff V.obj).mp V.2).2

lemma isAb_propCBIn (A : Set (ℂ × ℂ)) : IsAbelianSubcat (propCBIn.{u} A) where
  zero := ⟨isAb_propCB.zero, fun _ _ _ _ => rfl⟩
  sub {M N} f hinj hN := ⟨isAb_propCB.sub f hinj hN.1, fun hss v ν hν =>
    hinj (by rw [wtP_int hss ((memCatCB_h2_iff N).mp hN.1).2 f,
      hN.2 _ _ ν hν, map_zero])⟩
  quot {M N} f hsurj hM := ⟨isAb_propCB.quot f hsurj hM.1, fun hss y ν hν => by
    obtain ⟨x, rfl⟩ := hsurj y
    rw [← wtP_int ((memCatCB_h2_iff M).mp hM.1).2 hss f,
      hM.2 _ _ ν hν, map_zero]⟩
  prod {M N} hM hN := ⟨isAb_propCB.prod hM.1 hN.1, fun hss p ν hν => by
    have h1 := wtP_int hss ((memCatCB_h2_iff M).mp hM.1).2
      (LinearMap.fst Ub2.{u} M N) ν p
    have h2 := wtP_int hss ((memCatCB_h2_iff N).mp hN.1).2
      (LinearMap.snd Ub2.{u} M N) ν p
    exact Prod.ext (h1.trans (hM.2 _ _ ν hν)) (h2.trans (hN.2 _ _ ν hν))⟩

lemma b2_comm_rels :
    h1B.{u} * e1B.{u} - e1B.{u} * h1B.{u} = algebraMap ℂ Ub2.{u} 2 * e1B.{u} ∧
    h2B.{u} * e1B.{u} - e1B.{u} * h2B.{u} = algebraMap ℂ Ub2.{u} 0 * e1B.{u} ∧
    h1B.{u} * e2B.{u} - e2B.{u} * h1B.{u} = algebraMap ℂ Ub2.{u} 0 * e2B.{u} ∧
    h2B.{u} * e2B.{u} - e2B.{u} * h2B.{u} = algebraMap ℂ Ub2.{u} 2 * e2B.{u} ∧
    e1B.{u} * e2B.{u} = e2B.{u} * e1B.{u} := by
  have br11 : ⁅(⟨h1G.{u}, h1G_mem_b2.{u}⟩ : b2Sub.{u}), (⟨e1G.{u}, e1G_mem_b2.{u}⟩ : b2Sub.{u})⁆ =
      (2 : ℂ) • (⟨e1G.{u}, e1G_mem_b2.{u}⟩ : b2Sub.{u}) :=
    Subtype.ext (Prod.ext bracket_he (by show ⁅(0 : Sl2U.{u}), 0⁆ = (2 : ℂ) • 0; simp))
  have br21 : ⁅(⟨h2G.{u}, h2G_mem_b2.{u}⟩ : b2Sub.{u}), (⟨e1G.{u}, e1G_mem_b2.{u}⟩ : b2Sub.{u})⁆ = 0 :=
    Subtype.ext (Prod.ext (zero_lie _) (lie_zero _))
  have br12 : ⁅(⟨h1G.{u}, h1G_mem_b2.{u}⟩ : b2Sub.{u}), (⟨e2G.{u}, e2G_mem_b2.{u}⟩ : b2Sub.{u})⁆ = 0 :=
    Subtype.ext (Prod.ext (lie_zero _) (zero_lie _))
  have br22 : ⁅(⟨h2G.{u}, h2G_mem_b2.{u}⟩ : b2Sub.{u}), (⟨e2G.{u}, e2G_mem_b2.{u}⟩ : b2Sub.{u})⁆ =
      (2 : ℂ) • (⟨e2G.{u}, e2G_mem_b2.{u}⟩ : b2Sub.{u}) :=
    Subtype.ext (Prod.ext (by show ⁅(0 : Sl2U.{u}), 0⁆ = (2 : ℂ) • 0; simp) bracket_he)
  have bree : ⁅(⟨e1G.{u}, e1G_mem_b2.{u}⟩ : b2Sub.{u}), (⟨e2G.{u}, e2G_mem_b2.{u}⟩ : b2Sub.{u})⁆ = 0 :=
    Subtype.ext (Prod.ext (lie_zero _) (zero_lie _))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := (uea_ι_lie (⟨h1G.{u}, h1G_mem_b2.{u}⟩ : b2Sub.{u}) ⟨e1G.{u}, e1G_mem_b2.{u}⟩).symm
    rw [br11, map_smul, Algebra.smul_def] at h; exact h
  · simpa [h2B, e1B, ueaBorelOfCartan, br21] using
      (uea_ι_lie (⟨h2G.{u}, h2G_mem_b2.{u}⟩ : b2Sub.{u}) ⟨e1G.{u}, e1G_mem_b2.{u}⟩).symm
  · simpa [h1B, e2B, ueaBorelOfCartan, br12] using
      (uea_ι_lie (⟨h1G.{u}, h1G_mem_b2.{u}⟩ : b2Sub.{u}) ⟨e2G.{u}, e2G_mem_b2.{u}⟩).symm
  · have h := (uea_ι_lie (⟨h2G.{u}, h2G_mem_b2.{u}⟩ : b2Sub.{u}) ⟨e2G.{u}, e2G_mem_b2.{u}⟩).symm
    rw [br22, map_smul, Algebra.smul_def] at h; exact h
  · have h := (uea_ι_lie (⟨e1G.{u}, e1G_mem_b2.{u}⟩ : b2Sub.{u}) ⟨e2G.{u}, e2G_mem_b2.{u}⟩).symm
    rw [bree, map_zero] at h; exact sub_eq_zero.mp h

def IsUpClosed (A : Set (ℂ × ℂ)) : Prop :=
  ∀ μ ∈ A, (μ.1 + 2, μ.2) ∈ A ∧ (μ.1, μ.2 + 2) ∈ A

noncomputable def wtSubmod {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    (hss : IsJSS h1B.{u} h2B.{u} V) (A : Set (ℂ × ℂ)) (hA : IsUpClosed A) :
    Submodule Ub2.{u} V where
  carrier := { v | ∀ ν ∉ A, wtProj hss ν v = 0 }
  zero_mem' ν _ := wtProj_zero hss ν
  add_mem' {x y} hx hy ν hν := by rw [wtProj_add, hx ν hν, hy ν hν, add_zero]
  smul_mem' r := by
    let S : Subalgebra ℂ Ub2.{u} :=
      { carrier := { u | ∀ v : V, (∀ ν ∉ A, wtProj hss ν v = 0) →
            ∀ ν ∉ A, wtProj hss ν (u • v) = 0 }
        one_mem' := fun v hv ν hν => by rw [one_smul]; exact hv ν hν
        mul_mem' := fun {u₁ u₂} h₁ h₂ v hv => by
          intro ν hν; rw [mul_smul]; exact h₁ _ (h₂ v hv) ν hν
        zero_mem' := fun _ _ ν _ => by rw [zero_smul, wtProj_zero]
        add_mem' := fun {u₁ u₂} h₁ h₂ v hv ν hν => by
          rw [add_smul, wtProj_add, h₁ v hv ν hν, h₂ v hv ν hν, add_zero]
        algebraMap_mem' := fun c v hv ν hν => by
          rw [wtProj_csmul, hv ν hν, smul_zero] }
    have he1 : e1B.{u} ∈ S := by
      intro v hv ν hν
      have hsh := wtProj_shift (δ := (2, 0)) b2_comm_rels.1 b2_comm_rels.2.1 hss
        (ν.1 - 2, ν.2) v
      have heq : ((ν.1 - 2, ν.2) : ℂ × ℂ) + (2, 0) = ν :=
        Prod.ext (sub_add_cancel ν.1 2) (add_zero ν.2)
      rw [heq, hv (ν.1 - 2, ν.2) (fun hm => hν (by simpa using (hA _ hm).1)), smul_zero] at hsh
      exact hsh
    have he2 : e2B.{u} ∈ S := by
      intro v hv ν hν
      have hsh := wtProj_shift (δ := (0, 2)) b2_comm_rels.2.2.1 b2_comm_rels.2.2.2.1 hss
        (ν.1, ν.2 - 2) v
      have heq : ((ν.1, ν.2 - 2) : ℂ × ℂ) + (0, 2) = ν :=
        Prod.ext (add_zero ν.1) (sub_add_cancel ν.2 2)
      rw [heq, hv (ν.1, ν.2 - 2) (fun hm => hν (by simpa using (hA _ hm).2)), smul_zero] at hsh
      exact hsh
    have hh1 : h1B.{u} ∈ S := by
      intro v hv ν hν
      have br : ⁅(⟨h2G.{u}, h2G_mem_b2.{u}⟩ : b2Sub.{u}),
          (⟨h1G.{u}, h1G_mem_b2.{u}⟩ : b2Sub.{u})⁆ = 0 :=
        Subtype.ext (Prod.ext (zero_lie _) (lie_zero _))
      have hsh := wtProj_shift (δ := (0, 0)) (u := h1B.{u}) (by simp)
        (by simpa [h1B, h2B, ueaBorelOfCartan, br] using
          (uea_ι_lie (⟨h2G.{u}, h2G_mem_b2.{u}⟩ : b2Sub.{u}) ⟨h1G.{u}, h1G_mem_b2.{u}⟩).symm)
        hss ν v
      have heq : ν + (0, 0) = ν := Prod.ext (add_zero ν.1) (add_zero ν.2)
      rw [heq, hv ν hν, smul_zero] at hsh; exact hsh
    have hh2 : h2B.{u} ∈ S := by
      intro v hv ν hν
      have br : ⁅(⟨h1G.{u}, h1G_mem_b2.{u}⟩ : b2Sub.{u}),
          (⟨h2G.{u}, h2G_mem_b2.{u}⟩ : b2Sub.{u})⁆ = 0 :=
        Subtype.ext (Prod.ext (lie_zero _) (zero_lie _))
      have hsh := wtProj_shift (δ := (0, 0)) (u := h2B.{u})
        (by simpa [h1B, h2B, ueaBorelOfCartan, br] using
          (uea_ι_lie (⟨h1G.{u}, h1G_mem_b2.{u}⟩ : b2Sub.{u}) ⟨h2G.{u}, h2G_mem_b2.{u}⟩).symm)
        (by simp) hss ν v
      have heq : ν + (0, 0) = ν := Prod.ext (add_zero ν.1) (add_zero ν.2)
      rw [heq, hv ν hν, smul_zero] at hsh; exact hsh
    have htop : S = ⊤ := uea_top S (fun x => by
      rw [b2Sub_decomp x]; simp only [map_add, map_smul]
      exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem he1 _) (S.smul_mem hh1 _))
        (S.smul_mem he2 _)) (S.smul_mem hh2 _))
    have hr : r ∈ S := by rw [htop]; trivial
    exact fun {v} hv => hr v hv

lemma filter_in_wtSubmod {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    (hss : IsJSS h1B.{u} h2B.{u} V) (A : Set (ℂ × ℂ)) (v : V) :
    ∃ v' : V, (∀ ν ∉ A, wtProj hss ν v' = 0) ∧ (∀ ν ∈ A, wtProj hss ν v' = wtProj hss ν v) := by
  classical
  obtain ⟨S, hS, _⟩ := wtProj_finset_sum hss v
  refine ⟨(S.filter (fun μ => μ ∈ A)).sum (fun μ => wtProj hss μ v), ?_, ?_⟩
  · intro ν hν; rw [wtProj_sum]
    refine Finset.sum_eq_zero (fun μ hμ => ?_)
    rw [wtProj_idem, if_neg (fun e => by subst e; exact hν (Finset.mem_filter.mp hμ).2)]
  · intro ν hν; rw [wtProj_sum]
    by_cases hνS : ν ∈ S
    · have hmem : ν ∈ S.filter (fun μ => μ ∈ A) := Finset.mem_filter.mpr ⟨hνS, hν⟩
      rw [Finset.sum_eq_single ν (fun μ _ h => by rw [wtProj_idem, if_neg h.symm])
        (fun h => absurd hmem h), wtProj_idem, if_pos rfl]
    · rw [hS ν hνS]
      refine Finset.sum_eq_zero (fun μ hμ => ?_)
      rw [wtProj_idem, if_neg (fun e => by subst e; exact hνS (Finset.mem_filter.mp hμ).1)]

noncomputable def wVal (j : ℕ) : ℂ := -3 + 2 * (j : ℂ)

lemma wVal_zero : wVal 0 = -3 := by simp [wVal]
lemma wVal_one : wVal 1 = -1 := by norm_num [wVal]
lemma wVal_two : wVal 2 = 1 := by norm_num [wVal]
lemma wVal_succ (j : ℕ) : wVal (j + 1) = wVal j + 2 := by simp [wVal, Nat.cast_add]; ring

lemma wVal_injective : Function.Injective wVal := by
  intro j₁ j₂ h
  have h1 : (2 : ℂ) * (j₁ : ℂ) = 2 * (j₂ : ℂ) := add_left_cancel h
  exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ two_ne_zero h1)

def GridGe : Set (ℂ × ℂ) := { μ | ∃ j k : ℕ, μ = (wVal j, wVal k) }
def GridGt : Set (ℂ × ℂ) := { μ | ∃ j k : ℕ, (3 ≤ j ∨ 3 ≤ k) ∧ μ = (wVal j, wVal k) }
def Grid3 : Set (ℂ × ℂ) := { μ | ∃ j k : ℕ, j < 3 ∧ k < 3 ∧ μ = (wVal j, wVal k) }

lemma isUpClosed_gridGe : IsUpClosed GridGe := by
  rintro _ ⟨j, k, rfl⟩
  exact ⟨⟨j + 1, k, by rw [wVal_succ]⟩, ⟨j, k + 1, by rw [wVal_succ]⟩⟩

lemma isUpClosed_gridGt : IsUpClosed GridGt := by
  rintro _ ⟨j, k, hjk, rfl⟩
  exact ⟨⟨j + 1, k, hjk.imp (fun h => Nat.le_succ_of_le h) id, by rw [wVal_succ]⟩,
         ⟨j, k + 1, hjk.imp id (fun h => Nat.le_succ_of_le h), by rw [wVal_succ]⟩⟩

lemma grid3_sub_gridGe : Grid3 ⊆ GridGe := by
  rintro _ ⟨j, k, _, _, rfl⟩; exact ⟨j, k, rfl⟩

lemma gridGe_not_grid3_iff {μ : ℂ × ℂ} (hμ : μ ∈ GridGe) :
    μ ∉ Grid3 ↔ μ ∈ GridGt := by
  obtain ⟨j, k, rfl⟩ := hμ
  constructor
  · intro hn
    refine ⟨j, k, ?_, rfl⟩
    by_cases hj : j < 3
    · by_cases hk : k < 3
      · exact absurd ⟨j, k, hj, hk, rfl⟩ hn
      · exact Or.inr (by omega)
    · exact Or.inl (by omega)
  · rintro ⟨j', k', hjk, heq⟩ ⟨j'', k'', hj, hk, heq'⟩
    have ej1 := wVal_injective (congrArg Prod.fst heq)
    have ek1 := wVal_injective (congrArg Prod.snd heq)
    have ej2 := wVal_injective (congrArg Prod.fst heq')
    have ek2 := wVal_injective (congrArg Prod.snd heq')
    omega

lemma grid3_not_gridGt {μ : ℂ × ℂ} (hμ : μ ∈ Grid3) : μ ∉ GridGt :=
  fun hg => (gridGe_not_grid3_iff (grid3_sub_gridGe hμ)).mpr hg hμ

noncomputable def rGe : propCB.{u}.FullSubcategory ⥤ (propCBIn.{u} GridGe).FullSubcategory where
  obj V :=
    let W := wtSubmod (propCB_hss V) GridGe isUpClosed_gridGe
    ⟨ModuleCat.of Ub2.{u} ↥W,
      ⟨isAb_propCB.sub W.subtype Subtype.val_injective V.2, fun hss w ν hν =>
        Subtype.ext ((wtP_int hss (propCB_hss V) W.subtype ν w).trans (w.2 ν hν))⟩⟩
  map {V₁ V₂} f := homMk (ofHom
    { toFun := fun w => ⟨f.hom.hom w.1, fun ν hν => by
        rw [← wtP_int (propCB_hss V₁) (propCB_hss V₂) f.hom.hom, w.2 ν hν, map_zero]⟩
      map_add' := fun a b => Subtype.ext (map_add f.hom.hom a.1 b.1)
      map_smul' := fun r a => Subtype.ext (map_smul f.hom.hom r a.1) })
  map_id _ := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl)))
  map_comp _ _ := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl)))

def iGe : (propCBIn.{u} GridGe).FullSubcategory ⥤ propCB.{u}.FullSubcategory where
  obj V := ⟨V.obj, V.2.1⟩
  map f := homMk f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def epsGe : rGe.{u} ⋙ iGe.{u} ⟶ 𝟭 propCB.{u}.FullSubcategory where
  app V := homMk (ofHom
    (wtSubmod (propCB_hss V) GridGe isUpClosed_gridGe).subtype)
  naturality _ _ _ := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl)))

lemma rGe_exact :
    let _ : Abelian propCB.{u}.FullSubcategory := (mkAbPkg isAb_propCB).abelian
    let _ : Abelian (propCBIn.{u} GridGe).FullSubcategory :=
      (mkAbPkg (isAb_propCBIn GridGe)).abelian
    Functor.Additive rGe.{u} ∧ Nonempty (PreservesFiniteLimits rGe.{u}) ∧
      Nonempty (PreservesFiniteColimits rGe.{u}) :=
  exact_functor_between_subcats isAb_propCB (isAb_propCBIn GridGe) rGe
    (fun _ _ => ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl)))
    (fun {X Y} f K ι hinj hex =>
      ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)),
       fun x' => ⟨fun hx' => by
          obtain ⟨k, hk⟩ := (hex x'.1).mp (congrArg Subtype.val hx')
          exact ⟨⟨k, fun ν hν => hinj (by
            rw [wtP_int (propCB_hss K) (propCB_hss X) ι.hom.hom, hk,
              x'.2 ν hν, map_zero])⟩, Subtype.ext hk⟩,
        fun ⟨k', hk'⟩ => Subtype.ext ((hex x'.1).mpr ⟨k'.1, congrArg Subtype.val hk'⟩)⟩⟩)
    (fun {X Y} f Q π hsurj hex =>
      ⟨fun q' => by
          obtain ⟨y, hy⟩ := hsurj q'.1
          obtain ⟨y', hy'out, hy'in⟩ := filter_in_wtSubmod (propCB_hss Y) GridGe y
          refine ⟨⟨y', hy'out⟩, Subtype.ext (wtProj_ext (propCB_hss Q) (fun ν => ?_))⟩
          change wtProj (propCB_hss Q) ν (π.hom.hom y') = wtProj (propCB_hss Q) ν q'.1
          rw [← wtP_int (propCB_hss Y) (propCB_hss Q) π.hom.hom]
          by_cases hν : ν ∈ GridGe
          · rw [hy'in ν hν, wtP_int (propCB_hss Y) (propCB_hss Q) π.hom.hom, hy]
          · rw [hy'out ν hν, map_zero, q'.2 ν hν],
       fun y' => ⟨fun hy' => by
          obtain ⟨x, hx⟩ := (hex y'.1).mp (congrArg Subtype.val hy')
          obtain ⟨x', hx'out, hx'in⟩ := filter_in_wtSubmod (propCB_hss X) GridGe x
          refine ⟨⟨x', hx'out⟩, Subtype.ext (wtProj_ext (propCB_hss Y) (fun ν => ?_))⟩
          change wtProj (propCB_hss Y) ν (f.hom.hom x') = wtProj (propCB_hss Y) ν y'.1
          rw [← wtP_int (propCB_hss X) (propCB_hss Y) f.hom.hom]
          by_cases hν : ν ∈ GridGe
          · rw [hx'in ν hν, wtP_int (propCB_hss X) (propCB_hss Y) f.hom.hom, hx]
          · rw [hx'out ν hν, map_zero, y'.2 ν hν],
        fun ⟨x', hx'⟩ => Subtype.ext ((hex y'.1).mpr ⟨x'.1, congrArg Subtype.val hx'⟩)⟩⟩)

lemma iGe_exact :
    let _ : Abelian (propCBIn.{u} GridGe).FullSubcategory :=
      (mkAbPkg (isAb_propCBIn GridGe)).abelian
    let _ : Abelian propCB.{u}.FullSubcategory := (mkAbPkg isAb_propCB).abelian
    Functor.Additive iGe.{u} ∧ Nonempty (PreservesFiniteLimits iGe.{u}) ∧
      Nonempty (PreservesFiniteColimits iGe.{u}) :=
  exact_functor_between_subcats (isAb_propCBIn GridGe) isAb_propCB iGe
    (fun _ _ => rfl)
    (fun _ _ _ hinj hex => ⟨hinj, hex⟩)
    (fun _ _ _ hsurj hex => ⟨hsurj, hex⟩)

noncomputable def lGr :
    (propCBIn.{u} GridGe).FullSubcategory ⥤ (propCBIn.{u} Grid3).FullSubcategory where
  obj V :=
    let J := wtSubmod (cb_hss V) GridGt isUpClosed_gridGt
    ⟨ModuleCat.of Ub2.{u} (V.obj ⧸ J),
      ⟨isAb_propCB.quot J.mkQ (Submodule.mkQ_surjective J) V.2.1, fun hss q ν hν => by
        obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective J q
        rw [← wtP_int (cb_hss V) hss J.mkQ]
        refine (Submodule.Quotient.mk_eq_zero J).mpr (fun μ hμ => ?_)
        classical
        rw [wtProj_idem]
        by_cases h : μ = ν
        · subst h
          by_cases hge : μ ∈ GridGe
          · exact absurd ((gridGe_not_grid3_iff hge).mp hν) hμ
          · rw [if_pos rfl]; exact V.2.2 _ v μ hge
        · rw [if_neg h]⟩⟩
  map {V₁ V₂} f :=
    let J₁ := wtSubmod (cb_hss V₁) GridGt isUpClosed_gridGt
    let J₂ := wtSubmod (cb_hss V₂) GridGt isUpClosed_gridGt
    homMk (ofHom (Submodule.mapQ J₁ J₂ f.hom.hom (fun v hv ν hν => by
      rw [← wtP_int (cb_hss V₁) (cb_hss V₂) f.hom.hom, hv ν hν, map_zero])))
  map_id V := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun q =>
    Submodule.Quotient.induction_on _ q (fun _ => rfl))))
  map_comp _ _ := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun q =>
    Submodule.Quotient.induction_on _ q (fun _ => rfl))))

def iGr : (propCBIn.{u} Grid3).FullSubcategory ⥤ (propCBIn.{u} GridGe).FullSubcategory where
  obj V := ⟨V.obj, ⟨V.2.1, fun hss v ν hν =>
    V.2.2 hss v ν (fun h3 => hν (grid3_sub_gridGe h3))⟩⟩
  map f := homMk f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def etaGr :
    𝟭 (propCBIn.{u} GridGe).FullSubcategory ⟶ lGr.{u} ⋙ iGr.{u} where
  app V := homMk (ofHom
    (wtSubmod (cb_hss V) GridGt isUpClosed_gridGt).mkQ)
  naturality _ _ _ := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl)))

lemma lGr_exact :
    let _ : Abelian (propCBIn.{u} GridGe).FullSubcategory :=
      (mkAbPkg (isAb_propCBIn GridGe)).abelian
    let _ : Abelian (propCBIn.{u} Grid3).FullSubcategory :=
      (mkAbPkg (isAb_propCBIn Grid3)).abelian
    Functor.Additive lGr.{u} ∧ Nonempty (PreservesFiniteLimits lGr.{u}) ∧
      Nonempty (PreservesFiniteColimits lGr.{u}) :=
  exact_functor_between_subcats (isAb_propCBIn GridGe) (isAb_propCBIn Grid3) lGr
    (fun _ _ => ModuleCat.hom_ext (LinearMap.ext (fun q =>
      Submodule.Quotient.induction_on _ q (fun _ => rfl))))
    (fun {X Y} f K ι hinj hex => by
      let JK := wtSubmod (cb_hss K) GridGt isUpClosed_gridGt
      let JX := wtSubmod (cb_hss X) GridGt isUpClosed_gridGt
      let JY := wtSubmod (cb_hss Y) GridGt isUpClosed_gridGt
      refine ⟨fun a b hab => ?_, fun x' => ?_⟩
      · obtain ⟨ka, rfl⟩ := Submodule.mkQ_surjective JK a
        obtain ⟨kb, rfl⟩ := Submodule.mkQ_surjective JK b
        have hsub0 : JK.mkQ (ka - kb) = 0 := (Submodule.Quotient.mk_eq_zero JK).mpr (by
          have h0 : ι.hom.hom (ka - kb) ∈ JX := (Submodule.Quotient.mk_eq_zero JX).mp (by
            change JX.mkQ (ι.hom.hom ka) = JX.mkQ (ι.hom.hom kb) at hab
            rwa [← sub_eq_zero, ← map_sub, ← map_sub] at hab)
          intro ν hν
          exact hinj (by rw [wtP_int (cb_hss K) (cb_hss X) ι.hom.hom,
            h0 ν hν, map_zero]))
        exact sub_eq_zero.mp (by rwa [map_sub] at hsub0)
      · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective JX x'
        refine ⟨fun hx => ?_, fun ⟨k', hk'⟩ => ?_⟩
        · have hfx : f.hom.hom x ∈ JY := (Submodule.Quotient.mk_eq_zero JY).mp hx
          obtain ⟨x₀, hx₀out, hx₀in⟩ := filter_in_wtSubmod (cb_hss X) (GridGtᶜ) x
          have hfx₀ : f.hom.hom x₀ = 0 := wtProj_ext (cb_hss Y) (fun ν => by
            rw [wtProj_zero, ← wtP_int (cb_hss X) (cb_hss Y) f.hom.hom]
            by_cases hν : ν ∈ GridGt
            · rw [hx₀out ν (fun hc => hc hν), map_zero]
            · rw [hx₀in ν hν, wtP_int (cb_hss X) (cb_hss Y) f.hom.hom,
                hfx ν hν])
          obtain ⟨k, hk⟩ := (hex x₀).mp hfx₀
          refine ⟨JK.mkQ k, ?_⟩
          change JX.mkQ (ι.hom.hom k) = JX.mkQ x
          rw [hk, ← sub_eq_zero, ← map_sub]
          exact (Submodule.Quotient.mk_eq_zero JX).mpr (fun ν hν => by
            rw [wtProj_sub, hx₀in ν hν, sub_self])
        · obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective JK k'
          have hsub : ι.hom.hom k - x ∈ JX :=
            (Submodule.Quotient.mk_eq_zero JX).mp (by
              change JX.mkQ (ι.hom.hom k) = JX.mkQ x at hk'
              rw [← sub_eq_zero, ← map_sub] at hk'; exact hk')
          refine (Submodule.Quotient.mk_eq_zero JY).mpr (fun ν hν => ?_)
          have hfk : f.hom.hom (ι.hom.hom k) = 0 := (hex _).mpr ⟨k, rfl⟩
          have h1 := hsub ν hν
          rw [wtProj_sub] at h1
          rw [← wtP_int (cb_hss X) (cb_hss Y) f.hom.hom,
            ← sub_eq_zero.mp h1, wtP_int (cb_hss X) (cb_hss Y) f.hom.hom,
            hfk, wtProj_zero])
    (fun {X Y} f Q π hsurj hex => by
      let JX := wtSubmod (cb_hss X) GridGt isUpClosed_gridGt
      let JY := wtSubmod (cb_hss Y) GridGt isUpClosed_gridGt
      let JQ := wtSubmod (cb_hss Q) GridGt isUpClosed_gridGt
      refine ⟨fun q' => ?_, fun y' => ?_⟩
      · obtain ⟨q, rfl⟩ := Submodule.mkQ_surjective JQ q'
        obtain ⟨y, rfl⟩ := hsurj q
        exact ⟨JY.mkQ y, rfl⟩
      · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective JY y'
        refine ⟨fun hy => ?_, fun ⟨x', hx'⟩ => ?_⟩
        · have hπy : π.hom.hom y ∈ JQ := (Submodule.Quotient.mk_eq_zero JQ).mp hy
          obtain ⟨y₀, hy₀out, hy₀in⟩ := filter_in_wtSubmod (cb_hss Y) (GridGtᶜ) y
          have hπy₀ : π.hom.hom y₀ = 0 := wtProj_ext (cb_hss Q) (fun ν => by
            rw [wtProj_zero, ← wtP_int (cb_hss Y) (cb_hss Q) π.hom.hom]
            by_cases hν : ν ∈ GridGt
            · rw [hy₀out ν (fun hc => hc hν), map_zero]
            · rw [hy₀in ν hν, wtP_int (cb_hss Y) (cb_hss Q) π.hom.hom,
                hπy ν hν])
          obtain ⟨x, hx⟩ := (hex y₀).mp hπy₀
          refine ⟨JX.mkQ x, ?_⟩
          change JY.mkQ (f.hom.hom x) = JY.mkQ y
          rw [hx, ← sub_eq_zero, ← map_sub]
          exact (Submodule.Quotient.mk_eq_zero JY).mpr (fun ν hν => by
            rw [wtProj_sub, hy₀in ν hν, sub_self])
        · obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective JX x'
          have hsub : f.hom.hom x - y ∈ JY :=
            (Submodule.Quotient.mk_eq_zero JY).mp (by
              change JY.mkQ (f.hom.hom x) = JY.mkQ y at hx'
              rw [← sub_eq_zero, ← map_sub] at hx'; exact hx')
          refine (Submodule.Quotient.mk_eq_zero JQ).mpr (fun ν hν => ?_)
          have h1 := hsub ν hν; rw [wtProj_sub] at h1
          rw [← wtP_int (cb_hss Y) (cb_hss Q) π.hom.hom,
            ← sub_eq_zero.mp h1, wtP_int (cb_hss Y) (cb_hss Q) π.hom.hom,
            (hex _).mpr ⟨x, rfl⟩, wtProj_zero])

lemma iGr_exact :
    let _ : Abelian (propCBIn.{u} Grid3).FullSubcategory :=
      (mkAbPkg (isAb_propCBIn Grid3)).abelian
    let _ : Abelian (propCBIn.{u} GridGe).FullSubcategory :=
      (mkAbPkg (isAb_propCBIn GridGe)).abelian
    Functor.Additive iGr.{u} ∧ Nonempty (PreservesFiniteLimits iGr.{u}) ∧
      Nonempty (PreservesFiniteColimits iGr.{u}) :=
  exact_functor_between_subcats (isAb_propCBIn Grid3) (isAb_propCBIn GridGe) iGr
    (fun _ _ => rfl)
    (fun _ _ _ hinj hex => ⟨hinj, hex⟩)
    (fun _ _ _ hsurj hex => ⟨hsurj, hex⟩)

noncomputable def b2Ch (μ : ℂ × ℂ) : Ub2.{u} →ₐ[ℂ] ℂ :=
  let _ : LieRing ℂ := ofAssociativeRing
  let _ : LieAlgebra ℂ ℂ := ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun := fun x : b2Sub.{u} => μ.1 * x.1.1.down.ch + μ.2 * x.1.2.down.ch
      map_add' := fun x y => by
        change μ.1 * (x.1.1.down.ch + y.1.1.down.ch) +
          μ.2 * (x.1.2.down.ch + y.1.2.down.ch) = _; ring
      map_smul' := fun c x => by
        change μ.1 * (c * x.1.1.down.ch) + μ.2 * (c * x.1.2.down.ch) = c * _; ring
      map_lie' := fun {x y} => by
        have hn := b2Sub_lie_mem_n2 x y
        change μ.1 * (⁅x, y⁆ : G2.{u}).1.down.ch + μ.2 * (⁅x, y⁆ : G2.{u}).2.down.ch =
          _ * _ - _ * _
        rw [hn.1.1, hn.2.1]; ring }

lemma borel2Char_ι (μ : ℂ × ℂ) (x : b2Sub.{u}) :
    b2Ch μ (UniversalEnvelopingAlgebra.ι ℂ x) =
      μ.1 * x.1.1.down.ch + μ.2 * x.1.2.down.ch := by
  let _ : LieRing ℂ := ofAssociativeRing
  let _ : LieAlgebra ℂ ℂ := ofAssociativeAlgebra
  exact lift_ι_apply (R := ℂ) _ x

lemma oneDim_isJointEig (μ : ℂ × ℂ) (z : OneDimBorelMod (b2Ch.{u} μ)) :
    IsJE h1B.{u} h2B.{u} μ z := by
  refine ⟨ULift.ext _ _ ?_, ULift.ext _ _ ?_⟩
  · change b2Ch μ h1B * z.down = b2Ch μ (algebraMap ℂ Ub2 μ.1) * z.down
    rw [AlgHom.commutes]; dsimp [h1B, ueaBorelOfCartan]
    rw [borel2Char_ι]; simp [h1G, hEl, mkSl2_ch, zero_ch]
  · change b2Ch μ h2B * z.down = b2Ch μ (algebraMap ℂ Ub2 μ.2) * z.down
    rw [AlgHom.commutes]; dsimp [h2B, ueaBorelOfCartan]
    rw [borel2Char_ι]; simp [h2G, hEl, mkSl2_ch, zero_ch]

lemma oneDimCB_mem (μ : ℂ × ℂ) : MemCatCB hhb2 (OneDimBorelMod (b2Ch.{u} μ)) := by
  rw [memCatCB_h2_iff]
  refine ⟨?_, fun z => ⟨{μ}, fun _ => z, fun κ hκ => by
    rw [Finset.mem_singleton.mp hκ]; exact oneDim_isJointEig μ z, Finset.sum_singleton _ _⟩⟩
  let e : ℂ ≃ₗ[ℂ] ComplexSpace Ub2.{u} (OneDimBorelMod (b2Ch.{u} μ)) :=
    { toFun := fun c => ⟨ULift.up c⟩
      invFun := fun z => z.val.down
      map_add' := fun _ _ => rfl
      map_smul' := fun c d => cs_ext (ULift.ext _ _ (by
        change c * d = b2Ch μ (algebraMap ℂ Ub2 c) * d; simp))
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨_⟩⟩ => rfl }
  exact Module.Finite.equiv e

noncomputable def oneDimCB (μ : ℂ × ℂ) : propCB.{u}.FullSubcategory :=
  ⟨ModuleCat.of Ub2.{u} (OneDimBorelMod (b2Ch.{u} μ)), oneDimCB_mem μ⟩

lemma isIso_epsGe_neg3 : IsIso (epsGe.{u}.app (oneDimCB (-3, -3))) := by
  have hmem : ((-3, -3) : ℂ × ℂ) ∈ GridGe := ⟨0, 0, by simp [wVal_zero]⟩
  let V : propCB.{u}.FullSubcategory := oneDimCB (-3, -3)
  have hall : ∀ z : V.obj, z ∈ wtSubmod (propCB_hss V) GridGe isUpClosed_gridGe :=
    fun z ν hν => wtProj_eq_zero_of_ne (propCB_hss V) (oneDim_isJointEig (-3, -3) z)
      (fun e => hν (e ▸ hmem))
  refine ⟨homMk (ofHom
    { toFun := fun z => ⟨z, hall z⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }),
    hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))),
    hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl)))⟩

lemma isIso_etaGr_pos1 : IsIso (etaGr.{u}.app (rGe.{u}.obj (oneDimCB (1, 1)))) := by
  have h3 : ((1, 1) : ℂ × ℂ) ∈ Grid3 :=
    ⟨2, 2, by omega, by omega, by simp [wVal_two]⟩
  have hngt : ((1, 1) : ℂ × ℂ) ∉ GridGt := grid3_not_gridGt h3
  let W := rGe.{u}.obj (oneDimCB (1, 1))
  let J := wtSubmod (cb_hss W) GridGt isUpClosed_gridGt
  have hbot : ∀ w : W.obj, w ∈ J → w = 0 := fun w hw => by
    have heig : IsJE h1B.{u} h2B.{u} (1, 1) w := by
      obtain ⟨e1, e2⟩ := oneDim_isJointEig (1, 1) w.1
      exact ⟨Subtype.ext e1, Subtype.ext e2⟩
    have := hw (1, 1) hngt
    rwa [wtProj_eq_self (cb_hss W) heig] at this
  refine ⟨homMk (ofHom (J.liftQ LinearMap.id hbot)),
    hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun _ => rfl))),
    hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun q =>
      Submodule.Quotient.induction_on _ q (fun _ => rfl))))⟩

abbrev GFun : Type := Fin 3 × Fin 3 → ℂ

def GMod : Type u := ULift.{u} GFun

instance : AddCommGroup GMod.{u} := ULift.addCommGroup

instance instGModC : Module ℂ GMod.{u} := ULift.module'

def gBasis (p : Fin 3 × Fin 3) : GMod.{u} :=
  ULift.up (fun q => if q = p then 1 else 0)

lemma gMod_ext {x y : GMod.{u}} (h : ∀ p, x.down p = y.down p) : x = y :=
  ULift.ext _ _ (funext h)

noncomputable def gOpH1 : Module.End ℂ GMod.{u} where
  toFun x := ULift.up (fun p => wVal p.1.1 * x.down p)
  map_add' x y := gMod_ext (fun p => mul_add _ (x.down p) (y.down p))
  map_smul' c x := gMod_ext (fun p => by change wVal p.1.1 * (c * x.down p) = c * _; ring)

noncomputable def gOpH2 : Module.End ℂ GMod.{u} where
  toFun x := ULift.up (fun p => wVal p.2.1 * x.down p)
  map_add' x y := gMod_ext (fun p => mul_add _ (x.down p) (y.down p))
  map_smul' c x := gMod_ext (fun p => by change wVal p.2.1 * (c * x.down p) = c * _; ring)

noncomputable def gOpE1 : Module.End ℂ GMod.{u} where
  toFun x := ULift.up (fun p =>
    if h : p.1.1 = 0 then 0 else x.down (⟨p.1.1 - 1, by omega⟩, p.2))
  map_add' x y := gMod_ext (fun p => by
    by_cases h : p.1.1 = 0
    · change (if h0 : p.1.1 = 0 then (0 : ℂ) else _) =
        (if h0 : p.1.1 = 0 then 0 else _) + (if h0 : p.1.1 = 0 then 0 else _)
      simp [h]
    · change (if h0 : p.1.1 = 0 then (0 : ℂ) else x.down _ + y.down _) =
        (if h0 : p.1.1 = 0 then 0 else x.down _) + (if h0 : p.1.1 = 0 then 0 else y.down _)
      simp [h])
  map_smul' c x := gMod_ext (fun p => by
    by_cases h : p.1.1 = 0
    · change (if h0 : p.1.1 = 0 then (0 : ℂ) else _) = c * (if h0 : p.1.1 = 0 then 0 else _)
      simp [h]
    · change (if h0 : p.1.1 = 0 then (0 : ℂ) else c * x.down _) =
        c * (if h0 : p.1.1 = 0 then 0 else x.down _)
      simp [h])

noncomputable def gOpE2 : Module.End ℂ GMod.{u} where
  toFun x := ULift.up (fun p =>
    if h : p.2.1 = 0 then 0 else x.down (p.1, ⟨p.2.1 - 1, by omega⟩))
  map_add' x y := gMod_ext (fun p => by
    by_cases h : p.2.1 = 0
    · change (if h0 : p.2.1 = 0 then (0 : ℂ) else _) =
        (if h0 : p.2.1 = 0 then 0 else _) + (if h0 : p.2.1 = 0 then 0 else _)
      simp [h]
    · change (if h0 : p.2.1 = 0 then (0 : ℂ) else x.down _ + y.down _) =
        (if h0 : p.2.1 = 0 then 0 else x.down _) + (if h0 : p.2.1 = 0 then 0 else y.down _)
      simp [h])
  map_smul' c x := gMod_ext (fun p => by
    by_cases h : p.2.1 = 0
    · change (if h0 : p.2.1 = 0 then (0 : ℂ) else _) = c * (if h0 : p.2.1 = 0 then 0 else _)
      simp [h]
    · change (if h0 : p.2.1 = 0 then (0 : ℂ) else c * x.down _) =
        c * (if h0 : p.2.1 = 0 then 0 else x.down _)
      simp [h])

noncomputable def b2RepAlgHom {W : Type u} [AddCommGroup W] [Module ℂ W]
    (E1 H1 E2 H2 : Module.End ℂ W)
    (hh1e1 : H1 * E1 - E1 * H1 = (2 : ℂ) • E1)
    (hh2e1 : H2 * E1 - E1 * H2 = 0)
    (hh1e2 : H1 * E2 - E2 * H1 = 0)
    (hh2e2 : H2 * E2 - E2 * H2 = (2 : ℂ) • E2)
    (hh1h2 : H1 * H2 - H2 * H1 = 0)
    (he1e2 : E1 * E2 - E2 * E1 = 0) :
    Ub2.{u} →ₐ[ℂ] Module.End ℂ W :=
  let _ : LieRing (Module.End ℂ W) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ W) := ofAssociativeAlgebra
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun := fun x : b2Sub.{u} =>
        x.1.1.down.ce • E1 + x.1.1.down.ch • H1 + x.1.2.down.ce • E2 + x.1.2.down.ch • H2
      map_add' := fun x y => by
        change (x.1.1.down.ce + y.1.1.down.ce) • E1 + (x.1.1.down.ch + y.1.1.down.ch) • H1 +
          (x.1.2.down.ce + y.1.2.down.ce) • E2 + (x.1.2.down.ch + y.1.2.down.ch) • H2 = _
        simp only [add_smul]; abel
      map_smul' := fun c x => by
        change (c * x.1.1.down.ce) • E1 + (c * x.1.1.down.ch) • H1 +
          (c * x.1.2.down.ce) • E2 + (c * x.1.2.down.ch) • H2 = c • _
        simp only [mul_smul, smul_add]
      map_lie' := fun {x y} => by
        have hxf1 := x.2.1; have hxf2 := x.2.2; have hyf1 := y.2.1; have hyf2 := y.2.2
        have hce1 : (⁅x, y⁆ : G2.{u}).1.down.ce =
            2 * (x.1.1.down.ch * y.1.1.down.ce - x.1.1.down.ce * y.1.1.down.ch) := lie_ce _ _
        have hce2 : (⁅x, y⁆ : G2.{u}).2.down.ce =
            2 * (x.1.2.down.ch * y.1.2.down.ce - x.1.2.down.ce * y.1.2.down.ch) := lie_ce _ _
        have hn := b2Sub_lie_mem_n2 x y
        change (⁅x, y⁆ : G2.{u}).1.down.ce • E1 + (⁅x, y⁆ : G2.{u}).1.down.ch • H1 +
          (⁅x, y⁆ : G2.{u}).2.down.ce • E2 + (⁅x, y⁆ : G2.{u}).2.down.ch • H2 =
          (x.1.1.down.ce • E1 + x.1.1.down.ch • H1 + x.1.2.down.ce • E2 + x.1.2.down.ch • H2) *
          (y.1.1.down.ce • E1 + y.1.1.down.ch • H1 + y.1.2.down.ce • E2 + y.1.2.down.ch • H2) -
          (y.1.1.down.ce • E1 + y.1.1.down.ch • H1 + y.1.2.down.ce • E2 + y.1.2.down.ch • H2) *
          (x.1.1.down.ce • E1 + x.1.1.down.ch • H1 + x.1.2.down.ce • E2 + x.1.2.down.ch • H2)
        have e1h1 : E1 * H1 = H1 * E1 - (2 : ℂ) • E1 :=
          eq_sub_of_add_eq' (eq_add_of_sub_eq hh1e1).symm
        have e1h2 : E1 * H2 = H2 * E1 := (sub_eq_zero.mp hh2e1).symm
        have e2h1 : E2 * H1 = H1 * E2 := (sub_eq_zero.mp hh1e2).symm
        have e2h2 : E2 * H2 = H2 * E2 - (2 : ℂ) • E2 :=
          eq_sub_of_add_eq' (eq_add_of_sub_eq hh2e2).symm
        have h2h1 : H2 * H1 = H1 * H2 := (sub_eq_zero.mp hh1h2).symm
        have e2e1 : E2 * E1 = E1 * E2 := (sub_eq_zero.mp he1e2).symm
        rw [hn.1.1, hn.2.1, hce1, hce2]
        simp only [zero_smul, add_zero, mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
          smul_smul, e1h1, e1h2, e2h1, e2h2, h2h1, e2e1, smul_sub]
        ext w
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          mul_comm (y.1.1.down.ce), mul_comm (y.1.2.down.ce)]
        module }

noncomputable def gModRep : Ub2.{u} →ₐ[ℂ] Module.End ℂ GMod.{u} :=
  b2RepAlgHom gOpE1 gOpH1 gOpE2 gOpH2
    (LinearMap.ext (fun x => gMod_ext (fun p => by
      change wVal p.1.1 * (if h0 : p.1.1 = 0 then (0 : ℂ) else x.down (⟨p.1.1 - 1, _⟩, p.2)) -
        (if h0 : p.1.1 = 0 then 0 else wVal (p.1.1 - 1) * x.down (⟨p.1.1 - 1, _⟩, p.2)) =
        2 * (if h0 : p.1.1 = 0 then 0 else x.down (⟨p.1.1 - 1, _⟩, p.2))
      by_cases h : p.1.1 = 0
      · simp [h]
      · have hs : wVal p.1.1 = wVal (p.1.1 - 1) + 2 := by
          have : p.1.1 = (p.1.1 - 1) + 1 := by omega
          conv_lhs => rw [this, wVal_succ]
        simp only [h, ↓reduceDIte, hs]; ring)))
    (LinearMap.ext (fun x => gMod_ext (fun p => by
      change wVal p.2.1 * (if h : p.1.1 = 0 then 0 else _) -
        (if h : p.1.1 = 0 then 0 else wVal p.2.1 * _) = 0
      split_ifs <;> ring)))
    (LinearMap.ext (fun x => gMod_ext (fun p => by
      change wVal p.1.1 * (if h : p.2.1 = 0 then 0 else _) -
        (if h : p.2.1 = 0 then 0 else wVal p.1.1 * _) = 0
      split_ifs <;> ring)))
    (LinearMap.ext (fun x => gMod_ext (fun p => by
      change wVal p.2.1 * (if h0 : p.2.1 = 0 then (0 : ℂ) else x.down (p.1, ⟨p.2.1 - 1, _⟩)) -
        (if h0 : p.2.1 = 0 then 0 else wVal (p.2.1 - 1) * x.down (p.1, ⟨p.2.1 - 1, _⟩)) =
        2 * (if h0 : p.2.1 = 0 then 0 else x.down (p.1, ⟨p.2.1 - 1, _⟩))
      by_cases h : p.2.1 = 0
      · simp [h]
      · have hs : wVal p.2.1 = wVal (p.2.1 - 1) + 2 := by
          have : p.2.1 = (p.2.1 - 1) + 1 := by omega
          conv_lhs => rw [this, wVal_succ]
        simp only [h, ↓reduceDIte, hs]; ring)))
    (LinearMap.ext (fun x => gMod_ext (fun p => by
      change wVal p.1.1 * (wVal p.2.1 * x.down p) -
        wVal p.2.1 * (wVal p.1.1 * x.down p) = 0; ring)))
    (LinearMap.ext (fun x => gMod_ext (fun p => by
      have he1 : ∀ (y : GMod.{u}) (q : Fin 3 × Fin 3), (gOpE1 y).down q =
          if h0 : q.1.1 = 0 then 0 else y.down (⟨q.1.1 - 1, by have := q.1.2; omega⟩, q.2) :=
        fun _ _ => rfl
      have he2 : ∀ (y : GMod.{u}) (q : Fin 3 × Fin 3), (gOpE2 y).down q =
          if h0 : q.2.1 = 0 then 0 else y.down (q.1, ⟨q.2.1 - 1, by have := q.2.2; omega⟩) :=
        fun _ _ => rfl
      show (gOpE1 (gOpE2 x)).down p - (gOpE2 (gOpE1 x)).down p = 0
      rw [he1, he2]
      by_cases h1 : p.1.1 = 0 <;> by_cases h2 : p.2.1 = 0 <;>
        simp [h1, h2, he1, he2])))

noncomputable instance instGModUb2 : Module Ub2.{u} GMod.{u} :=
  Module.compHom GMod.{u} gModRep.{u}.toRingHom

lemma gMod_csmul (c : ℂ) (x : GMod.{u}) : algebraMap ℂ Ub2.{u} c • x = c • x := by
  change gModRep (algebraMap ℂ Ub2 c) x = c • x; rw [AlgHom.commutes]; rfl

lemma gMod_e1 (x : GMod.{u}) : e1B.{u} • x = gOpE1 x := by
  let _ : LieRing (Module.End ℂ GMod.{u}) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ GMod.{u}) := ofAssociativeAlgebra
  change gModRep e1B x = gOpE1 x
  simp [gModRep, b2RepAlgHom, e1B, e1G, eEl, mkSl2_ce, mkSl2_ch, zero_ce, zero_ch]

lemma gMod_e2 (x : GMod.{u}) : e2B.{u} • x = gOpE2 x := by
  let _ : LieRing (Module.End ℂ GMod.{u}) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ GMod.{u}) := ofAssociativeAlgebra
  change gModRep e2B x = gOpE2 x
  simp [gModRep, b2RepAlgHom, e2B, e2G, eEl, mkSl2_ce, mkSl2_ch, zero_ce, zero_ch]

lemma gMod_h1 (x : GMod.{u}) : h1B.{u} • x = gOpH1 x := by
  let _ : LieRing (Module.End ℂ GMod.{u}) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ GMod.{u}) := ofAssociativeAlgebra
  change gModRep h1B x = gOpH1 x
  simp [gModRep, b2RepAlgHom, h1B, ueaBorelOfCartan, h1G, hEl, mkSl2_ce, mkSl2_ch, zero_ce, zero_ch]

lemma gMod_h2 (x : GMod.{u}) : h2B.{u} • x = gOpH2 x := by
  let _ : LieRing (Module.End ℂ GMod.{u}) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ GMod.{u}) := ofAssociativeAlgebra
  change gModRep h2B x = gOpH2 x
  simp [gModRep, b2RepAlgHom, h2B, ueaBorelOfCartan, h2G, hEl, mkSl2_ce, mkSl2_ch, zero_ce, zero_ch]

lemma gMod_decomp (x : GMod.{u}) :
    (Finset.univ : Finset (Fin 3 × Fin 3)).sum
      (fun p => algebraMap ℂ Ub2.{u} (x.down p) • gBasis.{u} p) = x := by
  apply gMod_ext; intro q
  simp only [gMod_csmul]
  have hsum : ∀ (s : Finset (Fin 3 × Fin 3)) (g : Fin 3 × Fin 3 → GMod.{u}),
      (s.sum g).down q = s.sum (fun p => (g p).down q) := by
    intro s g; induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((g a).down q + ·) ih
  rw [hsum, Finset.sum_eq_single q
    (fun p _ hne => by change x.down p * (if q = p then 1 else 0) = 0; simp [hne.symm])
    (fun h => absurd (Finset.mem_univ q) h)]
  change x.down q * (if q = q then 1 else 0) = x.down q; simp

lemma gBasis_isJointEig (p : Fin 3 × Fin 3) :
    IsJE h1B.{u} h2B.{u} (wVal p.1.1, wVal p.2.1) (gBasis.{u} p) := by
  refine ⟨?_, ?_⟩
  · rw [gMod_h1, gMod_csmul]; apply gMod_ext; intro q
    change wVal q.1.1 * (if q = p then 1 else 0) = wVal p.1.1 * (if q = p then 1 else 0)
    by_cases h : q = p <;> simp [h]
  · rw [gMod_h2, gMod_csmul]; apply gMod_ext; intro q
    change wVal q.2.1 * (if q = p then 1 else 0) = wVal p.2.1 * (if q = p then 1 else 0)
    by_cases h : q = p <;> simp [h]

lemma gMod_mem_grid3 : propCBIn.{u} Grid3 (ModuleCat.of Ub2.{u} GMod.{u}) := by
  have hss : IsJSS h1B.{u} h2B.{u} GMod.{u} := by
    classical
    intro x
    let emb : Fin 3 × Fin 3 → ℂ × ℂ := fun p => (wVal p.1.1, wVal p.2.1)
    have hemb : Function.Injective emb := fun p q h =>
      Prod.ext (Fin.ext (wVal_injective (congrArg Prod.fst h)))
        (Fin.ext (wVal_injective (congrArg Prod.snd h)))
    let fn : ℂ × ℂ → GMod.{u} := fun μ =>
      if h : ∃ p, emb p = μ then
        algebraMap ℂ Ub2 (x.down (Classical.choose h)) • gBasis (Classical.choose h) else 0
    have hfn : ∀ p, fn (emb p) = algebraMap ℂ Ub2 (x.down p) • gBasis p := fun p => by
      have hex : ∃ q, emb q = emb p := ⟨p, rfl⟩
      simp only [fn, dif_pos hex, hemb (choose_spec hex)]
    refine ⟨Finset.univ.image emb, fn, fun μ hμ => ?_, ?_⟩
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hμ
      rw [hfn p]; exact isJointEig_csmul _ (gBasis_isJointEig p)
    · rw [Finset.sum_image (fun p _ q _ h => hemb h)]
      exact (Finset.sum_congr rfl (fun p _ => hfn p)).trans (gMod_decomp x)
  have hfd : FiniteDimensional ℂ (ComplexSpace Ub2.{u} GMod.{u}) := by
    let e : (Fin 3 × Fin 3 → ℂ) ≃ₗ[ℂ] ComplexSpace Ub2.{u} GMod.{u} :=
      { toFun := fun f => ⟨ULift.up f⟩
        invFun := fun x => x.val.down
        map_add' := fun _ _ => rfl
        map_smul' := fun c f => cs_ext (gMod_csmul c (ULift.up f)).symm
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨_⟩⟩ => rfl }
    exact Module.Finite.equiv e
  refine ⟨(memCatCB_h2_iff _).mpr ⟨hfd, hss⟩, fun hss' x ν hν => ?_⟩
  rw [← gMod_decomp x, wtProj_sum]
  refine Finset.sum_eq_zero (fun p _ => ?_)
  rw [wtProj_csmul, wtProj_eq_zero_of_ne hss' (gBasis_isJointEig p)
    (fun e => hν ⟨p.1.1, p.2.1, p.1.2, p.2.2, e⟩), smul_zero]

noncomputable def gSubmod (P : Fin 3 × Fin 3 → Prop)
    (hup : ∀ p : Fin 3 × Fin 3, P p →
      (∀ h : p.1.1 + 1 < 3, P (⟨p.1.1 + 1, h⟩, p.2)) ∧
      (∀ h : p.2.1 + 1 < 3, P (p.1, ⟨p.2.1 + 1, h⟩))) :
    Submodule Ub2.{u} GMod.{u} where
  carrier := { x | ∀ p, ¬ P p → x.down p = 0 }
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy p hp := by
    show x.down p + y.down p = 0; rw [hx p hp, hy p hp, add_zero]
  smul_mem' r := by
    let S : Subalgebra ℂ Ub2.{u} :=
      { carrier := { u | ∀ x : GMod.{u}, (∀ p, ¬ P p → x.down p = 0) →
            ∀ p, ¬ P p → (u • x).down p = 0 }
        one_mem' := fun x hx => by simpa using hx
        mul_mem' := fun h1 h2 x hx p hp => by rw [mul_smul]; exact h1 _ (h2 x hx) p hp
        zero_mem' := fun _ _ _ _ => by rw [zero_smul]; rfl
        add_mem' := fun h1 h2 x hx p hp => by
          rw [add_smul]
          exact (congrArg₂ (· + ·) (h1 x hx p hp) (h2 x hx p hp)).trans (add_zero 0)
        algebraMap_mem' := fun c x hx p hp => by
          rw [gMod_csmul]; change c * x.down p = 0; rw [hx p hp, mul_zero] }
    have htop : S = ⊤ := uea_top S (fun y => by
      rw [b2Sub_decomp y]; simp only [map_add, map_smul]
      refine S.add_mem (S.add_mem (S.add_mem (S.smul_mem ?_ _) (S.smul_mem ?_ _))
        (S.smul_mem ?_ _)) (S.smul_mem ?_ _)
      · intro x hx p hp; show (e1B.{u} • x).down p = 0; rw [gMod_e1]
        have hp1 := p.1.2
        change (if h : p.1.1 = 0 then 0 else x.down (⟨p.1.1 - 1, _⟩, p.2)) = 0
        by_cases h : p.1.1 = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          refine hx _ (fun hprev => hp ?_)
          have hlt : (p.1.1 - 1) + 1 < 3 := by omega
          have := (hup (⟨p.1.1 - 1, by omega⟩, p.2) hprev).1 hlt
          have heq : ((⟨(p.1.1 - 1) + 1, hlt⟩ : Fin 3), p.2) = p :=
            Prod.ext (Fin.ext (show (p.1.1 - 1) + 1 = p.1.1 by omega)) rfl
          rwa [heq] at this
      · intro x hx p hp; show (h1B.{u} • x).down p = 0; rw [gMod_h1]
        change wVal p.1.1 * x.down p = 0; rw [hx p hp, mul_zero]
      · intro x hx p hp; show (e2B.{u} • x).down p = 0; rw [gMod_e2]
        have hp2 := p.2.2
        change (if h : p.2.1 = 0 then 0 else x.down (p.1, ⟨p.2.1 - 1, _⟩)) = 0
        by_cases h : p.2.1 = 0
        · simp [h]
        · simp only [h, ↓reduceDIte]
          refine hx _ (fun hprev => hp ?_)
          have hlt : (p.2.1 - 1) + 1 < 3 := by omega
          have := (hup (p.1, ⟨p.2.1 - 1, by omega⟩) hprev).2 hlt
          have heq : (p.1, (⟨(p.2.1 - 1) + 1, hlt⟩ : Fin 3)) = p :=
            Prod.ext rfl (Fin.ext (show (p.2.1 - 1) + 1 = p.2.1 by omega))
          rwa [heq] at this
      · intro x hx p hp; show (h2B.{u} • x).down p = 0; rw [gMod_h2]
        change wVal p.2.1 * x.down p = 0; rw [hx p hp, mul_zero])
    have hr : r ∈ S := by rw [htop]; trivial
    exact fun {x} hx => hr x hx

noncomputable def gRectSub (j₀ k₀ : Fin 3) : Submodule Ub2.{u} GMod.{u} :=
  gSubmod (fun p => j₀.1 ≤ p.1.1 ∧ k₀.1 ≤ p.2.1)
    (fun _ h => ⟨fun _ => ⟨Nat.le_succ_of_le h.1, h.2⟩, fun _ => ⟨h.1, Nat.le_succ_of_le h.2⟩⟩)

noncomputable def gridProj (j₀ k₀ : Fin 3) : (propCBIn.{u} Grid3).FullSubcategory :=
  ⟨ModuleCat.of Ub2.{u} ↥(gRectSub.{u} j₀ k₀),
    (isAb_propCBIn Grid3).sub (gRectSub j₀ k₀).subtype Subtype.val_injective gMod_mem_grid3⟩

noncomputable def gKerSub : Submodule Ub2.{u} GMod.{u} :=
  gSubmod (fun p => p ≠ (0, 0))
    (fun _ _ => ⟨fun _ h => by have := congrArg (fun q : Fin 3 × Fin 3 => q.1.1) h; simp at this,
                 fun _ h => by have := congrArg (fun q : Fin 3 × Fin 3 => q.2.1) h; simp at this⟩)

noncomputable def gridKer : (propCBIn.{u} Grid3).FullSubcategory :=
  ⟨ModuleCat.of Ub2.{u} ↥gKerSub.{u},
    (isAb_propCBIn Grid3).sub gKerSub.subtype Subtype.val_injective gMod_mem_grid3⟩

lemma gBasis_mem_rect {j₀ k₀ : Fin 3} {p : Fin 3 × Fin 3}
    (h : j₀.1 ≤ p.1.1 ∧ k₀.1 ≤ p.2.1) : gBasis.{u} p ∈ gRectSub.{u} j₀ k₀ := by
  intro q hq
  change (if q = p then (1 : ℂ) else 0) = 0
  exact if_neg (fun e => by subst e; exact hq h)

lemma e1_pow_e2_pow_isJointEig {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    {v : V} {j₀ k₀ : ℕ} (hv : IsJE h1B.{u} h2B.{u} (wVal j₀, wVal k₀) v)
    (a b : ℕ) :
    IsJE h1B.{u} h2B.{u} (wVal (j₀ + a), wVal (k₀ + b))
      ((e1B.{u} ^ a * e2B.{u} ^ b) • v) := by
  have h2 : ∀ n : ℕ, IsJE h1B.{u} h2B.{u} (wVal j₀, wVal (k₀ + n)) ((e2B.{u} ^ n) • v) := by
    intro n; induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', mul_smul]
      have hs := isJointEig_shift (δ := (0, 2)) b2_comm_rels.2.2.1 b2_comm_rels.2.2.2.1 ih
      have heq : (wVal j₀, wVal (k₀ + n)) + ((0 : ℂ), 2) = (wVal j₀, wVal (k₀ + (n + 1))) :=
        Prod.ext (add_zero _) (by dsimp; rw [← add_assoc, wVal_succ])
      rwa [heq] at hs
  rw [mul_smul]
  induction a with
  | zero => simpa using h2 b
  | succ a ih =>
    rw [pow_succ', mul_smul]
    have hs := isJointEig_shift (δ := (2, 0)) b2_comm_rels.1 b2_comm_rels.2.1 ih
    have heq : (wVal (j₀ + a), wVal (k₀ + b)) + ((2 : ℂ), 0) =
        (wVal (j₀ + (a + 1)), wVal (k₀ + b)) :=
      Prod.ext (by dsimp; rw [← add_assoc, wVal_succ]) (add_zero _)
    rwa [heq] at hs

lemma e1_pow_gBasis (j₀ k₀ : Fin 3) (a b : ℕ) (ha : j₀.1 + a < 3) (hb : k₀.1 + b < 3) :
    (e1B.{u} ^ a * e2B.{u} ^ b) • gBasis.{u} (j₀, k₀) =
      gBasis.{u} (⟨j₀.1 + a, ha⟩, ⟨k₀.1 + b, hb⟩) := by
  have h2 : ∀ n (hn : k₀.1 + n < 3),
      (e2B.{u} ^ n) • gBasis.{u} (j₀, k₀) = gBasis.{u} (j₀, ⟨k₀.1 + n, hn⟩) := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn; rw [pow_succ', mul_smul, ih (by omega), gMod_e2]
      apply gMod_ext; intro ⟨q₁, q₂⟩
      change (if h : q₂.1 = 0 then (0 : ℂ) else
        if (q₁, (⟨q₂.1 - 1, _⟩ : Fin 3)) = (j₀, ⟨k₀.1 + n, _⟩) then 1 else 0) =
        if (q₁, q₂) = (j₀, ⟨k₀.1 + (n + 1), hn⟩) then 1 else 0
      by_cases h0 : q₂.1 = 0
      · simp only [h0, ↓reduceDIte]
        symm; refine if_neg (fun e => ?_)
        have := congrArg (fun r : Fin 3 => r.1) (congrArg Prod.snd e); dsimp at this; omega
      · simp only [h0, ↓reduceDIte]
        by_cases he : (q₁, q₂) = (j₀, ⟨k₀.1 + (n + 1), hn⟩)
        · rw [if_pos he, if_pos]
          have hq : q₂.1 = k₀.1 + (n + 1) := congrArg (fun r : Fin 3 × Fin 3 => r.2.1) he
          exact Prod.ext (show q₁ = j₀ from congrArg Prod.fst he) (Fin.ext (show q₂.1 - 1 = k₀.1 + n by omega))
        · rw [if_neg he]; refine if_neg (fun e => he ?_)
          have hq : q₂.1 - 1 = k₀.1 + n := congrArg (fun r : Fin 3 × Fin 3 => r.2.1) e
          exact Prod.ext (show q₁ = j₀ from congrArg Prod.fst e) (Fin.ext (show q₂.1 = k₀.1 + (n + 1) by omega))
  rw [mul_smul, h2 b hb]
  set k₁ : Fin 3 := ⟨k₀.1 + b, hb⟩
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_smul, ih (by omega), gMod_e1]
    apply gMod_ext; intro ⟨q₁, q₂⟩
    change (if h : q₁.1 = 0 then (0 : ℂ) else
      if ((⟨q₁.1 - 1, _⟩ : Fin 3), q₂) = (⟨j₀.1 + a, _⟩, k₁) then 1 else 0) =
      if (q₁, q₂) = (⟨j₀.1 + (a + 1), ha⟩, k₁) then 1 else 0
    by_cases h0 : q₁.1 = 0
    · simp only [h0, ↓reduceDIte]
      symm; refine if_neg (fun e => ?_)
      have := congrArg (fun r : Fin 3 => r.1) (congrArg Prod.fst e); dsimp at this; omega
    · simp only [h0, ↓reduceDIte]
      by_cases he : (q₁, q₂) = (⟨j₀.1 + (a + 1), ha⟩, k₁)
      · rw [if_pos he, if_pos]
        have hq : q₁.1 = j₀.1 + (a + 1) := congrArg (fun r : Fin 3 × Fin 3 => r.1.1) he
        exact Prod.ext (Fin.ext (show q₁.1 - 1 = j₀.1 + a by omega)) (show q₂ = k₁ from congrArg Prod.snd he)
      · rw [if_neg he]; refine if_neg (fun e => he ?_)
        have hq : q₁.1 - 1 = j₀.1 + a := congrArg (fun r : Fin 3 × Fin 3 => r.1.1) e
        exact Prod.ext (Fin.ext (show q₁.1 = j₀.1 + (a + 1) by omega)) (show q₂ = k₁ from congrArg Prod.snd e)

lemma gridProj_hom_of_eig (j₀ k₀ : Fin 3) (V : (propCBIn.{u} Grid3).FullSubcategory)
    (v : V.obj) (hv : IsJE h1B.{u} h2B.{u} (wVal j₀.1, wVal k₀.1) v) :
    ∃ φ : (gridProj.{u} j₀ k₀).obj →ₗ[Ub2.{u}] V.obj,
      φ ⟨gBasis (j₀, k₀), gBasis_mem_rect ⟨le_rfl, le_rfl⟩⟩ = v := by
  let fn : (gridProj.{u} j₀ k₀).obj → V.obj := fun x =>
    (Finset.univ : Finset (Fin 3 × Fin 3)).sum (fun p =>
      algebraMap ℂ Ub2 (x.1.down p) • ((e1B.{u} ^ (p.1.1 - j₀.1) * e2B.{u} ^ (p.2.1 - k₀.1)) • v))
  have hadd : ∀ x y, fn (x + y) = fn x + fn y := fun x y => by
    simp only [fn, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun p _ => ?_)
    change algebraMap ℂ Ub2 (x.1.down p + y.1.down p) • _ = _
    rw [map_add, add_smul]
  have hcsm : ∀ (c : ℂ) x, fn (algebraMap ℂ Ub2 c • x) = algebraMap ℂ Ub2 c • fn x := fun c x => by
    simp only [fn, Finset.smul_sum]; refine Finset.sum_congr rfl (fun p _ => ?_)
    have : (algebraMap ℂ Ub2 c • x).1.down p = c * x.1.down p := by
      change (algebraMap ℂ Ub2 c • x.1).down p = _; rw [gMod_csmul]; rfl
    rw [this, map_mul, mul_smul]
  have hzero_top1 : ∀ b : ℕ, ((e1B.{u} ^ (3 - j₀.1) * e2B.{u} ^ b) • v) = 0 := by
    intro b
    have heig := e1_pow_e2_pow_isJointEig hv (3 - j₀.1) b
    have hj : j₀.1 + (3 - j₀.1) = 3 := by omega
    rw [hj] at heig
    have hnot : (wVal 3, wVal (k₀.1 + b)) ∉ Grid3 := by
      rintro ⟨j', k', hj', _, he⟩
      have := wVal_injective (congrArg Prod.fst he); omega
    rw [← wtProj_eq_self (cb_hss V) heig]
    exact V.2.2 (cb_hss V) _ _ hnot
  have hzero_top2 : ∀ a : ℕ, ((e1B.{u} ^ a * e2B.{u} ^ (3 - k₀.1)) • v) = 0 := by
    intro a
    have heig := e1_pow_e2_pow_isJointEig hv a (3 - k₀.1)
    have hk : k₀.1 + (3 - k₀.1) = 3 := by omega
    rw [hk] at heig
    have hnot : (wVal (j₀.1 + a), wVal 3) ∉ Grid3 := by
      rintro ⟨j', k', _, hk', he⟩
      have := wVal_injective (congrArg Prod.snd he); omega
    rw [← wtProj_eq_self (cb_hss V) heig]
    exact V.2.2 (cb_hss V) _ _ hnot
  have he1_comm : ∀ a b : ℕ, e1B.{u} * (e1B.{u} ^ a * e2B.{u} ^ b) =
      e1B.{u} ^ (a + 1) * e2B.{u} ^ b := fun a b => by rw [pow_succ', mul_assoc]
  have he2_comm : ∀ a b : ℕ, e2B.{u} * (e1B.{u} ^ a * e2B.{u} ^ b) =
      e1B.{u} ^ a * e2B.{u} ^ (b + 1) := by
    intro a b
    have hc : e2B.{u} * e1B.{u} ^ a = e1B.{u} ^ a * e2B.{u} :=
      (Commute.pow_right (show Commute e2B.{u} e1B.{u} from b2_comm_rels.2.2.2.2.symm) a)
    rw [← mul_assoc, hc, mul_assoc, ← pow_succ']
  have hterm_c : ∀ (u : Ub2.{u}) (c : ℂ) (w : V.obj),
      u • (algebraMap ℂ Ub2 c • w) = algebraMap ℂ Ub2 c • (u • w) := fun u c w => by
    rw [← mul_smul, ← Algebra.commutes, mul_smul]
  have hh1 : ∀ x, fn (h1B.{u} • x) = h1B.{u} • fn x := by
    intro x; simp only [fn, Finset.smul_sum]; refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : j₀.1 ≤ p.1.1 ∧ k₀.1 ≤ p.2.1
    · have hc : (h1B.{u} • x).1.down p = wVal p.1.1 * x.1.down p := by
        change (h1B • x.1).down p = _; rw [gMod_h1]; rfl
      have heig := (e1_pow_e2_pow_isJointEig hv (p.1.1 - j₀.1) (p.2.1 - k₀.1)).1
      have hj : j₀.1 + (p.1.1 - j₀.1) = p.1.1 := by omega
      rw [hj] at heig
      dsimp only at heig; rw [hc, mul_comm (wVal p.1.1), map_mul, mul_smul]
      exact ((hterm_c h1B (x.1.down p) _).trans (congrArg (algebraMap ℂ Ub2 (x.1.down p) • ·) heig)).symm
    · have hx0 := x.2 p hp
      have hc : (h1B.{u} • x).1.down p = 0 := by
        change (h1B • x.1).down p = _; rw [gMod_h1]; change wVal p.1.1 * x.1.down p = 0
        rw [hx0, mul_zero]
      rw [hc, hx0, map_zero, zero_smul, smul_zero]
  have hh2 : ∀ x, fn (h2B.{u} • x) = h2B.{u} • fn x := by
    intro x; simp only [fn, Finset.smul_sum]; refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : j₀.1 ≤ p.1.1 ∧ k₀.1 ≤ p.2.1
    · have hc : (h2B.{u} • x).1.down p = wVal p.2.1 * x.1.down p := by
        change (h2B • x.1).down p = _; rw [gMod_h2]; rfl
      have heig := (e1_pow_e2_pow_isJointEig hv (p.1.1 - j₀.1) (p.2.1 - k₀.1)).2
      have hk : k₀.1 + (p.2.1 - k₀.1) = p.2.1 := by omega
      rw [hk] at heig
      dsimp only at heig; rw [hc, mul_comm (wVal p.2.1), map_mul, mul_smul]
      exact ((hterm_c h2B (x.1.down p) _).trans (congrArg (algebraMap ℂ Ub2 (x.1.down p) • ·) heig)).symm
    · have hx0 := x.2 p hp
      have hc : (h2B.{u} • x).1.down p = 0 := by
        change (h2B • x.1).down p = _; rw [gMod_h2]; change wVal p.2.1 * x.1.down p = 0
        rw [hx0, mul_zero]
      rw [hc, hx0, map_zero, zero_smul, smul_zero]
  have he1 : ∀ x, fn (e1B.{u} • x) = e1B.{u} • fn x := by
    intro x
    simp only [fn, Finset.smul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun j k =>
      algebraMap ℂ Ub2 ((e1B.{u} • x).1.down (j, k)) • _),
      Finset.sum_comm (f := fun j k => e1B.{u} • _)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hc1 : ∀ j : Fin 3, (e1B.{u} • x).1.down (j, k) =
        if h : j.1 = 0 then 0 else x.1.down (⟨j.1 - 1, by omega⟩, k) := fun j => by
      change (e1B • x.1).down (j, k) = _; rw [gMod_e1]; rfl
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have e10 : (e1B.{u} • x).1.down (0, k) = 0 := hc1 0
    have e11 : (e1B.{u} • x).1.down (1, k) = x.1.down (0, k) := hc1 1
    have e12 : (e1B.{u} • x).1.down (2, k) = x.1.down (1, k) := hc1 2
    rw [e10, e11, e12, map_zero, zero_smul, zero_add]
    have hstep : ∀ (c : ℂ) (a b : ℕ),
        e1B.{u} • (algebraMap ℂ Ub2 c • ((e1B.{u} ^ a * e2B.{u} ^ b) • v)) =
        algebraMap ℂ Ub2 c • ((e1B.{u} ^ (a + 1) * e2B.{u} ^ b) • v) := fun c a b => by
      rw [hterm_c, ← mul_smul e1B, he1_comm]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hstep]
    have ht2 : algebraMap ℂ Ub2 (x.1.down (2, k)) •
        ((e1B.{u} ^ (2 - j₀.1 + 1) * e2B.{u} ^ (k.1 - k₀.1)) • v) = 0 := by
      have hlt : j₀.1 < 3 := j₀.2
      rw [show 2 - j₀.1 + 1 = 3 - j₀.1 from by omega, hzero_top1, smul_zero]
    have ht0 : algebraMap ℂ Ub2 (x.1.down (0, k)) •
        ((e1B.{u} ^ (1 - j₀.1) * e2B.{u} ^ (k.1 - k₀.1)) • v) =
      algebraMap ℂ Ub2 (x.1.down (0, k)) •
        ((e1B.{u} ^ (0 - j₀.1 + 1) * e2B.{u} ^ (k.1 - k₀.1)) • v) := by
      by_cases hj : j₀.1 = 0
      · simp [hj]
      · have hx0 : x.1.down (0, k) = 0 := x.2 (0, k) (fun h => by dsimp at h; omega)
        simp [hx0]
    have ht1 : algebraMap ℂ Ub2 (x.1.down (1, k)) •
        ((e1B.{u} ^ (2 - j₀.1) * e2B.{u} ^ (k.1 - k₀.1)) • v) =
      algebraMap ℂ Ub2 (x.1.down (1, k)) •
        ((e1B.{u} ^ (1 - j₀.1 + 1) * e2B.{u} ^ (k.1 - k₀.1)) • v) := by
      by_cases hj : j₀.1 ≤ 1
      · rw [show 2 - j₀.1 = 1 - j₀.1 + 1 from by omega]
      · have hx0 : x.1.down (1, k) = 0 := x.2 (1, k) (fun h => by dsimp at h; omega)
        simp [hx0]
    rw [ht2, add_zero, ht0, ht1]
  have he2 : ∀ x, fn (e2B.{u} • x) = e2B.{u} • fn x := by
    intro x
    simp only [fn, Finset.smul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hc2 : ∀ k : Fin 3, (e2B.{u} • x).1.down (j, k) =
        if h : k.1 = 0 then 0 else x.1.down (j, ⟨k.1 - 1, by omega⟩) := fun k => by
      change (e2B • x.1).down (j, k) = _; rw [gMod_e2]; rfl
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    have e20 : (e2B.{u} • x).1.down (j, 0) = 0 := hc2 0
    have e21 : (e2B.{u} • x).1.down (j, 1) = x.1.down (j, 0) := hc2 1
    have e22 : (e2B.{u} • x).1.down (j, 2) = x.1.down (j, 1) := hc2 2
    rw [e20, e21, e22, map_zero, zero_smul, zero_add]
    have hstep : ∀ (c : ℂ) (a b : ℕ),
        e2B.{u} • (algebraMap ℂ Ub2 c • ((e1B.{u} ^ a * e2B.{u} ^ b) • v)) =
        algebraMap ℂ Ub2 c • ((e1B.{u} ^ a * e2B.{u} ^ (b + 1)) • v) := fun c a b => by
      rw [hterm_c, ← mul_smul e2B, he2_comm]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, hstep]
    have ht2 : algebraMap ℂ Ub2 (x.1.down (j, 2)) •
        ((e1B.{u} ^ (j.1 - j₀.1) * e2B.{u} ^ (2 - k₀.1 + 1)) • v) = 0 := by
      have hlt : k₀.1 < 3 := k₀.2
      rw [show 2 - k₀.1 + 1 = 3 - k₀.1 from by omega, hzero_top2, smul_zero]
    have ht0 : algebraMap ℂ Ub2 (x.1.down (j, 0)) •
        ((e1B.{u} ^ (j.1 - j₀.1) * e2B.{u} ^ (1 - k₀.1)) • v) =
      algebraMap ℂ Ub2 (x.1.down (j, 0)) •
        ((e1B.{u} ^ (j.1 - j₀.1) * e2B.{u} ^ (0 - k₀.1 + 1)) • v) := by
      by_cases hk : k₀.1 = 0
      · simp [hk]
      · have hx0 : x.1.down (j, 0) = 0 := x.2 (j, 0) (fun h => by dsimp at h; omega)
        simp [hx0]
    have ht1 : algebraMap ℂ Ub2 (x.1.down (j, 1)) •
        ((e1B.{u} ^ (j.1 - j₀.1) * e2B.{u} ^ (2 - k₀.1)) • v) =
      algebraMap ℂ Ub2 (x.1.down (j, 1)) •
        ((e1B.{u} ^ (j.1 - j₀.1) * e2B.{u} ^ (1 - k₀.1 + 1)) • v) := by
      by_cases hk : k₀.1 ≤ 1
      · rw [show 2 - k₀.1 = 1 - k₀.1 + 1 from by omega]
      · have hx0 : x.1.down (j, 1) = 0 := x.2 (j, 1) (fun h => by dsimp at h; omega)
        simp [hx0]
    rw [ht2, add_zero, ht0, ht1]
  have hsmul : ∀ (r : Ub2.{u}) x, fn (r • x) = r • fn x := by
    let S : Subalgebra ℂ Ub2.{u} :=
      { carrier := { u | ∀ x, fn (u • x) = u • fn x }
        one_mem' := fun x => by simp
        mul_mem' := fun h1 h2 x => by rw [mul_smul, h1, h2, mul_smul]
        zero_mem' := fun x => by
          simp only [zero_smul, fn]
          exact Finset.sum_eq_zero (fun _ _ => by change algebraMap ℂ Ub2 0 • _ = 0; simp)
        add_mem' := fun h1 h2 x => by rw [add_smul, hadd, h1, h2, add_smul]
        algebraMap_mem' := fun c x => hcsm c x }
    have htop : S = ⊤ := uea_top S (fun y => by
      rw [b2Sub_decomp y]; simp only [map_add, map_smul]
      exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem he1 _) (S.smul_mem hh1 _))
        (S.smul_mem he2 _)) (S.smul_mem hh2 _))
    intro r; have hr : r ∈ S := by rw [htop]; trivial
    exact hr
  refine ⟨{ toFun := fn, map_add' := hadd, map_smul' := hsmul }, ?_⟩
  show fn ⟨gBasis (j₀, k₀), gBasis_mem_rect ⟨le_rfl, le_rfl⟩⟩ = v
  dsimp only [fn]
  rw [Finset.sum_eq_single (j₀, k₀)
    (fun p _ hne => by
      have : (gBasis.{u} (j₀, k₀)).down p = 0 := if_neg hne
      rw [this, map_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)]
  have h1 : (gBasis.{u} (j₀, k₀)).down (j₀, k₀) = 1 := if_pos rfl
  simp [h1]

lemma gridProj_hom_ext (j₀ k₀ : Fin 3) {V : (propCBIn.{u} Grid3).FullSubcategory}
    (φ₁ φ₂ : (gridProj.{u} j₀ k₀).obj →ₗ[Ub2.{u}] V.obj)
    (h : φ₁ ⟨gBasis (j₀, k₀), gBasis_mem_rect ⟨le_rfl, le_rfl⟩⟩ =
         φ₂ ⟨gBasis (j₀, k₀), gBasis_mem_rect ⟨le_rfl, le_rfl⟩⟩) :
    φ₁ = φ₂ := by
  let gen : (gridProj.{u} j₀ k₀).obj := ⟨gBasis (j₀, k₀), gBasis_mem_rect ⟨le_rfl, le_rfl⟩⟩
  ext x
  have hx : x = (Finset.univ : Finset (Fin 3 × Fin 3)).sum (fun p =>
      algebraMap ℂ Ub2 (x.1.down p) •
        ((e1B.{u} ^ (p.1.1 - j₀.1) * e2B.{u} ^ (p.2.1 - k₀.1)) • gen)) := by
    apply Subtype.ext
    conv_lhs => rw [← gMod_decomp x.1]
    have hval : ∀ (s : Finset (Fin 3 × Fin 3)) (g : Fin 3 × Fin 3 → (gridProj.{u} j₀ k₀).obj),
        (s.sum g).1 = s.sum (fun p => (g p).1) := by
      intro s g; induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg ((g a).1 + ·) ih
    rw [hval]
    refine Finset.sum_congr rfl (fun ⟨p₁, p₂⟩ _ => ?_)
    have hp1 := p₁.2; have hp2 := p₂.2
    by_cases hp : j₀.1 ≤ p₁.1 ∧ k₀.1 ≤ p₂.1
    · change _ = algebraMap ℂ Ub2 (x.1.down (p₁, p₂)) •
        ((e1B.{u} ^ (p₁.1 - j₀.1) * e2B.{u} ^ (p₂.1 - k₀.1)) • gBasis (j₀, k₀))
      rw [e1_pow_gBasis j₀ k₀ (p₁.1 - j₀.1) (p₂.1 - k₀.1) (by omega) (by omega)]
      congr 2
      exact Prod.ext (Fin.ext (show p₁.1 = j₀.1 + (p₁.1 - j₀.1) by omega))
        (Fin.ext (show p₂.1 = k₀.1 + (p₂.1 - k₀.1) by omega))
    · change algebraMap ℂ Ub2 (x.1.down (p₁, p₂)) • gBasis (p₁, p₂) =
        algebraMap ℂ Ub2 (x.1.down (p₁, p₂)) • _
      rw [x.2 (p₁, p₂) hp, map_zero, zero_smul, zero_smul]
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [map_smul, map_smul, map_smul, map_smul, h]

lemma gridProj_projective (j₀ k₀ : Fin 3) :
    Projective (gridProj.{u} j₀ k₀) := by
  refine ⟨fun {E X} f e he => ?_⟩
  have hsurj := surjective_of_epi_in_subcat (isAb_propCBIn Grid3) e he
  let gen : (gridProj.{u} j₀ k₀).obj := ⟨gBasis (j₀, k₀), gBasis_mem_rect ⟨le_rfl, le_rfl⟩⟩
  have hgen : IsJE h1B.{u} h2B.{u} (wVal j₀.1, wVal k₀.1) gen :=
    ⟨Subtype.ext (gBasis_isJointEig (j₀, k₀)).1, Subtype.ext (gBasis_isJointEig (j₀, k₀)).2⟩
  obtain ⟨z₀, hz₀⟩ := hsurj (f.hom.hom gen)
  let z := wtProj (cb_hss E) (wVal j₀.1, wVal k₀.1) z₀
  have hez : e.hom.hom z = f.hom.hom gen := by
    rw [wtP_int (cb_hss E) (cb_hss X) e.hom.hom, hz₀,
      wtProj_eq_self (cb_hss X) (isJointEig_map f.hom.hom hgen)]
  obtain ⟨φ, hφ⟩ := gridProj_hom_of_eig j₀ k₀ E z
    (wtProj_isJointEig (cb_hss E) _ z₀)
  refine ⟨homMk (ofHom φ),
    hom_ext _ (ModuleCat.hom_ext
      (gridProj_hom_ext j₀ k₀ (e.hom.hom.comp φ) f.hom.hom ?_))⟩
  change e.hom.hom (φ gen) = f.hom.hom gen
  rw [hφ, hez]

lemma subcat_prod_projective {R : Type u} [Ring R] {P : ObjectProperty (ModuleCat.{u} R)}
    (hP : IsAbelianSubcat P) (A B : P.FullSubcategory)
    [hA : Projective A] [hB : Projective B] :
    Projective (⟨ModuleCat.of R (A.obj × B.obj), hP.prod A.2 B.2⟩ : P.FullSubcategory) := by
  let AB : P.FullSubcategory := ⟨ModuleCat.of R (A.obj × B.obj), hP.prod A.2 B.2⟩
  let iA : A ⟶ AB := homMk (ofHom (LinearMap.inl R A.obj B.obj))
  let iB : B ⟶ AB := homMk (ofHom (LinearMap.inr R A.obj B.obj))
  refine ⟨fun {E X} f e he => ?_⟩
  obtain ⟨gA, hgA⟩ := @Projective.factors _ _ A hA E X (iA ≫ f) e he
  obtain ⟨gB, hgB⟩ := @Projective.factors _ _ B hB E X (iB ≫ f) e he
  refine ⟨homMk (ofHom
    (gA.hom.hom.coprod gB.hom.hom)), hom_ext _ (ModuleCat.hom_ext
      (LinearMap.ext (fun ⟨a, b⟩ => ?_)))⟩
  have ha := LinearMap.congr_fun (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hgA)) a
  have hb := LinearMap.congr_fun (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom hgB)) b
  have heq_ab : ((a, 0) : A.obj × B.obj) + (0, b) = (a, b) := Prod.ext (add_zero a) (zero_add b)
  show e.hom.hom (gA.hom.hom a + gB.hom.hom b) = f.hom.hom (a, b)
  rw [map_add, ← heq_ab, map_add]; exact congrArg₂ (· + ·) ha hb

theorem ext2_catCB_eq_zero
    (e : @Ext.{u + 1} _ _ (mkAbPkg isAb_propCB.{u}).abelian
      (mkAbPkg isAb_propCB.{u}).hasExt
      (oneDimCB.{u} (-3, -3)) (oneDimCB.{u} (1, 1)) 2) :
    e = (@Ext.instAddCommGroup.{u + 1} _ _ (mkAbPkg isAb_propCB.{u}).abelian
      (mkAbPkg isAb_propCB.{u}).hasExt
      (oneDimCB.{u} (-3, -3)) (oneDimCB.{u} (1, 1)) 2).toZero.zero := by
  let pkgCB := mkAbPkg isAb_propCB.{u}
  let pkgGe := mkAbPkg (isAb_propCBIn.{u} GridGe)
  let pkgGr := mkAbPkg (isAb_propCBIn.{u} Grid3)
  let _ : Abelian propCB.{u}.FullSubcategory := pkgCB.abelian
  let _ : HasDerivedCategory.{u + 1} propCB.{u}.FullSubcategory := pkgCB.hasDC
  let _ : HasExt.{u + 1} propCB.{u}.FullSubcategory := pkgCB.hasExt
  let _ : Abelian (propCBIn.{u} GridGe).FullSubcategory := pkgGe.abelian
  let _ : HasDerivedCategory.{u + 1} (propCBIn.{u} GridGe).FullSubcategory := pkgGe.hasDC
  let _ : HasExt.{u + 1} (propCBIn.{u} GridGe).FullSubcategory := pkgGe.hasExt
  let _ : Abelian (propCBIn.{u} Grid3).FullSubcategory := pkgGr.abelian
  let _ : HasDerivedCategory.{u + 1} (propCBIn.{u} Grid3).FullSubcategory := pkgGr.hasDC
  let _ : HasExt.{u + 1} (propCBIn.{u} Grid3).FullSubcategory := pkgGr.hasExt
  obtain ⟨hRadd, ⟨hRlim⟩, ⟨hRcol⟩⟩ := rGe_exact.{u}
  obtain ⟨hIadd, ⟨hIlim⟩, ⟨hIcol⟩⟩ := iGe_exact.{u}
  obtain ⟨hLadd, ⟨hLlim⟩, ⟨hLcol⟩⟩ := lGr_exact.{u}
  obtain ⟨hJadd, ⟨hJlim⟩, ⟨hJcol⟩⟩ := iGr_exact.{u}
  have _ : Functor.Additive rGe.{u} := hRadd
  have _ : PreservesFiniteLimits rGe.{u} := hRlim
  have _ : PreservesFiniteColimits rGe.{u} := hRcol
  have _ : Functor.Additive iGe.{u} := hIadd
  have _ : PreservesFiniteLimits iGe.{u} := hIlim
  have _ : PreservesFiniteColimits iGe.{u} := hIcol
  have _ : Functor.Additive lGr.{u} := hLadd
  have _ : PreservesFiniteLimits lGr.{u} := hLlim
  have _ : PreservesFiniteColimits lGr.{u} := hLcol
  have _ : Functor.Additive iGr.{u} := hJadd
  have _ : PreservesFiniteLimits iGr.{u} := hJlim
  have _ : PreservesFiniteColimits iGr.{u} := hJcol
  refine @ext_eq_zero_of_exact_counit _ _ _ _ pkgGe.abelian pkgCB.abelian pkgGe.hasDC pkgCB.hasDC
    pkgGe.hasExt pkgCB.hasExt rGe hRadd hRlim hRcol iGe hIadd hIlim hIcol
    epsGe _ _ isIso_epsGe_neg3 2 (fun e₁ => ?_) e
  refine @ext_eq_zero_of_exact_unit _ _ _ _ pkgGr.abelian pkgGe.abelian pkgGr.hasDC pkgGe.hasDC
    pkgGr.hasExt pkgGe.hasExt lGr hLadd hLlim hLcol iGr hJadd hJlim hJcol
    etaGr _ _ isIso_etaGr_pos1 2 (fun e₂ => ?_) e₁

  let Xgr := lGr.{u}.obj (rGe.{u}.obj (oneDimCB (-3, -3)))
  let Ygr := lGr.{u}.obj (rGe.{u}.obj (oneDimCB (1, 1)))
  let P₀ := gridProj.{u} 0 0
  let P₁₀ := gridProj.{u} 1 0
  let P₀₁ := gridProj.{u} 0 1
  let P₁ : (propCBIn.{u} Grid3).FullSubcategory :=
    ⟨ModuleCat.of Ub2.{u} (P₁₀.obj × P₀₁.obj), (isAb_propCBIn Grid3).prod P₁₀.2 P₀₁.2⟩
  let P₂ := gridProj.{u} 1 1
  have _ : Projective P₀ := gridProj_projective 0 0
  have _ : Projective P₁₀ := gridProj_projective 1 0
  have _ : Projective P₀₁ := gridProj_projective 0 1
  have _ : Projective P₁ := subcat_prod_projective (isAb_propCBIn Grid3) P₁₀ P₀₁

  let Wx := rGe.{u}.obj (oneDimCB (-3, -3))
  let Jx := wtSubmod (cb_hss Wx) GridGt isUpClosed_gridGt
  have hmemGe : ((-3, -3) : ℂ × ℂ) ∈ GridGe := ⟨0, 0, by simp [wVal_zero]⟩
  have hngt : ((-3, -3) : ℂ × ℂ) ∉ GridGt :=
    grid3_not_gridGt ⟨0, 0, by omega, by omega, by simp [wVal_zero]⟩
  let wx1 : Wx.obj :=
    ⟨(ULift.up 1 : OneDimBorelMod (b2Ch (-3, -3))), fun ν hν =>
      wtProj_eq_zero_of_ne (propCB_hss (oneDimCB (-3, -3)))
        (oneDim_isJointEig (-3, -3) _) (fun h => by subst h; exact hν hmemGe)⟩
  let xgen : Xgr.obj := Jx.mkQ wx1
  have hJx_bot : ∀ w : Wx.obj, w ∈ Jx → w = 0 := fun w hw => by
    have heig : IsJE h1B.{u} h2B.{u} (-3, -3) w :=
      ⟨Subtype.ext (oneDim_isJointEig (-3, -3) w.1).1,
       Subtype.ext (oneDim_isJointEig (-3, -3) w.1).2⟩
    have := hw (-3, -3) hngt
    rwa [wtProj_eq_self (cb_hss Wx) heig] at this
  have hxgen_ne : xgen ≠ 0 := fun h0 => by
    have hm := hJx_bot wx1 ((Submodule.Quotient.mk_eq_zero Jx).mp h0)
    exact one_ne_zero (congrArg (fun w : Wx.obj => w.1.down) hm)

  have hg₀_smul : ∀ (r : Ub2.{u}) (x : P₀.obj),
      algebraMap ℂ Ub2 ((r • x).1.down (0, 0)) • xgen =
        r • (algebraMap ℂ Ub2 (x.1.down (0, 0)) • xgen) := by
    have hsm : ∀ (c : ℂ), algebraMap ℂ Ub2 c • xgen = Jx.mkQ ⟨ULift.up c, fun ν hν =>
        wtProj_eq_zero_of_ne (propCB_hss (oneDimCB (-3, -3)))
          (oneDim_isJointEig (-3, -3) _) (fun h => by subst h; exact hν hmemGe)⟩ := fun c => by
      show Jx.mkQ (algebraMap ℂ Ub2 c • wx1) = _
      congr 1; apply Subtype.ext; apply ULift.ext
      change b2Ch (-3, -3) (algebraMap ℂ Ub2 c) * 1 = c; simp
    have hact : ∀ (y : b2Sub.{u}) (c : ℂ),
        UniversalEnvelopingAlgebra.ι ℂ y • (algebraMap ℂ Ub2 c • xgen) =
          algebraMap ℂ Ub2 ((-3 * y.1.1.down.ch + -3 * y.1.2.down.ch) * c) • xgen := by
      intro y c; rw [hsm c, hsm]
      refine (Submodule.Quotient.mk_smul Jx (UniversalEnvelopingAlgebra.ι ℂ y) _).symm.trans ?_
      congr 1; apply Subtype.ext; apply ULift.ext
      change b2Ch (-3, -3) (UniversalEnvelopingAlgebra.ι ℂ y) * c = _
      rw [borel2Char_ι]
    let S : Subalgebra ℂ Ub2.{u} :=
      { carrier := { u | ∀ x : P₀.obj,
            algebraMap ℂ Ub2 ((u • x).1.down (0, 0)) • xgen =
              u • (algebraMap ℂ Ub2 (x.1.down (0, 0)) • xgen) }
        one_mem' := fun _ => by simp
        mul_mem' := fun h1 h2 x => by rw [mul_smul, h1, h2, mul_smul]
        zero_mem' := fun x => by
          show algebraMap ℂ Ub2 (((0 : Ub2) • x).1.down (0, 0)) • xgen = (0 : Ub2) • _
          rw [zero_smul, zero_smul]; change algebraMap ℂ Ub2 0 • xgen = 0
          rw [map_zero, zero_smul]
        add_mem' := fun {u₁ u₂} h1 h2 x => by
          show algebraMap ℂ Ub2 (((u₁ + u₂) • x).1.down (0, 0)) • xgen = (u₁ + u₂) • _
          have ha : ((u₁ + u₂) • x).1.down (0, 0) =
              (u₁ • x).1.down (0, 0) + (u₂ • x).1.down (0, 0) := by rw [add_smul]; rfl
          rw [ha, map_add, add_smul, h1, h2, add_smul]
        algebraMap_mem' := fun c x => by
          have : (algebraMap ℂ Ub2 c • x).1.down (0, 0) = c * x.1.down (0, 0) := by
            change (algebraMap ℂ Ub2 c • x.1).down (0, 0) = _; rw [gMod_csmul]; rfl
          rw [this, map_mul, mul_smul] }
    have htop : S = ⊤ := uea_top S (fun y => by
      intro x
      rw [hact y (x.1.down (0, 0))]
      congr 2
      have hlin : (UniversalEnvelopingAlgebra.ι ℂ y • x).1 =
          algebraMap ℂ Ub2 y.1.1.down.ce • (e1B • x.1) +
          algebraMap ℂ Ub2 y.1.1.down.ch • (h1B • x.1) +
          algebraMap ℂ Ub2 y.1.2.down.ce • (e2B • x.1) +
          algebraMap ℂ Ub2 y.1.2.down.ch • (h2B • x.1) := by
        show UniversalEnvelopingAlgebra.ι ℂ y • x.1 = _
        conv_lhs => rw [b2Sub_decomp y]
        simp only [map_add, map_smul, add_smul, Algebra.smul_def, mul_smul]; rfl
      show (UniversalEnvelopingAlgebra.ι ℂ y • x).1.down (0, 0) = _
      rw [hlin]; simp only [gMod_e1, gMod_h1, gMod_e2, gMod_h2, gMod_csmul]
      have de1 : (gOpE1 x.1).down (0, 0) = 0 := rfl
      have de2 : (gOpE2 x.1).down (0, 0) = 0 := rfl
      have dh1 : (gOpH1 x.1).down (0, 0) = wVal 0 * x.1.down (0, 0) := rfl
      have dh2 : (gOpH2 x.1).down (0, 0) = wVal 0 * x.1.down (0, 0) := rfl
      change y.1.1.down.ce * (gOpE1 x.1).down (0, 0) + y.1.1.down.ch * (gOpH1 x.1).down (0, 0) +
        y.1.2.down.ce * (gOpE2 x.1).down (0, 0) + y.1.2.down.ch * (gOpH2 x.1).down (0, 0) = _
      rw [de1, de2, dh1, dh2, wVal_zero]; ring)
    intro r; have hr : r ∈ S := by rw [htop]; trivial
    exact hr
  let g₀ : P₀ ⟶ Xgr := homMk (ofHom
    { toFun := fun x => algebraMap ℂ Ub2 (x.1.down (0, 0)) • xgen
      map_add' := fun x y => by
        change algebraMap ℂ Ub2 (x.1.down (0, 0) + y.1.down (0, 0)) • xgen = _
        rw [map_add, add_smul]; rfl
      map_smul' := hg₀_smul })
  let f₀ : gridKer.{u} ⟶ P₀ := homMk (ofHom
    { toFun := fun x => ⟨x.1, fun _ h => absurd ⟨Nat.zero_le _, Nat.zero_le _⟩ h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })
  obtain ⟨w₀, hS₀⟩ := shortExact_in_subcat (isAb_propCBIn Grid3) f₀ g₀
    (fun (a : ↥gKerSub) (b : ↥gKerSub) h => Subtype.ext (congrArg (fun z : ↥(gRectSub 0 0) => z.1) h))
    (fun q => by
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective Jx q
      let c := w.1.down
      refine ⟨⟨algebraMap ℂ Ub2 c • gBasis (0, 0),
        fun _ h => absurd ⟨Nat.zero_le _, Nat.zero_le _⟩ h⟩, ?_⟩
      have hc : (algebraMap ℂ Ub2 c • gBasis.{u} (0, 0)).down (0, 0) = c := by
        rw [gMod_csmul]; change c * (if ((0, 0) : Fin 3 × Fin 3) = (0, 0) then 1 else 0) = c; simp
      change algebraMap ℂ Ub2 ((algebraMap ℂ Ub2 c • gBasis.{u} (0, 0)).down (0, 0)) • xgen = _
      rw [hc]; show Jx.mkQ (algebraMap ℂ Ub2 c • wx1) = Jx.mkQ w
      congr 1; apply Subtype.ext; apply ULift.ext
      change b2Ch (-3, -3) (algebraMap ℂ Ub2 c) * 1 = w.1.down; simp [c])
    (fun x => ⟨fun hx => by
        have hc0 : x.1.down (0, 0) = 0 := by
          by_contra hne
          apply hxgen_ne
          have h1 : algebraMap ℂ Ub2 (x.1.down (0, 0))⁻¹ •
              (algebraMap ℂ Ub2 (x.1.down (0, 0)) • xgen) = 0 := by
            exact (congrArg (algebraMap ℂ Ub2 (x.1.down (0, 0))⁻¹ • ·) hx).trans (smul_zero _)
          rwa [← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at h1
        exact ⟨⟨x.1, fun p hp => by rw [Classical.not_not.mp hp]; exact hc0⟩, rfl⟩,
      fun ⟨k, hk⟩ => by
        have hc0 : x.1.down (0, 0) = 0 := by
          rw [← congrArg Subtype.val hk]; exact k.2 (0, 0) (fun h => h rfl)
        change algebraMap ℂ Ub2 (x.1.down (0, 0)) • xgen = 0
        rw [hc0, map_zero, zero_smul]⟩)

  let f₁ : P₂ ⟶ P₁ := homMk (ofHom
    { toFun := fun u =>
        (⟨u.1, fun p hp => u.2 p (fun h => hp ⟨h.1, Nat.zero_le _⟩)⟩,
         -⟨u.1, fun p hp => u.2 p (fun h => hp ⟨Nat.zero_le _, h.2⟩)⟩)
      map_add' := fun _ _ => Prod.ext rfl (Subtype.ext (neg_add _ _))
      map_smul' := fun _ _ => Prod.ext rfl (Subtype.ext (smul_neg _ _).symm) })
  let g₁ : P₁ ⟶ gridKer.{u} := homMk (ofHom
    { toFun := fun v => ⟨v.1.1 + v.2.1, fun p hp => by
        rw [Classical.not_not.mp hp]
        have h1 : v.1.1.down (0, 0) = 0 := v.1.2 (0, 0) (by simp)
        have h2 : v.2.1.down (0, 0) = 0 := v.2.2 (0, 0) (by simp)
        change v.1.1.down (0, 0) + v.2.1.down (0, 0) = 0; rw [h1, h2, add_zero]⟩
      map_add' := fun a b => Subtype.ext (by
        change (a.1.1 + b.1.1) + (a.2.1 + b.2.1) = (a.1.1 + a.2.1) + (b.1.1 + b.2.1); abel)
      map_smul' := fun r a => Subtype.ext (smul_add r a.1.1 a.2.1).symm })
  obtain ⟨w₁, hS₁⟩ := shortExact_in_subcat (isAb_propCBIn Grid3) f₁ g₁
    (fun _ _ h => Subtype.ext (congrArg (fun q : P₁.obj => q.1.1) h))
    (fun k => by
      let u₁ : GMod.{u} := ULift.up (fun p => if 1 ≤ p.1.1 then k.1.down p else 0)
      let u₂ : GMod.{u} := ULift.up (fun p => if p.1.1 = 0 ∧ 1 ≤ p.2.1 then k.1.down p else 0)
      refine ⟨(⟨u₁, fun p hp => if_neg (fun h => hp ⟨h, Nat.zero_le _⟩)⟩,
               ⟨u₂, fun p hp => if_neg (fun h => hp ⟨Nat.zero_le _, h.2⟩)⟩),
        Subtype.ext (gMod_ext (fun p => ?_))⟩
      change (if 1 ≤ p.1.1 then k.1.down p else 0) +
        (if p.1.1 = 0 ∧ 1 ≤ p.2.1 then k.1.down p else 0) = k.1.down p
      by_cases h1 : 1 ≤ p.1.1
      · have hnot : ¬ (p.1.1 = 0 ∧ 1 ≤ p.2.1) := fun h => by omega
        rw [if_pos h1, if_neg hnot, add_zero]
      · rw [if_neg h1, zero_add]
        by_cases h2 : 1 ≤ p.2.1
        · rw [if_pos ⟨by omega, h2⟩]
        · rw [if_neg (fun h => h2 h.2)]
          have hp0 : p = (0, 0) := Prod.ext (Fin.ext (show p.1.1 = 0 by omega))
            (Fin.ext (show p.2.1 = 0 by omega))
          rw [hp0]; exact (k.2 (0, 0) (fun h => h rfl)).symm)
    (fun v => ⟨fun hv => by
        have hsum : v.1.1 + v.2.1 = 0 := congrArg Subtype.val hv
        have heq : v.2.1 = -v.1.1 := eq_neg_of_add_eq_zero_right hsum
        have hmem : v.1.1 ∈ gRectSub.{u} 1 1 := fun p hp => by
          by_cases h1 : 1 ≤ p.1.1
          · have h2 : ¬ (1 ≤ p.2.1) := fun h => hp ⟨h1, h⟩
            have hv2 : v.2.1.down p = 0 := v.2.2 p (fun h => h2 h.2)
            rw [heq] at hv2; exact neg_eq_zero.mp hv2
          · exact v.1.2 p (fun h => h1 h.1)
        exact ⟨⟨v.1.1, hmem⟩, Prod.ext rfl (Subtype.ext heq.symm)⟩,
      fun ⟨u, hu⟩ => Subtype.ext (by
        rw [← hu]; change u.1 + -u.1 = 0; exact add_neg_cancel u.1)⟩)

  have hhom0 : ∀ φ : P₂ ⟶ Ygr, φ = 0 := by
    intro φ
    refine hom_ext _ (ModuleCat.hom_ext
      (gridProj_hom_ext 1 1 φ.hom.hom 0 ?_))
    let gen : P₂.obj := ⟨gBasis (1, 1), gBasis_mem_rect ⟨le_rfl, le_rfl⟩⟩
    have hgen : IsJE h1B.{u} h2B.{u} (wVal 1, wVal 1) gen :=
      ⟨Subtype.ext (gBasis_isJointEig (1, 1)).1, Subtype.ext (gBasis_isJointEig (1, 1)).2⟩
    have hy_eig : ∀ y : Ygr.obj, IsJE h1B.{u} h2B.{u} (1, 1) y := fun y => by
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ y
      exact isJointEig_map _ ⟨Subtype.ext (oneDim_isJointEig (1, 1) w.1).1,
        Subtype.ext (oneDim_isJointEig (1, 1) w.1).2⟩
    have h1 := isJointEig_map φ.hom.hom hgen
    have h2 := hy_eig (φ.hom.hom gen)
    have hne : (wVal 1, wVal 1) ≠ ((1, 1) : ℂ × ℂ) := by
      rw [wVal_one]; intro h; norm_num at h
    rw [← wtProj_eq_self (cb_hss Ygr) h1]
    exact wtProj_eq_zero_of_ne (cb_hss Ygr) h2 hne
  exact ext2_eq_zero_of_two_step_proj w₀ hS₀ w₁ hS₁ hhom0 e₂

end MO251975Q2

namespace MO251975Q2

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Polynomial
open OMA.S_mo_251975 MO251975Disproof MO251975Noeth MO251975Q2Cat

universe u

def propO : ObjectProperty (ModuleCat.{u} Ug2.{u}) :=
  fun M => MemCatO G2.{u} h2Sub.{u} n2Sub.{u} M

lemma propO_hss (M : propO.{u}.FullSubcategory) : IsJSS h1U.{u} h2U.{u} M.obj :=
  (catO_O2_iff M.obj).mp M.2.2.1

def n2Orb {M : Type u} [AddCommGroup M] [Module Ug2.{u} M] (m : M) :
    Submodule ℂ (ComplexSpace Ug2.{u} M) :=
  Submodule.span ℂ
    { y : ComplexSpace Ug2.{u} M | ∃ u : Un2.{u}, y.val = ueaSubIncl n2Sub.{u} u • m }

lemma isAb_propO : IsAbelianSubcat propO.{u} where
  zero := by
    refine ⟨inferInstance, (catO_O2_iff _).mpr (isJointSemisimple_zero _ _), fun m => ?_⟩
    refine (@Module.finite_def ℂ ↥(n2Orb m) _ _ _).mpr
      ⟨(∅ : Finset _), eq_top_iff.mpr (fun x _ => ?_)⟩
    rw [show x = 0 from Subtype.ext (cs_ext rfl)]; exact Submodule.zero_mem _
  sub {M N} f hinj hN := by
    have _ : IsNoetherianRing Ug2.{u} := uea_isNoetherianRing G2.{u}
    have _ : Module.Finite Ug2.{u} N := hN.1
    have _ : IsNoetherian Ug2.{u} N := isNoetherian_of_isNoetherianRing_of_finite Ug2.{u} N
    have hNoethM : IsNoetherian Ug2.{u} M :=
      isNoetherian_of_ker_bot f (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨(@Module.finite_def Ug2.{u} M _ _ _).mpr
      (@IsNoetherian.noetherian _ _ _ _ _ hNoethM ⊤),
      (catO_O2_iff M).mpr (isJointSemisimple_of_inj f hinj ((catO_O2_iff N).mp hN.2.1)),
      fun m => ?_⟩
    have _ : FiniteDimensional ℂ ↥(n2Orb (f m)) := hN.2.2 (f m)
    have hmap : ∀ z ∈ n2Orb m, csLinearMap f z ∈ n2Orb (f m) := fun z hz =>
      span_induction
        (fun x ⟨u, hu⟩ => subset_span
          ⟨u, by change f x.val = _; rw [hu, map_smul]⟩)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ c h1) hz
    let ψ : ↥(n2Orb m) →ₗ[ℂ] ↥(n2Orb (f m)) :=
      { toFun := fun z => ⟨csLinearMap f z.1, hmap z.1 z.2⟩
        map_add' := fun a b => Subtype.ext (map_add (csLinearMap f) a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul (csLinearMap f) c a.1) }
    exact FiniteDimensional.of_injective ψ
      (fun a b h => Subtype.ext (cs_ext (hinj (congrArg (fun w : ↥(n2Orb (f m)) => w.1.val) h))))
  quot {M N} f hsurj hM := by
    have _ : Module.Finite Ug2.{u} M := hM.1
    refine ⟨Module.Finite.of_surjective f hsurj,
      (catO_O2_iff N).mpr (isJointSemisimple_of_surj f hsurj ((catO_O2_iff M).mp hM.2.1)),
      fun n => ?_⟩
    obtain ⟨m, rfl⟩ := hsurj n
    have _ : FiniteDimensional ℂ ↥(n2Orb m) := hM.2.2 m
    have hmap : ∀ z ∈ n2Orb m, csLinearMap f z ∈ n2Orb (f m) := fun z hz =>
      span_induction
        (fun x ⟨u, hu⟩ => subset_span
          ⟨u, by change f x.val = _; rw [hu, map_smul]⟩)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ c h1) hz
    let ψ : ↥(n2Orb m) →ₗ[ℂ] ↥(n2Orb (f m)) :=
      { toFun := fun z => ⟨csLinearMap f z.1, hmap z.1 z.2⟩
        map_add' := fun a b => Subtype.ext (map_add (csLinearMap f) a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul (csLinearMap f) c a.1) }
    refine Module.Finite.of_surjective ψ (fun ⟨w, hw⟩ => by
      have hsur : ∃ z ∈ n2Orb m, csLinearMap f z = w :=
        span_induction
          (p := fun w _ => ∃ z ∈ n2Orb m, csLinearMap f z = w)
          (fun y hy0 => by
            obtain ⟨u, hu⟩ := hy0
            exact ⟨(⟨ueaSubIncl n2Sub u • m⟩ : ComplexSpace Ug2 M), subset_span ⟨u, rfl⟩,
            cs_ext (by change f (ueaSubIncl n2Sub u • m) = y.val; rw [map_smul, hu])⟩)
          ⟨(0 : ComplexSpace Ug2 M), Submodule.zero_mem _, map_zero _⟩
          (fun _ _ _ _ ⟨z₁, h₁, e₁⟩ ⟨z₂, h₂, e₂⟩ =>
            ⟨z₁ + z₂, Submodule.add_mem _ h₁ h₂, by rw [map_add, e₁, e₂]⟩)
          (fun c _ _ ⟨z, hz, ez⟩ =>
            ⟨c • z, Submodule.smul_mem _ c hz, by rw [map_smul, ez]⟩) hw
      obtain ⟨z, hz, hzw⟩ := hsur; exact ⟨(⟨z, hz⟩ : ↥(n2Orb m)), Subtype.ext (show csLinearMap f z = w from hzw)⟩)
  prod {M N} hM hN := by
    have _ : Module.Finite Ug2.{u} M := hM.1
    have _ : Module.Finite Ug2.{u} N := hN.1
    refine ⟨Module.Finite.prod,
      (catO_O2_iff _).mpr (isJointSemisimple_prod
        ((catO_O2_iff M).mp hM.2.1) ((catO_O2_iff N).mp hN.2.1)),
      fun ⟨m, n⟩ => ?_⟩
    have _ : FiniteDimensional ℂ ↥(n2Orb m) := hM.2.2 m
    have _ : FiniteDimensional ℂ ↥(n2Orb n) := hN.2.2 n
    have hmap : ∀ z ∈ n2Orb (m, n),
        (⟨z.val.1⟩ : ComplexSpace Ug2.{u} M) ∈ n2Orb m ∧
        (⟨z.val.2⟩ : ComplexSpace Ug2.{u} N) ∈ n2Orb n := fun z hz =>
      span_induction
        (fun y ⟨u, hu⟩ =>
          ⟨subset_span ⟨u, congrArg Prod.fst hu⟩,
           subset_span ⟨u, congrArg Prod.snd hu⟩⟩)
        ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
        (fun _ _ _ _ h1 h2 => ⟨Submodule.add_mem _ h1.1 h2.1, Submodule.add_mem _ h1.2 h2.2⟩)
        (fun c _ _ h1 => ⟨Submodule.smul_mem _ c h1.1, Submodule.smul_mem _ c h1.2⟩) hz
    let ψ : ↥(n2Orb (m, n)) →ₗ[ℂ] ↥(n2Orb m) × ↥(n2Orb n) :=
      { toFun := fun z => (⟨⟨z.1.val.1⟩, (hmap z.1 z.2).1⟩, ⟨⟨z.1.val.2⟩, (hmap z.1 z.2).2⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact FiniteDimensional.of_injective ψ (fun a b h => Subtype.ext (cs_ext (Prod.ext
      (congrArg (fun p : ↥(n2Orb m) × ↥(n2Orb n) => p.1.1.val) h)
      (congrArg (fun p : ↥(n2Orb m) × ↥(n2Orb n) => p.2.1.val) h))))

lemma uea_comm_of_lie {x y z : G2.{u}} (h : ⁅x, y⁆ = z) :
    UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y -
      UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x =
      UniversalEnvelopingAlgebra.ι ℂ z := by
  rw [← uea_ι_lie, h]

lemma uea_comm_zero {x y : G2.{u}} (h : ⁅x, y⁆ = 0) :
    UniversalEnvelopingAlgebra.ι ℂ x * UniversalEnvelopingAlgebra.ι ℂ y =
      UniversalEnvelopingAlgebra.ι ℂ y * UniversalEnvelopingAlgebra.ι ℂ x :=
  sub_eq_zero.mp (by rw [← uea_ι_lie, h, map_zero])

lemma ug2_rels :
    h1U.{u} * e1U.{u} - e1U.{u} * h1U.{u} = algebraMap ℂ Ug2.{u} 2 * e1U.{u} ∧
    h1U.{u} * f1U.{u} - f1U.{u} * h1U.{u} = algebraMap ℂ Ug2.{u} (-2) * f1U.{u} ∧
    e1U.{u} * f1U.{u} - f1U.{u} * e1U.{u} = h1U.{u} ∧
    h2U.{u} * e2U.{u} - e2U.{u} * h2U.{u} = algebraMap ℂ Ug2.{u} 2 * e2U.{u} ∧
    h2U.{u} * f2U.{u} - f2U.{u} * h2U.{u} = algebraMap ℂ Ug2.{u} (-2) * f2U.{u} ∧
    e2U.{u} * f2U.{u} - f2U.{u} * e2U.{u} = h2U.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ⁅h1G.{u}, e1G.{u}⁆ = (2 : ℂ) • e1G.{u} :=
      Prod.ext bracket_he (by show ⁅(0 : Sl2U.{u}), 0⁆ = (2 : ℂ) • 0; simp)
    simpa [h1U, e1U, Algebra.smul_def] using uea_comm_of_lie h
  · have h : ⁅h1G.{u}, f1G.{u}⁆ = (-2 : ℂ) • f1G.{u} :=
      Prod.ext bracket_hf (by show ⁅(0 : Sl2U.{u}), 0⁆ = (-2 : ℂ) • 0; simp)
    simpa [h1U, f1U, Algebra.smul_def] using uea_comm_of_lie h
  · have h : ⁅e1G.{u}, f1G.{u}⁆ = h1G.{u} :=
      Prod.ext bracket_ef (lie_zero (0 : Sl2U.{u}))
    exact uea_comm_of_lie h
  · have h : ⁅h2G.{u}, e2G.{u}⁆ = (2 : ℂ) • e2G.{u} :=
      Prod.ext (by show ⁅(0 : Sl2U.{u}), 0⁆ = (2 : ℂ) • 0; simp) bracket_he
    simpa [h2U, e2U, Algebra.smul_def] using uea_comm_of_lie h
  · have h : ⁅h2G.{u}, f2G.{u}⁆ = (-2 : ℂ) • f2G.{u} :=
      Prod.ext (by show ⁅(0 : Sl2U.{u}), 0⁆ = (-2 : ℂ) • 0; simp) bracket_hf
    simpa [h2U, f2U, Algebra.smul_def] using uea_comm_of_lie h
  · have h : ⁅e2G.{u}, f2G.{u}⁆ = h2G.{u} :=
      Prod.ext (lie_zero (0 : Sl2U.{u})) bracket_ef
    exact uea_comm_of_lie h

lemma ug2_xc (x y : Sl2U.{u}) :
    (UniversalEnvelopingAlgebra.ι ℂ ((x, 0) : G2.{u}) : Ug2.{u}) *
      UniversalEnvelopingAlgebra.ι ℂ ((0, y) : G2.{u}) =
    UniversalEnvelopingAlgebra.ι ℂ ((0, y) : G2.{u}) *
      UniversalEnvelopingAlgebra.ι ℂ ((x, 0) : G2.{u}) :=
  uea_comm_zero (Prod.ext (lie_zero x) (zero_lie y))

lemma e1U_comm_e2U : e1U.{u} * e2U.{u} = e2U.{u} * e1U.{u} := ug2_xc eEl eEl
lemma e1U_comm_h2U : e1U.{u} * h2U.{u} = h2U.{u} * e1U.{u} := ug2_xc eEl hEl
lemma e1U_comm_f2U : e1U.{u} * f2U.{u} = f2U.{u} * e1U.{u} := ug2_xc eEl fEl
lemma h1U_comm_e2U : h1U.{u} * e2U.{u} = e2U.{u} * h1U.{u} := ug2_xc hEl eEl
lemma h1U_comm_h2U : h1U.{u} * h2U.{u} = h2U.{u} * h1U.{u} := ug2_xc hEl hEl
lemma h1U_comm_f2U : h1U.{u} * f2U.{u} = f2U.{u} * h1U.{u} := ug2_xc hEl fEl
lemma f1U_comm_e2U : f1U.{u} * e2U.{u} = e2U.{u} * f1U.{u} := ug2_xc fEl eEl
lemma f1U_comm_h2U : f1U.{u} * h2U.{u} = h2U.{u} * f1U.{u} := ug2_xc fEl hEl
lemma f1U_comm_f2U : f1U.{u} * f2U.{u} = f2U.{u} * f1U.{u} := ug2_xc fEl fEl

lemma sl2_h_mul_f_pow {A : Type u} [Ring A] [Algebra ℂ A] {h f : A}
    (hhf : h * f - f * h = algebraMap ℂ A (-2) * f) (k : ℕ) :
    h * f ^ k = f ^ k * (h + algebraMap ℂ A (-2 * (k : ℂ))) := by
  have hf1 : h * f = f * (h + algebraMap ℂ A (-2)) := by
    rw [eq_add_of_sub_eq' hhf, Algebra.commutes (-2 : ℂ) f, mul_add]
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : (-2 : ℂ) * (k : ℂ) + -2 = -2 * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, add_mul, hf1, Algebra.commutes (-2 * (k : ℂ)) f,
      ← mul_add f, add_assoc, ← map_add, add_comm (-2 : ℂ), hc, ← mul_assoc, ← pow_succ]

lemma sl2_e_mul_f_pow {A : Type u} [Ring A] [Algebra ℂ A] {e h f : A}
    (hhf : h * f - f * h = algebraMap ℂ A (-2) * f)
    (hef : e * f - f * e = h) :
    ∀ k : ℕ, e * f ^ (k + 1) = f ^ (k + 1) * e +
      algebraMap ℂ A ((k : ℂ) + 1) * f ^ k * (h - algebraMap ℂ A (k : ℂ))
  | 0 => by
    simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, map_one, one_mul, map_zero, sub_zero]
    exact eq_add_of_sub_eq' hef
  | k + 1 => by
    have ef1 : e * f = f * e + h := eq_add_of_sub_eq' hef
    have hf1 : h * f = f * (h - algebraMap ℂ A 2) := by
      have := sl2_h_mul_f_pow hhf 1
      simp only [pow_one, Nat.cast_one, mul_one] at this
      rw [this, sub_eq_add_neg, ← map_neg]
    rw [pow_succ f (k + 1), ← mul_assoc, sl2_e_mul_f_pow hhf hef k, add_mul,
      mul_assoc (f ^ (k + 1)) e f, ef1, mul_add, ← mul_assoc (f ^ (k + 1)) f e,
      ← pow_succ, mul_assoc _ _ f, sub_mul, hf1, Algebra.commutes (k : ℂ) f]
    have h1 : algebraMap ℂ A ((k : ℂ) + 1) * f ^ k *
        (f * (h - algebraMap ℂ A 2) - f * algebraMap ℂ A (k : ℂ)) =
        f ^ (k + 1) * (algebraMap ℂ A ((k : ℂ) + 1) * h -
          algebraMap ℂ A (((k : ℂ) + 1) * ((k : ℂ) + 2))) := by
      rw [← mul_sub, Algebra.commutes ((k : ℂ) + 1) (f ^ k), mul_assoc (f ^ k),
        ← mul_assoc (algebraMap ℂ A _), Algebra.commutes ((k : ℂ) + 1) f,
        mul_assoc f, ← mul_assoc (f ^ k) f, ← pow_succ, sub_sub, ← map_add,
        mul_sub, ← map_mul]
      congr 3; ring
    rw [h1, add_assoc, ← mul_add (f ^ (k + 1)),
      Algebra.commutes (((k + 1 : ℕ) : ℂ) + 1) (f ^ (k + 1)), mul_assoc]
    congr 2
    rw [mul_sub, ← map_mul]
    have e1 : h + (algebraMap ℂ A ((k : ℂ) + 1) * h -
        algebraMap ℂ A (((k : ℂ) + 1) * ((k : ℂ) + 2))) =
        algebraMap ℂ A (((k : ℂ) + 1) + 1) * h -
          algebraMap ℂ A (((k : ℂ) + 1) * ((k : ℂ) + 2)) := by
      simp only [map_add, map_one, add_mul, one_mul]; abel
    have ec1 : (((k : ℂ) + 1) + 1) = ((k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
    have ec2 : ((k : ℂ) + 1) * ((k : ℂ) + 2) = (((k + 1 : ℕ) : ℂ) + 1) * ((k + 1 : ℕ) : ℂ) := by
      push_cast; ring
    rw [e1, ec1, ec2, map_mul]

lemma sl2_h_mul_e_pow {A : Type u} [Ring A] [Algebra ℂ A] {h e : A}
    (hhe : h * e - e * h = algebraMap ℂ A 2 * e) (k : ℕ) :
    h * e ^ k = e ^ k * (h + algebraMap ℂ A (2 * (k : ℂ))) := by
  have he1 : h * e = e * (h + algebraMap ℂ A 2) := by
    rw [eq_add_of_sub_eq' hhe, Algebra.commutes (2 : ℂ) e, mul_add]
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : (2 : ℂ) * (k : ℂ) + 2 = 2 * ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, add_mul, he1, Algebra.commutes (2 * (k : ℂ)) e,
      ← mul_add e, add_assoc, ← map_add, add_comm (2 : ℂ), hc, ← mul_assoc, ← pow_succ]

lemma un2_sub_e1_e2_span {M : Type u} [AddCommGroup M] [Module Ug2.{u} M]
    (m : M) (W : Submodule ℂ (ComplexSpace Ug2.{u} M))
    (hm : (⟨m⟩ : ComplexSpace Ug2.{u} M) ∈ W)
    (he1 : ∀ w ∈ W, (⟨e1U.{u} • w.val⟩ : ComplexSpace Ug2.{u} M) ∈ W)
    (he2 : ∀ w ∈ W, (⟨e2U.{u} • w.val⟩ : ComplexSpace Ug2.{u} M) ∈ W) :
    n2Orb m ≤ W := by
  let S : Subalgebra ℂ Un2.{u} :=
    { carrier := { u | ∀ w ∈ W, (⟨ueaSubIncl n2Sub.{u} u • w.val⟩ : ComplexSpace Ug2.{u} M) ∈ W }
      one_mem' := fun w hw => by simpa using hw
      mul_mem' := fun h1 h2 w hw => by rw [map_mul, mul_smul]; exact h1 _ (h2 w hw)
      zero_mem' := fun _ _ => by rw [map_zero, zero_smul]; exact W.zero_mem
      add_mem' := fun h1 h2 w hw => by
        rw [map_add, add_smul]; exact W.add_mem (h1 w hw) (h2 w hw)
      algebraMap_mem' := fun c w hw => by rw [AlgHom.commutes]; exact W.smul_mem c hw }
  have htop : S = ⊤ := uea_top S (fun y => by
    have hy : y = y.1.1.down.ce • (⟨e1G.{u}, e1G_mem_n2.{u}⟩ : n2Sub.{u}) +
        y.1.2.down.ce • (⟨e2G.{u}, e2G_mem_n2.{u}⟩ : n2Sub.{u}) := by
      apply Subtype.ext; refine Prod.ext ?_ ?_
      · obtain ⟨hh, hf⟩ := y.2.1
        apply Sl2U.ext <;> simp [e1G, e2G, eEl, hh, hf, smul_ce, smul_ch, smul_cf,
          mkSl2_ce, mkSl2_ch, mkSl2_cf]
      · obtain ⟨hh, hf⟩ := y.2.2
        apply Sl2U.ext <;> simp [e1G, e2G, eEl, hh, hf, smul_ce, smul_ch, smul_cf,
          mkSl2_ce, mkSl2_ch, mkSl2_cf]
    rw [hy, map_add, map_smul, map_smul]
    refine S.add_mem (S.smul_mem (fun w hw => ?_) _) (S.smul_mem (fun w hw => ?_) _)
    · rw [ueaSubIncl_ι]; exact he1 w hw
    · rw [ueaSubIncl_ι]; exact he2 w hw)
  refine Submodule.span_le.mpr ?_
  rintro y ⟨u, hu⟩
  have huS : u ∈ S := by rw [htop]; trivial
  have h1 := huS ⟨m⟩ hm
  rwa [← hu] at h1

lemma memCatO_O3_of_nilp {M : Type u} [AddCommGroup M] [Module Ug2.{u} M]
    (hnil : ∀ m : M, ∃ R : ℕ, (e1U.{u} ^ R) • m = 0 ∧ (e2U.{u} ^ R) • m = 0) :
    ∀ m : M, FiniteDimensional ℂ ↥(n2Orb m) := by
  intro m
  obtain ⟨R, hR1, hR2⟩ := hnil m
  let gen : Fin R × Fin R → ComplexSpace Ug2.{u} M :=
    fun p => ⟨(e1U.{u} ^ p.1.1 * e2U.{u} ^ p.2.1) • m⟩
  let W : Submodule ℂ (ComplexSpace Ug2.{u} M) := Submodule.span ℂ (Set.range gen)
  have _ : FiniteDimensional ℂ ↥W := FiniteDimensional.span_of_finite ℂ (Set.finite_range gen)
  have hle : n2Orb m ≤ W := by
    by_cases hR0 : R = 0
    · subst hR0; simp only [pow_zero, one_smul] at hR1
      refine un2_sub_e1_e2_span m W (by rw [hR1]; exact W.zero_mem)
        (fun w hw => span_induction (fun _ ⟨p, _⟩ => Fin.elim0 p.1)
          (by change ⟨e1U • (0 : M)⟩ ∈ W; rw [smul_zero]; exact W.zero_mem)
          (fun a b _ _ h1 h2 => by
            change ⟨e1U • (a.val + b.val)⟩ ∈ W; rw [smul_add]; exact W.add_mem h1 h2)
          (fun c a _ h1 => by
            change ⟨e1U • (algebraMap ℂ Ug2 c • a.val)⟩ ∈ W
            rw [← mul_smul, ← Algebra.commutes, mul_smul]; exact W.smul_mem c h1) hw)
        (fun w hw => span_induction (fun _ ⟨p, _⟩ => Fin.elim0 p.1)
          (by change ⟨e2U • (0 : M)⟩ ∈ W; rw [smul_zero]; exact W.zero_mem)
          (fun a b _ _ h1 h2 => by
            change ⟨e2U • (a.val + b.val)⟩ ∈ W; rw [smul_add]; exact W.add_mem h1 h2)
          (fun c a _ h1 => by
            change ⟨e2U • (algebraMap ℂ Ug2 c • a.val)⟩ ∈ W
            rw [← mul_smul, ← Algebra.commutes, mul_smul]; exact W.smul_mem c h1) hw)
    · have hm : (⟨m⟩ : ComplexSpace Ug2.{u} M) ∈ W := by
        have h0 : gen (⟨0, Nat.pos_of_ne_zero hR0⟩, ⟨0, Nat.pos_of_ne_zero hR0⟩) = ⟨m⟩ := by
          simp [gen]
        rw [← h0]; exact subset_span ⟨_, rfl⟩
      have he1 : ∀ w ∈ W, (⟨e1U.{u} • w.val⟩ : ComplexSpace Ug2.{u} M) ∈ W := fun w hw =>
        span_induction
          (by
            rintro _ ⟨p, rfl⟩
            show (⟨e1U.{u} • ((e1U.{u} ^ p.1.1 * e2U.{u} ^ p.2.1) • m)⟩ : ComplexSpace Ug2 M) ∈ W
            rw [← mul_smul, ← mul_assoc, ← pow_succ']
            by_cases hlt : p.1.1 + 1 < R
            · exact subset_span ⟨(⟨p.1.1 + 1, hlt⟩, p.2), rfl⟩
            · have heq : p.1.1 + 1 = R := by have := p.1.2; omega
              rw [heq, ((show Commute e1U.{u} e2U.{u} from e1U_comm_e2U).pow_pow
                R p.2.1).eq, mul_smul, hR1, smul_zero]; exact W.zero_mem)
          (by change ⟨e1U • (0 : M)⟩ ∈ W; rw [smul_zero]; exact W.zero_mem)
          (fun a b _ _ h1 h2 => by
            change ⟨e1U • (a.val + b.val)⟩ ∈ W; rw [smul_add]; exact W.add_mem h1 h2)
          (fun c a _ h1 => by
            change ⟨e1U • (algebraMap ℂ Ug2 c • a.val)⟩ ∈ W
            rw [← mul_smul, ← Algebra.commutes, mul_smul]; exact W.smul_mem c h1) hw
      have he2 : ∀ w ∈ W, (⟨e2U.{u} • w.val⟩ : ComplexSpace Ug2.{u} M) ∈ W := fun w hw =>
        span_induction
          (by
            rintro _ ⟨p, rfl⟩
            show (⟨e2U.{u} • ((e1U.{u} ^ p.1.1 * e2U.{u} ^ p.2.1) • m)⟩ : ComplexSpace Ug2 M) ∈ W
            rw [← mul_smul, ← mul_assoc, (Commute.pow_right (show Commute e2U.{u} e1U.{u} from
              e1U_comm_e2U.symm) p.1.1).eq, mul_assoc, ← pow_succ']
            by_cases hlt : p.2.1 + 1 < R
            · exact subset_span ⟨(p.1, ⟨p.2.1 + 1, hlt⟩), rfl⟩
            · have heq : p.2.1 + 1 = R := by have := p.2.2; omega
              rw [heq, mul_smul, hR2, smul_zero]; exact W.zero_mem)
          (by change ⟨e2U • (0 : M)⟩ ∈ W; rw [smul_zero]; exact W.zero_mem)
          (fun a b _ _ h1 h2 => by
            change ⟨e2U • (a.val + b.val)⟩ ∈ W; rw [smul_add]; exact W.add_mem h1 h2)
          (fun c a _ h1 => by
            change ⟨e2U • (algebraMap ℂ Ug2 c • a.val)⟩ ∈ W
            rw [← mul_smul, ← Algebra.commutes, mul_smul]; exact W.smul_mem c h1) hw
      exact un2_sub_e1_e2_span m W hm he1 he2
  exact FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

lemma exists_e_pow_zero_of_propO (M : propO.{u}.FullSubcategory) {μ : ℂ × ℂ} {m : M.obj}
    (hm : IsJE h1U.{u} h2U.{u} μ m) :
    (∃ R : ℕ, (e1U.{u} ^ R) • m = 0) ∧ (∃ R : ℕ, (e2U.{u} ^ R) • m = 0) := by
  have _ : FiniteDimensional ℂ ↥(n2Orb m) := M.2.2.2 m
  let N := Module.finrank ℂ ↥(n2Orb m) + 1
  have heig1 : ∀ r : ℕ, IsJE h1U.{u} h2U.{u} (μ.1 + 2 * (r : ℂ), μ.2) ((e1U.{u} ^ r) • m) := by
    intro r; induction r with
    | zero => simpa using hm
    | succ r ih =>
      rw [pow_succ', mul_smul]
      have h20 : h2U.{u} * e1U.{u} - e1U.{u} * h2U.{u} = algebraMap ℂ Ug2 0 * e1U.{u} := by
        simp [e1U_comm_h2U.symm]
      have hs := isJointEig_shift (δ := (2, 0)) ug2_rels.1 h20 ih
      have he : (μ.1 + 2 * (r : ℂ), μ.2) + ((2 : ℂ), 0) = (μ.1 + 2 * ((r + 1 : ℕ) : ℂ), μ.2) :=
        Prod.ext (by dsimp; push_cast; ring) (add_zero _)
      rwa [he] at hs
  have heig2 : ∀ r : ℕ, IsJE h1U.{u} h2U.{u} (μ.1, μ.2 + 2 * (r : ℂ)) ((e2U.{u} ^ r) • m) := by
    intro r; induction r with
    | zero => simpa using hm
    | succ r ih =>
      rw [pow_succ', mul_smul]
      have h10 : h1U.{u} * e2U.{u} - e2U.{u} * h1U.{u} = algebraMap ℂ Ug2 0 * e2U.{u} := by
        simp [h1U_comm_e2U]
      have hs := isJointEig_shift (δ := (0, 2)) h10 ug2_rels.2.2.2.1 ih
      have he : (μ.1, μ.2 + 2 * (r : ℂ)) + ((0 : ℂ), 2) = (μ.1, μ.2 + 2 * ((r + 1 : ℕ) : ℂ)) :=
        Prod.ext (add_zero _) (by dsimp; push_cast; ring)
      rwa [he] at hs
  have hmem1 : ∀ r : ℕ, (⟨(e1U.{u} ^ r) • m⟩ : ComplexSpace Ug2.{u} M.obj) ∈ n2Orb m :=
    fun r => subset_span
      ⟨(UniversalEnvelopingAlgebra.ι ℂ ⟨e1G.{u}, e1G_mem_n2.{u}⟩) ^ r, by
        rw [map_pow, ueaSubIncl_ι]; rfl⟩
  have hmem2 : ∀ r : ℕ, (⟨(e2U.{u} ^ r) • m⟩ : ComplexSpace Ug2.{u} M.obj) ∈ n2Orb m :=
    fun r => subset_span
      ⟨(UniversalEnvelopingAlgebra.ι ℂ ⟨e2G.{u}, e2G_mem_n2.{u}⟩) ^ r, by
        rw [map_pow, ueaSubIncl_ι]; rfl⟩
  refine ⟨?_, ?_⟩
  · by_contra hall; push Not at hall
    have hli := linIndep_of_distinct_weights (propO_hss M)
      (fun i : Fin N => (μ.1 + 2 * (i.1 : ℂ), μ.2))
      (fun i j h => Fin.ext (Nat.cast_injective (R := ℂ)
        (mul_left_cancel₀ two_ne_zero (add_left_cancel (congrArg Prod.fst h)))))
      (fun i : Fin N => (e1U.{u} ^ i.1) • m) (fun i => heig1 i.1) (fun i => hall i.1)
    have hli' : LinearIndependent ℂ (fun i : Fin N =>
        (⟨⟨(e1U.{u} ^ i.1) • m⟩, hmem1 i.1⟩ : ↥(n2Orb m))) :=
      LinearIndependent.of_comp (n2Orb m).subtype hli
    have hle := hli'.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle; omega
  · by_contra hall; push Not at hall
    have hli := linIndep_of_distinct_weights (propO_hss M)
      (fun i : Fin N => (μ.1, μ.2 + 2 * (i.1 : ℂ)))
      (fun i j h => Fin.ext (Nat.cast_injective (R := ℂ)
        (mul_left_cancel₀ two_ne_zero (add_left_cancel (congrArg Prod.snd h)))))
      (fun i : Fin N => (e2U.{u} ^ i.1) • m) (fun i => heig2 i.1) (fun i => hall i.1)
    have hli' : LinearIndependent ℂ (fun i : Fin N =>
        (⟨⟨(e2U.{u} ^ i.1) • m⟩, hmem2 i.1⟩ : ↥(n2Orb m))) :=
      LinearIndependent.of_comp (n2Orb m).subtype hli
    have hle := hli'.fintype_card_le_finrank
    rw [Fintype.card_fin] at hle; omega

noncomputable def mkInd2 (V : Type u) [AddCommGroup V] [Module Ub2.{u} V]
    (u : Ug2.{u}) (v : V) : InducedModule G2.{u} b2Sub.{u} V :=
  (balancedRelSubmodule G2.{u} b2Sub.{u} V).mkQ (u ⊗ₜ[ℂ] ⟨v⟩)

lemma mkInd2_zero_right {V : Type u} [AddCommGroup V] [Module Ub2.{u} V] (u : Ug2.{u}) :
    mkInd2 V u 0 = 0 := by
  show (balancedRelSubmodule G2 b2Sub V).mkQ (u ⊗ₜ[ℂ] (0 : ComplexSpace Ub2 V)) = 0
  rw [TensorProduct.tmul_zero, map_zero]

lemma mkInd2_smul {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    (u₁ u₂ : Ug2.{u}) (v : V) :
    u₁ • mkInd2 V u₂ v = mkInd2 V (u₁ * u₂) v := by
  show (balancedRelSubmodule G2 b2Sub V).mkQ (u₁ • (u₂ ⊗ₜ[ℂ] ⟨v⟩)) = _
  rw [TensorProduct.smul_tmul']; rfl

lemma mkInd2_add_left {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    (u₁ u₂ : Ug2.{u}) (v : V) :
    mkInd2 V (u₁ + u₂) v = mkInd2 V u₁ v + mkInd2 V u₂ v := by
  rw [mkInd2, TensorProduct.add_tmul, map_add]; rfl

lemma mkInd2_add_right {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    (u : Ug2.{u}) (v₁ v₂ : V) :
    mkInd2 V u (v₁ + v₂) = mkInd2 V u v₁ + mkInd2 V u v₂ := by
  show (balancedRelSubmodule G2 b2Sub V).mkQ
    (u ⊗ₜ[ℂ] ((⟨v₁⟩ : ComplexSpace Ub2 V) + ⟨v₂⟩)) = _
  rw [TensorProduct.tmul_add, map_add]; rfl

lemma mkInd2_csmul {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    (c : ℂ) (u : Ug2.{u}) (v : V) :
    mkInd2 V u (algebraMap ℂ Ub2.{u} c • v) = algebraMap ℂ Ug2.{u} c • mkInd2 V u v := by
  show (balancedRelSubmodule G2 b2Sub V).mkQ (u ⊗ₜ[ℂ] (c • (⟨v⟩ : ComplexSpace Ub2 V))) = _
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
  exact (mkInd2_smul (algebraMap ℂ Ug2 c) u v).symm

lemma mkInd2_balance {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    (u : Ug2.{u}) (r : Ub2.{u}) (v : V) :
    mkInd2 V (u * ueaSubIncl b2Sub.{u} r) v = mkInd2 V u (r • v) := by
  have hr : mkInd2 V u (r • v) = u • mkInd2 V 1 (r • v) := by rw [mkInd2_smul, mul_one]
  rw [← mkInd2_smul, hr, ← sub_eq_zero, ← smul_sub]
  have h0 : mkInd2 V (ueaSubIncl b2Sub.{u} r) v - mkInd2 V 1 (r • v) = 0 := by
    show (balancedRelSubmodule G2 b2Sub V).mkQ _ - (balancedRelSubmodule G2 b2Sub V).mkQ _ = 0
    rw [← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (subset_span ⟨r, v, rfl⟩)
  rw [h0, smul_zero]

noncomputable def indBoxSpan (V : Type u) [AddCommGroup V] [Module Ub2.{u} V] (A B : ℕ) :
    Submodule ℂ (ComplexSpace Ug2.{u} (InducedModule G2.{u} b2Sub.{u} V)) :=
  Submodule.span ℂ
    { z | ∃ (a b : ℕ) (v : V), a ≤ A ∧ b ≤ B ∧
        z.val = mkInd2 V (f1U.{u} ^ a * f2U.{u} ^ b) v }

lemma indBoxSpan_mono {V : Type u} [AddCommGroup V] [Module Ub2.{u} V]
    {A₁ B₁ A₂ B₂ : ℕ} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    indBoxSpan V A₁ B₁ ≤ indBoxSpan V A₂ B₂ :=
  Submodule.span_mono (fun _ ⟨a, b, v, ha, hb, hz⟩ =>
    ⟨a, b, v, le_trans ha hA, le_trans hb hB, hz⟩)

lemma indBoxSpan_b_stable (V : Type u) [AddCommGroup V] [Module Ub2.{u} V] (A B : ℕ) :
    (∀ z ∈ indBoxSpan V A B, (⟨e1U.{u} • z.val⟩ : ComplexSpace Ug2.{u} _) ∈ indBoxSpan V A B) ∧
    (∀ z ∈ indBoxSpan V A B, (⟨h1U.{u} • z.val⟩ : ComplexSpace Ug2.{u} _) ∈ indBoxSpan V A B) ∧
    (∀ z ∈ indBoxSpan V A B, (⟨f1U.{u} • z.val⟩ : ComplexSpace Ug2.{u} _) ∈ indBoxSpan V (A + 1) B) ∧
    (∀ z ∈ indBoxSpan V A B, (⟨e2U.{u} • z.val⟩ : ComplexSpace Ug2.{u} _) ∈ indBoxSpan V A B) ∧
    (∀ z ∈ indBoxSpan V A B, (⟨h2U.{u} • z.val⟩ : ComplexSpace Ug2.{u} _) ∈ indBoxSpan V A B) ∧
    (∀ z ∈ indBoxSpan V A B, (⟨f2U.{u} • z.val⟩ : ComplexSpace Ug2.{u} _) ∈ indBoxSpan V A (B + 1)) := by
  have hlift : ∀ (u : Ug2.{u}) (A' B' : ℕ),
      (∀ (a b : ℕ) (v : V), a ≤ A → b ≤ B →
        (⟨mkInd2 V (u * (f1U.{u} ^ a * f2U.{u} ^ b)) v⟩ : ComplexSpace Ug2 _) ∈
          indBoxSpan V A' B') →
      ∀ z ∈ indBoxSpan V A B, (⟨u • z.val⟩ : ComplexSpace Ug2 _) ∈ indBoxSpan V A' B' :=
    fun u A' B' hgen z hz => span_induction
      (p := fun w _ => (⟨u • w.val⟩ : ComplexSpace Ug2 (InducedModule G2 b2Sub V)) ∈
        indBoxSpan V A' B')
      (fun y hy0 => by
        obtain ⟨a, b, v, ha, hb, hy⟩ := hy0
        rw [hy, mkInd2_smul]; exact hgen a b v ha hb)
      (by change (⟨u • (0 : InducedModule G2 b2Sub V)⟩ : ComplexSpace Ug2 _) ∈ _; rw [smul_zero]; exact Submodule.zero_mem _)
      (fun x y _ _ h1 h2 => by
        show (⟨u • (x.val + y.val)⟩ : ComplexSpace Ug2 _) ∈ _
        rw [smul_add]; exact Submodule.add_mem _ h1 h2)
      (fun c x _ h1 => by
        show (⟨u • (algebraMap ℂ Ug2 c • x.val)⟩ : ComplexSpace Ug2 _) ∈ _
        rw [← mul_smul, ← Algebra.commutes, mul_smul]; exact Submodule.smul_mem _ c h1) hz
  have he1_eq : e1U.{u} = ueaSubIncl b2Sub e1B.{u} :=
    (ueaSubIncl_ι b2Sub ⟨e1G.{u}, e1G_mem_b2.{u}⟩).symm
  have hh1_eq : h1U.{u} = ueaSubIncl b2Sub h1B.{u} :=
    (ueaSubIncl_ι b2Sub ⟨h1G.{u}, h1G_mem_b2.{u}⟩).symm
  have he2_eq : e2U.{u} = ueaSubIncl b2Sub e2B.{u} :=
    (ueaSubIncl_ι b2Sub ⟨e2G.{u}, e2G_mem_b2.{u}⟩).symm
  have hh2_eq : h2U.{u} = ueaSubIncl b2Sub h2B.{u} :=
    (ueaSubIncl_ι b2Sub ⟨h2G.{u}, h2G_mem_b2.{u}⟩).symm
  have c_e1_f2 : ∀ b, e1U.{u} * f2U.{u} ^ b = f2U.{u} ^ b * e1U.{u} :=
    fun b => (Commute.pow_right (show Commute e1U.{u} f2U.{u} from e1U_comm_f2U) b).eq
  have c_h1_f2 : ∀ b, h1U.{u} * f2U.{u} ^ b = f2U.{u} ^ b * h1U.{u} :=
    fun b => (Commute.pow_right (show Commute h1U.{u} f2U.{u} from h1U_comm_f2U) b).eq
  have c_e2_f1 : ∀ a, e2U.{u} * f1U.{u} ^ a = f1U.{u} ^ a * e2U.{u} :=
    fun a => (Commute.pow_right (show Commute e2U.{u} f1U.{u} from f1U_comm_e2U.symm) a).eq
  have c_h2_f1 : ∀ a, h2U.{u} * f1U.{u} ^ a = f1U.{u} ^ a * h2U.{u} :=
    fun a => (Commute.pow_right (show Commute h2U.{u} f1U.{u} from f1U_comm_h2U.symm) a).eq
  refine ⟨hlift e1U A B ?_, hlift h1U A B ?_, hlift f1U (A + 1) B ?_,
          hlift e2U A B ?_, hlift h2U A B ?_, hlift f2U A (B + 1) ?_⟩
  · intro a b v ha hb
    cases a with
    | zero =>
      rw [pow_zero, one_mul, c_e1_f2, he1_eq, mkInd2_balance]
      exact subset_span ⟨0, b, e1B • v, ha, hb, by simp⟩
    | succ k =>
      rw [← mul_assoc, sl2_e_mul_f_pow ug2_rels.2.1 ug2_rels.2.2.1 k, add_mul,
        mul_assoc (f1U ^ (k + 1)) e1U, c_e1_f2, ← mul_assoc, he1_eq,
        mkInd2_add_left, mkInd2_balance]
      refine Submodule.add_mem _ (subset_span ⟨k + 1, b, e1B • v, ha, hb, rfl⟩) ?_
      have hr : h1U.{u} - algebraMap ℂ Ug2 (k : ℂ) =
          ueaSubIncl b2Sub (h1B.{u} - algebraMap ℂ Ub2 (k : ℂ)) := by
        rw [map_sub, AlgHom.commutes, ← hh1_eq]
      have hcf : (h1U.{u} - algebraMap ℂ Ug2 (k : ℂ)) * f2U.{u} ^ b =
          f2U.{u} ^ b * (h1U.{u} - algebraMap ℂ Ug2 (k : ℂ)) := by
        rw [sub_mul, c_h1_f2, Algebra.commutes, mul_sub]
      have hassoc1 : algebraMap ℂ Ug2 ((k : ℂ) + 1) * f1U.{u} ^ k *
            (h1U - algebraMap ℂ Ug2 (k : ℂ)) * f2U.{u} ^ b =
            (algebraMap ℂ Ug2 ((k : ℂ) + 1) * (f1U.{u} ^ k * f2U.{u} ^ b)) *
            (h1U - algebraMap ℂ Ug2 (k : ℂ)) := by
        rw [mul_assoc (algebraMap ℂ Ug2 _ * f1U ^ k), hcf]; simp [mul_assoc]
      show (⟨mkInd2 V _ v⟩ : ComplexSpace Ug2 _) ∈ _
      rw [hassoc1, hr, mkInd2_balance, ← mkInd2_smul]
      exact Submodule.smul_mem (indBoxSpan V A B) ((k : ℂ) + 1)
        (subset_span ⟨k, b, _, by omega, hb, rfl⟩)
  · intro a b v ha hb
    have hr : h1U.{u} + algebraMap ℂ Ug2 (-2 * (a : ℂ)) =
        ueaSubIncl b2Sub (h1B.{u} + algebraMap ℂ Ub2 (-2 * (a : ℂ))) := by
      rw [map_add, AlgHom.commutes, ← hh1_eq]
    have hcf : (h1U.{u} + algebraMap ℂ Ug2 (-2 * (a : ℂ))) * f2U.{u} ^ b =
        f2U.{u} ^ b * (h1U.{u} + algebraMap ℂ Ug2 (-2 * (a : ℂ))) := by
      rw [add_mul, c_h1_f2, Algebra.commutes, mul_add]
    rw [← mul_assoc, sl2_h_mul_f_pow ug2_rels.2.1 a, mul_assoc, hcf, ← mul_assoc, hr,
      mkInd2_balance]
    exact subset_span ⟨a, b, _, ha, hb, rfl⟩
  · intro a b v ha hb
    rw [← mul_assoc, ← pow_succ']
    exact subset_span ⟨a + 1, b, v, by omega, hb, rfl⟩
  · intro a b v ha hb
    rw [← mul_assoc, c_e2_f1, mul_assoc]
    cases b with
    | zero =>
      rw [pow_zero, mul_one, he2_eq, mkInd2_balance]
      exact subset_span ⟨a, 0, e2B • v, ha, hb, by simp⟩
    | succ k =>
      rw [sl2_e_mul_f_pow ug2_rels.2.2.2.2.1 ug2_rels.2.2.2.2.2 k, mul_add,
        ← mul_assoc, he2_eq, mkInd2_add_left, mkInd2_balance]
      refine Submodule.add_mem _ (subset_span ⟨a, k + 1, e2B • v, ha, hb, rfl⟩) ?_
      have hr : h2U.{u} - algebraMap ℂ Ug2 (k : ℂ) =
          ueaSubIncl b2Sub (h2B.{u} - algebraMap ℂ Ub2 (k : ℂ)) := by
        rw [map_sub, AlgHom.commutes, ← hh2_eq]
      have hassoc2 : f1U.{u} ^ a * (algebraMap ℂ Ug2 ((k : ℂ) + 1) * f2U.{u} ^ k *
            (h2U - algebraMap ℂ Ug2 (k : ℂ))) =
            (algebraMap ℂ Ug2 ((k : ℂ) + 1) * (f1U.{u} ^ a * f2U.{u} ^ k)) *
            (h2U - algebraMap ℂ Ug2 (k : ℂ)) := by
        rw [← mul_assoc (f1U ^ a), ← mul_assoc (f1U ^ a),
          ← Algebra.commutes ((k : ℂ) + 1) (f1U ^ a)]; simp [mul_assoc]
      show (⟨mkInd2 V _ v⟩ : ComplexSpace Ug2 _) ∈ _
      rw [hassoc2, hr, mkInd2_balance, ← mkInd2_smul]
      exact Submodule.smul_mem (indBoxSpan V A B) ((k : ℂ) + 1)
        (subset_span ⟨a, k, _, ha, by omega, rfl⟩)
  · intro a b v ha hb
    have hr : h2U.{u} + algebraMap ℂ Ug2 (-2 * (b : ℂ)) =
        ueaSubIncl b2Sub (h2B.{u} + algebraMap ℂ Ub2 (-2 * (b : ℂ))) := by
      rw [map_add, AlgHom.commutes, ← hh2_eq]
    rw [← mul_assoc, c_h2_f1, mul_assoc, sl2_h_mul_f_pow ug2_rels.2.2.2.2.1 b,
      ← mul_assoc, hr, mkInd2_balance]
    exact subset_span ⟨a, b, _, ha, hb, rfl⟩
  · intro a b v ha hb
    rw [← mul_assoc, (Commute.pow_right (show Commute f2U.{u} f1U.{u} from
      f1U_comm_f2U.symm) a).eq, mul_assoc, ← pow_succ']
    exact subset_span ⟨a, b + 1, v, ha, by omega, rfl⟩

lemma indBoxSpan_exhaust (V : Type u) [AddCommGroup V] [Module Ub2.{u} V]
    (m : InducedModule G2.{u} b2Sub.{u} V) :
    ∃ A B : ℕ, (⟨m⟩ : ComplexSpace Ug2.{u} _) ∈ indBoxSpan V A B := by
  let S : Subalgebra ℂ Ug2.{u} :=
    { carrier := { u | ∀ (A B : ℕ) (z : ComplexSpace Ug2 _), z ∈ indBoxSpan V A B →
          ∃ A' B' : ℕ, (⟨u • z.val⟩ : ComplexSpace Ug2 _) ∈ indBoxSpan V A' B' }
      one_mem' := fun A B z hz => ⟨A, B, by simpa using hz⟩
      mul_mem' := fun h1 h2 A B z hz => by
        obtain ⟨A₁, B₁, hz₁⟩ := h2 A B z hz
        obtain ⟨A₂, B₂, hz₂⟩ := h1 A₁ B₁ _ hz₁
        exact ⟨A₂, B₂, by rwa [mul_smul]⟩
      zero_mem' := fun _ _ _ _ => ⟨0, 0, by
        rw [zero_smul]; exact Submodule.zero_mem (indBoxSpan V 0 0)⟩
      add_mem' := fun h1 h2 A B z hz => by
        obtain ⟨A₁, B₁, hz₁⟩ := h1 A B z hz
        obtain ⟨A₂, B₂, hz₂⟩ := h2 A B z hz
        refine ⟨max A₁ A₂, max B₁ B₂, ?_⟩
        rw [add_smul]
        exact Submodule.add_mem _
          (indBoxSpan_mono (le_max_left _ _) (le_max_left _ _) hz₁)
          (indBoxSpan_mono (le_max_right _ _) (le_max_right _ _) hz₂)
      algebraMap_mem' := fun c A B z hz => ⟨A, B, Submodule.smul_mem _ c hz⟩ }
  have htop : S = ⊤ := uea_top S (fun g => by
    rw [g2_decomp g]; simp only [map_add, map_smul]
    refine S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem (fun A B z hz => ⟨A, B, (indBoxSpan_b_stable V A B).1 z hz⟩) _)
      (S.smul_mem (fun A B z hz => ⟨A, B, (indBoxSpan_b_stable V A B).2.1 z hz⟩) _))
      (S.smul_mem (fun A B z hz => ⟨A + 1, B, (indBoxSpan_b_stable V A B).2.2.1 z hz⟩) _))
      (S.smul_mem (fun A B z hz => ⟨A, B, (indBoxSpan_b_stable V A B).2.2.2.1 z hz⟩) _))
      (S.smul_mem (fun A B z hz => ⟨A, B, (indBoxSpan_b_stable V A B).2.2.2.2.1 z hz⟩) _))
      (S.smul_mem (fun A B z hz => ⟨A, B + 1, (indBoxSpan_b_stable V A B).2.2.2.2.2 z hz⟩) _))
  obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ m
  refine TensorProduct.induction_on t ⟨0, 0, Submodule.zero_mem _⟩ (fun u ⟨v⟩ => ?_)
    (fun _ _ ⟨A₁, B₁, h₁⟩ ⟨A₂, B₂, h₂⟩ => ⟨max A₁ A₂, max B₁ B₂, by
      rw [map_add]
      exact Submodule.add_mem _
        (indBoxSpan_mono (le_max_left _ _) (le_max_left _ _) h₁)
        (indBoxSpan_mono (le_max_right _ _) (le_max_right _ _) h₂)⟩)
  have hu : u ∈ S := by rw [htop]; trivial
  have h0 : (⟨mkInd2 V 1 v⟩ : ComplexSpace Ug2 _) ∈ indBoxSpan V 0 0 :=
    subset_span ⟨0, 0, v, le_rfl, le_rfl, by simp⟩
  obtain ⟨A, B, hAB⟩ := hu 0 0 _ h0
  rw [mkInd2_smul, mul_one] at hAB; exact ⟨A, B, hAB⟩

lemma hInd2 (V : CatCB G2.{u} hhb2) :
    MemCatO G2.{u} h2Sub.{u} n2Sub.{u} (InducedModule G2.{u} b2Sub.{u} V.obj) := by
  obtain ⟨hfd, hss⟩ := (memCatCB_h2_iff V.obj).mp V.2
  have _ : FiniteDimensional ℂ (ComplexSpace Ub2.{u} V.obj) := hfd
  obtain ⟨sV, hsV⟩ := Module.Finite.fg_top (R := ℂ) (M := ComplexSpace Ub2.{u} V.obj)

  have hO1 : Module.Finite Ug2.{u} (InducedModule G2.{u} b2Sub.{u} V.obj) := by
    classical
    refine (@Module.finite_def Ug2.{u} (InducedModule G2.{u} b2Sub.{u} V.obj) _ _ _).mpr
      ⟨sV.image (fun w => mkInd2 V.obj 1 w.val), eq_top_iff.mpr (fun m _ => ?_)⟩
    let W : Submodule Ug2.{u} (InducedModule G2.{u} b2Sub.{u} V.obj) :=
      Submodule.span Ug2.{u} (↑(sV.image (fun w => mkInd2 V.obj 1 w.val)) : Set _)
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ m
    refine TensorProduct.induction_on t W.zero_mem (fun u w => ?_)
      (fun _ _ h1 h2 => by rw [map_add]; exact W.add_mem h1 h2)
    have hw : w ∈ Submodule.span ℂ (↑sV : Set (ComplexSpace Ub2.{u} V.obj)) := by
      rw [hsV]; trivial
    refine span_induction (p := fun w _ => mkInd2 V.obj u w.val ∈ W)
      (fun b hb => by
        have : mkInd2 V.obj u b.val = u • mkInd2 V.obj 1 b.val := by
          rw [mkInd2_smul, mul_one]
        rw [this]; exact W.smul_mem u (subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ hb))))
      (by show mkInd2 V.obj u 0 ∈ W; rw [mkInd2_zero_right]; exact W.zero_mem)
      (fun a b _ _ h1 h2 => by
        change mkInd2 V.obj u (a.val + b.val) ∈ W
        rw [mkInd2_add_right]; exact W.add_mem h1 h2)
      (fun c a _ h1 => by
        change mkInd2 V.obj u (algebraMap ℂ Ub2 c • a.val) ∈ W
        rw [mkInd2_csmul]; exact W.smul_mem _ h1) hw

  have hO2 : IsJSS h1U.{u} h2U.{u} (InducedModule G2.{u} b2Sub.{u} V.obj) := by
    have heig : ∀ (a b : ℕ) (μ : ℂ × ℂ) (w : V.obj), IsJE h1B.{u} h2B.{u} μ w →
        IsJE h1U.{u} h2U.{u} (μ.1 - 2 * (a : ℂ), μ.2 - 2 * (b : ℂ))
          (mkInd2 V.obj (f1U.{u} ^ a * f2U.{u} ^ b) w) := by
      intro a b μ w hw
      have hh1_eq : h1U.{u} = ueaSubIncl b2Sub h1B.{u} := (ueaSubIncl_ι b2Sub ⟨h1G.{u}, h1G_mem_b2.{u}⟩).symm
      have hh2_eq : h2U.{u} = ueaSubIncl b2Sub h2B.{u} := (ueaSubIncl_ι b2Sub ⟨h2G.{u}, h2G_mem_b2.{u}⟩).symm
      refine ⟨?_, ?_⟩
      · rw [mkInd2_smul, ← mul_assoc, sl2_h_mul_f_pow ug2_rels.2.1 a, mul_assoc,
          add_mul, (Commute.pow_right (show Commute h1U.{u} f2U.{u} from h1U_comm_f2U) b).eq,
          Algebra.commutes, ← mul_add, ← mul_assoc, hh1_eq,
          (by rw [map_add, AlgHom.commutes] :
            ueaSubIncl b2Sub h1B.{u} + algebraMap ℂ Ug2 (-2 * (a : ℂ)) =
            ueaSubIncl b2Sub (h1B.{u} + algebraMap ℂ Ub2 (-2 * (a : ℂ)))),
          mkInd2_balance, add_smul, hw.1, ← add_smul, ← map_add, mkInd2_csmul]
        congr 2; ring
      · rw [mkInd2_smul, ← mul_assoc,
          (Commute.pow_right (show Commute h2U.{u} f1U.{u} from f1U_comm_h2U.symm) a).eq,
          mul_assoc, sl2_h_mul_f_pow ug2_rels.2.2.2.2.1 b, ← mul_assoc, hh2_eq,
          (by rw [map_add, AlgHom.commutes] :
            ueaSubIncl b2Sub h2B.{u} + algebraMap ℂ Ug2 (-2 * (b : ℂ)) =
            ueaSubIncl b2Sub (h2B.{u} + algebraMap ℂ Ub2 (-2 * (b : ℂ)))),
          mkInd2_balance, add_smul, hw.2, ← add_smul, ← map_add, mkInd2_csmul]
        congr 2; ring
    refine isJointSemisimple_of_span
      { m | ∃ (a b : ℕ) (μ : ℂ × ℂ) (w : V.obj), IsJE h1B.{u} h2B.{u} μ w ∧
          m = mkInd2 V.obj (f1U.{u} ^ a * f2U.{u} ^ b) w }
      (fun _ ⟨a, b, μ, w, hw, hm⟩ => ⟨_, hm ▸ heig a b μ w hw⟩)
      (eq_top_iff.mpr (fun ⟨m⟩ _ => ?_))
    obtain ⟨A, B, hAB⟩ := indBoxSpan_exhaust V.obj m
    refine span_induction (fun z ⟨a, b, v, _, _, hz⟩ => ?_)
      (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
      (fun c _ _ => Submodule.smul_mem _ c) hAB
    obtain ⟨S, f, hf, hSf⟩ := hss v
    have hsum : z = S.sum (fun μ => (⟨mkInd2 V.obj (f1U ^ a * f2U ^ b) (f μ)⟩ :
        ComplexSpace Ug2 _)) := by
      apply cs_ext; rw [hz, ← hSf]
      classical
      have hT : ∀ T : Finset (ℂ × ℂ), mkInd2 V.obj (f1U ^ a * f2U ^ b) (T.sum f) =
          (T.sum (fun μ => (⟨mkInd2 V.obj (f1U ^ a * f2U ^ b) (f μ)⟩ : ComplexSpace Ug2 _))).val :=
        fun T => Finset.induction_on T (mkInd2_zero_right _) (fun μ s hμ ih => by
          rw [Finset.sum_insert hμ, Finset.sum_insert hμ, mkInd2_add_right]
          exact congrArg (mkInd2 V.obj (f1U ^ a * f2U ^ b) (f μ) + ·) ih)
      exact hT S
    rw [hsum]; exact Submodule.sum_mem _ (fun μ hμ =>
      subset_span ⟨a, b, μ, f μ, hf μ hμ, rfl⟩)

  have hO3 : ∀ m : InducedModule G2.{u} b2Sub.{u} V.obj,
      FiniteDimensional ℂ ↥(n2Orb m) := by
    intro m
    obtain ⟨A, B, hAB⟩ := indBoxSpan_exhaust V.obj m
    have hst := indBoxSpan_b_stable V.obj A B
    have hle : n2Orb m ≤ indBoxSpan V.obj A B :=
      un2_sub_e1_e2_span m (indBoxSpan V.obj A B) hAB hst.1 hst.2.2.2.1
    classical
    let genFn : Fin (A + 1) × Fin (B + 1) × ↥sV →
        ComplexSpace Ug2.{u} (InducedModule G2.{u} b2Sub.{u} V.obj) :=
      fun t => ⟨mkInd2 V.obj (f1U ^ t.1.1 * f2U ^ t.2.1.1) t.2.2.1.val⟩
    let Gsp := Submodule.span ℂ (Set.range genFn)
    have hsub : indBoxSpan V.obj A B ≤ Gsp := Submodule.span_le.mpr (by
      rintro z ⟨a, b, v, ha, hb, hz⟩
      have hv : (⟨v⟩ : ComplexSpace Ub2 V.obj) ∈ Submodule.span ℂ (↑sV : Set _) := by
        rw [hsV]; trivial
      have hmem : (⟨mkInd2 V.obj (f1U ^ a * f2U ^ b) v⟩ : ComplexSpace Ug2 _) ∈ Gsp :=
        span_induction
          (p := fun w _ => (⟨mkInd2 V.obj (f1U ^ a * f2U ^ b) w.val⟩ : ComplexSpace Ug2 _) ∈ Gsp)
          (fun w hw => subset_span
            ⟨(⟨a, by omega⟩, ⟨b, by omega⟩, ⟨w, hw⟩), rfl⟩)
          (by show (⟨mkInd2 V.obj _ 0⟩ : ComplexSpace Ug2 _) ∈ Gsp
              rw [mkInd2_zero_right]; exact Gsp.zero_mem)
          (fun x y _ _ h1 h2 => by
            show (⟨mkInd2 V.obj _ (x.val + y.val)⟩ : ComplexSpace Ug2 _) ∈ Gsp
            rw [mkInd2_add_right]; exact Gsp.add_mem h1 h2)
          (fun c x _ h1 => by
            show (⟨mkInd2 V.obj _ (algebraMap ℂ Ub2 c • x.val)⟩ : ComplexSpace Ug2 _) ∈ Gsp
            rw [mkInd2_csmul]; exact Gsp.smul_mem c h1) hv
      rwa [show z = ⟨mkInd2 V.obj (f1U ^ a * f2U ^ b) v⟩ from cs_ext hz])
    have _ : FiniteDimensional ℂ ↥Gsp :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range genFn)
    exact FiniteDimensional.of_injective (Submodule.inclusion (le_trans hle hsub))
      (Submodule.inclusion_injective _)
  exact ⟨hO1, (catO_O2_iff _).mpr hO2, hO3⟩

structure IsSl2Triple {W : Type*} [AddCommGroup W] [Module ℂ W]
    (E H F : Module.End ℂ W) : Prop where
  he : H * E - E * H = (2 : ℂ) • E
  hf : H * F - F * H = (-2 : ℂ) • F
  ef : E * F - F * E = H

noncomputable def fstFinsuppEnd {α β : Type} (T : Module.End ℂ (α →₀ ℂ)) :
    Module.End ℂ (α × β →₀ ℂ) :=
  Finsupp.lsum ℂ (fun p : α × β =>
    { toFun := fun c => c • (T (single p.1 1)).mapDomain (fun a' => (a', p.2))
      map_add' := fun c d => add_smul c d _
      map_smul' := fun c d => by dsimp; rw [mul_smul] })

noncomputable def sndFinsuppEnd {α β : Type} (T : Module.End ℂ (β →₀ ℂ)) :
    Module.End ℂ (α × β →₀ ℂ) :=
  Finsupp.lsum ℂ (fun p : α × β =>
    { toFun := fun c => c • (T (single p.2 1)).mapDomain (fun b' => (p.1, b'))
      map_add' := fun c d => add_smul c d _
      map_smul' := fun c d => by dsimp; rw [mul_smul] })

lemma fstFE_s {α β : Type} (T : Module.End ℂ (α →₀ ℂ)) (a : α) (b : β) (c : ℂ) :
    fstFinsuppEnd T (single (a, b) c) =
      (T (single a c)).mapDomain (fun a' => (a', b)) := by
  have h1 : single a c = c • single a (1 : ℂ) := by simp
  rw [fstFinsuppEnd, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, h1, map_smul,
    mapDomain_smul]

lemma sndFE_s {α β : Type} (T : Module.End ℂ (β →₀ ℂ)) (a : α) (b : β) (c : ℂ) :
    sndFinsuppEnd T (single (a, b) c) =
      (T (single b c)).mapDomain (fun b' => (a, b')) := by
  have h1 : single b c = c • single b (1 : ℂ) := by simp
  rw [sndFinsuppEnd, Finsupp.lsum_single, LinearMap.coe_mk, AddHom.coe_mk, h1, map_smul,
    mapDomain_smul]

lemma fstFinsuppEnd_mapDomain {α β : Type} (T : Module.End ℂ (α →₀ ℂ)) (v : α →₀ ℂ) (b : β) :
    fstFinsuppEnd T (v.mapDomain (fun a => (a, b))) =
      (T v).mapDomain (fun a => (a, b)) := by
  refine Finsupp.induction_linear v (by simp)
    (fun x y hx hy => by simp [mapDomain_add, hx, hy])
    (fun a c => by rw [mapDomain_single, fstFE_s])

lemma sndFinsuppEnd_mapDomain {α β : Type} (T : Module.End ℂ (β →₀ ℂ)) (a : α) (v : β →₀ ℂ) :
    sndFinsuppEnd T (v.mapDomain (fun b => (a, b))) =
      (T v).mapDomain (fun b => (a, b)) := by
  refine Finsupp.induction_linear v (by simp)
    (fun x y hx hy => by simp [mapDomain_add, hx, hy])
    (fun b c => by rw [mapDomain_single, sndFE_s])

lemma fstFinsuppEnd_mul {α β : Type} (S T : Module.End ℂ (α →₀ ℂ)) :
    fstFinsuppEnd (β := β) (S * T) = fstFinsuppEnd S * fstFinsuppEnd T :=
  Finsupp.lhom_ext (fun ⟨a, b⟩ c => by
    simp [Module.End.mul_apply, fstFE_s, fstFinsuppEnd_mapDomain])

lemma sndFinsuppEnd_mul {α β : Type} (S T : Module.End ℂ (β →₀ ℂ)) :
    sndFinsuppEnd (α := α) (S * T) = sndFinsuppEnd S * sndFinsuppEnd T :=
  Finsupp.lhom_ext (fun ⟨a, b⟩ c => by
    simp [Module.End.mul_apply, sndFE_s, sndFinsuppEnd_mapDomain])

lemma fst_snd_finsuppEnd_comm {α β : Type}
    (T₁ : Module.End ℂ (α →₀ ℂ)) (T₂ : Module.End ℂ (β →₀ ℂ)) :
    fstFinsuppEnd T₁ * sndFinsuppEnd T₂ = sndFinsuppEnd T₂ * fstFinsuppEnd T₁ :=
  Finsupp.lhom_ext (fun ⟨a, b⟩ c => by
    simp only [Module.End.mul_apply, fstFE_s, sndFE_s]
    have h1 : single a c = c • single a (1 : ℂ) := by simp
    have h2 : single b c = c • single b (1 : ℂ) := by simp
    rw [h1, h2, map_smul, map_smul, mapDomain_smul, mapDomain_smul,
      map_smul, map_smul]; congr 1
    set u := T₁ (single a 1)
    set w := T₂ (single b 1)
    have step : ∀ (x : α →₀ ℂ) (y : β →₀ ℂ),
        fstFinsuppEnd T₁ (y.mapDomain (fun b' => (a, b'))) =
          y.sum (fun b' d => d • u.mapDomain (fun a' => (a', b'))) ∧
        sndFinsuppEnd T₂ (x.mapDomain (fun a' => (a', b))) =
          x.sum (fun a' d => d • w.mapDomain (fun b' => (a', b'))) := fun x y =>
      ⟨Finsupp.induction_linear y (by simp)
          (fun y₁ y₂ e₁ e₂ => by
            have hs := Finsupp.sum_add_index' (f := y₁) (g := y₂)
              (h := fun b'' (r : ℂ) => r • u.mapDomain (fun a' => (a', b'')))
              (fun _ => zero_smul ℂ _) (fun _ c₁ c₂ => add_smul c₁ c₂ _)
            rw [mapDomain_add, map_add, e₁, e₂, hs])
          (fun b' d => by
            have hs := Finsupp.sum_single_index (a := b') (b := d)
              (h := fun b'' (r : ℂ) => r • u.mapDomain (fun a' => (a', b''))) (zero_smul ℂ _)
            rw [mapDomain_single, fstFE_s,
              (by simp : single a d = d • single a 1), map_smul,
              mapDomain_smul, hs]),
       Finsupp.induction_linear x (by simp)
          (fun x₁ x₂ e₁ e₂ => by
            have hs := Finsupp.sum_add_index' (f := x₁) (g := x₂)
              (h := fun a'' (r : ℂ) => r • w.mapDomain (fun b' => (a'', b')))
              (fun _ => zero_smul ℂ _) (fun _ c₁ c₂ => add_smul c₁ c₂ _)
            rw [mapDomain_add, map_add, e₁, e₂, hs])
          (fun a' d => by
            have hs := Finsupp.sum_single_index (a := a') (b := d)
              (h := fun a'' (r : ℂ) => r • w.mapDomain (fun b' => (a'', b'))) (zero_smul ℂ _)
            rw [mapDomain_single, sndFE_s,
              (by simp : single b d = d • single b 1), map_smul,
              mapDomain_smul, hs])⟩
    classical
    rw [(step u w).1, (step u w).2]
    ext ⟨a', b'⟩
    have hfa : ∀ {ι : Type} (z : ι →₀ ℂ) (g : ι → α × β →₀ ℂ),
        (z.sum (fun i r => r • g i)) (a', b') = z.support.sum (fun i => z i * (g i) (a', b')) :=
      fun z g => by rw [Finsupp.sum, Finsupp.finsetSum_apply]; rfl
    rw [hfa, hfa]
    have ha' : ∀ b'' : β, (u.mapDomain (fun x => (x, b''))) (a', b') =
        if b'' = b' then u a' else 0 := fun b'' => by
      by_cases h : b'' = b'
      · rw [if_pos h, h]
        exact Finsupp.mapDomain_apply (fun (_ _ : α) e => congrArg Prod.fst e) u a'
      · rw [if_neg h]
        exact Finsupp.mapDomain_of_notMem_range u (a', b')
          (by rintro ⟨x, e⟩; exact h (congrArg Prod.snd e))
    have hb' : ∀ a'' : α, (w.mapDomain (fun y => (a'', y))) (a', b') =
        if a'' = a' then w b' else 0 := fun a'' => by
      by_cases h : a'' = a'
      · rw [if_pos h, h]
        exact Finsupp.mapDomain_apply (fun (_ _ : β) e => congrArg Prod.snd e) w b'
      · rw [if_neg h]
        exact Finsupp.mapDomain_of_notMem_range w (a', b')
          (by rintro ⟨y, e⟩; exact h (congrArg Prod.fst e))
    simp only [ha', hb', mul_ite, mul_zero]
    have s1 : w.support.sum (fun x => if x = b' then w x * u a' else 0) = w b' * u a' := by
      by_cases h : b' ∈ w.support
      · rw [Finset.sum_eq_single b' (fun _ _ hne => if_neg hne) (fun hc => absurd h hc), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun _ hx => if_neg (fun e => by subst e; exact h hx)),
          Finsupp.notMem_support_iff.mp h, zero_mul]
    have s2 : u.support.sum (fun x => if x = a' then u x * w b' else 0) = u a' * w b' := by
      by_cases h : a' ∈ u.support
      · rw [Finset.sum_eq_single a' (fun _ _ hne => if_neg hne) (fun hc => absurd h hc), if_pos rfl]
      · rw [Finset.sum_eq_zero (fun _ hx => if_neg (fun e => by subst e; exact h hx)),
          Finsupp.notMem_support_iff.mp h, zero_mul]
    rw [s1, s2, mul_comm])

def uliftEnd {W : Type} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W) :
    Module.End ℂ (ULift.{u} W) where
  toFun x := ULift.up (T x.down)
  map_add' x y := ULift.ext _ _ (map_add T x.down y.down)
  map_smul' c x := ULift.ext _ _ (map_smul T c x.down)

noncomputable def prodSl2Rep {α β : Type}
    {E₁ H₁ F₁ : Module.End ℂ (α →₀ ℂ)} (h₁ : IsSl2Triple E₁ H₁ F₁)
    {E₂ H₂ F₂ : Module.End ℂ (β →₀ ℂ)} (h₂ : IsSl2Triple E₂ H₂ F₂) :
    Ug2.{u} →ₐ[ℂ] Module.End ℂ (ULift.{u} (α × β →₀ ℂ)) :=
  let _ : LieRing (Module.End ℂ (ULift.{u} (α × β →₀ ℂ))) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ (ULift.{u} (α × β →₀ ℂ))) := ofAssociativeAlgebra
  let ρ₁ : Sl2U.{u} →ₗ[ℂ] Module.End ℂ (α × β →₀ ℂ) :=
    { toFun := fun x => x.down.ce • fstFinsuppEnd E₁ + x.down.ch • fstFinsuppEnd H₁ +
        x.down.cf • fstFinsuppEnd F₁
      map_add' := fun x y => by
        change (x.down.ce + y.down.ce) • _ + (x.down.ch + y.down.ch) • _ +
          (x.down.cf + y.down.cf) • _ = _; simp only [add_smul]; abel
      map_smul' := fun c x => by
        change (c * x.down.ce) • _ + (c * x.down.ch) • _ + (c * x.down.cf) • _ = c • _
        simp only [mul_smul, smul_add] }
  let ρ₂ : Sl2U.{u} →ₗ[ℂ] Module.End ℂ (α × β →₀ ℂ) :=
    { toFun := fun x => x.down.ce • sndFinsuppEnd E₂ + x.down.ch • sndFinsuppEnd H₂ +
        x.down.cf • sndFinsuppEnd F₂
      map_add' := fun x y => by
        change (x.down.ce + y.down.ce) • _ + (x.down.ch + y.down.ch) • _ +
          (x.down.cf + y.down.cf) • _ = _; simp only [add_smul]; abel
      map_smul' := fun c x => by
        change (c * x.down.ce) • _ + (c * x.down.ch) • _ + (c * x.down.cf) • _ = c • _
        simp only [mul_smul, smul_add] }
  have hfst_sub : ∀ S T : Module.End ℂ (α →₀ ℂ),
      fstFinsuppEnd (β := β) (S - T) = fstFinsuppEnd S - fstFinsuppEnd T :=
    fun S T => Finsupp.lhom_ext (fun ⟨a, b⟩ c => by
      simp [fstFE_s, Finsupp.mapDomain_sub])
  have hfst_sm : ∀ (r : ℂ) (S : Module.End ℂ (α →₀ ℂ)),
      fstFinsuppEnd (β := β) (r • S) = r • fstFinsuppEnd S :=
    fun r S => Finsupp.lhom_ext (fun ⟨a, b⟩ c => by
      simp [fstFE_s, mapDomain_smul])
  have hsnd_sub : ∀ S T : Module.End ℂ (β →₀ ℂ),
      sndFinsuppEnd (α := α) (S - T) = sndFinsuppEnd S - sndFinsuppEnd T :=
    fun S T => Finsupp.lhom_ext (fun ⟨a, b⟩ c => by
      simp [sndFE_s, Finsupp.mapDomain_sub])
  have hsnd_sm : ∀ (r : ℂ) (S : Module.End ℂ (β →₀ ℂ)),
      sndFinsuppEnd (α := α) (r • S) = r • sndFinsuppEnd S :=
    fun r S => Finsupp.lhom_ext (fun ⟨a, b⟩ c => by
      simp [sndFE_s, mapDomain_smul])
  have hlie_triple : ∀ {A B C : Module.End ℂ (α × β →₀ ℂ)},
      B * A - A * B = (2 : ℂ) • A → B * C - C * B = (-2 : ℂ) • C → A * C - C * A = B →
      ∀ x y : Sl2U.{u},
        (⁅x, y⁆.down.ce • A + ⁅x, y⁆.down.ch • B + ⁅x, y⁆.down.cf • C) =
        (x.down.ce • A + x.down.ch • B + x.down.cf • C) *
          (y.down.ce • A + y.down.ch • B + y.down.cf • C) -
        (y.down.ce • A + y.down.ch • B + y.down.cf • C) *
          (x.down.ce • A + x.down.ch • B + x.down.cf • C) := by
    intro A B C hba hbc hac x y
    have ab : A * B = B * A - (2 : ℂ) • A := by
      calc A * B = B * A - (B * A - A * B) := by abel
        _ = B * A - (2 : ℂ) • A := by rw [hba]
    have cb : C * B = B * C + (2 : ℂ) • C := by
      calc C * B = B * C - (B * C - C * B) := by abel
        _ = B * C + (2 : ℂ) • C := by rw [hbc, show (-2 : ℂ) • C = -((2 : ℂ) • C) from neg_smul 2 C]; abel
    have ca : C * A = A * C - B := by
      calc C * A = A * C - (A * C - C * A) := by abel
        _ = A * C - B := by rw [hac]
    rw [lie_ce, lie_ch, lie_cf]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ab, cb, ca, smul_add]
    refine LinearMap.ext (fun v => Finsupp.ext (fun p => ?_))
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hρ₁ : ∀ x y, ρ₁ ⁅x, y⁆ = ρ₁ x * ρ₁ y - ρ₁ y * ρ₁ x :=
    hlie_triple
      (by rw [← fstFinsuppEnd_mul, ← fstFinsuppEnd_mul, ← hfst_sub, h₁.he, hfst_sm])
      (by rw [← fstFinsuppEnd_mul, ← fstFinsuppEnd_mul, ← hfst_sub, h₁.hf, hfst_sm])
      (by rw [← fstFinsuppEnd_mul, ← fstFinsuppEnd_mul, ← hfst_sub, h₁.ef])
  have hρ₂ : ∀ x y, ρ₂ ⁅x, y⁆ = ρ₂ x * ρ₂ y - ρ₂ y * ρ₂ x :=
    hlie_triple
      (by rw [← sndFinsuppEnd_mul, ← sndFinsuppEnd_mul, ← hsnd_sub, h₂.he, hsnd_sm])
      (by rw [← sndFinsuppEnd_mul, ← sndFinsuppEnd_mul, ← hsnd_sub, h₂.hf, hsnd_sm])
      (by rw [← sndFinsuppEnd_mul, ← sndFinsuppEnd_mul, ← hsnd_sub, h₂.ef])
  have hcomm1 : ∀ (S : Module.End ℂ (α →₀ ℂ)) y,
      fstFinsuppEnd S * ρ₂ y = ρ₂ y * fstFinsuppEnd S := fun S y => by
    change fstFinsuppEnd S * (_ + _ + _) = (_ + _ + _) * fstFinsuppEnd S
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, fst_snd_finsuppEnd_comm]
  have hcomm : ∀ x y, ρ₁ x * ρ₂ y = ρ₂ y * ρ₁ x := fun x y => by
    change (_ + _ + _) * ρ₂ y = ρ₂ y * (_ + _ + _)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hcomm1]
  UniversalEnvelopingAlgebra.lift ℂ
    { toFun := fun g : G2.{u} => uliftEnd (ρ₁ g.1 + ρ₂ g.2)
      map_add' := fun g₁ g₂ => LinearMap.ext (fun v => ULift.ext _ _ (by
        show (ρ₁ (g₁.1 + g₂.1) + ρ₂ (g₁.2 + g₂.2)) v.down =
          (ρ₁ g₁.1 + ρ₂ g₁.2) v.down + (ρ₁ g₂.1 + ρ₂ g₂.2) v.down
        rw [map_add, map_add]; simp only [LinearMap.add_apply]; abel))
      map_smul' := fun c g => LinearMap.ext (fun v => ULift.ext _ _ (by
        show (ρ₁ (c • g.1) + ρ₂ (c • g.2)) v.down = c • ((ρ₁ g.1 + ρ₂ g.2) v.down)
        rw [LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul, smul_add]; rfl))
      map_lie' := fun {g₁ g₂} => LinearMap.ext (fun v => ULift.ext _ _ (by
        show (ρ₁ ⁅g₁.1, g₂.1⁆ + ρ₂ ⁅g₁.2, g₂.2⁆) v.down =
          ((ρ₁ g₁.1 + ρ₂ g₁.2) * (ρ₁ g₂.1 + ρ₂ g₂.2) -
           (ρ₁ g₂.1 + ρ₂ g₂.2) * (ρ₁ g₁.1 + ρ₂ g₁.2)) v.down
        have : (ρ₁ g₁.1 + ρ₂ g₁.2) * (ρ₁ g₂.1 + ρ₂ g₂.2) -
            (ρ₁ g₂.1 + ρ₂ g₂.2) * (ρ₁ g₁.1 + ρ₂ g₁.2) =
            (ρ₁ g₁.1 * ρ₁ g₂.1 - ρ₁ g₂.1 * ρ₁ g₁.1) +
            (ρ₂ g₁.2 * ρ₂ g₂.2 - ρ₂ g₂.2 * ρ₂ g₁.2) := by
          simp only [mul_add, add_mul, ← hcomm]; abel
        rw [this, hρ₁, hρ₂])) }

noncomputable def mk1Op {α : Type} (f : α → (α →₀ ℂ)) : Module.End ℂ (α →₀ ℂ) :=
  Finsupp.lsum ℂ (fun a =>
    { toFun := fun c => c • f a
      map_add' := fun c d => add_smul c d (f a)
      map_smul' := fun c d => by dsimp; rw [mul_smul] })

lemma mk1_s {α : Type} (f : α → (α →₀ ℂ)) (a : α) (c : ℂ) :
    mk1Op f (single a c) = c • f a := by
  simp [mk1Op]

noncomputable def vE (μ : ℂ) : Module.End ℂ (ℕ →₀ ℂ) :=
  mk1Op (fun k => if k = 0 then 0 else ((k : ℂ) * (μ + 1 - (k : ℂ))) • single (k - 1) 1)

noncomputable def vH (μ : ℂ) : Module.End ℂ (ℕ →₀ ℂ) :=
  mk1Op (fun k => (μ - 2 * (k : ℂ)) • single k 1)

noncomputable def vF : Module.End ℂ (ℕ →₀ ℂ) :=
  mk1Op (fun k => single (k + 1) 1)

lemma finsupp_end_ext {α : Type} {S T : Module.End ℂ (α →₀ ℂ)}
    (h : ∀ a : α, S (single a 1) = T (single a 1)) : S = T :=
  Finsupp.lhom_ext' (fun a => LinearMap.ext_ring (h a))

lemma verma1_triple (μ : ℂ) : IsSl2Triple (vE μ) (vH μ) vF where
  he := finsupp_end_ext (fun k => by
    cases k with
    | zero => simp [vE, vH, mk1_s]
    | succ k =>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
        vE, vH, mk1_s, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, map_smul, smul_smul, ← sub_smul]
      congr 1; push_cast; ring)
  hf := finsupp_end_ext (fun k => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      vF, vH, mk1_s, one_smul, map_smul, smul_smul, ← sub_smul]
    congr 1; push_cast; ring)
  ef := finsupp_end_ext (fun k => by
    cases k with
    | zero =>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, vE, vF, vH, mk1_s,
        one_smul, Nat.succ_ne_zero, ↓reduceIte, map_zero, sub_zero, Nat.cast_zero]
      congr 1; ring
    | succ k =>
      simp only [LinearMap.sub_apply, Module.End.mul_apply, vE, vF, vH, mk1_s,
        one_smul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_smul, ← sub_smul]
      congr 1; push_cast; ring)

abbrev QIdx : Bool → Type
  | false => ℕ
  | true => ℕ ⊕ ℕ

noncomputable def q1E : (s : Bool) → Module.End ℂ (QIdx s →₀ ℂ)
  | false => vE 1
  | true => mk1Op (fun i => match i with
      | Sum.inl k =>
        if k = 0 then 0 else ((k : ℂ) * (2 - (k : ℂ))) • single (Sum.inl (k - 1)) 1
      | Sum.inr m =>
        single (Sum.inl (m + 1)) 1 +
          if m = 0 then 0 else (-(m : ℂ) * ((m : ℂ) + 2)) • single (Sum.inr (m - 1)) 1)

noncomputable def q1H : (s : Bool) → Module.End ℂ (QIdx s →₀ ℂ)
  | false => vH 1
  | true => mk1Op (fun i => match i with
      | Sum.inl k => (1 - 2 * (k : ℂ)) • single (Sum.inl k) 1
      | Sum.inr m => (-3 - 2 * (m : ℂ)) • single (Sum.inr m) 1)

noncomputable def q1F : (s : Bool) → Module.End ℂ (QIdx s →₀ ℂ)
  | false => vF
  | true => mk1Op (fun i => match i with
      | Sum.inl k => single (Sum.inl (k + 1)) 1
      | Sum.inr m => single (Sum.inr (m + 1)) 1)

lemma q1_triple (s : Bool) : IsSl2Triple (q1E s) (q1H s) (q1F s) := by
  cases s with
  | false => exact verma1_triple 1
  | true =>
    refine ⟨finsupp_end_ext (fun (i : ℕ ⊕ ℕ) => ?_),
            finsupp_end_ext (fun (i : ℕ ⊕ ℕ) => ?_),
            finsupp_end_ext (fun (i : ℕ ⊕ ℕ) => ?_)⟩
    all_goals
      have ms : ∀ (f : ℕ ⊕ ℕ → (ℕ ⊕ ℕ →₀ ℂ)) (a : ℕ ⊕ ℕ) (c : ℂ),
          (mk1Op (α := QIdx true) f) (single a c) = c • f a := fun f a c => mk1_s f a c
      dsimp only [q1E, q1H, q1F, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply]
    · rcases i with (_ | k) | (_ | m)
      · simp [ms]
      · simp only [ms, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, map_smul, smul_smul, ← sub_smul]
        congr 1; push_cast; ring
      · simp only [ms, one_smul, ↓reduceIte, add_zero, map_smul, ← sub_smul]
        congr 1; push_cast; ring
      · simp only [ms, one_smul, Nat.succ_ne_zero, ↓reduceIte,
          Nat.add_sub_cancel, map_add, map_smul, smul_add, smul_smul]
        rw [add_sub_add_comm, ← sub_smul, ← sub_smul]
        congr 1 <;> (congr 1; push_cast; ring)
    · rcases i with k | m <;>
      · simp only [ms, one_smul, map_smul, smul_smul, ← sub_smul]
        congr 1; push_cast; ring
    · rcases i with (_ | k) | (_ | m)
      · simp only [ms,
          one_smul, Nat.succ_ne_zero, ↓reduceIte, map_zero, sub_zero, Nat.cast_zero]
        congr 1; ring
      · simp only [ms,
          one_smul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_smul, ← sub_smul]
        congr 1; push_cast; ring
      · simp only [ms,
          one_smul, Nat.succ_ne_zero, ↓reduceIte, add_zero, Nat.cast_zero]
        rw [add_sub_cancel_left]; congr 1; ring
      · simp only [ms,
          one_smul, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, map_add, map_smul]
        rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring

def QMod (s₁ s₂ : Bool) : Type u := ULift.{u} (QIdx s₁ × QIdx s₂ →₀ ℂ)

noncomputable instance (s₁ s₂ : Bool) : AddCommGroup (QMod.{u} s₁ s₂) := ULift.addCommGroup
noncomputable instance instQModC (s₁ s₂ : Bool) : Module ℂ (QMod.{u} s₁ s₂) := ULift.module'

noncomputable instance instQModUg2 (s₁ s₂ : Bool) : Module Ug2.{u} (QMod.{u} s₁ s₂) :=
  Module.compHom (ULift.{u} (QIdx s₁ × QIdx s₂ →₀ ℂ))
    (prodSl2Rep.{u} (q1_triple s₁) (q1_triple s₂)).toRingHom

noncomputable def qSingle {s₁ s₂ : Bool} (i₁ : QIdx s₁) (i₂ : QIdx s₂) (c : ℂ) :
    QMod.{u} s₁ s₂ :=
  ULift.up (single (i₁, i₂) c)

lemma qMod_csmul {s₁ s₂ : Bool} (c : ℂ) (x : QMod.{u} s₁ s₂) :
    algebraMap ℂ Ug2.{u} c • x = ULift.up (c • x.down) := by
  change (prodSl2Rep (q1_triple s₁) (q1_triple s₂)) (algebraMap ℂ Ug2 c) x = _
  rw [AlgHom.commutes]; rfl

lemma qMod_act1 {s₁ s₂ : Bool} (i₁ : QIdx s₁) (i₂ : QIdx s₂) (c : ℂ) :
    e1U.{u} • qSingle.{u} i₁ i₂ c =
      ULift.up ((q1E s₁ (single i₁ c)).mapDomain (fun a => (a, i₂))) ∧
    h1U.{u} • qSingle.{u} i₁ i₂ c =
      ULift.up ((q1H s₁ (single i₁ c)).mapDomain (fun a => (a, i₂))) ∧
    f1U.{u} • qSingle.{u} i₁ i₂ c =
      ULift.up ((q1F s₁ (single i₁ c)).mapDomain (fun a => (a, i₂))) := by
  let _ : LieRing (Module.End ℂ (QMod.{u} s₁ s₂)) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ (QMod.{u} s₁ s₂)) := ofAssociativeAlgebra
  refine ⟨?_, ?_, ?_⟩
  · change (prodSl2Rep (q1_triple s₁) (q1_triple s₂) e1U) (qSingle i₁ i₂ c) = _
    simp [prodSl2Rep, e1U, e1G, eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf,
      uliftEnd, qSingle, fstFE_s]
  · change (prodSl2Rep (q1_triple s₁) (q1_triple s₂) h1U) (qSingle i₁ i₂ c) = _
    simp [prodSl2Rep, h1U, h1G, hEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf,
      uliftEnd, qSingle, fstFE_s]
  · change (prodSl2Rep (q1_triple s₁) (q1_triple s₂) f1U) (qSingle i₁ i₂ c) = _
    simp [prodSl2Rep, f1U, f1G, fEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf,
      uliftEnd, qSingle, fstFE_s]

lemma qMod_act2 {s₁ s₂ : Bool} (i₁ : QIdx s₁) (i₂ : QIdx s₂) (c : ℂ) :
    e2U.{u} • qSingle.{u} i₁ i₂ c =
      ULift.up ((q1E s₂ (single i₂ c)).mapDomain (fun b => (i₁, b))) ∧
    h2U.{u} • qSingle.{u} i₁ i₂ c =
      ULift.up ((q1H s₂ (single i₂ c)).mapDomain (fun b => (i₁, b))) ∧
    f2U.{u} • qSingle.{u} i₁ i₂ c =
      ULift.up ((q1F s₂ (single i₂ c)).mapDomain (fun b => (i₁, b))) := by
  let _ : LieRing (Module.End ℂ (QMod.{u} s₁ s₂)) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ (QMod.{u} s₁ s₂)) := ofAssociativeAlgebra
  refine ⟨?_, ?_, ?_⟩
  · change (prodSl2Rep (q1_triple s₁) (q1_triple s₂) e2U) (qSingle i₁ i₂ c) = _
    simp [prodSl2Rep, e2U, e2G, eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf,
      uliftEnd, qSingle, sndFE_s]
  · change (prodSl2Rep (q1_triple s₁) (q1_triple s₂) h2U) (qSingle i₁ i₂ c) = _
    simp [prodSl2Rep, h2U, h2G, hEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf,
      uliftEnd, qSingle, sndFE_s]
  · change (prodSl2Rep (q1_triple s₁) (q1_triple s₂) f2U) (qSingle i₁ i₂ c) = _
    simp [prodSl2Rep, f2U, f2G, fEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf,
      uliftEnd, qSingle, sndFE_s]

def sWt : Bool → ℂ
  | false => 1
  | true => -3

noncomputable def q1Wt : (s : Bool) → QIdx s → ℂ
  | false, k => 1 - 2 * (k : ℂ)
  | true, Sum.inl k => 1 - 2 * (k : ℂ)
  | true, Sum.inr m => -3 - 2 * (m : ℂ)

def q1Gen : (s : Bool) → QIdx s
  | false => 0
  | true => Sum.inr 0

noncomputable def qGen (s₁ s₂ : Bool) : QMod.{u} s₁ s₂ :=
  qSingle (q1Gen s₁) (q1Gen s₂) 1

noncomputable def q1Op (e f : Ug2.{u}) : (s : Bool) → QIdx s → Ug2.{u}
  | false, k => f ^ k
  | true, Sum.inl k => f ^ k * e ^ 2
  | true, Sum.inr m => f ^ m

lemma q1Op_gen {s₁ s₂ : Bool} (i₁ : QIdx s₁) (i₂ : QIdx s₂) :
    (q1Op e1U.{u} f1U.{u} s₁ i₁ * q1Op e2U.{u} f2U.{u} s₂ i₂) • qGen.{u} s₁ s₂ =
      qSingle.{u} i₁ i₂ 1 := by
  have h2 : ∀ j₂ : QIdx s₂,
      q1Op e2U.{u} f2U.{u} s₂ j₂ • qGen.{u} s₁ s₂ = qSingle (q1Gen s₁) j₂ 1 := by
    have hf : ∀ (s : Bool) (fn : ℕ → QIdx s),
        (∀ k, q1F s (single (fn k) 1) = single (fn (k + 1)) 1) →
        ∀ k, (f2U.{u} ^ k) • qSingle.{u} (s₁ := s₁) (s₂ := s) (q1Gen s₁) (fn 0) 1 =
          qSingle (q1Gen s₁) (fn k) 1 := by
      intro s fn hfn k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, (qMod_act2 _ _ _).2.2, hfn k, mapDomain_single]; rfl
    cases s₂ with
    | false => intro k; exact hf false id (fun _ => by simp [q1F, vF, mk1_s]) k
    | true =>
      rintro (k | m)
      · simp only [q1Op, mul_smul, sq, qGen, q1Gen]
        have he2a : e2U.{u} • qSingle.{u} (s₁ := s₁) (s₂ := true) (q1Gen s₁) (Sum.inr 0) 1 =
            qSingle.{u} (s₁ := s₁) (s₂ := true) (q1Gen s₁) (Sum.inl 1) 1 := by
          rw [(qMod_act2 (s₁ := s₁) (s₂ := true) (q1Gen s₁) (Sum.inr 0) 1).1]
          simp [q1E, mk1_s]; rfl
        have he2b : e2U.{u} • qSingle.{u} (s₁ := s₁) (s₂ := true) (q1Gen s₁) (Sum.inl 1) 1 =
            qSingle.{u} (s₁ := s₁) (s₂ := true) (q1Gen s₁) (Sum.inl 0) 1 := by
          rw [(qMod_act2 (s₁ := s₁) (s₂ := true) (q1Gen s₁) (Sum.inl 1) 1).1]
          apply ULift.ext; dsimp [q1E, qSingle]; rw [mk1_s]; norm_num
        show (f2U ^ k) • (e2U • (e2U • qSingle (s₂ := true) (q1Gen s₁) (Sum.inr 0) 1)) = _
        rw [he2a, he2b]; exact hf true Sum.inl (fun _ => by simp [q1F, mk1_s]) k
      · exact hf true Sum.inr (fun _ => by simp [q1F, mk1_s]) m
  rw [mul_smul, h2 i₂]
  have hf1 : ∀ (s : Bool) (fn : ℕ → QIdx s),
      (∀ k, q1F s (single (fn k) 1) = single (fn (k + 1)) 1) →
      ∀ k, (f1U.{u} ^ k) • qSingle.{u} (s₁ := s) (s₂ := s₂) (fn 0) i₂ 1 =
        qSingle (fn k) i₂ 1 := by
    intro s fn hfn k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, (qMod_act1 _ _ _).2.2, hfn k, mapDomain_single]; rfl
  cases s₁ with
  | false => exact hf1 false id (fun _ => by simp [q1F, vF, mk1_s]) i₁
  | true =>
    rcases i₁ with k | m
    · simp only [q1Op, mul_smul, sq, q1Gen]
      have he1a : e1U.{u} • qSingle.{u} (s₁ := true) (s₂ := s₂) (Sum.inr 0) i₂ 1 =
          qSingle.{u} (s₁ := true) (s₂ := s₂) (Sum.inl 1) i₂ 1 := by
        rw [(qMod_act1 (s₁ := true) (s₂ := s₂) (Sum.inr 0) i₂ 1).1]
        simp [q1E, mk1_s]; rfl
      have he1b : e1U.{u} • qSingle.{u} (s₁ := true) (s₂ := s₂) (Sum.inl 1) i₂ 1 =
          qSingle.{u} (s₁ := true) (s₂ := s₂) (Sum.inl 0) i₂ 1 := by
        rw [(qMod_act1 (s₁ := true) (s₂ := s₂) (Sum.inl 1) i₂ 1).1]
        apply ULift.ext; dsimp [q1E, qSingle]; rw [mk1_s]; norm_num
      show (f1U ^ k) • (e1U • (e1U • qSingle (s₁ := true) (Sum.inr 0) i₂ 1)) = _
      rw [he1a, he1b]; exact hf1 true Sum.inl (fun _ => by simp [q1F, mk1_s]) k
    · exact hf1 true Sum.inr (fun _ => by simp [q1F, mk1_s]) m

lemma qSingle_csmul {s₁ s₂ : Bool} (i₁ : QIdx s₁) (i₂ : QIdx s₂) (c : ℂ) :
    qSingle.{u} i₁ i₂ c = algebraMap ℂ Ug2.{u} c • qSingle.{u} i₁ i₂ 1 := by
  rw [qMod_csmul]; apply ULift.ext; simp [qSingle]

lemma qSingle_isJointEig {s₁ s₂ : Bool} (i₁ : QIdx s₁) (i₂ : QIdx s₂) (c : ℂ) :
    IsJE h1U.{u} h2U.{u} (q1Wt s₁ i₁, q1Wt s₂ i₂) (qSingle.{u} i₁ i₂ c) := by
  have h1 : ∀ (s : Bool) (i : QIdx s), q1H s (single i c) =
      q1Wt s i • single i c := by
    intro s i
    cases s with
    | false =>
      dsimp [q1H, vH, q1Wt]; rw [mk1_s, smul_smul, mul_comm c, ← smul_smul]; simp
    | true =>
      rcases i with k | m <;>
        (dsimp [q1H, q1Wt]; rw [mk1_s, smul_smul, mul_comm c, ← smul_smul]; simp)
  refine ⟨?_, ?_⟩
  · rw [(qMod_act1 i₁ i₂ c).2.1, h1, mapDomain_smul, mapDomain_single, qMod_csmul]
    rfl
  · rw [(qMod_act2 i₁ i₂ c).2.1, h1, mapDomain_smul, mapDomain_single, qMod_csmul]
    rfl

lemma q1E_iter_zero (s : Bool) (i : QIdx s) : ∃ R : ℕ, ((q1E s) ^ R) (single i 1) = 0 := by
  cases s with
  | false =>
    refine ⟨i + 1, ?_⟩
    induction i with
    | zero => simp [q1E, vE, mk1_s]
    | succ k ih =>
      rw [pow_succ, Module.End.mul_apply]
      simp only [q1E, vE, mk1_s, one_smul, Nat.succ_ne_zero, ↓reduceIte, map_smul]
      change _ • ((q1E false ^ (k + 1)) (single k 1)) = 0
      rw [ih, smul_zero]
  | true =>
    have hinl : ∀ k : ℕ, ((q1E true) ^ (k + 1)) (single (Sum.inl k) 1) = 0 := by
      intro k; induction k with
      | zero => simp [q1E, mk1_s]
      | succ k ih =>
        rw [pow_succ, Module.End.mul_apply]
        have h1 : q1E true (single (Sum.inl (k + 1)) 1) =
            (((k + 1 : ℕ) : ℂ) * (2 - ((k + 1 : ℕ) : ℂ))) • single (Sum.inl k) 1 := by
          dsimp [q1E]; rw [mk1_s, one_smul]; simp
        rw [h1, map_smul, ih, smul_zero]
    rcases i with k | m
    · exact ⟨k + 1, hinl k⟩
    · refine ⟨m + 3, ?_⟩
      induction m with
      | zero =>
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Module.End.mul_apply]
        simp only [q1E, mk1_s, one_smul, ↓reduceIte, add_zero]
        exact hinl 1
      | succ m ih =>
        rw [show m + 1 + 3 = (m + 3) + 1 from by omega, pow_succ, Module.End.mul_apply]
        have h1 : q1E true (single (Sum.inr (m + 1)) 1) =
            single (Sum.inl (m + 2)) 1 +
              (-((m + 1 : ℕ) : ℂ) * (((m + 1 : ℕ) : ℂ) + 2)) • single (Sum.inr m) 1 := by
          dsimp [q1E]; rw [mk1_s, one_smul]; simp
        rw [h1, map_add, map_smul]
        have ih' : (q1E true ^ (m + 3)) (single (Sum.inr m) 1) = 0 := ih
        rw [ih', smul_zero, add_zero]; exact hinl (m + 2)

lemma qMod_ind {s₁ s₂ : Bool} {P : QMod.{u} s₁ s₂ → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hs : ∀ i₁ i₂ c, P (qSingle.{u} i₁ i₂ c))
    (x : QMod.{u} s₁ s₂) : P x :=
  @Finsupp.induction_linear _ _ _ (fun a => P (ULift.up a)) x.down h0
    (fun a b ha hb => hadd (ULift.up a) (ULift.up b) ha hb)
    (fun ⟨i₁, i₂⟩ c => hs i₁ i₂ c)

lemma qMod_fg (s₁ s₂ : Bool) : Module.Finite Ug2.{u} (QMod.{u} s₁ s₂) := by
  classical
  refine (@Module.finite_def Ug2.{u} (QMod.{u} s₁ s₂) _ _ _).mpr ⟨{qGen s₁ s₂}, eq_top_iff.mpr ?_⟩
  intro x _
  refine qMod_ind (P := fun z => z ∈ Submodule.span Ug2 (↑({qGen s₁ s₂} : Finset (QMod s₁ s₂)) : Set (QMod s₁ s₂))) (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _) (fun i₁ i₂ c => ?_) x
  rw [qSingle_csmul, ← q1Op_gen, ← mul_smul]
  exact Submodule.smul_mem _ _ (subset_span (by simp))

lemma qMod_O3 (s₁ s₂ : Bool) :
    ∀ m : QMod.{u} s₁ s₂, FiniteDimensional ℂ ↥(n2Orb m) :=
  memCatO_O3_of_nilp (qMod_ind
      (P := fun z => ∃ R, (e1U.{u} ^ R) • z = 0 ∧ (e2U.{u} ^ R) • z = 0)
      ⟨0, by simp, by simp⟩
      (fun x y ⟨Rx, hx1, hx2⟩ ⟨Ry, hy1, hy2⟩ => ⟨max Rx Ry, by
        have p1 : ∀ (u : Ug2.{u}) {a b} (h : a ≤ b) {w : QMod s₁ s₂},
            (u ^ a) • w = 0 → (u ^ b) • w = 0 := fun u {a b} h {w} hw => by
          rw [show b = (b - a) + a from by omega, pow_add, mul_smul, hw, smul_zero]
        rw [smul_add, p1 e1U (le_max_left _ _) hx1, p1 e1U (le_max_right _ _) hy1, add_zero],
        by
        have p1 : ∀ (u : Ug2.{u}) {a b} (h : a ≤ b) {w : QMod s₁ s₂},
            (u ^ a) • w = 0 → (u ^ b) • w = 0 := fun u {a b} h {w} hw => by
          rw [show b = (b - a) + a from by omega, pow_add, mul_smul, hw, smul_zero]
        rw [smul_add, p1 e2U (le_max_left _ _) hx2, p1 e2U (le_max_right _ _) hy2, add_zero]⟩)
      (fun i₁ i₂ c => by
        obtain ⟨R₁, hR₁⟩ := q1E_iter_zero s₁ i₁
        obtain ⟨R₂, hR₂⟩ := q1E_iter_zero s₂ i₂
        have he1 : ∀ n, (e1U.{u} ^ n) • qSingle.{u} i₁ i₂ 1 =
            (ULift.up (((q1E s₁ ^ n) (single i₁ 1)).mapDomain (fun a => (a, i₂))) :
              QMod s₁ s₂) := by
          intro n; induction n with
          | zero => rw [pow_zero, one_smul]; apply ULift.ext; simp [qSingle]
          | succ n ih =>
            rw [pow_succ', mul_smul, ih, pow_succ', Module.End.mul_apply]
            set w := (q1E s₁ ^ n) (single i₁ 1)
            refine Finsupp.induction_linear w
              (by rw [Finsupp.mapDomain_zero, map_zero, Finsupp.mapDomain_zero]
                  exact smul_zero e1U)
              (fun a b ha hb => by
                let xa : QMod s₁ s₂ := ULift.up (a.mapDomain (fun a => (a, i₂)))
                let xb : QMod s₁ s₂ := ULift.up (b.mapDomain (fun a => (a, i₂)))
                have hsp : (ULift.up ((a + b).mapDomain (fun a => (a, i₂))) : QMod s₁ s₂) = xa + xb :=
                  ULift.ext _ _ mapDomain_add
                rw [hsp, smul_add e1U xa xb, ha, hb, map_add]
                exact ULift.ext _ _ mapDomain_add.symm)
              (fun a d => by rw [mapDomain_single]; exact (qMod_act1 a i₂ d).1)
        have he2 : ∀ n, (e2U.{u} ^ n) • qSingle.{u} i₁ i₂ 1 =
            (ULift.up (((q1E s₂ ^ n) (single i₂ 1)).mapDomain (fun b => (i₁, b))) :
              QMod s₁ s₂) := by
          intro n; induction n with
          | zero => rw [pow_zero, one_smul]; apply ULift.ext; simp [qSingle]
          | succ n ih =>
            rw [pow_succ', mul_smul, ih, pow_succ', Module.End.mul_apply]
            set w := (q1E s₂ ^ n) (single i₂ 1)
            refine Finsupp.induction_linear w
              (by rw [Finsupp.mapDomain_zero, map_zero, Finsupp.mapDomain_zero]
                  exact smul_zero e2U)
              (fun a b ha hb => by
                let xa : QMod s₁ s₂ := ULift.up (a.mapDomain (fun b => (i₁, b)))
                let xb : QMod s₁ s₂ := ULift.up (b.mapDomain (fun b => (i₁, b)))
                have hsp : (ULift.up ((a + b).mapDomain (fun b => (i₁, b))) : QMod s₁ s₂) = xa + xb :=
                  ULift.ext _ _ mapDomain_add
                rw [hsp, smul_add e2U xa xb, ha, hb, map_add]
                exact ULift.ext _ _ mapDomain_add.symm)
              (fun b d => by rw [mapDomain_single]; exact (qMod_act2 i₁ b d).1)
        refine ⟨max R₁ R₂, ?_, ?_⟩
        · rw [qSingle_csmul, ← mul_smul, ← Algebra.commutes c (e1U ^ _), mul_smul,
            show max R₁ R₂ = (max R₁ R₂ - R₁) + R₁ from by omega, pow_add, mul_smul,
            he1 R₁, hR₁, Finsupp.mapDomain_zero]
          change algebraMap ℂ Ug2 c • (_ • (0 : QMod s₁ s₂)) = 0; rw [smul_zero, smul_zero]
        · rw [qSingle_csmul, ← mul_smul, ← Algebra.commutes c (e2U ^ _), mul_smul,
            show max R₁ R₂ = (max R₁ R₂ - R₂) + R₂ from by omega, pow_add, mul_smul,
            he2 R₂, hR₂, Finsupp.mapDomain_zero]
          change algebraMap ℂ Ug2 c • (_ • (0 : QMod s₁ s₂)) = 0; rw [smul_zero, smul_zero]))

lemma qMod_memCatO (s₁ s₂ : Bool) : MemCatO G2.{u} h2Sub.{u} n2Sub.{u} (QMod.{u} s₁ s₂) :=
  ⟨qMod_fg s₁ s₂,
    (catO_O2_iff _).mpr (isJointSemisimple_of_span
      { z | ∃ i₁ i₂ c, z = qSingle i₁ i₂ c }
      (fun _ ⟨i₁, i₂, c, hz⟩ => ⟨(q1Wt s₁ i₁, q1Wt s₂ i₂), by subst hz; exact qSingle_isJointEig i₁ i₂ c⟩)
      (eq_top_iff.mpr (fun x _ => by
        let T := Submodule.span ℂ
          { y : ComplexSpace Ug2.{u} (QMod.{u} s₁ s₂) | ∃ i₁ i₂ c, y.val = qSingle i₁ i₂ c }
        exact qMod_ind (P := fun z => (⟨z⟩ : ComplexSpace Ug2.{u} _) ∈ T)
          T.zero_mem (fun _ _ => T.add_mem)
          (fun i₁ i₂ c => subset_span ⟨i₁, i₂, c, rfl⟩) x.val))),
    qMod_O3 s₁ s₂⟩

noncomputable def qObj (s₁ s₂ : Bool) : propO.{u}.FullSubcategory :=
  ⟨ModuleCat.of Ug2.{u} (QMod.{u} s₁ s₂), qMod_memCatO s₁ s₂⟩

lemma qMod_hom_ext {s₁ s₂ : Bool} {M : Type u} [AddCommGroup M] [Module Ug2.{u} M]
    {φ₁ φ₂ : QMod.{u} s₁ s₂ →ₗ[Ug2.{u}] M} (h : φ₁ (qGen s₁ s₂) = φ₂ (qGen s₁ s₂)) :
    φ₁ = φ₂ :=
  LinearMap.ext (qMod_ind (P := fun x => φ₁ x = φ₂ x) (by simp) (fun _ _ ha hb => by rw [map_add, map_add, ha, hb])
    (fun i₁ i₂ c => by
      rw [qSingle_csmul, ← q1Op_gen, φ₁.map_smul, φ₂.map_smul, φ₁.map_smul, φ₂.map_smul, h]))

def V2Mod (_ : ℂ × ℂ) : Type u := ULift.{u} (ℕ × ℕ →₀ ℂ)

noncomputable instance (μ : ℂ × ℂ) : AddCommGroup (V2Mod.{u} μ) := ULift.addCommGroup
noncomputable instance instV2ModC (μ : ℂ × ℂ) : Module ℂ (V2Mod.{u} μ) := ULift.module'
noncomputable instance instV2ModUg2 (μ : ℂ × ℂ) : Module Ug2.{u} (V2Mod.{u} μ) :=
  Module.compHom (ULift.{u} (ℕ × ℕ →₀ ℂ))
    (prodSl2Rep.{u} (verma1_triple μ.1) (verma1_triple μ.2)).toRingHom
noncomputable def v2Single {μ : ℂ × ℂ} (a b : ℕ) (c : ℂ) : V2Mod.{u} μ :=
  ULift.up (single (a, b) c)

lemma v2Mod_csmul {μ : ℂ × ℂ} (c : ℂ) (x : V2Mod.{u} μ) :
    algebraMap ℂ Ug2.{u} c • x = ULift.up (c • x.down) := by
  change ((prodSl2Rep (verma1_triple μ.1) (verma1_triple μ.2)) (algebraMap ℂ Ug2 c)) x = _
  rw [AlgHom.commutes]; rfl

lemma v2Single_csmul {μ : ℂ × ℂ} (a b : ℕ) (c : ℂ) :
    v2Single.{u} (μ := μ) a b c = algebraMap ℂ Ug2.{u} c • v2Single.{u} (μ := μ) a b 1 := by
  rw [v2Mod_csmul]; apply ULift.ext; simp [v2Single]

lemma v2Mod_act {μ : ℂ × ℂ} (a b : ℕ) :
    e1U.{u} • v2Single.{u} (μ := μ) a b 1 =
      ULift.up ((vE μ.1 (single a 1)).mapDomain (fun x => (x, b))) ∧
    h1U.{u} • v2Single.{u} (μ := μ) a b 1 = v2Single a b (μ.1 - 2 * (a : ℂ)) ∧
    f1U.{u} • v2Single.{u} (μ := μ) a b 1 = v2Single (a + 1) b 1 ∧
    e2U.{u} • v2Single.{u} (μ := μ) a b 1 =
      ULift.up ((vE μ.2 (single b 1)).mapDomain (fun y => (a, y))) ∧
    h2U.{u} • v2Single.{u} (μ := μ) a b 1 = v2Single a b (μ.2 - 2 * (b : ℂ)) ∧
    f2U.{u} • v2Single.{u} (μ := μ) a b 1 = v2Single a (b + 1) 1 := by
  let _ : LieRing (Module.End ℂ (V2Mod.{u} μ)) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ (V2Mod.{u} μ)) := ofAssociativeAlgebra
  let _ : LieRing (Module.End ℂ (V2Mod.{u} μ)) := ofAssociativeRing
  let _ : LieAlgebra ℂ (Module.End ℂ (V2Mod.{u} μ)) := ofAssociativeAlgebra
  have ap : ∀ u : Ug2.{u}, u • v2Single.{u} (μ := μ) a b 1 =
      ((prodSl2Rep (verma1_triple μ.1) (verma1_triple μ.2)) u) (v2Single a b 1) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ap]; apply ULift.ext
    simp [prodSl2Rep, e1U, e1G, eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch,
      zero_cf, uliftEnd, v2Single, fstFE_s]
  · rw [ap]; apply ULift.ext
    simp only [prodSl2Rep, h1U, h1G, hEl, lift_ι_apply,
      LieHom.coe_mk, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf, zero_smul, one_smul,
      uliftEnd, v2Single, fstFE_s]
    simp [vH, mk1_s, Finsupp.smul_single, Finsupp.mapDomain_sub]
  · rw [ap]; apply ULift.ext
    simp only [prodSl2Rep, f1U, f1G, fEl, lift_ι_apply,
      LieHom.coe_mk, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf, zero_smul, one_smul,
      uliftEnd, v2Single, fstFE_s]
    simp [vF, mk1_s]
  · rw [ap]; apply ULift.ext
    simp [prodSl2Rep, e2U, e2G, eEl, mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch,
      zero_cf, uliftEnd, v2Single, sndFE_s]
  · rw [ap]; apply ULift.ext
    simp only [prodSl2Rep, h2U, h2G, hEl, lift_ι_apply,
      LieHom.coe_mk, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf, zero_smul, one_smul,
      uliftEnd, v2Single, sndFE_s]
    simp [vH, mk1_s, Finsupp.smul_single, Finsupp.mapDomain_sub]
  · rw [ap]; apply ULift.ext
    simp only [prodSl2Rep, f2U, f2G, fEl, lift_ι_apply,
      LieHom.coe_mk, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      mkSl2_ce, mkSl2_ch, mkSl2_cf, zero_ce, zero_ch, zero_cf, zero_smul, one_smul,
      uliftEnd, v2Single, sndFE_s]
    simp [vF, mk1_s]

lemma v2Mod_ind {μ : ℂ × ℂ} {P : V2Mod.{u} μ → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hs : ∀ a b c, P (v2Single.{u} a b c))
    (x : V2Mod.{u} μ) : P x :=
  @Finsupp.induction_linear _ _ _ (fun p => P (ULift.up p)) x.down h0
    (fun a b ha hb => hadd (ULift.up a) (ULift.up b) ha hb)
    (fun ⟨a, b⟩ c => hs a b c)

noncomputable def inter_linearMap_ug2 {M₁ M₂ : Type u} [AddCommGroup M₁] [Module Ug2.{u} M₁]
    [AddCommGroup M₂] [Module Ug2.{u} M₂] (f : M₁ →+ M₂)
    (hc : ∀ (c : ℂ) x, f (algebraMap ℂ Ug2 c • x) = algebraMap ℂ Ug2 c • f x)
    (he1 : ∀ x, f (e1U • x) = e1U • f x) (hh1 : ∀ x, f (h1U • x) = h1U • f x)
    (hf1 : ∀ x, f (f1U • x) = f1U • f x) (he2 : ∀ x, f (e2U • x) = e2U • f x)
    (hh2 : ∀ x, f (h2U • x) = h2U • f x) (hf2 : ∀ x, f (f2U • x) = f2U • f x) :
    M₁ →ₗ[Ug2.{u}] M₂ where
  toFun := f
  map_add' := f.map_add
  map_smul' r := by
    let S : Subalgebra ℂ Ug2.{u} :=
      { carrier := { u | ∀ x, f (u • x) = u • f x }
        one_mem' := fun _ => by simp
        mul_mem' := fun h1 h2 x => by rw [mul_smul, h1, h2, mul_smul]
        zero_mem' := fun _ => by simp
        add_mem' := fun h1 h2 x => by rw [add_smul, map_add, h1, h2, add_smul]
        algebraMap_mem' := hc }
    have ht : S = ⊤ := uea_top S (fun g => by
      rw [g2_decomp g]; simp only [map_add, map_smul]
      exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
        (S.smul_mem he1 _) (S.smul_mem hh1 _)) (S.smul_mem hf1 _))
        (S.smul_mem he2 _)) (S.smul_mem hh2 _)) (S.smul_mem hf2 _))
    have hr : r ∈ S := by rw [ht]; trivial
    exact hr

lemma v2_hw_hom {M : Type u} [AddCommGroup M] [Module Ug2.{u} M] (μ : ℂ × ℂ) (z : M)
    (he1 : e1U.{u} • z = 0) (he2 : e2U.{u} • z = 0)
    (hh : IsJE h1U.{u} h2U.{u} μ z) :
    ∃ φ : V2Mod.{u} μ →ₗ[Ug2.{u}] M,
      ∀ a b : ℕ, φ (v2Single a b 1) = (f1U.{u} ^ a * f2U.{u} ^ b) • z := by
  let lop : (ℕ × ℕ →₀ ℂ) →+ M :=
    Finsupp.liftAddHom (fun p : ℕ × ℕ =>
      { toFun := fun c : ℂ => algebraMap ℂ Ug2 c • ((f1U.{u} ^ p.1 * f2U.{u} ^ p.2) • z)
        map_zero' := by simp
        map_add' := fun c d => by rw [map_add, add_smul] })
  let fn : V2Mod.{u} μ → M := fun x => lop x.down
  have hsing : ∀ a b c, fn (v2Single a b c) =
      algebraMap ℂ Ug2 c • ((f1U.{u} ^ a * f2U.{u} ^ b) • z) := fun a b c => by
    simp [fn, lop, v2Single]
  have hcsm : ∀ (c : ℂ) x, fn (algebraMap ℂ Ug2 c • x) = algebraMap ℂ Ug2 c • fn x := fun c x => by
    rw [v2Mod_csmul]; change lop (c • x.down) = algebraMap ℂ Ug2 c • lop x.down
    refine Finsupp.induction_linear x.down (by simp)
      (fun u v hu hv => by rw [smul_add, lop.map_add, lop.map_add, smul_add, hu, hv])
      (fun ⟨a, b⟩ d => by simp [lop, map_mul, mul_smul])
  have hred : ∀ u : Ug2.{u},
      (∀ a b : ℕ, fn (u • v2Single a b 1) = u • ((f1U.{u} ^ a * f2U.{u} ^ b) • z)) →
      ∀ x, fn (u • x) = u • fn x := fun u hu x =>
    v2Mod_ind (P := fun x => fn (u • x) = u • fn x)
      (by rw [smul_zero]; change lop 0 = u • lop 0; simp)
      (fun p q hp hq => by
        rw [smul_add]; exact (lop.map_add _ _).trans ((congrArg₂ (· + ·) hp hq).trans
          (by rw [← smul_add]; exact congrArg (u • ·) (lop.map_add p.down q.down).symm)))
      (fun a b c => by
        rw [v2Single_csmul, ← mul_smul, ← Algebra.commutes c u, mul_smul, hcsm,
          hu, hcsm, hsing, map_one, one_smul, ← mul_smul, Algebra.commutes c u, mul_smul]) x
  have c_h1_f2 : ∀ b, h1U.{u} * f2U.{u} ^ b = f2U.{u} ^ b * h1U.{u} :=
    fun b => (Commute.pow_right (show Commute h1U.{u} f2U.{u} from h1U_comm_f2U) b).eq
  have c_e2_f1 : ∀ a, e2U.{u} * f1U.{u} ^ a = f1U.{u} ^ a * e2U.{u} :=
    fun a => (Commute.pow_right (show Commute e2U.{u} f1U.{u} from f1U_comm_e2U.symm) a).eq
  have c_h2_f1 : ∀ a, h2U.{u} * f1U.{u} ^ a = f1U.{u} ^ a * h2U.{u} :=
    fun a => (Commute.pow_right (show Commute h2U.{u} f1U.{u} from f1U_comm_h2U.symm) a).eq
  have h1z : ∀ b, h1U.{u} • ((f2U.{u} ^ b) • z) = algebraMap ℂ Ug2 μ.1 • ((f2U.{u} ^ b) • z) :=
    fun b => by rw [← mul_smul, c_h1_f2, mul_smul, hh.1, ← mul_smul, ← Algebra.commutes μ.1, mul_smul]
  have c_e1_f2 : ∀ b, e1U.{u} * f2U.{u} ^ b = f2U.{u} ^ b * e1U.{u} :=
    fun b => (Commute.pow_right (show Commute e1U.{u} f2U.{u} from e1U_comm_f2U) b).eq
  have e1z : ∀ b, e1U.{u} • ((f2U.{u} ^ b) • z) = 0 :=
    fun b => by rw [← mul_smul, c_e1_f2, mul_smul, he1, smul_zero]
  have csm_comm : ∀ (u : Ug2.{u}) (c : ℂ) (w : M),
      u • (algebraMap ℂ Ug2 c • w) = algebraMap ℂ Ug2 c • (u • w) :=
    fun u c w => by rw [← mul_smul, ← Algebra.commutes c u, mul_smul]
  let φ := inter_linearMap_ug2
    { toFun := fn, map_zero' := lop.map_zero, map_add' := fun x y => lop.map_add x.down y.down }
    hcsm
    (hred e1U (fun a b => by
      rw [(v2Mod_act a b).1, mul_smul]
      cases a with
      | zero => simp [vE, mk1_s, fn, e1z b]
      | succ k =>
        have hve : (vE μ.1 (single (k + 1) 1)).mapDomain (fun x => (x, b)) =
            single (k, b) (((k + 1 : ℕ) : ℂ) * (μ.1 + 1 - ((k + 1 : ℕ) : ℂ))) := by
          simp [vE, mk1_s]
        rw [hve]; change fn (v2Single k b _) = _; rw [hsing, ← mul_smul e1U (f1U ^ (k + 1)),
          sl2_e_mul_f_pow ug2_rels.2.1 ug2_rels.2.2.1 k, add_smul, mul_smul (f1U ^ (k + 1)), e1z b, smul_zero,
          zero_add, mul_smul, mul_smul, sub_smul, h1z b, ← sub_smul, ← map_sub, csm_comm,
          mul_smul, ← mul_smul (algebraMap ℂ Ug2 (μ.1 - _)), ← map_mul]; exact congrArg (· • _) (congrArg (algebraMap ℂ Ug2) (by push_cast; ring))))
    (hred h1U (fun a b => by
      rw [(v2Mod_act a b).2.1, hsing, mul_smul, ← mul_smul h1U, sl2_h_mul_f_pow ug2_rels.2.1 a,
        mul_smul, add_smul, h1z b, ← add_smul, ← map_add, csm_comm]; exact congrArg (· • _) (congrArg (algebraMap ℂ Ug2) (by ring))))
    (hred f1U (fun a b => by
      rw [(v2Mod_act a b).2.2.1, hsing, map_one, one_smul, ← mul_smul, ← mul_assoc, pow_succ']))
    (hred e2U (fun a b => by
      rw [(v2Mod_act a b).2.2.2.1, ← mul_smul, ← mul_assoc, c_e2_f1, mul_assoc, mul_smul]
      cases b with
      | zero => simp [vE, mk1_s, fn, he2]
      | succ k =>
        have hve : (vE μ.2 (single (k + 1) 1)).mapDomain (fun y => (a, y)) =
            single (a, k) (((k + 1 : ℕ) : ℂ) * (μ.2 + 1 - ((k + 1 : ℕ) : ℂ))) := by
          simp [vE, mk1_s]
        rw [hve]; change fn (v2Single a k _) = _; rw [hsing, sl2_e_mul_f_pow ug2_rels.2.2.2.2.1 ug2_rels.2.2.2.2.2 k, add_smul, mul_smul (f2U ^ (k + 1)), he2,
          smul_zero, zero_add, mul_smul, mul_smul, sub_smul, hh.2, ← sub_smul, ← map_sub,
          csm_comm, mul_smul (algebraMap ℂ Ug2 ((k : ℂ) + 1)), ← mul_smul (algebraMap ℂ Ug2 (μ.2 - _)), ← map_mul, csm_comm]; exact congrArg (· • _) (congrArg (algebraMap ℂ Ug2) (by push_cast; ring))))
    (hred h2U (fun a b => by
      rw [(v2Mod_act a b).2.2.2.2.1, hsing, ← mul_smul h2U, ← mul_assoc, c_h2_f1, mul_assoc, mul_smul (f1U ^ a),
        sl2_h_mul_f_pow ug2_rels.2.2.2.2.1 b, mul_smul (f1U ^ a), mul_smul (f2U ^ b), add_smul, hh.2,
        ← add_smul, ← map_add, csm_comm, csm_comm]; exact congrArg (· • _) (congrArg (algebraMap ℂ Ug2) (by ring))))
    (hred f2U (fun a b => by
      rw [(v2Mod_act a b).2.2.2.2.2, hsing, map_one, one_smul, ← mul_smul, ← mul_assoc,
        (Commute.pow_right (show Commute f2U.{u} f1U.{u} from f1U_comm_f2U.symm) a).eq,
        mul_assoc, pow_succ']))
  exact ⟨φ, fun a b => by show fn (v2Single a b 1) = _; rw [hsing, map_one, one_smul]⟩

noncomputable def inducedOneDimEquiv (μ : ℂ × ℂ) :
    InducedModule G2.{u} b2Sub.{u} (OneDimBorelMod (b2Ch.{u} μ)) ≃ₗ[Ug2.{u}] V2Mod.{u} μ := by
  let v₀ : V2Mod.{u} μ := v2Single 0 0 1
  have hbal : ∀ r : Ub2.{u},
      ueaSubIncl b2Sub.{u} r • v₀ = algebraMap ℂ Ug2.{u} (b2Ch μ r) • v₀ := by
    let S : Subalgebra ℂ Ub2.{u} :=
      { carrier := { r | ueaSubIncl b2Sub r • v₀ = algebraMap ℂ Ug2 (b2Ch μ r) • v₀ }
        one_mem' := by show ueaSubIncl b2Sub 1 • v₀ = _; simp
        mul_mem' := fun {r₁ r₂} h1 h2 => by
          show ueaSubIncl b2Sub (r₁ * r₂) • v₀ = _
          change ueaSubIncl b2Sub _ • v₀ = _ at h1 h2
          rw [map_mul, mul_smul, h2, ← mul_smul, ← Algebra.commutes (b2Ch μ r₂),
            mul_smul, h1, ← mul_smul, ← map_mul, mul_comm (b2Ch μ r₂), ← map_mul (b2Ch μ)]
        zero_mem' := by show ueaSubIncl b2Sub 0 • v₀ = _; simp
        add_mem' := fun {r₁ r₂} h1 h2 => by
          change ueaSubIncl b2Sub _ • v₀ = _ at h1 h2
          show ueaSubIncl b2Sub (r₁ + r₂) • v₀ = _
          rw [map_add, add_smul, h1, h2, ← add_smul, ← map_add, ← map_add (b2Ch μ)]
        algebraMap_mem' := fun c => by
          show ueaSubIncl b2Sub (algebraMap ℂ Ub2 c) • v₀ = _
          rw [AlgHom.commutes, AlgHom.commutes]; rfl }
    have hv0_act := v2Mod_act.{u} (μ := μ) 0 0
    have he10 : e1U.{u} • v₀ = 0 := by rw [hv0_act.1]; simp [vE, mk1_s]; rfl
    have he20 : e2U.{u} • v₀ = 0 := by rw [hv0_act.2.2.2.1]; simp [vE, mk1_s]; rfl
    have hh10 : h1U.{u} • v₀ = algebraMap ℂ Ug2 μ.1 • v₀ := by
      rw [hv0_act.2.1, v2Single_csmul]; simp [v₀]
    have hh20 : h2U.{u} • v₀ = algebraMap ℂ Ug2 μ.2 • v₀ := by
      rw [hv0_act.2.2.2.2.1, v2Single_csmul]; simp [v₀]
    have ht : S = ⊤ := uea_top S (fun y => by
      show ueaSubIncl b2Sub (UniversalEnvelopingAlgebra.ι ℂ y) • v₀ = _
      rw [ueaSubIncl_ι, borel2Char_ι]
      have hy : (y : G2.{u}) = y.1.1.down.ce • e1G.{u} + y.1.1.down.ch • h1G.{u} +
          y.1.2.down.ce • e2G.{u} + y.1.2.down.ch • h2G.{u} :=
        congrArg Subtype.val (b2Sub_decomp.{u} y)
      have hyl : UniversalEnvelopingAlgebra.ι ℂ (y : G2.{u}) =
          y.1.1.down.ce • e1U.{u} + y.1.1.down.ch • h1U.{u} +
          y.1.2.down.ce • e2U.{u} + y.1.2.down.ch • h2U.{u} := by
        conv_lhs => rw [hy]
        simp only [map_add, map_smul]; rfl
      rw [hyl]; simp only [add_smul, Algebra.smul_def, mul_smul]
      change _ • (e1U • v₀) + _ • (h1U • v₀) + _ • (e2U • v₀) + _ • (h2U • v₀) = _
      rw [he10, he20, hh10, hh20, smul_zero, smul_zero, add_zero, zero_add,
        ← mul_smul, ← map_mul, ← mul_smul, ← map_mul, ← add_smul, ← map_add]
      exact congrArg (· • v₀) (congrArg (algebraMap ℂ Ug2) (by ring)))
    intro r; have hr : r ∈ S := by rw [ht]; trivial
    exact hr
  let fwd0 : Ug2.{u} ⊗[ℂ] ComplexSpace Ub2.{u} (OneDimBorelMod (b2Ch.{u} μ)) →ₗ[ℂ]
      V2Mod.{u} μ :=
    TensorProduct.lift
      { toFun := fun u =>
          { toFun := fun w => (u * algebraMap ℂ Ug2 w.val.down) • v₀
            map_add' := fun a b => by
              change (u * algebraMap ℂ Ug2 (a.val.down + b.val.down)) • v₀ = _
              rw [map_add, mul_add, add_smul]
            map_smul' := fun c a => by
              change (u * algebraMap ℂ Ug2 (b2Ch μ (algebraMap ℂ Ub2 c) * a.val.down)) • v₀ =
                c • ((u * algebraMap ℂ Ug2 a.val.down) • v₀)
              have hc1 : b2Ch μ (algebraMap ℂ Ub2 c) = c := AlgHom.commutes _ c
              rw [hc1, map_mul, ← mul_assoc, ← Algebra.commutes c u, mul_assoc, mul_smul]
              exact v2Mod_csmul c _ }
        map_add' := fun u₁ u₂ => LinearMap.ext (fun _ => by simp [add_mul, add_smul])
        map_smul' := fun c u => LinearMap.ext (fun _ => by
          change ((c • u) * algebraMap ℂ Ug2 _) • v₀ = c • ((u * algebraMap ℂ Ug2 _) • v₀)
          refine (?_ : _ = algebraMap ℂ Ug2 c • _).trans (v2Mod_csmul c _)
          rw [Algebra.smul_def]
          rw [mul_assoc, mul_smul]) }
  let fwd1 : Ug2.{u} ⊗[ℂ] ComplexSpace Ub2.{u} (OneDimBorelMod (b2Ch.{u} μ)) →ₗ[Ug2.{u}]
      V2Mod.{u} μ :=
    { toFun := fwd0, map_add' := fwd0.map_add,
      map_smul' := fun u t => TensorProduct.induction_on t (by simp)
        (fun u' w => by
          show ((u * u') * algebraMap ℂ Ug2 w.val.down) • v₀ =
            u • ((u' * algebraMap ℂ Ug2 w.val.down) • v₀)
          rw [mul_assoc, mul_smul])
        (fun _ _ h1 h2 => by rw [smul_add, map_add, map_add, smul_add, h1, h2]) }
  let fwd : InducedModule G2.{u} b2Sub.{u} (OneDimBorelMod (b2Ch.{u} μ)) →ₗ[Ug2.{u}]
      V2Mod.{u} μ :=
    (balancedRelSubmodule G2 b2Sub _).liftQ fwd1 (Submodule.span_le.mpr (by
      rintro _ ⟨r, v, rfl⟩
      change fwd1 _ = 0; rw [map_sub]
      change (ueaSubIncl b2Sub r * algebraMap ℂ Ug2 v.down) • v₀ -
        (1 * algebraMap ℂ Ug2 (b2Ch μ r * v.down)) • v₀ = 0
      rw [← Algebra.commutes v.down, mul_smul, hbal, ← mul_smul, ← map_mul, mul_comm v.down,
        one_mul, sub_self]))
  let w₀ : InducedModule G2.{u} b2Sub.{u} (OneDimBorelMod (b2Ch.{u} μ)) :=
    mkInd2 _ 1 (ULift.up 1)
  let v1 : OneDimBorelMod.{u} (b2Ch.{u} μ) := ULift.up 1
  have hsm_char : ∀ r : Ub2.{u},
      mkInd2 (OneDimBorelMod.{u} (b2Ch.{u} μ)) (ueaSubIncl b2Sub.{u} r) v1 =
      algebraMap ℂ Ug2 (b2Ch μ r) • w₀ := fun r => by
    have hr1 : r • v1 = algebraMap ℂ Ub2 (b2Ch μ r) • v1 :=
      ULift.ext _ _ (by
        change b2Ch μ r * 1 = b2Ch μ (algebraMap ℂ Ub2 (b2Ch μ r)) * 1
        rw [AlgHom.commutes]; rfl)
    rw [← one_mul (ueaSubIncl b2Sub r), mkInd2_balance, hr1, mkInd2_csmul]
  have bch0 : ∀ x : b2Sub.{u}, x.1.1.down.ch = 0 → x.1.2.down.ch = 0 →
      b2Ch μ (UniversalEnvelopingAlgebra.ι ℂ x) = 0 := fun x h1 h2 => by
    rw [borel2Char_ι, h1, h2]; ring
  have w0_eq : w₀ = mkInd2 (OneDimBorelMod.{u} (b2Ch.{u} μ)) 1 v1 := rfl
  have hex_bwd := v2_hw_hom μ w₀
    (by rw [w0_eq, mkInd2_smul, mul_one, show e1U.{u} = ueaSubIncl b2Sub e1B.{u} from
          (ueaSubIncl_ι b2Sub ⟨e1G.{u}, e1G_mem_b2.{u}⟩).symm, hsm_char, show e1B.{u} = UniversalEnvelopingAlgebra.ι ℂ ⟨e1G.{u}, e1G_mem_b2.{u}⟩ from rfl, bch0 _ rfl rfl,
          map_zero, zero_smul])
    (by rw [w0_eq, mkInd2_smul, mul_one, show e2U.{u} = ueaSubIncl b2Sub e2B.{u} from
          (ueaSubIncl_ι b2Sub ⟨e2G.{u}, e2G_mem_b2.{u}⟩).symm, hsm_char, show e2B.{u} = UniversalEnvelopingAlgebra.ι ℂ ⟨e2G.{u}, e2G_mem_b2.{u}⟩ from rfl, bch0 _ rfl rfl,
          map_zero, zero_smul])
    ⟨by rw [w0_eq, mkInd2_smul, mul_one, show h1U.{u} = ueaSubIncl b2Sub h1B.{u} from
          (ueaSubIncl_ι b2Sub ⟨h1G.{u}, h1G_mem_b2.{u}⟩).symm, hsm_char]
        congr 2; dsimp [h1B, ueaBorelOfCartan]; rw [borel2Char_ι]
        change μ.1 * 1 + μ.2 * 0 = μ.1; ring,
     by rw [w0_eq, mkInd2_smul, mul_one, show h2U.{u} = ueaSubIncl b2Sub h2B.{u} from
          (ueaSubIncl_ι b2Sub ⟨h2G.{u}, h2G_mem_b2.{u}⟩).symm, hsm_char]
        congr 2; dsimp [h2B, ueaBorelOfCartan]; rw [borel2Char_ι]
        change μ.1 * 0 + μ.2 * 1 = μ.2; ring⟩
  let bwd := Classical.choose hex_bwd
  have hbwd := choose_spec hex_bwd
  have hfw0 : fwd w₀ = v₀ := by show (1 * algebraMap ℂ Ug2 1) • v₀ = v₀; simp
  have hfb : ∀ x : V2Mod.{u} μ, fwd (bwd x) = x := fun x => by
    have hf1 : ∀ a b, (f1U.{u} ^ a * f2U.{u} ^ b) • v₀ = v2Single a b 1 := fun a b => by
      have h2 : ∀ n, (f2U.{u} ^ n) • v₀ = v2Single 0 n 1 := fun n => by
        induction n with
        | zero => simp [v₀]
        | succ n ih => rw [pow_succ', mul_smul, ih, (v2Mod_act 0 n).2.2.2.2.2]
      rw [mul_smul, h2 b]
      induction a with
      | zero => simp
      | succ a ih => rw [pow_succ', mul_smul, ih, (v2Mod_act a b).2.2.1]
    exact v2Mod_ind (P := fun x => fwd (bwd x) = x) (by simp)
      (fun p q hp hq => by rw [bwd.map_add, fwd.map_add, hp, hq])
      (fun a b c => by
        rw [v2Single_csmul, bwd.map_smul, fwd.map_smul, hbwd, fwd.map_smul, hfw0, hf1]) x
  have hbf : ∀ m, bwd (fwd m) = m := fun m => by
    obtain ⟨t, rfl⟩ := Submodule.mkQ_surjective _ m
    let qm := (balancedRelSubmodule G2.{u} b2Sub.{u} (OneDimBorelMod.{u} (b2Ch.{u} μ))).mkQ
    refine TensorProduct.induction_on (motive := fun z => bwd (fwd (qm z)) = qm z) t
      (by exact (congrArg bwd (congrArg fwd qm.map_zero)).trans ((congrArg bwd fwd.map_zero).trans bwd.map_zero))
      (fun u w => ?_)
      (fun x y h1 h2 => by
        exact (congrArg bwd (congrArg fwd (qm.map_add x y))).trans
          ((congrArg bwd (fwd.map_add _ _)).trans ((bwd.map_add _ _).trans (congrArg₂ (· + ·) h1 h2))))
    let c1 : ℂ := w.val.down
    have hw : w.val = algebraMap ℂ Ub2 c1 • v1 :=
      ULift.ext _ _ (by
        change c1 = b2Ch μ (algebraMap ℂ Ub2 c1) * 1
        rw [AlgHom.commutes, mul_one]; rfl)
    have hme : mkInd2 (OneDimBorelMod.{u} (b2Ch.{u} μ)) u w.val =
        (u * algebraMap ℂ Ug2 c1) • w₀ := by
      have hu1 : mkInd2 (OneDimBorelMod.{u} (b2Ch.{u} μ)) u v1 = u • w₀ := by
        rw [w0_eq, mkInd2_smul, mul_one]
      rw [hw, mkInd2_csmul, hu1, ← mul_smul, ← Algebra.commutes c1 u]
    change bwd (fwd (mkInd2 (OneDimBorelMod (b2Ch μ)) u w.val)) =
      mkInd2 (OneDimBorelMod (b2Ch μ)) u w.val
    rw [hme, fwd.map_smul, bwd.map_smul, hfw0, show bwd v₀ = w₀ by simpa [v₀] using hbwd 0 0]
  exact LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext hfb) (LinearMap.ext hbf)

lemma v2Mod_memCatO (μ : ℂ × ℂ) : MemCatO G2.{u} h2Sub.{u} n2Sub.{u} (V2Mod.{u} μ) :=
  @IsAbelianSubcat.quot Ug2.{u} _ propO.{u} isAb_propO
    (ModuleCat.of Ug2.{u} (InducedModule G2.{u} b2Sub.{u} (OneDimBorelMod (b2Ch.{u} μ))))
    (ModuleCat.of Ug2.{u} (V2Mod.{u} μ))
    (inducedOneDimEquiv μ).toLinearMap (inducedOneDimEquiv μ).surjective (hInd2 (oneDimCB μ))

noncomputable def verma2Obj (μ : ℂ × ℂ) : propO.{u}.FullSubcategory :=
  ⟨ModuleCat.of Ug2.{u} (V2Mod.{u} μ), v2Mod_memCatO μ⟩

noncomputable def isoIndNeg3 :
    inducedCatOObj G2.{u} (oneDimCB.{u} (-3, -3)) (hInd2 _) ≅ verma2Obj.{u} (-3, -3) where
  hom := homMk (ofHom (inducedOneDimEquiv (-3, -3)).toLinearMap)
  inv := homMk (ofHom (inducedOneDimEquiv (-3, -3)).symm.toLinearMap)
  hom_inv_id := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
    (inducedOneDimEquiv (-3, -3)).symm_apply_apply))
  inv_hom_id := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext
    (inducedOneDimEquiv (-3, -3)).apply_symm_apply))

noncomputable def qModFFEquivV2 : QMod.{u} false false ≃ₗ[Ug2.{u}] V2Mod.{u} (1, 1) :=
  { toFun := fun x => ULift.up x.down
    map_add' := fun _ _ => rfl
    map_smul' := fun u x => by
      have hρ : prodSl2Rep.{u} (q1_triple false) (q1_triple false) =
          prodSl2Rep.{u} (verma1_triple 1) (verma1_triple 1) := rfl
      exact congrArg (fun ρ => (ρ u) x) hρ
    invFun := fun y => ULift.up y.down
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

noncomputable def isoIndPos1 :
    qObj.{u} false false ≅ inducedCatOObj G2.{u} (oneDimCB.{u} (1, 1)) (hInd2 _) := by
  let e : QMod.{u} false false ≃ₗ[Ug2.{u}]
      InducedModule G2.{u} b2Sub.{u} (OneDimBorelMod.{u} (b2Ch.{u} (1, 1))) :=
    qModFFEquivV2.trans (inducedOneDimEquiv (1, 1)).symm
  exact
    { hom := homMk (ofHom e.toLinearMap)
      inv := homMk (ofHom e.symm.toLinearMap)
      hom_inv_id := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext e.symm_apply_apply))
      inv_hom_id := hom_ext _ (ModuleCat.hom_ext (LinearMap.ext e.apply_symm_apply)) }

noncomputable def dCas (e h f : Ug2.{u}) : Ug2.{u} :=
  algebraMap ℂ Ug2.{u} 2 * f * e + algebraMap ℂ Ug2.{u} 2⁻¹ * (h * h) + h -
    algebraMap ℂ Ug2.{u} (3 / 2)

noncomputable def dCas1 : Ug2.{u} := dCas e1U h1U f1U
noncomputable def dCas2 : Ug2.{u} := dCas e2U h2U f2U

lemma sl2_dCas_comm {e h f : Ug2.{u}}
    (hhe : h * e - e * h = algebraMap ℂ Ug2 2 * e)
    (hhf : h * f - f * h = algebraMap ℂ Ug2 (-2) * f)
    (hef : e * f - f * e = h) :
    dCas e h f * e = e * dCas e h f ∧
    dCas e h f * h = h * dCas e h f ∧
    dCas e h f * f = f * dCas e h f := by
  let c : ℂ → Ug2.{u} := algebraMap ℂ Ug2
  have he : h * e = e * h + c 2 * e := eq_add_of_sub_eq' hhe
  have hf : h * f = f * h - c 2 * f := by
    have h0 : h * f = f * h + c (-2) * f := eq_add_of_sub_eq' hhf
    have hn : c (-2) = -c 2 := map_neg (algebraMap ℂ Ug2) 2
    rw [h0, hn, neg_mul, ← sub_eq_add_neg]
  have ef : e * f = f * e + h := eq_add_of_sub_eq' hef
  have cc : ∀ (a : ℂ) (u : Ug2.{u}), u * c a = c a * u := fun a u => (Algebra.commutes a u).symm
  have cm : ∀ (a b : ℂ) (u : Ug2.{u}), c a * (c b * u) = c (a * b) * u :=
    fun a b u => by rw [← mul_assoc, ← map_mul]
  have ca : ∀ (a b : ℂ) (u : Ug2.{u}), c a * u + c b * u = c (a + b) * u :=
    fun a b u => by rw [← add_mul, ← map_add]
  have he2 : h * (h * e) = e * (h * h) + c 4 * (e * h) + c 4 * e := by
    calc h * (h * e) = (h * e) * h + c 2 * (h * e) := by
          conv_lhs => rw [he]
          rw [mul_add, ← mul_assoc h (c 2) e, cc 2 h, mul_assoc (c 2) h e, ← mul_assoc h e h]
      _ = e * (h * h) + (c 2 * (e * h) + c 2 * (e * h)) + c (2 * 2) * e := by
          rw [he, add_mul, mul_add, cm 2 2]; simp only [mul_assoc]; abel
      _ = e * (h * h) + c 4 * (e * h) + c 4 * e := by
          rw [ca 2 2, show (2 + 2 : ℂ) = 4 by norm_num, show (2 * 2 : ℂ) = 4 by norm_num]
  have hf2 : h * (h * f) = f * (h * h) - c 4 * (f * h) + c 4 * f := by
    calc h * (h * f) = (h * f) * h - c 2 * (h * f) := by
          conv_lhs => rw [hf]
          rw [mul_sub, ← mul_assoc h (c 2) f, cc 2 h, mul_assoc (c 2) h f, ← mul_assoc h f h]
      _ = f * (h * h) - (c 2 * (f * h) + c 2 * (f * h)) + c (2 * 2) * f := by
          rw [hf, sub_mul, mul_sub, cm 2 2]; simp only [mul_assoc]; abel
      _ = f * (h * h) - c 4 * (f * h) + c 4 * f := by
          rw [ca 2 2, show (2 + 2 : ℂ) = 4 by norm_num, show (2 * 2 : ℂ) = 4 by norm_num]
  refine ⟨?_, ?_, ?_⟩
  · have t1 : e * (c 2 * (f * e)) = c 2 * (f * (e * e)) + c 2 * (e * h) + c 4 * e := by
      calc e * (c 2 * (f * e)) = c 2 * ((e * f) * e) := by
            rw [← mul_assoc, cc 2 e]; simp [mul_assoc]
        _ = c 2 * (f * (e * e)) + c 2 * (h * e) := by rw [ef, add_mul, mul_add]; simp [mul_assoc]
        _ = c 2 * (f * (e * e)) + c 2 * (e * h) + c 4 * e := by
            rw [he, mul_add, cm 2 2, ← add_assoc]; congr 3; norm_num
    have t2 : c 2⁻¹ * (h * (h * e)) = c 2⁻¹ * (e * (h * h)) + c 2 * (e * h) + c 2 * e := by
      rw [he2, mul_add, mul_add, cm, cm]; norm_num [c]
    apply eq_of_sub_eq_zero
    simp only [dCas, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]
    change (c 2 * (f * (e * e)) + c 2⁻¹ * (h * (h * e)) + h * e - c (3 / 2) * e) -
      (e * (c 2 * (f * e)) + e * (c 2⁻¹ * (h * h)) + e * h - e * c (3 / 2)) = 0
    rw [t1, t2, he, ← mul_assoc e (c 2⁻¹), cc 2⁻¹ e, mul_assoc (c 2⁻¹), cc (3 / 2) e]
    have : c 2 * e + c 2 * e - c 4 * e = 0 := by rw [ca 2 2, show (2 + 2 : ℂ) = 4 by norm_num, sub_self]
    rw [← this]; abel
  · have t1 : c 2 * (f * (e * h)) = c 2 * (f * (h * e)) - c 4 * (f * e) := by
      have eh : e * h = h * e - c 2 * e := by rw [he]; abel
      rw [eh, mul_sub, mul_sub, ← mul_assoc f (c 2), cc 2 f, mul_assoc (c 2), cm 2 2, show (2 * 2 : ℂ) = 4 by norm_num]
    have t2 : h * (c 2 * (f * e)) = c 2 * (f * (h * e)) - c 4 * (f * e) := by
      rw [← mul_assoc, cc 2 h, mul_assoc (c 2), ← mul_assoc h f, hf, sub_mul, mul_sub,
        mul_assoc (c 2) f e, cm 2 2, show (2 * 2 : ℂ) = 4 by norm_num]; simp only [mul_assoc]
    apply eq_of_sub_eq_zero
    simp only [dCas, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]
    change (c 2 * (f * (e * h)) + c 2⁻¹ * (h * (h * h)) + h * h - c (3 / 2) * h) -
      (h * (c 2 * (f * e)) + h * (c 2⁻¹ * (h * h)) + h * h - h * c (3 / 2)) = 0
    rw [t1, t2, ← mul_assoc h (c 2⁻¹), cc 2⁻¹ h, mul_assoc (c 2⁻¹), cc (3 / 2) h]; abel
  · have t1 : c 2 * (f * (e * f)) = c 2 * (f * (f * e)) + c 2 * (f * h) := by
      rw [ef, mul_add, mul_add]
    have t2 : c 2⁻¹ * (h * (h * f)) = c 2⁻¹ * (f * (h * h)) - c 2 * (f * h) + c 2 * f := by
      rw [hf2, mul_add, mul_sub, cm, cm]; norm_num [c]
    apply eq_of_sub_eq_zero
    simp only [dCas, sub_mul, mul_sub, add_mul, mul_add, mul_assoc]
    change (c 2 * (f * (e * f)) + c 2⁻¹ * (h * (h * f)) + h * f - c (3 / 2) * f) -
      (f * (c 2 * (f * e)) + f * (c 2⁻¹ * (h * h)) + f * h - f * c (3 / 2)) = 0
    rw [t1, t2, hf, ← mul_assoc f (c 2), cc 2 f, mul_assoc (c 2),
      ← mul_assoc f (c 2⁻¹), cc 2⁻¹ f, mul_assoc (c 2⁻¹), cc (3 / 2) f]; abel

lemma dCas1_central (u : Ug2.{u}) : Commute dCas1.{u} u := by
  let S : Subalgebra ℂ Ug2.{u} :=
    { carrier := { v | dCas1.{u} * v = v * dCas1.{u} }
      one_mem' := by simp
      mul_mem' := fun {v₁ v₂} h1 h2 => by
        show _ * (v₁ * v₂) = (v₁ * v₂) * _; rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
      zero_mem' := by simp
      add_mem' := fun {v₁ v₂} h1 h2 => by
        show _ * (v₁ + v₂) = (v₁ + v₂) * _; rw [mul_add, h1, h2, add_mul]
      algebraMap_mem' := fun c => (Algebra.commutes c dCas1).symm }
  have sc := sl2_dCas_comm ug2_rels.1 ug2_rels.2.1 ug2_rels.2.2.1
  have cross : ∀ y : Sl2U.{u}, UniversalEnvelopingAlgebra.ι ℂ ((0, y) : G2.{u}) ∈ S := fun y => by
    let v : Ug2.{u} := UniversalEnvelopingAlgebra.ι ℂ ((0, y) : G2.{u})
    have ce : Commute e1U v := ug2_xc eEl y
    have ch : Commute h1U v := ug2_xc hEl y
    have cf : Commute f1U v := ug2_xc fEl y
    exact (((Commute.mul_left (Commute.mul_left (Algebra.commute_algebraMap_left 2 v) cf) ce).add_left
      (Commute.mul_left (Algebra.commute_algebraMap_left 2⁻¹ v) (Commute.mul_left ch ch))).add_left
      ch).sub_left (Algebra.commute_algebraMap_left (3 / 2) v)
  have ht : S = ⊤ := uea_top S (fun g => by
    rw [g2_decomp g]; simp only [map_add, map_smul]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem sc.1 _) (S.smul_mem sc.2.1 _)) (S.smul_mem sc.2.2 _))
      (S.smul_mem (cross eEl) _)) (S.smul_mem (cross hEl) _)) (S.smul_mem (cross fEl) _))
  have hu : u ∈ S := by rw [ht]; trivial
  exact hu

lemma dCas2_central (u : Ug2.{u}) : Commute dCas2.{u} u := by
  let S : Subalgebra ℂ Ug2.{u} :=
    { carrier := { v | dCas2.{u} * v = v * dCas2.{u} }
      one_mem' := by simp
      mul_mem' := fun {v₁ v₂} h1 h2 => by
        show _ * (v₁ * v₂) = (v₁ * v₂) * _; rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
      zero_mem' := by simp
      add_mem' := fun {v₁ v₂} h1 h2 => by
        show _ * (v₁ + v₂) = (v₁ + v₂) * _; rw [mul_add, h1, h2, add_mul]
      algebraMap_mem' := fun c => (Algebra.commutes c dCas2).symm }
  have sc := sl2_dCas_comm ug2_rels.2.2.2.1 ug2_rels.2.2.2.2.1 ug2_rels.2.2.2.2.2
  have cross : ∀ x : Sl2U.{u}, UniversalEnvelopingAlgebra.ι ℂ ((x, 0) : G2.{u}) ∈ S := fun x => by
    let v : Ug2.{u} := UniversalEnvelopingAlgebra.ι ℂ ((x, 0) : G2.{u})
    have ce : Commute e2U v := (ug2_xc x eEl).symm
    have ch : Commute h2U v := (ug2_xc x hEl).symm
    have cf : Commute f2U v := (ug2_xc x fEl).symm
    exact (((Commute.mul_left (Commute.mul_left (Algebra.commute_algebraMap_left 2 v) cf) ce).add_left
      (Commute.mul_left (Algebra.commute_algebraMap_left 2⁻¹ v) (Commute.mul_left ch ch))).add_left
      ch).sub_left (Algebra.commute_algebraMap_left (3 / 2) v)
  have ht : S = ⊤ := uea_top S (fun g => by
    rw [g2_decomp g]; simp only [map_add, map_smul]
    exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
      (S.smul_mem (cross eEl) _) (S.smul_mem (cross hEl) _)) (S.smul_mem (cross fEl) _))
      (S.smul_mem sc.1 _)) (S.smul_mem sc.2.1 _)) (S.smul_mem sc.2.2 _))
  have hu : u ∈ S := by rw [ht]; trivial
  exact hu

noncomputable def casEig (μ : ℂ) : ℂ := 2⁻¹ * μ ^ 2 + μ - 3 / 2

lemma dCas_on_hw {e h f : Ug2.{u}} {M : Type u} [AddCommGroup M] [Module Ug2.{u} M]
    {μ : ℂ} {z : M} (hh : h • z = algebraMap ℂ Ug2.{u} μ • z) (he : e • z = 0) :
    dCas e h f • z = algebraMap ℂ Ug2.{u} (casEig μ) • z := by
  have hfe : (algebraMap ℂ Ug2.{u} 2 * f * e) • z = 0 := by rw [mul_smul, he, smul_zero]
  have hh2 : (algebraMap ℂ Ug2.{u} 2⁻¹ * (h * h)) • z =
      algebraMap ℂ Ug2.{u} (2⁻¹ * μ ^ 2) • z := by
    rw [mul_smul, mul_smul, hh, ← mul_smul h, ← Algebra.commutes μ h, mul_smul, hh,
      ← mul_smul, ← map_mul, ← mul_smul, ← map_mul, sq, mul_assoc]
  simp only [dCas, casEig, sub_smul, add_smul, hfe, hh2, hh, zero_add, map_sub, map_add]

lemma dCas_list_annih {e h f : Ug2.{u}} (hdc : ∀ u : Ug2.{u}, Commute (dCas e h f) u)
    (hhe : h * e - e * h = algebraMap ℂ Ug2 2 * e)
    {M : Type u} [AddCommGroup M] [Module Ug2.{u} M]
    (R : ℕ) : ∀ {μ : ℂ} {z : M}, h • z = algebraMap ℂ Ug2.{u} μ • z → (e ^ R) • z = 0 →
    (aeval (dCas e h f)
      (((List.range R).map (fun r : ℕ => X - C (casEig (μ + 2 * (r : ℂ))))).prod)) • z = 0 := by
  induction R with
  | zero => intro _ _ _ h0; simpa using h0
  | succ R ih =>
    intro μ z hh he
    rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, map_mul, mul_smul]
    set w := (aeval (dCas e h f) (X - C (casEig (μ + 2 * (R : ℂ))))) • z
    have hw_eq : w = dCas e h f • z - algebraMap ℂ Ug2 (casEig (μ + 2 * (R : ℂ))) • z := by
      simp [w, sub_smul, Algebra.algebraMap_eq_smul_one]
    have hhw : h • w = algebraMap ℂ Ug2 μ • w := by
      rw [hw_eq, smul_sub, ← mul_smul h, ← (hdc h).eq, mul_smul, hh,
        ← mul_smul (dCas e h f), ← Algebra.commutes μ (dCas e h f), mul_smul,
        ← mul_smul h, ← Algebra.commutes _ h, mul_smul, hh,
        ← mul_smul (algebraMap ℂ Ug2 (casEig (μ + 2 * (R : ℂ)))), ← map_mul, mul_comm _ μ, map_mul, mul_smul, ← smul_sub]
    have heR_wt : h • ((e ^ R) • z) = algebraMap ℂ Ug2 (μ + 2 * (R : ℂ)) • ((e ^ R) • z) := by
      rw [← mul_smul, sl2_h_mul_e_pow hhe R, mul_smul, add_smul, hh, ← add_smul, ← map_add,
        ← mul_smul, ← Algebra.commutes, mul_smul]
    have heR_e : e • ((e ^ R) • z) = 0 := by rw [← mul_smul, ← pow_succ']; exact he
    have hew : (e ^ R) • w = 0 := by
      rw [hw_eq, smul_sub, ← mul_smul (e ^ R), ← (hdc (e ^ R)).eq, mul_smul,
        dCas_on_hw heR_wt heR_e, ← mul_smul (e ^ R), ← Algebra.commutes _ (e ^ R), mul_smul,
        sub_self]
    exact ih hhw hew

lemma bezout_cas_proj (d : Ug2.{u}) (hd : ∀ u : Ug2.{u}, Commute d u)
    {M N : Type u} [AddCommGroup M] [Module Ug2.{u} M] [AddCommGroup N] [Module Ug2.{u} N]
    (φ : M →ₗ[Ug2.{u}] N) (z : M) (l : List ℂ)
    (hann : (aeval d ((l.map (fun c => X - C c)).prod)) • z = 0)
    (hφ : (d ^ 2) • φ z = 0) :
    ∃ (z' : M) (K : ℕ),
      (d ^ K) • z' = 0 ∧
      φ z' = φ z ∧
      (∀ (t : Ug2.{u}) (c : ℂ), t • z = algebraMap ℂ Ug2.{u} c • z →
        t • z' = algebraMap ℂ Ug2.{u} c • z') ∧
      (∀ t : Ug2.{u}, t • z = 0 → t • z' = 0) := by
  classical
  have hsplit : ∀ L : List ℂ, ∃ (a : ℕ) (G : Polynomial ℂ),
      (L.map (fun c => X - C c)).prod = X ^ a * G ∧ IsCoprime X G := by
    intro L; induction L with
    | nil => exact ⟨0, 1, by simp, isCoprime_one_right⟩
    | cons c L ih =>
      obtain ⟨a, G, heq, hcop⟩ := ih
      by_cases hc : c = 0
      · subst hc; refine ⟨a + 1, G, ?_, hcop⟩
        simp only [List.map_cons, List.prod_cons, map_zero, sub_zero, heq, pow_succ', mul_assoc]
      · refine ⟨a, (X - C c) * G, ?_, IsCoprime.mul_right ?_ hcop⟩
        · simp only [List.map_cons, List.prod_cons, heq]; ring
        · refine ⟨C c⁻¹, C (-c⁻¹), ?_⟩
          have : C c⁻¹ * X + C (-c⁻¹) * (X - C c) = C (c⁻¹ * c) := by
            rw [map_neg, map_mul]; ring
          rw [this, inv_mul_cancel₀ hc, map_one]
  obtain ⟨a, G, hprod, hcop⟩ := hsplit l
  let K := max a 2
  obtain ⟨u, v, huv⟩ := IsCoprime.pow_left (m := K) hcop
  let Q : Polynomial ℂ := v * G
  have hcomm_Q : ∀ t : Ug2.{u}, Commute (aeval d Q) t := fun t => by
    refine Polynomial.induction_on' Q (fun p q hp hq => by rw [map_add]; exact hp.add_left hq)
      (fun n c => ?_)
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (Algebra.commute_algebraMap_left c t).mul_left ((hd t).pow_left n)
  refine ⟨aeval d Q • z, K, ?_, ?_, ?_, ?_⟩
  · have hdiv : X ^ K * Q = (v * X ^ (K - a)) * (l.map (fun c => X - C c)).prod := by
      rw [hprod]
      have hpow : X ^ (K - a) * X ^ a = (X : Polynomial ℂ) ^ K := by
        rw [← pow_add, show K - a + a = K from by omega]
      calc X ^ K * (v * G) = v * (X ^ K * G) := by ring
        _ = v * ((X ^ (K - a) * X ^ a) * G) := by rw [hpow]
        _ = (v * X ^ (K - a)) * (X ^ a * G) := by ring
    have hdK : d ^ K * aeval d Q = aeval d (X ^ K * Q) := ((map_mul (aeval d) (X ^ K) Q).trans (by rw [map_pow, aeval_X])).symm
    rw [← mul_smul, hdK, hdiv, map_mul, mul_smul, hann, smul_zero]
  · have h1Q : 1 - Q = (u * X ^ (K - 2)) * X ^ 2 := by
      have hpow : X ^ (K - 2) * X ^ 2 = (X : Polynomial ℂ) ^ K := by
        rw [← pow_add, show K - 2 + 2 = K from by omega]
      have : 1 - Q = u * X ^ K := (eq_sub_of_add_eq huv).symm
      rw [this, ← hpow, mul_assoc]
    apply eq_of_sub_eq_zero; rw [← neg_eq_zero, neg_sub, map_smul]
    have : φ z - aeval d Q • φ z = aeval d (1 - Q) • φ z := by rw [map_sub, map_one, sub_smul, one_smul]
    rw [this, h1Q, map_mul, map_pow, aeval_X, mul_smul, hφ, smul_zero]
  · intro t c ht
    rw [← mul_smul, ← (hcomm_Q t).eq, mul_smul, ht, ← mul_smul, ← Algebra.commutes c, mul_smul]
  · intro t ht
    rw [← mul_smul, ← (hcomm_Q t).eq, mul_smul, ht, smul_zero]

lemma casEig_three_add_two_ne (t : ℕ) : casEig (3 + 2 * (t : ℂ)) ≠ 0 := by
  have hre : (casEig (3 + 2 * (t : ℂ))).re = 6 + 8 * (t : ℝ) + 2 * (t : ℝ) ^ 2 := by
    have : casEig (3 + 2 * (t : ℂ)) = ((6 + 8 * (t : ℝ) + 2 * (t : ℝ) ^ 2 : ℝ) : ℂ) := by
      simp only [casEig]; push_cast; ring
    rw [this, Complex.ofReal_re]
  intro h; rw [h, Complex.zero_re] at hre
  have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  nlinarith

lemma hw_zero_of_cas_nilp {e h f : Ug2.{u}}
    (hdc : ∀ u : Ug2.{u}, Commute (dCas e h f) u)
    (hhe : h * e - e * h = algebraMap ℂ Ug2 2 * e)
    {M : Type u} [AddCommGroup M] [Module Ug2.{u} M]
    {w : M} {K R : ℕ} (hw : h • w = algebraMap ℂ Ug2.{u} 3 • w)
    (hc : (dCas e h f ^ K) • w = 0) (heR : (e ^ R) • w = 0) : w = 0 := by
  induction R generalizing w with
  | zero => simpa using heR
  | succ R ih =>
    have hw1 : h • (e • w) = algebraMap ℂ Ug2 3 • (e • w) → False ∨ True := fun _ => Or.inr trivial

    have htop_e : e • ((e ^ R) • w) = 0 := by rw [← mul_smul, ← pow_succ']; exact heR
    have htop_h : h • ((e ^ R) • w) =
        algebraMap ℂ Ug2 (3 + 2 * (R : ℂ)) • ((e ^ R) • w) := by
      rw [← mul_smul, sl2_h_mul_e_pow hhe R, mul_smul, add_smul, hw, ← add_smul, ← map_add,
        ← mul_smul, ← Algebra.commutes, mul_smul]
    have hpow : ∀ n : ℕ, (dCas e h f ^ n) • ((e ^ R) • w) =
        algebraMap ℂ Ug2 (casEig (3 + 2 * (R : ℂ)) ^ n) • ((e ^ R) • w) := by
      intro n; induction n with
      | zero => simp
      | succ n ihn =>
        rw [pow_succ', mul_smul, ihn, ← mul_smul (dCas e h f),
          ← Algebra.commutes _ (dCas e h f), mul_smul,
          dCas_on_hw htop_h htop_e, ← mul_smul, ← map_mul, pow_succ]
    have h0 : algebraMap ℂ Ug2 (casEig (3 + 2 * (R : ℂ)) ^ K) • ((e ^ R) • w) = 0 := by
      rw [← hpow K, ← mul_smul, ((hdc (e ^ R)).pow_left K).eq, mul_smul, hc, smul_zero]
    have hne : casEig (3 + 2 * (R : ℂ)) ^ K ≠ 0 := pow_ne_zero K (casEig_three_add_two_ne R)
    have heR0 : (e ^ R) • w = 0 := by
      have h1 := congrArg (algebraMap ℂ Ug2 (casEig (3 + 2 * (R : ℂ)) ^ K)⁻¹ • ·) h0
      rwa [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at h1
    exact ih hw hc heR0

lemma sl2_rels_of_cas_nilp {e h f : Ug2.{u}}
    (hdc : ∀ u : Ug2.{u}, Commute (dCas e h f) u)
    (hhe : h * e - e * h = algebraMap ℂ Ug2 2 * e)
    (hef : e * f - f * e = h)
    {M : Type u} [AddCommGroup M] [Module Ug2.{u} M]
    (s : Bool) {z : M} {K : ℕ}
    (hh : h • z = algebraMap ℂ Ug2.{u} (sWt s) • z)
    (hc : (dCas e h f ^ K) • z = 0)
    (hnil : ∀ (w : M) (ν : ℂ), h • w = algebraMap ℂ Ug2.{u} ν • w → ∃ R, (e ^ R) • w = 0) :
    match s with
    | false => e • z = 0
    | true => (e ^ 3) • z = 0 ∧ f • ((e ^ 2) • z) = e • z := by
  have he_wt : ∀ n : ℕ, h • ((e ^ n) • z) =
      algebraMap ℂ Ug2 (sWt s + 2 * (n : ℂ)) • ((e ^ n) • z) := fun n => by
    rw [← mul_smul, sl2_h_mul_e_pow hhe n, mul_smul, add_smul, hh, ← add_smul, ← map_add,
      ← mul_smul, ← Algebra.commutes, mul_smul]
  have he_cas : ∀ n : ℕ, (dCas e h f ^ K) • ((e ^ n) • z) = 0 := fun n => by
    rw [← mul_smul, ((hdc (e ^ n)).pow_left K).eq, mul_smul, hc, smul_zero]
  cases s with
  | false =>
    have hw : h • (e • z) = algebraMap ℂ Ug2 3 • (e • z) := by
      have := he_wt 1; rw [pow_one] at this; convert this using 2; norm_num [sWt]
    obtain ⟨R, hR⟩ := hnil (e • z) 3 hw
    exact hw_zero_of_cas_nilp hdc hhe hw (by simpa using he_cas 1) hR
  | true =>
    have hw3 : h • ((e ^ 3) • z) = algebraMap ℂ Ug2 3 • ((e ^ 3) • z) := by
      convert he_wt 3 using 2; norm_num [sWt]
    obtain ⟨R, hR⟩ := hnil ((e ^ 3) • z) 3 hw3
    have he3 : (e ^ 3) • z = 0 := hw_zero_of_cas_nilp hdc hhe hw3 (he_cas 3) hR
    refine ⟨he3, ?_⟩
    set u := f • ((e ^ 2) • z) - e • z
    have heu : e • u = 0 := by
      have h2w : h • ((e ^ 2) • z) = (e ^ 2) • z := by
        have := he_wt 2
        rw [show sWt true + 2 * ((2 : ℕ) : ℂ) = 1 from by norm_num [sWt], map_one, one_smul] at this
        exact this
      rw [smul_sub, ← mul_smul e f, eq_add_of_sub_eq' hef, add_smul, mul_smul, ← mul_smul e,
        ← pow_succ', he3, smul_zero, zero_add, h2w, ← mul_smul, ← sq, sub_self]
    have h1 : h • (e • z) = algebraMap ℂ Ug2 (-1) • (e • z) := by
      have := he_wt 1
      rw [pow_one, show sWt true + 2 * ((1 : ℕ) : ℂ) = -1 from by norm_num [sWt]] at this
      exact this
    have hd1 : dCas e h f • (e • z) = algebraMap ℂ Ug2 2 • u := by
      have hh2 : (algebraMap ℂ Ug2 2⁻¹ * (h * h)) • (e • z) =
          algebraMap ℂ Ug2 (2⁻¹ : ℂ) • (e • z) := by
        rw [mul_smul, mul_smul, h1, ← mul_smul h, ← Algebra.commutes (-1 : ℂ) h, mul_smul, h1,
          ← mul_smul, ← map_mul, ← mul_smul, ← map_mul]; congr 2; norm_num
      have hfe : (algebraMap ℂ Ug2 2 * f * e) • (e • z) =
          algebraMap ℂ Ug2 2 • (f • ((e ^ 2) • z)) := by
        rw [mul_smul, mul_smul, ← mul_smul e e, ← sq]
      have hsc : algebraMap ℂ Ug2 ((2⁻¹ : ℂ) + (-1) - 3 / 2) = -algebraMap ℂ Ug2 2 := by
        rw [← map_neg]; congr 1; norm_num
      simp only [dCas, sub_smul, add_smul, hfe, hh2, h1]
      rw [show algebraMap ℂ Ug2 2 • (f • ((e ^ 2) • z)) + algebraMap ℂ Ug2 2⁻¹ • (e • z) +
            algebraMap ℂ Ug2 (-1) • (e • z) - algebraMap ℂ Ug2 (3 / 2) • (e • z) =
            algebraMap ℂ Ug2 2 • (f • ((e ^ 2) • z)) +
            algebraMap ℂ Ug2 ((2⁻¹ : ℂ) + (-1) - 3 / 2) • (e • z) by
            rw [map_sub, map_add, sub_smul, add_smul]; abel,
        hsc, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    have hhu : h • u = algebraMap ℂ Ug2 (-1) • u := by
      have e0 := congrArg (h • ·) hd1
      rw [← mul_smul h, ← (hdc h).eq, mul_smul, h1, ← mul_smul (dCas e h f),
        ← Algebra.commutes (-1 : ℂ), mul_smul, hd1, ← mul_smul h, ← Algebra.commutes (2 : ℂ) h,
        mul_smul, ← mul_smul, ← map_mul, mul_comm (-1 : ℂ) 2, map_mul, mul_smul] at e0
      have e1 := congrArg (algebraMap ℂ Ug2 2⁻¹ • ·) e0
      change algebraMap ℂ Ug2 2⁻¹ • (algebraMap ℂ Ug2 2 • (algebraMap ℂ Ug2 (-1) • u)) =
        algebraMap ℂ Ug2 2⁻¹ • (algebraMap ℂ Ug2 2 • (h • u)) at e1
      have h21 : ∀ z : M, algebraMap ℂ Ug2 2⁻¹ • (algebraMap ℂ Ug2 2 • z) = z := fun z => by
        rw [← mul_smul, ← map_mul, show (2⁻¹ * 2 : ℂ) = 1 by norm_num, map_one, one_smul]
      rw [h21, h21] at e1
      exact e1.symm
    have hdu : ∀ n : ℕ, (dCas e h f ^ n) • u = algebraMap ℂ Ug2 ((-2 : ℂ) ^ n) • u := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_smul, ih, ← mul_smul (dCas e h f),
          ← Algebra.commutes _ (dCas e h f), mul_smul, dCas_on_hw hhu heu,
          show casEig (-1) = -2 from by norm_num [casEig], ← mul_smul, ← map_mul, pow_succ]
    have h0 : algebraMap ℂ Ug2 (2 * (-2 : ℂ) ^ K) • u = 0 := by
      have hK1 : (dCas e h f ^ (K + 1)) • (e • z) = 0 := by
        rw [pow_succ', mul_smul, show e • z = (e ^ 1) • z by rw [pow_one], he_cas 1, smul_zero]
      rwa [pow_succ, mul_smul, hd1, ← mul_smul (dCas e h f ^ K),
        ← Algebra.commutes (2 : ℂ) (dCas e h f ^ K), mul_smul, hdu K,
        ← mul_smul, ← map_mul] at hK1
    have hne : (2 : ℂ) * (-2 : ℂ) ^ K ≠ 0 :=
      mul_ne_zero two_ne_zero (pow_ne_zero K (by norm_num))
    have hu0 : u = 0 := by
      have e1 := congrArg (algebraMap ℂ Ug2 ((2 : ℂ) * (-2 : ℂ) ^ K)⁻¹ • ·) h0
      rwa [smul_zero, ← mul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at e1
    exact sub_eq_zero.mp hu0

lemma q1_left_mul_op {e h f : Ug2.{u}}
    (hhe : h * e - e * h = algebraMap ℂ Ug2 2 * e)
    (hhf : h * f - f * h = algebraMap ℂ Ug2 (-2) * f)
    (hef : e * f - f * e = h)
    {M : Type u} [AddCommGroup M] [Module Ug2.{u} M]
    (s : Bool) {w : M} (hw : h • w = algebraMap ℂ Ug2.{u} (sWt s) • w)
    (hrel : match s with
      | false => e • w = 0
      | true => (e ^ 3) • w = 0 ∧ f • ((e ^ 2) • w) = e • w)
    (lop : (QIdx s →₀ ℂ) →+ M)
    (hlop : ∀ i c, lop (single i c) = algebraMap ℂ Ug2.{u} c • (q1Op e f s i • w))
    (i : QIdx s) :
    e • (q1Op e f s i • w) = lop (q1E s (single i 1)) ∧
    h • (q1Op e f s i • w) = lop (q1H s (single i 1)) ∧
    f • (q1Op e f s i • w) = lop (q1F s (single i 1)) := by
  have he_verma : ∀ {v : M} (hv0 : e • v = 0) (hvh : h • v = algebraMap ℂ Ug2 1 • v) (k : ℕ),
      e • ((f ^ k) • v) =
        if k = 0 then 0 else algebraMap ℂ Ug2 ((k : ℂ) * (2 - (k : ℂ))) • ((f ^ (k - 1)) • v) := by
    intro v hv0 hvh k
    cases k with
    | zero => simpa using hv0
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← mul_smul]
      rw [sl2_e_mul_f_pow hhf hef k, add_smul, mul_smul, hv0, smul_zero, zero_add,
        mul_smul, mul_smul, sub_smul, hvh, ← sub_smul, ← map_sub,
        ← mul_smul (f ^ k), ← Algebra.commutes _ (f ^ k), mul_smul, ← mul_smul, ← map_mul]
      rw [mul_smul]; exact congrArg (· • (f ^ k) • v) (congrArg (algebraMap ℂ Ug2) (by push_cast; ring))
  have hh_f : ∀ {v : M} {ν : ℂ} (hvh : h • v = algebraMap ℂ Ug2 ν • v) (k : ℕ),
      h • ((f ^ k) • v) = algebraMap ℂ Ug2 (ν - 2 * (k : ℂ)) • ((f ^ k) • v) := by
    intro v ν hvh k
    rw [← mul_smul, sl2_h_mul_f_pow hhf k, mul_smul, add_smul, hvh, ← add_smul, ← map_add,
      ← mul_smul (f ^ k), ← Algebra.commutes _ (f ^ k), mul_smul]
    congr 2; ring
  cases s with
  | false =>
    refine ⟨?_, ?_, ?_⟩
    · rw [q1Op, he_verma hrel hw i]
      cases i with
      | zero => simp [q1E, vE, mk1_s]
      | succ k =>
        dsimp [q1E, vE]; rw [mk1_s, one_smul, if_neg (Nat.succ_ne_zero k),
          Nat.add_sub_cancel, Finsupp.smul_single, smul_eq_mul, mul_one, hlop, q1Op]
        congr 2; ring
    · dsimp [q1H, vH]; rw [mk1_s, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
        hlop, q1Op, hh_f hw i, sWt]
    · dsimp [q1F, vF]; rw [mk1_s, one_smul, hlop, map_one, one_smul, q1Op, q1Op,
        ← mul_smul, ← pow_succ']
  | true =>
    have hw2_e : e • ((e ^ 2) • w) = 0 := by rw [← mul_smul, ← pow_succ']; exact hrel.1
    have hw2_h : h • ((e ^ 2) • w) = algebraMap ℂ Ug2 1 • ((e ^ 2) • w) := by
      rw [← mul_smul, sl2_h_mul_e_pow hhe 2, mul_smul, add_smul, hw, ← add_smul, ← map_add,
        ← mul_smul (e ^ 2), ← Algebra.commutes _ (e ^ 2), mul_smul]
      congr 2; norm_num [sWt]
    rcases i with k | m
    · refine ⟨?_, ?_, ?_⟩
      · rw [q1Op, mul_smul, he_verma hw2_e hw2_h k]
        cases k with
        | zero => dsimp [q1E]; rw [mk1_s]; simp
        | succ k =>
          rw [q1E, mk1_s, one_smul]; dsimp only
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finsupp.smul_single,
            smul_eq_mul, mul_one, hlop, q1Op, mul_smul]
      · rw [q1H, mk1_s, one_smul]; dsimp only; rw [ Finsupp.smul_single, smul_eq_mul, mul_one,
          hlop (Sum.inl k), q1Op, mul_smul, hh_f hw2_h k]
      · rw [q1F, mk1_s, one_smul]; dsimp only; rw [ hlop (Sum.inl (k + 1)), map_one, one_smul,
          q1Op, q1Op, ← mul_smul, ← mul_assoc, ← pow_succ']
    · refine ⟨?_, ?_, ?_⟩
      · cases m with
        | zero =>
          rw [q1Op, pow_zero, one_smul, q1E, mk1_s, one_smul]; dsimp only
          rw [if_pos rfl,
            add_zero, hlop (Sum.inl 1), map_one, one_smul, q1Op, pow_one, mul_smul, hrel.2]
        | succ m =>
          rw [q1E, mk1_s, one_smul]; dsimp only
          rw [if_neg (Nat.succ_ne_zero m),
            Nat.add_sub_cancel, lop.map_add, Finsupp.smul_single, smul_eq_mul, mul_one,
            hlop (Sum.inl (m + 2)), hlop (Sum.inr m), map_one, one_smul, q1Op, q1Op, q1Op,
            ← mul_smul e, sl2_e_mul_f_pow hhf hef m, add_smul]
          congr 1
          · rw [mul_smul, ← hrel.2, ← mul_smul, ← mul_smul, show f ^ (m + 1) * f = f ^ (m + 2) from (pow_succ f (m + 1)).symm]
          · rw [mul_smul, mul_smul, sub_smul, hw, ← sub_smul, ← map_sub,
              ← mul_smul (f ^ m), ← Algebra.commutes _ (f ^ m), mul_smul, ← mul_smul, ← map_mul]
            congr 2; simp only [sWt]; push_cast; ring
      · rw [q1H, mk1_s, one_smul]; dsimp only; rw [ Finsupp.smul_single, smul_eq_mul, mul_one,
          hlop (Sum.inr m), q1Op, hh_f hw m, sWt]
      · rw [q1F, mk1_s, one_smul]; dsimp only; rw [ hlop (Sum.inr (m + 1)), map_one, one_smul,
          q1Op, q1Op, ← mul_smul, ← pow_succ']

lemma qMod_hom_of_cas (s₁ s₂ : Bool) (M : propO.{u}.FullSubcategory) (z : M.obj) (K₁ K₂ : ℕ)
    (hwt : IsJE h1U.{u} h2U.{u} (sWt s₁, sWt s₂) z)
    (hc₁ : (dCas1.{u} ^ K₁) • z = 0) (hc₂ : (dCas2.{u} ^ K₂) • z = 0) :
    ∃ φ : QMod.{u} s₁ s₂ →ₗ[Ug2.{u}] M.obj, φ (qGen s₁ s₂) = z := by
  have hrel₁ := sl2_rels_of_cas_nilp dCas1_central ug2_rels.1 ug2_rels.2.2.1 s₁ hwt.1 hc₁
    (fun w ν hw => by
      obtain ⟨S, _, hsum⟩ := wtProj_finset_sum (propO_hss M) w
      have hR : ∀ μ : ℂ × ℂ, ∃ R, (e1U.{u} ^ R) • wtProj (propO_hss M) μ w = 0 :=
        fun μ => (exists_e_pow_zero_of_propO M (wtProj_isJointEig (propO_hss M) μ w)).1
      classical
      let Rmax : ℕ := S.sup (fun μ => Classical.choose (hR μ))
      refine ⟨Rmax, ?_⟩
      conv_lhs => rw [← hsum]
      rw [Finset.smul_sum]; refine Finset.sum_eq_zero (fun μ hμ => ?_)
      have hle : Classical.choose (hR μ) ≤ Rmax := Finset.le_sup (f := fun κ => Classical.choose (hR κ)) hμ
      rw [show Rmax = (Rmax - Classical.choose (hR μ)) + Classical.choose (hR μ) from
        by omega, pow_add, mul_smul, choose_spec (hR μ), smul_zero])
  have hrel₂ := sl2_rels_of_cas_nilp dCas2_central ug2_rels.2.2.2.1 ug2_rels.2.2.2.2.2 s₂ hwt.2 hc₂
    (fun w ν hw => by
      obtain ⟨S, _, hsum⟩ := wtProj_finset_sum (propO_hss M) w
      have hR : ∀ μ : ℂ × ℂ, ∃ R, (e2U.{u} ^ R) • wtProj (propO_hss M) μ w = 0 :=
        fun μ => (exists_e_pow_zero_of_propO M (wtProj_isJointEig (propO_hss M) μ w)).2
      classical
      let Rmax : ℕ := S.sup (fun μ => Classical.choose (hR μ))
      refine ⟨Rmax, ?_⟩
      conv_lhs => rw [← hsum]
      rw [Finset.smul_sum]; refine Finset.sum_eq_zero (fun μ hμ => ?_)
      have hle : Classical.choose (hR μ) ≤ Rmax := Finset.le_sup (f := fun κ => Classical.choose (hR κ)) hμ
      rw [show Rmax = (Rmax - Classical.choose (hR μ)) + Classical.choose (hR μ) from
        by omega, pow_add, mul_smul, choose_spec (hR μ), smul_zero])
  have hop_comm : ∀ (i₁ : QIdx s₁) (i₂ : QIdx s₂),
      (∀ x : Sl2U.{u}, Commute (UniversalEnvelopingAlgebra.ι ℂ ((x, 0) : G2.{u}))
        (q1Op e2U.{u} f2U.{u} s₂ i₂)) ∧
      (∀ y : Sl2U.{u}, Commute (UniversalEnvelopingAlgebra.ι ℂ ((0, y) : G2.{u}))
        (q1Op e1U.{u} f1U.{u} s₁ i₁)) := fun i₁ i₂ =>
    ⟨fun x => by
      have ce : Commute (UniversalEnvelopingAlgebra.ι ℂ ((x, 0) : G2.{u})) e2U :=
        ug2_xc x eEl
      have cf : Commute (UniversalEnvelopingAlgebra.ι ℂ ((x, 0) : G2.{u})) f2U :=
        ug2_xc x fEl
      cases s₂ with
      | false => exact cf.pow_right i₂
      | true => rcases i₂ with k | m
                · exact (cf.pow_right k).mul_right (ce.pow_right 2)
                · exact cf.pow_right m,
     fun y => by
      have ce : Commute (UniversalEnvelopingAlgebra.ι ℂ ((0, y) : G2.{u})) e1U :=
        (ug2_xc eEl y).symm
      have cf : Commute (UniversalEnvelopingAlgebra.ι ℂ ((0, y) : G2.{u})) f1U :=
        (ug2_xc fEl y).symm
      cases s₁ with
      | false => exact cf.pow_right i₁
      | true => rcases i₁ with k | m
                · exact (cf.pow_right k).mul_right (ce.pow_right 2)
                · exact cf.pow_right m⟩
  let lop : (QIdx s₁ × QIdx s₂ →₀ ℂ) →+ M.obj :=
    Finsupp.liftAddHom (fun p =>
      { toFun := fun c : ℂ =>
          algebraMap ℂ Ug2 c • ((q1Op e1U f1U s₁ p.1 * q1Op e2U f2U s₂ p.2) • z)
        map_zero' := by simp
        map_add' := fun c d => by rw [map_add, add_smul] })
  let fn : QMod.{u} s₁ s₂ → M.obj := fun x => lop x.down
  have hcsm : ∀ (c : ℂ) x, fn (algebraMap ℂ Ug2 c • x) = algebraMap ℂ Ug2 c • fn x := fun c x => by
    rw [qMod_csmul]
    exact @Finsupp.induction_linear _ _ _ (fun a => lop (c • a) = algebraMap ℂ Ug2 c • lop a)
      x.down (by simp)
      (fun a b ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb])
      (fun p d => by simp [lop, map_mul, mul_smul])
  have hgen : ∀ u : Ug2.{u},
      (∀ i₁ i₂, fn (u • qSingle i₁ i₂ 1) =
        u • ((q1Op e1U f1U s₁ i₁ * q1Op e2U f2U s₂ i₂) • z)) →
      ∀ x, fn (u • x) = u • fn x := fun u hu x =>
    qMod_ind (P := fun x => fn (u • x) = u • fn x)
      (by rw [smul_zero]; change lop 0 = u • lop 0; simp)
      (fun a b ha hb => by rw [smul_add]; exact (lop.map_add _ _).trans ((congrArg₂ (· + ·) ha hb).trans (by rw [← smul_add]; exact congrArg (u • ·) (lop.map_add a.down b.down).symm)))
      (fun i₁ i₂ c => by
        rw [qSingle_csmul, ← mul_smul, ← Algebra.commutes c u, mul_smul, hcsm, hcsm,
          ← mul_smul, ← Algebra.commutes c u, mul_smul, hu]
        simp [fn, lop, qSingle]) x
  have h1all : ∀ i₁ i₂,
      let lop₁ : (QIdx s₁ →₀ ℂ) →+ M.obj :=
        lop.comp (mapDomain.addMonoidHom (fun a => (a, i₂)))
      e1U.{u} • ((q1Op e1U f1U s₁ i₁ * q1Op e2U f2U s₂ i₂) • z) =
        lop₁ (q1E s₁ (single i₁ 1)) ∧
      h1U.{u} • ((q1Op e1U f1U s₁ i₁ * q1Op e2U f2U s₂ i₂) • z) =
        lop₁ (q1H s₁ (single i₁ 1)) ∧
      f1U.{u} • ((q1Op e1U f1U s₁ i₁ * q1Op e2U f2U s₂ i₂) • z) =
        lop₁ (q1F s₁ (single i₁ 1)) := by
    intro i₁ i₂
    set w := q1Op e2U.{u} f2U.{u} s₂ i₂ • z
    have c1e : Commute e1U.{u} (q1Op e2U f2U s₂ i₂) := (hop_comm i₁ i₂).1 eEl
    have c1h : Commute h1U.{u} (q1Op e2U f2U s₂ i₂) := (hop_comm i₁ i₂).1 hEl
    have c1f : Commute f1U.{u} (q1Op e2U f2U s₂ i₂) := (hop_comm i₁ i₂).1 fEl
    have hw : h1U.{u} • w = algebraMap ℂ Ug2 (sWt s₁) • w := by
      rw [← mul_smul, c1h.eq, mul_smul, hwt.1, ← mul_smul, ← Algebra.commutes (sWt s₁), mul_smul]
    have hrelw : match s₁ with
        | false => e1U.{u} • w = 0
        | true => (e1U.{u} ^ 3) • w = 0 ∧ f1U.{u} • ((e1U.{u} ^ 2) • w) = e1U.{u} • w := by
      cases s₁ with
      | false => rw [← mul_smul, c1e.eq, mul_smul, hrel₁, smul_zero]
      | true =>
        refine ⟨by rw [← mul_smul, (c1e.pow_left 3).eq, mul_smul, hrel₁.1, smul_zero], ?_⟩
        rw [← mul_smul, ← mul_smul, (c1f.mul_left (c1e.pow_left 2)).eq,
          mul_smul, mul_smul, hrel₁.2, ← mul_smul, c1e.symm.eq, mul_smul]
    simpa [mul_smul, w] using q1_left_mul_op ug2_rels.1 ug2_rels.2.1 ug2_rels.2.2.1 s₁ hw (by cases s₁ <;> exact hrelw)
      (lop.comp (mapDomain.addMonoidHom (fun a => (a, i₂))))
      (fun a c => by simp [lop, mul_smul, w]) i₁
  have h2all : ∀ i₁ i₂,
      let lop₂ : (QIdx s₂ →₀ ℂ) →+ M.obj :=
        lop.comp (mapDomain.addMonoidHom (fun b => (i₁, b)))
      e2U.{u} • ((q1Op e1U f1U s₁ i₁ * q1Op e2U f2U s₂ i₂) • z) =
        lop₂ (q1E s₂ (single i₂ 1)) ∧
      h2U.{u} • ((q1Op e1U f1U s₁ i₁ * q1Op e2U f2U s₂ i₂) • z) =
        lop₂ (q1H s₂ (single i₂ 1)) ∧
      f2U.{u} • ((q1Op e1U f1U s₁ i₁ * q1Op e2U f2U s₂ i₂) • z) =
        lop₂ (q1F s₂ (single i₂ 1)) := by
    intro i₁ i₂
    have c2e : Commute e2U.{u} (q1Op e1U f1U s₁ i₁) := (hop_comm i₁ i₂).2 eEl
    have c2h : Commute h2U.{u} (q1Op e1U f1U s₁ i₁) := (hop_comm i₁ i₂).2 hEl
    have c2f : Commute f2U.{u} (q1Op e1U f1U s₁ i₁) := (hop_comm i₁ i₂).2 fEl
    have hcomm12 : ∀ j₂, q1Op e1U.{u} f1U.{u} s₁ i₁ * q1Op e2U.{u} f2U.{u} s₂ j₂ =
        q1Op e2U.{u} f2U.{u} s₂ j₂ * q1Op e1U.{u} f1U.{u} s₁ i₁ := fun j₂ => by
      cases s₂ with
      | false => exact (c2f.symm.pow_right j₂).eq
      | true => rcases j₂ with k | m
                · exact ((c2f.symm.pow_right k).mul_right (c2e.symm.pow_right 2)).eq
                · exact (c2f.symm.pow_right m).eq
    set w := q1Op e1U.{u} f1U.{u} s₁ i₁ • z
    have hw : h2U.{u} • w = algebraMap ℂ Ug2 (sWt s₂) • w := by
      rw [← mul_smul, c2h.eq, mul_smul, hwt.2, ← mul_smul, ← Algebra.commutes (sWt s₂), mul_smul]
    have hrelw : match s₂ with
        | false => e2U.{u} • w = 0
        | true => (e2U.{u} ^ 3) • w = 0 ∧ f2U.{u} • ((e2U.{u} ^ 2) • w) = e2U.{u} • w := by
      cases s₂ with
      | false => rw [← mul_smul, c2e.eq, mul_smul, hrel₂, smul_zero]
      | true =>
        refine ⟨by rw [← mul_smul, (c2e.pow_left 3).eq, mul_smul, hrel₂.1, smul_zero], ?_⟩
        rw [← mul_smul, ← mul_smul, (c2f.mul_left (c2e.pow_left 2)).eq,
          mul_smul, mul_smul, hrel₂.2, ← mul_smul, c2e.symm.eq, mul_smul]
    have hres := q1_left_mul_op ug2_rels.2.2.2.1 ug2_rels.2.2.2.2.1 ug2_rels.2.2.2.2.2 s₂ hw (by cases s₂ <;> exact hrelw)
      (lop.comp (mapDomain.addMonoidHom (fun b => (i₁, b))))
      (fun b c => by simp only [AddMonoidHom.comp_apply, mapDomain.addMonoidHom_apply, mapDomain_single, lop, Finsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk, ZeroHom.coe_mk]; rw [hcomm12 b, mul_smul]) i₂
    simpa [hcomm12 i₂, mul_smul, w] using hres
  have hsmul : ∀ r : Ug2.{u}, ∀ x, fn (r • x) = r • fn x := by
    let S : Subalgebra ℂ Ug2.{u} :=
      { carrier := { u | ∀ x, fn (u • x) = u • fn x }
        one_mem' := fun _ => by simp
        mul_mem' := fun h1 h2 x => by rw [mul_smul, h1, h2, mul_smul]
        zero_mem' := fun _ => by rw [zero_smul, zero_smul]; exact map_zero lop
        add_mem' := fun h1 h2 x => by rw [add_smul, add_smul]; exact (h1 x ▸ h2 x ▸ lop.map_add _ _)
        algebraMap_mem' := hcsm }
    have ht : S = ⊤ := uea_top S (fun g => by
      rw [g2_decomp g]; simp only [map_add, map_smul]
      exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.add_mem
        (S.smul_mem (hgen e1U (fun i₁ i₂ => by
          rw [(qMod_act1 i₁ i₂ 1).1]; exact (h1all i₁ i₂).1.symm)) _)
        (S.smul_mem (hgen h1U (fun i₁ i₂ => by
          rw [(qMod_act1 i₁ i₂ 1).2.1]; exact (h1all i₁ i₂).2.1.symm)) _))
        (S.smul_mem (hgen f1U (fun i₁ i₂ => by
          rw [(qMod_act1 i₁ i₂ 1).2.2]; exact (h1all i₁ i₂).2.2.symm)) _))
        (S.smul_mem (hgen e2U (fun i₁ i₂ => by
          rw [(qMod_act2 i₁ i₂ 1).1]; exact (h2all i₁ i₂).1.symm)) _))
        (S.smul_mem (hgen h2U (fun i₁ i₂ => by
          rw [(qMod_act2 i₁ i₂ 1).2.1]; exact (h2all i₁ i₂).2.1.symm)) _))
        (S.smul_mem (hgen f2U (fun i₁ i₂ => by
          rw [(qMod_act2 i₁ i₂ 1).2.2]; exact (h2all i₁ i₂).2.2.symm)) _))
    intro r; have hr : r ∈ S := by rw [ht]; trivial
    exact hr
  refine ⟨{ toFun := fn, map_add' := fun x y => map_add lop x.down y.down, map_smul' := hsmul }, ?_⟩
  have hop1 : ∀ s : Bool, q1Op e1U.{u} f1U.{u} s (q1Gen s) = 1 := fun s => by
    cases s <;> simp [q1Op, q1Gen]
  have hop2 : ∀ s : Bool, q1Op e2U.{u} f2U.{u} s (q1Gen s) = 1 := fun s => by
    cases s <;> simp [q1Op, q1Gen]
  simp [qGen, qSingle, fn, lop, hop1, hop2]

lemma qGen_dCas_sq_zero (s₁ s₂ : Bool) :
    (dCas1.{u} ^ 2) • qGen.{u} s₁ s₂ = 0 ∧ (dCas2.{u} ^ 2) • qGen.{u} s₁ s₂ = 0 := by
  have hwt : IsJE h1U.{u} h2U.{u} (sWt s₁, sWt s₂) (qGen.{u} s₁ s₂) := by
    have := qSingle_isJointEig.{u} (q1Gen s₁) (q1Gen s₂) 1
    have eq : ∀ s, q1Wt s (q1Gen s) = sWt s := fun s => by cases s <;> simp [q1Wt, q1Gen, sWt]
    rwa [eq s₁, eq s₂] at this
  refine ⟨?_, ?_⟩
  · cases s₁ with
    | false =>
      have he : e1U.{u} • qGen.{u} false s₂ = 0 := by
        rw [qGen, (qMod_act1 _ _ _).1]; simp [q1Gen, q1E, vE, mk1_s]; rfl
      rw [sq, mul_smul, dCas1, dCas_on_hw hwt.1 he, show casEig (sWt false) = 0 from by
        norm_num [casEig, sWt], map_zero, zero_smul, smul_zero]
    | true =>
      have h1 : dCas1.{u} • qGen.{u} true s₂ = qSingle (Sum.inl 2) (q1Gen s₂) 2 := by
        have hfe : f1U.{u} • (e1U.{u} • qGen.{u} true s₂) = qSingle (Sum.inl 2) (q1Gen s₂) 1 := by
          rw [qGen, (qMod_act1 _ _ _).1]; simp only [q1Gen, q1E, mk1_s, one_smul,
            ↓reduceIte, add_zero, mapDomain_single]
          change f1U • qSingle (s₁ := true) (Sum.inl 1) (q1Gen s₂) 1 = _
          rw [(qMod_act1 _ _ _).2.2]; simp [q1F, mk1_s]; rfl
        have hrest : algebraMap ℂ Ug2 2⁻¹ • (h1U.{u} • (h1U.{u} • qGen.{u} true s₂)) +
            h1U.{u} • qGen.{u} true s₂ - algebraMap ℂ Ug2 (3 / 2) • qGen.{u} true s₂ = 0 := by
          rw [hwt.1, ← mul_smul h1U, ← Algebra.commutes (sWt true) h1U, mul_smul, hwt.1]
          simp only [← mul_smul, ← map_mul, ← add_smul, ← sub_smul, ← map_add, ← map_sub]
          have : (2⁻¹ * (sWt true * sWt true) + sWt true - 3 / 2 : ℂ) = 0 := by norm_num [sWt]
          rw [this, map_zero, zero_smul]
        calc dCas1.{u} • qGen.{u} true s₂
            = algebraMap ℂ Ug2 2 • (f1U • (e1U • qGen true s₂)) +
              (algebraMap ℂ Ug2 2⁻¹ • (h1U • (h1U • qGen true s₂)) +
               h1U • qGen true s₂ - algebraMap ℂ Ug2 (3 / 2) • qGen true s₂) := by
              simp only [dCas1, dCas, sub_smul, add_smul, mul_smul]; abel
          _ = qSingle (Sum.inl 2) (q1Gen s₂) 2 := by
              rw [hrest, add_zero, hfe, ← qSingle_csmul]
      have he2 : e1U.{u} • qSingle.{u} (s₁ := true) (Sum.inl 2) (q1Gen s₂) 2 = 0 := by
        rw [(qMod_act1 _ _ _).1]; simp [q1E, mk1_s]; rfl
      have hh2 := (qSingle_isJointEig.{u} (s₁ := true) (Sum.inl 2) (q1Gen s₂) 2).1
      dsimp only at hh2; rw [sq, mul_smul, h1, dCas1, dCas_on_hw hh2 he2,
        show casEig (q1Wt true (Sum.inl 2)) = 0 from by norm_num [casEig, q1Wt],
        map_zero, zero_smul]
  · cases s₂ with
    | false =>
      have he : e2U.{u} • qGen.{u} s₁ false = 0 := by
        rw [qGen, (qMod_act2 _ _ _).1]; simp [q1Gen, q1E, vE, mk1_s]; rfl
      rw [sq, mul_smul, dCas2, dCas_on_hw hwt.2 he, show casEig (sWt false) = 0 from by
        norm_num [casEig, sWt], map_zero, zero_smul, smul_zero]
    | true =>
      have h1 : dCas2.{u} • qGen.{u} s₁ true = qSingle (q1Gen s₁) (Sum.inl 2) 2 := by
        have hfe : f2U.{u} • (e2U.{u} • qGen.{u} s₁ true) = qSingle (q1Gen s₁) (Sum.inl 2) 1 := by
          rw [qGen, (qMod_act2 _ _ _).1]; simp only [q1Gen, q1E, mk1_s, one_smul,
            ↓reduceIte, add_zero, mapDomain_single]
          change f2U • qSingle (s₂ := true) (q1Gen s₁) (Sum.inl 1) 1 = _
          rw [(qMod_act2 _ _ _).2.2]; simp [q1F, mk1_s]; rfl
        have hrest : algebraMap ℂ Ug2 2⁻¹ • (h2U.{u} • (h2U.{u} • qGen.{u} s₁ true)) +
            h2U.{u} • qGen.{u} s₁ true - algebraMap ℂ Ug2 (3 / 2) • qGen.{u} s₁ true = 0 := by
          rw [hwt.2, ← mul_smul h2U, ← Algebra.commutes (sWt true) h2U, mul_smul, hwt.2]
          simp only [← mul_smul, ← map_mul, ← add_smul, ← sub_smul, ← map_add, ← map_sub]
          have : (2⁻¹ * (sWt true * sWt true) + sWt true - 3 / 2 : ℂ) = 0 := by norm_num [sWt]
          rw [this, map_zero, zero_smul]
        calc dCas2.{u} • qGen.{u} s₁ true
            = algebraMap ℂ Ug2 2 • (f2U • (e2U • qGen s₁ true)) +
              (algebraMap ℂ Ug2 2⁻¹ • (h2U • (h2U • qGen s₁ true)) +
               h2U • qGen s₁ true - algebraMap ℂ Ug2 (3 / 2) • qGen s₁ true) := by
              simp only [dCas2, dCas, sub_smul, add_smul, mul_smul]; abel
          _ = qSingle (q1Gen s₁) (Sum.inl 2) 2 := by
              rw [hrest, add_zero, hfe, ← qSingle_csmul]
      have he2 : e2U.{u} • qSingle.{u} (s₂ := true) (q1Gen s₁) (Sum.inl 2) 2 = 0 := by
        rw [(qMod_act2 _ _ _).1]; simp [q1E, mk1_s]; rfl
      have hh2 := (qSingle_isJointEig.{u} (s₂ := true) (q1Gen s₁) (Sum.inl 2) 2).2
      dsimp only at hh2; rw [sq, mul_smul, h1, dCas2, dCas_on_hw hh2 he2,
        show casEig (q1Wt true (Sum.inl 2)) = 0 from by norm_num [casEig, q1Wt],
        map_zero, zero_smul]

lemma qObj_projective (s₁ s₂ : Bool) : Projective (qObj.{u} s₁ s₂) := by
  refine ⟨fun {E W} f e he => ?_⟩
  have hsurj := surjective_of_epi_in_subcat isAb_propO e he
  have hgen_wt : IsJE h1U.{u} h2U.{u} (sWt s₁, sWt s₂) (qGen.{u} s₁ s₂) := by
    have := qSingle_isJointEig.{u} (q1Gen s₁) (q1Gen s₂) 1
    have eq : ∀ s, q1Wt s (q1Gen s) = sWt s := fun s => by cases s <;> simp [q1Wt, q1Gen, sWt]
    rwa [eq s₁, eq s₂] at this
  have hcas := qGen_dCas_sq_zero.{u} s₁ s₂
  obtain ⟨z_raw, hz_raw⟩ := hsurj (f.hom.hom (qGen s₁ s₂))
  let z₀ := wtProj (propO_hss E) (sWt s₁, sWt s₂) z_raw
  have hz₀_wt : IsJE h1U.{u} h2U.{u} (sWt s₁, sWt s₂) z₀ :=
    wtProj_isJointEig (propO_hss E) _ z_raw
  have hz₀_e : e.hom.hom z₀ = f.hom.hom (qGen s₁ s₂) := by
    rw [wtP_int (propO_hss E) (propO_hss W) e.hom.hom, hz_raw,
      wtProj_eq_self (propO_hss W) (isJointEig_map f.hom.hom hgen_wt)]
  obtain ⟨⟨R₁, hR₁⟩, _⟩ := exists_e_pow_zero_of_propO E hz₀_wt
  have hann₁ : (aeval dCas1.{u}
      ((((List.range R₁).map (fun r : ℕ => casEig (sWt s₁ + 2 * (r : ℂ)))).map
        (fun c => X - C c)).prod)) • z₀ = 0 := by
    rw [List.map_map]; exact dCas_list_annih dCas1_central ug2_rels.1 R₁ hz₀_wt.1 hR₁
  obtain ⟨z₁, K₁, hK₁, hz₁_e, hz₁_eig, _⟩ := bezout_cas_proj dCas1 dCas1_central e.hom.hom z₀ _
    hann₁ (by rw [hz₀_e]; exact (f.hom.hom.map_smul (dCas1 ^ 2) (qGen s₁ s₂)).symm.trans ((congrArg f.hom.hom hcas.1).trans f.hom.hom.map_zero))
  have hz₁_wt : IsJE h1U.{u} h2U.{u} (sWt s₁, sWt s₂) z₁ :=
    ⟨hz₁_eig h1U _ hz₀_wt.1, hz₁_eig h2U _ hz₀_wt.2⟩
  obtain ⟨_, ⟨R₂, hR₂⟩⟩ := exists_e_pow_zero_of_propO E hz₁_wt
  have hann₂ : (aeval dCas2.{u}
      ((((List.range R₂).map (fun r : ℕ => casEig (sWt s₂ + 2 * (r : ℂ)))).map
        (fun c => X - C c)).prod)) • z₁ = 0 := by
    rw [List.map_map]; exact dCas_list_annih dCas2_central ug2_rels.2.2.2.1 R₂ hz₁_wt.2 hR₂
  obtain ⟨z₂, K₂, hK₂, hz₂_e, hz₂_eig, hz₂_zero⟩ :=
    bezout_cas_proj dCas2 dCas2_central e.hom.hom z₁ _
      hann₂ (by rw [hz₁_e, hz₀_e]; exact (f.hom.hom.map_smul (dCas2 ^ 2) (qGen s₁ s₂)).symm.trans ((congrArg f.hom.hom hcas.2).trans f.hom.hom.map_zero))
  have hz₂_wt : IsJE h1U.{u} h2U.{u} (sWt s₁, sWt s₂) z₂ :=
    ⟨hz₂_eig h1U _ hz₁_wt.1, hz₂_eig h2U _ hz₁_wt.2⟩
  have hK₁' : (dCas1.{u} ^ K₁) • z₂ = 0 := hz₂_zero (dCas1 ^ K₁) hK₁
  obtain ⟨φ, hφ⟩ := qMod_hom_of_cas s₁ s₂ E z₂ K₁ K₂ hz₂_wt hK₁' hK₂
  refine ⟨homMk (ofHom φ),
    hom_ext _ (ModuleCat.hom_ext
      (qMod_hom_ext ?_))⟩
  change e.hom.hom (φ (qGen s₁ s₂)) = f.hom.hom (qGen s₁ s₂)
  rw [hφ, hz₂_e, hz₁_e, hz₀_e]

noncomputable def qInlFst {s₂ : Bool} : QMod.{u} false s₂ →ₗ[Ug2.{u}] QMod.{u} true s₂ := by
  let emb : QIdx false × QIdx s₂ → QIdx true × QIdx s₂ := fun p => (Sum.inl p.1, p.2)
  let f : QMod.{u} false s₂ →+ QMod.{u} true s₂ :=
    { toFun := fun x => ULift.up (x.down.mapDomain emb)
      map_zero' := ULift.ext _ _ (Finsupp.mapDomain_zero (f := emb))
      map_add' := fun a b => ULift.ext _ _ mapDomain_add }
  have hc : ∀ (c : ℂ) x, f (algebraMap ℂ Ug2 c • x) = algebraMap ℂ Ug2 c • f x :=
    fun c x => by simp only [qMod_csmul]; exact ULift.ext _ _ (mapDomain_smul c x.down)
  have hred : ∀ u : Ug2.{u},
      (∀ i₁ i₂, f (u • qSingle i₁ i₂ 1) = u • f (qSingle i₁ i₂ 1)) →
      ∀ x, f (u • x) = u • f x := fun u hu x =>
    qMod_ind (P := fun x => f (u • x) = u • f x) (by simp)
      (fun a b ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb])
      (fun i₁ i₂ c => by
        rw [qSingle_csmul, ← mul_smul, ← Algebra.commutes c u, mul_smul, hc, hu, hc,
          ← mul_smul, Algebra.commutes c u, mul_smul]) x
  have hf_s : ∀ i₁ i₂ c, f (qSingle i₁ i₂ c) = qSingle (Sum.inl i₁) i₂ c :=
    fun _ _ _ => ULift.ext _ _ mapDomain_single
  exact inter_linearMap_ug2 f hc
    (hred e1U (fun k i₂ => by
      rw [hf_s, (qMod_act1 (s₁ := false) k i₂ 1).1, (qMod_act1 (s₁ := true) (Sum.inl k) i₂ 1).1]
      change ULift.up (mapDomain emb _) = ULift.up _
      apply ULift.ext; cases k <;> simp [emb, q1E, vE, mk1_s]; congr 1; ring))
    (hred h1U (fun k i₂ => by
      rw [hf_s, (qMod_act1 (s₁ := false) k i₂ 1).2.1, (qMod_act1 (s₁ := true) (Sum.inl k) i₂ 1).2.1]
      change ULift.up (mapDomain emb _) = ULift.up _
      apply ULift.ext; simp [emb, q1H, vH, mk1_s, Finsupp.smul_single, Finsupp.mapDomain_sub]))
    (hred f1U (fun k i₂ => by
      rw [hf_s, (qMod_act1 (s₁ := false) k i₂ 1).2.2, (qMod_act1 (s₁ := true) (Sum.inl k) i₂ 1).2.2]
      change ULift.up (mapDomain emb _) = ULift.up _
      apply ULift.ext; simp [emb, q1F, vF, mk1_s]))
    (hred e2U (fun k i₂ => by
      rw [hf_s, (qMod_act2 (s₁ := false) k i₂ 1).1, (qMod_act2 (s₁ := true) (Sum.inl k) i₂ 1).1]
      change ULift.up (mapDomain emb _) = ULift.up _
      exact ULift.ext _ _ (by rw [← Finsupp.mapDomain_comp]; rfl)))
    (hred h2U (fun k i₂ => by
      rw [hf_s, (qMod_act2 (s₁ := false) k i₂ 1).2.1, (qMod_act2 (s₁ := true) (Sum.inl k) i₂ 1).2.1]
      change ULift.up (mapDomain emb _) = ULift.up _
      exact ULift.ext _ _ (by rw [← Finsupp.mapDomain_comp]; rfl)))
    (hred f2U (fun k i₂ => by
      rw [hf_s, (qMod_act2 (s₁ := false) k i₂ 1).2.2, (qMod_act2 (s₁ := true) (Sum.inl k) i₂ 1).2.2]
      change ULift.up (mapDomain emb _) = ULift.up _
      exact ULift.ext _ _ (by rw [← Finsupp.mapDomain_comp]; rfl)))

noncomputable def qInlSnd {s₁ : Bool} : QMod.{u} s₁ false →ₗ[Ug2.{u}] QMod.{u} s₁ true := by
  let emb : QIdx s₁ × QIdx false → QIdx s₁ × QIdx true := fun p => (p.1, Sum.inl p.2)
  let f : QMod.{u} s₁ false →+ QMod.{u} s₁ true :=
    { toFun := fun x => ULift.up (x.down.mapDomain emb)
      map_zero' := ULift.ext _ _ (Finsupp.mapDomain_zero (f := emb))
      map_add' := fun a b => ULift.ext _ _ mapDomain_add }
  have hc : ∀ (c : ℂ) x, f (algebraMap ℂ Ug2 c • x) = algebraMap ℂ Ug2 c • f x :=
    fun c x => by simp only [qMod_csmul]; exact ULift.ext _ _ (mapDomain_smul c x.down)
  have hred : ∀ u : Ug2.{u},
      (∀ i₁ i₂, f (u • qSingle i₁ i₂ 1) = u • f (qSingle i₁ i₂ 1)) →
      ∀ x, f (u • x) = u • f x := fun u hu x =>
    qMod_ind (P := fun x => f (u • x) = u • f x) (by simp)
      (fun a b ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb])
      (fun i₁ i₂ c => by
        rw [qSingle_csmul, ← mul_smul, ← Algebra.commutes c u, mul_smul, hc, hu, hc,
          ← mul_smul, Algebra.commutes c u, mul_smul]) x
  have hf_s : ∀ i₁ i₂ c, f (qSingle i₁ i₂ c) = qSingle i₁ (Sum.inl i₂) c :=
    fun _ _ _ => ULift.ext _ _ mapDomain_single
  exact inter_linearMap_ug2 f hc
    (hred e1U (fun i₁ k => by
      rw [hf_s, (qMod_act1 (s₂ := false) i₁ k 1).1, (qMod_act1 (s₂ := true) i₁ (Sum.inl k) 1).1]
      change ULift.up (mapDomain emb _) = ULift.up _
      exact ULift.ext _ _ (by rw [← Finsupp.mapDomain_comp]; rfl)))
    (hred h1U (fun i₁ k => by
      rw [hf_s, (qMod_act1 (s₂ := false) i₁ k 1).2.1, (qMod_act1 (s₂ := true) i₁ (Sum.inl k) 1).2.1]
      change ULift.up (mapDomain emb _) = ULift.up _
      exact ULift.ext _ _ (by rw [← Finsupp.mapDomain_comp]; rfl)))
    (hred f1U (fun i₁ k => by
      rw [hf_s, (qMod_act1 (s₂ := false) i₁ k 1).2.2, (qMod_act1 (s₂ := true) i₁ (Sum.inl k) 1).2.2]
      change ULift.up (mapDomain emb _) = ULift.up _
      exact ULift.ext _ _ (by rw [← Finsupp.mapDomain_comp]; rfl)))
    (hred e2U (fun i₁ k => by
      rw [hf_s, (qMod_act2 (s₂ := false) i₁ k 1).1, (qMod_act2 (s₂ := true) i₁ (Sum.inl k) 1).1]
      change ULift.up (mapDomain emb _) = ULift.up _
      apply ULift.ext; cases k <;> simp [emb, q1E, vE, mk1_s]; congr 1; ring))
    (hred h2U (fun i₁ k => by
      rw [hf_s, (qMod_act2 (s₂ := false) i₁ k 1).2.1, (qMod_act2 (s₂ := true) i₁ (Sum.inl k) 1).2.1]
      change ULift.up (mapDomain emb _) = ULift.up _
      apply ULift.ext; simp [emb, q1H, vH, mk1_s, Finsupp.smul_single, Finsupp.mapDomain_sub]))
    (hred f2U (fun i₁ k => by
      rw [hf_s, (qMod_act2 (s₂ := false) i₁ k 1).2.2, (qMod_act2 (s₂ := true) i₁ (Sum.inl k) 1).2.2]
      change ULift.up (mapDomain emb _) = ULift.up _
      apply ULift.ext; simp [emb, q1F, vF, mk1_s]))

noncomputable abbrev qInl1 : QMod.{u} false true →ₗ[Ug2.{u}] QMod.{u} true true := qInlFst
noncomputable abbrev qInl2 : QMod.{u} true false →ₗ[Ug2.{u}] QMod.{u} true true := qInlSnd
noncomputable abbrev qInl01 : QMod.{u} false false →ₗ[Ug2.{u}] QMod.{u} false true := qInlSnd
noncomputable abbrev qInl10 : QMod.{u} false false →ₗ[Ug2.{u}] QMod.{u} true false := qInlFst

noncomputable def qProjNeg3 : QMod.{u} true true →ₗ[Ug2.{u}] V2Mod.{u} (-3, -3) := by
  let lop : (QIdx true × QIdx true →₀ ℂ) →+ (ℕ × ℕ →₀ ℂ) :=
    Finsupp.liftAddHom (fun p => match p with
      | (Sum.inr m₁, Sum.inr m₂) =>
        { toFun := fun c => single (m₁, m₂) c
          map_zero' := single_zero _
          map_add' := fun c d => single_add _ c d }
      | (Sum.inl _, _) => 0
      | (Sum.inr _, Sum.inl _) => 0)
  let f : QMod.{u} true true →+ V2Mod.{u} (-3, -3) :=
    { toFun := fun x => ULift.up (lop x.down)
      map_zero' := ULift.ext _ _ (map_zero lop)
      map_add' := fun a b => ULift.ext _ _ (map_add lop a.down b.down) }
  have hc : ∀ (c : ℂ) x, f (algebraMap ℂ Ug2 c • x) = algebraMap ℂ Ug2 c • f x := fun c x => by
    rw [qMod_csmul, v2Mod_csmul]; apply ULift.ext
    exact @Finsupp.induction_linear _ _ _ (fun a => lop (c • a) = c • lop a)
      x.down (by simp)
      (fun a b ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb])
      (fun ⟨i₁, i₂⟩ d => by
        rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂ <;>
          simp [lop, Finsupp.smul_single])
  have hred : ∀ u : Ug2.{u},
      (∀ i₁ i₂, f (u • qSingle i₁ i₂ 1) = u • f (qSingle i₁ i₂ 1)) →
      ∀ x, f (u • x) = u • f x := fun u hu x =>
    qMod_ind (P := fun x => f (u • x) = u • f x) (by simp)
      (fun a b ha hb => by rw [smul_add, map_add, map_add, smul_add, ha, hb])
      (fun i₁ i₂ c => by
        rw [qSingle_csmul, ← mul_smul, ← Algebra.commutes c u, mul_smul, hc, hu, hc,
          ← mul_smul, Algebra.commutes c u, mul_smul]) x
  have hfs : ∀ (i₁ i₂ : QIdx true) (c : ℂ),
      f (ULift.up (single (i₁, i₂) c)) =
      match i₁, i₂ with
      | Sum.inr m₁, Sum.inr m₂ => v2Single m₁ m₂ c
      | Sum.inl _, _ => 0
      | Sum.inr _, Sum.inl _ => 0 := fun i₁ i₂ c => by
    rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂ <;>
      exact ULift.ext _ _ (by change lop (single _ c) = _; simp [lop, v2Single]; try rfl)
  have hf_add : ∀ a b : QIdx true × QIdx true →₀ ℂ,
      f (ULift.up (a + b)) = f (ULift.up a) + f (ULift.up b) :=
    fun a b => ULift.ext _ _ (lop.map_add a b)
  exact inter_linearMap_ug2 f hc
    (hred e1U (fun i₁ i₂ => by
      rw [(qMod_act1 i₁ i₂ 1).1, qSingle, hfs]
      rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂
      · cases k₁ <;> simp [q1E, mk1_s, hfs]; exact f.map_zero
      · cases k₁ <;> simp [q1E, mk1_s, hfs]; exact f.map_zero
      · cases m₁ <;> simp only [q1E, mk1_s, one_smul, ↓reduceIte, Nat.succ_ne_zero,
          Nat.add_sub_cancel, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one,
          mapDomain_add, mapDomain_single, hf_add, hfs, smul_zero, add_zero]
      · cases m₁ with
        | zero =>
          simp only [q1E, mk1_s, one_smul, ↓reduceIte, add_zero,
            mapDomain_single, hfs]
          rw [(v2Mod_act 0 m₂).1]; simp [vE, mk1_s]; rfl
        | succ m =>
          simp only [q1E, mk1_s, one_smul, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, Finsupp.smul_single, smul_eq_mul, mul_one,
            mapDomain_add, mapDomain_single, hf_add, hfs, zero_add]
          rw [(v2Mod_act (m + 1) m₂).1]; apply ULift.ext
          simp [vE, mk1_s, v2Single]; congr 1; ring))
    (hred h1U (fun i₁ i₂ => by
      rw [(qMod_act1 i₁ i₂ 1).2.1, qSingle, hfs]
      rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂ <;>
        simp only [q1H, mk1_s, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
          mapDomain_single, hfs, smul_zero]
      exact ((v2Mod_act m₁ m₂).2.1).symm))
    (hred f1U (fun i₁ i₂ => by
      rw [(qMod_act1 i₁ i₂ 1).2.2, qSingle, hfs]
      rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂ <;>
        simp only [q1F, mk1_s, one_smul, mapDomain_single, hfs, smul_zero]
      exact ((v2Mod_act m₁ m₂).2.2.1).symm))
    (hred e2U (fun i₁ i₂ => by
      rw [(qMod_act2 i₁ i₂ 1).1, qSingle, hfs]
      rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂
      · cases k₂ <;> simp [q1E, mk1_s, hfs]; exact f.map_zero
      · cases m₂ <;> simp only [q1E, mk1_s, one_smul, ↓reduceIte, Nat.succ_ne_zero,
          Nat.add_sub_cancel, add_zero, Finsupp.smul_single, smul_eq_mul, mul_one,
          mapDomain_add, mapDomain_single, hf_add, hfs, smul_zero, add_zero]
      · cases k₂ <;> simp [q1E, mk1_s, hfs]; exact f.map_zero
      · cases m₂ with
        | zero =>
          simp only [q1E, mk1_s, one_smul, ↓reduceIte, add_zero,
            mapDomain_single, hfs]
          rw [(v2Mod_act m₁ 0).2.2.2.1]; simp [vE, mk1_s]; rfl
        | succ m =>
          simp only [q1E, mk1_s, one_smul, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, Finsupp.smul_single, smul_eq_mul, mul_one,
            mapDomain_add, mapDomain_single, hf_add, hfs, zero_add]
          rw [(v2Mod_act m₁ (m + 1)).2.2.2.1]; apply ULift.ext
          simp [vE, mk1_s, v2Single]; congr 1; ring))
    (hred h2U (fun i₁ i₂ => by
      rw [(qMod_act2 i₁ i₂ 1).2.1, qSingle, hfs]
      rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂ <;>
        simp only [q1H, mk1_s, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
          mapDomain_single, hfs, smul_zero]
      exact ((v2Mod_act m₁ m₂).2.2.2.2.1).symm))
    (hred f2U (fun i₁ i₂ => by
      rw [(qMod_act2 i₁ i₂ 1).2.2, qSingle, hfs]
      rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂ <;>
        simp only [q1F, mk1_s, one_smul, mapDomain_single, hfs, smul_zero]
      exact ((v2Mod_act m₁ m₂).2.2.2.2.2).symm))

lemma qProjNeg3_apply (x : QMod.{u} true true) (m₁ m₂ : ℕ) :
    (qProjNeg3 x).down (m₁, m₂) = x.down (Sum.inr m₁, Sum.inr m₂) := by
  refine qMod_ind (P := fun x => (qProjNeg3 x).down (m₁, m₂) = x.down (Sum.inr m₁, Sum.inr m₂))
    (by rw [map_zero]; rfl)
    (fun a b ha hb => by
      rw [map_add]; exact congrArg₂ (· + ·) ha hb)
    (fun i₁ i₂ c => by
      have hs : (qProjNeg3 (qSingle i₁ i₂ c)).down = match i₁, i₂ with
          | Sum.inr n₁, Sum.inr n₂ => single (n₁, n₂) c
          | Sum.inl _, _ => 0
          | Sum.inr _, Sum.inl _ => 0 := by
        have h1 : (qProjNeg3 (qSingle i₁ i₂ c)).down =
            Finsupp.liftAddHom (fun p : QIdx true × QIdx true => match p with
              | (Sum.inr n₁, Sum.inr n₂) =>
                { toFun := fun d => single (n₁, n₂) d
                  map_zero' := single_zero _
                  map_add' := fun _ _ => single_add _ _ _ }
              | (Sum.inl _, _) => 0
              | (Sum.inr _, Sum.inl _) => 0) (single (i₁, i₂) c) := rfl
        rw [h1, Finsupp.liftAddHom_apply_single]
        rcases i₁ with k₁ | n₁ <;> rcases i₂ with k₂ | n₂ <;> rfl
      rw [hs]
      rcases i₁ with k₁ | n₁ <;> rcases i₂ with k₂ | n₂
      · simp [qSingle]
      · simp [qSingle]
      · simp [qSingle]
      · change (single (n₁, n₂) c) (m₁, m₂) =
          (single ((Sum.inr n₁ : QIdx true), (Sum.inr n₂ : QIdx true)) c)
            (Sum.inr m₁, Sum.inr m₂)
        by_cases h : (m₁, m₂) = (n₁, n₂)
        · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; simp
        · rw [single_eq_of_ne h, single_eq_of_ne]
          intro he; exact h (Prod.ext (Sum.inr.inj (congrArg Prod.fst he))
            (Sum.inr.inj (congrArg Prod.snd he)))) x

lemma qff_wt_unique {w : QMod.{u} false false} {a b : ℕ}
    (hw : IsJE h1U.{u} h2U.{u} (1 - 2 * (a : ℂ), 1 - 2 * (b : ℂ)) w) :
    ∃ c : ℂ, w = qSingle a b c := by
  refine ⟨w.down (a, b), ULift.ext _ _ (Finsupp.ext (fun ⟨j, k⟩ => ?_))⟩
  by_cases h : (j, k) = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h; simp [qSingle]
  · rw [qSingle, single_eq_of_ne h]
    have h1 : (h1U.{u} • w).down (j, k) = (1 - 2 * (j : ℂ)) * w.down (j, k) := by
      refine qMod_ind (s₁ := false) (s₂ := false)
        (P := fun z => (h1U • z).down (j, k) = (1 - 2 * (j : ℂ)) * z.down (j, k))
        (by rw [smul_zero]; change (0 : ℂ) = _ * 0; rw [mul_zero])
        (fun x y hx hy => by
          rw [smul_add]; change (h1U • x).down (j, k) + (h1U • y).down (j, k) =
            (1 - 2 * (j : ℂ)) * (x.down (j, k) + y.down (j, k))
          rw [hx, hy, mul_add])
        (fun j' k' d => by
          rw [(qSingle_isJointEig (s₁ := false) (s₂ := false) j' k' d).1, qMod_csmul]
          change (1 - 2 * (j' : ℂ)) * (single (j', k') d (j, k)) =
            (1 - 2 * (j : ℂ)) * (single (j', k') d (j, k))
          by_cases he : (j, k) = (j', k')
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he; rfl
          · simp [single_eq_of_ne he]) w
    have h2 : (h2U.{u} • w).down (j, k) = (1 - 2 * (k : ℂ)) * w.down (j, k) := by
      refine qMod_ind (s₁ := false) (s₂ := false)
        (P := fun z => (h2U • z).down (j, k) = (1 - 2 * (k : ℂ)) * z.down (j, k))
        (by rw [smul_zero]; change (0 : ℂ) = _ * 0; rw [mul_zero])
        (fun x y hx hy => by
          rw [smul_add]; change (h2U • x).down (j, k) + (h2U • y).down (j, k) =
            (1 - 2 * (k : ℂ)) * (x.down (j, k) + y.down (j, k))
          rw [hx, hy, mul_add])
        (fun j' k' d => by
          rw [(qSingle_isJointEig (s₁ := false) (s₂ := false) j' k' d).2, qMod_csmul]
          change (1 - 2 * (k' : ℂ)) * (single (j', k') d (j, k)) =
            (1 - 2 * (k : ℂ)) * (single (j', k') d (j, k))
          by_cases he : (j, k) = (j', k')
          · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he; rfl
          · simp [single_eq_of_ne he]) w
    by_cases hj : j = a
    · have hk : k ≠ b := fun e => h (Prod.ext hj e)
      have e2 : (1 - 2 * (k : ℂ)) * w.down (j, k) = (1 - 2 * (b : ℂ)) * w.down (j, k) := by
        rw [← h2, hw.2, qMod_csmul]; rfl
      have hne : (1 - 2 * (k : ℂ)) - (1 - 2 * (b : ℂ)) ≠ 0 := by
        intro hz
        have : (2 : ℂ) * (b : ℂ) = 2 * (k : ℂ) := by linear_combination hz
        exact hk (Nat.cast_injective (R := ℂ) (mul_left_cancel₀ two_ne_zero this)).symm
      exact (mul_eq_zero.mp (by linear_combination e2)).resolve_left hne
    · have e1 : (1 - 2 * (j : ℂ)) * w.down (j, k) = (1 - 2 * (a : ℂ)) * w.down (j, k) := by
        rw [← h1, hw.1, qMod_csmul]; rfl
      have hne : (1 - 2 * (j : ℂ)) - (1 - 2 * (a : ℂ)) ≠ 0 := by
        intro hz
        have : (2 : ℂ) * (a : ℂ) = 2 * (j : ℂ) := by linear_combination hz
        exact hj (Nat.cast_injective (R := ℂ) (mul_left_cancel₀ two_ne_zero this)).symm
      exact (mul_eq_zero.mp (by linear_combination e1)).resolve_left hne

lemma qInl_comp_hom_zero_left (ψ : QMod.{u} true false →ₗ[Ug2.{u}] QMod.{u} false false) :
    ψ.comp qInl10.{u} = 0 := by
  refine qMod_hom_ext ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  have hq : qInl10 (qGen false false) = qSingle (s₁ := true) (s₂ := false) (Sum.inl 0) 0 1 := ULift.ext _ _ mapDomain_single
  rw [hq]
  have hwt_b : IsJE h1U.{u} h2U.{u} (1 - 2 * (2 : ℕ), 1 - 2 * (0 : ℕ))
      (ψ (qSingle (Sum.inr 0) 0 1)) := by
    convert isJointEig_map ψ (qSingle_isJointEig (s₁ := true) (s₂ := false) (Sum.inr 0) 0 1)
      using 2 <;> norm_num [q1Wt]
  obtain ⟨c, hc⟩ := qff_wt_unique hwt_b
  have he1 : ψ (qSingle (Sum.inl 1) 0 1) = 0 := by
    have h1 : e1U.{u} • qSingle.{u} (s₁ := true) (s₂ := false) (Sum.inr 0) 0 1 =
        qSingle (Sum.inl 1) 0 1 := by
      rw [(qMod_act1 _ _ _).1]; simp [q1E, mk1_s]; rfl
    rw [← h1, map_smul, hc, (qMod_act1 2 0 c).1]
    apply ULift.ext; simp [q1E, vE, mk1_s]; norm_num; rfl
  have hwt_a : IsJE h1U.{u} h2U.{u} (1 - 2 * (0 : ℕ), 1 - 2 * (0 : ℕ))
      (ψ (qSingle (Sum.inl 0) 0 1)) := by
    convert isJointEig_map ψ (qSingle_isJointEig (s₁ := true) (s₂ := false) (Sum.inl 0) 0 1)
      using 2 <;> norm_num [q1Wt]
  obtain ⟨d, hd⟩ := qff_wt_unique hwt_a
  have hf1 : f1U.{u} • qSingle.{u} (s₁ := true) (s₂ := false) (Sum.inl 0) 0 1 =
      qSingle (Sum.inl 1) 0 1 := by
    rw [(qMod_act1 _ _ _).2.2]; simp [q1F, mk1_s]; rfl
  have hd0 : qSingle.{u} (s₁ := false) (s₂ := false) 1 0 d = 0 := by
    have := congrArg (f1U.{u} • ·) hd
    rw [← map_smul, hf1, he1, (qMod_act1 0 0 d).2.2] at this
    simpa [q1F, vF, mk1_s, qSingle] using this.symm
  have : d = 0 := by simpa [qSingle] using (congrArg (fun x : QMod false false => x.down (1, 0)) hd0).trans (rfl : (0 : ℕ × ℕ →₀ ℂ) (1, 0) = 0)
  rw [hd, this]; apply ULift.ext; simp [qSingle]; rfl

lemma qInl_comp_hom_zero_right (ψ : QMod.{u} false true →ₗ[Ug2.{u}] QMod.{u} false false) :
    ψ.comp qInl01.{u} = 0 := by
  refine qMod_hom_ext ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  have hq : qInl01 (qGen false false) = qSingle (s₁ := false) (s₂ := true) 0 (Sum.inl 0) 1 := ULift.ext _ _ mapDomain_single
  rw [hq]
  have hwt_b : IsJE h1U.{u} h2U.{u} (1 - 2 * (0 : ℕ), 1 - 2 * (2 : ℕ))
      (ψ (qSingle 0 (Sum.inr 0) 1)) := by
    convert isJointEig_map ψ (qSingle_isJointEig (s₁ := false) (s₂ := true) 0 (Sum.inr 0) 1)
      using 2 <;> norm_num [q1Wt]
  obtain ⟨c, hc⟩ := qff_wt_unique hwt_b
  have he2 : ψ (qSingle 0 (Sum.inl 1) 1) = 0 := by
    have h1 : e2U.{u} • qSingle.{u} (s₁ := false) (s₂ := true) 0 (Sum.inr 0) 1 =
        qSingle 0 (Sum.inl 1) 1 := by
      rw [(qMod_act2 _ _ _).1]; simp [q1E, mk1_s]; rfl
    rw [← h1, map_smul, hc, (qMod_act2 0 2 c).1]
    apply ULift.ext; simp [q1E, vE, mk1_s]; norm_num; rfl
  have hwt_a : IsJE h1U.{u} h2U.{u} (1 - 2 * (0 : ℕ), 1 - 2 * (0 : ℕ))
      (ψ (qSingle 0 (Sum.inl 0) 1)) := by
    convert isJointEig_map ψ (qSingle_isJointEig (s₁ := false) (s₂ := true) 0 (Sum.inl 0) 1)
      using 2 <;> norm_num [q1Wt]
  obtain ⟨d, hd⟩ := qff_wt_unique hwt_a
  have hf2 : f2U.{u} • qSingle.{u} (s₁ := false) (s₂ := true) 0 (Sum.inl 0) 1 =
      qSingle 0 (Sum.inl 1) 1 := by
    rw [(qMod_act2 _ _ _).2.2]; simp [q1F, mk1_s]; rfl
  have hd0 : qSingle.{u} (s₁ := false) (s₂ := false) 0 1 d = 0 := by
    have := congrArg (f2U.{u} • ·) hd
    rw [← map_smul, hf2, he2, (qMod_act2 0 0 d).2.2] at this
    simpa [q1F, vF, mk1_s, qSingle] using this.symm
  have : d = 0 := by simpa [qSingle] using (congrArg (fun x : QMod false false => x.down (0, 1)) hd0).trans (rfl : (0 : ℕ × ℕ →₀ ℂ) (0, 1) = 0)
  rw [hd, this]; apply ULift.ext; simp [qSingle]; rfl

theorem ext2_catO_ne_zero :
    ∃ e : @Ext.{u + 1} _ _ (mkAbPkg isAb_propO.{u}).abelian
      (mkAbPkg isAb_propO.{u}).hasExt
      (inducedCatOObj G2.{u} (oneDimCB.{u} (-3, -3)) (hInd2 _))
      (inducedCatOObj G2.{u} (oneDimCB.{u} (1, 1)) (hInd2 _)) 2,
      e ≠ (@Ext.instAddCommGroup.{u + 1} _ _ (mkAbPkg isAb_propO.{u}).abelian
        (mkAbPkg isAb_propO.{u}).hasExt
        (inducedCatOObj G2.{u} (oneDimCB.{u} (-3, -3)) (hInd2 _))
        (inducedCatOObj G2.{u} (oneDimCB.{u} (1, 1)) (hInd2 _)) 2).toZero.zero := by
  let pkg := mkAbPkg isAb_propO.{u}
  let _ : Abelian propO.{u}.FullSubcategory := pkg.abelian
  let _ : HasExt.{u + 1} propO.{u}.FullSubcategory := pkg.hasExt
  let P₀ := qObj.{u} true true
  let P₀₁ := qObj.{u} false true
  let P₁₀ := qObj.{u} true false
  let P₁ : propO.{u}.FullSubcategory :=
    ⟨ModuleCat.of Ug2.{u} (P₀₁.obj × P₁₀.obj), isAb_propO.prod P₀₁.2 P₁₀.2⟩
  let Y := qObj.{u} false false
  let X := verma2Obj.{u} (-3, -3)
  have _ : Projective P₀ := qObj_projective true true
  have _ : Projective P₀₁ := qObj_projective false true
  have _ : Projective P₁₀ := qObj_projective true false
  have _ : Projective P₁ := subcat_prod_projective isAb_propO P₀₁ P₁₀
  let Ksub := LinearMap.ker qProjNeg3.{u}
  let K : propO.{u}.FullSubcategory :=
    ⟨ModuleCat.of Ug2.{u} ↥Ksub, isAb_propO.sub Ksub.subtype Subtype.val_injective P₀.2⟩
  let f₀ : K ⟶ P₀ := homMk (ofHom Ksub.subtype)
  let g₀ : P₀ ⟶ X := homMk (ofHom qProjNeg3.{u})
  obtain ⟨w₀, hS₀⟩ := shortExact_in_subcat isAb_propO f₀ g₀
    Subtype.val_injective
    (fun y => by
      let lift : (ℕ × ℕ →₀ ℂ) → (QIdx true × QIdx true →₀ ℂ) :=
        mapDomain (fun p : ℕ × ℕ => (Sum.inr p.1, Sum.inr p.2))
      refine ⟨ULift.up.{u} (lift y.down), ULift.ext _ _ (Finsupp.ext (fun ⟨m₁, m₂⟩ => ?_))⟩
      exact (qProjNeg3_apply (ULift.up.{u} (lift y.down)) m₁ m₂).trans (Finsupp.mapDomain_apply
        (fun p q h => Prod.ext (Sum.inr.inj (congrArg Prod.fst h))
          (Sum.inr.inj (congrArg Prod.snd h))) y.down (m₁, m₂)))
    (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨k, hk⟩ => hk ▸ k.2⟩)

  have hInl1_ap : ∀ (u : QMod.{u} false true) (i₁ i₂ : QIdx true),
      (qInl1.{u} u).down (i₁, i₂) = match i₁ with | Sum.inl k => u.down (k, i₂) | Sum.inr _ => 0 := by
    intro u i₁ i₂
    let g : QIdx false × QIdx true → QIdx true × QIdx true := fun p => (Sum.inl p.1, p.2)
    have hg : Function.Injective g := fun ⟨_, _⟩ ⟨_, _⟩ h =>
      Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
    change (mapDomain g u.down) (i₁, i₂) = _
    cases i₁ with
    | inl k => exact Finsupp.mapDomain_apply hg u.down (k, i₂)
    | inr m =>
      have hnr : ((Sum.inr m : QIdx true), i₂) ∉ Set.range g := fun ⟨⟨_, _⟩, h⟩ =>
        nomatch (Prod.mk.inj h).1
      exact Finsupp.mapDomain_of_notMem_range u.down _ hnr
  have hInl2_ap : ∀ (v : QMod.{u} true false) (i₁ i₂ : QIdx true),
      (qInl2.{u} v).down (i₁, i₂) = match i₂ with | Sum.inl k => v.down (i₁, k) | Sum.inr _ => 0 := by
    intro v i₁ i₂
    let g : QIdx true × QIdx false → QIdx true × QIdx true := fun p => (p.1, Sum.inl p.2)
    have hg : Function.Injective g := fun ⟨_, _⟩ ⟨_, _⟩ h =>
      Prod.ext (Prod.mk.inj h).1 (Sum.inl.inj (Prod.mk.inj h).2)
    change (mapDomain g v.down) (i₁, i₂) = _
    cases i₂ with
    | inl k => exact Finsupp.mapDomain_apply hg v.down (i₁, k)
    | inr m =>
      have hnr : (i₁, (Sum.inr m : QIdx true)) ∉ Set.range g := fun ⟨⟨_, _⟩, h⟩ =>
        nomatch (Prod.mk.inj h).2
      exact Finsupp.mapDomain_of_notMem_range v.down _ hnr
  have hInl01_ap : ∀ (w : QMod.{u} false false) (k₁ : QIdx false) (i₂ : QIdx true),
      (qInl01.{u} w).down (k₁, i₂) = match i₂ with | Sum.inl k₂ => w.down (k₁, k₂) | Sum.inr _ => 0 := by
    intro w k₁ i₂
    let g : QIdx false × QIdx false → QIdx false × QIdx true := fun p => (p.1, Sum.inl p.2)
    have hg : Function.Injective g := fun ⟨_, _⟩ ⟨_, _⟩ h =>
      Prod.ext (Prod.mk.inj h).1 (Sum.inl.inj (Prod.mk.inj h).2)
    change (mapDomain g w.down) (k₁, i₂) = _
    cases i₂ with
    | inl k₂ => exact Finsupp.mapDomain_apply hg w.down (k₁, k₂)
    | inr m₂ =>
      have hnr : (k₁, (Sum.inr m₂ : QIdx true)) ∉ Set.range g := fun ⟨⟨_, _⟩, h⟩ =>
        nomatch (Prod.mk.inj h).2
      exact Finsupp.mapDomain_of_notMem_range w.down _ hnr
  have hInl10_ap : ∀ (w : QMod.{u} false false) (i₁ : QIdx true) (k₂ : QIdx false),
      (qInl10.{u} w).down (i₁, k₂) = match i₁ with | Sum.inl k₁ => w.down (k₁, k₂) | Sum.inr _ => 0 := by
    intro w i₁ k₂
    let g : QIdx false × QIdx false → QIdx true × QIdx false := fun p => (Sum.inl p.1, p.2)
    have hg : Function.Injective g := fun ⟨_, _⟩ ⟨_, _⟩ h =>
      Prod.ext (Sum.inl.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
    change (mapDomain g w.down) (i₁, k₂) = _
    cases i₁ with
    | inl k₁ => exact Finsupp.mapDomain_apply hg w.down (k₁, k₂)
    | inr m₁ =>
      have hnr : ((Sum.inr m₁ : QIdx true), k₂) ∉ Set.range g := fun ⟨⟨_, _⟩, h⟩ =>
        nomatch (Prod.mk.inj h).1
      exact Finsupp.mapDomain_of_notMem_range w.down _ hnr
  let f₁ : Y ⟶ P₁ := homMk (ofHom (qInl01.prod (-qInl10.{u})))
  let g₁_raw : P₁.obj →ₗ[Ug2.{u}] P₀.obj := qInl1.coprod qInl2.{u}
  have hg₁_ker : ∀ p : P₁.obj, g₁_raw p ∈ Ksub := fun ⟨u, v⟩ => ULift.ext _ _ (Finsupp.ext
    (fun ⟨m₁, m₂⟩ => by
      change (qProjNeg3 (qInl1.{u} u + qInl2.{u} v)).down (m₁, m₂) = 0
      rw [qProjNeg3_apply]
      change (qInl1.{u} u).down _ + (qInl2.{u} v).down _ = 0
      exact ((hInl1_ap _ (Sum.inr m₁) (Sum.inr m₂)).symm ▸ (hInl2_ap _ (Sum.inr m₁) (Sum.inr m₂)).symm ▸ add_zero (0 : ℂ))))
  let g₁ : P₁ ⟶ K := homMk (ofHom (LinearMap.codRestrict Ksub g₁_raw hg₁_ker))
  obtain ⟨w₁, hS₁⟩ := shortExact_in_subcat isAb_propO f₁ g₁
    (fun a b h => ULift.ext _ _ (Finsupp.ext (fun ⟨k₁, k₂⟩ => by
      have := congrArg (fun p : P₁.obj => p.1.down (k₁, Sum.inl k₂)) h
      dsimp [f₁] at this
      have e1 := hInl01_ap a k₁ (Sum.inl k₂); have e2 := hInl01_ap b k₁ (Sum.inl k₂)
      exact e1.symm.trans (this.trans e2))))
    (fun ⟨x, hx⟩ => by
      let sp1 : (QIdx true × QIdx true →₀ ℂ) →+ (QIdx false × QIdx true →₀ ℂ) :=
        Finsupp.liftAddHom (fun p => match p with
          | (Sum.inl k, i₂) =>
            { toFun := fun c => single (k, i₂) c
              map_zero' := single_zero _
              map_add' := fun c d => single_add _ c d }
          | (Sum.inr _, _) => 0)
      let sp2 : (QIdx true × QIdx true →₀ ℂ) →+ (QIdx true × QIdx false →₀ ℂ) :=
        Finsupp.liftAddHom (fun p => match p with
          | (Sum.inr m, Sum.inl k) =>
            { toFun := fun c => single (Sum.inr m, k) c
              map_zero' := single_zero _
              map_add' := fun c d => single_add _ c d }
          | (Sum.inl _, _) => 0
          | (Sum.inr _, Sum.inr _) => 0)
      refine ⟨(ULift.up.{u} (sp1 x.down), ULift.up.{u} (sp2 x.down)), Subtype.ext (ULift.ext _ _ ?_)⟩
      change (qInl1.{u} (ULift.up.{u} (sp1 x.down))).down + (qInl2.{u} (ULift.up.{u} (sp2 x.down))).down = x.down
      have hx_inr : ∀ m₁ m₂, x.down (Sum.inr m₁, Sum.inr m₂) = 0 := fun m₁ m₂ => by
        rw [← qProjNeg3_apply]; exact congrArg (fun z : X.obj => z.down (m₁, m₂)) hx
      have heq : ∀ z : QIdx true × QIdx true →₀ ℂ,
          (qInl1.{u} (ULift.up.{u} (sp1 z))).down + (qInl2.{u} (ULift.up.{u} (sp2 z))).down =
            z - z.sum (fun p c => match p with
              | (Sum.inr m₁, Sum.inr m₂) => single (Sum.inr m₁, Sum.inr m₂) c
              | (Sum.inl _, _) => 0
              | (Sum.inr _, Sum.inl _) => 0) := fun z =>
        Finsupp.induction_linear z (by
          rw [map_zero sp1, map_zero sp2, Finsupp.sum_zero_index, sub_zero]
          change (qInl1.{u} 0).down + (qInl2.{u} 0).down = 0
          rw [qInl1.map_zero, qInl2.map_zero]; exact add_zero 0)
          (fun a b ha hb => by
            have hadd1 : (qInl1.{u} (ULift.up.{u} (sp1 (a + b)))).down =
                (qInl1.{u} (ULift.up.{u} (sp1 a))).down + (qInl1.{u} (ULift.up.{u} (sp1 b))).down := by
              rw [map_add sp1]; exact congrArg ULift.down (map_add qInl1.{u} _ _)
            have hadd2 : (qInl2.{u} (ULift.up.{u} (sp2 (a + b)))).down =
                (qInl2.{u} (ULift.up.{u} (sp2 a))).down + (qInl2.{u} (ULift.up.{u} (sp2 b))).down := by
              rw [map_add sp2]; exact congrArg ULift.down (map_add qInl2.{u} _ _)
            have hsum_add : (a + b).sum (fun p (c : ℂ) => match p with
                | (Sum.inr m₁, Sum.inr m₂) =>
                  single ((Sum.inr m₁ : QIdx true), (Sum.inr m₂ : QIdx true)) c
                | (Sum.inl _, _) => 0 | (Sum.inr _, Sum.inl _) => 0) =
              a.sum (fun p c => match p with
                | (Sum.inr m₁, Sum.inr m₂) => single (Sum.inr m₁, Sum.inr m₂) c
                | (Sum.inl _, _) => 0 | (Sum.inr _, Sum.inl _) => 0) +
              b.sum (fun p c => match p with
                | (Sum.inr m₁, Sum.inr m₂) => single (Sum.inr m₁, Sum.inr m₂) c
                | (Sum.inl _, _) => 0 | (Sum.inr _, Sum.inl _) => 0) :=
              Finsupp.sum_add_index'
                (fun p => by rcases p with ⟨_ | _, _ | _⟩ <;> simp)
                (fun p c d => by rcases p with ⟨_ | _, _ | _⟩ <;> simp [single_add])
            rw [hadd1, hadd2, hsum_add]
            calc ((qInl1.{u} (ULift.up.{u} (sp1 a))).down + (qInl1.{u} (ULift.up.{u} (sp1 b))).down) +
                 ((qInl2.{u} (ULift.up.{u} (sp2 a))).down + (qInl2.{u} (ULift.up.{u} (sp2 b))).down)
              = ((qInl1.{u} (ULift.up.{u} (sp1 a))).down + (qInl2.{u} (ULift.up.{u} (sp2 a))).down) +
                ((qInl1.{u} (ULift.up.{u} (sp1 b))).down + (qInl2.{u} (ULift.up.{u} (sp2 b))).down) := by abel
              _ = _ := by rw [ha, hb]
              _ = _ := by abel)
          (fun ⟨i₁, i₂⟩ c => by
            refine Finsupp.ext (fun ⟨j₁, j₂⟩ => ?_)
            exact (congrArg₂ (· + ·)
              (hInl1_ap (ULift.up.{u} (sp1 (single (i₁, i₂) c))) j₁ j₂)
              (hInl2_ap (ULift.up.{u} (sp2 (single (i₁, i₂) c))) j₁ j₂)).trans (by
            rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂ <;>
              rcases j₁ with a₁ | b₁ <;> rcases j₂ with a₂ | b₂ <;>
              simp [sp1, sp2, Finsupp.sum_single_index, Finsupp.single_apply]))
      rw [heq x.down]
      have h0 : x.down.sum (fun p (c : ℂ) => match p with
          | (Sum.inr m₁, Sum.inr m₂) =>
            single ((Sum.inr m₁ : QIdx true), (Sum.inr m₂ : QIdx true)) c
          | (Sum.inl _, _) => 0 | (Sum.inr _, Sum.inl _) => 0) = 0 :=
        Finset.sum_eq_zero (fun ⟨i₁, i₂⟩ _ => by
          rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂ <;> simp [hx_inr])
      rw [h0, sub_zero])
    (fun ⟨u, v⟩ => ⟨fun h => by
        have hsum : ∀ i₁ i₂, (qInl1.{u} u).down (i₁, i₂) + (qInl2.{u} v).down (i₁, i₂) = 0 := fun i₁ i₂ =>
          congrArg (fun z : K.obj => z.1.down (i₁, i₂)) h
        let g01 : ℕ × ℕ → ℕ × (ℕ ⊕ ℕ) := fun p => (p.1, Sum.inl p.2)
        have hg01 : Function.Injective g01 := fun ⟨_, _⟩ ⟨_, _⟩ he =>
          Prod.ext (Prod.mk.inj he).1 (Sum.inl.inj (Prod.mk.inj he).2)
        let w : QMod.{u} false false := ULift.up.{u} (u.down.comapDomain g01 hg01.injOn)
        have hw : ∀ k₁ k₂, w.down (k₁, k₂) = u.down (k₁, Sum.inl k₂) := fun _ _ => rfl
        refine ⟨w, Prod.ext (ULift.ext _ _ (Finsupp.ext (fun ⟨k₁, i₂⟩ => ?_)))
          (ULift.ext _ _ (Finsupp.ext (fun ⟨i₁, k₂⟩ => ?_)))⟩
        · change (qInl01.{u} w).down (k₁, i₂) = u.down (k₁, i₂)
          rw [hInl01_ap]
          rcases i₂ with k₂ | m₂
          · rfl
          · have := hsum (Sum.inl k₁) (Sum.inr m₂)
            rw [hInl1_ap u (Sum.inl k₁) (Sum.inr m₂),
              hInl2_ap v (Sum.inl k₁) (Sum.inr m₂), add_zero] at this
            exact this.symm
        · change -(qInl10.{u} w).down (i₁, k₂) = v.down (i₁, k₂)
          rw [hInl10_ap]
          rcases i₁ with k₁ | m₁
          · have := hsum (Sum.inl k₁) (Sum.inl k₂)
            rw [hInl1_ap u (Sum.inl k₁) (Sum.inl k₂),
              hInl2_ap v (Sum.inl k₁) (Sum.inl k₂)] at this
            exact (eq_neg_of_add_eq_zero_right this).symm
          · have h0v : v.down (Sum.inr m₁, k₂) = 0 := by
              have := hsum (Sum.inr m₁) (Sum.inl k₂)
              exact ((zero_add _).symm.trans ((congrArg₂ (· + ·)
                (hInl1_ap u (Sum.inr m₁) (Sum.inl k₂))
                (hInl2_ap v (Sum.inr m₁) (Sum.inl k₂))).symm.trans this))
            exact (neg_zero : -(0 : ℂ) = 0).trans h0v.symm,
      fun ⟨w, hw⟩ => Subtype.ext (ULift.ext _ _ (Finsupp.ext (fun ⟨i₁, i₂⟩ => by
        rw [← hw]
        change (qInl1.{u} (qInl01.{u} w)).down (i₁, i₂) + (qInl2.{u} (-qInl10.{u} w)).down (i₁, i₂) = 0
        rw [map_neg]
        change (qInl1.{u} (qInl01.{u} w)).down (i₁, i₂) + -(qInl2.{u} (qInl10.{u} w)).down (i₁, i₂) = 0
        rw [hInl1_ap, hInl2_ap]
        rcases i₁ with k₁ | m₁ <;> rcases i₂ with k₂ | m₂
        · exact (congrArg₂ (· + ·) (hInl01_ap w k₁ (Sum.inl k₂))
            (congrArg Neg.neg (hInl10_ap w (Sum.inl k₁) k₂))).trans (add_neg_cancel _)
        · exact (congrArg (· + -(0 : ℂ)) (hInl01_ap w k₁ (Sum.inr m₂))).trans (by simp)
        · exact (congrArg ((0 : ℂ) + ·)
            (congrArg Neg.neg (hInl10_ap w (Sum.inr m₁) k₂))).trans (by simp)
        · simp)))⟩)

  have hno_ret : ∀ φ : P₁ ⟶ Y, f₁ ≫ φ = 0 := fun φ => by
    let φ₁ : P₀₁.obj →ₗ[Ug2.{u}] Y.obj := φ.hom.hom.comp (LinearMap.inl Ug2 P₀₁.obj P₁₀.obj)
    let φ₂ : P₁₀.obj →ₗ[Ug2.{u}] Y.obj := φ.hom.hom.comp (LinearMap.inr Ug2 P₀₁.obj P₁₀.obj)
    have h1 := qInl_comp_hom_zero_right φ₁
    have h2 := qInl_comp_hom_zero_left φ₂
    refine hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (fun y => ?_)))
    change φ.hom.hom (qInl01.{u} y, -qInl10.{u} y) = 0
    have hsp : φ.hom.hom (qInl01.{u} y, -qInl10.{u} y) =
        φ.hom.hom (qInl01.{u} y, 0) + φ.hom.hom (0, -qInl10.{u} y) := by
      rw [← φ.hom.hom.map_add]; congr 1; exact Prod.ext (add_zero _).symm (zero_add _).symm
    rw [hsp]
    have e1 : φ.hom.hom (qInl01.{u} y, 0) = 0 := LinearMap.congr_fun h1 y
    have e2 : φ.hom.hom (0, -qInl10.{u} y) = 0 := by
      change φ₂ (-qInl10.{u} y) = 0
      exact (map_neg φ₂ (qInl10.{u} y)).trans
        ((congrArg Neg.neg (LinearMap.congr_fun h2 y)).trans neg_zero)
    rw [e1, e2, add_zero]
  have hne : (𝟙 Y : Y ⟶ Y) ≠ 0 := fun h => by
    have := LinearMap.congr_fun (hom_ext_iff.mp (congrArg InducedCategory.Hom.hom h))
      (qSingle 0 0 1)
    have h10 : (1 : ℂ) = 0 := by
      change (qSingle (s₁ := false) (s₂ := false) 0 0 1 : QMod.{u} false false) = 0 at this
      simpa [qSingle] using (congrArg (fun z : QMod.{u} false false => z.down (0, 0)) this).trans (rfl : (0 : ℕ × ℕ →₀ ℂ) (0, 0) = 0)
    exact one_ne_zero h10
  obtain ⟨e, he⟩ := ext2_ne_zero_of_two_step_proj w₀ hS₀ w₁ hS₁ hno_ret hne
  let IN : propO.{u}.FullSubcategory := inducedCatOObj G2.{u} (oneDimCB.{u} (-3, -3)) (hInd2 _)
  let IP : propO.{u}.FullSubcategory := inducedCatOObj G2.{u} (oneDimCB.{u} (1, 1)) (hInd2 _)
  let iN : IN ≅ X := isoIndNeg3.{u}
  let iP : Y ≅ IP := isoIndPos1.{u}
  let e' : Ext IN IP 2 := (Ext.mk₀ iN.hom).comp (e.comp (Ext.mk₀ iP.hom) (add_zero 2)) (zero_add 2)
  refine ⟨e', fun h0 => he ?_⟩
  have hb1 : (Ext.mk₀ iN.inv).comp e' (zero_add 2) = 0 := by
    rw [show e' = 0 from h0, Ext.comp_zero]
  have hb2 : e.comp (Ext.mk₀ iP.hom) (add_zero 2) = 0 := by
    dsimp only [e'] at hb1
    rw [← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, iN.inv_hom_id, Ext.mk₀_id_comp] at hb1
    exact hb1
  have hb3 : (e.comp (Ext.mk₀ iP.hom) (add_zero 2)).comp (Ext.mk₀ iP.inv) (add_zero 2) = 0 := by
    rw [hb2, Ext.zero_comp]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, iP.hom_inv_id, Ext.comp_mk₀_id] at hb3
  exact hb3

theorem g2_not_preservesExt2 : ¬ PreservesExtFrom G2.{u} (n := n2Sub.{u}) hhb2.{u} 2 := by
  intro hpres
  let pkgCB := mkAbPkg isAb_propCB.{u}
  let pkgO := mkAbPkg isAb_propO.{u}
  obtain ⟨⟨eEq, hadd⟩⟩ := @hpres pkgCB.abelian pkgCB.hasExt pkgCB.additive pkgCB.presLim
    pkgCB.presColim pkgO.abelian pkgO.hasExt pkgO.additive pkgO.presLim pkgO.presColim
    hInd2.{u} 2 le_rfl (oneDimCB.{u} (-3, -3)) (oneDimCB.{u} (1, 1))
  obtain ⟨e, he⟩ := ext2_catO_ne_zero.{u}
  let gCB := @Ext.instAddCommGroup.{u + 1} _ _ pkgCB.abelian pkgCB.hasExt
    (oneDimCB.{u} (-3, -3)) (oneDimCB.{u} (1, 1)) 2
  let gO := @Ext.instAddCommGroup.{u + 1} _ _ pkgO.abelian pkgO.hasExt
    (inducedCatOObj G2.{u} (oneDimCB.{u} (-3, -3)) (hInd2 _))
    (inducedCatOObj G2.{u} (oneDimCB.{u} (1, 1)) (hInd2 _)) 2
  let zCB := gCB.toZero.zero
  let zO := gO.toZero.zero
  have h0 : eEq.symm e = zCB := ext2_catCB_eq_zero.{u} (eEq.symm e)
  have hzz : @HAdd.hAdd _ _ _ (@instHAdd _ gCB.toAdd) zCB zCB = zCB :=
    @add_zero _ gCB.toAddZeroClass zCB
  have hez : @HAdd.hAdd _ _ _ (@instHAdd _ gO.toAdd) (eEq zCB) (eEq zCB) =
      @HAdd.hAdd _ _ _ (@instHAdd _ gO.toAdd) (eEq zCB) zO :=
    (hadd zCB zCB).symm.trans ((congrArg eEq hzz).trans
      (@add_zero _ gO.toAddZeroClass (eEq zCB)).symm)
  have hzero : eEq zCB = zO :=
    @add_left_cancel _ gO.toAdd _ (eEq zCB) (eEq zCB) zO hez
  exact he ((eEq.apply_symm_apply e).symm.trans ((congrArg eEq h0).trans hzero))

end MO251975Q2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251975.main) := by
  rintro (h1 | h2)
  · exact MO251975Disproof.sl2_not_inductionDense
      (h1 MO251975Disproof.Sl2U
        MO251975Disproof.sl2_hasTrivialRadical
        MO251975Disproof.hSub MO251975Disproof.bSub MO251975Disproof.nSub
        MO251975Disproof.sl2_isCartanBorelNilrad)
  · exact MO251975Q2.g2_not_preservesExt2
      (h2 MO251975Q2.G2
        MO251975Q2.g2_hasTrivialRadical
        MO251975Q2.h2Sub MO251975Q2.b2Sub MO251975Q2.n2Sub
        MO251975Q2.g2_isCartanBorelNilrad)
