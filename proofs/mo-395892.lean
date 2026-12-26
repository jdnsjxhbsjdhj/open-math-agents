import OMAStatements.S_mo_395892
import Mathlib

namespace Aux395892

open OMA.S_mo_395892
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated

section triangulated

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

lemma ex2 (T : Triangle C) (hT : T ∈ distTriang C) (n : ℤ) {U : C} (x : U ⟶ T.obj₂⟦n⟧)
    (h : x ≫ T.mor₂⟦n⟧' = 0) : ∃ y : U ⟶ T.obj₁⟦n⟧, y ≫ T.mor₁⟦n⟧' = x := by
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (Triangle.shift_distinguished T hT n) x (by
    change x ≫ (n.negOnePow • T.mor₂⟦n⟧') = 0
    rw [Linear.comp_units_smul, h, smul_zero])
  refine ⟨n.negOnePow • g, ?_⟩
  rw [hg]
  change _ = g ≫ (n.negOnePow • T.mor₁⟦n⟧')
  exact (Linear.units_smul_comp _ _ _).trans (Linear.comp_units_smul _ _ _).symm

lemma ex3 (T : Triangle C) (hT : T ∈ distTriang C) (n : ℤ) {U : C}
    (h : ∀ y : U ⟶ T.obj₁⟦n + 1⟧, y = 0) (x : U ⟶ T.obj₃⟦n⟧) :
    ∃ y : U ⟶ T.obj₂⟦n⟧, y ≫ T.mor₂⟦n⟧' = x := by
  have h' : ∀ y : U ⟶ (T.obj₁⟦n⟧)⟦(1 : ℤ)⟧, y = 0 := by
    intro y
    have h1 := h (y ≫ (shiftFunctorAdd' C n 1 (n + 1) rfl).inv.app T.obj₁)
    rw [← cancel_mono ((shiftFunctorAdd' C n 1 (n + 1) rfl).inv.app T.obj₁), h1, zero_comp]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ (Triangle.shift_distinguished T hT n) x (h' _)
  refine ⟨n.negOnePow • g, ?_⟩
  rw [hg]
  change _ = g ≫ (n.negOnePow • T.mor₂⟦n⟧')
  exact (Linear.units_smul_comp _ _ _).trans (Linear.comp_units_smul _ _ _).symm

variable (t : TStructure C) (U K : C)

lemma tri [IsTriangulated C] (b : ℤ) : ∃ (i : (t.truncLT b).obj K ⟶ trunc t K b) (d : gr t K b ⟶ _),
    Triangle.mk i (truncπ t K b) d ∈ distTriang C :=
  ⟨_, _, t.triangleLTLTGELT_distinguished b (b + 1) (by omega) K⟩

lemma van [IsTriangulated C] (h0 : t.IsGE K 0) (hBO : ∀ a b : ℤ, b < a → ∀ x : Hyp U (gr t K b) (a + b), x = 0)
    (m : ℕ) : ∀ n : ℤ, 2 * (m : ℤ) - 1 ≤ n → ∀ x : U ⟶ ((t.truncLT m).obj K)⟦n⟧, x = 0 := by
  induction m with
  | zero =>
    intro n _ x
    have hz : IsZero ((t.truncLT ((0 : ℕ) : ℤ)).obj K) := t.isZero_truncLT_obj_of_isGE 0 K
    exact ((shiftFunctor C n).map_isZero hz).eq_of_tgt _ _
  | succ m ih =>
    intro n hn
    obtain ⟨i, d, hT⟩ := tri t K m
    have hx : ∀ x : U ⟶ (trunc t K m)⟦n⟧, x = 0 := by
      intro x
      have h1 : ∀ y : U ⟶ (gr t K m)⟦n⟧, y = 0 := by
        have h2 := hBO (n - m) m (by push_cast at hn; omega)
        rwa [sub_add_cancel] at h2
      obtain ⟨y, hy⟩ := ex2 _ hT n x (h1 _)
      rw [← hy, ih n (by push_cast at hn; omega) y]
      exact zero_comp
    have e : trunc t K m = (t.truncLT ((m + 1 : ℕ) : ℤ)).obj K := by
      rw [trunc]; push_cast; rfl
    rw [← e]
    exact hx

end triangulated

section linear

variable {HQ HC : Type} [AddCommGroup HQ] [Module ℚ HQ] [AddCommGroup HC] [Module ℚ HC]
  [Module ℂ HC] [IsScalarTower ℚ ℂ HC] {j : HQ →ₗ[ℚ] HC}

lemma descent (hj : IsBaseChange ℂ j) (W : Submodule ℚ HQ) {h : HQ}
    (hh : j h ∈ complexSpan j W) : h ∈ W := by
  by_contra hn
  obtain ⟨f, hf, hW⟩ := W.exists_le_ker_of_notMem hn
  let F : HC →ₗ[ℂ] ℂ := hj.lift ((Algebra.linearMap ℚ ℂ) ∘ₗ f)
  have hF : ∀ x, F (j x) = algebraMap ℚ ℂ (f x) := fun x => hj.lift_eq _ x
  have h1 : complexSpan j W ≤ LinearMap.ker F := by
    rw [complexSpan, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have : f x = 0 := hW hx
    change F (j x) = 0
    rw [hF, this, map_zero]
  have h2 : F (j h) = 0 := h1 hh
  rw [hF] at h2
  exact hf ((algebraMap ℚ ℂ).injective (h2.trans (map_zero _).symm))

lemma span_eq {Z : Type} (cl : Z → HQ) : complexSpan j (Submodule.span ℚ (Set.range cl)) =
    Submodule.span ℂ (Set.range fun z => j (cl z)) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have h1 : Submodule.span ℚ (Set.range cl) ≤
        ((Submodule.span ℂ (Set.range fun z => j (cl z))).restrictScalars ℚ).comap j := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      exact Submodule.subset_span ⟨z, rfl⟩
    exact h1 hx
  · rintro _ ⟨z, rfl⟩
    exact ⟨cl z, Submodule.subset_span ⟨z, rfl⟩, rfl⟩

end linear

end Aux395892

open OMA.S_mo_395892 Aux395892 CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
  CategoryTheory.Pretriangulated in
theorem OMA.solution : type_of% @OMA.S_mo_395892.main := by
  intro C _ _ _ _ _ _ _ _ t U K h0 hBO p
  have hv := van t U K h0 hBO
  have hbij : Function.Bijective (hypMap U (truncπ t K p) (2 * p)) := by
    obtain ⟨i, d, hT⟩ := tri t K p
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨y, hy⟩ := ex2 _ hT (2 * p) x hx
      rw [← hy, hv p (2 * p) (by omega) y]
      exact zero_comp
    · intro x
      exact ex3 _ hT (2 * p) (hv p (2 * p + 1) (by omega)) x
  refine ⟨hbij, fun n hn => ?_, ?_⟩
  · have h1 := hv (p + 1) n (by push_cast; omega)
    have e : trunc t K p = (t.truncLT ((p + 1 : ℕ) : ℤ)).obj K := by
      rw [trunc]; push_cast; rfl
    have h2 : ∀ x : U ⟶ (trunc t K p)⟦n⟧, x = 0 := by
      rw [e]
      exact h1
    exact h2
  · intro HQ HC _ _ _ _ _ _ j e F hj Z cl c hc hF hgen
    have hc' : Submodule.span ℂ (Set.range c) = ⊤ := by
      have h1 : (Submodule.span ℂ (Set.range c)).map (hypMap U (truncπ t K p) (2 * p)) = ⊤ := by
        rw [Submodule.map_span, ← Set.range_comp]
        exact hgen
      rw [eq_top_iff]
      intro x _
      have h2 : hypMap U (truncπ t K p) (2 * p) x ∈
          (Submodule.span ℂ (Set.range c)).map (hypMap U (truncπ t K p) (2 * p)) := by
        rw [h1]; trivial
      obtain ⟨y, hy, hyx⟩ := h2
      rwa [← hbij.1 hyx]
    have hr : LinearMap.range (e.toLinearMap ∘ₗ hypMap U (truncι t K p) (2 * p)) =
        complexSpan j (Submodule.span ℚ (Set.range cl)) := by
      rw [span_eq, LinearMap.range_eq_map, ← hc', Submodule.map_span, ← Set.range_comp]
      congr 2
      funext z
      exact hc z
    have hle : Submodule.span ℚ (Set.range cl) ≤ hodgeClasses j F := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      exact hF z
    refine ⟨hr, ?_, ?_⟩
    · rw [hr]
      exact Submodule.span_mono (Set.image_mono hle)
    · rw [hr]
      constructor
      · intro h
        refine le_antisymm (fun x hx => ?_) hle
        exact descent hj _ (h (Submodule.subset_span ⟨x, hx, rfl⟩))
      · intro h
        rw [h]
