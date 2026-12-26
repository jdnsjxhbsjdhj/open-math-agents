import Mathlib

/-!
# Vanishing of `R¹f_*` from a short exact sequence and surjectivity on `f_*` (MO 369686)

Source: https://mathoverflow.net/questions/369686
Claim lives in: the third comment on the question (`[0]`, "To see `R¹ σ_* O_{X̂}(-F) = 0`: take
`0 → O_{X̂}(-F) → O_{X̂} → O_F → 0`, push it forward, and use that `σ_* O_{X̂} → σ_* O_F` is
surjective and `R¹ σ_* O_{X̂} = 0`.").

Conventions mapped to Mathlib:
- Abelian sheaf categories / abelian categories with enough injectives use `CategoryTheory.Abelian`
  and `CategoryTheory.EnoughInjectives` (and `HasInjectiveResolutions`).
- Left exact additive functors use `Functor.Additive` and `Limits.PreservesFiniteLimits`.
- Right derived functors `R^n F` are `Functor.rightDerived`.
- Short exact sequences `0 → X₁ → X₂ → X₃ → 0` use `ShortComplex.ShortExact`.
- Pushforward of sheaves of abelian groups along a continuous map `σ : X ⟶ Y` in `TopCat.{u}` is
  `TopCat.Sheaf.pushforward AddCommGrpCat.{u} σ`.

Statement:
For any universe `u` and hom-universe `v`:
1. **Six-term exact sequence and `R¹` vanishing criterion for left exact functors:**
   For any abelian categories `A, B` with `EnoughInjectives A`, any left exact additive functor
   `F : A ⥤ B`, and any short exact sequence `S : ShortComplex A` (`0 → X₁ →[f] X₂ →[g] X₃ → 0`):
   there exists a connecting morphism `δ : F.obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁` such that
   - `F.map S.g ≫ δ = 0` and `δ ≫ (F.rightDerived 1).map S.f = 0`,
   - `ShortComplex.mk (F.map S.g) δ _` and `ShortComplex.mk δ ((F.rightDerived 1).map S.f) _`
     are exact, and
   - whenever `IsZero ((F.rightDerived 1).obj S.X₂)`, we have
     `IsZero ((F.rightDerived 1).obj S.X₁) ↔ Epi (F.map S.g)`.
2. **Specialization to sheaf pushforward on topological spaces:**
   For any continuous map `σ : X ⟶ Y` in `TopCat.{u}` and any short exact sequence `S` of sheaves
   of abelian groups on `X`, if `R¹σ_*(S.X₂)` is zero, then
   `IsZero ((σ_*.rightDerived 1).obj S.X₁) ↔ Epi (σ_*.map S.g)` (in particular, surjectivity of
   `σ_* S.X₂ → σ_* S.X₃` and `R¹σ_* S.X₂ = 0` imply `R¹σ_* S.X₁ = 0`).

What is not stated:
This formalizes the general homological algebra and sheaf-pushforward lemma stated in the third
comment. It does not construct the complex-manifold blow-up `Bl_x X`, prove `R¹σ_* O_{X̂} = 0`, or
prove Serre vanishing on `X`.

Credit: @yhay81
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_369686

theorem main : (∀ {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] (S : ShortComplex A), S.ShortExact → ∃ (δ : F.obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁) (h₁ : F.map S.g ≫ δ = 0) (h₂ : δ ≫ (F.rightDerived 1).map S.f = 0), (ShortComplex.mk (F.map S.g) δ h₁).Exact ∧ (ShortComplex.mk δ ((F.rightDerived 1).map S.f) h₂).Exact ∧ (IsZero ((F.rightDerived 1).obj S.X₂) → (IsZero ((F.rightDerived 1).obj S.X₁) ↔ Epi (F.map S.g)))) ∧ (∀ {X Y : TopCat.{u}} (σ : X ⟶ Y) [(TopCat.Sheaf.pushforward AddCommGrpCat.{u} σ).Additive] (S : ShortComplex (TopCat.Sheaf AddCommGrpCat.{u} X)), S.ShortExact → IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} σ).rightDerived 1).obj S.X₂) → (IsZero (((TopCat.Sheaf.pushforward AddCommGrpCat.{u} σ).rightDerived 1).obj S.X₁) ↔ Epi ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} σ).map S.g))) := by sorry

end OMA.S_mo_369686