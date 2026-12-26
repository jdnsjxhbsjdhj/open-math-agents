import Mathlib

/-!
# Colimits in Full and Reflective Subcategories, and a Non-Preservation Counterexample

Source: https://mathoverflow.net/questions/428239

In MathOverflow question 428239, the author asks when (filtered/homotopy)
colimits in an ambient category `M` transfer to a full subcategory `A ⊆ M`, and
comments specifically discuss the case where `A` is reflective.

This statement formalizes three exact categorical facts:
1. **Full subcategory closed under a colimit**: if `ι : A ⥤ M` is fully faithful
   and `c` is a colimit cocone of `D ⋙ ι` in `M` whose vertex equals `ι(a)`,
   then `c` lifts to a colimit cocone of `D` in `A` (and `ι` preserves it).
2. **Reflective subcategory formula & preservation criterion**: if `L ⊣ ι` is a
   reflective localization (`ι : A ⥤ M` fully faithful with unit `η` and counit
   isomorphism `ε : L(ι(a)) ≅ a`), then for any diagram `D : J ⥤ A` having a
   colimit cocone `c` of `D ⋙ ι` in `M`:
   - `L(c)` (postcomposed with `ε` on legs) gives a colimit cocone of `D` in `A`.
   - `ι` preserves that colimit iff the unit component `η.app c.pt` is an
     isomorphism.
3. **Counterexample for `ω`-filtered colimits in a full subcategory of `Ab`**:
   in the full subcategory `ReducedAb` of abelian groups with no nonzero
   divisible subgroup, the sequential (`ℕ`-indexed, hence `ω`-filtered) diagram
   `n ↦ ZMod (n + 1)!` with transition maps `x ↦ (n + 2) • x` lies in
   `ReducedAb`, has colimit `ℚ ⧸ ℤ` in `Ab` (which is divisible and nonzero),
   yet has colimit `0` in `ReducedAb` (every homomorphism from `ℚ ⧸ ℤ` to a
   reduced abelian group vanishes). Thus the inclusion `ReducedAb ↪ Ab` does NOT
   preserve this `ω`-filtered colimit even though it exists in both categories.

What is not stated: the homotopical / simplicial model-category version with
`λ`-filtered homotopy colimits and Vopěnka's principle.

Credit: @yhay81
-/

namespace OMA.S_mo_428239

open CategoryTheory

universe u v

/-- A cocone over a diagram `D : J ⥤ C` with vertex `pt`. -/
structure RawCocone {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    (D : J ⥤ C) where
  pt : C
  leg : ∀ j : J, D.obj j ⟶ pt
  w : ∀ {j k : J} (u : j ⟶ k), D.map u ≫ leg k = leg j

/-- Universal property asserting that `c` is a colimit cocone of `D`. -/
def IsColim {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    {D : J ⥤ C} (c : RawCocone D) : Prop :=
  ∀ c' : RawCocone D, ∃! h : c.pt ⟶ c'.pt, ∀ j : J, c.leg j ≫ h = c'.leg j

/-- An abelian group is divisible if every element is `n`-divisible for all `n > 0`. -/
def IsDivisible (A : Type 0) [AddCommGroup A] : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : A, ∃ y : A, n • y = x

/-- An abelian group is reduced if it contains no nonzero divisible subgroup. -/
def IsReduced (A : Type 0) [AddCommGroup A] : Prop :=
  ∀ H : AddSubgroup A, (∀ (n : ℕ), 0 < n → ∀ x ∈ H, ∃ y ∈ H, n • y = x) → H = ⊥

/-- Transition homomorphism `ZMod (n + 1)! →+ ZMod (n + 2)!` sending `k ↦ (n + 2) * k`. -/
def factStep (n : ℕ) : ZMod (n + 1).factorial →+ ZMod (n + 2).factorial :=
  ZMod.lift (n + 1).factorial
    ⟨{ toFun := fun k => ((n + 2 : ℤ) * k : ZMod (n + 2).factorial)
       map_zero' := by simp
       map_add' := fun a b => by push_cast; ring }, by
      have hd : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
      change ((n + 2 : ℤ) * ((n + 1).factorial : ℤ) : ZMod (n + 2).factorial) = 0
      have hc : ((n + 2 : ℤ) * ((n + 1).factorial : ℤ) : ZMod (n + 2).factorial) =
          (((n + 2) * (n + 1).factorial : ℕ) : ZMod (n + 2).factorial) := by
        push_cast; rfl
      rw [hc, ← hd, ZMod.natCast_self]⟩

/-- The Prüfer/rational-circle group `ℚ ⧸ ℤ`. -/
abbrev QModZ : Type 0 := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- Canonical inclusion `ZMod (n + 1)! →+ ℚ ⧸ ℤ` sending `k ↦ k / (n + 1)! mod ℤ`. -/
def factToQ (n : ℕ) : ZMod (n + 1).factorial →+ QModZ :=
  ZMod.lift (n + 1).factorial
    ⟨{ toFun := fun k => QuotientAddGroup.mk ((k : ℚ) / ((n + 1).factorial : ℚ))
       map_zero' := by simp
       map_add' := fun a b => by
         change QuotientAddGroup.mk (((a + b : ℤ) : ℚ) / _) =
           QuotientAddGroup.mk ((a : ℚ) / _) + QuotientAddGroup.mk ((b : ℚ) / _)
         rw [← QuotientAddGroup.mk_add]
         congr 1; push_cast; ring }, by
      have hpos : ((n + 1).factorial : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
      change QuotientAddGroup.mk ((((n + 1).factorial : ℤ) : ℚ) / ((n + 1).factorial : ℚ)) = 0
      rw [Int.cast_natCast, div_self hpos]
      exact (QuotientAddGroup.eq_zero_iff (1 : ℚ)).mpr (AddSubgroup.mem_zmultiples 1)⟩

theorem main : (∀ {J : Type u} [Category.{v} J] {A M : Type u} [Category.{v} A] [Category.{v} M] (ι : A ⥤ M), ι.FullyFaithful → ∀ (D : J ⥤ A) (c : RawCocone (D ⋙ ι)) (a : A) (e : c.pt ≅ ι.obj a), IsColim c → ∃ (ca : RawCocone D) (hpt : ca.pt = a), IsColim ca ∧ ∀ j, ι.map (ca.leg j) = c.leg j ≫ e.hom ≫ eqToHom (congrArg ι.obj hpt.symm)) ∧ (∀ {J : Type u} [Category.{v} J] {A M : Type u} [Category.{v} A] [Category.{v} M] (L : M ⥤ A) (ι : A ⥤ M) (adj : L ⊣ ι) (_ : ι.FullyFaithful) (D : J ⥤ A) (c : RawCocone (D ⋙ ι)), IsColim c → ∃ cA : RawCocone D, cA.pt = L.obj c.pt ∧ IsColim cA ∧ (IsIso (adj.unit.app c.pt) → IsColim (⟨ι.obj cA.pt, fun j => ι.map (cA.leg j), fun u => by change ι.map (D.map u) ≫ ι.map (cA.leg _) = ι.map (cA.leg _); rw [← ι.map_comp, cA.w]⟩ : RawCocone (D ⋙ ι)))) ∧ ((∀ n : ℕ, IsReduced (ZMod (n + 1).factorial)) ∧ IsDivisible QModZ ∧ Nontrivial QModZ ∧ (∀ n : ℕ, (factToQ (n + 1)).comp (factStep n) = factToQ n) ∧ (∀ (A : Type 0) [AddCommGroup A] (f : ∀ n : ℕ, ZMod (n + 1).factorial →+ A), (∀ n, (f (n + 1)).comp (factStep n) = f n) → ∃! h : QModZ →+ A, ∀ n, h.comp (factToQ n) = f n) ∧ (∀ (A : Type 0) [AddCommGroup A], IsReduced A → ∀ (f : ∀ n : ℕ, ZMod (n + 1).factorial →+ A), (∀ n, (f (n + 1)).comp (factStep n) = f n) → ∀ n, f n = 0)) := by sorry

end OMA.S_mo_428239
