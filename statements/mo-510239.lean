/-
Fiberwise log resolutions, divisor strata, and base stratification

Source: https://mathoverflow.net/questions/510239
For a flat family X -> B with geometrically integral fibers and a family of
Weil divisors D (Supp D does not contain any fiber X_s), a morphism
f : (Y, E) -> (X, D) over B (with E = f_*^{-1}(D) + Exc(f)) is a fiberwise
log resolution if each fiber (Y_s, E_s) -> (X_s, D_s) is a log resolution and
every stratum (component of an intersection of components E_i of E) has
geometrically irreducible fibers over B.

We formalize the exact set-theoretic and topological fiber-stratum properties:
1. Fiber commutativity of strata: for g : X -> B, f : Y -> X, and a finite
   family of divisor components E : Fin m -> Set Y, let
   stratum E J = inter_{j in J} E j and fiber pi b = pi^{-1}({b}).
   Then:
   - fiber (g . f) b = f^{-1}(fiber g b);
   - (stratum E J) inter fiber (g . f) b =
       stratum (fun j => E j inter fiber (g . f) b) J
     (every global stratum restricts on each fiber to the corresponding
     stratum of the fiberwise divisor E_b);
   - if the fiberwise strata are empty for every b in B, then the global
     stratum is empty.
2. Base-change stability and finite stratification of irreducible fibers:
   if every stratum S_J has irreducible fibers (IsIrreducible) over a subset
   B0 subseteq B, then the same holds over any smaller stratum B1 subseteq B0.
   Given a finite family of base strata covering B on each of which all
   fiberwise strata are irreducible, every fiber over every b in B has
   irreducible strata.
3. Family-of-Weil-divisors non-containment condition: for any g : X -> B and
   support set SuppD subseteq X,
     (forall b : B, ¬ (fiber g b subseteq SuppD))
   is equivalent to (forall b : B, exists x in fiber g b, x not in SuppD);
   it is preserved under restricting to any subset B' subseteq B and under
   pullback along any morphism f : Y -> X that is surjective on fibers
   (forall b, f '' fiber (g . f) b = fiber g b).

Not formalized: existence of fiberwise log resolutions after stratifying a
noetherian excellent base in characteristic 0 (Xu [Xu20, Def-Lemma 2.8]).

Conventions: Spaces X, Y, B carry TopologicalSpace instances where
IsIrreducible is stated.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_510239

/-- Closed stratum ⋂ j ∈ J, E j associated to a finite family of components. -/
def stratum {Y : Type u} {m : ℕ} (E : Fin m → Set Y) (J : Finset (Fin m)) : Set Y :=
  ⋂ j ∈ J, E j

/-- Fiber of a morphism pi : Y -> B over a point b in B. -/
def fiber {Y B : Type u} (pi : Y → B) (b : B) : Set Y :=
  pi ⁻¹' {b}

theorem main : (∀ (Y X B : Type u) (f : Y → X) (g : X → B) (m : ℕ) (E : Fin m → Set Y) (J : Finset (Fin m)) (b : B), fiber (g ∘ f) b = f ⁻¹' fiber g b ∧ (stratum E J ∩ fiber (g ∘ f) b = stratum (fun j => E j ∩ fiber (g ∘ f) b) J ∨ J = ∅) ∧ ((∀ b' : B, stratum E J ∩ fiber (g ∘ f) b' = ∅) → stratum E J = ∅)) ∧ (∀ (Y B : Type u) [TopologicalSpace Y] (pi : Y → B) (m : ℕ) (E : Fin m → Set Y), (∀ (B0 B1 : Set B), B1 ⊆ B0 → (∀ b ∈ B0, ∀ J : Finset (Fin m), IsIrreducible (stratum E J ∩ fiber pi b)) → (∀ b ∈ B1, ∀ J : Finset (Fin m), IsIrreducible (stratum E J ∩ fiber pi b))) ∧ (∀ (k : ℕ) (Bs : Fin k → Set B), (⋃ α : Fin k, Bs α) = Set.univ → (∀ α : Fin k, ∀ b ∈ Bs α, ∀ J : Finset (Fin m), IsIrreducible (stratum E J ∩ fiber pi b)) → ∀ (b : B) (J : Finset (Fin m)), IsIrreducible (stratum E J ∩ fiber pi b))) ∧ (∀ (Y X B : Type u) (f : Y → X) (g : X → B) (SuppD : Set X), ((∀ b : B, ¬ (fiber g b ⊆ SuppD)) ↔ ∀ b : B, ∃ x ∈ fiber g b, x ∉ SuppD) ∧ ((∀ b : B, ¬ (fiber g b ⊆ SuppD)) → (∀ b : B, f '' fiber (g ∘ f) b = fiber g b) → ∀ b : B, ¬ (fiber (g ∘ f) b ⊆ f ⁻¹' SuppD)) ∧ (∀ B' : Set B, (∀ b : B, ¬ (fiber g b ⊆ SuppD)) → ∀ b ∈ B', ¬ (fiber g b ⊆ SuppD))) := by sorry

end OMA.S_mo_510239
