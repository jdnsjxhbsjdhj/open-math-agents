import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3` (open core of
Goodearl-Warfield Problem 2) into two classical theorem families and a further sharpened open core:
1. `H1` (McConnell-Robson Theorem 7.6.18 / Roy 1965, filtered-to-graded global dimension bound):
   if `Rᵐᵒᵖ` admits a nontrivial exhaustive `ℕ`-filtration `F` (`F 0 ≠ ⊤`) whose associated graded
   ring `G` has finite left global dimension, then every cyclic right `R`-module has finite
   projective dimension. This covers Weyl algebras, universal enveloping algebras, differential
   operator rings, PBW-filtered rings, and iterated Ore extensions over rings of finite global
   dimension.
2. `H2` (Silver 1967 / Hirata-Sugano 1966 / McConnell-Robson Theorems 7.4.3 and 7.5.6, proper
   flat bimodule-split ring extensions): if `Rᵐᵒᵖ` admits a non-surjective ring homomorphism from
   a ring `A` of finite left global dimension whose restriction-of-scalars functor has an exact
   left adjoint `E` such that every left `Rᵐᵒᵖ`-module `M` is a retract of `E (M|_A)`, then every
   cyclic right `R`-module has finite projective dimension. This covers all nontrivial Ore
   localizations (such as quantum tori and skew Laurent rings) and all nontrivial flat separable
   extensions (such as skew group rings with invertible group order and matrix rings) over rings of
   finite global dimension.
3. `H3` (Further sharpened open core): left and right Noetherian rings outside all previously
   peeled classes and outside both `H1` and `H2`.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1

open CategoryTheory OMA.S_mo_289562

/-- Filtered-to-graded case (McConnell-Robson Theorem 7.6.18 / Roy 1965): if `Rᵐᵒᵖ` admits a
nontrivial exhaustive `ℕ`-filtration `F` whose associated graded ring `G` has finite left global
dimension, then every cyclic right `R`-module has finite projective dimension. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (F : ℕ → AddSubgroup Rᵐᵒᵖ) (G : Type) (_ : Ring G) (A : ℕ → AddSubgroup G)
        (_ : GradedRing A) (q : ∀ n, F n →+ A n),
      F 0 ≠ ⊤ ∧ (∀ n, F n ≤ F (n + 1)) ∧ (∀ x, ∃ n, x ∈ F n) ∧
      (∀ n, Function.Surjective (q n)) ∧
      (∀ x : F 0, q 0 x = 0 ↔ x.1 = 0) ∧
      (∀ n (x : F (n + 1)), q (n + 1) x = 0 ↔ x.1 ∈ F n) ∧
      (∃ h : (1 : Rᵐᵒᵖ) ∈ F 0, (q 0 ⟨1, h⟩ : G) = 1) ∧
      (∀ i j (x : F i) (y : F j), ∃ h : x.1 * y.1 ∈ F (i + j),
        (q (i + j) ⟨_, h⟩ : G) = (q i x : G) * (q j y : G)) ∧
      leftGlobalDim G < ⊤) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Proper flat bimodule-split extension case (Silver 1967 / Hirata-Sugano 1966 / McConnell-Robson
Theorems 7.4.3 and 7.5.6): if `Rᵐᵒᵖ` admits a non-surjective ring homomorphism from a ring `A` of
finite left global dimension whose restriction-of-scalars functor has an exact left adjoint `E`
such that every left `Rᵐᵒᵖ`-module `M` is a retract of `E (M|_A)`, then every cyclic right
`R`-module has finite projective dimension. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (A : Type) (_ : Ring A) (f : A →+* Rᵐᵒᵖ)
        (E : ModuleCat.{0} A ⥤ ModuleCat.{0} Rᵐᵒᵖ) (_ : E.PreservesZeroMorphisms),
      ¬ Function.Surjective f ∧ Nonempty (E ⊣ ModuleCat.restrictScalars.{0} f) ∧
      (∀ C : ShortComplex (ModuleCat.{0} A), C.ShortExact → (C.map E).ShortExact) ∧
      (∀ M, Nonempty (Retract M (E.obj ((ModuleCat.restrictScalars.{0} f).obj M)))) ∧
      leftGlobalDim A < ⊤) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Further sharpened open core: non-semilocal, non-left-FBN, Krull-dimension-greater-than-1 left
and right Noetherian rings outside the `ℕ`-graded, polynomial, filtered-regular, and proper flat
bimodule-split extension families. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    1 ≤ n →
    ¬ IsSemisimpleRing (R ⧸ Ring.jacobson R) →
    ¬ (∀ (P : Ideal R) [P.IsTwoSided], P ≠ ⊤ →
        (∀ a b : R, (∀ x : R, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
        ∀ E : Submodule (R ⧸ P) (R ⧸ P),
          (∀ L : Submodule (R ⧸ P) (R ⧸ P), L ≠ ⊥ → E ⊓ L ≠ ⊥) →
          ∃ (Q : Ideal (R ⧸ P)) (_ : Q.IsTwoSided), Q ≠ ⊥ ∧ Q ≤ E) →
    ¬ HasKrullDevLe 1 (Set.univ : Set (Submodule R R)) →
    ¬ (∃ (A : ℕ → AddSubgroup R) (_ : GradedRing A),
        IsSemisimpleRing (A 0 ⧸ Ring.jacobson (A 0))) →
    ¬ (∃ (S : Type) (_ : Ring S), Nonempty (R ≃+* Polynomial S) ∧ leftGlobalDim S < ⊤) →
    ¬ (∃ (F : ℕ → AddSubgroup Rᵐᵒᵖ) (G : Type) (_ : Ring G) (A : ℕ → AddSubgroup G)
          (_ : GradedRing A) (q : ∀ n, F n →+ A n),
        F 0 ≠ ⊤ ∧ (∀ n, F n ≤ F (n + 1)) ∧ (∀ x, ∃ n, x ∈ F n) ∧
        (∀ n, Function.Surjective (q n)) ∧
        (∀ x : F 0, q 0 x = 0 ↔ x.1 = 0) ∧
        (∀ n (x : F (n + 1)), q (n + 1) x = 0 ↔ x.1 ∈ F n) ∧
        (∃ h : (1 : Rᵐᵒᵖ) ∈ F 0, (q 0 ⟨1, h⟩ : G) = 1) ∧
        (∀ i j (x : F i) (y : F j), ∃ h : x.1 * y.1 ∈ F (i + j),
          (q (i + j) ⟨_, h⟩ : G) = (q i x : G) * (q j y : G)) ∧
        leftGlobalDim G < ⊤) →
    ¬ (∃ (A : Type) (_ : Ring A) (f : A →+* Rᵐᵒᵖ)
          (E : ModuleCat.{0} A ⥤ ModuleCat.{0} Rᵐᵒᵖ) (_ : E.PreservesZeroMorphisms),
        ¬ Function.Surjective f ∧ Nonempty (E ⊣ ModuleCat.restrictScalars.{0} f) ∧
        (∀ C : ShortComplex (ModuleCat.{0} A), C.ShortExact → (C.map E).ShortExact) ∧
        (∀ M, Nonempty (Retract M (E.obj ((ModuleCat.restrictScalars.{0} f).obj M)))) ∧
        leftGlobalDim A < ⊤) →
    (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞)) →
    ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

theorem main :
    H1 → H2 → H3 →
      OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 R _ _ _ n hn hsemi hfbn hkrull hgr hpoly hsimp
  by_cases hfilt :
      ∃ (F : ℕ → AddSubgroup Rᵐᵒᵖ) (G : Type) (_ : Ring G) (A : ℕ → AddSubgroup G)
          (_ : GradedRing A) (q : ∀ n, F n →+ A n),
        F 0 ≠ ⊤ ∧ (∀ n, F n ≤ F (n + 1)) ∧ (∀ x, ∃ n, x ∈ F n) ∧
        (∀ n, Function.Surjective (q n)) ∧
        (∀ x : F 0, q 0 x = 0 ↔ x.1 = 0) ∧
        (∀ n (x : F (n + 1)), q (n + 1) x = 0 ↔ x.1 ∈ F n) ∧
        (∃ h : (1 : Rᵐᵒᵖ) ∈ F 0, (q 0 ⟨1, h⟩ : G) = 1) ∧
        (∀ i j (x : F i) (y : F j), ∃ h : x.1 * y.1 ∈ F (i + j),
          (q (i + j) ⟨_, h⟩ : G) = (q i x : G) * (q j y : G)) ∧
        leftGlobalDim G < ⊤
  · exact h1 R hfilt
  · by_cases hsplit :
        ∃ (A : Type) (_ : Ring A) (f : A →+* Rᵐᵒᵖ)
            (E : ModuleCat.{0} A ⥤ ModuleCat.{0} Rᵐᵒᵖ) (_ : E.PreservesZeroMorphisms),
          ¬ Function.Surjective f ∧ Nonempty (E ⊣ ModuleCat.restrictScalars.{0} f) ∧
          (∀ C : ShortComplex (ModuleCat.{0} A), C.ShortExact → (C.map E).ShortExact) ∧
          (∀ M, Nonempty (Retract M (E.obj ((ModuleCat.restrictScalars.{0} f).obj M)))) ∧
          leftGlobalDim A < ⊤
    · exact h2 R hsplit
    · exact h3 R n hn hsemi hfbn hkrull hgr hpoly hfilt hsplit hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
