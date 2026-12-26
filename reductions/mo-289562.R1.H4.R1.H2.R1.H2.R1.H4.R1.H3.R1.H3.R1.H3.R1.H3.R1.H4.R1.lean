import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4`
(open core of Goodearl-Warfield Problem 2) into three classical theorem families and a further
sharpened open core:
1. `H1` (McConnell-Robson Theorem 7.2.8, bimodule-split overring descent): if `Rᵐᵒᵖ` admits a
   proper ring homomorphism `f : Rᵐᵒᵖ →+* S` into a ring `S` of finite left global dimension such
   that `Rᵐᵒᵖ` is a bimodule retract of `S` and `S` has finite projective dimension as a left
   `Rᵐᵒᵖ`-module, then every cyclic right `R`-module has finite projective dimension. This covers
   fixed rings `S^G` with invertible group order and bimodule-split subrings of finite global
   dimension rings.
2. `H2` (Non-Jacobson normal regular element patching, McConnell-Robson 7.3.5 + Ore localization):
   if `Rᵐᵒᵖ` contains a non-unit normal left-regular element `x` generating a two-sided ideal `I`
   whose quotient `Rᵐᵒᵖ ⧸ I` and Ore localization `S = Rᵐᵒᵖ[x⁻¹]` both have finite left global
   dimension, then every cyclic right `R`-module has finite projective dimension.
3. `H3` (Central Zariski open cover patching): if the center `Subring.center Rᵐᵒᵖ` admits a finite
   family of non-unit elements generating the unit ideal such that each central localization has
   finite left global dimension, then every cyclic right `R`-module has finite projective dimension.
4. `H4` (Further sharpened open core): left and right Noetherian rings outside the previously
   peeled non-semilocal, non-left-FBN, Krull-dimension-greater-than-1, graded, Jacobson-normal,
   Peirce, and Morita classes, and outside `H1`, `H2`, and `H3`.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1

open CategoryTheory Function Set Ring ModuleCat OMA.S_mo_289562

/-- Bimodule-split overring descent (McConnell-Robson Theorem 7.2.8): if `Rᵐᵒᵖ` embeds via a
proper ring homomorphism `f : Rᵐᵒᵖ →+* S` as a bimodule retract of a ring `S` of finite left
global dimension with finite projective dimension as a left `Rᵐᵒᵖ`-module, then every cyclic right
`R`-module has finite projective dimension. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (S : Type) (_ : Ring S) (f : Rᵐᵒᵖ →+* S) (π : S →+ Rᵐᵒᵖ),
      ¬ Surjective f ∧
      (∀ a b : Rᵐᵒᵖ, ∀ s : S, π (f a * s * f b) = a * π s * b) ∧
      π 1 = 1 ∧
      projDim Rᵐᵒᵖ ((restrictScalars.{0} f).obj (of S S)) < ⊤ ∧
      leftGlobalDim S < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Non-Jacobson normal regular element patching: if `Rᵐᵒᵖ` has a non-unit normal left-regular
element `x` generating a two-sided ideal `I` such that both `Rᵐᵒᵖ ⧸ I` and the Ore localization
`S` at `x` have finite left global dimension, then every cyclic right `R`-module has finite
projective dimension. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (x : Rᵐᵒᵖ) (I : Ideal Rᵐᵒᵖ) (_ : I.IsTwoSided) (S : Type) (_ : Ring S) (f : Rᵐᵒᵖ →+* S),
      ¬ IsUnit x ∧
      (∀ a : Rᵐᵒᵖ, x * a = 0 → a = 0) ∧
      (∀ s : Rᵐᵒᵖ, ∃ t : Rᵐᵒᵖ, s * x = x * t) ∧
      I = Ideal.span ({x} : Set Rᵐᵒᵖ) ∧
      leftGlobalDim (Rᵐᵒᵖ ⧸ I) < ⊤ ∧
      IsUnit (f x) ∧
      (∀ s : S, ∃ (k : ℕ) (t : Rᵐᵒᵖ), (f x) ^ k * s = f t) ∧
      (∀ t : Rᵐᵒᵖ, f t = 0 → t = 0) ∧
      leftGlobalDim S < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Central Zariski open cover patching: if `Subring.center Rᵐᵒᵖ` has a finite family of non-unit
elements generating the unit ideal such that each central localization has finite left global
dimension, then every cyclic right `R`-module has finite projective dimension. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (m : ℕ) (z a : Fin m → Subring.center Rᵐᵒᵖ),
      (∀ i : Fin m, ¬ IsUnit (z i : Rᵐᵒᵖ)) ∧
      ∑ i : Fin m, a i * z i = 1 ∧
      ∀ i : Fin m, ∃ (S : Type) (_ : Ring S) (f : Rᵐᵒᵖ →+* S),
        IsUnit (f (z i : Rᵐᵒᵖ)) ∧
        (∀ s : S, ∃ (k : ℕ) (t : Rᵐᵒᵖ), (f (z i : Rᵐᵒᵖ)) ^ k * s = f t) ∧
        (∀ t : Rᵐᵒᵖ, f t = 0 → ∃ k : ℕ, (z i : Rᵐᵒᵖ) ^ k * t = 0) ∧
        leftGlobalDim S < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Further sharpened open core: non-semilocal, non-left-FBN, Krull-dimension-greater-than-1 left
and right Noetherian rings outside the graded, Jacobson-normal, Peirce, Morita, bimodule-split
overring, normal-regular patching, and central Zariski open cover families. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ), 1 ≤ n →
  let T := Rᵐᵒᵖ
  let gld := @leftGlobalDim
  ¬ IsSemisimpleRing (R ⧸ jacobson R) →
  ¬ (∀ (P : Ideal R) [P.IsTwoSided], P ≠ ⊤ → (∀ a b, (∀ x, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
    ∀ E : Ideal (R ⧸ P), (∀ L, L ≠ ⊥ → E ⊓ L ≠ ⊥) → ∃ (Q : Ideal (R ⧸ P)) (_ : Q.IsTwoSided), Q ≠ ⊥ ∧ Q ≤ E) →
  ¬ HasKrullDevLe 1 (univ : Set (Ideal R)) →
  ¬ (∃ (A : ℕ → AddSubgroup R) (_ : GradedRing A), IsSemisimpleRing (A 0 ⧸ jacobson (A 0))) →
  ¬ (∃ (x : T) (I : Ideal T) (_ : I.IsTwoSided), x ∈ jacobson T ∧ (∀ a, x * a = 0 → a = 0) ∧
    (∀ s, ∃ t, s * x = x * t) ∧ I = Ideal.span {x} ∧ gld (T ⧸ I) < ⊤) →
  ¬ (∃ (e : T) (I₁ I₂ : Ideal T) (_ : I₁.IsTwoSided) (_ : I₂.IsTwoSided), e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧
    (∀ s, (1 - e) * s * e = 0) ∧ (∀ s, s ∈ I₁ ↔ s * e = 0) ∧ (∀ s, s ∈ I₂ ↔ (1 - e) * s = 0) ∧
    gld (T ⧸ I₁) < ⊤ ∧ gld (T ⧸ I₂) < ⊤) →
  ¬ (∃ (A : Type) (_ : Ring A), ¬ Nonempty (A ≃+* T) ∧ Nonempty (ModuleCat.{0} A ≌ ModuleCat.{0} T) ∧ gld A < ⊤) →
  ¬ (∃ (S : Type) (_ : Ring S) (f : T →+* S) (π : S →+ T), ¬ Surjective f ∧
    (∀ a b : T, ∀ s : S, π (f a * s * f b) = a * π s * b) ∧ π 1 = 1 ∧
    projDim T ((restrictScalars.{0} f).obj (of S S)) < ⊤ ∧ gld S < ⊤) →
  ¬ (∃ (x : T) (I : Ideal T) (_ : I.IsTwoSided) (S : Type) (_ : Ring S) (f : T →+* S),
    ¬ IsUnit x ∧ (∀ a, x * a = 0 → a = 0) ∧ (∀ s, ∃ t, s * x = x * t) ∧ I = Ideal.span {x} ∧
    gld (T ⧸ I) < ⊤ ∧ IsUnit (f x) ∧ (∀ s : S, ∃ k t, (f x) ^ k * s = f t) ∧
    (∀ t, f t = 0 → t = 0) ∧ gld S < ⊤) →
  ¬ (∃ (m : ℕ) (z a : Fin m → Subring.center T), (∀ i, ¬ IsUnit (z i : T)) ∧ ∑ i, a i * z i = 1 ∧
    ∀ i, ∃ (S : Type) (_ : Ring S) (f : T →+* S), IsUnit (f (z i : T)) ∧
      (∀ s : S, ∃ k t, (f (z i : T)) ^ k * s = f t) ∧ (∀ t, f t = 0 → ∃ k, (z i : T) ^ k * t = 0) ∧ gld S < ⊤) →
  (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S], projDim R (of R S) ≤ (n : ℕ∞)) →
  ∀ J : Ideal T, projDim T (of T (T ⧸ J)) < ⊤

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 R _ _ _ n hn
  dsimp only
  intro hsemi hfbn hkrull hgr _ _ _ hnorm hpeirce hmorita hsimp
  by_cases hover :
      ∃ (S : Type) (_ : Ring S) (f : Rᵐᵒᵖ →+* S) (π : S →+ Rᵐᵒᵖ),
        ¬ Surjective f ∧
        (∀ a b : Rᵐᵒᵖ, ∀ s : S, π (f a * s * f b) = a * π s * b) ∧
        π 1 = 1 ∧
        projDim Rᵐᵒᵖ ((restrictScalars.{0} f).obj (of S S)) < ⊤ ∧
        leftGlobalDim S < ⊤
  · exact h1 R hover
  · by_cases hpatch :
        ∃ (x : Rᵐᵒᵖ) (I : Ideal Rᵐᵒᵖ) (_ : I.IsTwoSided) (S : Type) (_ : Ring S) (f : Rᵐᵒᵖ →+* S),
          ¬ IsUnit x ∧
          (∀ a : Rᵐᵒᵖ, x * a = 0 → a = 0) ∧
          (∀ s : Rᵐᵒᵖ, ∃ t : Rᵐᵒᵖ, s * x = x * t) ∧
          I = Ideal.span ({x} : Set Rᵐᵒᵖ) ∧
          leftGlobalDim (Rᵐᵒᵖ ⧸ I) < ⊤ ∧
          IsUnit (f x) ∧
          (∀ s : S, ∃ (k : ℕ) (t : Rᵐᵒᵖ), (f x) ^ k * s = f t) ∧
          (∀ t : Rᵐᵒᵖ, f t = 0 → t = 0) ∧
          leftGlobalDim S < ⊤
    · exact h2 R hpatch
    · by_cases hzar :
          ∃ (m : ℕ) (z a : Fin m → Subring.center Rᵐᵒᵖ),
            (∀ i : Fin m, ¬ IsUnit (z i : Rᵐᵒᵖ)) ∧
            ∑ i : Fin m, a i * z i = 1 ∧
            ∀ i : Fin m, ∃ (S : Type) (_ : Ring S) (f : Rᵐᵒᵖ →+* S),
              IsUnit (f (z i : Rᵐᵒᵖ)) ∧
              (∀ s : S, ∃ (k : ℕ) (t : Rᵐᵒᵖ), (f (z i : Rᵐᵒᵖ)) ^ k * s = f t) ∧
              (∀ t : Rᵐᵒᵖ, f t = 0 → ∃ k : ℕ, (z i : Rᵐᵒᵖ) ^ k * t = 0) ∧
              leftGlobalDim S < ⊤
      · exact h3 R hzar
      · exact h4 R n hn hsemi hfbn hkrull hgr hnorm hpeirce hmorita hover hpatch hzar hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
