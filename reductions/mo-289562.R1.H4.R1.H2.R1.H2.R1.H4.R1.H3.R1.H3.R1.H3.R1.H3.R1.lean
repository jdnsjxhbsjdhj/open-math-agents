import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3` (open core of
Goodearl-Warfield Problem 2) into three classical theorem families and a further sharpened open core:
1. `H1` (McConnell-Robson Theorem 7.3.7 / Kaplansky-Rees-Small change of rings for a normal regular
   element in the Jacobson radical): if `Rᵐᵒᵖ` contains a normal left-regular element `x` in
   `Ring.jacobson Rᵐᵒᵖ` whose two-sided principal quotient `Rᵐᵒᵖ ⧸ I` has finite left global
   dimension, then every cyclic right `R`-module has finite projective dimension. This covers formal
   power series rings `S[[t]]`, skew power series rings `S[[t; σ]]`, and normal-element completions
   over non-semilocal, non-FBN rings of finite global dimension.
2. `H2` (McConnell-Robson Theorem 7.5.3 / Fossum-Griffith-Reiten triangular Peirce corner bound):
   if `Rᵐᵒᵖ` admits a nontrivial idempotent `e` with `(1 - e) * s * e = 0` for all `s` whose corner
   quotients `Rᵐᵒᵖ ⧸ I₁` and `Rᵐᵒᵖ ⧸ I₂` (`I₁ = {s | s * e = 0}`, `I₂ = {s | (1 - e) * s = 0}`)
   both have finite left global dimension, then every cyclic right `R`-module has finite projective
   dimension. This covers all nontrivial triangular matrix rings and all nontrivial direct products
   over finite global dimension rings.
3. `H3` (Strict Morita equivalence, McConnell-Robson 3.5 / 7.1): if `ModuleCat.{0} Rᵐᵒᵖ` is
   equivalent to `ModuleCat.{0} A` for a non-isomorphic ring `A` of finite left global dimension,
   then every cyclic right `R`-module has finite projective dimension. This covers endomorphism
   rings of non-free progenerators where no ring homomorphism from `A` to `Rᵐᵒᵖ` need exist.
4. `H4` (Further sharpened open core): left and right Noetherian rings outside all previously
   peeled classes and outside `H1`, `H2`, and `H3`.
-/

namespace OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1

open CategoryTheory Function Set Ring ModuleCat OMA.S_mo_289562

/-- Normal regular element in the Jacobson radical case (McConnell-Robson Theorem 7.3.7): if `Rᵐᵒᵖ`
contains a normal left-regular element `x ∈ Ring.jacobson Rᵐᵒᵖ` whose principal two-sided quotient
has finite left global dimension, then every cyclic right `R`-module has finite projective
dimension. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (x : Rᵐᵒᵖ) (I : Ideal Rᵐᵒᵖ) (_ : I.IsTwoSided),
      x ∈ jacobson Rᵐᵒᵖ ∧
      (∀ a : Rᵐᵒᵖ, x * a = 0 → a = 0) ∧
      (∀ s : Rᵐᵒᵖ, ∃ t : Rᵐᵒᵖ, s * x = x * t) ∧
      I = Ideal.span ({x} : Set Rᵐᵒᵖ) ∧
      leftGlobalDim (Rᵐᵒᵖ ⧸ I) < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Triangular Peirce corner decomposition case (McConnell-Robson Theorem 7.5.3, subsuming finite
direct products and triangular matrix rings): if `Rᵐᵒᵖ` has a nontrivial idempotent `e` with
`(1 - e) * s * e = 0` whose two corner quotients have finite left global dimension, then every
cyclic right `R`-module has finite projective dimension. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (e : Rᵐᵒᵖ) (I₁ I₂ : Ideal Rᵐᵒᵖ) (_ : I₁.IsTwoSided) (_ : I₂.IsTwoSided),
      e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧
      (∀ s : Rᵐᵒᵖ, (1 - e) * s * e = 0) ∧
      (∀ s : Rᵐᵒᵖ, s ∈ I₁ ↔ s * e = 0) ∧
      (∀ s : Rᵐᵒᵖ, s ∈ I₂ ↔ (1 - e) * s = 0) ∧
      leftGlobalDim (Rᵐᵒᵖ ⧸ I₁) < ⊤ ∧ leftGlobalDim (Rᵐᵒᵖ ⧸ I₂) < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Strict Morita equivalence case: if `ModuleCat.{0} Rᵐᵒᵖ` is equivalent to `ModuleCat.{0} A` for
a non-isomorphic ring `A` of finite left global dimension, then every cyclic right `R`-module has
finite projective dimension. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],
    (∃ (A : Type) (_ : Ring A),
      ¬ Nonempty (A ≃+* Rᵐᵒᵖ) ∧
      Nonempty (ModuleCat.{0} A ≌ ModuleCat.{0} Rᵐᵒᵖ) ∧
      leftGlobalDim A < ⊤) →
    ∀ J : Ideal Rᵐᵒᵖ, projDim Rᵐᵒᵖ (of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

/-- Further sharpened open core: non-semilocal, non-left-FBN, Krull-dimension-greater-than-1 left
and right Noetherian rings outside all previously peeled families and outside normal-regular
Jacobson quotients, triangular Peirce decompositions, and strict Morita equivalences. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ), 1 ≤ n →
  let T := Rᵐᵒᵖ
  let gld := @leftGlobalDim
  ¬ IsSemisimpleRing (R ⧸ jacobson R) →
  ¬ (∀ (P : Ideal R) [P.IsTwoSided], P ≠ ⊤ → (∀ a b, (∀ x, a * x * b ∈ P) → a ∈ P ∨ b ∈ P) →
    ∀ E : Ideal (R ⧸ P), (∀ L, L ≠ ⊥ → E ⊓ L ≠ ⊥) → ∃ (Q : Ideal (R ⧸ P)) (_ : Q.IsTwoSided), Q ≠ ⊥ ∧ Q ≤ E) →
  ¬ HasKrullDevLe 1 (univ : Set (Ideal R)) →
  ¬ (∃ (A : ℕ → AddSubgroup R) (_ : GradedRing A), IsSemisimpleRing (A 0 ⧸ jacobson (A 0))) →
  ¬ (∃ (S : Type) (_ : Ring S), Nonempty (R ≃+* Polynomial S) ∧ gld S < ⊤) →
  ¬ (∃ (F : ℕ → AddSubgroup T) (G : Type) (_ : Ring G) (A : ℕ → AddSubgroup G) (_ : GradedRing A) (q : ∀ n, F n →+ A n),
    F 0 ≠ ⊤ ∧ (∀ n, F n ≤ F (n + 1)) ∧ (∀ x, ∃ n, x ∈ F n) ∧ (∀ n, Surjective (q n)) ∧
    (∀ x, q 0 x = 0 ↔ x.1 = 0) ∧ (∀ n x, q (n + 1) x = 0 ↔ x.1 ∈ F n) ∧ (∃ h, (q 0 ⟨1, h⟩ : G) = 1) ∧
    (∀ i j x y, ∃ h, (q (i + j) ⟨x.1 * y.1, h⟩ : G) = (q i x : G) * (q j y : G)) ∧ gld G < ⊤) →
  ¬ (∃ (A : Type) (_ : Ring A) (f : A →+* T) (E : ModuleCat.{0} A ⥤ ModuleCat.{0} T) (_ : E.PreservesZeroMorphisms),
    ¬ Surjective f ∧ Nonempty (E ⊣ restrictScalars.{0} f) ∧ (∀ C : ShortComplex _, C.ShortExact → (C.map E).ShortExact) ∧
    (∀ M, Nonempty (Retract M (E.obj ((restrictScalars.{0} f).obj M)))) ∧ gld A < ⊤) →
  ¬ (∃ (x : T) (I : Ideal T) (_ : I.IsTwoSided), x ∈ jacobson T ∧ (∀ a, x * a = 0 → a = 0) ∧
    (∀ s, ∃ t, s * x = x * t) ∧ I = Ideal.span {x} ∧ gld (T ⧸ I) < ⊤) →
  ¬ (∃ (e : T) (I₁ I₂ : Ideal T) (_ : I₁.IsTwoSided) (_ : I₂.IsTwoSided), e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧
    (∀ s, (1 - e) * s * e = 0) ∧ (∀ s, s ∈ I₁ ↔ s * e = 0) ∧ (∀ s, s ∈ I₂ ↔ (1 - e) * s = 0) ∧
    gld (T ⧸ I₁) < ⊤ ∧ gld (T ⧸ I₂) < ⊤) →
  ¬ (∃ (A : Type) (_ : Ring A), ¬ Nonempty (A ≃+* T) ∧ Nonempty (ModuleCat.{0} A ≌ ModuleCat.{0} T) ∧ gld A < ⊤) →
  (∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S], projDim R (of R S) ≤ (n : ℕ∞)) →
  ∀ J : Ideal T, projDim T (of T (T ⧸ J)) < ⊤

theorem main :
    H1 → H2 → H3 → H4 →
      OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 R _ _ _ n hn hsemi hfbn hkrull hgr hpoly hfilt hsplit hsimp
  by_cases hnorm :
      ∃ (x : Rᵐᵒᵖ) (I : Ideal Rᵐᵒᵖ) (_ : I.IsTwoSided),
        x ∈ jacobson Rᵐᵒᵖ ∧
        (∀ a : Rᵐᵒᵖ, x * a = 0 → a = 0) ∧
        (∀ s : Rᵐᵒᵖ, ∃ t : Rᵐᵒᵖ, s * x = x * t) ∧
        I = Ideal.span ({x} : Set Rᵐᵒᵖ) ∧
        leftGlobalDim (Rᵐᵒᵖ ⧸ I) < ⊤
  · exact h1 R hnorm
  · by_cases hpeirce :
        ∃ (e : Rᵐᵒᵖ) (I₁ I₂ : Ideal Rᵐᵒᵖ) (_ : I₁.IsTwoSided) (_ : I₂.IsTwoSided),
          e * e = e ∧ e ≠ 0 ∧ e ≠ 1 ∧
          (∀ s : Rᵐᵒᵖ, (1 - e) * s * e = 0) ∧
          (∀ s : Rᵐᵒᵖ, s ∈ I₁ ↔ s * e = 0) ∧
          (∀ s : Rᵐᵒᵖ, s ∈ I₂ ↔ (1 - e) * s = 0) ∧
          leftGlobalDim (Rᵐᵒᵖ ⧸ I₁) < ⊤ ∧ leftGlobalDim (Rᵐᵒᵖ ⧸ I₂) < ⊤
    · exact h2 R hpeirce
    · by_cases hmorita :
          ∃ (A : Type) (_ : Ring A),
            ¬ Nonempty (A ≃+* Rᵐᵒᵖ) ∧
            Nonempty (ModuleCat.{0} A ≌ ModuleCat.{0} Rᵐᵒᵖ) ∧
            leftGlobalDim A < ⊤
      · exact h3 R hmorita
      · exact h4 R n hn hsemi hfbn hkrull hgr hpoly hfilt hsplit hnorm hpeirce hmorita hsimp

end OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1
