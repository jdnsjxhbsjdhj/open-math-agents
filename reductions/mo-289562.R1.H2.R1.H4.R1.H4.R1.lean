import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H2_R1_H4_R1.H4` (noncommutative open core of
Goodearl-Warfield Problem 1 for `2 ≤ leftGlobalDim R ≤ n`) into three classical theorem families
and a further sharpened noncommutative open core:
1. `H1` (Split-central finite projective / Azumaya-matrix-crossed-product descent): if `R` is a
   finitely generated projective module over a central subring `C` that is a `C`-module direct
   summand of `R`, then `HasKrullDevLe (n - 1) {I | P ≤ I ∧ c ∈ I}` holds.
2. `H2` (PBW / filtered-to-graded regular commutative descent, McConnell-Robson 6.5.6 + ABS): if
   `R` admits an exhaustive `ℕ`-filtration whose associated graded ring `G` is a commutative
   Noetherian `ℕ`-graded ring with `leftGlobalDim G ≤ n`, then
   `HasKrullDevLe (n - 1) {I | P ≤ I ∧ c ∈ I}` holds.
3. `H3` (Gordon-Robson general regular-element Krull drop, McConnell-Robson 6.3.9): if the prime
   quotient lattice `{I | P ≤ I}` already satisfies `HasKrullDevLe n`, then quotienting by any
   element `c` regular modulo `P` yields `HasKrullDevLe (n - 1)`.
4. `H4` (Further sharpened noncommutative open core): genuinely noncommutative two-sided
   Noetherian rings outside `H1` and `H2` with `2 ≤ leftGlobalDim R ≤ n` and a prime two-sided
   ideal `P` whose quotient lattice fails `HasKrullDevLe n`.
-/

namespace OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1

open OMA.S_mo_289562

/-- Split-central finite projective descent (covers matrix rings, triangular rings, finite group
rings, crossed products, quaternion/Clifford algebras, and split Azumaya algebras over commutative
Noetherian rings). -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) →
    (∃ (C : Subring R),
      (∀ x ∈ C, ∀ r : R, x * r = r * x) ∧
      Module.Finite C R ∧
      Module.Projective C R ∧
      ∃ τ : R →ₗ[C] C, τ 1 = 1) →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

/-- PBW / filtered-to-graded descent (covers universal enveloping algebras of finite-dimensional
Lie algebras and PBW deformations of regular commutative Noetherian rings). -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n →
    (∃ (F : ℕ → AddSubgroup R)
        (G : Type) (_ : CommRing G) (_ : IsNoetherianRing G)
        (A : ℕ → AddSubgroup G) (_ : GradedRing A)
        (gr : ∀ k : ℕ, F k →+ G),
      Monotone F ∧
      (1 : R) ∈ F 0 ∧
      (∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j)) ∧
      (∀ r : R, ∃ k : ℕ, r ∈ F k) ∧
      (∀ k (x : F k), gr k x ∈ A k) ∧
      (∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g) ∧
      (∀ x : F 0, gr 0 x = 0 → (x : R) = 0) ∧
      (∀ k (x : F (k + 1)), gr (k + 1) x = 0 → (x : R) ∈ F k) ∧
      (∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
        gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y) ∧
      leftGlobalDim G ≤ (n : ℕ∞)) →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

/-- Gordon-Robson general regular-element Krull drop at dimension `n ≥ 2`. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      HasKrullDevLe n {I : Submodule R R | P ≤ I} →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

/-- Further sharpened noncommutative open core: genuinely noncommutative two-sided Noetherian
rings outside `H1` and `H2`, with `2 ≤ leftGlobalDim R ≤ n` and prime quotient lattice failing
`HasKrullDevLe n`. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) →
    ¬ leftGlobalDim R ≤ (1 : ℕ∞) →
    ¬ (∀ a b : R, a * b = b * a) →
    ¬ (∃ (C : Subring R),
        (∀ x ∈ C, ∀ r : R, x * r = r * x) ∧
        Module.Finite C R ∧
        Module.Projective C R ∧
        ∃ τ : R →ₗ[C] C, τ 1 = 1) →
    ¬ (∃ (F : ℕ → AddSubgroup R)
          (G : Type) (_ : CommRing G) (_ : IsNoetherianRing G)
          (A : ℕ → AddSubgroup G) (_ : GradedRing A)
          (gr : ∀ k : ℕ, F k →+ G),
        Monotone F ∧
        (1 : R) ∈ F 0 ∧
        (∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j)) ∧
        (∀ r : R, ∃ k : ℕ, r ∈ F k) ∧
        (∀ k (x : F k), gr k x ∈ A k) ∧
        (∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g) ∧
        (∀ x : F 0, gr 0 x = 0 → (x : R) = 0) ∧
        (∀ k (x : F (k + 1)), gr (k + 1) x = 0 → (x : R) ∈ F k) ∧
        (∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
          gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y) ∧
        leftGlobalDim G ≤ (n : ℕ∞)) →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ¬ HasKrullDevLe n {I : Submodule R R | P ≤ I} →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_289562_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 R _ _ _ n hn hgd hgd1 hcomm P hP2 hPtop hPprime _ c hcregL hcregR
  by_cases hcent :
      ∃ (C : Subring R),
        (∀ x ∈ C, ∀ r : R, x * r = r * x) ∧
        Module.Finite C R ∧
        Module.Projective C R ∧
        ∃ τ : R →ₗ[C] C, τ 1 = 1
  · exact h1 R n hn hgd hcent P hP2 hPtop hPprime c hcregL hcregR
  · by_cases hpbw :
        ∃ (F : ℕ → AddSubgroup R)
          (G : Type) (_ : CommRing G) (_ : IsNoetherianRing G)
          (A : ℕ → AddSubgroup G) (_ : GradedRing A)
          (gr : ∀ k : ℕ, F k →+ G),
          Monotone F ∧
          (1 : R) ∈ F 0 ∧
          (∀ i j : ℕ, ∀ x ∈ F i, ∀ y ∈ F j, x * y ∈ F (i + j)) ∧
          (∀ r : R, ∃ k : ℕ, r ∈ F k) ∧
          (∀ k (x : F k), gr k x ∈ A k) ∧
          (∀ k, ∀ g ∈ A k, ∃ x : F k, gr k x = g) ∧
          (∀ x : F 0, gr 0 x = 0 → (x : R) = 0) ∧
          (∀ k (x : F (k + 1)), gr (k + 1) x = 0 → (x : R) ∈ F k) ∧
          (∀ i j (x : F i) (y : F j) (hxy : (x : R) * (y : R) ∈ F (i + j)),
            gr (i + j) ⟨(x : R) * (y : R), hxy⟩ = gr i x * gr j y) ∧
          leftGlobalDim G ≤ (n : ℕ∞)
    · exact h2 R n hn hpbw P hP2 hPtop hPprime c hcregL hcregR
    · by_cases hkn : HasKrullDevLe n {I : Submodule R R | P ≤ I}
      · exact h3 R n hn P hP2 hPtop hPprime hkn c hcregL hcregR
      · exact h4 R n hn hgd hgd1 hcomm hcent hpbw P hP2 hPtop hPprime hkn c hcregL hcregR

end OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1
