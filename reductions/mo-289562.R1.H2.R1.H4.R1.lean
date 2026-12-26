import OMAReductions.R_mo_289562_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1_H2_R1.H4` (regular-element core of Goodearl-Warfield
Problem 1 for `n ≥ 2`) into three classical theorem families and a sharpened noncommutative
open core:
1. `H1` (Hereditary and semisimple Noetherian rings): `leftGlobalDim R ≤ 1` implies
   `HasKrullDevLe (n - 1) {I | P ≤ I ∧ c ∈ I}` for every prime two-sided ideal `P` and
   every element `c` regular modulo `P`.
2. `H2` (Commutative Noetherian rings, Serre-Auslander-Buchsbaum inequality): every
   commutative Noetherian ring `R` with `leftGlobalDim R ≤ n` (`n ≥ 2`) satisfies
   `HasKrullDevLe (n - 1) {I | P ≤ I ∧ c ∈ I}`.
3. `H3` (Gordon-Robson regular-element Krull drop at dimension `1`): if the prime quotient
   lattice `{I | P ≤ I}` already satisfies `HasKrullDevLe 1`, then quotienting by any
   element `c` regular modulo `P` yields `HasKrullDevLe (n - 1)`.
4. `H4` (Sharpened noncommutative open core): genuinely noncommutative left and right
   Noetherian rings with `2 ≤ leftGlobalDim R ≤ n` and prime ideals `P` whose quotient
   lattice has Krull deviation strictly above `1`.
-/

namespace OMA.R_mo_289562_R1_H2_R1_H4_R1

open OMA.S_mo_289562

/-- Hereditary and semisimple case (`leftGlobalDim R ≤ 1`) of the regular-element core. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (1 : ℕ∞) →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

/-- Commutative Noetherian case (Auslander-Buchsbaum-Serre inequality `Kdim ≤ gldim`). -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) →
    (∀ a b : R, a * b = b * a) →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

/-- Gordon-Robson regular-element drop when `R ⧸ P` has left Krull deviation at most `1`. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      HasKrullDevLe 1 {I : Submodule R R | P ≤ I} →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

/-- Sharpened noncommutative open core: noncommutative two-sided Noetherian rings with
`2 ≤ leftGlobalDim R ≤ n` and prime quotient lattice of Krull deviation strictly greater than `1`. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) →
    ¬ leftGlobalDim R ≤ (1 : ℕ∞) →
    ¬ (∀ a b : R, a * b = b * a) →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ¬ HasKrullDevLe 1 {I : Submodule R R | P ≤ I} →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_289562_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 R _ _ _ n hn hgd P hP2 hPtop hPprime c hcregL hcregR
  by_cases hgd1 : leftGlobalDim R ≤ (1 : ℕ∞)
  · exact h1 R n hn hgd1 P hP2 hPtop hPprime c hcregL hcregR
  · by_cases hcomm : ∀ a b : R, a * b = b * a
    · exact h2 R n hn hgd hcomm P hP2 hPtop hPprime c hcregL hcregR
    · by_cases hk1 : HasKrullDevLe 1 {I : Submodule R R | P ≤ I}
      · exact h3 R n hn P hP2 hPtop hPprime hk1 c hcregL hcregR
      · exact h4 R n hn hgd hgd1 hcomm P hP2 hPtop hPprime hk1 c hcregL hcregR

end OMA.R_mo_289562_R1_H2_R1_H4_R1
