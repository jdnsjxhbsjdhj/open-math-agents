import OMAReductions.R_mo_289562_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sub-reduction of `OMA.R_mo_289562_R1.H2` (Goodearl-Warfield Problem 1 for global dimension `n ≥ 2`):
1. `H1` (Prime-ideal reduction of Gabriel-Rentschler Krull deviation): for any left Noetherian ring
   `R` and `n : ℕ`, `HasKrullDevLe n Set.univ` follows from `HasKrullDevLe n {I | P ≤ I}` over all
   prime two-sided ideals `P` of `R`.
2. `H2` (Essential-quotient reduction of Krull deviation): for any left Noetherian ring `R`, any
   left ideal `P`, and `k : ℕ`, `HasKrullDevLe (k + 1) {I | P ≤ I}` follows from
   `HasKrullDevLe k {I | E ≤ I}` over all left ideals `E ≥ P` essential above `P`.
3. `H3` (Goldie regular-element theorem): in any left Noetherian ring `R`, for every prime
   two-sided ideal `P` and every left ideal `E ≥ P` essential above `P`, there exists `c ∈ E`
   regular modulo `P`.
4. `H4` (Regular-element core): for any left and right Noetherian ring `R` with
   `leftGlobalDim R ≤ n` (`n ≥ 2`), every prime two-sided ideal `P`, and every element `c` regular
   modulo `P`, the quotient lattice `{I | P ≤ I ∧ c ∈ I}` has `HasKrullDevLe (n - 1)`.
-/

namespace OMA.R_mo_289562_R1_H2_R1

open OMA.S_mo_289562

/-- Prime-ideal reduction of Gabriel-Rentschler Krull deviation for left Noetherian rings. -/
def H1 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] (n : ℕ),
    (∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      HasKrullDevLe n {I : Submodule R R | P ≤ I}) →
    HasKrullDevLe n (Set.univ : Set (Submodule R R))

/-- Essential-quotient reduction of `HasKrullDevLe (k + 1)` above a left ideal `P`. -/
def H2 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] (P : Submodule R R) (k : ℕ),
    (∀ (E : Submodule R R), P ≤ E → (∀ C : Submodule R R, P ≤ C → C ⊓ E = P → C = P) →
      HasKrullDevLe k {I : Submodule R R | E ≤ I}) →
    HasKrullDevLe (k + 1) {I : Submodule R R | P ≤ I}

/-- Goldie regular-element theorem: every left ideal `E ≥ P` essential above a prime two-sided
ideal `P` in a left Noetherian ring contains an element regular modulo `P`. -/
def H3 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] (P : Submodule R R),
    Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
    ∀ (E : Submodule R R), P ≤ E → (∀ C : Submodule R R, P ≤ C → C ⊓ E = P → C = P) →
    ∃ c ∈ E, (∀ x : R, x * c ∈ P → x ∈ P) ∧ (∀ x : R, c * x ∈ P → x ∈ P)

/-- Sharp regular-element core of Goodearl-Warfield Problem 1 for `n ≥ 2`. -/
def H4 : Prop :=
  ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (n : ℕ),
    2 ≤ n → leftGlobalDim R ≤ (n : ℕ∞) →
    ∀ (P : Submodule R R),
      Ideal.IsTwoSided P → P ≠ ⊤ → (∀ a b : R, (∀ r : R, a * r * b ∈ P) → a ∈ P ∨ b ∈ P) →
      ∀ c : R, (∀ x : R, x * c ∈ P → x ∈ P) → (∀ x : R, c * x ∈ P → x ∈ P) →
      HasKrullDevLe (n - 1) {I : Submodule R R | P ≤ I ∧ c ∈ I}

private lemma hasKrullDevLe_mono {L : Type} [PartialOrder L] :
    ∀ (k : ℕ) {S T : Set L}, S ⊆ T → HasKrullDevLe k T → HasKrullDevLe k S
  | 0, _, _, hST, hT => fun a ha hanti => hT a (fun i => hST (ha i)) hanti
  | k + 1, _, _, hST, hT => fun a ha hanti => by
      obtain ⟨N, hN⟩ := hT a (fun i => hST (ha i)) hanti
      refine ⟨N, fun i hi => hasKrullDevLe_mono k ?_ (hN i hi)⟩
      rintro x ⟨hxS, hlo, hhi⟩
      exact ⟨hST hxS, hlo, hhi⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_289562_R1.H2 := by
  intro h1 h2 h3 h4 R _ _ _ n hn hgd
  apply h1 R n
  intro P hP2 hPtop hPprime
  have hn' : (n - 1) + 1 = n := by omega
  rw [← hn']
  apply h2 R P (n - 1)
  intro E hPE hEess
  obtain ⟨c, hcE, hcregL, hcregR⟩ := h3 R P hP2 hPtop hPprime E hPE hEess
  have hc := h4 R n hn hgd P hP2 hPtop hPprime c hcregL hcregR
  refine hasKrullDevLe_mono (n - 1) ?_ hc
  intro I hEI
  exact ⟨hPE.trans hEI, hEI hcE⟩

end OMA.R_mo_289562_R1_H2_R1
