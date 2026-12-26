import OMAReductions.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1

/-!
Split H1 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H1_R1

open Polynomial OeisA217785
open private series_coeff series_sparse series_degree_le from OMAReductions.R_OeisA217785_conjecture_4_R2
open NumberField Finset
open Polynomial NumberField OeisA217785 Finset
open private series_sparse from OMAReductions.R_OeisA217785_conjecture_4_R2
open MulAction Equiv Equiv.Perm
open scoped Pointwise
open MulAction Equiv Equiv.Perm
open MulAction Equiv Equiv.Perm Polynomial
open Polynomial OeisA217785 MulAction Equiv Equiv.Perm
open Polynomial OeisA217785

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → Odd n → ¬ n.Prime → (¬ ∃ p : ℕ, p.Prime ∧ n+1 = 2*p) →
    Irreducible ((polyS n).map (Int.castRingHom ℚ))

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → Odd n → ¬ n.Prime → (¬ ∃ p : ℕ, p.Prime ∧ n+1 = 2*p) →
    Irreducible ((polyS n).map (Int.castRingHom ℚ))

theorem main : H1 → H2 → OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA217785_conjecture_4_R2_H1_R1_H2_R1_H1_R1
