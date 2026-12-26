import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H2_R1

/-!
Split H1 interval 3 < n at n = 303.
-/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H1_R1

open OeisA2426
open Polynomial in
open Polynomial in
open Polynomial in
open Polynomial in

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 303 → n.primeFactors.Nontrivial → Odd n →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod % p = 1) →
    ¬ a n ≡ 1 [MOD n ^ 2]

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → n.primeFactors.Nontrivial → Odd n →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod % p = 1) →
    ¬ a n ≡ 1 [MOD n ^ 2]

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H1_R1
