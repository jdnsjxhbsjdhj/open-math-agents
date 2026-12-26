import OMAReductions.R_mse_4815847_R1_H2_R1

/-!
Split H1 interval 250 < n at n = 550.
-/

namespace OMA.R_mse_4815847_R1_H2_R1_H1_R1

open OMA.S_mse_4815847
open Finset
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 550 → n % 2 = 0 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → n % 2 = 0 → ∀ a b d : ℤ,
    0 < a → 0 < b → a ≤ 2*(n:ℤ) → b ≤ 2*(n:ℤ) → |d| ≤ 4*(n:ℤ)^2+1 →
    2*a ≠ 3*b → b < a → a^2 + 4*n*a*b < ((n:ℤ)*b)^2 →
    (∑ p ∈ (entries n).filter (fun p => d < a*(p.1:ℤ)+b*p.2), p.1.choose p.2) ≠
      ∑ p ∈ (entries n).filter (fun p => a*(p.1:ℤ)+b*p.2 ≤ d), p.1.choose p.2

theorem main : H1 → H2 → OMA.R_mse_4815847_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 550
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_4815847_R1_H2_R1_H1_R1
