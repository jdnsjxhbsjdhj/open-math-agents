import OMAReductions.R_arxiv_2307_09736_R2_H1_R1

/-!
Split H1 interval 259 ≤ n at n = 559.
-/

namespace OMA.R_arxiv_2307_09736_R2_H1_R1_H1_R1

open Finset Matrix
open OMA.R_arxiv_2307_09736_R2

def H1 : Prop :=
  ∀ n : ℕ, 259 ≤ n → n ≤ 559 → n % 4 = 1 →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
      (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))) →
    (∃ S : Submonoid ℕ, 2 ∈ S ∧
      (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
        (p^k % 4 = 3 → p^k + 1 ∈ S) ∧
        (p^k % 4 = 1 → 2 * (p^k + 1) ∈ S)) ∧
      92 ∈ S ∧ 116 ∈ S ∧ 156 ∈ S ∧ 172 ∈ S ∧ 188 ∈ S ∧ 236 ∈ S ∧
      (∀ m : ℕ, n ≤ m → m ≤ n + 3 → m ∉ S)) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 559 < n → n % 4 = 1 →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
      (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))) →
    (∃ S : Submonoid ℕ, 2 ∈ S ∧
      (∀ p k : ℕ, p.Prime → p ≠ 2 → k ≠ 0 →
        (p^k % 4 = 3 → p^k + 1 ∈ S) ∧
        (p^k % 4 = 1 → 2 * (p^k + 1) ∈ S)) ∧
      92 ∈ S ∧ 116 ∈ S ∧ 156 ∈ S ∧ 172 ∈ S ∧ 188 ∈ S ∧ 236 ∈ S ∧
      (∀ m : ℕ, n ≤ m → m ≤ n + 3 → m ∉ S)) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R2_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 559
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_arxiv_2307_09736_R2_H1_R1_H1_R1
