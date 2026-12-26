import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3

/-!
Split H1 at n = 300.
-/

namespace OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n.Prime → 7 ≤ n →
    (∃ M : ℕ, 0 < M ∧ 120 ∣ M ∧ (∀ d : ℕ, 0 < d → d ≤ n → d ∣ M) ∧
      ∀ t : Fin M, 120 ∣ t.val → (∀ d : ℕ, 0 < d → d < n → d ∣ t.val) →
        ¬ n ∣ t.val →
        ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ p-1 ∣ M ∧ 2 ≤ r ∧ t.val % (p-1) = r ∧
          (∀ b : Fin p, b.val ≠ 0 →
            (∑ i ∈ range b.val, i^r) % p ≠ b.val^r % p) ∧
          (∑ i ∈ range (p/2), (i+1)^(r-1)) % p ≠ 0)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n.Prime → 7 ≤ n →
    (∃ M : ℕ, 0 < M ∧ 120 ∣ M ∧ (∀ d : ℕ, 0 < d → d ≤ n → d ∣ M) ∧
      ∀ t : Fin M, 120 ∣ t.val → (∀ d : ℕ, 0 < d → d < n → d ∣ t.val) →
        ¬ n ∣ t.val →
        ∃ p r : ℕ, p.Prime ∧ 3 ≤ p ∧ p-1 ∣ M ∧ 2 ≤ r ∧ t.val % (p-1) = r ∧
          (∀ b : Fin p, b.val ≠ 0 →
            (∑ i ∈ range b.val, i^r) % p ≠ b.val^r % p) ∧
          (∑ i ∈ range (p/2), (i+1)^(r-1)) % p ≠ 0)

theorem main : H1 → H2 → OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R3_H1_R1
