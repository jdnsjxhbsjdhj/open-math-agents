import OMAReductions.R_mo_239499_R1_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction mo-239499.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step mo-239499.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @bigdegenenergy

namespace OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-- Window (`247 < m ≤ 367`) same-branch semiprimes: finite, closed by the complete
factorizations of both Aurifeuillean branches of `2 ^ (2 * m) + 1`. -/
def H1 : Prop := ∀ m p q n : ℕ, n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  247 < m → m ≤ 367 →
  p.Prime → q.Prime → p < q → p % 8 ≠ q % 8 →
  4 * m ∣ p - 1 → 4 * m ∣ q - 1 →
  (p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨ p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1) →
  p * q ≠ 4 + n ^ 2

/-- Tail (`367 < m`) same-branch semiprimes with aligned sign, with all invariants
of the parent step. -/
def H2 : Prop := ∀ m p q n a b c B : ℕ, ∀ ε σ : ℤ,
  n % 2 = 1 →
  m % 2 = 1 → ¬ 9 ∣ m → (∀ r : ℕ, r.Prime → r ∣ m → r = 3 ∨ r % 3 = 1) →
  (m % 3 = 1 ∨ m % 9 = 3) → 367 < m →
  p.Prime → q.Prime → p % 4 = 1 → q % 4 = 1 →
  orderOf (2 : ZMod p) % 8 = 4 → orderOf (2 : ZMod q) % 8 = 4 →
  p < q → p % 8 ≠ q % 8 →
  1 ≤ a → a < b → a % 2 ≠ b % 2 → 6 ≤ a * b →
  p = 4 * m * a + 1 → q = 4 * m * b + 1 →
  (m % 3 = 1 → a % 3 ≠ 2 ∧ b % 3 ≠ 2) →
  (m % 9 = 3 → 3 ∣ n ∧ (a + b) % 3 = 1) →
  16 * m ^ 2 * a * b + 4 * m * (a + b) = n ^ 2 + 3 →
  (8 * a * b * m + a + b) ^ 2 = a * b * (2 * n) ^ 2 + (a + b) ^ 2 + 12 * a * b →
  (∀ s : ℕ, a * b = s ^ 2 → (16 * m - 15) * a < b) →
  ((ε = -1 ∧ B = 2 ^ m - 2 ^ ((m + 1) / 2) + 1) ∨
   (ε = 1 ∧ B = 2 ^ m + 2 ^ ((m + 1) / 2) + 1)) →
  p * q * c = B →
  c % 8 = 5 → ¬ 25 ∣ c →
  (((ε = -1 ∧ (m % 8 = 3 ∨ m % 8 = 5)) ∨ (ε = 1 ∧ (m % 8 = 1 ∨ m % 8 = 7))) →
    5 ∣ c ∧ c % 40 = 5) →
  (((ε = -1 ∧ (m % 8 = 1 ∨ m % 8 = 7)) ∨ (ε = 1 ∧ (m % 8 = 3 ∨ m % 8 = 5))) →
    ¬ 5 ∣ c) →
  (m % 9 = 3 →
    ((ε = -1 ∧ (m % 24 = 9 ∨ m % 24 = 15)) ∨ (ε = 1 ∧ (m % 24 = 3 ∨ m % 24 = 21))) →
    13 ∣ c) →
  (∀ r : ℕ, r.Prime → r ∣ c →
    r % 4 = 1 ∧ orderOf (2 : ZMod r) % 8 = 4 ∧ orderOf (2 : ZMod r) / 4 ∣ m) →
  (σ = 1 ∨ σ = -1) →
  ((p * q : ℤ) ∣ (2 : ℤ) ^ (m + 1) - σ * (n : ℤ)) →
  (∃ u v : ℤ,
    u ^ 2 + v ^ 2 = (c : ℤ) ∧
    Int.gcd u v = 1 ∧
    σ * (n : ℤ) * (u - v) - 2 * (u + v) = ε) →
  (n - 1) ^ 2 + 4 ≤ 8 * c →
  ((n - 1) ^ 2 + 4) * (4 + n ^ 2) ≤ 8 * B →
  p * q ≠ 4 + n ^ 2

theorem main : H1 → H2 → OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro hwin htail m p q n a b c B ε σ hn hm_odd hm9 hmr3 hm_mod9 hm247 hp hq hp4 hq4
    hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
    hBeps hB_eq hc8 hnot25c h5yes h5no h13yes hc_pr hsig hsign hgauss hbc hbB
  rcases le_or_gt m 367 with hmle | hmgt
  · have h4p : 4 * m ∣ p - 1 := ⟨a, by omega⟩
    have h4q : 4 * m ∣ q - 1 := ⟨b, by omega⟩
    have hpqB : p * q ∣ B := ⟨c, hB_eq.symm⟩
    have hbranch : p * q ∣ 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ∨
        p * q ∣ 2 ^ m + 2 ^ ((m + 1) / 2) + 1 := by
      rcases hBeps with ⟨_, hB⟩ | ⟨_, hB⟩
      · exact Or.inl (hB ▸ hpqB)
      · exact Or.inr (hB ▸ hpqB)
    exact hwin m p q n hn hm_odd hm9 hmr3 hm247 hmle hp hq hpltq hmod8 h4p h4q hbranch
  · exact htail m p q n a b c B ε σ hn hm_odd hm9 hmr3 hm_mod9 hmgt hp hq hp4 hq4
      hdp8 hdq8 hpltq hmod8 ha1 hab hpar hab6 hpeq hqeq hmod3_1 hmod3_9 hdioph hpell hsq_lb
      hBeps hB_eq hc8 hnot25c h5yes h5no h13yes hc_pr hsig hsign hgauss hbc hbB

end OMA.R_mo_239499_R1_H2_R2_H2_R1_H2_R1_H2_R1
