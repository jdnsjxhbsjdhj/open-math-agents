import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-!
Split tail 191 ≤ m at m = 491.
-/

namespace OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

open OMA.S_arxiv_2203_16439

def H1 : Prop :=
  ∀ m : ℕ, 191 ≤ m → m ≤ 491 → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (IsPrimePow m → m % 8 = 7) →
    ((∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
      ¬ IsPrimePow (2*m-1)) →
    ¬ (m = 263 ∨ m = 311 ∨ m = 385) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ q : ℕ, m = 23 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 9 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 11 ∧ (p = 23 ∨ p = 31 ∨ (IsPrimePow p ∧ p % 8 = 3))) →
    (¬ ∃ q : ℕ, m = 13 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 19 ∧ (p = 15 ∨ p = 21 ∨ p = 23 ∨ p = 31 ∨ p = 33 ∨ p = 39 ∨ (IsPrimePow p ∧ p % 8 = 3))) →
    ¬ (m = 345 ∨ m = 465 ∨ m = 517) →
    (¬ ∃ q : ℕ, m = 45 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 11 ∧ (p = 21 ∨ p = 25 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41 ∨ p = 45)) →
    (¬ ∃ p q : ℕ, m = p * q ∧ ((p = 29 ∨ p = 49 ∨ p = 53 ∨ p = 57 ∨ p = 61) ∨ (p = 65 ∨ p = 69)) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 355 →
    (¬ ∃ p q : ℕ, m = p * q ∧ (p = 311 ∨ p = 73 ∨ p = 77 ∨ p = 81) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 235 →
    (m.Prime → ¬ ∃ u v : ℤ,
      (m : ℤ) = 2 * u ^ 4 + 4 * u ^ 2 * v ^ 2 + v ^ 4 ∨
      (m : ℤ) = 14 * u ^ 4 + 8 * u ^ 3 * v + v ^ 4 ∨
      2 * (m : ℤ) = 7 * u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 - 4 * u * v ^ 3 + v ^ 4) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

def H2 : Prop :=
  ∀ m : ℕ, 491 < m → Odd m → (¬ ∃ a k : ℕ, m = 3 ^ a * k ^ 2) →
    (IsPrimePow m → m % 8 = 7) →
    ((∃ r a : ℕ, IsPrimePow r ∧ r % 4 = 3 ∧ m+1 = 2^a * (r+1)) →
      ¬ IsPrimePow (2*m-1)) →
    ¬ (m = 263 ∨ m = 311 ∨ m = 385) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 5 ∨ p = 7 ∨ (IsPrimePow p ∧ p % 8 = 3)) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ q : ℕ, m = 23 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p q : ℕ, m = p * q ∧
      (p = 9 ∨ p = 15 ∨ p = 17 ∨ p = 21 ∨ p = 25 ∨ p = 31 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41) ∧
      (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 11 ∧ (p = 23 ∨ p = 31 ∨ (IsPrimePow p ∧ p % 8 = 3))) →
    (¬ ∃ q : ℕ, m = 13 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 19 ∧ (p = 15 ∨ p = 21 ∨ p = 23 ∨ p = 31 ∨ p = 33 ∨ p = 39 ∨ (IsPrimePow p ∧ p % 8 = 3))) →
    ¬ (m = 345 ∨ m = 465 ∨ m = 517) →
    (¬ ∃ q : ℕ, m = 45 * q ∧ (q = 3 ∨ q = 7 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    (¬ ∃ p : ℕ, m = p * 11 ∧ (p = 21 ∨ p = 25 ∨ p = 33 ∨ p = 37 ∨ p = 39 ∨ p = 41 ∨ p = 45)) →
    (¬ ∃ p q : ℕ, m = p * q ∧ ((p = 29 ∨ p = 49 ∨ p = 53 ∨ p = 57 ∨ p = 61) ∨ (p = 65 ∨ p = 69)) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 355 →
    (¬ ∃ p q : ℕ, m = p * q ∧ (p = 311 ∨ p = 73 ∨ p = 77 ∨ p = 81) ∧
      (q = 3 ∨ q = 7 ∨ q = 11 ∨ q = 19 ∨ (IsPrimePow q ∧ q % 4 = 1))) →
    m ≠ 235 →
    (m.Prime → ¬ ∃ u v : ℤ,
      (m : ℤ) = 2 * u ^ 4 + 4 * u ^ 2 * v ^ 2 + v ^ 4 ∨
      (m : ℤ) = 14 * u ^ 4 + 8 * u ^ 3 * v + v ^ 4 ∨
      2 * (m : ℤ) = 7 * u ^ 4 + 4 * u ^ 3 * v + 6 * u ^ 2 * v ^ 2 - 4 * u * v ^ 3 + v ^ 4) →
    ∃ H : Matrix (Fin ((2 * m) ^ 2)) (Fin ((2 * m) ^ 2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2 * m : ℕ) : ℤ) • (fun _ => 1)

theorem main : H1 → H2 → OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 491
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
