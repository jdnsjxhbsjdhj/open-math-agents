import OMAReductions.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a269363
open OMA.R_oeis_a269363_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 100000 < p →
    (∀ a : ℕ, a % 2 = 1 → (∀ q : ℕ, q.Prime → q ∣ a → q < p) →
      ¬ IsFibbinary (p * a)) →
    (∀ t k c m r B : ℕ, t%4=1 → 2 ≤ k → 0 < c → 0 < m →
      ∃ (A e : ℕ) (L : List ℕ), (∀ a ∈ L, a%4=1 ∧ IsFibbinary a) ∧
        (A=p*L.prod ∨ A=3*p*L.prod) ∧ B ≤ e ∧ e % m = r % m ∧
        A ≡ t [MOD 2^k] ∧ c * 2^e ≤ A ∧ A < (c+1) * 2^e ∧
        ∀ z : ℕ, z%2=1 → IsFibbinary z → ¬ IsFibbinary (A*z)) →
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (p * L.prod = R.prod ∨ p * L.prod = 3 * R.prod)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 100000 < p →
    (∀ a : ℕ, a % 2 = 1 → (∀ q : ℕ, q.Prime → q ∣ a → q < p) →
      ¬ IsFibbinary (p * a)) →
    (∀ t k c m r B : ℕ, t%4=1 → 2 ≤ k → 0 < c → 0 < m →
      ∃ (A e : ℕ) (L : List ℕ), (∀ a ∈ L, a%4=1 ∧ IsFibbinary a) ∧
        (A=p*L.prod ∨ A=3*p*L.prod) ∧ B ≤ e ∧ e % m = r % m ∧
        A ≡ t [MOD 2^k] ∧ c * 2^e ≤ A ∧ A < (c+1) * 2^e ∧
        ∀ z : ℕ, z%2=1 → IsFibbinary z → ¬ IsFibbinary (A*z)) →
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (p * L.prod = R.prod ∨ p * L.prod = 3 * R.prod)

theorem main : H1 → H2 → OMA.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a269363_R2_H1_R1_H2_R1_H2_R1_H2_R1
