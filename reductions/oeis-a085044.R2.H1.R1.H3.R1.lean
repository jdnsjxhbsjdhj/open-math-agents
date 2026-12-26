import OMAReductions.R_oeis_a085044_R2_H1_R1

/-!
Split H3 at v = 300.
-/

namespace OMA.R_oeis_a085044_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∀ v a : ℕ, v ≤ 300 → 11 ≤ v → Odd a →
    (¬ ∃ d p q u : ℕ, 1 ≤ d ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ 0 < u ∧
      (2*p*q).Coprime u ∧ 1 + p^(2*d) = 2*q ∧ a^2 = p^(d*(2*v+1)-1)*u) →
    (¬ ∃ t p q r : ℕ, 2*v+1 = 3*t ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime a ∧ q.Coprime a ∧ r.Coprime a ∧
      1 + q*r = 2^(2*t)*p^2) →
    (¬ ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
      p.Coprime a ∧ q.Coprime a ∧ r₁.Coprime a ∧ r₂.Coprime a ∧
      1 + q*r₁*r₂ = 2^(4*v+2)*p^2) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v)*a^2).divisors.card + k.divisors.card = (2^(2*v)*a^2+k).divisors.card

def H2 : Prop :=
  ∀ v a : ℕ, 300 < v → 11 ≤ v → Odd a →
    (¬ ∃ d p q u : ℕ, 1 ≤ d ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ 0 < u ∧
      (2*p*q).Coprime u ∧ 1 + p^(2*d) = 2*q ∧ a^2 = p^(d*(2*v+1)-1)*u) →
    (¬ ∃ t p q r : ℕ, 2*v+1 = 3*t ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime a ∧ q.Coprime a ∧ r.Coprime a ∧
      1 + q*r = 2^(2*t)*p^2) →
    (¬ ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
      p.Coprime a ∧ q.Coprime a ∧ r₁.Coprime a ∧ r₂.Coprime a ∧
      1 + q*r₁*r₂ = 2^(4*v+2)*p^2) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v)*a^2).divisors.card + k.divisors.card = (2^(2*v)*a^2+k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R2_H1_R1.H3 := by
  intro h1 h2 v a
  by_cases hle : v ≤ 300
  · exact h1 v a hle
  · exact h2 v a (by omega)

end OMA.R_oeis_a085044_R2_H1_R1_H3_R1
