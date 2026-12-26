import OMAReductions.R_oeis_a085044_R2_H1_R1

/-!
Split H2 at v = 300.
-/

namespace OMA.R_oeis_a085044_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ v m : ℕ, v ≤ 300 → 11 ≤ v → Odd m → ¬ 4 ∣ m.divisors.card →
    ¬ 8 ∣ (2^(2*v+1)*m).divisors.card → (2*v+1) % 8 ≠ 7 →
    (¬ IsSquare m → (2*v+1) % 4 = 1) →
    (¬ ∃ d p q u : ℕ, 1 ≤ d ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ 0 < u ∧
      (2*p*q).Coprime u ∧ 1 + p^(2*d) = 2*q ∧ m = p^(d*(2*v+2)-1)*u) →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ p.Coprime m ∧ r.Coprime m ∧
      1 + r = 2^(v+1)*p) →
    (¬ ∃ t p q r : ℕ, 2*v+2 = 3*t ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime m ∧ q.Coprime m ∧ r.Coprime m ∧
      1 + q*r = 2^(2*t)*p^2) →
    (¬ ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
      p.Coprime m ∧ q.Coprime m ∧ r₁.Coprime m ∧ r₂.Coprime m ∧
      1 + q*r₁*r₂ = 2^(4*v+4)*p^2) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*m).divisors.card + k.divisors.card = (2^(2*v+1)*m+k).divisors.card

def H2 : Prop :=
  ∀ v m : ℕ, 300 < v → 11 ≤ v → Odd m → ¬ 4 ∣ m.divisors.card →
    ¬ 8 ∣ (2^(2*v+1)*m).divisors.card → (2*v+1) % 8 ≠ 7 →
    (¬ IsSquare m → (2*v+1) % 4 = 1) →
    (¬ ∃ d p q u : ℕ, 1 ≤ d ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ Odd p ∧ Odd q ∧ 0 < u ∧
      (2*p*q).Coprime u ∧ 1 + p^(2*d) = 2*q ∧ m = p^(d*(2*v+2)-1)*u) →
    (¬ ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ Odd p ∧ Odd r ∧ p.Coprime m ∧ r.Coprime m ∧
      1 + r = 2^(v+1)*p) →
    (¬ ∃ t p q r : ℕ, 2*v+2 = 3*t ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ q ≠ r ∧
      Odd p ∧ Odd q ∧ Odd r ∧ p.Coprime m ∧ q.Coprime m ∧ r.Coprime m ∧
      1 + q*r = 2^(2*t)*p^2) →
    (¬ ∃ p q r₁ r₂ : ℕ, p.Prime ∧ q.Prime ∧ r₁.Prime ∧ r₂.Prime ∧
      q ≠ r₁ ∧ q ≠ r₂ ∧ r₁ ≠ r₂ ∧ Odd p ∧ Odd q ∧ Odd r₁ ∧ Odd r₂ ∧
      p.Coprime m ∧ q.Coprime m ∧ r₁.Coprime m ∧ r₂.Coprime m ∧
      1 + q*r₁*r₂ = 2^(4*v+4)*p^2) →
    ∃ k : ℕ, 1 ≤ k ∧ (2^(2*v+1)*m).divisors.card + k.divisors.card = (2^(2*v+1)*m+k).divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a085044_R2_H1_R1.H2 := by
  intro h1 h2 v m
  by_cases hle : v ≤ 300
  · exact h1 v m hle
  · exact h2 v m (by omega)

end OMA.R_oeis_a085044_R2_H1_R1_H2_R1
