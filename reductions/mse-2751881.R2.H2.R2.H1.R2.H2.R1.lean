import OMAReductions.R_mse_2751881_R2_H2_R2_H1_R2

/-!
Split tail 10000000 < n at n = 10001000.
-/

namespace OMA.R_mse_2751881_R2_H2_R2_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000000 < n → n ≤ 10001000 → n%9 = 5 → n%2 = 1 → ¬n.Prime →
    (¬ ∃ a b k : ℕ, n = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7) →
    (¬ ∃ center norm : ℕ, center%3 = 1 ∧ center%2 = 1 ∧
      4*n = 65*center^3 + 27*center*norm ∧ norm%8 = 1 ∧
      ∀ prime ∈ norm.primeFactors, prime%4 = 3 → Even (padicValNat prime norm)) →
    (∀ (s m N : ℤ) (j q : ℕ), (n:ℤ) = s*m → s%3 = 1 →
      4*m + s^2*(8*((q:ℤ)*2^j)^6-1) = 27*N →
      (q = 1 ∨ q.Prime ∧ IsSquare (N:ZMod q) ∧ (N:ZMod q) ≠ 0 ∧
        ∃ d : ℕ, ((q%8 = 5 ∧ 2*d = q+1) ∨ (q%8 = 7 ∧ 2*d = q-1)) ∧
        ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im) →
      ∃ p ∈ N.natAbs.primeFactors, (p%8=3 ∨ p%8=5) ∧ Odd (padicValNat p N.natAbs)) →
    ∃ a b c d : ℤ, (n:ℤ) = a^3+b^3+c^3+d^3

def H2 : Prop :=
  ∀ n : ℕ, 10001000 < n → n%9 = 5 → n%2 = 1 → ¬n.Prime →
    (¬ ∃ a b k : ℕ, n = (3*a+2)^3 + (3*b+2)^3 + 27*k*(k+1) + 7) →
    (¬ ∃ center norm : ℕ, center%3 = 1 ∧ center%2 = 1 ∧
      4*n = 65*center^3 + 27*center*norm ∧ norm%8 = 1 ∧
      ∀ prime ∈ norm.primeFactors, prime%4 = 3 → Even (padicValNat prime norm)) →
    (∀ (s m N : ℤ) (j q : ℕ), (n:ℤ) = s*m → s%3 = 1 →
      4*m + s^2*(8*((q:ℤ)*2^j)^6-1) = 27*N →
      (q = 1 ∨ q.Prime ∧ IsSquare (N:ZMod q) ∧ (N:ZMod q) ≠ 0 ∧
        ∃ d : ℕ, ((q%8 = 5 ∧ 2*d = q+1) ∨ (q%8 = 7 ∧ 2*d = q-1)) ∧
        ∀ i : ℕ, 0 < i → i < d → ¬ (q:ℤ) ∣ ((⟨3,2⟩ : Zsqrtd 2)^i).im) →
      ∃ p ∈ N.natAbs.primeFactors, (p%8=3 ∨ p%8=5) ∧ Odd (padicValNat p N.natAbs)) →
    ∃ a b c d : ℤ, (n:ℤ) = a^3+b^3+c^3+d^3

theorem main : H1 → H2 → OMA.R_mse_2751881_R2_H2_R2_H1_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 10001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_2751881_R2_H2_R2_H1_R2_H2_R1
