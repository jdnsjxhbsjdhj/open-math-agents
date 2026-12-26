import OMAReductions.R_oeis_a230121_R3

namespace OMA.R_oeis_a230121_R3_H2_R1

open OMA.R_oeis_a230121_R3

private theorem affine (n : ℕ) (hn : 12 < n) (h : n % 11 = 6 ∨ n % 11 = 10 ∨ n % 17 = 8 ∨ n % 19 = 13 ∨ n % 19 = 15 ∨ n % 19 = 1) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
      x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2 := by
  rcases h with h | h | h | h | h | h
  · have eq : n = 11 * (n / 11) + 6 := by omega
    let u := n / 11
    change n = 11 * u + 6 at eq
    refine ⟨2 * u + 1, 3 * u + 2, 6 * u + 3, 7 * u + 4, by omega, by omega, by omega, by omega, ?_⟩
    exact tri_sum _ _ _ _ (by ring)
  · have eq : n = 11 * (n / 11) + 10 := by omega
    let u := n / 11
    change n = 11 * u + 10 at eq
    refine ⟨2 * u + 1, 3 * u + 3, 6 * u + 6, 7 * u + 7, by omega, by omega, by omega, by omega, ?_⟩
    exact tri_sum _ _ _ _ (by ring)
  · have eq : n = 17 * (n / 17 - 1) + 25 := by omega
    let u := n / 17 - 1
    change n = 17 * u + 25 at eq
    refine ⟨2 * u + 2, 6 * u + 9, 9 * u + 14, 11 * u + 17, by omega, by omega, by omega, by omega, ?_⟩
    exact tri_sum _ _ _ _ (by ring)
  · have eq : n = 19 * (n / 19) + 13 := by omega
    let u := n / 19
    change n = 19 * u + 13 at eq
    refine ⟨3 * u + 2, 4 * u + 3, 12 * u + 8, 13 * u + 9, by omega, by omega, by omega, by omega, ?_⟩
    exact tri_sum _ _ _ _ (by ring)
  · have eq : n = 19 * (n / 19) + 15 := by omega
    let u := n / 19
    change n = 19 * u + 15 at eq
    refine ⟨6 * u + 5, 6 * u + 5, 7 * u + 5, 11 * u + 9, by omega, by omega, by omega, by omega, ?_⟩
    exact tri_sum _ _ _ _ (by ring)
  · have eq : n = 19 * (n / 19 - 1) + 20 := by omega
    let u := n / 19 - 1
    change n = 19 * u + 20 at eq
    refine ⟨6 * u + 6, 6 * u + 6, 7 * u + 8, 11 * u + 12, by omega, by omega, by omega, by omega, ?_⟩
    exact tri_sum _ _ _ _ (by ring)

/-- Residual multiples of five after removing six affine witness families. -/
def H1 : Prop := ∀ n : ℕ, 12 < n → n % 5 = 0 →
  ¬ (n % 11 = 6 ∨ n % 11 = 10 ∨ n % 17 = 8 ∨ n % 19 = 13 ∨ n % 19 = 15 ∨ n % 19 = 1) →
  (¬ ∃ k : ℕ, k*(k+1) = 2*(n+3)) →
  (∃ q ∈ (4*n+13).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*n+13))) →
  (¬ ∃ j r s m : ℕ, 1 ≤ j ∧ 1 ≤ r ∧ 1 ≤ s ∧ 2 ≤ m ∧
    (n+1 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2)+j ∨
     n+j+2 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2))) →
  ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
    x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

/-- Residual inputs congruent to two modulo five after the same removal. -/
def H2 : Prop := ∀ n : ℕ, 12 < n → n % 5 = 2 →
  ¬ (n % 11 = 6 ∨ n % 11 = 10 ∨ n % 17 = 8 ∨ n % 19 = 13 ∨ n % 19 = 15 ∨ n % 19 = 1) →
  (¬ ∃ k : ℕ, k*(k+1) = 2*(n+3)) →
  (∃ q ∈ (4*n+13).primeFactors, q%4=3 ∧ ¬ Even (padicValNat q (4*n+13))) →
  (¬ ∃ j r s m : ℕ, 1 ≤ j ∧ 1 ≤ r ∧ 1 ≤ s ∧ 2 ≤ m ∧
    (n+1 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2)+j ∨
     n+j+2 = m*(r^2+(2*j+3)*r*s+(2*j^2+4*j+1)*s^2))) →
  ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x+y+z=n ∧
    x*(x+1)/2 + y*(y+1)/2 + z*(z+1)/2 = t*(t+1)/2

theorem main : H1 → H2 → OMA.R_oeis_a230121_R3.H2 := by
  intro h0 h2 n hn h5 hntri hq hfam
  by_cases h : n % 11 = 6 ∨ n % 11 = 10 ∨ n % 17 = 8 ∨ n % 19 = 13 ∨ n % 19 = 15 ∨ n % 19 = 1
  · exact affine n hn h
  · rcases h5 with h5 | h5
    · exact h0 n hn h5 h hntri hq hfam
    · exact h2 n hn h5 h hntri hq hfam

end OMA.R_oeis_a230121_R3_H2_R1
