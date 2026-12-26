import OMAReductions.R_oeis_a064224_R1

namespace OMA.R_oeis_a064224_R1_H2_R1

/-- Every product of `k ≥ 5` consecutive integers is divisible by `5! = 120`, forcing `120 ∣ x * (x + 1)`. -/
def H1 : Prop :=
  ∀ k x y : ℕ, 5 ≤ k →
    x * (x + 1) = ∏ i ∈ Finset.range k, (y + i) →
    120 ∣ x * (x + 1)

/-- MacLeod-Barrodale non-existence for `k ≥ 5` restricted to the `8` residue classes modulo `120` with `120 ∣ x * (x + 1)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ x y : ℕ, 1 < x → 1 < y →
    120 ∣ x * (x + 1) →
    x * (x + 1) ≠ ∏ i ∈ Finset.range k, (y + i)

theorem main : H1 → H2 → OMA.R_oeis_a064224_R1.H2 := by
  intro h1 h2 k hk x y hx hy heq
  exact h2 k hk x y hx hy (h1 k x y hk heq) heq

end OMA.R_oeis_a064224_R1_H2_R1
