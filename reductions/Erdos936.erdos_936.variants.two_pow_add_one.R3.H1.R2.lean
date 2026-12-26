import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R3

/-!
Reduce abc to a height estimate on the family of Mordell curves
`y² = 4x³ - 27z²`. The binary cubic with roots 0, a, -b has discriminant
`(ab(a+b))²`. Its quadratic invariant x controls the square of the largest
summand, while the parameter z retains exactly the primes of the triple.
-/

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R2

/-- Open height bound for primitive integral points, with no splitting
assumption on the associated cubic. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ x z : ℕ, ∀ y : ℤ, 0 < z → x.Coprime z →
    y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (x : ℤ) ^ 3 →
    (x : ℝ) ≤ C * ((∏ p ∈ z.primeFactors, p : ℕ) : ℝ) ^ (2 + δ)

/-- Elementary primitivity of the quadratic invariant, by reducing
modulo a, b and a+b separately. -/
def H2 : Prop :=
  ∀ a b : ℕ, a.Coprime b →
    (a ^ 2 + a * b + b ^ 2).Coprime (a * b * (a + b))

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3.H1 := by
  intro height primitive ε hε
  obtain ⟨C, hC⟩ := height (2 * ε) (by positivity)
  refine ⟨Real.sqrt (4 * |C| + 1), ?_⟩
  intro a b c ha hb hc hpair hsum
  subst c
  have hab : a.Coprime b :=
    (Nat.coprime_self_add_right.mp
      (hpair (by simp : a ∈ ({a, b, a + b} : Set ℕ))
        (by simp : a + b ∈ ({a, b, a + b} : Set ℕ)) (by omega)))
  let x := a ^ 2 + a * b + b ^ 2
  let z := a * b * (a + b)
  let y : ℤ := ((a : ℤ) - b) * (2 * a + b) * (a + 2 * b)
  have heq : y ^ 2 + 27 * (z : ℤ) ^ 2 = 4 * (x : ℤ) ^ 3 := by
    unfold y z x
    push_cast
    ring
  have hx := hC x z y (by unfold z; positivity) (primitive a b hab) heq
  let r : ℝ := ((∏ p ∈ z.primeFactors, p : ℕ) : ℝ)
  have hr : 0 < r := by
    unfold r
    exact_mod_cast Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  change (↑(a + b : ℕ) : ℝ) < Real.sqrt (4 * |C| + 1) * r ^ (1 + ε)
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hr.le]
  have hsmall : (↑(a + b : ℕ) : ℝ) ^ 2 ≤ 4 * (x : ℝ) := by
    unfold x
    push_cast
    nlinarith [sq_nonneg ((a : ℝ) - b)]
  rw [show (1 + ε) * ((2 : ℕ) : ℝ) = 2 + 2 * ε by push_cast; ring]
  have hp : 0 < r ^ (2 + 2 * ε) := by positivity
  change (x : ℝ) ≤ C * r ^ (2 + 2 * ε) at hx
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) hp.le]

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R3_H1_R2
