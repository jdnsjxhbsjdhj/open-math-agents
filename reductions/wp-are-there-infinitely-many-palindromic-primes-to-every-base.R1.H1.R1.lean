import OMAReductions.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1

-- Reduction wp-are-there-infinitely-many-palindromic-primes-to-every-base.R1.H1.R1 of step wp-are-there-infinitely-many-palindromic-primes-to-every-base.R1.H1
-- Credit: @Rexarrior

namespace OMA.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1_H1_R1


open Filter ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/- At X = 2^(6k), the square-root scale is 8^k. The cutoffs in Vaughan's
identity are X^(1/6), so the combined small divisor has size at most X^(1/3).
A one-sided estimate for the remaining bilinear term suffices. -/

/-- A Type I lower bound along arbitrarily large scales. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧
    ∃ᶠ k : ℕ in atTop,
      let u : ArithmeticFunction ℝ := ⟨fun n => if n ≤ 2 ^ k then (μ n : ℝ) else 0, by simp⟩
      let v : ArithmeticFunction ℝ := ⟨fun n => if n ≤ 2 ^ k then Λ n else 0, by simp⟩
      let A := (Finset.range (2 ^ (6 * k))).filter fun n =>
        (Nat.digits b n).reverse = Nat.digits b n
      c * 8 ^ k ≤ ∑ n ∈ A, (u * ArithmeticFunction.log - u * v * (ζ : ArithmeticFunction ℝ)) n

/-- Control of the negative part of the Type II sum. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k : ℕ in atTop,
      let u : ArithmeticFunction ℝ := ⟨fun n => if n ≤ 2 ^ k then (μ n : ℝ) else 0, by simp⟩
      let v : ArithmeticFunction ℝ := ⟨fun n => if n ≤ 2 ^ k then Λ n else 0, by simp⟩
      let A := (Finset.range (2 ^ (6 * k))).filter fun n =>
        (Nat.digits b n).reverse = Nat.digits b n
      (-(ε * 8 ^ k)) ≤ ∑ n ∈ A, (((μ : ArithmeticFunction ℝ) - u) * (Λ - v) * ζ) n

/-- Uniform loss from replacing the Mangoldt mass by the support count. -/
def H3 : Prop :=
  ∀ B : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.range (2 ^ (6 * k)) →
      (A.filter IsPrimePow).card ≤ (3 * (2 * k) + 1) * 2 ^ (2 * k) + B →
      (∑ n ∈ A, Λ n) < δ * 8 ^ k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a284049.lean#L1039-L1050 (via LTS Wiki)
-- Factored to allow arbitrary cutoffs u and v.
lemma split_mass (u v : ArithmeticFunction ℝ) :
    Λ = v + (u * ArithmeticFunction.log - u * v * (ζ : ArithmeticFunction ℝ)) +
        ((μ : ArithmeticFunction ℝ) - u) * (Λ - v) * ζ := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  calc
    Λ = v + ((μ : ArithmeticFunction ℝ) * ζ) * (Λ - v) := by
      rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
      ring
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1.H1 := by
  intro hi hii hs b hb B
  obtain ⟨c, hc, hmany⟩ := hi b hb
  have hp := half_pos hc
  obtain ⟨k, hk, hlow, hsmall, hB⟩ := (hmany.and_eventually
    ((hii b hb (c/2) hp).and ((hs B (c/2) hp).and (eventually_ge_atTop B)))).exists
  let u : ArithmeticFunction ℝ := ⟨fun n => if n ≤ 2 ^ k then (μ n : ℝ) else 0, by simp⟩
  let v : ArithmeticFunction ℝ := ⟨fun n => if n ≤ 2 ^ k then Λ n else 0, by simp⟩
  let A := (Finset.range (2 ^ (6 * k))).filter fun n =>
    (Nat.digits b n).reverse = Nat.digits b n
  refine ⟨2 * k, by omega, ?_⟩
  by_contra! hbad
  have hcard : (A.filter IsPrimePow).card ≤ (3 * (2 * k) + 1) * 2 ^ (2 * k) + B := by
    dsimp [A]
    rw [Finset.filter_filter, show 6 * k = 3 * (2 * k) by omega]
    simpa only [and_comm] using hbad
  have ht := hsmall A (Finset.filter_subset _ _) hcard
  have hpos : 0 ≤ ∑ n ∈ A, v n := by
    apply Finset.sum_nonneg
    intro n _
    change 0 ≤ if n ≤ 2 ^ k then Λ n else 0
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  change c * 8 ^ k ≤ ∑ n ∈ A, (u * ArithmeticFunction.log - u * v * (ζ : ArithmeticFunction ℝ)) n at hk
  change -(c / 2 * 8 ^ k) ≤ ∑ n ∈ A, (((μ : ArithmeticFunction ℝ) - u) * (Λ - v) * ζ) n at hlow
  have eq := congrArg (fun f : ArithmeticFunction ℝ => ∑ n ∈ A, f n) (split_mass u v)
  simp only [ArithmeticFunction.add_apply, Finset.sum_add_distrib] at eq
  linarith only [ht, hk, hlow, hpos, eq]

end OMA.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1_H1_R1
