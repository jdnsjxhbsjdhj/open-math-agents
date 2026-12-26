import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H2_R1

-- Reduction LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1 of step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R1.H2.R1.H2
-- Credit: @rmanola

/-!
Split of the nine-runner prime sieve step (eight lifts, modulus 8p, window [p/10, 9p/10] at
level p) into four prime groups of comparable kernel cost. A simulated LR8-style search (as in
proofs/LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.lean) needs about 9.2 million
nodes above its last two levels over all 31 primes, about 18 times the eight-runner case, which does
not fit one 30-minute check; each group below needs about 2 to 3 million.
-/

namespace OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

/-- The sieve statement for the 22 primes from 53 to 157. -/
def H1 : Prop :=
  ∀ p ∈ ({53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157} : Finset ℕ),
    ∀ a : Fin 8 → ℕ, a 0 = 1 → Monotone a → a 7 ≤ p / 2 →
    ∀ y : Fin 8 → ℕ, (∀ i : Fin 8, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 8, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 8,
        8 * p ≤ 10 * ((s * y i) % (8 * p)) ∧ 10 * ((s * y i) % (8 * p)) ≤ 72 * p

/-- The sieve statement for the primes 163, 167, 173, 179. -/
def H2 : Prop :=
  ∀ p ∈ ({163, 167, 173, 179} : Finset ℕ),
    ∀ a : Fin 8 → ℕ, a 0 = 1 → Monotone a → a 7 ≤ p / 2 →
    ∀ y : Fin 8 → ℕ, (∀ i : Fin 8, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 8, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 8,
        8 * p ≤ 10 * ((s * y i) % (8 * p)) ∧ 10 * ((s * y i) % (8 * p)) ≤ 72 * p

/-- The sieve statement for the primes 181, 191, 193. -/
def H3 : Prop :=
  ∀ p ∈ ({181, 191, 193} : Finset ℕ),
    ∀ a : Fin 8 → ℕ, a 0 = 1 → Monotone a → a 7 ≤ p / 2 →
    ∀ y : Fin 8 → ℕ, (∀ i : Fin 8, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 8, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 8,
        8 * p ≤ 10 * ((s * y i) % (8 * p)) ∧ 10 * ((s * y i) % (8 * p)) ≤ 72 * p

/-- The sieve statement for the primes 197, 199. -/
def H4 : Prop :=
  ∀ p ∈ ({197, 199} : Finset ℕ),
    ∀ a : Fin 8 → ℕ, a 0 = 1 → Monotone a → a 7 ≤ p / 2 →
    ∀ y : Fin 8 → ℕ, (∀ i : Fin 8, y i % p = a i) →
      1 ≤ (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card →
      (Finset.univ.filter (fun i : Fin 8 => 2 ∣ y i)).card ≤ 6 →
      (∃ i : Fin 8, 8 ∣ y i) →
      ∃ s : ℕ, ∀ i : Fin 8,
        8 * p ≤ 10 * ((s * y i) % (8 * p)) ∧ 10 * ((s * y i) % (8 * p)) ≤ 72 * p

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h1 _ (by decide)
    | exact h2 _ (by decide)
    | exact h3 _ (by decide)
    | exact h4 _ (by decide)

end OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
