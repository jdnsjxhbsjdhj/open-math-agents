import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4

/-
# A support growth criterion for the stripped unitary Euler equation

The first hypothesis bounds the binary exponent using the size of a nonempty
residual support. The second asks for one admissible support per exponent.
It allows unbounded support and a constant depending on the fixed outer data.
The logarithmic upper bound and the growth condition together bound the exponents.

The parent stripping and arithmetic conditions are due to @lettucrisp and
the authors credited in the parent reduction. The bounded-support estimates
of session sess-20261208-2233-2b25 motivate the first hypothesis. @bennybuoy's
separate fixed-odd-core result (PR #96889) uses Dickson's lemma for qualitative
finiteness at a fixed support bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1

private theorem square_growth (k : Nat) : (k+4)*(k+4) ≤ 2^(k+4) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let t := k+4
    have grow : 3*t ≤ t*t := Nat.mul_le_mul_right t (by dsimp [t]; omega)
    have step : (t+1)*(t+1) ≤ t*t + t*t := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      have ht : 4 ≤ t := by dsimp [t]; omega
      omega
    change (t+1)*(t+1) ≤ 2^(t+1)
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.le_trans step (Nat.add_le_add ih ih)

/-- A cap of the form (m+1)2^m ≤ C(a+1) suffices for finiteness,
even when no bound has been assumed on the witness cardinality m. -/
private theorem quantitative_cutoff (N C : Nat) :
    ∃ A : Nat, ∀ a m : Nat, 1 ≤ m →
      a+1 ≤ 2^m*(m.log2 + N.log2 + 3) →
      (m+1)*2^m ≤ C*(a+1) → a ≤ A := by
  let K := N.log2+3
  let W := C + C*K + 4
  let M := C*(W+K)
  refine ⟨2^M*(W+K), ?_⟩
  intro a m hm upper density
  have up : a+1 ≤ 2^m*(m.log2+K) := by simpa only [K, Nat.add_assoc] using upper
  have prod : (m+1)*2^m ≤ (C*(m.log2+K))*2^m := by
    calc
      _ ≤ C*(a+1) := density
      _ ≤ C*(2^m*(m.log2+K)) := Nat.mul_le_mul_left C up
      _ = _ := by ac_rfl
  have size := Nat.le_of_mul_le_mul_right prod (Nat.pow_pos (by decide : 0 < 2))
  have lower : 2^m.log2 ≤ m := Nat.log2_self_le (by omega)
  have log_bound : m.log2 ≤ W := by
    by_cases small : m.log2 < 4
    · dsimp [W]; omega
    have sq := square_growth (m.log2-4)
    have eqn : m.log2-4+4 = m.log2 := by omega
    rw [eqn] at sq
    apply Nat.le_of_not_gt
    intro large
    have cw : C+1 ≤ m.log2 := by dsimp [W] at large; omega
    have scaled := Nat.mul_le_mul_right m.log2 cw
    rw [Nat.add_mul, Nat.one_mul] at scaled
    rw [Nat.mul_add] at size
    dsimp [W] at large
    omega
  have m_bound : m ≤ M :=
    Nat.le_trans (by omega : m ≤ C*(m.log2+K))
      (Nat.mul_le_mul_left C (Nat.add_le_add_right log_bound K))
  have p_bound := Nat.pow_le_pow_of_le (by decide : 1 < 2) m_bound
  exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans up (Nat.mul_le_mul p_bound (Nat.add_le_add_right log_bound K)))

/-- A quantitative upper bound for the dyadic exponent of any exact balance. -/
def H1 : Prop :=
  ∀ N k₀ a : ℕ, ∀ S : Finset ℕ, 0 < N → 1 ≤ k₀ → k₀ ≤ a + 1 → 1 ≤ S.card →
    (2 ^ a + 1) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1 - k₀) * N * ∏ p ∈ S, p →
    a + 1 ≤ 2 ^ S.card * (S.card.log2 + N.log2 + 3)

/-- Every feasible exponent admits a residual support whose size satisfies a
uniform growth condition. The constant may depend on the fixed prime-power
core, stripped set and valuations. -/
def H2 : Prop :=
  ∀ q k k₀ j : ℕ, ∀ T : Finset ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ≠ 9 →
    q ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (ordCompl[2] (1 + q ^ k)).primeFactors.erase q ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase q ⊆ T) →
    2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    q ^ j * ((1 + q ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * q ^ k * ∏ p ∈ T, p →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ j)
          (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ j)
           else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ j then
             ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
               ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - 2)
           else ∏ t ∈ Finset.Icc 1 j, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
    let admissible (a : ℕ) (S' : Finset ℕ) : Prop :=
      1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p
    ∃ C : ℕ, ∀ a : ℕ,
      (5 ≤ a ∧ k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1)) →
      (∃ S' : Finset ℕ, admissible a S') →
      ∃ S' : Finset ℕ, admissible a S' ∧ (S'.card + 1) * 2 ^ S'.card ≤ C * (a + 1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4.H1 := by
  intro estimate growth q k k₀ j T prime neTwo hk core closed nonempty members initial
    closure hk₀ hj gap identity ceiling
  obtain ⟨C, small⟩ := growth q k k₀ j T prime neTwo hk core closed nonempty members
    initial closure hk₀ hj gap identity ceiling
  obtain ⟨A, bound⟩ := quantitative_cutoff (q ^ j) C
  apply (Set.finite_Iic A).subset
  intro a ha
  obtain ⟨ha₅, ha₀, avoidQ, squarefree, avoidT, S, witness⟩ := ha
  obtain ⟨S', admissible, support⟩ := small a ⟨ha₅, ha₀, avoidQ, squarefree, avoidT⟩ ⟨S, witness⟩
  obtain ⟨positive, _, _, _, _, balance⟩ := admissible
  exact bound a S'.card positive
    (estimate (q ^ j) k₀ a S' (Nat.pow_pos prime.pos) (by omega) (by omega) positive balance) support

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4_H1_R1
