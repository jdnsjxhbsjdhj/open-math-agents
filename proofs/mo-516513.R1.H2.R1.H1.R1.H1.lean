import OMAReductions.R_mo_516513_R1_H2_R1_H1_R1

-- Step mo-516513.R1.H2.R1.H1.R1.H1
-- Credit: @TurtlesMaster1

private abbrev CheckM (m : ℕ) : Prop :=
  m % 2 = 1 → m % 3 ≠ 0 →
    ¬ (3 * (2 * m - ∑ d ∈ m.divisors, d ^ 1) < ∑ d ∈ m.divisors, d ^ 1)

private lemma check_0 : ∀ k < 50, CheckM k := by decide +kernel
private lemma check_1 : ∀ k < 50, CheckM (50 + k) := by decide +kernel
private lemma check_2 : ∀ k < 50, CheckM (100 + k) := by decide +kernel
private lemma check_3 : ∀ k < 50, CheckM (150 + k) := by decide +kernel
private lemma check_4 : ∀ k < 50, CheckM (200 + k) := by decide +kernel
private lemma check_5 : ∀ k < 51, CheckM (250 + k) := by decide +kernel

private lemma check_le_300 (m : ℕ) (hm : m ≤ 300) : CheckM m := by
  by_cases h0 : m < 50
  · exact check_0 m h0
  · by_cases h1 : m < 100
    · have := check_1 (m - 50) (by omega)
      rwa [show 50 + (m - 50) = m by omega] at this
    · by_cases h2 : m < 150
      · have := check_2 (m - 100) (by omega)
        rwa [show 100 + (m - 100) = m by omega] at this
      · by_cases h3 : m < 200
        · have := check_3 (m - 150) (by omega)
          rwa [show 150 + (m - 150) = m by omega] at this
        · by_cases h4 : m < 250
          · have := check_4 (m - 200) (by omega)
            rwa [show 200 + (m - 200) = m by omega] at this
          · have := check_5 (m - 250) (by omega)
            rwa [show 250 + (m - 250) = m by omega] at this

theorem OMA.solution : OMA.R_mo_516513_R1_H2_R1_H1_R1.H1 := by
  intro m hle hodd _ h3 _ hsig _ _ _
  rw [ArithmeticFunction.sigma_apply] at hsig
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hm3 : m % 3 ≠ 0 := by omega
  exact absurd hsig (check_le_300 m hle hm2 hm3)
