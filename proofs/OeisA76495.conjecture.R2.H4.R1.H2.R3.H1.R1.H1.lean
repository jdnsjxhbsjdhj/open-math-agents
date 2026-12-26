import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1

-- Step OeisA76495.conjecture.R2.H4.R1.H2.R3.H1.R1.H1
-- Credit: @TurtlesMaster1

private abbrev NoCand (n : ℕ) : Prop :=
  n % 4 ≠ 0 ∨ n.primeFactors.card < 3 ∨ (∑ d ∈ n.divisors, d ^ 1) % 2 = 0

private lemma nc_0 : ∀ k < 50, NoCand (0 + k) := by decide +kernel
private lemma nc_1 : ∀ k < 50, NoCand (50 + k) := by decide +kernel
private lemma nc_2 : ∀ k < 50, NoCand (100 + k) := by decide +kernel
private lemma nc_3 : ∀ k < 50, NoCand (150 + k) := by decide +kernel
private lemma nc_4 : ∀ k < 50, NoCand (200 + k) := by decide +kernel
private lemma nc_5 : ∀ k < 51, NoCand (250 + k) := by decide +kernel

private lemma no_cand_le_300 (n : ℕ) (hn : n ≤ 300) : NoCand n := by
  have castN : ∀ {a b : ℕ}, a = b → NoCand a → NoCand b := fun e h => e ▸ h
  by_cases h0 : n < 50
  · exact castN (show 0 + n = n by omega) (nc_0 n h0)
  · by_cases h1 : n < 100
    · exact castN (show 50 + (n - 50) = n by omega) (nc_1 (n - 50) (by omega))
    · by_cases h2 : n < 150
      · exact castN (show 100 + (n - 100) = n by omega) (nc_2 (n - 100) (by omega))
      · by_cases h3 : n < 200
        · exact castN (show 150 + (n - 150) = n by omega) (nc_3 (n - 150) (by omega))
        · by_cases h4 : n < 250
          · exact castN (show 200 + (n - 200) = n by omega) (nc_4 (n - 200) (by omega))
          · exact castN (show 250 + (n - 250) = n by omega) (nc_5 (n - 250) (by omega))

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1.H1 := by
  intro n hle _ hcard hodd_sig h4
  exfalso
  rw [ArithmeticFunction.sigma_apply] at hodd_sig
  have hm4 : n % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4
  have hms : (∑ d ∈ n.divisors, d ^ 1) % 2 = 1 := Nat.odd_iff.mp hodd_sig
  rcases no_cand_le_300 n hle with h | h | h <;> omega
