import OMAReductions.R_oeis_a187714_R1_H2_R1_H1_R1

-- Step oeis-a187714.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a187714.R1.H2.R1.H1.R1
-- Credit: @justinehler
-- H1 := ∀ m : ℕ, m ≤ 300 → m < 3574347584857104403 → 3 ∣ m → m % 4 = 3 → ¬ IsRiesel m

private lemma not_riesel_of_prime (m k : ℕ) (hk : 1 ≤ k) (hp : (m * 2 ^ k - 1).Prime) :
    ¬ OMA.S_oeis_a187714.IsRiesel m :=
  fun hR => (hR.2 k hk).2 hp

theorem OMA.solution : OMA.R_oeis_a187714_R1_H2_R1_H1_R1.H1 := by
  intro m hle _ h3 h4
  have hq : m / 12 ≤ 24 := by omega
  have hm : m = 12 * (m / 12) + 3 := by omega
  rw [hm]
  generalize m / 12 = q at hq
  interval_cases q
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 3 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 2 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 2 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 2 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 2 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 4 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 2 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 7 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 2 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 4 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 1 (by norm_num) (by norm_num)
  · exact not_riesel_of_prime _ 2 (by norm_num) (by norm_num)
