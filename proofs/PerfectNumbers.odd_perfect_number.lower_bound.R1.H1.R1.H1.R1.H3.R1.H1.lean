import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1

-- Step PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @TurtlesMaster1

private abbrev NoOddPerf (n : ℕ) : Prop :=
  n % 2 = 0 ∨ (∑ d ∈ n.properDivisors, d) ≠ n

private lemma nop_0 : ∀ k < 50, NoOddPerf (0 + k) := by decide +kernel
private lemma nop_1 : ∀ k < 50, NoOddPerf (50 + k) := by decide +kernel
private lemma nop_2 : ∀ k < 50, NoOddPerf (100 + k) := by decide +kernel
private lemma nop_3 : ∀ k < 50, NoOddPerf (150 + k) := by decide +kernel
private lemma nop_4 : ∀ k < 50, NoOddPerf (200 + k) := by decide +kernel
private lemma nop_5 : ∀ k < 51, NoOddPerf (250 + k) := by decide +kernel

private lemma no_odd_perf_le_300 (n : ℕ) (hn : n ≤ 300) : NoOddPerf n := by
  by_cases h0 : n < 50
  · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_0 n h0)
  · by_cases h1 : n < 100
    · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_1 (n - 50) (by omega))
    · by_cases h2 : n < 150
      · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_2 (n - 100) (by omega))
      · by_cases h3 : n < 200
        · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_3 (n - 150) (by omega))
        · by_cases h4 : n < 250
          · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_4 (n - 200) (by omega))
          · exact Eq.mp (congrArg NoOddPerf (by omega)) (nop_5 (n - 250) (by omega))

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n hle hodd hperf _ _
  have hm2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hsum : (∑ d ∈ n.properDivisors, d) = n := hperf.1
  rcases no_odd_perf_le_300 n hle with hev | hne
  · omega
  · exact absurd hsum hne
