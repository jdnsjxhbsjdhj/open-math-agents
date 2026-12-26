import OMAReductions.R_oeis_a391205_R1_H2_R1_H1_R1_H1_R1

-- Step oeis-a391205.R1.H2.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a391205.R1.H2.R1.H1.R1.H1.R1
-- Credit: @J3FaRR
-- No m in [781250000000000, 781250000001000] has m % 78125000 = 52419252, so the step holds vacuously.
-- H1 := ∀ m : ℕ, 781250000000000 ≤ m → m ≤ 781250000001000 → m % 78125000 = 52419252 →     (∀ k, k ≤ 14 → ∀ i, i ≤ 5 → m^k / 10^i % 10 ≠ 7) →     ∃ k, k ≤ 14 ∧ 7 ∈ Nat.digits 10 (m^k)

theorem OMA.solution : OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro m h1 h2 h3
  omega

