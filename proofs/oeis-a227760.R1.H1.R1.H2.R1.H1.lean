import OMAReductions.R_oeis_a227760_R1_H1_R1_H2_R1

-- Step oeis-a227760.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a227760.R1.H1.R1.H2.R1
-- Credit: @mattdax

namespace AlmostPerfect

-- A bounded search suffices in the conclusion because it returns an actual exponent.
private def valid (k : ℕ) : Bool :=
  if (∑ d ∈ k.divisors, d) = 2 * k - 1 then
    (List.range 9).any (fun q => Nat.beq k (2 ^ q))
  else true

set_option maxRecDepth 8192 in
private theorem checked : (List.range' 2 301).all valid = true := by decide +kernel

theorem bound (k : ℕ) (hk : 2 ≤ k) (hu : k ≤ 302)
    (hs : ArithmeticFunction.sigma 1 k = 2 * k - 1) : ∃ q : ℕ, k = 2 ^ q := by
  have hmem : k ∈ List.range' 2 301 :=
    List.mem_range'.mpr ⟨k - 2, by omega, by omega⟩
  have h := List.all_eq_true.mp checked k hmem
  rw [ArithmeticFunction.sigma_one_apply] at hs
  rw [valid, if_pos hs] at h
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp h
  exact ⟨q, Nat.eq_of_beq_eq_true hq⟩

end AlmostPerfect

theorem OMA.solution : OMA.R_oeis_a227760_R1_H1_R1_H2_R1.H1 := by
  intro k hk hu hs _
  exact AlmostPerfect.bound k hk hu hs
