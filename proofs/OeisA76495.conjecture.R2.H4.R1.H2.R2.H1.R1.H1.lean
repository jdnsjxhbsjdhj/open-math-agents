import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H1_R1

/-
Credit: @Energetix39

No n ≤ 300 is divisible by 4, has at least three distinct prime factors and an odd sum of divisors
(an odd sum of divisors forces n to be a square or twice a square, and the least such n is 900),
so this bounded case is empty. The three conditions are checked in the kernel for every n ≤ 300.
-/

set_option maxRecDepth 100000 in
theorem OMA.no_small_case : ∀ n ∈ Finset.range 301,
    ¬ (4 ∣ n ∧ 3 ≤ n.primeFactors.card ∧ Odd (ArithmeticFunction.sigma 1 n)) := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R2_H1_R1.H1 := by
  intro n hle _ h3 hodd h4
  exact absurd ⟨h4, h3, hodd⟩ (OMA.no_small_case n (Finset.mem_range.mpr (by omega)))
