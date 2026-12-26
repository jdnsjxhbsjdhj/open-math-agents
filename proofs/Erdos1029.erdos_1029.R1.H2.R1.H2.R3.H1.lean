import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3
open Real

-- Step Erdos1029.erdos_1029.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R1.H2.R1.H2.R3
-- Use exp(-2t) <= 1/(1+2t) <= 1-t on [0,1/2], then exp(-2 Σ x_j) = Π exp(-2 x_j) <= Π (1 - x_j).

open SimpleGraph Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R3.H1 := by
  intro K I Γ p x hΓ hx hp i hi
  refine (hp i hi).trans (mul_le_mul_of_nonneg_left ?_ (hx i hi).1)
  rw [Finset.mul_sum, exp_sum]
  apply Finset.prod_le_prod (fun j _ => (exp_pos _).le)
  intro j hj
  obtain ⟨h0, h1⟩ := hx j (hΓ i hi hj)
  have h2 := add_one_le_exp (2 * x j)
  have h3 : exp (-2 * x j) * exp (2 * x j) = 1 := by
    rw [← exp_add]; simp
  nlinarith [exp_pos (-2 * x j)]
