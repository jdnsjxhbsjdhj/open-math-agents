import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R4.H2.R1.H1.R1.H2.R1.H3.R1.H1: p to the number of q in S with p | f q
-- divides the product of f over S (one factor p from each such f q).

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  show ∀ (S : Finset ℕ) (f : ℕ → ℕ) (p : ℕ),
    p ^ (S.filter (fun q => p ∣ f q)).card ∣ ∏ q ∈ S, f q
  intro S f p
  rw [← Finset.prod_const]
  exact (Finset.prod_dvd_prod_of_dvd _ _ (fun q hq => (Finset.mem_filter.mp hq).2)).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
