import OMAReductions.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R2

-- Step Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R2.H1: hypothesis H1 of reduction Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R2
-- Credit: @derek1403
-- Multiply the identity by D, the product of P: the sum over q of D / q, plus 1, equals D.
-- Every term D / q with q other than p is divisible by p, and so is D, hence p divides
-- D / p + 1.

open Finset in
theorem OMA.solution : OMA.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R2.H1 := by
  unfold OMA.R_Erdos313_erdos_313_variants_primary_pseudoperfect_are_infinite_R1_H2_R2.H1
  intro P hP heq p hp
  classical
  have hpos : ∀ q ∈ P, (q : ℚ) ≠ 0 := fun q hq => by exact_mod_cast (hP q hq).ne_zero
  have hne : (∏ r ∈ P, (r : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have key : ∀ q ∈ P, (1 : ℚ) / q * (∏ r ∈ P, (r : ℚ)) = ((∏ r ∈ P.erase q, r : ℕ) : ℚ) := by
    intro q hq
    rw [← Finset.mul_prod_erase P (fun r => (r : ℚ)) hq]
    push_cast
    field_simp [hpos q hq]
  have hD : (∑ q ∈ P, ∏ r ∈ P.erase q, r) + 1 = ∏ r ∈ P, r := by
    have h2 := congrArg (· * ∏ r ∈ P, (r : ℚ)) heq
    simp only at h2
    rw [add_mul, Finset.sum_mul, one_mul, Finset.sum_congr rfl key, one_div_mul_cancel hne] at h2
    exact Nat.cast_injective (R := ℚ) (by rw [Nat.cast_prod]; exact_mod_cast h2)
  have hsplit := Finset.add_sum_erase P (fun q => ∏ r ∈ P.erase q, r) hp
  have hR : p ∣ ∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r := by
    apply Finset.dvd_sum
    intro q hq
    have hpq : p ∈ P.erase q := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hq).symm, hp⟩
    simpa using Finset.dvd_prod_of_mem (fun r : ℕ => r) hpq
  have hDp : p ∣ ∏ r ∈ P, r := by simpa using Finset.dvd_prod_of_mem (fun r : ℕ => r) hp
  rw [← hD, ← hsplit] at hDp
  have hre : (∏ r ∈ P.erase p, r) + (∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r) + 1 =
      ((∏ r ∈ P.erase p, r) + 1) + (∑ q ∈ P.erase p, ∏ r ∈ P.erase q, r) := by ring
  rw [hre] at hDp
  exact (Nat.dvd_add_left hR).mp hDp
