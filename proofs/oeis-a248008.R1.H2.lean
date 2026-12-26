import OMAReductions.R_oeis_a248008_R1
import Mathlib

-- Step oeis-a248008.R1.H2: hypothesis H2 of reduction oeis-a248008.R1
-- Credit: @lennyRug
-- H2 := ∀ n p : ℕ, 1 ≤ n → p.Prime → ¬ p ∣ n → p + n ∣ (n - 1) * sigma 1 n → ∃ m : ℕ, 0 < m ∧ m + n ∣ sigma 1 (m * n)

open ArithmeticFunction in
theorem OMA.solution : OMA.R_oeis_a248008_R1.H2 := by
  intro n p hn hp hpn hdvd
  refine ⟨p, hp.pos, ?_⟩
  have hc : Nat.Coprime p n := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma_one_apply, hp.sum_divisors]
  apply (Nat.dvd_add_iff_left hdvd).mpr
  have he : (p + 1) + (n - 1) = p + n := by omega
  rw [← Nat.add_mul, he]
  exact dvd_mul_right _ _
