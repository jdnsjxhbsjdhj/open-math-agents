import OMAStatements.S_mo_126826
import Mathlib

namespace OMA.P_mo_126826

open OMA.S_mo_126826

end OMA.P_mo_126826

open OMA.P_mo_126826 OMA.S_mo_126826 in
theorem OMA.solution : type_of% @OMA.S_mo_126826.main := by
  intro n y1 y2 y3
  refine ⟨?_, ?_, ?_, by unfold hirzL1; ring, by unfold hirzL2; ring,
    by unfold hirzL3; ring, ?_, ?_, ?_⟩
  · rw [← mul_pow]
    congr 1; ring
  · intro k
    have hexp : (1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ (n + 1) =
        ∑ m ∈ Finset.range (n + 2),
          Polynomial.C (Nat.choose (n + 1) m : ℤ) * Polynomial.X ^ (2 * m) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [one_pow, mul_one, ← pow_mul, mul_comm, ← Polynomial.C_eq_natCast]
    rw [hexp, Polynomial.finsetSum_coeff]
    have hcoeff : ∀ m ∈ Finset.range (n + 2),
        (Polynomial.C (Nat.choose (n + 1) m : ℤ) * Polynomial.X ^ (2 * m)).coeff (2 * k) =
          if m = k then (Nat.choose (n + 1) k : ℤ) else 0 := fun m _ => by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with h1 h2 h2
      · rw [mul_one, h2]
      · omega
      · omega
      · rw [mul_zero]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · have hgt : n + 1 < k := by rw [Finset.mem_range] at hk; omega
      exact_mod_cast (Nat.choose_eq_zero_of_lt hgt).symm
  · intro j hj
    have hexp : (Polynomial.X * (1 + Polynomial.X ^ 2 / 2 + Polynomial.X ^ 4 / 24 +
          Polynomial.X ^ 6 / 720) -
        (Polynomial.X + Polynomial.X ^ 3 / 6 + Polynomial.X ^ 5 / 120 +
          Polynomial.X ^ 7 / 5040) *
        (1 + Polynomial.X ^ 2 / 3 - Polynomial.X ^ 4 / 45 + 2 * Polynomial.X ^ 6 / 945) :
        Polynomial ℚ) =
        Polynomial.C (-53 / 226800 : ℚ) * Polynomial.X ^ 9 +
        Polynomial.C (-1 / 75600 : ℚ) * Polynomial.X ^ 11 +
        Polynomial.C (-1 / 2381400 : ℚ) * Polynomial.X ^ 13 := by
      have hCn : ∀ k : ℕ, (k : Polynomial ℚ) = Polynomial.C (k : ℚ) := fun k =>
        (Polynomial.C_eq_natCast k).symm
      rw [show (2 : Polynomial ℚ) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
          show (3 : Polynomial ℚ) = Polynomial.C 3 from (map_ofNat Polynomial.C 3).symm,
          show (6 : Polynomial ℚ) = Polynomial.C 6 from (map_ofNat Polynomial.C 6).symm,
          show (24 : Polynomial ℚ) = Polynomial.C 24 from (map_ofNat Polynomial.C 24).symm,
          show (45 : Polynomial ℚ) = Polynomial.C 45 from (map_ofNat Polynomial.C 45).symm,
          show (120 : Polynomial ℚ) = Polynomial.C 120 from (map_ofNat Polynomial.C 120).symm,
          show (720 : Polynomial ℚ) = Polynomial.C 720 from (map_ofNat Polynomial.C 720).symm,
          show (945 : Polynomial ℚ) = Polynomial.C 945 from (map_ofNat Polynomial.C 945).symm,
          show (5040 : Polynomial ℚ) = Polynomial.C 5040 from (map_ofNat Polynomial.C 5040).symm]
      simp only [Polynomial.div_C]
      apply Polynomial.funext; intro t
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h9 : j ≠ 9 := by omega
    have h11 : j ≠ 11 := by omega
    have h13 : j ≠ 13 := by omega
    simp [h9, h11, h13]
  · refine ⟨?_, by unfold hirzL1; norm_num, ?_, ?_, by norm_num,
      by unfold hirzL1; norm_num, by unfold hirzL2; norm_num⟩
    · unfold hirzL1; norm_num [Nat.choose]
    · unfold hirzL2; norm_num [Nat.choose]
    · unfold hirzL3; norm_num [Nat.choose]
  · intro j hj
    have hexp : (1 + 4 * Polynomial.X : Polynomial ℚ) * (1 + 2 * Polynomial.X + 7 * Polynomial.X ^ 2) -
        (1 + Polynomial.X) ^ 6 =
        Polynomial.C 8 * Polynomial.X ^ 3 - Polynomial.C 15 * Polynomial.X ^ 4 -
        Polynomial.C 6 * Polynomial.X ^ 5 - Polynomial.X ^ 6 := by
      simp only [map_ofNat]; ring
    rw [hexp]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have h3 : j ≠ 3 := by omega
    have h4 : j ≠ 4 := by omega
    have h5 : j ≠ 5 := by omega
    have h6 : j ≠ 6 := by omega
    simp [h3, h4, h5, h6]
  · intro v
    exact ⟨mul_self_nonneg v, mul_self_eq_zero, by omega⟩
