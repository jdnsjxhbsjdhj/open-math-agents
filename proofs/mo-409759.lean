import OMAStatements.S_mo_409759
import Mathlib

open OMA.S_mo_409759

theorem OMA.solution : type_of% @OMA.S_mo_409759.main := by
  have hch2 : ∀ m : ℕ, 2 * (Nat.choose m 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    have h := Nat.choose_two_right m
    have hd : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    have hmul : 2 * Nat.choose m 2 = m * (m - 1) := by
      rw [h, Nat.mul_div_cancel' hd]
    cases m with
    | zero => simp
    | succ m =>
      have : (2 : ℤ) * (Nat.choose (m + 1) 2 : ℤ) = ((m + 1 : ℕ) : ℤ) * (m : ℤ) := by
        exact_mod_cast hmul
      push_cast at this ⊢
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d k hk
    have hrhs : Polynomial.coeff ((1 + Polynomial.X : Polynomial ℤ) ^ (n + 2)) k =
        (Nat.choose (n + 2) k : ℤ) := by
      rw [show (1 + Polynomial.X : Polynomial ℤ) = Polynomial.X + 1 by ring,
        Polynomial.coeff_X_add_one_pow]
    rw [hrhs]
    have hexp : (1 + Polynomial.C (d : ℤ) * Polynomial.X) * chernHypPoly n d =
        1 + Polynomial.C (c1Hyp n d + (d : ℤ)) * Polynomial.X +
        Polynomial.C (c2Hyp n d + (d : ℤ) * c1Hyp n d) * Polynomial.X ^ 2 +
        Polynomial.C ((d : ℤ) * c2Hyp n d) * Polynomial.X ^ 3 := by
      unfold chernHypPoly
      simp only [map_add, map_mul]
      ring
    rw [hexp]
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp [Polynomial.coeff_X_pow]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      simp [c1Hyp]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X]
      simp [c1Hyp, c2Hyp]
      ring
  · unfold c1Hyp c2Hyp
    norm_num [Nat.choose]
  · intro n d hn
    unfold c2Hyp
    have h2 := hch2 (n + 2)
    push_cast at h2
    have hsq : 4 * ((Nat.choose (n + 2) 2 : ℤ) - (d : ℤ) * ((n : ℤ) + 2) + (d : ℤ) ^ 2) =
        (2 * (d : ℤ) - ((n : ℤ) + 2)) ^ 2 + ((n : ℤ) + 2) * (n : ℤ) := by
      nlinarith
    have hpos : (0 : ℤ) < (2 * (d : ℤ) - ((n : ℤ) + 2)) ^ 2 + ((n : ℤ) + 2) * (n : ℤ) := by
      nlinarith
    linarith
  · intro h10 h01 hsym
    omega
