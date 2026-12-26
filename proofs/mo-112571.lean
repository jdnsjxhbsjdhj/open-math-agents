import OMAStatements.S_mo_112571
import Mathlib

open OMA.S_mo_112571

theorem OMA.solution : type_of% @OMA.S_mo_112571.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Degree-genus formula in CP^2
    intro d hd
    have hev : Even ((d - 1) * (d - 2)) := by
      cases d with
      | zero => omega
      | succ m =>
        cases m with
        | zero => simp
        | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [show k + 1 + 1 - 2 = k by omega, mul_comm]
          exact Nat.even_mul_succ_self k
    have hdiv : 2 * ((d - 1) * (d - 2) / 2) = (d - 1) * (d - 2) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)
    refine ⟨hev, ?_, by rintro rfl; norm_num, by rintro rfl; norm_num,
      by rintro rfl; norm_num, by rintro rfl; norm_num⟩
    have hz : 2 * (((d - 1) * (d - 2) / 2 : ℕ) : ℤ) = (((d - 1) * (d - 2) : ℕ) : ℤ) := by
      exact_mod_cast hdiv
    by_cases h2 : d = 1
    · subst h2; norm_num
    · have hcast : (((d - 1) * (d - 2) : ℕ) : ℤ) = ((d : ℤ) - 1) * ((d : ℤ) - 2) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast; rfl
      have : ((d - 1) * (d - 2) / 2 : ℤ) = (((d - 1) * (d - 2) / 2 : ℕ) : ℤ) := by
        omega
      linarith
  · -- (2) Primitivity of ±1 classes in any integral lattice
    intro r B v w k hnorm hvw
    rw [hvw, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hnorm
    have hdvd : k ∣ 1 := by
      rcases hnorm with h1 | hm1
      · exact ⟨k * (w ⬝ᵥ B.mulVec w), by linarith⟩
      · exact ⟨-(k * (w ⬝ᵥ B.mulVec w)), by linarith⟩
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
  · -- (3) Fixed-point Euler characteristic mod 2
    intro b2 k s h
    have : ((k + 2 * s : ℕ) : ZMod 2) = ((2 + b2 : ℕ) : ZMod 2) := congr_arg Nat.cast h
    push_cast at this
    have h2 : (2 : ZMod 2) = 0 := by decide
    simpa [h2] using this
  · -- (4) Card of Z_p x Z_p and nonzero elements
    intro p _ hp
    have hcard : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
      simp [Fintype.card_prod, ZMod.card, sq]
    refine ⟨hcard, ?_⟩
    rw [hcard]
    have hp1 : 1 ≤ p := hp.pos
    zify [hp1, (by nlinarith : 1 ≤ p ^ 2)]
    ring
