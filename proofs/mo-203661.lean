import OMAStatements.S_mo_203661
import Mathlib

open OMA.S_mo_203661

theorem OMA.solution : type_of% @OMA.S_mo_203661.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Characteristic-2 obstruction & branched double cover derivative
    intro K _
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h2 x
        apply eq_neg_of_add_eq_zero_left
        rw [← two_mul, h2, zero_mul]
      · intro hall
        have := hall 1
        have hsum : (1 : K) + 1 = 0 := by
          nth_rw 1 [this]; exact neg_add_cancel 1
        simpa [one_add_one_eq_two] using hsum
    · intro h2
      rw [Polynomial.derivative_X_pow]
      change Polynomial.C (2 : K) * Polynomial.X ^ 1 = 0
      rw [h2, Polynomial.C_0, zero_mul]
    · intro h2
      refine ⟨?_, ?_⟩
      · intro x hx
        have hsum : (2 : K) * x = 0 := by
          rw [two_mul]
          nth_rw 1 [← hx]
          exact neg_add_cancel x
        exact (mul_eq_zero.mp hsum).resolve_left h2
      · intro x
        constructor
        · rw [← two_mul, inv_mul_cancel_left₀ h2]
        · simp
  · -- (2) Mapping cone differential satisfies d^2 = 0 in all characteristics
    intro R _ C D _ _ _ _ dC dD f hC hD hf
    refine ⟨?_, ?_⟩
    · intro n p
      ext
      · change -dC (n + 1 + 1) (-dC (n + 1) p.1) = 0
        rw [map_neg, neg_neg, hC]
      · change f (n + 1 + 1) (-dC (n + 1) p.1) + dD (n + 1) (f (n + 1) p.1 + dD n p.2) = 0
        rw [map_neg, map_add, hD, add_zero, hf, neg_add_cancel]
    · intro h2 n p
      have hneg : ∀ y : C (n + 1 + 1), -y = y := fun y => by
        have hzero : (2 : R) • y = 0 := by rw [h2, zero_smul]
        rw [two_smul] at hzero
        exact (eq_neg_of_add_eq_zero_left hzero).symm
      ext
      · change -dC (n + 1) p.1 = dC (n + 1) p.1
        exact hneg _
      · rfl
  · -- (3) Alternating sum of k thimble classes
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hk : Even k
      · have hodd : ¬ Even (k + 1) := by
          intro h1
          exact (Nat.even_add_one.mp h1) hk
        rw [if_pos hk, if_neg hodd, hk.neg_one_pow]
        norm_num
      · have hev : Even (k + 1) := Nat.even_add_one.mpr hk
        have hodd : Odd k := Nat.not_even_iff_odd.mp hk
        rw [if_neg hk, if_pos hev, hodd.neg_one_pow]
        norm_num
  · -- (4) Grothendieck-group Euler-characteristic cone identities
    intro c d
    exact ⟨by omega, by omega⟩
