import OMAReductions.R_mo_435208_R1_H1_R1_H1_R1

-- Step mo-435208.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction mo-435208.R1.H1.R1.H1.R1
-- Credit: @derek1403
-- It suffices that the sum S of inverse squares of the odd numbers below p vanishes mod p.
-- Modulo p, k and p - k have equal inverse squares, and p - k swaps odd and even residues, so
-- the full sum over 1..p-1 equals 2 S. That full sum is the sum of x^(p-3) over the field
-- ZMod p, which is 0 because p - 3 < p - 1. Since p is odd, S = 0 mod p, and then
-- p^2 * S = p^3 * c = 0 modulo p^3.

open Finset in
theorem OMA.solution : OMA.R_mo_435208_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_mo_435208_R1_H1_R1_H1_R1.H2
  intro m p hp h5 hpm
  haveI := Fact.mk hp
  haveI : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  let f : ℕ → ZMod p := fun k => ((k : ZMod p)⁻¹) ^ 2
  have hmodp : ∑ i ∈ range m, f (2 * i + 1) = 0 := by
    have htot : ∑ k ∈ range p, f k = 0 := by
      have himg : (range p).image (fun k : ℕ => (k : ZMod p)) = univ := by
        apply eq_univ_iff_forall.mpr
        intro x
        exact mem_image.mpr ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
      have hinj : Set.InjOn (fun k : ℕ => (k : ZMod p)) (range p) := by
        intro a ha b hb hab
        simp only [coe_range, Set.mem_Iio] at ha hb
        have := congrArg ZMod.val hab
        simpa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] using this
      have hpow : ∀ x : ZMod p, (x⁻¹) ^ 2 = x ^ (p - 3) := by
        intro x
        by_cases hx : x = 0
        · subst hx
          rw [inv_zero, zero_pow (by norm_num), zero_pow (by omega)]
        · have h1 := ZMod.pow_card_sub_one_eq_one hx
          rw [show p - 1 = (p - 3) + 2 by omega, pow_add] at h1
          rw [inv_pow]
          exact inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact h1)
      calc ∑ k ∈ range p, f k
          = ∑ x ∈ (range p).image (fun k : ℕ => (k : ZMod p)), (x⁻¹) ^ 2 := by
            rw [sum_image hinj]
        _ = ∑ x : ZMod p, x ^ (p - 3) := by
            rw [himg]
            exact sum_congr rfl (fun x _ => hpow x)
        _ = 0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) _ (by rw [ZMod.card]; omega)
    have hsplit : ∀ n : ℕ, ∑ k ∈ range (2 * n + 1), f k =
        f 0 + ∑ i ∈ range n, (f (2 * i + 1) + f (2 * i + 2)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
          sum_range_succ]
        ring
    have hrefl : ∀ a, a ≤ p → f (p - a) = f a := by
      intro a ha
      simp only [f]
      rw [Nat.cast_sub ha, ZMod.natCast_self, zero_sub, inv_neg, neg_sq]
    have heven : ∑ i ∈ range m, f (2 * i + 2) = ∑ i ∈ range m, f (2 * i + 1) := by
      rw [← sum_range_reflect (fun i => f (2 * i + 1)) m]
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      show f (2 * i + 2) = f (2 * (m - 1 - i) + 1)
      rw [← hrefl (2 * i + 2) (by omega)]
      congr 1
      omega
    have h0 : f 0 = 0 := by simp [f]
    have hall := hsplit m
    rw [← hpm, htot, sum_add_distrib, heven, h0, zero_add] at hall
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h'
      have := Nat.le_of_dvd (by norm_num) hd
      omega
    have : (2 : ZMod p) * ∑ i ∈ range m, f (2 * i + 1) = 0 := by rw [two_mul]; exact hall.symm
    exact (mul_eq_zero.mp this).resolve_left h2
  set X : ZMod (p ^ 3) := ∑ i ∈ range m, ((↑(2 * i + 1) : ZMod (p ^ 3))⁻¹) ^ 2 with hX
  let ψ := ZMod.castHom (dvd_pow_self p (by norm_num : (3 : ℕ) ≠ 0)) (ZMod p)
  have hψinv : ∀ i ∈ range m, ψ ((↑(2 * i + 1) : ZMod (p ^ 3))⁻¹) = f (2 * i + 1) ^ 0 *
      ((↑(2 * i + 1) : ZMod p))⁻¹ := by
    intro i hi
    rw [mem_range] at hi
    have hu := OMA.R_mo_435208_R1_H1_R1_H1_R1.unit_cube p (2 * i + 1) hp (by omega) (by omega)
    have hmul : ψ (↑(2 * i + 1) : ZMod (p ^ 3)) * ψ ((↑(2 * i + 1) : ZMod (p ^ 3))⁻¹) = 1 := by
      rw [← map_mul, ZMod.mul_inv_of_unit _ hu, map_one]
    rw [map_natCast] at hmul
    rw [pow_zero, one_mul]
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hψX : ψ X = 0 := by
    rw [hX, map_sum]
    rw [← hmodp]
    apply sum_congr rfl
    intro i hi
    rw [map_pow, hψinv i hi, pow_zero, one_mul]
  have hdvd : p ∣ X.val := by
    have h1 : ψ ((X.val : ℕ) : ZMod (p ^ 3)) = 0 := by rw [ZMod.natCast_zmod_val]; exact hψX
    rw [map_natCast] at h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp h1
  obtain ⟨c, hc⟩ := hdvd
  rw [← ZMod.natCast_zmod_val X, hc,
    show (p : ZMod (p ^ 3)) ^ 2 * ((p * c : ℕ) : ZMod (p ^ 3)) = ((p ^ 3 : ℕ) : ZMod (p ^ 3)) * c by
      push_cast; ring,
    ZMod.natCast_self, zero_mul]
