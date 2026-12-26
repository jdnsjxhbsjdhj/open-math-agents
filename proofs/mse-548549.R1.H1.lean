import OMAReductions.R_mse_548549_R1

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @science-prince
-- Shortening of the no-square step, originally settled by PR #86530.
-- Compare mathlove's factorization in math.stackexchange.com/a/4627213.
-- Modulo 100, write 3x = a + 2b for a in {1,2} with a² + d = 9.
-- Then b(b+a) = 25d·10^k. One factor absorbs 5^(k+2), but
-- (b+a)² ≤ 3b(b+a) ≤ 600·10^k < 625·25^k.
open Nat Finset

theorem OMA.solution : OMA.R_mse_548549_R1.H1 := by
  rintro d (_ | k) l u h ⟨x, e⟩
  · omega
  have h : 3*x*(3*x) + d = 100*(d*10^k) + 9 := by
    have G : (∑ j ∈ range (k + 2), (10:ℕ)^j) * 9 + 1 = 10^(k+2) :=
      geom_sum_mul_add (9:ℕ) (k+2)
    simp only [OMA.S_mse_548549.ddd] at e
    rw [Nat.pow_succ, Nat.pow_succ] at G
    grind
  generalize 3*x = z at h
  have c : ∀ r < 100, let t := r*r % 100; 0 < t → t < 9 → (2 - r%2)^2 = t := by decide
  have r := c (z%100) (by omega)
  rw [← mul_mod] at r
  let a := 2 - z%100%2
  let b := (z - 1)/2
  have ha : a^2 + d = 9 := by unfold a; omega
  have ha2 : a ≤ 2 := by unfold a; omega
  have hz : 0 < z := by
    by_contra hn
    replace hn : z = 0 := by omega
    rw [hn, Nat.zero_mul, Nat.zero_add] at h
    omega
  have hzEq : z = a + 2*b := by unfold a b; omega
  have zz : z*z = a^2 + 4*(b*(b+a)) := by rw [hzEq]; ring
  have p : b*(b+a) = 25*(d*10^k) := by rw [zz] at h; omega
  have hp : 0 < 25*(d*10^k) := by positivity
  have hb : 0 < b := by
    by_contra hn
    replace hn : b = 0 := by omega
    rw [hn, Nat.zero_mul] at p
    omega
  have v : 5^(k + 2) ∣ b*(b + a) := by
    exists d*2^k
    rw [p, Nat.pow_add, show 10 = 2*5 by rfl, Nat.mul_pow]
    grind
  have f x (e : ¬5 ∣ x) := (prime_five.coprime_iff_not_dvd.2 e).pow_left (k + 2)
  have s : 5^(k + 2) ≤ b + a := by
    by_cases H : 5 ∣ b
    · have := le_of_dvd hb ((f (b + a) (by unfold a at ha2 ⊢; omega)).dvd_of_dvd_mul_right v)
      omega
    · exact le_of_dvd (by omega) ((f b H).dvd_of_dvd_mul_left v)
  have hsq := Nat.mul_le_mul s s
  rw [← Nat.mul_pow, Nat.pow_add] at hsq
  have hupper : (b+a)*(b+a) ≤ 600*10^k := calc
    _ ≤ (3*b)*(b+a) := Nat.mul_le_mul_right _ (by omega)
    _ = 3*(b*(b+a)) := by ring
    _ = 75*d*10^k := by rw [p]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hlo : 600*10^k < 625*(5*5)^k := calc
    _ < 625*10^k := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) k)
  change (5*5)^k*625 ≤ (b+a)*(b+a) at hsq
  rw [Nat.mul_comm ((5*5)^k) 625] at hsq
  exact (not_lt_of_ge (le_trans hsq hupper)) hlo
