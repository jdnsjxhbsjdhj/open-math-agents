import OMAReductions.R_oeis_a336280_R1_H1_R1
import Mathlib

namespace OMA.P_a336280_inverse_return

open Finset

lemma cassini_int (n : ℕ) :
    (Nat.fib (n + 2) : ℤ) * Nat.fib n - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (Nat.fib (n + 2) : ℤ) = Nat.fib n + Nat.fib (n + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    have h2 : (Nat.fib (n + 3) : ℤ) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      rw [show n + 3 = (n + 1) + 2 by ring, Nat.fib_add_two]; push_cast; ring
    rw [show n + 1 + 2 = n + 3 by ring, show n + 1 + 1 = n + 2 by ring, h2, h1]
    rw [h1] at ih
    linear_combination (-1 : ℤ) * ih

lemma odd_order {p q : ℕ} (hp : p.Prime) (hqp : ¬ p ∣ q)
    (hneg : ∀ k : ℕ, ¬ p ∣ q ^ k + 1) :
    0 < orderOf (q : ZMod p) ∧ Odd (orderOf (q : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : (q : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hfer : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hpos : 0 < orderOf (q : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p - 1, by have := hp.two_le; omega, hfer⟩)
  refine ⟨hpos, ?_⟩
  by_contra hodd
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hodd
  have hm0 : 0 < m := by omega
  have hsq : ((q : ZMod p) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, show m * 2 = m + m by ring, ← hm, pow_orderOf_eq_one]
  have hne : (q : ZMod p) ^ m ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
  have hfac : ((q : ZMod p) ^ m - 1) * ((q : ZMod p) ^ m + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h | h
  · exact hne (sub_eq_zero.mp h)
  · apply hneg m
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact h

lemma core {K : Type*} [Field K] (p q : ℕ) (hp : p.Prime) (hq : q.Prime) [CharP K q]
    (hpq : p < q) (hmod : q % p ≠ 1) (hneg : ∀ k : ℕ, ¬ p ∣ q ^ k + 1)
    (x : K) (hx : x ^ p = 1) (hx1 : (1 + x) ^ p = 1) (hfix : x ^ 2 + x ≠ 1)
    (k : ℕ) (hk : x ^ (q ^ k) * (1 + x) = 1) : False := by
  have : Fact q.Prime := ⟨hq⟩
  have hp2 := hp.two_le
  have hqp : ¬ p ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h
    omega
  obtain ⟨hfpos, hfodd⟩ := odd_order hp hqp hneg
  set f := orderOf (q : ZMod p) with hf
  -- the Frobenius orbit
  let y : ℕ → K := fun j => x ^ (q ^ (k * j))
  have shift (j : ℕ) : 1 + y j = (1 + x) ^ (q ^ (k * j)) := by
    rw [add_pow_char_pow, one_pow]
  have step (j : ℕ) : y (j + 1) * (1 + y j) = 1 := by
    have h := congrArg (fun z : K => z ^ q ^ (k * j)) hk
    simp only [one_pow] at h
    rw [mul_pow, ← pow_mul, ← pow_add, ← shift] at h
    show x ^ (q ^ (k * (j + 1))) * (1 + y j) = 1
    rw [show k * (j + 1) = k + k * j by ring]
    exact h
  have root (j : ℕ) : (1 + y j) ^ p = 1 := by
    rw [shift, ← pow_mul, mul_comm, pow_mul, hx1, one_pow]
  -- the products follow the Fibonacci recurrence
  let A : ℕ → K := fun j => ∏ i ∈ range j, (1 + y i)
  have hA_succ (j : ℕ) : A (j + 1) = A j * (1 + y j) := prod_range_succ _ _
  have hback (j : ℕ) : y (j + 1) * A (j + 1) = A j := by
    rw [hA_succ, mul_comm (A j), ← mul_assoc, step, one_mul]
  have hfib : ∀ j, A j = (Nat.fib j : K) * x + Nat.fib (j + 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      match j with
      | 0 => simp [A]
      | 1 => simp [A, y, add_comm]
      | j + 2 =>
        have e : A (j + 2) = A (j + 1) + A j := by
          rw [hA_succ (j + 1), mul_add, mul_one, mul_comm, hback]
        have h1 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
        have h2 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
        rw [e, ih (j + 1) (by omega), ih j (by omega), show j + 2 + 1 = j + 3 by ring, h2, h1]
        push_cast
        ring
  -- the orbit closes after f steps
  have hclose : y f = x := by
    have h1 : (q : ZMod p) ^ f = 1 := pow_orderOf_eq_one _
    have h2 : q ^ (k * f) % p = 1 := by
      have h3 : ((q ^ (k * f) : ℕ) : ZMod p) = 1 := by
        push_cast; rw [mul_comm, pow_mul, h1, one_pow]
      have h4 := (ZMod.natCast_eq_natCast_iff' (q ^ (k * f)) 1 p).mp (by rw [h3]; simp)
      rw [h4, Nat.mod_eq_of_lt (by omega)]
    show x ^ (q ^ (k * f)) = x
    rw [pow_eq_pow_mod _ hx, h2, pow_one]
  obtain ⟨g, hg⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  have hFf : (Nat.fib (g + 1) : K) = 0 := by
    have h := hback g
    rw [← hg, hclose, hg, hfib, hfib, Nat.fib_add_two (n := g)] at h
    push_cast at h
    have h' : (Nat.fib (g + 1) : K) * (x ^ 2 + x - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact h0
    · exact absurd (sub_eq_zero.mp h0) hfix
  have hAf : A f = (Nat.fib (g + 2) : K) := by
    rw [hg, hfib, hFf, zero_mul, zero_add]
  set c : K := (Nat.fib (g + 2) : K)
  have hcp : c ^ p = 1 := by
    rw [← hAf]
    show (∏ i ∈ range f, (1 + y i)) ^ p = 1
    rw [← prod_pow]
    exact prod_eq_one fun i _ => root i
  have hcq : c ^ (q - 1) = 1 := by
    have hc0 : c ≠ 0 := by
      intro h0; rw [h0, zero_pow hp.ne_zero] at hcp; exact zero_ne_one hcp
    have hfrob : c ^ q = c := by
      have := map_natCast (frobenius K q) (Nat.fib (g + 2))
      rwa [frobenius_def] at this
    have : c ^ (q - 1) * c = 1 * c := by
      rw [← pow_succ, Nat.sub_add_cancel hq.one_lt.le, hfrob, one_mul]
    exact mul_right_cancel₀ hc0 this
  have hcop : Nat.Coprime p (q - 1) := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    apply hmod
    have h1 : (q - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hd
    have h2 := Nat.add_mod (q - 1) 1 p
    rw [Nat.sub_add_cancel hq.one_lt.le, h1, zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
    exact h2
  have hc1 : c = 1 := by
    have := pow_gcd_eq_one.mpr ⟨hcp, hcq⟩
    rwa [hcop.gcd_eq_one, pow_one] at this
  -- Cassini at index g
  have hcas := congrArg (fun z : ℤ => (z : K)) (cassini_int g)
  push_cast at hcas
  have hFg : (Nat.fib g : K) = 1 := by
    have e : (Nat.fib (g + 2) : K) = Nat.fib g + Nat.fib (g + 1) := by
      rw [Nat.fib_add_two]; push_cast; ring
    rw [← hc1, show c = (Nat.fib (g + 2) : K) from rfl, e, hFf, add_zero]
  rw [show (Nat.fib (g + 2) : K) = c from rfl, hc1, hFg, hFf] at hcas
  have hgodd : Even g := by
    rcases hfodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
  rw [(hgodd.add_one).neg_one_pow] at hcas
  have h2 : ((2 : ℕ) : K) = 0 := by push_cast; linear_combination hcas
  rw [CharP.cast_eq_zero_iff K q] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

end OMA.P_a336280_inverse_return

theorem OMA.solution : OMA.R_oeis_a336280_R1_H1_R1.H1 := by
  intro p q hp hq hpq hmod hneg _
  letI : Fact q.Prime := ⟨hq⟩
  intro x hx hx1 hfix k hk
  exact OMA.P_a336280_inverse_return.core p q hp hq hpq hmod hneg x hx hx1 hfix k hk
