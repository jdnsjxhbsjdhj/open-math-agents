import OMAStatements.S_oeis_a027699

-- Reduction oeis-a027699.R2 of A027699: Evil primes: primes with even number of 1's in their binary expansion.
-- Credit: @Ethant35
-- Author: Ethan

namespace OMA.R_oeis_a027699_R2

open OMA.S_oeis_a027699 Finset

/-
Separate logarithmically weighted discrepancy estimates on 1 and 5 mod 6.

For p = 2j+1, an odious p corresponds to an even digit sum of j. Write
t(j) for this signed digit weight. On j = 0 or 2 mod 3, center the prime
indicator weighted by floor(log₂ p)+2 at 4. The two estimates below are
one-sided and refer to disjoint progressions.

The deterministic input is a uniform lower bound 2·3^k for the ambient
digit sum on 8·4^k ≤ N < 32·4^k. The proof uses a two-valued correction
to get a monotone scaling inequality under all four successors 4N+r.
The resulting weighted prime excess is at least 3^k. An induction
removes the nondecreasing weights without losing the sign.
-/

/-- The centered contribution of the progression p = 1 mod 6. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, 8 * 4^k ≤ N → N < 32 * 4^k →
    -(4 * (3:ℤ)^k) ≤ ∑ j ∈ range N, if j % 3 = 0 then
      (if s2 j % 2 = 0 then (1:ℤ) else -1) *
        ((if (2*j+1).Prime then (Nat.log 2 (2*j+1) : ℤ) + 2 else 0) - 4)
      else 0

/-- The centered contribution of the progression p = 5 mod 6. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ, 8 * 4^k ≤ N → N < 32 * 4^k →
    -(3 * (3:ℤ)^k) ≤ ∑ j ∈ range N, if j % 3 = 2 then
      (if s2 j % 2 = 0 then (1:ℤ) else -1) *
        ((if (2*j+1).Prime then (Nat.log 2 (2*j+1) : ℤ) + 2 else 0) - 4)
      else 0

section DigitSum

theorem s2_even (n : ℕ) : s2 (2*n) = s2 n := by
  by_cases h : n = 0
  · simp [h]
  unfold s2
  rw [Nat.digits_def' (by decide : 1 < 2) (show 0 < 2*n by omega)]
  simp

theorem s2_odd (n : ℕ) : s2 (2*n+1) = s2 n + 1 := by
  unfold s2
  rw [Nat.digits_def' (by decide : 1 < 2) (show 0 < 2*n+1 by omega)]
  rw [List.sum_cons, show (2*n+1)%2 = 1 by omega, show (2*n+1)/2 = n by omega, add_comm]

theorem digit_quad (t : ℕ → ℤ) (ht : ∀ i, t i = if s2 i % 2 = 0 then 1 else -1)
    (n : ℕ) :
    t (4*n) = t n ∧ t (4*n+1) = -t n ∧ t (4*n+2) = -t n ∧ t (4*n+3) = t n := by
  have he (i) : t (2*i) = t i := by rw [ht, ht i, s2_even]
  have ho (i) : t (2*i+1) = -t i := by rw [ht, ht i, s2_odd]; split_ifs <;> omega
  rw [show 4*n+3 = 2*(2*n+1)+1 by omega, show 4*n+2 = 2*(2*n+1) by omega,
    show 4*n = 2*(2*n) by omega, he, ho, he, ho, he, ho]
  simp

theorem four_times (t C : ℕ → ℤ)
    (ht : ∀ i, t i = if s2 i % 2 = 0 then 1 else -1)
    (cz : C 0 = 0)
    (cs : ∀ n, C (n+1) = C n + if n % 3 = 1 then 0 else t n)
    (q : ℕ) :
    C (4*q) = 3*C q + if q%2 = 0 then 0 else 2*t q := by
  induction q with
  | zero => simp [cz]
  | succ q ih =>
    obtain ⟨e0,e1,e2,e3⟩ := digit_quad t ht q
    have ha :
        (if (q+1)%2 = 0 then 0 else 2*t (q+1)) =
        (if q%2 = 0 then 0 else 2*t q) - 2*t q := by
      by_cases h : q%2 = 0
      · have hs : s2 (q+1) = s2 q + 1 := by
          have he := s2_even (q/2)
          have ho := s2_odd (q/2)
          rw [show 2*(q/2)=q by omega] at he ho
          omega
        rw [ht, ht q, hs]
        split_ifs <;> omega
      · rw [if_pos (show (q+1)%2 = 0 by omega), if_neg h]
        omega
    rw [show 4*(q+1) = 4*q+1+1+1+1 by omega, cs, cs, cs, cs, ih, ha, cs q,
      e0, e1, e2, e3]
    split_ifs <;> omega

set_option maxHeartbeats 1200000 in
theorem corrected_step (t C P : ℕ → ℤ)
    (ht : ∀ i, t i = if s2 i % 2 = 0 then 1 else -1)
    (cz : C 0 = 0) (cs : ∀ n, C (n+1) = C n + if n % 3 = 1 then 0 else t n)
    (hp : ∀ n, P n = 2*C n - if n%3 = 1 ∧ n%2 = 0 then 1+t n else 1-t n)
    (q r : ℕ) (hr : r < 4) : 3 * P q ≤ P (4*q+r) := by
  have hsign : t q = 1 ∨ t q = -1 := by rw [ht]; split <;> simp
  obtain ⟨e0,e1,e2,e3⟩ := digit_quad t ht q
  have h0 := four_times t C ht cz cs q
  have h1 := cs (4*q)
  have h2 := cs (4*q+1)
  have h3 := cs (4*q+2)
  rw [hp, hp]
  interval_cases r <;> simp only [Nat.add_zero, e0, e1, e2, e3, h3, h2, h1, h0] <;>
    split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem ambient (k N : ℕ) (lo : 8 * 4^k ≤ N) (hi : N < 32 * 4^k) :
    2 * (3:ℤ)^k ≤ ∑ j ∈ range N,
      if j % 3 = 1 then 0 else (if s2 j % 2 = 0 then (1:ℤ) else -1) := by
  let t (j : ℕ) := if s2 j % 2 = 0 then (1:ℤ) else -1
  let C (n : ℕ) := ∑ j ∈ range n, if j % 3 = 1 then 0 else t j
  let P (n : ℕ) := 2*C n - if n%3 = 1 ∧ n%2 = 0 then 1+t n else 1-t n
  have hP : 4*(3:ℤ)^k ≤ P N := by
    induction k generalizing N with
    | zero =>
      norm_num at lo hi
      unfold P C t
      interval_cases N <;> decide +kernel
    | succ k ih =>
      rw [pow_succ] at lo hi
      have h := ih (N/4) (by omega) (by omega)
      have hg := corrected_step t C P (fun _ => rfl) (by simp [C])
        (fun n => sum_range_succ _ n) (fun _ => rfl) (N/4) (N%4) (by omega)
      rw [show 4*(N/4) + N%4 = N by omega] at hg
      rw [pow_succ]
      omega
  have ht : t N = 1 ∨ t N = -1 := by unfold t; split <;> simp
  change 2 * (3:ℤ)^k ≤ C N
  unfold P at hP
  split at hP <;> omega

end DigitSum

theorem scale (N : ℕ) (hN : 32 ≤ N) :
    1 ≤ Nat.log 4 (N/8) ∧ 8 * 4^(Nat.log 4 (N/8)) ≤ N ∧
      N < 32 * 4^(Nat.log 4 (N/8)) := by
  have h1 := Nat.log_mono_right (b:=4) (show 4 ≤ N/8 by omega)
  have h2 := Nat.pow_log_le_self 4 (show N/8 ≠ 0 by omega)
  have h3 := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (N/8)
  rw [pow_succ] at h3
  rw [show Nat.log 4 4 = 1 by decide] at h1
  omega

theorem weighted_lower (h1 : H1) (h2 : H2) (N : ℕ) (hN : 32 ≤ N) :
    let t (j : ℕ) := if s2 j % 2 = 0 then (1:ℤ) else -1
    let w (j : ℕ) := (Nat.log 2 (2*j+1) : ℤ) + 2
    (3:ℤ)^(Nat.log 4 (N/8)) ≤ ∑ j ∈ range N,
      if j%3 = 1 then 0 else if (2*j+1).Prime then t j * w j else 0 := by
  intro t w
  let k := Nat.log 4 (N/8)
  obtain ⟨hk, lo, hi⟩ := scale N hN
  let E (r j : ℕ) := if j%3 = r then
    t j * ((if (2*j+1).Prime then w j else 0) - 4) else 0
  let A (j : ℕ) := if j%3 = 1 then 0 else t j
  have he0 : -(4 * (3:ℤ)^k) ≤ ∑ j ∈ range N, E 0 j := h1 _ hk N lo hi
  have he2 : -(3 * (3:ℤ)^k) ≤ ∑ j ∈ range N, E 2 j := h2 _ hk N lo hi
  have ha : 2 * (3:ℤ)^k ≤ ∑ j ∈ range N, A j := ambient k N lo hi
  calc
    _ ≤ (∑ j ∈ range N, E 0 j) + (∑ j ∈ range N, E 2 j) + 4 * ∑ j ∈ range N, A j := by
      change (3:ℤ)^k ≤ _
      omega
    _ = _ := by
      rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold A E
      split_ifs <;> first | omega | ring

theorem prime_step (m : ℕ) :
    (piOdious (m+1) : ℤ) - piEvil (m+1) =
      ((piOdious m : ℤ) - piEvil m) +
      if (m+1).Prime then (if s2 (m+1) % 2 = 1 then 1 else -1) else 0 := by
  unfold piOdious piEvil
  simp only [← Finset.sum_boole (R:=ℤ), Finset.sum_range_succ,
    Bool.and_eq_true, decide_eq_true_iff]
  by_cases hp : (m+1).Prime
  · have h : s2 (m+1)%2 = 0 ∨ s2 (m+1)%2 = 1 := by omega
    rcases h with h | h <;> simp [hp, h] <;> ring
  · simp [hp]

theorem skip_even (n : ℕ) (hn : 2 ≤ n) :
    (piOdious (2*n) : ℤ) - piEvil (2*n) = (piOdious (2*n-1) : ℤ) - piEvil (2*n-1) := by
  have h : ¬ (2*n).Prime := by
    intro hp
    have := (Nat.dvd_prime hp).mp (show 2 ∣ 2*n from dvd_mul_right _ _)
    omega
  have he := prime_step (2*n-1)
  rw [show 2*n-1+1 = 2*n by omega, if_neg h, add_zero] at he
  exact he

theorem difference_step (n : ℕ) (hn : 2 ≤ n) :
    (piOdious (2*(n+1)) : ℤ) - piEvil (2*(n+1)) =
      ((piOdious (2*n) : ℤ) - piEvil (2*n)) +
      if n%3 = 1 then 0 else
        if (2*n+1).Prime then (if s2 n % 2 = 0 then 1 else -1) else 0 := by
  rw [skip_even (n+1) (by omega), show 2*(n+1)-1 = 2*n+1 by omega,
    prime_step, s2_odd]
  have h : n%3 = 1 → ¬ (2*n+1).Prime := by
    intro h hp
    have := (Nat.dvd_prime hp).mp (show 3 ∣ 2*n+1 by omega)
    omega
  by_cases hy : n%3 = 1
  · simp [h hy, hy]
  · have he : (s2 n+1)%2 = 1 ↔ s2 n%2 = 0 := by omega
    simp [hy, he]

theorem weighted_upper (h1 : H1) (h2 : H2) (N : ℕ) (hN : 32 ≤ N) :
    (3:ℤ)^(Nat.log 4 (N/8)) ≤ ((Nat.log 2 (2*N+1) : ℤ) + 2) *
      ((piOdious (2*N) : ℤ) - piEvil (2*N)) := by
  let t (j : ℕ) := if s2 j % 2 = 0 then (1:ℤ) else -1
  let w (j : ℕ) := (Nat.log 2 (2*j+1) : ℤ) + 2
  let D (n : ℕ) := (piOdious (2*n) : ℤ) - piEvil (2*n)
  let W (n : ℕ) := ∑ j ∈ range n,
    if j%3 = 1 then 0 else if (2*j+1).Prime then t j * w j else 0
  have bound (n : ℕ) (hn : 32 ≤ n) : W n ≤ w n * D n := by
    induction n, hn using Nat.le_induction with
    | base =>
      unfold W D t w
      decide +kernel
    | succ n hn ih =>
      have hstep : W (n+1) = W n + (D (n+1) - D n) * w n := by
        unfold W D
        rw [sum_range_succ, difference_step n (by omega)]
        unfold t
        split_ifs <;> ring
      have hold : W (n+1) ≤ w n * D (n+1) := by
        rw [hstep]
        linarith only [ih]
      have hw : w n ≤ w (n+1) := by
        unfold w
        have h := Nat.log_mono_right (b:=2) (show 2*n+1 ≤ 2*(n+1)+1 by omega)
        omega
      have hpos : 0 ≤ D (n+1) := by
        have lo : (3:ℤ)^Nat.log 4 ((n+1)/8) ≤ W (n+1) := weighted_lower h1 h2 _ (by omega)
        have nonneg : 0 < w n * D (n+1) := lt_of_lt_of_le (by positivity) (lo.trans hold)
        exact (pos_of_mul_pos_right nonneg (by unfold w; positivity)).le
      exact hold.trans (mul_le_mul_of_nonneg_right hw hpos)
  exact (show (3:ℤ)^(Nat.log 4 (N/8)) ≤ W N from weighted_lower h1 h2 N hN).trans (bound N hN)

theorem quantitative (h1 : H1) (h2 : H2) (m : ℕ) (hm : 64 ≤ m) :
    let N := (m+1)/2
    (3:ℤ)^(Nat.log 4 (N/8)) ≤ ((Nat.log 2 (2*N+1) : ℤ) + 2) *
      ((piOdious m : ℤ) - piEvil m) := by
  intro N
  have hn : 32 ≤ N := by unfold N; omega
  have hb := weighted_upper h1 h2 N hn
  by_cases h : m = 2*N
  · rwa [h]
  · have hh : 2*N-1 = m := by unfold N at *; omega
    rw [skip_even N (by omega), hh] at hb
    exact hb


/-- The same two inputs would also answer the growth question in the
OEIS comment. This does not assume any particular location of records. -/
theorem excess_grows (h1 : H1) (h2 : H2) :
    Filter.Tendsto (fun m : ℕ => (piOdious m : ℤ) - piEvil m) Filter.atTop Filter.atTop := by
  have exponential (k : ℕ) (hk : 2 ≤ k) : ((k:ℤ)+1)^2 ≤ (3:ℤ)^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [pow_succ (3:ℤ) k, Nat.cast_succ]
      have hk' : (2:ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
  refine Filter.tendsto_atTop.mpr ?_
  intro b
  filter_upwards [Filter.eventually_ge_atTop (64 : ℕ),
    Filter.eventually_ge_atTop (16 * 4^(10*(b.toNat+1)) : ℕ)] with m hm hl
  let N := (m+1)/2
  let k := Nat.log 4 (N/8)
  let d : ℤ := (piOdious m : ℤ) - piEvil m
  have hN : 32 ≤ N := by unfold N; omega
  have hk : 10*(b.toNat+1) ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 4)
    (by unfold N; omega)
  have hi : N < 32 * 4^k := (scale _ hN).2.2
  have hp : 2*N+1 < 2^(6+2*k) := by
    rw [pow_add, pow_mul]
    norm_num
    omega
  have hw := Nat.log_lt_of_lt_pow (by omega : 2*N+1 ≠ 0) hp
  have hw' : (Nat.log 2 (2*N+1) : ℤ) + 2 ≤ 10 * (k:ℤ) := by omega
  have hd : (3:ℤ)^k ≤ ((Nat.log 2 (2*N+1) : ℤ) + 2) * d := quantitative h1 h2 m hm
  have hd' : 0 < d := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hd) (by positivity)
  have hmul : (k:ℤ) * k ≤ (k:ℤ) * (10*d) := by
    have he := exponential k (by omega)
    have hh := mul_le_mul_of_nonneg_right hw' hd'.le
    linarith
  have hb := (mul_le_mul_iff_right₀ (by omega : 0 < (k:ℤ))).mp hmul
  change b ≤ d
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027699.main := by
  intro h1 h2 m h5 h6
  by_cases h : 64 ≤ m
  · have hb := quantitative h1 h2 m h
    dsimp only at hb
    have hp : 0 < (piOdious m : ℤ) - piEvil m :=
      pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hb) (by positivity)
    omega
  · interval_cases m <;> first | contradiction | decide +kernel

end OMA.R_oeis_a027699_R2
