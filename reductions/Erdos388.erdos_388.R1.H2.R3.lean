import OMAReductions.R_Erdos388_erdos_388_R1

/-!
Write x,k for the lower start and length and y,l for the upper ones.

* H1, proved below, bounds the excess length using the 2-adic valuation of a
  binomial coefficient. Together with the arithmetic mean bound on the lower
  product this gives l (y+l-x) ≤ 12 y (1+log₂(2y))².
* H2 is a large prime factor estimate for a single interval of length at
  least √y. A common prime must divide a difference of terms, so the span
  estimate makes this sufficient throughout the range y ≤ l².
* H3 is a divisor problem for a single rising factorial P. In the remaining
  range y > l², reflection about the midpoint gives
  (2y+l)^l ≤ 2^l P ≤ (2y+l+1)^l. Thus the integer root test in H3 recovers
  y exactly. The sieve asks for a failure of individual divisibility among
  l consecutive candidates, without requiring their product to equal P.
-/

namespace OMA.R_Erdos388_erdos_388_R1_H2_R3

open Finset

def H1 : Prop :=
  ∀ k l y : ℕ, l ≤ k → k.factorial ∣ (∏ j ∈ Icc 1 l, (y + j)) →
    k - l ≤ 2 * Nat.log 2 (y + l) + 1

def H2 : Prop :=
  ∃ N : ℕ, ∀ y l : ℕ, N < y → l ≤ y → y ≤ l ^ 2 →
    ∃ p : ℕ, p.Prime ∧ 12 * y * (Nat.log 2 (2*y) + 1) ^ 2 < l * p ∧
      ∃ j ∈ Icc 1 l, p ∣ y + j

def H3 : Prop :=
  ∃ K : ℕ, ∀ x k l : ℕ, K < k → 3 < l → l < k →
    let P := ∏ i ∈ Icc 1 k, (x + i)
    let t := Nat.findGreatest (fun n => (2*n+l)^l ≤ 2^l * P) P
    l^2 < t → x + k ≤ t → k - l ≤ 2 * Nat.log 2 (t + l) + 1 →
    ∃ j ∈ Icc 1 l, ¬ (t + j ∣ P)

lemma binomial_form (x k : ℕ) :
    (∏ i ∈ Icc 1 k, (x + i)) = k.factorial * (x+k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega : 1 ≤ k + 1), ih, Nat.ascFactorial_succ]
    ring

theorem binary_bound : H1 := by
  intro k l y hl hd
  rw [binomial_form] at hd
  have hc := Nat.choose_pos (by omega : l ≤ y + l)
  have hf := Nat.factorization_le_factorization_of_dvd_right (a := 2) hd
    (Nat.factorial_ne_zero _) (Nat.mul_ne_zero (Nat.factorial_ne_zero _) hc.ne')
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) hc.ne', Finsupp.add_apply] at hf
  have hg : (k-l).factorial * l.factorial ∣ k.factorial := by
    refine ⟨k.choose l, ?_⟩
    rw [← Nat.choose_mul_factorial_mul_factorial hl]
    ring
  have hh := Nat.factorization_le_factorization_of_dvd_right (a := 2) hg
    (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply] at hh
  have hb : ((y+l).choose l).factorization 2 ≤ Nat.log 2 (y+l) :=
    Nat.factorization_choose_le_log
  have hdv : (2 * ((k-l)/2)).factorial ∣ (k-l).factorial :=
    Nat.factorial_dvd_factorial (by omega)
  have he := Nat.factorization_le_factorization_of_dvd_right (a := 2) hdv
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [Nat.factorization_factorial_mul Nat.prime_two] at he
  omega

lemma reflection (x k : ℕ) :
    (2 ^ k * ∏ i ∈ Icc 1 k, (x+i)) ^ 2 =
      ∏ i ∈ Icc 1 k, (2*(x+i)) * (2*(x+(k+1-i))) := by
  have h : (∏ i ∈ Icc 1 k, 2*(x+i)) = ∏ i ∈ Icc 1 k, 2*(x+(k+1-i)) := by
    refine prod_bij' (fun i _ => k+1-i) (fun i _ => k+1-i) ?_ ?_ ?_ ?_ ?_ <;>
      intro i hi <;> simp only [mem_Icc] at * <;> omega
  rw [prod_mul_distrib, ← h, sq, prod_mul_distrib]
  simp

lemma upper_mean (x k : ℕ) :
    2 ^ k * (∏ i ∈ Icc 1 k, (x+i)) ≤ (2*x+k+1) ^ k := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
  rw [reflection, ← pow_mul, mul_comm k, pow_mul]
  calc
    _ ≤ ∏ _i ∈ Icc 1 k, (2*x+k+1)^2 := by
      apply prod_le_prod'
      intro i hi
      have hi' := mem_Icc.mp hi
      have ht := four_mul_le_sq_add (x+i) (x+(k+1-i))
      rw [show x+i+(x+(k+1-i)) = 2*x+k+1 by omega] at ht
      nlinarith only [ht]
    _ = _ := by simp

lemma lower_mean (y l : ℕ) (hy : l^2 < y) :
    (2*y+l) ^ l ≤ 2 ^ l * (∏ i ∈ Icc 1 l, (y+i)) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
  rw [reflection, ← pow_mul, mul_comm l, pow_mul]
  calc
    _ = ∏ _i ∈ Icc 1 l, (2*y+l)^2 := by simp
    _ ≤ _ := by
      apply prod_le_prod'
      intro i hi
      have hi' := mem_Icc.mp hi
      have he : l+1-i + i = l+1 := by omega
      nlinarith [congrArg (fun z : ℕ => y*z) he]

lemma double_power (a d q : ℕ) (ha : 0 < a) (hq : a ≤ q * d) :
    2 * a ^ q ≤ (a+d) ^ q := by
  have aux (n : ℕ) : (a + n*d) * a^n ≤ a * (a+d)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc
        _ = ((a+(n+1)*d) * a) * a^n := by ring
        _ ≤ ((a+n*d) * (a+d)) * a^n := Nat.mul_le_mul_right _ (by nlinarith [Nat.zero_le (n*d*d)])
        _ = ((a+n*d) * a^n) * (a+d) := by ring
        _ ≤ _ := by rw [← mul_assoc a]; exact Nat.mul_le_mul_right _ ih
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    _ = (a+a) * a^q := by ring
    _ ≤ (a+q*d) * a^q := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := aux q

/-- A discrete growth estimate. Every q = ⌊b/(b-a)⌋ powers gain at least
a factor of two, so fewer than (k-l)(1+log₂ b) such groups fit. -/
lemma growth (a b l k : ℕ) (ha : 0 < a) (hab : a < b) (hlk : l < k)
    (hpow : b^l ≤ a^k) :
    l * (b-a) ≤ b * ((Nat.log 2 b + 1) * (k-l)) := by
  let q := b / (b-a)
  let t := (Nat.log 2 b + 1) * (k-l)
  have hq : a ≤ q * (b-a) := by
    have hm := Nat.mod_lt b (show 0 < b-a by omega)
    have he := Nat.mod_add_div b (b-a)
    dsimp [q]
    rw [mul_comm]
    omega
  have hd : 2 * a^q ≤ b^q := by
    simpa only [Nat.add_sub_of_le hab.le] using double_power a (b-a) q ha hq
  have ht : a^(k-l) < 2^t := by
    dsimp [t]
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (hab.trans (Nat.lt_pow_succ_log_self (by decide) b)) (by omega)
  have hlt : l < q*t := by
    by_contra! h
    have hp : 2^t * a^(q*t) ≤ b^(q*t) := by
      simpa only [pow_mul, mul_pow] using Nat.pow_le_pow_left hd t
    have hlt' : a^k < b^l := by
      calc
        _ = a^(k-l) * (a^(q*t) * a^(l-q*t)) := by
          rw [← pow_add, Nat.add_sub_of_le h, ← pow_add, Nat.sub_add_cancel hlk.le]
        _ < 2^t * (a^(q*t) * a^(l-q*t)) := Nat.mul_lt_mul_of_pos_right ht (by positivity)
        _ = (2^t * a^(q*t)) * a^(l-q*t) := by ring
        _ ≤ b^(q*t) * b^(l-q*t) := Nat.mul_le_mul hp (Nat.pow_le_pow_left hab.le _)
        _ = b^l := by rw [← pow_add, Nat.add_sub_of_le h]
    exact (not_lt_of_ge hpow) hlt'
  calc
    _ ≤ q*t * (b-a) := Nat.mul_le_mul_right _ hlt.le
    _ = (q*(b-a))*t := by ring
    _ ≤ b*t := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)

lemma block_lower (y l : ℕ) :
    (y+1)^l ≤ ∏ j ∈ Icc 1 l, (y+j) := by
  calc
    _ = ∏ _j ∈ Icc 1 l, (y+1) := by simp
    _ ≤ _ := prod_le_prod' fun j hj => Nat.add_le_add_left (mem_Icc.mp hj).1 y

lemma span (x k y l : ℕ) (hl : 3 < l) (hlk : l < k) (hxy : x + k ≤ y)
    (hgap : k-l ≤ 2 * Nat.log 2 (y+l) + 1)
    (he : ∏ i ∈ Icc 1 k, (x+i) = ∏ j ∈ Icc 1 l, (y+j)) :
    l * (y+l-x) ≤ 12 * y * (Nat.log 2 (2*y) + 1) ^ 2 := by
  have hp : (2*y)^l ≤ (2*x+k+1)^k := by
    apply le_trans _ (upper_mean x k)
    rw [mul_pow, he]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hlk.le)
      ((Nat.pow_le_pow_left (by omega : y ≤ y+1) l).trans (block_lower y l))
  have hg := growth (2*x+k+1) (2*y) l k (by omega) (by omega) hlk hp
  have hm := Nat.log_mono_right (b := 2) (show y+l ≤ 2*y by omega)
  calc
    _ ≤ l * (3 * (2*y-(2*x+k+1))) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * (l * (2*y-(2*x+k+1))) := by ring
    _ ≤ 3 * (2*y * ((Nat.log 2 (2*y)+1) * (k-l))) := Nat.mul_le_mul_left _ hg
    _ ≤ 3 * (2*y * ((Nat.log 2 (2*y)+1) * (2 * (Nat.log 2 (2*y)+1)))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
    _ = _ := by ring

lemma locate (y l : ℕ) (hl : 3 < l) (hy : l^2 < y) :
    let P := ∏ j ∈ Icc 1 l, (y+j)
    Nat.findGreatest (fun n => (2*n+l)^l ≤ 2^l * P) P = y := by
  have hp : y ≤ ∏ j ∈ Icc 1 l, (y+j) := by
    calc
      _ ≤ (y+1)^1 := by simp
      _ ≤ (y+1)^l := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ _ := block_lower y l
  refine Nat.findGreatest_eq_iff.mpr ⟨hp, fun _ => lower_mean y l hy, ?_⟩
  intro n hn _
  exact not_le_of_gt ((upper_mean y l).trans_lt
    (Nat.pow_lt_pow_left (by omega : 2*y+l+1 < 2*n+l) (by omega)))

theorem main : H1 → H2 → H3 → OMA.R_Erdos388_erdos_388_R1.H2 := by
  intro binary primes sieve
  obtain ⟨N, hN⟩ := primes
  obtain ⟨K, hK⟩ := sieve
  refine ⟨max N K, ?_⟩
  intro x k y l hk hl hxy he
  have hlk : l < k := by
    by_contra! h
    have ht : (∏ i ∈ Icc 1 k, (x+i)) < (y+1)^l := by
      calc
        _ ≤ ∏ _i ∈ Icc 1 k, y := prod_le_prod' fun i hi => by
          have := (mem_Icc.mp hi).2
          omega
        _ = y^k := by simp
        _ < (y+1)^k := Nat.pow_lt_pow_left (by omega) (by omega)
        _ ≤ _ := Nat.pow_le_pow_right (by omega) h
    exact (ht.trans_le (block_lower y l)).ne he
  have hgap := binary k l y hlk.le (by
    rw [← he, binomial_form]
    exact dvd_mul_right _ _)
  suffices h : k ≤ max N K from ⟨h, hlk.le.trans h⟩
  by_contra! hlarge
  have hNk : N < k := lt_of_le_of_lt (le_max_left _ _) hlarge
  have hKk : K < k := lt_of_le_of_lt (le_max_right _ _) hlarge
  rcases le_or_gt y (l^2) with hy | hy
  · obtain ⟨p, hp, hbig, j, hj, hdj⟩ := hN y l (by omega) (by omega) hy
    have hd : p ∣ ∏ i ∈ Icc 1 k, (x+i) := by
      rw [he]
      exact hdj.trans (dvd_prod_of_mem (fun i => y+i) hj)
    obtain ⟨i, hi, hdi⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have hij := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    have hdiff : p ≤ y+j-(x+i) :=
      Nat.le_of_dvd (by omega) (Nat.dvd_sub hdj hdi)
    have hsmall := span x k y l hl hlk hxy hgap he
    exact (not_lt_of_ge ((Nat.mul_le_mul_left l (show p ≤ y+l-x by omega)).trans hsmall)) hbig
  · have hs := hK x k l hKk hl hlk
    dsimp only at hs
    rw [he, locate y l hl hy] at hs
    obtain ⟨j, hj, hbad⟩ := hs hy hxy hgap
    exact hbad (dvd_prod_of_mem (fun i => y+i) hj)

end OMA.R_Erdos388_erdos_388_R1_H2_R3
