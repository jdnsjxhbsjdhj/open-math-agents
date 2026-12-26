import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS
import Mathlib

/-
# A half-interval discrepancy criterion for the arithmetic theta sum
Author: Ethan
Credit: @Ethant35

Write p = qa + r for each odd a from 3 to p - 1. The rows with a ≤ q
contribute at least the sum B of q + 1 - r. In the other rows count j with
0 < 2j < r for which aj modulo 2r falls in the upper half of the interval.
If there are N such j, the row is q + r - 1 - 4N, with an extra loss of two
precisely when r is even and a is 3 modulo 4.

The two estimates split the short-row contribution B equally between the
odd and even remainders in the remaining rows. Each side must then retain
one unit. The row with a = 1 contributes p - 1. The even-remainder bound
is sharp at p = 29, where B = 10 and those long rows sum to -4. At p = 179
the two long sums are 14 and -62, so demanding nonnegativity of their sum
would be too strong. Neither estimate uses S or an asymptotic threshold.

An integer search tested both inequalities for all primes from 7 through
120000. The search is evidence only. Both estimates remain open.

The target is Conjecture 4.1 of arXiv:2501.03234v1. For the reflection of
the summation interval see also S. Fraser, An asymptotic formula for the
theta-function sum S(p), Lemma 2.1. The Euclidean row recurrence is taken
from the merged reduction credited below.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_1_R2

open Finset Arxiv.«2501.03234»

/-- Odd remainders have no central term. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    let A := (Ico 3 p).filter Odd
    let B := ∑ a ∈ A.filter (fun a => a ≤ p / a),
      (((p / a : ℕ) : ℤ) + 1 - (p % a : ℕ))
    let L := A.filter (fun a => p / a < a)
    let hits := fun a : ℕ =>
      ((Ico 1 ((p % a + 1) / 2)).filter fun j =>
        p % a ≤ a * j % (2 * (p % a))).card
    2 ≤ B + 2 * ∑ a ∈ L.filter (fun a => Odd (p % a)),
      (((p / a : ℕ) : ℤ) + (p % a : ℕ) - 1 - 4 * hits a)

/-- Even remainders have one unpaired term, determined by a modulo four. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p →
    let A := (Ico 3 p).filter Odd
    let B := ∑ a ∈ A.filter (fun a => a ≤ p / a),
      (((p / a : ℕ) : ℤ) + 1 - (p % a : ℕ))
    let L := A.filter (fun a => p / a < a)
    let hits := fun a : ℕ =>
      ((Ico 1 ((p % a + 1) / 2)).filter fun j =>
        p % a ≤ a * j % (2 * (p % a))).card
    2 ≤ B + 2 * ∑ a ∈ L.filter (fun a => ¬ Odd (p % a)),
      (((p / a : ℕ) : ℤ) + (p % a : ℕ) - 1 - 4 * hits a -
        (if a % 4 = 3 then 2 else 0))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/reductions/Arxiv.2501.03234.conjecture_4_1.R1.H2.R1.lean#L12-L163 (via LTS Wiki)
-- Adapted from @connoranderson and @ordinarybob.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7719b52a0416e027e2cf85419c2bbb28e067aada/reductions/Arxiv.2501.03234.conjecture_4_2.R1.H2.R3.lean (via LTS Wiki)
-- Credit: @thehalvo, with the Euclid step credited there to @sebastianbachmaier, PR 6138.
lemma neg_one_pow_eq (n : ℕ) : (-1 : ℤ) ^ n = 1 + 2 * ∑ m ∈ Ico 1 (n + 1), (-1 : ℤ) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), pow_succ]
    linear_combination ih

lemma card_filter_eq (p a m : ℕ) (hp : 0 < p) (ha : 0 < a) (hm1 : 1 ≤ m) (hma : m < a) :
    (((Ico 1 p).filter (fun j => m * p ≤ a * j)).card : ℤ) = ((p : ℤ) - 1) - ((m * p - 1) / a : ℕ) := by
  have hmp : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : (m * p - 1) / a < p := by
    rw [Nat.div_lt_iff_lt_mul ha]
    have : m * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a - 1) * p + p = p * a := by
      cases a with
      | zero => omega
      | succ a => simp only [Nat.add_sub_cancel]; ring
    omega
  have hf : (Ico 1 p).filter (fun j => m * p ≤ a * j) = Ico ((m * p - 1) / a + 1) p := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      have : (m * p - 1) / a < j := by
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a]; omega
      omega
    · rintro ⟨h1, h2⟩
      have : (m * p - 1) / a < j := by omega
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a] at this
      exact ⟨⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩, by omega⟩
  rw [hf, Nat.card_Ico]
  push_cast [Nat.cast_sub (show (m * p - 1) / a + 1 ≤ p by omega)]
  ring

lemma inner_eq (p a : ℕ) (hp : 0 < p) (ha : 0 < a) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ((p : ℤ) - 1) * (-1) ^ (a - 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  have step : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      1 + 2 * ∑ m ∈ Ico 1 a, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlt : a * j / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp]; exact Nat.mul_lt_mul_of_pos_left hj.2 ha
    have hs : (Ico 1 a).filter (fun m => m * p ≤ a * j) = Ico 1 (a * j / p + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      have hle : m ≤ a * j / p ↔ m * p ≤ a * j := Nat.le_div_iff_mul_le hp
      omega
    rw [neg_one_pow_eq, ← Finset.sum_filter, hs]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ m ∈ Ico 1 a, ∑ j ∈ Ico 1 p, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) =
      (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) := by
    intro m hm
    simp only [mem_Ico] at hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_eq p a m hp ha hm.1 hm.2]
    ring
  rw [Finset.sum_congr rfl step2]
  have h1 := neg_one_pow_eq (a - 1)
  rw [Nat.sub_add_cancel ha] at h1
  rw [h1]
  have e3 : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) =
      ((p : ℤ) - 1) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m -
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring

lemma alt_lin (a : ℕ) :
    2 * ((a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m) = 1 - (-1) ^ a := by
  induction a with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    rw [Finset.sum_Ico_succ_top (by omega)]
    simp only [pow_succ] at ih ⊢
    push_cast
    linear_combination ih

/-- One Euclid step. -/
lemma F_step (a b : ℕ) (ha : 0 < a) (hb : 1 ≤ b % a) :
    ∑ j ∈ Ico 1 b, (-1 : ℤ) ^ (a * j / b) =
      (if Odd a then ((b / a : ℕ) : ℤ) else 0) + ∑ j ∈ Ico 1 (b % a), (-1 : ℤ) ^ (a * j / (b % a)) := by
  have hb0 : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hb
    · exact h
  rw [inner_eq b a hb0 ha, inner_eq (b % a) a (by omega) ha]
  have hsplit : ∀ m ∈ Ico 1 a, (((m * b - 1) / a : ℕ) : ℤ) = m * ((b / a : ℕ) : ℤ) + ((m * (b % a) - 1) / a : ℕ) := by
    intro m hm
    simp only [mem_Ico] at hm
    have hbd := Nat.div_add_mod b a
    have hmr : 0 < m * (b % a) := Nat.mul_pos (by omega) (by omega)
    have h1 : m * b = a * (m * (b / a)) + m * (b % a) := by
      conv_lhs => rw [← hbd]
      ring
    have h2 : m * b - 1 = (m * (b % a) - 1) + a * (m * (b / a)) := by omega
    rw [h2, Nat.add_mul_div_left _ _ ha]
    push_cast; ring
  rw [Finset.sum_congr rfl (fun m hm => by rw [hsplit m hm])]
  have hsum : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m : ℤ) * ((b / a : ℕ) : ℤ) + ((m * (b % a) - 1) / a : ℕ)) =
      ((b / a : ℕ) : ℤ) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m +
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * (b % a) - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _; ring
  rw [hsum]
  have hal := alt_lin a
  have hbd : (b : ℤ) = a * ((b / a : ℕ) : ℤ) + ((b % a : ℕ) : ℤ) := by exact_mod_cast (Nat.div_add_mod b a).symm
  have hpow : (-1 : ℤ) ^ (a - 1) = (-1) ^ (a + 1) := by
    rw [show a + 1 = (a - 1) + 2 by omega, pow_add]; simp
  rw [hpow]
  split_ifs with hodd
  · have : (-1 : ℤ) ^ a = -1 := hodd.neg_one_pow
    rw [this] at hal
    have hal' : (a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m = 1 := by linarith
    rw [hbd]
    linear_combination ((b / a : ℕ) : ℤ) * hal'
  · have : (-1 : ℤ) ^ a = 1 := (Nat.not_odd_iff_even.mp hodd).neg_one_pow
    rw [this] at hal
    have hal' : (a : ℤ) * (-1) ^ (a + 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * m = 0 := by linarith
    rw [hbd]
    linear_combination ((b / a : ℕ) : ℤ) * hal'

lemma F_one (p : ℕ) (hp : 0 < p) : ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (1 * j / p) = (p : ℤ) - 1 := by
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun j hj => by
    simp only [mem_Ico] at hj
    rw [one_mul, Nat.div_eq_of_lt hj.2, pow_zero])]
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega)]
  simp

lemma coprime_mod (p a : ℕ) (hp : p.Prime) (ha : 2 ≤ a) (hap : a < p) :
    Nat.Coprime a (p % a) ∧ 1 ≤ p % a := by
  have hcop : Nat.Coprime a p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  refine ⟨?_, ?_⟩
  · show Nat.gcd a (p % a) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec]
    exact hcop
  · by_contra h
    have h0 : p % a = 0 := by omega
    have hd : a ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd a hd with h1 | h1 <;> omega

/-- Reflecting a nonintegral quotient changes its floor by one. -/
lemma mirror {a r j : ℕ} (hc : a.Coprime r) (hj : j ∈ Ico 1 r) :
    a * j / r + a * (r - j) / r + 1 = a := by
  obtain ⟨hj₀, hj₁⟩ := mem_Ico.mp hj
  have hr : 0 < r := by omega
  have pos : 0 < a * j % r := by
    apply Nat.pos_of_ne_zero
    intro h
    have hdiv := hc.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero h)
    exact hj₁.not_ge (Nat.le_of_dvd hj₀ hdiv)
  have h₁ := Nat.div_add_mod (a*j) r
  have h₂ := Nat.div_add_mod (a*(r-j)) r
  have h₃ := Nat.mod_lt (a*j) hr
  have h₄ := Nat.mod_lt (a*(r-j)) hr
  have eq : r * (a*j/r + a*(r-j)/r) + (a*j%r + a*(r-j)%r) = r*a := by
    rw [mul_add, add_add_add_comm, h₁, h₂, ← mul_add, Nat.add_sub_of_le hj₁.le, mul_comm]
  have low : a*j/r + a*(r-j)/r < a := (Nat.mul_lt_mul_left hr).mp (by omega)
  have high : a < a*j/r + a*(r-j)/r + 2 :=
    (Nat.mul_lt_mul_left hr).mp (by rw [mul_add r _ 2]; omega)
  omega

lemma reflect_sum (r : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Ico 1 r, f j = ∑ j ∈ Ico 1 r, f (r-j) := by
  symm
  apply sum_bij' (fun j _ => r-j) (fun j _ => r-j)
  all_goals intro j hj; simp only [mem_Ico] at hj ⊢
  all_goals first | rfl | omega

lemma prime_coprime {p a : ℕ} (hp : p.Prime) (ha : a ∈ Ico 1 p) : a.Coprime p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  obtain ⟨lo, hi⟩ := mem_Ico.mp ha
  exact fun h => hi.not_ge (Nat.le_of_dvd lo h)

lemma even_cancel {p a : ℕ} (hp : p.Prime) (ha : a ∈ Ico 1 p) (even : ¬ Odd a) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p) = 0 := by
  let f := fun j : ℕ => (-1 : ℤ) ^ (a*j/p)
  have neg (j : ℕ) (hj : j ∈ Ico 1 p) : f (p-j) = -f j := by
    have e := mirror (prime_coprime hp ha) hj
    have prod : f j * f (p-j) * (-1) = 1 := by
      unfold f
      rw [← pow_add, ← pow_succ, e, (Nat.not_odd_iff_even.mp even).neg_one_pow]
    unfold f at *
    rcases neg_one_pow_eq_or ℤ (a*j/p) with h | h <;> rw [h] at prod ⊢ <;> linarith
  have eq := reflect_sum p f
  rw [sum_congr rfl neg, sum_neg_distrib] at eq
  change ∑ j ∈ Ico 1 p, f j = 0
  omega

/-- The row a = 1 supplies p - 1. Even rows cancel under reflection. -/
lemma odd_rows {p : ℕ} (hp : p.Prime) (big : 5 < p) :
    S p = (p : ℤ) - 1 +
      ∑ a ∈ (Ico 3 p).filter Odd, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p) := by
  let F (a : ℕ) := ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p)
  have row (a : ℕ) (ha : a ∈ Ico 1 p) : S' (p-a) p = F a := by
    unfold S' F
    refine sum_congr rfl fun j hj => ?_
    have m := mirror (prime_coprime hp hj) ha
    rw [mul_comm j a, mul_comm j (p-a)] at m
    rw [← Nat.cast_mul, Nat.floor_div_eq_div,
      show j+1+(p-a)*j/p = a*j/p + 2*((p-a)*j/p+1) by omega,
      pow_add, pow_mul]
    norm_num
  have restrict : ∑ a ∈ Ico 1 p, F a = ∑ a ∈ (Ico 1 p).filter Odd, F a := by
    rw [sum_filter]
    apply sum_congr rfl
    intro a ha
    split
    · rfl
    · rename_i h
      exact even_cancel hp ha h
  have seteq : (Ico 1 p).filter Odd = insert 1 ((Ico 3 p).filter Odd) := by
    ext a
    simp only [mem_filter, mem_Ico, mem_insert, Nat.odd_iff]
    omega
  unfold S
  rw [reflect_sum p (fun h => S' h p), sum_congr rfl row, restrict, seteq,
      sum_insert (by simp)]
  exact congrArg (fun x : ℤ => x + ∑ a ∈ (Ico 3 p).filter Odd, F a) (F_one p hp.pos)

/-- Pair reflected indices, separating off the midpoint when it exists. -/
lemma half_sum {r : ℕ} (hr : 1 ≤ r) (f : ℕ → ℤ)
    (sym : ∀ j ∈ Ico 1 r, f (r-j) = f j) :
    ∑ j ∈ Ico 1 r, f j =
      2 * ∑ j ∈ Ico 1 ((r+1)/2), f j + (if Odd r then 0 else f (r/2)) := by
  have reflect : ∑ j ∈ Ico ((r+1)/2) r, f j = ∑ j ∈ Ico 1 (r/2+1), f j := by
    apply sum_bij' (fun j _ => r-j) (fun j _ => r-j)
    all_goals intro j hj; simp only [mem_Ico] at hj ⊢
    all_goals first | omega | exact (sym j (mem_Ico.mpr (by omega))).symm
  rw [← sum_Ico_consecutive f (show 1 ≤ (r+1)/2 by omega) (by omega), reflect]
  split
  · rename_i ho
    rw [Nat.odd_iff] at ho
    rw [show (r+1)/2 = r/2+1 by omega]
    ring
  · rename_i he
    rw [Nat.odd_iff] at he
    rw [show (r+1)/2 = r/2 by omega, sum_Ico_succ_top (by omega)]
    ring

lemma mod_sign (x r : ℕ) (hr : 0 < r) :
    (-1 : ℤ) ^ (x/r) = 1 - 2 * (if r ≤ x % (2*r) then 1 else 0) := by
  have le : r ≤ x % (2*r) ↔ Odd (x/r) := by
    have eq := Nat.mod_mul_left_div_self x r 2
    have t := Nat.le_div_iff_mul_le hr (x := 1) (y := x % (2*r))
    rw [Nat.odd_iff]
    omega
  simp only [le]
  split
  · rename_i h
    rw [h.neg_one_pow]
    norm_num
  · rename_i h
    rw [(Nat.not_odd_iff_even.mp h).neg_one_pow]
    norm_num

lemma residual {a r : ℕ} (hr : 1 ≤ r) (hc : a.Coprime r) (ha : Odd a) :
    ∑ j ∈ Ico 1 r, (-1 : ℤ) ^ (a*j/r) =
      (r : ℤ) - 1 - 4 * ((Ico 1 ((r+1)/2)).filter
        (fun j => r ≤ a*j % (2*r))).card - (if ¬ Odd r ∧ a%4 = 3 then 2 else 0) := by
  let f := fun j : ℕ => (-1 : ℤ) ^ (a*j/r)
  have sym (j : ℕ) (hj : j ∈ Ico 1 r) : f (r-j) = f j := by
    have prod : f j * f (r-j) * (-1) = -1 := by
      unfold f
      rw [← pow_add, ← pow_succ, mirror hc hj, ha.neg_one_pow]
    unfold f at *
    rcases neg_one_pow_eq_or ℤ (a*j/r) with h | h <;> rw [h] at prod ⊢ <;> linarith
  have left : ∑ j ∈ Ico 1 ((r+1)/2), f j =
      (((r+1)/2 : ℕ) : ℤ) - 1 - 2 * ((Ico 1 ((r+1)/2)).filter
        (fun j => r ≤ a*j % (2*r))).card := by
    unfold f
    simp_rw [fun j : ℕ => mod_sign (a*j) r hr]
    rw [sum_sub_distrib, ← Finset.mul_sum, sum_boole, sum_const, nsmul_eq_mul,
      Nat.card_Ico, Nat.cast_sub (by omega)]
    simp
  change ∑ j ∈ Ico 1 r, f j = _
  rw [half_sum hr f sym, left]
  by_cases ho : Odd r
  · rw [if_pos ho, if_neg (by simp [ho])]
    rw [Nat.odd_iff] at ho
    omega
  · rw [if_neg ho]
    have he := Nat.not_odd_iff_even.mp ho
    have mid : a * (r/2) / r = a/2 := by
      obtain ⟨t, ht⟩ := he
      rw [show r = 2*t by omega, show 2*t/2 = t by omega]
      exact Nat.mul_div_mul_right a 2 (by omega)
    unfold f
    simp only [mid, ho, not_false_eq_true, true_and]
    have hre := Nat.even_iff.mp he
    have hao := Nat.odd_iff.mp ha
    by_cases ht : a%4 = 3
    · rw [(show Odd (a/2) by rw [Nat.odd_iff]; omega).neg_one_pow, if_pos ht]
      omega
    · rw [(show Even (a/2) by rw [Nat.even_iff]; omega).neg_one_pow, if_neg ht]
      omega

/-- In particular every remainder being counted is strictly below p / 2.
An odd remainder has an even quotient, so it is strictly below p / 3. -/
lemma smaller_remainder {p a : ℕ} (ho : Odd p) (ha : Odd a) (lt : a < p) :
    2 * (p % a) < p ∧ (Odd (p % a) → 3 * (p % a) < p) := by
  have h₁ := Nat.odd_iff.mp ha
  have pos : 0 < a := by omega
  have q : 1 ≤ p / a := by rw [Nat.le_div_iff_mul_le pos]; omega
  have r := Nat.mod_lt p pos
  have eq := Nat.div_add_mod p a
  have low := Nat.mul_le_mul_left a q
  constructor
  · omega
  intro h
  have nq : p / a ≠ 1 := by
    intro bad
    rw [bad, mul_one] at eq
    rw [Nat.odd_iff] at h ho
    omega
  have high := Nat.mul_le_mul_left a (show 2 ≤ p/a by omega)
  omega

/-- A direct lower bound from the quotient alone, without estimating any
oscillating sums or using a uniform asymptotic constant. -/
lemma row_lower {p a : ℕ} (hp : p.Prime) (ha : Odd a) (lo : 3 ≤ a) (hi : a < p) :
    ((p / a : ℕ) : ℤ) + 1 - (p % a : ℕ) ≤
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p) := by
  have hr := (coprime_mod p a hp (by omega) hi).2
  rw [F_step a p (by omega) hr, if_pos ha]
  have low : (∑ _ ∈ Ico 1 (p%a), (-1 : ℤ)) ≤
      ∑ j ∈ Ico 1 (p%a), (-1 : ℤ) ^ (a*j/(p%a)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    rcases neg_one_pow_eq_or ℤ (a*j/(p%a)) with h | h <;> omega
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub hr] at low
  push_cast at low
  omega

/-- Even the a = 3 term of B already supplies a linear lower bound. -/
lemma short_mass {p : ℕ} (big : 9 ≤ p) :
    (p : ℤ) ≤ 3 * (∑ a ∈ ((Ico 3 p).filter Odd).filter (fun a => a ≤ p/a),
      (((p/a : ℕ) : ℤ) + 1 - (p%a : ℕ))) + 5 := by
  let A := ((Ico 3 p).filter Odd).filter (fun a => a ≤ p/a)
  have h3 : 3 ∈ A := by
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, ⟨1, rfl⟩⟩,
      (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr big⟩
  let v (a : ℕ) : ℤ := ((p/a : ℕ) : ℤ) + 1 - (p%a : ℕ)
  have nn (a : ℕ) (ha : a ∈ A) : 0 ≤ v a := by
    simp only [A, mem_filter, mem_Ico] at ha
    have := Nat.mod_lt p (show 0 < a by omega)
    unfold v
    omega
  have le : v 3 ≤ ∑ a ∈ A, v a := single_le_sum nn h3
  change (p : ℤ) ≤ 3 * (∑ a ∈ A, v a) + 5
  have h3val : (p : ℤ) ≤ 3 * v 3 + 5 := by unfold v; omega
  omega

theorem main : H1 → H2 → type_of% @Arxiv.«2501.03234».conjecture_4_1 := by
  intro h₁ h₂ p hp _ big
  let A := (Ico 3 p).filter Odd
  let E := A.filter (fun a => a ≤ p/a)
  let L := A.filter (fun a => p/a < a)
  let O := L.filter (fun a => Odd (p%a))
  let T := L.filter (fun a => ¬ Odd (p%a))
  let B := ∑ a ∈ E, (((p/a : ℕ) : ℤ) + 1 - (p%a : ℕ))
  let hits (a : ℕ) := ((Ico 1 ((p%a+1)/2)).filter fun j => p%a ≤ a*j % (2*(p%a))).card
  let F (a : ℕ) := ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a*j/p)
  let G (a : ℕ) := ((p/a : ℕ) : ℤ) + (p%a : ℕ) - 1 - 4 * hits a
  have head : B ≤ ∑ a ∈ E, F a := by
    apply sum_le_sum
    intro a ha
    obtain ⟨hA, _⟩ := mem_filter.mp ha
    obtain ⟨hb, ho⟩ := mem_filter.mp hA
    exact row_lower hp ho (mem_Ico.mp hb).1 (mem_Ico.mp hb).2
  have eq (a : ℕ) (ha : a ∈ L) :
      F a = G a - (if ¬ Odd (p%a) ∧ a%4 = 3 then 2 else 0) := by
    obtain ⟨hA, _⟩ := mem_filter.mp ha
    obtain ⟨hb, ho⟩ := mem_filter.mp hA
    obtain ⟨lo, hi⟩ := mem_Ico.mp hb
    obtain ⟨hc, hr⟩ := coprime_mod p a hp (by omega) hi
    unfold F G hits
    rw [F_step a p (by omega) hr, if_pos ho, residual hr hc ho]
    ring
  have odd : 2 ≤ B + 2 * ∑ a ∈ O, F a := by
    have hoe : ∑ a ∈ O, F a = ∑ a ∈ O, G a := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨hl, hr⟩ := mem_filter.mp ha
      rw [eq a hl, if_neg (fun e => e.1 hr), sub_zero]
    rw [hoe]
    exact h₁ p hp big
  have even : 2 ≤ B + 2 * ∑ a ∈ T, F a := by
    have hee : ∑ a ∈ T, F a = ∑ a ∈ T, (G a - if a%4 = 3 then 2 else 0) := by
      apply sum_congr rfl
      intro a ha
      obtain ⟨hl, hr⟩ := mem_filter.mp ha
      simp only [eq a hl, hr, not_false_eq_true, true_and]
    rw [hee]
    exact h₂ p hp big
  have split : (∑ a ∈ E, F a) + (∑ a ∈ L, F a) = ∑ a ∈ A, F a := by
    simpa only [not_le] using sum_filter_add_sum_filter_not A (fun a => a ≤ p/a) F
  have parts : (∑ a ∈ O, F a) + (∑ a ∈ T, F a) = ∑ a ∈ L, F a :=
    sum_filter_add_sum_filter_not L (fun a => Odd (p%a)) F
  rw [odd_rows hp big]
  change (p : ℤ) < (p : ℤ) - 1 + ∑ a ∈ A, F a
  omega

end OMA.R_Arxiv_2501_03234_conjecture_4_1_R2
