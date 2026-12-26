import OMAReductions.R_oeis_a067182_R1_H2_R1_H2_R1

-- Credit: @StarrySky123123
-- Credit: @thatoneguy006 (suffix and peeling lemmas from R1)
-- Source: https://oeis.org/A067182
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dcb1630b43f967be659e5d3fef12f8a9bd9820f4/reductions/oeis-a067182.R1.lean

/-!
# The Fibonacci digit-sum maximum through index 90299

Credit: @StarrySky123123.
The conjecture is M. F. Hasler's 2016 comment on OEIS A067182.
In this entire finite interval the maximum excess is 92, attained only
at 2619. The supplied suffix and quotient restrictions are unnecessary
for the finite comparison.

Pack the decimal digits into radix B = 2^18. To add two packed numbers
we bias each digit by B - 10. This propagates the decimal carries. Each
digit without a carry out then has its high bit set, so a single mask
identifies exactly the digits whose bias must be removed. Reduction
modulo B - 1 gives the digit sum exactly for the certified lengths.

Each block is seeded by fast Fibonacci doubling and a divide-and-conquer
change of radix. The kernel checks the length bound and all comparisons.
The suffix lemmas come from @thatoneguy006 in the merged first reduction.
-/

namespace FibDecimal
open OMA.S_oeis_a067182

private def code (m : ℕ) : ℕ := Nat.ofDigits 262144 (Nat.digits 10 m)

private def enc : ℕ → ℕ → ℕ
  | 0, m => m
  | d+1, m =>
    let e := 2 ^ d
    enc d (m % 10^e) + 262144^e * enc d (m / 10^e)

private def units (l : ℕ) : ℕ := (262144^l - 1) / 262143

private def addDigits (l x y : ℕ) : ℕ :=
  let t := x + y + units l * 262134
  t - (t / 131072 &&& units l) * 262134

private def checkRows (l : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, n, x, y =>
    (if n = 2619 then decide (x % 262143 = n+92) else decide (x % 262143 < n+92)) &&
      checkRows l k (n+1) y (addDigits l x y)

private def rows (l d n k : ℕ) : Bool :=
  decide (l ≤ 29000 ∧ l ≤ 2^d ∧ Nat.fastFib (n+k+1) < 10^l) &&
    checkRows l k n (enc d (Nat.fastFib n)) (enc d (Nat.fastFib (n+1)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6a00f18b3b0a3bef5dab435e92af5e6357ddcc1/reductions/oeis-a067182.R1.lean (via LTS Wiki)
private theorem peel (x : ℕ) : digitSum x = x % 10 + digitSum (x / 10) := by
  cases x with
  | zero => simp [digitSum]
  | succ x => unfold digitSum; rw [Nat.digits_add_two_add_one 8 x, List.sum_cons]

private theorem code_step (m : ℕ) : code m = m%10 + 262144 * code (m/10) := by
  cases m with
  | zero => simp [code]
  | succ m => unfold code; rw [Nat.digits_add_two_add_one 8 m, Nat.ofDigits_cons]

private theorem split_code (k m : ℕ) :
    code m = code (m % 10^k) + 262144^k * code (m / 10^k) := by
  induction k generalizing m with
  | zero => simp [code, Nat.mod_one]
  | succ k ih =>
    rw [code_step m, code_step (m % 10^(k+1)), pow_succ' 10, pow_succ' 262144,
      Nat.mod_mod_of_dvd m (dvd_mul_right 10 _), Nat.mod_mul_right_div_self,
      ← Nat.div_div_eq_div_mul, ih (m / 10)]
    rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem enc_eq (d m : ℕ) (hm : m < 10^(2^d)) : enc d m = code m := by
  induction d generalizing m with
  | zero =>
    have h : m < 10 := by simpa using hm
    rw [enc, code_step, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    simp [code]
  | succ d ih =>
    rw [pow_succ, Nat.mul_two, pow_add] at hm
    have h₀ : m % 10^(2^d) < 10^(2^d) := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have h₁ : m / 10^(2^d) < 10^(2^d) := (Nat.div_lt_iff_lt_mul (by exact Nat.pow_pos (by decide))).mpr hm
    rw [enc, ih _ h₀, ih _ h₁, ← split_code]

private theorem sum_code {l m : ℕ} (hm : m < 10^l) (hl : l ≤ 29000) :
    digitSum m ≤ 9*l ∧ digitSum m = code m % 262143 := by
  induction l generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this, digitSum, code]
  | succ l ih =>
    have h : m/10 < 10^l := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hm)
    obtain ⟨a,b⟩ := ih h (by omega)
    have small : digitSum (m/10) < 262143 := by omega
    have last : m%10 < 262143 := by omega
    have total : m%10 + digitSum (m/10) < 262143 := by omega
    rw [peel, code_step, Nat.add_mod, Nat.mul_mod, show 262144 % 262143 = 1 by decide,
      one_mul, ← b, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt last, Nat.mod_eq_of_lt total]
    exact ⟨by omega, rfl⟩

private def repunit (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => 1 + (b+1) * repunit b l

private theorem repunit_power (b l : ℕ) : (b+1)^l = 1 + b * repunit b l := by
  induction l with
  | zero => simp [repunit]
  | succ l ih =>
    rw [pow_succ', ih, repunit, Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one,
      ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (b+1) b, Nat.add_comm b 1, Nat.add_assoc]

private theorem units_eq (l : ℕ) : units l = repunit 262143 l := by
  change ((262143 + 1)^l - 1) / 262143 = _
  rw [repunit_power, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]

private theorem units_step (l : ℕ) : units (l+1) = 1 + 262144 * units l := by
  rw [units_eq, units_eq, repunit]

-- Separate the low mask bit from the mask on the remaining digits.
private theorem mask_step (l t : ℕ) :
    t / 131072 &&& units (l+1) =
      t / 131072 % 2 + 262144 * (t / 262144 / 131072 &&& units l) := by
  have r : (t / 131072 &&& units (l+1)) % 262144 =
      t / 131072 % 262144 &&& units (l+1) % 262144 := Nat.and_mod_two_pow (n := 18)
  have q : (t / 131072 &&& units (l+1)) / 262144 =
      t / 131072 / 262144 &&& units (l+1) / 262144 := Nat.and_div_two_pow (n := 18)
  have u := units_step l
  rw [show units (l+1) % 262144 = 1 by omega, Nat.and_one_is_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 262144)] at r
  rw [show units (l+1) / 262144 = units l by omega,
      Nat.div_div_eq_div_mul, Nat.mul_comm 131072, ← Nat.div_div_eq_div_mul] at q
  rw [← r, ← q, Nat.mod_add_div]

-- Induct on the number of digits and keep the incoming decimal carry explicit.
private theorem carry_step (l x y c : ℕ) (hc : c ≤ 1) (h : x+y+c < 10^l) :
    let t := code x + code y + c + units l * 262134
    t - (t / 131072 &&& units l) * 262134 = code (x+y+c) := by
  induction l generalizing x y c with
  | zero =>
    rw [Nat.pow_zero] at h
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    have hz : c = 0 := by omega
    subst x y c
    decide
  | succ l ih =>
    let d := x % 10 + y % 10 + c
    let t := code x + code y + c + units (l+1) * 262134
    let u := code (x/10) + code (y/10) + d/10 + units l * 262134
    have hd : d < 20 := by dsimp [d]; omega
    have hi : x/10 + y/10 + d/10 = (x+y+c)/10 := by dsimp [d]; omega
    have h' : x/10 + y/10 + d/10 < 10^l := by
      rw [hi]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using h)
    have step : u - (u / 131072 &&& units l) * 262134 = code ((x+y+c)/10) := by
      rw [← hi]
      exact ih (x/10) (y/10) (d/10) (by omega) h'
    have ht : t = 262144 * (code (x/10) + code (y/10) + units l * 262134) + d + 262134 := by
      dsimp [t, d]
      rw [code_step x, code_step y, units_step l]
      omega
    have hu : t / 262144 = u := by dsimp [u]; omega
    have hr : t % 262144 = (x+y+c) % 10 + (t / 131072 % 2) * 262134 := by
      have : (x+y+c) % 10 = d % 10 := by dsimp [d]; omega
      rw [this]
      by_cases h₁ : d < 10 <;> omega
    have hle : (u / 131072 &&& units l) * 262134 ≤ u :=
      (Nat.mul_le_mul_right _ Nat.and_le_right).trans (by dsimp [u]; omega)
    change t - (t / 131072 &&& units (l+1)) * 262134 = code (x+y+c)
    rw [mask_step, hu, code_step (x+y+c)]
    omega

private def Good (n : ℕ) : Prop :=
  digitSum (Nat.fib n) ≤ n+92 ∧ (digitSum (Nat.fib n) = n+92 ↔ n = 2619)

-- A verified block controls every Fibonacci index in its half-open interval.
private theorem scan_sound {l n k : ℕ} (hl : l ≤ 29000)
    (hsize : Nat.fib (n+k+1) < 10^l)
    (h : checkRows l k n (code (Nat.fib n)) (code (Nat.fib (n+1))) = true) :
    ∀ i, n ≤ i → i < n+k → Good i := by
  induction k generalizing n with
  | zero => intro i lo hi; omega
  | succ k ih =>
    have bound (j : ℕ) (hj : j ≤ n+(k+1)+1) : Nat.fib j < 10^l :=
      (Nat.fib_mono hj).trans_lt hsize
    rw [checkRows, Bool.and_eq_true] at h
    intro i lo hi
    by_cases e : n = i
    · subst i
      have verdict := h.1
      have hs := (sum_code (bound n (by omega)) hl).2
      unfold Good
      split at verdict <;> rw [decide_eq_true_eq] at verdict <;> omega
    · have hadd : addDigits l (code (Nat.fib n)) (code (Nat.fib (n+1))) = code (Nat.fib (n+2)) := by
        have small := bound (n+2) (by omega)
        rw [Nat.fib_add_two] at small ⊢
        exact carry_step l _ _ 0 (by decide) small
      have step := h.2
      rw [hadd] at step
      exact ih (n := n+1) (bound _ (by omega)) step i (by omega) (by omega)

private theorem rows_sound {l d n k : ℕ} (h : rows l d n k = true) :
    ∀ i, n ≤ i → i < n+k → Good i := by
  rw [rows, Bool.and_eq_true, decide_eq_true_eq, Nat.fastFib_eq, Nat.fastFib_eq, Nat.fastFib_eq] at h
  obtain ⟨⟨hl,hd,hs⟩,check⟩ := h
  have h₀ : Nat.fib n < 10^(2^d) :=
    (Nat.fib_mono (by omega : n ≤ n+k+1)).trans_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) hd))
  have h₁ : Nat.fib (n+1) < 10^(2^d) :=
    (Nat.fib_mono (by omega : n+1 ≤ n+k+1)).trans_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) hd))
  rw [enc_eq _ _ h₀, enc_eq _ _ h₁] at check
  exact scan_sound hl hs check

private theorem join {l m n : ℕ}
    (a : ∀ i, l ≤ i → i < m → Good i)
    (b : ∀ i, m ≤ i → i < n → Good i) : ∀ i, l ≤ i → i < n → Good i := by
  intro i h₁ h₂
  exact (lt_or_ge i m).elim (a i h₁) (fun h => b i h h₂)

-- Exact checks are independent, so the kernel can release each block.
set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block0 : ∀ i, 0 ≤ i → i < 1000 → Good i :=
  rows_sound (l := 221) (d := 8) (n := 0) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block1000 : ∀ i, 1000 ≤ i → i < 2000 → Good i :=
  rows_sound (l := 431) (d := 9) (n := 1000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block2000 : ∀ i, 2000 ≤ i → i < 3000 → Good i :=
  rows_sound (l := 641) (d := 10) (n := 2000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block3000 : ∀ i, 3000 ≤ i → i < 4000 → Good i :=
  rows_sound (l := 851) (d := 10) (n := 3000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block4000 : ∀ i, 4000 ≤ i → i < 5000 → Good i :=
  rows_sound (l := 1061) (d := 11) (n := 4000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block5000 : ∀ i, 5000 ≤ i → i < 6000 → Good i :=
  rows_sound (l := 1271) (d := 11) (n := 5000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block6000 : ∀ i, 6000 ≤ i → i < 7000 → Good i :=
  rows_sound (l := 1481) (d := 11) (n := 6000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block7000 : ∀ i, 7000 ≤ i → i < 8000 → Good i :=
  rows_sound (l := 1691) (d := 11) (n := 7000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block8000 : ∀ i, 8000 ≤ i → i < 9000 → Good i :=
  rows_sound (l := 1901) (d := 11) (n := 8000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block9000 : ∀ i, 9000 ≤ i → i < 10000 → Good i :=
  rows_sound (l := 2111) (d := 12) (n := 9000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block10000 : ∀ i, 10000 ≤ i → i < 11000 → Good i :=
  rows_sound (l := 2321) (d := 12) (n := 10000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block11000 : ∀ i, 11000 ≤ i → i < 12000 → Good i :=
  rows_sound (l := 2531) (d := 12) (n := 11000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block12000 : ∀ i, 12000 ≤ i → i < 13000 → Good i :=
  rows_sound (l := 2741) (d := 12) (n := 12000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block13000 : ∀ i, 13000 ≤ i → i < 14000 → Good i :=
  rows_sound (l := 2951) (d := 12) (n := 13000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block14000 : ∀ i, 14000 ≤ i → i < 15000 → Good i :=
  rows_sound (l := 3161) (d := 12) (n := 14000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block15000 : ∀ i, 15000 ≤ i → i < 16000 → Good i :=
  rows_sound (l := 3371) (d := 12) (n := 15000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block16000 : ∀ i, 16000 ≤ i → i < 17000 → Good i :=
  rows_sound (l := 3581) (d := 12) (n := 16000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block17000 : ∀ i, 17000 ≤ i → i < 18000 → Good i :=
  rows_sound (l := 3791) (d := 12) (n := 17000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block18000 : ∀ i, 18000 ≤ i → i < 19000 → Good i :=
  rows_sound (l := 4001) (d := 12) (n := 18000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block19000 : ∀ i, 19000 ≤ i → i < 20000 → Good i :=
  rows_sound (l := 4211) (d := 13) (n := 19000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block20000 : ∀ i, 20000 ≤ i → i < 21000 → Good i :=
  rows_sound (l := 4421) (d := 13) (n := 20000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block21000 : ∀ i, 21000 ≤ i → i < 22000 → Good i :=
  rows_sound (l := 4631) (d := 13) (n := 21000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block22000 : ∀ i, 22000 ≤ i → i < 23000 → Good i :=
  rows_sound (l := 4841) (d := 13) (n := 22000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block23000 : ∀ i, 23000 ≤ i → i < 24000 → Good i :=
  rows_sound (l := 5051) (d := 13) (n := 23000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block24000 : ∀ i, 24000 ≤ i → i < 25000 → Good i :=
  rows_sound (l := 5261) (d := 13) (n := 24000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block25000 : ∀ i, 25000 ≤ i → i < 26000 → Good i :=
  rows_sound (l := 5471) (d := 13) (n := 25000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block26000 : ∀ i, 26000 ≤ i → i < 27000 → Good i :=
  rows_sound (l := 5681) (d := 13) (n := 26000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block27000 : ∀ i, 27000 ≤ i → i < 28000 → Good i :=
  rows_sound (l := 5891) (d := 13) (n := 27000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block28000 : ∀ i, 28000 ≤ i → i < 29000 → Good i :=
  rows_sound (l := 6101) (d := 13) (n := 28000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block29000 : ∀ i, 29000 ≤ i → i < 30000 → Good i :=
  rows_sound (l := 6311) (d := 13) (n := 29000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block30000 : ∀ i, 30000 ≤ i → i < 31000 → Good i :=
  rows_sound (l := 6521) (d := 13) (n := 30000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block31000 : ∀ i, 31000 ≤ i → i < 32000 → Good i :=
  rows_sound (l := 6731) (d := 13) (n := 31000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block32000 : ∀ i, 32000 ≤ i → i < 33000 → Good i :=
  rows_sound (l := 6941) (d := 13) (n := 32000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block33000 : ∀ i, 33000 ≤ i → i < 34000 → Good i :=
  rows_sound (l := 7151) (d := 13) (n := 33000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block34000 : ∀ i, 34000 ≤ i → i < 35000 → Good i :=
  rows_sound (l := 7361) (d := 13) (n := 34000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block35000 : ∀ i, 35000 ≤ i → i < 36000 → Good i :=
  rows_sound (l := 7571) (d := 13) (n := 35000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block36000 : ∀ i, 36000 ≤ i → i < 37000 → Good i :=
  rows_sound (l := 7781) (d := 13) (n := 36000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block37000 : ∀ i, 37000 ≤ i → i < 38000 → Good i :=
  rows_sound (l := 7991) (d := 13) (n := 37000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block38000 : ∀ i, 38000 ≤ i → i < 39000 → Good i :=
  rows_sound (l := 8201) (d := 14) (n := 38000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block39000 : ∀ i, 39000 ≤ i → i < 40000 → Good i :=
  rows_sound (l := 8411) (d := 14) (n := 39000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block40000 : ∀ i, 40000 ≤ i → i < 41000 → Good i :=
  rows_sound (l := 8621) (d := 14) (n := 40000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block41000 : ∀ i, 41000 ≤ i → i < 42000 → Good i :=
  rows_sound (l := 8831) (d := 14) (n := 41000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block42000 : ∀ i, 42000 ≤ i → i < 43000 → Good i :=
  rows_sound (l := 9041) (d := 14) (n := 42000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block43000 : ∀ i, 43000 ≤ i → i < 44000 → Good i :=
  rows_sound (l := 9251) (d := 14) (n := 43000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block44000 : ∀ i, 44000 ≤ i → i < 45000 → Good i :=
  rows_sound (l := 9461) (d := 14) (n := 44000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block45000 : ∀ i, 45000 ≤ i → i < 46000 → Good i :=
  rows_sound (l := 9671) (d := 14) (n := 45000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block46000 : ∀ i, 46000 ≤ i → i < 47000 → Good i :=
  rows_sound (l := 9881) (d := 14) (n := 46000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block47000 : ∀ i, 47000 ≤ i → i < 48000 → Good i :=
  rows_sound (l := 10091) (d := 14) (n := 47000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block48000 : ∀ i, 48000 ≤ i → i < 49000 → Good i :=
  rows_sound (l := 10301) (d := 14) (n := 48000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block49000 : ∀ i, 49000 ≤ i → i < 50000 → Good i :=
  rows_sound (l := 10511) (d := 14) (n := 49000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block50000 : ∀ i, 50000 ≤ i → i < 51000 → Good i :=
  rows_sound (l := 10721) (d := 14) (n := 50000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block51000 : ∀ i, 51000 ≤ i → i < 52000 → Good i :=
  rows_sound (l := 10931) (d := 14) (n := 51000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block52000 : ∀ i, 52000 ≤ i → i < 53000 → Good i :=
  rows_sound (l := 11141) (d := 14) (n := 52000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block53000 : ∀ i, 53000 ≤ i → i < 54000 → Good i :=
  rows_sound (l := 11351) (d := 14) (n := 53000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block54000 : ∀ i, 54000 ≤ i → i < 55000 → Good i :=
  rows_sound (l := 11561) (d := 14) (n := 54000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block55000 : ∀ i, 55000 ≤ i → i < 56000 → Good i :=
  rows_sound (l := 11771) (d := 14) (n := 55000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block56000 : ∀ i, 56000 ≤ i → i < 57000 → Good i :=
  rows_sound (l := 11981) (d := 14) (n := 56000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block57000 : ∀ i, 57000 ≤ i → i < 58000 → Good i :=
  rows_sound (l := 12191) (d := 14) (n := 57000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block58000 : ∀ i, 58000 ≤ i → i < 59000 → Good i :=
  rows_sound (l := 12401) (d := 14) (n := 58000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block59000 : ∀ i, 59000 ≤ i → i < 60000 → Good i :=
  rows_sound (l := 12611) (d := 14) (n := 59000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block60000 : ∀ i, 60000 ≤ i → i < 61000 → Good i :=
  rows_sound (l := 12821) (d := 14) (n := 60000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block61000 : ∀ i, 61000 ≤ i → i < 62000 → Good i :=
  rows_sound (l := 13031) (d := 14) (n := 61000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block62000 : ∀ i, 62000 ≤ i → i < 63000 → Good i :=
  rows_sound (l := 13241) (d := 14) (n := 62000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block63000 : ∀ i, 63000 ≤ i → i < 64000 → Good i :=
  rows_sound (l := 13451) (d := 14) (n := 63000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block64000 : ∀ i, 64000 ≤ i → i < 65000 → Good i :=
  rows_sound (l := 13661) (d := 14) (n := 64000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block65000 : ∀ i, 65000 ≤ i → i < 66000 → Good i :=
  rows_sound (l := 13871) (d := 14) (n := 65000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block66000 : ∀ i, 66000 ≤ i → i < 67000 → Good i :=
  rows_sound (l := 14081) (d := 14) (n := 66000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block67000 : ∀ i, 67000 ≤ i → i < 68000 → Good i :=
  rows_sound (l := 14291) (d := 14) (n := 67000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block68000 : ∀ i, 68000 ≤ i → i < 69000 → Good i :=
  rows_sound (l := 14501) (d := 14) (n := 68000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block69000 : ∀ i, 69000 ≤ i → i < 70000 → Good i :=
  rows_sound (l := 14711) (d := 14) (n := 69000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block70000 : ∀ i, 70000 ≤ i → i < 71000 → Good i :=
  rows_sound (l := 14921) (d := 14) (n := 70000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block71000 : ∀ i, 71000 ≤ i → i < 72000 → Good i :=
  rows_sound (l := 15131) (d := 14) (n := 71000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block72000 : ∀ i, 72000 ≤ i → i < 73000 → Good i :=
  rows_sound (l := 15341) (d := 14) (n := 72000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block73000 : ∀ i, 73000 ≤ i → i < 74000 → Good i :=
  rows_sound (l := 15551) (d := 14) (n := 73000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block74000 : ∀ i, 74000 ≤ i → i < 75000 → Good i :=
  rows_sound (l := 15761) (d := 14) (n := 74000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block75000 : ∀ i, 75000 ≤ i → i < 76000 → Good i :=
  rows_sound (l := 15971) (d := 14) (n := 75000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block76000 : ∀ i, 76000 ≤ i → i < 77000 → Good i :=
  rows_sound (l := 16181) (d := 14) (n := 76000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block77000 : ∀ i, 77000 ≤ i → i < 78000 → Good i :=
  rows_sound (l := 16391) (d := 15) (n := 77000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block78000 : ∀ i, 78000 ≤ i → i < 79000 → Good i :=
  rows_sound (l := 16601) (d := 15) (n := 78000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block79000 : ∀ i, 79000 ≤ i → i < 80000 → Good i :=
  rows_sound (l := 16811) (d := 15) (n := 79000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block80000 : ∀ i, 80000 ≤ i → i < 81000 → Good i :=
  rows_sound (l := 17021) (d := 15) (n := 80000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block81000 : ∀ i, 81000 ≤ i → i < 82000 → Good i :=
  rows_sound (l := 17231) (d := 15) (n := 81000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block82000 : ∀ i, 82000 ≤ i → i < 83000 → Good i :=
  rows_sound (l := 17441) (d := 15) (n := 82000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block83000 : ∀ i, 83000 ≤ i → i < 84000 → Good i :=
  rows_sound (l := 17651) (d := 15) (n := 83000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block84000 : ∀ i, 84000 ≤ i → i < 85000 → Good i :=
  rows_sound (l := 17861) (d := 15) (n := 84000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block85000 : ∀ i, 85000 ≤ i → i < 86000 → Good i :=
  rows_sound (l := 18071) (d := 15) (n := 85000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block86000 : ∀ i, 86000 ≤ i → i < 87000 → Good i :=
  rows_sound (l := 18281) (d := 15) (n := 86000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block87000 : ∀ i, 87000 ≤ i → i < 88000 → Good i :=
  rows_sound (l := 18491) (d := 15) (n := 87000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block88000 : ∀ i, 88000 ≤ i → i < 89000 → Good i :=
  rows_sound (l := 18701) (d := 15) (n := 88000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block89000 : ∀ i, 89000 ≤ i → i < 90000 → Good i :=
  rows_sound (l := 18911) (d := 15) (n := 89000) (k := 1000) (by decide +kernel)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 20000000 in
private theorem block90000 : ∀ i, 90000 ≤ i → i < 90300 → Good i :=
  rows_sound (l := 18974) (d := 15) (n := 90000) (k := 300) (by decide +kernel)

private theorem allRows : ∀ i, 0 ≤ i → i < 90300 → Good i :=
  (join (join (join (join (join (join block0 block1000) (join block2000 (join block3000 block4000)))
    (join (join block5000 (join block6000 block7000)) (join block8000 (join block9000 block10000))))
    (join (join (join block11000 block12000) (join block13000 (join block14000 block15000)))
    (join (join block16000 (join block17000 block18000)) (join block19000 (join block20000 block21000)))))
    (join (join (join (join block22000 block23000) (join block24000 (join block25000 block26000)))
    (join (join block27000 (join block28000 block29000)) (join block30000 (join block31000 block32000))))
    (join (join (join block33000 (join block34000 block35000)) (join block36000 (join block37000 block38000)))
    (join (join block39000 (join block40000 block41000)) (join block42000 (join block43000 block44000))))))
    (join (join (join (join (join block45000 block46000) (join block47000 (join block48000 block49000)))
    (join (join block50000 (join block51000 block52000)) (join block53000 (join block54000 block55000))))
    (join (join (join block56000 (join block57000 block58000)) (join block59000 (join block60000 block61000)))
    (join (join block62000 (join block63000 block64000)) (join block65000 (join block66000 block67000)))))
    (join (join (join (join block68000 block69000) (join block70000 (join block71000 block72000)))
    (join (join block73000 (join block74000 block75000)) (join block76000 (join block77000 block78000))))
    (join (join (join block79000 (join block80000 block81000)) (join block82000 (join block83000 block84000)))
    (join (join block85000 (join block86000 block87000)) (join block88000 (join block89000 block90000)))))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6a00f18b3b0a3bef5dab435e92af5e6357ddcc1/reductions/oeis-a067182.R1.lean (via LTS Wiki)
private theorem suffix (q r : ℕ) :
    Nat.fib (r + 300*q) % 100 = Nat.fib r % 100 := by
  have step (n : ℕ) : Nat.fib (n+300) % 100 = Nat.fib n % 100 ∧
      Nat.fib (n+300+1) % 100 = Nat.fib (n+1) % 100 := by
    induction n with
    | zero => decide +kernel
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib ((n+300)+2) % 100 = Nat.fib (n+2) % 100
      rw [Nat.fib_add_two, Nat.fib_add_two (n := n), Nat.add_mod, ih.1, ih.2, ← Nat.add_mod]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, (step _).1, ih]

theorem maximum {n : ℕ} (hn : n < 90300) :
    digitSum (Nat.fib n) ≤ n+92 ∧ (digitSum (Nat.fib n) = n+92 ↔ n = 2619) :=
  allRows n (Nat.zero_le _) hn

private theorem solve : OMA.R_oeis_a067182_R1_H2_R1_H2_R1.H1 := by
  intro q r hq _ hr _ _
  have bound := (maximum (n := r + 300*q) (by omega)).1
  have period := suffix q r
  rw [peel (Nat.fib (r+300*q)), peel (Nat.fib (r+300*q) / 10), Nat.div_div_eq_div_mul] at bound
  change Nat.fib (r+300*q) % 10 +
    (Nat.fib (r+300*q) / 10 % 10 + digitSum (Nat.fib (r+300*q) / 100)) ≤ r+300*q+92 at bound
  have ones := congrArg (fun x : ℕ => x % 10) period
  change Nat.fib (r+300*q) % 100 % 10 = Nat.fib r % 100 % 10 at ones
  simp only [Nat.mod_mod_of_dvd _ (show 10 ∣ 100 by decide)] at ones
  have tens := congrArg (fun x : ℕ => x / 10) period
  change Nat.fib (r+300*q) % (10*10) / 10 = Nat.fib r % 100 / 10 at tens
  rw [Nat.mod_mul_right_div_self] at tens
  omega

end FibDecimal

theorem OMA.solution : OMA.R_oeis_a067182_R1_H2_R1_H2_R1.H1 :=
  FibDecimal.solve
