import OMAReductions.R_oeis_a088973_R1

-- Step oeis-a088973.R1.H1
-- Credit: @qwe75983

open OMA.S_oeis_a088973

namespace PipsIntervals

-- In the range (b, (b+1)^2) every composite has a prime divisor at most b.
private theorem prime_iff {b n : ℕ} (lo : b < n) (hi : n < (b+1)^2) (h : 2 ≤ n) :
    n.Prime ↔ n.Coprime (primorial b) := by
  constructor
  · intro hp
    rw [hp.coprime_iff_not_dvd, hp.dvd_primorial_iff]
    exact not_le.mpr lo
  · intro hc
    by_contra hn
    have hp := Nat.minFac_prime (show n ≠ 1 by omega)
    have hs := (Nat.minFac_sq_le_self (by omega) hn).trans_lt hi
    have hd : n.minFac ≤ b := by
      by_contra! h'
      exact (not_le.mpr hs) (Nat.pow_le_pow_left h' 2)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (hp.dvd_primorial_iff.mpr hd) hc

private def wheel : ℕ := 5766152219975951659023630035336134306565384015606066319856068810

private def fast (n : ℕ) : Bool :=
  if n ≤ 166 then decide n.Prime else Nat.gcd n wheel == 1

private theorem fast_iff (n : ℕ) (h : n < 27889) : fast n = true ↔ n.Prime := by
  unfold fast
  split
  · simp
  · have hw : wheel = primorial 166 := by decide +kernel
    rw [hw, beq_iff_eq, prime_iff (b := 166) (by omega) h (by omega)]

private def block (a : ℕ) (len : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + if fast (a+i) then 1 else 0) len

private theorem block_spec (a len : ℕ) (h : a + len ≤ 27889) :
    Nat.count Nat.Prime (a + len) = Nat.count Nat.Prime a + block a len := by
  induction len with
  | zero => rfl
  | succ n ih =>
    have step : block a (n+1) = block a n + if fast (a+n) then 1 else 0 := rfl
    rw [Nat.add_succ, Nat.count_succ, ih (by omega), step, add_assoc]
    simp only [fast_iff (a+n) (by omega)]

-- Concatenate disjoint half-open blocks. The count at a prime is its zero-based index.
private theorem jump {a c b d : ℕ} (start : Nat.count Nat.Prime a = c)
    (bounds : a ≤ b ∧ b ≤ 27889) (test : c + block a (b - a) = d) :
    Nat.count Nat.Prime b = d := by
  have eq := block_spec a (b - a) (by omega)
  rw [Nat.add_sub_of_le bounds.1, start] at eq
  exact eq.trans test

private theorem index {x i : ℕ} (hx : Nat.count Nat.Prime x = i) (hp : x.Prime) :
    primeAt (i + 1) = x := by
  unfold primeAt
  rw [Nat.add_sub_cancel, ← hx]
  exact Nat.nth_count hp

private theorem c0 : Nat.count Nat.Prime 0 = 0 := rfl
private theorem c2 : Nat.count Nat.Prime 2 = 0 :=
  jump c0 (by decide) (by decide +kernel)
private theorem c3 : Nat.count Nat.Prime 3 = 1 :=
  jump c2 (by decide) (by decide +kernel)
private theorem c5 : Nat.count Nat.Prime 5 = 2 :=
  jump c3 (by decide) (by decide +kernel)
private theorem c7 : Nat.count Nat.Prime 7 = 3 :=
  jump c5 (by decide) (by decide +kernel)
private theorem c11 : Nat.count Nat.Prime 11 = 4 :=
  jump c7 (by decide) (by decide +kernel)
private theorem c13 : Nat.count Nat.Prime 13 = 5 :=
  jump c11 (by decide) (by decide +kernel)
private theorem c17 : Nat.count Nat.Prime 17 = 6 :=
  jump c13 (by decide) (by decide +kernel)
private theorem c19 : Nat.count Nat.Prime 19 = 7 :=
  jump c17 (by decide) (by decide +kernel)
private theorem c23 : Nat.count Nat.Prime 23 = 8 :=
  jump c19 (by decide) (by decide +kernel)
private theorem c29 : Nat.count Nat.Prime 29 = 9 :=
  jump c23 (by decide) (by decide +kernel)
private theorem c31 : Nat.count Nat.Prime 31 = 10 :=
  jump c29 (by decide) (by decide +kernel)
private theorem c41 : Nat.count Nat.Prime 41 = 12 :=
  jump c31 (by decide) (by decide +kernel)
private theorem c59 : Nat.count Nat.Prime 59 = 16 :=
  jump c41 (by decide) (by decide +kernel)
private theorem c67 : Nat.count Nat.Prime 67 = 18 :=
  jump c59 (by decide) (by decide +kernel)
private theorem c83 : Nat.count Nat.Prime 83 = 22 :=
  jump c67 (by decide) (by decide +kernel)
private theorem c109 : Nat.count Nat.Prime 109 = 28 :=
  jump c83 (by decide) (by decide +kernel)
private theorem c127 : Nat.count Nat.Prime 127 = 30 :=
  jump c109 (by decide) (by decide +kernel)
private theorem c179 : Nat.count Nat.Prime 179 = 40 :=
  jump c127 (by decide) (by decide +kernel)
private theorem c277 : Nat.count Nat.Prime 277 = 58 :=
  jump c179 (by decide) (by decide +kernel)
private theorem c331 : Nat.count Nat.Prime 331 = 66 :=
  jump c277 (by decide) (by decide +kernel)
private theorem c431 : Nat.count Nat.Prime 431 = 82 :=
  jump c331 (by decide) (by decide +kernel)
private theorem c599 : Nat.count Nat.Prime 599 = 108 :=
  jump c431 (by decide) (by decide +kernel)
private theorem c709 : Nat.count Nat.Prime 709 = 126 :=
  jump c599 (by decide) (by decide +kernel)
private theorem c1063 : Nat.count Nat.Prime 1063 = 178 :=
  jump c709 (by decide) (by decide +kernel)
private theorem c1518 : Nat.count Nat.Prime 1518 = 240 :=
  jump c1063 (by decide) (by decide +kernel)
private theorem c1787 : Nat.count Nat.Prime 1787 = 276 :=
  jump c1518 (by decide) (by decide +kernel)
private theorem c2221 : Nat.count Nat.Prime 2221 = 330 :=
  jump c1787 (by decide) (by decide +kernel)
private theorem c2676 : Nat.count Nat.Prime 2676 = 387 :=
  jump c2221 (by decide) (by decide +kernel)
private theorem c3001 : Nat.count Nat.Prime 3001 = 430 :=
  jump c2676 (by decide) (by decide +kernel)
private theorem c3456 : Nat.count Nat.Prime 3456 = 482 :=
  jump c3001 (by decide) (by decide +kernel)
private theorem c3911 : Nat.count Nat.Prime 3911 = 540 :=
  jump c3456 (by decide) (by decide +kernel)
private theorem c4366 : Nat.count Nat.Prime 4366 = 596 :=
  jump c3911 (by decide) (by decide +kernel)
private theorem c4397 : Nat.count Nat.Prime 4397 = 598 :=
  jump c4366 (by decide) (by decide +kernel)
private theorem c4852 : Nat.count Nat.Prime 4852 = 650 :=
  jump c4397 (by decide) (by decide +kernel)
private theorem c5307 : Nat.count Nat.Prime 5307 = 703 :=
  jump c4852 (by decide) (by decide +kernel)
private theorem c5381 : Nat.count Nat.Prime 5381 = 708 :=
  jump c5307 (by decide) (by decide +kernel)
private theorem c5836 : Nat.count Nat.Prime 5836 = 765 :=
  jump c5381 (by decide) (by decide +kernel)
private theorem c6291 : Nat.count Nat.Prime 6291 = 818 :=
  jump c5836 (by decide) (by decide +kernel)
private theorem c6746 : Nat.count Nat.Prime 6746 = 869 :=
  jump c6291 (by decide) (by decide +kernel)
private theorem c7201 : Nat.count Nat.Prime 7201 = 919 :=
  jump c6746 (by decide) (by decide +kernel)
private theorem c7656 : Nat.count Nat.Prime 7656 = 971 :=
  jump c7201 (by decide) (by decide +kernel)
private theorem c8111 : Nat.count Nat.Prime 8111 = 1019 :=
  jump c7656 (by decide) (by decide +kernel)
private theorem c8527 : Nat.count Nat.Prime 8527 = 1062 :=
  jump c8111 (by decide) (by decide +kernel)
private theorem c8982 : Nat.count Nat.Prime 8982 = 1116 :=
  jump c8527 (by decide) (by decide +kernel)
private theorem c9437 : Nat.count Nat.Prime 9437 = 1168 :=
  jump c8982 (by decide) (by decide +kernel)
private theorem c9892 : Nat.count Nat.Prime 9892 = 1220 :=
  jump c9437 (by decide) (by decide +kernel)
private theorem c10347 : Nat.count Nat.Prime 10347 = 1270 :=
  jump c9892 (by decide) (by decide +kernel)
private theorem c10802 : Nat.count Nat.Prime 10802 = 1315 :=
  jump c10347 (by decide) (by decide +kernel)
private theorem c11257 : Nat.count Nat.Prime 11257 = 1360 :=
  jump c10802 (by decide) (by decide +kernel)
private theorem c11712 : Nat.count Nat.Prime 11712 = 1405 :=
  jump c11257 (by decide) (by decide +kernel)
private theorem c12167 : Nat.count Nat.Prime 12167 = 1457 :=
  jump c11712 (by decide) (by decide +kernel)
private theorem c12622 : Nat.count Nat.Prime 12622 = 1508 :=
  jump c12167 (by decide) (by decide +kernel)
private theorem c13077 : Nat.count Nat.Prime 13077 = 1556 :=
  jump c12622 (by decide) (by decide +kernel)
private theorem c13532 : Nat.count Nat.Prime 13532 = 1602 :=
  jump c13077 (by decide) (by decide +kernel)
private theorem c13987 : Nat.count Nat.Prime 13987 = 1650 :=
  jump c13532 (by decide) (by decide +kernel)
private theorem c14442 : Nat.count Nat.Prime 14442 = 1693 :=
  jump c13987 (by decide) (by decide +kernel)
private theorem c14897 : Nat.count Nat.Prime 14897 = 1745 :=
  jump c14442 (by decide) (by decide +kernel)
private theorem c15299 : Nat.count Nat.Prime 15299 = 1786 :=
  jump c14897 (by decide) (by decide +kernel)
private theorem c15754 : Nat.count Nat.Prime 15754 = 1837 :=
  jump c15299 (by decide) (by decide +kernel)
private theorem c16209 : Nat.count Nat.Prime 16209 = 1883 :=
  jump c15754 (by decide) (by decide +kernel)
private theorem c16664 : Nat.count Nat.Prime 16664 = 1928 :=
  jump c16209 (by decide) (by decide +kernel)
private theorem c17119 : Nat.count Nat.Prime 17119 = 1973 :=
  jump c16664 (by decide) (by decide +kernel)
private theorem c17574 : Nat.count Nat.Prime 17574 = 2020 :=
  jump c17119 (by decide) (by decide +kernel)
private theorem c18029 : Nat.count Nat.Prime 18029 = 2065 :=
  jump c17574 (by decide) (by decide +kernel)
private theorem c18484 : Nat.count Nat.Prime 18484 = 2117 :=
  jump c18029 (by decide) (by decide +kernel)
private theorem c18939 : Nat.count Nat.Prime 18939 = 2154 :=
  jump c18484 (by decide) (by decide +kernel)
private theorem c19394 : Nat.count Nat.Prime 19394 = 2196 :=
  jump c18939 (by decide) (by decide +kernel)
private theorem c19577 : Nat.count Nat.Prime 19577 = 2220 :=
  jump c19394 (by decide) (by decide +kernel)
private theorem c20032 : Nat.count Nat.Prime 20032 = 2266 :=
  jump c19577 (by decide) (by decide +kernel)
private theorem c20487 : Nat.count Nat.Prime 20487 = 2313 :=
  jump c20032 (by decide) (by decide +kernel)
private theorem c20942 : Nat.count Nat.Prime 20942 = 2355 :=
  jump c20487 (by decide) (by decide +kernel)
private theorem c21397 : Nat.count Nat.Prime 21397 = 2401 :=
  jump c20942 (by decide) (by decide +kernel)
private theorem c21852 : Nat.count Nat.Prime 21852 = 2451 :=
  jump c21397 (by decide) (by decide +kernel)
private theorem c22307 : Nat.count Nat.Prime 22307 = 2499 :=
  jump c21852 (by decide) (by decide +kernel)
private theorem c22762 : Nat.count Nat.Prime 22762 = 2543 :=
  jump c22307 (by decide) (by decide +kernel)
private theorem c23217 : Nat.count Nat.Prime 23217 = 2591 :=
  jump c22762 (by decide) (by decide +kernel)
private theorem c23672 : Nat.count Nat.Prime 23672 = 2634 :=
  jump c23217 (by decide) (by decide +kernel)
private theorem c24127 : Nat.count Nat.Prime 24127 = 2686 :=
  jump c23672 (by decide) (by decide +kernel)
private theorem c24582 : Nat.count Nat.Prime 24582 = 2725 :=
  jump c24127 (by decide) (by decide +kernel)
private theorem c25037 : Nat.count Nat.Prime 25037 = 2765 :=
  jump c24582 (by decide) (by decide +kernel)
private theorem c25492 : Nat.count Nat.Prime 25492 = 2810 :=
  jump c25037 (by decide) (by decide +kernel)
private theorem c25947 : Nat.count Nat.Prime 25947 = 2855 :=
  jump c25492 (by decide) (by decide +kernel)
private theorem c26402 : Nat.count Nat.Prime 26402 = 2900 :=
  jump c25947 (by decide) (by decide +kernel)
private theorem c26857 : Nat.count Nat.Prime 26857 = 2945 :=
  jump c26402 (by decide) (by decide +kernel)
private theorem c27312 : Nat.count Nat.Prime 27312 = 2989 :=
  jump c26857 (by decide) (by decide +kernel)
private theorem c27457 : Nat.count Nat.Prime 27457 = 3000 :=
  jump c27312 (by decide) (by decide +kernel)
private theorem c27481 : Nat.count Nat.Prime 27481 = 3002 :=
  jump c27457 (by decide) (by decide +kernel)

private theorem five {n a b c d e : ℕ} (ha : primeAt n = a) (hb : primeAt a = b)
    (hc : primeAt b = c) (hd : primeAt c = d) (he : primeAt d = e) : pips4 n = e := by
  change primeAt (primeAt (primeAt (primeAt (primeAt n)))) = e
  rw [ha, hb, hc, hd, he]

private theorem endpoints : pips4 1 = 31 ∧ pips4 2 = 127 ∧ pips4 3 = 709 ∧
    pips4 4 = 1787 ∧ pips4 5 = 5381 ∧ pips4 6 = 8527 ∧ pips4 7 = 15299 ∧
    pips4 8 = 19577 ∧ pips4 9 = 27457 ∧ 27481 ≤ pips4 10 := by
  have p1 : primeAt 1 = 2 := index c2 (by norm_num)
  have p2 : primeAt 2 = 3 := index c3 (by norm_num)
  have p3 : primeAt 3 = 5 := index c5 (by norm_num)
  have p4 : primeAt 4 = 7 := index c7 (by norm_num)
  have p5 : primeAt 5 = 11 := index c11 (by norm_num)
  have p6 : primeAt 6 = 13 := index c13 (by norm_num)
  have p7 : primeAt 7 = 17 := index c17 (by norm_num)
  have p8 : primeAt 8 = 19 := index c19 (by norm_num)
  have p9 : primeAt 9 = 23 := index c23 (by norm_num)
  have p10 : primeAt 10 = 29 := index c29 (by norm_num)
  have p11 : primeAt 11 = 31 := index c31 (by norm_num)
  have p13 : primeAt 13 = 41 := index c41 (by norm_num)
  have p17 : primeAt 17 = 59 := index c59 (by norm_num)
  have p19 : primeAt 19 = 67 := index c67 (by norm_num)
  have p23 : primeAt 23 = 83 := index c83 (by norm_num)
  have p29 : primeAt 29 = 109 := index c109 (by norm_num)
  have p31 : primeAt 31 = 127 := index c127 (by norm_num)
  have p41 : primeAt 41 = 179 := index c179 (by norm_num)
  have p59 : primeAt 59 = 277 := index c277 (by norm_num)
  have p67 : primeAt 67 = 331 := index c331 (by norm_num)
  have p83 : primeAt 83 = 431 := index c431 (by norm_num)
  have p109 : primeAt 109 = 599 := index c599 (by norm_num)
  have p127 : primeAt 127 = 709 := index c709 (by norm_num)
  have p179 : primeAt 179 = 1063 := index c1063 (by norm_num)
  have p277 : primeAt 277 = 1787 := index c1787 (by norm_num)
  have p331 : primeAt 331 = 2221 := index c2221 (by norm_num)
  have p431 : primeAt 431 = 3001 := index c3001 (by norm_num)
  have p599 : primeAt 599 = 4397 := index c4397 (by norm_num)
  have p709 : primeAt 709 = 5381 := index c5381 (by norm_num)
  have p1063 : primeAt 1063 = 8527 := index c8527 (by norm_num)
  have p1787 : primeAt 1787 = 15299 := index c15299 (by norm_num)
  have p2221 : primeAt 2221 = 19577 := index c19577 (by norm_num)
  have p3001 : primeAt 3001 = 27457 := index c27457 (by norm_num)
  refine ⟨five p1 p2 p3 p5 p11,
    five p2 p3 p5 p11 p31,
    five p3 p5 p11 p31 p127,
    five p4 p7 p17 p59 p277,
    five p5 p11 p31 p127 p709,
    five p6 p13 p41 p179 p1063,
    five p7 p17 p59 p277 p1787,
    five p8 p19 p67 p331 p2221,
    five p9 p23 p83 p431 p3001, ?_⟩
  -- For the last endpoint only a lower bound is needed.
  change 27481 ≤ primeAt (primeAt (primeAt (primeAt (primeAt 10))))
  rw [p10, p29, p109, p599]
  exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
    (c27481.le.trans (by decide : 3002 ≤ 4397 - 1))

end PipsIntervals

theorem OMA.solution : OMA.R_oeis_a088973_R1.H1 := by
  intro n hn hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := PipsIntervals.endpoints
  interval_cases n
  · exact ⟨41, rfl, by norm_num, by norm_num, h1.le.trans (by decide),
      (by decide : 41 + 2 ≤ 127).trans h2.ge⟩
  · exact ⟨137, rfl, by norm_num, by norm_num, h2.le.trans (by decide),
      (by decide : 137 + 2 ≤ 709).trans h3.ge⟩
  · exact ⟨809, rfl, by norm_num, by norm_num, h3.le.trans (by decide),
      (by decide : 809 + 2 ≤ 1787).trans h4.ge⟩
  · exact ⟨1787, rfl, by norm_num, by norm_num, h4.le.trans (by decide),
      (by decide : 1787 + 2 ≤ 5381).trans h5.ge⟩
  · exact ⟨5417, rfl, by norm_num, by norm_num, h5.le.trans (by decide),
      (by decide : 5417 + 2 ≤ 8527).trans h6.ge⟩
  · exact ⟨8537, rfl, by norm_num, by norm_num, h6.le.trans (by decide),
      (by decide : 8537 + 2 ≤ 15299).trans h7.ge⟩
  · exact ⟨15329, rfl, by norm_num, by norm_num, h7.le.trans (by decide),
      (by decide : 15329 + 2 ≤ 19577).trans h8.ge⟩
  · exact ⟨19697, rfl, by norm_num, by norm_num, h8.le.trans (by decide),
      (by decide : 19697 + 2 ≤ 27457).trans h9.ge⟩
  · exact ⟨27479, rfl, by norm_num, by norm_num, h9.le.trans (by decide),
      h10⟩
