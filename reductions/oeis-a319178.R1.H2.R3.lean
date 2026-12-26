import OMAReductions.R_oeis_a319178_R1

/-!
# A bit sieve and a finite Fourier criterion for A319178

Index i encodes 2i+1. The sieve strikes out 1, 3 and odd composite numbers.
Shifts by (p+1)/2 for certified prime pairs p-6,p then test whole intervals at once.
For the remaining tail a finite Fourier identity separates the contributions
from frequencies near rationals of small denominator and all other frequencies.
-/

-- Credit: @ZedingZhang

namespace OMA.R_oeis_a319178_R1_H2_R3

open OMA.S_oeis_a319178

lemma from_pair {n p q : ℕ} (hp : 5 ≤ p ∧ p.Prime)
    (hq : 5 ≤ q ∧ q.Prime) (hs : p + q = 2*n) (hd : (p-6).Prime) :
    0 < a n := by
  classical
  apply Finset.card_pos.mpr
  have add (u v : ℕ) (hu : 5 ≤ u ∧ u.Prime) (hv : 5 ≤ v ∧ v.Prime)
      (hl : u ≤ v) (he : u+v = 2*n) (h : (u-6).Prime ∨ (v-6).Prime) :
      ∃ t ∈ Finset.Icc 5 n, IsCounted n t := by
    refine ⟨u, Finset.mem_Icc.mpr ⟨hu.1, by omega⟩, ?_⟩
    unfold IsCounted
    rw [show 2*n-u = v by omega]
    exact ⟨hu.2, by omega, hv.2, by omega, h⟩
  simp only [Finset.Nonempty, Finset.mem_filter]
  rcases le_total p q with h | h
  · exact add p q hp hq h hs (.inl hd)
  · exact add q p hq hp h (by omega) (.inr hd)

/-- Doubling a row of bits at spacing d gives all required multiples. -/
lemma stamp_hit (d r t : ℕ) (ht : t < 2^r) :
    ((List.range r).foldl (fun a j => a ||| (a <<< (d * (1 <<< j)))) (1 : ℕ)).testBit (d*t) = true := by
  induction r generalizing t with
  | zero =>
    simp only [pow_zero] at ht
    have : t = 0 := by omega
    simp [this]
  | succ r ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : t < 2^r
    · exact Or.inl (ih t h)
    right
    rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq (1 : ℕ), one_mul, Bool.and_eq_true,
      decide_eq_true_eq, ← Nat.mul_sub]
    rw [pow_succ] at ht
    exact ⟨Nat.mul_le_mul_left d (by omega), ih _ (by omega)⟩

lemma fold_bits (f : ℕ → ℕ) (base i K : ℕ) :
    ((List.range K).foldl (fun a k => a ||| f k) base).testBit i = true ↔
      base.testBit i = true ∨ ∃ k < K, (f k).testBit i = true := by
  induction K with
  | zero => simp
  | succ K ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Nat.testBit_or, Bool.or_eq_true, ih, Nat.exists_lt_succ_right, or_assoc]

/-- The index of an odd composite lies on one of the rows.
For the divisor 2k+3, the first entry represents 3(2k+3), leaving the divisor intact. -/
lemma composite_row (U K i : ℕ) (hK : 2*U+1 < (2*K+3)^2)
    (hi : 2 ≤ i) (hiU : i ≤ U) (hc : ¬ Nat.Prime (2*i+1)) :
    ∃ k < K, Nat.Prime (2*k+3) ∧ ∃ t < 2^((U / (2*k+3)).log2 + 1), i = 3*k+4 + (2*k+3)*t := by
  let d := (2*i+1).minFac
  have h2 : 2 ≤ d := (Nat.minFac_prime (by omega : 2*i+1 ≠ 1)).two_le
  have hsmall : d^2 ≤ 2*i+1 := Nat.minFac_sq_le_self (by omega) hc
  have hlt : d < 2*K+3 := by nlinarith
  have hproper : d < 2*i+1 := (Nat.not_prime_iff_minFac_lt (by omega : 2 ≤ 2*i+1)).1 hc
  obtain ⟨q, hq⟩ := (show d ∣ 2*i+1 from Nat.minFac_dvd _)
  have hodd : d % 2 = 1 ∧ q % 2 = 1 := by
    have hm : d % 2 * (q % 2) % 2 = 1 := by
      rw [← Nat.mul_mod, ← hq]
      omega
    have hd : d % 2 ≠ 0 := by intro h; simp [h] at hm
    have hq0 : q % 2 ≠ 0 := by intro h; simp [h] at hm
    omega
  have hq1 : q ≠ 1 := by
    intro h
    rw [h, mul_one] at hq
    omega
  let k := (d-3)/2
  let t := (q-3)/2
  have hd : d = 2*k+3 := by unfold k; omega
  have hqt : q = 2*t+3 := by unfold t; omega
  have he : i = 3*k+4 + (2*k+3)*t := by
    rw [hd, hqt] at hq
    nlinarith
  have hk : Nat.Prime (2*k+3) := hd ▸ (show d.Prime from Nat.minFac_prime (by omega))
  refine ⟨k, by omega, hk, t, lt_of_le_of_lt ?_ Nat.lt_log2_self, he⟩
  rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
  omega

lemma mask_sound (U K : ℕ) (hK : 2*U+1 < (2*K+3)^2) :
    let stamp := fun d r : ℕ => (List.range r).foldl (fun a j => a ||| (a <<< (d * (1 <<< j)))) (1 : ℕ)
    let bad := (List.range K).foldl (fun a k =>
      a ||| (if 2*k+3 ≤ 31 ∨ Nat.gcd (2*k+3) (Nat.factorial 31) = 1 then
        stamp (2*k+3) ((U / (2*k+3)).log2 + 1) <<< (3*k + 4) else 0)) (3 : ℕ)
    let M := ((1 : ℕ) <<< (U + 1)) - 1
    let S := M ^^^ (bad &&& M)
    ∀ i : ℕ, S.testBit i = true → 5 ≤ 2*i+1 ∧ Nat.Prime (2*i+1) := by
  intro stamp bad M S i hi
  have hM : M.testBit i = decide (i < U + 1) := by
    simp only [M, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  have hiU : i ≤ U := by
    by_contra! h
    simp [S, hM, show ¬ i < U + 1 by omega] at hi
  have hb : bad.testBit i ≠ true := by
    intro h
    simp [S, hM, show i < U + 1 by omega, h] at hi
  have hfree : ¬ ((3 : ℕ).testBit i = true ∨ ∃ k < K,
      (if 2*k+3 ≤ 31 ∨ Nat.gcd (2*k+3) (Nat.factorial 31) = 1 then
        stamp (2*k+3) ((U / (2*k+3)).log2 + 1) <<< (3*k+4) else 0).testBit i = true) :=
    fun h => hb ((fold_bits _ 3 i K).2 h)
  have hi2 : 2 ≤ i := by
    by_contra! h
    apply hfree
    left
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
  refine ⟨by omega, ?_⟩
  by_contra hc
  obtain ⟨k, hk, hpk, t, ht, he⟩ := composite_row U K i hK hi2 hiU hc
  have hw : 2*k+3 ≤ 31 ∨ Nat.gcd (2*k+3) (Nat.factorial 31) = 1 := by
    by_cases h : 2*k+3 ≤ 31
    · exact Or.inl h
    · exact Or.inr (hpk.coprime_iff_not_dvd.mpr (fun h' => h (hpk.dvd_factorial.mp h'))).gcd_eq_one
  apply hfree
  right
  refine ⟨k, hk, ?_⟩
  rw [if_pos hw, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, he, Nat.add_sub_cancel_left]
  exact ⟨by omega, stamp_hit _ _ _ ht⟩

lemma shift_sound (S R n : ℕ)
    (hs : ∀ i : ℕ, S.testBit i = true → 5 ≤ 2*i+1 ∧ Nat.Prime (2*i+1))
    (hn : ((List.range R).foldl (fun a j =>
      a ||| (if S.testBit (j+5) && S.testBit (j+2) then S <<< (j+6) else 0)) (0 : ℕ)).testBit n = true) :
    ∃ p q : ℕ, p ≤ 2*R+9 ∧ (5 ≤ p ∧ p.Prime) ∧ (5 ≤ q ∧ q.Prime) ∧
      p+q = 2*n ∧ (p-6).Prime := by
  rw [fold_bits] at hn
  rcases hn with hzero | ⟨j, hjr, hj⟩
  · simp at hzero
  split at hj
  next h =>
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hj
    refine ⟨2*(j+5)+1, 2*(n-(j+6))+1, by omega,
      hs (j+5) h1, hs (n-(j+6)) hj.2, by omega, ?_⟩
    rw [show 2*(j+5)+1-6 = 2*(j+2)+1 by omega]
    exact (hs _ h2).2
  next => simp at hj

lemma verify_block (U K R : ℕ) (hK : 2*U+1 < (2*K+3)^2) :
    let stamp := fun d r : ℕ => (List.range r).foldl (fun a j => a ||| (a <<< (d * (1 <<< j)))) (1 : ℕ)
    let bad := (List.range K).foldl (fun a k =>
      a ||| (if 2*k+3 ≤ 31 ∨ Nat.gcd (2*k+3) (Nat.factorial 31) = 1 then
        stamp (2*k+3) ((U / (2*k+3)).log2 + 1) <<< (3*k + 4) else 0)) (3 : ℕ)
    let M := ((1 : ℕ) <<< (U + 1)) - 1
    let S := M ^^^ (bad &&& M)
    let C := (List.range R).foldl (fun a j =>
      a ||| (if S.testBit (j+5) && S.testBit (j+2) then S <<< (j+6) else 0)) (0 : ℕ)
    let target := ((1 : ℕ) <<< (U - 3000)) - 1
    ((C >>> 3001) &&& target) = target →
      ∀ n : ℕ, 3000 < n → n ≤ U →
      ∃ p q : ℕ, p ≤ 2*R+9 ∧ (5 ≤ p ∧ p.Prime) ∧ (5 ≤ q ∧ q.Prime) ∧
        p+q = 2*n ∧ (p-6).Prime := by
  intro stamp bad M S C target h n hn hu
  have ht : target.testBit (n-3001) = true := by
    simp only [target, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  have hc := congrArg (fun x : ℕ => x.testBit (n-3001)) h
  change ((C >>> 3001) &&& target).testBit (n-3001) = target.testBit (n-3001) at hc
  rw [Nat.testBit_and, Nat.testBit_shiftRight, ht, Bool.and_true,
    show 3001 + (n-3001) = n by omega] at hc
  exact shift_sound S R n (mask_sound U K hK) hc

/- A closed kernel computation for every n from 3001 through 2000000. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem initial_witness (n : ℕ) (hn : 3000 < n) (hu : n ≤ 2000000) :
    ∃ p q : ℕ, p ≤ 2293 ∧ (5 ≤ p ∧ p.Prime) ∧ (5 ≤ q ∧ q.Prime) ∧
      p+q = 2*n ∧ (p-6).Prime := by
  exact verify_block 2000000 999 1142 (by decide) (by decide +kernel) n hn hu

theorem initial_range (n : ℕ) (hn : 3000 < n) (hu : n ≤ 2000000) : 0 < a n := by
  obtain ⟨p, q, _, hp, hq, he, hd⟩ := initial_witness n hn hu
  exact from_pair hp hq he hd

/- Each entry is a proper divisor of one of p, p-6, 3645974-p.
Row b column i represents p = 11 + 2*(31*b+i), starting at row and column zero.
Only the divisibility checks matter. The table need not give least prime factors. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem sharp_point (p q : ℕ) (hp : p.Prime) (hd : (p-6).Prime)
    (hq : q.Prime) (he : p + q = 2 * 1822987) : 2293 ≤ p := by
  let rows : List (List ℕ) := [
    [3,11,3,3,5,3,3,5,3,3,5,3,5,23,3,5,47,3,3,7,3,3,5,3,3,5,3,5,883,3,5],
    [7,3,7,5,3,7,5,3,3,7,3,5,7,3,5,17,3,3,5,3,3,5,3,7,11,3,5,11,3,5,7],
    [3,3,7,3,11,5,3,11,5,3,5,7,3,7,13,3,7,13,3,3,5,3,3,5,3,5,11,3,5,11,3],
    [3,5,3,7,5,3,11,5,3,5,7,3,13,7,3,13,5,3,3,5,3,3,5,3,5,13,3,5,11,3,3],
    [7,3,3,5,3,3,5,3,5,11,3,5,7,3,7,17,3,7,5,3,13,7,3,5,7,3,5,23,3,3,11],
    [3,17,5,3,7,5,3,5,71,3,11,7,3,11,7,3,3,5,3,3,19,3,5,19,3,7,379,3,13,5,3],
    [13,5,3,3,17,3,5,17,3,5,13,3,11,13,3,7,5,3,7,5,3,5,7,3,5,7,3,19,5,3,19],
    [5,3,3,11,3,5,11,3,5,19,3,3,7,3,11,5,3,11,13,3,5,13,3,5,17,3,7,17,3,7,5],
    [3,3,7,3,5,11,3,5,11,3,17,23,3,13,5,3,7,5,3,5,433,3,19,7,3,19,13,3,3,5,3],
    [3,5,3,5,7,3,7,11,3,7,19,3,3,5,3,3,5,3,5,11,3,13,17,3,13,5,3,7,5,3,17],
    [5,3,5,7,3,5,7,3,3,11,3,3,5,3,3,5,3,5,23,3,11,23,3,11,7,3,3,5,3,13,5],
    [3,5,17,3,5,19,3,7,19,3,23,5,3,23,7,3,5,7,3,17,503,3,11,5,3,11,5,3,7,5,3],
    [5,1151,3,5,7,3,13,7,3,13,5,3,19,11,3,5,11,3,7,13,3,7,17,3,11,5,3,11,5,3,5],
    [19,3,5,19,3,3,5,3,7,5,3,7,29,3,5,7,3,23,7,3,23,5,3,3,5,3,11,13,3,5,13],
    [3,5,197,3,3,7,3,19,5,3,29,17,3,5,17,3,5,11,3,7,11,3,13,5,3,13,7,3,5,7,3],
    [5,23,3,3,13,3,3,5,3,7,31,3,5,31,3,5,7,3,3,11,3,3,5,3,23,5,3,5,7,3,7],
    [17,3,19,17,3,19,5,3,3,5,3,5,13,3,5,13,3,17,5,3,7,5,3,7,5,3,5,7,3,5,7],
    [3,11,5,3,29,5,3,13,23,3,5,23,3,5,419,3,3,7,3,3,5,3,3,11,3,5,11,3,19,7,3],
    [7,5,3,11,5,3,17,7,3,5,31,3,5,31,3,13,19,3,13,5,3,7,5,3,5,11,3,5,7,3,3],
    [29,3,3,5,3,11,5,3,5,17,3,7,17,3,7,23,3,3,5,3,3,5,3,5,859,3,17,11,3,29,11],
    [3,7,5,3,7,13,3,5,7,3,31,19,3,31,19,3,3,5,3,3,5,3,5,367,3,5,73,3,3,7,3],
    [13,5,3,13,5,3,5,17,3,11,31,3,7,13,3,17,5,3,19,7,3,5,23,3,5,29,3,3,37,3,3],
    [5,3,7,5,3,5,19,3,13,7,3,11,7,3,23,5,3,23,17,3,5,13,3,7,13,3,7,5,3,3,5],
    [3,3,11,3,5,11,3,5,47,3,31,5,3,7,5,3,13,5,3,5,7,3,5,7,3,3,5,3,3,5,3],
    [3,19,3,5,11,3,5,17,3,37,7,3,37,5,3,11,5,3,5,29,3,23,29,3,7,5,3,7,5,3,3],
    [7,3,5,7,3,5,11,3,19,11,3,19,5,3,7,37,3,5,37,3,5,7,3,3,7,3,3,5,3,3,5],
    [3,5,7,3,7,23,3,7,11,3,31,5,3,17,13,3,5,13,3,11,11,3,11,5,3,7,5,3,23,41,3],
    [5,7,3,19,7,3,19,5,3,13,5,3,13,29,3,5,17,3,5,17,3,11,7,3,11,5,3,37,5,3,5],
    [29,3,17,7,3,7,5,3,41,5,3,29,7,3,5,7,3,13,79,3,13,5,3,11,5,3,7,5,3,5,13],
    [3,5,7,3,23,17,3,23,5,3,31,5,3,5,11,3,7,19,3,7,43,3,17,5,3,11,5,3,5,167,3],
    [5,1301,3,3,5,3,7,5,3,7,31,3,5,7,3,5,11,3,3,23,3,3,5,3,19,17,3,5,41,3,5],
    [41,3,13,7,3,29,5,3,29,5,3,5,19,3,37,13,3,7,11,3,7,5,3,3,7,3,5,7,3,11,11],
    [3,11,5,3,3,5,3,7,5,3,5,31,3,43,7,3,43,7,3,19,5,3,19,13,3,5,23,3,7,23,3],
    [11,29,3,11,5,3,3,19,3,5,31,3,5,31,3,3,5,3,7,5,3,7,11,3,5,7,3,5,7,3,29],
    [13,3,11,5,3,11,5,3,5,373,3,5,17,3,19,7,3,19,5,3,17,5,3,5,11,3,13,41,3,7,41],
    [3,37,5,3,11,7,3,5,13,3,31,13,3,31,47,3,3,5,3,7,5,3,5,17,3,23,7,3,23,7,3],
    [3,5,3,13,5,3,5,37,3,7,31,3,7,31,3,3,5,3,43,5,3,5,19,3,29]]
  let check := fun b i : ℕ =>
    let j := 31*b+i
    let v := 11 + 2*j
    let d := (rows.getD b []).getD i 0
    decide (j < 1141 → 1 < d ∧
      ((d < v ∧ v % d = 0) ∨ (d < v-6 ∧ (v-6) % d = 0) ∨
       (d < 3645974-v ∧ (3645974-v) % d = 0)))
  have test : (List.range 37).all
      (fun b => (List.range 31).all (check b)) = true := by
    unfold check rows
    decide +kernel
  by_contra! h
  have hdp := hd.two_le
  have hpodd := hp.eq_two_or_odd
  have hdodd := hd.eq_two_or_odd
  have hlow : 11 ≤ p := by
    by_contra! hs
    have h9 : p = 9 := by omega
    exact (by decide : ¬ Nat.Prime 9) (h9 ▸ hp)
  let j := (p-11)/2
  have hj : j < 1141 := by unfold j; omega
  have hjp : 11+2*j = p := by unfold j; omega
  have hb := List.all_eq_true.mp test (j/31) (List.mem_range.mpr (by omega))
  have ht := List.all_eq_true.mp hb (j%31) (List.mem_range.mpr (by omega))
  simp only [check, decide_eq_true_eq, show 31*(j/31)+j%31 = j by omega,
    hjp, show 3645974-p = q by omega] at ht
  obtain ⟨hg, hw⟩ := ht hj
  have rule {x d : ℕ} (hx : x.Prime) (hd1 : 1 < d) (hh : d < x ∧ x % d = 0) : False := by
    rcases (Nat.dvd_prime hx).mp (Nat.dvd_of_mod_eq_zero hh.2) with h | h <;> omega
  rcases hw with h | h | h
  · exact rule hp hg h
  · exact rule hd hg h
  · exact rule hq hg h

/-- The least universal bound for the member with a prime predecessor six below it. -/
theorem optimal_bound :
    IsLeast {B : ℕ | ∀ n : ℕ, 3000 < n → n ≤ 2000000 →
      ∃ p q : ℕ, p ≤ B ∧ (5 ≤ p ∧ p.Prime) ∧ (5 ≤ q ∧ q.Prime) ∧
        p+q = 2*n ∧ (p-6).Prime} 2293 := by
  refine ⟨initial_witness, ?_⟩
  intro B hB
  obtain ⟨p,q,hpB,hp,hq,he,hd⟩ := hB 1822987 (by decide) (by decide)
  exact (sharp_point p q hp.2 hd hq.2 he).trans hpB

/-- The product is not conjugated. Fourier inversion therefore pairs j with -j. -/
lemma reflected {N : ℕ} [NeZero N] (A B : ZMod N → ℂ) :
    ∑ k : ZMod N, ZMod.dft A k * ZMod.dft B k =
      (N : ℂ) * ∑ j : ZMod N, A j * B (-j) := by
  calc
    _ = ∑ k : ZMod N, ∑ j : ZMod N,
        A j * (ZMod.stdAddChar (-(k*j)) • ZMod.dft B k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [ZMod.dft_apply A, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm k j, smul_eq_mul, smul_eq_mul]
      ring
    _ = ∑ j : ZMod N, A j * ZMod.dft (ZMod.dft B) j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [ZMod.dft_apply (ZMod.dft B), Finset.mul_sum]
    _ = _ := by
      rw [ZMod.dft_dft, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [smul_eq_mul]
      ring

lemma spectrum (n : ℕ) [NeZero (2*n)] :
    let A : ZMod (2*n) → ℂ := fun j =>
      if 5 ≤ j.val ∧ j.val.Prime ∧ (j.val-6).Prime then 1 else 0
    let B : ZMod (2*n) → ℂ := fun j =>
      if 5 ≤ j.val ∧ j.val.Prime then 1 else 0
    0 < (∑ k : ZMod (2*n), ZMod.dft A k * ZMod.dft B k).re → 0 < a n := by
  intro A B h
  rw [reflected] at h
  by_contra hc
  have hz : ∀ j : ZMod (2*n), A j * B (-j) = 0 := by
    intro j
    dsimp only [A, B]
    split
    next hp =>
      split
      next hq =>
        have : NeZero j := ⟨fun hj => by simp [hj] at hp⟩
        apply (hc (from_pair (p := j.val) (q := (-j).val)
          ⟨hp.1, hp.2.1⟩ hq ?_ hp.2.2)).elim
        rw [ZMod.val_neg_of_ne_zero]
        have := j.val_lt
        omega
      next => simp
    next => simp
  simp [hz] at h

open scoped Classical

/-- Major frequencies satisfy ‖d k / (2n)‖ ≤ Q/(2n) for some 1 ≤ d ≤ Q,
where the norm denotes distance to the nearest integer. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000 < n → ∀ [NeZero (2*n)],
    let A : ZMod (2*n) → ℂ := fun j =>
      if 5 ≤ j.val ∧ j.val.Prime ∧ (j.val-6).Prime then 1 else 0
    let B : ZMod (2*n) → ℂ := fun j =>
      if 5 ≤ j.val ∧ j.val.Prime then 1 else 0
    let Q := (2*n).log2 ^ 2
    let D := Finset.univ.filter fun k : ZMod (2*n) =>
      ∃ d ∈ Finset.Icc 1 Q, ((d : ZMod (2*n))*k).val ≤ Q ∨ (-((d : ZMod (2*n))*k)).val ≤ Q
    let W := 2 * ((2*n : ℕ) : ℝ)^2 / (Real.log (2*n : ℕ))^3
    W < (∑ k ∈ D, ZMod.dft A k * ZMod.dft B k).re

/-- One-sided cancellation on the complementary frequencies. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000000 < n → ∀ [NeZero (2*n)],
    let A : ZMod (2*n) → ℂ := fun j =>
      if 5 ≤ j.val ∧ j.val.Prime ∧ (j.val-6).Prime then 1 else 0
    let B : ZMod (2*n) → ℂ := fun j =>
      if 5 ≤ j.val ∧ j.val.Prime then 1 else 0
    let Q := (2*n).log2 ^ 2
    let D := Finset.univ.filter fun k : ZMod (2*n) =>
      ∃ d ∈ Finset.Icc 1 Q, ((d : ZMod (2*n))*k).val ≤ Q ∨ (-((d : ZMod (2*n))*k)).val ≤ Q
    let W := 2 * ((2*n : ℕ) : ℝ)^2 / (Real.log (2*n : ℕ))^3
    (-W ≤ (∑ k ∈ Dᶜ, ZMod.dft A k * ZMod.dft B k).re)

theorem main : H1 → H2 → OMA.R_oeis_a319178_R1.H2 := by
  intro h1 h2 n hn
  rcases le_or_gt n 2000000 with he | he
  · exact initial_range n hn he
  have : NeZero (2*n) := ⟨by omega⟩
  let A : ZMod (2*n) → ℂ := fun j =>
    if 5 ≤ j.val ∧ j.val.Prime ∧ (j.val-6).Prime then 1 else 0
  let B : ZMod (2*n) → ℂ := fun j =>
    if 5 ≤ j.val ∧ j.val.Prime then 1 else 0
  let Q := (2*n).log2 ^ 2
  let D := Finset.univ.filter fun k : ZMod (2*n) =>
    ∃ d ∈ Finset.Icc 1 Q, ((d : ZMod (2*n))*k).val ≤ Q ∨ (-((d : ZMod (2*n))*k)).val ≤ Q
  let W := 2 * ((2*n : ℕ) : ℝ)^2 / (Real.log (2*n : ℕ))^3
  have ha : W < (∑ k ∈ D, ZMod.dft A k * ZMod.dft B k).re := h1 n he
  have hb : -W ≤ (∑ k ∈ Dᶜ, ZMod.dft A k * ZMod.dft B k).re := h2 n he
  apply spectrum n
  change 0 < (∑ k : ZMod (2*n), ZMod.dft A k * ZMod.dft B k).re
  rw [← Finset.sum_add_sum_compl D, Complex.add_re]
  linarith only [ha, hb]

end OMA.R_oeis_a319178_R1_H2_R3

