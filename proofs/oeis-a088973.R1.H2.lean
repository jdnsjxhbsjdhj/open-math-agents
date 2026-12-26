import OMAReductions.R_oeis_a088973_R1

-- Source: proofs/OeisA247824.conjecture_1.R1.H1.R1.H3.R1.H1.R1.H4.lean
-- Credit: @para1lel

/-!
Proof of `oeis-a088973.R1.H2`: for every `10 ≤ n < 100`, there is a twin prime pair `(p, p + 2)`
with `p % 6 = 5` inside `[pips4 n, pips4 (n + 1)]`.

Adapts the `bands`/`stripeFor`/`pop`/`roughMask` odd-bitmask sieve from `@para1lel`'s `RankBands`:
1. `bit_sieve` at `N = 2504` certifies all 368 primes `≤ 2503` (`primes2503`) and handles all
   small `primeAt` lookups `q ≤ 2503`.
2. For `1253 ≤ k ≤ 3132504` (`2505 ≤ 2*k - 1 < 2503^2`), `roughMask` with `primes2503` has bit
   `k - l` set iff `2*k - 1` is prime, and `Nat.count Nat.Prime (2*k) = 367 + theta 2503 k`.
3. Precomputing the 367 odd prime stripes once for page width `W = 97800`, four 8-page sweeps
   certify all intermediate prime ranks `primeAt^[4] n` (`10 ≤ n ≤ 100`) and all 90 twin prime
   pairs `(p, p + 2)` (`p ≤ 6255419`) with their exact prime-counting brackets in a single pass.
-/

namespace OeisA088973H2

open Finset OMA.S_oeis_a088973

/-! ### Bitmask sieve and popcount primitives (adapted from RankBands) -/

theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2 ^ d) ^ L - 1) / (2 ^ d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2 ^ d := (show 2 ≤ 2 ^ 1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2 ^ d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2 ^ d) ^ (N / d + 1) - 1) / (2 ^ d - 1)) <<< (2 * d)
      B ^^^ (B &&& M)) ((2 ^ N - 1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2 ^ d) ^ (N / d + 1) - 1) / (2 ^ d - 1)) <<< (2 * d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2 * d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2 ^ d) ^ (N / d + 1) - 1) / (2 ^ d - 1)) <<< (2 * d)).testBit i = true ↔
          2 * d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2 * d := dvd_mul_left _ _
        exact ⟨fun ⟨a, b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a, b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2 ^ N - 1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3 : ℕ) = 2 ^ 2 - 1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega

theorem column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2 ^ 16) ^ L - 1) / (2 ^ 16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16 * i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2 ^ 16) ^ (L + 1) - 1) / (2 ^ 16 - 1)) =
        2 ^ 16 * ((x / 2 ^ 16) &&& (((2 ^ 16) ^ L - 1) / (2 ^ 16 - 1))) + x % 2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2 : ℕ) ^ 16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2 ^ 16),
        Nat.testBit_two_pow_mul_add _ (show x % 2 < 2 ^ 16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i; simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2 ^ 16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16 * i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

theorem columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2 ^ 16) ^ L - 1) / (2 ^ 16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16 * L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16 * i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16 * i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16 * i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]

def bands (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let x := bands d k
    x ||| (x <<< (d <<< k))

def stripeFor (n d : ℕ) := bands d ((n / d + 1).log2 + 1)

theorem bands_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (bands d k).testBit j = true ↔ j < d * 2 ^ k ∧ d ∣ j := by
  induction k generalizing j with
  | zero =>
    rw [bands, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    exact ⟨fun e => e.symm ▸ ⟨hd, dvd_zero _⟩, fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ k ih =>
    rw [bands, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_iff, Nat.shiftLeft_eq, ih, ih, pow_succ, ← mul_assoc]
    have hdv : d ∣ d * 2 ^ k := dvd_mul_right _ _
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
      · exact ⟨by omega, b⟩
      · exact ⟨by omega, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add c hdv⟩
    · rintro ⟨a, b⟩
      by_cases h : j < d * 2 ^ k
      · exact Or.inl ⟨h, b⟩
      · exact Or.inr ⟨by omega, by omega, Nat.dvd_sub b hdv⟩

lemma stripeFor_bit {d S x : ℕ} (hd : 0 < d) (hx : x < S + d) :
    (stripeFor S d).testBit x = true ↔ d ∣ x := by
  rw [stripeFor, bands_bit hd, and_iff_right_iff_imp]
  intro
  have h := Nat.lt_log2_self (n := S / d + 1)
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ, Nat.mul_succ] at h'
  exact hx.trans_le (by have := Nat.lt_mul_div_succ S hd; rw [Nat.mul_succ] at this; omega)

def pop (b n : ℕ) : ℕ :=
  let x := b % 2 ^ n
  let L := n / 16 + 1
  let mask := ((2 ^ 16) ^ L - 1) / (2 ^ 16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

lemma pop_spec {b n S : ℕ} {p : ℕ → Prop} [DecidablePred p] (hS : S ≤ 1000000)
    (hn : n ≤ S) (hb : ∀ i < S, b.testBit i = true ↔ p i) :
    pop b n = Nat.count p n := by
  unfold pop
  rw [columns _ _ (by omega), Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_iff]
  by_cases hi : i < n
  · rw [hb i (hi.trans_le hn)]
    simp [hi, show i < 16 * (n / 16 + 1) by omega]
  · simp [hi]

private def theta (y n : ℕ) :=
  ((Icc 1 n).filter (fun k => ∀ d ∈ Nat.primesLE y, ¬ d ∣ 2 * k - 1)).card

private lemma odd_hit {d k : ℕ} (hd : d.Prime) (hk : 0 < k) :
    2 < d ∧ d ∣ k + d / 2 ↔ d ∣ 2 * k - 1 := by
  rcases hd.eq_two_or_odd with e | e
  · subst d; omega
  have htwo := hd.two_le
  have h2 : 2 < d := by omega
  have ne : ¬ d ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
  have eh : 2 * (k + d / 2) = d + (2 * k - 1) := by omega
  rw [and_iff_right h2, ← Nat.dvd_add_right (c := 2 * k - 1) (dvd_refl d), ← eh, hd.dvd_mul, or_iff_right ne]

def roughMask (ds : List ℕ) (l w : ℕ) :=
  let x := ds.foldl (fun b d => b ||| (if 2 < d then stripeFor w d >>> ((l + d / 2) % d) else 0)) 0
  let mask := 2 ^ w - 1
  mask ^^^ (mask &&& x)

def roughMaskFast (st : List (ℕ × ℕ)) (l w : ℕ) :=
  let x := st.foldl (fun b p => b ||| (p.2 >>> ((l + p.1 / 2) % p.1))) 0
  let mask := 2 ^ w - 1
  mask ^^^ (mask &&& x)

lemma roughMaskFast_eq (ds : List ℕ) (l w : ℕ) (hodd : ∀ d ∈ ds, 2 < d) :
    roughMaskFast (ds.map (fun d => (d, stripeFor w d))) l w = roughMask (2 :: ds) l w := by
  unfold roughMaskFast roughMask
  simp only [List.foldl_cons, show ¬ (2 < 2) by decide, ↓reduceIte, Nat.or_zero]
  congr 2
  have hfold : ∀ (l' : List ℕ) (hl' : ∀ d ∈ l', 2 < d) (acc : ℕ),
      (l'.map (fun d => (d, stripeFor w d))).foldl
        (fun b p => b ||| (p.2 >>> ((l + p.1 / 2) % p.1))) acc =
      l'.foldl (fun b d => b ||| (if 2 < d then stripeFor w d >>> ((l + d / 2) % d) else 0)) acc := by
    intro l'
    induction l' with
    | nil => intro _ _; rfl
    | cons d xs ih =>
      intro hl' acc
      have hd : 2 < d := hl' d List.mem_cons_self
      simp only [List.map_cons, List.foldl_cons, hd, ↓reduceIte]
      exact ih (fun e he => hl' e (List.mem_cons_of_mem d he)) _
  exact hfold ds hodd 0

def mkStripes (w : ℕ) (ds : List ℕ) : List (ℕ × ℕ) :=
  ds.foldl (fun acc d => (d, stripeFor w d) :: acc) []

lemma mkStripes_eq (w : ℕ) (ds : List ℕ) :
    mkStripes w ds = ds.reverse.map (fun d => (d, stripeFor w d)) := by
  unfold mkStripes
  have h : ∀ (l : List ℕ) (acc : List (ℕ × ℕ)),
      l.foldl (fun a d => (d, stripeFor w d) :: a) acc =
        l.reverse.map (fun d => (d, stripeFor w d)) ++ acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons d xs ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_singleton,
        List.append_assoc, List.singleton_append]
      exact ih _
  rw [h ds [], List.append_nil]

lemma roughMaskFast_mkStripes (ds : List ℕ) (l w : ℕ) (hodd : ∀ d ∈ ds, 2 < d) :
    roughMaskFast (mkStripes w ds) l w = roughMask (2 :: ds.reverse) l w := by
  rw [mkStripes_eq]
  exact roughMaskFast_eq ds.reverse l w (fun d hd => hodd d (List.mem_reverse.mp hd))

private lemma rough_bit {ds : List ℕ} {u l w i : ℕ}
    (h : ds.toFinset = Nat.primesLE u) (hl : 1 ≤ l) (hi : i < w) :
    (roughMask ds l w).testBit i = true ↔ ∀ p ∈ Nat.primesLE u, ¬ p ∣ 2 * (l + i) - 1 := by
  have good : ∀ d ∈ ds, d.Prime := by
    intro d hd
    have hb : d ∈ Nat.primesLE u := h ▸ List.mem_toFinset.mpr hd
    exact (Nat.mem_primesLE.mp hb).2
  have aux (xs : List ℕ) (pos : ∀ p ∈ xs, p.Prime) (B : ℕ) :
      (xs.foldl (fun b d => b ||| (if 2 < d then stripeFor w d >>> ((l + d / 2) % d) else 0)) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ d ∈ xs, ¬ d ∣ 2 * (l + i) - 1 := by
    induction xs generalizing B with
    | nil => simp
    | cons d xs ih =>
      have hd := pos d List.mem_cons_self
      have hit : (if 2 < d then stripeFor w d >>> ((l + d / 2) % d) else 0).testBit i = true ↔
          d ∣ 2 * (l + i) - 1 := by
        rw [← odd_hit hd (by omega)]
        split_ifs with he
        · rw [and_iff_right he, Nat.testBit_shiftRight, stripeFor_bit hd.pos
            (by have := Nat.mod_lt (l + d / 2) hd.pos; omega)]
          have e : l + i + d / 2 = (l + d / 2) % d + i + d * ((l + d / 2) / d) := by
            have := Nat.mod_add_div (l + d / 2) d; omega
          rw [e, Nat.dvd_add_left (dvd_mul_right d _)]
        · simp [he]
      rw [List.foldl_cons, ih (fun e he => pos e (List.mem_cons_of_mem d he)),
        Nat.testBit_or, Bool.or_eq_false_iff, List.forall_mem_cons, ← hit]
      simp [and_assoc]
  unfold roughMask
  rw [Nat.testBit_xor, Nat.testBit_land, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  simp only [Bool.true_and, Bool.true_xor, ← h, List.mem_toFinset]
  rw [Bool.not_eq_true', aux ds good]; simp

private lemma page {ds : List ℕ} {u l w n : ℕ} (h : ds.toFinset = Nat.primesLE u)
    (hw : w ≤ 1000000) (hn : n ≤ w) (hl : 1 ≤ l) :
    theta u (l + n - 1) = theta u (l - 1) + pop (roughMask ds l w) n := by
  let p := fun k => ∀ d ∈ Nat.primesLE u, ¬ d ∣ 2 * k - 1
  have eq (m : ℕ) (hm : 1 ≤ m) : theta u (m - 1) + (if p 0 then 1 else 0) = Nat.count p m := by
    have h0 : (range m).filter p = (insert 0 (Icc 1 (m - 1))).filter p := by
      congr 1; ext k; simp; omega
    rw [Nat.count_eq_card_filter_range, h0, filter_insert]
    unfold theta
    split_ifs with hb
    · rw [card_insert_of_notMem (by simp)]
    · exact (add_zero _).symm
  rw [pop_spec (p := fun i => p (l + i)) hw hn (fun _ hi => rough_bit h hl hi)]
  have h1 := eq (l + n) (by omega)
  rw [Nat.count_add] at h1
  have h2 := eq l hl
  omega

/-! ### Base primes ≤ 2503 -/

def ds0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def sieve0 : ℕ :=
  ds0.foldl (fun B d =>
    let M := (((2 ^ d) ^ (2504 / d + 1) - 1) / (2 ^ d - 1)) <<< (2 * d)
    B ^^^ (B &&& M)) ((2 ^ 2504 - 1) ^^^ 3)

lemma sieve0_spec {i : ℕ} (hi : i < 2504) : sieve0.testBit i = true ↔ i.Prime := by
  apply bit_sieve 2504 ds0
  · intro p hp hsq
    have hp51 : p < 51 := by nlinarith
    have hcheck : ∀ q < 51, q.Prime → q ∈ ds0 := by decide +kernel
    exact hcheck p hp51 hp
  · decide +kernel
  · exact hi

lemma pop_sieve0 {n : ℕ} (hn : n ≤ 2504) : pop sieve0 n = Nat.count Nat.Prime n :=
  pop_spec (S := 2504) (by omega) hn (fun _ hi => sieve0_spec hi)

def oddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503]

def primes2503 : List ℕ := 2 :: oddPrimes

lemma oddPrimes_gt2 : ∀ d ∈ oddPrimes, 2 < d := by decide +kernel

lemma primes2503_eq : primes2503.toFinset = Nat.primesLE 2503 := by
  have hnodup : primes2503.Nodup := by decide +kernel
  have hlen : primes2503.length = 368 := by decide +kernel
  have hall : primes2503.all (fun p => decide (p < 2504) && sieve0.testBit p) = true := by
    decide +kernel
  have hcnt : pop sieve0 2504 = 368 := by decide +kernel
  have hsub : primes2503.toFinset ⊆ Nat.primesLE 2503 := by
    intro p hp
    have hmem := List.mem_toFinset.mp hp
    have h1 := List.all_eq_true.mp hall p hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact Nat.mem_primesLE.mpr ⟨by omega, (sieve0_spec h1.1).mp h1.2⟩
  have hcard1 : primes2503.toFinset.card = 368 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hcard2 : (Nat.primesLE 2503).card = 368 := by
    have h1 : (Nat.primesLE 2503).card = Nat.count Nat.Prime 2504 := by
      rw [Nat.count_eq_card_filter_range]
      exact congrArg Finset.card (by
        ext p
        simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨a, b⟩ => ⟨by omega, b⟩, fun ⟨a, b⟩ => ⟨by omega, b⟩⟩)
    rw [h1, ← pop_sieve0 le_rfl, hcnt]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

lemma rough_prime_iff {k : ℕ} (hklo : 1253 ≤ k) (hkhi : k ≤ 3132504) :
    (∀ d ∈ Nat.primesLE 2503, ¬ d ∣ 2 * k - 1) ↔ (2 * k - 1).Prime := by
  constructor
  · intro hrough
    by_contra hnp
    have hmin_p : (2 * k - 1).minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_sq : (2 * k - 1).minFac ^ 2 ≤ 2 * k - 1 := Nat.minFac_sq_le_self (by omega) hnp
    have hmin_le : (2 * k - 1).minFac ≤ 2503 := by
      by_contra hgt
      have h1 : 2504 ≤ (2 * k - 1).minFac := by omega
      have h2 : 2504 ^ 2 ≤ (2 * k - 1).minFac ^ 2 := Nat.pow_le_pow_left h1 2
      omega
    exact hrough _ (Nat.mem_primesLE.mpr ⟨hmin_le, hmin_p⟩) (Nat.minFac_dvd _)
  · intro hp d hd hdvd
    obtain ⟨dle, dp⟩ := Nat.mem_primesLE.mp hd
    rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1
    · have := dp.two_le; omega
    · omega

lemma theta_1252 : theta 2503 1252 = 1 := by
  unfold theta
  have heq : (Icc 1 1252).filter (fun k => ∀ d ∈ Nat.primesLE 2503, ¬ d ∣ 2 * k - 1) = {1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk1, hk2⟩, hrough⟩
      by_contra hne
      have hmin_p : (2 * k - 1).minFac.Prime := Nat.minFac_prime (by omega)
      have hmin_le : (2 * k - 1).minFac ≤ 2503 :=
        (Nat.minFac_le (by omega)).trans (by omega)
      exact hrough _ (Nat.mem_primesLE.mpr ⟨hmin_le, hmin_p⟩) (Nat.minFac_dvd _)
    · rintro rfl
      refine ⟨⟨le_rfl, by omega⟩, fun d hd hdvd => ?_⟩
      exact (Nat.mem_primesLE.mp hd).2.not_dvd_one hdvd
  rw [heq, Finset.card_singleton]

lemma count_two_mul_eq_theta {m : ℕ} (hmlo : 1252 ≤ m) (hmhi : m ≤ 3132504) :
    Nat.count Nat.Prime (2 * m) = 367 + theta 2503 m := by
  have h2504 : Nat.count Nat.Prime 2504 = 368 := by
    rw [← pop_sieve0 le_rfl]; decide +kernel
  have hsplit_c : Nat.count Nat.Prime (2 * m) =
      368 + ((Ico 2504 (2 * m)).filter Nat.Prime).card := by
    rw [← h2504, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range,
      Finset.range_eq_Ico, Finset.range_eq_Ico]
    have hunion : Ico 0 (2 * m) = Ico 0 2504 ∪ Ico 2504 (2 * m) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (by omega)).symm
    have hdisj : Disjoint (Ico 0 2504) (Ico 2504 (2 * m)) := by
      rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Ico] at hx hy; omega
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hbij : ((Ico 2504 (2 * m)).filter Nat.Prime).card =
      ((Icc 1253 m).filter (fun k => ∀ d ∈ Nat.primesLE 2503, ¬ d ∣ 2 * k - 1)).card := by
    symm
    refine Finset.card_bij (fun k _ => 2 * k - 1) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
      exact ⟨by omega, (rough_prime_iff hk.1.1 (hk.1.2.trans hmhi)).mp hk.2⟩
    · intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
      omega
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp
      have hodd : p % 2 = 1 := by
        rcases hp.2.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      refine ⟨(p + 1) / 2, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [rough_prime_iff (by omega) (by omega), show 2 * ((p + 1) / 2) - 1 = p by omega]
      exact hp.2
  have htheta_split : theta 2503 m =
      theta 2503 1252 + ((Icc 1253 m).filter (fun k => ∀ d ∈ Nat.primesLE 2503, ¬ d ∣ 2 * k - 1)).card := by
    unfold theta
    have hunion : Icc 1 m = Icc 1 1252 ∪ Icc 1253 m := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Icc 1 1252) (Icc 1253 m) := by
      rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Icc] at hx hy; omega
    rw [hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [theta_1252] at htheta_split
  omega

/-! ### Multi-page checker with precomputed stripes -/

abbrev Query := ℕ × ℕ × Bool × Bool

def checkPageQs (b l w prev : ℕ) (qs : List Query) : Bool :=
  qs.all fun q =>
    let k := q.1
    let c := q.2.1
    let cp1 := q.2.2.1
    let cp2 := q.2.2.2
    decide (l ≤ k) && decide (k < l + w) &&
      (prev + pop b (k + 1 - l) == c) &&
      (!cp1 || b.testBit (k - l)) &&
      (!cp2 || (decide (k + 1 < l + w) && b.testBit (k + 1 - l)))

def checkPages (st : List (ℕ × ℕ)) (w : ℕ) : ℕ → ℕ → ℕ → ℕ → List Query → Bool
  | 0, _, prev, target, qs => qs.isEmpty && (prev == target)
  | n + 1, l, prev, target, qs =>
    let b := roughMaskFast st l w
    let hd := qs.takeWhile (fun q => decide (q.1 < l + w))
    let tl := qs.dropWhile (fun q => decide (q.1 < l + w))
    checkPageQs b l w prev hd && checkPages st w n (l + w) (prev + pop b w) target tl

def QueryOK (q : Query) : Prop :=
  theta 2503 q.1 = q.2.1 ∧
  (q.2.2.1 = true → ∀ d ∈ Nat.primesLE 2503, ¬ d ∣ 2 * q.1 - 1) ∧
  (q.2.2.2 = true → ∀ d ∈ Nat.primesLE 2503, ¬ d ∣ 2 * (q.1 + 1) - 1)

lemma primes2503_rev_eq : (2 :: oddPrimes.reverse).toFinset = Nat.primesLE 2503 := by
  rw [← primes2503_eq]
  ext x
  simp [primes2503]

lemma checkPageQs_ok {ds : List ℕ} (hds : ds.toFinset = Nat.primesLE 2503) {l w prev : ℕ}
    (hw : w ≤ 1000000) (hl : 1 ≤ l)
    (hprev : theta 2503 (l - 1) = prev) {qs : List Query}
    (h : checkPageQs (roughMask ds l w) l w prev qs = true) :
    ∀ q ∈ qs, QueryOK q := by
  intro q hq
  have h1 := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    beq_iff_eq] at h1
  obtain ⟨⟨⟨⟨hlo, hhi⟩, hpop⟩, hcp1⟩, hcp2⟩ := h1
  refine ⟨?_, ?_, ?_⟩
  · have hp := page hds hw (n := q.1 + 1 - l) (by omega) hl
    rw [show l + (q.1 + 1 - l) - 1 = q.1 by omega, hprev] at hp
    omega
  · intro ht
    rcases hcp1 with hf | hbit
    · rw [ht] at hf; exact absurd hf (by decide)
    · have hrb := (rough_bit hds hl (i := q.1 - l) (by omega)).mp hbit
      rwa [show l + (q.1 - l) = q.1 by omega] at hrb
  · intro ht
    rcases hcp2 with hf | ⟨hhi2, hbit⟩
    · rw [ht] at hf; exact absurd hf (by decide)
    · have hrb := (rough_bit hds hl (i := q.1 + 1 - l) (by omega)).mp hbit
      rwa [show l + (q.1 + 1 - l) = q.1 + 1 by omega] at hrb

lemma checkPages_ok {w : ℕ} (hw : w ≤ 1000000) :
    ∀ n l prev target qs, 1 ≤ l → theta 2503 (l - 1) = prev →
      checkPages (mkStripes w oddPrimes) w n l prev target qs = true →
      theta 2503 (l + n * w - 1) = target ∧ ∀ q ∈ qs, QueryOK q := by
  intro n
  induction n with
  | zero =>
    intro l prev target qs _ hprev h
    simp only [checkPages, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨by simpa using hprev, by simp⟩
  | succ n ih =>
    intro l prev target qs hl hprev h
    unfold checkPages at h
    simp only [Bool.and_eq_true] at h
    rw [roughMaskFast_mkStripes oddPrimes l w oddPrimes_gt2] at h
    have hhd := checkPageQs_ok primes2503_rev_eq hw hl hprev h.1
    have hnext_theta : theta 2503 (l + w - 1) = prev + pop (roughMask (2 :: oddPrimes.reverse) l w) w := by
      have hp := page primes2503_rev_eq hw le_rfl hl
      rwa [hprev] at hp
    obtain ⟨htarg, htl⟩ := ih (l + w) (prev + pop (roughMask (2 :: oddPrimes.reverse) l w) w) target
      (qs.dropWhile (fun q => decide (q.1 < l + w))) (by omega) hnext_theta h.2
    refine ⟨?_, ?_⟩
    · rwa [show l + w + n * w - 1 = l + (n + 1) * w - 1 by rw [Nat.add_mul, one_mul]; omega] at htarg
    · intro q hq
      have hsplit := List.takeWhile_append_dropWhile (p := fun q : Query => decide (q.1 < l + w)) (l := qs)
      rw [← hsplit, List.mem_append] at hq
      rcases hq with h1 | h2
      · exact hhd q h1
      · exact htl q h2

def runChunk (n l prev target : ℕ) (qs : List Query) : Bool :=
  let st := mkStripes 97800 oddPrimes
  checkPages st 97800 n l prev target qs

lemma runChunk_ok (n l prev target : ℕ) (qs : List Query)
    (hl : 1 ≤ l) (hprev : theta 2503 (l - 1) = prev)
    (h : runChunk n l prev target qs = true) :
    theta 2503 (l + n * 97800 - 1) = target ∧ ∀ q ∈ qs, QueryOK q :=
  checkPages_ok (w := 97800) (by omega) n l prev target qs hl hprev h

/-! ### Four 8-page certified query chunks up to k = 3,130,852 -/

def qs0 : List Query := [
  (1275, 6, true, false), (1305, 12, true, false), (1324, 16, true, false), (1342, 22, true, false), (1360, 30, true, false), (1375, 34, true, false),
  (1402, 42, true, false), (1449, 52, true, false), (1455, 54, true, false), (1501, 64, true, false), (1510, 66, true, false), (1534, 72, true, false),
  (1555, 76, true, false), (1585, 82, true, false), (1615, 90, true, false), (1630, 94, true, false), (1650, 96, true, false), (1660, 100, true, false),
  (1704, 112, true, false), (1735, 120, true, false), (1759, 124, true, false), (1780, 132, true, false), (1797, 136, true, false), (1819, 142, true, false),
  (1867, 154, true, false), (1881, 156, true, false), (1956, 174, true, false), (1972, 180, true, false), (2046, 196, true, false), (2137, 220, true, false),
  (2199, 232, true, false), (2275, 250, true, false), (2691, 342, true, false), (2812, 372, true, false), (2935, 406, true, false), (3057, 430, true, false),
  (3331, 492, true, false), (3412, 510, true, false), (3597, 552, true, false), (3804, 600, true, false), (3921, 624, true, false), (4111, 664, true, false),
  (4264, 696, true, false), (4360, 720, true, false), (4660, 786, true, false), (4731, 804, true, false), (4870, 834, true, false), (4930, 850, true, false),
  (5316, 930, true, false), (5872, 1042, true, false), (5977, 1066, true, false), (6049, 1080, true, false), (6151, 1104, true, false), (6274, 1132, true, false),
  (6382, 1156, true, false), (6735, 1230, true, false), (6855, 1254, true, false), (7089, 1302, true, false), (7362, 1356, true, false), (7434, 1374, true, false),
  (7650, 1420, true, false), (7821, 1456, true, false), (7912, 1480, true, false), (8260, 1546, true, false), (8814, 1660, true, false), (8994, 1696, true, false),
  (9075, 1714, true, false), (9156, 1732, true, false), (9789, 1854, true, false), (10032, 1902, true, false), (10387, 1974, true, false), (10450, 1984, true, false),
  (10590, 2014, true, false), (10765, 2050, true, false), (11047, 2110, true, false), (11406, 2182, true, false), (11716, 2242, true, false), (11901, 2280, true, false),
  (12054, 2316, true, false), (12255, 2352, true, false), (12430, 2382, true, false), (12712, 2436, true, false), (13186, 2530, true, false), (13245, 2542, true, false),
  (13729, 2634, true, false), (13845, 2652, true, false), (14055, 2700, true, false), (14287, 2742, true, false), (14577, 2802, true, false), (14902, 2862, true, false),
  (15067, 2892, true, false), (15279, 2932, true, false), (15391, 2952, true, false), (15834, 3040, true, false), (16171, 3102, true, false), (16399, 3150, true, false),
  (16602, 3192, true, false), (16785, 3226, true, false), (16984, 3270, true, false), (17512, 3366, true, false), (17656, 3394, true, false), (18444, 3544, true, false),
  (18609, 3576, true, false), (19417, 3724, true, false), (20410, 3906, true, false), (21022, 4030, true, false), (21826, 4182, true, false), (23694, 4519, true, true),
  (26356, 5014, true, false), (27676, 5256, true, false), (28972, 5502, true, false), (30324, 5746, true, false), (31464, 5945, true, true), (33426, 6294, true, false),
  (34320, 6456, true, false), (36364, 6826, true, false), (38716, 7240, true, false), (40036, 7474, true, false), (40224, 7507, true, true), (42174, 7854, true, false),
  (43902, 8160, true, false), (45012, 8352, true, false), (46191, 8556, true, true), (48399, 8952, true, false), (49260, 9094, true, false), (50851, 9372, true, false),
  (51535, 9492, true, false), (52236, 9606, true, true), (56065, 10264, true, false), (62385, 11348, true, true), (62557, 11376, true, false), (63822, 11586, true, false),
  (64615, 11730, true, false), (65854, 11934, true, false), (67299, 12180, true, false), (68539, 12396, true, false), (72774, 13102, true, false), (74220, 13342, true, false),
  (76209, 13691, true, true), (76939, 13810, true, false), (80242, 14356, true, false), (81129, 14500, true, false), (83725, 14932, true, false), (85380, 15196, true, true),
  (85849, 15274, true, false), (86934, 15456, true, false), (91131, 16152, true, false), (97839, 17260, true, false), (98385, 17351, true, true), (100009, 17620, true, false),
  (101001, 17782, true, false), (102034, 17944, true, false), (109807, 19210, true, false), (112752, 19696, true, false), (114795, 20031, true, true), (117147, 20406, true, false),
  (117946, 20532, true, false), (119745, 20812, true, false), (121891, 21162, true, false), (122565, 21275, true, true), (125376, 21726, true, false), (129829, 22444, true, false),
  (133720, 23064, true, false), (134259, 23153, true, true), (135970, 23434, true, false), (137919, 23740, true, false), (140457, 24142, true, false), (142596, 24492, true, false),
  (146245, 25056, true, false), (150876, 25775, true, true), (152277, 26004, true, false), (153000, 26122, true, false), (159106, 27090, true, false), (160509, 27322, true, false),
  (163102, 27742, true, false), (166050, 28206, true, false), (167586, 28447, true, true), (169801, 28786, true, false), (173925, 29436, true, false), (176004, 29766, true, false),
  (178737, 30190, true, false), (180147, 30414, true, false), (185991, 31300, true, false), (188445, 31693, true, true), (190279, 31974, true, false), (193201, 32430, true, false),
  (195856, 32836, true, false), (198135, 33202, true, false), (200760, 33600, true, false), (207627, 34656, true, false), (209481, 34944, true, false), (211275, 35213, true, true),
  (219679, 36520, true, false), (227106, 37657, true, true), (238905, 39467, true, true), (249345, 41066, true, true), (258621, 42477, true, true), (294084, 47857, true, true),
  (333216, 53684, true, true), (350679, 56273, true, true), (368565, 58946, true, true), (398754, 63404, true, true), (425901, 67384, true, true), (446046, 70342, true, true),
  (476334, 74735, true, true), (501675, 78388, true, true), (525576, 81841, true, true), (552531, 85718, true, true), (572220, 88544, true, true), (603720, 93082, true, true),
  (633381, 97307, true, true), (650574, 99737, true, true), (666636, 102011, true, true), (703626, 107244, true, true), (782154, 118293, true, true)
]

def qs1 : List Query := [
  (837444, 126012, true, true), (852294, 128090, true, true), (866826, 130092, true, true), (886200, 132764, true, true), (905484, 135474, true, true), (944826, 140954, true, true),
  (985944, 146612, true, true), (1016181, 150810, true, true), (1059939, 156811, true, true), (1090461, 161015, true, true), (1115910, 164474, true, true), (1150599, 169232, true, true),
  (1174236, 172410, true, true), (1213134, 177705, true, true), (1293564, 188643, true, true), (1359069, 197512, true, true), (1382604, 200654, true, true), (1397634, 202665, true, true),
  (1463400, 211555, true, true), (1543050, 222196, true, true)
]

def qs2 : List Query := [
  (1597881, 229551, true, true), (1636419, 234732, true, true), (1655925, 237328, true, true), (1685649, 241262, true, true), (1728285, 246972, true, true), (1788471, 254831, true, true),
  (1851135, 263184, true, true), (1897575, 269287, true, true), (1929465, 273532, true, true), (1963554, 278025, true, true), (1999110, 282659, true, true), (2043246, 288513, true, true),
  (2117136, 298205, true, true), (2168910, 304939, true, true), (2221035, 311774, true, true), (2278389, 319262, true, true), (2309091, 323261, true, true)
]

def qs3 : List Query := [
  (2351565, 328809, true, true), (2403150, 335489, true, true), (2463504, 343371, true, true), (2511084, 349566, true, true), (2548569, 354419, true, true), (2580360, 358522, true, true),
  (2636919, 365861, true, true), (2715006, 375923, true, true), (2771001, 383117, true, true), (2814825, 388717, true, true), (2853165, 393646, true, true), (2891475, 398540, true, true),
  (2965326, 408067, true, true), (3033330, 416745, true, true), (3127710, 428798, true, true)
]

private lemma chunk0_dec : runChunk 8 1253 1 118516 qs0 = true := by
  decide +kernel

lemma chunk0_res : theta 2503 783652 = 118516 ∧ ∀ q ∈ qs0, QueryOK q :=
  runChunk_ok 8 1253 1 118516 qs0 (by omega) theta_1252 chunk0_dec

private lemma chunk1_dec : runChunk 8 783653 118516 225287 qs1 = true := by
  decide +kernel

lemma chunk1_res : theta 2503 1566052 = 225287 ∧ ∀ q ∈ qs1, QueryOK q :=
  runChunk_ok 8 783653 118516 225287 qs1 (by omega) (chunk0_res).1 chunk1_dec

private lemma chunk2_dec : runChunk 8 1566053 225287 328406 qs2 = true := by
  decide +kernel

lemma chunk2_res : theta 2503 2348452 = 328406 ∧ ∀ q ∈ qs2, QueryOK q :=
  runChunk_ok 8 1566053 225287 328406 qs2 (by omega) (chunk1_res).1 chunk2_dec

private lemma chunk3_dec : runChunk 8 2348453 328406 429202 qs3 = true := by
  decide +kernel

lemma chunk3_res : theta 2503 3130852 = 429202 ∧ ∀ q ∈ qs3, QueryOK q :=
  runChunk_ok 8 2348453 328406 429202 qs3 (by omega) (chunk2_res).1 chunk3_dec

def allQs : List Query := qs0 ++ qs1 ++ qs2 ++ qs3

lemma allQs_ok : ∀ q ∈ allQs, QueryOK q := by
  intro q hq
  simp only [allQs, List.mem_append] at hq
  rcases hq with ((h | h) | h) | h
  · exact chunk0_res.2 q h
  · exact chunk1_res.2 q h
  · exact chunk2_res.2 q h
  · exact chunk3_res.2 q h

/-! ### Prime rank bridge -/

lemma primeAt_eq_of_count {k p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = k - 1) :
    primeAt k = p := by
  unfold primeAt
  rw [← hc]
  exact Nat.nth_count hp

lemma primeAt_le_of_count {k M : ℕ} (hk : 1 ≤ k) (hc : k ≤ Nat.count Nat.Prime (M + 1)) :
    primeAt k ≤ M := by
  unfold primeAt
  have hlt : Nat.nth Nat.Prime (k - 1) < M + 1 := Nat.nth_lt_of_lt_count (by omega)
  omega

lemma le_primeAt_of_count {k M : ℕ} (hk : 1 ≤ k) (hc : Nat.count Nat.Prime M < k) :
    M ≤ primeAt k := by
  unfold primeAt
  by_contra hlt
  have hle : Nat.nth Nat.Prime (k - 1) + 1 ≤ M := by omega
  have hp : (Nat.nth Nat.Prime (k - 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (k - 1)
  have hcnt : Nat.count Nat.Prime (Nat.nth Nat.Prime (k - 1) + 1) = k := by
    rw [Nat.count_succ, if_pos hp, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    omega
  have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime (k - 1) + 1) ≤ Nat.count Nat.Prime M :=
    Nat.count_monotone Nat.Prime hle
  omega

lemma primeAt_of_query {k c : ℕ} {b2 : Bool} (hmem : (k, c, true, b2) ∈ allQs)
    (hlo : 1253 ≤ k) (hhi : k ≤ 3132504) :
    primeAt (367 + c) = 2 * k - 1 := by
  obtain ⟨ht, hp1, _⟩ := allQs_ok _ hmem
  have hp : (2 * k - 1).Prime := (rough_prime_iff hlo hhi).mp (hp1 rfl)
  have hcnt2k : Nat.count Nat.Prime (2 * k) = 367 + c := by
    rw [count_two_mul_eq_theta (by omega) hhi, ht]
  have hcnt : Nat.count Nat.Prime (2 * k - 1) = 367 + c - 1 := by
    have hsucc : Nat.count Nat.Prime ((2 * k - 1) + 1) = Nat.count Nat.Prime (2 * k - 1) + 1 := by
      rw [Nat.count_succ, if_pos hp]
    rw [show (2 * k - 1) + 1 = 2 * k by omega] at hsucc
    omega
  exact primeAt_eq_of_count hp hcnt

lemma twin_of_query {k c : ℕ} (hmem : (k, c, true, true) ∈ allQs)
    (hlo : 1253 ≤ k) (hhi : k ≤ 3132503) :
    (2 * k - 1).Prime ∧ (2 * k + 1).Prime ∧
      Nat.count Nat.Prime (2 * k) = 367 + c ∧
      Nat.count Nat.Prime (2 * k + 1) = 367 + c := by
  obtain ⟨ht, hp1, hp2⟩ := allQs_ok _ hmem
  have h1 : (2 * k - 1).Prime := (rough_prime_iff hlo (by omega)).mp (hp1 rfl)
  have h2 : (2 * k + 1).Prime := by
    have h2' := (rough_prime_iff (k := k + 1) (by omega) (by omega)).mp (hp2 rfl)
    rwa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h2'
  have hc1 : Nat.count Nat.Prime (2 * k) = 367 + c := by
    rw [count_two_mul_eq_theta (by omega) (by omega), ht]
  have hnotp : ¬ (2 * k).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp (dvd_mul_right 2 k) with h | h <;> omega
  have hc2 : Nat.count Nat.Prime (2 * k + 1) = 367 + c := by
    simp [Nat.count_succ, hnotp, hc1]
  exact ⟨h1, h2, hc1, hc2⟩

/-! ### Certified small and large primeAt tables -/

def smallIdx : List (ℕ × ℕ) := [

  (10, 29), (11, 31), (12, 37), (13, 41), (14, 43), (15, 47), (16, 53), (17, 59),
  (18, 61), (19, 67), (20, 71), (21, 73), (22, 79), (23, 83), (24, 89), (25, 97),
  (26, 101), (27, 103), (28, 107), (29, 109), (30, 113), (31, 127), (32, 131), (33, 137),
  (34, 139), (35, 149), (36, 151), (37, 157), (38, 163), (39, 167), (40, 173), (41, 179),
  (42, 181), (43, 191), (44, 193), (45, 197), (46, 199), (47, 211), (48, 223), (49, 227),
  (50, 229), (51, 233), (52, 239), (53, 241), (54, 251), (55, 257), (56, 263), (57, 269),
  (58, 271), (59, 277), (60, 281), (61, 283), (62, 293), (63, 307), (64, 311), (65, 313),
  (66, 317), (67, 331), (68, 337), (69, 347), (70, 349), (71, 353), (72, 359), (73, 367),
  (74, 373), (75, 379), (76, 383), (77, 389), (78, 397), (79, 401), (80, 409), (81, 419),
  (82, 421), (83, 431), (84, 433), (85, 439), (86, 443), (87, 449), (88, 457), (89, 461),
  (90, 463), (91, 467), (92, 479), (93, 487), (94, 491), (95, 499), (96, 503), (97, 509),
  (98, 521), (99, 523), (100, 541), (101, 547), (103, 563), (107, 587), (109, 599), (113, 617),
  (127, 709), (131, 739), (137, 773), (139, 797), (149, 859), (151, 877), (157, 919), (163, 967),
  (167, 991), (173, 1031), (179, 1063), (181, 1087), (191, 1153), (193, 1171), (197, 1201), (199, 1217),
  (211, 1297), (223, 1409), (227, 1433), (229, 1447), (233, 1471), (239, 1499), (241, 1523), (251, 1597),
  (257, 1621), (263, 1669), (269, 1723), (271, 1741), (277, 1787), (281, 1823), (283, 1847), (293, 1913),
  (307, 2027), (311, 2063), (313, 2081), (317, 2099), (331, 2221), (337, 2269), (347, 2341), (349, 2351),
  (353, 2381), (359, 2417), (367, 2477)
]

lemma smallIdx_ok : ∀ x ∈ smallIdx, primeAt x.1 = x.2 := by
  have hall : smallIdx.all (fun x =>
      decide (1 ≤ x.1) && decide (x.2 < 2504) && sieve0.testBit x.2 &&
        (pop sieve0 x.2 == x.1 - 1)) = true := by
    decide +kernel
  intro x hx
  have h := List.all_eq_true.mp hall x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨_, hlt⟩, hbit⟩, hpop⟩ := h
  have hp : x.2.Prime := (sieve0_spec hlt).mp hbit
  have hc : Nat.count Nat.Prime x.2 = x.1 - 1 := by
    rw [← pop_sieve0 (by omega)]; exact hpop
  exact primeAt_eq_of_count hp hc

def largeIdx : List (ℕ × ℕ) :=
  allQs.filterMap fun q => if q.2.2.1 then some (367 + q.2.1, 2 * q.1 - 1) else none

lemma largeIdx_ok : ∀ x ∈ largeIdx, primeAt x.1 = x.2 := by
  have hbounds : allQs.all (fun q => decide (1253 ≤ q.1) && decide (q.1 ≤ 3132504)) = true := by
    decide +kernel
  intro x hx
  obtain ⟨q, hqmem, hqeq⟩ := List.mem_filterMap.mp hx
  have hb := List.all_eq_true.mp hbounds q hqmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rcases q with ⟨k, c, b1, b2⟩
  cases b1
  · simp at hqeq
  · simp only [↓reduceIte, Option.some.injEq] at hqeq
    subst hqeq
    exact primeAt_of_query hqmem hb.1 hb.2

def allIdx : List (ℕ × ℕ) := smallIdx ++ largeIdx

lemma allIdx_ok : ∀ x ∈ allIdx, primeAt x.1 = x.2 := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact smallIdx_ok x h
  · exact largeIdx_ok x h

/-! ### Certified 4-step chains and 90 twin-prime witnesses -/

def chain4Table : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [

  (10, 29, 109, 599, 4397), (11, 31, 127, 709, 5381), (12, 37, 157, 919, 7193), (13, 41, 179, 1063, 8527),
  (14, 43, 191, 1153, 9319), (15, 47, 211, 1297, 10631), (16, 53, 241, 1523, 12763), (17, 59, 277, 1787, 15299),
  (18, 61, 283, 1847, 15823), (19, 67, 331, 2221, 19577), (20, 71, 353, 2381, 21179), (21, 73, 367, 2477, 22093),
  (22, 79, 401, 2749, 24859), (23, 83, 431, 3001, 27457), (24, 89, 461, 3259, 30133), (25, 97, 509, 3637, 33967),
  (26, 101, 547, 3943, 37217), (27, 103, 563, 4091, 38833), (28, 107, 587, 4273, 40819), (29, 109, 599, 4397, 42043),
  (30, 113, 617, 4549, 43651), (31, 127, 709, 5381, 52711), (32, 131, 739, 5623, 55351), (33, 137, 773, 5869, 57943),
  (34, 139, 797, 6113, 60647), (35, 149, 859, 6661, 66851), (36, 151, 877, 6823, 68639), (37, 157, 919, 7193, 72727),
  (38, 163, 967, 7607, 77431), (39, 167, 991, 7841, 80071), (40, 173, 1031, 8221, 84347), (41, 179, 1063, 8527, 87803),
  (42, 181, 1087, 8719, 90023), (43, 191, 1153, 9319, 96797), (44, 193, 1171, 9461, 98519), (45, 197, 1201, 9739, 101701),
  (46, 199, 1217, 9859, 103069), (47, 211, 1297, 10631, 112129), (48, 223, 1409, 11743, 125113), (49, 227, 1433, 11953, 127643),
  (50, 229, 1447, 12097, 129229), (51, 233, 1471, 12301, 131707), (52, 239, 1499, 12547, 134597), (53, 241, 1523, 12763, 137077),
  (54, 251, 1597, 13469, 145547), (55, 257, 1621, 13709, 148439), (56, 263, 1669, 14177, 153877), (57, 269, 1723, 14723, 160483),
  (58, 271, 1741, 14867, 162257), (59, 277, 1787, 15299, 167449), (60, 281, 1823, 15641, 171697), (61, 283, 1847, 15823, 173867),
  (62, 293, 1913, 16519, 182261), (63, 307, 2027, 17627, 195677), (64, 311, 2063, 17987, 200017), (65, 313, 2081, 18149, 202001),
  (66, 317, 2099, 18311, 204067), (67, 331, 2221, 19577, 219613), (68, 337, 2269, 20063, 225503), (69, 347, 2341, 20773, 234293),
  (70, 349, 2351, 20899, 235891), (71, 353, 2381, 21179, 239489), (72, 359, 2417, 21529, 243781), (73, 367, 2477, 22093, 250751),
  (74, 373, 2549, 22811, 259657), (75, 379, 2609, 23431, 267439), (76, 383, 2647, 23801, 271939), (77, 389, 2683, 24107, 275837),
  (78, 397, 2719, 24509, 280913), (79, 401, 2749, 24859, 285191), (80, 409, 2803, 25423, 292489), (81, 419, 2897, 26371, 304553),
  (82, 421, 2909, 26489, 305999), (83, 431, 3001, 27457, 318211), (84, 433, 3019, 27689, 321017), (85, 439, 3067, 28109, 326203),
  (86, 443, 3109, 28573, 332099), (87, 449, 3169, 29153, 339601), (88, 457, 3229, 29803, 347849), (89, 461, 3259, 30133, 352007),
  (90, 463, 3299, 30557, 357473), (91, 467, 3319, 30781, 360293), (92, 479, 3407, 31667, 371981), (93, 487, 3469, 32341, 380557),
  (94, 491, 3517, 32797, 386401), (95, 499, 3559, 33203, 391711), (96, 503, 3593, 33569, 396269), (97, 509, 3637, 33967, 401519),
  (98, 521, 3733, 35023, 415253), (99, 523, 3761, 35311, 418961), (100, 541, 3911, 36887, 439357)
]

def twinTable : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [

  (10, 4397, 5381, 23694, 4519), (11, 5381, 7193, 31464, 5945), (12, 7193, 8527, 40224, 7507),
  (13, 8527, 9319, 46191, 8556), (14, 9319, 10631, 52236, 9606), (15, 10631, 12763, 62385, 11348),
  (16, 12763, 15299, 76209, 13691), (17, 15299, 15823, 85380, 15196), (18, 15823, 19577, 98385, 17351),
  (19, 19577, 21179, 114795, 20031), (20, 21179, 22093, 122565, 21275), (21, 22093, 24859, 134259, 23153),
  (22, 24859, 27457, 150876, 25775), (23, 27457, 30133, 167586, 28447), (24, 30133, 33967, 188445, 31693),
  (25, 33967, 37217, 211275, 35213), (26, 37217, 38833, 227106, 37657), (27, 38833, 40819, 238905, 39467),
  (28, 40819, 42043, 249345, 41066), (29, 42043, 43651, 258621, 42477), (30, 43651, 52711, 294084, 47857),
  (31, 52711, 55351, 333216, 53684), (32, 55351, 57943, 350679, 56273), (33, 57943, 60647, 368565, 58946),
  (34, 60647, 66851, 398754, 63404), (35, 66851, 68639, 425901, 67384), (36, 68639, 72727, 446046, 70342),
  (37, 72727, 77431, 476334, 74735), (38, 77431, 80071, 501675, 78388), (39, 80071, 84347, 525576, 81841),
  (40, 84347, 87803, 552531, 85718), (41, 87803, 90023, 572220, 88544), (42, 90023, 96797, 603720, 93082),
  (43, 96797, 98519, 633381, 97307), (44, 98519, 101701, 650574, 99737), (45, 101701, 103069, 666636, 102011),
  (46, 103069, 112129, 703626, 107244), (47, 112129, 125113, 782154, 118293), (48, 125113, 127643, 837444, 126012),
  (49, 127643, 129229, 852294, 128090), (50, 129229, 131707, 866826, 130092), (51, 131707, 134597, 886200, 132764),
  (52, 134597, 137077, 905484, 135474), (53, 137077, 145547, 944826, 140954), (54, 145547, 148439, 985944, 146612),
  (55, 148439, 153877, 1016181, 150810), (56, 153877, 160483, 1059939, 156811), (57, 160483, 162257, 1090461, 161015),
  (58, 162257, 167449, 1115910, 164474), (59, 167449, 171697, 1150599, 169232), (60, 171697, 173867, 1174236, 172410),
  (61, 173867, 182261, 1213134, 177705), (62, 182261, 195677, 1293564, 188643), (63, 195677, 200017, 1359069, 197512),
  (64, 200017, 202001, 1382604, 200654), (65, 202001, 204067, 1397634, 202665), (66, 204067, 219613, 1463400, 211555),
  (67, 219613, 225503, 1543050, 222196), (68, 225503, 234293, 1597881, 229551), (69, 234293, 235891, 1636419, 234732),
  (70, 235891, 239489, 1655925, 237328), (71, 239489, 243781, 1685649, 241262), (72, 243781, 250751, 1728285, 246972),
  (73, 250751, 259657, 1788471, 254831), (74, 259657, 267439, 1851135, 263184), (75, 267439, 271939, 1897575, 269287),
  (76, 271939, 275837, 1929465, 273532), (77, 275837, 280913, 1963554, 278025), (78, 280913, 285191, 1999110, 282659),
  (79, 285191, 292489, 2043246, 288513), (80, 292489, 304553, 2117136, 298205), (81, 304553, 305999, 2168910, 304939),
  (82, 305999, 318211, 2221035, 311774), (83, 318211, 321017, 2278389, 319262), (84, 321017, 326203, 2309091, 323261),
  (85, 326203, 332099, 2351565, 328809), (86, 332099, 339601, 2403150, 335489), (87, 339601, 347849, 2463504, 343371),
  (88, 347849, 352007, 2511084, 349566), (89, 352007, 357473, 2548569, 354419), (90, 357473, 360293, 2580360, 358522),
  (91, 360293, 371981, 2636919, 365861), (92, 371981, 380557, 2715006, 375923), (93, 380557, 386401, 2771001, 383117),
  (94, 386401, 391711, 2814825, 388717), (95, 391711, 396269, 2853165, 393646), (96, 396269, 401519, 2891475, 398540),
  (97, 401519, 415253, 2965326, 408067), (98, 415253, 418961, 3033330, 416745), (99, 418961, 439357, 3127710, 428798)
]

lemma chain4_ok : ∀ e ∈ chain4Table, (primeAt^[4]) e.1 = e.2.2.2.2 := by
  have hall : chain4Table.all (fun e =>
      decide ((e.1, e.2.1) ∈ allIdx) && decide ((e.2.1, e.2.2.1) ∈ allIdx) &&
      decide ((e.2.2.1, e.2.2.2.1) ∈ allIdx) && decide ((e.2.2.2.1, e.2.2.2.2) ∈ allIdx)) = true := by
    decide +kernel
  intro e he
  have h := List.all_eq_true.mp hall e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e1 := allIdx_ok _ h1
  have e2 := allIdx_ok _ h2
  have e3 := allIdx_ok _ h3
  have e4 := allIdx_ok _ h4
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, e1, e2, e3, e4]

lemma pips4_eq (n : ℕ) : pips4 n = primeAt ((primeAt^[4]) n) := by
  unfold pips4
  rw [show (5 : ℕ) = 4 + 1 by rfl, Function.iterate_succ_apply']

theorem solution : OMA.R_oeis_a088973_R1.H2 := by
  have htwins : twinTable.all (fun t =>
      let n := t.1
      let p4n := t.2.1
      let p4n1 := t.2.2.1
      let k := t.2.2.2.1
      let c := t.2.2.2.2
      decide (1 ≤ p4n) && decide (1 ≤ p4n1) &&
      decide (1253 ≤ k) && decide (k ≤ 3132503) &&
      decide ((2 * k - 1) % 6 = 5) &&
      decide (p4n ≤ 367 + c) && decide (367 + c < p4n1) &&
      decide ((k, c, true, true) ∈ allQs) &&
      chain4Table.any (fun e => e.1 == n && e.2.2.2.2 == p4n) &&
      chain4Table.any (fun e => e.1 == n + 1 && e.2.2.2.2 == p4n1)) = true := by
    decide +kernel
  have hcover : (List.range' 10 90).all (fun n => twinTable.any (fun t => t.1 == n)) = true := by
    decide +kernel
  intro n hn10 hn100
  have hn_mem : n ∈ List.range' 10 90 := List.mem_range'.mpr ⟨n - 10, by omega, by omega⟩
  have hany := List.all_eq_true.mp hcover n hn_mem
  obtain ⟨t, htmem, hteq⟩ := List.any_eq_true.mp hany
  have htn : t.1 = n := beq_iff_eq.mp hteq
  have h := List.all_eq_true.mp htwins t htmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp4_1, hp4n1_1⟩, hklo⟩, hkhi⟩, hmod6⟩, hle⟩, hlt⟩, hqmem⟩, hc1⟩, hc2⟩ := h
  obtain ⟨e1, he1mem, he1eq⟩ := List.any_eq_true.mp hc1
  simp only [Bool.and_eq_true, beq_iff_eq] at he1eq
  obtain ⟨e2, he2mem, he2eq⟩ := List.any_eq_true.mp hc2
  simp only [Bool.and_eq_true, beq_iff_eq] at he2eq
  have hp4n_eq : (primeAt^[4]) n = t.2.1 := by
    have := chain4_ok e1 he1mem
    rwa [he1eq.1, htn, he1eq.2] at this
  have hp4n1_eq : (primeAt^[4]) (n + 1) = t.2.2.1 := by
    have := chain4_ok e2 he2mem
    rwa [he2eq.1, htn, he2eq.2] at this
  obtain ⟨hp, hp2, hcnt1, hcnt2⟩ := twin_of_query hqmem hklo hkhi
  refine ⟨2 * t.2.2.2.1 - 1, hmod6, hp, ?_, ?_, ?_⟩
  · rwa [show 2 * t.2.2.2.1 - 1 + 2 = 2 * t.2.2.2.1 + 1 by omega]
  · rw [pips4_eq, hp4n_eq]
    apply primeAt_le_of_count hp4_1
    rw [show 2 * t.2.2.2.1 - 1 + 1 = 2 * t.2.2.2.1 by omega, hcnt1]
    exact hle
  · rw [pips4_eq, hp4n1_eq]
    apply le_primeAt_of_count hp4n1_1
    rw [show 2 * t.2.2.2.1 - 1 + 2 = 2 * t.2.2.2.1 + 1 by omega, hcnt2]
    exact hlt

end OeisA088973H2

theorem OMA.solution : OMA.R_oeis_a088973_R1.H2 :=
  OeisA088973H2.solution
