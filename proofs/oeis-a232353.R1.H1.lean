import OMAReductions.R_oeis_a232353_R1

-- Step oeis-a232353.R1.H1: hypothesis H1 of reduction oeis-a232353.R1
-- Credit: @perturbedmuffin
-- H1 := ∀ n : ℕ, 7 < n → n ≤ 400 → ∃ k m p : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧
--   p = Nat.nth Nat.Prime (k - 1) + Nat.totient m ∧ p.Prime ∧
--   (p * (p + 1) - Nat.nth Nat.Prime (p - 1)).Prime
--
-- One witness `k` per `n` (table `ks`, `m = n - k`), checked by a single kernel evaluation.
-- `Nat.nth Nat.Prime` is tied to a literal table of the first 499 primes by one walk over `[0, 3560)`.
-- `Nat.totient m` is only evaluated when `m` is neither `1` nor prime; for prime `m` the witness
-- uses `m - 1` (`Nat.totient_prime`).

namespace OMA.A232353H1

/-- `td n f d`: no divisor `m` of `n` with `d ≤ m` and `m * m ≤ n` (trial division, fuel `f`). -/
def td (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih d => if n < d * d then true else if n % d = 0 then false else ih (d + 1))

theorem td_zero (n d : ℕ) : td n 0 d = true := rfl

theorem td_succ (n f d : ℕ) : td n (f + 1) d =
    (if n < d * d then true else if n % d = 0 then false else td n f (d + 1)) := rfl

theorem td_iff (n : ℕ) : ∀ f d, 1 ≤ d → n < d + f →
    (td n f d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd hn
    rw [td_zero]
    refine ⟨fun _ m hm hmm => absurd hmm ?_, fun _ => rfl⟩
    have h1 : n < m := by omega
    have h2 : m ≤ m * m := Nat.le_mul_self m
    omega
  | succ f ih =>
    intro d hd hn
    rw [td_succ]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
      refine ⟨fun _ m hm hmm => absurd hmm ?_, fun _ => rfl⟩
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · rw [if_neg h1]
      have h1' : d * d ≤ n := Nat.le_of_not_lt h1
      by_cases h2 : n % d = 0
      · rw [if_pos h2]
        refine ⟨fun h => absurd h Bool.false_ne_true, fun h => ?_⟩
        exact absurd (Nat.dvd_of_mod_eq_zero h2) (h d le_rfl h1')
      · rw [if_neg h2, ih (d + 1) (by omega) (by omega)]
        constructor
        · intro h m hm hmm
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · intro hdvd
            exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
          · exact h m hlt hmm
        · intro h m hm hmm
          exact h m (by omega) hmm

theorem prime_iff_td (n : ℕ) : n.Prime ↔ 2 ≤ n ∧ td n n 2 = true := by
  rw [td_iff n n 2 (by omega) (by omega)]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun m hm hmm hdvd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd m hdvd with h | h
    · omega
    · subst h
      have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm
      omega
  · rintro ⟨h2, h⟩
    by_contra hp
    have hn1 : n ≠ 1 := by omega
    have hmin := Nat.minFac_prime hn1
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    exact h (Nat.minFac n) hmin.two_le (by rw [← pow_two]; exact hsq) (Nat.minFac_dvd n)

/-- Kernel primality test. -/
def isP (x : ℕ) : Bool := decide (2 ≤ x) && td x x 2

theorem isP_iff (x : ℕ) : isP x = true ↔ x.Prime := by
  rw [prime_iff_td, isP, Bool.and_eq_true, decide_eq_true_iff]

/-- Walk `x` over `[x, x + f)`, consuming the table `t` of the primes met, in order. -/
def walk : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ t => t.isEmpty)
    (fun _ ih x t => if isP x then (t.head? == some x) && ih (x + 1) t.tail else ih (x + 1) t)

theorem walk_succ (f x : ℕ) (t : List ℕ) : walk (f + 1) x t =
    (if isP x then (t.head? == some x) && walk f (x + 1) t.tail else walk f (x + 1) t) := rfl

theorem walk_sound (tbl : List ℕ) : ∀ f x, walk f x (tbl.drop (Nat.count Nat.Prime x)) = true →
    (∀ y, x ≤ y → y < x + f → y.Prime → tbl[Nat.count Nat.Prime y]? = some y) ∧
      tbl.length ≤ Nat.count Nat.Prime (x + f) := by
  intro f
  induction f with
  | zero =>
    intro x h
    refine ⟨fun y h1 h2 _ => by omega, ?_⟩
    have h' : (tbl.drop (Nat.count Nat.Prime x)).isEmpty = true := h
    rw [List.isEmpty_iff, List.drop_eq_nil_iff] at h'
    simpa using h'
  | succ f ih =>
    intro x h
    rw [walk_succ] at h
    by_cases hp : x.Prime
    · rw [if_pos ((isP_iff x).mpr hp), Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have hc : Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x + 1 := by
        rw [Nat.count_succ, if_pos hp]
      rw [List.tail_drop, ← hc] at h2
      obtain ⟨ih1, ih2⟩ := ih (x + 1) h2
      refine ⟨fun y hy1 hy2 hyp => ?_, by rwa [show x + 1 + f = x + (f + 1) by omega] at ih2⟩
      rcases Nat.eq_or_lt_of_le hy1 with rfl | hlt
      · rw [List.head?_drop] at h1
        exact beq_iff_eq.mp h1
      · exact ih1 y hlt (by omega) hyp
    · have hb : ¬ isP x = true := fun h' => hp ((isP_iff x).mp h')
      rw [if_neg hb] at h
      have hc : Nat.count Nat.Prime (x + 1) = Nat.count Nat.Prime x := by
        rw [Nat.count_succ, if_neg hp, Nat.add_zero]
      rw [← hc] at h
      obtain ⟨ih1, ih2⟩ := ih (x + 1) h
      refine ⟨fun y hy1 hy2 hyp => ?_, by rwa [show x + 1 + f = x + (f + 1) by omega] at ih2⟩
      rcases Nat.eq_or_lt_of_le hy1 with rfl | hlt
      · exact absurd hyp hp
      · exact ih1 y hlt (by omega) hyp

/-- The first 499 primes. -/
def tbl : List ℕ :=
  [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
    547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
    811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
    1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223,
    1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373,
    1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
    1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657,
    1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811,
    1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
    1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
    2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287,
    2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423,
    2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617,
    2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741,
    2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903,
    2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079,
    3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257,
    3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413,
    3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559]

set_option maxRecDepth 20000 in
theorem tbl_length : tbl.length = 499 := by decide

theorem walk_tbl : walk 3560 0 tbl = true := by decide +kernel

theorem nth_eq (i : ℕ) (hi : i < 499) : Nat.nth Nat.Prime i = tbl.getD i 0 := by
  have hw : walk 3560 0 (tbl.drop (Nat.count Nat.Prime 0)) = true := by
    rw [Nat.count_zero, List.drop_zero]
    exact walk_tbl
  obtain ⟨h1, h2⟩ := walk_sound tbl 3560 0 hw
  rw [tbl_length] at h2
  have hlt : Nat.nth Nat.Prime i < 0 + 3560 := Nat.nth_lt_of_lt_count (by omega)
  have h := h1 _ (Nat.zero_le _) hlt (Nat.prime_nth_prime i)
  rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime] at h
  rw [List.getD_eq_getElem?_getD, h, Option.getD_some]

/-- The `k`-th prime, for `1 ≤ k ≤ 499`. -/
def P (k : ℕ) : ℕ := tbl.getD (k - 1) 0

/-- `Nat.totient m`, computed cheaply when `m` is prime. -/
def phiV (m : ℕ) : ℕ := if isP m then m - 1 else Nat.totient m

theorem phiV_eq (m : ℕ) : phiV m = Nat.totient m := by
  unfold phiV
  split
  · next h => exact (Nat.totient_prime ((isP_iff m).mp h)).symm
  · rfl

/-- The candidate `p` for the pair `(k, n - k)`. -/
def pOf (n k : ℕ) : ℕ := P k + phiV (n - k)

/-- The witness check at `n` with first part `k`. -/
def okAt (n k : ℕ) : Bool :=
  decide (0 < k) && decide (k < n) && isP (pOf n k) && decide (pOf n k ≤ 499) &&
    isP (pOf n k * (pOf n k + 1) - P (pOf n k))

/-- Check `okAt n (l.getD 0 0)` for `n, n+1, …` while consuming the witness list `l`. -/
def chk : ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → Bool) (fun _ _ => true)
    (fun _ ih n l => okAt n (l.getD 0 0) && ih (n + 1) l.tail)

theorem chk_succ (f n : ℕ) (l : List ℕ) :
    chk (f + 1) n l = (okAt n (l.getD 0 0) && chk f (n + 1) l.tail) := rfl

theorem tail_getD (l : List ℕ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_tail]

theorem chk_sound : ∀ f n (l : List ℕ), chk f n l = true →
    ∀ i, i < f → okAt (n + i) (l.getD i 0) = true := by
  intro f
  induction f with
  | zero => intro n l _ i hi; omega
  | succ f ih =>
    intro n l h i hi
    rw [chk_succ, Bool.and_eq_true] at h
    match i with
    | 0 => simpa using h.1
    | i + 1 =>
      have := ih (n + 1) l.tail h.2 i (by omega)
      rw [tail_getD, show n + 1 + i = n + (i + 1) by omega] at this
      exact this

/-- The witness `k` for `n = 8, 9, …, 400`. -/
def ks : List ℕ :=
  [
    2, 4, 3, 7, 4, 6, 4, 6, 9, 4, 11, 2, 7, 3, 11, 6, 5, 14, 13, 4,
    9, 12, 17, 8, 2, 14, 11, 4, 5, 23, 21, 20, 3, 6, 11, 14, 7, 6, 4, 6,
    5, 7, 2, 4, 11, 10, 6, 3, 27, 26, 15, 28, 12, 2, 2, 26, 6, 6, 5, 24,
    14, 21, 3, 10, 12, 7, 27, 22, 9, 7, 25, 8, 7, 20, 10, 3, 5, 24, 25, 4,
    10, 18, 17, 7, 16, 22, 10, 16, 17, 7, 4, 20, 10, 22, 19, 14, 5, 3, 39, 18,
    3, 38, 13, 3, 11, 10, 9, 18, 43, 3, 9, 10, 2, 8, 13, 44, 16, 12, 28, 5,
    23, 46, 3, 26, 5, 44, 10, 4, 9, 3, 11, 8, 4, 29, 45, 6, 5, 44, 43, 8,
    24, 36, 53, 84, 26, 50, 24, 4, 6, 48, 27, 50, 33, 11, 25, 54, 4, 9, 39, 36,
    31, 38, 4, 3, 59, 29, 23, 3, 67, 9, 51, 23, 24, 30, 26, 20, 75, 28, 19, 15,
    16, 26, 33, 18, 25, 42, 67, 32, 47, 16, 31, 42, 26, 62, 29, 52, 23, 14, 13, 26,
    45, 12, 61, 30, 21, 20, 63, 22, 19, 24, 27, 26, 9, 42, 23, 13, 67, 21, 47, 16,
    5, 18, 5, 4, 3, 34, 23, 38, 13, 46, 45, 12, 17, 44, 31, 14, 11, 16, 19, 39,
    18, 5, 9, 18, 11, 14, 13, 7, 27, 6, 29, 48, 12, 4, 11, 9, 31, 14, 25, 36,
    46, 12, 37, 2, 29, 15, 11, 6, 5, 7, 18, 46, 3, 81, 59, 44, 7, 34, 8, 6,
    5, 18, 19, 5, 42, 42, 31, 18, 16, 3, 8, 3, 23, 13, 12, 22, 16, 31, 18, 30,
    35, 38, 29, 28, 19, 5, 37, 38, 30, 36, 11, 36, 37, 8, 16, 16, 47, 48, 36, 34,
    15, 7, 23, 14, 30, 22, 10, 4, 56, 13, 21, 33, 30, 10, 2, 36, 31, 33, 9, 33,
    17, 42, 10, 44, 16, 6, 5, 5, 8, 4, 27, 25, 29, 14, 13, 69, 27, 12, 28, 13,
    37, 33, 11, 5, 23, 36, 30, 22, 9, 5, 29, 7, 7, 45, 10, 34, 5, 36, 19, 4,
    21, 53, 17, 18, 19, 33, 10, 16, 30, 18, 22, 39, 13]

theorem chk_ks : chk 393 8 ks = true := by decide +kernel

theorem H1_holds : OMA.R_oeis_a232353_R1.H1 := by
  intro n h7 h400
  have h := chk_sound 393 8 ks chk_ks (n - 8) (by omega)
  rw [show 8 + (n - 8) = n by omega] at h
  set k := ks.getD (n - 8) 0 with hk
  rw [okAt, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hk0, hkn⟩, hp⟩, hple⟩, hq⟩ := h
  have hkey : Nat.nth Nat.Prime (k - 1) = P k := nth_eq (k - 1) (by omega)
  have hpOf : pOf n k = Nat.nth Nat.Prime (k - 1) + Nat.totient (n - k) := by
    rw [hkey, pOf, phiV_eq]
  refine ⟨k, n - k, pOf n k, hk0, by omega, by omega, hpOf, (isP_iff _).mp hp, ?_⟩
  have hq2 : Nat.nth Nat.Prime (pOf n k - 1) = P (pOf n k) := nth_eq _ (by omega)
  rw [hq2]
  exact (isP_iff _).mp hq

end OMA.A232353H1

theorem OMA.solution : OMA.R_oeis_a232353_R1.H1 := OMA.A232353H1.H1_holds
