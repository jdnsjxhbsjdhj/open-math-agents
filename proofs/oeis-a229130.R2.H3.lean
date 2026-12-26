import OMAReductions.R_oeis_a229130_R2
import Mathlib

/-!
# Proof of oeis-a229130.R2.H3

For any `n >= 2^23`, let `Q = (n - 1) * (n + 1)` and `D = 12 * Nat.log 2 n`.
Sort the prime factors of `Q` ascending and take `M` to be the product of the
longest prefix `S` with `M * D <= n`.

* If no prime is excluded (`T = empty`), `n / M >= D >= 276`, so any `m` in
  `{r, r+M, r+2M, r+3M}` avoiding `{0, 2, 5, 11}` works (`6 < 276 - 3`).
* Otherwise let `q` be the first excluded prime factor. Then every prime in `S`
  is `< q`, every prime in `T` is `>= q`, `M * D <= n < M * q * D`, and
  `M * prod(T) < n^2`.
  - Since `n >= 2^23`, `30393 <= n / D`, while `q <= 13` forces `M * q <= 30030`;
    thus `q >= 17`.
  - For `q = 17`, splitting at `n / M < 320` vs `n / M >= 320` bounds `|T|` by `6` or `8`.
  - For `19 <= q <= 509`, a kernel-checked table over consecutive primes bounds `|T|`
    and proves `3 * sum(1/p) <= 4/5`, while `p >= 16` gives `2 * |T| <= Nat.log 2 n`.
  - For `q >= 521`, `Nat.primorial_le_four_pow` gives `M <= 4^q`, hence
    `q^(4 * |T|) <= (4^q * 1024 * q^4)^4 <= 512^q <= q^q`, so `4 * |T| <= q` and
    `3 * sum(1/p) <= 3/4`, while `p >= 512` gives `3 * |T| + 10 <= 3 * Nat.log 2 n`.
-/

namespace OMA.P_oeis_a229130_R2_H3

open Finset

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069]

private def qTable : List (ℕ × ℕ × ℕ × ℕ) :=
  [(7, 19, 8, 31), (8, 23, 9, 36), (9, 29, 10, 41), (10, 31, 10, 46), (11, 37, 11, 52), (12, 41, 12, 57), (13, 43, 12, 63), (14, 47, 13, 68), (15, 53, 14, 74), (16, 59, 14, 80), (17, 61, 15, 86), (18, 67, 16, 92), (19, 71, 17, 99), (20, 73, 17, 105), (21, 79, 18, 111), (22, 83, 19, 118), (23, 89, 20, 124), (24, 97, 20, 131), (25, 101, 21, 138), (26, 103, 22, 144), (27, 107, 23, 151), (28, 109, 23, 158), (29, 113, 24, 165), (30, 127, 25, 172), (31, 131, 26, 179), (32, 137, 26, 186), (33, 139, 27, 193), (34, 149, 28, 201), (35, 151, 29, 208), (36, 157, 29, 215), (37, 163, 30, 223), (38, 167, 31, 230), (39, 173, 32, 238), (40, 179, 32, 245), (41, 181, 33, 253), (42, 191, 34, 260), (43, 193, 35, 268), (44, 197, 36, 276), (45, 199, 36, 283), (46, 211, 37, 291), (47, 223, 38, 299), (48, 227, 39, 307), (49, 229, 39, 315), (50, 233, 40, 323), (51, 239, 41, 330), (52, 241, 42, 338), (53, 251, 43, 346), (54, 257, 43, 354), (55, 263, 44, 363), (56, 269, 45, 371), (57, 271, 46, 379), (58, 277, 46, 387), (59, 281, 47, 395), (60, 283, 48, 403), (61, 293, 49, 411), (62, 307, 50, 420), (63, 311, 50, 428), (64, 313, 51, 436), (65, 317, 52, 445), (66, 331, 53, 453), (67, 337, 54, 462), (68, 347, 54, 470), (69, 349, 55, 478), (70, 353, 56, 487), (71, 359, 57, 495), (72, 367, 58, 504), (73, 373, 58, 513), (74, 379, 59, 521), (75, 383, 60, 530), (76, 389, 61, 538), (77, 397, 61, 547), (78, 401, 62, 556), (79, 409, 63, 564), (80, 419, 64, 573), (81, 421, 65, 582), (82, 431, 65, 591), (83, 433, 66, 599), (84, 439, 67, 608), (85, 443, 68, 617), (86, 449, 69, 626), (87, 457, 69, 635), (88, 461, 70, 644), (89, 463, 71, 652), (90, 467, 72, 661), (91, 479, 73, 670), (92, 487, 73, 679), (93, 491, 74, 688), (94, 499, 75, 697), (95, 503, 76, 706), (96, 509, 77, 715)]

private def listProd : List ℕ → ℕ
  | [] => 1
  | p :: ps => p * listProd ps

private def invSumQ : List ℕ → ℚ
  | [] => 0
  | p :: ps => (1 : ℚ) / p + invSumQ ps

private lemma listProd_pos : ∀ {l : List ℕ}, (∀ p ∈ l, 0 < p) → 0 < listProd l
  | [], _ => by simp [listProd]
  | p :: ps, h => by
    simp only [listProd]
    exact Nat.mul_pos (h p (by simp)) (listProd_pos (fun r hr => h r (by simp [hr])))

private lemma listProd_append (a b : List ℕ) : listProd (a ++ b) = listProd a * listProd b := by
  induction a with
  | nil => simp [listProd]
  | cons x xs ih => simp [listProd, ih, mul_assoc]

private lemma listProd_eq_finset_prod {l : List ℕ} (hnd : l.Nodup) :
    listProd l = ∏ p ∈ l.toFinset, p := by
  induction l with
  | nil => simp [listProd]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hnotin : p ∉ ps.toFinset := by simp [hnd.1]
    simp only [listProd, List.toFinset_cons]
    rw [Finset.prod_insert hnotin, ih hnd.2]

private lemma invSumQ_eq_finset_sum {l : List ℕ} (hnd : l.Nodup) :
    invSumQ l = ∑ p ∈ l.toFinset, (1 : ℚ) / p := by
  induction l with
  | nil => simp [invSumQ]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hnotin : p ∉ ps.toFinset := by simp [hnd.1]
    simp only [invSumQ, List.toFinset_cons]
    rw [Finset.sum_insert hnotin, ih hnd.2]

private lemma invSumQ_nonneg (l : List ℕ) : 0 ≤ invSumQ l := by
  induction l with
  | nil => simp [invSumQ]
  | cons p ps ih =>
    simp only [invSumQ]
    positivity

private lemma listProd_dvd_of_nodup_mem {l : List ℕ} {Q : ℕ}
    (hnd : l.Nodup) (hpr : ∀ p ∈ l, p.Prime ∧ p ∣ Q) : listProd l ∣ Q := by
  induction l with
  | nil => simp [listProd]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp := hpr p (by simp)
    have hps_dvd := ih hnd.2 (fun r hr => hpr r (by simp [hr]))
    have hcop : Nat.Coprime p (listProd ps) := by
      have aux : ∀ (ls : List ℕ), (∀ r ∈ ls, r.Prime ∧ r ≠ p) → Nat.Coprime p (listProd ls) := by
        intro ls hls
        induction ls with
        | nil => simp [listProd]
        | cons r rs ihr =>
          have hr := hls r (by simp)
          have hc1 : Nat.Coprime p r := (Nat.coprime_primes hp.1 hr.1).mpr hr.2.symm
          simpa [listProd] using hc1.mul_right (ihr (fun x hx => hls x (by simp [hx])))
      exact aux ps (fun r hr => ⟨(hpr r (by simp [hr])).1, fun heq => hnd.1 (heq ▸ hr)⟩)
    simp only [listProd]
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 hps_dvd

private lemma squarefree_of_nodup_prime {l : List ℕ} (hnd : l.Nodup) (hpr : ∀ p ∈ l, p.Prime) :
    Squarefree (listProd l) := by
  induction l with
  | nil => simp [listProd]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp := hpr p (by simp)
    have hsq_ps := ih hnd.2 (fun r hr => hpr r (by simp [hr]))
    have hcop : Nat.Coprime p (listProd ps) := by
      have aux : ∀ (ls : List ℕ), (∀ r ∈ ls, r.Prime ∧ r ≠ p) → Nat.Coprime p (listProd ls) := by
        intro ls hls
        induction ls with
        | nil => simp [listProd]
        | cons r rs ihr =>
          have hr := hls r (by simp)
          have hc1 : Nat.Coprime p r := (Nat.coprime_primes hp hr.1).mpr hr.2.symm
          simpa [listProd] using hc1.mul_right (ihr (fun x hx => hls x (by simp [hx])))
      exact aux ps (fun r hr => ⟨hpr r (by simp [hr]), fun heq => hnd.1 (heq ▸ hr)⟩)
    simp only [listProd]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, hsq_ps⟩

private def greedyTake (cap : ℕ) : List ℕ → ℕ → List ℕ × List ℕ
  | [], _ => ([], [])
  | p :: ps, m =>
    if m * p ≤ cap then
      let res := greedyTake cap ps (m * p)
      (p :: res.1, res.2)
    else
      ([], p :: ps)

private lemma greedyTake_append (cap : ℕ) (l : List ℕ) (m : ℕ) :
    (greedyTake cap l m).1 ++ (greedyTake cap l m).2 = l := by
  induction l generalizing m with
  | nil => rfl
  | cons p ps ih =>
    simp only [greedyTake]
    split_ifs with h
    · simp only [List.cons_append, ih]
    · rfl

private lemma greedyTake_prod_le (cap : ℕ) (l : List ℕ) (m : ℕ) (hm : m ≤ cap) :
    m * listProd (greedyTake cap l m).1 ≤ cap := by
  induction l generalizing m with
  | nil => simpa [greedyTake, listProd] using hm
  | cons p ps ih =>
    simp only [greedyTake]
    split_ifs with h
    · simp only [listProd]
      rw [← mul_assoc]
      exact ih (m * p) h
    · simpa [listProd] using hm

private lemma greedyTake_next_gt (cap : ℕ) (l : List ℕ) (m q : ℕ) (qs : List ℕ)
    (h : (greedyTake cap l m).2 = q :: qs) :
    cap < m * listProd (greedyTake cap l m).1 * q := by
  induction l generalizing m with
  | nil => simp [greedyTake] at h
  | cons p ps ih =>
    simp only [greedyTake] at h ⊢
    split_ifs at h ⊢ with hp
    · simp only [listProd]
      rw [← mul_assoc]
      exact ih (m * p) h
    · simp only [List.cons.injEq] at h
      rcases h with ⟨rfl, _⟩
      simp only [listProd, mul_one]
      omega

private lemma greedyTake_fst_lt_of_pairwise (cap : ℕ) (l : List ℕ) (m q : ℕ) (qs : List ℕ)
    (hpair : l.Pairwise (· < ·)) (h : (greedyTake cap l m).2 = q :: qs) :
    (∀ p ∈ (greedyTake cap l m).1, p < q) ∧ (∀ p ∈ q :: qs, q ≤ p) := by
  induction l generalizing m with
  | nil => simp [greedyTake] at h
  | cons x xs ih =>
    rw [List.pairwise_cons] at hpair
    simp only [greedyTake] at h ⊢
    split_ifs at h ⊢ with hx
    · obtain ⟨h1, h2⟩ := ih (m * x) hpair.2 h
      refine ⟨?_, h2⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with hpeq | hp'
      · have hqmem : q ∈ (greedyTake cap xs (m * x)).2 := by rw [h]; simp
        have hqxs : q ∈ xs := by
          have ha := greedyTake_append cap xs (m * x)
          rw [← ha]
          exact List.mem_append_right _ hqmem
        rw [hpeq]
        exact hpair.1 q hqxs
      · exact h1 p hp'
    · simp only [List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by simp, ?_⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact le_rfl
      · exact le_of_lt (hpair.1 p hp')

private lemma exists_good_m (n M : ℕ) (hM : 0 < M) (h4 : 4 * M < n) :
    ∃ m : ℕ, (1 ≤ m ∧ m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 11) ∧ m < n ∧ m % M = n % M ∧ m < 4 * M := by
  set r := n % M with hr_def
  have hrlt : r < M := Nat.mod_lt n hM
  have mod_add (k : ℕ) : (r + k * M) % M = r := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrlt]
  by_cases h0 : r = 0
  · rw [h0]
    by_cases h1 : M ≠ 2 ∧ M ≠ 5 ∧ M ≠ 11
    · exact ⟨M, ⟨by omega, h1.1, h1.2.1, h1.2.2⟩, by omega, by simp, by omega⟩
    · by_cases h2 : 2 * M ≠ 2 ∧ 2 * M ≠ 5 ∧ 2 * M ≠ 11
      · exact ⟨2 * M, ⟨by omega, h2.1, h2.2.1, h2.2.2⟩, by omega, by simp, by omega⟩
      · exact ⟨3 * M, ⟨by omega, by omega, by omega, by omega⟩, by omega, by simp, by omega⟩
  · by_cases h1 : r ≠ 2 ∧ r ≠ 5 ∧ r ≠ 11
    · exact ⟨r, ⟨by omega, h1.1, h1.2.1, h1.2.2⟩, by omega, by simp [hr_def], by omega⟩
    · by_cases h2 : r + M ≠ 2 ∧ r + M ≠ 5 ∧ r + M ≠ 11
      · exact ⟨r + M, ⟨by omega, h2.1, h2.2.1, h2.2.2⟩, by omega, by simpa using mod_add 1, by omega⟩
      · by_cases h3 : r + 2 * M ≠ 2 ∧ r + 2 * M ≠ 5 ∧ r + 2 * M ≠ 11
        · exact ⟨r + 2 * M, ⟨by omega, h3.1, h3.2.1, h3.2.2⟩, by omega, by simpa using mod_add 2, by omega⟩
        · exact ⟨r + 3 * M, ⟨by omega, by omega, by omega, by omega⟩, by omega, by simpa using mod_add 3, by omega⟩

private lemma listProd_le_primorial (l : List ℕ) (q : ℕ)
    (hnd : l.Nodup) (hpr : ∀ p ∈ l, p.Prime) (hlt : ∀ p ∈ l, p < q) :
    listProd l ≤ primorial (q - 1) := by
  by_cases hq : q = 0
  · subst hq
    cases l with
    | nil =>
      have : primorial 0 = 1 := by decide
      simp [listProd, this]
    | cons p ps => exfalso; have := hlt p (by simp); omega
  · have hsub : l.toFinset ⊆ (Finset.range q).filter Nat.Prime := by
      intro p hp
      rw [List.mem_toFinset] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt p hp), hpr p hp⟩
    rw [listProd_eq_finset_prod hnd]
    have heq : primorial (q - 1) = ∏ p ∈ (Finset.range q).filter Nat.Prime, p := by
      unfold primorial
      rw [show q - 1 + 1 = q by omega]
    rw [heq]
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => (Finset.mem_filter.mp hp).2.pos)

private lemma listProd_le_four_pow (l : List ℕ) (q : ℕ)
    (hnd : l.Nodup) (hpr : ∀ p ∈ l, p.Prime) (hlt : ∀ p ∈ l, p < q) :
    listProd l ≤ 4 ^ q := by
  calc listProd l ≤ primorial (q - 1) := listProd_le_primorial l q hnd hpr hlt
    _ ≤ 4 ^ (q - 1) := primorial_le_four_pow (q - 1)
    _ ≤ 4 ^ q := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le q 1)

private lemma pow_le_pow_two_step (c B : ℕ) (h0 : c * (B + 2) ≤ 2 ^ (B + 1)) :
    ∀ L : ℕ, B + 1 ≤ L → c * (L + 1) ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => exact h0
  | succ k hk ih =>
    have hmul : k + 2 ≤ 2 * (k + 1) := by omega
    calc c * (k + 2) ≤ c * (2 * (k + 1)) := Nat.mul_le_mul_left c hmul
      _ = 2 * (c * (k + 1)) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private lemma log_le_of_mul_lt (n c B : ℕ) (hn : n < c * Nat.log 2 n)
    (h0 : c * (B + 2) ≤ 2 ^ (B + 1)) : Nat.log 2 n ≤ B := by
  by_contra hgt
  have hL : B + 1 ≤ Nat.log 2 n := by omega
  have hle := pow_le_pow_two_step c B h0 (Nat.log 2 n) hL
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by
    intro hzero
    subst hzero
    simp at hn)
  have hlt : c * Nat.log 2 n ≤ c * (Nat.log 2 n + 1) := Nat.mul_le_mul_left c (by omega)
  omega

private lemma div_M_ge_of_budget {n M D : ℕ} (hM : 0 < M) (hMD : M * D ≤ n) :
    D ≤ n / M := by
  rw [Nat.le_div_iff_mul_le hM]
  linarith

private lemma budget_of_rat_bound {n M m : ℕ} {T : Finset ℕ} {α : ℚ}
    (hM : 0 < M) (hm_mod : m % M = n % M) (hm_lt : m < 4 * M) (hmn : m < n)
    (hsinv : 3 * (∑ p ∈ T, (1 : ℚ) / p) ≤ α)
    (hterm : α * ((n : ℚ) / M) + (3 * T.card + 10 : ℚ) ≤ (n : ℚ) / M) :
    3 * (∑ p ∈ T, (n / (M * p) + 1)) + 6 < (n - m) / M := by
  have hnm_div : n / M ≤ (n - m) / M + 3 := by
    have hr : n % M = m % M := hm_mod.symm
    have hq_m : m / M ≤ 3 := by
      have hlt4 : m < Nat.succ 3 * M := by simpa using hm_lt
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM).mpr hlt4)
    have hn_eq : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
    have hm_eq : m = M * (m / M) + m % M := (Nat.div_add_mod m M).symm
    have hsub : n - m = M * (n / M - m / M) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [hsub, Nat.mul_div_right _ hM]
    omega
  suffices hgoal : 3 * (∑ p ∈ T, (n / (M * p) + 1)) + 9 < n / M by omega
  have hgoal_q : ((3 * (∑ p ∈ T, (n / (M * p) + 1)) + 9 : ℕ) : ℚ) < ((n / M : ℕ) : ℚ) := by
    have hsum_split : (∑ p ∈ T, (n / (M * p) + 1)) = (∑ p ∈ T, n / (M * p)) + T.card := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum_le : ((∑ p ∈ T, n / (M * p) : ℕ) : ℚ) ≤ (∑ p ∈ T, (1 : ℚ) / p) * ((n : ℚ) / M) := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun p _ => ?_
      have hdiv : ((n / (M * p) : ℕ) : ℚ) ≤ (n : ℚ) / ((M * p : ℕ) : ℚ) :=
        Nat.cast_div_le
      calc ((n / (M * p) : ℕ) : ℚ) ≤ (n : ℚ) / ((M * p : ℕ) : ℚ) := hdiv
        _ = (1 : ℚ) / p * ((n : ℚ) / M) := by push_cast; ring
    have hdiv_gt : (n : ℚ) / M - 1 < ((n / M : ℕ) : ℚ) := by
      have hM_q : (0 : ℚ) < M := Nat.cast_pos.mpr hM
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hM_q]
      have hnat : n < (n / M + 1) * M := by
        have := Nat.div_add_mod n M
        have := Nat.mod_lt n hM
        nlinarith
      exact_mod_cast hnat
    have hM_nn : (0 : ℚ) ≤ (n : ℚ) / M := by positivity
    have hmul_le : 3 * (∑ p ∈ T, (1 : ℚ) / p) * ((n : ℚ) / M) ≤ α * ((n : ℚ) / M) :=
      mul_le_mul_of_nonneg_right hsinv hM_nn
    have h3s : 3 * ((∑ p ∈ T, n / (M * p) : ℕ) : ℚ) ≤ α * ((n : ℚ) / M) := by
      calc 3 * ((∑ p ∈ T, n / (M * p) : ℕ) : ℚ)
          ≤ 3 * ((∑ p ∈ T, (1 : ℚ) / p) * ((n : ℚ) / M)) := by linarith [hsum_le]
        _ = 3 * (∑ p ∈ T, (1 : ℚ) / p) * ((n : ℚ) / M) := by ring
        _ ≤ α * ((n : ℚ) / M) := hmul_le
    rw [hsum_split]
    push_cast at h3s ⊢
    linarith [h3s, hdiv_gt, hterm]
  exact_mod_cast hgoal_q

private lemma all_primes_lt_le_take : ∀ (a b : List ℕ) (P : ℕ),
    a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x ∈ a, x < P → x ∈ b) →
    (∀ y ∈ b, y < P) →
    (∀ x ∈ a, ∀ y ∈ b, y ≤ x ∨ x ∈ b) →
    (∀ j (ha : j < a.length) (hb : j < b.length), b[j] ≤ a[j]) := by
  intro a
  induction a with
  | nil => intro b _ _ _ _ _ _ j ha _; simp at ha
  | cons x xs ih =>
    intro b P hpa hpb hall hblt hrel j ha hb
    cases b with
    | nil => simp at hb
    | cons y ys =>
      rw [List.pairwise_cons] at hpa hpb
      have hyx : y ≤ x := by
        rcases hrel x (by simp) y (by simp) with h | hmem
        · exact h
        · simp only [List.mem_cons] at hmem
          rcases hmem with rfl | h'
          · exact le_rfl
          · exact le_of_lt (hpb.1 x h')
      cases j with
      | zero => exact hyx
      | succ j' =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha hb
        refine ih ys P hpa.2 hpb.2 ?_ ?_ ?_ j' ha hb
        · intro u hu huP
          have hxu : x < u := hpa.1 u hu
          have hub : u ∈ y :: ys := hall u (by simp [hu]) huP
          simp only [List.mem_cons] at hub
          rcases hub with rfl | h'
          · exfalso; omega
          · exact h'
        · intro v hv; exact hblt v (by simp [hv])
        · intro u hu v hv
          by_cases huP : u < P
          · have hxu : x < u := hpa.1 u hu
            have hub : u ∈ y :: ys := hall u (by simp [hu]) huP
            simp only [List.mem_cons] at hub
            rcases hub with rfl | h'
            · exfalso; omega
            · exact Or.inr h'
          · exact Or.inl (le_trans (le_of_lt (hblt v (by simp [hv]))) (not_lt.mp huP))

private lemma listProd_ge_of_dom : ∀ (a b : List ℕ),
    (∀ z ∈ a, 0 < z) →
    (∀ j (ha : j < a.length) (hb : j < b.length), b[j] ≤ a[j]) →
    b.length ≤ a.length →
    listProd b ≤ listProd a := by
  intro a
  induction a with
  | nil =>
    intro b _ _ hlen
    cases b with
    | nil => simp [listProd]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    intro b hap hdom hlen
    cases b with
    | nil =>
      exact listProd_pos hap
    | cons y ys =>
      have h0 : y ≤ x := hdom 0 (by simp) (by simp)
      have hrest : listProd ys ≤ listProd xs := ih ys
        (fun z hz => hap z (by simp [hz]))
        (fun j ha hb => hdom (j + 1) (by simpa using ha) (by simpa using hb))
        (by simpa using hlen)
      simp only [listProd]
      exact Nat.mul_le_mul h0 hrest

private lemma invSumQ_le_of_dom : ∀ (a b : List ℕ),
    (∀ x ∈ a, 0 < x) → (∀ y ∈ b, 0 < y) →
    (∀ j (ha : j < a.length) (hb : j < b.length), b[j] ≤ a[j]) →
    a.length ≤ b.length →
    invSumQ a ≤ invSumQ b := by
  intro a
  induction a with
  | nil => intro b _ _ _ _; exact invSumQ_nonneg b
  | cons x xs ih =>
    intro b ha_pos hb_pos hdom hlen
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hyx : y ≤ x := hdom 0 (by simp) (by simp)
      have h1 : (1 : ℚ) / x ≤ (1 : ℚ) / y :=
        one_div_le_one_div_of_le (Nat.cast_pos.mpr (hb_pos y (by simp))) (Nat.cast_le.mpr hyx)
      have hrest : invSumQ xs ≤ invSumQ ys := ih ys
        (fun u hu => ha_pos u (by simp [hu]))
        (fun v hv => hb_pos v (by simp [hv]))
        (fun j ha hb => hdom (j + 1) (by simpa using ha) (by simpa using hb))
        (by simpa using hlen)
      simp only [invSumQ]
      linarith

private def primeGo (n d : ℕ) : ℕ → Bool
  | 0 => true
  | f + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else primeGo n (d + 1) f

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false else primeGo n 2 40

private lemma isPrimeBool_sound {n : ℕ} (hp : n.Prime) (_hn : n < 1070) : isPrimeBool n = true := by
  unfold isPrimeBool
  rw [if_neg (by have := hp.two_le; omega)]
  have go_ok : ∀ (fuel d : ℕ), (∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n) →
      primeGo n d fuel = true := by
    intro fuel
    induction fuel with
    | zero => intro d _; rfl
    | succ f ih =>
      intro d hd
      simp only [primeGo]
      split_ifs with h1 h2
      · rfl
      · exfalso
        have hdd : d * d ≤ n := not_lt.mp h1
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
        exact hd d le_rfl hdd hdvd
      · exact ih (d + 1) (fun k hk hkk => hd k (by omega) hkk)
  exact go_ok 40 2 (fun k hk hkk hdvd => by
    have := hp.eq_one_or_self_of_dvd k hdvd
    rcases this with rfl | rfl <;> nlinarith)

private lemma smallPrimes_complete_check :
    (List.range 1070).all (fun k => !isPrimeBool k || smallPrimes.contains k) = true := by
  decide +kernel

private def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictSorted (b :: t)

private lemma isStrictSorted_pairwise : ∀ l : List ℕ, isStrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isStrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := isStrictSorted_pairwise (b :: t) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr ih⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (ih.1 x hx')

private lemma pairwise_drop_aux {R : ℕ → ℕ → Prop} : ∀ (i : ℕ) (l : List ℕ),
    l.Pairwise R → (l.drop i).Pairwise R
  | 0, l, h => by simpa using h
  | _ + 1, [], _ => by simp
  | k + 1, _ :: xs, h => pairwise_drop_aux k xs (List.pairwise_cons.mp h).2

private lemma smallPrimes_pairwise_check :
    smallPrimes.Pairwise (· < ·) :=
  isStrictSorted_pairwise smallPrimes (by decide +kernel)

private lemma mem_smallPrimes_of_prime {p : ℕ} (hp : p.Prime) (hlt : p < 1070) :
    p ∈ smallPrimes := by
  have h := List.all_eq_true.mp smallPrimes_complete_check p (List.mem_range.mpr hlt)
  have hpb := isPrimeBool_sound hp hlt
  simp only [hpb, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h
  exact h

private lemma smallPrimes_length : smallPrimes.length = 180 := by decide +kernel

private lemma smallPrimes_drop_all_ge (i q : ℕ) (hi : i < smallPrimes.length)
    (hq : smallPrimes[i] = q) (p : ℕ) (hp : p.Prime) (hp_ge : q ≤ p) (hp_lt : p < 1070) :
    p ∈ smallPrimes.drop i := by
  have hmem := mem_smallPrimes_of_prime hp hp_lt
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
  have hij : i ≤ j := by
    by_contra hlt'
    have hj_lt : j < i := Nat.lt_of_not_le hlt'
    have := List.pairwise_iff_getElem.mp smallPrimes_pairwise_check j i hj hi hj_lt
    omega
  rw [List.mem_iff_getElem]
  refine ⟨j - i, ?_, ?_⟩
  · simp; omega
  · rw [List.getElem_drop]
    congr 1; omega

private lemma foldl_div_eq_invSumQ (l : List ℕ) (D : ℕ) (_hD : 0 < D)
    (hpos : ∀ p ∈ l, 0 < p) (hdvd : ∀ p ∈ l, p ∣ D) :
    ((l.foldl (fun acc p => acc + D / p) 0 : ℕ) : ℚ) = (D : ℚ) * invSumQ l := by
  have gen : ∀ (xs : List ℕ) (acc : ℕ), (∀ p ∈ xs, 0 < p) → (∀ p ∈ xs, p ∣ D) →
      ((xs.foldl (fun a p => a + D / p) acc : ℕ) : ℚ) = (acc : ℚ) + (D : ℚ) * invSumQ xs := by
    intro xs
    induction xs with
    | nil => intro acc _ _; simp [invSumQ]
    | cons p ps ih =>
      intro acc hp hd
      simp only [List.foldl_cons, invSumQ]
      rw [ih (acc + D / p) (fun r hr => hp r (by simp [hr])) (fun r hr => hd r (by simp [hr]))]
      have hdiv : ((D / p : ℕ) : ℚ) = (D : ℚ) / (p : ℚ) :=
        Nat.cast_div (hd p (by simp)) (Nat.cast_ne_zero.mpr (ne_of_gt (hp p (by simp))))
      push_cast
      rw [hdiv]
      ring
  simpa using gen l 0 hpos hdvd

private lemma dvd_listProd_of_mem {l : List ℕ} {p : ℕ} (hp : p ∈ l) : p ∣ listProd l := by
  induction l with
  | nil => simp at hp
  | cons x xs ih =>
    simp only [List.mem_cons] at hp
    simp only [listProd]
    rcases hp with rfl | hp'
    · exact dvd_mul_right p _
    · exact dvd_mul_of_dvd_right (ih hp') x

private def checkRow (row : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (i, q, t, B) := row
  let pref := smallPrimes.take i
  let tail := (smallPrimes.drop i).take t
  let tail1 := (smallPrimes.drop i).take (t + 1)
  match smallPrimes[i]?, smallPrimes[i + t]? with
  | some q0, some pnext =>
    let M := listProd pref
    let cap := M * q * q * (12 * B) * (12 * B)
    let den := listProd tail
    let num := tail.foldl (fun acc p => acc + den / p) 0
    (q0 == q) && (23 ≤ B) && (i + t + 1 ≤ smallPrimes.length) &&
    (M * q * 12 * (B + 2) ≤ 2 ^ (B + 1)) &&
    (cap < listProd tail1) &&
    (15 * num ≤ 4 * den) &&
    (pnext < 1070)
  | _, _ => false

private lemma qTable_all_ok : qTable.all checkRow = true := by
  decide +kernel

private lemma q_mem_qTable_check :
    ∀ p ∈ smallPrimes, 19 ≤ p → p ≤ 509 → ∃ i t B, (i, p, t, B) ∈ qTable := by
  have h : smallPrimes.all (fun p =>
      !(decide (19 ≤ p) && decide (p ≤ 509)) || qTable.any (fun r => r.2.1 == p)) = true := by
    decide +kernel
  intro p hp h19 h509
  have hh := List.all_eq_true.mp h p hp
  simp only [h19, h509, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.any_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨i, q, t, B⟩, hmem, rfl⟩ := hh
  exact ⟨i, t, B, hmem⟩

private lemma q17_check :
    smallPrimes[6]? = some 17 ∧
    listProd (smallPrimes.take 6) = 30030 ∧
    30030 * 17 * 12 * (27 + 2) ≤ 2 ^ (27 + 1) ∧
    30030 * 320 * 320 < listProd ((smallPrimes.drop 6).take 7) ∧
    4 * ((smallPrimes.drop 6).take 6).foldl (fun a p => a + listProd ((smallPrimes.drop 6).take 6) / p) 0
      ≤ listProd ((smallPrimes.drop 6).take 6) ∧
    30030 * 17 * 17 * (12 * 27) * (12 * 27) < listProd ((smallPrimes.drop 6).take 9) ∧
    300 * ((smallPrimes.drop 6).take 8).foldl (fun a p => a + listProd ((smallPrimes.drop 6).take 8) / p) 0
      ≤ 89 * listProd ((smallPrimes.drop 6).take 8) ∧
    smallPrimes[6 + 8]? = some 47 := by
  decide +kernel

private lemma smallPrimes_pos : ∀ p ∈ smallPrimes, 0 < p := by
  have h : smallPrimes.all (fun p => decide (0 < p)) = true := by decide +kernel
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have h : smallPrimes.all isPrimeBool = true := by decide +kernel
  intro p hp
  have hpb := List.all_eq_true.mp h p hp
  have hpos := smallPrimes_pos p hp
  by_contra hnp
  -- Prove isPrimeBool p = false for composite p < 1070
  have plt : p < 1070 := by
    have hlt : smallPrimes.all (fun x => decide (x < 1070)) = true := by decide +kernel
    simpa using List.all_eq_true.mp hlt p hp
  have hp2 : 2 ≤ p := by
    have h2 : smallPrimes.all (fun x => decide (2 ≤ x)) = true := by decide +kernel
    simpa using List.all_eq_true.mp h2 p hp
  have hmin : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at this
  have hdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm2 : 2 ≤ p.minFac := hmin.two_le
  have hm33 : p.minFac < 34 := by nlinarith
  have go_false : ∀ (fuel d : ℕ), d ≤ p.minFac → p.minFac < d + fuel →
      primeGo p d fuel = false := by
    intro fuel
    induction fuel with
    | zero => intro d h1 h2; omega
    | succ f ih =>
      intro d h1 h2
      simp only [primeGo]
      have hdd : d * d ≤ p := by nlinarith only [h1, hsq]
      rw [if_neg (by omega)]
      by_cases hdiv : p % d = 0
      · rw [if_pos (beq_iff_eq.mpr hdiv)]
      · rw [if_neg (by simpa using hdiv)]
        have hlt_d : d < p.minFac := by
          rcases lt_or_eq_of_le h1 with h | rfl
          · exact h
          · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hdiv
        exact ih (d + 1) (by omega) (by omega)
  unfold isPrimeBool at hpb
  rw [if_neg (by omega)] at hpb
  have hf := go_false 40 2 hm2 (by omega)
  rw [hf] at hpb
  exact Bool.false_ne_true hpb

private lemma prefix_prod_le_take (S : List ℕ) (i q : ℕ)
    (hnd : S.Nodup) (hpr : ∀ p ∈ S, p.Prime) (hlt : ∀ p ∈ S, p < q)
    (hi : i < smallPrimes.length) (hq : smallPrimes[i] = q) (hqlt : q < 1070) :
    listProd S ≤ listProd (smallPrimes.take i) := by
  have hsub : S.toFinset ⊆ (smallPrimes.take i).toFinset := by
    intro p hp
    rw [List.mem_toFinset] at hp ⊢
    have hpm := mem_smallPrimes_of_prime (hpr p hp) (lt_trans (hlt p hp) hqlt)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpm
    have hji : j < i := by
      by_contra hge
      have hij : i ≤ j := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hij with rfl | hlt'
      · have := hlt smallPrimes[i] hp; omega
      · have := List.pairwise_iff_getElem.mp smallPrimes_pairwise_check i j hi hj hlt'
        have := hlt smallPrimes[j] hp; omega
    rw [List.mem_iff_getElem]
    refine ⟨j, ?_, ?_⟩
    · simp; omega
    · rw [List.getElem_take]
  have hnd_take : (smallPrimes.take i).Nodup :=
    smallPrimes_pairwise_check.nodup.take
  rw [listProd_eq_finset_prod hnd, listProd_eq_finset_prod hnd_take]
  exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => by
    rw [List.mem_toFinset] at hp
    exact smallPrimes_pos p (List.mem_of_mem_take hp))

private lemma tail_bound_from_primes (T : List ℕ) (i q t : ℕ) (hi : i < smallPrimes.length)
    (hq : smallPrimes[i] = q) (hpair : T.Pairwise (· < ·)) (hpr : ∀ p ∈ T, p.Prime)
    (hge : ∀ p ∈ T, q ≤ p) (hit : i + t + 1 ≤ smallPrimes.length)
    (hpnext_lt : smallPrimes[i + t]'(by omega) < 1070)
    (hprod_cap : listProd T < listProd ((smallPrimes.drop i).take (t + 1))) :
    T.length ≤ t ∧ invSumQ T ≤ invSumQ ((smallPrimes.drop i).take t) := by
  set b := (smallPrimes.drop i).take (t + 1) with hb_def
  have hb_len : b.length = t + 1 := by simp [hb_def]; omega
  have hb_pair : b.Pairwise (· < ·) := (pairwise_drop_aux i smallPrimes smallPrimes_pairwise_check).take
  set P := smallPrimes[i + t]'(by omega) with hP_def
  have hblt_le : ∀ y ∈ b, y ≤ P := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
    have hj_t : j ≤ t := by omega
    rw [List.getElem_take, List.getElem_drop]
    rcases eq_or_lt_of_le hj_t with rfl | hlt'
    · exact le_rfl
    · exact le_of_lt (List.pairwise_iff_getElem.mp smallPrimes_pairwise_check (i + j) (i + t) (by omega) (by omega) (by omega))
  have hb_all_lt : ∀ y ∈ b, y < P + 1 := fun y hy => Nat.lt_succ_of_le (hblt_le y hy)
  have hmem_drop_b : ∀ x ∈ T, x < P + 1 → x ∈ b := by
    intro x hx hxP
    have hxd : x ∈ smallPrimes.drop i :=
      smallPrimes_drop_all_ge i q hi hq x (hpr x hx) (hge x hx) (by omega)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxd
    have hj_le : j ≤ t := by
      by_contra hgt
      have h1 : P < (smallPrimes.drop i)[j] := by
        rw [List.getElem_drop]
        exact List.pairwise_iff_getElem.mp smallPrimes_pairwise_check (i + t) (i + j) (by omega) (by simp at hj; omega) (by omega)
      omega
    rw [List.mem_iff_getElem]
    refine ⟨j, by omega, ?_⟩
    rw [List.getElem_take]
  have hrel : ∀ x ∈ T, ∀ y ∈ b, y ≤ x ∨ x ∈ b := by
    intro x hx y hy
    by_cases hxP : x < P + 1
    · exact Or.inr (hmem_drop_b x hx hxP)
    · exact Or.inl (le_trans (hblt_le y hy) (by omega))
  have hdom : ∀ j (ha : j < T.length) (hb' : j < b.length), b[j] ≤ T[j] :=
    all_primes_lt_le_take T b (P + 1) hpair hb_pair hmem_drop_b hb_all_lt hrel
  have hlen_le : T.length ≤ t := by
    by_contra hgt
    have hge_b : b.length ≤ T.length := by omega
    have hle := listProd_ge_of_dom T b (fun z hz => (hpr z hz).pos) hdom hge_b
    omega
  set bt := (smallPrimes.drop i).take t with hbt_def
  have hbt_len : bt.length = t := by simp [hbt_def]; omega
  have hdom_t : ∀ j (ha : j < T.length) (hb' : j < bt.length), bt[j] ≤ T[j] := by
    intro j ha hb'
    have h := hdom j ha (by omega)
    simpa [hb_def, hbt_def, List.getElem_take] using h
  have hsinv : invSumQ T ≤ invSumQ bt :=
    invSumQ_le_of_dom T bt (fun x hx => (hpr x hx).pos)
      (fun y hy => smallPrimes_pos y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))
      hdom_t (by omega)
  exact ⟨hlen_le, hsinv⟩

private lemma big_q_bound (q t : ℕ) (hq : 521 ≤ q) (hprod : q ^ t < 4 ^ q * 1296 * q ^ 4) :
    4 * t ≤ q := by
  have h2pow : 1296 ^ 4 * q ^ 16 ≤ 2 ^ q := by
    have hbase : 1296 ^ 4 * 521 ^ 16 ≤ 2 ^ 521 := by
      have h1 : 1296 ≤ 2 ^ 11 := by norm_num
      have h2 : 521 ≤ 2 ^ 10 := by norm_num
      calc 1296 ^ 4 * 521 ^ 16
          ≤ (2 ^ 11) ^ 4 * (2 ^ 10) ^ 16 := Nat.mul_le_mul (Nat.pow_le_pow_left h1 4) (Nat.pow_le_pow_left h2 16)
        _ = 2 ^ 204 := by rw [← pow_mul, ← pow_mul, ← pow_add]
        _ ≤ 2 ^ 521 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have step : ∀ k : ℕ, 521 ≤ k → 1296 ^ 4 * k ^ 16 ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact hbase
      | succ m hm ih =>
        have hstep : (m + 1) ^ 16 ≤ 2 * m ^ 16 := by
          have hc : 522 ^ 16 ≤ 2 * 521 ^ 16 := by norm_num
          have hmul : 521 ^ 16 * (m + 1) ^ 16 ≤ 521 ^ 16 * (2 * m ^ 16) := by
            calc 521 ^ 16 * (m + 1) ^ 16
                = (521 * (m + 1)) ^ 16 := by rw [← mul_pow]
              _ ≤ (522 * m) ^ 16 := Nat.pow_le_pow_left (by omega) 16
              _ = 522 ^ 16 * m ^ 16 := by rw [mul_pow]
              _ ≤ (2 * 521 ^ 16) * m ^ 16 := Nat.mul_le_mul_right _ hc
              _ = 521 ^ 16 * (2 * m ^ 16) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)
        calc 1296 ^ 4 * (m + 1) ^ 16
            ≤ 1296 ^ 4 * (2 * m ^ 16) := Nat.mul_le_mul_left _ hstep
          _ = 2 * (1296 ^ 4 * m ^ 16) := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by ring
    exact step q hq
  have h4pow : q ^ (4 * t) ≤ q ^ q := by
    calc q ^ (4 * t) = (q ^ t) ^ 4 := by rw [← pow_mul, mul_comm]
      _ ≤ (4 ^ q * 1296 * q ^ 4) ^ 4 := Nat.pow_le_pow_left (le_of_lt hprod) 4
      _ = 256 ^ q * (1296 ^ 4 * q ^ 16) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show q * 4 = 4 * q by ring, pow_mul]
          norm_num
          ring
      _ ≤ 256 ^ q * 2 ^ q := Nat.mul_le_mul_left _ h2pow
      _ = 512 ^ q := by rw [← mul_pow]; norm_num
      _ ≤ q ^ q := Nat.pow_le_pow_left (by omega) q
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp h4pow

private lemma log_le_of_big_q (n q : ℕ) (hq : 521 ≤ q) (hn : n < 4 ^ q * q * (12 * Nat.log 2 n)) :
    12 * Nat.log 2 n ≤ 36 * q := by
  suffices hL : Nat.log 2 n ≤ 3 * q by omega
  have h0 : (4 ^ q * q * 12) * (3 * q + 1) ≤ 2 ^ (3 * q) := by
    have hpoly : q * 12 * (3 * q + 1) ≤ 2 ^ q := by
      have hbase : 521 * 12 * (3 * 521 + 1) ≤ 2 ^ 521 := by
        calc 521 * 12 * (3 * 521 + 1) ≤ 2 ^ 24 := by norm_num
          _ ≤ 2 ^ 521 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
      have step : ∀ k : ℕ, 521 ≤ k → k * 12 * (3 * k + 1) ≤ 2 ^ k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hbase
        | succ m hm ih =>
          have hs : (m + 1) * 12 * (3 * (m + 1) + 1) ≤ 2 * (m * 12 * (3 * m + 1)) := by nlinarith
          calc (m + 1) * 12 * (3 * (m + 1) + 1)
              ≤ 2 * (m * 12 * (3 * m + 1)) := hs
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by ring
      exact step q hq
    have h4q : 4 ^ q = 2 ^ (2 * q) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    calc (4 ^ q * q * 12) * (3 * q + 1)
        = 2 ^ (2 * q) * (q * 12 * (3 * q + 1)) := by rw [h4q]; ring
      _ ≤ 2 ^ (2 * q) * 2 ^ q := Nat.mul_le_mul_left _ hpoly
      _ = 2 ^ (3 * q) := by rw [← pow_add]; congr 1; ring
  have h0' : (4 ^ q * q * 12) * ((3 * q - 1) + 2) ≤ 2 ^ ((3 * q - 1) + 1) := by
    have : 3 * q - 1 + 1 = 3 * q := by omega
    have : 3 * q - 1 + 2 = 3 * q + 1 := by omega
    simpa [‹3 * q - 1 + 1 = 3 * q›, ‹3 * q - 1 + 2 = 3 * q + 1›] using h0
  have hn' : n < 4 ^ q * q * 12 * Nat.log 2 n := by simpa [mul_assoc] using hn
  have h := log_le_of_mul_lt n (4 ^ q * q * 12) (3 * q - 1) hn' h0'
  omega

private lemma big_q_sinv_le (T : List ℕ) (q : ℕ) (hq : 0 < q) (hge : ∀ p ∈ T, q ≤ p) :
    invSumQ T ≤ (T.length : ℚ) / (q : ℚ) := by
  induction T with
  | nil => simp [invSumQ]
  | cons p ps ih =>
    simp only [invSumQ, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : (1 : ℚ) / p ≤ (1 : ℚ) / q :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr (hge p (by simp)))
    have h2 := ih (fun r hr => hge r (by simp [hr]))
    rw [add_div]
    linarith

private lemma big_q_main {n M : ℕ} {T : List ℕ} {q : ℕ}
    (hL : 23 ≤ Nat.log 2 n) (hM : 0 < M) (hMD : M * (12 * Nat.log 2 n) ≤ n)
    (hM_le : M ≤ 4 ^ q) (hn_lt : n < M * q * (12 * Nat.log 2 n))
    (hprod : M * listProd T < n * n) (hnd : T.Nodup)
    (hpr : ∀ p ∈ T, p.Prime) (hge : ∀ p ∈ T, q ≤ p) (hq : 521 ≤ q) :
    3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) ≤ 3 / 4 ∧
    (3 / 4 : ℚ) * ((n : ℚ) / M) + (3 * T.toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
  have hL_lt : 12 * Nat.log 2 n ≤ 36 * q := by
    apply log_le_of_big_q n q hq
    calc n < M * q * (12 * Nat.log 2 n) := hn_lt
      _ ≤ 4 ^ q * q * (12 * Nat.log 2 n) := by gcongr
  have hT_pow : q ^ T.length ≤ listProd T := by
    clear hprod
    induction T with
    | nil => simp [listProd]
    | cons p ps ih =>
      simp only [List.length_cons, listProd, pow_succ']
      exact Nat.mul_le_mul (hge p (by simp)) (ih (List.nodup_cons.mp hnd).2 (fun r hr => hpr r (by simp [hr])) (fun r hr => hge r (by simp [hr])))
  have hT_prod_lt : listProd T < 4 ^ q * 1296 * q ^ 4 := by
    have hcancel : listProd T < M * (q * (12 * Nat.log 2 n)) ^ 2 := by
      have h1 : M * listProd T < M * (M * (q * (12 * Nat.log 2 n)) ^ 2) := by
        calc M * listProd T < n * n := hprod
          _ < (M * q * (12 * Nat.log 2 n)) * (M * q * (12 * Nat.log 2 n)) :=
              Nat.mul_lt_mul_of_lt_of_lt hn_lt hn_lt
          _ = M * (M * (q * (12 * Nat.log 2 n)) ^ 2) := by ring
      exact lt_of_mul_lt_mul_left h1 (Nat.zero_le M)
    calc listProd T < M * (q * (12 * Nat.log 2 n)) ^ 2 := hcancel
      _ ≤ 4 ^ q * (q * (36 * q)) ^ 2 := by gcongr
      _ = 4 ^ q * 1296 * q ^ 4 := by ring
  have h4t : 4 * T.length ≤ q := big_q_bound q T.length hq (lt_of_le_of_lt hT_pow hT_prod_lt)
  have hsinv : 3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) ≤ 3 / 4 := by
    rw [← invSumQ_eq_finset_sum hnd]
    have h1 := big_q_sinv_le T q (by omega) hge
    have h2 : (T.length : ℚ) / (q : ℚ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (by norm_num)]
      have : (4 * T.length : ℚ) ≤ (q : ℚ) := by exact_mod_cast h4t
      linarith
    linarith
  have h9t : 9 * T.length ≤ 2 * (Nat.log 2 n + 1) := by
    have h512 : 2 ^ (9 * T.length) ≤ listProd T := by
      calc 2 ^ (9 * T.length) = 512 ^ T.length := by rw [pow_mul]; norm_num
        _ ≤ q ^ T.length := Nat.pow_le_pow_left (by omega) _
        _ ≤ listProd T := hT_pow
    have hn_le : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hlt2 : 2 ^ (9 * T.length) < 2 ^ (2 * (Nat.log 2 n + 1)) := by
      calc 2 ^ (9 * T.length) ≤ listProd T := h512
        _ ≤ M * listProd T := Nat.le_mul_of_pos_left _ hM
        _ < n * n := hprod
        _ < 2 ^ (Nat.log 2 n + 1) * 2 ^ (Nat.log 2 n + 1) := Nat.mul_lt_mul_of_lt_of_lt hn_le hn_le
        _ = 2 ^ (2 * (Nat.log 2 n + 1)) := by rw [← pow_add]; congr 1; ring
    exact le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2)
  have hcard : T.toFinset.card = T.length := List.toFinset_card_of_nodup hnd
  have hterm : (3 / 4 : ℚ) * ((n : ℚ) / M) + (3 * T.toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
    have hnm : (12 * Nat.log 2 n : ℚ) ≤ (n : ℚ) / M := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hM)]
      exact_mod_cast (by linarith : 12 * Nat.log 2 n * M ≤ n)
    rw [hcard]
    have h9tq : (9 * T.length : ℚ) ≤ 2 * (Nat.log 2 n + 1 : ℚ) := by exact_mod_cast h9t
    have hLq : (23 : ℚ) ≤ Nat.log 2 n := by exact_mod_cast hL
    linarith
  exact ⟨hsinv, hterm⟩

theorem main : OMA.R_oeis_a229130_R2.H3 := by
  intro n hn23 _
  set L := Nat.log 2 n with hL_def
  have hL23 : 23 ≤ L := by
    have := Nat.log_mono_right (b := 2) hn23
    have hlog23 : Nat.log 2 (2 ^ 23) = 23 := Nat.log_pow (by norm_num) 23
    omega
  set D := 12 * L with hD_def
  have hD276 : 276 ≤ D := by omega
  set Q := (n - 1) * (n + 1) with hQ_def
  have hQ_pos : 0 < Q := by
    have : 2 ≤ n := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hQ_lt : Q < n * n := by
    have h1 : (n - 1) * (n + 1) + 1 = n * n := by zify [show 1 ≤ n by omega]; ring
    omega
  have hcap_ge : 30393 ≤ n / D := by
    have hD_pos : 0 < D := by omega
    rw [Nat.le_div_iff_mul_le hD_pos]
    have hpow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
    have haux : ∀ k : ℕ, 23 ≤ k → 30393 * (12 * k) ≤ 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have : 30393 * (12 * (m + 1)) ≤ 2 * (30393 * (12 * m)) := by nlinarith
        calc 30393 * (12 * (m + 1)) ≤ 2 * (30393 * (12 * m)) := this
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by ring
    exact le_trans (haux L hL23) hpow
  set P := Q.primeFactors with hP_def
  set pl := P.sort (· ≤ ·) with hpl_def
  have hpl_nd : pl.Nodup := P.sort_nodup (· ≤ ·)
  have hpl_pair_le : pl.Pairwise (· ≤ ·) := P.pairwise_sort (· ≤ ·)
  have hpl_pair_strict : pl.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hle := List.pairwise_iff_getElem.mp hpl_pair_le i j hi hj hij
    have hne : pl[i] ≠ pl[j] := fun heq => by
      have hinj := (List.nodup_iff_injective_getElem.mp hpl_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
      have hval : i = j := by simpa using congrArg Fin.val hinj
      omega
    omega
  have hpl_mem : ∀ p, p ∈ pl ↔ p ∈ P := fun p => P.mem_sort (· ≤ ·)
  have hpl_pr : ∀ p ∈ pl, p.Prime ∧ p ∣ Q := fun p hp => by
    have := Nat.mem_primeFactors.mp ((hpl_mem p).mp hp)
    exact ⟨this.1, this.2.1⟩
  set cap := n / D with hcap_def
  set S := (greedyTake cap pl 1).1 with hS_def
  set T := (greedyTake cap pl 1).2 with hT_def
  have hST : S ++ T = pl := greedyTake_append cap pl 1
  have hS_nd : S.Nodup := (hST ▸ hpl_nd).of_append_left
  have hT_nd : T.Nodup := (hST ▸ hpl_nd).of_append_right
  have hT_pair : T.Pairwise (· < ·) := (List.pairwise_append.mp (hST ▸ hpl_pair_strict)).2.1
  have hS_pr : ∀ p ∈ S, p.Prime ∧ p ∣ Q := fun p hp => hpl_pr p (hST ▸ List.mem_append_left _ hp)
  have hT_pr : ∀ p ∈ T, p.Prime ∧ p ∣ Q := fun p hp => hpl_pr p (hST ▸ List.mem_append_right _ hp)
  set M := listProd S with hM_def
  have hM_pos : 0 < M := listProd_pos (fun p hp => (hS_pr p hp).1.pos)
  have hM_sq : Squarefree M := squarefree_of_nodup_prime hS_nd (fun p hp => (hS_pr p hp).1)
  have hM_dvd : M ∣ Q := listProd_dvd_of_nodup_mem hS_nd hS_pr
  have hM_le_cap : M ≤ cap := by
    have := greedyTake_prod_le cap pl 1 (by omega)
    simpa [hS_def, hM_def] using this
  have hMD : M * D ≤ n := by
    have hD_pos : 0 < D := by omega
    exact (Nat.le_div_iff_mul_le hD_pos).mp hM_le_cap
  have h4M : 4 * M < n := by nlinarith
  obtain ⟨m, hm_elig, hmn, hm_mod, hm_lt⟩ := exists_good_m n M hM_pos h4M
  refine ⟨m, M, hm_elig, hmn, hM_pos, hM_sq, hM_dvd, hm_mod, hm_lt, ?_⟩
  have hT_eq_filter : Q.primeFactors.filter (fun p => ¬ p ∣ M) = T.toFinset := by
    ext p
    simp only [Finset.mem_filter, List.mem_toFinset, ← hP_def, ← hpl_mem]
    constructor
    · rintro ⟨hp_pl, hp_ndvd⟩
      rw [← hST, List.mem_append] at hp_pl
      rcases hp_pl with hpS | hpT
      · exfalso; exact hp_ndvd (dvd_listProd_of_mem hpS)
      · exact hpT
    · intro hpT
      refine ⟨hST ▸ List.mem_append_right _ hpT, ?_⟩
      intro hdvd
      -- p prime, p | prod S => p in S, contradicting nodup of S ++ T
      have hdiv_mem : ∀ (ls : List ℕ), (∀ r ∈ ls, r.Prime) → p ∣ listProd ls → p ∈ ls := by
        intro ls hls hd
        induction ls with
        | nil =>
          simp [listProd] at hd
          exact absurd hd (hT_pr p hpT).1.ne_one
        | cons r rs ihr =>
          simp only [listProd] at hd
          rcases (hT_pr p hpT).1.dvd_mul.mp hd with h1 | h2
          · have heq := ((Nat.prime_dvd_prime_iff_eq (hT_pr p hpT).1 (hls r (by simp))).mp h1)
            subst heq; simp
          · exact List.mem_cons_of_mem r (ihr (fun x hx => hls x (by simp [hx])) h2)
      have hpS := hdiv_mem S (fun r hr => (hS_pr r hr).1) hdvd
      have hdisj := List.disjoint_of_nodup_append (hST ▸ hpl_nd)
      exact hdisj hpS hpT
  rw [hT_eq_filter]
  have hST_prod_lt : M * listProd T < n * n := by
    have hdvd_pl : listProd pl ∣ Q := listProd_dvd_of_nodup_mem hpl_nd hpl_pr
    have heq_p : listProd pl = M * listProd T := by rw [← hST, listProd_append]
    rw [← heq_p]
    exact lt_of_le_of_lt (Nat.le_of_dvd hQ_pos hdvd_pl) hQ_lt
  cases hT_cases : T with
  | nil =>
    simp only [List.toFinset_nil, Finset.sum_empty, mul_zero, zero_add]
    have hdiv_ge : D ≤ n / M := div_M_ge_of_budget hM_pos hMD
    have hnm_div : n / M ≤ (n - m) / M + 3 := by
      have hq_m : m / M ≤ 3 :=
        Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM_pos).mpr (by linarith))
      have hn_eq : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
      have hm_eq : m = M * (m / M) + m % M := (Nat.div_add_mod m M).symm
      have hsub : n - m = M * (n / M - m / M) := by
        rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub, Nat.mul_div_right _ hM_pos]; omega
    omega
  | cons q qs =>
    have hgt_cap : cap < M * q := by
      have := greedyTake_next_gt cap pl 1 q qs (by simpa [hT_def] using hT_cases)
      simpa [hS_def, hM_def] using this
    have hn_lt : n < M * q * D := by
      have hD_pos : 0 < D := by omega
      have hle : cap + 1 ≤ M * q := by omega
      have : n < (cap + 1) * D := by
        have := Nat.div_add_mod n D
        have := Nat.mod_lt n hD_pos
        nlinarith
      nlinarith
    have ⟨hS_lt_q, hT_ge_q⟩ := greedyTake_fst_lt_of_pairwise cap pl 1 q qs hpl_pair_strict (by simpa [hT_def] using hT_cases)
    have hq_pr : q.Prime := (hT_pr q (by rw [hT_cases]; simp)).1
    have hq_ge_17 : 17 ≤ q := by
      by_contra hlt17
      have hq_le13 : q ≤ 13 := by
        have hq16 : q ≤ 16 := by omega
        interval_cases q
        all_goals first | omega | (exfalso; norm_num at hq_pr)
      have hM_le_prim : M ≤ 2310 := by
        have h1 := listProd_le_primorial S q hS_nd (fun p hp => (hS_pr p hp).1) hS_lt_q
        have h2 : primorial (q - 1) ≤ primorial 12 := primorial_mono (by omega)
        have h3 : primorial 12 = 2310 := by decide
        omega
      have : M * q ≤ 30030 := by nlinarith
      omega
    by_cases hq_big : 521 ≤ q
    · have hM_le_4 : M ≤ 4 ^ q := listProd_le_four_pow S q hS_nd (fun p hp => (hS_pr p hp).1) hS_lt_q
      have hT_nd' : (q :: qs).Nodup := hT_cases ▸ hT_nd
      have hT_pr' : ∀ p ∈ (q :: qs), p.Prime := fun p hp => (hT_pr p (hT_cases ▸ hp)).1
      have hprod' : M * listProd (q :: qs) < n * n := hT_cases ▸ hST_prod_lt
      have ⟨hs, ht⟩ := big_q_main hL23 hM_pos hMD hM_le_4 hn_lt hprod' hT_nd' hT_pr' hT_ge_q hq_big
      exact budget_of_rat_bound hM_pos hm_mod hm_lt hmn hs ht
    · by_cases hq17 : q = 17
      · subst hq17
        have hq17c := q17_check
        have hi6 : 6 < smallPrimes.length := by rw [smallPrimes_length]; omega
        have hsp6 : smallPrimes[6] = 17 := by
          have := hq17c.1
          rw [List.getElem?_eq_getElem hi6] at this
          simpa using this
        have hM_le30 : M ≤ 30030 := by
          have := prefix_prod_le_take S 6 17 hS_nd (fun p hp => (hS_pr p hp).1) hS_lt_q hi6 hsp6 (by omega)
          rw [hq17c.2.1] at this
          exact this
        have hL_le27 : L ≤ 27 := by
          apply log_le_of_mul_lt n (30030 * 17 * 12) 27
          · calc n < M * 17 * (12 * L) := hn_lt
              _ ≤ 30030 * 17 * (12 * L) := by gcongr
              _ = 30030 * 17 * 12 * L := by ring
          · exact hq17c.2.2.1
        have hT_pair' : (17 :: qs).Pairwise (· < ·) := hT_cases ▸ hT_pair
        have hT_nd' : (17 :: qs).Nodup := hT_cases ▸ hT_nd
        have hT_pr' : ∀ p ∈ (17 :: qs), p.Prime := fun p hp => (hT_pr p (hT_cases ▸ hp)).1
        have hprod' : M * listProd (17 :: qs) < n * n := hT_cases ▸ hST_prod_lt
        by_cases hnm320 : n < 320 * M
        · have hcap_T : listProd (17 :: qs) < listProd ((smallPrimes.drop 6).take 7) := by
            have h1 : M * listProd (17 :: qs) < M * (30030 * 320 * 320) := by
              calc M * listProd (17 :: qs) < n * n := hprod'
                _ < (320 * M) * (320 * M) := Nat.mul_lt_mul_of_lt_of_lt hnm320 hnm320
                _ = M * (M * 320 * 320) := by ring
                _ ≤ M * (30030 * 320 * 320) := by gcongr
            exact lt_of_lt_of_le (lt_of_mul_lt_mul_left h1 (Nat.zero_le M)) (le_of_lt hq17c.2.2.2.1)
          have hpn : smallPrimes[6 + 6]'(by rw [smallPrimes_length]; omega) < 1070 := by
            have h12 : smallPrimes[6 + 6]? = some 41 := by decide +kernel
            rw [List.getElem?_eq_getElem (by rw [smallPrimes_length]; omega)] at h12
            simp only [Option.some.injEq] at h12
            rw [h12]; omega
          have ⟨hlen, hsinv_l⟩ := tail_bound_from_primes (17 :: qs) 6 17 6 hi6 hsp6 hT_pair' hT_pr' hT_ge_q (by rw [smallPrimes_length]; omega) hpn hcap_T
          have hsinv : 3 * (∑ p ∈ (17 :: qs).toFinset, (1 : ℚ) / p) ≤ 3 / 4 := by
            rw [← invSumQ_eq_finset_sum hT_nd']
            generalize hbt_eq : (smallPrimes.drop 6).take 6 = bt
            have hbt_pos : ∀ p ∈ bt, 0 < p := fun p hp => smallPrimes_pos p (List.mem_of_mem_drop (List.mem_of_mem_take (hbt_eq ▸ hp)))
            have hD_pos : 0 < listProd bt := listProd_pos hbt_pos
            have hf := foldl_div_eq_invSumQ bt (listProd bt) hD_pos hbt_pos (fun p hp => dvd_listProd_of_mem hp)
            have hchk_q : (4 : ℚ) * ((bt.foldl (fun a p => a + listProd bt / p) 0 : ℕ) : ℚ) ≤ (listProd bt : ℚ) := by
              rw [← hbt_eq]; exact_mod_cast hq17c.2.2.2.2.1
            rw [hf] at hchk_q
            have hbt_inv : invSumQ bt ≤ 1 / 4 := by
              have hDp : (0 : ℚ) < (listProd bt : ℚ) := Nat.cast_pos.mpr hD_pos
              have : (listProd bt : ℚ) * (4 * invSumQ bt) ≤ (listProd bt : ℚ) * 1 := by linarith
              have := le_of_mul_le_mul_left this hDp
              linarith
            rw [hbt_eq] at hsinv_l
            linarith
          have hterm : (3 / 4 : ℚ) * ((n : ℚ) / M) + (3 * (17 :: qs).toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
            rw [List.toFinset_card_of_nodup hT_nd']
            have hnm : (276 : ℚ) ≤ (n : ℚ) / M := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
              have h276M : 276 * M ≤ n := by
                calc 276 * M = M * 276 := by ring
                  _ ≤ M * D := Nat.mul_le_mul_left M hD276
                  _ ≤ n := hMD
              exact_mod_cast h276M
            have hlq : ((17 :: qs).length : ℚ) ≤ 6 := by exact_mod_cast hlen
            linarith
          exact budget_of_rat_bound hM_pos hm_mod hm_lt hmn hsinv hterm
        · have hnm_ge : 320 * M ≤ n := Nat.le_of_not_lt hnm320
          have hcap_T : listProd (17 :: qs) < listProd ((smallPrimes.drop 6).take 9) := by
            have h1 : M * listProd (17 :: qs) < M * (30030 * 17 * 17 * (12 * 27) * (12 * 27)) := by
              have hnb : n < M * 17 * (12 * 27) := by
                calc n < M * 17 * (12 * L) := hn_lt
                  _ ≤ M * 17 * (12 * 27) := by gcongr
              calc M * listProd (17 :: qs) < n * n := hprod'
                _ < (M * 17 * (12 * 27)) * (M * 17 * (12 * 27)) := Nat.mul_lt_mul_of_lt_of_lt hnb hnb
                _ = M * (M * 17 * 17 * (12 * 27) * (12 * 27)) := by ring
                _ ≤ M * (30030 * 17 * 17 * (12 * 27) * (12 * 27)) := by gcongr
            exact lt_of_lt_of_le (lt_of_mul_lt_mul_left h1 (Nat.zero_le M)) (le_of_lt hq17c.2.2.2.2.2.1)
          have hpn : smallPrimes[6 + 8]'(by rw [smallPrimes_length]; omega) < 1070 := by
            have := hq17c.2.2.2.2.2.2.2
            rw [List.getElem?_eq_getElem (by rw [smallPrimes_length]; omega)] at this
            simp only [Option.some.injEq] at this
            omega
          have ⟨hlen, hsinv_l⟩ := tail_bound_from_primes (17 :: qs) 6 17 8 hi6 hsp6 hT_pair' hT_pr' hT_ge_q (by rw [smallPrimes_length]; omega) hpn hcap_T
          have hsinv : 3 * (∑ p ∈ (17 :: qs).toFinset, (1 : ℚ) / p) ≤ 89 / 100 := by
            rw [← invSumQ_eq_finset_sum hT_nd']
            generalize hbt_eq : (smallPrimes.drop 6).take 8 = bt
            have hbt_pos : ∀ p ∈ bt, 0 < p := fun p hp => smallPrimes_pos p (List.mem_of_mem_drop (List.mem_of_mem_take (hbt_eq ▸ hp)))
            have hD_pos : 0 < listProd bt := listProd_pos hbt_pos
            have hf := foldl_div_eq_invSumQ bt (listProd bt) hD_pos hbt_pos (fun p hp => dvd_listProd_of_mem hp)
            have hchk_q : (300 : ℚ) * ((bt.foldl (fun a p => a + listProd bt / p) 0 : ℕ) : ℚ) ≤ 89 * (listProd bt : ℚ) := by
              rw [← hbt_eq]; exact_mod_cast hq17c.2.2.2.2.2.2.1
            rw [hf] at hchk_q
            have hbt_inv : 3 * invSumQ bt ≤ 89 / 100 := by
              have hDp : (0 : ℚ) < (listProd bt : ℚ) := Nat.cast_pos.mpr hD_pos
              have : (listProd bt : ℚ) * (300 * invSumQ bt) ≤ (listProd bt : ℚ) * 89 := by linarith
              have := le_of_mul_le_mul_left this hDp
              linarith
            rw [hbt_eq] at hsinv_l
            linarith
          have hterm : (89 / 100 : ℚ) * ((n : ℚ) / M) + (3 * (17 :: qs).toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
            rw [List.toFinset_card_of_nodup hT_nd']
            have hnm : (320 : ℚ) ≤ (n : ℚ) / M := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]; exact_mod_cast hnm_ge
            have hlq : ((17 :: qs).length : ℚ) ≤ 8 := by exact_mod_cast hlen
            linarith
          exact budget_of_rat_bound hM_pos hm_mod hm_lt hmn hsinv hterm
      · have hq19 : 19 ≤ q := by
          have : q ≠ 18 := fun h => by subst h; norm_num at hq_pr
          omega
        have hq509 : q ≤ 509 := by
          by_contra hgt
          have h510 : 510 ≤ q := by omega
          have h520 : q ≤ 520 := by omega
          interval_cases q <;> norm_num at hq_pr
        have hqm : q ∈ smallPrimes := mem_smallPrimes_of_prime hq_pr (by omega)
        obtain ⟨i, t, B, hrow_mem⟩ := q_mem_qTable_check q hqm hq19 hq509
        have hok := List.all_eq_true.mp qTable_all_ok (i, q, t, B) hrow_mem
        unfold checkRow at hok
        dsimp only at hok
        cases hgi : smallPrimes[i]? with
        | none => simp [hgi] at hok
        | some q0 =>
          cases hgn : smallPrimes[i + t]? with
          | none => simp [hgi, hgn] at hok
          | some pnext =>
            simp only [hgi, hgn, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
            rcases hok with ⟨⟨⟨⟨⟨⟨hq0eq, hB23⟩, hlen_ok⟩, hpow_ok⟩, hcap_ok⟩, hsum_ok⟩, hpnext_lt⟩
            rw [hq0eq] at hgi
            have hi : i < smallPrimes.length := by omega
            have hspi : smallPrimes[i] = q := by
              rw [List.getElem?_eq_getElem hi] at hgi; simpa using hgi
            have hspn : smallPrimes[i + t]'(by omega) = pnext := by
              rw [List.getElem?_eq_getElem (by omega)] at hgn; simpa using hgn
            set Mmax := listProd (smallPrimes.take i)
            have hM_le_max : M ≤ Mmax :=
              prefix_prod_le_take S i q hS_nd (fun p hp => (hS_pr p hp).1) hS_lt_q hi hspi (by omega)
            have hL_le_B : L ≤ B := by
              apply log_le_of_mul_lt n (Mmax * q * 12) B
              · calc n < M * q * (12 * L) := hn_lt
                  _ ≤ Mmax * q * (12 * L) := by gcongr
                  _ = Mmax * q * 12 * L := by ring
              · exact hpow_ok
            have hT_pair' : (q :: qs).Pairwise (· < ·) := hT_cases ▸ hT_pair
            have hT_nd' : (q :: qs).Nodup := hT_cases ▸ hT_nd
            have hT_pr' : ∀ p ∈ (q :: qs), p.Prime := fun p hp => (hT_pr p (hT_cases ▸ hp)).1
            have hprod' : M * listProd (q :: qs) < n * n := hT_cases ▸ hST_prod_lt
            have hcap_T : listProd (q :: qs) < listProd ((smallPrimes.drop i).take (t + 1)) := by
              have hnb : n < M * q * (12 * B) := by
                calc n < M * q * (12 * L) := hn_lt
                  _ ≤ M * q * (12 * B) := by gcongr
              have h1 : M * listProd (q :: qs) < M * (Mmax * q * q * (12 * B) * (12 * B)) := by
                calc M * listProd (q :: qs) < n * n := hprod'
                  _ < (M * q * (12 * B)) * (M * q * (12 * B)) := Nat.mul_lt_mul_of_lt_of_lt hnb hnb
                  _ = M * (M * q * q * (12 * B) * (12 * B)) := by ring
                  _ ≤ M * (Mmax * q * q * (12 * B) * (12 * B)) := by gcongr
              exact lt_of_lt_of_le (lt_of_mul_lt_mul_left h1 (Nat.zero_le M)) (le_of_lt hcap_ok)
            have ⟨hlen, hsinv_l⟩ := tail_bound_from_primes (q :: qs) i q t hi hspi hT_pair' hT_pr' hT_ge_q hlen_ok (by omega) hcap_T
            have hsinv : 3 * (∑ p ∈ (q :: qs).toFinset, (1 : ℚ) / p) ≤ 4 / 5 := by
              rw [← invSumQ_eq_finset_sum hT_nd']
              generalize hbt_eq : (smallPrimes.drop i).take t = bt
              have hbt_pos : ∀ p ∈ bt, 0 < p := fun p hp => smallPrimes_pos p (List.mem_of_mem_drop (List.mem_of_mem_take (hbt_eq ▸ hp)))
              have hD_pos : 0 < listProd bt := listProd_pos hbt_pos
              have hf := foldl_div_eq_invSumQ bt (listProd bt) hD_pos hbt_pos (fun p hp => dvd_listProd_of_mem hp)
              have hchk_q : (15 : ℚ) * ((bt.foldl (fun a p => a + listProd bt / p) 0 : ℕ) : ℚ) ≤ 4 * (listProd bt : ℚ) := by
                rw [← hbt_eq]; exact_mod_cast hsum_ok
              rw [hf] at hchk_q
              have hbt_inv : 3 * invSumQ bt ≤ 4 / 5 := by
                have hDp : (0 : ℚ) < (listProd bt : ℚ) := Nat.cast_pos.mpr hD_pos
                have : (listProd bt : ℚ) * (15 * invSumQ bt) ≤ (listProd bt : ℚ) * 4 := by linarith
                have := le_of_mul_le_mul_left this hDp
                linarith
              rw [hbt_eq] at hsinv_l
              linarith
            have h2t : 2 * (q :: qs).length ≤ L := by
              have h16 : 2 ^ (4 * (q :: qs).length) ≤ listProd (q :: qs) := by
                have aux : ∀ ls : List ℕ, (∀ p ∈ ls, 16 ≤ p) → 16 ^ ls.length ≤ listProd ls := by
                  intro ls hls
                  induction ls with
                  | nil => simp [listProd]
                  | cons x xs ih =>
                    simp only [List.length_cons, listProd, pow_succ']
                    exact Nat.mul_le_mul (hls x (by simp)) (ih (fun r hr => hls r (by simp [hr])))
                calc 2 ^ (4 * (q :: qs).length) = 16 ^ (q :: qs).length := by rw [pow_mul]; norm_num
                  _ ≤ listProd (q :: qs) := aux (q :: qs) (fun p hp => by have := hT_ge_q p hp; omega)
              have hn_le : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
              have hlt2 : 2 ^ (4 * (q :: qs).length) < 2 ^ (2 * (L + 1)) := by
                calc 2 ^ (4 * (q :: qs).length) ≤ listProd (q :: qs) := h16
                  _ ≤ M * listProd (q :: qs) := Nat.le_mul_of_pos_left _ hM_pos
                  _ < n * n := hprod'
                  _ < 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_lt_mul_of_lt_of_lt hn_le hn_le
                  _ = 2 ^ (2 * (L + 1)) := by rw [← pow_add]; congr 1; ring
              have hlt3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt2
              omega
            have hterm : (4 / 5 : ℚ) * ((n : ℚ) / M) + (3 * (q :: qs).toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
              rw [List.toFinset_card_of_nodup hT_nd']
              have hnm : (12 * L : ℚ) ≤ (n : ℚ) / M := by
                rw [le_div_iff₀ (Nat.cast_pos.mpr hM_pos)]
                exact_mod_cast (show 12 * L * M ≤ n by rw [mul_comm]; exact hMD)
              have h2tq : (2 * (q :: qs).length : ℚ) ≤ L := by exact_mod_cast h2t
              have hLq : (23 : ℚ) ≤ L := by exact_mod_cast hL23
              linarith only [hnm, h2tq, hLq]
            exact budget_of_rat_bound hM_pos hm_mod hm_lt hmn hsinv hterm

end OMA.P_oeis_a229130_R2_H3

theorem OMA.solution : OMA.R_oeis_a229130_R2.H3 :=
  OMA.P_oeis_a229130_R2_H3.main
