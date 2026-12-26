import OMAReductions.R_oeis_a229130_R2
import Mathlib

/-!
# Proof of oeis-a229130.R2.H2

For any eligible non-seed `n < 2^23`, let `Q = (n - 1) * (n + 1)`, sort `Q.primeFactors`
ascending, and take `M` to be the product of the longest prefix `S` with `M * 276 <= n`.

* If `T` (the excluded prime factors) is empty, `n / M >= 276 > 9`.
* If `q = head T >= 19`, then `listProd T < 2^46 < prod(19..53)` gives `|T| <= 8`
  and `3 * sum(1/p) <= 4/5`, while `3 * 8 + 10 = 34 <= 276 / 5`.
* If `q = 17`, then `listProd T < 17 * 276 * 2^23 < prod(17..43)` gives `|T| <= 7`
  and `3 * sum(1/p) <= 82/100`, while `3 * 7 + 10 = 31 <= 276 * 18 / 100`.
* If `q = 13`, then `listProd T < 13 * 276 * 2^23 < prod(13..41)` gives `|T| <= 7`:
  for `|T| <= 6`, `3 * sum(1/p) <= 896/1000` suffices at `n / M >= 276`;
  for `|T| = 7`, `M * prod(13..37) <= n^2 - 1` forces `n / M >= 1667`
  (noting `n^2 - 1 != 7420961227680` when `M = 2310`), so `3 * sum(1/p) <= 977/1000` suffices.
* If `q <= 11` (so `n < 637560`), a kernel-verified decision tree splitting on prime
  divisibility and intervals closes every branch either analytically or via a
  balanced binary search tree of factorized certificates for the finite CRT leaves.
-/

namespace OMA.P_oeis_a229130_R2_H2

open Finset

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]

private def primesTo809 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809]

private def seedList : List ℕ :=
  [1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 46, 47, 49, 50, 51, 53, 54, 55, 56, 59, 61, 62, 64, 65, 66, 67, 69, 71, 74, 76, 77, 79, 83, 85, 86, 89, 91, 92, 94, 99, 101, 103, 104, 106, 109, 111, 113, 116, 118, 119, 121, 125, 131, 134, 139, 141, 146, 149, 151, 154, 155, 161, 164, 166, 169, 176, 179, 181, 188, 191, 194, 196, 197, 199, 209, 211, 221, 229, 239, 241, 246, 251, 254, 259, 265, 271, 274, 281, 286, 307, 309, 311, 316, 329, 331, 341, 349, 351, 356, 379, 386, 389, 391, 419, 421, 428, 439, 449, 454, 461, 469, 491, 496, 526, 559, 571, 631, 659, 664, 671, 701, 727, 769, 781, 881, 911, 1079, 1091, 1121, 1156, 1189, 1231, 1301, 1429, 1574, 1616, 2276, 2311, 2729, 3191, 3431, 3739, 4369, 5851]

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

private lemma invSumQ_append (a b : List ℕ) : invSumQ (a ++ b) = invSumQ a + invSumQ b := by
  induction a with
  | nil => simp [invSumQ]
  | cons x xs ih => simp [invSumQ, ih, add_assoc]

private lemma invSumQ_nonneg (l : List ℕ) : 0 ≤ invSumQ l := by
  induction l with
  | nil => simp [invSumQ]
  | cons p ps ih => simp only [invSumQ]; positivity

private lemma dvd_listProd_of_mem {p : ℕ} {l : List ℕ} (h : p ∈ l) : p ∣ listProd l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [listProd]
    rcases List.mem_cons.mp h with rfl | h'
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h') _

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

private lemma prime_mem_listProd_dvd {p : ℕ} (hp : p.Prime) :
    ∀ (ls : List ℕ), (∀ r ∈ ls, r.Prime) → p ∣ listProd ls → p ∈ ls
  | [], _, hd => by simp [listProd] at hd; exact absurd hd hp.ne_one
  | r :: rs, hls, hd => by
    simp only [listProd] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · have heq := (Nat.prime_dvd_prime_iff_eq hp (hls r (by simp))).mp h1
      subst heq; simp
    · exact List.mem_cons_of_mem r (prime_mem_listProd_dvd hp rs (fun x hx => hls x (by simp [hx])) h2)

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
    · simp only [listProd]; rw [← mul_assoc]; exact ih (m * p) h
    · simpa [listProd] using hm

private lemma greedyTake_next_gt (cap : ℕ) (l : List ℕ) (m q : ℕ) (qs : List ℕ)
    (h : (greedyTake cap l m).2 = q :: qs) :
    cap < m * listProd (greedyTake cap l m).1 * q := by
  induction l generalizing m with
  | nil => simp [greedyTake] at h
  | cons p ps ih =>
    simp only [greedyTake] at h ⊢
    split_ifs at h ⊢ with hp
    · simp only [listProd]; rw [← mul_assoc]; exact ih (m * p) h
    · simp only [List.cons.injEq] at h
      rcases h with ⟨rfl, _⟩
      simp only [listProd, mul_one]; omega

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
      rcases List.mem_cons.mp hp with hpeq | hp'
      · have hqmem : q ∈ (greedyTake cap xs (m * x)).2 := by rw [h]; simp
        have hqxs : q ∈ xs := (greedyTake_append cap xs (m * x)) ▸ List.mem_append_right _ hqmem
        rw [hpeq]; exact hpair.1 q hqxs
      · exact h1 p hp'
    · simp only [List.cons.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨by simp, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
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

private lemma budget_of_rat_bound {n m M : ℕ} {T : List ℕ} {c : ℚ}
    (hM : 0 < M) (hm_mod : m % M = n % M) (hm_lt : m < 4 * M) (hmn : m < n)
    (hsinv : 3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) ≤ c)
    (hterm : c * ((n : ℚ) / M) + (3 * T.toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M) :
    3 * (∑ p ∈ T.toFinset, (n / (M * p) + 1)) + 6 < (n - m) / M := by
  have hnm_div : n / M ≤ (n - m) / M + 3 := by
    have hq_m : m / M ≤ 3 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM).mpr (by linarith))
    have hn_eq : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
    have hm_eq : m = M * (m / M) + m % M := (Nat.div_add_mod m M).symm
    have hsub : n - m = M * (n / M - m / M) := by rw [Nat.mul_sub_left_distrib]; omega
    rw [hsub, Nat.mul_div_right _ hM]; omega
  have hsum_q : (∑ p ∈ T.toFinset, ((n / (M * p) + 1 : ℕ) : ℚ)) ≤
      (∑ p ∈ T.toFinset, (1 : ℚ) / p) * ((n : ℚ) / M) + (T.toFinset.card : ℚ) := by
    calc (∑ p ∈ T.toFinset, ((n / (M * p) + 1 : ℕ) : ℚ))
        = (∑ p ∈ T.toFinset, ((n / (M * p) : ℕ) : ℚ)) + (T.toFinset.card : ℚ) := by
          simp [Finset.sum_add_distrib]
      _ ≤ (∑ p ∈ T.toFinset, ((n : ℚ) / (M * p))) + (T.toFinset.card : ℚ) := by
          gcongr with p _
          have : ((n / (M * p) : ℕ) : ℚ) ≤ (n : ℚ) / ((M * p : ℕ) : ℚ) := Nat.cast_div_le
          simpa [Nat.cast_mul] using this
      _ = (∑ p ∈ T.toFinset, (1 : ℚ) / p) * ((n : ℚ) / M) + (T.toFinset.card : ℚ) := by
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
  have hnm_ge : (n : ℚ) / M - 1 < ((n / M : ℕ) : ℚ) := by
    have hMp : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
    have hn_lt : n < (n / M + 1) * M := by
      have := Nat.div_add_mod n M; have := Nat.mod_lt n hM; nlinarith
    have hn_lt_q : (n : ℚ) < ((n / M : ℕ) + 1 : ℚ) * (M : ℚ) := by exact_mod_cast hn_lt
    have : (n : ℚ) / M < ((n / M : ℕ) : ℚ) + 1 := (div_lt_iff₀ hMp).mpr hn_lt_q
    linarith
  have hnm_nonneg : (0 : ℚ) ≤ (n : ℚ) / M := by positivity
  have h1 : ((3 * (∑ p ∈ T.toFinset, (n / (M * p) + 1)) + 6 : ℕ) : ℚ) ≤
      c * ((n : ℚ) / M) + (3 * T.toFinset.card + 6 : ℚ) := by
    have hcast : ((3 * (∑ p ∈ T.toFinset, (n / (M * p) + 1)) + 6 : ℕ) : ℚ) =
        3 * (∑ p ∈ T.toFinset, ((n / (M * p) + 1 : ℕ) : ℚ)) + 6 := by push_cast; rfl
    have hmul : 3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) * ((n : ℚ) / M) ≤ c * ((n : ℚ) / M) :=
      mul_le_mul_of_nonneg_right hsinv hnm_nonneg
    rw [hcast]
    nlinarith
  have hlt_q : ((3 * (∑ p ∈ T.toFinset, (n / (M * p) + 1)) + 6 : ℕ) : ℚ) <
      (((n - m) / M : ℕ) : ℚ) := by
    have hnm_div_q : ((n / M : ℕ) : ℚ) ≤ (((n - m) / M : ℕ) : ℚ) + 3 := by exact_mod_cast hnm_div
    linarith
  exact_mod_cast hlt_q

private lemma foldl_div_eq_invSumQ (l : List ℕ) (D : ℕ) (_hD : 0 < D)
    (hpos : ∀ p ∈ l, 0 < p) (hdvd : ∀ p ∈ l, p ∣ D) :
    ((l.foldl (fun a p => a + D / p) 0 : ℕ) : ℚ) = (D : ℚ) * invSumQ l := by
  have aux (ls : List ℕ) (acc : ℕ) (hp : ∀ p ∈ ls, 0 < p) (hd : ∀ p ∈ ls, p ∣ D) :
      ((ls.foldl (fun a p => a + D / p) acc : ℕ) : ℚ) = (acc : ℚ) + (D : ℚ) * invSumQ ls := by
    induction ls generalizing acc with
    | nil => simp [invSumQ]
    | cons p ps ih =>
      simp only [List.foldl_cons, invSumQ]
      rw [ih (acc + D / p) (fun r hr => hp r (by simp [hr])) (fun r hr => hd r (by simp [hr]))]
      have hdiv : ((D / p : ℕ) : ℚ) = (D : ℚ) / (p : ℚ) :=
        Nat.cast_div (hd p (by simp)) (by exact_mod_cast (hp p (by simp)).ne')
      push_cast; rw [hdiv]; ring
  simpa using aux l 0 hpos hdvd

private lemma smallPrimes_length : smallPrimes.length = 80 := by decide +kernel
private lemma smallPrimes_pos : ∀ p ∈ smallPrimes, 0 < p := by decide +kernel
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, p.Prime := by
  have aux : ∀ p ∈ smallPrimes, 2 ≤ p ∧ (List.range p).all (fun d => d < 2 || p % d != 0) := by
    decide +kernel
  intro p hp
  have ⟨h2, hall⟩ := aux p hp
  rw [Nat.prime_def_lt']
  refine ⟨h2, fun m hm2 hmlt hd => ?_⟩
  have h := List.all_eq_true.mp hall m (List.mem_range.mpr hmlt)
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with hlt | hne
  · omega
  · exact hne (Nat.mod_eq_zero_of_dvd hd)

private lemma smallPrimes_pairwise : smallPrimes.Pairwise (· < ·) := by decide +kernel

private def gapOk (i : ℕ) : Bool :=
  match smallPrimes[i]?, smallPrimes[i + 1]? with
  | some a, some b => (List.range (b - a - 1)).all (fun k =>
      let r := a + 1 + k
      !(2 ≤ r && (List.range r).all (fun d => d < 2 || d * d > r || r % d != 0)))
  | _, _ => false

private lemma smallPrimes_complete :
    ∀ (i : ℕ) (hi : i + 1 < smallPrimes.length) (r : ℕ),
      r.Prime → smallPrimes[i] < r → r < smallPrimes[i + 1] → False := by
  have hchk : (List.range 79).all gapOk = true := by decide +kernel
  intro i hi r hr h1 h2
  have hi79 : i ∈ List.range 79 := List.mem_range.mpr (by rw [smallPrimes_length] at hi; omega)
  have h := List.all_eq_true.mp hchk i hi79
  unfold gapOk at h
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at h
  dsimp only at h
  have hk : r - smallPrimes[i] - 1 ∈ List.range (smallPrimes[i + 1] - smallPrimes[i] - 1) :=
    List.mem_range.mpr (by omega)
  have hf := List.all_eq_true.mp h _ hk
  have heq : smallPrimes[i] + 1 + (r - smallPrimes[i] - 1) = r := by omega
  rw [heq] at hf
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at hf
  rcases hf with hlt2 | hall
  · have := hr.two_le; omega
  · rw [List.all_eq_false] at hall
    obtain ⟨d, _, hdvd⟩ := hall
    by_cases h1d : d < 2
    · simp [h1d] at hdvd
    · by_cases h2d : d * d > r
      · simp [h2d] at hdvd
      · have hd3 : r % d = 0 := by
          by_contra hne; simp [h1d, h2d, hne] at hdvd
        have hdm : d ∣ r := Nat.dvd_of_mod_eq_zero hd3
        have hd2 : 2 ≤ d := Nat.le_of_not_lt h1d
        have hsq : d * d ≤ r := Nat.le_of_not_lt h2d
        have hdltr : d < r := by
          have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd2
          omega
        exact absurd ((Nat.prime_def_lt'.mp hr).2 d hd2 hdltr hdm) id

private lemma prime_elem_ge_nth {T : List ℕ} {i : ℕ}
    (hT_pair : T.Pairwise (· < ·)) (hT_pr : ∀ p ∈ T, p.Prime)
    (hi : i < smallPrimes.length) (hge : ∀ p ∈ T, smallPrimes[i] ≤ p)
    (k : ℕ) (hk : k < T.length) (hik : i + k < smallPrimes.length) :
    smallPrimes[i + k] ≤ T[k] := by
  induction k generalizing i T with
  | zero =>
    have hm : T[0] ∈ T := List.getElem_mem hk
    simpa using hge T[0] hm
  | succ k ih =>
    cases T with
    | nil => simp at hk
    | cons x xs =>
      rw [List.pairwise_cons] at hT_pair
      have hx_ge : smallPrimes[i] ≤ x := hge x (by simp)
      have hx_lt_all : ∀ p ∈ xs, x < p := hT_pair.1
      have hge_next : ∀ p ∈ xs, smallPrimes[i + 1] ≤ p := by
        intro p hp
        have hxp : x < p := hx_lt_all p hp
        have hsp_lt : smallPrimes[i] < p := lt_of_le_of_lt hx_ge hxp
        by_contra hlt
        exact smallPrimes_complete i (by omega) p (hT_pr p (by simp [hp])) hsp_lt (by omega)
      have hres := ih (i := i + 1) hT_pair.2 (fun p hp => hT_pr p (by simp [hp]))
        (by omega) hge_next (by simpa using hk) (by omega)
      convert hres using 1
      · congr 1; omega
      · simp

private lemma listProd_drop_take_le :
    ∀ (ls : List ℕ) (j : ℕ), j + ls.length ≤ smallPrimes.length →
      ls.Pairwise (· < ·) → (∀ p ∈ ls, p.Prime) →
      (∀ (hj0 : j < smallPrimes.length), ∀ p ∈ ls, smallPrimes[j] ≤ p) →
      listProd ((smallPrimes.drop j).take ls.length) ≤ listProd ls
  | [], _, _, _, _, _ => by simp [listProd]
  | x :: xs, j, hj, hp, hpr, hgej => by
    have hjl : j < smallPrimes.length := by simp at hj; omega
    have hj_len : j + xs.length + 1 ≤ smallPrimes.length := by simp [Nat.add_assoc] at hj ⊢; omega
    rw [List.pairwise_cons] at hp
    have hdrop : (smallPrimes.drop j).take (xs.length + 1) =
        smallPrimes[j]'hjl :: (smallPrimes.drop (j + 1)).take xs.length := by
      rw [List.drop_eq_getElem_cons hjl, List.take_succ_cons]
    rw [show (x :: xs).length = xs.length + 1 from rfl, hdrop]
    simp only [listProd]
    have hge_next : ∀ (hj1 : j + 1 < smallPrimes.length), ∀ p ∈ xs, smallPrimes[j + 1] ≤ p := by
      intro hj1 p hpm
      have hlt : smallPrimes[j]'hjl < p := lt_of_le_of_lt (hgej hjl x (by simp)) (hp.1 p hpm)
      by_contra hlt2
      exact smallPrimes_complete j hj1 p (hpr p (by simp [hpm])) hlt (by omega)
    exact Nat.mul_le_mul (hgej hjl x (by simp))
      (listProd_drop_take_le xs (j + 1) (by omega) hp.2 (fun p hpm => hpr p (by simp [hpm])) hge_next)

private lemma invSumQ_le_drop_take :
    ∀ (ls : List ℕ) (j : ℕ), j + ls.length ≤ smallPrimes.length →
      ls.Pairwise (· < ·) → (∀ p ∈ ls, p.Prime) →
      (∀ (hj0 : j < smallPrimes.length), ∀ p ∈ ls, smallPrimes[j] ≤ p) →
      invSumQ ls ≤ invSumQ ((smallPrimes.drop j).take ls.length)
  | [], _, _, _, _, _ => by simp [invSumQ]
  | x :: xs, j, hj, hp, hpr, hgej => by
    have hjl : j < smallPrimes.length := by simp at hj; omega
    have hj_len : j + xs.length + 1 ≤ smallPrimes.length := by simp [Nat.add_assoc] at hj ⊢; omega
    rw [List.pairwise_cons] at hp
    have hdrop : (smallPrimes.drop j).take (xs.length + 1) =
        smallPrimes[j]'hjl :: (smallPrimes.drop (j + 1)).take xs.length := by
      rw [List.drop_eq_getElem_cons hjl, List.take_succ_cons]
    rw [show (x :: xs).length = xs.length + 1 from rfl, hdrop]
    simp only [invSumQ]
    have hsp_pos : 0 < smallPrimes[j]'hjl := smallPrimes_pos _ (List.getElem_mem hjl)
    have h1 : (1 : ℚ) / (x : ℚ) ≤ (1 : ℚ) / (smallPrimes[j]'hjl : ℚ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hsp_pos) (Nat.cast_le.mpr (hgej hjl x (by simp)))
    have hge_next : ∀ (hj1 : j + 1 < smallPrimes.length), ∀ p ∈ xs, smallPrimes[j + 1] ≤ p := by
      intro hj1 p hpm
      have hlt : smallPrimes[j]'hjl < p := lt_of_le_of_lt (hgej hjl x (by simp)) (hp.1 p hpm)
      by_contra hlt2
      exact smallPrimes_complete j hj1 p (hpr p (by simp [hpm])) hlt (by omega)
    have h2 := invSumQ_le_drop_take xs (j + 1) (by omega) hp.2 (fun p hpm => hpr p (by simp [hpm])) hge_next
    linarith

private lemma tail_bound_from_primes (T : List ℕ) (i t : ℕ)
    (hi : i < smallPrimes.length)
    (hT_pair : T.Pairwise (· < ·)) (hT_pr : ∀ p ∈ T, p.Prime)
    (hge : ∀ p ∈ T, smallPrimes[i] ≤ p)
    (hit : i + t < smallPrimes.length)
    (hcap : listProd T < listProd ((smallPrimes.drop i).take (t + 1))) :
    T.length ≤ t ∧ invSumQ T ≤ invSumQ ((smallPrimes.drop i).take t) := by
  have hlen : T.length ≤ t := by
    by_contra hgt
    have hge_t1 : t + 1 ≤ T.length := by omega
    have h1 : listProd ((smallPrimes.drop i).take (t + 1)) ≤ listProd (T.take (t + 1)) := by
      have ht_len : (T.take (t + 1)).length = t + 1 := by simp [hge_t1]
      have := listProd_drop_take_le (T.take (t + 1)) i (by omega)
        (hT_pair.sublist (List.take_sublist _ _))
        (fun p hp => hT_pr p (List.mem_of_mem_take hp))
        (fun _ p hp => hge p (List.mem_of_mem_take hp))
      simpa [ht_len] using this
    have h2 : listProd (T.take (t + 1)) ≤ listProd T := by
      have hsplit : T.take (t + 1) ++ T.drop (t + 1) = T := List.take_append_drop _ _
      conv_rhs => rw [← hsplit, listProd_append]
      exact Nat.le_mul_of_pos_right _ (listProd_pos (fun p hp => (hT_pr p (List.mem_of_mem_drop hp)).pos))
    omega
  have hinv_T := invSumQ_le_drop_take T i (by omega) hT_pair hT_pr (fun _ => hge)
  have hmono : invSumQ ((smallPrimes.drop i).take T.length) ≤ invSumQ ((smallPrimes.drop i).take t) := by
    have hsplit : (smallPrimes.drop i).take t =
        (smallPrimes.drop i).take T.length ++ ((smallPrimes.drop i).take t).drop T.length := by
      have := (List.take_append_drop T.length ((smallPrimes.drop i).take t)).symm
      rw [List.take_take, Nat.min_eq_left hlen] at this
      exact this
    rw [hsplit, invSumQ_append]
    linarith [invSumQ_nonneg (((smallPrimes.drop i).take t).drop T.length)]
  exact ⟨hlen, le_trans hinv_T hmono⟩

/-! ### Part 1: Fast analytic proof for `q >= 13` (zero tables) -/

private lemma smallPrimes_5_to_11 :
    smallPrimes[5]'(by rw [smallPrimes_length]; omega) = 13 ∧
    smallPrimes[6]'(by rw [smallPrimes_length]; omega) = 17 ∧
    smallPrimes[7]'(by rw [smallPrimes_length]; omega) = 19 ∧
    smallPrimes[8]'(by rw [smallPrimes_length]; omega) = 23 ∧
    smallPrimes[9]'(by rw [smallPrimes_length]; omega) = 29 ∧
    smallPrimes[10]'(by rw [smallPrimes_length]; omega) = 31 ∧
    smallPrimes[11]'(by rw [smallPrimes_length]; omega) = 37 := by decide +kernel

private lemma q_ge_19_ok {n m M : ℕ} {T : List ℕ}
    (hMD : M * 276 ≤ n) (hM : 0 < M) (hprod : M * listProd T < 2 ^ 46)
    (hT_pair : T.Pairwise (· < ·)) (hT_nd : T.Nodup) (hT_pr : ∀ p ∈ T, p.Prime)
    (hge : ∀ p ∈ T, 19 ≤ p) (hm_mod : m % M = n % M) (hm_lt : m < 4 * M) (hmn : m < n) :
    3 * (∑ p ∈ T.toFinset, (n / (M * p) + 1)) + 6 < (n - m) / M := by
  have hi7 : 7 < smallPrimes.length := by rw [smallPrimes_length]; omega
  have hsp7 : smallPrimes[7]'(hi7) = 19 := smallPrimes_5_to_11.2.2.1
  have hcap : listProd T < listProd ((smallPrimes.drop 7).take 10) := by
    have h1 : listProd T < 2 ^ 46 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hM) hprod
    have h2 : 2 ^ 46 ≤ listProd ((smallPrimes.drop 7).take 10) := by decide +kernel
    omega
  have ⟨hlen, hinv_l⟩ := tail_bound_from_primes T 7 9 hi7 hT_pair hT_pr (by simpa [hsp7] using hge) (by rw [smallPrimes_length]; omega) hcap
  have hsinv : 3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) ≤ 84 / 100 := by
    rw [← invSumQ_eq_finset_sum hT_nd]
    have hbt : 3 * invSumQ ((smallPrimes.drop 7).take 9) ≤ 84 / 100 := by
      have : (smallPrimes.drop 7).take 9 = [19, 23, 29, 31, 37, 41, 43, 47, 53] := by decide +kernel
      rw [this]; simp only [invSumQ]; norm_num
    linarith
  have hterm : (84 / 100 : ℚ) * ((n : ℚ) / M) + (3 * T.toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
    rw [List.toFinset_card_of_nodup hT_nd]
    have hnm : (276 : ℚ) ≤ (n : ℚ) / M := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hM)]
      exact_mod_cast (show 276 * M ≤ n by linarith)
    have hlq : (T.length : ℚ) ≤ 9 := by exact_mod_cast hlen
    linarith
  exact budget_of_rat_bound hM hm_mod hm_lt hmn hsinv hterm

private lemma q_17_ok {n m M : ℕ} {T : List ℕ}
    (hMD : M * 276 ≤ n) (hM : 0 < M) (hn_lt_M : n < M * 17 * 276)
    (hprod : M * listProd T < n * n) (hn_lt_23 : n < 2 ^ 23)
    (hT_pair : T.Pairwise (· < ·)) (hT_nd : T.Nodup) (hT_pr : ∀ p ∈ T, p.Prime)
    (hge : ∀ p ∈ T, 17 ≤ p) (hm_mod : m % M = n % M) (hm_lt : m < 4 * M) (hmn : m < n) :
    3 * (∑ p ∈ T.toFinset, (n / (M * p) + 1)) + 6 < (n - m) / M := by
  have hi6 : 6 < smallPrimes.length := by rw [smallPrimes_length]; omega
  have hsp6 : smallPrimes[6]'(hi6) = 17 := smallPrimes_5_to_11.2.1
  have hprod_lt : listProd T < 17 * 276 * 2 ^ 23 := by
    have h1 : M * listProd T < M * (17 * 276 * 2 ^ 23) := by
      calc M * listProd T < n * n := hprod
        _ < (M * 17 * 276) * 2 ^ 23 := Nat.mul_lt_mul_of_lt_of_lt hn_lt_M hn_lt_23
        _ = M * (17 * 276 * 2 ^ 23) := by ring
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le M)
  have hcap : listProd T < listProd ((smallPrimes.drop 6).take 8) := by
    have h2 : 17 * 276 * 2 ^ 23 ≤ listProd ((smallPrimes.drop 6).take 8) := by decide +kernel
    omega
  have ⟨hlen, hinv_l⟩ := tail_bound_from_primes T 6 7 hi6 hT_pair hT_pr (by simpa [hsp6] using hge) (by rw [smallPrimes_length]; omega) hcap
  have hsinv : 3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) ≤ 82 / 100 := by
    rw [← invSumQ_eq_finset_sum hT_nd]
    have hbt : 3 * invSumQ ((smallPrimes.drop 6).take 7) ≤ 82 / 100 := by
      have : (smallPrimes.drop 6).take 7 = [17, 19, 23, 29, 31, 37, 41] := by decide +kernel
      rw [this]; simp only [invSumQ]; norm_num
    linarith
  have hterm : (82 / 100 : ℚ) * ((n : ℚ) / M) + (3 * T.toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
    rw [List.toFinset_card_of_nodup hT_nd]
    have hnm : (276 : ℚ) ≤ (n : ℚ) / M := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hM)]
      exact_mod_cast (show 276 * M ≤ n by linarith)
    have hlq : (T.length : ℚ) ≤ 7 := by exact_mod_cast hlen
    linarith
  exact budget_of_rat_bound hM hm_mod hm_lt hmn hsinv hterm

private lemma listProd_le_2310 {S : List ℕ} (hnd : S.Nodup)
    (hpr : ∀ p ∈ S, p.Prime) (hlt : ∀ p ∈ S, p < 13) : listProd S ∣ 2310 := by
  apply listProd_dvd_of_nodup_mem hnd
  intro p hp
  have h1 := hpr p hp
  have h2 := hlt p hp
  refine ⟨h1, ?_⟩
  interval_cases p <;> first | decide | exact absurd h1 (by decide)

private lemma list_eq_7 (ls : List ℕ) (hl : ls.length = 7) :
    ls = [ls[0]'(by omega), ls[1]'(by omega), ls[2]'(by omega), ls[3]'(by omega),
          ls[4]'(by omega), ls[5]'(by omega), ls[6]'(by omega)] := by
  match ls with
  | [a0, a1, a2, a3, a4, a5, a6] => rfl
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_ =>
    simp at hl

private lemma q_13_ok {n m M : ℕ} {S T : List ℕ}
    (hMD : M * 276 ≤ n) (hM_eq : M = listProd S) (hM : 0 < M)
    (hn_lt_M : n < M * 13 * 276) (hdvd_MT : M * listProd T ∣ (n - 1) * (n + 1))
    (hn_lt_23 : n < 2 ^ 23) (hn_pos : 2 ≤ n)
    (hS_nd : S.Nodup) (hS_pr : ∀ p ∈ S, p.Prime) (hS_lt : ∀ p ∈ S, p < 13)
    (hT_pair : T.Pairwise (· < ·)) (hT_nd : T.Nodup) (hT_pr : ∀ p ∈ T, p.Prime)
    (hge : ∀ p ∈ T, 13 ≤ p) (hm_mod : m % M = n % M) (hm_lt : m < 4 * M) (hmn : m < n) :
    3 * (∑ p ∈ T.toFinset, (n / (M * p) + 1)) + 6 < (n - m) / M := by
  have hQ_pos : 0 < (n - 1) * (n + 1) := Nat.mul_pos (by omega) (by omega)
  have hprod : M * listProd T ≤ (n - 1) * (n + 1) := Nat.le_of_dvd hQ_pos hdvd_MT
  have hi5 : 5 < smallPrimes.length := by rw [smallPrimes_length]; omega
  have hsp5 : smallPrimes[5]'(hi5) = 13 := smallPrimes_5_to_11.1
  have hQ_lt : (n - 1) * (n + 1) < n * n := by
    have : (n - 1) * (n + 1) + 1 = n * n := by zify [show 1 ≤ n by omega]; ring
    omega
  have hprod_lt : listProd T < 13 * 276 * 2 ^ 23 := by
    have h1 : M * listProd T < M * (13 * 276 * 2 ^ 23) := by
      calc M * listProd T ≤ (n - 1) * (n + 1) := hprod
        _ < n * n := hQ_lt
        _ < (M * 13 * 276) * 2 ^ 23 := Nat.mul_lt_mul_of_lt_of_lt hn_lt_M hn_lt_23
        _ = M * (13 * 276 * 2 ^ 23) := by ring
    exact lt_of_mul_lt_mul_left h1 (Nat.zero_le M)
  have hcap7 : listProd T < listProd ((smallPrimes.drop 5).take 8) := by
    have h2 : 13 * 276 * 2 ^ 23 ≤ listProd ((smallPrimes.drop 5).take 8) := by decide +kernel
    omega
  have ⟨hlen7, hinv7⟩ := tail_bound_from_primes T 5 7 hi5 hT_pair hT_pr (by simpa [hsp5] using hge) (by rw [smallPrimes_length]; omega) hcap7
  by_cases hle6 : T.length ≤ 6
  · have hsinv : 3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) ≤ 896 / 1000 := by
      rw [← invSumQ_eq_finset_sum hT_nd]
      have hinvT := invSumQ_le_drop_take T 5 (by rw [smallPrimes_length]; omega) hT_pair hT_pr (fun _ p hp => by rw [hsp5]; exact hge p hp)
      have hmono : invSumQ ((smallPrimes.drop 5).take T.length) ≤ invSumQ ((smallPrimes.drop 5).take 6) := by
        have hsplit : (smallPrimes.drop 5).take 6 =
            (smallPrimes.drop 5).take T.length ++ ((smallPrimes.drop 5).take 6).drop T.length := by
          have := (List.take_append_drop T.length ((smallPrimes.drop 5).take 6)).symm
          rw [List.take_take, Nat.min_eq_left hle6] at this; exact this
        rw [hsplit, invSumQ_append]
        linarith [invSumQ_nonneg (((smallPrimes.drop 5).take 6).drop T.length)]
      have hbt : 3 * invSumQ ((smallPrimes.drop 5).take 6) ≤ 896 / 1000 := by
        have : (smallPrimes.drop 5).take 6 = [13, 17, 19, 23, 29, 31] := by decide +kernel
        rw [this]; simp only [invSumQ]; norm_num
      linarith
    have hterm : (896 / 1000 : ℚ) * ((n : ℚ) / M) + (3 * T.toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
      rw [List.toFinset_card_of_nodup hT_nd]
      have hnm : (276 : ℚ) ≤ (n : ℚ) / M := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hM)]
        exact_mod_cast (show 276 * M ≤ n by linarith)
      have hlq : (T.length : ℚ) ≤ 6 := by exact_mod_cast hle6
      linarith
    exact budget_of_rat_bound hM hm_mod hm_lt hmn hsinv hterm
  · have hlen_eq : T.length = 7 := by omega
    have hT_ge_prod : 3212440751 ≤ listProd T := by
      have h1 := listProd_drop_take_le T 5 (by rw [smallPrimes_length]; omega) hT_pair hT_pr (fun _ p hp => by rw [hsp5]; exact hge p hp)
      have h2 : listProd ((smallPrimes.drop 5).take 7) = 3212440751 := by decide +kernel
      rw [hlen_eq, h2] at h1; exact h1
    have hM_dvd : M ∣ 2310 := hM_eq ▸ listProd_le_2310 hS_nd hS_pr hS_lt
    have hM_le : M ≤ 2310 := Nat.le_of_dvd (by norm_num) hM_dvd
    have hQ_eq : (n - 1) * (n + 1) + 1 = n * n := by zify [show 1 ≤ n by omega]; ring
    by_cases hbig : M = 2310 ∧ 3212440751 < listProd T
    · rcases hbig with ⟨hM2310, hTgt⟩
      subst hM2310
      have hlast_ge : 41 ≤ T[6]'(by omega) := by
        by_contra hlt41
        have hall_le : ∀ k (hk : k < 7), T[k]'(by omega) ≤ smallPrimes[5 + k]'(by rw [smallPrimes_length]; omega) := by
          have hge_k : ∀ k (hk : k < 7), smallPrimes[5 + k]'(by rw [smallPrimes_length]; omega) ≤ T[k]'(by omega) :=
            fun k hk => prime_elem_ge_nth hT_pair hT_pr hi5 (by simpa [hsp5] using hge) k (by omega) (by rw [smallPrimes_length]; omega)
          have h6 : T[6]'(by omega) ≤ 37 := by
            have h6p : (T[6]'(by omega)).Prime := hT_pr _ (List.getElem_mem _)
            have h6g := hge_k 6 (by omega)
            have hsp11 : smallPrimes[5 + 6]'(by rw [smallPrimes_length]; omega) = 37 := smallPrimes_5_to_11.2.2.2.2.2.2
            rw [hsp11] at h6g
            have : T[6]'(by omega) ≤ 40 := by omega
            interval_cases (T[6]'(by omega)) <;> first | omega | exact absurd h6p (by decide)
          intro k hk
          have hlt_step : ∀ d, k + d = 6 → T[k]'(by omega) ≤ smallPrimes[5 + k]'(by rw [smallPrimes_length]; omega) := by
            intro d hd
            induction d generalizing k with
            | zero =>
              have hk6 : k = 6 := by omega
              subst hk6
              have hsp11 : smallPrimes[5 + 6]'(by rw [smallPrimes_length]; omega) = 37 := smallPrimes_5_to_11.2.2.2.2.2.2
              simpa [hsp11] using h6
            | succ d ihd =>
              have hlt1 : T[k]'(by omega) < T[k + 1]'(by omega) :=
                List.pairwise_iff_getElem.mp hT_pair k (k + 1) (by omega) (by omega) (by omega)
              have hnxt := ihd (k + 1) (by omega) (by omega)
              have hsp_lt : T[k]'(by omega) < smallPrimes[5 + (k + 1)]'(by rw [smallPrimes_length]; omega) := lt_of_lt_of_le hlt1 hnxt
              by_contra hgt
              exact smallPrimes_complete (5 + k) (by rw [smallPrimes_length]; omega) (T[k]'(by omega))
                (hT_pr _ (List.getElem_mem _)) (by omega) (by simpa [Nat.add_assoc] using hsp_lt)
          exact hlt_step (6 - k) (by omega)
        have hprod_le : listProd T ≤ 3212440751 := by
          have hsp := smallPrimes_5_to_11
          have hT_eq_l := list_eq_7 T hlen_eq
          have b0 := hall_le 0 (by omega); have b1 := hall_le 1 (by omega); have b2 := hall_le 2 (by omega)
          have b3 := hall_le 3 (by omega); have b4 := hall_le 4 (by omega); have b5 := hall_le 5 (by omega); have b6 := hall_le 6 (by omega)
          have e0 : T[0]'(by omega) ≤ 13 := by rw [hsp.1] at b0; exact b0
          have e1 : T[1]'(by omega) ≤ 17 := by rw [hsp.2.1] at b1; exact b1
          have e2 : T[2]'(by omega) ≤ 19 := by rw [hsp.2.2.1] at b2; exact b2
          have e3 : T[3]'(by omega) ≤ 23 := by rw [hsp.2.2.2.1] at b3; exact b3
          have e4 : T[4]'(by omega) ≤ 29 := by rw [hsp.2.2.2.2.1] at b4; exact b4
          have e5 : T[5]'(by omega) ≤ 31 := by rw [hsp.2.2.2.2.2.1] at b5; exact b5
          have e6 : T[6]'(by omega) ≤ 37 := by rw [hsp.2.2.2.2.2.2] at b6; exact b6
          rw [hT_eq_l]; simp only [listProd]
          calc T[0]'(by omega) * (T[1]'(by omega) * (T[2]'(by omega) * (T[3]'(by omega) * (T[4]'(by omega) * (T[5]'(by omega) * (T[6]'(by omega) * 1))))))
              ≤ 13 * (17 * (19 * (23 * (29 * (31 * (37 * 1)))))) := by gcongr
            _ = 3212440751 := by norm_num
        omega
      have hT_prod41 : 3559731643 ≤ listProd T := by
        have hge_k : ∀ k (hk : k < 7), smallPrimes[5 + k]'(by rw [smallPrimes_length]; omega) ≤ T[k]'(by omega) :=
          fun k hk => prime_elem_ge_nth hT_pair hT_pr hi5 (by simpa [hsp5] using hge) k (by omega) (by rw [smallPrimes_length]; omega)
        have hsp := smallPrimes_5_to_11
        have hT_eq_l := list_eq_7 T hlen_eq
        have b0 := hge_k 0 (by omega); have b1 := hge_k 1 (by omega); have b2 := hge_k 2 (by omega)
        have b3 := hge_k 3 (by omega); have b4 := hge_k 4 (by omega); have b5 := hge_k 5 (by omega)
        have e0 : 13 ≤ T[0]'(by omega) := by rw [hsp.1] at b0; exact b0
        have e1 : 17 ≤ T[1]'(by omega) := by rw [hsp.2.1] at b1; exact b1
        have e2 : 19 ≤ T[2]'(by omega) := by rw [hsp.2.2.1] at b2; exact b2
        have e3 : 23 ≤ T[3]'(by omega) := by rw [hsp.2.2.2.1] at b3; exact b3
        have e4 : 29 ≤ T[4]'(by omega) := by rw [hsp.2.2.2.2.1] at b4; exact b4
        have e5 : 31 ≤ T[5]'(by omega) := by rw [hsp.2.2.2.2.2.1] at b5; exact b5
        rw [hT_eq_l]; simp only [listProd]
        calc 3559731643 = 13 * (17 * (19 * (23 * (29 * (31 * (41 * 1)))))) := by norm_num
          _ ≤ T[0]'(by omega) * (T[1]'(by omega) * (T[2]'(by omega) * (T[3]'(by omega) * (T[4]'(by omega) * (T[5]'(by omega) * (T[6]'(by omega) * 1)))))) := by gcongr
      have hsinv : 3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) ≤ 97 / 100 := by
        rw [← invSumQ_eq_finset_sum hT_nd]
        have hge_k : ∀ k (hk : k < 7), smallPrimes[5 + k]'(by rw [smallPrimes_length]; omega) ≤ T[k]'(by omega) :=
          fun k hk => prime_elem_ge_nth hT_pair hT_pr hi5 (by simpa [hsp5] using hge) k (by omega) (by rw [smallPrimes_length]; omega)
        have hsp := smallPrimes_5_to_11
        have hT_eq_l := list_eq_7 T hlen_eq
        have b0 := hge_k 0 (by omega); have b1 := hge_k 1 (by omega); have b2 := hge_k 2 (by omega)
        have b3 := hge_k 3 (by omega); have b4 := hge_k 4 (by omega); have b5 := hge_k 5 (by omega)
        rw [hT_eq_l]; simp only [invSumQ]
        have e0 : 13 ≤ T[0]'(by omega) := by rw [hsp.1] at b0; exact b0
        have e1 : 17 ≤ T[1]'(by omega) := by rw [hsp.2.1] at b1; exact b1
        have e2 : 19 ≤ T[2]'(by omega) := by rw [hsp.2.2.1] at b2; exact b2
        have e3 : 23 ≤ T[3]'(by omega) := by rw [hsp.2.2.2.1] at b3; exact b3
        have e4 : 29 ≤ T[4]'(by omega) := by rw [hsp.2.2.2.2.1] at b4; exact b4
        have e5 : 31 ≤ T[5]'(by omega) := by rw [hsp.2.2.2.2.2.1] at b5; exact b5
        have d0 : (1 : ℚ) / T[0]'(by omega) ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast e0)
        have d1 : (1 : ℚ) / T[1]'(by omega) ≤ 1 / 17 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast e1)
        have d2 : (1 : ℚ) / T[2]'(by omega) ≤ 1 / 19 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast e2)
        have d3 : (1 : ℚ) / T[3]'(by omega) ≤ 1 / 23 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast e3)
        have d4 : (1 : ℚ) / T[4]'(by omega) ≤ 1 / 29 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast e4)
        have d5 : (1 : ℚ) / T[5]'(by omega) ≤ 1 / 31 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast e5)
        have d6 : (1 : ℚ) / T[6]'(by omega) ≤ 1 / 41 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hlast_ge)
        norm_num at d0 d1 d2 d3 d4 d5 d6 ⊢; linarith
      have hterm : (97 / 100 : ℚ) * ((n : ℚ) / 2310) + (3 * T.toFinset.card + 10 : ℚ) ≤ (n : ℚ) / 2310 := by
        rw [List.toFinset_card_of_nodup hT_nd, hlen_eq]
        have hnm_ge : 1241 * 2310 ≤ n := by
          have hsq : (1241 * 2310) * (1241 * 2310) ≤ n * n := by
            have : (1241 * 2310) * (1241 * 2310) ≤ 2310 * 3559731643 := by norm_num
            have : 2310 * 3559731643 ≤ 2310 * listProd T := Nat.mul_le_mul_left 2310 hT_prod41
            omega
          exact le_of_not_gt fun hlt => not_lt_of_ge hsq (Nat.mul_lt_mul_of_lt_of_lt hlt hlt)
        have hnm : (1241 : ℚ) ≤ (n : ℚ) / 2310 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast hnm_ge
        linarith
      exact budget_of_rat_bound (by norm_num) hm_mod hm_lt hmn hsinv hterm
    · have hsinv : 3 * (∑ p ∈ T.toFinset, (1 : ℚ) / p) ≤ 977 / 1000 := by
        rw [← invSumQ_eq_finset_sum hT_nd]
        have hbt : 3 * invSumQ ((smallPrimes.drop 5).take 7) ≤ 977 / 1000 := by
          have : (smallPrimes.drop 5).take 7 = [13, 17, 19, 23, 29, 31, 37] := by decide +kernel
          rw [this]; simp only [invSumQ]; norm_num
        linarith
      have hnm_ge : 1667 * M ≤ n := by
        by_cases hM_eq_2310 : M = 2310
        · subst hM_eq_2310
          have hTeq : listProd T = 3212440751 :=
            le_antisymm (Nat.le_of_not_lt fun hgt => hbig ⟨rfl, hgt⟩) hT_ge_prod
          rw [hTeq] at hdvd_MT
          rcases hdvd_MT with ⟨k, hk⟩
          have hk_ge1 : 1 ≤ k := by
            by_contra h0; have : k = 0 := by omega
            subst this; simp at hk; omega
          by_cases hk1 : k = 1
          · subst hk1
            have hnsq : n * n = 7420738134811 := by
              calc n * n = (n - 1) * (n + 1) + 1 := hQ_eq.symm
                _ = 2310 * 3212440751 * 1 + 1 := by rw [hk]
                _ = 7420738134811 := by norm_num
            by_cases hlo_n : n ≤ 2724103
            · have : n * n ≤ 2724103 * 2724103 := Nat.mul_le_mul hlo_n hlo_n
              omega
            · have hhi_n : 2724104 ≤ n := by omega
              have : 2724104 * 2724104 ≤ n * n := Nat.mul_le_mul hhi_n hhi_n
              omega
          · have hk2 : 2 ≤ k := by omega
            have hsq : (1667 * 2310) * (1667 * 2310) ≤ n * n := by
              have h1 : (1667 * 2310) * (1667 * 2310) ≤ 2310 * 3212440751 * 2 := by norm_num
              have h2 : 2310 * 3212440751 * 2 ≤ 2310 * 3212440751 * k := Nat.mul_le_mul_left _ hk2
              omega
            exact le_of_not_gt fun hlt => not_lt_of_ge hsq (Nat.mul_lt_mul_of_lt_of_lt hlt hlt)
        · have hM_le_1155 : M ≤ 1155 := by
            have hmul : M * (2310 / M) = 2310 := Nat.mul_div_cancel' hM_dvd
            have hne1 : 2310 / M ≠ 1 := fun h1 => by rw [h1, mul_one] at hmul; exact hM_eq_2310 hmul
            have hpos : 0 < 2310 / M := Nat.div_pos hM_le hM
            have hge2 : 2 ≤ 2310 / M := by omega
            have : M * 2 ≤ M * (2310 / M) := Nat.mul_le_mul_left M hge2
            omega
          have hsq : (1667 * M) * (1667 * M) ≤ n * n := by
            have h1 : 1667 * 1667 * M ≤ 3212440751 := by
              have : 1667 * 1667 * M ≤ 1667 * 1667 * 1155 := Nat.mul_le_mul_left _ hM_le_1155
              have : 1667 * 1667 * 1155 ≤ 3212440751 := by norm_num
              omega
            have h2 : M * (1667 * 1667 * M) ≤ M * 3212440751 := Nat.mul_le_mul_left M h1
            have h3 : M * 3212440751 ≤ M * listProd T := Nat.mul_le_mul_left M hT_ge_prod
            calc (1667 * M) * (1667 * M) = M * (1667 * 1667 * M) := by ring
              _ ≤ M * 3212440751 := h2
              _ ≤ M * listProd T := h3
              _ ≤ (n - 1) * (n + 1) := hprod
              _ ≤ n * n := by omega
          exact le_of_not_gt fun hlt => not_lt_of_ge hsq (Nat.mul_lt_mul_of_lt_of_lt hlt hlt)
      have hterm : (977 / 1000 : ℚ) * ((n : ℚ) / M) + (3 * T.toFinset.card + 10 : ℚ) ≤ (n : ℚ) / M := by
        rw [List.toFinset_card_of_nodup hT_nd, hlen_eq]
        have hnm : (1667 : ℚ) ≤ (n : ℚ) / M := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hM)]; exact_mod_cast hnm_ge
        linarith
      exact budget_of_rat_bound hM hm_mod hm_lt hmn hsinv hterm

/-! ### Part 2: Kernel-verified certificates and CRT+analytic tree for `q <= 11` -/

private def noDiv (p : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => if p < d * d then true else if p % d == 0 then false else noDiv p ds

private def isPrimeFast (p : ℕ) : Bool :=
  2 ≤ p && noDiv p primesTo809

private lemma primesTo809_complete : ∀ p, p.Prime → p ≤ 809 → p ∈ primesTo809 := by
  have hchk : ∀ p ∈ List.range 810,
      !(2 ≤ p && (List.range p).all (fun d => d < 2 || d * d > p || p % d != 0)) ||
      primesTo809.contains p := by decide +kernel
  intro p hp hle
  have h := hchk p (List.mem_range.mpr (by omega))
  by_cases hmem : p ∈ primesTo809
  · exact hmem
  · have hct : primesTo809.contains p = false := by
      cases hc : primesTo809.contains p
      · rfl
      · exfalso; exact hmem (by simpa [List.contains_eq_mem] using hc)
    rw [hct] at h
    simp only [Bool.or_false, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at h
    rcases h with hlt2 | hall
    · have := hp.two_le; omega
    · rw [List.all_eq_false] at hall
      obtain ⟨d, hdmem, hdvd⟩ := hall
      by_cases h1 : d < 2
      · simp [h1] at hdvd
      · by_cases h2 : d * d > p
        · simp [h2] at hdvd
        · have hd3 : p % d = 0 := by
            by_contra hne; simp [h1, h2, hne] at hdvd
          have hdm : d ∣ p := Nat.dvd_of_mod_eq_zero hd3
          exact absurd ((Nat.prime_def_lt'.mp hp).2 d (by omega) (by nlinarith) hdm) id

private lemma primesTo809_pairwise : primesTo809.Pairwise (· < ·) := by decide +kernel

private lemma isPrimeFast_sound : ∀ {p : ℕ}, p ≤ 654481 → isPrimeFast p = true → p.Prime := by
  intro p hle hp
  unfold isPrimeFast at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  rw [Nat.prime_def_minFac]
  by_contra hnp
  have h2 : 2 ≤ p := hp.1
  have hmp : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmsq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) (fun h => hnp (Nat.prime_def_minFac.mp h))
  have hml : p.minFac ≤ 809 := by nlinarith
  have hmem : p.minFac ∈ primesTo809 := primesTo809_complete p.minFac hmp hml
  have hno : ∀ (ds : List ℕ), ds.Pairwise (· < ·) → noDiv p ds = true → ∀ d ∈ ds, d * d ≤ p → ¬ d ∣ p := by
    intro ds
    induction ds with
    | nil => intro _ _ d hd; cases hd
    | cons x xs ih =>
      intro hpw hnd d hd hdsq hdvd
      rw [List.pairwise_cons] at hpw
      unfold noDiv at hnd
      by_cases h1 : p < x * x
      · rcases List.mem_cons.mp hd with rfl | hd'
        · omega
        · have : x < d := hpw.1 d hd'; nlinarith
      · simp only [h1, ite_false] at hnd
        by_cases h2' : p % x = 0
        · simp only [beq_iff_eq, h2', ite_true] at hnd; cases hnd
        · simp only [beq_iff_eq, h2', ite_false] at hnd
          rcases List.mem_cons.mp hd with rfl | hd'
          · exact h2' (Nat.mod_eq_zero_of_dvd hdvd)
          · exact ih hpw.2 hnd d hd' hdsq hdvd
  exact hno primesTo809 primesTo809_pairwise hp.2 p.minFac hmem hmsq hmd

private def facProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: ps => p ^ e * facProd ps

private def facOk (n : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  n ≤ 654481 &&
  facProd fs == n &&
  fs.all (fun pe => isPrimeFast pe.1 && 1 ≤ pe.2)

private lemma primeFactors_of_facOk {n : ℕ} {fs : List (ℕ × ℕ)} (hn : 0 < n) (hok : facOk n fs = true) :
    n.primeFactors = (fs.map Prod.fst).toFinset := by
  unfold facOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨hnle, hprod⟩, hall⟩
  have hpr : ∀ pe ∈ fs, pe.1.Prime ∧ 1 ≤ pe.2 := by
    intro pe hpe
    have h := hall pe hpe
    have hdvd : pe.1 ∣ n := by
      have aux : ∀ ls : List (ℕ × ℕ), pe ∈ ls → pe.1 ^ pe.2 ∣ facProd ls := by
        intro ls hls
        induction ls with
        | nil => cases hls
        | cons x xs ih =>
          simp only [facProd]
          rcases List.mem_cons.mp hls with rfl | h'
          · exact dvd_mul_right _ _
          · exact dvd_mul_of_dvd_right (ih h') _
      have h1 : pe.1 ^ pe.2 ∣ n := hprod ▸ aux fs hpe
      exact dvd_trans (dvd_pow_self pe.1 (by omega)) h1
    exact ⟨isPrimeFast_sound (le_trans (Nat.le_of_dvd hn hdvd) hnle) h.1, h.2⟩
  have aux : ∀ ls : List (ℕ × ℕ), (∀ pe ∈ ls, pe.1.Prime ∧ 1 ≤ pe.2) →
      (facProd ls).primeFactors = (ls.map Prod.fst).toFinset := by
    intro ls hls
    induction ls with
    | nil => simp [facProd]
    | cons x xs ih =>
      simp only [facProd, List.map_cons, List.toFinset_cons]
      have hx := hls x (by simp)
      have hxs : ∀ pe ∈ xs, pe.1.Prime ∧ 1 ≤ pe.2 := fun pe hpe => hls pe (List.mem_cons_of_mem x hpe)
      have hpos1 : x.1 ^ x.2 ≠ 0 := pow_ne_zero _ hx.1.ne_zero
      have hpos2 : facProd xs ≠ 0 := by
        have : ∀ l : List (ℕ × ℕ), (∀ pe ∈ l, pe.1.Prime ∧ 1 ≤ pe.2) → 0 < facProd l := by
          intro l hl; induction l with
          | nil => simp [facProd]
          | cons y ys ihy =>
            simp only [facProd]
            exact Nat.mul_pos (pow_pos (hl y (by simp)).1.pos _) (ihy (fun pe hpe => hl pe (by simp [hpe])))
        exact (this xs hxs).ne'
      rw [Nat.primeFactors_mul hpos1 hpos2, Nat.primeFactors_pow x.1 (by omega),
        hx.1.primeFactors, ih hxs]
      rw [Finset.insert_eq]
  rw [← hprod, aux fs hpr]

private structure Cert where
  n : ℕ
  mp : List ℕ
  f1 : List (ℕ × ℕ)
  f2 : List (ℕ × ℕ)

private def isSortedStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isSortedStrict (b :: rest)

private lemma nodup_of_isSortedStrict {l : List ℕ} (h : isSortedStrict l = true) : l.Nodup := by
  have aux : ∀ xs : List ℕ, isSortedStrict xs = true → xs.Pairwise (· < ·) := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons a rest ih =>
      cases rest with
      | nil => intro _; simp
      | cons b rs =>
        intro hs
        unfold isSortedStrict at hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        have hp := ih hs.2
        rw [List.pairwise_cons] at hp ⊢
        refine ⟨?_, List.pairwise_cons.mpr hp⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hs.1
        · exact lt_trans hs.1 (hp.1 y hy')
  exact (aux l h).imp ne_of_lt

private def dedupList (l : List ℕ) : List ℕ :=
  l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

private lemma dedupList_mem (l : List ℕ) (x : ℕ) : x ∈ dedupList l ↔ x ∈ l := by
  have aux (ls acc : List ℕ) :
      x ∈ ls.foldl (fun a y => if a.contains y then a else y :: a) acc ↔ x ∈ acc ∨ x ∈ ls := by
    induction ls generalizing acc with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, ih]
      split_ifs with hc
      · have hy : y ∈ acc := by simpa [List.contains_eq_mem] using hc
        constructor
        · rintro (ha | hys); exact Or.inl ha; exact Or.inr (List.mem_cons_of_mem y hys)
        · rintro (ha | hmem)
          · exact Or.inl ha
          · rcases List.mem_cons.mp hmem with rfl | hys
            · exact Or.inl hy
            · exact Or.inr hys
      · simp only [List.mem_cons]; tauto
  simpa [dedupList] using aux l []

private def checkCert (c : Cert) : Bool :=
  let pfAll := dedupList (c.f1.map Prod.fst ++ c.f2.map Prod.fst)
  let M := listProd c.mp
  let T := pfAll.filter (fun p => !(c.mp.contains p))
  let r := c.n % M
  let m := if 1 ≤ r && r != 2 && r != 5 && r != 11 then r
           else if r + M != 2 && r + M != 5 && r + M != 11 then r + M
           else if r + 2 * M != 2 && r + 2 * M != 5 && r + 2 * M != 11 then r + 2 * M
           else r + 3 * M
  1 ≤ c.n && c.n != 2 && c.n != 5 && c.n != 11 &&
  facOk (c.n - 1) c.f1 && facOk (c.n + 1) c.f2 &&
  isSortedStrict c.mp &&
  c.mp.all (fun p => pfAll.contains p) &&
  0 < M && 4 * M < c.n &&
  m < c.n && 1 ≤ m && m != 2 && m != 5 && m != 11 &&
  m % M == c.n % M && m < 4 * M &&
  3 * (T.foldl (fun a p => a + (c.n / (M * p) + 1)) 0) + 6 < (c.n - m) / M

private inductive CertMap where
  | leaf
  | node (c : Cert) (left right : CertMap)

private def CertMap.lookup (k : ℕ) : CertMap → Option Cert
  | .leaf => none
  | .node c l r => if k == c.n then some c else if k < c.n then l.lookup k else r.lookup k

private def CertMap.allOk : CertMap → Bool
  | .leaf => true
  | .node c l r => checkCert c && l.allOk && r.allOk

private lemma CertMap.lookup_ok (cm : CertMap) (k : ℕ) (c : Cert)
    (hok : cm.allOk = true) (hl : cm.lookup k = some c) :
    c.n = k ∧ checkCert c = true := by
  induction cm with
  | leaf => simp [CertMap.lookup] at hl
  | node cur left right ihl ihr =>
    unfold CertMap.allOk at hok
    simp only [Bool.and_eq_true] at hok
    unfold CertMap.lookup at hl
    split_ifs at hl with heq hlt
    · simp only [Option.some.injEq] at hl
      subst hl; exact ⟨(beq_iff_eq.mp heq).symm, hok.1.1⟩
    · exact ihl hok.1.2 hl
    · exact ihr hok.2 hl

private def certSub0 : CertMap :=
  (.node ⟨183,[2],[(2,1), (7,1), (13,1)],[(2,3), (23,1)]⟩ (.node ⟨124,[3],[(3,1), (41,1)],[(5,3)]⟩ (.node ⟨87,[2],[(2,1), (43,1)],[(2,3), (11,1)]⟩ (.node ⟨63,[2],[(2,1), (31,1)],[(2,6)]⟩ (.node ⟨48,[],[(47,1)],[(7,2)]⟩ (.node ⟨33,[2],[(2,5)],[(2,1), (17,1)]⟩ (.node ⟨30,[],[(29,1)],[(31,1)]⟩ (.node ⟨18,[],[(17,1)],[(19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨45,[2],[(2,2), (11,1)],[(2,1), (23,1)]⟩ (.node ⟨42,[],[(41,1)],[(43,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨58,[3],[(3,1), (19,1)],[(59,1)]⟩ (.node ⟨57,[2],[(2,3), (7,1)],[(2,1), (29,1)]⟩ (.node ⟨52,[3],[(3,1), (17,1)],[(53,1)]⟩ .leaf .leaf) .leaf) (.node ⟨60,[],[(59,1)],[(61,1)]⟩ .leaf .leaf))) (.node ⟨78,[],[(7,1), (11,1)],[(79,1)]⟩ (.node ⟨72,[],[(71,1)],[(73,1)]⟩ (.node ⟨70,[3],[(3,1), (23,1)],[(71,1)]⟩ (.node ⟨68,[3],[(67,1)],[(3,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨75,[2],[(2,1), (37,1)],[(2,2), (19,1)]⟩ (.node ⟨73,[2, 3],[(2,3), (3,2)],[(2,1), (37,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨82,[3],[(3,4)],[(83,1)]⟩ (.node ⟨81,[2],[(2,4), (5,1)],[(2,1), (41,1)]⟩ (.node ⟨80,[3],[(79,1)],[(3,4)]⟩ .leaf .leaf) .leaf) (.node ⟨84,[],[(83,1)],[(5,1), (17,1)]⟩ .leaf .leaf)))) (.node ⟨107,[2, 3],[(2,1), (53,1)],[(2,2), (3,3)]⟩ (.node ⟨97,[2, 3],[(2,5), (3,1)],[(2,1), (7,2)]⟩ (.node ⟨93,[2],[(2,2), (23,1)],[(2,1), (47,1)]⟩ (.node ⟨90,[],[(89,1)],[(7,1), (13,1)]⟩ (.node ⟨88,[3],[(3,1), (29,1)],[(89,1)]⟩ .leaf .leaf) .leaf) (.node ⟨96,[],[(5,1), (19,1)],[(97,1)]⟩ (.node ⟨95,[2, 3],[(2,1), (47,1)],[(2,5), (3,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨102,[],[(101,1)],[(103,1)]⟩ (.node ⟨100,[3],[(3,2), (11,1)],[(101,1)]⟩ (.node ⟨98,[3],[(97,1)],[(3,2), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨105,[2],[(2,3), (13,1)],[(2,1), (53,1)]⟩ .leaf .leaf))) (.node ⟨115,[2, 3],[(2,1), (3,1), (19,1)],[(2,2), (29,1)]⟩ (.node ⟨112,[3],[(3,1), (37,1)],[(113,1)]⟩ (.node ⟨110,[3],[(109,1)],[(3,1), (37,1)]⟩ (.node ⟨108,[],[(107,1)],[(109,1)]⟩ .leaf .leaf) .leaf) (.node ⟨114,[],[(113,1)],[(5,1), (23,1)]⟩ .leaf .leaf)) (.node ⟨122,[3],[(11,2)],[(3,1), (41,1)]⟩ (.node ⟨120,[],[(7,1), (17,1)],[(11,2)]⟩ (.node ⟨117,[2],[(2,2), (29,1)],[(2,1), (59,1)]⟩ .leaf .leaf) .leaf) (.node ⟨123,[2],[(2,1), (61,1)],[(2,2), (31,1)]⟩ .leaf .leaf))))) (.node ⟨153,[2],[(2,3), (19,1)],[(2,1), (7,1), (11,1)]⟩ (.node ⟨138,[],[(137,1)],[(139,1)]⟩ (.node ⟨132,[],[(131,1)],[(7,1), (19,1)]⟩ (.node ⟨128,[3],[(127,1)],[(3,1), (43,1)]⟩ (.node ⟨127,[2, 3],[(2,1), (3,2), (7,1)],[(2,7)]⟩ (.node ⟨126,[],[(5,3)],[(127,1)]⟩ .leaf .leaf) .leaf) (.node ⟨130,[3],[(3,1), (43,1)],[(131,1)]⟩ (.node ⟨129,[2],[(2,7)],[(2,1), (5,1), (13,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨136,[3],[(3,3), (5,1)],[(137,1)]⟩ (.node ⟨135,[2],[(2,1), (67,1)],[(2,3), (17,1)]⟩ (.node ⟨133,[2, 3],[(2,2), (3,1), (11,1)],[(2,1), (67,1)]⟩ .leaf .leaf) .leaf) (.node ⟨137,[2, 3],[(2,3), (17,1)],[(2,1), (3,1), (23,1)]⟩ .leaf .leaf))) (.node ⟨145,[2, 3],[(2,4), (3,2)],[(2,1), (73,1)]⟩ (.node ⟨143,[2, 3],[(2,1), (71,1)],[(2,4), (3,2)]⟩ (.node ⟨142,[3],[(3,1), (47,1)],[(11,1), (13,1)]⟩ (.node ⟨140,[3],[(139,1)],[(3,1), (47,1)]⟩ .leaf .leaf) .leaf) (.node ⟨144,[5],[(11,1), (13,1)],[(5,1), (29,1)]⟩ .leaf .leaf)) (.node ⟨150,[],[(149,1)],[(151,1)]⟩ (.node ⟨148,[3],[(3,1), (7,2)],[(149,1)]⟩ (.node ⟨147,[2],[(2,1), (73,1)],[(2,2), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨152,[3],[(151,1)],[(3,2), (17,1)]⟩ .leaf .leaf)))) (.node ⟨170,[3],[(13,2)],[(3,2), (19,1)]⟩ (.node ⟨162,[],[(7,1), (23,1)],[(163,1)]⟩ (.node ⟨158,[3],[(157,1)],[(3,1), (53,1)]⟩ (.node ⟨157,[2, 3],[(2,2), (3,1), (13,1)],[(2,1), (79,1)]⟩ (.node ⟨156,[],[(5,1), (31,1)],[(157,1)]⟩ .leaf .leaf) .leaf) (.node ⟨160,[3],[(3,1), (53,1)],[(7,1), (23,1)]⟩ (.node ⟨159,[2],[(2,1), (79,1)],[(2,5), (5,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨167,[2, 3],[(2,1), (83,1)],[(2,3), (3,1), (7,1)]⟩ (.node ⟨165,[2],[(2,2), (41,1)],[(2,1), (83,1)]⟩ (.node ⟨163,[2, 3],[(2,1), (3,4)],[(2,2), (41,1)]⟩ .leaf .leaf) .leaf) (.node ⟨168,[],[(167,1)],[(13,2)]⟩ .leaf .leaf))) (.node ⟨175,[2, 3],[(2,1), (3,1), (29,1)],[(2,4), (11,1)]⟩ (.node ⟨173,[2, 3],[(2,2), (43,1)],[(2,1), (3,1), (29,1)]⟩ (.node ⟨172,[3],[(3,2), (19,1)],[(173,1)]⟩ (.node ⟨171,[2],[(2,1), (5,1), (17,1)],[(2,2), (43,1)]⟩ .leaf .leaf) .leaf) (.node ⟨174,[5],[(173,1)],[(5,2), (7,1)]⟩ .leaf .leaf)) (.node ⟨180,[],[(179,1)],[(181,1)]⟩ (.node ⟨178,[3],[(3,1), (59,1)],[(179,1)]⟩ (.node ⟨177,[2],[(2,4), (11,1)],[(2,1), (89,1)]⟩ .leaf .leaf) .leaf) (.node ⟨182,[3],[(181,1)],[(3,1), (61,1)]⟩ .leaf .leaf)))))) (.node ⟨236,[3],[(5,1), (47,1)],[(3,1), (79,1)]⟩ (.node ⟨213,[2],[(2,2), (53,1)],[(2,1), (107,1)]⟩ (.node ⟨200,[3],[(199,1)],[(3,1), (67,1)]⟩ (.node ⟨190,[3],[(3,3), (7,1)],[(191,1)]⟩ (.node ⟨186,[5],[(5,1), (37,1)],[(11,1), (17,1)]⟩ (.node ⟨185,[2, 3],[(2,3), (23,1)],[(2,1), (3,1), (31,1)]⟩ (.node ⟨184,[3],[(3,1), (61,1)],[(5,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨189,[2],[(2,2), (47,1)],[(2,1), (5,1), (19,1)]⟩ (.node ⟨187,[2, 3],[(2,1), (3,1), (31,1)],[(2,2), (47,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨195,[2],[(2,1), (97,1)],[(2,2), (7,2)]⟩ (.node ⟨193,[2, 3],[(2,6), (3,1)],[(2,1), (97,1)]⟩ (.node ⟨192,[],[(191,1)],[(193,1)]⟩ .leaf .leaf) .leaf) (.node ⟨198,[],[(197,1)],[(199,1)]⟩ .leaf .leaf))) (.node ⟨206,[3],[(5,1), (41,1)],[(3,2), (23,1)]⟩ (.node ⟨203,[2, 3],[(2,1), (101,1)],[(2,2), (3,1), (17,1)]⟩ (.node ⟨202,[3],[(3,1), (67,1)],[(7,1), (29,1)]⟩ (.node ⟨201,[2],[(2,3), (5,2)],[(2,1), (101,1)]⟩ .leaf .leaf) .leaf) (.node ⟨205,[2, 3],[(2,2), (3,1), (17,1)],[(2,1), (103,1)]⟩ (.node ⟨204,[5],[(7,1), (29,1)],[(5,1), (41,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨210,[],[(11,1), (19,1)],[(211,1)]⟩ (.node ⟨208,[3],[(3,2), (23,1)],[(11,1), (19,1)]⟩ (.node ⟨207,[2],[(2,1), (103,1)],[(2,4), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨212,[3],[(211,1)],[(3,1), (71,1)]⟩ .leaf .leaf)))) (.node ⟨225,[2],[(2,5), (7,1)],[(2,1), (113,1)]⟩ (.node ⟨219,[2],[(2,1), (109,1)],[(2,2), (5,1), (11,1)]⟩ (.node ⟨216,[5],[(5,1), (43,1)],[(7,1), (31,1)]⟩ (.node ⟨215,[2, 3],[(2,1), (107,1)],[(2,3), (3,3)]⟩ (.node ⟨214,[3],[(3,1), (71,1)],[(5,1), (43,1)]⟩ .leaf .leaf) .leaf) (.node ⟨218,[3],[(7,1), (31,1)],[(3,1), (73,1)]⟩ (.node ⟨217,[2, 3],[(2,3), (3,3)],[(2,1), (109,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨223,[2, 3],[(2,1), (3,1), (37,1)],[(2,5), (7,1)]⟩ (.node ⟨222,[],[(13,1), (17,1)],[(223,1)]⟩ (.node ⟨220,[3],[(3,1), (73,1)],[(13,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨224,[3],[(223,1)],[(3,2), (5,2)]⟩ .leaf .leaf))) (.node ⟨231,[2],[(2,1), (5,1), (23,1)],[(2,3), (29,1)]⟩ (.node ⟨228,[],[(227,1)],[(229,1)]⟩ (.node ⟨227,[2, 3],[(2,1), (113,1)],[(2,2), (3,1), (19,1)]⟩ (.node ⟨226,[3],[(3,2), (5,2)],[(227,1)]⟩ .leaf .leaf) .leaf) (.node ⟨230,[3],[(229,1)],[(3,1), (7,1), (11,1)]⟩ .leaf .leaf)) (.node ⟨234,[],[(233,1)],[(5,1), (47,1)]⟩ (.node ⟨233,[2, 3],[(2,3), (29,1)],[(2,1), (3,2), (13,1)]⟩ (.node ⟨232,[3],[(3,1), (7,1), (11,1)],[(233,1)]⟩ .leaf .leaf) .leaf) (.node ⟨235,[2, 3],[(2,1), (3,2), (13,1)],[(2,2), (59,1)]⟩ .leaf .leaf))))) (.node ⟨263,[2, 3],[(2,1), (131,1)],[(2,3), (3,1), (11,1)]⟩ (.node ⟨250,[3],[(3,1), (83,1)],[(251,1)]⟩ (.node ⟨244,[3, 5],[(3,5)],[(5,1), (7,2)]⟩ (.node ⟨240,[],[(239,1)],[(241,1)]⟩ (.node ⟨238,[3],[(3,1), (79,1)],[(239,1)]⟩ (.node ⟨237,[2],[(2,2), (59,1)],[(2,1), (7,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨243,[2],[(2,1), (11,2)],[(2,2), (61,1)]⟩ (.node ⟨242,[3],[(241,1)],[(3,5)]⟩ .leaf .leaf) .leaf)) (.node ⟨248,[3],[(13,1), (19,1)],[(3,1), (83,1)]⟩ (.node ⟨247,[2, 3],[(2,1), (3,1), (41,1)],[(2,3), (31,1)]⟩ (.node ⟨245,[2, 3],[(2,2), (61,1)],[(2,1), (3,1), (41,1)]⟩ .leaf .leaf) .leaf) (.node ⟨249,[2],[(2,3), (31,1)],[(2,1), (5,3)]⟩ .leaf .leaf))) (.node ⟨257,[2, 3],[(2,8)],[(2,1), (3,1), (43,1)]⟩ (.node ⟨255,[2],[(2,1), (127,1)],[(2,8)]⟩ (.node ⟨253,[2, 3],[(2,2), (3,2), (7,1)],[(2,1), (127,1)]⟩ (.node ⟨252,[],[(251,1)],[(11,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨256,[3],[(3,1), (5,1), (17,1)],[(257,1)]⟩ .leaf .leaf)) (.node ⟨261,[2],[(2,2), (5,1), (13,1)],[(2,1), (131,1)]⟩ (.node ⟨260,[3],[(7,1), (37,1)],[(3,2), (29,1)]⟩ (.node ⟨258,[],[(257,1)],[(7,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨262,[3],[(3,2), (29,1)],[(263,1)]⟩ .leaf .leaf)))) (.node ⟨284,[3],[(283,1)],[(3,1), (5,1), (19,1)]⟩ (.node ⟨270,[],[(269,1)],[(271,1)]⟩ (.node ⟨267,[2],[(2,1), (7,1), (19,1)],[(2,2), (67,1)]⟩ (.node ⟨266,[3],[(5,1), (53,1)],[(3,1), (89,1)]⟩ (.node ⟨264,[],[(263,1)],[(5,1), (53,1)]⟩ .leaf .leaf) .leaf) (.node ⟨269,[2, 3],[(2,2), (67,1)],[(2,1), (3,3), (5,1)]⟩ (.node ⟨268,[3],[(3,1), (89,1)],[(269,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨275,[2, 3],[(2,1), (137,1)],[(2,2), (3,1), (23,1)]⟩ (.node ⟨273,[2],[(2,4), (17,1)],[(2,1), (137,1)]⟩ (.node ⟨272,[3],[(271,1)],[(3,1), (7,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨279,[2, 5],[(2,1), (139,1)],[(2,3), (5,1), (7,1)]⟩ .leaf .leaf))) (.node ⟨299,[2, 3],[(2,1), (149,1)],[(2,2), (3,1), (5,2)]⟩ (.node ⟨296,[3, 5],[(5,1), (59,1)],[(3,3), (11,1)]⟩ (.node ⟨289,[2, 3],[(2,5), (3,2)],[(2,1), (5,1), (29,1)]⟩ (.node ⟨287,[2, 3],[(2,1), (11,1), (13,1)],[(2,5), (3,2)]⟩ .leaf .leaf) .leaf) (.node ⟨298,[3],[(3,3), (11,1)],[(13,1), (23,1)]⟩ .leaf .leaf)) (.node ⟨314,[3, 5],[(313,1)],[(3,2), (5,1), (7,1)]⟩ (.node ⟨301,[2, 3],[(2,2), (3,1), (5,2)],[(2,1), (151,1)]⟩ (.node ⟨300,[],[(13,1), (23,1)],[(7,1), (43,1)]⟩ .leaf .leaf) .leaf) (.node ⟨319,[2, 3],[(2,1), (3,1), (53,1)],[(2,6), (5,1)]⟩ .leaf .leaf)))))))

private lemma certSub0_ok : certSub0.allOk = true := by decide +kernel

private def certSub1 : CertMap :=
  (.node ⟨594,[5],[(593,1)],[(5,1), (7,1), (17,1)]⟩ (.node ⟨474,[5],[(11,1), (43,1)],[(5,2), (19,1)]⟩ (.node ⟨395,[2, 3],[(2,1), (197,1)],[(2,2), (3,2), (11,1)]⟩ (.node ⟨359,[2, 3],[(2,1), (179,1)],[(2,3), (3,2), (5,1)]⟩ (.node ⟨342,[],[(11,1), (31,1)],[(7,3)]⟩ (.node ⟨326,[3],[(5,2), (13,1)],[(3,1), (109,1)]⟩ (.node ⟨324,[5],[(17,1), (19,1)],[(5,2), (13,1)]⟩ (.node ⟨323,[2, 3],[(2,1), (7,1), (23,1)],[(2,2), (3,4)]⟩ .leaf .leaf) .leaf) (.node ⟨339,[2, 5],[(2,1), (13,2)],[(2,2), (5,1), (17,1)]⟩ (.node ⟨337,[2, 3],[(2,4), (3,1), (7,1)],[(2,1), (13,2)]⟩ .leaf .leaf) .leaf)) (.node ⟨353,[2, 3],[(2,5), (11,1)],[(2,1), (3,1), (59,1)]⟩ (.node ⟨346,[3],[(3,1), (5,1), (23,1)],[(347,1)]⟩ (.node ⟨344,[3, 5],[(7,3)],[(3,1), (5,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨358,[3],[(3,1), (7,1), (17,1)],[(359,1)]⟩ .leaf .leaf))) (.node ⟨371,[2, 3],[(2,1), (5,1), (37,1)],[(2,2), (3,1), (31,1)]⟩ (.node ⟨364,[3, 5],[(3,1), (11,2)],[(5,1), (73,1)]⟩ (.node ⟨363,[2],[(2,1), (181,1)],[(2,2), (7,1), (13,1)]⟩ (.node ⟨361,[2, 3],[(2,3), (3,2), (5,1)],[(2,1), (181,1)]⟩ .leaf .leaf) .leaf) (.node ⟨369,[2],[(2,4), (23,1)],[(2,1), (5,1), (37,1)]⟩ (.node ⟨365,[2, 3],[(2,2), (7,1), (13,1)],[(2,1), (3,1), (61,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨381,[2],[(2,2), (5,1), (19,1)],[(2,1), (191,1)]⟩ (.node ⟨376,[3, 5],[(3,1), (5,3)],[(13,1), (29,1)]⟩ (.node ⟨373,[2, 3],[(2,2), (3,1), (31,1)],[(2,1), (11,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨384,[5],[(383,1)],[(5,1), (7,1), (11,1)]⟩ .leaf .leaf)))) (.node ⟨430,[3],[(3,1), (11,1), (13,1)],[(431,1)]⟩ (.node ⟨406,[3, 5],[(3,4), (5,1)],[(11,1), (37,1)]⟩ (.node ⟨400,[3],[(3,1), (7,1), (19,1)],[(401,1)]⟩ (.node ⟨398,[3],[(397,1)],[(3,1), (7,1), (19,1)]⟩ (.node ⟨397,[2, 3],[(2,2), (3,2), (11,1)],[(2,1), (199,1)]⟩ .leaf .leaf) .leaf) (.node ⟨404,[3, 5],[(13,1), (31,1)],[(3,4), (5,1)]⟩ (.node ⟨401,[2, 3],[(2,4), (5,2)],[(2,1), (3,1), (67,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨424,[3],[(3,2), (47,1)],[(5,2), (17,1)]⟩ (.node ⟨409,[2, 3, 5],[(2,3), (3,1), (17,1)],[(2,1), (5,1), (41,1)]⟩ (.node ⟨407,[2, 3],[(2,1), (7,1), (29,1)],[(2,3), (3,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨426,[5],[(5,2), (17,1)],[(7,1), (61,1)]⟩ .leaf .leaf))) (.node ⟨441,[2, 5],[(2,3), (5,1), (11,1)],[(2,1), (13,1), (17,1)]⟩ (.node ⟨434,[3],[(433,1)],[(3,1), (5,1), (29,1)]⟩ (.node ⟨433,[2, 3],[(2,4), (3,3)],[(2,1), (7,1), (31,1)]⟩ (.node ⟨431,[2, 3],[(2,1), (5,1), (43,1)],[(2,4), (3,3)]⟩ .leaf .leaf) .leaf) (.node ⟨436,[3, 5],[(3,1), (5,1), (29,1)],[(19,1), (23,1)]⟩ .leaf .leaf)) (.node ⟨459,[2],[(2,1), (229,1)],[(2,2), (5,1), (23,1)]⟩ (.node ⟨456,[5],[(5,1), (7,1), (13,1)],[(457,1)]⟩ (.node ⟨451,[2, 3],[(2,1), (3,2), (5,2)],[(2,2), (113,1)]⟩ .leaf .leaf) .leaf) (.node ⟨463,[2, 3],[(2,1), (3,1), (7,1), (11,1)],[(2,4), (29,1)]⟩ .leaf .leaf))))) (.node ⟨527,[2, 3],[(2,1), (263,1)],[(2,4), (3,1), (11,1)]⟩ (.node ⟨499,[2, 3],[(2,1), (3,1), (83,1)],[(2,2), (5,3)]⟩ (.node ⟨482,[3],[(13,1), (37,1)],[(3,1), (7,1), (23,1)]⟩ (.node ⟨477,[2],[(2,2), (7,1), (17,1)],[(2,1), (239,1)]⟩ (.node ⟨476,[3],[(5,2), (19,1)],[(3,2), (53,1)]⟩ (.node ⟨475,[2, 3],[(2,1), (3,1), (79,1)],[(2,2), (7,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨481,[2, 3],[(2,5), (3,1), (5,1)],[(2,1), (241,1)]⟩ (.node ⟨479,[2, 3],[(2,1), (239,1)],[(2,5), (3,1), (5,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨489,[2, 5],[(2,3), (61,1)],[(2,1), (5,1), (7,2)]⟩ (.node ⟨485,[2, 3],[(2,2), (11,2)],[(2,1), (3,5)]⟩ (.node ⟨484,[3, 5],[(3,1), (7,1), (23,1)],[(5,1), (97,1)]⟩ .leaf .leaf) .leaf) (.node ⟨494,[3, 5],[(17,1), (29,1)],[(3,2), (5,1), (11,1)]⟩ .leaf .leaf))) (.node ⟨512,[3],[(7,1), (73,1)],[(3,3), (19,1)]⟩ (.node ⟨509,[2, 3],[(2,2), (127,1)],[(2,1), (3,1), (5,1), (17,1)]⟩ (.node ⟨506,[3],[(5,1), (101,1)],[(3,1), (13,2)]⟩ (.node ⟨505,[2, 3],[(2,3), (3,2), (7,1)],[(2,1), (11,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨511,[2, 3],[(2,1), (3,1), (5,1), (17,1)],[(2,9)]⟩ .leaf .leaf)) (.node ⟨521,[2, 3, 5],[(2,3), (5,1), (13,1)],[(2,1), (3,2), (29,1)]⟩ (.node ⟨519,[2, 5],[(2,1), (7,1), (37,1)],[(2,3), (5,1), (13,1)]⟩ (.node ⟨514,[3],[(3,3), (19,1)],[(5,1), (103,1)]⟩ .leaf .leaf) .leaf) (.node ⟨524,[3, 5],[(523,1)],[(3,1), (5,2), (7,1)]⟩ .leaf .leaf)))) (.node ⟨554,[3, 5],[(7,1), (79,1)],[(3,1), (5,1), (37,1)]⟩ (.node ⟨541,[2, 3],[(2,2), (3,3), (5,1)],[(2,1), (271,1)]⟩ (.node ⟨533,[2, 3],[(2,2), (7,1), (19,1)],[(2,1), (3,1), (89,1)]⟩ (.node ⟨531,[2, 5],[(2,1), (5,1), (53,1)],[(2,2), (7,1), (19,1)]⟩ (.node ⟨529,[2, 3, 5],[(2,4), (3,1), (11,1)],[(2,1), (5,1), (53,1)]⟩ .leaf .leaf) .leaf) (.node ⟨539,[2, 3],[(2,1), (269,1)],[(2,2), (3,3), (5,1)]⟩ (.node ⟨538,[3],[(3,1), (179,1)],[(7,2), (11,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨549,[2],[(2,2), (137,1)],[(2,1), (5,2), (11,1)]⟩ (.node ⟨547,[2, 3],[(2,1), (3,1), (7,1), (13,1)],[(2,2), (137,1)]⟩ (.node ⟨545,[2, 3],[(2,5), (17,1)],[(2,1), (3,1), (7,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨551,[2, 3, 5],[(2,1), (5,2), (11,1)],[(2,3), (3,1), (23,1)]⟩ .leaf .leaf))) (.node ⟨574,[3],[(3,1), (191,1)],[(5,2), (23,1)]⟩ (.node ⟨569,[2, 3],[(2,3), (71,1)],[(2,1), (3,1), (5,1), (19,1)]⟩ (.node ⟨566,[3, 5],[(5,1), (113,1)],[(3,4), (7,1)]⟩ (.node ⟨560,[3],[(13,1), (43,1)],[(3,1), (11,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨573,[2, 7],[(2,2), (11,1), (13,1)],[(2,1), (7,1), (41,1)]⟩ .leaf .leaf)) (.node ⟨586,[3],[(3,2), (5,1), (13,1)],[(587,1)]⟩ (.node ⟨584,[3, 5],[(11,1), (53,1)],[(3,2), (5,1), (13,1)]⟩ (.node ⟨581,[2, 3],[(2,2), (5,1), (29,1)],[(2,1), (3,1), (97,1)]⟩ .leaf .leaf) .leaf) (.node ⟨589,[2, 3, 5],[(2,2), (3,1), (7,2)],[(2,1), (5,1), (59,1)]⟩ .leaf .leaf)))))) (.node ⟨764,[3, 5],[(7,1), (109,1)],[(3,2), (5,1), (17,1)]⟩ (.node ⟨685,[2, 3],[(2,2), (3,2), (19,1)],[(2,1), (7,3)]⟩ (.node ⟨636,[5],[(5,1), (127,1)],[(7,2), (13,1)]⟩ (.node ⟨611,[2, 3],[(2,1), (5,1), (61,1)],[(2,2), (3,2), (17,1)]⟩ (.node ⟨601,[2, 3, 5],[(2,3), (3,1), (5,2)],[(2,1), (7,1), (43,1)]⟩ (.node ⟨599,[2, 3, 5],[(2,1), (13,1), (23,1)],[(2,3), (3,1), (5,2)]⟩ (.node ⟨596,[3, 5],[(5,1), (7,1), (17,1)],[(3,1), (199,1)]⟩ .leaf .leaf) .leaf) (.node ⟨610,[3],[(3,1), (7,1), (29,1)],[(13,1), (47,1)]⟩ (.node ⟨604,[3],[(3,2), (67,1)],[(5,1), (11,2)]⟩ .leaf .leaf) .leaf)) (.node ⟨626,[3, 5],[(5,4)],[(3,1), (11,1), (19,1)]⟩ (.node ⟨619,[2, 3],[(2,1), (3,1), (103,1)],[(2,2), (5,1), (31,1)]⟩ (.node ⟨617,[2, 3],[(2,3), (7,1), (11,1)],[(2,1), (3,1), (103,1)]⟩ .leaf .leaf) .leaf) (.node ⟨629,[2, 3, 5],[(2,2), (157,1)],[(2,1), (3,2), (5,1), (7,1)]⟩ .leaf .leaf))) (.node ⟨651,[2],[(2,1), (5,2), (13,1)],[(2,2), (163,1)]⟩ (.node ⟨649,[2, 3],[(2,3), (3,4)],[(2,1), (5,2), (13,1)]⟩ (.node ⟨645,[2],[(2,2), (7,1), (23,1)],[(2,1), (17,1), (19,1)]⟩ (.node ⟨638,[3],[(7,2), (13,1)],[(3,2), (71,1)]⟩ .leaf .leaf) .leaf) (.node ⟨650,[3],[(11,1), (59,1)],[(3,1), (7,1), (31,1)]⟩ .leaf .leaf)) (.node ⟨679,[2, 3],[(2,1), (3,1), (113,1)],[(2,3), (5,1), (17,1)]⟩ (.node ⟨666,[5],[(5,1), (7,1), (19,1)],[(23,1), (29,1)]⟩ (.node ⟨661,[2, 3, 5],[(2,2), (3,1), (5,1), (11,1)],[(2,1), (331,1)]⟩ .leaf .leaf) .leaf) (.node ⟨681,[2, 5],[(2,3), (5,1), (17,1)],[(2,1), (11,1), (31,1)]⟩ .leaf .leaf)))) (.node ⟨716,[3, 5],[(5,1), (11,1), (13,1)],[(3,1), (239,1)]⟩ (.node ⟨704,[3],[(19,1), (37,1)],[(3,1), (5,1), (47,1)]⟩ (.node ⟨692,[3],[(691,1)],[(3,2), (7,1), (11,1)]⟩ (.node ⟨691,[2, 3],[(2,1), (3,1), (5,1), (23,1)],[(2,2), (173,1)]⟩ (.node ⟨689,[2, 3],[(2,4), (43,1)],[(2,1), (3,1), (5,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨703,[2, 3],[(2,1), (3,3), (13,1)],[(2,6), (11,1)]⟩ (.node ⟨694,[3, 5],[(3,2), (7,1), (11,1)],[(5,1), (139,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨714,[5],[(23,1), (31,1)],[(5,1), (11,1), (13,1)]⟩ (.node ⟨713,[2, 3],[(2,3), (89,1)],[(2,1), (3,1), (7,1), (17,1)]⟩ (.node ⟨706,[3, 5],[(3,1), (5,1), (47,1)],[(7,1), (101,1)]⟩ .leaf .leaf) .leaf) (.node ⟨715,[2, 3],[(2,1), (3,1), (7,1), (17,1)],[(2,2), (179,1)]⟩ .leaf .leaf))) (.node ⟨736,[3, 5],[(3,1), (5,1), (7,2)],[(11,1), (67,1)]⟩ (.node ⟨729,[2, 5],[(2,3), (7,1), (13,1)],[(2,1), (5,1), (73,1)]⟩ (.node ⟨724,[3],[(3,1), (241,1)],[(5,2), (29,1)]⟩ (.node ⟨721,[2, 3],[(2,4), (3,2), (5,1)],[(2,1), (19,2)]⟩ .leaf .leaf) .leaf) (.node ⟨734,[3, 5],[(733,1)],[(3,1), (5,1), (7,2)]⟩ .leaf .leaf)) (.node ⟨755,[2, 3],[(2,1), (13,1), (29,1)],[(2,2), (3,3), (7,1)]⟩ (.node ⟨749,[2, 3, 5],[(2,2), (11,1), (17,1)],[(2,1), (3,1), (5,3)]⟩ (.node ⟨739,[2, 3],[(2,1), (3,2), (41,1)],[(2,2), (5,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨761,[2, 3],[(2,3), (5,1), (19,1)],[(2,1), (3,1), (127,1)]⟩ .leaf .leaf))))) (.node ⟨829,[2, 3],[(2,2), (3,2), (23,1)],[(2,1), (5,1), (83,1)]⟩ (.node ⟨799,[2, 3, 5],[(2,1), (3,1), (7,1), (19,1)],[(2,5), (5,2)]⟩ (.node ⟨783,[2],[(2,1), (17,1), (23,1)],[(2,4), (7,2)]⟩ (.node ⟨776,[3, 5],[(5,2), (31,1)],[(3,1), (7,1), (37,1)]⟩ (.node ⟨771,[2, 5],[(2,1), (5,1), (7,1), (11,1)],[(2,2), (193,1)]⟩ (.node ⟨766,[3, 5],[(3,2), (5,1), (17,1)],[(13,1), (59,1)]⟩ .leaf .leaf) .leaf) (.node ⟨779,[2, 3],[(2,1), (389,1)],[(2,2), (3,1), (5,1), (13,1)]⟩ (.node ⟨778,[3],[(3,1), (7,1), (37,1)],[(19,1), (41,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨794,[3],[(13,1), (61,1)],[(3,1), (5,1), (53,1)]⟩ (.node ⟨791,[2, 3, 5],[(2,1), (5,1), (79,1)],[(2,3), (3,2), (11,1)]⟩ (.node ⟨784,[3],[(3,3), (29,1)],[(5,1), (157,1)]⟩ .leaf .leaf) .leaf) (.node ⟨797,[2, 3],[(2,2), (199,1)],[(2,1), (3,1), (7,1), (19,1)]⟩ .leaf .leaf))) (.node ⟨818,[3],[(19,1), (43,1)],[(3,2), (7,1), (13,1)]⟩ (.node ⟨811,[2, 3, 5],[(2,1), (3,4), (5,1)],[(2,2), (7,1), (29,1)]⟩ (.node ⟨806,[3, 5],[(5,1), (7,1), (23,1)],[(3,1), (269,1)]⟩ (.node ⟨804,[5],[(11,1), (73,1)],[(5,1), (7,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨813,[2],[(2,2), (7,1), (29,1)],[(2,1), (11,1), (37,1)]⟩ .leaf .leaf)) (.node ⟨824,[3],[(823,1)],[(3,1), (5,2), (11,1)]⟩ (.node ⟨821,[2, 3],[(2,2), (5,1), (41,1)],[(2,1), (3,1), (137,1)]⟩ (.node ⟨820,[3],[(3,2), (7,1), (13,1)],[(821,1)]⟩ .leaf .leaf) .leaf) (.node ⟨826,[3],[(3,1), (5,2), (11,1)],[(827,1)]⟩ .leaf .leaf)))) (.node ⟨883,[2, 3],[(2,1), (3,2), (7,2)],[(2,2), (13,1), (17,1)]⟩ (.node ⟨851,[2, 3],[(2,1), (5,2), (17,1)],[(2,2), (3,1), (71,1)]⟩ (.node ⟨839,[2, 3, 5],[(2,1), (419,1)],[(2,3), (3,1), (5,1), (7,1)]⟩ (.node ⟨834,[5],[(7,2), (17,1)],[(5,1), (167,1)]⟩ (.node ⟨831,[2],[(2,1), (5,1), (83,1)],[(2,6), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨846,[5, 7],[(5,1), (13,2)],[(7,1), (11,2)]⟩ (.node ⟨841,[2, 3, 5],[(2,3), (3,1), (5,1), (7,1)],[(2,1), (421,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨869,[2, 3, 5],[(2,2), (7,1), (31,1)],[(2,1), (3,1), (5,1), (29,1)]⟩ (.node ⟨859,[2, 3, 5],[(2,1), (3,1), (11,1), (13,1)],[(2,2), (5,1), (43,1)]⟩ (.node ⟨857,[2, 3],[(2,3), (107,1)],[(2,1), (3,1), (11,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨871,[2, 3],[(2,1), (3,1), (5,1), (29,1)],[(2,3), (109,1)]⟩ .leaf .leaf))) (.node ⟨923,[2, 3],[(2,1), (461,1)],[(2,2), (3,1), (7,1), (11,1)]⟩ (.node ⟨909,[2, 5],[(2,2), (227,1)],[(2,1), (5,1), (7,1), (13,1)]⟩ (.node ⟨901,[2, 3, 5],[(2,2), (3,2), (5,2)],[(2,1), (11,1), (41,1)]⟩ (.node ⟨889,[2, 3],[(2,3), (3,1), (37,1)],[(2,1), (5,1), (89,1)]⟩ .leaf .leaf) .leaf) (.node ⟨919,[2, 3],[(2,1), (3,3), (17,1)],[(2,3), (5,1), (23,1)]⟩ .leaf .leaf)) (.node ⟨931,[2, 3],[(2,1), (3,1), (5,1), (31,1)],[(2,2), (233,1)]⟩ (.node ⟨929,[2, 3],[(2,5), (29,1)],[(2,1), (3,1), (5,1), (31,1)]⟩ (.node ⟨925,[2, 3],[(2,2), (3,1), (7,1), (11,1)],[(2,1), (463,1)]⟩ .leaf .leaf) .leaf) (.node ⟨934,[3, 5],[(3,1), (311,1)],[(5,1), (11,1), (17,1)]⟩ .leaf .leaf)))))))

private lemma certSub1_ok : certSub1.allOk = true := by decide +kernel

private def certSub2 : CertMap :=
  (.node ⟨1331,[2, 3, 5],[(2,1), (5,1), (7,1), (19,1)],[(2,2), (3,2), (37,1)]⟩ (.node ⟨1139,[2, 3],[(2,1), (569,1)],[(2,2), (3,1), (5,1), (19,1)]⟩ (.node ⟨1028,[3],[(13,1), (79,1)],[(3,1), (7,3)]⟩ (.node ⟨989,[2, 3, 5],[(2,2), (13,1), (19,1)],[(2,1), (3,2), (5,1), (11,1)]⟩ (.node ⟨958,[3],[(3,1), (11,1), (29,1)],[(7,1), (137,1)]⟩ (.node ⟨949,[2, 3],[(2,2), (3,1), (79,1)],[(2,1), (5,2), (19,1)]⟩ (.node ⟨944,[3, 5],[(23,1), (41,1)],[(3,3), (5,1), (7,1)]⟩ (.node ⟨937,[2, 3],[(2,3), (3,2), (13,1)],[(2,1), (7,1), (67,1)]⟩ .leaf .leaf) .leaf) (.node ⟨953,[2, 3],[(2,3), (7,1), (17,1)],[(2,1), (3,2), (53,1)]⟩ (.node ⟨951,[2, 5],[(2,1), (5,2), (19,1)],[(2,3), (7,1), (17,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨974,[3, 5],[(7,1), (139,1)],[(3,1), (5,2), (13,1)]⟩ (.node ⟨967,[2, 3],[(2,1), (3,1), (7,1), (23,1)],[(2,3), (11,2)]⟩ (.node ⟨961,[2, 3],[(2,6), (3,1), (5,1)],[(2,1), (13,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨979,[2, 3, 5],[(2,1), (3,1), (163,1)],[(2,2), (5,1), (7,2)]⟩ .leaf .leaf))) (.node ⟨1013,[2, 3],[(2,2), (11,1), (23,1)],[(2,1), (3,1), (13,2)]⟩ (.node ⟨1002,[7],[(7,1), (11,1), (13,1)],[(17,1), (59,1)]⟩ (.node ⟨1000,[3, 7],[(3,3), (37,1)],[(7,1), (11,1), (13,1)]⟩ (.node ⟨991,[2, 3, 5],[(2,1), (3,2), (5,1), (11,1)],[(2,5), (31,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1011,[2, 5],[(2,1), (5,1), (101,1)],[(2,2), (11,1), (23,1)]⟩ (.node ⟨1009,[2, 3, 5],[(2,4), (3,2), (7,1)],[(2,1), (5,1), (101,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1019,[2, 3],[(2,1), (509,1)],[(2,2), (3,1), (5,1), (17,1)]⟩ (.node ⟨1016,[3, 5],[(5,1), (7,1), (29,1)],[(3,2), (113,1)]⟩ (.node ⟨1014,[5],[(1013,1)],[(5,1), (7,1), (29,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1021,[2, 3, 5],[(2,2), (3,1), (5,1), (17,1)],[(2,1), (7,1), (73,1)]⟩ .leaf .leaf)))) (.node ⟨1086,[5],[(5,1), (7,1), (31,1)],[(1087,1)]⟩ (.node ⟨1049,[2, 3, 5],[(2,3), (131,1)],[(2,1), (3,1), (5,2), (7,1)]⟩ (.node ⟨1041,[2],[(2,4), (5,1), (13,1)],[(2,1), (521,1)]⟩ (.node ⟨1039,[2, 3],[(2,1), (3,1), (173,1)],[(2,4), (5,1), (13,1)]⟩ (.node ⟨1035,[2],[(2,1), (11,1), (47,1)],[(2,2), (7,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1046,[3, 5],[(5,1), (11,1), (19,1)],[(3,1), (349,1)]⟩ (.node ⟨1044,[5],[(7,1), (149,1)],[(5,1), (11,1), (19,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1065,[2],[(2,3), (7,1), (19,1)],[(2,1), (13,1), (41,1)]⟩ (.node ⟨1063,[2, 3],[(2,1), (3,2), (59,1)],[(2,3), (7,1), (19,1)]⟩ (.node ⟨1051,[2, 3, 5],[(2,1), (3,1), (5,2), (7,1)],[(2,2), (263,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1084,[3, 5],[(3,1), (19,2)],[(5,1), (7,1), (31,1)]⟩ .leaf .leaf))) (.node ⟨1106,[3, 5],[(5,1), (13,1), (17,1)],[(3,3), (41,1)]⟩ (.node ⟨1101,[2, 5],[(2,2), (5,2), (11,1)],[(2,1), (19,1), (29,1)]⟩ (.node ⟨1099,[2, 3],[(2,1), (3,2), (61,1)],[(2,2), (5,2), (11,1)]⟩ (.node ⟨1093,[2, 3],[(2,2), (3,1), (7,1), (13,1)],[(2,1), (547,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1104,[5],[(1103,1)],[(5,1), (13,1), (17,1)]⟩ .leaf .leaf)) (.node ⟨1119,[2, 5],[(2,1), (13,1), (43,1)],[(2,5), (5,1), (7,1)]⟩ (.node ⟨1111,[2, 3],[(2,1), (3,1), (5,1), (37,1)],[(2,3), (139,1)]⟩ (.node ⟨1109,[2, 3],[(2,2), (277,1)],[(2,1), (3,1), (5,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1126,[3, 5],[(3,2), (5,3)],[(7,2), (23,1)]⟩ .leaf .leaf))))) (.node ⟨1229,[2, 3],[(2,2), (307,1)],[(2,1), (3,1), (5,1), (41,1)]⟩ (.node ⟨1177,[2, 3],[(2,3), (3,1), (7,2)],[(2,1), (19,1), (31,1)]⟩ (.node ⟨1154,[3, 5],[(1153,1)],[(3,1), (5,1), (7,1), (11,1)]⟩ (.node ⟨1145,[2, 3],[(2,3), (11,1), (13,1)],[(2,1), (3,1), (191,1)]⟩ (.node ⟨1143,[2],[(2,1), (571,1)],[(2,3), (11,1), (13,1)]⟩ (.node ⟨1141,[2, 3],[(2,2), (3,1), (5,1), (19,1)],[(2,1), (571,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1151,[2, 3],[(2,1), (5,2), (23,1)],[(2,7), (3,2)]⟩ (.node ⟨1149,[2, 5],[(2,2), (7,1), (41,1)],[(2,1), (5,2), (23,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1169,[2, 3],[(2,4), (73,1)],[(2,1), (3,2), (5,1), (13,1)]⟩ (.node ⟨1161,[2, 5],[(2,3), (5,1), (29,1)],[(2,1), (7,1), (83,1)]⟩ (.node ⟨1159,[2, 3],[(2,1), (3,1), (193,1)],[(2,3), (5,1), (29,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1171,[2, 3],[(2,1), (3,2), (5,1), (13,1)],[(2,2), (293,1)]⟩ .leaf .leaf))) (.node ⟨1210,[3],[(3,1), (13,1), (31,1)],[(7,1), (173,1)]⟩ (.node ⟨1196,[3, 5],[(5,1), (239,1)],[(3,2), (7,1), (19,1)]⟩ (.node ⟨1191,[2, 5],[(2,1), (5,1), (7,1), (17,1)],[(2,3), (149,1)]⟩ (.node ⟨1184,[3, 5],[(7,1), (13,2)],[(3,1), (5,1), (79,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1198,[3],[(3,2), (7,1), (19,1)],[(11,1), (109,1)]⟩ .leaf .leaf)) (.node ⟨1219,[2, 3, 5],[(2,1), (3,1), (7,1), (29,1)],[(2,2), (5,1), (61,1)]⟩ (.node ⟨1217,[2, 3],[(2,6), (19,1)],[(2,1), (3,1), (7,1), (29,1)]⟩ (.node ⟨1211,[2, 3],[(2,1), (5,1), (11,2)],[(2,2), (3,1), (101,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1221,[2],[(2,2), (5,1), (61,1)],[(2,1), (13,1), (47,1)]⟩ .leaf .leaf)))) (.node ⟨1275,[2, 7],[(2,1), (7,2), (13,1)],[(2,2), (11,1), (29,1)]⟩ (.node ⟨1259,[2, 3, 5],[(2,1), (17,1), (37,1)],[(2,2), (3,2), (5,1), (7,1)]⟩ (.node ⟨1241,[2, 3],[(2,3), (5,1), (31,1)],[(2,1), (3,3), (23,1)]⟩ (.node ⟨1236,[5],[(5,1), (13,1), (19,1)],[(1237,1)]⟩ (.node ⟨1234,[3, 5],[(3,2), (137,1)],[(5,1), (13,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1249,[2, 3],[(2,5), (3,1), (13,1)],[(2,1), (5,4)]⟩ (.node ⟨1247,[2, 3],[(2,1), (7,1), (89,1)],[(2,5), (3,1), (13,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1266,[5],[(5,1), (11,1), (23,1)],[(7,1), (181,1)]⟩ (.node ⟨1264,[3, 5],[(3,1), (421,1)],[(5,1), (11,1), (23,1)]⟩ (.node ⟨1261,[2, 3, 5],[(2,2), (3,2), (5,1), (7,1)],[(2,1), (631,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1273,[2, 3],[(2,3), (3,1), (53,1)],[(2,1), (7,2), (13,1)]⟩ .leaf .leaf))) (.node ⟨1308,[],[(1307,1)],[(7,1), (11,1), (17,1)]⟩ (.node ⟨1291,[2, 3, 5],[(2,1), (3,1), (5,1), (43,1)],[(2,2), (17,1), (19,1)]⟩ (.node ⟨1289,[2, 3, 5],[(2,3), (7,1), (23,1)],[(2,1), (3,1), (5,1), (43,1)]⟩ (.node ⟨1286,[3, 5],[(5,1), (257,1)],[(3,2), (11,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1299,[2, 5],[(2,1), (11,1), (59,1)],[(2,2), (5,2), (13,1)]⟩ .leaf .leaf)) (.node ⟨1321,[2, 3],[(2,3), (3,1), (5,1), (11,1)],[(2,1), (661,1)]⟩ (.node ⟨1319,[2, 3],[(2,1), (659,1)],[(2,3), (3,1), (5,1), (11,1)]⟩ (.node ⟨1310,[3, 7],[(7,1), (11,1), (17,1)],[(3,1), (19,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1329,[2, 5],[(2,4), (83,1)],[(2,1), (5,1), (7,1), (19,1)]⟩ .leaf .leaf)))))) (.node ⟨1559,[2, 3, 5],[(2,1), (19,1), (41,1)],[(2,3), (3,1), (5,1), (13,1)]⟩ (.node ⟨1451,[2, 3, 5],[(2,1), (5,2), (29,1)],[(2,2), (3,1), (11,2)]⟩ (.node ⟨1381,[2, 3],[(2,2), (3,1), (5,1), (23,1)],[(2,1), (691,1)]⟩ (.node ⟨1364,[3, 5],[(29,1), (47,1)],[(3,1), (5,1), (7,1), (13,1)]⟩ (.node ⟨1351,[2, 3],[(2,1), (3,3), (5,2)],[(2,3), (13,2)]⟩ (.node ⟨1343,[2, 3],[(2,1), (11,1), (61,1)],[(2,6), (3,1), (7,1)]⟩ (.node ⟨1341,[2],[(2,2), (5,1), (67,1)],[(2,1), (11,1), (61,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1361,[2, 3],[(2,4), (5,1), (17,1)],[(2,1), (3,1), (227,1)]⟩ (.node ⟨1359,[2, 5],[(2,1), (7,1), (97,1)],[(2,4), (5,1), (17,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1376,[3, 5],[(5,3), (11,1)],[(3,4), (17,1)]⟩ (.node ⟨1369,[2, 3],[(2,3), (3,2), (19,1)],[(2,1), (5,1), (137,1)]⟩ (.node ⟨1366,[3, 5],[(3,1), (5,1), (7,1), (13,1)],[(1367,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1379,[2, 3, 5],[(2,1), (13,1), (53,1)],[(2,2), (3,1), (5,1), (23,1)]⟩ .leaf .leaf))) (.node ⟨1420,[3],[(3,1), (11,1), (43,1)],[(7,2), (29,1)]⟩ (.node ⟨1391,[2, 3],[(2,1), (5,1), (139,1)],[(2,4), (3,1), (29,1)]⟩ (.node ⟨1387,[2, 3],[(2,1), (3,2), (7,1), (11,1)],[(2,2), (347,1)]⟩ (.node ⟨1385,[2, 3],[(2,3), (173,1)],[(2,1), (3,2), (7,1), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1409,[2, 3],[(2,7), (11,1)],[(2,1), (3,1), (5,1), (47,1)]⟩ (.node ⟨1399,[2, 3, 5],[(2,1), (3,1), (233,1)],[(2,3), (5,2), (7,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1441,[2, 3, 5],[(2,5), (3,2), (5,1)],[(2,1), (7,1), (103,1)]⟩ (.node ⟨1431,[2, 5],[(2,1), (5,1), (11,1), (13,1)],[(2,3), (179,1)]⟩ (.node ⟨1427,[2, 3],[(2,1), (23,1), (31,1)],[(2,2), (3,1), (7,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1444,[3, 5],[(3,1), (13,1), (37,1)],[(5,1), (17,2)]⟩ .leaf .leaf)))) (.node ⟨1499,[2, 3, 5],[(2,1), (7,1), (107,1)],[(2,2), (3,1), (5,3)]⟩ (.node ⟨1471,[2, 3, 5],[(2,1), (3,1), (5,1), (7,2)],[(2,6), (23,1)]⟩ (.node ⟨1462,[3],[(3,1), (487,1)],[(7,1), (11,1), (19,1)]⟩ (.node ⟨1457,[2, 3],[(2,4), (7,1), (13,1)],[(2,1), (3,6)]⟩ (.node ⟨1455,[2],[(2,1), (727,1)],[(2,4), (7,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1469,[2, 3, 5],[(2,2), (367,1)],[(2,1), (3,1), (5,1), (7,2)]⟩ (.node ⟨1464,[5],[(7,1), (11,1), (19,1)],[(5,1), (293,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1489,[2, 3],[(2,4), (3,1), (31,1)],[(2,1), (5,1), (149,1)]⟩ (.node ⟨1483,[2, 3],[(2,1), (3,1), (13,1), (19,1)],[(2,2), (7,1), (53,1)]⟩ (.node ⟨1481,[2, 3, 5],[(2,3), (5,1), (37,1)],[(2,1), (3,1), (13,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1497,[2],[(2,3), (11,1), (17,1)],[(2,1), (7,1), (107,1)]⟩ .leaf .leaf))) (.node ⟨1539,[2, 5],[(2,1), (769,1)],[(2,2), (5,1), (7,1), (11,1)]⟩ (.node ⟨1529,[2, 3],[(2,3), (191,1)],[(2,1), (3,2), (5,1), (17,1)]⟩ (.node ⟨1519,[2, 3, 5],[(2,1), (3,1), (11,1), (23,1)],[(2,4), (5,1), (19,1)]⟩ (.node ⟨1511,[2, 3, 5],[(2,1), (5,1), (151,1)],[(2,3), (3,3), (7,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1531,[2, 3],[(2,1), (3,2), (5,1), (17,1)],[(2,2), (383,1)]⟩ .leaf .leaf)) (.node ⟨1548,[],[(7,1), (13,1), (17,1)],[(1549,1)]⟩ (.node ⟨1546,[3, 5],[(3,1), (5,1), (103,1)],[(7,1), (13,1), (17,1)]⟩ (.node ⟨1541,[2, 3, 5],[(2,2), (5,1), (7,1), (11,1)],[(2,1), (3,1), (257,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1549,[2, 3],[(2,2), (3,2), (43,1)],[(2,1), (5,2), (31,1)]⟩ .leaf .leaf))))) (.node ⟨1715,[2, 3],[(2,1), (857,1)],[(2,2), (3,1), (11,1), (13,1)]⟩ (.node ⟨1637,[2, 3],[(2,2), (409,1)],[(2,1), (3,2), (7,1), (13,1)]⟩ (.node ⟨1597,[2, 3],[(2,2), (3,1), (7,1), (19,1)],[(2,1), (17,1), (47,1)]⟩ (.node ⟨1583,[2, 3],[(2,1), (7,1), (113,1)],[(2,4), (3,2), (11,1)]⟩ (.node ⟨1576,[3, 5],[(3,2), (5,2), (7,1)],[(19,1), (83,1)]⟩ (.node ⟨1561,[2, 3, 5],[(2,3), (3,1), (5,1), (13,1)],[(2,1), (11,1), (71,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1595,[2, 3],[(2,1), (797,1)],[(2,2), (3,1), (7,1), (19,1)]⟩ (.node ⟨1585,[2, 3],[(2,4), (3,2), (11,1)],[(2,1), (13,1), (61,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1629,[2],[(2,2), (11,1), (37,1)],[(2,1), (5,1), (163,1)]⟩ (.node ⟨1611,[2, 5],[(2,1), (5,1), (7,1), (23,1)],[(2,2), (13,1), (31,1)]⟩ (.node ⟨1609,[2, 3, 5],[(2,3), (3,1), (67,1)],[(2,1), (5,1), (7,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1631,[2, 3],[(2,1), (5,1), (163,1)],[(2,5), (3,1), (17,1)]⟩ .leaf .leaf))) (.node ⟨1671,[2, 5],[(2,1), (5,1), (167,1)],[(2,3), (11,1), (19,1)]⟩ (.node ⟨1651,[2, 3, 5],[(2,1), (3,1), (5,2), (11,1)],[(2,2), (7,1), (59,1)]⟩ (.node ⟨1649,[2, 3],[(2,4), (103,1)],[(2,1), (3,1), (5,2), (11,1)]⟩ (.node ⟨1639,[2, 3, 5],[(2,1), (3,2), (7,1), (13,1)],[(2,3), (5,1), (41,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1665,[2],[(2,7), (13,1)],[(2,1), (7,2), (17,1)]⟩ .leaf .leaf)) (.node ⟨1704,[5],[(13,1), (131,1)],[(5,1), (11,1), (31,1)]⟩ (.node ⟨1691,[2, 3],[(2,1), (5,1), (13,2)],[(2,2), (3,2), (47,1)]⟩ (.node ⟨1684,[3, 5],[(3,2), (11,1), (17,1)],[(5,1), (337,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1709,[2, 3, 5],[(2,2), (7,1), (61,1)],[(2,1), (3,2), (5,1), (19,1)]⟩ .leaf .leaf)))) (.node ⟨1761,[2],[(2,5), (5,1), (11,1)],[(2,1), (881,1)]⟩ (.node ⟨1739,[2, 3, 5],[(2,1), (11,1), (79,1)],[(2,2), (3,1), (5,1), (29,1)]⟩ (.node ⟨1728,[7],[(11,1), (157,1)],[(7,1), (13,1), (19,1)]⟩ (.node ⟨1726,[3, 5],[(3,1), (5,2), (23,1)],[(11,1), (157,1)]⟩ (.node ⟨1717,[2, 3],[(2,2), (3,1), (11,1), (13,1)],[(2,1), (859,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1737,[2],[(2,3), (7,1), (31,1)],[(2,1), (11,1), (79,1)]⟩ (.node ⟨1730,[3],[(7,1), (13,1), (19,1)],[(3,1), (577,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1756,[3, 5],[(3,3), (5,1), (13,1)],[(7,1), (251,1)]⟩ (.node ⟨1749,[2, 5],[(2,2), (19,1), (23,1)],[(2,1), (5,3), (7,1)]⟩ (.node ⟨1741,[2, 3, 5],[(2,2), (3,1), (5,1), (29,1)],[(2,1), (13,1), (67,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1759,[2, 3],[(2,1), (3,1), (293,1)],[(2,5), (5,1), (11,1)]⟩ .leaf .leaf))) (.node ⟨1784,[3, 5],[(1783,1)],[(3,1), (5,1), (7,1), (17,1)]⟩ (.node ⟨1772,[3],[(7,1), (11,1), (23,1)],[(3,2), (197,1)]⟩ (.node ⟨1770,[],[(29,1), (61,1)],[(7,1), (11,1), (23,1)]⟩ (.node ⟨1769,[2, 3, 5],[(2,3), (13,1), (17,1)],[(2,1), (3,1), (5,1), (59,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1781,[2, 3],[(2,2), (5,1), (89,1)],[(2,1), (3,4), (11,1)]⟩ .leaf .leaf)) (.node ⟨1814,[3, 5],[(7,2), (37,1)],[(3,1), (5,1), (11,2)]⟩ (.node ⟨1793,[2, 3],[(2,8), (7,1)],[(2,1), (3,1), (13,1), (23,1)]⟩ (.node ⟨1786,[3, 5],[(3,1), (5,1), (7,1), (17,1)],[(1787,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1816,[3, 5],[(3,1), (5,1), (11,2)],[(23,1), (79,1)]⟩ .leaf .leaf)))))))

private lemma certSub2_ok : certSub2.allOk = true := by decide +kernel

private def certSub3 : CertMap :=
  (.node ⟨2659,[2, 3, 5],[(2,1), (3,1), (443,1)],[(2,2), (5,1), (7,1), (19,1)]⟩ (.node ⟨2179,[2, 3],[(2,1), (3,2), (11,2)],[(2,2), (5,1), (109,1)]⟩ (.node ⟨2014,[3, 5],[(3,1), (11,1), (61,1)],[(5,1), (13,1), (31,1)]⟩ (.node ⟨1931,[2, 3, 5],[(2,1), (5,1), (193,1)],[(2,2), (3,1), (7,1), (23,1)]⟩ (.node ⟨1882,[3],[(3,2), (11,1), (19,1)],[(7,1), (269,1)]⟩ (.node ⟨1849,[2, 3, 5],[(2,3), (3,1), (7,1), (11,1)],[(2,1), (5,2), (37,1)]⟩ (.node ⟨1847,[2, 3, 7],[(2,1), (13,1), (71,1)],[(2,3), (3,1), (7,1), (11,1)]⟩ (.node ⟨1821,[2, 5],[(2,2), (5,1), (7,1), (13,1)],[(2,1), (911,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1871,[2, 3, 5],[(2,1), (5,1), (11,1), (17,1)],[(2,4), (3,2), (13,1)]⟩ (.node ⟨1861,[2, 3, 5],[(2,2), (3,1), (5,1), (31,1)],[(2,1), (7,2), (19,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨1910,[3],[(23,1), (83,1)],[(3,1), (7,2), (13,1)]⟩ (.node ⟨1891,[2, 3, 5],[(2,1), (3,3), (5,1), (7,1)],[(2,2), (11,1), (43,1)]⟩ (.node ⟨1884,[5],[(7,1), (269,1)],[(5,1), (13,1), (29,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1924,[3, 5],[(3,1), (641,1)],[(5,2), (7,1), (11,1)]⟩ .leaf .leaf))) (.node ⟨1979,[2, 3, 5],[(2,1), (23,1), (43,1)],[(2,2), (3,2), (5,1), (11,1)]⟩ (.node ⟨1954,[3, 5],[(3,2), (7,1), (31,1)],[(5,1), (17,1), (23,1)]⟩ (.node ⟨1951,[2, 3],[(2,1), (3,1), (5,2), (13,1)],[(2,5), (61,1)]⟩ (.node ⟨1949,[2, 3],[(2,2), (487,1)],[(2,1), (3,1), (5,2), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨1975,[2, 3],[(2,1), (3,1), (7,1), (47,1)],[(2,3), (13,1), (19,1)]⟩ (.node ⟨1959,[2, 5],[(2,1), (11,1), (89,1)],[(2,3), (5,1), (7,2)]⟩ .leaf .leaf) .leaf)) (.node ⟨2001,[2, 5],[(2,4), (5,3)],[(2,1), (7,1), (11,1), (13,1)]⟩ (.node ⟨1990,[3],[(3,2), (13,1), (17,1)],[(11,1), (181,1)]⟩ (.node ⟨1981,[2, 3],[(2,2), (3,2), (5,1), (11,1)],[(2,1), (991,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2003,[2, 3],[(2,1), (7,1), (11,1), (13,1)],[(2,2), (3,1), (167,1)]⟩ .leaf .leaf)))) (.node ⟨2092,[3, 7],[(3,1), (17,1), (41,1)],[(7,1), (13,1), (23,1)]⟩ (.node ⟨2069,[2, 3, 5],[(2,2), (11,1), (47,1)],[(2,1), (3,2), (5,1), (23,1)]⟩ (.node ⟨2036,[3, 5],[(5,1), (11,1), (37,1)],[(3,1), (7,1), (97,1)]⟩ (.node ⟨2029,[2, 3, 5],[(2,2), (3,1), (13,2)],[(2,1), (5,1), (7,1), (29,1)]⟩ (.node ⟨2024,[3, 5],[(7,1), (17,2)],[(3,4), (5,2)]⟩ .leaf .leaf) .leaf) (.node ⟨2066,[3, 5],[(5,1), (7,1), (59,1)],[(3,1), (13,1), (53,1)]⟩ (.node ⟨2045,[2, 3],[(2,2), (7,1), (73,1)],[(2,1), (3,1), (11,1), (31,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨2081,[2, 3],[(2,5), (5,1), (13,1)],[(2,1), (3,1), (347,1)]⟩ (.node ⟨2078,[3],[(31,1), (67,1)],[(3,3), (7,1), (11,1)]⟩ (.node ⟨2071,[2, 3, 5],[(2,1), (3,2), (5,1), (23,1)],[(2,3), (7,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2089,[2, 3, 5],[(2,3), (3,2), (29,1)],[(2,1), (5,1), (11,1), (19,1)]⟩ .leaf .leaf))) (.node ⟨2141,[2, 3, 5],[(2,2), (5,1), (107,1)],[(2,1), (3,2), (7,1), (17,1)]⟩ (.node ⟨2129,[2, 3, 5],[(2,4), (7,1), (19,1)],[(2,1), (3,1), (5,1), (71,1)]⟩ (.node ⟨2111,[2, 3],[(2,1), (5,1), (211,1)],[(2,6), (3,1), (11,1)]⟩ (.node ⟨2094,[5],[(7,1), (13,1), (23,1)],[(5,1), (419,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2131,[2, 3],[(2,1), (3,1), (5,1), (71,1)],[(2,2), (13,1), (41,1)]⟩ .leaf .leaf)) (.node ⟨2157,[2],[(2,2), (7,2), (11,1)],[(2,1), (13,1), (83,1)]⟩ (.node ⟨2146,[3, 5],[(3,1), (5,1), (11,1), (13,1)],[(19,1), (113,1)]⟩ (.node ⟨2144,[3, 5],[(2143,1)],[(3,1), (5,1), (11,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2159,[2, 3],[(2,1), (13,1), (83,1)],[(2,4), (3,3), (5,1)]⟩ .leaf .leaf))))) (.node ⟨2393,[2, 3],[(2,3), (13,1), (23,1)],[(2,1), (3,2), (7,1), (19,1)]⟩ (.node ⟨2287,[2, 3],[(2,1), (3,2), (127,1)],[(2,4), (11,1), (13,1)]⟩ (.node ⟨2211,[2, 5],[(2,1), (5,1), (13,1), (17,1)],[(2,2), (7,1), (79,1)]⟩ (.node ⟨2199,[2, 5],[(2,1), (7,1), (157,1)],[(2,3), (5,2), (11,1)]⟩ (.node ⟨2185,[2, 3],[(2,3), (3,1), (7,1), (13,1)],[(2,1), (1093,1)]⟩ (.node ⟨2183,[2, 3],[(2,1), (1091,1)],[(2,3), (3,1), (7,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2209,[2, 3, 5],[(2,5), (3,1), (23,1)],[(2,1), (5,1), (13,1), (17,1)]⟩ (.node ⟨2201,[2, 3],[(2,3), (5,2), (11,1)],[(2,1), (3,1), (367,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨2261,[2, 3],[(2,2), (5,1), (113,1)],[(2,1), (3,1), (13,1), (29,1)]⟩ (.node ⟨2234,[3, 5],[(7,1), (11,1), (29,1)],[(3,1), (5,1), (149,1)]⟩ (.node ⟨2221,[2, 3, 5],[(2,2), (3,1), (5,1), (37,1)],[(2,1), (11,1), (101,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2281,[2, 3, 5],[(2,3), (3,1), (5,1), (19,1)],[(2,1), (7,1), (163,1)]⟩ .leaf .leaf))) (.node ⟨2344,[3, 5],[(3,1), (11,1), (71,1)],[(5,1), (7,1), (67,1)]⟩ (.node ⟨2339,[2, 3, 5],[(2,1), (7,1), (167,1)],[(2,2), (3,2), (5,1), (13,1)]⟩ (.node ⟨2309,[2, 3, 5],[(2,2), (577,1)],[(2,1), (3,1), (5,1), (7,1), (11,1)]⟩ (.node ⟨2289,[2, 5],[(2,4), (11,1), (13,1)],[(2,1), (5,1), (229,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2341,[2, 3],[(2,2), (3,2), (5,1), (13,1)],[(2,1), (1171,1)]⟩ .leaf .leaf)) (.node ⟨2381,[2, 3, 5],[(2,2), (5,1), (7,1), (17,1)],[(2,1), (3,1), (397,1)]⟩ (.node ⟨2379,[2, 5],[(2,1), (29,1), (41,1)],[(2,2), (5,1), (7,1), (17,1)]⟩ (.node ⟨2365,[2, 3],[(2,2), (3,1), (197,1)],[(2,1), (7,1), (13,2)]⟩ .leaf .leaf) .leaf) (.node ⟨2386,[3, 5],[(3,2), (5,1), (53,1)],[(7,1), (11,1), (31,1)]⟩ .leaf .leaf)))) (.node ⟨2498,[3],[(11,1), (227,1)],[(3,1), (7,2), (17,1)]⟩ (.node ⟨2441,[2, 3, 5],[(2,3), (5,1), (61,1)],[(2,1), (3,1), (11,1), (37,1)]⟩ (.node ⟨2421,[2, 5],[(2,2), (5,1), (11,2)],[(2,1), (7,1), (173,1)]⟩ (.node ⟨2419,[2, 3, 5],[(2,1), (3,1), (13,1), (31,1)],[(2,2), (5,1), (11,2)]⟩ (.node ⟨2399,[2, 3],[(2,1), (11,1), (109,1)],[(2,5), (3,1), (5,2)]⟩ .leaf .leaf) .leaf) (.node ⟨2432,[3],[(11,1), (13,1), (17,1)],[(3,1), (811,1)]⟩ (.node ⟨2430,[7],[(7,1), (347,1)],[(11,1), (13,1), (17,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨2456,[3, 5],[(5,1), (491,1)],[(3,3), (7,1), (13,1)]⟩ (.node ⟨2449,[2, 3, 5],[(2,4), (3,2), (17,1)],[(2,1), (5,2), (7,2)]⟩ (.node ⟨2443,[2, 3],[(2,1), (3,1), (11,1), (37,1)],[(2,2), (13,1), (47,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2471,[2, 3, 5],[(2,1), (5,1), (13,1), (19,1)],[(2,3), (3,1), (103,1)]⟩ .leaf .leaf))) (.node ⟨2573,[2, 3],[(2,2), (643,1)],[(2,1), (3,2), (11,1), (13,1)]⟩ (.node ⟨2549,[2, 3, 5],[(2,2), (7,2), (13,1)],[(2,1), (3,1), (5,2), (17,1)]⟩ (.node ⟨2521,[2, 3, 5],[(2,3), (3,2), (5,1), (7,1)],[(2,1), (13,1), (97,1)]⟩ (.node ⟨2507,[2, 3],[(2,1), (7,1), (179,1)],[(2,2), (3,1), (11,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2551,[2, 3, 5],[(2,1), (3,1), (5,2), (17,1)],[(2,3), (11,1), (29,1)]⟩ .leaf .leaf)) (.node ⟨2617,[2, 3],[(2,3), (3,1), (109,1)],[(2,1), (7,1), (11,1), (17,1)]⟩ (.node ⟨2584,[3, 5],[(3,2), (7,1), (41,1)],[(5,1), (11,1), (47,1)]⟩ (.node ⟨2575,[2, 3, 7],[(2,1), (3,2), (11,1), (13,1)],[(2,4), (7,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2619,[2, 5],[(2,1), (7,1), (11,1), (17,1)],[(2,2), (5,1), (131,1)]⟩ .leaf .leaf)))))) (.node ⟨3277,[2, 3],[(2,2), (3,2), (7,1), (13,1)],[(2,1), (11,1), (149,1)]⟩ (.node ⟨2939,[2, 3, 5],[(2,1), (13,1), (113,1)],[(2,2), (3,1), (5,1), (7,2)]⟩ (.node ⟨2794,[3, 5],[(3,1), (7,2), (19,1)],[(5,1), (13,1), (43,1)]⟩ (.node ⟨2731,[2, 3, 5],[(2,1), (3,1), (5,1), (7,1), (13,1)],[(2,2), (683,1)]⟩ (.node ⟨2696,[3, 5],[(5,1), (7,2), (11,1)],[(3,1), (29,1), (31,1)]⟩ (.node ⟨2666,[3, 5],[(5,1), (13,1), (41,1)],[(3,1), (7,1), (127,1)]⟩ (.node ⟨2661,[2, 5],[(2,2), (5,1), (7,1), (19,1)],[(2,1), (11,3)]⟩ .leaf .leaf) .leaf) (.node ⟨2716,[3, 5],[(3,1), (5,1), (181,1)],[(11,1), (13,1), (19,1)]⟩ (.node ⟨2705,[2, 3],[(2,4), (13,2)],[(2,1), (3,1), (11,1), (41,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨2771,[2, 3, 5],[(2,1), (5,1), (277,1)],[(2,2), (3,2), (7,1), (11,1)]⟩ (.node ⟨2759,[2, 3, 5],[(2,1), (7,1), (197,1)],[(2,3), (3,1), (5,1), (23,1)]⟩ (.node ⟨2738,[3, 7],[(7,1), (17,1), (23,1)],[(3,1), (11,1), (83,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2773,[2, 3],[(2,2), (3,2), (7,1), (11,1)],[(2,1), (19,1), (73,1)]⟩ .leaf .leaf))) (.node ⟨2899,[2, 3, 5],[(2,1), (3,2), (7,1), (23,1)],[(2,2), (5,2), (29,1)]⟩ (.node ⟨2859,[2, 5],[(2,1), (1429,1)],[(2,2), (5,1), (11,1), (13,1)]⟩ (.node ⟨2848,[3, 7],[(3,1), (13,1), (73,1)],[(7,1), (11,1), (37,1)]⟩ (.node ⟨2806,[3, 5],[(3,1), (5,1), (11,1), (17,1)],[(7,1), (401,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2861,[2, 3, 5],[(2,2), (5,1), (11,1), (13,1)],[(2,1), (3,3), (53,1)]⟩ .leaf .leaf)) (.node ⟨2925,[2, 7],[(2,2), (17,1), (43,1)],[(2,1), (7,1), (11,1), (19,1)]⟩ (.node ⟨2911,[2, 3, 5],[(2,1), (3,1), (5,1), (97,1)],[(2,5), (7,1), (13,1)]⟩ (.node ⟨2906,[3, 5],[(5,1), (7,1), (83,1)],[(3,2), (17,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨2927,[2, 3],[(2,1), (7,1), (11,1), (19,1)],[(2,4), (3,1), (61,1)]⟩ .leaf .leaf)))) (.node ⟨3079,[2, 3, 5],[(2,1), (3,4), (19,1)],[(2,3), (5,1), (7,1), (11,1)]⟩ (.node ⟨3004,[3, 5, 7],[(3,1), (7,1), (11,1), (13,1)],[(5,1), (601,1)]⟩ (.node ⟨2976,[5],[(5,2), (7,1), (17,1)],[(13,1), (229,1)]⟩ (.node ⟨2974,[3, 5],[(3,1), (991,1)],[(5,2), (7,1), (17,1)]⟩ (.node ⟨2969,[2, 3, 5],[(2,3), (7,1), (53,1)],[(2,1), (3,3), (5,1), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3002,[3],[(3001,1)],[(3,1), (7,1), (11,1), (13,1)]⟩ (.node ⟨2991,[2, 5],[(2,1), (5,1), (13,1), (23,1)],[(2,4), (11,1), (17,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨3046,[3, 5],[(3,1), (5,1), (7,1), (29,1)],[(11,1), (277,1)]⟩ (.node ⟨3044,[3, 5],[(17,1), (179,1)],[(3,1), (5,1), (7,1), (29,1)]⟩ (.node ⟨3037,[2, 3],[(2,2), (3,1), (11,1), (23,1)],[(2,1), (7,2), (31,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3059,[2, 3, 5],[(2,1), (11,1), (139,1)],[(2,2), (3,2), (5,1), (17,1)]⟩ .leaf .leaf))) (.node ⟨3158,[3, 7],[(7,1), (11,1), (41,1)],[(3,5), (13,1)]⟩ (.node ⟨3121,[2, 3, 5],[(2,4), (3,1), (5,1), (13,1)],[(2,1), (7,1), (223,1)]⟩ (.node ⟨3095,[2, 3],[(2,1), (7,1), (13,1), (17,1)],[(2,3), (3,2), (43,1)]⟩ (.node ⟨3081,[2, 5],[(2,3), (5,1), (7,1), (11,1)],[(2,1), (23,1), (67,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3134,[3, 5],[(13,1), (241,1)],[(3,1), (5,1), (11,1), (19,1)]⟩ .leaf .leaf)) (.node ⟨3221,[2, 3, 5],[(2,2), (5,1), (7,1), (23,1)],[(2,1), (3,2), (179,1)]⟩ (.node ⟨3214,[3, 5],[(3,3), (7,1), (17,1)],[(5,1), (643,1)]⟩ (.node ⟨3184,[3, 5],[(3,1), (1061,1)],[(5,1), (7,2), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3249,[2, 5],[(2,4), (7,1), (29,1)],[(2,1), (5,3), (13,1)]⟩ .leaf .leaf))))) (.node ⟨3576,[5],[(5,2), (11,1), (13,1)],[(7,2), (73,1)]⟩ (.node ⟨3464,[3, 5],[(3463,1)],[(3,2), (5,1), (7,1), (11,1)]⟩ (.node ⟨3389,[2, 3, 5],[(2,2), (7,1), (11,2)],[(2,1), (3,1), (5,1), (113,1)]⟩ (.node ⟨3331,[2, 3, 5],[(2,1), (3,2), (5,1), (37,1)],[(2,2), (7,2), (17,1)]⟩ (.node ⟨3301,[2, 3, 5],[(2,2), (3,1), (5,2), (11,1)],[(2,1), (13,1), (127,1)]⟩ (.node ⟨3299,[2, 3, 5],[(2,1), (17,1), (97,1)],[(2,2), (3,1), (5,2), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3359,[2, 3, 5],[(2,1), (23,1), (73,1)],[(2,5), (3,1), (5,1), (7,1)]⟩ (.node ⟨3345,[2],[(2,4), (11,1), (19,1)],[(2,1), (7,1), (239,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨3433,[2, 3],[(2,3), (3,1), (11,1), (13,1)],[(2,1), (17,1), (101,1)]⟩ (.node ⟨3401,[2, 3, 5],[(2,3), (5,2), (17,1)],[(2,1), (3,5), (7,1)]⟩ (.node ⟨3394,[3, 5],[(3,2), (13,1), (29,1)],[(5,1), (7,1), (97,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3459,[2, 5],[(2,1), (7,1), (13,1), (19,1)],[(2,2), (5,1), (173,1)]⟩ .leaf .leaf))) (.node ⟨3541,[2, 3, 5],[(2,2), (3,1), (5,1), (59,1)],[(2,1), (7,1), (11,1), (23,1)]⟩ (.node ⟨3501,[2, 5],[(2,2), (5,3), (7,1)],[(2,1), (17,1), (103,1)]⟩ (.node ⟨3499,[2, 3, 5],[(2,1), (3,1), (11,1), (53,1)],[(2,2), (5,3), (7,1)]⟩ (.node ⟨3466,[3, 5],[(3,2), (5,1), (7,1), (11,1)],[(3467,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3508,[3],[(3,1), (7,1), (167,1)],[(11,2), (29,1)]⟩ .leaf .leaf)) (.node ⟨3571,[2, 3, 5],[(2,1), (3,1), (5,1), (7,1), (17,1)],[(2,2), (19,1), (47,1)]⟩ (.node ⟨3569,[2, 3, 5],[(2,4), (223,1)],[(2,1), (3,1), (5,1), (7,1), (17,1)]⟩ (.node ⟨3543,[2],[(2,1), (7,1), (11,1), (23,1)],[(2,3), (443,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3574,[3, 5],[(3,2), (397,1)],[(5,2), (11,1), (13,1)]⟩ .leaf .leaf)))) (.node ⟨3807,[2],[(2,1), (11,1), (173,1)],[(2,5), (7,1), (17,1)]⟩ (.node ⟨3662,[3],[(7,1), (523,1)],[(3,2), (11,1), (37,1)]⟩ (.node ⟨3639,[2, 5],[(2,1), (17,1), (107,1)],[(2,3), (5,1), (7,1), (13,1)]⟩ (.node ⟨3620,[3],[(7,1), (11,1), (47,1)],[(3,1), (17,1), (71,1)]⟩ (.node ⟨3611,[2, 3, 5],[(2,1), (5,1), (19,2)],[(2,2), (3,1), (7,1), (43,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3653,[2, 3],[(2,2), (11,1), (83,1)],[(2,1), (3,2), (7,1), (29,1)]⟩ (.node ⟨3641,[2, 3, 5],[(2,3), (5,1), (7,1), (13,1)],[(2,1), (3,1), (607,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨3719,[2, 3, 5],[(2,1), (11,1), (13,2)],[(2,3), (3,1), (5,1), (31,1)]⟩ (.node ⟨3706,[3, 5],[(3,1), (5,1), (13,1), (19,1)],[(11,1), (337,1)]⟩ (.node ⟨3704,[3, 5],[(7,1), (23,2)],[(3,1), (5,1), (13,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3730,[3, 7],[(3,1), (11,1), (113,1)],[(7,1), (13,1), (41,1)]⟩ .leaf .leaf))) (.node ⟨3884,[3, 5],[(11,1), (353,1)],[(3,1), (5,1), (7,1), (37,1)]⟩ (.node ⟨3849,[2, 5, 7],[(2,3), (13,1), (37,1)],[(2,1), (5,2), (7,1), (11,1)]⟩ (.node ⟨3821,[2, 3, 5],[(2,2), (5,1), (191,1)],[(2,1), (3,1), (7,2), (13,1)]⟩ (.node ⟨3809,[2, 3, 5],[(2,5), (7,1), (17,1)],[(2,1), (3,1), (5,1), (127,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3851,[2, 3, 5],[(2,1), (5,2), (7,1), (11,1)],[(2,2), (3,2), (107,1)]⟩ .leaf .leaf)) (.node ⟨3926,[3, 5],[(5,2), (157,1)],[(3,1), (7,1), (11,1), (17,1)]⟩ (.node ⟨3914,[3, 5],[(7,1), (13,1), (43,1)],[(3,3), (5,1), (29,1)]⟩ (.node ⟨3886,[3, 5],[(3,1), (5,1), (7,1), (37,1)],[(13,2), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨3928,[3],[(3,1), (7,1), (11,1), (17,1)],[(3929,1)]⟩ .leaf .leaf)))))))

private lemma certSub3_ok : certSub3.allOk = true := by decide +kernel

private def certSub4 : CertMap :=
  (.node ⟨5732,[3],[(11,1), (521,1)],[(3,2), (7,2), (13,1)]⟩ (.node ⟨4852,[3],[(3,2), (7,2), (11,1)],[(23,1), (211,1)]⟩ (.node ⟨4409,[2, 3, 5],[(2,3), (19,1), (29,1)],[(2,1), (3,2), (5,1), (7,2)]⟩ (.node ⟨4159,[2, 3, 5, 7],[(2,1), (3,3), (7,1), (11,1)],[(2,6), (5,1), (13,1)]⟩ (.node ⟨4031,[2, 3, 5],[(2,1), (5,1), (13,1), (31,1)],[(2,6), (3,2), (7,1)]⟩ (.node ⟨4003,[2, 3, 7],[(2,1), (3,1), (23,1), (29,1)],[(2,2), (7,1), (11,1), (13,1)]⟩ (.node ⟨3977,[2, 3],[(2,3), (7,1), (71,1)],[(2,1), (3,2), (13,1), (17,1)]⟩ (.node ⟨3970,[3],[(3,4), (7,2)],[(11,1), (19,2)]⟩ .leaf .leaf) .leaf) (.node ⟨4016,[3, 5],[(5,1), (11,1), (73,1)],[(3,1), (13,1), (103,1)]⟩ (.node ⟨4005,[2],[(2,2), (7,1), (11,1), (13,1)],[(2,1), (2003,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨4115,[2, 3],[(2,1), (11,2), (17,1)],[(2,2), (3,1), (7,3)]⟩ (.node ⟨4096,[3, 5],[(3,2), (5,1), (7,1), (13,1)],[(17,1), (241,1)]⟩ (.node ⟨4094,[3, 5],[(4093,1)],[(3,2), (5,1), (7,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨4124,[3, 5],[(7,1), (19,1), (31,1)],[(3,1), (5,3), (11,1)]⟩ .leaf .leaf))) (.node ⟨4291,[2, 3, 5],[(2,1), (3,1), (5,1), (11,1), (13,1)],[(2,2), (29,1), (37,1)]⟩ (.node ⟨4236,[5],[(5,1), (7,1), (11,2)],[(19,1), (223,1)]⟩ (.node ⟨4234,[3, 5],[(3,1), (17,1), (83,1)],[(5,1), (7,1), (11,2)]⟩ (.node ⟨4201,[2, 3, 5],[(2,3), (3,1), (5,2), (7,1)],[(2,1), (11,1), (191,1)]⟩ .leaf .leaf) .leaf) (.node ⟨4289,[2, 3, 5],[(2,6), (67,1)],[(2,1), (3,1), (5,1), (11,1), (13,1)]⟩ (.node ⟨4276,[3, 5],[(3,2), (5,2), (19,1)],[(7,1), (13,1), (47,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨4388,[3],[(41,1), (107,1)],[(3,1), (7,1), (11,1), (19,1)]⟩ (.node ⟨4346,[3, 5],[(5,1), (11,1), (79,1)],[(3,3), (7,1), (23,1)]⟩ (.node ⟨4341,[2, 5],[(2,2), (5,1), (7,1), (31,1)],[(2,1), (13,1), (167,1)]⟩ .leaf .leaf) .leaf) (.node ⟨4390,[3],[(3,1), (7,1), (11,1), (19,1)],[(4391,1)]⟩ .leaf .leaf)))) (.node ⟨4654,[3, 5],[(3,2), (11,1), (47,1)],[(5,1), (7,2), (19,1)]⟩ (.node ⟨4549,[2, 3, 5],[(2,2), (3,1), (379,1)],[(2,1), (5,2), (7,1), (13,1)]⟩ (.node ⟨4465,[2, 3],[(2,4), (3,2), (31,1)],[(2,1), (7,1), (11,1), (29,1)]⟩ (.node ⟨4432,[3, 7],[(3,1), (7,1), (211,1)],[(11,1), (13,1), (31,1)]⟩ (.node ⟨4421,[2, 3, 5],[(2,2), (5,1), (13,1), (17,1)],[(2,1), (3,1), (11,1), (67,1)]⟩ .leaf .leaf) .leaf) (.node ⟨4509,[2, 5],[(2,2), (7,2), (23,1)],[(2,1), (5,1), (11,1), (41,1)]⟩ (.node ⟨4486,[3, 5],[(3,1), (5,1), (13,1), (23,1)],[(7,1), (641,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨4619,[2, 3, 5],[(2,1), (2309,1)],[(2,2), (3,1), (5,1), (7,1), (11,1)]⟩ (.node ⟨4591,[2, 3, 5],[(2,1), (3,3), (5,1), (17,1)],[(2,4), (7,1), (41,1)]⟩ (.node ⟨4577,[2, 3],[(2,5), (11,1), (13,1)],[(2,1), (3,1), (7,1), (109,1)]⟩ .leaf .leaf) .leaf) (.node ⟨4621,[2, 3, 5],[(2,2), (3,1), (5,1), (7,1), (11,1)],[(2,1), (2311,1)]⟩ .leaf .leaf))) (.node ⟨4775,[2, 3],[(2,1), (7,1), (11,1), (31,1)],[(2,3), (3,1), (199,1)]⟩ (.node ⟨4731,[2, 5, 7],[(2,1), (5,1), (11,1), (43,1)],[(2,2), (7,1), (13,2)]⟩ (.node ⟨4691,[2, 3, 5],[(2,1), (5,1), (7,1), (67,1)],[(2,2), (3,1), (17,1), (23,1)]⟩ (.node ⟨4663,[2, 3],[(2,1), (3,2), (7,1), (37,1)],[(2,3), (11,1), (53,1)]⟩ .leaf .leaf) .leaf) (.node ⟨4759,[2, 3, 5],[(2,1), (3,1), (13,1), (61,1)],[(2,3), (5,1), (7,1), (17,1)]⟩ .leaf .leaf)) (.node ⟨4829,[2, 3, 5],[(2,2), (17,1), (71,1)],[(2,1), (3,1), (5,1), (7,1), (23,1)]⟩ (.node ⟨4808,[3, 7],[(11,1), (19,1), (23,1)],[(3,1), (7,1), (229,1)]⟩ (.node ⟨4789,[2, 3, 5],[(2,2), (3,2), (7,1), (19,1)],[(2,1), (5,1), (479,1)]⟩ .leaf .leaf) .leaf) (.node ⟨4850,[3],[(13,1), (373,1)],[(3,2), (7,2), (11,1)]⟩ .leaf .leaf))))) (.node ⟨5312,[3],[(47,1), (113,1)],[(3,1), (7,1), (11,1), (23,1)]⟩ (.node ⟨5074,[3, 5],[(3,1), (19,1), (89,1)],[(5,2), (7,1), (29,1)]⟩ (.node ⟨5004,[5],[(5003,1)],[(5,1), (7,1), (11,1), (13,1)]⟩ (.node ⟨4901,[2, 3, 5],[(2,2), (5,2), (7,2)],[(2,1), (3,1), (19,1), (43,1)]⟩ (.node ⟨4885,[2, 3],[(2,2), (3,1), (11,1), (37,1)],[(2,1), (7,1), (349,1)]⟩ (.node ⟨4861,[2, 3, 5],[(2,2), (3,5), (5,1)],[(2,1), (11,1), (13,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨4999,[2, 3, 5],[(2,1), (3,1), (7,2), (17,1)],[(2,3), (5,4)]⟩ (.node ⟨4929,[2, 5, 7],[(2,6), (7,1), (11,1)],[(2,1), (5,1), (17,1), (29,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨5048,[3],[(7,2), (103,1)],[(3,3), (11,1), (17,1)]⟩ (.node ⟨5039,[2, 3, 5],[(2,1), (11,1), (229,1)],[(2,4), (3,2), (5,1), (7,1)]⟩ (.node ⟨5006,[3, 5],[(5,1), (7,1), (11,1), (13,1)],[(3,1), (1669,1)]⟩ .leaf .leaf) .leaf) (.node ⟨5069,[2, 3, 5],[(2,2), (7,1), (181,1)],[(2,1), (3,1), (5,1), (13,2)]⟩ .leaf .leaf))) (.node ⟨5186,[3, 5, 7],[(5,1), (17,1), (61,1)],[(3,1), (7,1), (13,1), (19,1)]⟩ (.node ⟨5116,[3, 5, 7],[(3,1), (5,1), (11,1), (31,1)],[(7,1), (17,1), (43,1)]⟩ (.node ⟨5083,[2, 3],[(2,1), (3,1), (7,1), (11,2)],[(2,2), (31,1), (41,1)]⟩ (.node ⟨5081,[2, 3, 5],[(2,3), (5,1), (127,1)],[(2,1), (3,1), (7,1), (11,2)]⟩ .leaf .leaf) .leaf) (.node ⟨5149,[2, 3, 5],[(2,2), (3,2), (11,1), (13,1)],[(2,1), (5,2), (103,1)]⟩ .leaf .leaf)) (.node ⟨5279,[2, 3, 5, 7],[(2,1), (7,1), (13,1), (29,1)],[(2,5), (3,1), (5,1), (11,1)]⟩ (.node ⟨5251,[2, 3, 5],[(2,1), (3,1), (5,3), (7,1)],[(2,2), (13,1), (101,1)]⟩ (.node ⟨5237,[2, 3],[(2,2), (7,1), (11,1), (17,1)],[(2,1), (3,3), (97,1)]⟩ .leaf .leaf) .leaf) (.node ⟨5303,[2, 3],[(2,1), (11,1), (241,1)],[(2,3), (3,1), (13,1), (17,1)]⟩ .leaf .leaf)))) (.node ⟨5543,[2, 3],[(2,1), (17,1), (163,1)],[(2,3), (3,2), (7,1), (11,1)]⟩ (.node ⟨5433,[2, 7],[(2,3), (7,1), (97,1)],[(2,1), (11,1), (13,1), (19,1)]⟩ (.node ⟨5356,[3, 5],[(3,2), (5,1), (7,1), (17,1)],[(11,1), (487,1)]⟩ (.node ⟨5321,[2, 3, 5],[(2,3), (5,1), (7,1), (19,1)],[(2,1), (3,1), (887,1)]⟩ (.node ⟨5314,[3, 5],[(3,1), (7,1), (11,1), (23,1)],[(5,1), (1063,1)]⟩ .leaf .leaf) .leaf) (.node ⟨5424,[5, 7],[(11,1), (17,1), (29,1)],[(5,2), (7,1), (31,1)]⟩ (.node ⟨5389,[2, 3, 5],[(2,2), (3,1), (449,1)],[(2,1), (5,1), (7,2), (11,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨5501,[2, 3, 5],[(2,2), (5,3), (11,1)],[(2,1), (3,1), (7,1), (131,1)]⟩ (.node ⟨5461,[2, 3, 5],[(2,2), (3,1), (5,1), (7,1), (13,1)],[(2,1), (2731,1)]⟩ (.node ⟨5459,[2, 3, 5],[(2,1), (2729,1)],[(2,2), (3,1), (5,1), (7,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨5524,[3, 5],[(3,1), (7,1), (263,1)],[(5,2), (13,1), (17,1)]⟩ .leaf .leaf))) (.node ⟨5641,[2, 3, 5],[(2,3), (3,1), (5,1), (47,1)],[(2,1), (7,1), (13,1), (31,1)]⟩ (.node ⟨5587,[2, 3],[(2,1), (3,1), (7,2), (19,1)],[(2,2), (11,1), (127,1)]⟩ (.node ⟨5578,[3],[(3,1), (11,1), (13,2)],[(7,1), (797,1)]⟩ (.node ⟨5566,[3, 5],[(3,1), (5,1), (7,1), (53,1)],[(19,1), (293,1)]⟩ .leaf .leaf) .leaf) (.node ⟨5606,[3, 5],[(5,1), (19,1), (59,1)],[(3,2), (7,1), (89,1)]⟩ .leaf .leaf)) (.node ⟨5711,[2, 3, 5],[(2,1), (5,1), (571,1)],[(2,4), (3,1), (7,1), (17,1)]⟩ (.node ⟨5699,[2, 3, 5, 7],[(2,1), (7,1), (11,1), (37,1)],[(2,2), (3,1), (5,2), (19,1)]⟩ (.node ⟨5669,[2, 3, 5],[(2,2), (13,1), (109,1)],[(2,1), (3,4), (5,1), (7,1)]⟩ .leaf .leaf) .leaf) (.node ⟨5719,[2, 3, 5],[(2,1), (3,1), (953,1)],[(2,3), (5,1), (11,1), (13,1)]⟩ .leaf .leaf)))))) (.node ⟨6931,[2, 3, 5],[(2,1), (3,2), (5,1), (7,1), (11,1)],[(2,2), (1733,1)]⟩ (.node ⟨6371,[2, 3, 5],[(2,1), (5,1), (7,2), (13,1)],[(2,2), (3,3), (59,1)]⟩ (.node ⟨6007,[2, 3],[(2,1), (3,1), (7,1), (11,1), (13,1)],[(2,3), (751,1)]⟩ (.node ⟨5886,[5],[(5,1), (11,1), (107,1)],[(7,1), (29,2)]⟩ (.node ⟨5809,[2, 3, 5],[(2,4), (3,1), (11,2)],[(2,1), (5,1), (7,1), (83,1)]⟩ (.node ⟨5774,[3, 5],[(23,1), (251,1)],[(3,1), (5,2), (7,1), (11,1)]⟩ (.node ⟨5741,[2, 3, 5],[(2,2), (5,1), (7,1), (41,1)],[(2,1), (3,2), (11,1), (29,1)]⟩ .leaf .leaf) .leaf) (.node ⟨5881,[2, 3, 5],[(2,3), (3,1), (5,1), (7,2)],[(2,1), (17,1), (173,1)]⟩ (.node ⟨5864,[3, 5],[(11,1), (13,1), (41,1)],[(3,1), (5,1), (17,1), (23,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨5986,[3, 5],[(3,2), (5,1), (7,1), (19,1)],[(5987,1)]⟩ (.node ⟨5984,[3, 5],[(31,1), (193,1)],[(3,2), (5,1), (7,1), (19,1)]⟩ (.node ⟨5951,[2, 3, 5],[(2,1), (5,2), (7,1), (17,1)],[(2,6), (3,1), (31,1)]⟩ .leaf .leaf) .leaf) (.node ⟨6005,[2, 3, 7],[(2,2), (19,1), (79,1)],[(2,1), (3,1), (7,1), (11,1), (13,1)]⟩ .leaf .leaf))) (.node ⟨6189,[2, 5],[(2,2), (7,1), (13,1), (17,1)],[(2,1), (5,1), (619,1)]⟩ (.node ⟨6119,[2, 3, 5],[(2,1), (7,1), (19,1), (23,1)],[(2,3), (3,2), (5,1), (17,1)]⟩ (.node ⟨6049,[2, 3, 5],[(2,5), (3,3), (7,1)],[(2,1), (5,2), (11,2)]⟩ (.node ⟨6019,[2, 3, 5],[(2,1), (3,1), (17,1), (59,1)],[(2,2), (5,1), (7,1), (43,1)]⟩ .leaf .leaf) .leaf) (.node ⟨6161,[2, 3, 5, 7],[(2,4), (5,1), (7,1), (11,1)],[(2,1), (3,1), (13,1), (79,1)]⟩ .leaf .leaf)) (.node ⟨6291,[2, 5],[(2,1), (5,1), (17,1), (37,1)],[(2,2), (11,2), (13,1)]⟩ (.node ⟨6271,[2, 3, 5],[(2,1), (3,1), (5,1), (11,1), (19,1)],[(2,7), (7,2)]⟩ (.node ⟨6236,[3, 5],[(5,1), (29,1), (43,1)],[(3,4), (7,1), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨6364,[3, 5],[(3,2), (7,1), (101,1)],[(5,1), (19,1), (67,1)]⟩ .leaf .leaf)))) (.node ⟨6649,[2, 3, 5],[(2,3), (3,1), (277,1)],[(2,1), (5,2), (7,1), (19,1)]⟩ (.node ⟨6544,[3, 5],[(3,2), (727,1)],[(5,1), (7,1), (11,1), (17,1)]⟩ (.node ⟨6434,[3, 5],[(7,1), (919,1)],[(3,2), (5,1), (11,1), (13,1)]⟩ (.node ⟨6425,[2, 3],[(2,3), (11,1), (73,1)],[(2,1), (3,3), (7,1), (17,1)]⟩ (.node ⟨6404,[3, 5],[(19,1), (337,1)],[(3,1), (5,1), (7,1), (61,1)]⟩ .leaf .leaf) .leaf) (.node ⟨6511,[2, 3, 5],[(2,1), (3,1), (5,1), (7,1), (31,1)],[(2,4), (11,1), (37,1)]⟩ (.node ⟨6469,[2, 3, 5],[(2,2), (3,1), (7,2), (11,1)],[(2,1), (5,1), (647,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨6579,[2, 5, 7],[(2,1), (11,1), (13,1), (23,1)],[(2,2), (5,1), (7,1), (47,1)]⟩ (.node ⟨6551,[2, 3, 5],[(2,1), (5,2), (131,1)],[(2,3), (3,2), (7,1), (13,1)]⟩ (.node ⟨6546,[5],[(5,1), (7,1), (11,1), (17,1)],[(6547,1)]⟩ .leaf .leaf) .leaf) (.node ⟨6623,[2, 3],[(2,1), (7,1), (11,1), (43,1)],[(2,5), (3,2), (23,1)]⟩ .leaf .leaf))) (.node ⟨6819,[2, 5],[(2,1), (7,1), (487,1)],[(2,2), (5,1), (11,1), (31,1)]⟩ (.node ⟨6733,[2, 3, 7],[(2,2), (3,2), (11,1), (17,1)],[(2,1), (7,1), (13,1), (37,1)]⟩ (.node ⟨6709,[2, 3, 5],[(2,2), (3,1), (13,1), (43,1)],[(2,1), (5,1), (11,1), (61,1)]⟩ (.node ⟨6665,[2, 3],[(2,3), (7,2), (17,1)],[(2,1), (3,1), (11,1), (101,1)]⟩ .leaf .leaf) .leaf) (.node ⟨6761,[2, 3, 5],[(2,3), (5,1), (13,2)],[(2,1), (3,1), (7,2), (23,1)]⟩ .leaf .leaf)) (.node ⟨6901,[2, 3, 5],[(2,2), (3,1), (5,2), (23,1)],[(2,1), (7,1), (17,1), (29,1)]⟩ (.node ⟨6896,[3, 5],[(5,1), (7,1), (197,1)],[(3,1), (11,2), (19,1)]⟩ (.node ⟨6889,[2, 3, 5],[(2,3), (3,1), (7,1), (41,1)],[(2,1), (5,1), (13,1), (53,1)]⟩ .leaf .leaf) .leaf) (.node ⟨6929,[2, 3, 5],[(2,4), (433,1)],[(2,1), (3,2), (5,1), (7,1), (11,1)]⟩ .leaf .leaf))))) (.node ⟨7547,[2, 3],[(2,1), (7,3), (11,1)],[(2,2), (3,1), (17,1), (37,1)]⟩ (.node ⟨7281,[2, 5],[(2,4), (5,1), (7,1), (13,1)],[(2,1), (11,1), (331,1)]⟩ (.node ⟨7099,[2, 3, 5],[(2,1), (3,1), (7,1), (13,2)],[(2,2), (5,2), (71,1)]⟩ (.node ⟨7019,[2, 3, 5],[(2,1), (11,2), (29,1)],[(2,2), (3,3), (5,1), (13,1)]⟩ (.node ⟨7006,[3, 5],[(3,1), (5,1), (467,1)],[(7,2), (11,1), (13,1)]⟩ (.node ⟨6971,[2, 3, 5],[(2,1), (5,1), (17,1), (41,1)],[(2,2), (3,1), (7,1), (83,1)]⟩ .leaf .leaf) .leaf) (.node ⟨7085,[2, 3],[(2,2), (7,1), (11,1), (23,1)],[(2,1), (3,1), (1181,1)]⟩ (.node ⟨7071,[2, 5],[(2,1), (5,1), (7,1), (101,1)],[(2,5), (13,1), (17,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨7151,[2, 3, 5],[(2,1), (5,2), (11,1), (13,1)],[(2,4), (3,1), (149,1)]⟩ (.node ⟨7141,[2, 3, 5],[(2,2), (3,1), (5,1), (7,1), (17,1)],[(2,1), (3571,1)]⟩ (.node ⟨7139,[2, 3, 5],[(2,1), (43,1), (83,1)],[(2,2), (3,1), (5,1), (7,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨7279,[2, 3, 5],[(2,1), (3,1), (1213,1)],[(2,4), (5,1), (7,1), (13,1)]⟩ .leaf .leaf))) (.node ⟨7349,[2, 3, 5],[(2,2), (11,1), (167,1)],[(2,1), (3,1), (5,2), (7,2)]⟩ (.node ⟨7314,[5],[(71,1), (103,1)],[(5,1), (7,1), (11,1), (19,1)]⟩ (.node ⟨7309,[2, 3, 5],[(2,2), (3,2), (7,1), (29,1)],[(2,1), (5,1), (17,1), (43,1)]⟩ (.node ⟨7294,[3, 5],[(3,1), (11,1), (13,1), (17,1)],[(5,1), (1459,1)]⟩ .leaf .leaf) .leaf) (.node ⟨7316,[3, 5],[(5,1), (7,1), (11,1), (19,1)],[(3,3), (271,1)]⟩ .leaf .leaf)) (.node ⟨7435,[2, 3],[(2,1), (3,2), (7,1), (59,1)],[(2,2), (11,1), (13,2)]⟩ (.node ⟨7391,[2, 3, 5],[(2,1), (5,1), (739,1)],[(2,5), (3,1), (7,1), (11,1)]⟩ (.node ⟨7379,[2, 3, 5],[(2,1), (7,1), (17,1), (31,1)],[(2,2), (3,2), (5,1), (41,1)]⟩ .leaf .leaf) .leaf) (.node ⟨7489,[2, 3, 5],[(2,6), (3,2), (13,1)],[(2,1), (5,1), (7,1), (107,1)]⟩ .leaf .leaf)))) (.node ⟨7853,[2, 3, 7],[(2,2), (13,1), (151,1)],[(2,1), (3,1), (7,1), (11,1), (17,1)]⟩ (.node ⟨7721,[2, 3, 5],[(2,3), (5,1), (193,1)],[(2,1), (3,3), (11,1), (13,1)]⟩ (.node ⟨7657,[2, 3],[(2,3), (3,1), (11,1), (29,1)],[(2,1), (7,1), (547,1)]⟩ (.node ⟨7591,[2, 3, 5],[(2,1), (3,1), (5,1), (11,1), (23,1)],[(2,3), (13,1), (73,1)]⟩ (.node ⟨7589,[2, 3, 5],[(2,2), (7,1), (271,1)],[(2,1), (3,1), (5,1), (11,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨7699,[2, 3, 5],[(2,1), (3,1), (1283,1)],[(2,2), (5,2), (7,1), (11,1)]⟩ (.node ⟨7666,[3, 5, 7],[(3,1), (5,1), (7,1), (73,1)],[(11,1), (17,1), (41,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨7799,[2, 3, 5],[(2,1), (7,1), (557,1)],[(2,3), (3,1), (5,2), (13,1)]⟩ (.node ⟨7736,[3, 5],[(5,1), (7,1), (13,1), (17,1)],[(3,1), (2579,1)]⟩ (.node ⟨7734,[5, 7],[(11,1), (19,1), (37,1)],[(5,1), (7,1), (13,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨7811,[2, 3, 5],[(2,1), (5,1), (11,1), (71,1)],[(2,2), (3,2), (7,1), (31,1)]⟩ .leaf .leaf))) (.node ⟨8051,[2, 3, 5],[(2,1), (5,2), (7,1), (23,1)],[(2,2), (3,1), (11,1), (61,1)]⟩ (.node ⟨7981,[2, 3, 5],[(2,2), (3,1), (5,1), (7,1), (19,1)],[(2,1), (13,1), (307,1)]⟩ (.node ⟨7974,[5, 7],[(7,1), (17,1), (67,1)],[(5,2), (11,1), (29,1)]⟩ (.node ⟨7855,[2, 3],[(2,1), (3,1), (7,1), (11,1), (17,1)],[(2,4), (491,1)]⟩ .leaf .leaf) .leaf) (.node ⟨8009,[2, 3, 5, 7],[(2,3), (7,1), (11,1), (13,1)],[(2,1), (3,2), (5,1), (89,1)]⟩ .leaf .leaf)) (.node ⟨8189,[2, 3, 5],[(2,2), (23,1), (89,1)],[(2,1), (3,2), (5,1), (7,1), (13,1)]⟩ (.node ⟨8161,[2, 3, 5],[(2,5), (3,1), (5,1), (17,1)],[(2,1), (7,1), (11,1), (53,1)]⟩ (.node ⟨8119,[2, 3, 5],[(2,1), (3,2), (11,1), (41,1)],[(2,3), (5,1), (7,1), (29,1)]⟩ .leaf .leaf) .leaf) (.node ⟨8191,[2, 3, 5],[(2,1), (3,2), (5,1), (7,1), (13,1)],[(2,13)]⟩ .leaf .leaf)))))))

private lemma certSub4_ok : certSub4.allOk = true := by decide +kernel

private def certSub5 : CertMap :=
  (.node ⟨12559,[2, 3, 5],[(2,1), (3,1), (7,1), (13,1), (23,1)],[(2,4), (5,1), (157,1)]⟩ (.node ⟨10165,[2, 3, 7],[(2,2), (3,1), (7,1), (11,2)],[(2,1), (13,1), (17,1), (23,1)]⟩ (.node ⟨9206,[3, 5],[(5,1), (7,1), (263,1)],[(3,3), (11,1), (31,1)]⟩ (.node ⟨8777,[2, 3],[(2,3), (1097,1)],[(2,1), (3,1), (7,1), (11,1), (19,1)]⟩ (.node ⟨8469,[2, 5],[(2,2), (29,1), (73,1)],[(2,1), (5,1), (7,1), (11,2)]⟩ (.node ⟨8394,[5],[(7,1), (11,1), (109,1)],[(5,1), (23,1), (73,1)]⟩ (.node ⟨8371,[2, 3, 5],[(2,1), (3,3), (5,1), (31,1)],[(2,2), (7,1), (13,1), (23,1)]⟩ (.node ⟨8359,[2, 3, 5],[(2,1), (3,1), (7,1), (199,1)],[(2,3), (5,1), (11,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨8436,[5, 7],[(5,1), (7,1), (241,1)],[(11,1), (13,1), (59,1)]⟩ (.node ⟨8399,[2, 3, 5, 7],[(2,1), (13,1), (17,1), (19,1)],[(2,4), (3,1), (5,2), (7,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨8581,[2, 3, 5],[(2,2), (3,1), (5,1), (11,1), (13,1)],[(2,1), (7,1), (613,1)]⟩ (.node ⟨8546,[3, 5],[(5,1), (1709,1)],[(3,1), (7,1), (11,1), (37,1)]⟩ (.node ⟨8513,[2, 3],[(2,6), (7,1), (19,1)],[(2,1), (3,2), (11,1), (43,1)]⟩ .leaf .leaf) .leaf) (.node ⟨8735,[2, 3],[(2,1), (11,1), (397,1)],[(2,5), (3,1), (7,1), (13,1)]⟩ .leaf .leaf))) (.node ⟨8933,[2, 3],[(2,2), (7,1), (11,1), (29,1)],[(2,1), (3,1), (1489,1)]⟩ (.node ⟨8856,[5, 7],[(5,1), (7,1), (11,1), (23,1)],[(17,1), (521,1)]⟩ (.node ⟨8854,[3, 5, 7],[(3,1), (13,1), (227,1)],[(5,1), (7,1), (11,1), (23,1)]⟩ (.node ⟨8779,[2, 3, 5],[(2,1), (3,1), (7,1), (11,1), (19,1)],[(2,2), (5,1), (439,1)]⟩ .leaf .leaf) .leaf) (.node ⟨8931,[2, 5, 7],[(2,1), (5,1), (19,1), (47,1)],[(2,2), (7,1), (11,1), (29,1)]⟩ (.node ⟨8891,[2, 3, 5],[(2,1), (5,1), (7,1), (127,1)],[(2,2), (3,2), (13,1), (19,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨9164,[3, 5, 7],[(7,2), (11,1), (17,1)],[(3,1), (5,1), (13,1), (47,1)]⟩ (.node ⟨9043,[2, 3, 7],[(2,1), (3,1), (11,1), (137,1)],[(2,2), (7,1), (17,1), (19,1)]⟩ (.node ⟨8975,[2, 3],[(2,1), (7,1), (641,1)],[(2,4), (3,1), (11,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨9197,[2, 3],[(2,2), (11,2), (19,1)],[(2,1), (3,2), (7,1), (73,1)]⟩ .leaf .leaf)))) (.node ⟨9659,[2, 3, 5],[(2,1), (11,1), (439,1)],[(2,2), (3,1), (5,1), (7,1), (23,1)]⟩ (.node ⟨9395,[2, 3],[(2,1), (7,1), (11,1), (61,1)],[(2,2), (3,4), (29,1)]⟩ (.node ⟨9283,[2, 3, 7],[(2,1), (3,1), (7,1), (13,1), (17,1)],[(2,2), (11,1), (211,1)]⟩ (.node ⟨9281,[2, 3, 5],[(2,6), (5,1), (29,1)],[(2,1), (3,1), (7,1), (13,1), (17,1)]⟩ (.node ⟨9239,[2, 3, 5],[(2,1), (31,1), (149,1)],[(2,3), (3,1), (5,1), (7,1), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨9351,[2, 5],[(2,1), (5,2), (11,1), (17,1)],[(2,3), (7,1), (167,1)]⟩ (.node ⟨9316,[3, 5],[(3,4), (5,1), (23,1)],[(7,1), (11,3)]⟩ .leaf .leaf) .leaf)) (.node ⟨9547,[2, 3],[(2,1), (3,1), (37,1), (43,1)],[(2,2), (7,1), (11,1), (31,1)]⟩ (.node ⟨9521,[2, 3, 5],[(2,4), (5,1), (7,1), (17,1)],[(2,1), (3,2), (23,2)]⟩ (.node ⟨9437,[2, 3],[(2,2), (7,1), (337,1)],[(2,1), (3,1), (11,2), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨9549,[2, 5],[(2,2), (7,1), (11,1), (31,1)],[(2,1), (5,2), (191,1)]⟩ .leaf .leaf))) (.node ⟨9946,[3, 5],[(3,2), (5,1), (13,1), (17,1)],[(7,3), (29,1)]⟩ (.node ⟨9745,[2, 3],[(2,4), (3,1), (7,1), (29,1)],[(2,1), (11,1), (443,1)]⟩ (.node ⟨9736,[3, 5, 7],[(3,1), (5,1), (11,1), (59,1)],[(7,1), (13,1), (107,1)]⟩ (.node ⟨9689,[2, 3, 5],[(2,3), (7,1), (173,1)],[(2,1), (3,1), (5,1), (17,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨9857,[2, 3],[(2,7), (7,1), (11,1)],[(2,1), (3,1), (31,1), (53,1)]⟩ .leaf .leaf)) (.node ⟨10011,[2, 5],[(2,1), (5,1), (7,1), (11,1), (13,1)],[(2,2), (2503,1)]⟩ (.node ⟨10009,[2, 3, 5],[(2,3), (3,2), (139,1)],[(2,1), (5,1), (7,1), (11,1), (13,1)]⟩ (.node ⟨9976,[3, 5],[(3,1), (5,2), (7,1), (19,1)],[(11,1), (907,1)]⟩ .leaf .leaf) .leaf) (.node ⟨10121,[2, 3, 5],[(2,3), (5,1), (11,1), (23,1)],[(2,1), (3,1), (7,1), (241,1)]⟩ .leaf .leaf))))) (.node ⟨11439,[2, 5, 7],[(2,1), (7,1), (19,1), (43,1)],[(2,4), (5,1), (11,1), (13,1)]⟩ (.node ⟨10726,[3, 5],[(3,1), (5,2), (11,1), (13,1)],[(17,1), (631,1)]⟩ (.node ⟨10471,[2, 3, 5],[(2,1), (3,1), (5,1), (349,1)],[(2,3), (7,1), (11,1), (17,1)]⟩ (.node ⟨10361,[2, 3, 5],[(2,3), (5,1), (7,1), (37,1)],[(2,1), (3,1), (11,1), (157,1)]⟩ (.node ⟨10284,[5, 7],[(7,1), (13,1), (113,1)],[(5,1), (11,2), (17,1)]⟩ (.node ⟨10207,[2, 3],[(2,1), (3,6), (7,1)],[(2,5), (11,1), (29,1)]⟩ .leaf .leaf) .leaf) (.node ⟨10396,[3, 5],[(3,3), (5,1), (7,1), (11,1)],[(37,1), (281,1)]⟩ (.node ⟨10394,[3, 5],[(19,1), (547,1)],[(3,3), (5,1), (7,1), (11,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨10627,[2, 3],[(2,1), (3,1), (7,1), (11,1), (23,1)],[(2,2), (2657,1)]⟩ (.node ⟨10625,[2, 3],[(2,7), (83,1)],[(2,1), (3,1), (7,1), (11,1), (23,1)]⟩ (.node ⟨10583,[2, 3, 7],[(2,1), (11,1), (13,1), (37,1)],[(2,3), (3,3), (7,2)]⟩ .leaf .leaf) .leaf) (.node ⟨10711,[2, 3, 5],[(2,1), (3,2), (5,1), (7,1), (17,1)],[(2,3), (13,1), (103,1)]⟩ .leaf .leaf))) (.node ⟨11131,[2, 3, 5],[(2,1), (3,1), (5,1), (7,1), (53,1)],[(2,2), (11,2), (23,1)]⟩ (.node ⟨10949,[2, 3, 5],[(2,2), (7,1), (17,1), (23,1)],[(2,1), (3,1), (5,2), (73,1)]⟩ (.node ⟨10856,[3, 5, 7],[(5,1), (13,1), (167,1)],[(3,1), (7,1), (11,1), (47,1)]⟩ (.node ⟨10779,[2, 5],[(2,1), (17,1), (317,1)],[(2,2), (5,1), (7,2), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨11087,[2, 3],[(2,1), (23,1), (241,1)],[(2,4), (3,2), (7,1), (11,1)]⟩ .leaf .leaf)) (.node ⟨11374,[3, 5],[(3,1), (17,1), (223,1)],[(5,3), (7,1), (13,1)]⟩ (.node ⟨11311,[2, 3, 5],[(2,1), (3,1), (5,1), (13,1), (29,1)],[(2,4), (7,1), (101,1)]⟩ (.node ⟨11285,[2, 3, 7],[(2,2), (7,1), (13,1), (31,1)],[(2,1), (3,3), (11,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨11395,[2, 3],[(2,1), (3,3), (211,1)],[(2,2), (7,1), (11,1), (37,1)]⟩ .leaf .leaf)))) (.node ⟨11936,[3, 5],[(5,1), (7,1), (11,1), (31,1)],[(3,1), (23,1), (173,1)]⟩ (.node ⟨11661,[2, 5],[(2,2), (5,1), (11,1), (53,1)],[(2,1), (7,3), (17,1)]⟩ (.node ⟨11584,[3, 5],[(3,4), (11,1), (13,1)],[(5,1), (7,1), (331,1)]⟩ (.node ⟨11551,[2, 3, 5],[(2,1), (3,1), (5,2), (7,1), (11,1)],[(2,5), (19,2)]⟩ (.node ⟨11474,[3, 5],[(7,1), (11,1), (149,1)],[(3,3), (5,2), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨11626,[3, 5],[(3,1), (5,3), (31,1)],[(7,1), (11,1), (151,1)]⟩ (.node ⟨11591,[2, 3, 5],[(2,1), (5,1), (19,1), (61,1)],[(2,3), (3,2), (7,1), (23,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨11831,[2, 3, 5],[(2,1), (5,1), (7,1), (13,2)],[(2,3), (3,1), (17,1), (29,1)]⟩ (.node ⟨11731,[2, 3, 5],[(2,1), (3,1), (5,1), (17,1), (23,1)],[(2,2), (7,1), (419,1)]⟩ (.node ⟨11714,[3, 5],[(13,1), (17,1), (53,1)],[(3,1), (5,1), (11,1), (71,1)]⟩ .leaf .leaf) .leaf) (.node ⟨11901,[2, 5],[(2,2), (5,2), (7,1), (17,1)],[(2,1), (11,1), (541,1)]⟩ .leaf .leaf))) (.node ⟨12244,[3, 5],[(3,1), (7,1), (11,1), (53,1)],[(5,1), (31,1), (79,1)]⟩ (.node ⟨12154,[3, 5],[(3,1), (4051,1)],[(5,1), (11,1), (13,1), (17,1)]⟩ (.node ⟨12011,[2, 3, 5],[(2,1), (5,1), (1201,1)],[(2,2), (3,1), (7,1), (11,1), (13,1)]⟩ (.node ⟨11969,[2, 3, 5, 7],[(2,6), (11,1), (17,1)],[(2,1), (3,2), (5,1), (7,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨12209,[2, 3, 5],[(2,4), (7,1), (109,1)],[(2,1), (3,1), (5,1), (11,1), (37,1)]⟩ .leaf .leaf)) (.node ⟨12431,[2, 3, 5],[(2,1), (5,1), (11,1), (113,1)],[(2,4), (3,1), (7,1), (37,1)]⟩ (.node ⟨12349,[2, 3, 5],[(2,2), (3,2), (7,3)],[(2,1), (5,2), (13,1), (19,1)]⟩ (.node ⟨12286,[3, 5],[(3,3), (5,1), (7,1), (13,1)],[(11,1), (1117,1)]⟩ .leaf .leaf) .leaf) (.node ⟨12494,[3, 5],[(13,1), (31,2)],[(3,1), (5,1), (7,2), (17,1)]⟩ .leaf .leaf)))))) (.node ⟨16094,[3, 5, 7],[(7,1), (11,2), (19,1)],[(3,1), (5,1), (29,1), (37,1)]⟩ (.node ⟨14321,[2, 3, 5],[(2,4), (5,1), (179,1)],[(2,1), (3,1), (7,1), (11,1), (31,1)]⟩ (.node ⟨13441,[2, 3, 5, 7],[(2,7), (3,1), (5,1), (7,1)],[(2,1), (11,1), (13,1), (47,1)]⟩ (.node ⟨13166,[3, 5],[(5,1), (2633,1)],[(3,2), (7,1), (11,1), (19,1)]⟩ (.node ⟨12881,[2, 3, 5],[(2,4), (5,1), (7,1), (23,1)],[(2,1), (3,1), (19,1), (113,1)]⟩ (.node ⟨12739,[2, 3, 5],[(2,1), (3,1), (11,1), (193,1)],[(2,2), (5,1), (7,2), (13,1)]⟩ (.node ⟨12596,[3, 5],[(5,1), (11,1), (229,1)],[(3,1), (13,1), (17,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨13091,[2, 3, 5],[(2,1), (5,1), (7,1), (11,1), (17,1)],[(2,2), (3,1), (1091,1)]⟩ (.node ⟨13089,[2, 5],[(2,5), (409,1)],[(2,1), (5,1), (7,1), (11,1), (17,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨13364,[3, 5],[(7,1), (23,1), (83,1)],[(3,5), (5,1), (11,1)]⟩ (.node ⟨13259,[2, 3, 5],[(2,1), (7,1), (947,1)],[(2,2), (3,1), (5,1), (13,1), (17,1)]⟩ (.node ⟨13201,[2, 3, 5],[(2,4), (3,1), (5,2), (11,1)],[(2,1), (7,1), (23,1), (41,1)]⟩ .leaf .leaf) .leaf) (.node ⟨13399,[2, 3, 5],[(2,1), (3,1), (7,1), (11,1), (29,1)],[(2,3), (5,2), (67,1)]⟩ .leaf .leaf))) (.node ⟨14041,[2, 3, 5],[(2,3), (3,3), (5,1), (13,1)],[(2,1), (7,1), (17,1), (59,1)]⟩ (.node ⟨13861,[2, 3, 5],[(2,2), (3,2), (5,1), (7,1), (11,1)],[(2,1), (29,1), (239,1)]⟩ (.node ⟨13859,[2, 3, 5, 7],[(2,1), (13,2), (41,1)],[(2,2), (3,2), (5,1), (7,1), (11,1)]⟩ (.node ⟨13586,[3, 5, 7],[(5,1), (11,1), (13,1), (19,1)],[(3,1), (7,1), (647,1)]⟩ .leaf .leaf) .leaf) (.node ⟨14026,[3, 5],[(3,1), (5,2), (11,1), (17,1)],[(13,2), (83,1)]⟩ (.node ⟨13924,[3, 5],[(3,2), (7,1), (13,1), (17,1)],[(5,2), (557,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨14246,[3, 5],[(5,1), (7,1), (11,1), (37,1)],[(3,2), (1583,1)]⟩ (.node ⟨14211,[2, 5, 7],[(2,1), (5,1), (7,2), (29,1)],[(2,2), (11,1), (17,1), (19,1)]⟩ (.node ⟨14169,[2, 5, 7],[(2,3), (7,1), (11,1), (23,1)],[(2,1), (5,1), (13,1), (109,1)]⟩ .leaf .leaf) .leaf) (.node ⟨14279,[2, 3, 5],[(2,1), (11,2), (59,1)],[(2,3), (3,1), (5,1), (7,1), (17,1)]⟩ .leaf .leaf)))) (.node ⟨15289,[2, 3, 5],[(2,3), (3,1), (7,2), (13,1)],[(2,1), (5,1), (11,1), (139,1)]⟩ (.node ⟨14806,[3, 5],[(3,2), (5,1), (7,1), (47,1)],[(13,1), (17,1), (67,1)]⟩ (.node ⟨14629,[2, 3, 5, 7],[(2,2), (3,1), (23,1), (53,1)],[(2,1), (5,1), (7,1), (11,1), (19,1)]⟩ (.node ⟨14587,[2, 3, 7],[(2,1), (3,1), (11,1), (13,1), (17,1)],[(2,2), (7,1), (521,1)]⟩ (.node ⟨14519,[2, 3, 5],[(2,1), (7,1), (17,1), (61,1)],[(2,3), (3,1), (5,1), (11,2)]⟩ .leaf .leaf) .leaf) (.node ⟨14741,[2, 3, 5, 7],[(2,2), (5,1), (11,1), (67,1)],[(2,1), (3,4), (7,1), (13,1)]⟩ (.node ⟨14631,[2, 5, 7],[(2,1), (5,1), (7,1), (11,1), (19,1)],[(2,3), (31,1), (59,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨15049,[2, 3, 5],[(2,3), (3,2), (11,1), (19,1)],[(2,1), (5,2), (7,1), (43,1)]⟩ (.node ⟨15016,[3, 5],[(3,1), (5,1), (7,1), (11,1), (13,1)],[(15017,1)]⟩ (.node ⟨15014,[3, 5],[(15013,1)],[(3,1), (5,1), (7,1), (11,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨15146,[3, 5],[(5,1), (13,1), (233,1)],[(3,4), (11,1), (17,1)]⟩ .leaf .leaf))) (.node ⟨15709,[2, 3, 5],[(2,2), (3,1), (7,1), (11,1), (17,1)],[(2,1), (5,1), (1571,1)]⟩ (.node ⟨15469,[2, 3, 5],[(2,2), (3,1), (1289,1)],[(2,1), (5,1), (7,1), (13,1), (17,1)]⟩ (.node ⟨15434,[3, 5],[(11,1), (23,1), (61,1)],[(3,2), (5,1), (7,3)]⟩ (.node ⟨15401,[2, 3, 5],[(2,3), (5,2), (7,1), (11,1)],[(2,1), (3,1), (17,1), (151,1)]⟩ .leaf .leaf) .leaf) (.node ⟨15674,[3, 5],[(7,1), (2239,1)],[(3,1), (5,2), (11,1), (19,1)]⟩ .leaf .leaf)) (.node ⟨16015,[2, 3, 7],[(2,1), (3,1), (17,1), (157,1)],[(2,4), (7,1), (11,1), (13,1)]⟩ (.node ⟨15896,[3, 5],[(5,1), (11,1), (17,2)],[(3,1), (7,1), (757,1)]⟩ (.node ⟨15861,[2, 5, 7],[(2,2), (5,1), (13,1), (61,1)],[(2,1), (7,1), (11,1), (103,1)]⟩ .leaf .leaf) .leaf) (.node ⟨16059,[2, 5],[(2,1), (7,1), (31,1), (37,1)],[(2,2), (5,1), (11,1), (73,1)]⟩ .leaf .leaf))))) (.node ⟨17821,[2, 3, 5],[(2,2), (3,4), (5,1), (11,1)],[(2,1), (7,1), (19,1), (67,1)]⟩ (.node ⟨17051,[2, 3, 5],[(2,1), (5,2), (11,1), (31,1)],[(2,2), (3,1), (7,2), (29,1)]⟩ (.node ⟨16589,[2, 3, 5, 7],[(2,2), (11,1), (13,1), (29,1)],[(2,1), (3,1), (5,1), (7,1), (79,1)]⟩ (.node ⟨16281,[2, 5],[(2,3), (5,1), (11,1), (37,1)],[(2,1), (7,1), (1163,1)]⟩ (.node ⟨16246,[3, 5],[(3,2), (5,1), (19,2)],[(7,1), (11,1), (211,1)]⟩ (.node ⟨16171,[2, 3, 5],[(2,1), (3,1), (5,1), (7,2), (11,1)],[(2,2), (13,1), (311,1)]⟩ .leaf .leaf) .leaf) (.node ⟨16576,[3, 5],[(3,1), (5,2), (13,1), (17,1)],[(11,2), (137,1)]⟩ (.node ⟨16444,[3, 5, 7],[(3,4), (7,1), (29,1)],[(5,1), (11,1), (13,1), (23,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨17016,[5, 7],[(5,1), (41,1), (83,1)],[(7,1), (11,1), (13,1), (17,1)]⟩ (.node ⟨16906,[3, 5, 7],[(3,1), (5,1), (7,2), (23,1)],[(11,1), (29,1), (53,1)]⟩ (.node ⟨16829,[2, 3, 5],[(2,2), (7,1), (601,1)],[(2,1), (3,2), (5,1), (11,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨17018,[3, 7],[(7,1), (11,1), (13,1), (17,1)],[(3,2), (31,1), (61,1)]⟩ .leaf .leaf))) (.node ⟨17401,[2, 3, 5],[(2,3), (3,1), (5,2), (29,1)],[(2,1), (7,1), (11,1), (113,1)]⟩ (.node ⟨17324,[3, 5],[(17,1), (1019,1)],[(3,2), (5,2), (7,1), (11,1)]⟩ (.node ⟨17291,[2, 3, 5, 7],[(2,1), (5,1), (7,1), (13,1), (19,1)],[(2,2), (3,1), (11,1), (131,1)]⟩ (.node ⟨17249,[2, 3, 5],[(2,5), (7,2), (11,1)],[(2,1), (3,1), (5,3), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨17359,[2, 3, 5],[(2,1), (3,1), (11,1), (263,1)],[(2,4), (5,1), (7,1), (31,1)]⟩ .leaf .leaf)) (.node ⟨17711,[2, 3, 5],[(2,1), (5,1), (7,1), (11,1), (23,1)],[(2,4), (3,3), (41,1)]⟩ (.node ⟨17709,[2, 5, 7],[(2,2), (19,1), (233,1)],[(2,1), (5,1), (7,1), (11,1), (23,1)]⟩ (.node ⟨17681,[2, 3, 5],[(2,4), (5,1), (13,1), (17,1)],[(2,1), (3,1), (7,1), (421,1)]⟩ .leaf .leaf) .leaf) (.node ⟨17744,[3, 5],[(11,1), (1613,1)],[(3,1), (5,1), (7,1), (13,2)]⟩ .leaf .leaf)))) (.node ⟨18976,[3, 5],[(3,1), (5,2), (11,1), (23,1)],[(7,1), (2711,1)]⟩ (.node ⟨18446,[3, 5, 7],[(5,1), (7,1), (17,1), (31,1)],[(3,1), (11,1), (13,1), (43,1)]⟩ (.node ⟨18129,[2, 5],[(2,4), (11,1), (103,1)],[(2,1), (5,1), (7,2), (37,1)]⟩ (.node ⟨18094,[3, 5],[(3,1), (37,1), (163,1)],[(5,1), (7,1), (11,1), (47,1)]⟩ (.node ⟨18019,[2, 3, 5, 7],[(2,1), (3,2), (7,1), (11,1), (13,1)],[(2,2), (5,1), (17,1), (53,1)]⟩ .leaf .leaf) .leaf) (.node ⟨18206,[3, 5],[(5,1), (11,1), (331,1)],[(3,2), (7,1), (17,2)]⟩ (.node ⟨18171,[2, 5],[(2,1), (5,1), (23,1), (79,1)],[(2,2), (7,1), (11,1), (59,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨18754,[3, 5, 7],[(3,1), (7,1), (19,1), (47,1)],[(5,1), (11,2), (31,1)]⟩ (.node ⟨18591,[2, 5],[(2,1), (5,1), (11,1), (13,2)],[(2,5), (7,1), (83,1)]⟩ (.node ⟨18514,[3, 5, 7],[(3,2), (11,2), (17,1)],[(5,1), (7,1), (23,2)]⟩ .leaf .leaf) .leaf) (.node ⟨18866,[3, 5],[(5,1), (7,3), (11,1)],[(3,1), (19,1), (331,1)]⟩ .leaf .leaf))) (.node ⟨19634,[3, 5],[(29,1), (677,1)],[(3,1), (5,1), (7,1), (11,1), (17,1)]⟩ (.node ⟨19174,[3, 5, 7],[(3,1), (7,1), (11,1), (83,1)],[(5,2), (13,1), (59,1)]⟩ (.node ⟨19139,[2, 3, 5],[(2,1), (7,1), (1367,1)],[(2,2), (3,1), (5,1), (11,1), (29,1)]⟩ (.node ⟨19109,[2, 3, 5],[(2,2), (17,1), (281,1)],[(2,1), (3,1), (5,1), (7,2), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨19447,[2, 3, 7],[(2,1), (3,1), (7,1), (463,1)],[(2,3), (11,1), (13,1), (17,1)]⟩ .leaf .leaf)) (.node ⟨20021,[2, 3, 5, 7],[(2,2), (5,1), (7,1), (11,1), (13,1)],[(2,1), (3,1), (47,1), (71,1)]⟩ (.node ⟨19889,[2, 3, 5],[(2,4), (11,1), (113,1)],[(2,1), (3,2), (5,1), (13,1), (17,1)]⟩ (.node ⟨19636,[3, 5],[(3,1), (5,1), (7,1), (11,1), (17,1)],[(73,1), (269,1)]⟩ .leaf .leaf) .leaf) (.node ⟨20294,[3, 5, 7],[(7,1), (13,1), (223,1)],[(3,2), (5,1), (11,1), (41,1)]⟩ .leaf .leaf)))))))

private lemma certSub5_ok : certSub5.allOk = true := by decide +kernel

private def certSub6 : CertMap :=
  (.node ⟨32605,[2, 3, 7],[(2,2), (3,1), (11,1), (13,1), (19,1)],[(2,1), (7,1), (17,1), (137,1)]⟩ (.node ⟨26181,[2, 5, 7],[(2,2), (5,1), (7,1), (11,1), (17,1)],[(2,1), (13,1), (19,1), (53,1)]⟩ (.node ⟨22541,[2, 3, 5],[(2,2), (5,1), (7,2), (23,1)],[(2,1), (3,1), (13,1), (17,2)]⟩ (.node ⟨21484,[3, 5],[(3,2), (7,1), (11,1), (31,1)],[(5,1), (4297,1)]⟩ (.node ⟨21064,[3, 5],[(3,1), (7,1), (17,1), (59,1)],[(5,1), (11,1), (383,1)]⟩ (.node ⟨20791,[2, 3, 5],[(2,1), (3,3), (5,1), (7,1), (11,1)],[(2,3), (23,1), (113,1)]⟩ (.node ⟨20756,[3, 5],[(5,1), (7,1), (593,1)],[(3,1), (11,1), (17,1), (37,1)]⟩ (.node ⟨20747,[2, 3, 7],[(2,1), (11,1), (23,1), (41,1)],[(2,2), (3,1), (7,1), (13,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨20866,[3, 5],[(3,1), (5,1), (13,1), (107,1)],[(7,1), (11,1), (271,1)]⟩ (.node ⟨20824,[3, 5],[(3,1), (11,1), (631,1)],[(5,2), (7,2), (17,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨21319,[2, 3, 5],[(2,1), (3,1), (11,1), (17,1), (19,1)],[(2,3), (5,1), (13,1), (41,1)]⟩ (.node ⟨21251,[2, 3, 5, 7],[(2,1), (5,4), (17,1)],[(2,2), (3,1), (7,1), (11,1), (23,1)]⟩ (.node ⟨21176,[3, 5],[(5,2), (7,1), (11,2)],[(3,2), (13,1), (181,1)]⟩ .leaf .leaf) .leaf) (.node ⟨21449,[2, 3, 5],[(2,3), (7,1), (383,1)],[(2,1), (3,1), (5,2), (11,1), (13,1)]⟩ .leaf .leaf))) (.node ⟨22021,[2, 3, 5],[(2,2), (3,1), (5,1), (367,1)],[(2,1), (7,1), (11,2), (13,1)]⟩ (.node ⟨21944,[3, 5],[(21943,1)],[(3,1), (5,1), (7,1), (11,1), (19,1)]⟩ (.node ⟨21659,[2, 3, 5, 7],[(2,1), (7,2), (13,1), (17,1)],[(2,2), (3,1), (5,1), (19,2)]⟩ (.node ⟨21526,[3, 5],[(3,1), (5,2), (7,1), (41,1)],[(11,1), (19,1), (103,1)]⟩ .leaf .leaf) .leaf) (.node ⟨21979,[2, 3, 5],[(2,1), (3,3), (11,1), (37,1)],[(2,2), (5,1), (7,1), (157,1)]⟩ (.node ⟨21946,[3, 5, 7],[(3,1), (5,1), (7,1), (11,1), (19,1)],[(17,1), (1291,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨22439,[2, 3, 5],[(2,1), (13,1), (863,1)],[(2,3), (3,1), (5,1), (11,1), (17,1)]⟩ (.node ⟨22364,[3, 5],[(11,1), (19,1), (107,1)],[(3,2), (5,1), (7,1), (71,1)]⟩ (.node ⟨22219,[2, 3, 5],[(2,1), (3,1), (7,1), (23,2)],[(2,2), (5,1), (11,1), (101,1)]⟩ .leaf .leaf) .leaf) (.node ⟨22441,[2, 3, 5],[(2,3), (3,1), (5,1), (11,1), (17,1)],[(2,1), (7,2), (229,1)]⟩ .leaf .leaf)))) (.node ⟨24641,[2, 3, 5],[(2,6), (5,1), (7,1), (11,1)],[(2,1), (3,2), (37,2)]⟩ (.node ⟨23869,[2, 3, 5, 7],[(2,2), (3,3), (13,1), (17,1)],[(2,1), (5,1), (7,1), (11,1), (31,1)]⟩ (.node ⟨23561,[2, 3, 5, 7],[(2,3), (5,1), (19,1), (31,1)],[(2,1), (3,2), (7,1), (11,1), (17,1)]⟩ (.node ⟨23374,[3, 5],[(3,2), (7,2), (53,1)],[(5,3), (11,1), (17,1)]⟩ (.node ⟨23024,[3, 5, 7],[(7,1), (11,1), (13,1), (23,1)],[(3,1), (5,2), (307,1)]⟩ .leaf .leaf) .leaf) (.node ⟨23750,[3, 7],[(11,1), (17,1), (127,1)],[(3,2), (7,1), (13,1), (29,1)]⟩ (.node ⟨23596,[3, 5],[(3,1), (5,1), (11,2), (13,1)],[(7,1), (3371,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨24311,[2, 3, 5],[(2,1), (5,1), (11,1), (13,1), (17,1)],[(2,3), (3,1), (1013,1)]⟩ (.node ⟨24289,[2, 3, 5],[(2,5), (3,1), (11,1), (23,1)],[(2,1), (5,1), (7,1), (347,1)]⟩ (.node ⟨24179,[2, 3, 5, 7],[(2,1), (7,1), (11,1), (157,1)],[(2,2), (3,1), (5,1), (13,1), (31,1)]⟩ .leaf .leaf) .leaf) (.node ⟨24452,[3, 7],[(7,2), (499,1)],[(3,2), (11,1), (13,1), (19,1)]⟩ .leaf .leaf))) (.node ⟨25739,[2, 3, 5],[(2,1), (17,1), (757,1)],[(2,2), (3,2), (5,1), (11,1), (13,1)]⟩ (.node ⟨25024,[3, 5, 7],[(3,1), (19,1), (439,1)],[(5,2), (7,1), (11,1), (13,1)]⟩ (.node ⟨24991,[2, 3, 5],[(2,1), (3,1), (5,1), (7,2), (17,1)],[(2,5), (11,1), (71,1)]⟩ (.node ⟨24751,[2, 3, 5, 7],[(2,1), (3,2), (5,3), (11,1)],[(2,4), (7,1), (13,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨25136,[3, 5],[(5,1), (11,1), (457,1)],[(3,3), (7,2), (19,1)]⟩ .leaf .leaf)) (.node ⟨26104,[3, 5],[(3,1), (7,1), (11,1), (113,1)],[(5,1), (23,1), (227,1)]⟩ (.node ⟨26069,[2, 3, 5],[(2,2), (7,3), (19,1)],[(2,1), (3,1), (5,1), (11,1), (79,1)]⟩ (.node ⟨25871,[2, 3, 5],[(2,1), (5,1), (13,1), (199,1)],[(2,4), (3,1), (7,2), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨26179,[2, 3, 5],[(2,1), (3,1), (4363,1)],[(2,2), (5,1), (7,1), (11,1), (17,1)]⟩ .leaf .leaf))))) (.node ⟨28729,[2, 3, 5, 7],[(2,3), (3,3), (7,1), (19,1)],[(2,1), (5,1), (13,2), (17,1)]⟩ (.node ⟨27644,[3, 5],[(7,1), (11,1), (359,1)],[(3,1), (5,1), (19,1), (97,1)]⟩ (.node ⟨26753,[2, 3, 7],[(2,7), (11,1), (19,1)],[(2,1), (3,1), (7,3), (13,1)]⟩ (.node ⟨26566,[3, 5],[(3,1), (5,1), (7,1), (11,1), (23,1)],[(31,1), (857,1)]⟩ (.node ⟨26564,[3, 5],[(101,1), (263,1)],[(3,1), (5,1), (7,1), (11,1), (23,1)]⟩ (.node ⟨26300,[3, 7],[(7,1), (13,1), (17,2)],[(3,1), (11,1), (797,1)]⟩ .leaf .leaf) .leaf) (.node ⟨26641,[2, 3, 5],[(2,4), (3,2), (5,1), (37,1)],[(2,1), (7,1), (11,1), (173,1)]⟩ (.node ⟨26599,[2, 3, 5, 7],[(2,1), (3,1), (11,1), (13,1), (31,1)],[(2,3), (5,2), (7,1), (19,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨27259,[2, 3, 5],[(2,1), (3,1), (7,1), (11,1), (59,1)],[(2,2), (5,1), (29,1), (47,1)]⟩ (.node ⟨27182,[3, 7],[(7,1), (11,1), (353,1)],[(3,1), (13,1), (17,1), (41,1)]⟩ (.node ⟨27026,[3, 5, 7],[(5,2), (23,1), (47,1)],[(3,3), (7,1), (11,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨27301,[2, 3, 5, 7],[(2,2), (3,1), (5,2), (7,1), (13,1)],[(2,1), (11,1), (17,1), (73,1)]⟩ .leaf .leaf))) (.node ⟨28216,[3, 5],[(3,3), (5,1), (11,1), (19,1)],[(7,1), (29,1), (139,1)]⟩ (.node ⟨27994,[3, 5],[(3,1), (7,1), (31,1), (43,1)],[(5,1), (11,1), (509,1)]⟩ (.node ⟨27796,[3, 5, 7],[(3,1), (5,1), (17,1), (109,1)],[(7,1), (11,1), (19,2)]⟩ (.node ⟨27754,[3, 5, 7],[(3,1), (11,1), (29,2)],[(5,1), (7,1), (13,1), (61,1)]⟩ .leaf .leaf) .leaf) (.node ⟨28159,[2, 3, 5],[(2,1), (3,1), (13,1), (19,2)],[(2,9), (5,1), (11,1)]⟩ .leaf .leaf)) (.node ⟨28489,[2, 3, 5],[(2,3), (3,1), (1187,1)],[(2,1), (5,1), (7,1), (11,1), (37,1)]⟩ (.node ⟨28456,[3, 5],[(3,1), (5,1), (7,1), (271,1)],[(11,1), (13,1), (199,1)]⟩ (.node ⟨28391,[2, 3, 5],[(2,1), (5,1), (17,1), (167,1)],[(2,3), (3,1), (7,1), (13,2)]⟩ .leaf .leaf) .leaf) (.node ⟨28601,[2, 3, 5],[(2,3), (5,2), (11,1), (13,1)],[(2,1), (3,2), (7,1), (227,1)]⟩ .leaf .leaf)))) (.node ⟨30911,[2, 3, 5],[(2,1), (5,1), (11,1), (281,1)],[(2,6), (3,1), (7,1), (23,1)]⟩ (.node ⟨30029,[2, 3, 5],[(2,2), (7507,1)],[(2,1), (3,1), (5,1), (7,1), (11,1), (13,1)]⟩ (.node ⟨28874,[3, 5],[(13,1), (2221,1)],[(3,1), (5,3), (7,1), (11,1)]⟩ (.node ⟨28841,[2, 3, 5, 7],[(2,3), (5,1), (7,1), (103,1)],[(2,1), (3,1), (11,1), (19,1), (23,1)]⟩ (.node ⟨28799,[2, 3, 5],[(2,1), (7,1), (11,2), (17,1)],[(2,7), (3,2), (5,2)]⟩ .leaf .leaf) .leaf) (.node ⟨29261,[2, 3, 5],[(2,2), (5,1), (7,1), (11,1), (19,1)],[(2,1), (3,1), (4877,1)]⟩ (.node ⟨29171,[2, 3, 5],[(2,1), (5,1), (2917,1)],[(2,2), (3,1), (11,1), (13,1), (17,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨30458,[3, 7],[(7,1), (19,1), (229,1)],[(3,1), (11,1), (13,1), (71,1)]⟩ (.node ⟨30304,[3, 5, 7],[(3,2), (7,1), (13,1), (37,1)],[(5,1), (11,1), (19,1), (29,1)]⟩ (.node ⟨30031,[2, 3, 5],[(2,1), (3,1), (5,1), (7,1), (11,1), (13,1)],[(2,4), (1877,1)]⟩ .leaf .leaf) .leaf) (.node ⟨30601,[2, 3, 5],[(2,3), (3,2), (5,2), (17,1)],[(2,1), (11,1), (13,1), (107,1)]⟩ .leaf .leaf))) (.node ⟨31879,[2, 3, 5],[(2,1), (3,2), (7,1), (11,1), (23,1)],[(2,3), (5,1), (797,1)]⟩ (.node ⟨31459,[2, 3, 5],[(2,1), (3,1), (7,2), (107,1)],[(2,2), (5,1), (11,2), (13,1)]⟩ (.node ⟨31109,[2, 3, 5],[(2,2), (7,1), (11,1), (101,1)],[(2,1), (3,1), (5,1), (17,1), (61,1)]⟩ (.node ⟨30941,[2, 3, 5],[(2,2), (5,1), (7,1), (13,1), (17,1)],[(2,1), (3,4), (191,1)]⟩ .leaf .leaf) .leaf) (.node ⟨31604,[3, 5, 7],[(11,1), (13,2), (17,1)],[(3,1), (5,1), (7,2), (43,1)]⟩ .leaf .leaf)) (.node ⟨32339,[2, 3, 5, 7],[(2,1), (19,1), (23,1), (37,1)],[(2,2), (3,1), (5,1), (7,2), (11,1)]⟩ (.node ⟨32033,[2, 3, 7],[(2,5), (7,1), (11,1), (13,1)],[(2,1), (3,1), (19,1), (281,1)]⟩ (.node ⟨31921,[2, 3, 5],[(2,4), (3,1), (5,1), (7,1), (19,1)],[(2,1), (11,1), (1451,1)]⟩ .leaf .leaf) .leaf) (.node ⟨32369,[2, 3, 5],[(2,4), (7,1), (17,2)],[(2,1), (3,1), (5,1), (13,1), (83,1)]⟩ .leaf .leaf)))))) (.node ⟨41581,[2, 3, 5],[(2,2), (3,3), (5,1), (7,1), (11,1)],[(2,1), (17,1), (1223,1)]⟩ (.node ⟨37841,[2, 3, 5, 7],[(2,4), (5,1), (11,1), (43,1)],[(2,1), (3,1), (7,1), (17,1), (53,1)]⟩ (.node ⟨35309,[2, 3, 5, 7],[(2,2), (7,1), (13,1), (97,1)],[(2,1), (3,1), (5,1), (11,1), (107,1)]⟩ (.node ⟨34033,[2, 3, 7],[(2,4), (3,1), (709,1)],[(2,1), (7,1), (11,1), (13,1), (17,1)]⟩ (.node ⟨33109,[2, 3, 5],[(2,2), (3,1), (31,1), (89,1)],[(2,1), (5,1), (7,1), (11,1), (43,1)]⟩ (.node ⟨33032,[3, 7],[(17,1), (29,1), (67,1)],[(3,1), (7,1), (11,2), (13,1)]⟩ (.node ⟨32759,[2, 3, 5],[(2,1), (11,1), (1489,1)],[(2,3), (3,2), (5,1), (7,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨33461,[2, 3, 5],[(2,2), (5,1), (7,1), (239,1)],[(2,1), (3,2), (11,1), (13,2)]⟩ (.node ⟨33151,[2, 3, 5],[(2,1), (3,1), (5,2), (13,1), (17,1)],[(2,7), (7,1), (37,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨35036,[3, 5, 7],[(5,1), (7,2), (11,1), (13,1)],[(3,2), (17,1), (229,1)]⟩ (.node ⟨34579,[2, 3, 5, 7],[(2,1), (3,2), (17,1), (113,1)],[(2,2), (5,1), (7,1), (13,1), (19,1)]⟩ (.node ⟨34189,[2, 3, 5, 7],[(2,2), (3,1), (7,1), (11,1), (37,1)],[(2,1), (5,1), (13,1), (263,1)]⟩ .leaf .leaf) .leaf) (.node ⟨35111,[2, 3, 5],[(2,1), (5,1), (3511,1)],[(2,3), (3,1), (7,1), (11,1), (19,1)]⟩ .leaf .leaf))) (.node ⟨36464,[3, 5, 7],[(7,1), (5209,1)],[(3,1), (5,1), (11,1), (13,1), (17,1)]⟩ (.node ⟨35881,[2, 3, 5, 7],[(2,3), (3,1), (5,1), (13,1), (23,1)],[(2,1), (7,1), (11,1), (233,1)]⟩ (.node ⟨35531,[2, 3, 5, 7],[(2,1), (5,1), (11,1), (17,1), (19,1)],[(2,2), (3,3), (7,1), (47,1)]⟩ (.node ⟨35419,[2, 3, 5],[(2,1), (3,1), (5903,1)],[(2,2), (5,1), (7,1), (11,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨36191,[2, 3, 5, 7],[(2,1), (5,1), (7,1), (11,1), (47,1)],[(2,5), (3,1), (13,1), (29,1)]⟩ .leaf .leaf)) (.node ⟨37619,[2, 3, 5],[(2,1), (7,1), (2687,1)],[(2,2), (3,2), (5,1), (11,1), (19,1)]⟩ (.node ⟨37049,[2, 3, 5],[(2,3), (11,1), (421,1)],[(2,1), (3,1), (5,2), (13,1), (19,1)]⟩ (.node ⟨36959,[2, 3, 5],[(2,1), (17,1), (1087,1)],[(2,5), (3,1), (5,1), (7,1), (11,1)]⟩ .leaf .leaf) .leaf) (.node ⟨37621,[2, 3, 5],[(2,2), (3,2), (5,1), (11,1), (19,1)],[(2,1), (13,1), (1447,1)]⟩ .leaf .leaf)))) (.node ⟨39731,[2, 3, 5],[(2,1), (5,1), (29,1), (137,1)],[(2,2), (3,1), (7,1), (11,1), (43,1)]⟩ (.node ⟨38609,[2, 3, 5],[(2,4), (19,1), (127,1)],[(2,1), (3,3), (5,1), (11,1), (13,1)]⟩ (.node ⟨38149,[2, 3, 5],[(2,2), (3,1), (11,1), (17,2)],[(2,1), (5,2), (7,1), (109,1)]⟩ (.node ⟨38081,[2, 3, 5],[(2,6), (5,1), (7,1), (17,1)],[(2,1), (3,1), (11,1), (577,1)]⟩ (.node ⟨38039,[2, 3, 5, 7],[(2,1), (7,1), (11,1), (13,1), (19,1)],[(2,3), (3,1), (5,1), (317,1)]⟩ .leaf .leaf) .leaf) (.node ⟨38501,[2, 3, 5],[(2,2), (5,3), (7,1), (11,1)],[(2,1), (3,3), (23,1), (31,1)]⟩ (.node ⟨38191,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (19,1), (67,1)],[(2,4), (7,1), (11,1), (31,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨39269,[2, 3, 5],[(2,2), (9817,1)],[(2,1), (3,1), (5,1), (7,1), (11,1), (17,1)]⟩ (.node ⟨38851,[2, 3, 5],[(2,1), (3,1), (5,2), (7,1), (37,1)],[(2,2), (11,1), (883,1)]⟩ (.node ⟨38611,[2, 3, 5],[(2,1), (3,3), (5,1), (11,1), (13,1)],[(2,2), (7,2), (197,1)]⟩ .leaf .leaf) .leaf) (.node ⟨39271,[2, 3, 5],[(2,1), (3,1), (5,1), (7,1), (11,1), (17,1)],[(2,3), (4909,1)]⟩ .leaf .leaf))) (.node ⟨40459,[2, 3, 5],[(2,1), (3,1), (11,1), (613,1)],[(2,2), (5,1), (7,1), (17,2)]⟩ (.node ⟨40039,[2, 3, 5],[(2,1), (3,1), (6673,1)],[(2,3), (5,1), (7,1), (11,1), (13,1)]⟩ (.node ⟨39929,[2, 3, 5],[(2,3), (7,1), (23,1), (31,1)],[(2,1), (3,1), (5,1), (11,3)]⟩ (.node ⟨39766,[3, 5, 7],[(3,1), (5,1), (11,1), (241,1)],[(7,1), (13,1), (19,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨40391,[2, 3, 5],[(2,1), (5,1), (7,1), (577,1)],[(2,3), (3,3), (11,1), (17,1)]⟩ .leaf .leaf)) (.node ⟨40886,[3, 5, 7],[(5,1), (13,1), (17,1), (37,1)],[(3,2), (7,1), (11,1), (59,1)]⟩ (.node ⟨40811,[2, 3, 5],[(2,1), (5,1), (7,1), (11,1), (53,1)],[(2,2), (3,1), (19,1), (179,1)]⟩ (.node ⟨40699,[2, 3, 5, 7],[(2,1), (3,2), (7,1), (17,1), (19,1)],[(2,2), (5,2), (11,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨40921,[2, 3, 5],[(2,3), (3,1), (5,1), (11,1), (31,1)],[(2,1), (7,1), (37,1), (79,1)]⟩ .leaf .leaf))))) (.node ⟨46201,[2, 3, 5],[(2,3), (3,1), (5,2), (7,1), (11,1)],[(2,1), (13,1), (1777,1)]⟩ (.node ⟨43891,[2, 3, 5],[(2,1), (3,1), (5,1), (7,1), (11,1), (19,1)],[(2,2), (10973,1)]⟩ (.node ⟨42901,[2, 3, 5],[(2,2), (3,1), (5,2), (11,1), (13,1)],[(2,1), (19,1), (1129,1)]⟩ (.node ⟨42041,[2, 3, 5],[(2,3), (5,1), (1051,1)],[(2,1), (3,1), (7,2), (11,1), (13,1)]⟩ (.node ⟨41999,[2, 3, 5],[(2,1), (11,1), (23,1), (83,1)],[(2,4), (3,1), (5,3), (7,1)]⟩ (.node ⟨41887,[2, 3, 7],[(2,1), (3,2), (13,1), (179,1)],[(2,5), (7,1), (11,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨42769,[2, 3, 5, 7],[(2,4), (3,5), (11,1)],[(2,1), (5,1), (7,1), (13,1), (47,1)]⟩ (.node ⟨42329,[2, 3, 5],[(2,3), (11,1), (13,1), (37,1)],[(2,1), (3,1), (5,1), (17,1), (83,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨43759,[2, 3, 5],[(2,1), (3,2), (11,1), (13,1), (17,1)],[(2,4), (5,1), (547,1)]⟩ (.node ⟨43471,[2, 3, 5, 7],[(2,1), (3,3), (5,1), (7,1), (23,1)],[(2,4), (11,1), (13,1), (19,1)]⟩ (.node ⟨43009,[2, 3, 5, 7],[(2,11), (3,1), (7,1)],[(2,1), (5,1), (11,1), (17,1), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨43889,[2, 3, 5, 7],[(2,4), (13,1), (211,1)],[(2,1), (3,1), (5,1), (7,1), (11,1), (19,1)]⟩ .leaf .leaf))) (.node ⟨44771,[2, 3, 5, 7],[(2,1), (5,1), (11,2), (37,1)],[(2,2), (3,1), (7,1), (13,1), (41,1)]⟩ (.node ⟨44461,[2, 3, 5],[(2,2), (3,2), (5,1), (13,1), (19,1)],[(2,1), (11,1), (43,1), (47,1)]⟩ (.node ⟨44309,[2, 3, 5],[(2,2), (11,1), (19,1), (53,1)],[(2,1), (3,1), (5,1), (7,1), (211,1)]⟩ (.node ⟨44199,[2, 5, 7],[(2,1), (7,2), (11,1), (41,1)],[(2,3), (5,2), (13,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨44549,[2, 3, 5],[(2,2), (7,1), (37,1), (43,1)],[(2,1), (3,4), (5,2), (11,1)]⟩ .leaf .leaf)) (.node ⟨45541,[2, 3, 5],[(2,2), (3,2), (5,1), (11,1), (23,1)],[(2,1), (7,1), (3253,1)]⟩ (.node ⟨45319,[2, 3, 5, 7],[(2,1), (3,1), (7,1), (13,1), (83,1)],[(2,3), (5,1), (11,1), (103,1)]⟩ (.node ⟨45079,[2, 3, 5],[(2,1), (3,1), (11,1), (683,1)],[(2,3), (5,1), (7,2), (23,1)]⟩ .leaf .leaf) .leaf) (.node ⟨45629,[2, 3, 5],[(2,2), (11,1), (17,1), (61,1)],[(2,1), (3,3), (5,1), (13,2)]⟩ .leaf .leaf)))) (.node ⟨49061,[2, 3, 5],[(2,2), (5,1), (11,1), (223,1)],[(2,1), (3,1), (13,1), (17,1), (37,1)]⟩ (.node ⟨47431,[2, 3, 5],[(2,1), (3,2), (5,1), (17,1), (31,1)],[(2,3), (7,2), (11,2)]⟩ (.node ⟨47081,[2, 3, 5],[(2,3), (5,1), (11,1), (107,1)],[(2,1), (3,1), (7,1), (19,1), (59,1)]⟩ (.node ⟨46969,[2, 3, 5],[(2,3), (3,1), (19,1), (103,1)],[(2,1), (5,1), (7,1), (11,1), (61,1)]⟩ (.node ⟨46619,[2, 3, 5, 7],[(2,1), (11,1), (13,1), (163,1)],[(2,2), (3,2), (5,1), (7,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨47321,[2, 3, 5],[(2,3), (5,1), (7,1), (13,2)],[(2,1), (3,2), (11,1), (239,1)]⟩ (.node ⟨47191,[2, 3, 5],[(2,1), (3,1), (5,1), (11,2), (13,1)],[(2,3), (17,1), (347,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨48619,[2, 3, 5],[(2,1), (3,2), (37,1), (73,1)],[(2,2), (5,1), (11,1), (13,1), (17,1)]⟩ (.node ⟨48179,[2, 3, 5],[(2,1), (13,1), (17,1), (109,1)],[(2,2), (3,1), (5,1), (11,1), (73,1)]⟩ (.node ⟨48049,[2, 3, 5, 7],[(2,4), (3,1), (7,1), (11,1), (13,1)],[(2,1), (5,2), (31,2)]⟩ .leaf .leaf) .leaf) (.node ⟨48621,[2, 5, 7],[(2,2), (5,1), (11,1), (13,1), (17,1)],[(2,1), (7,1), (23,1), (151,1)]⟩ .leaf .leaf))) (.node ⟨49939,[2, 3, 5],[(2,1), (3,1), (7,1), (29,1), (41,1)],[(2,2), (5,1), (11,1), (227,1)]⟩ (.node ⟨49741,[2, 3, 5, 7],[(2,2), (3,1), (5,1), (829,1)],[(2,1), (7,1), (11,1), (17,1), (19,1)]⟩ (.node ⟨49589,[2, 3, 5, 7],[(2,2), (7,2), (11,1), (23,1)],[(2,1), (3,2), (5,1), (19,1), (29,1)]⟩ (.node ⟨49477,[2, 3, 7],[(2,2), (3,1), (7,1), (19,1), (31,1)],[(2,1), (11,1), (13,1), (173,1)]⟩ .leaf .leaf) .leaf) (.node ⟨49895,[2, 3, 7],[(2,1), (13,1), (19,1), (101,1)],[(2,3), (3,4), (7,1), (11,1)]⟩ .leaf .leaf)) (.node ⟨50161,[2, 3, 5],[(2,4), (3,1), (5,1), (11,1), (19,1)],[(2,1), (7,1), (3583,1)]⟩ (.node ⟨50051,[2, 3, 5, 7],[(2,1), (5,2), (7,1), (11,1), (13,1)],[(2,2), (3,1), (43,1), (97,1)]⟩ (.node ⟨50049,[2, 5, 7],[(2,7), (17,1), (23,1)],[(2,1), (5,2), (7,1), (11,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨51206,[3, 5, 7],[(5,1), (7,2), (11,1), (19,1)],[(3,1), (13,2), (101,1)]⟩ .leaf .leaf)))))))

private lemma certSub6_ok : certSub6.allOk = true := by decide +kernel

private def certSub7 : CertMap :=
  (.node ⟨161006,[3, 5, 7],[(5,1), (13,1), (2477,1)],[(3,1), (7,1), (11,1), (17,1), (41,1)]⟩ (.node ⟨70071,[2, 5, 7],[(2,1), (5,1), (7,2), (11,1), (13,1)],[(2,3), (19,1), (461,1)]⟩ (.node ⟨55901,[2, 3, 5, 7],[(2,2), (5,2), (13,1), (43,1)],[(2,1), (3,1), (7,1), (11,3)]⟩ (.node ⟨53549,[2, 3, 5],[(2,2), (11,1), (1217,1)],[(2,1), (3,2), (5,2), (7,1), (17,1)]⟩ (.node ⟨52361,[2, 3, 5],[(2,3), (5,1), (7,1), (11,1), (17,1)],[(2,1), (3,2), (2909,1)]⟩ (.node ⟨51624,[5, 7],[(11,1), (13,1), (19,2)],[(5,3), (7,1), (59,1)]⟩ (.node ⟨51479,[2, 3, 5],[(2,1), (7,1), (3677,1)],[(2,3), (3,2), (5,1), (11,1), (13,1)]⟩ (.node ⟨51281,[2, 3, 5],[(2,4), (5,1), (641,1)],[(2,1), (3,2), (7,1), (11,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨52249,[2, 3, 5],[(2,3), (3,1), (7,1), (311,1)],[(2,1), (5,3), (11,1), (19,1)]⟩ (.node ⟨52051,[2, 3, 5],[(2,1), (3,1), (5,2), (347,1)],[(2,2), (7,1), (11,1), (13,2)]⟩ .leaf .leaf) .leaf)) (.node ⟨53131,[2, 3, 5],[(2,1), (3,1), (5,1), (7,1), (11,1), (23,1)],[(2,2), (37,1), (359,1)]⟩ (.node ⟨53129,[2, 3, 5],[(2,3), (29,1), (229,1)],[(2,1), (3,1), (5,1), (7,1), (11,1), (23,1)]⟩ (.node ⟨52669,[2, 3, 5, 7],[(2,2), (3,2), (7,1), (11,1), (19,1)],[(2,1), (5,1), (23,1), (229,1)]⟩ .leaf .leaf) .leaf) (.node ⟨53481,[2, 5, 7],[(2,3), (5,1), (7,1), (191,1)],[(2,1), (11,2), (13,1), (17,1)]⟩ .leaf .leaf))) (.node ⟨54781,[2, 3, 5, 7],[(2,2), (3,1), (5,1), (11,1), (83,1)],[(2,1), (7,2), (13,1), (43,1)]⟩ (.node ⟨53899,[2, 3, 5],[(2,1), (3,1), (13,1), (691,1)],[(2,2), (5,2), (7,2), (11,1)]⟩ (.node ⟨53789,[2, 3, 5],[(2,2), (7,1), (17,1), (113,1)],[(2,1), (3,1), (5,1), (11,1), (163,1)]⟩ (.node ⟨53591,[2, 3, 5],[(2,1), (5,1), (23,1), (233,1)],[(2,3), (3,1), (7,1), (11,1), (29,1)]⟩ .leaf .leaf) .leaf) (.node ⟨54671,[2, 3, 5],[(2,1), (5,1), (7,1), (11,1), (71,1)],[(2,4), (3,1), (17,1), (67,1)]⟩ (.node ⟨54209,[2, 3, 5],[(2,6), (7,1), (11,2)],[(2,1), (3,1), (5,1), (13,1), (139,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨55441,[2, 3, 5],[(2,4), (3,2), (5,1), (7,1), (11,1)],[(2,1), (19,1), (1459,1)]⟩ (.node ⟨55329,[2, 5, 7],[(2,5), (7,1), (13,1), (19,1)],[(2,1), (5,1), (11,1), (503,1)]⟩ (.node ⟨54979,[2, 3, 5],[(2,1), (3,1), (7,2), (11,1), (17,1)],[(2,2), (5,1), (2749,1)]⟩ .leaf .leaf) .leaf) (.node ⟨55859,[2, 3, 5],[(2,1), (11,1), (2539,1)],[(2,2), (3,1), (5,1), (7,2), (19,1)]⟩ .leaf .leaf)))) (.node ⟨60334,[3, 5, 7],[(3,1), (7,1), (13,2), (17,1)],[(5,1), (11,1), (1097,1)]⟩ (.node ⟨57289,[2, 3, 5],[(2,3), (3,1), (7,1), (11,1), (31,1)],[(2,1), (5,1), (17,1), (337,1)]⟩ (.node ⟨56671,[2, 3, 5],[(2,1), (3,1), (5,1), (1889,1)],[(2,5), (7,1), (11,1), (23,1)]⟩ (.node ⟨56629,[2, 3, 5],[(2,2), (3,2), (11,2), (13,1)],[(2,1), (5,1), (7,1), (809,1)]⟩ (.node ⟨56099,[2, 3, 5],[(2,1), (7,1), (4007,1)],[(2,2), (3,1), (5,2), (11,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨57056,[3, 5, 7],[(5,1), (11411,1)],[(3,1), (7,1), (11,1), (13,1), (19,1)]⟩ (.node ⟨56981,[2, 3, 5],[(2,2), (5,1), (7,1), (11,1), (37,1)],[(2,1), (3,1), (9497,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨58904,[3, 5, 7],[(13,1), (23,1), (197,1)],[(3,2), (5,1), (7,1), (11,1), (17,1)]⟩ (.node ⟨57784,[3, 5, 7],[(3,1), (11,1), (17,1), (103,1)],[(5,1), (7,1), (13,1), (127,1)]⟩ (.node ⟨57331,[2, 3, 5],[(2,1), (3,2), (5,1), (7,2), (13,1)],[(2,2), (11,1), (1303,1)]⟩ .leaf .leaf) .leaf) (.node ⟨60215,[2, 3, 7],[(2,1), (7,1), (11,1), (17,1), (23,1)],[(2,3), (3,1), (13,1), (193,1)]⟩ .leaf .leaf))) (.node ⟨66639,[2, 5, 7],[(2,1), (11,1), (13,1), (233,1)],[(2,4), (5,1), (7,2), (17,1)]⟩ (.node ⟨64637,[2, 3, 7],[(2,2), (11,1), (13,1), (113,1)],[(2,1), (3,5), (7,1), (19,1)]⟩ (.node ⟨64219,[2, 3, 5, 7],[(2,1), (3,1), (7,1), (11,1), (139,1)],[(2,2), (5,1), (13,2), (19,1)]⟩ (.node ⟨61216,[3, 5, 7],[(3,1), (5,1), (7,1), (11,1), (53,1)],[(13,1), (17,1), (277,1)]⟩ .leaf .leaf) .leaf) (.node ⟨64791,[2, 5, 7],[(2,1), (5,1), (11,1), (19,1), (31,1)],[(2,3), (7,1), (13,1), (89,1)]⟩ .leaf .leaf)) (.node ⟨68914,[3, 5, 7],[(3,2), (13,1), (19,1), (31,1)],[(5,1), (7,1), (11,1), (179,1)]⟩ (.node ⟨68069,[2, 3, 5, 7],[(2,2), (7,1), (11,1), (13,1), (17,1)],[(2,1), (3,1), (5,1), (2269,1)]⟩ (.node ⟨67066,[3, 5, 7],[(3,1), (5,1), (17,1), (263,1)],[(7,1), (11,1), (13,1), (67,1)]⟩ .leaf .leaf) .leaf) (.node ⟨69497,[2, 3, 7],[(2,3), (7,1), (17,1), (73,1)],[(2,1), (3,5), (11,1), (13,1)]⟩ .leaf .leaf))))) (.node ⟨111266,[3, 5, 7],[(5,1), (7,1), (11,1), (17,2)],[(3,3), (13,1), (317,1)]⟩ (.node ⟨94249,[2, 3, 5, 7],[(2,3), (3,2), (7,1), (11,1), (17,1)],[(2,1), (5,3), (13,1), (29,1)]⟩ (.node ⟨82081,[2, 3, 5, 7],[(2,5), (3,3), (5,1), (19,1)],[(2,1), (7,1), (11,1), (13,1), (41,1)]⟩ (.node ⟨77351,[2, 3, 5, 7],[(2,1), (5,2), (7,1), (13,1), (17,1)],[(2,3), (3,1), (11,1), (293,1)]⟩ (.node ⟨75921,[2, 5, 7],[(2,4), (5,1), (13,1), (73,1)],[(2,1), (7,1), (11,1), (17,1), (29,1)]⟩ (.node ⟨74801,[2, 3, 5, 7],[(2,4), (5,2), (11,1), (17,1)],[(2,1), (3,1), (7,1), (13,1), (137,1)]⟩ .leaf .leaf) .leaf) (.node ⟨81509,[2, 3, 5, 7],[(2,2), (7,1), (41,1), (71,1)],[(2,1), (3,1), (5,1), (11,1), (13,1), (19,1)]⟩ (.node ⟨77804,[3, 5, 7],[(11,2), (643,1)],[(3,2), (5,1), (7,1), (13,1), (19,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨87361,[2, 3, 5, 7],[(2,6), (3,1), (5,1), (7,1), (13,1)],[(2,1), (11,2), (19,2)]⟩ (.node ⟨85084,[3, 5, 7],[(3,1), (79,1), (359,1)],[(5,1), (7,1), (11,1), (13,1), (17,1)]⟩ (.node ⟨83656,[3, 5, 7],[(3,2), (5,1), (11,1), (13,2)],[(7,1), (17,1), (19,1), (37,1)]⟩ .leaf .leaf) .leaf) (.node ⟨92819,[2, 3, 5, 7],[(2,1), (11,1), (4219,1)],[(2,2), (3,1), (5,1), (7,1), (13,1), (17,1)]⟩ .leaf .leaf))) (.node ⟨102829,[2, 3, 5, 7],[(2,2), (3,1), (11,1), (19,1), (41,1)],[(2,1), (5,1), (7,1), (13,1), (113,1)]⟩ (.node ⟨100946,[3, 5, 7],[(5,1), (13,1), (1553,1)],[(3,1), (7,1), (11,1), (19,1), (23,1)]⟩ (.node ⟨95369,[2, 3, 5, 7],[(2,3), (7,1), (13,1), (131,1)],[(2,1), (3,1), (5,1), (11,1), (17,2)]⟩ (.node ⟨95096,[3, 5, 7],[(5,1), (7,1), (11,1), (13,1), (19,1)],[(3,1), (31699,1)]⟩ .leaf .leaf) .leaf) (.node ⟨102101,[2, 3, 5, 7],[(2,2), (5,2), (1021,1)],[(2,1), (3,1), (7,1), (11,1), (13,1), (17,1)]⟩ .leaf .leaf)) (.node ⟨108109,[2, 3, 5, 7],[(2,2), (3,3), (7,1), (11,1), (13,1)],[(2,1), (5,1), (19,1), (569,1)]⟩ (.node ⟨106534,[3, 5, 7],[(3,2), (7,1), (19,1), (89,1)],[(5,1), (11,1), (13,1), (149,1)]⟩ (.node ⟨103531,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (7,1), (17,1), (29,1)],[(2,2), (11,1), (13,1), (181,1)]⟩ .leaf .leaf) .leaf) (.node ⟨108681,[2, 5, 7],[(2,3), (5,1), (11,1), (13,1), (19,1)],[(2,1), (7,2), (1109,1)]⟩ .leaf .leaf)))) (.node ⟨134861,[2, 3, 5, 7],[(2,2), (5,1), (11,1), (613,1)],[(2,1), (3,1), (7,1), (13,2), (19,1)]⟩ (.node ⟨121694,[3, 5, 7],[(11,1), (13,1), (23,1), (37,1)],[(3,1), (5,1), (7,1), (19,1), (61,1)]⟩ (.node ⟨120121,[2, 3, 5, 7],[(2,3), (3,1), (5,1), (7,1), (11,1), (13,1)],[(2,1), (17,1), (3533,1)]⟩ (.node ⟨120119,[2, 3, 5, 7],[(2,1), (19,1), (29,1), (109,1)],[(2,3), (3,1), (5,1), (7,1), (11,1), (13,1)]⟩ (.node ⟨116689,[2, 3, 5, 7],[(2,4), (3,1), (11,1), (13,1), (17,1)],[(2,1), (5,1), (7,1), (1667,1)]⟩ .leaf .leaf) .leaf) (.node ⟨121549,[2, 3, 5, 7],[(2,2), (3,1), (7,1), (1447,1)],[(2,1), (5,2), (11,1), (13,1), (17,1)]⟩ (.node ⟨121276,[3, 5, 7],[(3,2), (5,2), (7,2), (11,1)],[(13,1), (19,1), (491,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨129284,[3, 5, 7],[(7,1), (11,1), (23,1), (73,1)],[(3,2), (5,1), (13,2), (17,1)]⟩ (.node ⟨125971,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (13,1), (17,1), (19,1)],[(2,2), (7,1), (11,1), (409,1)]⟩ (.node ⟨125399,[2, 3, 5, 7],[(2,1), (7,1), (13,2), (53,1)],[(2,3), (3,1), (5,2), (11,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨133706,[3, 5, 7],[(5,1), (11,2), (13,1), (17,1)],[(3,1), (7,1), (6367,1)]⟩ .leaf .leaf))) (.node ⟨150424,[3, 5, 7],[(3,1), (7,1), (13,1), (19,1), (29,1)],[(5,2), (11,1), (547,1)]⟩ (.node ⟨143989,[2, 3, 5, 7],[(2,2), (3,1), (13,2), (71,1)],[(2,1), (5,1), (7,1), (11,2), (17,1)]⟩ (.node ⟨138566,[3, 5, 7],[(5,1), (7,1), (37,1), (107,1)],[(3,1), (11,1), (13,1), (17,1), (19,1)]⟩ (.node ⟨135134,[3, 5, 7],[(17,1), (7949,1)],[(3,3), (5,1), (7,1), (11,1), (13,1)]⟩ .leaf .leaf) .leaf) (.node ⟨146719,[2, 3, 5, 7],[(2,1), (3,3), (11,1), (13,1), (19,1)],[(2,5), (5,1), (7,1), (131,1)]⟩ .leaf .leaf)) (.node ⟨159314,[3, 5, 7],[(7,1), (11,1), (2069,1)],[(3,1), (5,1), (13,1), (19,1), (43,1)]⟩ (.node ⟨153154,[3, 5, 7],[(3,2), (7,1), (11,1), (13,1), (17,1)],[(5,1), (30631,1)]⟩ (.node ⟨151724,[3, 5, 7],[(11,1), (13,1), (1061,1)],[(3,1), (5,2), (7,1), (17,2)]⟩ .leaf .leaf) .leaf) (.node ⟨159886,[3, 5, 7],[(3,2), (5,1), (11,1), (17,1), (19,1)],[(7,2), (13,1), (251,1)]⟩ .leaf .leaf)))))) (.node ⟨325051,[2, 3, 5, 7],[(2,1), (3,1), (5,2), (11,1), (197,1)],[(2,2), (7,1), (13,1), (19,1), (47,1)]⟩ (.node ⟨228229,[2, 3, 5, 7],[(2,2), (3,1), (7,1), (11,1), (13,1), (19,1)],[(2,1), (5,1), (29,1), (787,1)]⟩ (.node ⟨194039,[2, 3, 5, 7],[(2,1), (13,1), (17,1), (439,1)],[(2,3), (3,2), (5,1), (7,2), (11,1)]⟩ (.node ⟨171599,[2, 3, 5, 7],[(2,1), (7,2), (17,1), (103,1)],[(2,4), (3,1), (5,2), (11,1), (13,1)]⟩ (.node ⟨164009,[2, 3, 5, 7],[(2,3), (13,1), (19,1), (83,1)],[(2,1), (3,1), (5,1), (7,1), (11,1), (71,1)]⟩ (.node ⟨163591,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (7,1), (19,1), (41,1)],[(2,3), (11,2), (13,2)]⟩ (.node ⟨162436,[3, 5, 7],[(3,1), (5,1), (7,2), (13,1), (17,1)],[(11,1), (14767,1)]⟩ .leaf .leaf) .leaf) (.node ⟨170171,[2, 3, 5, 7],[(2,1), (5,1), (7,1), (11,1), (13,1), (17,1)],[(2,2), (3,2), (29,1), (163,1)]⟩ (.node ⟨165166,[3, 5, 7],[(3,1), (5,1), (7,1), (11,2), (13,1)],[(19,1), (8693,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨188189,[2, 3, 5, 7],[(2,2), (7,1), (11,1), (13,1), (47,1)],[(2,1), (3,3), (5,1), (17,1), (41,1)]⟩ (.node ⟨184339,[2, 3, 5, 7],[(2,1), (3,2), (7,2), (11,1), (19,1)],[(2,2), (5,1), (13,1), (709,1)]⟩ (.node ⟨178751,[2, 3, 5, 7],[(2,1), (5,4), (11,1), (13,1)],[(2,6), (3,1), (7,2), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨190189,[2, 3, 5, 7],[(2,2), (3,4), (587,1)],[(2,1), (5,1), (7,1), (11,1), (13,1), (19,1)]⟩ .leaf .leaf))) (.node ⟨214369,[2, 3, 5, 7],[(2,5), (3,1), (7,1), (11,1), (29,1)],[(2,1), (5,1), (13,1), (17,1), (97,1)]⟩ (.node ⟨197471,[2, 3, 5, 7],[(2,1), (5,1), (7,2), (13,1), (31,1)],[(2,5), (3,1), (11,2), (17,1)]⟩ (.node ⟨196351,[2, 3, 5, 7],[(2,1), (3,1), (5,2), (7,1), (11,1), (17,1)],[(2,8), (13,1), (59,1)]⟩ (.node ⟨194921,[2, 3, 5, 7],[(2,3), (5,1), (11,1), (443,1)],[(2,1), (3,2), (7,2), (13,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨207481,[2, 3, 5, 7],[(2,3), (3,1), (5,1), (7,1), (13,1), (19,1)],[(2,1), (11,1), (9431,1)]⟩ (.node ⟨201629,[2, 3, 5, 7],[(2,2), (7,1), (19,1), (379,1)],[(2,1), (3,1), (5,1), (11,1), (13,1), (47,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨220219,[2, 3, 5, 7],[(2,1), (3,1), (17,2), (127,1)],[(2,2), (5,1), (7,1), (11,2), (13,1)]⟩ (.node ⟨218791,[2, 3, 5, 7],[(2,1), (3,2), (5,1), (11,1), (13,1), (17,1)],[(2,3), (7,1), (3907,1)]⟩ (.node ⟨216371,[2, 3, 5, 7],[(2,1), (5,1), (7,1), (11,1), (281,1)],[(2,2), (3,1), (13,1), (19,1), (73,1)]⟩ .leaf .leaf) .leaf) (.node ⟨223651,[2, 3, 5, 7],[(2,1), (3,2), (5,2), (7,1), (71,1)],[(2,2), (11,1), (13,1), (17,1), (23,1)]⟩ .leaf .leaf)))) (.node ⟨290291,[2, 3, 5, 7],[(2,1), (5,1), (7,1), (11,1), (13,1), (29,1)],[(2,2), (3,1), (17,1), (1423,1)]⟩ (.node ⟨260261,[2, 3, 5, 7],[(2,2), (5,1), (7,1), (11,1), (13,2)],[(2,1), (3,2), (19,1), (761,1)]⟩ (.node ⟨245519,[2, 3, 5, 7],[(2,1), (7,1), (13,1), (19,1), (71,1)],[(2,4), (3,2), (5,1), (11,1), (31,1)]⟩ (.node ⟨236809,[2, 3, 5, 7],[(2,3), (3,2), (11,1), (13,1), (23,1)],[(2,1), (5,1), (7,1), (17,1), (199,1)]⟩ (.node ⟨234079,[2, 3, 5, 7],[(2,1), (3,1), (13,1), (3001,1)],[(2,5), (5,1), (7,1), (11,1), (19,1)]⟩ .leaf .leaf) .leaf) (.node ⟨254981,[2, 3, 5, 7],[(2,2), (5,1), (11,1), (19,1), (61,1)],[(2,1), (3,1), (7,1), (13,1), (467,1)]⟩ (.node ⟨246091,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (13,1), (631,1)],[(2,2), (7,1), (11,1), (17,1), (47,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨273701,[2, 3, 5, 7],[(2,2), (5,2), (7,1), (17,1), (23,1)],[(2,1), (3,1), (11,2), (13,1), (29,1)]⟩ (.node ⟨271699,[2, 3, 5, 7],[(2,1), (3,1), (7,1), (6469,1)],[(2,2), (5,2), (11,1), (13,1), (19,1)]⟩ (.node ⟨264419,[2, 3, 5, 7],[(2,1), (7,1), (11,1), (17,1), (101,1)],[(2,2), (3,2), (5,1), (13,1), (113,1)]⟩ .leaf .leaf) .leaf) (.node ⟨286859,[2, 3, 5, 7],[(2,1), (11,1), (13,1), (17,1), (59,1)],[(2,2), (3,1), (5,1), (7,1), (683,1)]⟩ .leaf .leaf))) (.node ⟨313039,[2, 3, 5, 7],[(2,1), (3,3), (11,1), (17,1), (31,1)],[(2,4), (5,1), (7,1), (13,1), (43,1)]⟩ (.node ⟨298871,[2, 3, 5, 7],[(2,1), (5,1), (11,2), (13,1), (19,1)],[(2,3), (3,2), (7,1), (593,1)]⟩ (.node ⟨296141,[2, 3, 5, 7],[(2,2), (5,1), (13,1), (17,1), (67,1)],[(2,1), (3,1), (7,1), (11,1), (641,1)]⟩ (.node ⟨291719,[2, 3, 5, 7],[(2,1), (7,1), (67,1), (311,1)],[(2,3), (3,1), (5,1), (11,1), (13,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨310309,[2, 3, 5, 7],[(2,2), (3,1), (19,1), (1361,1)],[(2,1), (5,1), (7,1), (11,1), (13,1), (31,1)]⟩ .leaf .leaf)) (.node ⟨316471,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (7,1), (11,1), (137,1)],[(2,3), (13,1), (17,1), (179,1)]⟩ (.node ⟨315589,[2, 3, 5, 7],[(2,2), (3,1), (7,1), (13,1), (17,2)],[(2,1), (5,1), (11,1), (19,1), (151,1)]⟩ (.node ⟨314159,[2, 3, 5, 7],[(2,1), (13,1), (43,1), (281,1)],[(2,4), (3,1), (5,1), (7,1), (11,1), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨322321,[2, 3, 5, 7],[(2,4), (3,1), (5,1), (17,1), (79,1)],[(2,1), (7,2), (11,1), (13,1), (23,1)]⟩ .leaf .leaf))))) (.node ⟨492491,[2, 3, 5, 7],[(2,1), (5,1), (17,1), (2897,1)],[(2,2), (3,1), (7,1), (11,1), (13,1), (41,1)]⟩ (.node ⟨408409,[2, 3, 5, 7],[(2,3), (3,1), (7,1), (11,1), (13,1), (17,1)],[(2,1), (5,1), (40841,1)]⟩ (.node ⟨384539,[2, 3, 5, 7],[(2,1), (7,1), (11,2), (227,1)],[(2,2), (3,1), (5,1), (13,1), (17,1), (29,1)]⟩ (.node ⟨340339,[2, 3, 5, 7],[(2,1), (3,1), (131,1), (433,1)],[(2,2), (5,1), (7,1), (11,1), (13,1), (17,1)]⟩ (.node ⟨338911,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (11,1), (13,1), (79,1)],[(2,5), (7,1), (17,1), (89,1)]⟩ (.node ⟨336491,[2, 3, 5, 7],[(2,1), (5,1), (7,1), (11,1), (19,1), (23,1)],[(2,2), (3,2), (13,1), (719,1)]⟩ .leaf .leaf) .leaf) (.node ⟨366521,[2, 3, 5, 7],[(2,3), (5,1), (7,2), (11,1), (17,1)],[(2,1), (3,1), (13,1), (37,1), (127,1)]⟩ (.node ⟨342341,[2, 3, 5, 7],[(2,2), (5,1), (17117,1)],[(2,1), (3,2), (7,1), (11,1), (13,1), (19,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨393821,[2, 3, 5, 7],[(2,2), (5,1), (7,1), (29,1), (97,1)],[(2,1), (3,4), (11,1), (13,1), (17,1)]⟩ (.node ⟨390389,[2, 3, 5, 7],[(2,2), (17,1), (5741,1)],[(2,1), (3,1), (5,1), (7,1), (11,1), (13,2)]⟩ (.node ⟨388961,[2, 3, 5, 7],[(2,5), (5,1), (11,1), (13,1), (17,1)],[(2,1), (3,4), (7,4)]⟩ .leaf .leaf) .leaf) (.node ⟨406979,[2, 3, 5, 7],[(2,1), (11,1), (13,1), (1423,1)],[(2,2), (3,2), (5,1), (7,1), (17,1), (19,1)]⟩ .leaf .leaf))) (.node ⟨435709,[2, 3, 5, 7],[(2,2), (3,2), (7,2), (13,1), (19,1)],[(2,1), (5,1), (11,1), (17,1), (233,1)]⟩ (.node ⟨417691,[2, 3, 5, 7],[(2,1), (3,3), (5,1), (7,1), (13,1), (17,1)],[(2,2), (11,2), (863,1)]⟩ (.node ⟨416261,[2, 3, 5, 7],[(2,2), (5,1), (13,1), (1601,1)],[(2,1), (3,1), (7,1), (11,1), (17,1), (53,1)]⟩ (.node ⟨415141,[2, 3, 5, 7],[(2,2), (3,1), (5,1), (11,1), (17,1), (37,1)],[(2,1), (7,1), (13,1), (2281,1)]⟩ .leaf .leaf) .leaf) (.node ⟨433159,[2, 3, 5, 7],[(2,1), (3,1), (11,1), (6563,1)],[(2,3), (5,1), (7,2), (13,1), (17,1)]⟩ .leaf .leaf)) (.node ⟨485759,[2, 3, 5, 7],[(2,1), (7,1), (13,1), (17,1), (157,1)],[(2,7), (3,1), (5,1), (11,1), (23,1)]⟩ (.node ⟨483209,[2, 3, 5, 7],[(2,3), (11,1), (17,2), (19,1)],[(2,1), (3,2), (5,1), (7,1), (13,1), (59,1)]⟩ (.node ⟨442441,[2, 3, 5, 7],[(2,3), (3,2), (5,1), (1229,1)],[(2,1), (7,1), (11,1), (13,2), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨486641,[2, 3, 5, 7],[(2,4), (5,1), (7,1), (11,1), (79,1)],[(2,1), (3,1), (13,1), (17,1), (367,1)]⟩ .leaf .leaf)))) (.node ⟨587861,[2, 3, 5, 7],[(2,2), (5,1), (7,1), (13,1), (17,1), (19,1)],[(2,1), (3,2), (11,1), (2969,1)]⟩ (.node ⟨534379,[2, 3, 5, 7],[(2,1), (3,1), (13,2), (17,1), (31,1)],[(2,2), (5,1), (7,1), (11,1), (347,1)]⟩ (.node ⟨510511,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (7,1), (11,1), (13,1), (17,1)],[(2,4), (31907,1)]⟩ (.node ⟨510509,[2, 3, 5, 7],[(2,2), (23,1), (31,1), (179,1)],[(2,1), (3,1), (5,1), (7,1), (11,1), (13,1), (17,1)]⟩ (.node ⟨509081,[2, 3, 5, 7],[(2,3), (5,1), (11,1), (13,1), (89,1)],[(2,1), (3,1), (7,1), (17,1), (23,1), (31,1)]⟩ .leaf .leaf) .leaf) (.node ⟨528529,[2, 3, 5, 7],[(2,4), (3,1), (7,1), (11,2), (13,1)],[(2,1), (5,1), (17,1), (3109,1)]⟩ (.node ⟨511939,[2, 3, 5, 7],[(2,1), (3,2), (7,1), (17,1), (239,1)],[(2,2), (5,1), (11,1), (13,1), (179,1)]⟩ .leaf .leaf) .leaf)) (.node ⟨578579,[2, 3, 5, 7],[(2,1), (7,1), (11,1), (13,1), (17,2)],[(2,2), (3,1), (5,1), (9643,1)]⟩ (.node ⟨537811,[2, 3, 5, 7],[(2,1), (3,1), (5,1), (7,1), (13,1), (197,1)],[(2,2), (11,1), (17,1), (719,1)]⟩ (.node ⟨535261,[2, 3, 5, 7],[(2,2), (3,1), (5,1), (11,1), (811,1)],[(2,1), (7,1), (13,1), (17,1), (173,1)]⟩ .leaf .leaf) .leaf) (.node ⟨585311,[2, 3, 5, 7],[(2,1), (5,1), (11,1), (17,1), (313,1)],[(2,5), (3,1), (7,1), (13,1), (67,1)]⟩ .leaf .leaf))) (.node ⟨614041,[2, 3, 5, 7],[(2,3), (3,1), (5,1), (7,1), (17,1), (43,1)],[(2,1), (11,1), (13,1), (19,1), (113,1)]⟩ (.node ⟨605879,[2, 3, 5, 7],[(2,1), (7,1), (13,1), (3329,1)],[(2,3), (3,4), (5,1), (11,1), (17,1)]⟩ (.node ⟨604759,[2, 3, 5, 7],[(2,1), (3,1), (7,2), (11,2), (17,1)],[(2,3), (5,1), (13,1), (1163,1)]⟩ (.node ⟨603329,[2, 3, 5, 7],[(2,6), (11,1), (857,1)],[(2,1), (3,1), (5,1), (7,1), (13,2), (17,1)]⟩ .leaf .leaf) .leaf) (.node ⟨612611,[2, 3, 5, 7],[(2,1), (5,1), (61261,1)],[(2,2), (3,2), (7,1), (11,1), (13,1), (17,1)]⟩ .leaf .leaf)) (.node ⟨632059,[2, 3, 5, 7],[(2,1), (3,1), (7,1), (101,1), (149,1)],[(2,2), (5,1), (11,1), (13,2), (17,1)]⟩ (.node ⟨630631,[2, 3, 5, 7],[(2,1), (3,2), (5,1), (7,2), (11,1), (13,1)],[(2,3), (17,1), (4637,1)]⟩ (.node ⟨627199,[2, 3, 5, 7],[(2,1), (3,1), (11,1), (13,1), (17,1), (43,1)],[(2,9), (5,2), (7,2)]⟩ .leaf .leaf) .leaf) (.node ⟨636481,[2, 3, 5, 7],[(2,6), (3,2), (5,1), (13,1), (17,1)],[(2,1), (7,1), (11,1), (4133,1)]⟩ .leaf .leaf)))))))

private lemma certSub7_ok : certSub7.allOk = true := by decide +kernel

private def certMap : CertMap :=
  .node ⟨3961,[2, 3, 5],[(2,3), (3,2), (5,1), (11,1)],[(2,1), (7,1), (283,1)]⟩
    (.node ⟨936,[5],[(5,1), (11,1), (17,1)],[(937,1)]⟩ (.node ⟨321,[2, 5],[(2,6), (5,1)],[(2,1), (7,1), (23,1)]⟩ certSub0 certSub1) (.node ⟨1819,[2, 3, 5],[(2,1), (3,2), (101,1)],[(2,2), (5,1), (7,1), (13,1)]⟩ certSub2 certSub3))
    (.node ⟨20329,[2, 3, 5],[(2,3), (3,1), (7,1), (11,2)],[(2,1), (5,1), (19,1), (107,1)]⟩ (.node ⟨8261,[2, 3, 5],[(2,2), (5,1), (7,1), (59,1)],[(2,1), (3,5), (17,1)]⟩ certSub4 certSub5) (.node ⟨51239,[2, 3, 5],[(2,1), (11,1), (17,1), (137,1)],[(2,3), (3,1), (5,1), (7,1), (61,1)]⟩ certSub6 certSub7))

private lemma certMap_ok : certMap.allOk = true := by
  simp only [certMap, CertMap.allOk, certSub0_ok, certSub1_ok, certSub2_ok, certSub3_ok, certSub4_ok, certSub5_ok, certSub6_ok, certSub7_ok, Bool.and_true]
  decide +kernel

private lemma lift_of_checkCert {c : Cert} (hok : checkCert c = true) :
    ∃ m M,
      let T := ((c.n - 1) * (c.n + 1)).primeFactors.filter (fun p => ¬ p ∣ M)
      (1 ≤ m ∧ m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 11) ∧ m < c.n ∧ 0 < M ∧ Squarefree M ∧
      M ∣ (c.n - 1) * (c.n + 1) ∧ m % M = c.n % M ∧ m < 4 * M ∧
      3 * (∑ p ∈ T, (c.n / (M * p) + 1)) + 6 < (c.n - m) / M := by
  unfold checkCert at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn1, hn2⟩, hn5⟩, hn11⟩, hf1⟩, hf2⟩, hsort⟩, hsub⟩, hMpos⟩, h4M⟩, hmn⟩, hm1⟩, hm2⟩, hm5⟩, hm11⟩, hmmod⟩, hmlt⟩, hbud⟩
  set M := listProd c.mp
  set pfAll := dedupList (c.f1.map Prod.fst ++ c.f2.map Prod.fst)
  have hQ_pf : ((c.n - 1) * (c.n + 1)).primeFactors = pfAll.toFinset := by
    rw [Nat.primeFactors_mul (by omega) (by omega),
      primeFactors_of_facOk (by omega) hf1, primeFactors_of_facOk (by omega) hf2]
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, pfAll, dedupList_mem, List.mem_append]
  have hmp_nd : c.mp.Nodup := nodup_of_isSortedStrict hsort
  have hmp_pr : ∀ p ∈ c.mp, p.Prime ∧ p ∣ (c.n - 1) * (c.n + 1) := by
    intro p hp
    have hpf : p ∈ ((c.n - 1) * (c.n + 1)).primeFactors := by
      rw [hQ_pf, List.mem_toFinset]; exact hsub p hp
    have hm := Nat.mem_primeFactors.mp hpf
    exact ⟨hm.1, hm.2.1⟩
  have hM_sq : Squarefree M := squarefree_of_nodup_prime hmp_nd (fun p hp => (hmp_pr p hp).1)
  have hM_dvd : M ∣ (c.n - 1) * (c.n + 1) := listProd_dvd_of_nodup_mem hmp_nd hmp_pr
  set T := pfAll.filter (fun p => !(c.mp.contains p))
  have hT_eq : ((c.n - 1) * (c.n + 1)).primeFactors.filter (fun p => ¬ p ∣ M) = T.toFinset := by
    rw [hQ_pf]
    ext p
    simp only [Finset.mem_filter, List.mem_toFinset, T, List.mem_filter, Bool.not_eq_true',
      Bool.eq_false_iff, List.contains_eq_mem]
    constructor
    · rintro ⟨hp, hnd⟩
      exact ⟨hp, fun hpm => hnd (dvd_listProd_of_mem (of_decide_eq_true hpm))⟩
    · rintro ⟨hp, hnp⟩
      refine ⟨hp, fun hdvd => ?_⟩
      have hpp : p.Prime := (Nat.mem_primeFactors.mp (hQ_pf ▸ List.mem_toFinset.mpr hp)).1
      exact hnp (decide_eq_true (prime_mem_listProd_dvd hpp c.mp (fun r hr => (hmp_pr r hr).1) hdvd))
  have hT_nd : T.Nodup := by
    have hnd_dedup : ∀ l : List ℕ, (dedupList l).Nodup := by
      intro l
      have aux : ∀ ls acc : List ℕ, acc.Nodup →
          (ls.foldl (fun a y => if a.contains y then a else y :: a) acc).Nodup := by
        intro ls
        induction ls with
        | nil => intro acc ha; exact ha
        | cons y ys ih =>
          intro acc ha
          simp only [List.foldl_cons]
          split_ifs with hc
          · exact ih acc ha
          · exact ih (y :: acc) (List.nodup_cons.mpr ⟨by simpa [List.contains_eq_mem] using hc, ha⟩)
      exact aux l [] List.nodup_nil
    exact (hnd_dedup _).filter _
  have hfold_sum : T.foldl (fun a p => a + (c.n / (M * p) + 1)) 0 = ∑ p ∈ T.toFinset, (c.n / (M * p) + 1) := by
    have aux (ls : List ℕ) (acc : ℕ) (hnd : ls.Nodup) :
        ls.foldl (fun a p => a + (c.n / (M * p) + 1)) acc = acc + ∑ p ∈ ls.toFinset, (c.n / (M * p) + 1) := by
      induction ls generalizing acc with
      | nil => simp
      | cons x xs ih =>
        rw [List.nodup_cons] at hnd
        simp only [List.foldl_cons, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa [List.mem_toFinset] using hnd.1), ih _ hnd.2]
        omega
    simpa using aux T 0 hT_nd
  refine ⟨if 1 ≤ c.n % M && c.n % M != 2 && c.n % M != 5 && c.n % M != 11 then c.n % M
          else if c.n % M + M != 2 && c.n % M + M != 5 && c.n % M + M != 11 then c.n % M + M
          else if c.n % M + 2 * M != 2 && c.n % M + 2 * M != 5 && c.n % M + 2 * M != 11 then c.n % M + 2 * M
          else c.n % M + 3 * M, M, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at *
  refine ⟨⟨hm1, hm2, hm5, hm11⟩, hmn, hMpos, hM_sq, hM_dvd, hmmod, hmlt, ?_⟩
  rw [hT_eq, ← hfold_sum]
  simpa only [T, List.contains_eq_mem] using hbud

private def powModGo (m base exp acc : ℕ) : ℕ → ℕ
  | 0 => acc % m
  | fuel + 1 =>
    if exp == 0 then acc % m
    else
      let acc' := if exp % 2 == 1 then (acc * base) % m else acc
      powModGo m ((base * base) % m) (exp / 2) acc' fuel

private def powMod (b e m : ℕ) : ℕ :=
  if m == 0 then 0 else powModGo m (b % m) e 1 12

private lemma powMod_eq (b e m : ℕ) (hm : 0 < m) (he : e < 2 ^ 12) : powMod b e m = b ^ e % m := by
  have hgo : ∀ (fuel base exp acc : ℕ), exp < 2 ^ fuel →
      powModGo m base exp acc fuel = (acc * base ^ exp) % m := by
    intro fuel
    induction fuel with
    | zero =>
      intro base exp acc hexp
      have : exp = 0 := by omega
      subst this; simp [powModGo]
    | succ f ih =>
      intro base exp acc hexp
      unfold powModGo
      by_cases h0 : exp = 0
      · subst h0; simp
      · simp only [beq_iff_eq, h0, ite_false]
        have hhalf : exp / 2 < 2 ^ f := by
          have : (2 : ℕ) ^ (f + 1) = 2 * 2 ^ f := by ring
          omega
        have hpow : base ^ exp = base ^ (exp % 2) * (base * base) ^ (exp / 2) := by
          rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
        by_cases hodd : exp % 2 = 1
        · simp only [hodd, ite_true]
          rw [ih ((base * base) % m) (exp / 2) ((acc * base) % m) hhalf, hpow, hodd, pow_one]
          rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, mul_assoc]
        · have hev : exp % 2 = 0 := by omega
          simp only [hev, show (0 = 1) = False by decide, ite_false]
          rw [ih ((base * base) % m) (exp / 2) acc hhalf, hpow, hev, pow_zero, one_mul]
          rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
  unfold powMod
  simp only [beq_iff_eq, hm.ne', ite_false]
  rw [hgo 12 (b % m) e 1 he, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

private def crtStep (mod : ℕ) (roots : List ℕ) (p : ℕ) : List ℕ :=
  let pr := if p == 2 then [1] else [1, p - 1]
  let inv := powMod mod (p - 2) p
  roots.flatMap (fun r => pr.map (fun a =>
    let k := ((a + p - r % p) % p) * inv % p
    r + mod * k))

private def crtBuild : List ℕ → ℕ × List ℕ
  | [] => (1, [0])
  | p :: ps =>
    let (m, rs) := crtBuild ps
    (m * p, crtStep m rs p)

private lemma crtBuild_fst (ps : List ℕ) : (crtBuild ps).1 = listProd ps := by
  induction ps with
  | nil => simp [crtBuild, listProd]
  | cons p ps ih =>
    simp only [crtBuild, listProd]
    rw [ih, mul_comm]

private lemma crtBuild_complete (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, p.Prime)
    (hpb : ∀ p ∈ ps, p < 4096)
    (n : ℕ) (hdvd : ∀ p ∈ ps, p ∣ (n - 1) * (n + 1)) (hn1 : 1 ≤ n) :
    n % listProd ps ∈ (crtBuild ps).2 := by
  induction ps with
  | nil => simp [crtBuild, listProd, Nat.mod_one]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hp := hpr p (by simp)
    have hps_pr : ∀ r ∈ ps, r.Prime := fun r hr => hpr r (List.mem_cons_of_mem p hr)
    have hps_b : ∀ r ∈ ps, r < 4096 := fun r hr => hpb r (List.mem_cons_of_mem p hr)
    have hps_dvd : ∀ r ∈ ps, r ∣ (n - 1) * (n + 1) := fun r hr => hdvd r (List.mem_cons_of_mem p hr)
    have hr_mem : n % listProd ps ∈ (crtBuild ps).2 := ih hnd.2 hps_pr hps_b hps_dvd
    set m := listProd ps
    set r := n % m
    have hm_eq : (crtBuild ps).1 = m := crtBuild_fst ps
    have hcop : Nat.Coprime m p := by
      have aux : ∀ ls : List ℕ, (∀ x ∈ ls, x.Prime ∧ x ≠ p) → Nat.Coprime (listProd ls) p := by
        intro ls hls; induction ls with
        | nil => simp [listProd]
        | cons x xs ihx =>
          have hx := hls x (by simp)
          simpa [listProd] using ((Nat.coprime_primes hx.1 hp).mpr hx.2).mul_left (ihx (fun y hy => hls y (by simp [hy])))
      exact aux ps (fun x hx => ⟨hps_pr x hx, fun heq => hnd.1 (heq ▸ hx)⟩)
    have hpd : p ∣ n - 1 ∨ p ∣ n + 1 := hp.dvd_mul.mp (hdvd p (by simp))
    have ha_case : n % p = 1 % p ∨ n % p = (p - 1) % p := by
      rcases hpd with h1 | h2
      · left
        rcases h1 with ⟨c, hc⟩
        have hn_eq : n = 1 + p * c := by omega
        rw [hn_eq, Nat.add_mul_mod_self_left]
      · right
        rcases h2 with ⟨c, hc⟩
        have hc1 : 1 ≤ c := by have := hp.pos; nlinarith
        have hn_eq : n = (p - 1) + p * (c - 1) := by
          have h2p := hp.two_le
          have hmul : p * (c - 1) + p = p * c := by rw [← Nat.mul_succ]; congr 1; omega
          omega
        rw [hn_eq, Nat.add_mul_mod_self_left]
    set a := if p = 2 then 1 else if n % p = 1 then 1 else p - 1
    have ha_mem : a ∈ (if p == 2 then [1] else [1, p - 1]) := by
      by_cases h2 : p = 2
      · simp [a, h2]
      · simp only [a, h2, ite_false, beq_iff_eq]; split_ifs <;> simp
    have ha_mod : a % p = n % p := by
      by_cases h2 : p = 2
      · subst h2; simp only [a, ite_true]; rcases ha_case with h | h <;> simpa using h.symm
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        simp only [a, h2, ite_false]
        split_ifs with h1
        · rw [h1, Nat.mod_eq_of_lt (show 1 < p by omega)]
        · rcases ha_case with h | h
          · rw [Nat.mod_eq_of_lt (show 1 < p by omega)] at h; exact absurd h h1
          · exact h.symm
    have hfermat : (m * (m ^ (p - 2) % p)) % p = 1 := by
      have h1 : m * (m ^ (p - 2)) = m ^ (p - 1) := by
        rw [show p - 1 = (p - 2) + 1 by have := hp.two_le; omega, pow_succ']
      have hf : m ^ (p - 1) ≡ 1 [MOD p] := by
        have : Fact p.Prime := ⟨hp⟩
        have hndvd : ¬ p ∣ m := fun hd => hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_refl p)))
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        exact ZMod.pow_card_sub_one_eq_one (by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hndvd)
      have h1lt : 1 < p := by have := hp.two_le; omega
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1lt] at hf
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h1, hf]
    have hinv_eq : powMod m (p - 2) p = m ^ (p - 2) % p := by
      have hp_lt : p < 4096 := hpb p (by simp)
      exact powMod_eq m (p - 2) p hp.pos (by omega)
    set k := ((a + p - r % p) % p) * (m ^ (p - 2) % p) % p
    set cand := r + m * k
    have hm_pos : 0 < m := listProd_pos (fun x hx => (hps_pr x hx).pos)
    have hc_lt : cand < m * p := by
      have hrl : r < m := Nat.mod_lt n hm_pos
      have hkl : k + 1 ≤ p := Nat.mod_lt _ hp.pos
      calc r + m * k < m + m * k := by omega
        _ = m * (k + 1) := by ring
        _ ≤ m * p := Nat.mul_le_mul_left m hkl
    have hc_mod_m : cand ≡ n [MOD m] := by
      rw [Nat.ModEq]
      have hrl : r < m := Nat.mod_lt n hm_pos
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrl]
    have hc_mod_p : cand ≡ n [MOD p] := by
      have h1lt : 1 < p := by have := hp.two_le; omega
      have hstep : m * k ≡ a + p - r % p [MOD p] :=
        calc m * k ≡ m * (((a + p - r % p) % p) * (m ^ (p - 2) % p)) [MOD p] :=
              Nat.ModEq.mul_left m (Nat.mod_modEq _ _)
          _ = (m * (m ^ (p - 2) % p)) * ((a + p - r % p) % p) := by ring
          _ ≡ 1 * ((a + p - r % p) % p) [MOD p] :=
              Nat.ModEq.mul_right _ (by rw [Nat.ModEq, hfermat, Nat.mod_eq_of_lt h1lt])
          _ ≡ a + p - r % p [MOD p] := by simpa using Nat.mod_modEq _ _
      have htot : cand ≡ r % p + (a + p - r % p) [MOD p] :=
        Nat.ModEq.add (Nat.mod_modEq r p).symm hstep
      have hsum : r % p + (a + p - r % p) = a + p := by have := Nat.mod_lt r hp.pos; omega
      rw [hsum] at htot
      rw [Nat.ModEq] at htot ⊢
      rw [htot, Nat.add_mod_right, ha_mod]
    have hc_both : cand ≡ n [MOD m * p] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hc_mod_m, hc_mod_p⟩
    have hc_eq : cand = n % (p * m) := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hc_lt] at hc_both
      rw [mul_comm] at hc_both; exact hc_both
    simp only [crtBuild, hm_eq, crtStep, listProd]
    rw [List.mem_flatMap]
    refine ⟨r, hr_mem, ?_⟩
    rw [List.mem_map]
    exact ⟨a, ha_mem, by simpa [cand, k, r, m, hinv_eq] using hc_eq⟩

private def checkHitsAux (mod hi : ℕ) (n : ℕ) (fuel : ℕ) : Bool :=
  match fuel with
  | 0 => hi ≤ n
  | fuel + 1 =>
    if hi ≤ n then true
    else
      let ok := (n == 2 || n == 5 || n == 11 || seedList.contains n || (certMap.lookup n).isSome)
      ok && checkHitsAux mod hi (n + mod) fuel

private lemma checkHitsAux_sound (mod hi n fuel : ℕ) (_hm : 0 < mod)
    (hok : checkHitsAux mod hi n fuel = true) :
    ∀ x, n ≤ x → x < hi → x % mod = n % mod →
      x = 2 ∨ x = 5 ∨ x = 11 ∨ x ∈ seedList ∨ (certMap.lookup x).isSome := by
  induction fuel generalizing n with
  | zero =>
    unfold checkHitsAux at hok; simp only [decide_eq_true_eq] at hok; intro x h1 h2; omega
  | succ f ih =>
    unfold checkHitsAux at hok
    by_cases hhi : hi ≤ n
    · intro x h1 h2; omega
    · simp only [hhi, ite_false, Bool.and_eq_true] at hok
      intro x h1 h2 hmod
      by_cases hxn : x = n
      · subst hxn
        have hh := hok.1
        simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at hh
        rcases hh with (((h | h) | h) | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · have hge : n + mod ≤ x := by
          have hdvd : mod ∣ x - n := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
          rcases hdvd with ⟨k, hk⟩
          have hk1 : 1 ≤ k := by
            by_contra hk0; have : k = 0 := by omega
            subst this; omega
          have := Nat.mul_le_mul_left mod hk1
          omega
        exact ih (n + mod) hok.2 x hge h2 (by rwa [Nat.add_mod_right])

private def checkCRTLeaf (known : List ℕ) (lo hi : ℕ) : Bool :=
  let (mod, roots) := crtBuild known
  0 < mod &&
  known.all (fun p => p < 4096) &&
  roots.all (fun r =>
    let first := lo + ((r + mod - lo % mod) % mod)
    checkHitsAux mod hi first ((hi - first) / mod + 1))

private lemma checkCRTLeaf_sound (known : List ℕ) (lo hi : ℕ)
    (hnd : known.Nodup) (hpr : ∀ p ∈ known, p.Prime)
    (hok : checkCRTLeaf known lo hi = true) :
    ∀ n, lo ≤ n → n < hi → 1 ≤ n → n ≠ 2 → n ≠ 5 → n ≠ 11 → n ∉ seedList →
      (∀ p ∈ known, p ∣ (n - 1) * (n + 1)) → (certMap.lookup n).isSome := by
  unfold checkCRTLeaf at hok
  cases hcb : crtBuild known with
  | mk mod roots =>
    simp only [hcb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    have hmod_eq : mod = listProd known := by
      have := crtBuild_fst known; rw [hcb] at this; exact this
    intro n hlo hhi hn1 hn2 hn5 hn11 hnseed hdvd
    have hr_mem : n % mod ∈ roots := by
      have := crtBuild_complete known hnd hpr hok.1.2 n hdvd hn1
      rw [hcb, ← hmod_eq] at this; exact this
    have hall := hok.2 (n % mod) hr_mem
    set first := lo + (((n % mod) + mod - lo % mod) % mod)
    have hmod_f : first % mod = n % mod := by
      have h1 : lo % mod + ((n % mod) + mod - lo % mod) = n % mod + mod := by
        have := Nat.mod_lt lo hok.1.1; omega
      have htot : lo + (((n % mod) + mod - lo % mod) % mod) ≡ lo % mod + ((n % mod) + mod - lo % mod) [MOD mod] :=
        Nat.ModEq.add (Nat.mod_modEq lo mod).symm (Nat.mod_modEq _ mod)
      rw [h1] at htot
      rw [Nat.ModEq] at htot
      simpa [first, Nat.add_mod_right, Nat.mod_mod] using htot
    have hnm_ge_first : first ≤ n := by
      have hlt_off : ((n % mod) + mod - lo % mod) % mod < mod := Nat.mod_lt _ hok.1.1
      by_contra hgt
      have hlt_fn : first - n < mod := by omega
      have h1 : n % mod = first % mod := hmod_f.symm
      have hd : mod ∣ first - n := (Nat.modEq_iff_dvd' (by omega)).mp h1
      rcases hd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra hk0; have : k = 0 := by omega
        subst this; omega
      have := Nat.mul_le_mul_left mod hk1
      omega
    have hres := checkHitsAux_sound mod hi first ((hi - first) / mod + 1) hok.1.1 hall n hnm_ge_first hhi hmod_f.symm
    rcases hres with rfl | rfl | rfl | hs | hs
    · exact absurd rfl hn2
    · exact absurd rfl hn5
    · exact absurd rfl hn11
    · exact absurd hs hnseed
    · exact hs

private inductive H2Tree where
  | imp
  | ana (k t : ℕ)
  | crt
  | spN (mid : ℕ) (l r : H2Tree)
  | spP (yes no : H2Tree)

private def checkAna (known : List ℕ) (ai lo hi k t : ℕ) : Bool :=
  let kp := known.take k
  let skip := known.drop k
  let M := listProd kp
  let full := listProd known
  let bt := skip ++ (smallPrimes.drop ai).take t
  let ext := (smallPrimes.drop ai).take (t + 1)
  let D := listProd bt
  k ≤ known.length &&
  ai + t + 1 ≤ smallPrimes.length &&
  0 < M && 4 * M < lo && 0 < full && 0 < D &&
  hi * hi ≤ full * listProd ext &&
  3 * lo * (bt.foldl (fun a p => a + D / p) 0) + (3 * bt.length + 10) * M * D ≤ lo * D

private def checkTree (known : List ℕ) (ai lo hi : ℕ) : H2Tree → Bool
  | .imp => hi * hi ≤ listProd known
  | .ana k t => checkAna known ai lo hi k t
  | .crt => checkCRTLeaf known lo hi
  | .spN mid l r =>
    lo < mid && mid < hi &&
    checkTree known ai lo mid l &&
    checkTree known ai mid hi r
  | .spP yes no =>
    ai + 1 < smallPrimes.length &&
    match smallPrimes[ai]? with
    | some p => checkTree (known ++ [p]) (ai + 1) lo hi yes && checkTree known (ai + 1) lo hi no
    | none => false

private lemma checkTree_sound (known : List ℕ) (ai lo hi : ℕ) (tr : H2Tree)
    (hok : checkTree known ai lo hi tr = true)
    (hnd : known.Nodup) (hpr : ∀ p ∈ known, p.Prime)
    (n : ℕ) (hlo : lo ≤ n) (hhi : n < hi)
    (hn1 : 1 ≤ n) (hn2 : n ≠ 2) (hn5 : n ≠ 5) (hn11 : n ≠ 11) (hnseed : n ∉ seedList)
    (hknown_dvd : ∀ p ∈ known, p ∣ (n - 1) * (n + 1))
    (hcov : ∀ p ∈ ((n - 1) * (n + 1)).primeFactors, p ∈ known ∨ (∃ h : ai < smallPrimes.length, smallPrimes[ai] ≤ p)) :
    ∃ m M,
      let T := ((n - 1) * (n + 1)).primeFactors.filter (fun p => ¬ p ∣ M)
      (1 ≤ m ∧ m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 11) ∧ m < n ∧ 0 < M ∧ Squarefree M ∧
      M ∣ (n - 1) * (n + 1) ∧ m % M = n % M ∧ m < 4 * M ∧
      3 * (∑ p ∈ T, (n / (M * p) + 1)) + 6 < (n - m) / M := by
  have hQ_pos : 0 < (n - 1) * (n + 1) := by
    have hne1 : n ≠ 1 := fun h1 => hnseed (h1 ▸ (by decide +kernel : 1 ∈ seedList))
    have : 2 ≤ n := by omega
    exact Nat.mul_pos (by omega) (by omega)
  have hQ_lt_hi : ∀ m_hi, n < m_hi → (n - 1) * (n + 1) < m_hi * m_hi := fun m_hi hlt => by
    have : (n - 1) * (n + 1) + 1 = n * n := by zify [show 1 ≤ n by omega]; ring
    nlinarith
  have aux_ind : ∀ (tr0 : H2Tree) (known : List ℕ) (ai lo hi : ℕ),
    checkTree known ai lo hi tr0 = true →
    known.Nodup → (∀ p ∈ known, p.Prime) → lo ≤ n → n < hi →
    (∀ p ∈ known, p ∣ (n - 1) * (n + 1)) →
    (∀ p ∈ ((n - 1) * (n + 1)).primeFactors, p ∈ known ∨ (∃ h : ai < smallPrimes.length, smallPrimes[ai] ≤ p)) →
    ∃ m M,
      let T := ((n - 1) * (n + 1)).primeFactors.filter (fun p => ¬ p ∣ M)
      (1 ≤ m ∧ m ≠ 2 ∧ m ≠ 5 ∧ m ≠ 11) ∧ m < n ∧ 0 < M ∧ Squarefree M ∧
      M ∣ (n - 1) * (n + 1) ∧ m % M = n % M ∧ m < 4 * M ∧
      3 * (∑ p ∈ T, (n / (M * p) + 1)) + 6 < (n - m) / M := by
    intro tr0
    induction tr0 with
  | imp =>
    intro known ai lo hi hok hnd hpr hlo hhi hknown_dvd hcov
    exfalso
    unfold checkTree at hok; simp only [decide_eq_true_eq] at hok
    have hd : listProd known ∣ (n - 1) * (n + 1) :=
      listProd_dvd_of_nodup_mem hnd (fun p hp => ⟨hpr p hp, hknown_dvd p hp⟩)
    have hle := Nat.le_of_dvd hQ_pos hd
    have hQ_lt := hQ_lt_hi hi hhi
    omega
  | crt =>
    intro known ai lo hi hok hnd hpr hlo hhi hknown_dvd hcov
    unfold checkTree at hok
    have hsome := checkCRTLeaf_sound known lo hi hnd hpr hok n hlo hhi hn1 hn2 hn5 hn11 hnseed hknown_dvd
    cases hl : certMap.lookup n with
    | none => simp [hl] at hsome
    | some c =>
      have ⟨hcn, hcc⟩ := certMap.lookup_ok n c certMap_ok hl
      rw [← hcn]; exact lift_of_checkCert hcc
  | spN mid l r ihl ihr =>
    intro known ai lo hi hok hnd hpr hlo hhi hknown_dvd hcov
    unfold checkTree at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    by_cases hnm : n < mid
    · exact ihl known ai lo mid hok.1.2 hnd hpr hlo hnm hknown_dvd hcov
    · exact ihr known ai mid hi hok.2 hnd hpr (by omega) hhi hknown_dvd hcov
  | spP yes no ihy ihn =>
    intro known ai lo hi hok hnd hpr hlo hhi hknown_dvd hcov
    unfold checkTree at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨hai1, hmatch⟩
    have hai : ai < smallPrimes.length := by omega
    rw [List.getElem?_eq_getElem hai] at hmatch
    dsimp only at hmatch
    simp only [Bool.and_eq_true] at hmatch
    set p := smallPrimes[ai]
    have hp_pr : p.Prime := smallPrimes_prime p (List.getElem_mem hai)
    by_cases hp_in : p ∣ (n - 1) * (n + 1)
    · by_cases hpmem : p ∈ known
      · refine ihn known (ai + 1) lo hi hmatch.2 hnd hpr hlo hhi hknown_dvd ?_
        intro q hq
        rcases hcov q hq with hqk | ⟨_, hge⟩
        · exact Or.inl hqk
        · by_cases hqp : q = p
          · exact Or.inl (hqp ▸ hpmem)
          · right; refine ⟨hai1, ?_⟩
            by_contra hlt
            exact smallPrimes_complete ai hai1 q (Nat.mem_primeFactors.mp hq).1 (by omega) (by omega)
      · have hnd' : (known ++ [p]).Nodup := List.nodup_append.mpr ⟨hnd, List.nodup_singleton p, by intro a ha b hb; rw [List.mem_singleton.mp hb]; exact fun heq => hpmem (heq ▸ ha)⟩
        have hpr' : ∀ q ∈ known ++ [p], q.Prime := by
          intro q hq; rcases List.mem_append.mp hq with h1 | h2
          · exact hpr q h1
          · simpa using (List.mem_singleton.mp h2 ▸ hp_pr)
        have hdvd' : ∀ q ∈ known ++ [p], q ∣ (n - 1) * (n + 1) := by
          intro q hq; rcases List.mem_append.mp hq with h1 | h2
          · exact hknown_dvd q h1
          · simpa using (List.mem_singleton.mp h2 ▸ hp_in)
        have hcov' : ∀ q ∈ ((n - 1) * (n + 1)).primeFactors,
            q ∈ known ++ [p] ∨ (∃ h : ai + 1 < smallPrimes.length, smallPrimes[ai + 1] ≤ q) := by
          intro q hq
          rcases hcov q hq with hqk | ⟨_, hge⟩
          · exact Or.inl (List.mem_append_left _ hqk)
          · by_cases hqp : q = p
            · exact Or.inl (List.mem_append_right _ (by simp [hqp]))
            · right; refine ⟨hai1, ?_⟩
              by_contra hlt
              exact smallPrimes_complete ai hai1 q (Nat.mem_primeFactors.mp hq).1 (by omega) (by omega)
        exact ihy (known ++ [p]) (ai + 1) lo hi hmatch.1 hnd' hpr' hlo hhi hdvd' hcov'
    · refine ihn known (ai + 1) lo hi hmatch.2 hnd hpr hlo hhi hknown_dvd ?_
      intro q hq
      rcases hcov q hq with hqk | ⟨_, hge⟩
      · exact Or.inl hqk
      · by_cases hqp : q = p
        · exfalso; exact hp_in (hqp ▸ (Nat.mem_primeFactors.mp hq).2.1)
        · right; refine ⟨hai1, ?_⟩
          by_contra hlt
          exact smallPrimes_complete ai hai1 q (Nat.mem_primeFactors.mp hq).1 (by omega) (by omega)
  | ana k t =>
    intro known ai lo hi hok hnd hpr hlo hhi hknown_dvd hcov
    have hQ_lt := hQ_lt_hi hi hhi
    unfold checkTree checkAna at hok
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨hk_le, hait⟩, hM_pos⟩, h4M⟩, hfull_pos⟩, hD_pos⟩, hhi_le⟩, hbud_nat⟩
    set kp := known.take k
    set skip := known.drop k
    have hks : kp ++ skip = known := List.take_append_drop k known
    have hkp_nd : kp.Nodup := (hks ▸ hnd).of_append_left
    have hskip_nd : skip.Nodup := (hks ▸ hnd).of_append_right
    have hkp_pr : ∀ p ∈ kp, p.Prime ∧ p ∣ (n - 1) * (n + 1) :=
      fun p hp => ⟨hpr p (hks ▸ List.mem_append_left _ hp), hknown_dvd p (hks ▸ List.mem_append_left _ hp)⟩
    set M := listProd kp
    have hM_sq : Squarefree M := squarefree_of_nodup_prime hkp_nd (fun p hp => (hkp_pr p hp).1)
    have hM_dvd : M ∣ (n - 1) * (n + 1) := listProd_dvd_of_nodup_mem hkp_nd hkp_pr
    have h4Mn : 4 * M < n := lt_of_lt_of_le h4M hlo
    obtain ⟨m, hm_elig, hmn, hm_mod, hm_lt⟩ := exists_good_m n M hM_pos h4Mn
    refine ⟨m, M, hm_elig, hmn, hM_pos, hM_sq, hM_dvd, hm_mod, hm_lt, ?_⟩
    set Tset := ((n - 1) * (n + 1)).primeFactors.filter (fun p => ¬ p ∣ M)
    set Rset := Tset.filter (fun p => p ∉ skip)
    set R := Rset.sort (· ≤ ·)
    have hR_nd : R.Nodup := Rset.sort_nodup (· ≤ ·)
    have hR_pair_le : R.Pairwise (· ≤ ·) := Rset.pairwise_sort (· ≤ ·)
    have hR_pair : R.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hle := List.pairwise_iff_getElem.mp hR_pair_le i j hi hj hij
      have hne : R[i] ≠ R[j] := fun heq => by
        have hinj := (List.nodup_iff_injective_getElem.mp hR_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
        have : i = j := by simpa using congrArg Fin.val hinj
        omega
      omega
    have hR_mem : ∀ p, p ∈ R ↔ p ∈ Rset := fun p => Rset.mem_sort (· ≤ ·)
    have hR_pr : ∀ p ∈ R, p.Prime := fun p hp =>
      (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ((hR_mem p).mp hp)).1).1).1
    have hR_ge : ∀ p ∈ R, smallPrimes[ai]'(by omega) ≤ p := by
      intro p hp
      have hf1 := Finset.mem_filter.mp ((hR_mem p).mp hp)
      have hf2 := Finset.mem_filter.mp hf1.1
      rcases hcov p hf2.1 with hpk | ⟨_, hge⟩
      · exfalso
        rw [← hks, List.mem_append] at hpk
        rcases hpk with h1 | h2
        · exact hf2.2 (dvd_listProd_of_mem h1)
        · exact hf1.2 h2
      · exact hge
    have hR_disj : List.Disjoint known R := by
      intro p hpk hpr'
      have hf1 := Finset.mem_filter.mp ((hR_mem p).mp hpr')
      have hf2 := Finset.mem_filter.mp hf1.1
      rw [← hks, List.mem_append] at hpk
      rcases hpk with h1 | h2
      · exact hf2.2 (dvd_listProd_of_mem h1)
      · exact hf1.2 h2
    have hprod_R_lt : listProd R < listProd ((smallPrimes.drop ai).take (t + 1)) := by
      have hdvd_both : listProd (known ++ R) ∣ (n - 1) * (n + 1) := by
        apply listProd_dvd_of_nodup_mem (List.nodup_append.mpr ⟨hnd, hR_nd, fun a ha b hb hab => hR_disj ha (hab ▸ hb)⟩)
        intro p hp
        rcases List.mem_append.mp hp with h1 | h2
        · exact ⟨hpr p h1, hknown_dvd p h1⟩
        · have hf := Finset.mem_filter.mp (Finset.mem_filter.mp ((hR_mem p).mp h2)).1
          have hm := Nat.mem_primeFactors.mp hf.1
          exact ⟨hm.1, hm.2.1⟩
      rw [listProd_append] at hdvd_both
      have hle_Q := Nat.le_of_dvd hQ_pos hdvd_both
      have h1 : listProd known * listProd R < listProd known * listProd ((smallPrimes.drop ai).take (t + 1)) := by
        omega
      exact lt_of_mul_lt_mul_left h1 (Nat.zero_le _)
    have ⟨hR_len, hR_inv⟩ := tail_bound_from_primes R ai t (by omega) hR_pair hR_pr hR_ge (by omega) hprod_R_lt
    set bt := skip ++ (smallPrimes.drop ai).take t
    have hT_sub : Tset ⊆ skip.toFinset ∪ R.toFinset := by
      intro p hp
      rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, hR_mem]
      by_cases hs : p ∈ skip
      · exact Or.inl hs
      · exact Or.inr (Finset.mem_filter.mpr ⟨hp, hs⟩)
    have hcard_le : Tset.card ≤ bt.length := by
      calc Tset.card ≤ (skip.toFinset ∪ R.toFinset).card := Finset.card_le_card hT_sub
        _ ≤ skip.toFinset.card + R.toFinset.card := Finset.card_union_le _ _
        _ = skip.length + R.length := by rw [List.toFinset_card_of_nodup hskip_nd, List.toFinset_card_of_nodup hR_nd]
        _ ≤ skip.length + t := by omega
        _ = bt.length := by simp [bt, List.length_take, List.length_drop]; omega
    have hsinv_le : ∑ p ∈ Tset, (1 : ℚ) / p ≤ invSumQ bt := by
      have hunion_le : ∑ p ∈ skip.toFinset ∪ R.toFinset, (1 : ℚ) / p ≤
          ∑ p ∈ skip.toFinset, (1 : ℚ) / p + ∑ p ∈ R.toFinset, (1 : ℚ) / p := by
        have hui := Finset.sum_union_inter (s₁ := skip.toFinset) (s₂ := R.toFinset) (f := fun p => (1 : ℚ) / p)
        have hnn : 0 ≤ ∑ p ∈ skip.toFinset ∩ R.toFinset, (1 : ℚ) / p := Finset.sum_nonneg (fun _ _ => by positivity)
        linarith
      calc ∑ p ∈ Tset, (1 : ℚ) / p
          ≤ ∑ p ∈ skip.toFinset ∪ R.toFinset, (1 : ℚ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun _ _ _ => by positivity)
        _ ≤ ∑ p ∈ skip.toFinset, (1 : ℚ) / p + ∑ p ∈ R.toFinset, (1 : ℚ) / p := hunion_le
        _ = invSumQ skip + invSumQ R := by
            rw [← invSumQ_eq_finset_sum hskip_nd, ← invSumQ_eq_finset_sum hR_nd]
        _ ≤ invSumQ skip + invSumQ ((smallPrimes.drop ai).take t) := by linarith
        _ = invSumQ bt := (invSumQ_append skip _).symm
    have hbt_pos : ∀ p ∈ bt, 0 < p := by
      intro p hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact (hpr p (hks ▸ List.mem_append_right _ h1)).pos
      · exact smallPrimes_pos p (List.mem_of_mem_drop (List.mem_of_mem_take h2))
    have hfold_bt := foldl_div_eq_invSumQ bt (listProd bt) hD_pos hbt_pos (fun p hp => dvd_listProd_of_mem hp)
    have hbud_q : 3 * (lo : ℚ) * ((listProd bt : ℚ) * invSumQ bt) +
        (3 * (bt.length : ℚ) + 10) * (M : ℚ) * (listProd bt : ℚ) ≤ (lo : ℚ) * (listProd bt : ℚ) := by
      rw [← hfold_bt]; exact_mod_cast hbud_nat
    have hbud_div : 3 * invSumQ bt * ((lo : ℚ) / M) + (3 * (bt.length : ℚ) + 10) ≤ (lo : ℚ) / M := by
      have hDp : (0 : ℚ) < (listProd bt : ℚ) := Nat.cast_pos.mpr hD_pos
      have hMp : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
      have hcancel : 3 * (lo : ℚ) * invSumQ bt + (3 * (bt.length : ℚ) + 10) * (M : ℚ) ≤ (lo : ℚ) := by
        nlinarith
      rw [le_div_iff₀ hMp]
      have hrm : (3 * invSumQ bt * ((lo : ℚ) / M) + (3 * (bt.length : ℚ) + 10)) * (M : ℚ) =
          3 * (lo : ℚ) * invSumQ bt + (3 * (bt.length : ℚ) + 10) * (M : ℚ) := by
        field_simp
      linarith
    have hsinv_3 : 3 * (∑ p ∈ Tset, (1 : ℚ) / p) ≤ 3 * invSumQ bt := by linarith
    have hterm : (3 * invSumQ bt) * ((n : ℚ) / M) + (3 * (Tset.card : ℚ) + 10) ≤ (n : ℚ) / M := by
      have h1 : 3 * invSumQ bt ≤ 1 := by
        have hlo_p : (0 : ℚ) < (lo : ℚ) / M := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hM_pos)
        nlinarith
      have hdiff : (lo : ℚ) / M ≤ (n : ℚ) / M := by
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hlo) (by positivity)
      have hcl : (Tset.card : ℚ) ≤ (bt.length : ℚ) := by exact_mod_cast hcard_le
      nlinarith
    have hfinal := budget_of_rat_bound (T := Tset.toList) (c := 3 * invSumQ bt) hM_pos hm_mod hm_lt hmn
      (by rw [Finset.toList_toFinset]; exact hsinv_3)
      (by rw [Finset.toList_toFinset]; exact hterm)
    rw [Finset.toList_toFinset] at hfinal
    exact hfinal
  exact aux_ind tr known ai lo hi hok hnd hpr hlo hhi hknown_dvd hcov

private structure RootEntry where
  known : List ℕ
  ai : ℕ
  lo : ℕ
  hi : ℕ
  tree : H2Tree

private def rootEntries : List RootEntry :=
  [
    ⟨[2], 1, 276, 552, (.spP (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 2)))))))) (.spP .crt (.ana 2 3)))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 2))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.ana 1 3)))) (.ana 1 4))))⟩,
    ⟨[3], 2, 276, 828, (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 2)))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 3))))) (.spP (.spP .crt (.ana 1 3)) (.ana 1 4))))⟩,
    ⟨[2, 3], 2, 552, 1656, (.spP (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))))) (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 2))))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 3))))) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))))⟩,
    ⟨[5], 3, 276, 1380, (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 2)))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 3))))) (.spP (.spP .crt (.spP .crt (.ana 1 3))) (.ana 1 4))))⟩,
    ⟨[2, 5], 3, 552, 2760, (.spP (.spP .crt (.spN 1234 (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 2))))) (.spN 1845 (.spP .crt (.spP .crt (.ana 2 3))) (.spP .crt (.spP .crt (.ana 2 3)))))) (.spP (.spN 1234 (.spP .crt (.spP .crt (.spP .crt (.ana 2 2)))) (.spN 1845 .crt (.ana 2 3))) (.spN 1234 (.spP .crt (.ana 2 3)) (.ana 2 4))))⟩,
    ⟨[3, 5], 3, 828, 4140, (.spP (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))))) (.spN 1851 (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 2))))) (.spN 2768 (.spP .crt (.spP .crt (.ana 2 3))) (.spP .crt (.spP .crt (.ana 2 3)))))) (.spP (.spN 1851 (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 2))))) (.spN 2768 (.spP .crt (.ana 2 3)) (.spP .crt (.ana 2 3)))) (.spN 1851 (.spP (.spP .crt (.spP .crt (.ana 2 2))) (.ana 2 4)) (.ana 2 4))))⟩,
    ⟨[2, 3, 5], 3, 1656, 8280, (.spP (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))))) (.spN 3702 (.spN 2475 (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 3 2))))) (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 3 3)))))) (.spN 5536 (.spP .crt (.spP .crt (.ana 3 3))) (.spP .crt (.spP .crt (.ana 3 3)))))) (.spP (.spN 3702 (.spN 2475 .crt (.spP .crt (.spP .crt (.ana 3 3)))) (.spN 5536 (.spP .crt (.ana 3 3)) (.spP .crt (.ana 3 3)))) (.spN 3702 (.spN 2475 (.spP .crt (.ana 3 3)) (.ana 3 4)) (.ana 3 4))))⟩,
    ⟨[7], 4, 276, 1932, (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 2))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 2))))) (.spP (.spP .crt (.spP .crt (.ana 1 2))) (.spP (.spP .crt (.ana 1 2)) (.ana 1 3)))))⟩,
    ⟨[2, 7], 4, 552, 3864, (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 3)))))))) (.spN 1460 (.spP .crt (.ana 2 3)) (.ana 2 4)))⟩,
    ⟨[3, 7], 4, 828, 5796, (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 3)))))))) (.spN 2190 (.spN 1346 (.spP .crt (.ana 2 3)) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))) (.ana 2 4)))⟩,
    ⟨[2, 3, 7], 4, 1656, 11592, (.spP (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))))) (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 3)))))))) (.spN 4381 (.spN 2693 (.spP .crt (.ana 3 3)) (.spP (.spP .crt (.ana 3 3)) (.ana 3 4))) (.spN 7126 (.ana 3 4) (.ana 3 5))))⟩,
    ⟨[5, 7], 4, 1380, 9660, (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 1 3)))))))) (.spN 3651 (.spN 2244 (.spP .crt (.ana 2 3)) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))) (.ana 2 4)))⟩,
    ⟨[2, 5, 7], 4, 2760, 19320, (.spP (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))))) (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 3)))))))) (.spN 7302 (.spN 4489 (.spP .crt (.spP .crt (.ana 3 3))) (.spP (.spP .crt (.ana 3 3)) (.ana 3 4))) (.spN 11877 (.ana 3 4) (.ana 3 5))))⟩,
    ⟨[3, 5, 7], 4, 4140, 28980, (.spP (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt))))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 2 2))))))) (.spP .crt (.spP .crt (.ana 2 3)))))))) (.spN 10953 (.spN 6733 (.spP (.spP .crt (.spP .crt (.spP .crt (.ana 3 2)))) (.spP (.spP .crt (.spP .crt (.ana 3 2))) (.spP .crt (.ana 3 3)))) (.spP (.spP .crt (.ana 3 3)) (.ana 3 4))) (.spN 17816 (.spP (.spP .crt (.ana 3 3)) (.ana 3 4)) (.ana 3 5))))⟩,
    ⟨[2, 3, 5, 7], 4, 8280, 57960, (.spP (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt))))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt)))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt .crt))))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 3 2))))))) (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 3 2))))) (.spP .crt (.ana 3 3)))))))) (.spN 21906 (.spN 13467 (.spP (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.spP .crt (.ana 3 3)))))) (.spP (.spP .crt (.spP .crt (.ana 3 3))) (.spP (.spP .crt (.ana 4 3)) (.ana 4 4)))) (.spP (.spP .crt (.ana 4 3)) (.ana 4 4))) (.spN 35632 (.spP (.spP .crt (.ana 4 4)) (.ana 4 4)) (.ana 4 5))))⟩,
    ⟨[11], 5, 276, 3036, (.spN 915 (.ana 0 3) (.ana 1 4))⟩,
    ⟨[2, 11], 5, 552, 6072, (.spN 1830 (.spP .crt (.ana 1 3)) (.ana 2 4))⟩,
    ⟨[3, 11], 5, 828, 9108, (.spN 2746 (.spN 1507 (.ana 1 3) (.spP (.spP .crt (.ana 1 3)) (.ana 1 4))) (.ana 2 4))⟩,
    ⟨[2, 3, 11], 5, 1656, 18216, (.spN 5492 (.spN 3015 (.spP .crt (.ana 2 3)) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))) (.spN 10002 (.ana 3 4) (.ana 3 5)))⟩,
    ⟨[5, 11], 5, 1380, 15180, (.spN 4576 (.spN 2512 (.spP .crt (.ana 1 3)) (.spP (.spP .crt (.ana 1 3)) (.ana 1 4))) (.spN 8334 (.ana 2 4) (.ana 2 5)))⟩,
    ⟨[2, 5, 11], 5, 2760, 30360, (.spN 9153 (.spN 5026 (.spP .crt (.ana 2 4)) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))) (.spN 16669 (.ana 3 4) (.ana 3 5)))⟩,
    ⟨[3, 5, 11], 5, 4140, 45540, (.spN 13730 (.spN 7539 (.spP (.spP .crt (.ana 2 3)) (.ana 2 4)) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))) (.spN 25005 (.spP (.spP .crt (.ana 3 3)) (.ana 3 4)) (.ana 3 5)))⟩,
    ⟨[2, 3, 5, 11], 5, 8280, 91080, (.spN 27461 (.spN 15079 (.spP (.spP .crt (.ana 3 3)) (.ana 3 4)) (.spP (.spP .crt (.ana 3 3)) (.ana 3 4))) (.spN 50011 (.spP (.spP .crt (.spP .crt (.ana 4 3))) (.ana 4 5)) (.ana 4 5)))⟩,
    ⟨[7, 11], 5, 1932, 21252, (.spN 6407 (.spN 3518 (.spP .crt (.ana 1 3)) (.spP (.spP .crt (.ana 1 3)) (.ana 1 4))) (.spN 11668 (.ana 2 4) (.ana 2 5)))⟩,
    ⟨[2, 7, 11], 5, 3864, 42504, (.spN 12815 (.spN 7036 (.spP .crt (.ana 2 4)) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))) (.spN 23338 (.spP (.spP .crt (.ana 3 3)) (.ana 3 4)) (.ana 3 5)))⟩,
    ⟨[3, 7, 11], 5, 5796, 63756, (.spN 19223 (.spN 10555 (.spP (.spP .crt (.ana 2 3)) (.ana 2 4)) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))) (.spN 35008 (.spP (.spP .crt (.spP .crt (.ana 3 3))) (.ana 3 4)) (.ana 3 5)))⟩,
    ⟨[2, 3, 7, 11], 5, 11592, 127512, (.spN 38446 (.spN 21110 (.spP (.spP .crt (.ana 3 3)) (.ana 3 4)) (.spP (.spP .crt (.ana 3 3)) (.ana 3 4))) (.spN 70016 (.spP (.spP .crt (.spP .crt (.ana 4 4))) (.ana 4 5)) (.ana 4 5)))⟩,
    ⟨[5, 7, 11], 5, 9660, 106260, (.spN 32038 (.spN 17592 (.spP (.spP .crt (.ana 2 3)) (.ana 2 4)) (.spP (.spP .crt (.ana 2 3)) (.ana 2 4))) (.spN 58346 (.spP (.spP .crt (.spP .crt (.ana 3 3))) (.ana 3 5)) (.ana 3 5)))⟩,
    ⟨[2, 5, 7, 11], 5, 19320, 212520, (.spN 64077 (.spN 35184 (.spP (.spP .crt (.ana 3 3)) (.ana 3 4)) (.spP (.spP .crt (.spP .crt (.ana 3 3))) (.ana 3 4))) (.spN 116694 (.spP (.spP .crt (.spP .crt (.ana 4 4))) (.ana 4 5)) (.ana 4 5)))⟩,
    ⟨[3, 5, 7, 11], 5, 28980, 318780, (.spN 96115 (.spN 52777 (.spP (.spP .crt (.ana 3 3)) (.ana 3 4)) (.spP (.spP .crt (.spP .crt (.ana 3 3))) (.ana 3 5))) (.spN 175041 (.spP (.spP .crt (.spP .crt (.ana 4 4))) (.ana 4 5)) (.spP (.spP (.spP .crt (.ana 4 3)) (.ana 4 4)) (.ana 4 5))))⟩,
    ⟨[2, 3, 5, 7, 11], 5, 57960, 637560, (.spN 192231 (.spN 105554 (.spP (.spP .crt (.ana 4 3)) (.ana 4 4)) (.spP (.spP .crt (.spP .crt (.ana 4 4))) (.ana 4 5))) (.spN 350083 (.spP (.spP .crt (.spP .crt (.ana 5 4))) (.ana 5 5)) (.spP (.spP .crt (.ana 5 4)) (.ana 5 5))))⟩
  ]

private lemma rootEntries_ok : rootEntries.all (fun e => checkTree e.known e.ai e.lo e.hi e.tree) = true := by
  decide +kernel

private lemma small_276_ok :
    (List.range 276).all (fun n => n == 0 || n == 2 || n == 5 || n == 11 || seedList.contains n || (certMap.lookup n).isSome) = true := by
  decide +kernel

theorem main : OMA.R_oeis_a229130_R2.H2 := by
  intro n hn hn23 hnseed
  rcases hn with ⟨hn1, hn2, hn5, hn11⟩
  have hnsl : n ∉ seedList := hnseed
  by_cases hlt276 : n < 276
  · have h := List.all_eq_true.mp small_276_ok n (List.mem_range.mpr hlt276)
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at h
    rcases h with ((((h0 | h2) | h5) | h11) | hs) | hsome
    · omega
    · exact absurd h2 hn2
    · exact absurd h5 hn5
    · exact absurd h11 hn11
    · exact absurd hs hnsl
    · cases hl : certMap.lookup n with
      | none => simp [hl] at hsome
      | some c =>
        have ⟨hcn, hcc⟩ := certMap.lookup_ok n c certMap_ok hl
        rw [← hcn]; exact lift_of_checkCert hcc
  · set Q := (n - 1) * (n + 1) with hQ_def
    have hQ_pos : 0 < Q := Nat.mul_pos (by omega) (by omega)
    have hQ_lt : Q < n * n := by
      have : (n - 1) * (n + 1) + 1 = n * n := by zify [show 1 ≤ n by omega]; ring
      omega
    set P := Q.primeFactors
    set pl := P.sort (· ≤ ·)
    have hpl_nd : pl.Nodup := P.sort_nodup (· ≤ ·)
    have hpl_pair_le : pl.Pairwise (· ≤ ·) := P.pairwise_sort (· ≤ ·)
    have hpl_pair : pl.Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hle := List.pairwise_iff_getElem.mp hpl_pair_le i j hi hj hij
      have hne : pl[i] ≠ pl[j] := fun heq => by
        have hinj := (List.nodup_iff_injective_getElem.mp hpl_nd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
        have : i = j := by simpa using congrArg Fin.val hinj
        omega
      omega
    have hpl_mem : ∀ p, p ∈ pl ↔ p ∈ P := fun p => P.mem_sort (· ≤ ·)
    have hpl_pr : ∀ p ∈ pl, p.Prime ∧ p ∣ Q := fun p hp => by
      have hm := Nat.mem_primeFactors.mp ((hpl_mem p).mp hp); exact ⟨hm.1, hm.2.1⟩
    set cap := n / 276
    set S := (greedyTake cap pl 1).1
    set T := (greedyTake cap pl 1).2
    have hST : S ++ T = pl := greedyTake_append cap pl 1
    have hS_nd : S.Nodup := (hST ▸ hpl_nd).of_append_left
    have hT_nd : T.Nodup := (hST ▸ hpl_nd).of_append_right
    have hT_pair : T.Pairwise (· < ·) := (List.pairwise_append.mp (hST ▸ hpl_pair)).2.1
    have hS_pr : ∀ p ∈ S, p.Prime ∧ p ∣ Q := fun p hp => hpl_pr p (hST ▸ List.mem_append_left _ hp)
    have hT_pr : ∀ p ∈ T, p.Prime ∧ p ∣ Q := fun p hp => hpl_pr p (hST ▸ List.mem_append_right _ hp)
    set M := listProd S
    have hM_pos : 0 < M := listProd_pos (fun p hp => (hS_pr p hp).1.pos)
    have hM_sq : Squarefree M := squarefree_of_nodup_prime hS_nd (fun p hp => (hS_pr p hp).1)
    have hM_dvd : M ∣ Q := listProd_dvd_of_nodup_mem hS_nd hS_pr
    have hMD : M * 276 ≤ n := by
      have h1 : M ≤ cap := by simpa [S, M] using greedyTake_prod_le cap pl 1 (by omega)
      exact (Nat.le_div_iff_mul_le (by norm_num)).mp h1
    have h4M : 4 * M < n := by omega
    have hT_eq : Q.primeFactors.filter (fun p => ¬ p ∣ M) = T.toFinset := by
      ext p
      simp only [Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨hp, hnd⟩
        have hpm : p ∈ pl := (hpl_mem p).mpr hp
        rw [← hST, List.mem_append] at hpm
        rcases hpm with h1 | h2
        · exact absurd (dvd_listProd_of_mem h1) hnd
        · exact h2
      · intro hpT
        refine ⟨(hpl_mem p).mp (hST ▸ List.mem_append_right _ hpT), fun hdvd => ?_⟩
        have hpS := prime_mem_listProd_dvd (hT_pr p hpT).1 S (fun r hr => (hS_pr r hr).1) hdvd
        exact List.disjoint_of_nodup_append (hST ▸ hpl_nd) hpS hpT
    have hST_prod_le : M * listProd T ≤ Q := by
      have hdvd := listProd_dvd_of_nodup_mem hpl_nd hpl_pr
      rw [← hST, listProd_append] at hdvd
      exact Nat.le_of_dvd hQ_pos hdvd
    cases hTc : T with
    | nil =>
      obtain ⟨m, hm_elig, hmn, hm_mod, hm_lt⟩ := exists_good_m n M hM_pos h4M
      refine ⟨m, M, hm_elig, hmn, hM_pos, hM_sq, hM_dvd, hm_mod, hm_lt, ?_⟩
      rw [hT_eq, hTc]
      simp only [List.toFinset_nil, Finset.sum_empty, mul_zero, zero_add]
      have hdiv_ge : 276 ≤ n / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by linarith)
      have hnm_div : n / M ≤ (n - m) / M + 3 := by
        have hq_m : m / M ≤ 3 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM_pos).mpr (by linarith))
        have hn_eq : n = M * (n / M) + n % M := (Nat.div_add_mod n M).symm
        have hm_eq : m = M * (m / M) + m % M := (Nat.div_add_mod m M).symm
        have hsub : n - m = M * (n / M - m / M) := by rw [Nat.mul_sub_left_distrib]; omega
        rw [hsub, Nat.mul_div_right _ hM_pos]; omega
      omega
    | cons q qs =>
      have ⟨hS_lt_q, hT_ge_q⟩ := greedyTake_fst_lt_of_pairwise cap pl 1 q qs hpl_pair (by simpa [T] using hTc)
      have hgt_cap : cap < M * q := by simpa [S, M] using greedyTake_next_gt cap pl 1 q qs (by simpa [T] using hTc)
      have hn_lt_M : n < M * q * 276 := by
        have h1 : 276 * cap + n % 276 = n := Nat.div_add_mod n 276
        have h2 : n % 276 < 276 := Nat.mod_lt n (by norm_num)
        have h3 : cap + 1 ≤ M * q := hgt_cap
        have h4 : (cap + 1) * 276 ≤ M * q * 276 := Nat.mul_le_mul_right 276 h3
        have h5 : n < (cap + 1) * 276 := by
          rw [Nat.add_mul, Nat.one_mul, mul_comm cap 276]
          exact lt_of_eq_of_lt h1.symm (Nat.add_lt_add_left h2 _)
        exact Nat.lt_of_lt_of_le h5 h4
      have hq_pr : q.Prime := (hT_pr q (by rw [hTc]; simp)).1
      have hT_nd' : (q :: qs).Nodup := hTc ▸ hT_nd
      have hT_pair' : (q :: qs).Pairwise (· < ·) := hTc ▸ hT_pair
      have hT_pr' : ∀ p ∈ q :: qs, p.Prime := fun p hp => (hT_pr p (hTc ▸ hp)).1
      have hprod' : M * listProd (q :: qs) ≤ Q := hTc ▸ hST_prod_le
      by_cases hq19 : 19 ≤ q
      · obtain ⟨m, hm_elig, hmn, hm_mod, hm_lt⟩ := exists_good_m n M hM_pos h4M
        refine ⟨m, M, hm_elig, hmn, hM_pos, hM_sq, hM_dvd, hm_mod, hm_lt, ?_⟩
        rw [hT_eq, hTc]
        have h46 : M * listProd (q :: qs) < 2 ^ 46 := by
          have : n * n < 2 ^ 23 * 2 ^ 23 := Nat.mul_lt_mul_of_lt_of_lt hn23 hn23
          have : (2 : ℕ) ^ 23 * 2 ^ 23 = 2 ^ 46 := by norm_num
          omega
        exact q_ge_19_ok hMD hM_pos h46 hT_pair' hT_nd' hT_pr' (fun p hp => le_trans hq19 (hT_ge_q p hp)) hm_mod hm_lt hmn
      · by_cases hq17 : q = 17
        · subst hq17
          obtain ⟨m, hm_elig, hmn, hm_mod, hm_lt⟩ := exists_good_m n M hM_pos h4M
          refine ⟨m, M, hm_elig, hmn, hM_pos, hM_sq, hM_dvd, hm_mod, hm_lt, ?_⟩
          rw [hT_eq, hTc]
          exact q_17_ok hMD hM_pos hn_lt_M (lt_of_le_of_lt hprod' hQ_lt) hn23 hT_pair' hT_nd' hT_pr' hT_ge_q hm_mod hm_lt hmn
        · by_cases hq13 : q = 13
          · subst hq13
            obtain ⟨m, hm_elig, hmn, hm_mod, hm_lt⟩ := exists_good_m n M hM_pos h4M
            refine ⟨m, M, hm_elig, hmn, hM_pos, hM_sq, hM_dvd, hm_mod, hm_lt, ?_⟩
            rw [hT_eq, hTc]
            have hdvd_MT : M * listProd (13 :: qs) ∣ Q := by
              have hd := listProd_dvd_of_nodup_mem hpl_nd hpl_pr
              rw [← hST, listProd_append, hTc] at hd; exact hd
            exact q_13_ok hMD rfl hM_pos hn_lt_M hdvd_MT hn23 (by omega) hS_nd (fun p hp => (hS_pr p hp).1) hS_lt_q hT_pair' hT_nd' hT_pr' hT_ge_q hm_mod hm_lt hmn
          · -- q in {2, 3, 5, 7, 11}: dispatch into rootEntries!
            have hq_mem : q ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
              have hq18 : q ≤ 18 := by omega
              interval_cases q <;> first | decide | omega | exact absurd hq_pr (by decide)
            have hS_pair : S.Pairwise (· < ·) := (List.pairwise_append.mp (hST ▸ hpl_pair)).1
            have hS_sub : ∀ p ∈ S, p ∈ ([2, 3, 5, 7] : List ℕ) ∧ p < q := by
              intro p hp
              have hpp := (hS_pr p hp).1
              have hplq := hS_lt_q p hp
              refine ⟨?_, hplq⟩
              have hp10 : p ≤ 10 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem; omega
              interval_cases p <;> first | decide | omega | exact absurd hpp (by decide)
            -- S is strictly sorted sublist of [2,3,5,7] filtered by (< q)
            have hS_eq_filt : ∀ (ls : List ℕ), ls.Pairwise (· < ·) →
                (∀ p ∈ ls, p ∈ ([2, 3, 5, 7] : List ℕ) ∧ p < q) →
                ∃ (b2 b3 b5 b7 : Bool),
                  ls = (if b2 then [2] else []) ++ (if b3 then [3] else []) ++
                       (if b5 then [5] else []) ++ (if b7 then [7] else []) := by
              intro ls hpw hsub
              refine ⟨ls.contains 2, ls.contains 3, ls.contains 5, ls.contains 7, ?_⟩
              have h_rhs_pw : ((if ls.contains 2 then [2] else []) ++ (if ls.contains 3 then [3] else []) ++
                  (if ls.contains 5 then [5] else []) ++ (if ls.contains 7 then [7] else [])).Pairwise (· < ·) := by
                cases ls.contains 2 <;> cases ls.contains 3 <;> cases ls.contains 5 <;> cases ls.contains 7 <;> decide
              have h_same : ∀ x, x ∈ ls ↔ x ∈ ((if ls.contains 2 then [2] else []) ++ (if ls.contains 3 then [3] else []) ++
                  (if ls.contains 5 then [5] else []) ++ (if ls.contains 7 then [7] else [])) := by
                intro x
                constructor
                · intro hx
                  have h4 := (hsub x hx).1
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
                  rcases h4 with rfl | rfl | rfl | rfl <;>
                    (simp [List.contains_eq_mem, hx]; try exact hx)
                · intro hx
                  have hmem_ite : ∀ (b : Bool) (k : ℕ), x ∈ (if b = true then [k] else []) → b = true ∧ x = k := by
                    intro b k hb; cases b <;> simp at hb ⊢; exact hb
                  simp only [List.mem_append] at hx
                  rcases hx with ((h1 | h2) | h3) | h4
                  · have ⟨hb, rfl⟩ := hmem_ite _ 2 h1; exact of_decide_eq_true (by simpa [List.contains_eq_mem] using hb)
                  · have ⟨hb, rfl⟩ := hmem_ite _ 3 h2; exact of_decide_eq_true (by simpa [List.contains_eq_mem] using hb)
                  · have ⟨hb, rfl⟩ := hmem_ite _ 5 h3; exact of_decide_eq_true (by simpa [List.contains_eq_mem] using hb)
                  · have ⟨hb, rfl⟩ := hmem_ite _ 7 h4; exact of_decide_eq_true (by simpa [List.contains_eq_mem] using hb)
              -- Two strictly sorted lists with the same membership are equal!
              have eq_of_pw_mem : ∀ (a b : List ℕ), a.Pairwise (· < ·) → b.Pairwise (· < ·) →
                  (∀ x, x ∈ a ↔ x ∈ b) → a = b := by
                intro a; induction a with
                | nil =>
                  intro b _ _ hm; cases b with
                  | nil => rfl
                  | cons y ys => exact absurd ((hm y).mpr (by simp)) (by simp)
                | cons x xs ih =>
                  intro b ha hb hm; cases b with
                  | nil => exact absurd ((hm x).mp (by simp)) (by simp)
                  | cons y ys =>
                    rw [List.pairwise_cons] at ha hb
                    have hx_in : x ∈ y :: ys := (hm x).mp (by simp)
                    have hy_in : y ∈ x :: xs := (hm y).mpr (by simp)
                    have hxy : x = y := by
                      rcases List.mem_cons.mp hx_in with h1 | h1
                      · exact h1
                      · rcases List.mem_cons.mp hy_in with h2 | h2
                        · exact h2.symm
                        · have := hb.1 x h1; have := ha.1 y h2; omega
                    subst hxy
                    congr 1
                    exact ih ys ha.2 hb.2 (fun z => by
                      have hz := hm z
                      constructor
                      · intro hzx; rcases List.mem_cons.mp (hz.mp (List.mem_cons_of_mem _ hzx)) with rfl | hzy
                        · have := ha.1 z hzx; omega
                        · exact hzy
                      · intro hzy; rcases List.mem_cons.mp (hz.mpr (List.mem_cons_of_mem _ hzy)) with rfl | hzx
                        · have := hb.1 z hzy; omega
                        · exact hzx)
              exact eq_of_pw_mem ls _ hpw h_rhs_pw h_same
            have hroot_has : ∀ q0 ∈ ([2, 3, 5, 7, 11] : List ℕ),
                ∀ b2 b3 b5 b7 : Bool,
                  let kp := (if b2 then [2] else []) ++ (if b3 then [3] else []) ++
                            (if b5 then [5] else []) ++ (if b7 then [7] else [])
                  kp.all (fun p => p < q0) →
                  rootEntries.any (fun e =>
                    e.known == kp ++ [q0] &&
                    e.ai == ([2, 3, 5, 7, 11].idxOf q0 + 1) &&
                    e.lo == max 1 (listProd kp * 276) &&
                    e.hi == listProd kp * q0 * 276) = true := by decide +kernel
            obtain ⟨b2, b3, b5, b7, hS_form⟩ := hS_eq_filt S hS_pair hS_sub
            have hS_all_lt : S.all (fun p => p < q) = true := List.all_eq_true.mpr (fun p hp => decide_eq_true (hS_lt_q p hp))
            have hhas := hroot_has q hq_mem b2 b3 b5 b7 (by simpa [hS_form] using hS_all_lt)
            rw [List.any_eq_true] at hhas
            obtain ⟨e, he_mem, he_prop⟩ := hhas
            simp only [Bool.and_eq_true, beq_iff_eq] at he_prop
            rcases he_prop with ⟨⟨⟨he_k, he_ai⟩, he_lo⟩, he_hi⟩
            rw [← hS_form] at he_k he_lo he_hi
            have hM_eq_S : listProd S = M := rfl
            have hlo_e : e.lo ≤ n := by rw [he_lo, hM_eq_S]; omega
            have hhi_e : n < e.hi := by rw [he_hi, hM_eq_S]; exact hn_lt_M
            have htr_ok := List.all_eq_true.mp rootEntries_ok e he_mem
            have hnd_e : e.known.Nodup := by
              rw [he_k]
              exact List.nodup_append.mpr ⟨hS_nd, List.nodup_singleton q, by intro a ha b hb; rw [List.mem_singleton.mp hb]; intro heq; have := hS_lt_q a ha; omega⟩
            have hpr_e : ∀ p ∈ e.known, p.Prime := by
              rw [he_k]; intro p hp; rcases List.mem_append.mp hp with h1 | h2
              · exact (hS_pr p h1).1
              · simpa using (List.mem_singleton.mp h2 ▸ hq_pr)
            have hdvd_e : ∀ p ∈ e.known, p ∣ Q := by
              rw [he_k]; intro p hp; rcases List.mem_append.mp hp with h1 | h2
              · exact (hS_pr p h1).2
              · simpa using (List.mem_singleton.mp h2 ▸ (hT_pr q (by rw [hTc]; simp)).2)
            have hcov_e : ∀ p ∈ Q.primeFactors, p ∈ e.known ∨ (∃ h : e.ai < smallPrimes.length, smallPrimes[e.ai] ≤ p) := by
              intro p hp
              have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
              have hpm : p ∈ pl := (hpl_mem p).mpr hp
              rw [← hST, List.mem_append] at hpm
              rcases hpm with h1 | h2
              · left; rw [he_k]; exact List.mem_append_left _ h1
              · rw [hTc] at h2
                rcases List.mem_cons.mp h2 with rfl | h3
                · left; rw [he_k]; exact List.mem_append_right _ (by simp)
                · have hgtq : q < p := (List.pairwise_cons.mp hT_pair').1 p h3
                  right
                  have hai_spec : e.ai < smallPrimes.length ∧ smallPrimes[e.ai]? = some (if q == 2 then 3 else if q == 3 then 5 else if q == 5 then 7 else if q == 7 then 11 else 13) := by
                    rw [he_ai]
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
                    rcases hq_mem with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
                  refine ⟨hai_spec.1, ?_⟩
                  have hval : smallPrimes[e.ai]'(hai_spec.1) = (if q == 2 then 3 else if q == 3 then 5 else if q == 5 then 7 else if q == 7 then 11 else 13) := by
                    have := hai_spec.2; rw [List.getElem?_eq_getElem hai_spec.1] at this; simpa using this
                  rw [hval]
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq_mem
                  rcases hq_mem with rfl | rfl | rfl | rfl | rfl
                  · simp; omega
                  · simp; have : p ≠ 4 := fun h => by subst h; norm_num at hpp
                    omega
                  · simp; have : p ≠ 6 := fun h => by subst h; norm_num at hpp
                    omega
                  · simp; have h8 : p ≠ 8 := fun h => by subst h; norm_num at hpp
                    have h9 : p ≠ 9 := fun h => by subst h; norm_num at hpp
                    have h10 : p ≠ 10 := fun h => by subst h; norm_num at hpp
                    omega
                  · simp; have : p ≠ 12 := fun h => by subst h; norm_num at hpp
                    omega
            exact checkTree_sound e.known e.ai e.lo e.hi e.tree htr_ok hnd_e hpr_e n hlo_e hhi_e hn1 hn2 hn5 hn11 hnsl hdvd_e hcov_e

end OMA.P_oeis_a229130_R2_H2

theorem OMA.solution : OMA.R_oeis_a229130_R2.H2 :=
  OMA.P_oeis_a229130_R2_H2.main
