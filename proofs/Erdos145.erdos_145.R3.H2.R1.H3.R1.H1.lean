import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1
import Mathlib

/-!
Elementary sub-exponential dyadic sieve bound for smoothly-covered non-squarefree intervals.

For any m >= 2, x >= 5, and dyadic scale k with 2^(10 * m^2 * k^2) <= floor x:
- Small scales k <= 10 + m are bounded trivially by (2^m)^(10 + m) * (2 * floor x + 5).
- Larger scales k > 10 + m have L = 2^k / 2 - 1 >= 4 * t where t = 32 + m * k.
  Primes p <= P = L / 4 cover at most 3 * L / 4 offsets in Icc 1 L, so each v in smoothBad
  leaves at least t offsets covered by pairwise distinct primes p in (P, B) where
  B = 4 * ((2^(k+1))^m)^2.
- Grouping by a t-subset S of Icc 1 L and an injective prime tuple p : Fin t -> Ioo P B,
  Chinese Remainder Theorem gives at most N / prod(p_i^2) + 1 solutions in range N.
- Summing over S and p yields C(L, t) * (N * (1/P)^t + B^t). Using 1/P <= 5/L,
  C(L, t) * (5/L)^t <= 5^t / t! <= 2^(-t) <= 2^(-m*k) for the main term, and
  2^(m*k) * C(L, t) * B^t <= 2^(10 * m^2 * k^2) <= floor x for the error term.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Number of integers in Icc 1 L whose shift by v is divisible by d > 0 is at most L / d + 1. -/
lemma card_filter_dvd_add_le (v L d : ℕ) (_hd : 0 < d) :
    ((Icc 1 L).filter (fun j => d ∣ v + j)).card ≤ L / d + 1 := by
  set S := (Icc 1 L).filter (fun j => d ∣ v + j)
  by_cases hne : S.Nonempty
  · let j0 := S.min' hne
    have hj0_mem : j0 ∈ S := min'_mem S hne
    have hj0_dvd : d ∣ v + j0 := (mem_filter.mp hj0_mem).2
    have hcard : S.card ≤ (range (L / d + 1)).card := by
      refine card_le_card_of_injOn (fun j => (j - j0) / d) ?_ ?_
      · intro j hj
        have hj_le : j ≤ L := (mem_Icc.mp (mem_filter.mp hj).1).2
        have hsub : j - j0 ≤ L := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro j1 hj1 j2 hj2 heq
        dsimp only at heq
        have hj1_dvd : d ∣ v + j1 := (mem_filter.mp hj1).2
        have hj2_dvd : d ∣ v + j2 := (mem_filter.mp hj2).2
        have hle1 : j0 ≤ j1 := min'_le S j1 hj1
        have hle2 : j0 ≤ j2 := min'_le S j2 hj2
        have hd1 : d ∣ j1 - j0 := by
          have hsub : (v + j1) - (v + j0) = j1 - j0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hj1_dvd hj0_dvd
        have hd2 : d ∣ j2 - j0 := by
          have hsub : (v + j2) - (v + j0) = j2 - j0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hj2_dvd hj0_dvd
        have h1 : j1 - j0 = d * ((j1 - j0) / d) := (Nat.mul_div_cancel' hd1).symm
        have h2 : j2 - j0 = d * ((j2 - j0) / d) := (Nat.mul_div_cancel' hd2).symm
        have hdiff : j1 - j0 = j2 - j0 := by rw [h1, h2, heq]
        omega
    simpa [card_range] using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Elementary bound pi(P) <= P / 2 + 1 using that 2 is the only even prime. -/
lemma card_primes_Icc_le (P : ℕ) :
    ((Icc 2 P).filter Nat.Prime).card ≤ P / 2 + 1 := by
  set S := (Icc 2 P).filter Nat.Prime
  have hsplit : S.card = (S.filter (fun p => p = 2)).card + (S.filter (fun p => p ≠ 2)).card :=
    (card_filter_add_card_filter_not (s := S) (p := fun p => p = 2)).symm
  have htwo : (S.filter (fun p => p = 2)).card ≤ 1 := by
    refine (card_le_card (s := S.filter (fun p => p = 2)) (t := {2}) ?_).trans (by simp)
    intro p hp
    exact mem_singleton.mpr (mem_filter.mp hp).2
  have hodd : (S.filter (fun p => p ≠ 2)).card ≤ P / 2 := by
    have hcard : (S.filter (fun p => p ≠ 2)).card ≤ (range (P / 2)).card := by
      refine card_le_card_of_injOn (fun p => (p - 3) / 2) ?_ ?_
      · intro p hp
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hp2 : p ≠ 2 := (mem_filter.mp hp).2
        have hp_le : p ≤ P := (mem_Icc.mp (mem_filter.mp hpS).1).2
        have hprime : p.Prime := (mem_filter.mp hpS).2
        have hodd_p : p % 2 = 1 := hprime.eq_two_or_odd.resolve_left hp2
        have hp3 : 3 ≤ p := by have := hprime.two_le; omega
        exact mem_range.mpr (by dsimp only; omega)
      · intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        have hp1_prime : p1.Prime := (mem_filter.mp (mem_filter.mp hp1).1).2
        have hp2_prime : p2.Prime := (mem_filter.mp (mem_filter.mp hp2).1).2
        have hp1_ne : p1 ≠ 2 := (mem_filter.mp hp1).2
        have hp2_ne : p2 ≠ 2 := (mem_filter.mp hp2).2
        have hodd1 : p1 % 2 = 1 := hp1_prime.eq_two_or_odd.resolve_left hp1_ne
        have hodd2 : p2 % 2 = 1 := hp2_prime.eq_two_or_odd.resolve_left hp2_ne
        have hp1_3 : 3 ≤ p1 := by have := hp1_prime.two_le; omega
        have hp2_3 : 3 ≤ p2 := by have := hp2_prime.two_le; omega
        omega
    simpa [card_range] using hcard
  omega

/-- Telescoping bound on the sum of 1/n^2 over Icc (P + 1) M for P >= 1. -/
lemma sum_inv_sq_Icc_le (P M : ℕ) (hP : 1 ≤ P) :
    ∑ n ∈ Icc (P + 1) M, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (P : ℚ) := by
  have htel : ∀ K : ℕ, P ≤ K →
      ∑ n ∈ Icc (P + 1) K, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) =
        1 / (P : ℚ) - 1 / (K : ℚ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      by_cases hk : P ≤ k
      · have hIcc : Icc (P + 1) (k + 1) = insert (k + 1) (Icc (P + 1) k) := by
          ext n
          simp only [mem_Icc, mem_insert]
          omega
        have hnot : k + 1 ∉ Icc (P + 1) k := by simp
        rw [hIcc, sum_insert hnot, ih hk]
        push_cast
        ring
      · have hkeq : k + 1 = P := by omega
        have hemp : Icc (P + 1) (k + 1) = ∅ := by
          ext n
          simp only [mem_Icc, notMem_empty, iff_false]
          omega
        rw [hemp, sum_empty, hkeq]
        ring
  by_cases hM : P ≤ M
  · calc
      ∑ n ∈ Icc (P + 1) M, (1 : ℚ) / (n : ℚ) ^ 2
          ≤ ∑ n ∈ Icc (P + 1) M, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) := by
            refine sum_le_sum fun n hn => ?_
            have hnP : P + 1 ≤ n := (mem_Icc.mp hn).1
            have hn2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 2 ≤ n)
            have h1 : (0 : ℚ) < (n : ℚ) - 1 := by linarith
            have h2 : (0 : ℚ) < (n : ℚ) := by linarith
            rw [div_sub_div _ _ h1.ne' h2.ne']
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
      _ = 1 / (P : ℚ) - 1 / (M : ℚ) := htel M hM
      _ ≤ 1 / (P : ℚ) := by
            have : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
            linarith
  · have hemp : Icc (P + 1) M = ∅ := by
      ext n
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    positivity

/-- Sum of 1/p^2 over primes up to P is at most 511/900. -/
lemma sum_prime_inv_sq_le (P : ℕ) :
    ∑ p ∈ (Icc 2 P).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 511 / 900 := by
  set S := (Icc 2 P).filter Nat.Prime
  have hsub : S ⊆ ({2, 3, 5} : Finset ℕ) ∪ Icc 7 P := by
    intro p hp
    have hp_icc : 2 ≤ p ∧ p ≤ P := mem_Icc.mp (mem_filter.mp hp).1
    have hprime : p.Prime := (mem_filter.mp hp).2
    rw [mem_union, mem_insert, mem_insert, mem_singleton, mem_Icc]
    by_cases h7 : 7 ≤ p
    · exact Or.inr ⟨h7, hp_icc.2⟩
    · left
      have hp_lt : p < 7 := Nat.lt_of_not_le h7
      have hp_ge : 2 ≤ p := hp_icc.1
      interval_cases p
      · left; rfl
      · right; left; rfl
      · exact absurd hprime (by decide)
      · right; right; rfl
      · exact absurd hprime (by decide)
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) (Icc 7 P) := by
    rw [disjoint_left]
    intro a ha hb
    simp only [mem_insert, mem_singleton] at ha
    have := (mem_Icc.mp hb).1
    omega
  calc
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2
        ≤ ∑ p ∈ ({2, 3, 5} : Finset ℕ) ∪ Icc 7 P, (1 : ℚ) / (p : ℚ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (∑ p ∈ ({2, 3, 5} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2) +
          ∑ n ∈ Icc 7 P, (1 : ℚ) / (n : ℚ) ^ 2 := sum_union hdisj
    _ ≤ (1 / 4 + 1 / 9 + 1 / 25) + 1 / 6 := by
          have hsmall : ∑ p ∈ ({2, 3, 5} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 =
              1 / 4 + 1 / 9 + 1 / 25 := by norm_num
          have htail : ∑ n ∈ Icc 7 P, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (6 : ℚ) :=
            sum_inv_sq_Icc_le 6 P (by decide)
          linarith
    _ = 511 / 900 := by norm_num

/-- Primes p <= L / 4 cover at most 3 * L / 4 integers in (v, v + L] for L >= 20. -/
lemma small_prime_square_cover_bound (v L : ℕ) (hL : 20 ≤ L) :
    4 * ((Icc 1 L).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ L / 4 ∧ p ^ 2 ∣ v + j)).card ≤
      3 * L := by
  let P := L / 4
  let PrimesP := (Icc 2 P).filter Nat.Prime
  let covered := (Icc 1 L).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ P ∧ p ^ 2 ∣ v + j)
  have hsub : covered ⊆ PrimesP.biUnion (fun p => (Icc 1 L).filter (fun j => p ^ 2 ∣ v + j)) := by
    intro j hj
    obtain ⟨hj_icc, p, hp, hpP, hdvd⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le, hpP⟩, hp⟩,
      mem_filter.mpr ⟨hj_icc, hdvd⟩⟩
  have hcard_nat : covered.card ≤ (∑ p ∈ PrimesP, L / p ^ 2) + PrimesP.card := by
    calc
      covered.card
          ≤ (PrimesP.biUnion (fun p => (Icc 1 L).filter (fun j => p ^ 2 ∣ v + j))).card :=
            card_le_card hsub
      _ ≤ ∑ p ∈ PrimesP, ((Icc 1 L).filter (fun j => p ^ 2 ∣ v + j)).card := card_biUnion_le
      _ ≤ ∑ p ∈ PrimesP, (L / p ^ 2 + 1) := by
            refine sum_le_sum fun p hp => ?_
            have hp_prime : p.Prime := (mem_filter.mp hp).2
            exact card_filter_dvd_add_le v L (p ^ 2) (pow_pos hp_prime.pos 2)
      _ = (∑ p ∈ PrimesP, L / p ^ 2) + PrimesP.card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
  have hpi : PrimesP.card ≤ P / 2 + 1 := card_primes_Icc_le P
  have hP8 : 8 * (P / 2) ≤ L := by omega
  have hq : (covered.card : ℚ) ≤ (3 : ℚ) / 4 * (L : ℚ) := by
    have h1 : (covered.card : ℚ) ≤
        (∑ p ∈ PrimesP, ((L / p ^ 2 : ℕ) : ℚ)) + (PrimesP.card : ℚ) := by
      exact_mod_cast hcard_nat
    have h2 : ∑ p ∈ PrimesP, ((L / p ^ 2 : ℕ) : ℚ) ≤
        (L : ℚ) * ∑ p ∈ PrimesP, (1 : ℚ) / (p : ℚ) ^ 2 := by
      rw [mul_sum]
      refine sum_le_sum fun p _ => ?_
      calc
        ((L / p ^ 2 : ℕ) : ℚ) ≤ (L : ℚ) / ((p ^ 2 : ℕ) : ℚ) := Nat.cast_div_le
        _ = (L : ℚ) * (1 / (p : ℚ) ^ 2) := by push_cast; ring
    have h3 : (PrimesP.card : ℚ) ≤ ((P / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast hpi
    have h4 : ((P / 2 : ℕ) : ℚ) ≤ (L : ℚ) / 8 := by
      have : (8 : ℚ) * ((P / 2 : ℕ) : ℚ) ≤ (L : ℚ) := by exact_mod_cast hP8
      linarith
    have h5 : (L : ℚ) * ∑ p ∈ PrimesP, (1 : ℚ) / (p : ℚ) ^ 2 ≤ (L : ℚ) * (511 / 900) :=
      mul_le_mul_of_nonneg_left (sum_prime_inv_sq_le P) (by positivity)
    have hL_q : (20 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
    linarith
  have hq4 : (4 * covered.card : ℚ) ≤ (3 * L : ℚ) := by linarith
  exact_mod_cast hq4

/-- Elementary bound (u + 1)^2 <= 4 * 2^u for all natural numbers u. -/
lemma succ_sq_le_four_mul_pow_two (u : ℕ) : (u + 1) ^ 2 ≤ 4 * 2 ^ u := by
  induction u with
  | zero => decide
  | succ n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> decide
    · have hn2 : 2 ≤ n := by omega
      rw [pow_succ 2 n]
      nlinarith only [ih, hn2]

/-- Smoothness upper bound: if p >= 1 and p < A * (log2 p + 1), then p < 4 * A^2. -/
lemma prime_lt_of_smooth {p A : ℕ} (hp : 1 ≤ p) (h : p < A * (Nat.log 2 p + 1)) :
    p < 4 * A ^ 2 := by
  have hlog : (Nat.log 2 p + 1) ^ 2 ≤ 4 * p := by
    calc
      (Nat.log 2 p + 1) ^ 2 ≤ 4 * 2 ^ (Nat.log 2 p) := succ_sq_le_four_mul_pow_two _
      _ ≤ 4 * p := Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega))
  have hsq : p * p < (4 * A ^ 2) * p := by
    calc
      p * p < (A * (Nat.log 2 p + 1)) * (A * (Nat.log 2 p + 1)) := Nat.mul_lt_mul'' h h
      _ = A ^ 2 * (Nat.log 2 p + 1) ^ 2 := by ring
      _ ≤ A ^ 2 * (4 * p) := Nat.mul_le_mul_left _ hlog
      _ = (4 * A ^ 2) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right hsq

/-- Factorial dominates 10^t for all t >= 25. -/
lemma ten_pow_le_factorial (t : ℕ) (ht : 25 ≤ t) : 10 ^ t ≤ t.factorial := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => decide
  | succ k ih =>
    rw [show 25 + (k + 1) = (25 + k) + 1 by omega, pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

/-- For m >= 2 and k >= 10 + m, 4 * (32 + m * k) <= 2 ^ (k - 1) - 1. -/
lemma four_mul_t_le_L (m k : ℕ) (hm : 2 ≤ m) (hk : 10 + m ≤ k) :
    4 * (32 + m * k) ≤ 2 ^ (k - 1) - 1 := by
  have hbase : ∀ n : ℕ, 2 ≤ n → 4 * (32 + n * (10 + n)) ≤ 2 ^ (9 + n) - 1 := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => decide
    | succ r ih =>
      have ih' := ih (by omega)
      have h1 : 1 ≤ 2 ^ (9 + (2 + r)) := Nat.one_le_pow _ _ (by decide)
      rw [show 9 + (2 + (r + 1)) = (9 + (2 + r)) + 1 by omega, pow_succ]
      have hquad : 4 * (32 + (2 + (r + 1)) * (10 + (2 + (r + 1)))) ≤
          2 * (4 * (32 + (2 + r) * (10 + (2 + r)))) := by nlinarith
      omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    simpa [show 10 + m + 0 - 1 = 9 + m by omega] using hbase m hm
  | succ r ih =>
    have ih' := ih (by omega)
    have h1 : 1 ≤ 2 ^ (10 + m + r - 1) := Nat.one_le_pow _ _ (by decide)
    have hstep : 10 + m + (r + 1) - 1 = (10 + m + r - 1) + 1 := by omega
    rw [hstep, pow_succ]
    have hlin : 4 * (32 + m * (10 + m + (r + 1))) ≤
        2 * (4 * (32 + m * (10 + m + r))) := by nlinarith
    omega

/-- Product of pairwise coprime natural numbers divides a common multiple. -/
lemma nat_prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (d : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ d) :
    (∏ i ∈ s, f i) ∣ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j) :=
      fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hdvd_s : ∀ i ∈ s, f i ∣ d := fun i hi => hdvd i (mem_insert_of_mem hi)
    have hprod_dvd : (∏ i ∈ s, f i) ∣ d := ih hcop_s hdvd_s
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      exact hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s)) hprod_dvd

/-- CRT fiber bound: elements v in range N solving simultaneous prime-square congruences. -/
lemma crt_fiber_card_le {t N : ℕ} (e : Fin t → ℕ) (p : Fin t → ℕ)
    (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ((range N).filter (fun v => ∀ i : Fin t, (p i) ^ 2 ∣ v + e i)).card ≤
      N / (∏ i : Fin t, (p i) ^ 2) + 1 := by
  let M := ∏ i : Fin t, (p i) ^ 2
  have hMpos : 0 < M := prod_pos fun i _ => pow_pos (hprime i).pos 2
  set F := (range N).filter (fun v => ∀ i : Fin t, (p i) ^ 2 ∣ v + e i)
  by_cases hne : F.Nonempty
  · let v0 := F.min' hne
    have hv0_mem : v0 ∈ F := min'_mem F hne
    have hv0_dvd : ∀ i : Fin t, (p i) ^ 2 ∣ v0 + e i := (mem_filter.mp hv0_mem).2
    have hcard : F.card ≤ (range (N / M + 1)).card := by
      refine card_le_card_of_injOn (fun v => (v - v0) / M) ?_ ?_
      · intro v hv
        have hv_lt : v < N := mem_range.mp (mem_filter.mp hv).1
        have hsub : v - v0 ≤ N := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro v1 hv1 v2 hv2 heq
        dsimp only at heq
        have hle1 : v0 ≤ v1 := min'_le F v1 hv1
        have hle2 : v0 ≤ v2 := min'_le F v2 hv2
        have hv1_dvd : ∀ i : Fin t, (p i) ^ 2 ∣ v1 + e i := (mem_filter.mp hv1).2
        have hv2_dvd : ∀ i : Fin t, (p i) ^ 2 ∣ v2 + e i := (mem_filter.mp hv2).2
        have hcop : ∀ i ∈ (univ : Finset (Fin t)), ∀ j ∈ (univ : Finset (Fin t)),
            i ≠ j → Nat.Coprime ((p i) ^ 2) ((p j) ^ 2) := by
          intro i _ j _ hij
          exact ((Nat.coprime_primes (hprime i) (hprime j)).mpr (fun h => hij (hinj h))).pow 2 2
        have hM1 : M ∣ v1 - v0 := by
          refine nat_prod_dvd_of_pairwise_coprime univ (fun i => (p i) ^ 2) (v1 - v0) hcop ?_
          intro i _
          have hsub : (v1 + e i) - (v0 + e i) = v1 - v0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub (hv1_dvd i) (hv0_dvd i)
        have hM2 : M ∣ v2 - v0 := by
          refine nat_prod_dvd_of_pairwise_coprime univ (fun i => (p i) ^ 2) (v2 - v0) hcop ?_
          intro i _
          have hsub : (v2 + e i) - (v0 + e i) = v2 - v0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub (hv2_dvd i) (hv0_dvd i)
        have h1 : v1 - v0 = M * ((v1 - v0) / M) := (Nat.mul_div_cancel' hM1).symm
        have h2 : v2 - v0 = M * ((v2 - v0) / M) := (Nat.mul_div_cancel' hM2).symm
        have hdiff : v1 - v0 = v2 - v0 := by rw [h1, h2, heq]
        omega
    simpa [card_range] using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Telescoping bound in ℝ for the sum of 1/n^2 over Ioo P B when P >= 1. -/
lemma sum_inv_sq_Ioo_real_le (P B : ℕ) (hP : 1 ≤ P) :
    ∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  have hsub : Ioo P B ⊆ Icc (P + 1) B := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioo.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hq : ∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (P : ℚ) := by
    calc
      ∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2
          ≤ ∑ n ∈ Icc (P + 1) B, (1 : ℚ) / (n : ℚ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 / (P : ℚ) := sum_inv_sq_Icc_le P B hP
  have hqr : ((∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2 : ℚ) : ℝ) ≤ ((1 / (P : ℚ) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hq
  simpa using hqr

/-- Main sieve bound for scales k > 10 + m with 2^(10 * m^2 * k^2) <= floor x. -/
lemma sieve_bound_large_k (m k : ℕ) (hm : 2 ≤ m) (hk : 10 + m < k)
    (x : ℝ) (hx5 : 5 ≤ x) (hkx : 2 ^ (10 * m ^ 2 * k ^ 2) ≤ ⌊x⌋₊)
    (smoothBad : Finset ℕ)
    (hsb_sub : smoothBad ⊆ range (2 * ⌊x⌋₊ + 5))
    (hsb_prop : ∀ v ∈ smoothBad, ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)) :
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ 4 * x := by
  let N := 2 * ⌊x⌋₊ + 5
  let L := 2 ^ k / 2 - 1
  let P := L / 4
  let t := 32 + m * k
  let A := (2 ^ (k + 1)) ^ m
  let B := 4 * A ^ 2
  have hk12 : 12 ≤ k := by omega
  have hpow_half : 2 ^ k / 2 = 2 ^ (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    omega
  have hL_eq : L = 2 ^ (k - 1) - 1 := by simp only [L, hpow_half]
  have h4t_le_L : 4 * t ≤ L := by
    rw [hL_eq]
    exact four_mul_t_le_L m k hm (by omega)
  have ht25 : 25 ≤ t := by omega
  have hL20 : 20 ≤ L := by omega
  have hP1 : 1 ≤ P := by omega
  have hL_le_5P : L ≤ 5 * P := by omega
  have hIoo_eq : Ioo 0 (2 ^ k / 2) = Icc 1 L := by
    ext j
    simp only [mem_Ioo, mem_Icc]
    have hpos : 1 ≤ 2 ^ k / 2 := by
      rw [hpow_half]
      exact Nat.one_le_pow _ _ (by decide)
    omega
  let AllP := Fintype.piFinset (fun _ : Fin t => Ioo P B)
  let GoodP := AllP.filter (fun p => (∀ i, (p i).Prime) ∧ Function.Injective p)
  let Subsets := (Icc 1 L).powersetCard t
  let Fiber (S : Finset ℕ) (p : Fin t → ℕ) : Finset ℕ :=
    if h : S.card = t then
      (range N).filter (fun v => ∀ i : Fin t, (p i) ^ 2 ∣ v + (S.orderEmbOfFin h) i)
    else ∅
  have hcover : smoothBad ⊆ Subsets.biUnion (fun S => GoodP.biUnion (fun p => Fiber S p)) := by
    intro v hv
    have hv_range : v ∈ range N := hsb_sub hv
    have hv_all : ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < A * (Nat.log 2 p + 1) := hsb_prop v hv
    let smallPred : ℕ → Prop := fun j => ∃ p : ℕ, p.Prime ∧ p ≤ P ∧ p ^ 2 ∣ v + j
    let A_small := (Icc 1 L).filter smallPred
    let A_large := (Icc 1 L).filter (fun j => ¬ smallPred j)
    have hsplit : A_small.card + A_large.card = L := by
      have h := card_filter_add_card_filter_not (s := Icc 1 L) (p := smallPred)
      simpa [A_small, A_large, Nat.card_Icc] using h
    have hsmall_bd : 4 * A_small.card ≤ 3 * L := small_prime_square_cover_bound v L hL20
    have ht_le_large : t ≤ A_large.card := by omega
    obtain ⟨S, hS_sub, hS_card⟩ := exists_subset_card_eq ht_le_large
    have hS_icc : S ⊆ Icc 1 L := hS_sub.trans (filter_subset _ _)
    have hS_mem : S ∈ Subsets := mem_powersetCard.mpr ⟨hS_icc, hS_card⟩
    let e := S.orderEmbOfFin hS_card
    have hex_p : ∀ i : Fin t, ∃ p : ℕ, p.Prime ∧ P < p ∧ p < B ∧ p ^ 2 ∣ v + e i := by
      intro i
      have hei_S : e i ∈ S := orderEmbOfFin_mem S hS_card i
      have hei_large : e i ∈ A_large := hS_sub hei_S
      have hei_icc : e i ∈ Icc 1 L := (mem_filter.mp hei_large).1
      have hei_not : ¬ smallPred (e i) := (mem_filter.mp hei_large).2
      have hei_ioo : e i ∈ Ioo 0 (2 ^ k / 2) := by rw [hIoo_eq]; exact hei_icc
      obtain ⟨p, hp, hdvd, hsmooth⟩ := hv_all (e i) hei_ioo
      have hP_lt : P < p := by
        by_contra hle
        exact hei_not ⟨p, hp, Nat.le_of_not_lt hle, hdvd⟩
      have hp_lt_B : p < B := prime_lt_of_smooth hp.one_le hsmooth
      exact ⟨p, hp, hP_lt, hp_lt_B, hdvd⟩
    let p : Fin t → ℕ := fun i => Classical.choose (hex_p i)
    have hp_spec : ∀ i : Fin t, (p i).Prime ∧ P < p i ∧ p i < B ∧ (p i) ^ 2 ∣ v + e i :=
      fun i => Classical.choose_spec (hex_p i)
    have hp_inj : Function.Injective p := by
      intro i j hij
      by_contra hne
      have hpi_gt : L < 4 * p i := by
        have := (hp_spec i).2.1
        omega
      have hpi_sq_gt : L < (p i) ^ 2 := by nlinarith
      have hd1 : (p i) ^ 2 ∣ v + e i := (hp_spec i).2.2.2
      have hd2 : (p i) ^ 2 ∣ v + e j := by rw [hij]; exact (hp_spec j).2.2.2
      have hei_icc : 1 ≤ e i ∧ e i ≤ L := mem_Icc.mp (hS_icc (orderEmbOfFin_mem S hS_card i))
      have hej_icc : 1 ≤ e j ∧ e j ≤ L := mem_Icc.mp (hS_icc (orderEmbOfFin_mem S hS_card j))
      have he_ne : e i ≠ e j := fun h => hne (e.injective h)
      rcases lt_or_gt_of_ne he_ne with hlt | hgt
      · have hdiff_dvd : (p i) ^ 2 ∣ e j - e i := by
          have hsub : (v + e j) - (v + e i) = e j - e i := by omega
          rw [← hsub]
          exact Nat.dvd_sub hd2 hd1
        have hle := Nat.le_of_dvd (by omega) hdiff_dvd
        omega
      · have hdiff_dvd : (p i) ^ 2 ∣ e i - e j := by
          have hsub : (v + e i) - (v + e j) = e i - e j := by omega
          rw [← hsub]
          exact Nat.dvd_sub hd1 hd2
        have hle := Nat.le_of_dvd (by omega) hdiff_dvd
        omega
    have hp_all : p ∈ AllP := by
      rw [Fintype.mem_piFinset]
      intro i
      exact mem_Ioo.mpr ⟨(hp_spec i).2.1, (hp_spec i).2.2.1⟩
    have hp_good : p ∈ GoodP := mem_filter.mpr ⟨hp_all, fun i => (hp_spec i).1, hp_inj⟩
    refine mem_biUnion.mpr ⟨S, hS_mem, mem_biUnion.mpr ⟨p, hp_good, ?_⟩⟩
    simp only [Fiber, dif_pos hS_card]
    exact mem_filter.mpr ⟨hv_range, fun i => (hp_spec i).2.2.2⟩
  have hcard_nat : smoothBad.card ≤
      ∑ S ∈ Subsets, ∑ p ∈ GoodP, (Fiber S p).card := by
    calc
      smoothBad.card
          ≤ (Subsets.biUnion (fun S => GoodP.biUnion (fun p => Fiber S p))).card :=
            card_le_card hcover
      _ ≤ ∑ S ∈ Subsets, (GoodP.biUnion (fun p => Fiber S p)).card := card_biUnion_le
      _ ≤ ∑ S ∈ Subsets, ∑ p ∈ GoodP, (Fiber S p).card :=
            sum_le_sum fun _ _ => card_biUnion_le
  have hcard_real : (smoothBad.card : ℝ) ≤
      (L.choose t : ℝ) * ((N : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t + (B : ℝ) ^ t) := by
    have h1 : (smoothBad.card : ℝ) ≤
        ∑ S ∈ Subsets, ∑ p ∈ GoodP, ((Fiber S p).card : ℝ) := by
      exact_mod_cast hcard_nat
    have h2 : ∀ S ∈ Subsets, ∑ p ∈ GoodP, ((Fiber S p).card : ℝ) ≤
        (N : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t + (B : ℝ) ^ t := by
      intro S hS
      have hS_card : S.card = t := (mem_powersetCard.mp hS).2
      have hterm : ∀ p ∈ GoodP, ((Fiber S p).card : ℝ) ≤
          (N : ℝ) * (∏ i : Fin t, (1 : ℝ) / (p i : ℝ) ^ 2) + 1 := by
        intro p hp
        obtain ⟨_, hprime, hinj⟩ := mem_filter.mp hp
        have hfib_nat : (Fiber S p).card ≤ N / (∏ i : Fin t, (p i) ^ 2) + 1 := by
          simp only [Fiber, dif_pos hS_card]
          exact crt_fiber_card_le (S.orderEmbOfFin hS_card) p hprime hinj
        have hfib_r : ((Fiber S p).card : ℝ) ≤
            ((N / (∏ i : Fin t, (p i) ^ 2) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hfib_nat
        have hdiv : ((N / (∏ i : Fin t, (p i) ^ 2) : ℕ) : ℝ) ≤
            (N : ℝ) / ((∏ i : Fin t, (p i) ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        have hprod_eq : (N : ℝ) / ((∏ i : Fin t, (p i) ^ 2 : ℕ) : ℝ) =
            (N : ℝ) * (∏ i : Fin t, (1 : ℝ) / (p i : ℝ) ^ 2) := by
          rw [Nat.cast_prod, prod_div_distrib, prod_const_one, mul_one_div]
          congr 1
          refine prod_congr rfl fun i _ => ?_
          push_cast
          rfl
        linarith
      calc
        ∑ p ∈ GoodP, ((Fiber S p).card : ℝ)
            ≤ ∑ p ∈ GoodP, ((N : ℝ) * (∏ i : Fin t, (1 : ℝ) / (p i : ℝ) ^ 2) + 1) :=
              sum_le_sum hterm
        _ ≤ ∑ p ∈ AllP, ((N : ℝ) * (∏ i : Fin t, (1 : ℝ) / (p i : ℝ) ^ 2) + 1) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (N : ℝ) * (∑ p ∈ AllP, ∏ i : Fin t, (1 : ℝ) / (p i : ℝ) ^ 2) + (AllP.card : ℝ) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
        _ = (N : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t + ((Ioo P B).card : ℝ) ^ t := by
              have hsp : ∑ p ∈ AllP, ∏ i : Fin t, (1 : ℝ) / (p i : ℝ) ^ 2 =
                  (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t :=
                (Finset.sum_pow' (s := Ioo P B) (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (n := t)).symm
              have hAllP_card : AllP.card = (Ioo P B).card ^ t := by
                simp [AllP]
              rw [hsp, hAllP_card, Nat.cast_pow]
        _ ≤ (N : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t + (B : ℝ) ^ t := by
              have hIoo_card : (Ioo P B).card ≤ B := by
                rw [Nat.card_Ioo]
                omega
              gcongr
    have hSub_card : Subsets.card = L.choose t := by
      simp [Subsets, card_powersetCard, Nat.card_Icc]
    calc
      (smoothBad.card : ℝ)
          ≤ ∑ S ∈ Subsets, ((N : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t + (B : ℝ) ^ t) :=
            h1.trans (sum_le_sum h2)
      _ = (L.choose t : ℝ) * ((N : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t + (B : ℝ) ^ t) := by
            rw [sum_const, nsmul_eq_mul, hSub_card]
  have hchoose_fac : (L.choose t : ℝ) * (t.factorial : ℝ) ≤ (L : ℝ) ^ t := by
    have hnat : L.choose t * t.factorial ≤ L ^ t := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow L t
    exact_mod_cast hnat
  have hmain_factor : ((2 : ℝ) ^ m) ^ k * ((L.choose t : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t) ≤ 1 := by
    have hsum_le : ∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 5 / (L : ℝ) := by
      calc
        ∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (P : ℝ) := sum_inv_sq_Ioo_real_le P B hP1
        _ ≤ 5 / (L : ℝ) := by
          have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
          have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
          rw [div_le_div_iff₀ hP_pos hL_pos]
          have : (L : ℝ) ≤ 5 * (P : ℝ) := by exact_mod_cast hL_le_5P
          linarith
    have htfac_ge : (10 : ℝ) ^ t ≤ (t.factorial : ℝ) := by
      exact_mod_cast ten_pow_le_factorial t ht25
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have htfac_pos : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
    have hch_le : (L.choose t : ℝ) * (5 / (L : ℝ)) ^ t ≤ (1 / 2 : ℝ) ^ t := by
      rw [div_pow]
      calc
        (L.choose t : ℝ) * ((5 : ℝ) ^ t / (L : ℝ) ^ t)
            ≤ ((L : ℝ) ^ t / (t.factorial : ℝ)) * ((5 : ℝ) ^ t / (L : ℝ) ^ t) := by
              have hch : (L.choose t : ℝ) ≤ (L : ℝ) ^ t / (t.factorial : ℝ) :=
                (le_div_iff₀ htfac_pos).mpr hchoose_fac
              gcongr
        _ = (5 : ℝ) ^ t / (t.factorial : ℝ) := by
              field_simp [hL_pos.ne']
        _ ≤ (5 : ℝ) ^ t / (10 : ℝ) ^ t := by
              gcongr
        _ = (1 / 2 : ℝ) ^ t := by
              rw [← div_pow]
              norm_num
    have hpow_le : ((2 : ℝ) ^ m) ^ k * (1 / 2 : ℝ) ^ t ≤ 1 := by
      rw [← pow_mul, one_div, inv_pow, ← div_eq_mul_inv]
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (by omega : m * k ≤ t)
    calc
      ((2 : ℝ) ^ m) ^ k * ((L.choose t : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t)
          ≤ ((2 : ℝ) ^ m) ^ k * ((L.choose t : ℝ) * (5 / (L : ℝ)) ^ t) := by
            gcongr
      _ ≤ ((2 : ℝ) ^ m) ^ k * (1 / 2 : ℝ) ^ t := by gcongr
      _ ≤ 1 := hpow_le
  have herr_nat : (2 ^ m) ^ k * (L.choose t * B ^ t) ≤ ⌊x⌋₊ := by
    have hch_le_pow : L.choose t ≤ (2 ^ k) ^ t := by
      have h1 : L.choose t ≤ L ^ t := by
        have h2 : L.choose t * t.factorial ≤ L ^ t := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow L t
        have h3 : 1 ≤ t.factorial := Nat.factorial_pos t
        nlinarith
      have hL_le : L ≤ 2 ^ k := by rw [hL_eq]; exact Nat.sub_le_of_le_add (by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : k - 1 ≤ k)
        omega)
      exact h1.trans (Nat.pow_le_pow_left hL_le t)
    have hB_eq : B = 2 ^ (2 * m * (k + 1) + 2) := by
      dsimp only [B, A]
      calc
        4 * ((2 ^ (k + 1)) ^ m) ^ 2 = 2 ^ 2 * 2 ^ ((k + 1) * m * 2) := by
          rw [← pow_mul, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide]
          congr 1
          ring
        _ = 2 ^ (2 + (k + 1) * m * 2) := by rw [← pow_add]
        _ = 2 ^ (2 * m * (k + 1) + 2) := by ring_nf
    have hexp : m * k + (k + (2 * m * (k + 1) + 2)) * t ≤ 10 * m ^ 2 * k ^ 2 := by
      have h1 : k + (2 * m * (k + 1) + 2) ≤ 3 * m * k := by nlinarith
      have h2 : t ≤ 3 * m * k := by dsimp only [t]; nlinarith
      nlinarith
    calc
      (2 ^ m) ^ k * (L.choose t * B ^ t)
          ≤ (2 ^ m) ^ k * ((2 ^ k) ^ t * (2 ^ (2 * m * (k + 1) + 2)) ^ t) := by
            rw [← hB_eq]
            exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hch_le_pow)
      _ = 2 ^ (m * k + (k + (2 * m * (k + 1) + 2)) * t) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1
            ring
      _ ≤ 2 ^ (10 * m ^ 2 * k ^ 2) := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ ⌊x⌋₊ := hkx
  have herr_real : ((2 : ℝ) ^ m) ^ k * ((L.choose t : ℝ) * (B : ℝ) ^ t) ≤ x := by
    have h1 : ((2 : ℝ) ^ m) ^ k * ((L.choose t : ℝ) * (B : ℝ) ^ t) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast herr_nat
    exact h1.trans (Nat.floor_le (by linarith))
  have hN_le : (N : ℝ) ≤ 3 * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp only [N]
    push_cast
    linarith
  calc
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ)
        ≤ ((2 : ℝ) ^ m) ^ k *
            ((L.choose t : ℝ) * ((N : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t + (B : ℝ) ^ t)) :=
          mul_le_mul_of_nonneg_left hcard_real (by positivity)
    _ = (N : ℝ) * (((2 : ℝ) ^ m) ^ k * ((L.choose t : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t)) +
          ((2 : ℝ) ^ m) ^ k * ((L.choose t : ℝ) * (B : ℝ) ^ t) := by ring
    _ ≤ (N : ℝ) * 1 + x := by
          have hfirst : (N : ℝ) * (((2 : ℝ) ^ m) ^ k *
              ((L.choose t : ℝ) * (∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2) ^ t)) ≤ (N : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left hmain_factor (by positivity)
          linarith
    _ ≤ 3 * x + x := by linarith
    _ = 4 * x := by ring

/-- Unified H1 bound for any subset S of range (2 * floor x + 5) satisfying smoothBad. -/
lemma h1_step (m k : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx5 : 5 ≤ x)
    (hkx : 2 ^ (10 * m ^ 2 * k ^ 2) ≤ ⌊x⌋₊)
    (S : Finset ℕ) (hS_sub : S ⊆ range (2 * ⌊x⌋₊ + 5))
    (hS_prop : ∀ v ∈ S, ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)) :
    ((2 : ℝ) ^ m) ^ k * (S.card : ℝ) ≤ max 4 (3 * ((2 : ℝ) ^ m) ^ (10 + m)) * x := by
  by_cases hk : k ≤ 10 + m
  · have hcard : (S.card : ℝ) ≤ (2 * ⌊x⌋₊ + 5 : ℝ) := by
      have hnat : S.card ≤ 2 * ⌊x⌋₊ + 5 := (card_le_card hS_sub).trans (by simp)
      exact_mod_cast hnat
    have hN3 : (2 * ⌊x⌋₊ + 5 : ℝ) ≤ 3 * x := by
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      linarith
    have hpow : ((2 : ℝ) ^ m) ^ k ≤ ((2 : ℝ) ^ m) ^ (10 + m) :=
      pow_le_pow_right₀ (by have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num); exact this) hk
    calc
      ((2 : ℝ) ^ m) ^ k * (S.card : ℝ)
          ≤ ((2 : ℝ) ^ m) ^ (10 + m) * (3 * x) :=
            mul_le_mul hpow (hcard.trans hN3) (by positivity) (by positivity)
      _ = (3 * ((2 : ℝ) ^ m) ^ (10 + m)) * x := by ring
      _ ≤ max 4 (3 * ((2 : ℝ) ^ m) ^ (10 + m)) * x :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  · have h4 : ((2 : ℝ) ^ m) ^ k * (S.card : ℝ) ≤ 4 * x :=
      sieve_bound_large_k m k hm (Nat.lt_of_not_le hk) x hx5 hkx S hS_sub hS_prop
    exact h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))

/-- Filter wrapper for H1 independent of DecidablePred synthesis. -/
lemma h1_filter_step (m k : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx5 : 5 ≤ x)
    (hkx : 2 ^ (10 * m ^ 2 * k ^ 2) ≤ ⌊x⌋₊)
    {p : ℕ → Prop} {dec : DecidablePred p}
    (hp : ∀ v, p v → ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ v + j ∧ q < (2 ^ (k + 1)) ^ m * (Nat.log 2 q + 1)) :
    ((2 : ℝ) ^ m) ^ k * ((@Finset.filter ℕ p dec (range (2 * ⌊x⌋₊ + 5))).card : ℝ) ≤
      max 4 (3 * ((2 : ℝ) ^ m) ^ (10 + m)) * x := by
  let _ : DecidablePred p := dec
  refine h1_step m k hm x hx5 hkx _ (filter_subset _ _) ?_
  intro v hv
  exact hp v (mem_filter.mp hv).2

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1.H1 := by
  intro m hm
  refine ⟨max 4 (3 * ((2 : ℝ) ^ m) ^ (10 + m)), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (5 : ℝ)] with x hx5 k hkx
  exact OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H1.h1_filter_step m k hm x hx5 hkx (fun _ h => h)
