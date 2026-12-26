import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Nonic-precision phase pinning, exact n-smooth/large-prime factorization of 1 + m^2,
exponential smooth-part bound, large-prime radical dominance, and CRT uniqueness of m
for R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.

Beyond 2^1536 (k >= 679), any surviving integral tangent quotient satisfies five sharper invariants:
1. Exact n-smooth / large-prime factorization: splitting 1 + m^2 at prime threshold n gives
   1 + m^2 = smoothPart n m * largeRad n m, where smoothPart n m collects all prime powers p <= n
   and largeRad n m is the squarefree product of all primes p > n dividing 1 + m^2.
2. Exponential n-smooth upper bound: combining split-factorial divisibility v_p(n!) <= v_p(A n)
   with the endpoint error product E <= 2^(49*n/8) yields smoothPart n m | E^2, hence
   smoothPart n m <= 2^(49*n/4).
3. Super-exponential large-prime radical dominance: from m.natAbs >= n^(9*n/20) and
   smoothPart n m <= 2^(49*n/4), we obtain largeRad n m >= n^(17*n/20) and
   n^(n/5) * m.natAbs < largeRad n m (in particular 2 * m.natAbs < largeRad n m).
4. Exact CRT uniqueness of m modulo largeRad n m: every prime p | largeRad n m has p > n and
   forces p | m - j for every j in [1, n] with p | j^2 + 1; because 2 * |m| < largeRad n m,
   m is uniquely determined in (-largeRad n m / 2, largeRad n m / 2) by these congruences.
5. Nonic-precision phase pinning: tenth-order rational telescoping on phaseDefect sharpens
   the exponential phase window from O(1 / n^7) to
   |t - (u + 5/(24*u) - 89/(1152*u^3) + 43265/(580608*u^5) - 6427097/(55738368*u^7))| < 1 / n^9
   where u = n + 1/2.

This splits R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3 cleanly across the 1792-bit and 2048-bit boundaries:
- H1: finite exclusion of half-periods 679 <= k <= 790 (covering 2^1536 <= n < 2^1792).
- H2: finite exclusion of half-periods 791 <= k <= 903 (covering 2^1792 <= n < 2^2048).
- H3: sharpened tail above 2^2048 (k >= 904) carrying nonic phase pinning, exact n-smooth /
  large-prime factorization, exponential smooth-part bound, large-prime radical dominance,
  CRT uniqueness of m, and all prior invariants.
-/

namespace ArctanR2H2Tail2048

open Arxiv.«2607.05739» Finset Filter
open scoped Topology

-- Section 1: Exact n-smooth / large-prime factorization and smooth-part bound

theorem smoothPart_mul_largeRad {n : ℕ} {m : ℤ}
    (hsqf : ∀ p : ℕ, p.Prime → n < p → (1 + m.natAbs ^ 2).factorization p ≤ 1) :
    1 + m.natAbs ^ 2 =
      (∏ p ∈ (1 + m.natAbs ^ 2).primeFactors.filter (· ≤ n), p ^ ((1 + m.natAbs ^ 2).factorization p)) *
      (∏ p ∈ (1 + m.natAbs ^ 2).primeFactors.filter (n < ·), p) := by
  set M := 1 + m.natAbs ^ 2
  have hM_ne : M ≠ 0 := by positivity
  have hfac : M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hM_ne).symm
  have hsplit : ∏ p ∈ M.primeFactors, p ^ (M.factorization p) =
      (∏ p ∈ M.primeFactors.filter (· ≤ n), p ^ (M.factorization p)) *
      (∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ n), p ^ (M.factorization p)) :=
    (Finset.prod_filter_mul_prod_filter_not M.primeFactors (· ≤ n) (fun p => p ^ (M.factorization p))).symm
  have hfilt : M.primeFactors.filter (fun p => ¬ p ≤ n) = M.primeFactors.filter (n < ·) := by
    ext p; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  have hrad : ∏ p ∈ M.primeFactors.filter (n < ·), p ^ (M.factorization p) =
      ∏ p ∈ M.primeFactors.filter (n < ·), p := by
    apply prod_congr rfl
    intro p hp
    obtain ⟨hmem, hgt⟩ := mem_filter.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hdvd : p ∣ M := Nat.dvd_of_mem_primeFactors hmem
    have hge1 : 1 ≤ M.factorization p := (hprime.dvd_iff_one_le_factorization hM_ne).mp hdvd
    have hle1 : M.factorization p ≤ 1 := hsqf p hprime hgt
    have heq1 : M.factorization p = 1 := by omega
    rw [heq1, pow_one]
  calc
    M = ∏ p ∈ M.primeFactors, p ^ (M.factorization p) := hfac
    _ = (∏ p ∈ M.primeFactors.filter (· ≤ n), p ^ (M.factorization p)) *
        (∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ n), p ^ (M.factorization p)) := hsplit
    _ = (∏ p ∈ M.primeFactors.filter (· ≤ n), p ^ (M.factorization p)) *
        (∏ p ∈ M.primeFactors.filter (n < ·), p) := by rw [hfilt, hrad]

theorem smoothPart_le_two_pow {n : ℕ} {m : ℤ} (hn : 2 ^ 64 ≤ n) (hm : B n = A n * m)
    (hsplit : ∀ p : ℕ, p.Prime → p % 4 = 1 → n.factorial.factorization p ≤ (A n).natAbs.factorization p)
    (hval2 : (1 + m.natAbs ^ 2).factorization 2 = ((n + 1) / 2) % 2) :
    (∏ p ∈ (1 + m.natAbs ^ 2).primeFactors.filter (· ≤ n), p ^ ((1 + m.natAbs ^ 2).factorization p)) ≤
      2 ^ (49 * n / 4) := by
  set M := 1 + m.natAbs ^ 2
  set Sp := ∏ p ∈ M.primeFactors.filter (· ≤ n), p ^ (M.factorization p)
  have hM_ne : M ≠ 0 := by positivity
  have hA_ne : (A n).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ArctanGlobal.real_ne_zero n)
  have homega : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) = (A n).natAbs ^ 2 * M := by
    rw [ArctanGlobal.product_norm, hm, Int.natAbs_mul]; ring
  let E := ∏ p ∈ (Icc 1 (2 * n)).filter Nat.Prime, p ^ (Nat.log p (n ^ 2 + 1))
  obtain ⟨hE_pos, hE_pows, hE_upper⟩ := ArctanPrimeErrorLemmas.error_product n hn
  change 0 < E at hE_pos
  change ∀ p : ℕ, p.Prime → p ≤ 2 * n → p ^ (Nat.log p (n ^ 2 + 1)) ∣ E at hE_pows
  change E ≤ 2 ^ (49 * n / 8) at hE_upper
  have hS_pos : 0 < Sp :=
    prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
  have hS_dvd : Sp ∣ E ^ 2 := by
    apply (Nat.factorization_le_iff_dvd hS_pos.ne' (pow_ne_zero 2 hE_pos.ne')).mp
    intro p
    dsimp only [Sp]
    rw [Nat.factorization_prod_apply (fun q hq =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero)]
    by_cases hp_mem : p ∈ M.primeFactors.filter (· ≤ n)
    · rw [Finset.sum_eq_single p]
      · obtain ⟨hpm, hpn⟩ := mem_filter.mp hp_mem
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
        rw [hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_pow,
          Finsupp.smul_apply, smul_eq_mul]
        have hE_ge : Nat.log p (n ^ 2 + 1) ≤ E.factorization p :=
          (hp.pow_dvd_iff_le_factorization hE_pos.ne').mp (hE_pows p hp (by omega))
        by_cases hp2 : p = 2
        · subst hp2
          have hlog2 : 1 ≤ Nat.log 2 (n ^ 2 + 1) :=
            Nat.le_log_of_pow_le (by decide) (by nlinarith)
          have hmod2 : ((n + 1) / 2) % 2 ≤ 1 := by omega
          omega
        · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
          by_cases h3 : p % 4 = 3
          · exfalso
            have hdvdM : p ∣ M := Nat.dvd_of_mem_primeFactors hpm
            have hdvd_om : p ∣ ∏ k ∈ Icc 1 n, (k ^ 2 + 1) := by
              rw [homega]; exact dvd_mul_of_dvd_right hdvdM _
            have hpos_om : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) ≠ 0 :=
              (prod_pos fun _ _ => by positivity).ne'
            have h1 := (hp.dvd_iff_one_le_factorization hpos_om).mp hdvd_om
            have h0 := ArctanGlobal.inert_order_zero n hp h3
            omega
          · have h1 : p % 4 = 1 := by omega
            have hval_om : (∏ k ∈ Icc 1 n, (k ^ 2 + 1)).factorization p =
                2 * (A n).natAbs.factorization p + M.factorization p := by
              rw [homega, Nat.factorization_mul (pow_ne_zero 2 hA_ne) hM_ne, Finsupp.add_apply,
                Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hpb := ArctanCert.Valuations.product_bound_all n hp
            have hsf := hsplit p hp h1
            omega
      · intro q hq hne
        rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization_pow]
        simp [hne]
      · intro h; exact (h hp_mem).elim
    · have h0 : ∑ q ∈ M.primeFactors.filter (· ≤ n), (q ^ M.factorization q).factorization p = 0 := by
        apply sum_eq_zero; intro q hq
        have hne : q ≠ p := fun he => hp_mem (he ▸ hq)
        rw [(Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization_pow]
        simp [hne]
      rw [h0]; exact Nat.zero_le _
  have hS_le_E2 : Sp ≤ E ^ 2 := Nat.le_of_dvd (pow_pos hE_pos 2) hS_dvd
  have hE2_le : E ^ 2 ≤ 2 ^ (49 * n / 4) := by
    calc
      E ^ 2 ≤ (2 ^ (49 * n / 8)) ^ 2 := Nat.pow_le_pow_left hE_upper 2
      _ = 2 ^ (2 * (49 * n / 8)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ 2 ^ (49 * n / 4) := Nat.pow_le_pow_right (by decide) (by omega)
  exact hS_le_E2.trans hE2_le

-- Section 2: Large-prime radical dominance and CRT uniqueness of m

theorem largeRad_bounds {n S Q : ℕ} {m : ℤ} (hn : 2 ^ 1536 ≤ n)
    (hfac : 1 + m.natAbs ^ 2 = S * Q)
    (hsmooth : S ≤ 2 ^ (49 * n / 4))
    (hm_lo : n ^ (9 * n / 20) ≤ m.natAbs) (hm_hi : m.natAbs ≤ n ^ (3 * n / 5)) :
    n ^ (17 * n / 20) ≤ Q ∧ n ^ (n / 5) * m.natAbs < Q := by
  have hn_256 : 256 ≤ n := by
    have h1 : 256 ≤ 2 ^ 8 := by decide
    exact h1.trans ((Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 1536)).trans hn)
  have hn_pos : 0 < n := by omega
  have hstep1 : 2 ^ (49 * n / 4) < n ^ (n / 25) := by
    have h1 : 49 * n / 4 < 1536 * (n / 25) := by omega
    calc
      2 ^ (49 * n / 4) < 2 ^ (1536 * (n / 25)) := Nat.pow_lt_pow_right (by decide) h1
      _ = (2 ^ 1536) ^ (n / 25) := by rw [pow_mul]
      _ ≤ n ^ (n / 25) := Nat.pow_le_pow_left hn _
  have hS_lt : S < n ^ (n / 25) := lt_of_le_of_lt hsmooth hstep1
  have hpow_exp : 17 * n / 20 + n / 25 ≤ 2 * (9 * n / 20) := by omega
  have hprod_lt : S * n ^ (17 * n / 20) < 1 + m.natAbs ^ 2 := by
    calc
      S * n ^ (17 * n / 20)
          < n ^ (n / 25) * n ^ (17 * n / 20) :=
            Nat.mul_lt_mul_of_pos_right hS_lt (pow_pos hn_pos _)
      _ = n ^ (17 * n / 20 + n / 25) := by rw [← pow_add, Nat.add_comm]
      _ ≤ n ^ (2 * (9 * n / 20)) := Nat.pow_le_pow_right hn_pos hpow_exp
      _ = (n ^ (9 * n / 20)) ^ 2 := by rw [Nat.mul_comm, pow_mul]
      _ ≤ m.natAbs ^ 2 := Nat.pow_le_pow_left hm_lo 2
      _ < 1 + m.natAbs ^ 2 := by omega
  rw [hfac] at hprod_lt
  have hQ_gt : n ^ (17 * n / 20) < Q := Nat.lt_of_mul_lt_mul_left hprod_lt
  have hdom : n ^ (n / 5) * m.natAbs < Q := by
    have hexp2 : n / 5 + 3 * n / 5 ≤ 17 * n / 20 := by omega
    calc
      n ^ (n / 5) * m.natAbs ≤ n ^ (n / 5) * n ^ (3 * n / 5) :=
        Nat.mul_le_mul_left _ hm_hi
      _ = n ^ (n / 5 + 3 * n / 5) := (pow_add n _ _).symm
      _ ≤ n ^ (17 * n / 20) := Nat.pow_le_pow_right hn_pos hexp2
      _ < Q := hQ_gt
  exact ⟨hQ_gt.le, hdom⟩

private lemma prod_primes_dvd {S : Finset ℕ} {k : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ k) :
    ∏ p ∈ S, p ∣ k := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hp a (mem_insert_self a s)
    have ha_d : a ∣ k := hd a (mem_insert_self a s)
    have hs_d : ∏ x ∈ s, x ∣ k :=
      ih (fun p h => hp p (mem_insert_of_mem h)) (fun p h => hd p (mem_insert_of_mem h))
    have hcop : Nat.Coprime a (∏ x ∈ s, x) :=
      Nat.Coprime.prod_right fun b hb =>
        (ha_p.coprime_iff_not_dvd).mpr fun hdiv =>
          ha (((hp b (mem_insert_of_mem hb)).eq_one_or_self_of_dvd a hdiv).resolve_left ha_p.ne_one ▸ hb)
    exact hcop.mul_dvd_of_dvd_of_dvd ha_d hs_d

theorem crt_unique_m {n : ℕ} {m : ℤ} (hn : 2 ^ 1536 ≤ n) (hm : B n = A n * m)
    (hdom : 2 * m.natAbs < ∏ p ∈ (1 + m.natAbs ^ 2).primeFactors.filter (n < ·), p)
    (hdich : ∀ p : ℕ, p.Prime → p % 4 = 1 → n < p → p ≤ 2 * n →
      ∀ r ∈ Icc 1 (p / 2), p ∣ r ^ 2 + 1 →
        (p ≤ n + r → (p : ℤ) ∣ A n ∧ ¬ p ∣ 1 + m.natAbs ^ 2) ∧
        (n + r < p → ¬ (p : ℤ) ∣ A n ∧ (1 + m.natAbs ^ 2).factorization p = 1 ∧ (p : ℤ) ∣ m - (r : ℤ)))
    (hlarge : ∀ j ∈ Icc 1 n, ∀ p : ℕ, p.Prime → n + j < p → p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m - (j : ℤ))
    {m' : ℤ} (hm'_small : 2 * m'.natAbs < ∏ p ∈ (1 + m.natAbs ^ 2).primeFactors.filter (n < ·), p)
    (hm'_congr : ∀ p : ℕ, p ∈ (1 + m.natAbs ^ 2).primeFactors.filter (n < ·) →
      ∀ j ∈ Icc 1 n, p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m' - (j : ℤ)) :
    m' = m := by
  have hn_256 : 256 ≤ n := by
    have h1 : 256 ≤ 2 ^ 8 := by decide
    exact h1.trans ((Nat.pow_le_pow_right (by decide) (by decide : 8 ≤ 1536)).trans hn)
  set M := 1 + m.natAbs ^ 2
  set S := M.primeFactors.filter (n < ·)
  set Q := ∏ p ∈ S, p
  have homega : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) = (A n).natAbs ^ 2 * M := by
    rw [ArctanGlobal.product_norm, hm, Int.natAbs_mul]; ring
  have hprime_dvd : ∀ p ∈ S, (p : ℤ) ∣ m - m' := by
    intro p hpS
    obtain ⟨hpm, hgt⟩ := mem_filter.mp hpS
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hpM : p ∣ M := Nat.dvd_of_mem_primeFactors hpm
    have hp_om : p ∣ ∏ k ∈ Icc 1 n, (k ^ 2 + 1) := by
      rw [homega]; exact dvd_mul_of_dvd_right hpM _
    obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp_om
    have hj_le : j ≤ n := (mem_Icc.mp hj).2
    have hmj : (p : ℤ) ∣ m - (j : ℤ) := by
      by_cases h2n : 2 * n < p
      · exact hlarge j hj p hp (by omega) hpj
      · have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
        have hmod1 : p % 4 = 1 := by
          by_cases h3 : p % 4 = 3
          · exfalso
            have hpos : ∏ k ∈ Icc 1 n, (k ^ 2 + 1) ≠ 0 := (prod_pos fun _ _ => by positivity).ne'
            have h1 := (hp.dvd_iff_one_le_factorization hpos).mp hp_om
            have h0 := ArctanGlobal.inert_order_zero n hp h3
            omega
          · omega
        have hj_half : j ≤ p / 2 := by
          by_contra hbig
          push Not at hbig
          let r := p - j
          have hr_mem : r ∈ Icc 1 (p / 2) := mem_Icc.mpr ⟨by omega, by omega⟩
          have hr_dvd : p ∣ r ^ 2 + 1 := by
            have hcast : ((p - j : ℕ) : ℤ) ^ 2 + 1 =
                (p : ℤ) * ((p : ℤ) - 2 * (j : ℤ)) + ((j : ℤ) ^ 2 + 1) := by
              rw [Nat.cast_sub (by omega : j ≤ p)]; ring
            have hdZ : (p : ℤ) ∣ ((p - j : ℕ) : ℤ) ^ 2 + 1 := by
              rw [hcast]
              exact dvd_add (dvd_mul_right _ _) (by exact_mod_cast hpj)
            exact_mod_cast hdZ
          have hnotM := ((hdich p hp hmod1 hgt (by omega) r hr_mem hr_dvd).1 (by omega)).2
          exact hnotM hpM
        have hj_mem_half : j ∈ Icc 1 (p / 2) := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, hj_half⟩
        have hgt_r : n + j < p := by
          by_contra hle
          exact ((hdich p hp hmod1 hgt (by omega) j hj_mem_half hpj).1 (by omega)).2 hpM
        exact ((hdich p hp hmod1 hgt (by omega) j hj_mem_half hpj).2 hgt_r).2.2
    have hm'j : (p : ℤ) ∣ m' - (j : ℤ) := hm'_congr p hpS j hj hpj
    have hsub := dvd_sub hmj hm'j
    simpa only [sub_sub_sub_cancel_right] using hsub
  have hQ_dvd_nat : Q ∣ (m - m').natAbs :=
    prod_primes_dvd (fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (fun p hp => Int.natCast_dvd.mp (hprime_dvd p hp))
  have hsmall : (m - m').natAbs < Q := by
    have htri : (m - m').natAbs ≤ m.natAbs + m'.natAbs := Int.natAbs_sub_le m m'
    omega
  have hzero : (m - m').natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hQ_dvd_nat hsmall
  have hsub0 : m - m' = 0 := Int.natAbs_eq_zero.mp hzero
  omega

-- Section 3: Tenth-order rational telescoping and nonic-precision phase pinning (O(1 / n^9))

private lemma nonneg_on_tenth {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 10), HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 10), 0 ≤ g x)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 10) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 10))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 10) from ⟨le_rfl, by norm_num⟩)
    ⟨hx0, hx1⟩ hx0

private lemma nonneg_on_half {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (g x) x)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g x)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 ≤ f x := by
  have mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (0 : ℝ) (1 / 2))
    (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt)
    (fun y hy => hpos y (interior_subset hy))
  simpa only [hz] using mono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) from ⟨le_rfl, by norm_num⟩)
    ⟨hx0, hx1⟩ hx0

private lemma rational_pow_hasDerivAt (k : ℕ) {x : ℝ} (h2m : 2 - x ≠ 0) (h2p : 2 + x ≠ 0) :
    HasDerivAt (fun y : ℝ => (2 * y / (2 - y)) ^ k - (2 * y / (2 + y)) ^ k)
      ((k : ℝ) * (2 * x / (2 - x)) ^ (k - 1) * (4 / (2 - x) ^ 2) -
       (k : ℝ) * (2 * x / (2 + x)) ^ (k - 1) * (4 / (2 + x) ^ 2)) x := by
  have hqm : HasDerivAt (fun y : ℝ => 2 * y / (2 - y)) (4 / (2 - x) ^ 2) x := by
    have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).div ((hasDerivAt_id x).const_sub (2 : ℝ)) h2m
    exact h.congr_deriv (by simp only [id_eq]; field_simp [h2m]; ring)
  have hqp : HasDerivAt (fun y : ℝ => 2 * y / (2 + y)) (4 / (2 + x) ^ 2) x := by
    have h := ((hasDerivAt_id x).const_mul (2 : ℝ)).div ((hasDerivAt_id x).const_add (2 : ℝ)) h2p
    exact h.congr_deriv (by simp only [id_eq]; field_simp [h2p]; ring)
  exact (hqm.pow k).sub (hqp.pow k)

private lemma tenth_order_diff_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 10) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let g := fun y : ℝ =>
      (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) -
      (19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4) +
      (755 : ℝ) / 8064 * ((2 * y / (2 - y)) ^ 6 - (2 * y / (2 + y)) ^ 6) -
      (2537 : ℝ) / 18432 * ((2 * y / (2 - y)) ^ 8 - (2 * y / (2 + y)) ^ 8)
    0 ≤ d x - g x ∧ d x - g x ≤ 4 * x ^ 11 := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let g : ℝ → ℝ := fun y =>
    (5 : ℝ) / 24 * ((2 * y / (2 - y)) ^ 2 - (2 * y / (2 + y)) ^ 2) -
    (19 : ℝ) / 192 * ((2 * y / (2 - y)) ^ 4 - (2 * y / (2 + y)) ^ 4) +
    (755 : ℝ) / 8064 * ((2 * y / (2 - y)) ^ 6 - (2 * y / (2 + y)) ^ 6) -
    (2537 : ℝ) / 18432 * ((2 * y / (2 - y)) ^ 8 - (2 * y / (2 + y)) ^ 8)
  let N : ℝ → ℝ := fun y =>
    63467 * y ^ 8 + 9637040 * y ^ 6 + 153083040 * y ^ 4 + 551476992 * y ^ 2 + 531014400
  let dg : ℝ → ℝ := fun y => y ^ 10 * N y / (63 * (4 - y ^ 2) ^ 9 * (1 + y ^ 2))
  have hderiv : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 10), HasDerivAt (fun z => d z - g z) (dg y) y := by
    intro y ⟨hy0, hy1⟩
    have h2m : 2 - y ≠ 0 := by linarith
    have h2p : 2 + y ≠ 0 := by linarith
    have h4 : 4 - y ^ 2 ≠ 0 := by nlinarith
    have h1s : 1 + y ^ 2 ≠ 0 := by positivity
    have hd := ArctanR2H2Phase.phaseDefect_hasDerivAt hy0 (by linarith)
    have h2 := (rational_pow_hasDerivAt 2 h2m h2p).const_mul ((5 : ℝ) / 24)
    have h4' := (rational_pow_hasDerivAt 4 h2m h2p).const_mul ((19 : ℝ) / 192)
    have h6 := (rational_pow_hasDerivAt 6 h2m h2p).const_mul ((755 : ℝ) / 8064)
    have h8 := (rational_pow_hasDerivAt 8 h2m h2p).const_mul ((2537 : ℝ) / 18432)
    refine (hd.sub (((h2.sub h4').add h6).sub h8)).congr_deriv ?_
    dsimp only [dg, N]
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    set a : ℝ := 2 - y
    set b : ℝ := 2 + y
    have hm1 : (2 : ℝ) * (2 * y / a) ^ 1 * (4 / a ^ 2) = 16 * y * a ^ 6 / a ^ 9 := by field_simp [h2m]; ring
    have hp1 : (2 : ℝ) * (2 * y / b) ^ 1 * (4 / b ^ 2) = 16 * y * b ^ 6 / b ^ 9 := by field_simp [h2p]; ring
    have hm3 : (4 : ℝ) * (2 * y / a) ^ 3 * (4 / a ^ 2) = 128 * y ^ 3 * a ^ 4 / a ^ 9 := by field_simp [h2m]; ring
    have hp3 : (4 : ℝ) * (2 * y / b) ^ 3 * (4 / b ^ 2) = 128 * y ^ 3 * b ^ 4 / b ^ 9 := by field_simp [h2p]; ring
    have hm5 : (6 : ℝ) * (2 * y / a) ^ 5 * (4 / a ^ 2) = 768 * y ^ 5 * a ^ 2 / a ^ 9 := by field_simp [h2m]; ring
    have hp5 : (6 : ℝ) * (2 * y / b) ^ 5 * (4 / b ^ 2) = 768 * y ^ 5 * b ^ 2 / b ^ 9 := by field_simp [h2p]; ring
    have hm7 : (8 : ℝ) * (2 * y / a) ^ 7 * (4 / a ^ 2) = 4096 * y ^ 7 / a ^ 9 := by field_simp [h2m]; ring
    have hp7 : (8 : ℝ) * (2 * y / b) ^ 7 * (4 / b ^ 2) = 4096 * y ^ 7 / b ^ 9 := by field_simp [h2p]; ring
    rw [hm1, hp1, hm3, hp3, hm5, hp5, hm7, hp7]
    set PA : ℝ := (5 : ℝ) / 24 * (16 * y * a ^ 6) - (19 : ℝ) / 192 * (128 * y ^ 3 * a ^ 4) +
      (755 : ℝ) / 8064 * (768 * y ^ 5 * a ^ 2) - (2537 : ℝ) / 18432 * (4096 * y ^ 7)
    set PB : ℝ := (5 : ℝ) / 24 * (16 * y * b ^ 6) - (19 : ℝ) / 192 * (128 * y ^ 3 * b ^ 4) +
      (755 : ℝ) / 8064 * (768 * y ^ 5 * b ^ 2) - (2537 : ℝ) / 18432 * (4096 * y ^ 7)
    have hcomb :
        (5 : ℝ) / 24 * (16 * y * a ^ 6 / a ^ 9 - 16 * y * b ^ 6 / b ^ 9) -
        (19 : ℝ) / 192 * (128 * y ^ 3 * a ^ 4 / a ^ 9 - 128 * y ^ 3 * b ^ 4 / b ^ 9) +
        (755 : ℝ) / 8064 * (768 * y ^ 5 * a ^ 2 / a ^ 9 - 768 * y ^ 5 * b ^ 2 / b ^ 9) -
        (2537 : ℝ) / 18432 * (4096 * y ^ 7 / a ^ 9 - 4096 * y ^ 7 / b ^ 9) =
        PA / a ^ 9 - PB / b ^ 9 := by
      dsimp only [PA, PB]; ring
    rw [hcomb]
    have h4f : 4 - y ^ 2 = a * b := by dsimp only [a, b]; ring
    rw [h4f]
    field_simp [h2m, h2p, h1s]
    dsimp only [PA, PB, a, b]
    ring
  have hdg_bounds : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 10), 0 ≤ dg y ∧ dg y ≤ 44 * y ^ 10 := by
    intro y ⟨hy0, hy1⟩
    have hy2 : y ^ 2 ≤ 1 / 100 := by nlinarith
    have hy4 : y ^ 4 ≤ 1 / 10000 := by
      have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
      nlinarith [sq_nonneg y]
    have hy6 : y ^ 6 ≤ 1 / 1000000 := by
      have : y ^ 6 = y ^ 2 * y ^ 4 := by ring
      nlinarith [sq_nonneg y]
    have hy8 : y ^ 8 ≤ 1 / 100000000 := by
      have : y ^ 8 = y ^ 4 * y ^ 4 := by ring
      nlinarith [sq_nonneg (y ^ 2)]
    have hN_nn : 0 ≤ N y := by dsimp only [N]; positivity
    have hN_hi : N y ≤ 537000000 := by
      dsimp only [N]
      linarith only [hy2, hy4, hy6, hy8]
    have h4lo : (399 / 100 : ℝ) ≤ 4 - y ^ 2 := by linarith
    have h4pow : (399 / 100 : ℝ) ^ 9 ≤ (4 - y ^ 2) ^ 9 :=
      pow_le_pow_left₀ (by norm_num) h4lo 9
    have hden_lo : 63 * (399 / 100 : ℝ) ^ 9 ≤ 63 * (4 - y ^ 2) ^ 9 * (1 + y ^ 2) := by
      have h1le : (1 : ℝ) ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg y]
      have hpos : (0 : ℝ) < 63 * (399 / 100 : ℝ) ^ 9 := by positivity
      have hmul : 63 * (399 / 100 : ℝ) ^ 9 ≤ 63 * (4 - y ^ 2) ^ 9 := by linarith
      nlinarith only [hmul, h1le, hpos]
    have hden_pos : 0 < 63 * (4 - y ^ 2) ^ 9 * (1 + y ^ 2) :=
      lt_of_lt_of_le (by positivity) hden_lo
    constructor
    · dsimp only [dg]; exact div_nonneg (mul_nonneg (pow_nonneg hy0 10) hN_nn) hden_pos.le
    · dsimp only [dg]
      rw [div_le_iff₀ hden_pos]
      have hconst : (537000000 : ℝ) ≤ 44 * (63 * (399 / 100 : ℝ) ^ 9) := by norm_num
      have hstep : N y ≤ 44 * (63 * (4 - y ^ 2) ^ 9 * (1 + y ^ 2)) := by
        linarith only [hN_hi, hconst, hden_lo]
      have hy10 : 0 ≤ y ^ 10 := pow_nonneg hy0 10
      nlinarith only [hstep, hy10]
  have hz : d 0 - g 0 = 0 := by norm_num [d, g]
  constructor
  · exact nonneg_on_tenth hz hderiv (fun y hy => (hdg_bounds y hy).1) h0 h1
  · apply sub_nonneg.mp
    refine nonneg_on_tenth (f := fun y => 4 * y ^ 11 - (d y - g y))
      (g := fun y => 44 * y ^ 10 - dg y) (by rw [hz]; norm_num) (fun y hy => ?_)
      (fun y hy => sub_nonneg.mpr (hdg_bounds y hy).2) h0 h1
    have hp : HasDerivAt (fun z : ℝ => 4 * z ^ 11) (44 * y ^ 10) y :=
      ((hasDerivAt_pow 11 y).const_mul (4 : ℝ)).congr_deriv (by ring)
    exact hp.sub (hderiv y hy)

private lemma inv_pow_11_le_diff {u : ℝ} (hu : 0 < u) :
    4 * (1 / (u + 1)) ^ 11 ≤ 1 / (2 * u ^ 10) - 1 / (2 * (u + 1) ^ 10) := by
  have hu1 : (0 : ℝ) < u + 1 := by linarith
  have hden : (0 : ℝ) < 2 * u ^ 10 * (u + 1) ^ 11 := by positivity
  have hbin : 8 * u ^ 10 ≤ ((u + 1) ^ 10 - u ^ 10) * (u + 1) := by
    have hdiff : ((u + 1) ^ 10 - u ^ 10) * (u + 1) - 8 * u ^ 10 =
        2 * u ^ 10 + 55 * u ^ 9 + 165 * u ^ 8 + 330 * u ^ 7 + 462 * u ^ 6 +
        462 * u ^ 5 + 330 * u ^ 4 + 165 * u ^ 3 + 55 * u ^ 2 + 11 * u + 1 := by ring
    have hpos : (0 : ℝ) ≤ 2 * u ^ 10 + 55 * u ^ 9 + 165 * u ^ 8 + 330 * u ^ 7 + 462 * u ^ 6 +
        462 * u ^ 5 + 330 * u ^ 4 + 165 * u ^ 3 + 55 * u ^ 2 + 11 * u + 1 := by positivity
    linarith only [hdiff, hpos]
  have hmul : 4 * (1 / (u + 1)) ^ 11 * (2 * u ^ 10 * (u + 1) ^ 11) = 8 * u ^ 10 := by
    have h1 : (1 / (u + 1)) ^ 11 * (u + 1) ^ 11 = 1 := by
      rw [← mul_pow, one_div_mul_cancel hu1.ne', one_pow]
    calc 4 * (1 / (u + 1)) ^ 11 * (2 * u ^ 10 * (u + 1) ^ 11)
        = 8 * u ^ 10 * ((1 / (u + 1)) ^ 11 * (u + 1) ^ 11) := by ring
      _ = 8 * u ^ 10 := by rw [h1, mul_one]
  have hrhs : (1 / (2 * u ^ 10) - 1 / (2 * (u + 1) ^ 10)) * (2 * u ^ 10 * (u + 1) ^ 11) =
      ((u + 1) ^ 10 - u ^ 10) * (u + 1) := by
    have h1 : (u + 1) ^ 11 = (u + 1) ^ 10 * (u + 1) := by ring
    rw [sub_mul, h1]
    have ha : 1 / (2 * u ^ 10) * (2 * u ^ 10 * ((u + 1) ^ 10 * (u + 1))) = (u + 1) ^ 10 * (u + 1) := by
      rw [← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    have hb : 1 / (2 * (u + 1) ^ 10) * (2 * u ^ 10 * ((u + 1) ^ 10 * (u + 1))) = u ^ 10 * (u + 1) := by
      have hne : (2 : ℝ) * (u + 1) ^ 10 ≠ 0 := by positivity
      calc 1 / (2 * (u + 1) ^ 10) * (2 * u ^ 10 * ((u + 1) ^ 10 * (u + 1)))
          = (1 / (2 * (u + 1) ^ 10) * (2 * (u + 1) ^ 10)) * (u ^ 10 * (u + 1)) := by ring
        _ = u ^ 10 * (u + 1) := by rw [one_div_mul_cancel hne, one_mul]
    rw [ha, hb]; ring
  exact le_of_mul_le_mul_right (by linarith only [hbin, hmul, hrhs]) hden

private lemma tendsto_div_const_mul_pow (a b c : ℝ) {m : ℕ} (hm : m ≠ 0) (hb : 0 < b) :
    Tendsto (fun N : ℕ => a / (b * ((N : ℝ) + c) ^ m)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) + c) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h2 : Tendsto (fun N : ℕ => ((N : ℝ) + c) ^ m) atTop atTop :=
    (tendsto_pow_atTop hm).comp h1
  have h3 : Tendsto (fun N : ℕ => b * ((N : ℝ) + c) ^ m) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hb h2
  exact tendsto_const_nhds.div_atTop h3

private lemma phaseConst_tenth_order_bounds (n : ℕ) (hn : 10 ≤ n) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let u : ℝ := (n : ℝ) + 1 / 2
    let P4 : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) - 2537 / (18432 * u ^ 8)
    P4 ≤ angleSum n - Real.log u - c ∧
    angleSum n - Real.log u - c ≤ P4 + 1 / (2 * (n : ℝ) ^ 10) := by
  let d : ℝ → ℝ := fun x => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let T : ℝ → ℝ := fun x =>
    5 / (24 * (x + 1 / 2) ^ 2) - 19 / (192 * (x + 1 / 2) ^ 4) +
    755 / (8064 * (x + 1 / 2) ^ 6) - 2537 / (18432 * (x + 1 / 2) ^ 8)
  have hsum : Summable (fun k : ℕ => d (1 / (((n + k : ℕ) : ℝ) + 1))) := by
    simpa only [Function.comp_def, add_comm] using
      ArctanR2H2Phase.phaseDefect_summable.comp_injective (add_left_injective n)
  have hsplit := ArctanR2H2Phase.phaseConst_eq_sub_tsum n
  dsimp only at hsplit ⊢
  have htail : angleSum n - Real.log ((n : ℝ) + 1 / 2) - (-Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))) =
      ∑' k : ℕ, d (1 / (((n + k : ℕ) : ℝ) + 1)) := by
    linarith only [hsplit]
  rw [htail]
  have hstep (k : ℕ) :
      T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) ≤ d (1 / (((n + k : ℕ) : ℝ) + 1)) ∧
      d (1 / (((n + k : ℕ) : ℝ) + 1)) ≤
        T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) +
        4 * (1 / ((n : ℝ) + (k : ℝ) + 1)) ^ 11 := by
    have hu : (10 : ℝ) ≤ (n : ℝ) + (k : ℝ) + 1 := by
      have : (10 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hx0 : 0 ≤ 1 / ((n : ℝ) + (k : ℝ) + 1) := by positivity
    have hx1 : 1 / ((n : ℝ) + (k : ℝ) + 1) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) hu
    have hloc := tenth_order_diff_bounds hx0 hx1
    dsimp only at hloc
    have h1 : 2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1)) =
        1 / ((n : ℝ) + (k : ℝ) + 1 / 2) := by
      have h2m : 2 - 1 / ((n : ℝ) + (k : ℝ) + 1) ≠ 0 := by linarith
      rw [div_eq_div_iff h2m (by positivity)]
      field_simp [show (n : ℝ) + (k : ℝ) + 1 ≠ 0 by linarith]
      ring
    have h2 : 2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1)) =
        1 / ((n : ℝ) + (k : ℝ) + 1 + 1 / 2) := by
      have h2p : 2 + 1 / ((n : ℝ) + (k : ℝ) + 1) ≠ 0 := by positivity
      rw [div_eq_div_iff h2p (by positivity)]
      field_simp [show (n : ℝ) + (k : ℝ) + 1 ≠ 0 by linarith]
    have hg_eq : (5 : ℝ) / 24 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 2 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 2) -
        (19 : ℝ) / 192 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 4 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 4) +
        (755 : ℝ) / 8064 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 6 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 6) -
        (2537 : ℝ) / 18432 * ((2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 - 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 8 -
        (2 * (1 / ((n : ℝ) + (k : ℝ) + 1)) / (2 + 1 / ((n : ℝ) + (k : ℝ) + 1))) ^ 8) =
        T ((n : ℝ) + k) - T ((n : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      rw [h1, h2]
      dsimp only [T]
      push_cast
      have hdiv (c d x : ℝ) (m : ℕ) : (c / d) * (1 / x) ^ m = c / (d * x ^ m) := by
        rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      simp only [mul_sub, hdiv]
      ring
    have harg : (((n + k : ℕ) : ℝ) + 1) = (n : ℝ) + (k : ℝ) + 1 := by push_cast; ring
    rw [harg]
    rw [hg_eq] at hloc
    exact ⟨by linarith only [hloc.1], by linarith only [hloc.2]⟩
  have hfin (N : ℕ) :
      T (n : ℝ) - T ((n : ℝ) + N) ≤ ∑ k ∈ range N, d (1 / (((n + k : ℕ) : ℝ) + 1)) ∧
      ∑ k ∈ range N, d (1 / (((n + k : ℕ) : ℝ) + 1)) ≤
        T (n : ℝ) - T ((n : ℝ) + N) + 1 / (2 * (n : ℝ) ^ 10) - 1 / (2 * ((n : ℝ) + N) ^ 10) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]
      obtain ⟨hs0, hs1⟩ := hstep N
      have hu : (0 : ℝ) < (n : ℝ) + (N : ℝ) := by
        have : (10 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      have hpow11 := inv_pow_11_le_diff hu
      have hcast : (n : ℝ) + ((N + 1 : ℕ) : ℝ) = (n : ℝ) + (N : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hs0 hs1 ⊢
      constructor <;> linarith only [ih.1, ih.2, hs0, hs1, hpow11]
  have hT0 : Tendsto (fun N : ℕ => T ((n : ℝ) + N)) atTop (𝓝 0) := by
    have heq (a b : ℝ) (m : ℕ) :
        (fun N : ℕ => a / (b * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ m)) =
        (fun N : ℕ => a / (b * ((N : ℝ) + ((n : ℝ) + 1 / 2)) ^ m)) := by
      ext N; rw [show (n : ℝ) + (N : ℝ) + 1 / 2 = (N : ℝ) + ((n : ℝ) + 1 / 2) by ring]
    have h2 : Tendsto (fun N : ℕ => 5 / (24 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 2)) atTop (𝓝 0) := by
      rw [heq]; exact tendsto_div_const_mul_pow 5 24 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
    have h4 : Tendsto (fun N : ℕ => 19 / (192 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 4)) atTop (𝓝 0) := by
      rw [heq]; exact tendsto_div_const_mul_pow 19 192 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
    have h6 : Tendsto (fun N : ℕ => 755 / (8064 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 6)) atTop (𝓝 0) := by
      rw [heq]; exact tendsto_div_const_mul_pow 755 8064 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
    have h8 : Tendsto (fun N : ℕ => 2537 / (18432 * ((n : ℝ) + (N : ℝ) + 1 / 2) ^ 8)) atTop (𝓝 0) := by
      rw [heq]; exact tendsto_div_const_mul_pow 2537 18432 ((n : ℝ) + 1 / 2) (by decide) (by norm_num)
    simpa only [sub_zero, add_zero] using ((h2.sub h4).add h6).sub h8
  have herr0 : Tendsto (fun N : ℕ => 1 / (2 * ((n : ℝ) + (N : ℝ)) ^ 10)) atTop (𝓝 0) := by
    have heq : (fun N : ℕ => 1 / (2 * ((n : ℝ) + (N : ℝ)) ^ 10)) =
        (fun N : ℕ => 1 / (2 * ((N : ℝ) + (n : ℝ)) ^ 10)) := by
      ext N; rw [add_comm]
    rw [heq]; exact tendsto_div_const_mul_pow 1 2 (n : ℝ) (by decide) (by norm_num)
  have htsum := hsum.hasSum.tendsto_sum_nat
  have hlo_lim : Tendsto (fun N : ℕ => T (n : ℝ) - T ((n : ℝ) + N)) atTop (𝓝 (T (n : ℝ))) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hT0
  have hhi_lim : Tendsto (fun N : ℕ => T (n : ℝ) - T ((n : ℝ) + N) + 1 / (2 * (n : ℝ) ^ 10) -
      1 / (2 * ((n : ℝ) + (N : ℝ)) ^ 10)) atTop (𝓝 (T (n : ℝ) + 1 / (2 * (n : ℝ) ^ 10))) := by
    have h := (((tendsto_const_nhds (x := T (n : ℝ))).sub hT0).add
      (tendsto_const_nhds (x := 1 / (2 * (n : ℝ) ^ 10)))).sub herr0
    simpa only [sub_zero, add_zero] using h
  exact ⟨le_of_tendsto_of_tendsto hlo_lim htsum (Eventually.of_forall fun N => (hfin N).1),
    le_of_tendsto_of_tendsto htsum hhi_lim (Eventually.of_forall fun N => (hfin N).2)⟩

private lemma exp_quintic_bounds {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 ≤ Real.exp δ ∧
    Real.exp δ ≤ 1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5 := by
  have hquad : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
    intro x ⟨_, hx1⟩
    have h1m : 1 - x ≤ Real.exp (-x) := by linarith only [Real.add_one_le_exp (-x)]
    have h1m_pos : (0 : ℝ) < 1 - x := by linarith
    rw [Real.exp_neg] at h1m
    have hinv : Real.exp x ≤ 1 / (1 - x) := by
      have h := (one_div_le_one_div (inv_pos.mpr (Real.exp_pos x)) h1m_pos).mpr h1m
      simpa only [one_div, inv_inv] using h
    have halg : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
      rw [div_le_iff₀ h1m_pos]
      have hmul : (1 + x + 2 * x ^ 2) * (1 - x) = 1 + x ^ 2 * (1 - 2 * x) := by ring
      rw [hmul]; nlinarith only [sq_nonneg x, hx1]
    exact hinv.trans halg
  have hlo2 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => Real.exp z - (1 + z + z ^ 2 / 2))
      (g := fun z => Real.exp z - (1 + z)) (by norm_num) (fun z _ => ?_) (fun z _ => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2) (1 + z) z :=
        (((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp z).sub hpoly
    · linarith only [Real.add_one_le_exp z]
  have hlo3 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6))
      (g := fun z => Real.exp z - (1 + z + z ^ 2 / 2)) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3 / 6) (1 + z + z ^ 2 / 2) z :=
        ((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_pow 3 z).div_const 6)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp z).sub hpoly
    · linarith only [hlo2 z hz]
  have hhi3 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => 1 + z + z ^ 2 / 2 + z ^ 3 - Real.exp z)
      (g := fun z => 1 + z + 3 * z ^ 2 - Real.exp z) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3) (1 + z + 3 * z ^ 2) z :=
        ((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          (hasDerivAt_pow 3 z)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp z)
    · linarith only [hquad z hz, sq_nonneg z]
  have hhi4 : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 := by
    intro x ⟨hx0, hx1⟩
    apply sub_nonneg.mp
    refine nonneg_on_half (f := fun z => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 - Real.exp z)
      (g := fun z => 1 + z + z ^ 2 / 2 + 4 * z ^ 3 - Real.exp z) (by norm_num) (fun z _ => ?_) (fun z hz => ?_) hx0 hx1
    · have hpoly : HasDerivAt (fun w : ℝ => 1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4)
          (1 + z + z ^ 2 / 2 + 4 * z ^ 3) z :=
        (((((hasDerivAt_id z).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 z).div_const 2)).add
          ((hasDerivAt_pow 3 z).div_const 6)).add (hasDerivAt_pow 4 z)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp z)
    · have h3 : 0 ≤ z ^ 3 := pow_nonneg hz.1 3
      linarith only [hhi3 z hz, h3]
  constructor
  · apply sub_nonneg.mp
    refine nonneg_on_half (f := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24))
      (g := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) (by norm_num) (fun x _ => ?_) (fun x hx => ?_) h0 h1
    · have hpoly : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24)
          (1 + x + x ^ 2 / 2 + x ^ 3 / 6) x :=
        (((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp x).sub hpoly
    · linarith only [hlo3 x hx]
  · apply sub_nonneg.mp
    refine nonneg_on_half (f := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 - Real.exp x)
      (g := fun x => 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + 5 * x ^ 4 - Real.exp x) (by norm_num) (fun x _ => ?_) (fun x hx => ?_) h0 h1
    · have hpoly : HasDerivAt (fun z : ℝ => 1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5)
          (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + 5 * x ^ 4) x :=
        ((((((hasDerivAt_id x).const_add (1 : ℝ)).add ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).add
          (hasDerivAt_pow 5 x)).congr_deriv (by ring)
      exact hpoly.sub (Real.hasDerivAt_exp x)
    · have h4 : 0 ≤ x ^ 4 := pow_nonneg hx.1 4
      linarith only [hhi4 x hx, h4]

private lemma nonic_poly_alg {u : ℝ} (hu_pos : 0 < u) :
    let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) - 2537 / (18432 * u ^ 8)
    u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24) =
      (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) - 6427097 / (55738368 * u ^ 7)) +
      (-(1952935 / (55738368 * u ^ 9)) + 493382639 / (37456183296 * u ^ 11) -
        1366362275 / (149824733184 * u ^ 13) + 29582939555 / (4794391461888 * u ^ 15) +
        287944715425 / (100682220699648 * u ^ 17) - 1204829845523 / (1208186648395776 * u ^ 19) +
        4729043856925 / (9665493187166208 * u ^ 21) - 456471134741065 / (3247605710887845888 * u ^ 23) -
        182917396156195 / (927887345967955968 * u ^ 25) + 3319769711927 / (39275654855786496 * u ^ 27) -
        12328446455515 / (302983623173210112 * u ^ 29) + 41426845904161 / (2770135983297921024 * u ^ 31)) := by
  intro δ₀
  set v : ℝ := u⁻¹
  have hvu : u * v = 1 := mul_inv_cancel₀ hu_pos.ne'
  have hdivc (a b : ℝ) (m : ℕ) : a / (b * u ^ m) = (a / b) * v ^ m := by
    rw [div_mul_eq_div_div, div_eq_mul_inv, inv_pow]
  have hdiv1 (a b : ℝ) : a / (b * u) = (a / b) * v := by
    rw [div_mul_eq_div_div, div_eq_mul_inv]
  have hδv : δ₀ = (5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6 -
      (2537 / 18432 : ℝ) * v ^ 8 := by
    dsimp only [δ₀]; rw [hdivc, hdivc, hdivc, hdivc]
  rw [hδv, hdiv1]
  simp only [hdivc]
  have hpoly : (1 : ℝ) +
      ((5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6 - (2537 / 18432 : ℝ) * v ^ 8) +
      ((5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6 - (2537 / 18432 : ℝ) * v ^ 8) ^ 2 / 2 +
      ((5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6 - (2537 / 18432 : ℝ) * v ^ 8) ^ 3 / 6 +
      ((5 / 24 : ℝ) * v ^ 2 - (19 / 192 : ℝ) * v ^ 4 + (755 / 8064 : ℝ) * v ^ 6 - (2537 / 18432 : ℝ) * v ^ 8) ^ 4 / 24 =
      1 + (5 / 24 : ℝ) * v ^ 2 - (89 / 1152 : ℝ) * v ^ 4 + (43265 / 580608 : ℝ) * v ^ 6 -
      (6427097 / 55738368 : ℝ) * v ^ 8 +
      (-((1952935 / 55738368 : ℝ) * v ^ 10) + (493382639 / 37456183296 : ℝ) * v ^ 12 -
        (1366362275 / 149824733184 : ℝ) * v ^ 14 + (29582939555 / 4794391461888 : ℝ) * v ^ 16 +
        (287944715425 / 100682220699648 : ℝ) * v ^ 18 - (1204829845523 / 1208186648395776 : ℝ) * v ^ 20 +
        (4729043856925 / 9665493187166208 : ℝ) * v ^ 22 - (456471134741065 / 3247605710887845888 : ℝ) * v ^ 24 -
        (182917396156195 / 927887345967955968 : ℝ) * v ^ 26 + (3319769711927 / 39275654855786496 : ℝ) * v ^ 28 -
        (12328446455515 / 302983623173210112 : ℝ) * v ^ 30 + (41426845904161 / 2770135983297921024 : ℝ) * v ^ 32) := by
    ring
  rw [hpoly]
  linear_combination
    ((5 / 24 : ℝ) * v - (89 / 1152 : ℝ) * v ^ 3 + (43265 / 580608 : ℝ) * v ^ 5 -
      (6427097 / 55738368 : ℝ) * v ^ 7 - (1952935 / 55738368 : ℝ) * v ^ 9 +
      (493382639 / 37456183296 : ℝ) * v ^ 11 - (1366362275 / 149824733184 : ℝ) * v ^ 13 +
      (29582939555 / 4794391461888 : ℝ) * v ^ 15 + (287944715425 / 100682220699648 : ℝ) * v ^ 17 -
      (1204829845523 / 1208186648395776 : ℝ) * v ^ 19 + (4729043856925 / 9665493187166208 : ℝ) * v ^ 21 -
      (456471134741065 / 3247605710887845888 : ℝ) * v ^ 23 - (182917396156195 / 927887345967955968 : ℝ) * v ^ 25 +
      (3319769711927 / 39275654855786496 : ℝ) * v ^ 27 - (12328446455515 / 302983623173210112 : ℝ) * v ^ 29 +
      (41426845904161 / 2770135983297921024 : ℝ) * v ^ 31) * hvu

private lemma nonic_R_bound {n u : ℝ} (hn_pos : 0 < n) (hu_ge : n ≤ u) (hu2_big : 1000 ≤ u ^ 2) :
    let R : ℝ :=
      -(1952935 / (55738368 * u ^ 9)) + 493382639 / (37456183296 * u ^ 11) -
        1366362275 / (149824733184 * u ^ 13) + 29582939555 / (4794391461888 * u ^ 15) +
        287944715425 / (100682220699648 * u ^ 17) - 1204829845523 / (1208186648395776 * u ^ 19) +
        4729043856925 / (9665493187166208 * u ^ 21) - 456471134741065 / (3247605710887845888 * u ^ 23) -
        182917396156195 / (927887345967955968 * u ^ 25) + 3319769711927 / (39275654855786496 * u ^ 27) -
        12328446455515 / (302983623173210112 * u ^ 29) + 41426845904161 / (2770135983297921024 * u ^ 31)
    |R| ≤ 1 / (20 * n ^ 9) := by
  intro R
  have hu_pos : 0 < u := lt_of_lt_of_le hn_pos hu_ge
  have hu1 : (1 : ℝ) ≤ u := by nlinarith only [hu_pos, hu2_big]
  have hu9 : n ^ 9 ≤ u ^ 9 := pow_le_pow_left₀ hn_pos.le hu_ge 9
  have hterm (a b : ℝ) (k : ℕ) (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ b) (hk : 11 ≤ k) :
      a / (b * u ^ k) ≤ 1 / (1000 * n ^ 9) := by
    have hpow : u ^ 9 * u ^ 2 ≤ u ^ k := by
      rw [← pow_add]; exact pow_le_pow_right₀ hu1 hk
    have h1000 : 1000 * n ^ 9 ≤ u ^ k := by
      have h9p : (0 : ℝ) < n ^ 9 := by positivity
      nlinarith only [hu9, hu2_big, hpow, h9p]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h9p : (0 : ℝ) < n ^ 9 := by positivity
    nlinarith only [hab, h1000, hb, h9p]
  have hterm9 : 1952935 / (55738368 * u ^ 9) ≤ 1 / (25 * n ^ 9) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hu9, pow_pos hn_pos 9]
  have h11 := hterm 493382639 37456183296 11 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h13 := hterm 1366362275 149824733184 13 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h15 := hterm 29582939555 4794391461888 15 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h17 := hterm 287944715425 100682220699648 17 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h19 := hterm 1204829845523 1208186648395776 19 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h21 := hterm 4729043856925 9665493187166208 21 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h23 := hterm 456471134741065 3247605710887845888 23 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h25 := hterm 182917396156195 927887345967955968 25 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h27 := hterm 3319769711927 39275654855786496 27 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h29 := hterm 12328446455515 302983623173210112 29 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have h31 := hterm 41426845904161 2770135983297921024 31 (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hp9 : (0 : ℝ) ≤ 1952935 / (55738368 * u ^ 9) := by positivity
  have hp11 : (0 : ℝ) ≤ 493382639 / (37456183296 * u ^ 11) := by positivity
  have hp13 : (0 : ℝ) ≤ 1366362275 / (149824733184 * u ^ 13) := by positivity
  have hp15 : (0 : ℝ) ≤ 29582939555 / (4794391461888 * u ^ 15) := by positivity
  have hp17 : (0 : ℝ) ≤ 287944715425 / (100682220699648 * u ^ 17) := by positivity
  have hp19 : (0 : ℝ) ≤ 1204829845523 / (1208186648395776 * u ^ 19) := by positivity
  have hp21 : (0 : ℝ) ≤ 4729043856925 / (9665493187166208 * u ^ 21) := by positivity
  have hp23 : (0 : ℝ) ≤ 456471134741065 / (3247605710887845888 * u ^ 23) := by positivity
  have hp25 : (0 : ℝ) ≤ 182917396156195 / (927887345967955968 * u ^ 25) := by positivity
  have hp27 : (0 : ℝ) ≤ 3319769711927 / (39275654855786496 * u ^ 27) := by positivity
  have hp29 : (0 : ℝ) ≤ 12328446455515 / (302983623173210112 * u ^ 29) := by positivity
  have hp31 : (0 : ℝ) ≤ 41426845904161 / (2770135983297921024 * u ^ 31) := by positivity
  have hsum_lo : 1 / (25 * n ^ 9) + 5 * (1 / (1000 * n ^ 9)) ≤ 1 / (20 * n ^ 9) := by
    have hinv : (0 : ℝ) < 1 / n ^ 9 := by positivity
    have hl : 1 / (25 * n ^ 9) + 5 * (1 / (1000 * n ^ 9)) = (9 / 200 : ℝ) * (1 / n ^ 9) := by ring
    have hr : 1 / (20 * n ^ 9) = (10 / 200 : ℝ) * (1 / n ^ 9) := by ring
    rw [hl, hr]; nlinarith only [hinv]
  have hsum_hi : 6 * (1 / (1000 * n ^ 9)) ≤ 1 / (20 * n ^ 9) := by
    have hinv : (0 : ℝ) < 1 / n ^ 9 := by positivity
    have hl : 6 * (1 / (1000 * n ^ 9)) = (6 / 1000 : ℝ) * (1 / n ^ 9) := by ring
    have hr : 1 / (20 * n ^ 9) = (50 / 1000 : ℝ) * (1 / n ^ 9) := by ring
    rw [hl, hr]; nlinarith only [hinv]
  rw [abs_le]
  constructor
  · dsimp only [R]
    linarith only [hterm9, h13, h19, h23, h25, h29, hp11, hp15, hp17, hp21, hp27, hp31, hsum_lo]
  · dsimp only [R]
    linarith only [h11, h15, h17, h21, h27, h31, hp9, hp13, hp19, hp23, hp25, hp29, hsum_hi]

private lemma nonic_exp_combine {n u t δ δ₀ : ℝ}
    (hn_pos : 0 < n) (hu_pos : 0 < u) (hu_ge : n ≤ u) (hu_lt : u < (11 / 10 : ℝ) * n)
    (hn2_big : 1000 ≤ n ^ 2) (hu2_big : 1000 ≤ u ^ 2)
    (hδ0_pos : 0 ≤ δ₀) (hδ0_le : δ₀ ≤ 1 / (4 * n ^ 2))
    (hδ_pos : 0 ≤ δ) (hδ_le_q : δ ≤ 1 / (4 * n ^ 2)) (hδ_le_half : δ ≤ 1 / 2)
    (hδ_lo : δ₀ - 1 / (16 * n ^ 10) ≤ δ) (hδ_hi : δ ≤ δ₀ + 9 / (16 * n ^ 10))
    (ht_eq : t = u * Real.exp δ)
    (halg : u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24) =
      (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) - 6427097 / (55738368 * u ^ 7)) +
      (-(1952935 / (55738368 * u ^ 9)) + 493382639 / (37456183296 * u ^ 11) -
        1366362275 / (149824733184 * u ^ 13) + 29582939555 / (4794391461888 * u ^ 15) +
        287944715425 / (100682220699648 * u ^ 17) - 1204829845523 / (1208186648395776 * u ^ 19) +
        4729043856925 / (9665493187166208 * u ^ 21) - 456471134741065 / (3247605710887845888 * u ^ 23) -
        182917396156195 / (927887345967955968 * u ^ 25) + 3319769711927 / (39275654855786496 * u ^ 27) -
        12328446455515 / (302983623173210112 * u ^ 29) + 41426845904161 / (2770135983297921024 * u ^ 31))) :
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) - 6427097 / (55738368 * u ^ 7))| <
      1 / n ^ 9 := by
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_quintic_bounds hδ_pos hδ_le_half
  have hdiff_abs : |δ - δ₀| ≤ 9 / (16 * n ^ 10) := by
    have h19 : 1 / (16 * n ^ 10) ≤ 9 / (16 * n ^ 10) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    exact abs_le.mpr ⟨by linarith only [hδ_lo, h19], by linarith only [hδ_hi]⟩
  have hsum_le : δ + δ₀ ≤ 1 / (2 * n ^ 2) := by
    have : 1 / (4 * n ^ 2) + 1 / (4 * n ^ 2) = 1 / (2 * n ^ 2) := by ring
    linarith only [hδ_le_q, hδ0_le, this]
  have hsum_nn : 0 ≤ δ + δ₀ := add_nonneg hδ_pos hδ0_pos
  have h2_diff : |δ ^ 2 / 2 - δ₀ ^ 2 / 2| ≤ 1 / (64 * n ^ 10) := by
    have hfac : δ ^ 2 / 2 - δ₀ ^ 2 / 2 = (δ - δ₀) * ((δ + δ₀) / 2) := by ring
    have hsum_half_nn : 0 ≤ (δ + δ₀) / 2 := by linarith only [hsum_nn]
    have hsum_half_le : (δ + δ₀) / 2 ≤ 1 / (4 * n ^ 2) := by
      have : (1 / (2 * n ^ 2)) / 2 = 1 / (4 * n ^ 2) := by ring
      linarith only [hsum_le, this]
    rw [hfac, abs_mul, abs_of_nonneg hsum_half_nn]
    have hmul : |δ - δ₀| * ((δ + δ₀) / 2) ≤ (9 / (16 * n ^ 10)) * (1 / (4 * n ^ 2)) :=
      mul_le_mul hdiff_abs hsum_half_le hsum_half_nn (by positivity)
    have hstep : (9 / (16 * n ^ 10)) * (1 / (4 * n ^ 2)) ≤ 1 / (64 * n ^ 10) := by
      have heq : (9 / (16 * n ^ 10)) * (1 / (4 * n ^ 2)) = 9 / (64 * n ^ 10 * n ^ 2) := by ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hn2_big, pow_pos hn_pos 10]
    exact hmul.trans hstep
  have h3_diff : |δ ^ 3 / 6 - δ₀ ^ 3 / 6| ≤ 1 / (64 * n ^ 10) := by
    have hfac : δ ^ 3 / 6 - δ₀ ^ 3 / 6 = (δ - δ₀) * ((δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6) := by ring
    have hnn : 0 ≤ (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 := by nlinarith only [hδ_pos, hδ0_pos]
    have hle : (δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6 ≤ 1 / (32 * n ^ 4) := by
      have h1 : δ ^ 2 ≤ 1 / (16 * n ^ 4) := by
        have := pow_le_pow_left₀ hδ_pos hδ_le_q 2
        have heq : (1 / (4 * n ^ 2)) ^ 2 = 1 / (16 * n ^ 4) := by ring
        linarith only [this, heq]
      have h2 : δ₀ ^ 2 ≤ 1 / (16 * n ^ 4) := by
        have := pow_le_pow_left₀ hδ0_pos hδ0_le 2
        have heq : (1 / (4 * n ^ 2)) ^ 2 = 1 / (16 * n ^ 4) := by ring
        linarith only [this, heq]
      have h3 : δ * δ₀ ≤ 1 / (16 * n ^ 4) := by
        have := mul_le_mul hδ_le_q hδ0_le hδ0_pos (by positivity)
        have heq : (1 / (4 * n ^ 2)) * (1 / (4 * n ^ 2)) = 1 / (16 * n ^ 4) := by ring
        linarith only [this, heq]
      have hcomb : (1 / (16 * n ^ 4) + 1 / (16 * n ^ 4) + 1 / (16 * n ^ 4)) / 6 = 1 / (32 * n ^ 4) := by ring
      linarith only [h1, h2, h3, hcomb]
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    have hmul : |δ - δ₀| * ((δ ^ 2 + δ * δ₀ + δ₀ ^ 2) / 6) ≤ (9 / (16 * n ^ 10)) * (1 / (32 * n ^ 4)) :=
      mul_le_mul hdiff_abs hle hnn (by positivity)
    have hstep : (9 / (16 * n ^ 10)) * (1 / (32 * n ^ 4)) ≤ 1 / (64 * n ^ 10) := by
      have heq : (9 / (16 * n ^ 10)) * (1 / (32 * n ^ 4)) = 9 / (512 * n ^ 10 * n ^ 4) := by ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hn4 : (1000 : ℝ) ≤ n ^ 4 := by
        have : n ^ 4 = n ^ 2 * n ^ 2 := by ring
        nlinarith only [hn2_big, this]
      nlinarith only [hn4, pow_pos hn_pos 10]
    exact hmul.trans hstep
  have h4_diff : |δ ^ 4 / 24 - δ₀ ^ 4 / 24| ≤ 1 / (64 * n ^ 10) := by
    have hfac : δ ^ 4 / 24 - δ₀ ^ 4 / 24 = (δ - δ₀) * ((δ + δ₀) * (δ ^ 2 + δ₀ ^ 2) / 24) := by ring
    have hnn : 0 ≤ (δ + δ₀) * (δ ^ 2 + δ₀ ^ 2) / 24 := by
      have : 0 ≤ δ ^ 2 + δ₀ ^ 2 := by positivity
      exact div_nonneg (mul_nonneg hsum_nn this) (by norm_num)
    have hle : (δ + δ₀) * (δ ^ 2 + δ₀ ^ 2) / 24 ≤ 1 / 48 := by
      have h1 : δ + δ₀ ≤ 1 / 2 := by
        have h2n : 1 / (2 * n ^ 2) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
        linarith only [hsum_le, h2n]
      have h2 : δ ^ 2 + δ₀ ^ 2 ≤ 1 := by
        have hb : δ₀ ≤ 1 / 2 := by
          have h4n : 1 / (4 * n ^ 2) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hn2_big]
          linarith only [hδ0_le, h4n]
        nlinarith only [hδ_pos, hδ0_pos, hδ_le_half, hb]
      have hmul : (δ + δ₀) * (δ ^ 2 + δ₀ ^ 2) ≤ (1 / 2) * 1 :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
      linarith only [hmul]
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    have hmul : |δ - δ₀| * ((δ + δ₀) * (δ ^ 2 + δ₀ ^ 2) / 24) ≤ (9 / (16 * n ^ 10)) * (1 / 48) :=
      mul_le_mul hdiff_abs hle hnn (by positivity)
    have hstep : (9 / (16 * n ^ 10)) * (1 / 48) ≤ 1 / (64 * n ^ 10) := by
      have hinv : (0 : ℝ) < 1 / n ^ 10 := by positivity
      have hl : (9 / (16 * n ^ 10)) * (1 / 48) = (9 / 768 : ℝ) * (1 / n ^ 10) := by ring
      have hr : 1 / (64 * n ^ 10) = (12 / 768 : ℝ) * (1 / n ^ 10) := by ring
      rw [hl, hr]; nlinarith only [hinv]
    exact hmul.trans hstep
  have h5_le : δ ^ 5 ≤ 1 / (1024 * n ^ 10) := by
    have h := pow_le_pow_left₀ hδ_pos hδ_le_q 5
    have heq : (1 / (4 * n ^ 2)) ^ 5 = 1 / (1024 * n ^ 10) := by ring
    linarith only [h, heq]
  have hR := nonic_R_bound hn_pos hu_ge hu2_big
  dsimp only at hR
  obtain ⟨hR_lo, hR_hi⟩ := abs_le.mp hR
  obtain ⟨h2_lo, h2_hi⟩ := abs_le.mp h2_diff
  obtain ⟨h3_lo, h3_hi⟩ := abs_le.mp h3_diff
  obtain ⟨h4_lo, h4_hi⟩ := abs_le.mp h4_diff
  set Δ : ℝ := (δ - δ₀) + (δ ^ 2 / 2 - δ₀ ^ 2 / 2) + (δ ^ 3 / 6 - δ₀ ^ 3 / 6) + (δ ^ 4 / 24 - δ₀ ^ 4 / 24)
  have hΔ_lo : -(1 / (4 * n ^ 10)) ≤ Δ := by
    have hcomb : 1 / (16 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (64 * n ^ 10) ≤ 1 / (4 * n ^ 10) := by
      have hinv : (0 : ℝ) < 1 / n ^ 10 := by positivity
      have hl : 1 / (16 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (64 * n ^ 10) = (7 / 64 : ℝ) * (1 / n ^ 10) := by ring
      have hr : 1 / (4 * n ^ 10) = (16 / 64 : ℝ) * (1 / n ^ 10) := by ring
      rw [hl, hr]; nlinarith only [hinv]
    dsimp only [Δ]; linarith only [hδ_lo, h2_lo, h3_lo, h4_lo, hcomb]
  have hΔ_hi : Δ + δ ^ 5 ≤ 3 / (4 * n ^ 10) := by
    have hcomb : 9 / (16 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (1024 * n ^ 10) ≤
        3 / (4 * n ^ 10) := by
      have hinv : (0 : ℝ) < 1 / n ^ 10 := by positivity
      have hl : 9 / (16 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (64 * n ^ 10) + 1 / (1024 * n ^ 10) =
          (625 / 1024 : ℝ) * (1 / n ^ 10) := by ring
      have hr : 3 / (4 * n ^ 10) = (768 / 1024 : ℝ) * (1 / n ^ 10) := by ring
      rw [hl, hr]; nlinarith only [hinv]
    dsimp only [Δ]; linarith only [hδ_hi, h2_hi, h3_hi, h4_hi, h5_le, hcomb]
  have hu_lo : -(1 / (2 * n ^ 9)) < u * Δ := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_lo hu_pos.le
    have h2 : u * (1 / (4 * n ^ 10)) < 1 / (2 * n ^ 9) := by
      have hmul := mul_lt_mul_of_pos_right hu_lt (show (0 : ℝ) < 1 / (4 * n ^ 10) by positivity)
      have heq : (11 / 10 : ℝ) * n * (1 / (4 * n ^ 10)) = (11 / 40 : ℝ) * (1 / n ^ 9) := by
        field_simp [hn_pos.ne']; ring
      have hcmp : (11 / 40 : ℝ) * (1 / n ^ 9) < 1 / (2 * n ^ 9) := by
        have hinv : (0 : ℝ) < 1 / n ^ 9 := by positivity
        have hr : 1 / (2 * n ^ 9) = (20 / 40 : ℝ) * (1 / n ^ 9) := by ring
        rw [hr]; nlinarith only [hinv]
      linarith only [hmul, heq, hcmp]
    linarith only [h1, h2]
  have hu_hi : u * (Δ + δ ^ 5) < 7 / (8 * n ^ 9) := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_hi hu_pos.le
    have h2 : u * (3 / (4 * n ^ 10)) < 7 / (8 * n ^ 9) := by
      have hmul := mul_lt_mul_of_pos_right hu_lt (show (0 : ℝ) < 3 / (4 * n ^ 10) by positivity)
      have heq : (11 / 10 : ℝ) * n * (3 / (4 * n ^ 10)) = (33 / 40 : ℝ) * (1 / n ^ 9) := by
        field_simp [hn_pos.ne']; ring
      have hcmp : (33 / 40 : ℝ) * (1 / n ^ 9) < 7 / (8 * n ^ 9) := by
        have hinv : (0 : ℝ) < 1 / n ^ 9 := by positivity
        have hr : 7 / (8 * n ^ 9) = (35 / 40 : ℝ) * (1 / n ^ 9) := by ring
        rw [hr]; nlinarith only [hinv]
      linarith only [hmul, heq, hcmp]
    linarith only [h1, h2]
  rw [abs_lt]
  constructor
  · have h1 : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24) ≤ t := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_lo hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24) + u * Δ := by dsimp only [Δ]; ring
    have hsum : 1 / (20 * n ^ 9) + 1 / (2 * n ^ 9) < 1 / n ^ 9 := by
      have hinv : (0 : ℝ) < 1 / n ^ 9 := by positivity
      have hl : 1 / (20 * n ^ 9) + 1 / (2 * n ^ 9) = (11 / 20 : ℝ) * (1 / n ^ 9) := by ring
      linarith only [hinv, hl]
    linarith only [h1, hsplit, halg, hR_lo, hu_lo, hsum]
  · have h1 : t ≤ u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5) := by
      rw [ht_eq]; exact mul_le_mul_of_nonneg_left hexp_hi hu_pos.le
    have hsplit : u * (1 + δ + δ ^ 2 / 2 + δ ^ 3 / 6 + δ ^ 4 / 24 + δ ^ 5) =
        u * (1 + δ₀ + δ₀ ^ 2 / 2 + δ₀ ^ 3 / 6 + δ₀ ^ 4 / 24) + u * (Δ + δ ^ 5) := by
      dsimp only [Δ]; ring
    have hsum : 1 / (20 * n ^ 9) + 7 / (8 * n ^ 9) < 1 / n ^ 9 := by
      have hinv : (0 : ℝ) < 1 / n ^ 9 := by positivity
      have hl : 1 / (20 * n ^ 9) + 7 / (8 * n ^ 9) = (37 / 40 : ℝ) * (1 / n ^ 9) := by ring
      linarith only [hinv, hl]
    linarith only [h1, hsplit, halg, hR_hi, hu_hi, hsum]

/-- Nonic-precision phase pinning above 2^1536. -/
theorem phase_nonic_pin {k n : ℕ}
    (hn1536 : 2 ^ 1536 ≤ n)
    (hprox : |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / ((n : ℝ) ^ (9 * n / 20))) :
    let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5) -
      6427097 / (55738368 * ((n : ℝ) + 1 / 2) ^ 7))| < 1 / (n : ℝ) ^ 9 := by
  let d : ℝ → ℝ := fun x => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  let t : ℝ := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
  let u : ℝ := (n : ℝ) + 1 / 2
  have hn_big_nat : 1000 ≤ n := by
    have : 1000 ≤ 2 ^ 1536 := by
      calc 1000 ≤ 2 ^ 10 := by decide
        _ ≤ 2 ^ 1536 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hn_1000 : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_big_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_ge : (n : ℝ) ≤ u := by dsimp only [u]; linarith
  have hu_lt : u < (11 / 10 : ℝ) * (n : ℝ) := by dsimp only [u]; linarith
  have h16n10 : 16 * (n : ℝ) ^ 10 ≤ (n : ℝ) ^ (9 * n / 20) := by
    have hexp : 11 ≤ 9 * n / 20 := by omega
    have hpow : (n : ℝ) ^ 11 ≤ (n : ℝ) ^ (9 * n / 20) := pow_le_pow_right₀ (by linarith) hexp
    have h11 : (n : ℝ) ^ 11 = (n : ℝ) * (n : ℝ) ^ 10 := by ring
    have h16 : 16 * (n : ℝ) ^ 10 ≤ (n : ℝ) * (n : ℝ) ^ 10 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [h16, h11, hpow]
  have hdist : |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / (16 * (n : ℝ) ^ 10) :=
    hprox.trans (one_div_le_one_div_of_le (by positivity) h16n10)
  obtain ⟨hd_lo, hd_hi⟩ := abs_le.mp hdist
  obtain ⟨hT_lo, hT_hi⟩ := phaseConst_tenth_order_bounds n (by omega)
  dsimp only at hT_lo hT_hi
  let δ₀ : ℝ := 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) + 755 / (8064 * u ^ 6) - 2537 / (18432 * u ^ 8)
  let δ : ℝ := (k : ℝ) * (Real.pi / 2) - c - Real.log u
  have hδ_lo : δ₀ - 1 / (16 * (n : ℝ) ^ 10) ≤ δ := by
    dsimp only [δ, δ₀, u]
    linarith only [hT_lo, hd_hi]
  have hδ_hi : δ ≤ δ₀ + 9 / (16 * (n : ℝ) ^ 10) := by
    dsimp only [δ, δ₀, u]
    have hcomb : 1 / (2 * (n : ℝ) ^ 10) + 1 / (16 * (n : ℝ) ^ 10) = 9 / (16 * (n : ℝ) ^ 10) := by ring
    linarith only [hT_hi, hd_lo, hcomb]
  have hu2_big : (1000 : ℝ) ≤ u ^ 2 := by nlinarith only [hn_1000, hu_ge]
  have hn2_big : (1000 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_1000]
  have hn8_big : (1000 : ℝ) ≤ (n : ℝ) ^ 8 := by
    have h4 : (1000 : ℝ) ≤ (n : ℝ) ^ 4 := by
      have : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
      nlinarith only [hn2_big, this]
    have : (n : ℝ) ^ 8 = (n : ℝ) ^ 4 * (n : ℝ) ^ 4 := by ring
    nlinarith only [h4, this]
  have hδ0_pos : 1 / (5 * u ^ 2) ≤ δ₀ := by
    dsimp only [δ₀]
    have hsub8 : 2537 / (18432 * u ^ 8) ≤ 755 / (8064 * u ^ 6) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h8 : u ^ 8 = u ^ 6 * u ^ 2 := by ring
      nlinarith only [hu2_big, h8, pow_pos hu_pos 6]
    have h1 : 1 / (5 * u ^ 2) ≤ 5 / (24 * u ^ 2) - 19 / (192 * u ^ 4) := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have he : (1 / (5 * u ^ 2) + 19 / (192 * u ^ 4)) * (24 * u ^ 2) = 24 / 5 + 19 / (8 * u ^ 2) := by
        field_simp [hu_pos.ne']; ring
      rw [he]
      have h2 : 19 / (8 * u ^ 2) ≤ 1 / 5 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hu2_big]
      linarith only [h2]
    linarith only [h1, hsub8]
  have hδ0_le_u : δ₀ ≤ 5 / (24 * u ^ 2) := by
    dsimp only [δ₀]
    have hsub6 : 755 / (8064 * u ^ 6) ≤ 19 / (192 * u ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : u ^ 6 = u ^ 4 * u ^ 2 := by ring
      nlinarith only [hu2_big, h6, pow_pos hu_pos 4]
    have h8nn : (0 : ℝ) ≤ 2537 / (18432 * u ^ 8) := by positivity
    linarith only [hsub6, h8nn]
  have hδ0_le : δ₀ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : 5 / (24 * (n : ℝ) ^ 2) ≤ 1 / (4 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hn2_big]
    linarith only [hδ0_le_u, h1, h2]
  have hδ_pos : 0 ≤ δ := by
    have h1 : 1 / (16 * (n : ℝ) ^ 10) ≤ 1 / (5 * u ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hu2 : u ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith only [hu_lt, hu_pos, hn_pos]
      have h10 : (n : ℝ) ^ 10 = (n : ℝ) ^ 2 * (n : ℝ) ^ 8 := by ring
      nlinarith only [hu2, hn8_big, h10, sq_nonneg (n : ℝ)]
    linarith only [hδ_lo, hδ0_pos, h1]
  have hδ_le_q : δ ≤ 1 / (4 * (n : ℝ) ^ 2) := by
    have h1 : 5 / (24 * u ^ 2) ≤ 5 / (24 * (n : ℝ) ^ 2) := by gcongr
    have h2 : 9 / (16 * (n : ℝ) ^ 10) ≤ 1 / (24 * (n : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h10 : (n : ℝ) ^ 10 = (n : ℝ) ^ 2 * (n : ℝ) ^ 8 := by ring
      nlinarith only [hn8_big, h10, sq_nonneg (n : ℝ)]
    have hsum : 5 / (24 * (n : ℝ) ^ 2) + 1 / (24 * (n : ℝ) ^ 2) = 1 / (4 * (n : ℝ) ^ 2) := by ring
    linarith only [hδ_hi, hδ0_le_u, h1, h2, hsum]
  have hδ_le_half : δ ≤ 1 / 2 := by
    have h1 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hn2_big]
    linarith only [hδ_le_q, h1]
  have ht_eq : t = u * Real.exp δ := by
    dsimp only [t, δ]
    rw [Real.exp_sub ((k : ℝ) * (Real.pi / 2) - c), Real.exp_log hu_pos,
      mul_div_cancel₀ _ hu_pos.ne']
  exact nonic_exp_combine hn_pos hu_pos hu_ge hu_lt hn2_big hu2_big
    (by linarith only [hδ0_pos, show (0 : ℝ) < 1 / (5 * u ^ 2) by positivity]) hδ0_le
    hδ_pos hδ_le_q hδ_le_half hδ_lo hδ_hi ht_eq (nonic_poly_alg hu_pos)

-- Section 4: Sharp phase-constant bound and 2^1792 / 2^2048 thresholds

private lemma arctan_half_lt : Real.arctan (1 / 2) ≤ 465 / 1000 := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
  apply sub_nonneg.mp
  have hpoly : 0 ≤ (1 / 2 : ℝ) - (1 / 2 : ℝ) ^ 3 / 3 + (1 / 2 : ℝ) ^ 5 / 5 - Real.arctan (1 / 2) := by
    refine nonneg_on_half
      (f := fun x => x - x ^ 3 / 3 + x ^ 5 / 5 - Real.arctan x)
      (g := fun x => x ^ 6 / (1 + x ^ 2)) (by norm_num) (fun x _ => ?_) (fun x _ => by positivity) h0 h1
    have h1s : 1 + x ^ 2 ≠ 0 := by positivity
    have hp : HasDerivAt (fun z : ℝ => z - z ^ 3 / 3 + z ^ 5 / 5) (1 - x ^ 2 + x ^ 4) x :=
      (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 3)).add
        ((hasDerivAt_pow 5 x).div_const 5)).congr_deriv (by ring)
    refine (hp.sub (Real.hasDerivAt_arctan x)).congr_deriv ?_
    field_simp [h1s]; ring
  linarith only [hpoly]

private lemma phaseConst_lt_sharp :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    c < (0.35 : ℝ) := by
  obtain ⟨_, hhi⟩ := ArctanR2H2Phase.phaseConst_midpoint_bounds 2 (by decide)
  dsimp only at hhi ⊢
  have ha2 : angleSum 2 = Real.pi / 4 + Real.arctan (1 / 2) := by
    unfold angleSum
    rw [show (Icc 1 2 : Finset ℕ) = {1, 2} by decide, sum_pair (by decide)]
    norm_num [Real.arctan_one]
  have hlog52 : (0.903 : ℝ) ≤ Real.log ((2 : ℝ) + 1 / 2) := by
    have hsplit : (2 : ℝ) + 1 / 2 = 2 * (5 / 4 : ℝ) := by norm_num
    rw [hsplit, Real.log_mul (by norm_num) (by norm_num)]
    have hlog2 := Real.log_two_gt_d9
    have h54 : (0.21 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
      have h109 : (1 / 10 : ℝ) ≤ Real.log (10 / 9 : ℝ) := by
        have h' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 9 / 10 by norm_num)
        have hi : Real.log (9 / 10 : ℝ) = -Real.log (10 / 9 : ℝ) := by
          rw [show (10 / 9 : ℝ) = (9 / 10 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
        linarith
      have h98 : (1 / 9 : ℝ) ≤ Real.log (9 / 8 : ℝ) := by
        have h' := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
        have hi : Real.log (8 / 9 : ℝ) = -Real.log (9 / 8 : ℝ) := by
          rw [show (9 / 8 : ℝ) = (8 / 9 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
        linarith
      have hprod : (5 / 4 : ℝ) = (10 / 9 : ℝ) * (9 / 8 : ℝ) := by norm_num
      rw [hprod, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    linarith only [hlog2, h54]
  have hpi := Real.pi_lt_d4
  have hat := arctan_half_lt
  linarith only [hhi, ha2, hlog52, hpi, hat]

/-- Beyond k = 791, the floor of exp(k * pi / 2 - c) exceeds 2^1792. -/
theorem n_ge_two_pow_1792 {k : ℕ} (hk : 791 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 1792 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (791 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d6
  have hc : c < (0.35 : ℝ) := phaseConst_lt_sharp
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 1792 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 1792 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 1792 = Real.exp (1792 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 1792 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 1792 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

/-- Beyond k = 904, the floor of exp(k * pi / 2 - c) exceeds 2^2048. -/
theorem n_ge_two_pow_2048 {k : ℕ} (hk : 904 ≤ k) :
    let d := fun y : ℝ => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
    let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
    2 ^ 2048 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - c)⌋₊ := by
  let d : ℝ → ℝ := fun y => Real.log (1 + y / 2) - Real.log (1 - y / 2) - Real.arctan y
  let c : ℝ := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  have hkR : (904 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpi := Real.pi_gt_d6
  have hc : c < (0.35 : ℝ) := phaseConst_lt_sharp
  have hlog2 := Real.log_two_lt_d9
  have hexp_arg : 2048 * Real.log 2 < (k : ℝ) * (Real.pi / 2) - c := by
    nlinarith only [hkR, hpi, hc, hlog2]
  have ht_big : (2 : ℝ) ^ 2048 < Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    have h2 : (2 : ℝ) ^ 2048 = Real.exp (2048 * Real.log 2) := by
      rw [← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ 2048 by positivity), Real.log_pow]
      norm_num
    rw [h2]
    exact Real.exp_lt_exp.mpr hexp_arg
  have hle : ((2 ^ 2048 : ℕ) : ℝ) ≤ Real.exp ((k : ℝ) * (Real.pi / 2) - c) := by
    exact_mod_cast ht_big.le
  exact Nat.le_floor hle

end ArctanR2H2Tail2048

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Arxiv.«2607.05739» Finset

/-- Finite exclusion of all half-periods 679 <= k <= 790 (covering 2^1536 <= n < 2^1792). -/
def H1 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 679 ≤ k → k ≤ 790 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 1536 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 →
    False

/-- Finite exclusion of all half-periods 791 <= k <= 903 (covering 2^1792 <= n < 2^2048). -/
def H2 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 791 ≤ k → k ≤ 903 →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    2 ^ 1792 ≤ n →
    Odd ((n : ℤ) - (k : ℤ)) →
    |t - ((n : ℝ) + 1 / 2 + 5 / (24 * ((n : ℝ) + 1 / 2)) -
      89 / (1152 * ((n : ℝ) + 1 / 2) ^ 3) +
      43265 / (580608 * ((n : ℝ) + 1 / 2) ^ 5))| < 1 / (n : ℝ) ^ 7 →
    False

/-- Sharpened tail above 2^2048 (k >= 904), carrying nonic-precision phase pinning (O(1 / n^9)),
exact n-smooth / large-prime factorization of 1 + m^2, exponential smooth-part bound,
super-exponential large-prime radical dominance, CRT uniqueness of m, and all prior invariants. -/
def H3 : Prop :=
  let d := fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x
  let c := -Real.log (1 / 2) - ∑' r : ℕ, d (1 / ((r : ℝ) + 1))
  ∀ k : ℕ, 904 ≤ k →
    let t := Real.exp ((k : ℝ) * (Real.pi / 2) - c)
    let n := ⌊t⌋₊
    let u : ℝ := (n : ℝ) + 1 / 2
    2 ^ 2048 ≤ n → Odd ((n : ℤ) - (k : ℤ)) →
    |t - (u + 5 / (24 * u) - 89 / (1152 * u ^ 3) + 43265 / (580608 * u ^ 5) -
      6427097 / (55738368 * u ^ 7))| < 1 / (n : ℝ) ^ 9 →
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ (p : ℤ) ∣ A (n % p)) →
    (A n).natAbs.factorization 2 = (n + 1) / 4 →
    (∀ p : ℕ, p.Prime → p ∣ (A n).natAbs → p = 2 ∨ (p % 4 = 1 ∧ p ≤ 2 * n)) →
    (∀ p : ℕ, p.Prime → p % 4 = 1 → n.factorial.factorization p ≤ (A n).natAbs.factorization p) →
    n ^ (9 * n / 20) ≤ (A n).natAbs ∧ (A n).natAbs ≤ n ^ (3 * n / 5) →
    ∀ m : ℤ, n ^ (9 * n / 20) ≤ m.natAbs ∧ m.natAbs ≤ n ^ (3 * n / 5) →
      let M := 1 + m.natAbs ^ 2
      let S := ∏ p ∈ M.primeFactors.filter (· ≤ n), p ^ (M.factorization p)
      let Q := ∏ p ∈ M.primeFactors.filter (n < ·), p
      M = S * Q → S ≤ 2 ^ (49 * n / 4) → n ^ (17 * n / 20) ≤ Q ∧ n ^ (n / 5) * m.natAbs < Q →
      (∀ m' : ℤ, 2 * m'.natAbs < Q →
        (∀ p : ℕ, p ∈ M.primeFactors.filter (n < ·) → ∀ j ∈ Icc 1 n, p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m' - (j : ℤ)) →
        m' = m) →
      angleSum n - (k : ℝ) * (Real.pi / 2) = Real.arctan (1 / (m : ℝ)) →
      |angleSum n - (k : ℝ) * (Real.pi / 2)| ≤ 1 / ((n : ℝ) ^ (9 * n / 20)) →
      ((kernel n : ℤ) ∣ (1 + m ^ 2)) → M.factorization 2 = ((n + 1) / 2) % 2 →
      (∀ p : ℕ, p.Prime → n < p → M.factorization p ≤ 1) →
      (∀ p : ℕ, p.Prime → p % 4 = 1 → n < p → p ≤ 2 * n → ∀ r ∈ Icc 1 (p / 2), p ∣ r ^ 2 + 1 →
        (p ≤ n + r → (p : ℤ) ∣ A n ∧ ¬ p ∣ M) ∧
        (n + r < p → ¬ (p : ℤ) ∣ A n ∧ M.factorization p = 1 ∧ (p : ℤ) ∣ m - (r : ℤ))) →
      (∀ j ∈ Icc 1 n, ∀ p : ℕ, p.Prime → n + j < p → p ∣ j ^ 2 + 1 → (p : ℤ) ∣ m - (j : ℤ)) →
      B n ≠ A n * m

theorem main : H1 → H2 → H3 →
    OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 k hk679
  dsimp only
  intro hn1536 hodd hseptic hinert hval2A hsmooth hsplit hA_sand m hm_sand hang_eq hprox
    hker hval2m hsqf hdich hlarge hm
  by_cases hle1 : k ≤ 790
  · exact h1 k hk679 hle1 hn1536 hodd hseptic
  · by_cases hle2 : k ≤ 903
    · have hk791 : 791 ≤ k := by omega
      have hn1792 := ArctanR2H2Tail2048.n_ge_two_pow_1792 hk791
      exact h2 k hk791 hle2 hn1792 hodd hseptic
    · have hk904 : 904 ≤ k := by omega
      have hn2048 := ArctanR2H2Tail2048.n_ge_two_pow_2048 hk904
      have hnonic := ArctanR2H2Tail2048.phase_nonic_pin hn1536 hprox
      have hfac := ArctanR2H2Tail2048.smoothPart_mul_largeRad hsqf
      have hn64 : 2 ^ 64 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
          ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
            (1 / ((r : ℝ) + 1))))⌋₊ :=
        (Nat.pow_le_pow_right (by decide) (by decide : 64 ≤ 1536)).trans hn1536
      have hsp := ArctanR2H2Tail2048.smoothPart_le_two_pow hn64 hm hsplit hval2m
      have hrad := ArctanR2H2Tail2048.largeRad_bounds hn1536 hfac hsp hm_sand.1 hm_sand.2
      have h2m : 2 * m.natAbs <
          ∏ p ∈ (1 + m.natAbs ^ 2).primeFactors.filter
            (⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
              ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
                (1 / ((r : ℝ) + 1))))⌋₊ < ·), p := by
        have h2le : 2 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
            ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
              (1 / ((r : ℝ) + 1))))⌋₊ ^ (⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
            ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
              (1 / ((r : ℝ) + 1))))⌋₊ / 5) := by
          have hn2 : 2 ≤ ⌊Real.exp ((k : ℝ) * (Real.pi / 2) - (-Real.log (1 / 2) -
              ∑' r : ℕ, (fun x : ℝ => Real.log (1 + x / 2) - Real.log (1 - x / 2) - Real.arctan x)
                (1 / ((r : ℝ) + 1))))⌋₊ := by
            have : 2 ≤ 2 ^ 1536 := Nat.le_self_pow (by decide) 2
            omega
          exact hn2.trans (Nat.le_self_pow (by omega) _)
        exact lt_of_le_of_lt (Nat.mul_le_mul_right m.natAbs h2le) hrad.2
      exact h3 k hk904 hn2048 hodd hnonic hinert hval2A hsmooth hsplit hA_sand m hm_sand
        hfac hsp hrad
        (fun (m' : ℤ) hsmall hcongr =>
          ArctanR2H2Tail2048.crt_unique_m hn1536 hm h2m hdich hlarge (m' := m') hsmall hcongr)
        hang_eq hprox hker hval2m hsqf hdich hlarge hm

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
