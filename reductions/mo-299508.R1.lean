import OMAStatements.S_mo_299508
import Mathlib

-- Credit: @bigdegenenergy
-- Reduction of mo-299508 (uniform short-interval Moebius cancellation at all scales x^eps)
-- via tiling monotonicity and P-sieved Moebius-Liouville decomposition:
--   H1: short-interval cancellation of the Liouville function at rational scales m^(1/k), k >= 2.
--   H2: negligibility of integers in [m, m + floor(m^(1/k))] divisible by a prime square p^2 > floor(m^(1/k)).
-- main proves:
--   (1) Generic block-tiling monotonicity reducing arbitrary real intervals [x, x + x^eps] to
--       discrete blocks [m, m + floor(m^(1/k))] for any k >= 2 with 1/k < eps;
--   (2) Exact P-sieved identity expressing mu(n) as an inclusion-exclusion over primes <= P
--       of rescaled Liouville sums plus an error supported on multiples of prime squares p^2 (p > P);
--   (3) Elementary medium-prime-square tail bound (P < p, p^2 <= h) <= h / P + sqrt(h).

namespace OMA.R_mo_299508_R1

open OMA.S_mo_299508 Filter Real Finset
open scoped Topology

/-- Short-interval cancellation of the Liouville function at rational scales `m ^ (1 / k)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Tendsto
      (fun m : ℕ =>
        (∑ n ∈ Icc m (m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊),
          (ArithmeticFunction.liouville n : ℝ)) /
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0)

/-- Negligibility of multiples of huge prime squares `p ^ 2 > ⌊m ^ (1 / k)⌋₊` in `[m, m + ⌊m ^ (1 / k)⌋₊]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Tendsto
      (fun m : ℕ =>
        (Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n} : ℝ) /
        (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      atTop (𝓝 0)

lemma prodSq_pos {P : ℕ} {T : Finset ℕ} (hT : T ⊆ (Icc 1 P).filter Nat.Prime) :
    0 < (∏ p ∈ T, p) ^ 2 := by
  refine pow_pos (Finset.prod_pos fun p hp => ?_) 2
  exact ((mem_filter.mp (hT hp)).2).pos

lemma prodSq_dvd_iff {P n : ℕ} {T : Finset ℕ} (hT : T ⊆ (Icc 1 P).filter Nat.Prime) :
    (∏ p ∈ T, p) ^ 2 ∣ n ↔ ∀ p ∈ T, p ^ 2 ∣ n := by
  induction T using Finset.induction_on with
  | empty =>
    simp
  | @insert a s has ih =>
    have ha_mem : a ∈ (Icc 1 P).filter Nat.Prime := hT (mem_insert_self a s)
    have ha_prime : a.Prime := (mem_filter.mp ha_mem).2
    have hs : s ⊆ (Icc 1 P).filter Nat.Prime := fun x hx => hT (mem_insert_of_mem hx)
    have hcop_prod : a.Coprime (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := (mem_filter.mp (hs hp)).2
      have hne : a ≠ p := fun h => has (h ▸ hp)
      exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
    have hcop_sq : (a ^ 2).Coprime ((∏ p ∈ s, p) ^ 2) := hcop_prod.pow 2 2
    have hprod : (∏ p ∈ insert a s, p) ^ 2 = a ^ 2 * (∏ p ∈ s, p) ^ 2 := by
      simp only [prod_insert has, mul_pow]
    rw [hprod]
    constructor
    · intro hdvd p hp
      rcases mem_insert.mp hp with rfl | hps
      · exact dvd_of_mul_right_dvd hdvd
      · exact (ih hs).mp (dvd_of_mul_left_dvd hdvd) p hps
    · intro hall
      have ha_dvd : a ^ 2 ∣ n := hall a (mem_insert_self a s)
      have hs_dvd : (∏ p ∈ s, p) ^ 2 ∣ n := (ih hs).mpr fun p hp => hall p (mem_insert_of_mem hp)
      exact hcop_sq.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

lemma liouville_div_sq {d n : ℕ} (hd : d ≠ 0) (hdvd : d ^ 2 ∣ n) :
    ArithmeticFunction.liouville (n / d ^ 2) = ArithmeticFunction.liouville n := by
  have hmul : d ^ 2 * (n / d ^ 2) = n := Nat.mul_div_cancel' hdvd
  conv_rhs => rw [← hmul]
  rw [sq, ArithmeticFunction.liouville_apply_mul, ArithmeticFunction.liouville_apply_mul]
  have hld : ArithmeticFunction.liouville d * ArithmeticFunction.liouville d = 1 := by
    rw [ArithmeticFunction.liouville_apply hd, ← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq,
      one_pow]
  rw [hld, one_mul]

lemma muSieve_eq (P n : ℕ) :
    (∑ T ∈ ((Icc 1 P).filter Nat.Prime).powerset,
      (-1 : ℤ) ^ T.card *
        (if (∏ p ∈ T, p) ^ 2 ∣ n then ArithmeticFunction.liouville (n / (∏ p ∈ T, p) ^ 2) else 0)) =
      if ((Icc 1 P).filter Nat.Prime).filter (fun p => p ^ 2 ∣ n) = ∅ then
        ArithmeticFunction.liouville n
      else 0 := by
  set S := (Icc 1 P).filter Nat.Prime
  set B := S.filter (fun p => p ^ 2 ∣ n)
  have hstep1 :
      ∑ T ∈ S.powerset,
        (-1 : ℤ) ^ T.card *
          (if (∏ p ∈ T, p) ^ 2 ∣ n then ArithmeticFunction.liouville (n / (∏ p ∈ T, p) ^ 2) else 0) =
      ∑ T ∈ S.powerset with (∏ p ∈ T, p) ^ 2 ∣ n,
        (-1 : ℤ) ^ T.card * ArithmeticFunction.liouville n := by
    rw [sum_filter]
    refine sum_congr rfl fun T hT => ?_
    by_cases hdvd : (∏ p ∈ T, p) ^ 2 ∣ n
    · rw [if_pos hdvd, if_pos hdvd]
      have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp =>
        ((mem_filter.mp (mem_powerset.mp hT hp)).2).pos
      rw [liouville_div_sq hpos.ne' hdvd]
    · simp [hdvd]
  rw [hstep1]
  have hfilt : S.powerset.filter (fun T => (∏ p ∈ T, p) ^ 2 ∣ n) = B.powerset := by
    ext T
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hT, hdvd⟩ p hp
      exact mem_filter.mpr ⟨hT hp, (prodSq_dvd_iff hT).mp hdvd p hp⟩
    · intro hTB
      have hT : T ⊆ S := fun p hp => (mem_filter.mp (hTB hp)).1
      refine ⟨hT, (prodSq_dvd_iff hT).mpr fun p hp => (mem_filter.mp (hTB hp)).2⟩
  rw [hfilt, ← sum_mul, Finset.sum_powerset_neg_one_pow_card]
  split_ifs <;> simp

lemma abs_liouville_le_one (n : ℕ) : |(ArithmeticFunction.liouville n : ℝ)| ≤ 1 := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [ArithmeticFunction.liouville_apply hn]
    push_cast
    simp

lemma abs_moebius_sub_muSieve_le {P n : ℕ} (hn : 1 ≤ n) :
    |(ArithmeticFunction.moebius n : ℝ) -
      ((∑ T ∈ ((Icc 1 P).filter Nat.Prime).powerset,
        (-1 : ℤ) ^ T.card *
          (if (∏ p ∈ T, p) ^ 2 ∣ n then ArithmeticFunction.liouville (n / (∏ p ∈ T, p) ^ 2) else 0) : ℤ) : ℝ)| ≤
      if ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ∣ n then (1 : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [muSieve_eq]
  by_cases hsf : Squarefree n
  · have hB : ((Icc 1 P).filter Nat.Prime).filter (fun p => p ^ 2 ∣ n) = ∅ := by
      rw [filter_eq_empty_iff]
      intro p hp hdvd
      have hp' : p.Prime := (mem_filter.mp hp).2
      have hnsq := Nat.squarefree_iff_prime_squarefree.mp hsf p hp'
      rw [sq] at hdvd
      exact hnsq hdvd
    rw [if_pos hB, ArithmeticFunction.moebius_apply_of_squarefree hsf,
      ArithmeticFunction.liouville_apply hn0]
    simp only [sub_self, abs_zero]
    split_ifs <;> norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
    by_cases hB : ((Icc 1 P).filter Nat.Prime).filter (fun p => p ^ 2 ∣ n) = ∅
    · rw [if_pos hB]
      have hex : ∃ p, p.Prime ∧ p ^ 2 ∣ n := by
        rw [Nat.squarefree_iff_prime_squarefree] at hsf
        push Not at hsf
        rcases hsf with ⟨p, hp, hdvd⟩
        exact ⟨p, hp, by rwa [sq]⟩
      rcases hex with ⟨p, hp, hdvd⟩
      have hp_le : p ≤ n := by
        have h1 : p ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd
        have h2 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
        omega
      have hp_gt : P < p := by
        by_contra hle
        push Not at hle
        have hmem : p ∈ ((Icc 1 P).filter Nat.Prime).filter (fun q => q ^ 2 ∣ n) := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, hle⟩, hp⟩, hdvd⟩
        rw [hB] at hmem
        exact notMem_empty p hmem
      rw [if_pos ⟨p, hp_le, hp, hp_gt, hdvd⟩]
      simpa using abs_liouville_le_one n
    · rw [if_neg hB]
      simp only [Int.cast_zero, sub_self, abs_zero]
      split_ifs <;> norm_num

lemma mul_ge_iff_ceil_div_le {A D q : ℕ} (hD : 0 < D) :
    A ≤ D * q ↔ (A + D - 1) / D ≤ q := by
  constructor
  · intro h
    rw [Nat.div_le_iff_le_mul_add_pred hD]
    omega
  · intro h
    have h1 := (Nat.div_le_iff_le_mul_add_pred hD).mp h
    omega

lemma sum_dvd_Icc (A B D : ℕ) (hD : 0 < D) (f : ℕ → ℝ) :
    ∑ n ∈ Icc A B, (if D ∣ n then f (n / D) else 0) =
      ∑ q ∈ Icc ((A + D - 1) / D) (B / D), f q := by
  rw [← sum_filter]
  symm
  refine Finset.sum_nbij (fun q => D * q) ?_ ?_ ?_ ?_
  · intro q hq
    rcases mem_Icc.mp hq with ⟨hq1, hq2⟩
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right D q⟩
    · exact (mul_ge_iff_ceil_div_le hD).mpr hq1
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hD).mp hq2
  · intro q1 _ q2 _ heq
    exact Nat.eq_of_mul_eq_mul_left hD heq
  · intro n hn
    rcases mem_filter.mp hn with ⟨hnIcc, hdvd⟩
    rcases mem_Icc.mp hnIcc with ⟨hnA, hnB⟩
    refine ⟨n / D, mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hdvd⟩
    · rw [← mul_ge_iff_ceil_div_le hD, Nat.mul_div_cancel' hdvd]
      exact hnA
    · exact Nat.div_le_div_right hnB
  · intro q _
    rw [Nat.mul_div_cancel_left q hD]

lemma card_multiples_Icc_le (m h D : ℕ) (hD : 0 < D) :
    ((Icc m (m + h)).filter (fun n => D ∣ n)).card ≤ h / D + 1 := by
  have hsum := sum_dvd_Icc m (m + h) D hD (fun _ => (1 : ℝ))
  have hlhs : ∑ n ∈ Icc m (m + h), (if D ∣ n then (1 : ℝ) else 0) =
      (((Icc m (m + h)).filter (fun n => D ∣ n)).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hrhs : ∑ _q ∈ Icc ((m + D - 1) / D) ((m + h) / D), (1 : ℝ) =
      (((Icc ((m + D - 1) / D) ((m + h) / D)).card : ℕ) : ℝ) := by
    rw [sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs, hrhs] at hsum
  have hcard : ((Icc m (m + h)).filter (fun n => D ∣ n)).card =
      (Icc ((m + D - 1) / D) ((m + h) / D)).card := by exact_mod_cast hsum
  rw [hcard, Nat.card_Icc]
  set A_D := (m + D - 1) / D
  set B_D := (m + h) / D
  by_cases hle : A_D ≤ B_D
  · have hA : m ≤ D * A_D := (mul_ge_iff_ceil_div_le hD).mpr le_rfl
    have hB : D * B_D ≤ m + h := Nat.mul_div_le (m + h) D
    have hAB_d : D * A_D ≤ D * B_D := Nat.mul_le_mul_left D hle
    have hdiff : D * (B_D - A_D) ≤ h := by
      rw [Nat.mul_sub]
      omega
    have hdiv : B_D - A_D ≤ h / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hdiff)
    omega
  · have hzero : B_D + 1 - A_D = 0 := by omega
    rw [hzero]
    exact Nat.zero_le _

lemma sum_inv_sq_le (P R : ℕ) (hP : 1 ≤ P) :
    ∑ d ∈ Icc (P + 1) R, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (P : ℝ) := by
  have htel : ∀ M : ℕ, P ≤ M →
      ∑ d ∈ Icc (P + 1) M, ((1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
        1 / (P : ℝ) - 1 / (M : ℝ) := by
    intro M hPM
    induction M with
    | zero => omega
    | succ M ih =>
      by_cases hEq : P = M + 1
      · rw [← hEq]
        have hempty : Icc (P + 1) P = ∅ := Icc_eq_empty (by omega)
        rw [hempty, sum_empty, sub_self]
      · have hPM' : P ≤ M := by omega
        have hstep : Icc (P + 1) (M + 1) = insert (M + 1) (Icc (P + 1) M) := by
          ext x
          simp only [mem_Icc, mem_insert]
          omega
        have hnotmem : M + 1 ∉ Icc (P + 1) M := by simp
        rw [hstep, sum_insert hnotmem, ih hPM']
        push_cast
        ring
  by_cases hPR : P ≤ R
  · calc
      ∑ d ∈ Icc (P + 1) R, (1 : ℝ) / ((d : ℝ) ^ 2)
          ≤ ∑ d ∈ Icc (P + 1) R, ((1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
            refine sum_le_sum fun d hd => ?_
            have hd2 : 2 ≤ d := by
              have := (mem_Icc.mp hd).1
              omega
            have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
            have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
              have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
              linarith
            have hdiff : (1 : ℝ) / ((d : ℝ) - 1) - 1 / (d : ℝ) = 1 / (((d : ℝ) - 1) * (d : ℝ)) := by
              field_simp
              ring
            rw [hdiff]
            refine one_div_le_one_div_of_le (mul_pos hd1_pos hd_pos) ?_
            nlinarith
      _ = 1 / (P : ℝ) - 1 / (R : ℝ) := htel R hPR
      _ ≤ 1 / (P : ℝ) := by
            have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
            linarith
  · have hempty : Icc (P + 1) R = ∅ := Icc_eq_empty (by omega)
    rw [hempty, sum_empty]
    positivity

lemma card_medium_prime_sq_le (P m h : ℕ) (hP : 1 ≤ P) :
    (((Icc m (m + h)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ≤ h ∧ p ^ 2 ∣ n)).card : ℝ) ≤
      (h : ℝ) / (P : ℝ) + (Nat.sqrt h : ℝ) := by
  set U := (Icc (P + 1) (Nat.sqrt h)).biUnion (fun d => (Icc m (m + h)).filter (fun n => d ^ 2 ∣ n))
  have hsub : (Icc m (m + h)).filter
      (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ≤ h ∧ p ^ 2 ∣ n) ⊆ U := by
    intro n hn
    rcases mem_filter.mp hn with ⟨hnIcc, p, _, _, hpP, hph, hdvd⟩
    refine mem_biUnion.mpr ⟨p, mem_Icc.mpr ⟨by omega, ?_⟩, mem_filter.mpr ⟨hnIcc, hdvd⟩⟩
    exact Nat.le_sqrt.mpr (by simpa [sq] using hph)
  have hcard_le : ((Icc m (m + h)).filter
      (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ≤ h ∧ p ^ 2 ∣ n)).card ≤
      ∑ d ∈ Icc (P + 1) (Nat.sqrt h), ((Icc m (m + h)).filter (fun n => d ^ 2 ∣ n)).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcast : (((Icc m (m + h)).filter
      (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ≤ h ∧ p ^ 2 ∣ n)).card : ℝ) ≤
      ∑ d ∈ Icc (P + 1) (Nat.sqrt h),
        (((Icc m (m + h)).filter (fun n => d ^ 2 ∣ n)).card : ℝ) := by
    exact_mod_cast hcard_le
  calc
    (((Icc m (m + h)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ≤ h ∧ p ^ 2 ∣ n)).card : ℝ)
        ≤ ∑ d ∈ Icc (P + 1) (Nat.sqrt h),
            (((Icc m (m + h)).filter (fun n => d ^ 2 ∣ n)).card : ℝ) := hcast
    _ ≤ ∑ d ∈ Icc (P + 1) (Nat.sqrt h), ((h : ℝ) / ((d : ℝ) ^ 2) + 1) := by
          refine sum_le_sum fun d hd => ?_
          have hd_pos : 0 < d := by
            have := (mem_Icc.mp hd).1
            omega
          have h1 := card_multiples_Icc_le m h (d ^ 2) (pow_pos hd_pos 2)
          have h2 : (((Icc m (m + h)).filter (fun n => d ^ 2 ∣ n)).card : ℝ) ≤
              ((h / d ^ 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
          have h3 : ((h / d ^ 2 : ℕ) : ℝ) ≤ (h : ℝ) / ((d : ℝ) ^ 2) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)]
            have hnat : (h / d ^ 2) * d ^ 2 ≤ h := Nat.div_mul_le_self h (d ^ 2)
            exact_mod_cast hnat
          linarith
    _ = (h : ℝ) * (∑ d ∈ Icc (P + 1) (Nat.sqrt h), (1 : ℝ) / ((d : ℝ) ^ 2)) +
          ((Icc (P + 1) (Nat.sqrt h)).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
          congr 1
          refine sum_congr rfl fun d _ => ?_
          ring
    _ ≤ (h : ℝ) * (1 / (P : ℝ)) + (Nat.sqrt h : ℝ) := by
          have hsum := sum_inv_sq_le P (Nat.sqrt h) hP
          have hcard2 : (Icc (P + 1) (Nat.sqrt h)).card ≤ Nat.sqrt h := by
            rw [Nat.card_Icc]
            omega
          have hcard2' : ((Icc (P + 1) (Nat.sqrt h)).card : ℝ) ≤ (Nat.sqrt h : ℝ) := by
            exact_mod_cast hcard2
          have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
          nlinarith
    _ = (h : ℝ) / (P : ℝ) + (Nat.sqrt h : ℝ) := by ring

lemma tiling_bound {k M0 : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 ≤ δ) (f : ℕ → ℝ)
    (hf_le : ∀ n, |f n| ≤ 1)
    (hblock : ∀ m, M0 ≤ m →
      |∑ n ∈ Icc m (m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊), f n| ≤
        δ * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :
    ∀ A B : ℕ, M0 ≤ A →
      |∑ n ∈ Icc A B, f n| ≤
        δ * ((B + 1 - A : ℕ) : ℝ) + ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  intro A B hMA
  have hk_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  induction hd : B + 1 - A using Nat.strong_induction_on generalizing A with
  | h d ih =>
    by_cases hAB : B < A
    · have hempty : Icc A B = ∅ := Icc_eq_empty (by omega)
      rw [hempty, sum_empty, abs_zero]
      positivity
    · push Not at hAB
      set hA := ⌊(A : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊
      by_cases hfit : A + hA ≤ B
      · set A' := A + hA + 1
        have hdisj : Disjoint (Icc A (A + hA)) (Icc A' B) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have := (mem_Icc.mp hx1).2
          have := (mem_Icc.mp hx2).1
          omega
        have hunion : Icc A B = Icc A (A + hA) ∪ Icc A' B := by
          ext x
          simp only [mem_Icc, mem_union]
          omega
        rw [hunion, sum_union hdisj]
        have htri := abs_add_le (∑ n ∈ Icc A (A + hA), f n) (∑ n ∈ Icc A' B, f n)
        have hfirst : |∑ n ∈ Icc A (A + hA), f n| ≤ δ * ((hA + 1 : ℕ) : ℝ) := by
          have hb := hblock A hMA
          have hfl : (A : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ ((hA + 1 : ℕ) : ℝ) := by
            have := Nat.lt_floor_add_one ((A : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
            exact_mod_cast this.le
          exact hb.trans (mul_le_mul_of_nonneg_left hfl hδ)
        have hlt : B + 1 - A' < d := by omega
        have hsecond := ih (B + 1 - A') hlt A' (by omega) rfl
        have hsplit : ((hA + 1 : ℕ) : ℝ) + ((B + 1 - A' : ℕ) : ℝ) = (d : ℝ) := by
          exact_mod_cast (show (hA + 1) + (B + 1 - A') = d by omega)
        have hδsplit : δ * ((hA + 1 : ℕ) : ℝ) + δ * ((B + 1 - A' : ℕ) : ℝ) = δ * (d : ℝ) := by
          rw [← mul_add, hsplit]
        linarith
      · push Not at hfit
        have hsum_le : |∑ n ∈ Icc A B, f n| ≤ ((Icc A B).card : ℝ) := by
          calc
            |∑ n ∈ Icc A B, f n| ≤ ∑ n ∈ Icc A B, |f n| := abs_sum_le_sum_abs f (Icc A B)
            _ ≤ ∑ _n ∈ Icc A B, (1 : ℝ) := sum_le_sum fun n _ => hf_le n
            _ = ((Icc A B).card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
        have hcard_le : (Icc A B).card ≤ hA := by
          rw [Nat.card_Icc]
          omega
        have hcard_real : ((Icc A B).card : ℝ) ≤ (hA : ℝ) := by exact_mod_cast hcard_le
        have hfl_le : (hA : ℝ) ≤ (A : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg A) _)
        have hpow_le : (A : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤ ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg A) (by exact_mod_cast (show A ≤ B + 1 by omega))
            hk_pos.le
        have hnonneg : (0 : ℝ) ≤ δ * (d : ℝ) := by positivity
        linarith

lemma tendsto_tail_div_rpow {ε : ℝ} {k : ℕ} (hε : 0 < ε) (hk : 2 ≤ k)
    (hkε : (1 : ℝ) / (k : ℝ) < ε) :
    Tendsto (fun x : ℝ => (x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) / x ^ ε) atTop (𝓝 0) := by
  have hk_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  have hk_lt1 : (1 : ℝ) / (k : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (k : ℝ))]
    exact_mod_cast (show 1 < k by omega)
  rcases le_or_gt ε 1 with hε1 | hε1
  · refine squeeze_zero' ?_ ?_
      (show Tendsto (fun x : ℝ => (3 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * x ^ (- (ε - 1 / (k : ℝ))))
          atTop (𝓝 0) by
        simpa using (tendsto_rpow_neg_atTop (sub_pos.mpr hkε)).const_mul
          ((3 : ℝ) ^ ((1 : ℝ) / (k : ℝ))))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : (0 : ℝ) < x := by linarith
      have hpow1 : x ^ ε ≤ x := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx hε1
      have hsum : x + x ^ ε + 1 ≤ 3 * x := by linarith
      have hr : (x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) ≤ (3 * x) ^ ((1 : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hsum hk_pos.le
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at hr
      have hdiv : (3 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * x ^ ((1 : ℝ) / (k : ℝ)) / x ^ ε =
          (3 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * x ^ (- (ε - 1 / (k : ℝ))) := by
        rw [mul_div_assoc, ← Real.rpow_sub hx_pos]
        congr 2
        ring
      rw [← hdiv]
      exact div_le_div_of_nonneg_right hr (by positivity)
  · refine squeeze_zero' ?_ ?_
      (show Tendsto (fun x : ℝ => (3 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * x ^ (- (ε * (1 - 1 / (k : ℝ)))))
          atTop (𝓝 0) by
        have hexp : 0 < ε * (1 - 1 / (k : ℝ)) := mul_pos hε (sub_pos.mpr hk_lt1)
        simpa using (tendsto_rpow_neg_atTop hexp).const_mul ((3 : ℝ) ^ ((1 : ℝ) / (k : ℝ))))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : (0 : ℝ) < x := by linarith
      have hpow1 : x ≤ x ^ ε := by
        simpa using Real.rpow_le_rpow_of_exponent_le hx hε1.le
      have h1pow : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx hε.le
      have hsum : x + x ^ ε + 1 ≤ 3 * x ^ ε := by linarith
      have hr : (x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) ≤ (3 * x ^ ε) ^ ((1 : ℝ) / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hsum hk_pos.le
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx_pos.le] at hr
      have hdiv : (3 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * x ^ (ε * ((1 : ℝ) / (k : ℝ))) / x ^ ε =
          (3 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) * x ^ (- (ε * (1 - 1 / (k : ℝ)))) := by
        rw [mul_div_assoc, ← Real.rpow_sub hx_pos]
        congr 2
        ring
      rw [← hdiv]
      exact div_le_div_of_nonneg_right hr (by positivity)

lemma tendsto_sqrt_floor_div_rpow {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun m : ℕ => (Nat.sqrt ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℝ) /
      (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))) atTop (𝓝 0) := by
  have hk_pos : (0 : ℝ) < (1 : ℝ) / (k : ℝ) := by positivity
  have h2k_pos : (0 : ℝ) < (1 : ℝ) / (2 * (k : ℝ)) := by positivity
  refine squeeze_zero' ?_ ?_
    (show Tendsto (fun m : ℕ => (m : ℝ) ^ (- ((1 : ℝ) / (2 * (k : ℝ))))) atTop (𝓝 0) from
      (tendsto_rpow_neg_atTop h2k_pos).comp tendsto_natCast_atTop_atTop)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    set r : ℝ := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hm_pos _
    have hsq : ((Nat.sqrt ⌊r⌋₊ : ℕ) : ℝ) ^ 2 ≤ r := by
      have h1 : (Nat.sqrt ⌊r⌋₊) ^ 2 ≤ ⌊r⌋₊ := by
        simpa [sq] using Nat.sqrt_le ⌊r⌋₊
      have h2 : (((Nat.sqrt ⌊r⌋₊) ^ 2 : ℕ) : ℝ) ≤ (⌊r⌋₊ : ℝ) := by exact_mod_cast h1
      have h3 : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr_pos.le
      push_cast at h2
      linarith
    have hsqrt_le : (Nat.sqrt ⌊r⌋₊ : ℝ) ≤ r ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (sq_nonneg _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      norm_num at h1
      exact h1
    have hr_pow : r ^ ((1 : ℝ) / 2) / r = (m : ℝ) ^ (- ((1 : ℝ) / (2 * (k : ℝ)))) := by
      dsimp only [r]
      rw [← Real.rpow_mul hm_pos.le, ← Real.rpow_sub hm_pos]
      congr 1
      ring
    rw [← hr_pow]
    exact div_le_div_of_nonneg_right hsqrt_le hr_pos.le

theorem main : H1 → H2 → type_of% @OMA.S_mo_299508.main := by
  intro hL hSq ε hε
  rw [Metric.tendsto_atTop]
  intro γ hγ
  set η : ℝ := γ / 5
  have hη : 0 < η := by positivity
  -- Choose integer k >= 2 with 1 / k < ε
  set k : ℕ := max 2 (⌊1 / ε⌋₊ + 1)
  have hk : 2 ≤ k := le_max_left _ _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkε : (1 : ℝ) / (k : ℝ) < ε := by
    have h1 : 1 / ε < (k : ℝ) := by
      have hlt : 1 / ε < ((⌊1 / ε⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (1 / ε)
      have hle : ((⌊1 / ε⌋₊ + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_max_right 2 (⌊1 / ε⌋₊ + 1)
      linarith
    rw [div_lt_iff₀ hk_pos]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  -- Choose prime sieve threshold P >= 1 with 1 / P <= η / 3
  set P : ℕ := max 1 (⌊3 / η⌋₊ + 1)
  have hP : 1 ≤ P := le_max_left _ _
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hP_inv : (1 : ℝ) / (P : ℝ) ≤ η / 3 := by
    have h1 : 3 / η < (P : ℝ) := by
      have hlt : 3 / η < ((⌊3 / η⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_floor_add_one (3 / η)
      have hle : ((⌊3 / η⌋₊ + 1 : ℕ) : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast le_max_right 1 (⌊3 / η⌋₊ + 1)
      linarith
    have h2 : 3 < (P : ℝ) * η := (div_lt_iff₀ hη).mp h1
    rw [div_le_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  -- Extract threshold M1 where error indicator err_P has block average <= η
  have hsqrt_ev : ∀ᶠ m : ℕ in atTop,
      (Nat.sqrt ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ : ℝ) / (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) < η / 3 := by
    have h := (Metric.tendsto_atTop.mp (tendsto_sqrt_floor_div_rpow hk)) (η / 3) (by positivity)
    rcases h with ⟨M, hM⟩
    refine eventually_atTop.mpr ⟨M, fun m hm => ?_⟩
    have := hM m hm
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hhuge_ev : ∀ᶠ m : ℕ in atTop,
      (((Icc m (m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n)).card : ℝ) /
      (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) < η / 3 := by
    have h := (Metric.tendsto_atTop.mp (hSq k hk)) (η / 3) (by positivity)
    rcases h with ⟨M, hM⟩
    refine eventually_atTop.mpr ⟨max M 1, fun m hm => ?_⟩
    have hmM : M ≤ m := (le_max_left M 1).trans hm
    have hm1 : 1 ≤ m := (le_max_right M 1).trans hm
    have hset :
        (((Icc m (m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊)).filter
          (fun n => ∃ p ≤ n, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n)) : Set ℕ) =
        {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n} := by
      ext n
      simp only [Finset.mem_coe, mem_filter, mem_Icc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, p, _, hp, hgt, hdvd⟩
        exact ⟨h1, h2, p, hp, hgt, hdvd⟩
      · rintro ⟨h1, h2, p, hp, hgt, hdvd⟩
        have hn1 : 1 ≤ n := hm1.trans h1
        have hp_le : p ≤ n := by
          have hp2 : p ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd
          have hp1 : p ≤ p ^ 2 := Nat.le_self_pow (by decide) p
          omega
        exact ⟨⟨h1, h2⟩, p, hp_le, hp, hgt, hdvd⟩
    have hcard_eq :
        ((Icc m (m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊)).filter
          (fun n => ∃ p ≤ n, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n)).card =
        Set.ncard {n : ℕ | m ≤ n ∧ n ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ ∧
          ∃ p : ℕ, p.Prime ∧ ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊ < p ^ 2 ∧ p ^ 2 ∣ n} := by
      rw [← hset, Set.ncard_coe_finset]
    rw [hcard_eq]
    have := hM m hmM
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  rcases eventually_atTop.mp (hsqrt_ev.and (hhuge_ev.and (eventually_ge_atTop 1))) with ⟨M1, hM1⟩
  -- Define error indicator errP(n)
  let errP : ℕ → ℝ := fun n => if ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ∣ n then (1 : ℝ) else 0
  have herrP_le : ∀ n, |errP n| ≤ 1 := by
    intro n
    dsimp only [errP]
    split_ifs <;> norm_num
  have herrP_block : ∀ m, M1 ≤ m →
      |∑ n ∈ Icc m (m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊), errP n| ≤
        η * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    intro m hm
    rcases hM1 m hm with ⟨hsq_m, hhuge_m, hm1⟩
    set h := ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
    have hsum_nonneg : 0 ≤ ∑ n ∈ Icc m (m + h), errP n :=
      sum_nonneg fun n _ => by dsimp only [errP]; split_ifs <;> norm_num
    rw [abs_of_nonneg hsum_nonneg]
    have hsum_eq : ∑ n ∈ Icc m (m + h), errP n =
        (((Icc m (m + h)).filter (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ∣ n)).card : ℝ) := by
      dsimp only [errP]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have hsub_union :
        (Icc m (m + h)).filter (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ∣ n) ⊆
          (Icc m (m + h)).filter (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ≤ h ∧ p ^ 2 ∣ n) ∪
          (Icc m (m + h)).filter (fun n => ∃ p ≤ n, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n) := by
      intro n hn
      rcases mem_filter.mp hn with ⟨hnIcc, p, hpn, hp, hpP, hdvd⟩
      rw [mem_union]
      rcases le_or_gt (p ^ 2) h with hle | hgt
      · left; exact mem_filter.mpr ⟨hnIcc, p, hpn, hp, hpP, hle, hdvd⟩
      · right; exact mem_filter.mpr ⟨hnIcc, p, hpn, hp, hgt, hdvd⟩
    have hcard_split :
        (((Icc m (m + h)).filter (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ∣ n)).card : ℝ) ≤
          (((Icc m (m + h)).filter (fun n => ∃ p ≤ n, p.Prime ∧ P < p ∧ p ^ 2 ≤ h ∧ p ^ 2 ∣ n)).card : ℝ) +
          (((Icc m (m + h)).filter (fun n => ∃ p ≤ n, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub_union).trans (card_union_le _ _)
    have hmed := card_medium_prime_sq_le P m h hP
    have hfl_le : (h : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Nat.floor_le hm_pos.le
    have hmed1 : (h : ℝ) / (P : ℝ) ≤ (η / 3) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      calc
        (h : ℝ) / (P : ℝ) = (1 / (P : ℝ)) * (h : ℝ) := by ring
        _ ≤ (η / 3) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          mul_le_mul hP_inv hfl_le (Nat.cast_nonneg h) (by positivity)
    have hmed2 : (Nat.sqrt h : ℝ) ≤ (η / 3) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      ((div_lt_iff₀ hm_pos).mp hsq_m).le
    have hhuge2 : (((Icc m (m + h)).filter
        (fun n => ∃ p ≤ n, p.Prime ∧ h < p ^ 2 ∧ p ^ 2 ∣ n)).card : ℝ) ≤
        (η / 3) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      ((div_lt_iff₀ hm_pos).mp hhuge_m).le
    linarith
  -- Extract threshold M2 for Liouville blocks at precision δ = η / C_P
  set S_P : Finset ℕ := (Icc 1 P).filter Nat.Prime
  set C_P : ℕ := S_P.powerset.card
  have hCP_pos : 0 < C_P := card_pos.mpr ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hCP_rpos : (0 : ℝ) < (C_P : ℝ) := by exact_mod_cast hCP_pos
  set δ : ℝ := η / (C_P : ℝ)
  have hδ : 0 < δ := by positivity
  rcases Metric.tendsto_atTop.mp (hL k hk) δ hδ with ⟨M2, hM2⟩
  have hL_block : ∀ m, max M2 1 ≤ m →
      |∑ n ∈ Icc m (m + ⌊(m : ℝ) ^ ((1 : ℝ) / (k : ℝ))⌋₊),
        (ArithmeticFunction.liouville n : ℝ)| ≤
        δ * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    intro m hm
    have hm2 : M2 ≤ m := (le_max_left M2 1).trans hm
    have hm1 : 1 ≤ m := (le_max_right M2 1).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
    have hdist := hM2 m hm2
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hm_pos] at hdist
    exact ((div_lt_iff₀ hm_pos).mp hdist).le
  -- Bound the tail and 1 / x^ε terms as x -> ∞
  set D_max : ℕ := (∏ p ∈ S_P, p) ^ 2
  have hDmax_pos : 0 < D_max := prodSq_pos (Subset.refl _)
  have htail_ev : ∀ᶠ x : ℝ in atTop,
      ((C_P + 1 : ℕ) : ℝ) * ((x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) / x ^ ε) < η := by
    have h := (Metric.tendsto_atTop.mp
      ((tendsto_tail_div_rpow hε hk hkε).const_mul ((C_P + 1 : ℕ) : ℝ))) η hη
    rcases h with ⟨X, hX⟩
    refine eventually_atTop.mpr ⟨X, fun x hx => ?_⟩
    have := hX x hx
    rw [mul_zero, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hinv_ev : ∀ᶠ x : ℝ in atTop, (1 : ℝ) / x ^ ε < 1 / 2 := by
    have h0 : Tendsto (fun x : ℝ => x ^ (-ε)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hε
    have h := (Metric.tendsto_atTop.mp h0) (1 / 2) (by norm_num)
    rcases h with ⟨X, hX⟩
    refine eventually_atTop.mpr ⟨max X 1, fun x hx => ?_⟩
    have hxX : X ≤ x := (le_max_left X 1).trans hx
    have hx1 : 1 ≤ x := (le_max_right X 1).trans hx
    have := hX x hxX
    rw [Real.dist_eq, sub_zero, Real.rpow_neg (by linarith : (0 : ℝ) ≤ x)] at this
    rw [one_div]
    exact lt_of_le_of_lt (le_abs_self _) (by simpa [one_div] using this)
  set X0 : ℝ := max 1 (max (M1 : ℝ) ((max M2 1 * D_max : ℕ) : ℝ))
  rcases eventually_atTop.mp (htail_ev.and (hinv_ev.and (eventually_ge_atTop X0))) with ⟨X, hX⟩
  refine ⟨X, fun x hx => ?_⟩
  rcases hX x hx with ⟨htail_x, hinv_x, hxX0⟩
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans hxX0
  have hx_pos : 0 < x := by linarith
  have hxM1 : (M1 : ℝ) ≤ x := ((le_max_left _ _).trans (le_max_right 1 _)).trans hxX0
  have hxM2D : ((max M2 1 * D_max : ℕ) : ℝ) ≤ x :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans hxX0
  set A : ℕ := ⌈x⌉₊
  set B : ℕ := ⌊x + x ^ ε⌋₊
  have hA_ge_x : x ≤ (A : ℝ) := Nat.le_ceil x
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ (A : ℝ) := hx1.trans hA_ge_x
    exact_mod_cast this
  have hAM1 : M1 ≤ A := by
    have : (M1 : ℝ) ≤ (A : ℝ) := hxM1.trans hA_ge_x
    exact_mod_cast this
  have hAM2D : max M2 1 * D_max ≤ A := by
    have : ((max M2 1 * D_max : ℕ) : ℝ) ≤ (A : ℝ) := hxM2D.trans hA_ge_x
    exact_mod_cast this
  have hB_le : (B : ℝ) ≤ x + x ^ ε := Nat.floor_le (by positivity)
  have hBA_le : ((B + 1 - A : ℕ) : ℝ) ≤ x ^ ε + 1 := by
    by_cases hAB : A ≤ B
    · have hcast : ((B + 1 - A : ℕ) : ℝ) = (B : ℝ) + 1 - (A : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      linarith
    · have hzero : B + 1 - A = 0 := by omega
      rw [hzero, Nat.cast_zero]
      positivity
  have hB1_le : ((B + 1 : ℕ) : ℝ) ≤ x + x ^ ε + 1 := by
    push_cast
    linarith
  have hB1_pow : ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
      (x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hB1_le (by positivity)
  -- Split moebiusSum x (x^ε) into muSieve part and error part
  let muP : ℕ → ℤ := fun n =>
    ∑ T ∈ S_P.powerset,
      (-1 : ℤ) ^ T.card *
        (if (∏ p ∈ T, p) ^ 2 ∣ n then ArithmeticFunction.liouville (n / (∏ p ∈ T, p) ^ 2) else 0)
  have hsplit_sum :
      |moebiusSum x (x ^ ε)| ≤
        |∑ n ∈ Icc A B, (muP n : ℝ)| + ∑ n ∈ Icc A B, errP n := by
    unfold moebiusSum
    have hdecomp :
        ∑ n ∈ Icc A B, (ArithmeticFunction.moebius n : ℝ) =
          (∑ n ∈ Icc A B, (muP n : ℝ)) +
          ∑ n ∈ Icc A B, ((ArithmeticFunction.moebius n : ℝ) - (muP n : ℝ)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => by ring
    rw [hdecomp]
    have htri := abs_add_le (∑ n ∈ Icc A B, (muP n : ℝ))
      (∑ n ∈ Icc A B, ((ArithmeticFunction.moebius n : ℝ) - (muP n : ℝ)))
    have herr : |∑ n ∈ Icc A B, ((ArithmeticFunction.moebius n : ℝ) - (muP n : ℝ))| ≤
        ∑ n ∈ Icc A B, errP n := by
      calc
        |∑ n ∈ Icc A B, ((ArithmeticFunction.moebius n : ℝ) - (muP n : ℝ))|
            ≤ ∑ n ∈ Icc A B, |(ArithmeticFunction.moebius n : ℝ) - (muP n : ℝ)| :=
              abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Icc A B, errP n := by
              refine sum_le_sum fun n hn => ?_
              have hn1 : 1 ≤ n := hA1.trans (mem_Icc.mp hn).1
              exact abs_moebius_sub_muSieve_le hn1
    linarith
  -- Bound the error part using tiling_bound on errP
  have herr_bound : ∑ n ∈ Icc A B, errP n ≤
      η * ((B + 1 - A : ℕ) : ℝ) + ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hnn : 0 ≤ ∑ n ∈ Icc A B, errP n :=
      sum_nonneg fun n _ => by dsimp only [errP]; split_ifs <;> norm_num
    rw [← abs_of_nonneg hnn]
    exact tiling_bound hk hη.le errP herrP_le herrP_block A B hAM1
  -- Bound the muP part by swapping sums and applying tiling_bound to Liouville on each Icc A_d B_d
  have hmuP_bound : |∑ n ∈ Icc A B, (muP n : ℝ)| ≤
      η * ((B + 1 - A : ℕ) : ℝ) + (C_P : ℝ) * ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hswap : ∑ n ∈ Icc A B, (muP n : ℝ) =
        ∑ T ∈ S_P.powerset,
          ((-1 : ℝ) ^ T.card) *
            ∑ q ∈ Icc ((A + (∏ p ∈ T, p) ^ 2 - 1) / (∏ p ∈ T, p) ^ 2) (B / (∏ p ∈ T, p) ^ 2),
              (ArithmeticFunction.liouville q : ℝ) := by
      have hcast_mu : ∀ n, (muP n : ℝ) =
          ∑ T ∈ S_P.powerset,
            ((-1 : ℝ) ^ T.card) *
              (if (∏ p ∈ T, p) ^ 2 ∣ n then
                (ArithmeticFunction.liouville (n / (∏ p ∈ T, p) ^ 2) : ℝ) else 0) := by
        intro n
        dsimp only [muP]
        push_cast
        refine sum_congr rfl fun T _ => ?_
        split_ifs <;> simp
      simp_rw [hcast_mu]
      rw [sum_comm]
      refine sum_congr rfl fun T hT => ?_
      rw [← mul_sum, sum_dvd_Icc A B ((∏ p ∈ T, p) ^ 2) (prodSq_pos (mem_powerset.mp hT))
        (fun q => (ArithmeticFunction.liouville q : ℝ))]
    rw [hswap]
    calc
      |∑ T ∈ S_P.powerset,
          ((-1 : ℝ) ^ T.card) *
            ∑ q ∈ Icc ((A + (∏ p ∈ T, p) ^ 2 - 1) / (∏ p ∈ T, p) ^ 2) (B / (∏ p ∈ T, p) ^ 2),
              (ArithmeticFunction.liouville q : ℝ)|
          ≤ ∑ T ∈ S_P.powerset,
              |((-1 : ℝ) ^ T.card) *
                ∑ q ∈ Icc ((A + (∏ p ∈ T, p) ^ 2 - 1) / (∏ p ∈ T, p) ^ 2) (B / (∏ p ∈ T, p) ^ 2),
                  (ArithmeticFunction.liouville q : ℝ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ S_P.powerset,
            (δ * ((B + 1 - A : ℕ) : ℝ) + ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
            refine sum_le_sum fun T hT => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hTsub : T ⊆ S_P := mem_powerset.mp hT
            set D := (∏ p ∈ T, p) ^ 2
            have hD_pos : 0 < D := prodSq_pos hTsub
            have hD_le : D ≤ D_max := by
              dsimp only [D, D_max]
              refine Nat.pow_le_pow_left ?_ 2
              have hprod_le : ∏ p ∈ T, p ≤ ∏ p ∈ S_P, p := by
                have hdiff_pos : 1 ≤ ∏ p ∈ S_P \ T, p :=
                  Finset.one_le_prod' fun p hp =>
                    ((mem_filter.mp (Finset.mem_sdiff.mp hp).1).2).one_lt.le
                have hmul_eq : (∏ p ∈ T, p) * (∏ p ∈ S_P \ T, p) =
                    ∏ p ∈ S_P, p := by
                  rw [← Finset.prod_union disjoint_sdiff_self_right,
                    Finset.union_sdiff_of_subset hTsub]
                calc
                  ∏ p ∈ T, p = (∏ p ∈ T, p) * 1 := (mul_one _).symm
                  _ ≤ (∏ p ∈ T, p) * (∏ p ∈ S_P \ T, p) := Nat.mul_le_mul_left _ hdiff_pos
                  _ = ∏ p ∈ S_P, p := hmul_eq
              exact hprod_le
            set A_D := (A + D - 1) / D
            set B_D := B / D
            have hAD_ge : max M2 1 ≤ A_D := by
              have h1 : max M2 1 * D ≤ max M2 1 * D_max := Nat.mul_le_mul_left _ hD_le
              have h2 : max M2 1 * D ≤ A := h1.trans hAM2D
              have h3 : max M2 1 ≤ A / D := (Nat.le_div_iff_mul_le hD_pos).mpr h2
              have h4 : A / D ≤ (A + D - 1) / D := Nat.div_le_div_right (by omega)
              exact h3.trans h4
            have htile := tiling_bound hk hδ.le (fun n => (ArithmeticFunction.liouville n : ℝ))
              abs_liouville_le_one hL_block A_D B_D hAD_ge
            have hlen_le : B_D + 1 - A_D ≤ B + 1 - A := by
              by_cases hle : A_D ≤ B_D
              · have hA_d : A ≤ D * A_D := (mul_ge_iff_ceil_div_le hD_pos).mpr le_rfl
                have hB_d : D * B_D ≤ B := Nat.mul_div_le B D
                have hAB_d : D * A_D ≤ D * B_D := Nat.mul_le_mul_left D hle
                have hmul_le : D * (B_D - A_D) ≤ B - A := by
                  rw [Nat.mul_sub]
                  omega
                have h1 : B_D - A_D ≤ D * (B_D - A_D) := Nat.le_mul_of_pos_left _ hD_pos
                omega
              · omega
            have hBD_le : B_D + 1 ≤ B + 1 := by
              have : B_D ≤ B := Nat.div_le_self B D
              omega
            have hlen_r : ((B_D + 1 - A_D : ℕ) : ℝ) ≤ ((B + 1 - A : ℕ) : ℝ) := by
              exact_mod_cast hlen_le
            have hBD_r : ((B_D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
                ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hBD_le) (by positivity)
            linarith [mul_le_mul_of_nonneg_left hlen_r hδ.le]
      _ = (C_P : ℝ) * (δ * ((B + 1 - A : ℕ) : ℝ) + ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
            rw [sum_const, nsmul_eq_mul]
      _ = η * ((B + 1 - A : ℕ) : ℝ) + (C_P : ℝ) * ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
            dsimp only [δ]
            field_simp [hCP_rpos.ne']
  -- Combine all bounds and divide by x ^ ε
  have hxε_pos : 0 < x ^ ε := Real.rpow_pos_of_pos hx_pos ε
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hxε_pos]
  have htotal : |moebiusSum x (x ^ ε)| ≤
      2 * η * (x ^ ε + 1) + ((C_P + 1 : ℕ) : ℝ) * (x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) := by
    have h1 : |moebiusSum x (x ^ ε)| ≤
        2 * η * ((B + 1 - A : ℕ) : ℝ) +
        ((C_P + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      have hCP1 : ((C_P + 1 : ℕ) : ℝ) = (C_P : ℝ) + 1 := by push_cast; ring
      rw [hCP1]
      linarith
    have h2 : 2 * η * ((B + 1 - A : ℕ) : ℝ) ≤ 2 * η * (x ^ ε + 1) :=
      mul_le_mul_of_nonneg_left hBA_le (by positivity)
    have h3 : ((C_P + 1 : ℕ) : ℝ) * ((B + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (k : ℝ)) ≤
        ((C_P + 1 : ℕ) : ℝ) * (x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hB1_pow (by positivity)
    linarith
  have hdiv : |moebiusSum x (x ^ ε)| / x ^ ε ≤
      2 * η * (1 + 1 / x ^ ε) +
      ((C_P + 1 : ℕ) : ℝ) * ((x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) / x ^ ε) := by
    have hrew : (2 * η * (x ^ ε + 1) +
        ((C_P + 1 : ℕ) : ℝ) * (x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ))) / x ^ ε =
        2 * η * (1 + 1 / x ^ ε) +
        ((C_P + 1 : ℕ) : ℝ) * ((x + x ^ ε + 1) ^ ((1 : ℝ) / (k : ℝ)) / x ^ ε) := by
      field_simp [hxε_pos.ne']
    rw [← hrew]
    exact div_le_div_of_nonneg_right htotal hxε_pos.le
  have h2η : 2 * η * (1 + 1 / x ^ ε) < 3 * η := by nlinarith
  have hfinal : |moebiusSum x (x ^ ε)| / x ^ ε < 4 * η := by linarith
  have h4η : 4 * η < γ := by
    dsimp only [η]
    linarith
  linarith

end OMA.R_mo_299508_R1
