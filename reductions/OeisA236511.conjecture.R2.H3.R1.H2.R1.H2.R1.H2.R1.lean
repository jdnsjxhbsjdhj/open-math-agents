import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

-- Credit: @Pampasgras

/-! Reduction of the non-principal Dirichlet character sum upper bound modulo 5*r
    for primes r >= 271 with r = 1 mod 30 at scale N in [2^((r+8)/10)/6, 14*2^((r+8)/10)].

    1. For the 9 small primes 271 <= r <= 750, Dirichlet character orthogonality and the
       elementary prime-power principal-character gap (<= 2 log N) reduce the character sum
       to a purely real, character-free Chebyshev-in-AP bound (H1).
    2. For primes r > 750 (where N >= 2^72), monotone averaging of psi(k; 5r, c) over
       k in [N, N + H - 1] with H = N / 30 and exact Cesaro summation by parts convert
       the sharp character sum into:
       - a pure 1-variable short-interval Chebyshev bound (H2, provable via Brun-Titchmarsh),
       - Cesaro-weighted sums psi_1(M, chi) = sum_{n=1}^M chi(n) Lambda(n) (1 - n / M)
         for M in {N, N + H}.
    3. Conductor classification for 5*r (conductor d in {5, r, 5r} for chi != 1) and the
       unconditional imprimitive-to-primitive prime-power bound ||psi_1(M, chi) - psi_1(M, chi*)||
       <= 2 log M separate the 3 fixed mod-5 primitive characters (H3) from the primitive
       characters of conductor q in {r, 5r} (H4), with total imprimitive error O(r log M)
       absorbed unconditionally for all r > 750. -/

namespace OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1

open scoped Classical

private theorem totient_five_mul {r : ℕ} (hr : r.Prime) (hr30 : r % 30 = 1) :
    (5 * r).totient = 4 * (r - 1) := by
  have hr2 := hr.two_le
  have hcop : Nat.Coprime 5 r := (Nat.coprime_of_lt_prime (by decide) (by omega) hr).symm
  rw [Nat.totient_mul hcop, Nat.totient_prime (by decide : Nat.Prime 5), Nat.totient_prime hr]

private theorem isUnit_c {r c : ℕ} (hr : r.Prime) (hc5 : c % 5 = 3) (hcr : 0 < c % r) :
    IsUnit (c : ZMod (5 * r)) := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  rw [ZMod.isUnit_iff_coprime]
  have h5 : Nat.Coprime c 5 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr (by omega)
  have hr' : Nat.Coprime c r := by
    rw [Nat.coprime_comm]
    exact hr.coprime_iff_not_dvd.mpr (fun hd => by have := Nat.mod_eq_zero_of_dvd hd; omega)
  exact h5.mul_right hr'

private theorem norm_dirichlet_le_one {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (a : ZMod m) : ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · have hpow : χ a ^ Fintype.card (ZMod m)ˣ = 1 := by
      rw [← map_pow]
      have h1 : a ^ Fintype.card (ZMod m)ˣ = 1 := by
        rw [← hu.unit_spec, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
      rw [h1, map_one]
    have hnorm_pow : ‖χ a‖ ^ Fintype.card (ZMod m)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos : 0 < Fintype.card (ZMod m)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : 1 < ‖χ a‖ ^ Fintype.card (ZMod m)ˣ := one_lt_pow₀ hgt hpos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    norm_num

private theorem char_orthogonality_re {r c N : ℕ} (hr : r.Prime) (hclt : c < 5 * r)
    (hc_unit : IsUnit (c : ZMod (5 * r))) :
    ((5 * r).totient : ℝ) *
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
        ArithmeticFunction.vonMangoldt n =
      (∑ χ : DirichletCharacter ℂ (5 * r),
        χ (c : ZMod (5 * r))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hC : ((5 * r).totient : ℂ) *
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
        (ArithmeticFunction.vonMangoldt n : ℂ) =
      ∑ χ : DirichletCharacter ℂ (5 * r),
        χ (c : ZMod (5 * r))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    calc ((5 * r).totient : ℂ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
            (ArithmeticFunction.vonMangoldt n : ℂ)
        = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
            ((5 * r).totient : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
          rw [Finset.mul_sum]
      _ = ∑ n ∈ Finset.Icc 1 N,
            (if (c : ZMod (5 * r)) = (n : ZMod (5 * r)) then ((5 * r).totient : ℂ) else 0) *
              (ArithmeticFunction.vonMangoldt n : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ => ?_
          have hiff : n % (5 * r) = c ↔ (c : ZMod (5 * r)) = (n : ZMod (5 * r)) := by
            rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hclt, eq_comm]
          by_cases h1 : n % (5 * r) = c
          · rw [if_pos h1, if_pos (hiff.mp h1)]
          · rw [if_neg h1, if_neg (mt hiff.mpr h1), zero_mul]
      _ = ∑ n ∈ Finset.Icc 1 N,
            (∑ χ : DirichletCharacter ℂ (5 * r), χ (c : ZMod (5 * r))⁻¹ * χ n) *
              (ArithmeticFunction.vonMangoldt n : ℂ) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc_unit (n : ZMod (5 * r))]
      _ = ∑ n ∈ Finset.Icc 1 N,
            ∑ χ : DirichletCharacter ℂ (5 * r),
              χ (c : ZMod (5 * r))⁻¹ * (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun χ _ => by ring
      _ = ∑ χ : DirichletCharacter ℂ (5 * r),
            ∑ n ∈ Finset.Icc 1 N,
              χ (c : ZMod (5 * r))⁻¹ * (χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
          Finset.sum_comm
      _ = ∑ χ : DirichletCharacter ℂ (5 * r),
            χ (c : ZMod (5 * r))⁻¹ *
              ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) := by
          refine Finset.sum_congr rfl fun χ _ => by rw [Finset.mul_sum]
  have hre := congrArg Complex.re hC
  rw [← hre]
  simp [Complex.mul_re, Complex.re_sum]

private theorem sum_prime_powers_le_log {p N : ℕ} (hp : p.Prime) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
      ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
  rw [Finset.sum_image (fun a _ b _ hab => Nat.pow_right_injective hp.two_le hab)]
  have hterm : ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) =
      ((Nat.log p N : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) =
        ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_ne : k ≠ 0 := by
        have := (Finset.mem_Icc.mp hk).1
        omega
      rw [ArithmeticFunction.vonMangoldt_apply_pow hk_ne, ArithmeticFunction.vonMangoldt_apply_prime hp]
    rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hterm]
  have hpow : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
  have hpow_pos : (0 : ℝ) < ((p ^ Nat.log p N : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hp.pos _
  have hlog : Real.log ((p ^ Nat.log p N : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hpow_pos (by exact_mod_cast hpow)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  exact hlog

private theorem sum_noncoprime_vonMangoldt_le {r N : ℕ} (hr : r.Prime) (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ Nat.Coprime n (5 * r)),
      ArithmeticFunction.vonMangoldt n ≤ 2 * Real.log (N : ℝ) := by
  set S5 := (Finset.Icc 1 (Nat.log 5 N)).image (fun k => 5 ^ k)
  set Sr := (Finset.Icc 1 (Nat.log r N)).image (fun k => r ^ k)
  have hsub :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ Nat.Coprime n (5 * r)),
        ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ S5 ∪ Sr, ArithmeticFunction.vonMangoldt n := by
    have hfilt :
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ Nat.Coprime n (5 * r)),
          ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ Nat.Coprime n (5 * r))).filter
          (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      simp only [Finset.mem_filter] at hn hnot
      have hnp : ¬ IsPrimePow n := fun hp => hnot ⟨hn, hp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp
    rw [hfilt]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hncop⟩, hpp⟩ := hn
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk_pos, rfl⟩ := hpp
    have hpdvd : p ∣ 5 * r := by
      by_contra hndvd
      have hcop_p : Nat.Coprime p (5 * r) := hp.coprime_iff_not_dvd.mpr hndvd
      exact hncop (hcop_p.pow_left k)
    have hpr_or : p = 5 ∨ p = r := by
      rcases hp.dvd_mul.mp hpdvd with h5 | hr'
      · left; exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp h5
      · right; exact (Nat.prime_dvd_prime_iff_eq hp hr).mp hr'
    have hk_le : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    rcases hpr_or with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, rfl⟩)
  have hunion :
      ∑ n ∈ S5 ∪ Sr, ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ S5, ArithmeticFunction.vonMangoldt n + ∑ n ∈ Sr, ArithmeticFunction.vonMangoldt n := by
    have h := Finset.sum_union_inter (s₁ := S5) (s₂ := Sr)
      (f := fun n => ArithmeticFunction.vonMangoldt n)
    have hnonneg : 0 ≤ ∑ n ∈ S5 ∩ Sr, ArithmeticFunction.vonMangoldt n :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    linarith
  have h5 : ∑ n ∈ S5, ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
    sum_prime_powers_le_log (by decide : Nat.Prime 5) hN
  have hr' : ∑ n ∈ Sr, ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) :=
    sum_prime_powers_le_log hr hN
  linarith

private theorem principal_term_re_ge {r c N : ℕ} (hr : r.Prime) (hN : 1 ≤ N)
    (hc_unit : IsUnit (c : ZMod (5 * r))) :
    ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n - 2 * Real.log (N : ℝ) ≤
      ((1 : DirichletCharacter ℂ (5 * r)) (c : ZMod (5 * r))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ (5 * r)) n *
          (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hcinv : IsUnit (c : ZMod (5 * r))⁻¹ :=
    isUnit_iff_exists_inv.mpr ⟨(c : ZMod (5 * r)),
      by rw [mul_comm ((c : ZMod (5 * r))⁻¹), ZMod.mul_inv_of_unit (c : ZMod (5 * r)) hc_unit]⟩
  rw [MulChar.one_apply hcinv, one_mul, Complex.re_sum]
  have hdiff :
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n -
        ∑ n ∈ Finset.Icc 1 N, ((1 : DirichletCharacter ℂ (5 * r)) n *
          (ArithmeticFunction.vonMangoldt n : ℂ)).re =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ Nat.Coprime n (5 * r)),
        ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    by_cases hcop : Nat.Coprime n (5 * r)
    · have hu : IsUnit (n : ZMod (5 * r)) := (ZMod.isUnit_iff_coprime n (5 * r)).mpr hcop
      rw [MulChar.one_apply hu, Complex.one_re, one_mul, sub_self, if_neg (not_not.mpr hcop)]
    · have hnu : ¬ IsUnit (n : ZMod (5 * r)) := mt (ZMod.isUnit_iff_coprime n (5 * r)).mp hcop
      rw [MulChar.map_nonunit _ hnu, Complex.zero_re, zero_mul, sub_zero, if_pos hcop]
  have hle := sum_noncoprime_vonMangoldt_le hr hN
  linarith

private theorem principal_term_sub_le {r c N k : ℕ} (hr : r.Prime) (hNk : N ≤ k)
    (hc_unit : IsUnit (c : ZMod (5 * r))) :
    ((1 : DirichletCharacter ℂ (5 * r)) (c : ZMod (5 * r))⁻¹ *
        ∑ n ∈ Finset.Icc 1 k, (1 : DirichletCharacter ℂ (5 * r)) n *
          (ArithmeticFunction.vonMangoldt n : ℂ)).re -
      ((1 : DirichletCharacter ℂ (5 * r)) (c : ZMod (5 * r))⁻¹ *
        ∑ n ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ (5 * r)) n *
          (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
      ∑ n ∈ Finset.Icc (N + 1) k, ArithmeticFunction.vonMangoldt n := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hcinv : IsUnit (c : ZMod (5 * r))⁻¹ :=
    isUnit_iff_exists_inv.mpr ⟨(c : ZMod (5 * r)),
      by rw [mul_comm ((c : ZMod (5 * r))⁻¹), ZMod.mul_inv_of_unit (c : ZMod (5 * r)) hc_unit]⟩
  rw [MulChar.one_apply hcinv, one_mul, one_mul, Complex.re_sum, Complex.re_sum]
  have hunion : Finset.Icc 1 k = Finset.Icc 1 N ∪ Finset.Icc (N + 1) k := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) k) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Icc] at hn1 hn2
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  by_cases hu : IsUnit (n : ZMod (5 * r))
  · rw [MulChar.one_apply hu, Complex.one_re, one_mul]
  · rw [MulChar.map_nonunit _ hu, Complex.zero_re, zero_mul]
    exact ArithmeticFunction.vonMangoldt_nonneg

private theorem sum_psi_eq_mul_cesaro {m : ℕ} (χ : DirichletCharacter ℂ m) (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Icc 1 (K - 1), ∑ n ∈ Finset.Icc 1 k, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) =
      (K : ℂ) * ∑ n ∈ Finset.Icc 1 K,
        χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ) := by
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hK_rne : (K : ℝ) ≠ 0 := by positivity
  have hlhs :
      ∑ k ∈ Finset.Icc 1 (K - 1), ∑ n ∈ Finset.Icc 1 k, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ∑ k ∈ Finset.Icc 1 (K - 1), ∑ n ∈ Finset.Icc 1 K,
        (if n ≤ k then χ n * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkK : k ≤ K := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hlhs, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hnK : n ≤ K := (Finset.mem_Icc.mp hn).2
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : (Finset.Icc 1 (K - 1)).filter (fun k => n ≤ k) = Finset.Icc n (K - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hfilt, Nat.card_Icc]
  have hcard : ((K - 1 + 1 - n : ℕ) : ℂ) = (K : ℂ) - (n : ℂ) := by
    have hsub : K - 1 + 1 - n = K - n := by omega
    rw [hsub, Nat.cast_sub hnK]
  rw [hcard]
  have hreal : ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ) =
      (ArithmeticFunction.vonMangoldt n : ℂ) * (1 - (n : ℂ) / (K : ℂ)) := by
    push_cast
    rfl
  rw [hreal]
  field_simp

private theorem sum_psi_window_eq {m : ℕ} (χ : DirichletCharacter ℂ m) (N H : ℕ)
    (hN : 1 ≤ N) (hH : 1 ≤ H) :
    ∑ k ∈ Finset.Icc N (N + H - 1),
        ∑ n ∈ Finset.Icc 1 k, χ n * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ((N + H : ℕ) : ℂ) * ∑ n ∈ Finset.Icc 1 (N + H),
        χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (N + H : ℕ)) : ℝ) : ℂ) -
      (N : ℂ) * ∑ n ∈ Finset.Icc 1 N,
        χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / N) : ℝ) : ℂ) := by
  have hunion : Finset.Icc 1 (N + H - 1) = Finset.Icc 1 (N - 1) ∪ Finset.Icc N (N + H - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (N - 1)) (Finset.Icc N (N + H - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  have hfull := sum_psi_eq_mul_cesaro χ (N + H) (by omega)
  have hinit := sum_psi_eq_mul_cesaro χ N hN
  rw [hunion, Finset.sum_union hdisj, hinit] at hfull
  exact eq_sub_of_add_eq' hfull

private theorem norm_psi1_sub_primitive_le {r K : ℕ} (hr : r.Prime) (hK : 1 ≤ K)
    (χ : DirichletCharacter ℂ (5 * r)) :
    ‖∑ n ∈ Finset.Icc 1 K,
        χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ) -
      ∑ n ∈ Finset.Icc 1 K,
        χ.primitiveCharacter n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤
      2 * Real.log (K : ℝ) := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ n ∈ Finset.Icc 1 K,
        (χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ) -
         χ.primitiveCharacter n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc 1 K,
          ‖χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ) -
           χ.primitiveCharacter n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ (Finset.Icc 1 K).filter (fun n : ℕ => ¬ Nat.Coprime n (5 * r)),
          ArithmeticFunction.vonMangoldt n := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun n hn => ?_
        have hnK : n ≤ K := (Finset.mem_Icc.mp hn).2
        by_cases hcop : Nat.Coprime n (5 * r)
        · rw [if_neg (not_not.mpr hcop)]
          have hEq : χ.primitiveCharacter (n : ZMod χ.conductor) = χ (n : ZMod (5 * r)) := by
            simpa only [Int.cast_natCast] using
              χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ))
                (Nat.isCoprime_iff_coprime.mpr hcop)
          rw [hEq, sub_self, norm_zero]
        · have hnu : ¬ IsUnit (n : ZMod (5 * r)) := mt (ZMod.isUnit_iff_coprime n (5 * r)).mp hcop
          rw [if_pos hcop, MulChar.map_nonunit χ hnu, zero_mul, zero_sub, norm_neg, norm_mul,
            Complex.norm_real, Real.norm_eq_abs]
          have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
          have hw_nonneg : 0 ≤ 1 - (n : ℝ) / (K : ℝ) := by
            have : (n : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_pos).mpr (by exact_mod_cast hnK)
            linarith
          have hw_le1 : 1 - (n : ℝ) / (K : ℝ) ≤ 1 := by
            have : 0 ≤ (n : ℝ) / (K : ℝ) := by positivity
            linarith
          have hL_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt n :=
            ArithmeticFunction.vonMangoldt_nonneg
          rw [abs_of_nonneg (mul_nonneg hL_nonneg hw_nonneg)]
          calc
            ‖χ.primitiveCharacter (n : ZMod χ.conductor)‖ *
                (ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (K : ℝ)))
              ≤ 1 * (ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (K : ℝ))) :=
                mul_le_mul_of_nonneg_right (norm_dirichlet_le_one χ.primitiveCharacter _)
                  (mul_nonneg hL_nonneg hw_nonneg)
            _ = ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / (K : ℝ)) := one_mul _
            _ ≤ ArithmeticFunction.vonMangoldt n * 1 :=
                mul_le_mul_of_nonneg_left hw_le1 hL_nonneg
            _ = ArithmeticFunction.vonMangoldt n := mul_one _
    _ ≤ 2 * Real.log (K : ℝ) := sum_noncoprime_vonMangoldt_le hr hK

private theorem conductor_cases_five_mul {r : ℕ} (hr : r.Prime)
    (χ : DirichletCharacter ℂ (5 * r)) (hχ : χ ≠ 1) :
    χ.conductor = 5 ∨ χ.conductor = r ∨ χ.conductor = 5 * r := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hdvd : χ.conductor ∣ 5 * r := χ.conductor_dvd_level
  have hne1 : χ.conductor ≠ 1 := fun h1 => hχ (χ.eq_one_iff_conductor_eq_one.mpr h1)
  obtain ⟨a, b, ha, hb, heq⟩ := Nat.dvd_mul.mp hdvd
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hr).mp hb with rfl | rfl
  · exact absurd (by simpa using heq.symm) hne1
  · right; left; simpa using heq.symm
  · left; simpa using heq.symm
  · right; right; exact heq.symm

private theorem norm_psi1_of_conductor_eq {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (ψ : DirichletCharacter ℂ d₁) (hprim : ψ.IsPrimitive) (K : ℕ) (B : ℝ)
    (hB : ∀ ψ' : DirichletCharacter ℂ d₂, ψ'.IsPrimitive →
      ‖∑ n ∈ Finset.Icc 1 K,
        ψ' n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc 1 K,
      ψ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤ B := by
  subst hd
  exact hB ψ hprim

private theorem exists_changeLevel_of_conductor_eq {m d : ℕ} (hd : d ∣ m)
    (χ : DirichletCharacter ℂ m) (hcond : χ.conductor = d) :
    ∃ ψ : DirichletCharacter ℂ d, DirichletCharacter.changeLevel hd ψ = χ := by
  have hft : χ.FactorsThrough d := hcond ▸ χ.factorsThrough_conductor
  exact ⟨hft.χ₀, hft.eq_changeLevel.symm⟩

private theorem card_conductor_eq_five_le {r : ℕ} (hr : r.Prime) :
    ((Finset.univ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => χ.conductor = 5)).card ≤ 4 := by
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hsub :
      (Finset.univ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => χ.conductor = 5) ⊆
        Finset.univ.image (DirichletCharacter.changeLevel (dvd_mul_right 5 r) :
          DirichletCharacter ℂ 5 → DirichletCharacter ℂ (5 * r)) := by
    intro χ hχ
    have hcond : χ.conductor = 5 := (Finset.mem_filter.mp hχ).2
    obtain ⟨ψ, hψ⟩ := exists_changeLevel_of_conductor_eq (dvd_mul_right 5 r) χ hcond
    exact Finset.mem_image.mpr ⟨ψ, Finset.mem_univ ψ, hψ⟩
  calc
    ((Finset.univ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => χ.conductor = 5)).card
      ≤ (Finset.univ.image (DirichletCharacter.changeLevel (dvd_mul_right 5 r) :
          DirichletCharacter ℂ 5 → DirichletCharacter ℂ (5 * r))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (DirichletCharacter ℂ 5)).card := Finset.card_image_le
    _ = (5 : ℕ).totient := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 5]
    _ = 4 := by decide

private theorem pow_two_ge_quad (m : ℕ) (hm : 75 ≤ m) :
    10 ^ 9 * (m + 1) ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
    calc
      10 ^ 9 * (k + 1 + 1) ^ 2 = 10 ^ 9 * (k + 2) ^ 2 := by ring
      _ ≤ 10 ^ 9 * (2 * (k + 1) ^ 2) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (10 ^ 9 * (k + 1) ^ 2) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by ring

private theorem imprimitive_error_le {r K : ℕ} (hr750 : 750 < r)
    (hKlo : 2 ^ ((r + 8) / 10) / 6 ≤ K) (hKhi : K ≤ 15 * 2 ^ ((r + 8) / 10)) :
    8 * (r : ℝ) * Real.log (K : ℝ) ≤ (1 / 100000 : ℝ) * (K : ℝ) := by
  set m : ℕ := (r + 8) / 10
  have hm75 : 75 ≤ m := by dsimp [m]; omega
  have hr_le : r ≤ 10 * m + 1 := by dsimp [m]; omega
  have hpow : 10 ^ 9 * (m + 1) ^ 2 ≤ 2 ^ m := pow_two_ge_quad m hm75
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    have : 1 ≤ K := by
      have h1 : 10 ^ 9 * 76 ^ 2 ≤ 2 ^ m := le_trans (by nlinarith) hpow
      omega
    exact_mod_cast this
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog15 : Real.log (15 : ℝ) ≤ 14 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 15)]
  have hlogK : Real.log (K : ℝ) ≤ (2 : ℝ) * (r : ℝ) := by
    have hK_le : (K : ℝ) ≤ (15 : ℝ) * (2 : ℝ) ^ m := by exact_mod_cast hKhi
    have h1 : Real.log (K : ℝ) ≤ Real.log ((15 : ℝ) * (2 : ℝ) ^ m) :=
      Real.log_le_log hK_pos hK_le
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
    have hm_le_r : (m : ℝ) ≤ (r : ℝ) := by
      have : m ≤ r := by dsimp [m]; omega
      exact_mod_cast this
    have hr_r : (750 : ℝ) < (r : ℝ) := by exact_mod_cast hr750
    have hmul : (m : ℝ) * Real.log (2 : ℝ) ≤ (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg m)
    linarith
  have hquad_nat : 16 * 100000 * r ^ 2 ≤ K := by
    have hr_sq : r ^ 2 ≤ (10 * (m + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hm1 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (by omega)
    have h1 : 6 * (16 * 100000 * r ^ 2) + 6 ≤ 10 ^ 9 * (m + 1) ^ 2 := by
      calc
        6 * (16 * 100000 * r ^ 2) + 6
          ≤ 6 * (16 * 100000 * (10 * (m + 1)) ^ 2) + 6 := by gcongr
        _ = 960000000 * (m + 1) ^ 2 + 6 := by ring
        _ ≤ 10 ^ 9 * (m + 1) ^ 2 := by omega
    have h2 : 6 * (16 * 100000 * r ^ 2) + 6 ≤ 2 ^ m := le_trans h1 hpow
    omega
  have hquad : 16 * (r : ℝ) ^ 2 ≤ (1 / 100000 : ℝ) * (K : ℝ) := by
    have hq : (16 * 100000 * r ^ 2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hquad_nat
    linarith
  have hmul_log : 8 * (r : ℝ) * Real.log (K : ℝ) ≤ 8 * (r : ℝ) * (2 * (r : ℝ)) :=
    mul_le_mul_of_nonneg_left hlogK (by positivity)
  linarith

/-- For the 9 primes 271 <= r <= 750 with r = 1 mod 30, prime powers in residue class c mod 5r
    satisfy the explicit Chebyshev-in-AP upper bound without complex Dirichlet characters. -/
def H1 : Prop := ∀ r : ℕ, 271 ≤ r → r ≤ 750 → r.Prime → r % 30 = 1 →
  ∀ c : ℕ, c < 5 * r → c % 5 = 3 → 0 < c % r →
  ∀ N : ℕ, 2 ^ ((r + 8) / 10) / 6 ≤ N → N ≤ 14 * 2 ^ ((r + 8) / 10) →
    ((4 * (r - 1) : ℕ) : ℝ) *
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
        ArithmeticFunction.vonMangoldt n ≤
      ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n + (12 / 100 : ℝ) * N

/-- Short-interval upper bound on the Chebyshev psi function (provable via Brun-Titchmarsh / PNT). -/
def H2 : Prop := ∀ N : ℕ, 2 ^ 72 ≤ N →
  ∑ n ∈ Finset.Icc (N + 1) (N + N / 30), ArithmeticFunction.vonMangoldt n ≤ (8 / 100 : ℝ) * N

/-- Cesaro-weighted von Mangoldt bound for the 3 fixed non-principal Dirichlet characters mod 5. -/
def H3 : Prop := ∀ χ : DirichletCharacter ℂ 5, χ ≠ 1 → ∀ M : ℕ, 2 ^ 72 ≤ M →
  ‖∑ n ∈ Finset.Icc 1 M, χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)‖ ≤
    (1 / 20000 : ℝ) * M

/-- Uniform Cesaro-weighted von Mangoldt bound for primitive characters of conductor r or 5r
    for primes r > 750 with r = 1 mod 30 at exponential scale M in [2^((r+8)/10)/6, 15 * 2^((r+8)/10)]. -/
def H4 : Prop := ∀ r : ℕ, 750 < r → r.Prime → r % 30 = 1 →
  ∀ q : ℕ, (q = r ∨ q = 5 * r) →
  ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
  ∀ M : ℕ, 2 ^ ((r + 8) / 10) / 6 ≤ M → M ≤ 15 * 2 ^ ((r + 8) / 10) →
    ‖∑ n ∈ Finset.Icc 1 M, χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)‖ ≤
      (1 / (10000 * (r : ℝ))) * M

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 r hr271 hr hr30 c hclt hc5 hcr N hNlo hNhi
  have : NeZero (5 * r) := ⟨by have := hr.pos; omega⟩
  have hphi : (5 * r).totient = 4 * (r - 1) := totient_five_mul hr hr30
  have hc_unit : IsUnit (c : ZMod (5 * r)) := isUnit_c hr hc5 hcr
  have hN24 : 2 ^ 24 ≤ N := by
    have h27 : 2 ^ 27 ≤ 2 ^ ((r + 8) / 10) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hN1 : 1 ≤ N := by
    have : 1 ≤ 2 ^ 24 := by decide
    omega
  by_cases hr750 : r ≤ 750
  · have horth := char_orthogonality_re (N := N) hr hclt hc_unit
    rw [Fintype.sum_eq_add_sum_compl 1, Complex.add_re] at horth
    have hprin := principal_term_re_ge hr hN1 hc_unit
    have hap := h1 r hr271 hr750 hr hr30 c hclt hc5 hcr N hNlo hNhi
    have hphi_cast : ((5 * r).totient : ℝ) = ((4 * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hphi
    rw [hphi_cast] at horth
    have hlogN : 2 * Real.log (N : ℝ) ≤ (1 / 100 : ℝ) * (N : ℝ) := by
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hdiv : (N : ℝ) = 1000 * ((N : ℝ) / 1000) := by ring
      have hlog1 : Real.log (N : ℝ) ≤ 998 + (N : ℝ) / 1000 := by
        rw [hdiv, Real.log_mul (by norm_num) (by positivity)]
        have ha := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1000)
        have hb := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (N : ℝ) / 1000)
        linarith
      have hN_big : (2 ^ 24 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN24
      have hnum : (1996 : ℝ) ≤ (4 / 500 : ℝ) * (2 ^ 24 : ℝ) := by norm_num
      linarith
    have hle : (∑ i ∈ ({1} : Finset (DirichletCharacter ℂ (5 * r)))ᶜ,
        i (c : ZMod (5 * r))⁻¹ *
          ∑ n ∈ Finset.Icc 1 N, i n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
        (13 / 100 : ℝ) * (N : ℝ) := by linarith
    refine le_of_eq_of_le ?_ hle
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext χ
    simp
  · push Not at hr750
    have hN72 : 2 ^ 72 ≤ N := by
      have h75 : 2 ^ 75 ≤ 2 ^ ((r + 8) / 10) := Nat.pow_le_pow_right (by decide) (by omega)
      have hdiv : 2 ^ 72 ≤ 2 ^ 75 / 6 := by decide
      omega
    set H : ℕ := N / 30
    set M : ℕ := N + H
    have hH30 : 30 ≤ H := by
      have h30 : 900 ≤ 2 ^ 72 := by decide
      dsimp [H]; omega
    have hH1 : 1 ≤ H := by omega
    have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
    have hM72 : 2 ^ 72 ≤ M := by dsimp [M]; omega
    have hMlo : 2 ^ ((r + 8) / 10) / 6 ≤ M := by dsimp [M]; omega
    have hMhi : M ≤ 15 * 2 ^ ((r + 8) / 10) := by dsimp [M, H]; omega
    have hstep_k : ∀ k ∈ Finset.Icc N (N + H - 1),
        (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
          χ (c : ZMod (5 * r))⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
        ∑ n ∈ Finset.Icc (N + 1) M, ArithmeticFunction.vonMangoldt n +
          (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
            χ (c : ZMod (5 * r))⁻¹ *
              ∑ n ∈ Finset.Icc 1 k, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
      intro k hk
      have hNk : N ≤ k := (Finset.mem_Icc.mp hk).1
      have hkM : k ≤ M := by
        have := (Finset.mem_Icc.mp hk).2
        dsimp [M]; omega
      have hmono_ap :
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
            ArithmeticFunction.vonMangoldt n ≤
          ∑ n ∈ (Finset.Icc 1 k).filter (fun n => n % (5 * r) = c),
            ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hNk))
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      have hmul_ap :
          ((5 * r).totient : ℝ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % (5 * r) = c),
              ArithmeticFunction.vonMangoldt n ≤
          ((5 * r).totient : ℝ) *
            ∑ n ∈ (Finset.Icc 1 k).filter (fun n => n % (5 * r) = c),
              ArithmeticFunction.vonMangoldt n :=
        mul_le_mul_of_nonneg_left hmono_ap (Nat.cast_nonneg _)
      have horthN := char_orthogonality_re (N := N) hr hclt hc_unit
      have horthk := char_orthogonality_re (N := k) hr hclt hc_unit
      rw [Fintype.sum_eq_add_sum_compl 1, Complex.add_re] at horthN horthk
      have hprin_sub := principal_term_sub_le hr hNk hc_unit
      have hshort_mono :
          ∑ n ∈ Finset.Icc (N + 1) k, ArithmeticFunction.vonMangoldt n ≤
          ∑ n ∈ Finset.Icc (N + 1) M, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hkM)
          (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      linarith
    have havg := Finset.sum_le_sum hstep_k
    have hcardH : (Finset.Icc N (N + H - 1)).card = H := by
      rw [Nat.card_Icc]; omega
    rw [Finset.sum_const, hcardH, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
      hcardH, nsmul_eq_mul] at havg
    have hswap :
        ∑ k ∈ Finset.Icc N (N + H - 1),
          (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
            χ (c : ZMod (5 * r))⁻¹ *
              ∑ n ∈ Finset.Icc 1 k, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re =
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
          (χ (c : ZMod (5 * r))⁻¹ *
            ∑ k ∈ Finset.Icc N (N + H - 1),
              ∑ n ∈ Finset.Icc 1 k, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re := by
      simp_rw [Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
    rw [hswap] at havg
    have hcesaro_bound :
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
          (χ (c : ZMod (5 * r))⁻¹ *
            ∑ k ∈ Finset.Icc N (N + H - 1),
              ∑ n ∈ Finset.Icc 1 k, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
        (M : ℝ) * ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
          ‖∑ n ∈ Finset.Icc 1 M,
            χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)‖ +
        (N : ℝ) * ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
          ‖∑ n ∈ Finset.Icc 1 N,
            χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / N) : ℝ) : ℂ)‖ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun χ _ => ?_
      rw [sum_psi_window_eq χ N H hN1 hH1]
      set SM : ℂ := ∑ n ∈ Finset.Icc 1 M,
        χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)
      set SN : ℂ := ∑ n ∈ Finset.Icc 1 N,
        χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / N) : ℝ) : ℂ)
      calc
        (χ (c : ZMod (5 * r))⁻¹ * ((M : ℂ) * SM - (N : ℂ) * SN)).re
          ≤ ‖χ (c : ZMod (5 * r))⁻¹ * ((M : ℂ) * SM - (N : ℂ) * SN)‖ :=
            Complex.re_le_norm _
        _ = ‖χ (c : ZMod (5 * r))⁻¹‖ * ‖(M : ℂ) * SM - (N : ℂ) * SN‖ := norm_mul _ _
        _ ≤ 1 * ‖(M : ℂ) * SM - (N : ℂ) * SN‖ :=
            mul_le_mul_of_nonneg_right (norm_dirichlet_le_one χ _) (norm_nonneg _)
        _ = ‖(M : ℂ) * SM - (N : ℂ) * SN‖ := one_mul _
        _ ≤ ‖(M : ℂ) * SM‖ + ‖(N : ℂ) * SN‖ := norm_sub_le _ _
        _ = (M : ℝ) * ‖SM‖ + (N : ℝ) * ‖SN‖ := by
            rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hsum_psi1_le : ∀ K : ℕ, 2 ^ 72 ≤ K →
        2 ^ ((r + 8) / 10) / 6 ≤ K → K ≤ 15 * 2 ^ ((r + 8) / 10) →
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
          ‖∑ n ∈ Finset.Icc 1 K,
            χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤
        (61 / 100000 : ℝ) * (K : ℝ) := by
      intro K hK72 hKlo hKhi
      have hK1 : 1 ≤ K := by
        have : 1 ≤ 2 ^ 72 := by decide
        omega
      have hsplit_prim :
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
            ‖∑ n ∈ Finset.Icc 1 K,
              χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
            (‖∑ n ∈ Finset.Icc 1 K,
              χ.primitiveCharacter n *
                ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ +
             2 * Real.log (K : ℝ)) := by
        refine Finset.sum_le_sum fun χ _ => ?_
        have hdiff := norm_psi1_sub_primitive_le hr hK1 χ
        have htri := norm_sub_norm_le
          (∑ n ∈ Finset.Icc 1 K,
            χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ))
          (∑ n ∈ Finset.Icc 1 K,
            χ.primitiveCharacter n *
              ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ))
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsplit_prim
      have hcard_compl :
          (({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).card : ℝ) ≤ 4 * (r : ℝ) := by
        have hle : ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).card ≤ (5 * r).totient := by
          calc
            ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).card
              ≤ (Finset.univ : Finset (DirichletCharacter ℂ (5 * r))).card :=
                Finset.card_le_univ _
            _ = (5 * r).totient := by
                rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
                  DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (5 * r)]
        have h4r : (5 * r).totient ≤ 4 * r := by rw [hphi]; omega
        exact_mod_cast le_trans hle h4r
      have hlog_nonneg : 0 ≤ 2 * Real.log (K : ℝ) := by
        have : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast hK1)
        linarith
      have herr_total :
          (({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).card : ℝ) * (2 * Real.log (K : ℝ)) ≤
            (1 / 100000 : ℝ) * (K : ℝ) := by
        calc
          (({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).card : ℝ) * (2 * Real.log (K : ℝ))
            ≤ (4 * (r : ℝ)) * (2 * Real.log (K : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_compl hlog_nonneg
          _ = 8 * (r : ℝ) * Real.log (K : ℝ) := by ring
          _ ≤ (1 / 100000 : ℝ) * (K : ℝ) := imprimitive_error_le hr750 hKlo hKhi
      have hsplit_rhs :
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
            ‖∑ n ∈ Finset.Icc 1 K,
              χ.primitiveCharacter n *
                ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ =
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => χ.conductor = 5),
            ‖∑ n ∈ Finset.Icc 1 K,
              χ.primitiveCharacter n *
                ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ +
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => ¬ χ.conductor = 5),
            ‖∑ n ∈ Finset.Icc 1 K,
              χ.primitiveCharacter n *
                ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hsum5 :
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => χ.conductor = 5),
            ‖∑ n ∈ Finset.Icc 1 K,
              χ.primitiveCharacter n *
                ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤
          (4 / 20000 : ℝ) * (K : ℝ) := by
        have hle_each :
            ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => χ.conductor = 5),
              ‖∑ n ∈ Finset.Icc 1 K,
                χ.primitiveCharacter n *
                  ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤
            ∑ _χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => χ.conductor = 5),
              ((1 / 20000 : ℝ) * (K : ℝ)) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hcond5 : χ.conductor = 5 := (Finset.mem_filter.mp hχ).2
          refine norm_psi1_of_conductor_eq hcond5 χ.primitiveCharacter
            χ.primitiveCharacter_isPrimitive K ((1 / 20000 : ℝ) * (K : ℝ)) fun ψ hprim => ?_
          have hψ_ne1 : ψ ≠ 1 := by
            intro h1
            have : ψ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one (R := ℂ) (n := 5)
            have : (5 : ℕ) = 1 := hprim.symm.trans this
            omega
          exact h3 ψ hψ_ne1 K hK72
        rw [Finset.sum_const, nsmul_eq_mul] at hle_each
        have hc5_le :
            ((({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter
              (fun χ => χ.conductor = 5)).card : ℝ) ≤ 4 := by
          have hc5_nat :
              (({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter
                (fun χ => χ.conductor = 5)).card ≤ 4 :=
            le_trans
              (Finset.card_le_card fun χ hχ =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ χ, (Finset.mem_filter.mp hχ).2⟩)
              (card_conductor_eq_five_le hr)
          exact_mod_cast hc5_nat
        have hK_nonneg : (0 : ℝ) ≤ (1 / 20000 : ℝ) * (K : ℝ) := by positivity
        calc
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => χ.conductor = 5),
              ‖∑ n ∈ Finset.Icc 1 K,
                χ.primitiveCharacter n *
                  ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖
            ≤ ((({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter
                (fun χ => χ.conductor = 5)).card : ℝ) * ((1 / 20000 : ℝ) * (K : ℝ)) := hle_each
          _ ≤ 4 * ((1 / 20000 : ℝ) * (K : ℝ)) := mul_le_mul_of_nonneg_right hc5_le hK_nonneg
          _ = (4 / 20000 : ℝ) * (K : ℝ) := by ring
      have hsum_big :
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => ¬ χ.conductor = 5),
            ‖∑ n ∈ Finset.Icc 1 K,
              χ.primitiveCharacter n *
                ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤
          (4 / 10000 : ℝ) * (K : ℝ) := by
        have hle_each :
            ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => ¬ χ.conductor = 5),
              ‖∑ n ∈ Finset.Icc 1 K,
                χ.primitiveCharacter n *
                  ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖ ≤
            ∑ _χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => ¬ χ.conductor = 5),
              ((1 / (10000 * (r : ℝ))) * (K : ℝ)) := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hmem := Finset.mem_filter.mp hχ
          have hχ_ne1 : χ ≠ 1 := by
            have := Finset.mem_compl.mp hmem.1
            simpa using this
          have hnot5 : χ.conductor ≠ 5 := hmem.2
          have hcases := conductor_cases_five_mul hr χ hχ_ne1
          rcases hcases with h5 | hr_eq | h5r_eq
          · exact absurd h5 hnot5
          · exact norm_psi1_of_conductor_eq hr_eq χ.primitiveCharacter
              χ.primitiveCharacter_isPrimitive K ((1 / (10000 * (r : ℝ))) * (K : ℝ))
              (fun ψ hprim => h4 r hr750 hr hr30 r (Or.inl rfl) ψ hprim K hKlo hKhi)
          · exact norm_psi1_of_conductor_eq h5r_eq χ.primitiveCharacter
              χ.primitiveCharacter_isPrimitive K ((1 / (10000 * (r : ℝ))) * (K : ℝ))
              (fun ψ hprim => h4 r hr750 hr hr30 (5 * r) (Or.inr rfl) ψ hprim K hKlo hKhi)
        rw [Finset.sum_const, nsmul_eq_mul] at hle_each
        have hcard_le :
            ((({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter
              (fun χ => ¬ χ.conductor = 5)).card : ℝ) ≤ 4 * (r : ℝ) := by
          have hsub :
              (({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter
                (fun χ => ¬ χ.conductor = 5)).card ≤
              ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          exact le_trans (by exact_mod_cast hsub) hcard_compl
        have hterm_nonneg : 0 ≤ (1 / (10000 * (r : ℝ))) * (K : ℝ) := by positivity
        have hr_ne : (r : ℝ) ≠ 0 := by positivity
        calc
          ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter (fun χ => ¬ χ.conductor = 5),
              ‖∑ n ∈ Finset.Icc 1 K,
                χ.primitiveCharacter n *
                  ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / K) : ℝ) : ℂ)‖
            ≤ ((({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))).filter
                (fun χ => ¬ χ.conductor = 5)).card : ℝ) * ((1 / (10000 * (r : ℝ))) * (K : ℝ)) :=
              hle_each
          _ ≤ (4 * (r : ℝ)) * ((1 / (10000 * (r : ℝ))) * (K : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard_le hterm_nonneg
          _ = (4 / 10000 : ℝ) * (K : ℝ) := by field_simp
      linarith
    have hSM := hsum_psi1_le M hM72 hMlo hMhi
    have hSN := hsum_psi1_le N hN72 hNlo (by omega)
    have hshort : ∑ n ∈ Finset.Icc (N + 1) M, ArithmeticFunction.vonMangoldt n ≤ (8 / 100 : ℝ) * N :=
      h2 N hN72
    have hN_le_31H : (N : ℝ) ≤ 31 * (H : ℝ) := by
      have h1 : N < 30 * H + 30 := by dsimp [H]; omega
      have h2' : N ≤ 31 * H := by omega
      exact_mod_cast h2'
    have hM_le_32H : (M : ℝ) ≤ 32 * (H : ℝ) := by
      have : M ≤ 32 * H := by dsimp [M]; omega
      exact_mod_cast this
    have hM_le_N : (M : ℝ) ≤ (31 / 30 : ℝ) * (N : ℝ) := by
      have : 30 * M ≤ 31 * N := by dsimp [M, H]; omega
      have : (30 : ℝ) * (M : ℝ) ≤ (31 : ℝ) * (N : ℝ) := by exact_mod_cast this
      linarith
    have hsq : (M : ℝ) * (M : ℝ) + (N : ℝ) * (N : ℝ) ≤ 65 * (H : ℝ) * (N : ℝ) := by
      have hM2 : (M : ℝ) * (M : ℝ) ≤ (32 * (H : ℝ)) * ((31 / 30 : ℝ) * (N : ℝ)) :=
        mul_le_mul hM_le_32H hM_le_N (by positivity) (by positivity)
      have hN2 : (N : ℝ) * (N : ℝ) ≤ (31 * (H : ℝ)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hN_le_31H (by positivity)
      have hHN_nonneg : 0 ≤ (H : ℝ) * (N : ℝ) := by positivity
      nlinarith
    have hHmul :
        (H : ℝ) * (∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
          χ (c : ZMod (5 * r))⁻¹ *
            ∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)).re ≤
        (H : ℝ) * ((13 / 100 : ℝ) * (N : ℝ)) := by
      have h1' : (H : ℝ) * ∑ n ∈ Finset.Icc (N + 1) M, ArithmeticFunction.vonMangoldt n ≤
          (H : ℝ) * ((8 / 100 : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hshort hH_pos.le
      have h2' : (M : ℝ) * ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
            ‖∑ n ∈ Finset.Icc 1 M,
              χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)‖ ≤
          (61 / 100000 : ℝ) * ((M : ℝ) * (M : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hSM (Nat.cast_nonneg M)
        linarith
      have h3' : (N : ℝ) * ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ (5 * r))),
            ‖∑ n ∈ Finset.Icc 1 N,
              χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / N) : ℝ) : ℂ)‖ ≤
          (61 / 100000 : ℝ) * ((N : ℝ) * (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hSN (Nat.cast_nonneg N)
        linarith
      have hHN_nonneg : 0 ≤ (H : ℝ) * (N : ℝ) := by positivity
      linarith
    refine le_of_eq_of_le ?_ (le_of_mul_le_mul_left hHmul hH_pos)
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext χ
    simp

end OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1
