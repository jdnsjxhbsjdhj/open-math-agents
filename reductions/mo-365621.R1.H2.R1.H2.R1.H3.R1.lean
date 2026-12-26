import OMAReductions.R_mo_365621_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Primitive-character and Quasi-GRH reduction for mo-365621.R1.H2.R1.H2.R1.H3.

We reduce the uniform power-saving Chebyshev error in arithmetic progressions
  |psi(x; q, r) - x / phi(q)| <= C * N^(3/4)
for 1 <= q <= floor(N^(1/16)), gcd(r, q) = 1, and 1 <= x <= N to three
standard analytic number theory hypotheses:
  H1: Quasi-GRH on Re(s) > 5/8 implies a uniform logarithmic vertical-strip bound
      on -L'(s, chi) / L(s, chi) (minus (s - 1)^(-1) at conductor 1) on Re(s) >= 21/32.
  H2: Smoothed Perron contour shift from Quasi-GRH and the vertical-strip log-derivative
      bound to a uniform power-saving Chebyshev bound for primitive Dirichlet characters.
  H3: Quasi-GRH on Re(s) > 5/8 for all primitive Dirichlet L-functions (including zeta).

Inside this reduction we prove:
  1. Exact Dirichlet-character orthogonality for psi(x; q, r).
  2. Reduction from arbitrary characters mod q to primitive characters of conductor d | q
     with the prime-power stripping bound <= q * log x.
  3. Cutoff and exponent arithmetic combining the character bounds into N^(3/4).
-/

namespace OMA.R_mo_365621_R1_H2_R1_H2_R1_H3_R1

open scoped BigOperators

/-- Hypothesis 1: Quasi-GRH on Re(s) > 5/8 implies a uniform logarithmic bound on the
negative logarithmic derivative of primitive Dirichlet L-functions on Re(s) >= 21/32. -/
def H1 : Prop :=
  (∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    ∀ s : ℂ, (5 : ℝ) / 8 < s.re → s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, (21 : ℝ) / 32 ≤ s.re → s ≠ 1 →
        ‖-(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) -
          (if d = 1 then (s - 1)⁻¹ else 0)‖ ≤
        C * Real.log ((d : ℝ) * (|s.im| + 2) + 2)

/-- Hypothesis 2: Smoothed Perron contour shift from Quasi-GRH and the vertical-strip
log-derivative bound to a uniform power-saving Chebyshev bound for primitive characters. -/
def H2 : Prop :=
  (∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    ∀ s : ℂ, (5 : ℝ) / 8 < s.re → s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0) →
  (∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, (21 : ℝ) / 32 ≤ s.re → s ≠ 1 →
        ‖-(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) -
          (if d = 1 then (s - 1)⁻¹ else 0)‖ ≤
        C₁ * Real.log ((d : ℝ) * (|s.im| + 2) + 2)) →
  ∃ C₂ : ℝ, 0 < C₂ ∧
    ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ x : ℕ, 2 ≤ x →
        ‖(∑ m ∈ Finset.Icc 1 x, χ (m : ZMod d) * (ArithmeticFunction.vonMangoldt m : ℂ)) -
          (if d = 1 then (x : ℂ) else 0)‖ ≤
        C₂ * (d : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16)

/-- Hypothesis 3: Quasi-GRH on Re(s) > 5/8 for all primitive Dirichlet L-functions. -/
def H3 : Prop :=
  ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
    ∀ s : ℂ, (5 : ℝ) / 8 < s.re → s ≠ 1 → DirichletCharacter.LFunction χ s ≠ 0

section Helpers

private def arcCutoff (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.sqrt (Nat.sqrt (Nat.sqrt N)))

private lemma arcCutoff_pow16_le (N : ℕ) : arcCutoff N ^ 16 ≤ N := by
  unfold arcCutoff
  set a1 := Nat.sqrt N
  set a2 := Nat.sqrt a1
  set a3 := Nat.sqrt a2
  set a4 := Nat.sqrt a3
  have h4 : a4 ^ 2 ≤ a3 := by simpa [sq] using Nat.sqrt_le a3
  have h3 : a3 ^ 2 ≤ a2 := by simpa [sq] using Nat.sqrt_le a2
  have h2 : a2 ^ 2 ≤ a1 := by simpa [sq] using Nat.sqrt_le a1
  have h1 : a1 ^ 2 ≤ N := by simpa [sq] using Nat.sqrt_le N
  have h43 : a4 ^ 4 ≤ a2 := by
    calc a4 ^ 4 = (a4 ^ 2) ^ 2 := by ring
      _ ≤ a3 ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ a2 := h3
  have h42 : a4 ^ 8 ≤ a1 := by
    calc a4 ^ 8 = (a4 ^ 4) ^ 2 := by ring
      _ ≤ a2 ^ 2 := Nat.pow_le_pow_left h43 2
      _ ≤ a1 := h2
  calc a4 ^ 16 = (a4 ^ 8) ^ 2 := by ring
    _ ≤ a1 ^ 2 := Nat.pow_le_pow_left h42 2
    _ ≤ N := h1

private lemma arcCutoff_le_rpow (N : ℕ) :
    (arcCutoff N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) := by
  have hpow : ((arcCutoff N : ℝ) ^ (16 : ℕ)) ≤ (N : ℝ) := by
    exact_mod_cast arcCutoff_pow16_le N
  have hnonneg : (0 : ℝ) ≤ (arcCutoff N : ℝ) := by positivity
  calc (arcCutoff N : ℝ)
      = ((arcCutoff N : ℝ) ^ (16 : ℕ)) ^ ((1 : ℝ) / 16) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
        norm_num
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)

private lemma minFac_eq_of_eq_prime_pow {m p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hm : p ^ k = m) :
    m.minFac = p := by
  subst hm
  have hne : p ^ k ≠ 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    have : 2 ≤ p ^ k := le_trans hp2 (Nat.le_self_pow hk.ne' p)
    omega
  have hmin_prime : (p ^ k).minFac.Prime := Nat.minFac_prime hne
  have hmin_dvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
  have hmin_dvd_p : (p ^ k).minFac ∣ p := hmin_prime.dvd_of_dvd_pow hmin_dvd
  exact (hp.eq_one_or_self_of_dvd _ hmin_dvd_p).resolve_left hmin_prime.ne_one

private lemma sum_vonMangoldt_not_coprime_le {q x : ℕ} (hq : 1 ≤ q) (hx : 1 ≤ x) :
    ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
        ArithmeticFunction.vonMangoldt m ≤
      (q : ℝ) * Real.log (x : ℝ) := by
  set S := (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q ∧ IsPrimePow m)
  have hS_eq :
      ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
          ArithmeticFunction.vonMangoldt m =
        ∑ m ∈ S, ArithmeticFunction.vonMangoldt m := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro m hm
      simp only [S, Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.1⟩
    · intro m hm hnotS
      simp only [S, Finset.mem_filter] at hm hnotS
      have hnotpp : ¬ IsPrimePow m := fun hpp => hnotS ⟨hm.1, hm.2, hpp⟩
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnotpp
  rw [hS_eq]
  have hmaps : ∀ m ∈ S, m.minFac ∈ q.primeFactors := by
    intro m hm
    simp only [S, Finset.mem_filter] at hm
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff m).mp hm.2.2
    have hmin : m.minFac = p := minFac_eq_of_eq_prime_pow hp hk hpk
    rw [hmin, Nat.mem_primeFactors]
    refine ⟨hp, ?_, by omega⟩
    by_contra hndvd
    have hcop_p : Nat.Coprime p q := hp.coprime_iff_not_dvd.mpr hndvd
    have hcop_m : Nat.Coprime m q := hpk ▸ hcop_p.pow_left k
    exact hm.2.1 hcop_m
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ p ∈ q.primeFactors,
      ∑ m ∈ S.filter (fun m => m.minFac = p), ArithmeticFunction.vonMangoldt m ≤
        Real.log (x : ℝ) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hsub : S.filter (fun m => m.minFac = p) ⊆
        (Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k) := by
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨r, k, hr, hk, hrk⟩ := (isPrimePow_nat_iff m).mp hm.1.2.2
      have hmin : m.minFac = r := minFac_eq_of_eq_prime_pow hr hk hrk
      have hrp : r = p := hmin.symm.trans hm.2
      subst hrp
      refine Finset.mem_image.mpr ⟨k, ?_, hrk⟩
      rw [Finset.mem_Icc]
      refine ⟨hk, Nat.le_log_of_pow_le hp.one_lt (hrk.le.trans hm.1.1.2)⟩
    have hcard : (S.filter (fun m => m.minFac = p)).card ≤ Nat.log p x := by
      calc (S.filter (fun m => m.minFac = p)).card
          ≤ ((Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (Nat.log p x)).card := Finset.card_image_le
        _ = Nat.log p x := by rw [Nat.card_Icc]; omega
    have hterm : ∀ m ∈ S.filter (fun m => m.minFac = p),
        ArithmeticFunction.vonMangoldt m = Real.log (p : ℝ) := by
      intro m hm
      simp only [S, Finset.mem_filter] at hm
      rw [ArithmeticFunction.vonMangoldt_apply, if_pos hm.1.2.2, hm.2]
    calc ∑ m ∈ S.filter (fun m => m.minFac = p), ArithmeticFunction.vonMangoldt m
        = ∑ _m ∈ S.filter (fun m => m.minFac = p), Real.log (p : ℝ) :=
          Finset.sum_congr rfl hterm
      _ = ((S.filter (fun m => m.minFac = p)).card : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.log p x : ℝ) * Real.log (p : ℝ) := by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg hp1)
      _ = Real.log ((p : ℝ) ^ Nat.log p x) := by
          rw [Real.log_pow]
      _ ≤ Real.log (x : ℝ) := by
          have hpow_le : (p : ℝ) ^ Nat.log p x ≤ (x : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self p (by omega : x ≠ 0)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
          exact Real.log_le_log (pow_pos hp_pos _) hpow_le
  have hcard_pf : q.primeFactors.card ≤ q := by
    have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
      intro p hp
      rw [Finset.mem_Icc]
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hdvd := Nat.dvd_of_mem_primeFactors hp
      exact ⟨hpr.one_lt.le, Nat.le_of_dvd (by omega) hdvd⟩
    calc q.primeFactors.card ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub
      _ = q := by rw [Nat.card_Icc]; omega
  calc ∑ p ∈ q.primeFactors,
        ∑ m ∈ S.filter (fun m => m.minFac = p), ArithmeticFunction.vonMangoldt m
      ≤ ∑ _p ∈ q.primeFactors, Real.log (x : ℝ) := Finset.sum_le_sum hfiber
    _ = (q.primeFactors.card : ℝ) * Real.log (x : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * Real.log (x : ℝ) := by
        have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_pf) (Real.log_nonneg hx1)

private lemma psi_ap_eq_char_sum {q r x : ℕ} [NeZero q] (hr : r < q) (hcop : Nat.Coprime r q) :
    ((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
        ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (r : ZMod q)⁻¹ *
            ∑ m ∈ Finset.Icc 1 x, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) := by
  have ha : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
  have hfilter :
      ((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
          ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 x,
          (ArithmeticFunction.vonMangoldt.residueClass (r : ZMod q) m : ℂ) := by
    rw [Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold ArithmeticFunction.vonMangoldt.residueClass
    have hiff : m % q = r ↔ (m : ZMod q) = (r : ZMod q) := by
      constructor
      · intro h
        apply ZMod.val_injective q
        rw [ZMod.val_natCast, ZMod.val_natCast, h, Nat.mod_eq_of_lt hr]
      · intro h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr] at hv
        exact hv
    by_cases h : m % q = r
    · have hmem : m ∈ {n : ℕ | (n : ZMod q) = (r : ZMod q)} := hiff.mp h
      rw [if_pos h, Set.indicator_of_mem hmem]
    · have hnotmem : m ∉ {n : ℕ | (n : ZMod q) = (r : ZMod q)} := mt hiff.mpr h
      rw [if_neg h, Set.indicator_of_notMem hnotmem, Complex.ofReal_zero]
  rw [hfilter]
  have hpoint : ∀ m ∈ Finset.Icc 1 x,
      (ArithmeticFunction.vonMangoldt.residueClass (r : ZMod q) m : ℂ) =
        (q.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            χ (r : ZMod q)⁻¹ * (χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) := by
    intro m _
    rw [ArithmeticFunction.vonMangoldt.residueClass_apply ha m]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => by ring
  rw [Finset.sum_congr rfl hpoint, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Finset.mul_sum]

private lemma psi_char_sub_primitive_le {q x : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hx : 1 ≤ x) :
    ‖(∑ m ∈ Finset.Icc 1 x, χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) -
      (∑ m ∈ Finset.Icc 1 x,
        χ.primitiveCharacter (m : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt m : ℂ))‖ ≤
      (q : ℝ) * Real.log (x : ℝ) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ m ∈ Finset.Icc 1 x,
          (χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) -
            χ.primitiveCharacter (m : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt m : ℂ))‖
      ≤ ∑ m ∈ Finset.Icc 1 x,
          ‖χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) -
            χ.primitiveCharacter (m : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt m : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
          ArithmeticFunction.vonMangoldt m := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun m _ => ?_
        have hfac : χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ) -
            χ.primitiveCharacter (m : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt m : ℂ) =
            (χ (m : ZMod q) - χ.primitiveCharacter (m : ZMod χ.conductor)) *
              (ArithmeticFunction.vonMangoldt m : ℂ) := by ring
        rw [hfac, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        by_cases hcop : Nat.Coprime m q
        · rw [if_neg (not_not.mpr hcop)]
          have hcopZ : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
          have heq : χ.primitiveCharacter (m : ZMod χ.conductor) = χ (m : ZMod q) := by
            simpa using DirichletCharacter.primitiveCharacter_apply_of_isCoprime χ hcopZ
          rw [heq, sub_self, norm_zero, zero_mul]
        · rw [if_pos hcop]
          have hnotcopZ : ¬ IsCoprime (m : ℤ) (q : ℤ) :=
            fun hc => hcop (Nat.isCoprime_iff_coprime.mp hc)
          have hzero : χ (m : ZMod q) = 0 := by
            by_contra hne
            have hneZ : χ ((m : ℤ) : ZMod q) ≠ 0 := by simpa using hne
            exact hnotcopZ ((DirichletCharacter.apply_ne_zero_iff χ (m : ℤ)).mp hneZ)
          rw [hzero, zero_sub, norm_neg]
          have hle1 : ‖χ.primitiveCharacter (m : ZMod χ.conductor)‖ ≤ 1 :=
            DirichletCharacter.norm_le_one _ _
          simpa using mul_le_mul_of_nonneg_right hle1 ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ (q : ℝ) * Real.log (x : ℝ) := sum_vonMangoldt_not_coprime_le hq hx

private lemma main_term_eq_char_sum {q r x : ℕ} [NeZero q] (hcop : Nat.Coprime r q) :
    (((x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ *
        ∑ χ : DirichletCharacter ℂ q,
          χ (r : ZMod q)⁻¹ * (if χ.conductor = 1 then (x : ℂ) else 0) := by
  have ha : IsUnit (r : ZMod q) := (ZMod.isUnit_iff_coprime r q).mpr hcop
  have hsum :
      ∑ χ : DirichletCharacter ℂ q,
          χ (r : ZMod q)⁻¹ * (if χ.conductor = 1 then (x : ℂ) else 0) = (x : ℂ) := by
    have hcongr : ∀ χ : DirichletCharacter ℂ q,
        χ (r : ZMod q)⁻¹ * (if χ.conductor = 1 then (x : ℂ) else 0) =
          if χ = 1 then (x : ℂ) else 0 := by
      intro χ
      by_cases h1 : χ = 1
      · subst h1
        rw [if_pos rfl, if_pos DirichletCharacter.conductor_one]
        have hinv : (r : ZMod q)⁻¹ * (r : ZMod q) = 1 :=
          (ZMod.inv_mul_eq_one_of_isUnit ha (r : ZMod q)).mpr rfl
        have hu : IsUnit (r : ZMod q)⁻¹ :=
          ⟨⟨(r : ZMod q)⁻¹, (r : ZMod q), hinv, by rw [mul_comm]; exact hinv⟩, rfl⟩
        rw [MulChar.one_apply hu, one_mul]
      · have hne1 : χ.conductor ≠ 1 :=
          mt (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h1
        rw [if_neg h1, if_neg hne1, mul_zero]
    simp_rw [hcongr]
    simp
  rw [hsum, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_inv_mul]

private lemma card_dirichletCharacter_eq_totient (q : ℕ) [NeZero q] :
    Fintype.card (DirichletCharacter ℂ q) = q.totient := by
  rw [← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_365621_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨C₂, hC₂pos, hpsi⟩ := h2 h3 (h1 h3)
  refine ⟨16 + C₂ + 1, ?_⟩
  intro N hN q hq r hr x hx
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hq hr hx
  have hq1 : 1 ≤ q := hq.1
  have : NeZero q := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hx1 : 1 ≤ x := hx.1
  have hq_rpow : (q : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
    le_trans (by exact_mod_cast hq.2) (arcCutoff_le_rpow N)
  have hqlog_bound : (q : ℝ) * Real.log (x : ℝ) ≤ 16 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hlogx : Real.log (x : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hx.2)
    have hlogN : Real.log (N : ℝ) ≤ 16 * (N : ℝ) ^ ((1 : ℝ) / 16) := by
      have h16 : Real.log ((N : ℝ) ^ ((1 : ℝ) / 16)) ≤ (N : ℝ) ^ ((1 : ℝ) / 16) :=
        le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
      rw [Real.log_rpow hNpos] at h16
      linarith
    calc (q : ℝ) * Real.log (x : ℝ)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 16) * (16 * (N : ℝ) ^ ((1 : ℝ) / 16)) :=
          mul_le_mul hq_rpow (hlogx.trans hlogN)
            (Real.log_nonneg (by exact_mod_cast hx1)) (by positivity)
      _ = 16 * ((N : ℝ) ^ ((1 : ℝ) / 16) * (N : ℝ) ^ ((1 : ℝ) / 16)) := by ring
      _ = 16 * (N : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_add hNpos]
          norm_num
      _ ≤ 16 * (N : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))
            (by norm_num)
  have hdiff_eq :
      ((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
          ArithmeticFunction.vonMangoldt m - (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) =
        (q.totient : ℂ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            χ (r : ZMod q)⁻¹ *
              (((∑ m ∈ Finset.Icc 1 x,
                    χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) -
                (∑ m ∈ Finset.Icc 1 x,
                    χ.primitiveCharacter (m : ZMod χ.conductor) *
                      (ArithmeticFunction.vonMangoldt m : ℂ))) +
               ((∑ m ∈ Finset.Icc 1 x,
                    χ.primitiveCharacter (m : ZMod χ.conductor) *
                      (ArithmeticFunction.vonMangoldt m : ℂ)) -
                (if χ.conductor = 1 then (x : ℂ) else 0))) := by
    rw [Complex.ofReal_sub, psi_ap_eq_char_sum hr.1 hr.2, main_term_eq_char_sum hr.2,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun χ _ => by ring
  have hterm_bound : ∀ χ : DirichletCharacter ℂ q,
      ‖χ (r : ZMod q)⁻¹ *
          (((∑ m ∈ Finset.Icc 1 x,
                χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) -
            (∑ m ∈ Finset.Icc 1 x,
                χ.primitiveCharacter (m : ZMod χ.conductor) *
                  (ArithmeticFunction.vonMangoldt m : ℂ))) +
           ((∑ m ∈ Finset.Icc 1 x,
                χ.primitiveCharacter (m : ZMod χ.conductor) *
                  (ArithmeticFunction.vonMangoldt m : ℂ)) -
            (if χ.conductor = 1 then (x : ℂ) else 0)))‖ ≤
        (16 + C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    intro χ
    have hnorm_chi : ‖χ (r : ZMod q)⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have hpart1 :
        ‖(∑ m ∈ Finset.Icc 1 x,
              χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) -
          (∑ m ∈ Finset.Icc 1 x,
              χ.primitiveCharacter (m : ZMod χ.conductor) *
                (ArithmeticFunction.vonMangoldt m : ℂ))‖ ≤
          16 * (N : ℝ) ^ ((3 : ℝ) / 4) :=
      (psi_char_sub_primitive_le χ hx1).trans hqlog_bound
    have hpart2 :
        ‖(∑ m ∈ Finset.Icc 1 x,
              χ.primitiveCharacter (m : ZMod χ.conductor) *
                (ArithmeticFunction.vonMangoldt m : ℂ)) -
          (if χ.conductor = 1 then (x : ℂ) else 0)‖ ≤
          (C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      by_cases hx2 : 2 ≤ x
      · have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
        have hprim := hpsi χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive x hx2
        have hd_le_q : (χ.conductor : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (by omega) χ.conductor_dvd_level
        have hd_rpow : (χ.conductor : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((1 : ℝ) / 32) := by
          calc (χ.conductor : ℝ) ^ ((1 : ℝ) / 2)
              ≤ ((N : ℝ) ^ ((1 : ℝ) / 16)) ^ ((1 : ℝ) / 2) :=
                Real.rpow_le_rpow (by positivity) (hd_le_q.trans hq_rpow) (by norm_num)
            _ = (N : ℝ) ^ ((1 : ℝ) / 32) := by
                rw [← Real.rpow_mul (le_of_lt hNpos)]
                norm_num
        have hx_rpow : (x : ℝ) ^ ((11 : ℝ) / 16) ≤ (N : ℝ) ^ ((11 : ℝ) / 16) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx.2) (by norm_num)
        have hprod : (χ.conductor : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) ≤
            (N : ℝ) ^ ((3 : ℝ) / 4) := by
          calc (χ.conductor : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16)
              ≤ (N : ℝ) ^ ((1 : ℝ) / 32) * (N : ℝ) ^ ((11 : ℝ) / 16) :=
                mul_le_mul hd_rpow hx_rpow (by positivity) (by positivity)
            _ = (N : ℝ) ^ ((23 : ℝ) / 32) := by
                rw [← Real.rpow_add hNpos]
                norm_num
            _ ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
                Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        have hC2_le : C₂ * (χ.conductor : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((11 : ℝ) / 16) ≤
            C₂ * (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hprod (le_of_lt hC₂pos)
        have hN34_nn : (0 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by positivity
        linarith
      · have hx_eq : x = 1 := by omega
        subst hx_eq
        have hsum0 :
            ∑ m ∈ Finset.Icc (1 : ℕ) 1,
              χ.primitiveCharacter (m : ZMod χ.conductor) *
                (ArithmeticFunction.vonMangoldt m : ℂ) = 0 := by
          simp [ArithmeticFunction.vonMangoldt_apply_one]
        rw [hsum0, zero_sub, norm_neg]
        have h1_le_N34 : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
          Real.one_le_rpow hN1 (by norm_num)
        calc ‖if χ.conductor = 1 then ((1 : ℕ) : ℂ) else 0‖
            ≤ 1 := by split_ifs <;> simp
          _ ≤ (C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4) := by nlinarith
    calc ‖χ (r : ZMod q)⁻¹ * _‖
        = ‖χ (r : ZMod q)⁻¹‖ * ‖_‖ := norm_mul _ _
      _ ≤ 1 * (16 * (N : ℝ) ^ ((3 : ℝ) / 4) + (C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4)) := by
          have htri := norm_add_le
            ((∑ m ∈ Finset.Icc 1 x,
                χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) -
              (∑ m ∈ Finset.Icc 1 x,
                χ.primitiveCharacter (m : ZMod χ.conductor) *
                  (ArithmeticFunction.vonMangoldt m : ℂ)))
            ((∑ m ∈ Finset.Icc 1 x,
                χ.primitiveCharacter (m : ZMod χ.conductor) *
                  (ArithmeticFunction.vonMangoldt m : ℂ)) -
              (if χ.conductor = 1 then (x : ℂ) else 0))
          exact mul_le_mul hnorm_chi (htri.trans (add_le_add hpart1 hpart2))
            (norm_nonneg _) zero_le_one
      _ = (16 + C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4) := by ring
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
  have hnorm_lhs :
      |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
          ArithmeticFunction.vonMangoldt m - (x : ℝ) / (q.totient : ℝ)| =
        ‖((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
            ArithmeticFunction.vonMangoldt m - (x : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hdiff_eq, norm_mul, norm_inv, Complex.norm_natCast]
  calc (q.totient : ℝ)⁻¹ * ‖∑ χ : DirichletCharacter ℂ q, _‖
      ≤ (q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ q,
            ‖χ (r : ZMod q)⁻¹ * _‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (q.totient : ℝ)⁻¹ *
          ∑ _χ : DirichletCharacter ℂ q, ((16 + C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ => hterm_bound χ) (by positivity)
    _ = (q.totient : ℝ)⁻¹ *
          ((Fintype.card (DirichletCharacter ℂ q) : ℝ) *
            ((16 + C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (q.totient : ℝ)⁻¹ *
          ((q.totient : ℝ) * ((16 + C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4))) := by
        rw [card_dirichletCharacter_eq_totient q]
    _ = (16 + C₂ + 1) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
        field_simp [hphi_pos.ne']

end OMA.R_mo_365621_R1_H2_R1_H2_R1_H3_R1
