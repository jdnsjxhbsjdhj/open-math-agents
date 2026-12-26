import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1.R1.H3.R1
-- of step Erdos5.erdos_5.variants.merikoski_bounded_gaps.R1.H1.R1.H1.R1.H1.R1.H3
-- Credit: @bigdegenenergy

/-!
Splits the Landau-Page-Siegel real zero-free region (`H3`) into two classical theorems:

- `H1`: Effective Landau-Page real zero-free region: at most one conductor `d₀ ≤ Q`
  carries a real primitive Dirichlet character with a real zero in `(1 - c / log (2 * Q), 1)`.
- `H2`: Siegel's lower bound `C * d ^ (-ε) ≤ 1 - β` for real zeros `β ∈ (7 / 8, 1)` of
  primitive quadratic Dirichlet characters of conductor `d`.

The theorem `main` proves that any primitive quadratic character of conductor `d₀` satisfies
`d₀ ∣ 4 * ∏ p ∈ d₀.primeFactors, p`, combines Chebyshev's bound `θ(y) ≤ log 4 * y` with `H2`
(at `ε = 1 / 3`) to show that an exceptional conductor `d₀` must have a prime factor
`p₀ ≥ log (log X)` for large `X`, and concludes `H3`.
-/

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H3_R1

open Filter Real Finset
open scoped BigOperators Classical

/-- Effective Landau-Page real zero-free region: at most one conductor `d₀ ≤ Q` carries
a real primitive character with a real zero in `(1 - c / log (2 * Q), 1)`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℕ, 2 ≤ Q →
      ∃ d₀ : ℕ,
        (d₀ = 1 ∨ (2 ≤ d₀ ∧ d₀ ≤ Q ∧
          ∃ (_ : NeZero d₀) (χ₀ : DirichletCharacter ℂ d₀),
            χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
            ∃ β₀ : ℝ, 1 - c / Real.log (2 * (Q : ℝ)) < β₀ ∧ β₀ < 1 ∧
              DirichletCharacter.LFunction χ₀ (β₀ : ℂ) = 0)) ∧
        ∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ Q → (d₀ = 1 ∨ q ≠ d₀) →
          ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → χ ≠ 1 →
            ∀ β : ℝ, 1 - c / Real.log (2 * (Q : ℝ)) < β → β < 1 →
              DirichletCharacter.LFunction χ (β : ℂ) ≠ 0

/-- Siegel's lower bound for real zeros of primitive quadratic Dirichlet L-functions. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 2 ≤ d →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 →
        ∀ β : ℝ, (7 / 8 : ℝ) < β → β < 1 → DirichletCharacter.LFunction χ (β : ℂ) = 0 →
          C * (d : ℝ) ^ (-ε) ≤ 1 - β

section Helpers

private lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] {y : R} (hy : y ^ 2 = 0) :
    ∀ n : ℕ, (1 + y) ^ n = 1 + (n : R) * y := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have : (1 + (n : R) * y) * (1 + y) = 1 + ((n : R) + 1) * y + (n : R) * y ^ 2 := by ring
    rw [this, hy, mul_zero, add_zero, Nat.cast_succ]

private lemma zmod_eq_one_add_mul_of_ker {d m : ℕ} [NeZero d] (hm : m ∣ d)
    {x : (ZMod d)ˣ} (hx : x ∈ (ZMod.unitsMap hm).ker) :
    ∃ k : ℕ, (x : ZMod d) = 1 + (k : ZMod d) * (m : ZMod d) := by
  have h1 : ((x : ZMod d).val : ZMod m) = 1 := by
    have hker : ZMod.unitsMap hm x = 1 := MonoidHom.mem_ker.mp hx
    have hval := congrArg Units.val hker
    simpa [ZMod.unitsMap_val, ZMod.natCast_val] using hval
  have hmod : (x : ZMod d).val ≡ 1 [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using h1
  by_cases hv : (x : ZMod d).val = 0
  · have hm1 : m = 1 := by
      rw [Nat.ModEq, hv, Nat.zero_mod] at hmod
      exact Nat.dvd_one.mp (Nat.dvd_of_mod_eq_zero hmod.symm)
    subst hm1
    refine ⟨d - 1, ?_⟩
    have hxd : (x : ZMod d) = 0 := by rw [← ZMod.natCast_zmod_val (x : ZMod d), hv]; simp
    have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
    rw [hxd, Nat.cast_one, mul_one, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hd_pos]
    simp
  · have hm_dvd : m ∣ (x : ZMod d).val - 1 :=
      (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
    obtain ⟨k, hk⟩ := hm_dvd
    refine ⟨k, ?_⟩
    have hveq : (x : ZMod d).val = 1 + k * m := by
      have : k * m = m * k := mul_comm k m
      omega
    calc (x : ZMod d) = ((x : ZMod d).val : ZMod d) := (ZMod.natCast_zmod_val _).symm
      _ = ((1 + k * m : ℕ) : ZMod d) := by rw [hveq]
      _ = 1 + (k : ZMod d) * (m : ZMod d) := by push_cast; ring

private lemma not_odd_prime_sq_dvd_conductor {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ¬ p ^ 2 ∣ d := by
  intro hp2d
  obtain ⟨t, rfl⟩ := hp2d
  have hd_pos : 0 < p ^ 2 * t := Nat.pos_of_ne_zero (NeZero.ne _)
  have ht_pos : 0 < t := Nat.pos_of_mul_pos_left hd_pos
  set m : ℕ := p * t
  have hm_dvd : m ∣ p ^ 2 * t := ⟨p, by dsimp only [m]; ring⟩
  have hfact : χ.FactorsThrough m := by
    refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd).mpr fun x hx => ?_
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    obtain ⟨k, hk⟩ := zmod_eq_one_add_mul_of_ker hm_dvd hx
    set y : ZMod (p ^ 2 * t) := (k : ZMod (p ^ 2 * t)) * (m : ZMod (p ^ 2 * t))
    have hy2 : y ^ 2 = 0 := by
      dsimp only [y, m]
      have hcast : (((p ^ 2 * t : ℕ) : ZMod (p ^ 2 * t))) = 0 := ZMod.natCast_self _
      have hrw : ((k : ZMod (p ^ 2 * t)) * ((p * t : ℕ) : ZMod (p ^ 2 * t))) ^ 2 =
          ((k : ZMod (p ^ 2 * t)) ^ 2 * (t : ZMod (p ^ 2 * t))) *
            ((p ^ 2 * t : ℕ) : ZMod (p ^ 2 * t)) := by
        push_cast; ring
      rw [hrw, hcast, mul_zero]
    have hxp : (x : ZMod (p ^ 2 * t)) ^ p = 1 := by
      rw [hk, one_add_pow_of_sq_zero hy2 p]
      dsimp only [y, m]
      have hcast : (((p ^ 2 * t : ℕ) : ZMod (p ^ 2 * t))) = 0 := ZMod.natCast_self _
      have hrw : (p : ZMod (p ^ 2 * t)) * ((k : ZMod (p ^ 2 * t)) * ((p * t : ℕ) : ZMod (p ^ 2 * t))) =
          (k : ZMod (p ^ 2 * t)) * ((p ^ 2 * t : ℕ) : ZMod (p ^ 2 * t)) := by
        push_cast; ring
      rw [hrw, hcast, mul_zero, add_zero]
    have hχp : χ (x : ZMod (p ^ 2 * t)) ^ p = 1 := by
      rw [← map_pow, hxp, map_one]
    have hχ2 : χ (x : ZMod (p ^ 2 * t)) ^ 2 = 1 := by
      have h1 : (χ ^ 2) (x : ZMod (p ^ 2 * t)) = (1 : DirichletCharacter ℂ (p ^ 2 * t)) (x : ZMod (p ^ 2 * t)) := by
        rw [hsq]
      rw [MulChar.pow_apply_coe, MulChar.one_apply x.isUnit] at h1
      exact h1
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hp2
      · exact hodd
    have hp_eq : p = 2 * (p / 2) + 1 := by omega
    calc χ (x : ZMod (p ^ 2 * t))
        = (1 : ℂ) ^ (p / 2) * χ (x : ZMod (p ^ 2 * t)) := by simp
      _ = (χ (x : ZMod (p ^ 2 * t)) ^ 2) ^ (p / 2) * χ (x : ZMod (p ^ 2 * t)) := by rw [hχ2]
      _ = χ (x : ZMod (p ^ 2 * t)) ^ (2 * (p / 2) + 1) := by rw [← pow_mul, ← pow_succ]
      _ = χ (x : ZMod (p ^ 2 * t)) ^ p := by rw [← hp_eq]
      _ = 1 := hχp
  have hcond_le : χ.conductor ≤ m := Nat.sInf_le hfact
  have hcond_eq : χ.conductor = p ^ 2 * t := (DirichletCharacter.isPrimitive_def χ).mp hprim
  have hp_gt1 : 1 < p := hp.one_lt
  have hm_lt : m < p ^ 2 * t := by
    dsimp only [m]
    nlinarith
  omega

private lemma not_sixteen_dvd_conductor {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    ¬ 16 ∣ d := by
  intro h16
  obtain ⟨t, rfl⟩ := h16
  have hd_pos : 0 < 16 * t := Nat.pos_of_ne_zero (NeZero.ne _)
  have ht_pos : 0 < t := Nat.pos_of_mul_pos_left hd_pos
  set m : ℕ := 8 * t
  have hm_dvd : m ∣ 16 * t := ⟨2, by dsimp only [m]; ring⟩
  have hfact : χ.FactorsThrough m := by
    refine (DirichletCharacter.factorsThrough_iff_ker_unitsMap hm_dvd).mpr fun x hx => ?_
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    obtain ⟨k, hk⟩ := zmod_eq_one_add_mul_of_ker hm_dvd hx
    have hcast : (((16 * t : ℕ) : ZMod (16 * t))) = 0 := ZMod.natCast_self _
    rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hxeq : (x : ZMod (16 * t)) = 1 := by
        rw [hk, hr]
        dsimp only [m]
        have hrw : (((r + r : ℕ) : ZMod (16 * t)) * ((8 * t : ℕ) : ZMod (16 * t))) =
            (r : ZMod (16 * t)) * ((16 * t : ℕ) : ZMod (16 * t)) := by
          push_cast; ring
        rw [hrw, hcast, mul_zero, add_zero]
      rw [hxeq, map_one]
    · set u : ZMod (16 * t) := 1 + ((4 * t : ℕ) : ZMod (16 * t))
      have hu2 : u ^ 2 = (x : ZMod (16 * t)) := by
        rw [hk, hr]
        dsimp only [u, m]
        have hrw1 : (1 + ((4 * t : ℕ) : ZMod (16 * t))) ^ 2 -
            (1 + ((2 * r + 1 : ℕ) : ZMod (16 * t)) * ((8 * t : ℕ) : ZMod (16 * t))) =
            ((t : ZMod (16 * t)) - (r : ZMod (16 * t))) * ((16 * t : ℕ) : ZMod (16 * t)) := by
          push_cast; ring
        have hzero : (1 + ((4 * t : ℕ) : ZMod (16 * t))) ^ 2 -
            (1 + ((2 * r + 1 : ℕ) : ZMod (16 * t)) * ((8 * t : ℕ) : ZMod (16 * t))) = 0 := by
          rw [hrw1, hcast, mul_zero]
        exact sub_eq_zero.mp hzero
      have hu_unit : IsUnit u := by
        have h1 : IsUnit (u ^ 2) := hu2.symm ▸ x.isUnit
        exact (isUnit_pow_iff (by norm_num : 2 ≠ 0)).mp h1
      obtain ⟨u', hu'⟩ := hu_unit
      rw [← hu2, ← hu', map_pow]
      have h1 : (χ ^ 2) (u' : ZMod (16 * t)) =
          (1 : DirichletCharacter ℂ (16 * t)) (u' : ZMod (16 * t)) := by rw [hsq]
      rw [MulChar.pow_apply_coe, MulChar.one_apply u'.isUnit] at h1
      exact h1
  have hcond_le : χ.conductor ≤ m := Nat.sInf_le hfact
  have hcond_eq : χ.conductor = 16 * t := (DirichletCharacter.isPrimitive_def χ).mp hprim
  dsimp only [m] at hcond_le
  omega

private lemma conductor_le_four_mul_rad {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1) :
    d ≤ 4 * ∏ p ∈ d.primeFactors, p := by
  have hd_ne : d ≠ 0 := NeZero.ne d
  have hdvd : d ∣ 4 * ∏ p ∈ d.primeFactors, p := by
    rw [← Nat.factorization_le_iff_dvd hd_ne (by
      have hpos : 0 < ∏ p ∈ d.primeFactors, p :=
        Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
      omega)]
    intro p
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ d
      · have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd_ne⟩
        have hprod_ne : ∏ q ∈ d.primeFactors, q ≠ 0 :=
          (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos).ne'
        rw [Nat.factorization_mul (by norm_num) hprod_ne, Finsupp.add_apply]
        have hrad_ge1 : 1 ≤ (∏ q ∈ d.primeFactors, q).factorization p := by
          have hp_dvd_rad : p ∣ ∏ q ∈ d.primeFactors, q := Finset.dvd_prod_of_mem _ hpmem
          exact (hp.dvd_iff_one_le_factorization hprod_ne).mp hp_dvd_rad
        by_cases hp2 : p = 2
        · subst hp2
          have hnot16 : ¬ 2 ^ 4 ∣ d := by
            simpa [show (2 : ℕ) ^ 4 = 16 by norm_num] using not_sixteen_dvd_conductor hprim hsq
          have hlt4 : d.factorization 2 < 4 := by
            by_contra hge
            push Not at hge
            exact hnot16 ((Nat.prime_two.pow_dvd_iff_le_factorization hd_ne).mpr hge)
          have h4fac : (4 : ℕ).factorization 2 = 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
            simp
          omega
        · have hnotp2 : ¬ p ^ 2 ∣ d := not_odd_prime_sq_dvd_conductor hprim hsq hp hp2
          have hlt2 : d.factorization p < 2 := by
            by_contra hge
            push Not at hge
            exact hnotp2 ((hp.pow_dvd_iff_le_factorization hd_ne).mpr hge)
          omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime d hp]
      exact Nat.zero_le _
  have hpos : 0 < 4 * ∏ p ∈ d.primeFactors, p :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact Nat.le_of_dvd hpos hdvd

private lemma exists_large_prime_factor_of_gt_four_log_sq {d X : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hsq : χ ^ 2 = 1)
    (hlog_ge1 : 1 ≤ Real.log (X : ℝ))
    (hd_gt : 4 * (Real.log (X : ℝ)) ^ 2 < (d : ℝ)) :
    ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ∣ d ∧ Real.log (Real.log (X : ℝ)) ≤ (p₀ : ℝ) := by
  by_contra hall
  push Not at hall
  set y : ℝ := Real.log (Real.log (X : ℝ))
  have hy_nn : 0 ≤ y := Real.log_nonneg hlog_ge1
  have hsub : d.primeFactors ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hlt : (p : ℝ) < y := hall p hpP hpd
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hlt.le, hpP⟩
  have hprod_pos_nat : 0 < ∏ p ∈ d.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hprod_pos_nat
  have hlog_prod : Real.log ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) =
      ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hsum_le : ∑ p ∈ d.primeFactors, Real.log (p : ℝ) ≤ Chebyshev.theta y := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
  have hlog4_le2 : Real.log 4 ≤ 2 := by
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      ring
    linarith
  have hlog_rad_le : Real.log ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) ≤ 2 * y := by
    calc Real.log ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ)
        = ∑ p ∈ d.primeFactors, Real.log (p : ℝ) := hlog_prod
      _ ≤ Chebyshev.theta y := hsum_le
      _ ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x hy_nn
      _ ≤ 2 * y := mul_le_mul_of_nonneg_right hlog4_le2 hy_nn
  have hrad_le : ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by
    have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
    calc ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ)
        = Real.exp (Real.log ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ)) := (Real.exp_log hprod_pos).symm
      _ ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr hlog_rad_le
      _ = Real.exp (y + y) := by ring_nf
      _ = Real.exp y * Real.exp y := Real.exp_add y y
      _ = Real.log (X : ℝ) * Real.log (X : ℝ) := by rw [Real.exp_log hlogX_pos]
      _ = (Real.log (X : ℝ)) ^ 2 := (sq _).symm
  have hd_le_nat : d ≤ 4 * ∏ p ∈ d.primeFactors, p := conductor_le_four_mul_rad hprim hsq
  have hd_le_R : (d : ℝ) ≤ 4 * ((∏ p ∈ d.primeFactors, p : ℕ) : ℝ) := by exact_mod_cast hd_le_nat
  linarith

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2
  obtain ⟨c_LP, hc_LP_pos, hLP⟩ := h1
  obtain ⟨C_S, hC_S_pos, hSiegel⟩ := h2 (1 / 3 : ℝ) (by norm_num)
  refine ⟨c_LP, hc_LP_pos, ?_⟩
  have hQ_ge2_ev : ∀ᶠ X : ℕ in Filter.atTop, (2 : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 80)).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop 2)
  have hlog_big_ev : ∀ᶠ X : ℕ in Filter.atTop,
      max (max 10 (640 * c_LP)) (4 * (80 * c_LP / C_S) ^ 3 + 1) ≤ Real.log (X : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop _)
  filter_upwards [hQ_ge2_ev, hlog_big_ev, Filter.eventually_ge_atTop 100] with X hQ2 hlog_big hX100
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog10 : 10 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlog_big
  have hlog640c : 640 * c_LP ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlog_big
  have hlogS : 4 * (80 * c_LP / C_S) ^ 3 + 1 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlog_big
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  set Q : ℕ := ⌊(X : ℝ) ^ (1 / 80 : ℝ)⌋₊
  have hQ_ge2 : 2 ≤ Q := Nat.le_floor (by simpa using hQ2)
  have hQ_le : (Q : ℝ) ≤ (X : ℝ) ^ (1 / 80 : ℝ) := Nat.floor_le (Real.rpow_nonneg hX_pos.le _)
  have hlog2Q_le : Real.log (2 * (Q : ℝ)) ≤ Real.log (X : ℝ) := by
    have h2Q_le_X : 2 * (Q : ℝ) ≤ (X : ℝ) := by
      have hQ_le_halfX : (Q : ℝ) ≤ (X : ℝ) / 2 := by
        have h1 : (X : ℝ) ^ (1 / 80 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
        have h2 : (X : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (X : ℝ) := (Real.sqrt_eq_rpow _).symm
        have h3 : Real.sqrt (X : ℝ) ≤ (X : ℝ) / 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          have hX100R : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX100
          nlinarith
        linarith
      linarith
    exact Real.log_le_log (by positivity) h2Q_le_X
  have hlog2Q_pos : 0 < Real.log (2 * (Q : ℝ)) := by
    have h2Q_gt1 : (1 : ℝ) < 2 * (Q : ℝ) := by
      have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge2
      linarith
    exact Real.log_pos h2Q_gt1
  have hthresh : c_LP / Real.log (X : ℝ) ≤ c_LP / Real.log (2 * (Q : ℝ)) :=
    div_le_div_of_nonneg_left hc_LP_pos.le hlog2Q_pos hlog2Q_le
  obtain ⟨d₀, hd₀_spec, hLP_zf⟩ := hLP Q hQ_ge2
  rcases hd₀_spec with rfl | ⟨hd₀_ge2, hd₀_leQ, hd₀_nz, χ₀, hχ₀_prim, hχ₀_ne, hχ₀_sq, β₀, hβ₀_lo, hβ₀_hi, hβ₀_zero⟩
  · refine ⟨0, Or.inl rfl, ?_⟩
    intro q _ hq2 hq_le _ χ hχ_prim hχ_ne β hβ_lo hβ_hi
    have hqQ : q ≤ Q := Nat.le_floor hq_le
    exact hLP_zf q hq2 hqQ (Or.inl rfl) χ hχ_prim hχ_ne β (by linarith) hβ_hi
  · have hdiv_le : c_LP / Real.log (2 * (Q : ℝ)) ≤ 80 * c_LP / Real.log (X : ℝ) := by
      have hlog2Q_ge : Real.log (X : ℝ) / 80 ≤ Real.log (2 * (Q : ℝ)) := by
        have hQ_ge_half : (X : ℝ) ^ (1 / 80 : ℝ) / 2 ≤ (Q : ℝ) := by
          have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 80 : ℝ))
          have hQ_ge2R : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_ge2
          linarith
        have h2Q_ge : (X : ℝ) ^ (1 / 80 : ℝ) ≤ 2 * (Q : ℝ) := by linarith
        calc Real.log (X : ℝ) / 80 = (1 / 80 : ℝ) * Real.log (X : ℝ) := by ring
          _ = Real.log ((X : ℝ) ^ (1 / 80 : ℝ)) := (Real.log_rpow hX_pos _).symm
          _ ≤ Real.log (2 * (Q : ℝ)) := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) h2Q_ge
      rw [div_le_div_iff₀ hlog2Q_pos hlog_pos]
      nlinarith
    have hβ₀_gt78 : (7 / 8 : ℝ) < β₀ := by
      have h8 : 80 * c_LP / Real.log (X : ℝ) ≤ 1 / 8 := by
        rw [div_le_iff₀ hlog_pos]
        linarith
      linarith
    have hS_bound := @hSiegel d₀ hd₀_nz hd₀_ge2 χ₀ hχ₀_prim hχ₀_sq hχ₀_ne β₀ hβ₀_gt78 hβ₀_hi hβ₀_zero
    have hd₀_gt : 4 * (Real.log (X : ℝ)) ^ 2 < (d₀ : ℝ) := by
      have hd₀_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
      have h1 : C_S * (d₀ : ℝ) ^ (-(1 / 3 : ℝ)) < 80 * c_LP / Real.log (X : ℝ) := by linarith
      have hinv : (d₀ : ℝ) ^ (-(1 / 3 : ℝ)) = ((d₀ : ℝ) ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg hd₀_pos.le _
      rw [hinv] at h1
      have hd_rpow_pos : 0 < (d₀ : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd₀_pos _
      have h2 : C_S / (d₀ : ℝ) ^ (1 / 3 : ℝ) < 80 * c_LP / Real.log (X : ℝ) := by
        simpa [div_eq_mul_inv] using h1
      have h3 : C_S * Real.log (X : ℝ) < 80 * c_LP * (d₀ : ℝ) ^ (1 / 3 : ℝ) := by
        rwa [div_lt_div_iff₀ hd_rpow_pos hlog_pos] at h2
      have h4 : (C_S / (80 * c_LP)) * Real.log (X : ℝ) < (d₀ : ℝ) ^ (1 / 3 : ℝ) := by
        have h80 : 0 < 80 * c_LP := by positivity
        rw [mul_comm, ← mul_div_assoc, div_lt_iff₀ h80]
        linarith
      have h5 : ((C_S / (80 * c_LP)) * Real.log (X : ℝ)) ^ 3 < ((d₀ : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
      have hcube : ((d₀ : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = (d₀ : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hd₀_pos.le]
        norm_num
      rw [hcube] at h5
      have h4le : 4 * (Real.log (X : ℝ)) ^ 2 ≤ ((C_S / (80 * c_LP)) * Real.log (X : ℝ)) ^ 3 := by
        have hfac : (4 : ℝ) ≤ (C_S / (80 * c_LP)) ^ 3 * Real.log (X : ℝ) := by
          have hpos_rat : 0 < (80 * c_LP / C_S) ^ 3 := by positivity
          have hprod : (C_S / (80 * c_LP)) ^ 3 * (80 * c_LP / C_S) ^ 3 = 1 := by
            field_simp [hC_S_pos.ne', hc_LP_pos.ne']
          have hmul := mul_le_mul_of_nonneg_left (show 4 * (80 * c_LP / C_S) ^ 3 ≤ Real.log (X : ℝ) by linarith)
            (show 0 ≤ (C_S / (80 * c_LP)) ^ 3 by positivity)
          linarith [show (C_S / (80 * c_LP)) ^ 3 * (4 * (80 * c_LP / C_S) ^ 3) =
              4 * ((C_S / (80 * c_LP)) ^ 3 * (80 * c_LP / C_S) ^ 3) by ring]
        calc 4 * (Real.log (X : ℝ)) ^ 2
            ≤ ((C_S / (80 * c_LP)) ^ 3 * Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right hfac (sq_nonneg _)
          _ = ((C_S / (80 * c_LP)) * Real.log (X : ℝ)) ^ 3 := by ring
      exact lt_of_le_of_lt h4le h5
    obtain ⟨p₀, hp₀_prime, hp₀_dvd, hp₀_ge⟩ :=
      @exists_large_prime_factor_of_gt_four_log_sq d₀ X hd₀_nz χ₀ hχ₀_prim hχ₀_sq (by linarith) hd₀_gt
    refine ⟨p₀, Or.inr ⟨hp₀_prime, hp₀_ge⟩, ?_⟩
    intro q _ hq2 hq_le hp₀_ndvd χ hχ_prim hχ_ne β hβ_lo hβ_hi
    have hqQ : q ≤ Q := Nat.le_floor hq_le
    have hq_ne_d₀ : q ≠ d₀ := by
      rintro rfl
      exact hp₀_ndvd hp₀_prime hp₀_dvd
    exact hLP_zf q hq2 hqQ (Or.inr hq_ne_d₀) χ hχ_prim hχ_ne β (by linarith) hβ_hi

end OMA.R_Erdos5_erdos_5_variants_merikoski_bounded_gaps_R1_H1_R1_H1_R1_H1_R1_H3_R1
