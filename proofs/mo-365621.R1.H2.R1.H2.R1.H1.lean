import OMAReductions.R_mo_365621_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H2_R1_H2_R1_H1

open scoped BigOperators

private noncomputable def e (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have harg : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_int_mul_two_pi_mul_I]

private lemma e_nat (k : ℕ) : e (k : ℝ) = 1 := by
  simpa using e_int (k : ℤ)

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  have harg : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma e_mod_eq (m q a : ℕ) (hq : 1 ≤ q) :
    e (((m : ℝ) * (a : ℝ)) / (q : ℝ)) = e ((((m % q : ℕ) : ℝ) * (a : ℝ)) / (q : ℝ)) := by
  have hqne : (q : ℝ) ≠ 0 := by positivity
  have hdiv : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
  have hreal : ((m : ℝ) * (a : ℝ)) / (q : ℝ) =
      (((m / q * a : ℕ) : ℝ)) + (((m % q : ℕ) : ℝ) * (a : ℝ)) / (q : ℝ) := by
    have hm : (m : ℝ) = (q : ℝ) * ((m / q : ℕ) : ℝ) + ((m % q : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [hm]
    push_cast
    field_simp [hqne]
  rw [hreal, e_add, e_nat, one_mul]

private lemma e_mul_mod_eq (r q a : ℕ) (hq : 1 ≤ q) :
    e (((r : ℝ) * (a : ℝ)) / (q : ℝ)) = e ((((r * a % q : ℕ) : ℝ)) / (q : ℝ)) := by
  have hqne : (q : ℝ) ≠ 0 := by positivity
  have hdiv : r * a = q * ((r * a) / q) + (r * a) % q := (Nat.div_add_mod (r * a) q).symm
  have hreal : ((r : ℝ) * (a : ℝ)) / (q : ℝ) =
      (((r * a / q : ℕ) : ℝ)) + (((r * a % q : ℕ) : ℝ)) / (q : ℝ) := by
    have hra : (r : ℝ) * (a : ℝ) = (q : ℝ) * (((r * a / q : ℕ) : ℝ)) + (((r * a % q : ℕ) : ℝ)) := by
      exact_mod_cast hdiv
    rw [hra]
    field_simp [hqne]
  rw [hreal, e_add, e_nat, one_mul]

private lemma coprime_mod_iff (m q : ℕ) : Nat.Coprime (m % q) q ↔ Nat.Coprime m q := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, (Nat.mod_modEq m q).gcd_eq]

private lemma norm_e_sub_e_succ (m : ℕ) (β : ℝ) :
    ‖e ((m : ℝ) * β) - e (((m + 1 : ℕ) : ℝ) * β)‖ ≤ 2 * Real.pi * |β| := by
  have hstep : e (((m + 1 : ℕ) : ℝ) * β) = e ((m : ℝ) * β) * e β := by
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [hstep, show e ((m : ℝ) * β) - e ((m : ℝ) * β) * e β = -(e ((m : ℝ) * β) * (e β - 1)) by ring,
    norm_neg, norm_mul, norm_e, one_mul]
  unfold e
  have harg : 2 * Real.pi * Complex.I * (β : ℂ) = Complex.I * ((2 * Real.pi * β : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg]
  calc ‖Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) - 1‖
      ≤ ‖(2 * Real.pi * β : ℝ)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * |β| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

private lemma sum_e_range_div (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, e ((k : ℝ) / (n : ℝ)) = if n = 1 then 1 else 0 := by
  by_cases hn1 : n = 1
  · subst hn1
    simp [e]
  · rw [if_neg hn1]
    have hn2 : 2 ≤ n := by omega
    have hpow : ∀ k : ℕ, e ((k : ℝ) / (n : ℝ)) = e (1 / (n : ℝ)) ^ k := by
      intro k
      induction k with
      | zero => simp [e]
      | succ k ih =>
        rw [pow_succ, ← ih, ← e_add]
        congr 1
        push_cast
        ring
    have hsum : ∑ k ∈ Finset.range n, e ((k : ℝ) / (n : ℝ)) =
        ∑ k ∈ Finset.range n, e (1 / (n : ℝ)) ^ k :=
      Finset.sum_congr rfl fun k _ => hpow k
    rw [hsum]
    have hmul := geom_sum_mul (e (1 / (n : ℝ))) n
    have hpow_n : e (1 / (n : ℝ)) ^ n = 1 := by
      rw [← hpow n, div_self (by positivity : (n : ℝ) ≠ 0)]
      simpa using e_nat 1
    rw [hpow_n, sub_self] at hmul
    have hne1 : e (1 / (n : ℝ)) ≠ 1 := by
      intro heq
      have hnorm : ‖e (1 / (n : ℝ)) - 1‖ = 0 := by rw [heq, sub_self, norm_zero]
      unfold e at hnorm
      have harg : 2 * Real.pi * Complex.I * ((1 / (n : ℝ) : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_I_mul_ofReal_sub_one] at hnorm
      have hhalf : (2 * Real.pi / (n : ℝ)) / 2 = Real.pi / (n : ℝ) := by ring
      rw [hhalf, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hnorm
      have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        exact div_lt_self Real.pi_pos hn_gt1
      rw [abs_of_pos hsin_pos] at hnorm
      linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)

private noncomputable def primRootSum (q : ℕ) : ℂ :=
  ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), e ((r : ℝ) / (q : ℝ))

private lemma sum_divisors_primRootSum (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, primRootSum d = if n = 1 then 1 else 0 := by
  rw [← sum_e_range_div n hn]
  have hpart : ∑ k ∈ Finset.range n, e ((k : ℝ) / (n : ℝ)) =
      ∑ d ∈ n.divisors,
        ∑ k ∈ (Finset.range n).filter (fun k => n / Nat.gcd k n = d), e ((k : ℝ) / (n : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range n) (t := n.divisors)
      (g := fun k => n / Nat.gcd k n)]
    intro k _
    rw [Nat.mem_divisors]
    exact ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k n), by omega⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.mem_divisors] at hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
  set g := n / d
  have hgn : g * d = n := Nat.div_mul_cancel hd.1
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 => by rw [hg0, zero_mul] at hgn; omega
  unfold primRootSum
  refine Finset.sum_nbij (fun r => g * r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨by nlinarith, ?_⟩
    have hgcd : Nat.gcd (g * r) n = g := by
      rw [← hgn, Nat.gcd_mul_left, hr.2.gcd_eq_one, mul_one]
    rw [hgcd, ← hgn, Nat.mul_div_cancel_left d hg_pos]
  · intro r₁ _ r₂ _ heq
    dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_left hg_pos heq
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    have hgcd_eq : Nat.gcd k n = g := by
      have hgdvd : Nat.gcd k n ∣ n := Nat.gcd_dvd_right k n
      have hmul1 : Nat.gcd k n * d = n := by
        rw [← hk.2]
        exact Nat.mul_div_cancel' hgdvd
      have : Nat.gcd k n * d = g * d := by linarith
      exact Nat.eq_of_mul_eq_mul_right hd_pos this
    have hgdvd_k : g ∣ k := hgcd_eq ▸ Nat.gcd_dvd_left k n
    refine ⟨k / g, ?_, Nat.mul_div_cancel' hgdvd_k⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    have hmul_k : g * (k / g) = k := Nat.mul_div_cancel' hgdvd_k
    refine ⟨by nlinarith, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : g * Nat.gcd (k / g) d = g := by
      rw [← Nat.gcd_mul_left, hmul_k, hgn, hgcd_eq]
    have h2 : g * Nat.gcd (k / g) d = g * 1 := by linarith
    exact Nat.eq_of_mul_eq_mul_left hg_pos h2
  · intro r _
    congr 1
    have hgnr : (n : ℝ) = (g : ℝ) * (d : ℝ) := by exact_mod_cast hgn.symm
    have hgne : (g : ℝ) ≠ 0 := by positivity
    have hdne : (d : ℝ) ≠ 0 := by positivity
    rw [hgnr]
    push_cast
    field_simp [hgne, hdne]

private lemma primRootSum_eq_moebius (q : ℕ) (hq : 1 ≤ q) :
    primRootSum q = (ArithmeticFunction.moebius q : ℂ) := by
  let g : ℕ → ℂ := fun n => if n = 1 then 1 else 0
  have hsum : ∀ n > 0, ∑ d ∈ n.divisors, primRootSum d = g n := fun n hn =>
    sum_divisors_primRootSum n hn
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq.mp hsum) q hq
  rw [← hinv]
  have hmem : (q, 1) ∈ q.divisorsAntidiagonal := by
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨mul_one q, by omega⟩
  rw [Finset.sum_eq_single (q, 1)]
  · simp [g]
  · intro x hx hne
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hx2 : x.2 ≠ 1 := by
      intro h1
      apply hne
      have hx1 : x.1 = q := by rw [h1, mul_one] at hx; exact hx.1
      exact Prod.ext hx1 h1
    simp [g, hx2]
  · intro hnot
    exact absurd hmem hnot

private lemma sum_e_coprime_eq_moebius (q a : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime a q) :
    ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      e (((r : ℝ) * (a : ℝ)) / (q : ℝ)) = (ArithmeticFunction.moebius q : ℂ) := by
  rw [← primRootSum_eq_moebius q hq]
  unfold primRootSum
  have : NeZero q := ⟨by omega⟩
  have hu_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  obtain ⟨uUnit, huUnit⟩ := hu_unit
  let v : ℕ := ((uUnit⁻¹ : (ZMod q)ˣ) : ZMod q).val
  let f : ℕ → ℕ := fun r => (r * a) % q
  let g : ℕ → ℕ := fun s => (s * v) % q
  have hv_cast : (v : ZMod q) = ((uUnit⁻¹ : (ZMod q)ˣ) : ZMod q) := ZMod.natCast_zmod_val _
  have ha_inv : (a * v) % q = 1 % q := by
    have h1 : ((a * v : ℕ) : ZMod q) = (1 : ZMod q) := by
      push_cast
      rw [hv_cast, ← huUnit]
      exact Units.mul_inv uUnit
    rw [← ZMod.val_natCast, h1, ZMod.val_one_eq_one_mod]
  refine Finset.sum_nbij' f g ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [coprime_mod_iff]
    exact hr.2.mul_left hcop
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have hinv_cop : Nat.Coprime v q := by
      rw [← ZMod.isUnit_iff_coprime, hv_cast]
      exact Units.isUnit uUnit⁻¹
    rw [coprime_mod_iff]
    exact hs.2.mul_left hinv_cop
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    dsimp only [f, g]
    have h1 : ((r * a % q) * v) % q = (r * (a * v)) % q := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]
    rw [h1, Nat.mul_mod, ha_inv, ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt hr.1]
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    dsimp only [f, g]
    have h1 : ((s * v % q) * a) % q = (s * (a * v)) % q := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      ring
    rw [h1, Nat.mul_mod, ha_inv, ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt hs.1]
  · intro r _
    exact e_mul_mod_eq r q a hq

private lemma sum_vonMangoldt_prime_powers_le (x p : ℕ) (hx : 1 ≤ x) (hp : p.Prime) :
    ∑ m ∈ (Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p),
      ArithmeticFunction.vonMangoldt m ≤ Real.log (x : ℝ) := by
  have hsub : (Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p) ⊆
      (Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image] at hm ⊢
    obtain ⟨p', k, hp', hk_pos, hpk⟩ := (isPrimePow_nat_iff m).mp hm.2.1
    have hp'_eq : p' = p := by
      have hne1 : p' ^ k ≠ 1 := by
        have h2 : 2 ≤ p' ^ k := le_trans hp'.two_le (Nat.le_self_pow (by omega) p')
        omega
      have hmp : (p' ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hmdvd : (p' ^ k).minFac ∣ p' := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p' ^ k))
      have heq : (p' ^ k).minFac = p' := (Nat.prime_dvd_prime_iff_eq hmp hp').mp hmdvd
      rw [hpk] at heq
      omega
    subst hp'_eq
    refine ⟨k, ⟨by omega, ?_⟩, hpk⟩
    exact Nat.le_log_of_pow_le hp.one_lt (by rw [hpk]; exact hm.1.2)
  have hle1 : ∑ m ∈ (Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p),
      ArithmeticFunction.vonMangoldt m ≤
      ∑ m ∈ (Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k),
        ArithmeticFunction.vonMangoldt m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  have hle2 : ∑ m ∈ (Finset.Icc 1 (Nat.log p x)).image (fun k => p ^ k),
      ArithmeticFunction.vonMangoldt m =
      ∑ _k ∈ Finset.Icc 1 (Nat.log p x), Real.log (p : ℝ) := by
    rw [Finset.sum_image (fun k₁ _ k₂ _ heq => Nat.pow_right_injective hp.two_le heq)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega : k ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hval : ∑ _k ∈ Finset.Icc 1 (Nat.log p x), Real.log (p : ℝ) =
      ((Nat.log p x : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hlog_le : ((Nat.log p x : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (x : ℝ) := by
    have hpow : (p : ℝ) ^ (Nat.log p x) ≤ (x : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self p (by omega : x ≠ 0)
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h1 : Real.log ((p : ℝ) ^ (Nat.log p x)) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (pow_pos hp_pos _) hpow
    rwa [Real.log_pow] at h1
  linarith

private lemma sum_vonMangoldt_not_coprime_le (x q : ℕ) (hx : 1 ≤ x) (hq : 1 ≤ q) :
    ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
      ArithmeticFunction.vonMangoldt m ≤ (q : ℝ) * Real.log (x : ℝ) := by
  have hfilter_pp :
      ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
        ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ ((Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q)).filter (fun m => IsPrimePow m),
        ArithmeticFunction.vonMangoldt m := by
    symm
    refine Finset.sum_filter_of_ne fun m _ hne => ?_
    rw [ArithmeticFunction.vonMangoldt_apply] at hne
    by_contra hnot
    simp [hnot] at hne
  rw [hfilter_pp]
  have hmaps : ∀ m ∈ ((Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q)).filter (fun m => IsPrimePow m),
      m.minFac ∈ q.primeFactors := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨p, k, hp, hk_pos, hpk⟩ := (isPrimePow_nat_iff m).mp hm.2
    have hmin : m.minFac = p := by
      have hne1 : p ^ k ≠ 1 := by
        have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        omega
      have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hmdvd : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      have heq : (p ^ k).minFac = p := (Nat.prime_dvd_prime_iff_eq hmp hp).mp hmdvd
      rwa [hpk] at heq
    rw [hmin, Nat.mem_primeFactors]
    refine ⟨hp, ?_, by omega⟩
    by_contra hnot_dvd
    have hcop_p : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr hnot_dvd
    have hcop_m : Nat.Coprime m q := by
      rw [← hpk]
      exact hcop_p.pow_left k
    exact hm.1.2 hcop_m
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ p ∈ q.primeFactors,
        ∑ m ∈ (((Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q)).filter (fun m => IsPrimePow m)).filter
            (fun m => m.minFac = p),
          ArithmeticFunction.vonMangoldt m
      ≤ ∑ p ∈ q.primeFactors,
        ∑ m ∈ (Finset.Icc 1 x).filter (fun m => IsPrimePow m ∧ m.minFac = p),
          ArithmeticFunction.vonMangoldt m := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
        intro m hm
        simp only [Finset.mem_filter] at hm ⊢
        exact ⟨hm.1.1.1, hm.1.2, hm.2⟩
    _ ≤ ∑ _p ∈ q.primeFactors, Real.log (x : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact sum_vonMangoldt_prime_powers_le x p hx (Nat.prime_of_mem_primeFactors hp)
    _ = (q.primeFactors.card : ℝ) * Real.log (x : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * Real.log (x : ℝ) := by
        have hcard : q.primeFactors.card ≤ q := by
          have hsub : q.primeFactors ⊆ Finset.Icc 1 q := by
            intro p hp
            rw [Nat.mem_primeFactors] at hp
            rw [Finset.mem_Icc]
            exact ⟨hp.1.pos, Nat.le_of_dvd (by omega) hp.2.1⟩
          calc q.primeFactors.card ≤ (Finset.Icc 1 q).card := Finset.card_le_card hsub
            _ = q := by rw [Nat.card_Icc]; omega
        have hcardr : (q.primeFactors.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hcardr (Real.log_nonneg (by exact_mod_cast hx))

private lemma prefix_sum_bound (N q a x : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (hx1 : 1 ≤ x) (hxN : x ≤ N) (B : ℝ) (hB_nonneg : 0 ≤ B)
    (hB : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      |∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
          ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)| ≤ B) :
    ‖∑ m ∈ Finset.Icc 1 x,
        ((ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ)) -
          (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ))‖ ≤
      (Nat.totient q : ℝ) * B + (q : ℝ) * Real.log (N : ℝ) := by
  have hconst : ∑ _m ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) =
      (x : ℂ) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hconst]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 x) (fun m => Nat.Coprime m q)]
  have hrewrite :
      (∑ m ∈ (Finset.Icc 1 x).filter (fun m => Nat.Coprime m q),
        (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))) +
      (∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
        (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))) -
      (x : ℂ) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) =
      ((∑ m ∈ (Finset.Icc 1 x).filter (fun m => Nat.Coprime m q),
        (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))) -
        (x : ℂ) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ))) +
      (∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
        (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))) := by
    ring
  rw [hrewrite]
  have hpart1 :
      ‖(∑ m ∈ (Finset.Icc 1 x).filter (fun m => Nat.Coprime m q),
          (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))) -
        (x : ℂ) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ))‖ ≤
      (Nat.totient q : ℝ) * B := by
    have hmaps : ∀ m ∈ (Finset.Icc 1 x).filter (fun m => Nat.Coprime m q),
        m % q ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      refine ⟨Nat.mod_lt m (by omega), ?_⟩
      rw [coprime_mod_iff]
      exact hm.2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hmu := sum_e_coprime_eq_moebius q a hq hcop
    have hmain : (x : ℂ) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          e (((r : ℝ) * (a : ℝ)) / (q : ℝ)) * (((x : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) := by
      rw [← Finset.sum_mul, hmu]
      push_cast
      ring
    rw [hmain, ← Finset.sum_sub_distrib]
    have hcongr :
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          ((∑ m ∈ ((Finset.Icc 1 x).filter (fun m => Nat.Coprime m q)).filter (fun m => m % q = r),
              (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))) -
            e (((r : ℝ) * (a : ℝ)) / (q : ℝ)) * (((x : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ)) =
        ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
          e (((r : ℝ) * (a : ℝ)) / (q : ℝ)) *
            (((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
                ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      have hset : ((Finset.Icc 1 x).filter (fun m => Nat.Coprime m q)).filter (fun m => m % q = r) =
          (Finset.Icc 1 x).filter (fun m => m % q = r) := by
        ext m
        simp only [Finset.mem_filter]
        constructor
        · intro h; exact ⟨h.1.1, h.2⟩
        · intro h
          refine ⟨⟨h.1, ?_⟩, h.2⟩
          rw [← coprime_mod_iff, h.2]
          exact hr.2
      rw [hset]
      have hpull : ∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
            (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ)) =
          e (((r : ℝ) * (a : ℝ)) / (q : ℝ)) *
            ((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
              ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmod : m % q = r := (Finset.mem_filter.mp hm).2
        rw [e_mod_eq m q a hq, hmod, mul_comm]
      rw [hpull, Complex.ofReal_sub, mul_sub]
    rw [hcongr]
    calc ‖∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            e (((r : ℝ) * (a : ℝ)) / (q : ℝ)) *
              (((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
                  ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)) : ℝ) : ℂ)‖
        ≤ ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
            ‖e (((r : ℝ) * (a : ℝ)) / (q : ℝ)) *
              (((∑ m ∈ (Finset.Icc 1 x).filter (fun m => m % q = r),
                  ArithmeticFunction.vonMangoldt m - (x : ℝ) / (Nat.totient q : ℝ)) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), B := by
          refine Finset.sum_le_sum fun r hr => ?_
          rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact hB r hr
      _ = (Nat.totient q : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.range q).filter (fun r => Nat.Coprime r q)).card = Nat.totient q := by
            rw [Nat.totient_eq_card_coprime]
            congr 1
            ext r
            simp [Nat.coprime_comm]
          rw [hcard]
  have hpart2 :
      ‖∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
          (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))‖ ≤
      (q : ℝ) * Real.log (N : ℝ) := by
    calc ‖∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
            (ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))‖
        ≤ ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
            ‖(ArithmeticFunction.vonMangoldt m : ℂ) * e (((m : ℝ) * (a : ℝ)) / (q : ℝ))‖ :=
          norm_sum_le _ _
      _ = ∑ m ∈ (Finset.Icc 1 x).filter (fun m => ¬ Nat.Coprime m q),
            ArithmeticFunction.vonMangoldt m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [norm_mul, norm_e, mul_one, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      _ ≤ (q : ℝ) * Real.log (x : ℝ) := sum_vonMangoldt_not_coprime_le x q hx1 hq
      _ ≤ (q : ℝ) * Real.log (N : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.log_le_log (by exact_mod_cast hx1) (by exact_mod_cast hxN)
  exact le_trans (norm_add_le _ _) (add_le_add hpart1 hpart2)

private lemma abel_summation (c : ℕ → ℂ) (w : ℕ → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, c m * w m =
      (∑ m ∈ Finset.Icc 1 N, c m) * w N +
        ∑ m ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 m, c k) * (w m - w (m + 1)) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsplit_prev : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsub : k + 1 - 1 = k := by omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih hk1, hsub]
      have htail : ∑ m ∈ Finset.Icc 1 k, (∑ j ∈ Finset.Icc 1 m, c j) * (w m - w (m + 1)) =
          (∑ j ∈ Finset.Icc 1 k, c j) * (w k - w (k + 1)) +
            ∑ m ∈ Finset.Icc 1 (k - 1), (∑ j ∈ Finset.Icc 1 m, c j) * (w m - w (m + 1)) := by
        conv_lhs => rw [hsplit_prev]
        rw [Finset.sum_insert (by simp; omega)]
      rw [htail]
      ring

end OMA.P_mo_365621_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_365621_R1_H2_R1_H2_R1.H1 := by
  intro N q a hN hq _ha hcop β B hB_nonneg hB
  let c : ℕ → ℂ := fun m =>
    (ArithmeticFunction.vonMangoldt m : ℂ) *
      OMA.P_mo_365621_R1_H2_R1_H2_R1_H1.e (((m : ℝ) * (a : ℝ)) / (q : ℝ)) -
    (ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)
  let w : ℕ → ℂ := fun m => OMA.P_mo_365621_R1_H2_R1_H2_R1_H1.e ((m : ℝ) * β)
  have hdiff :
      (∑ m ∈ Finset.Icc 1 N,
        (ArithmeticFunction.vonMangoldt m : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ))) -
      ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
        ∑ m ∈ Finset.Icc 1 N,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) =
      ∑ m ∈ Finset.Icc 1 N, c m * w m := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [c, w, OMA.P_mo_365621_R1_H2_R1_H2_R1_H1.e]
    have hexp :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (((a : ℝ) / (q : ℝ) + β : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((((m : ℝ) * (a : ℝ)) / (q : ℝ) : ℝ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * β : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp2 :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (β : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (((m : ℝ) * β : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [hexp, hexp2]
    ring
  rw [hdiff, OMA.P_mo_365621_R1_H2_R1_H2_R1_H1.abel_summation c w N (by omega)]
  set M : ℝ := (Nat.totient q : ℝ) * B + (q : ℝ) * Real.log (N : ℝ)
  have hM_nonneg : 0 ≤ M := by
    have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  have hA : ∀ x ∈ Finset.Icc 1 N, ‖∑ k ∈ Finset.Icc 1 x, c k‖ ≤ M := by
    intro x hx
    simp only [Finset.mem_Icc] at hx
    exact OMA.P_mo_365621_R1_H2_R1_H2_R1_H1.prefix_sum_bound N q a x hN hq hcop
      hx.1 hx.2 B hB_nonneg (hB x (Finset.mem_Icc.mpr hx))
  have ht1 : ‖(∑ m ∈ Finset.Icc 1 N, c m) * w N‖ ≤ M := by
    rw [norm_mul, OMA.P_mo_365621_R1_H2_R1_H2_R1_H1.norm_e, mul_one]
    exact hA N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have ht2 : ‖∑ m ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 m, c k) * (w m - w (m + 1))‖ ≤
      (2 * Real.pi * (N : ℝ) * |β|) * M := by
    calc ‖∑ m ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 m, c k) * (w m - w (m + 1))‖
        ≤ ∑ m ∈ Finset.Icc 1 (N - 1), ‖(∑ k ∈ Finset.Icc 1 m, c k) * (w m - w (m + 1))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 (N - 1), (M * (2 * Real.pi * |β|)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          simp only [Finset.mem_Icc] at hm
          rw [norm_mul]
          exact mul_le_mul (hA m (Finset.mem_Icc.mpr ⟨hm.1, by omega⟩))
            (OMA.P_mo_365621_R1_H2_R1_H2_R1_H1.norm_e_sub_e_succ m β) (norm_nonneg _) hM_nonneg
      _ = ((N - 1 : ℕ) : ℝ) * (M * (2 * Real.pi * |β|)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (M * (2 * Real.pi * |β|)) := by
          have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (2 * Real.pi * (N : ℝ) * |β|) * M := by ring
  calc ‖(∑ m ∈ Finset.Icc 1 N, c m) * w N +
          ∑ m ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 m, c k) * (w m - w (m + 1))‖
      ≤ ‖(∑ m ∈ Finset.Icc 1 N, c m) * w N‖ +
          ‖∑ m ∈ Finset.Icc 1 (N - 1), (∑ k ∈ Finset.Icc 1 m, c k) * (w m - w (m + 1))‖ :=
        norm_add_le _ _
    _ ≤ M + (2 * Real.pi * (N : ℝ) * |β|) * M := add_le_add ht1 ht2
    _ = (1 + 2 * Real.pi * (N : ℝ) * |β|) * M := by ring
