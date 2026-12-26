import OMAReductions.R_oeis_a347261_R1

-- Credit: @kimihiro64
-- Source of the target abundancy ratio: https://oeis.org/A347261.

namespace OMA.R_oeis_a347261_R1_H1_R1

open OMA.S_oeis_a347261 ArithmeticFunction

private def geom (d : ℕ) : ℕ := ∑ j ∈ Finset.range d, 11 ^ j

private theorem geom_dvd_mul (d t : ℕ) : geom d ∣ geom (d * t) := by
  induction t with
  | zero => simp [geom]
  | succ t ih =>
    unfold geom at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    simp only [pow_add, ← Finset.mul_sum]
    exact dvd_mul_left _ _

private theorem geom_dvd_sigma {m d q : ℕ} (hm : m ≠ 0)
    (hdiv : d ∣ m.factorization 11 + 1) (hq : q ∣ geom d) :
    q ∣ sigma 1 m := by
  let e := m.factorization 11
  let r := m / 11 ^ e
  have hp : Nat.Prime 11 := by decide
  have hmr : 11 ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m 11
  have hc : (11 ^ e).Coprime r := (Nat.coprime_ordCompl hp hm).pow_left e
  have he : geom d ∣ sigma 1 (11 ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    change geom d ∣ geom (e + 1)
    obtain ⟨t, ht⟩ := hdiv
    change e + 1 = d * t at ht
    rw [ht]
    exact geom_dvd_mul d t
  have hsig : sigma 1 m = sigma 1 (11 ^ e) * sigma 1 r := by
    calc
      sigma 1 m = sigma 1 (11 ^ e * r) := congrArg (sigma 1) hmr.symm
      _ = _ := isMultiplicative_sigma.map_mul_of_coprime hc
  rw [hsig]
  exact (hq.trans he).trans (dvd_mul_right _ _)

private theorem forced {m d q : ℕ} (hm : IsA m)
    (hd : d ∣ m.factorization 11 + 1) (hgeom : q ∣ geom d)
    (hcop : q.Coprime 32) : q ∣ m := by
  have hs : q ∣ sigma 1 m := geom_dvd_sigma hm.1.ne' hd hgeom
  have he : q ∣ 32 * m := hm.2 ▸ hs.trans (dvd_mul_left _ _)
  exact hcop.dvd_of_dvd_mul_left he

private theorem single_prime_power {p e : ℕ} (hp : p.Prime) :
    sigma 1 (p ^ e) = ∑ j ∈ Finset.range (e + 1), p ^ j :=
  sigma_one_apply_prime_pow hp

private theorem mult {a b s t : ℕ} (hc : a.Coprime b)
    (ha : sigma 1 a = s) (hb : sigma 1 b = t) : sigma 1 (a*b) = s*t := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, ha, hb]

private theorem too_abundant {m d s : ℕ} (hm : IsA m) (hd : 0 < d)
    (hvd : d ∣ m) (hs : sigma 1 d = s) (hbig : 32 * d < 11 * s) : False := by
  have hmono := Nat.abundancyIndex_le_of_dvd hm.1.ne' hvd
  change ((∑ k ∈ d.divisors, k : ℕ) : ℚ) / (d : ℚ) ≤
    ((∑ k ∈ m.divisors, k : ℕ) : ℚ) / (m : ℚ) at hmono
  rw [← sigma_one_apply, ← sigma_one_apply, hs] at hmono
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.1.ne'
  have hmEq : ((sigma 1 m : ℕ) : ℚ) / (m : ℚ) = (32 : ℚ) / 11 := by
    apply (div_eq_div_iff hm0 (by norm_num : (11 : ℚ) ≠ 0)).mpr
    exact_mod_cast (show sigma 1 m * 11 = 32 * m by simpa [Nat.mul_comm] using hm.2)
  rw [hmEq] at hmono
  have hdq : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hl : (s : ℚ) * 11 ≤ 32 * (d : ℚ) :=
    (div_le_div_iff₀ hdq (by norm_num : (0 : ℚ) < 11)).mp hmono
  have hh : (32 : ℚ) * (d : ℚ) < 11 * (s : ℚ) := by exact_mod_cast hbig
  linarith

private theorem sigma4 : sigma 1 4 = 7 := by
  change sigma 1 (2^2) = 7
  rw [single_prime_power (by decide : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]

private theorem sigma121 : sigma 1 121 = 133 := by
  change sigma 1 (11^2) = 133
  rw [single_prime_power (by decide : Nat.Prime 11)]
  norm_num [Finset.sum_range_succ]

private theorem sigma1331 : sigma 1 1331 = 1464 := by
  rw [show (1331 : ℕ) = 11^3 by norm_num]
  rw [single_prime_power (by decide : Nat.Prime 11)]
  norm_num [Finset.sum_range_succ]

private theorem sigma32 : sigma 1 32 = 63 := by
  change sigma 1 (2^5) = 63
  rw [single_prime_power (by decide : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]

private theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  simpa [Finset.sum_range_succ, add_comm] using (single_prime_power (e := 1) hp)

private theorem sigma12 : sigma 1 12 = 28 :=
  mult (a := 4) (b := 3) (by decide) sigma4 (sigma_prime (by decide : Nat.Prime 3))

private theorem sigma133 : sigma 1 133 = 160 :=
  mult (a := 7) (b := 19) (by decide) (sigma_prime (by decide : Nat.Prime 7))
    (sigma_prime (by decide : Nat.Prime 19))

private theorem sigma183 : sigma 1 183 = 248 :=
  mult (a := 3) (b := 61) (by decide) (sigma_prime (by decide : Nat.Prime 3))
    (sigma_prime (by decide : Nat.Prime 61))

/-- Divisibility and abundancy restrictions on a putative member divisible by 121. -/
private def constraints (m : ℕ) : Prop :=
  let e := m.factorization 11
  (e % 2 = 1 → 3 ∣ m) ∧
  (e % 3 = 2 → 133 ∣ m ∧ ¬ 12 ∣ m) ∧
  (e % 4 = 3 → 183 ∣ m ∧ ¬ 32 ∣ m) ∧
  (e % 5 = 4 → 5 ∣ m ∧ ¬ 12 ∣ m)

private theorem derive_constraints {m : ℕ} (hm : IsA m) (h121 : 121 ∣ m) :
    constraints m := by
  let e := m.factorization 11
  change (e % 2 = 1 → 3 ∣ m) ∧
    (e % 3 = 2 → 133 ∣ m ∧ ¬ 12 ∣ m) ∧
    (e % 4 = 3 → 183 ∣ m ∧ ¬ 32 ∣ m) ∧
    (e % 5 = 4 → 5 ∣ m ∧ ¬ 12 ∣ m)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact forced (d := 2) hm (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by decide) (by decide)
  · intro h
    have h133 : 133 ∣ m :=
      forced (d := 3) hm (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by decide) (by decide)
    refine ⟨h133, fun h12 => ?_⟩
    have hf : 193116 ∣ m :=
      (show Nat.Coprime (12 * 121) 133 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 12 121 by decide).mul_dvd_of_dvd_of_dvd h12 h121) h133
    have hsa : sigma 1 (12 * 121) = 3724 := mult (by decide) sigma12 sigma121
    exact too_abundant hm (by decide) hf
      (mult (a := 12 * 121) (b := 133) (by decide) hsa sigma133) (by decide)
  · intro h
    have h183 : 183 ∣ m :=
      forced (d := 4) hm (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by decide) (by decide)
    refine ⟨h183, fun h32 => ?_⟩
    have hpow : 11 ^ 3 ∣ m := by
      apply ((show Nat.Prime 11 by decide).pow_dvd_iff_le_factorization hm.1.ne').mpr
      change 3 ≤ e
      omega
    have hf : 7794336 ∣ m :=
      (show Nat.Coprime (32 * 1331) 183 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 32 1331 by decide).mul_dvd_of_dvd_of_dvd h32 hpow) h183
    have hsa : sigma 1 (32 * 1331) = 92232 := mult (by decide) sigma32 sigma1331
    exact too_abundant hm (by decide) hf
      (mult (a := 32 * 1331) (b := 183) (by decide) hsa sigma183) (by decide)
  · intro h
    have h5 : 5 ∣ m :=
      forced (d := 5) hm (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) (by decide) (by decide)
    refine ⟨h5, fun h12 => ?_⟩
    have hf : 7260 ∣ m :=
      (show Nat.Coprime (12 * 121) 5 by decide).mul_dvd_of_dvd_of_dvd
        ((show Nat.Coprime 12 121 by decide).mul_dvd_of_dvd_of_dvd h12 h121) h5
    have hsa : sigma 1 (12 * 121) = 3724 := mult (by decide) sigma12 sigma121
    exact too_abundant hm (by decide) hf
      (mult (a := 12 * 121) (b := 5) (by decide) hsa
        (sigma_prime (by decide : Nat.Prime 5))) (by decide)

/-- Exclude the constrained candidates with an even exponent of 11. -/
def H1 : Prop :=
  ∀ m : ℕ, IsA m → 121 ∣ m → m.factorization 11 % 2 = 0 → constraints m → False

/-- Exclude the constrained candidates with an odd exponent of 11. -/
def H2 : Prop :=
  ∀ m : ℕ, IsA m → 121 ∣ m → m.factorization 11 % 2 = 1 → constraints m → False

theorem main : H1 → H2 → OMA.R_oeis_a347261_R1.H1 := by
  intro he ho m hm h121
  have hc := derive_constraints hm h121
  by_cases h : m.factorization 11 % 2 = 0
  · exact he m hm h121 h hc
  · exact ho m hm h121 (by omega) hc

end OMA.R_oeis_a347261_R1_H1_R1
