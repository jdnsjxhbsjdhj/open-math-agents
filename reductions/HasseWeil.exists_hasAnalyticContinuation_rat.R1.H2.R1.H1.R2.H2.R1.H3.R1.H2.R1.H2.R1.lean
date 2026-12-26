import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2`
(residual mod-3 modularity for globally minimal semistable integral elliptic curves over `ℚ` with
irreducible mod-3 representation) to four classical pillars:

1. `H1`: Existence of the weight-1 level-3 Eisenstein / hexagonal theta series `E_{1, χ_{-3}}`
   on `Γ₁(3)` with constant term `1` and all higher `q`-expansion coefficients divisible by `3`.
2. `H2`: Langlands-Tunnell weight-1 cusp form modularity with nebentypus `χ_{-3}` at level `K`
   (`3 ∣ K`, prime support dividing `3 * N`).
3. `H3`: Deligne-Serre lifting lemma for weight-2 cusp forms on `Γ₀(K)` (lifting a nonzero mod-3
   Hecke eigenform with integral coefficients to a characteristic-0 normalized weight-2 eigenform
   of level `M₀ ∣ K`).
4. `H4`: Ribet level-lowering at `p = 3` for semistable elliptic curves with irreducible mod-3
   representation (lowering level `M₀` supported on `3 * N` to `M ∣ N`).

Unconditionally in `main`, we prove:
- every weight-1 modular form on `Γ₁(3)` automatically transforms under `Γ₀(3)` by the quadratic
  character `χ_{-3}(d) = (-3 / d)`;
- multiplying the Langlands-Tunnell weight-1 cusp form `h` by `E_{1, χ_{-3}}` produces a weight-2
  cusp form `F = h * E₁` on `Γ₀(K)` with integral Fourier coefficients in the same subring `A`;
- `F` is congruent to `h` modulo `3` at every Fourier coefficient `n : ℕ`;
- because `χ_{-3}(p) ≡ p (mod 3)`, the weight-1 Hecke recurrence for `h` with nebentypus `χ_{-3}`
  transfers unconditionally to the exact mod-3 weight-2 Hecke eigenrelation for `F` at every prime
  `p ∤ K`, feeding directly into Deligne-Serre lifting and Ribet level-lowering.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups ModularForm

private lemma chi3_mod_three_cases {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 3) :
    γ 1 1 % 3 = 1 ∨ γ 1 1 % 3 = 2 := by
  have hc : (γ 1 0 : ZMod 3) = 0 := Gamma0_mem.mp hγ
  have hdet : (γ.1.det : ZMod 3) = 1 := by simp [γ.prop]
  rw [Matrix.det_fin_two] at hdet
  simp only [Int.cast_sub, Int.cast_mul, hc, mul_zero, sub_zero] at hdet
  have hd_ne : (γ 1 1 : ZMod 3) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have hndvd : ¬ ((3 : ℤ) ∣ γ 1 1) := by
    intro hdvd
    exact hd_ne ((ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1) 3).mpr hdvd)
  have hmod : γ 1 1 % 3 ≠ 0 := fun h0 => hndvd (Int.dvd_of_emod_eq_zero h0)
  omega

private lemma chi3_sq_eq_one_of_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 3) :
    ((if γ 1 1 % 3 = 1 then (1 : ℤ) else if γ 1 1 % 3 = 2 then -1 else 0) : ℂ) *
      ((if γ 1 1 % 3 = 1 then (1 : ℤ) else if γ 1 1 % 3 = 2 then -1 else 0) : ℂ) = 1 := by
  rcases chi3_mod_three_cases hγ with h1 | h2
  · simp [h1]
  · simp [h2]

private lemma chi3_cast_zmod (d : ℤ) :
    (((if d % 3 = 1 then (1 : ℤ) else if d % 3 = 2 then -1 else 0) : ℤ) : ZMod 3) =
      (d : ZMod 3) := by
  have hdiv : d = 3 * (d / 3) + d % 3 := by omega
  have h3z : (3 : ZMod 3) = 0 := by decide
  have hrem : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  · rw [if_neg (by omega), if_neg (by omega)]
    conv_rhs => rw [hdiv, h0]
    push_cast
    simp [h3z]
  · rw [if_pos h1]
    conv_rhs => rw [hdiv, h1]
    push_cast
    simp [h3z]
  · rw [if_neg (by omega), if_pos h2]
    conv_rhs => rw [hdiv, h2]
    push_cast
    rw [h3z, zero_mul, zero_add]
    decide

private lemma chi3_cast_algClosure [Fact (Nat.Prime 3)] (p : ℕ) :
    (((if (p : ℤ) % 3 = 1 then (1 : ℤ) else if (p : ℤ) % 3 = 2 then -1 else 0) : ℤ) :
      AlgebraicClosure (ZMod 3)) = (p : AlgebraicClosure (ZMod 3)) := by
  have hz := chi3_cast_zmod (p : ℤ)
  have h := congrArg (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) hz
  simp only [map_intCast, Int.cast_natCast] at h
  exact h

private lemma gamma0_le_gamma0_three {K : ℕ} (h3K : 3 ∣ K) : Gamma0 K ≤ Gamma0 3 := by
  intro γ hγ
  rw [Gamma0_mem] at hγ ⊢
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact dvd_trans (Int.ofNat_dvd.mpr h3K) hγ

private lemma slash_neg_one_weight_one (f : ℍ → ℂ) :
    f ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • f := by
  ext τ
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul]
  have hsmul : (-1 : SL(2, ℤ)) • τ = τ := by
    apply UpperHalfPlane.ext
    simp
  have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [hsmul, hden]
  norm_num

private lemma weight_one_gamma1_three_char
    (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 3) :
    (E₁ : ℍ → ℂ) ∣[(1 : ℤ)] γ =
      ((if γ 1 1 % 3 = 1 then (1 : ℤ) else if γ 1 1 % 3 = 2 then -1 else 0) : ℂ) •
        (E₁ : ℍ → ℂ) := by
  have hc : (γ 1 0 : ZMod 3) = 0 := Gamma0_mem.mp hγ
  have hdet : (γ.1.det : ZMod 3) = 1 := by simp [γ.prop]
  rw [Matrix.det_fin_two] at hdet
  simp only [Int.cast_sub, Int.cast_mul, hc, mul_zero, sub_zero] at hdet
  rcases chi3_mod_three_cases hγ with h1 | h2
  · have hd1 : (γ 1 1 : ZMod 3) = 1 := by
      have := chi3_cast_zmod (γ 1 1)
      rw [if_pos h1] at this
      simpa using this.symm
    have ha1 : (γ 0 0 : ZMod 3) = 1 := by simpa [hd1] using hdet
    have hmem : γ ∈ Gamma1 3 := (Gamma1_mem 3 γ).mpr ⟨ha1, hd1, hc⟩
    have hinv : (E₁ : ℍ → ℂ) ∣[(1 : ℤ)] γ = (E₁ : ℍ → ℂ) :=
      E₁.slash_action_eq' (mapGL ℝ γ) ⟨γ, hmem, rfl⟩
    rw [if_pos h1, Int.cast_one, one_smul]
    exact hinv
  · have hd2 : (γ 1 1 : ZMod 3) = -1 := by
      have := chi3_cast_zmod (γ 1 1)
      rw [if_neg (by omega), if_pos h2] at this
      simpa using this.symm
    have ha2 : (γ 0 0 : ZMod 3) = -1 := by
      have hneg := congrArg Neg.neg hdet
      simpa [hd2] using hneg
    have hmem_neg : -γ ∈ Gamma1 3 := by
      rw [Gamma1_mem]
      refine ⟨?_, ?_, ?_⟩
      · change ((-(γ 0 0) : ℤ) : ZMod 3) = 1
        simp [ha2]
      · change ((-(γ 1 1) : ℤ) : ZMod 3) = 1
        simp [hd2]
      · change ((-(γ 1 0) : ℤ) : ZMod 3) = 0
        simp [hc]
    have hinv_neg : (E₁ : ℍ → ℂ) ∣[(1 : ℤ)] (-γ) = (E₁ : ℍ → ℂ) :=
      E₁.slash_action_eq' (mapGL ℝ (-γ)) ⟨-γ, hmem_neg, rfl⟩
    have hdecomp : γ = (-γ) * (-1 : SL(2, ℤ)) := by simp
    rw [if_neg (by omega), if_pos h2]
    conv_lhs => rw [hdecomp]
    rw [SlashAction.slash_mul, hinv_neg, slash_neg_one_weight_one]

private lemma exists_mulWeightOneToGamma0 {K : ℕ} [NeZero K] (h3K : 3 ∣ K)
    (h : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (hh_char : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
      (h : ℍ → ℂ) ∣[(1 : ℤ)] γ =
        ((if γ 1 1 % 3 = 1 then (1 : ℤ) else if γ 1 1 % 3 = 2 then -1 else 0) : ℂ) •
          (h : ℍ → ℂ))
    (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1) :
    ∃ F : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2,
      qExpansion 1 F = qExpansion 1 h * qExpansion 1 E₁ := by
  let F : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2 := {
    toFun := (h : ℍ → ℂ) * (E₁ : ℍ → ℂ)
    slash_action_eq' := fun g hg => by
      obtain ⟨γ, hγ, rfl⟩ := hg
      change ((h : ℍ → ℂ) * (E₁ : ℍ → ℂ)) ∣[(1 : ℤ) + (1 : ℤ)] γ = (h : ℍ → ℂ) * (E₁ : ℍ → ℂ)
      rw [ModularForm.mul_slash_SL2, hh_char γ hγ,
        weight_one_gamma1_three_char E₁ γ (gamma0_le_gamma0_three h3K hγ)]
      ext τ
      have hsq := chi3_sq_eq_one_of_gamma0 (gamma0_le_gamma0_three h3K hγ)
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (h τ * E₁ τ) * hsq
    holo' := h.holo'.mul E₁.holo'
    zero_at_cusps' := fun {c} hc γ hγ => by
      have hc1 : IsCusp c ((Gamma1 K).map (mapGL ℝ)) :=
        (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)
      have hc3 : IsCusp c ((Gamma1 3).map (mapGL ℝ)) :=
        (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
          ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)
      have hprod :=
        ((h.zero_at_cusps' hc1 γ hγ).mul_boundedAtFilter (E₁.bdd_at_cusps' hc3 γ hγ)).smul
          |(γ.det : ℝ)|
      change IsZeroAtImInfty (((h : ℍ → ℂ) * (E₁ : ℍ → ℂ)) ∣[(1 : ℤ) + (1 : ℤ)] γ)
      rw [ModularForm.mul_slash]
      exact hprod
  }
  refine ⟨F, ?_⟩
  have h1K : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma1 K]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  have h13 : (1 : ℝ) ∈ ((Gamma1 3).map (mapGL ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma1 3]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  exact UpperHalfPlane.qExpansion_mul
    (ModularFormClass.analyticAt_cuspFunction_zero h zero_lt_one h1K)
    (ModularFormClass.analyticAt_cuspFunction_zero E₁ zero_lt_one h13)

private lemma cuspForm_gamma1_coeff_zero {K : ℕ} [NeZero K]
    (h : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) :
    (qExpansion 1 h).coeff 0 = 0 := by
  have h1K : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma1 K]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  rw [UpperHalfPlane.qExpansion_coeff_zero zero_lt_one
    (ModularFormClass.analyticAt_cuspFunction_zero h zero_lt_one h1K)
    (SlashInvariantFormClass.periodic_comp_ofComplex h h1K)]
  exact (CuspFormClass.zero_at_infty h).valueAtInfty_eq_zero

private lemma int_cast_mem_subring (A : Subring ℂ) (m : ℤ) : (m : ℂ) ∈ A := by
  have h : ((Int.castRingHom A m : A) : ℂ) = (m : ℂ) := map_intCast A.subtype m
  rw [← h]
  exact (Int.castRingHom A m).2

private lemma coeff_mul_isIntegral {f g : PowerSeries ℂ}
    (hf : ∀ n : ℕ, IsIntegral ℤ (f.coeff n))
    (hg0 : g.coeff 0 = 1)
    (hg : ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, g.coeff n = (3 * k : ℂ)) (n : ℕ) :
    IsIntegral ℤ ((f * g).coeff n) := by
  rw [PowerSeries.coeff_mul]
  refine IsIntegral.sum _ fun x _ => ?_
  refine IsIntegral.mul (hf x.1) ?_
  rcases Nat.eq_zero_or_pos x.2 with h0 | hpos
  · rw [h0, hg0]
    exact isIntegral_one
  · obtain ⟨k, hk⟩ := hg x.2 hpos
    rw [hk]
    exact IsIntegral.mul (isIntegral_intCast 3) (isIntegral_intCast k)

private lemma coeff_mul_mem_subring {f g : PowerSeries ℂ} {A : Subring ℂ}
    (hfA : ∀ n : ℕ, f.coeff n ∈ A)
    (hg0 : g.coeff 0 = 1)
    (hg : ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, g.coeff n = (3 * k : ℂ)) (n : ℕ) :
    (f * g).coeff n ∈ A := by
  rw [PowerSeries.coeff_mul]
  refine A.sum_mem fun x _ => A.mul_mem (hfA x.1) ?_
  rcases Nat.eq_zero_or_pos x.2 with h0 | hpos
  · rw [h0, hg0]
    exact A.one_mem
  · obtain ⟨k, hk⟩ := hg x.2 hpos
    rw [hk]
    have h3 : (3 : ℂ) ∈ A := by
      have := int_cast_mem_subring A 3
      norm_cast at this
    exact A.mul_mem h3 (int_cast_mem_subring A k)

private lemma map_coeff_mul_eq [Fact (Nat.Prime 3)] {f g : PowerSeries ℂ} {A : Subring ℂ}
    (hfA : ∀ n : ℕ, f.coeff n ∈ A)
    (hg0 : g.coeff 0 = 1)
    (hg : ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, g.coeff n = (3 * k : ℂ))
    (φ : A →+* AlgebraicClosure (ZMod 3)) (n : ℕ) :
    φ ⟨(f * g).coeff n, coeff_mul_mem_subring hfA hg0 hg n⟩ = φ ⟨f.coeff n, hfA n⟩ := by
  have hgA : ∀ m : ℕ, g.coeff m ∈ A := fun m => by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [hg0]; exact A.one_mem
    · obtain ⟨k, hk⟩ := hg m hpos
      rw [hk]
      have h3 : (3 : ℂ) ∈ A := by
        have := int_cast_mem_subring A 3
        norm_cast at this
      exact A.mul_mem h3 (int_cast_mem_subring A k)
  have hsum_eq : (⟨(f * g).coeff n, coeff_mul_mem_subring hfA hg0 hg n⟩ : A) =
      ∑ i ∈ Finset.range (n + 1),
        (⟨f.coeff i, hfA i⟩ : A) * (⟨g.coeff (n - i), hgA (n - i)⟩ : A) := by
    apply Subtype.ext
    simp only [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul]
  rw [hsum_eq, map_sum]
  rw [Finset.sum_eq_single n]
  · have h1 : (⟨g.coeff (n - n), hgA (n - n)⟩ : A) = 1 := Subtype.ext (by simp [hg0])
    rw [map_mul, h1, map_one, mul_one]
  · intro i hi hne
    have hlt : i < n := by
      have := Finset.mem_range.mp hi
      omega
    obtain ⟨k, hk⟩ := hg (n - i) (by omega)
    have hzk : (⟨g.coeff (n - i), hgA (n - i)⟩ : A) = (3 : A) * (k : A) := by
      apply Subtype.ext
      push_cast
      exact hk
    have h3zero : φ (3 : A) = 0 := by
      rw [map_ofNat]
      have h3z : (3 : ZMod 3) = 0 := rfl
      have h3a := congrArg (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) h3z
      simpa [map_ofNat] using h3a
    rw [map_mul, hzk, map_mul, h3zero, zero_mul, mul_zero]
  · intro hnot
    exfalso
    exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma weight_one_hecke_coeff_rel {c : ℕ → ℂ} {p : ℕ} (hp : p.Prime) {χ : ℂ}
    (hc0 : c 0 = 0)
    (hmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hrec : ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - χ * c (p ^ k))
    (n : ℕ) :
    c (p * n) + (if p ∣ n then χ * c (n / p) else 0) = c p * c n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [hc0]
  · set k := n.factorization p
    set m := n / p ^ k
    have hn_eq : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn_pos.ne'
    have hcop_pm : p.Coprime m := hp.coprime_iff_not_dvd.mpr hpm
    cases hk : k with
    | zero =>
      rw [hk] at hn_eq
      have hmn : m = n := by simpa using hn_eq
      have hpn : ¬ p ∣ n := hmn ▸ hpm
      have hcop_pn : p.Coprime n := hmn ▸ hcop_pm
      simp only [hpn, ↓reduceIte, add_zero]
      exact hmul p n hcop_pn
    | succ j =>
      rw [hk] at hn_eq
      have hpdvd : p ∣ n := by
        rw [← hn_eq, pow_succ']
        exact ⟨p ^ j * m, by ring⟩
      have hdiv : n / p = p ^ j * m := by
        have hmul_eq : p * (p ^ j * m) = n := by
          rw [← hn_eq, pow_succ']
          ring
        rw [← hmul_eq, Nat.mul_div_right _ hp.pos]
      have hpn_eq : p * n = p ^ (j + 2) * m := by
        rw [← hn_eq]
        ring
      have hcop_j : (p ^ j).Coprime m := hcop_pm.pow_left j
      have hcop_j1 : (p ^ (j + 1)).Coprime m := hcop_pm.pow_left (j + 1)
      have hcop_j2 : (p ^ (j + 2)).Coprime m := hcop_pm.pow_left (j + 2)
      simp only [hpdvd, ↓reduceIte]
      rw [hpn_eq, hdiv, ← hn_eq, hmul _ _ hcop_j2, hmul _ _ hcop_j1, hmul _ _ hcop_j, hrec j]
      ring

/-- Pillar 1: Existence of the weight-1 level-3 Eisenstein / hexagonal theta series
`E_{1, χ_{-3}}` on `Γ₁(3)` with constant term `1` and all higher `q`-expansion coefficients
divisible by `3`. -/
def H1 : Prop :=
  ∃ E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1,
    (qExpansion 1 E₁).coeff 0 = 1 ∧
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, (qExpansion 1 E₁).coeff n = (3 * k : ℂ)

/-- Pillar 2 (Langlands-Tunnell): weight-1 cusp form modularity with nebentypus `χ_{-3}` for
globally minimal semistable elliptic curves over `ℚ` with irreducible mod-3 representation. -/
def H2 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let ap (p : ℕ) : ℤ := (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    ∃ K : ℕ, 0 < K ∧ 3 ∣ K ∧ (∀ p : ℕ, p.Prime → p ∣ K → p ∣ 3 * N) ∧
      ∃ h : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
        (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
          (h : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (h : ℍ → ℂ)) ∧
        (qExpansion 1 h).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (qExpansion 1 h).coeff (m * n) = (qExpansion 1 h).coeff m * (qExpansion 1 h).coeff n) ∧
        (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ k : ℕ,
          (qExpansion 1 h).coeff (p ^ (k + 2)) =
            (qExpansion 1 h).coeff p * (qExpansion 1 h).coeff (p ^ (k + 1)) -
              (chi3 p : ℂ) * (qExpansion 1 h).coeff (p ^ k)) ∧
        (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 h).coeff n)) ∧
        ∃ (A : Subring ℂ) (hA : ∀ n : ℕ, (qExpansion 1 h).coeff n ∈ A)
          (φ : A →+* AlgebraicClosure (ZMod 3)),
          ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            φ ⟨(qExpansion 1 h).coeff p, hA p⟩ = (ap p : AlgebraicClosure (ZMod 3))

/-- Pillar 3 (Deligne-Serre lifting lemma): any weight-2 cusp form on `Γ₀(K)` with integral
`q`-expansion coefficients that is a nonzero mod-3 Hecke eigenform at all primes `p ∤ K` lifts
to a characteristic-0 normalized weight-2 Hecke eigenform of level `M₀ ∣ K` with the same mod-3
Hecke eigenvalues at all primes `p ∤ K`. -/
def H3 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eig (M : ℕ) (h : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) : Prop :=
    let c := fun n => (qExpansion 1 h).coeff n
    c 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
    (∀ p : ℕ, p.Prime → p ∣ M → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k))
  ∀ (K : ℕ), 0 < K →
    ∀ (F : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2),
      let c := fun n => (qExpansion 1 F).coeff n
      (∀ n : ℕ, IsIntegral ℤ (c n)) →
      ∀ (A : Subring ℂ) (hA : ∀ n : ℕ, c n ∈ A) (φ : A →+* AlgebraicClosure (ZMod 3)),
        φ ⟨c 1, hA 1⟩ = 1 →
        (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ n : ℕ,
          φ ⟨c (p * n), hA (p * n)⟩ +
            (if p ∣ n then (p : AlgebraicClosure (ZMod 3)) * φ ⟨c (n / p), hA (n / p)⟩ else 0) =
            φ ⟨c p, hA p⟩ * φ ⟨c n, hA n⟩) →
        ∃ M₀ : ℕ, 0 < M₀ ∧ M₀ ∣ K ∧
          ∃ g₀ : CuspForm ((Gamma0 M₀).map (mapGL ℝ)) 2,
            eig M₀ g₀ ∧
            (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 g₀).coeff n)) ∧
            ∃ (A₀ : Subring ℂ) (hA₀ : ∀ n : ℕ, (qExpansion 1 g₀).coeff n ∈ A₀)
              (φ₀ : A₀ →+* AlgebraicClosure (ZMod 3)),
              ∀ p : ℕ, p.Prime → ¬ p ∣ K →
                φ₀ ⟨(qExpansion 1 g₀).coeff p, hA₀ p⟩ = φ ⟨c p, hA p⟩

/-- Pillar 4 (Ribet level-lowering at `p = 3`): for a globally minimal semistable elliptic curve
over `ℚ` with irreducible mod-3 representation and conductor `N = rad(|W.Δ|)`, any characteristic-0
weight-2 cusp eigenform of level `M₀` (supported on primes dividing `3 * N`) matching `ap p` mod 3
away from `3 * N` lowers to a weight-2 cusp eigenform of level `M ∣ N` matching `ap p` mod 3 away
from `3 * N`. -/
def H4 : Prop :=
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let eig (M : ℕ) (h : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) : Prop :=
    let c := fun n => (qExpansion 1 h).coeff n
    c 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
    (∀ p : ℕ, p.Prime → p ∣ M → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k))
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let ap (p : ℕ) : ℤ := (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    ∀ (M₀ : ℕ), 0 < M₀ → (∀ p : ℕ, p.Prime → p ∣ M₀ → p ∣ 3 * N) →
      ∀ (g₀ : CuspForm ((Gamma0 M₀).map (mapGL ℝ)) 2),
        eig M₀ g₀ →
        (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 g₀).coeff n)) →
        (∃ (A₀ : Subring ℂ) (hA₀ : ∀ n : ℕ, (qExpansion 1 g₀).coeff n ∈ A₀)
          (φ₀ : A₀ →+* AlgebraicClosure (ZMod 3)),
          ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            φ₀ ⟨(qExpansion 1 g₀).coeff p, hA₀ p⟩ = (ap p : AlgebraicClosure (ZMod 3))) →
        ∃ M : ℕ, 0 < M ∧ M ∣ N ∧
          ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
            eig M g ∧
            (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 g).coeff n)) ∧
            ∃ (A : Subring ℂ) (hA : ∀ n : ℕ, (qExpansion 1 g).coeff n ∈ A)
              (φ : A →+* AlgebraicClosure (ZMod 3)),
              ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
                φ ⟨(qExpansion 1 g).coeff p, hA p⟩ = (ap p : AlgebraicClosure (ZMod 3))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro hE1 hLT hDS hRibet
  dsimp only [OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1.H2]
  intro W hΔ hcop hno3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨E₁, hE1_0, hE1_pos⟩ := hE1
  obtain ⟨K, hK_pos, h3K, hK_supp, h, hh_char, hc1, hcmul, hcrec, hcint, A, hAh, φ, hφ_ap⟩ :=
    hLT W hΔ hcop hno3
  have : NeZero K := ⟨hK_pos.ne'⟩
  have hh_char' : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
      (h : ℍ → ℂ) ∣[(1 : ℤ)] γ =
        ((if γ 1 1 % 3 = 1 then (1 : ℤ) else if γ 1 1 % 3 = 2 then -1 else 0) : ℂ) •
          (h : ℍ → ℂ) := fun γ hγ => by
    simpa using hh_char γ hγ
  obtain ⟨F, hqF⟩ := exists_mulWeightOneToGamma0 h3K h hh_char' E₁
  have hF_int : ∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 F).coeff n) := fun n => by
    rw [hqF]
    exact coeff_mul_isIntegral hcint hE1_0 hE1_pos n
  have hAF : ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ A := fun n => by
    rw [hqF]
    exact coeff_mul_mem_subring hAh hE1_0 hE1_pos n
  have hφ_eq : ∀ n : ℕ,
      φ ⟨(qExpansion 1 F).coeff n, hAF n⟩ = φ ⟨(qExpansion 1 h).coeff n, hAh n⟩ := fun n => by
    have hsub : (⟨(qExpansion 1 F).coeff n, hAF n⟩ : A) =
        ⟨(qExpansion 1 h * qExpansion 1 E₁).coeff n,
          coeff_mul_mem_subring hAh hE1_0 hE1_pos n⟩ :=
      Subtype.ext (by simp [hqF])
    rw [hsub]
    exact map_coeff_mul_eq hAh hE1_0 hE1_pos φ n
  have hF1 : φ ⟨(qExpansion 1 F).coeff 1, hAF 1⟩ = 1 := by
    rw [hφ_eq 1]
    have h1A : (⟨(qExpansion 1 h).coeff 1, hAh 1⟩ : A) = 1 := Subtype.ext hc1
    rw [h1A, map_one]
  have hc0 : (qExpansion 1 h).coeff 0 = 0 := cuspForm_gamma1_coeff_zero h
  have hF_eig : ∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ n : ℕ,
      φ ⟨(qExpansion 1 F).coeff (p * n), hAF (p * n)⟩ +
        (if p ∣ n then (p : AlgebraicClosure (ZMod 3)) *
          φ ⟨(qExpansion 1 F).coeff (n / p), hAF (n / p)⟩ else 0) =
        φ ⟨(qExpansion 1 F).coeff p, hAF p⟩ * φ ⟨(qExpansion 1 F).coeff n, hAF n⟩ := by
    intro p hp hpK n
    rw [hφ_eq (p * n), hφ_eq p, hφ_eq n]
    have hrel := weight_one_hecke_coeff_rel (c := fun m => (qExpansion 1 h).coeff m) hp hc0 hcmul
      (hcrec p hp hpK) n
    by_cases hpn : p ∣ n
    · simp only [hpn, ↓reduceIte] at hrel ⊢
      rw [hφ_eq (n / p)]
      let χp : ℤ := if (p : ℤ) % 3 = 1 then 1 else if (p : ℤ) % 3 = 2 then -1 else 0
      have hchiA : (χp : ℂ) ∈ A := int_cast_mem_subring A χp
      have hsub :
          (⟨(qExpansion 1 h).coeff (p * n), hAh (p * n)⟩ : A) +
            (⟨(χp : ℂ), hchiA⟩ : A) * ⟨(qExpansion 1 h).coeff (n / p), hAh (n / p)⟩ =
          ⟨(qExpansion 1 h).coeff p, hAh p⟩ * ⟨(qExpansion 1 h).coeff n, hAh n⟩ := by
        apply Subtype.ext
        simpa [χp] using hrel
      have hmap := congrArg φ hsub
      rw [map_add, map_mul, map_mul] at hmap
      have hchi_map : φ ⟨(χp : ℂ), hchiA⟩ = (p : AlgebraicClosure (ZMod 3)) := by
        have hcast : (⟨(χp : ℂ), hchiA⟩ : A) = (χp : A) := by
          apply Subtype.ext
          simp
        rw [hcast, map_intCast]
        exact chi3_cast_algClosure p
      rw [hchi_map] at hmap
      exact hmap
    · simp only [hpn, ↓reduceIte, add_zero] at hrel ⊢
      have hsub : (⟨(qExpansion 1 h).coeff (p * n), hAh (p * n)⟩ : A) =
          ⟨(qExpansion 1 h).coeff p, hAh p⟩ * ⟨(qExpansion 1 h).coeff n, hAh n⟩ := by
        apply Subtype.ext
        simpa using hrel
      have hmap := congrArg φ hsub
      rwa [map_mul] at hmap
  obtain ⟨M₀, hM₀_pos, hM₀_dvd, g₀, hg₀_eig, hg₀_int, A₀, hA₀, φ₀, hφ₀_eq⟩ :=
    hDS K hK_pos F hF_int A hAF φ hF1 hF_eig
  have hM₀_supp : ∀ p : ℕ, p.Prime → p ∣ M₀ → p ∣ 3 * ∏ q ∈ W.Δ.natAbs.primeFactors, q :=
    fun p hp hpM₀ => hK_supp p hp (dvd_trans hpM₀ hM₀_dvd)
  have hg₀_ap : ∃ (A₀ : Subring ℂ) (hA₀ : ∀ n : ℕ, (qExpansion 1 g₀).coeff n ∈ A₀)
      (φ₀ : A₀ →+* AlgebraicClosure (ZMod 3)),
      ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * ∏ q ∈ W.Δ.natAbs.primeFactors, q →
        φ₀ ⟨(qExpansion 1 g₀).coeff p, hA₀ p⟩ =
          (((p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) :
            AlgebraicClosure (ZMod 3)) := by
    refine ⟨A₀, hA₀, φ₀, fun p hp hp3N => ?_⟩
    have hpK : ¬ p ∣ K := fun h => hp3N (hK_supp p hp h)
    rw [hφ₀_eq p hp hpK, hφ_eq p]
    exact hφ_ap p hp hp3N
  exact hRibet W hΔ hcop hno3 M₀ hM₀_pos hM₀_supp g₀ hg₀_eig hg₀_int hg₀_ap

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1
