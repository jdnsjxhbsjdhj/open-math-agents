import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1.H1`
(mod-3 residual modularity in weight 2 on `Gamma0 M` for semistable integral short Weierstrass
elliptic curves over `ℚ` without a rational 3-isogeny) to four clean pillars:

1. `H1`: Weight-1 Langlands-Tunnell residual modularity: existence of a normalized weight-1 cusp
   form `g₁` on `Gamma1 M` (`3 ∣ M`) with `Gamma0 M`-nebentypus `χ₋₃` and `ℤ[√(-2)]`-integral
   Fourier coefficients matching `E.LFunction p` modulo `1 + √(-2)`.
2. `H2`: Existence of the weight-1 Eisenstein / hexagonal theta series `E₁ = θ_{A₂}` on `Gamma0 3`
   with character `χ₋₃`, constant term `1`, and higher coefficients divisible by `3`.
3. `H3`: Finite-dimensionality of `CuspForm ((Gamma0 M).map (mapGL ℝ)) 2` and closure under the
   weight-2 Hecke operators `T_p` for primes `p ∤ M`.
4. `H4`: Deligne-Serre mod-3 lifting lemma over `ℤ[√(-2)]` for commuting linear operators on a
   finite-dimensional `ℂ`-vector space.

Unconditionally in `main`, we construct the weight-2 cusp form `h = g₁ * E₁` on `Gamma0 M`, prove
its `q`-expansion integrality and mod-3 congruence to `g₁`, derive the exact `q`-expansion action
and pairwise commutativity of weight-2 Hecke operators `T_p`, prove that `h` is a mod-`(1+√(-2))`
Hecke eigenform matching `E.LFunction p (mod 3)`, and apply `H4` to obtain the weight-2 eigenform.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup Filter OnePoint
open scoped Classical ModularForm Topology MatrixGroups

private lemma zsqrt2_eq_iff {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℂ) + (b₁ : ℂ) * (Complex.I * Real.sqrt 2) =
      (a₂ : ℂ) + (b₂ : ℂ) * (Complex.I * Real.sqrt 2)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.intCast_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero,
    Complex.add_im, Complex.intCast_im, Complex.mul_im, one_mul, zero_add] at hre him
  have ha : a₁ = a₂ := by exact_mod_cast hre
  have hsqrt : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hbR : (b₁ : ℝ) = (b₂ : ℝ) := mul_right_cancel₀ hsqrt him
  have hb : b₁ = b₂ := by exact_mod_cast hbR
  exact ⟨ha, hb⟩

private lemma mul_slash_GL (f₁ f₂ : ℍ → ℂ) (g : GL (Fin 2) ℝ) :
    (fun τ => f₁ τ * f₂ τ) ∣[(2 : ℤ)] g =
      ((|g.det.val| : ℝ) : ℂ) • (fun τ => (f₁ ∣[(1 : ℤ)] g) τ * (f₂ ∣[(1 : ℤ)] g) τ) := by
  ext τ
  simp only [ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul, map_mul]
  have hpow : (denom g τ : ℂ) ^ (-(2 : ℤ)) =
      (denom g τ : ℂ) ^ (-(1 : ℤ)) * (denom g τ : ℂ) ^ (-(1 : ℤ)) := by
    rw [← zpow_add₀ (denom_ne_zero g τ)]
    norm_num
  rw [hpow]
  norm_num
  ring

private lemma mul_slash_SL (f₁ f₂ : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (fun τ => f₁ τ * f₂ τ) ∣[(2 : ℤ)] (mapGL ℝ γ) =
      fun τ => (f₁ ∣[(1 : ℤ)] (mapGL ℝ γ)) τ * (f₂ ∣[(1 : ℤ)] (mapGL ℝ γ)) τ := by
  rw [mul_slash_GL]
  ext τ
  simp [Pi.smul_apply, Matrix.SpecialLinearGroup.det_mapGL]

private lemma isZeroAtImInfty_mul_isBoundedAtImInfty {f₁ f₂ : ℍ → ℂ}
    (h1 : IsZeroAtImInfty f₁) (h2 : IsBoundedAtImInfty f₂) :
    IsZeroAtImInfty (fun τ => f₁ τ * f₂ τ) :=
  Filter.ZeroAtFilter.mul_boundedAtFilter h1 h2

private def mulCuspModular {M : ℕ} [NeZero M] (h3M : 3 ∣ M)
    (g₁ : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1)
    (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)
    (hg₁ : ∀ γ ∈ Gamma0 M,
      (g₁ : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (g₁ : ℍ → ℂ))
    (hE₁ : ∀ γ ∈ Gamma0 3,
      (E₁ : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (E₁ : ℍ → ℂ)) :
    CuspForm ((Gamma0 M).map (mapGL ℝ)) 2 where
  toFun := fun τ => g₁ τ * E₁ τ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    have hγ3 : γ ∈ Gamma0 3 := by
      rw [SetLike.mem_coe, Gamma0_mem] at hγ
      rw [Gamma0_mem]
      have hdvd : ((M : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) M).mp hγ
      have h3dvd : ((3 : ℕ) : ℤ) ∣ γ 1 0 := dvd_trans (Int.ofNat_dvd.mpr h3M) hdvd
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) 3).mpr h3dvd
    rw [mul_slash_SL, hg₁ γ hγ, hE₁ γ hγ3]
    ext τ
    simp only [Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  holo' := g₁.holo'.mul E₁.holo'
  zero_at_cusps' := by
    intro c hc
    have hc_sl : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (𝒢 := (Gamma0 M).map (mapGL ℝ))).mp hc
    have hc1 : IsCusp c ((Gamma1 M).map (mapGL ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (𝒢 := (Gamma1 M).map (mapGL ℝ))).mpr hc_sl
    have hc3 : IsCusp c ((Gamma1 3).map (mapGL ℝ)) :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (𝒢 := (Gamma1 3).map (mapGL ℝ))).mpr hc_sl
    have hz := g₁.zero_at_cusps' hc1
    have hb := E₁.bdd_at_cusps' hc3
    intro g hg
    rw [mul_slash_GL]
    have hprod := isZeroAtImInfty_mul_isBoundedAtImInfty (hz g hg) (hb g hg)
    rw [IsZeroAtImInfty, Filter.ZeroAtFilter] at hprod ⊢
    have hmul := hprod.const_mul ((|g.det.val| : ℝ) : ℂ)
    rw [mul_zero] at hmul
    exact hmul

private lemma sum_roots_of_unity {p m : ℕ} (hp : p.Prime) :
    ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
        (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j =
      if p ∣ m then (1 : ℂ) else 0 := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ)) with hζ_def
  by_cases hdvd : p ∣ m
  · obtain ⟨k, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ_def]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (((p * k : ℕ) : ℂ)) / (p : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(k : ℤ), by push_cast; rfl⟩
    simp [hζ1, hp0]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [hζ_def, Complex.exp_eq_one_iff] at h1
      obtain ⟨r, hr⟩ := h1
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : (m : ℂ) = (r : ℂ) * (p : ℂ) := by
        have hmul := congrArg (fun z : ℂ => z * (p : ℂ)) hr
        have hlhs : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          field_simp [hp0]
        have hrhs : (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (p : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * ((r : ℂ) * (p : ℂ)) := by ring
        rw [hlhs, hrhs] at hmul
        exact mul_left_cancel₀ h2piI hmul
      have hm_int : (m : ℤ) = r * (p : ℤ) := by exact_mod_cast hm_eq
      exact hdvd (Int.ofNat_dvd.mp ⟨r, by linarith⟩)
    have hζp : ζ ^ p = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(m : ℤ), by push_cast; rfl⟩
    rw [if_neg hdvd, geom_sum_eq hζne, hζp, sub_self, zero_div, mul_zero]

private lemma hecke_qExpansion_coeff {M p : ℕ} [NeZero M] (hp : p.Prime)
    (f Tf : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2)
    (hTf : ∀ τ : ℍ,
      Tf τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))))
    (n : ℕ) :
    (qExpansion 1 Tf).coeff n =
      (qExpansion 1 f).coeff (p * n) +
        (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n / p) else 0) := by
  let Γ := (Gamma0 M).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 M] at h
  let c : ℕ → ℂ := fun m => (qExpansion 1 f).coeff m
  have hsum_all : ∀ z : ℍ,
      HasSum (fun m : ℕ => c m * (Function.Periodic.qParam (1 : ℝ) z) ^ m) (f z) := by
    intro z
    have hs := ModularForm.hasSum_qExpansion f Γ.strictWidthInfty_pos
      Γ.strictWidthInfty_mem_strictPeriods z
    rwa [strictWidthInfty_Gamma0 M] at hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_inj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab
  have hhas : ∀ τ : ℍ,
      HasSum
        (fun k : ℕ =>
          (c (p * k) + (if p ∣ k then (p : ℂ) * c (k / p) else 0)) •
            (Function.Periodic.qParam (1 : ℝ) τ) ^ k)
        (Tf τ) := by
    intro τ
    rw [hTf τ]
    set q : ℂ := Function.Periodic.qParam (1 : ℝ) τ with hq_def
    have hpart1 :
        HasSum
          (fun k : ℕ => (if p ∣ k then (p : ℂ) * c (k / p) else 0) * q ^ k)
          ((p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
      have him1 : 0 < ((p : ℂ) * (τ : ℂ)).im := by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
        exact mul_pos hp_pos τ.im_pos
      have hq1 : Function.Periodic.qParam (1 : ℝ) (ofComplex ((p : ℂ) * (τ : ℂ))) = q ^ p := by
        rw [hq_def, Function.Periodic.qParam, Function.Periodic.qParam,
          ofComplex_apply_of_im_pos him1, ← Complex.exp_nat_mul]
        congr 1
        simp only [Complex.ofReal_one, div_one]
        ring
      have h1_base : HasSum (fun m : ℕ => (p : ℂ) * c m * q ^ (p * m))
          ((p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
        have hs := (hsum_all (ofComplex ((p : ℂ) * (τ : ℂ)))).mul_left (p : ℂ)
        refine hs.congr_fun fun m => ?_
        rw [hq1, ← pow_mul]
        ring
      have hcomp :
          ((fun k : ℕ => (if p ∣ k then (p : ℂ) * c (k / p) else 0) * q ^ k) ∘
            (fun m : ℕ => p * m)) =
            fun m : ℕ => (p : ℂ) * c m * q ^ (p * m) := by
        funext m
        simp [Nat.mul_div_right m hp.pos]
      rw [← hcomp] at h1_base
      refine (hp_inj.hasSum_iff ?_).mp h1_base
      intro k hk
      have hndvd : ¬ p ∣ k := by
        rintro ⟨m, rfl⟩
        exact hk ⟨m, rfl⟩
      simp [hndvd]
    have hpart2 :
        HasSum
          (fun k : ℕ => c (p * k) * q ^ k)
          (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
      have hsum_j : ∀ j ∈ Finset.range p,
          HasSum
            (fun m : ℕ =>
              c m * (Function.Periodic.qParam (1 : ℝ)
                (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m)
            (f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) :=
        fun j _ => hsum_all _
      have hsum_all_j := (hasSum_sum hsum_j).mul_left ((p : ℂ)⁻¹)
      have hterm_eq : ∀ m : ℕ,
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
              c m * (Function.Periodic.qParam (1 : ℝ)
                (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
            c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
              (if p ∣ m then (1 : ℂ) else 0) := by
        intro m
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have hfactor : ∀ j ∈ Finset.range p,
            c m * (Function.Periodic.qParam (1 : ℝ)
                (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) ^ m =
              (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
                (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j := by
          intro j _
          have him_j : 0 < (((τ : ℂ) + (j : ℂ)) / (p : ℂ)).im := by
            rw [div_eq_mul_inv, Complex.mul_im]
            have hinv_im : ((p : ℂ)⁻¹).im = 0 := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
            have hinv_re : ((p : ℂ)⁻¹).re = (p : ℝ)⁻¹ := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
            rw [hinv_im, hinv_re, mul_zero, zero_add, Complex.add_im, Complex.natCast_im, add_zero]
            exact mul_pos τ.im_pos (inv_pos.mpr hp_pos)
          rw [Function.Periodic.qParam, ofComplex_apply_of_im_pos him_j,
            ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_assoc (c m), ← Complex.exp_add]
          congr 2
          simp only [Complex.ofReal_one, div_one]
          field_simp [hp0]
        rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
        calc ((p : ℂ)⁻¹) *
              ((c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
                ∑ j ∈ Finset.range p,
                  (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j)
            = (c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ))) *
                (((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                  (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (p : ℂ))) ^ j) := by ring
          _ = c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
                (if p ∣ m then (1 : ℂ) else 0) := by rw [sum_roots_of_unity hp]
      have hsum_simp := hsum_all_j.congr_fun fun m => (hterm_eq m).symm
      have hsupp : ∀ m ∉ Set.range (fun k : ℕ => p * k),
          c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
            (if p ∣ m then (1 : ℂ) else 0) = 0 := by
        intro m hm
        have hndvd : ¬ p ∣ m := by
          rintro ⟨k, rfl⟩
          exact hm ⟨k, rfl⟩
        simp [hndvd]
      have hcomp2 := (hp_inj.hasSum_iff hsupp).mpr hsum_simp
      refine hcomp2.congr_fun fun k => ?_
      simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, mul_one]
      congr 1
      rw [hq_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
      congr 1
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      simp only [Complex.ofReal_one, div_one]
      push_cast
      field_simp [hp0]
    refine (hpart1.add hpart2).congr_fun fun k => ?_
    simp only [smul_eq_mul]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique (f := Tf) hh hΓ hhas n).symm

private lemma hecke_coeff_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℕ → ℂ) (n : ℕ) :
    let step (r : ℕ) (d : ℕ → ℂ) (m : ℕ) : ℂ :=
      d (r * m) + if r ∣ m then (r : ℂ) * d (m / r) else 0
    step p (step q c) n = step q (step p c) n := by
  intro step
  by_cases hpq : p = q
  · subst hpq
    rfl
  · have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
    have hmul_comm : q * (p * n) = p * (q * n) := by ring
    dsimp only [step]
    by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
    · have ⟨a, ha⟩ := hpn
      have hqa : q ∣ a := hcop.symm.dvd_of_dvd_mul_left (ha ▸ hqn)
      obtain ⟨b, rfl⟩ := hqa
      have hn : n = p * (q * b) := ha
      have hqpn : q ∣ p * n := dvd_mul_of_dvd_right hqn p
      have hpqn : p ∣ q * n := dvd_mul_of_dvd_right hpn q
      have hqp : q ∣ n / p := by
        rw [hn, Nat.mul_div_right _ hp.pos]
        exact dvd_mul_right q b
      have hpq' : p ∣ n / q := by
        rw [hn, show p * (q * b) = q * (p * b) by ring, Nat.mul_div_right _ hq.pos]
        exact dvd_mul_right p b
      simp only [hpn, hqn, hqpn, hpqn, hqp, hpq', ↓reduceIte]
      have h1 : q * (p * n) = p * (q * n) := hmul_comm
      have h2 : p * n / q = p * (n / q) := by
        rw [hn, show p * (p * (q * b)) = q * (p * (p * b)) by ring,
          Nat.mul_div_right _ hq.pos,
          show p * (q * b) = q * (p * b) by ring,
          Nat.mul_div_right _ hq.pos]
      have h3 : q * n / p = q * (n / p) := by
        rw [hn, show q * (p * (q * b)) = p * (q * (q * b)) by ring,
          Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos]
      have h4 : n / p / q = n / q / p := by
        rw [hn, Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hq.pos,
          show p * (q * b) = q * (p * b) by ring,
          Nat.mul_div_right _ hq.pos, Nat.mul_div_right _ hp.pos]
      rw [h1, h2, h3, h4]
      ring
    · have hqpn : ¬ q ∣ p * n := fun h => hqn (hcop.symm.dvd_of_dvd_mul_left h)
      have hpqn : p ∣ q * n := dvd_mul_of_dvd_right hpn q
      have hqp : ¬ q ∣ n / p := fun h => hqn (dvd_trans h (Nat.div_dvd_of_dvd hpn))
      simp only [hpn, hqn, hqpn, hpqn, hqp, ↓reduceIte, add_zero]
      have h3 : q * n / p = q * (n / p) := by
        obtain ⟨a, rfl⟩ := hpn
        rw [show q * (p * a) = p * (q * a) by ring,
          Nat.mul_div_right _ hp.pos, Nat.mul_div_right _ hp.pos]
      rw [hmul_comm, h3]
    · have hqpn : q ∣ p * n := dvd_mul_of_dvd_right hqn p
      have hpqn : ¬ p ∣ q * n := fun h => hpn (hcop.dvd_of_dvd_mul_left h)
      have hpq' : ¬ p ∣ n / q := fun h => hpn (dvd_trans h (Nat.div_dvd_of_dvd hqn))
      simp only [hpn, hqn, hqpn, hpqn, hpq', ↓reduceIte, add_zero]
      have h2 : p * n / q = p * (n / q) := by
        obtain ⟨a, rfl⟩ := hqn
        rw [show p * (q * a) = q * (p * a) by ring,
          Nat.mul_div_right _ hq.pos, Nat.mul_div_right _ hq.pos]
      rw [hmul_comm, h2]
    · have hqpn : ¬ q ∣ p * n := fun h => hqn (hcop.symm.dvd_of_dvd_mul_left h)
      have hpqn : ¬ p ∣ q * n := fun h => hpn (hcop.dvd_of_dvd_mul_left h)
      simp only [hpn, hqn, hqpn, hpqn, ↓reduceIte, add_zero]
      rw [hmul_comm]

/-- Weight-1 Langlands-Tunnell residual modularity: every semistable integral short Weierstrass
elliptic curve over `ℚ` without a rational 3-isogeny has a level `M > 0` divisible by `3` and
a weight-1 cusp form `g₁` on `Gamma1 M` with `Gamma0 M`-nebentypus `χ₋₃`, normalized with
`a₁(g₁) = 1`, whose Fourier coefficients lie in `ℤ[√(-2)]` and satisfy the weight-1 Hecke
recurrence congruent to `E.LFunction p` modulo `1 + √(-2)` at all primes
`p ∤ 3 * M * |16 * (4 A³ + 27 B²)|`. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) →
    ∃ M : ℕ, 0 < M ∧ 3 ∣ M ∧
      ∃ (g₁ : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1) (a b : ℕ → ℤ),
        (∀ γ ∈ Gamma0 M,
          (g₁ : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
            (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (g₁ : ℍ → ℂ)) ∧
        (qExpansion 1 g₁).coeff 1 = 1 ∧
        (∀ n : ℕ, (qExpansion 1 g₁).coeff n =
          (a n : ℂ) + (b n : ℂ) * (Complex.I * Real.sqrt 2)) ∧
        let K : ℕ := 3 * M * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
        ∀ p : ℕ, p.Prime → ¬ p ∣ K →
          (((a p - b p : ℤ) : ZMod 3) = (E.LFunction p : ZMod 3)) ∧
          ∀ n : ℕ,
            (qExpansion 1 g₁).coeff (p * n) +
              (if p % 3 = 1 then (1 : ℂ) else -1) *
                (if p ∣ n then (qExpansion 1 g₁).coeff (n / p) else 0) =
              (qExpansion 1 g₁).coeff p * (qExpansion 1 g₁).coeff n

/-- Existence of the weight-1 Eisenstein / hexagonal theta series `E₁ = θ_{A₂}` on `Gamma0 3`
with character `χ₋₃`, constant term `1`, and higher Fourier coefficients divisible by `3`. -/
def H2 : Prop :=
  ∃ E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1,
    (∀ γ ∈ Gamma0 3,
      (E₁ : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (E₁ : ℍ → ℂ)) ∧
    (qExpansion 1 E₁).coeff 0 = 1 ∧
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℤ, (qExpansion 1 E₁).coeff n = (3 * k : ℂ)

/-- For every positive level `M`, `CuspForm ((Gamma0 M).map (mapGL ℝ)) 2` is finite-dimensional
over `ℂ` and closed under the weight-2 Hecke operator `T_p` for every prime `p ∤ M`. -/
def H3 : Prop :=
  ∀ M : ℕ, 0 < M →
    FiniteDimensional ℂ (CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) ∧
    ∀ p : ℕ, p.Prime → ¬ p ∣ M →
      ∀ f : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        ∃ Tf : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
          ∀ τ : ℍ,
            Tf τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))

/-- Deligne-Serre lifting lemma modulo `1 + √(-2)` over `ℤ[√(-2)]`: a mod-`(1 + √(-2))`
simultaneous eigenvector of commuting `ℤ[√(-2)]`-integral operators on a finite-dimensional
`ℂ`-vector space with injective coefficient map lifts to a genuine nonzero simultaneous
eigenvector whose eigenvalues have a reduction homomorphism to `ZMod 3`. -/
def H4 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (coeff : V →ₗ[ℂ] (ℕ → ℂ))
    (_hcoeff_inj : Function.Injective coeff)
    (P P₀ : Set ℕ) (_hP₀ : P₀ ⊆ P)
    (T : ℕ → Module.End ℂ V)
    (_hcomm : ∀ p ∈ P, ∀ q ∈ P, T p * T q = T q * T p)
    (_hint : ∀ p ∈ P, ∀ v : V,
      (∀ n : ℕ, ∃ a b : ℤ, coeff v n = (a : ℂ) + (b : ℂ) * (Complex.I * Real.sqrt 2)) →
      (∀ n : ℕ, ∃ a b : ℤ, coeff (T p v) n = (a : ℂ) + (b : ℂ) * (Complex.I * Real.sqrt 2)))
    (h : V) (ev : ℕ → ZMod 3),
    coeff h 1 = 1 →
    (∀ n : ℕ, ∃ a b : ℤ, coeff h n = (a : ℂ) + (b : ℂ) * (Complex.I * Real.sqrt 2)) →
    (∀ p ∈ P₀, ∀ n : ℕ, ∃ a b : ℤ,
      coeff (T p h) n - ((ev p).val : ℂ) * coeff h n =
        (a : ℂ) + (b : ℂ) * (Complex.I * Real.sqrt 2) ∧
      ((a - b : ℤ) : ZMod 3) = 0) →
    ∃ (f : V) (c : ℕ → ℂ),
      f ≠ 0 ∧
      (∀ p ∈ P, T p f = c p • f) ∧
      ∃ φ : Subring.closure { z : ℂ | ∃ p ∈ P₀, z = c p } →+* ZMod 3,
        ∀ p : ℕ, (hp : p ∈ P₀) →
          φ ⟨c p, Subring.subset_closure ⟨p, hp, rfl⟩⟩ = ev p

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1.H1 := by
  intro hlt heis hhecke hds A B hAB E hno_add hirred
  obtain ⟨M, hM_pos, h3M, g₁, a, b, hg₁_char, hg₁_c1, hg₁_coeff, hg₁_hecke⟩ :=
    hlt A B hAB hno_add hirred
  obtain ⟨E₁, hE₁_char, hE₁_c0, hE₁_div3⟩ := heis
  have : NeZero M := ⟨hM_pos.ne'⟩
  obtain ⟨hfin, hTp_ex⟩ := hhecke M hM_pos
  let h : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2 :=
    mulCuspModular h3M g₁ E₁ hg₁_char hE₁_char
  let Γ0M := (Gamma0 M).map (mapGL ℝ)
  let Γ1M := (Gamma1 M).map (mapGL ℝ)
  let Γ13 := (Gamma1 3).map (mapGL ℝ)
  have h1Γ0M : (1 : ℝ) ∈ Γ0M.strictPeriods := by
    have hp := Γ0M.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 M] at hp
  have h1Γ1M : (1 : ℝ) ∈ Γ1M.strictPeriods := by
    have hp := Γ1M.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 M] at hp
  have h1Γ13 : (1 : ℝ) ∈ Γ13.strictPeriods := by
    have hp := Γ13.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 3] at hp
  have hqmul : qExpansion 1 (h : ℍ → ℂ) = qExpansion 1 (g₁ : ℍ → ℂ) * qExpansion 1 (E₁ : ℍ → ℂ) := by
    have hg1_an : AnalyticAt ℂ (cuspFunction 1 (g₁ : ℍ → ℂ)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero g₁ one_pos h1Γ1M
    have hE1_an : AnalyticAt ℂ (cuspFunction 1 (E₁ : ℍ → ℂ)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero E₁ one_pos h1Γ13
    exact UpperHalfPlane.qExpansion_mul hg1_an hE1_an
  have hg1_c0 : (qExpansion 1 g₁).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero g₁ one_pos h1Γ1M
  have hh_c1 : (qExpansion 1 h).coeff 1 = 1 := by
    rw [hqmul, PowerSeries.coeff_mul]
    simp [Finset.Nat.antidiagonal_succ, hg1_c0, hg₁_c1, hE₁_c0]
  let e : ℕ → ℤ := fun k =>
    if hk : k = 0 then 1 else 3 * (hE₁_div3 k (Nat.pos_of_ne_zero hk)).choose
  have he_eq : ∀ k : ℕ, (qExpansion 1 E₁).coeff k = (e k : ℂ) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [e, hE₁_c0]
    · simp only [e, hk, ↓reduceDIte]
      push_cast
      exact (hE₁_div3 k (Nat.pos_of_ne_zero hk)).choose_spec
  have he_mod3 : ∀ k : ℕ, (e k : ZMod 3) = if k = 0 then 1 else 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk
      simp [e]
    · simp only [e, hk, ↓reduceDIte, Int.cast_mul, Int.cast_ofNat, ↓reduceIte]
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul]
  let ah : ℕ → ℤ := fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, a ij.1 * e ij.2
  let bh : ℕ → ℤ := fun n => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, b ij.1 * e ij.2
  have hh_coeff : ∀ n : ℕ,
      (qExpansion 1 h).coeff n = (ah n : ℂ) + (bh n : ℂ) * (Complex.I * Real.sqrt 2) := by
    intro n
    rw [hqmul, PowerSeries.coeff_mul]
    simp only [ah, bh, Int.cast_sum, Int.cast_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [hg₁_coeff ij.1, he_eq ij.2]
    ring
  have hah_mod3 : ∀ n : ℕ, (ah n : ZMod 3) = (a n : ZMod 3) := by
    intro n
    simp only [ah, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_eq_single (n, 0)]
    · simp [he_mod3]
    · intro ij hij hne
      have hj : ij.2 ≠ 0 := by
        intro h0
        apply hne
        have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        exact Prod.ext (by omega) h0
      simp [he_mod3, hj]
    · intro hmem
      exfalso
      exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n))
  have hbh_mod3 : ∀ n : ℕ, (bh n : ZMod 3) = (b n : ZMod 3) := by
    intro n
    simp only [bh, Int.cast_sum, Int.cast_mul]
    rw [Finset.sum_eq_single (n, 0)]
    · simp [he_mod3]
    · intro ij hij hne
      have hj : ij.2 ≠ 0 := by
        intro h0
        apply hne
        have hsum : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        exact Prod.ext (by omega) h0
      simp [he_mod3, hj]
    · intro hmem
      exfalso
      exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero n))
  let coeffL : CuspForm Γ0M 2 →ₗ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f n => (qExpansion 1 f).coeff n
      map_add' := fun f₁ f₂ => by
        funext n
        have hadd := ModularForm.qExpansion_add one_pos h1Γ0M f₁ f₂
        change (qExpansion 1 (⇑f₁ + ⇑f₂)).coeff n = _
        rw [hadd]
        simp
      map_smul' := fun r f => by
        funext n
        have hsm := ModularForm.qExpansion_smul one_pos h1Γ0M r f
        change (qExpansion 1 (r • ⇑f)).coeff n = _
        rw [hsm]
        simp }
  have hcoeff_inj : Function.Injective coeffL := by
    intro f₁ f₂ heq
    have hq0 : qExpansion 1 (f₁ - f₂) = 0 := by
      ext n
      have hsub := ModularForm.qExpansion_sub one_pos h1Γ0M f₁ f₂
      change (qExpansion 1 (⇑f₁ - ⇑f₂)).coeff n = 0
      rw [hsub, map_sub]
      exact sub_eq_zero.mpr (congrFun heq n)
    have hf0_mod : ((f₁ - f₂ : CuspForm Γ0M 2) : ModularForm Γ0M 2) = 0 :=
      (ModularForm.qExpansion_eq_zero_iff one_pos h1Γ0M ((f₁ - f₂ : CuspForm Γ0M 2) : ModularForm Γ0M 2)).mp hq0
    have hf0 : f₁ - f₂ = 0 :=
      DFunLike.coe_injective (congrArg (fun g : ModularForm Γ0M 2 => (g : ℍ → ℂ)) hf0_mod)
    exact sub_eq_zero.mp hf0
  let P : Set ℕ := { p : ℕ | p.Prime ∧ ¬ p ∣ M }
  let K : ℕ := 3 * M * (16 * (4 * A ^ 3 + 27 * B ^ 2)).natAbs
  let P₀ : Set ℕ := { p : ℕ | p.Prime ∧ ¬ p ∣ K }
  have hP₀_sub : P₀ ⊆ P := by
    rintro p ⟨hp, hndK⟩
    refine ⟨hp, fun hdivM => hndK ?_⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdivM 3) _
  let Top : ℕ → Module.End ℂ (CuspForm Γ0M 2) := fun p =>
    if hp : p.Prime ∧ ¬ p ∣ M then
      { toFun := fun f => (hTp_ex p hp.1 hp.2 f).choose
        map_add' := fun f₁ f₂ => by
          ext τ
          rw [(hTp_ex p hp.1 hp.2 (f₁ + f₂)).choose_spec τ]
          change (p : ℂ) * (f₁ (ofComplex ((p : ℂ) * (τ : ℂ))) + f₂ (ofComplex ((p : ℂ) * (τ : ℂ)))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                (f₁ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) +
                  f₂ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) =
              (hTp_ex p hp.1 hp.2 f₁).choose τ + (hTp_ex p hp.1 hp.2 f₂).choose τ
          rw [(hTp_ex p hp.1 hp.2 f₁).choose_spec τ, (hTp_ex p hp.1 hp.2 f₂).choose_spec τ,
            Finset.sum_add_distrib]
          ring
        map_smul' := fun r f => by
          ext τ
          rw [(hTp_ex p hp.1 hp.2 (r • f)).choose_spec τ, RingHom.id_apply]
          change (p : ℂ) * (r * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, (r * f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) =
              r * ((hTp_ex p hp.1 hp.2 f).choose τ)
          rw [(hTp_ex p hp.1 hp.2 f).choose_spec τ, ← Finset.mul_sum]
          ring }
    else 0
  have hTop_apply : ∀ p ∈ P, ∀ (f : CuspForm Γ0M 2) (τ : ℍ),
      (Top p f) τ = (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) := by
    intro p hp f τ
    have hp' : p.Prime ∧ ¬ p ∣ M := hp
    dsimp only [Top]
    rw [dif_pos hp']
    exact (hTp_ex p hp'.1 hp'.2 f).choose_spec τ
  have hTop_coeff : ∀ p ∈ P, ∀ (f : CuspForm Γ0M 2) (n : ℕ),
      coeffL (Top p f) n =
        coeffL f (p * n) + if p ∣ n then (p : ℂ) * coeffL f (n / p) else 0 := by
    intro p hp f n
    exact hecke_qExpansion_coeff hp.1 f (Top p f) (hTop_apply p hp f) n
  have hcomm : ∀ p ∈ P, ∀ q ∈ P, Top p * Top q = Top q * Top p := by
    intro p hp q hq
    refine LinearMap.ext fun f => hcoeff_inj (funext fun n => ?_)
    change coeffL (Top p (Top q f)) n = coeffL (Top q (Top p f)) n
    rw [hTop_coeff p hp (Top q f) n, hTop_coeff q hq (Top p f) n]
    simp only [hTop_coeff q hq f, hTop_coeff p hp f]
    exact hecke_coeff_comm hp.1 hq.1 (coeffL f) n
  have hint : ∀ p ∈ P, ∀ v : CuspForm Γ0M 2,
      (∀ n : ℕ, ∃ a' b' : ℤ, coeffL v n = (a' : ℂ) + (b' : ℂ) * (Complex.I * Real.sqrt 2)) →
      (∀ n : ℕ, ∃ a' b' : ℤ, coeffL (Top p v) n = (a' : ℂ) + (b' : ℂ) * (Complex.I * Real.sqrt 2)) := by
    intro p hp v hv n
    rw [hTop_coeff p hp v n]
    obtain ⟨a1, b1, h1⟩ := hv (p * n)
    obtain ⟨a2, b2, h2⟩ := hv (n / p)
    by_cases hpn : p ∣ n
    · refine ⟨a1 + (p : ℤ) * a2, b1 + (p : ℤ) * b2, ?_⟩
      simp only [hpn, ↓reduceIte, h1, h2]
      push_cast
      ring
    · refine ⟨a1, b1, ?_⟩
      simp only [hpn, ↓reduceIte, add_zero, h1]
  have hmod_eig : ∀ p ∈ P₀, ∀ n : ℕ, ∃ a' b' : ℤ,
      coeffL (Top p h) n - (((E.LFunction p : ZMod 3).val : ℂ)) * coeffL h n =
        (a' : ℂ) + (b' : ℂ) * (Complex.I * Real.sqrt 2) ∧
      ((a' - b' : ℤ) : ZMod 3) = 0 := by
    intro p hp n
    have hpP : p ∈ P := hP₀_sub hp
    obtain ⟨hcong_p, hrec_p⟩ := hg₁_hecke p hp.1 hp.2
    have hp3 : p ≠ 3 := by
      intro h3
      apply hp.2
      subst h3
      exact dvd_mul_of_dvd_left (dvd_mul_right 3 M) _
    have hmod3_ne0 : p % 3 ≠ 0 := by
      intro h0
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.1).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    let s : ℤ := if p % 3 = 1 then 1 else -1
    have hs_mod3 : (s : ZMod 3) = (p : ZMod 3) := by
      have hcases : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hcases with h1 | h2
      · simp only [s, h1, ↓reduceIte, Int.cast_one]
        rw [← ZMod.natCast_mod p 3, h1]
        rfl
      · simp only [s, show ¬ p % 3 = 1 by omega, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rw [← ZMod.natCast_mod p 3, h2]
        rfl
    have hrec_ab :
        a (p * n) + (if p ∣ n then s * a (n / p) else 0) = a p * a n - 2 * b p * b n ∧
        b (p * n) + (if p ∣ n then s * b (n / p) else 0) = a p * b n + b p * a n := by
      have hrec := hrec_p n
      rw [hg₁_coeff (p * n), hg₁_coeff p, hg₁_coeff n] at hrec
      have hsC : (if p % 3 = 1 then (1 : ℂ) else -1) = (s : ℂ) := by
        dsimp [s]
        split_ifs <;> simp
      rw [hsC] at hrec
      have hsq : (Complex.I * Real.sqrt 2) ^ 2 = -2 := by
        rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      apply zsqrt2_eq_iff
      by_cases hpn : p ∣ n
      · simp only [hpn, ↓reduceIte] at hrec ⊢
        rw [hg₁_coeff (n / p)] at hrec
        have hlhs : ((a (p * n) + s * a (n / p) : ℤ) : ℂ) +
            ((b (p * n) + s * b (n / p) : ℤ) : ℂ) * (Complex.I * Real.sqrt 2) =
            (a (p * n) : ℂ) + (b (p * n) : ℂ) * (Complex.I * Real.sqrt 2) +
              (s : ℂ) * ((a (n / p) : ℂ) + (b (n / p) : ℂ) * (Complex.I * Real.sqrt 2)) := by
          push_cast; ring
        have hrhs : ((a p * a n - 2 * b p * b n : ℤ) : ℂ) +
            ((a p * b n + b p * a n : ℤ) : ℂ) * (Complex.I * Real.sqrt 2) =
            ((a p : ℂ) + (b p : ℂ) * (Complex.I * Real.sqrt 2)) *
              ((a n : ℂ) + (b n : ℂ) * (Complex.I * Real.sqrt 2)) := by
          push_cast
          calc ((a p : ℂ) * (a n : ℂ) - 2 * (b p : ℂ) * (b n : ℂ)) +
                ((a p : ℂ) * (b n : ℂ) + (b p : ℂ) * (a n : ℂ)) * (Complex.I * Real.sqrt 2)
              = (a p : ℂ) * (a n : ℂ) + (b p : ℂ) * (b n : ℂ) * (-2) +
                ((a p : ℂ) * (b n : ℂ) + (b p : ℂ) * (a n : ℂ)) * (Complex.I * Real.sqrt 2) := by
                ring
            _ = (a p : ℂ) * (a n : ℂ) + (b p : ℂ) * (b n : ℂ) * (Complex.I * Real.sqrt 2) ^ 2 +
                ((a p : ℂ) * (b n : ℂ) + (b p : ℂ) * (a n : ℂ)) * (Complex.I * Real.sqrt 2) := by
                rw [hsq]
            _ = _ := by ring
        rw [hlhs, hrhs]
        exact hrec
      · simp only [hpn, ↓reduceIte, mul_zero, add_zero] at hrec ⊢
        have hrhs : ((a p * a n - 2 * b p * b n : ℤ) : ℂ) +
            ((a p * b n + b p * a n : ℤ) : ℂ) * (Complex.I * Real.sqrt 2) =
            ((a p : ℂ) + (b p : ℂ) * (Complex.I * Real.sqrt 2)) *
              ((a n : ℂ) + (b n : ℂ) * (Complex.I * Real.sqrt 2)) := by
          push_cast
          calc ((a p : ℂ) * (a n : ℂ) - 2 * (b p : ℂ) * (b n : ℂ)) +
                ((a p : ℂ) * (b n : ℂ) + (b p : ℂ) * (a n : ℂ)) * (Complex.I * Real.sqrt 2)
              = (a p : ℂ) * (a n : ℂ) + (b p : ℂ) * (b n : ℂ) * (-2) +
                ((a p : ℂ) * (b n : ℂ) + (b p : ℂ) * (a n : ℂ)) * (Complex.I * Real.sqrt 2) := by
                ring
            _ = (a p : ℂ) * (a n : ℂ) + (b p : ℂ) * (b n : ℂ) * (Complex.I * Real.sqrt 2) ^ 2 +
                ((a p : ℂ) * (b n : ℂ) + (b p : ℂ) * (a n : ℂ)) * (Complex.I * Real.sqrt 2) := by
                rw [hsq]
            _ = _ := by ring
        rw [hrhs]
        exact hrec
    let evZ : ℤ := ((E.LFunction p : ZMod 3).val : ℤ)
    have hevZ_mod : (evZ : ZMod 3) = ((a p - b p : ℤ) : ZMod 3) := by
      dsimp [evZ]
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, hcong_p]
    let a' : ℤ := ah (p * n) + (if p ∣ n then (p : ℤ) * ah (n / p) else 0) - evZ * ah n
    let b' : ℤ := bh (p * n) + (if p ∣ n then (p : ℤ) * bh (n / p) else 0) - evZ * bh n
    refine ⟨a', b', ?_, ?_⟩
    · rw [hTop_coeff p hpP h n]
      change (qExpansion 1 h).coeff (p * n) +
          (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
          ((E.LFunction p : ZMod 3).val : ℂ) * (qExpansion 1 h).coeff n = _
      rw [hh_coeff (p * n), hh_coeff (n / p), hh_coeff n]
      dsimp only [a', b', evZ]
      split_ifs <;> push_cast <;> ring
    · have hrec1 : ((a (p * n) + (if p ∣ n then s * a (n / p) else 0) : ℤ) : ZMod 3) =
          ((a p * a n - 2 * b p * b n : ℤ) : ZMod 3) := congrArg (Int.cast (R := ZMod 3)) hrec_ab.1
      have hrec2 : ((b (p * n) + (if p ∣ n then s * b (n / p) else 0) : ℤ) : ZMod 3) =
          ((a p * b n + b p * a n : ℤ) : ZMod 3) := congrArg (Int.cast (R := ZMod 3)) hrec_ab.2
      have hdiff : ((a' - b' : ℤ) : ZMod 3) =
          (((a (p * n) + (if p ∣ n then s * a (n / p) else 0) : ℤ) : ZMod 3) -
            ((b (p * n) + (if p ∣ n then s * b (n / p) else 0) : ℤ) : ZMod 3)) -
            ((a p - b p : ℤ) : ZMod 3) * ((a n - b n : ℤ) : ZMod 3) := by
        dsimp only [a', b']
        by_cases hpn : p ∣ n
        · simp only [hpn, ↓reduceIte, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
            hah_mod3, hbh_mod3, hevZ_mod, ← hs_mod3]
          ring
        · simp only [hpn, ↓reduceIte, add_zero, Int.cast_sub, Int.cast_mul,
            hah_mod3, hbh_mod3, hevZ_mod]
          ring
      rw [hdiff, hrec1, hrec2]
      push_cast
      have h2eq : (-2 : ZMod 3) = 1 := by decide
      calc ((a p : ZMod 3) * (a n : ZMod 3) - 2 * (b p : ZMod 3) * (b n : ZMod 3)) -
            ((a p : ZMod 3) * (b n : ZMod 3) + (b p : ZMod 3) * (a n : ZMod 3)) -
            ((a p : ZMod 3) - (b p : ZMod 3)) * ((a n : ZMod 3) - (b n : ZMod 3))
          = (-3 : ZMod 3) * (b p : ZMod 3) * (b n : ZMod 3) := by ring
        _ = 0 := by
            have h30 : (-3 : ZMod 3) = 0 := by decide
            rw [h30, zero_mul, zero_mul]
  obtain ⟨f, c, hf_ne, hf_eig, φ, hφ⟩ :=
    hds (CuspForm Γ0M 2) coeffL hcoeff_inj P P₀ hP₀_sub Top hcomm hint h
      (fun p => (E.LFunction p : ZMod 3)) hh_c1
      (fun n => ⟨ah n, bh n, hh_coeff n⟩) hmod_eig
  refine ⟨M, hM_pos, f, c, hf_ne, fun p hp hndM τ => ?_, ?_⟩
  · have heq := congrArg (fun g : CuspForm Γ0M 2 => g τ) (hf_eig p ⟨hp, hndM⟩)
    rw [hTop_apply p ⟨hp, hndM⟩ f τ] at heq
    simpa [smul_eq_mul] using heq
  · have hset : { z : ℂ | ∃ p : ℕ, p.Prime ∧ ¬ p ∣ K ∧ z = c p } =
        { z : ℂ | ∃ p ∈ P₀, z = c p } := by
      ext z
      simp [P₀, and_assoc]
    refine ⟨φ.comp (Subring.inclusion (le_of_eq (congrArg Subring.closure hset))),
      fun p hp hnd => ?_⟩
    exact hφ p ⟨hp, hnd⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1
