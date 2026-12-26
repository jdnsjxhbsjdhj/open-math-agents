import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2`
(residual mod-3 modularity for globally minimal semistable integral Weierstrass curves `W` whose
3-division polynomial `Ψ₃` has no rational root) to four independent components:

1. `H1`: Langlands-Tunnell weight-1 modularity: existence of a positive level `K` divisible by `3`
   and a normalized weight-1 cusp Hecke eigenform `f₁` on `Γ₁(K)` with quadratic nebentypus `χ_{-3}`
   whose good-prime eigenvalues match `p + 1 - Nat.card W(ZMod p)` modulo a maximal ideal `I`
   containing `3` in a subring `R ⊆ ℂ`.
2. `H2`: Existence of the weight-1 modular form `E₁(χ_{-3})` on `Γ₁(3)` with quadratic nebentypus
   `χ_{-3}` on `Γ₀(3)` and `q`-expansion congruent to `1` modulo `3`.
3. `H3`: Deligne-Serre lifting lemma for `S₂(Γ₀(K))`: any weight-2 cusp form on `Γ₀(K)` with
   `R`-integral `q`-expansion, first coefficient outside `I`, and mod-`I` Hecke eigenrelations
   matching an integer sequence `a` outside `S` lifts to a characteristic-0 weight-2 cusp eigenform
   on `Γ₀(K)` matching `a` modulo a maximal ideal containing `3`.
4. `H4`: Ribet-Carayol-Diamond level lowering: residual mod-3 modularity at any positive level `K`
   for a semistable curve with irreducible mod-3 representation lowers to a positive divisor `M ∣ N`.

Unconditionally in `main`, we construct the weight-2 cusp form `h = f₁ * E₁` on `Γ₀(K)` by
multiplying `f₁` by `E₁(χ_{-3})` (cancelling the quadratic nebentypus `χ_{-3}² = 1` on `Γ₀(K)`),
derive the weight-1 `q`-expansion Hecke relation via root-of-unity orthogonality, establish the
mod-`I` congruence `qExpansion 1 h ≡ qExpansion 1 f₁ (mod I)` and the mod-3 identity
`p ≡ χ_{-3}(p) (mod 3)` for `p ∤ K` to prove that `h` is a weight-2 mod-`I` Hecke eigenform on
`Γ₀(K)`, and compose Deligne-Serre lifting (`H3`) with level lowering (`H4`).
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical ModularForm MatrixGroups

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
      have hpdvd_int : (p : ℤ) ∣ (m : ℤ) := ⟨r, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hpdvd_int)
    have hζp : ζ ^ p = 1 := by
      rw [hζ_def, ← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (p : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hp0]
      rw [harg, Complex.exp_eq_one_iff]
      exact ⟨(m : ℤ), by push_cast; rfl⟩
    rw [if_neg hdvd, geom_sum_eq hζne, hζp, sub_self, zero_div, mul_zero]

private lemma hasSum_hecke_wt1_qExpansion {K p : ℕ} [NeZero K] (hp : p.Prime)
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (ε : ℂ) (τ : ℍ) :
    let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    HasSum
      (fun n : ℕ =>
        (c (p * n) + (if p ∣ n then ε * c (n / p) else 0)) •
          (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      (ε * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
  intro c
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos
  have hΓ : Γ.strictWidthInfty ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have hwidth : Γ.strictWidthInfty = 1 := strictWidthInfty_Gamma1 K
  have hsum_all : ∀ z : ℍ,
      HasSum (fun m : ℕ => c m * (Function.Periodic.qParam (1 : ℝ) z) ^ m) (f z) := by
    intro z
    have hs := ModularForm.hasSum_qExpansion f hh hΓ z
    rw [hwidth] at hs
    exact hs
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_inj : Function.Injective (fun n : ℕ => p * n) :=
    fun a b hab => Nat.eq_of_mul_eq_mul_left hp.pos hab
  set q : ℂ := Function.Periodic.qParam (1 : ℝ) τ with hq_def
  have hpart1 :
      HasSum
        (fun n : ℕ => (if p ∣ n then ε * c (n / p) else 0) * q ^ n)
        (ε * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
    have him1 : 0 < ((p : ℂ) * (τ : ℂ)).im := by
      rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      exact mul_pos hp_pos τ.im_pos
    have hq1 : Function.Periodic.qParam (1 : ℝ) (ofComplex ((p : ℂ) * (τ : ℂ))) = q ^ p := by
      rw [hq_def, Function.Periodic.qParam, Function.Periodic.qParam,
        ofComplex_apply_of_im_pos him1, ← Complex.exp_nat_mul]
      congr 1
      simp only [Complex.ofReal_one, div_one]
      ring
    have h1_base : HasSum (fun m : ℕ => ε * c m * q ^ (p * m))
        (ε * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
      have hs := (hsum_all (ofComplex ((p : ℂ) * (τ : ℂ)))).mul_left ε
      refine hs.congr_fun fun m => ?_
      rw [hq1, ← pow_mul]
      ring
    have hcomp :
        ((fun n : ℕ => (if p ∣ n then ε * c (n / p) else 0) * q ^ n) ∘
          (fun m : ℕ => p * m)) =
          fun m : ℕ => ε * c m * q ^ (p * m) := by
      funext m
      simp [Nat.mul_div_right m hp.pos]
    rw [← hcomp] at h1_base
    refine (hp_inj.hasSum_iff ?_).mp h1_base
    intro n hn
    have hndvd : ¬ p ∣ n := by
      intro hd
      obtain ⟨m, rfl⟩ := hd
      exact hn ⟨m, rfl⟩
    simp [hndvd]
  have hpart2 :
      HasSum
        (fun n : ℕ => c (p * n) * q ^ n)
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
    have hsupp : ∀ m ∉ Set.range (fun n : ℕ => p * n),
        c m * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (τ : ℂ) / (p : ℂ)) *
          (if p ∣ m then (1 : ℂ) else 0) = 0 := by
      intro m hm
      have hndvd : ¬ p ∣ m := by
        intro hd
        obtain ⟨n, rfl⟩ := hd
        exact hm ⟨n, rfl⟩
      simp [hndvd]
    have hcomp2 := (hp_inj.hasSum_iff hsupp).mpr hsum_simp
    refine hcomp2.congr_fun fun n => ?_
    simp only [Function.comp_apply, dvd_mul_right, ↓reduceIte, mul_one]
    congr 1
    rw [hq_def, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simp only [Complex.ofReal_one, div_one]
    push_cast
    field_simp [hp0]
  have hcomb := hpart1.add hpart2
  refine hcomb.congr_fun fun n => ?_
  simp only [smul_eq_mul]
  ring

private lemma hecke_wt1_eigen_coeff {K p : ℕ} [NeZero K] (hp : p.Prime)
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (ε lam : ℂ)
    (heig : ∀ τ : ℍ,
      ε * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        lam * f τ)
    (n : ℕ) :
    let c : ℕ → ℂ := fun k => (qExpansion 1 f).coeff k
    c (p * n) + (if p ∣ n then ε * c (n / p) else 0) = lam * c n := by
  intro c
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h
  have hhas : ∀ τ : ℍ,
      HasSum
        (fun k : ℕ =>
          (c (p * k) + (if p ∣ k then ε * c (k / p) else 0)) •
            (Function.Periodic.qParam (1 : ℝ) τ) ^ k)
        ((lam • f) τ) := by
    intro τ
    have h := hasSum_hecke_wt1_qExpansion hp f ε τ
    rw [heig τ] at h
    exact h
  have huniq := ModularFormClass.qExpansion_coeff_unique (f := lam • f) hh hΓ hhas n
  have hsmul : (qExpansion 1 (lam • f)).coeff n = lam * c n := by
    rw [ModularForm.qExpansion_smul hh hΓ lam f]
    simp [c]
  exact huniq.trans hsmul

private lemma gamma0_le_of_dvd {M K : ℕ} (h : M ∣ K) : Gamma0 K ≤ Gamma0 M := by
  intro γ hγ
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact (Int.natCast_dvd_natCast.mpr h).trans hγ

private lemma mul_wt1_cuspForm {K : ℕ} [NeZero K] (h3K : 3 ∣ K)
    (f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1)
    (E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1)
    (hf₁ : ∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
      ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁ τ)
    (hE₁ : ∀ γ ∈ Gamma0 3, ∀ τ : ℍ,
      ((E₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * E₁ τ) :
    ∃ h : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2,
      ∀ τ : ℍ, h τ = f₁ τ * E₁ τ := by
  have : NeZero 3 := ⟨by decide⟩
  let h : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2 :=
    { toFun := fun τ => f₁ τ * E₁ τ
      slash_action_eq' := by
        intro g hg
        rcases hg with ⟨γ, hγ, rfl⟩
        ext τ
        have hγ3 : γ ∈ Gamma0 3 := gamma0_le_of_dvd h3K hγ
        have hmul : (((fun z : ℍ => f₁ z * E₁ z) ∣[(2 : ℤ)] mapGL ℝ γ) τ) =
            ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ *
              ((E₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ := by
          change (((f₁ : ℍ → ℂ) * (E₁ : ℍ → ℂ)) ∣[(1 : ℤ) + (1 : ℤ)] mapGL ℝ γ) τ = _
          rw [ModularForm.mul_slash]
          simp [Matrix.SpecialLinearGroup.det_mapGL]
        rw [hmul, hf₁ γ hγ τ, hE₁ γ hγ3 τ]
        split_ifs <;> ring
      holo' := f₁.holo'.mul E₁.holo'
      zero_at_cusps' := by
        intro c hc g hg
        have hcSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
        have hc1K : IsCusp c ((Gamma1 K).map (mapGL ℝ)) :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hcSL
        have hc13 : IsCusp c ((Gamma1 3).map (mapGL ℝ)) :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hcSL
        have hzero : IsZeroAtImInfty (((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] g)) :=
          f₁.zero_at_cusps' hc1K g hg
        have hbdd : IsBoundedAtImInfty (((E₁ : ℍ → ℂ) ∣[(1 : ℤ)] g)) :=
          E₁.bdd_at_cusps' hc13 g hg
        change IsZeroAtImInfty (((f₁ : ℍ → ℂ) * (E₁ : ℍ → ℂ)) ∣[(1 : ℤ) + (1 : ℤ)] g)
        rw [ModularForm.mul_slash]
        exact (hzero.mul_boundedAtFilter hbdd).smul _ }
  exact ⟨h, fun _ => rfl⟩

/-- Langlands-Tunnell weight-1 modularity: every globally minimal semistable integral curve whose
3-division polynomial `Ψ₃` has no rational root admits a normalized weight-1 cusp Hecke eigenform
of level `K` (divisible by `3`) and quadratic nebentypus `χ_{-3}` whose good-prime eigenvalues
match `p + 1 - Nat.card W(ZMod p)` modulo a maximal ideal containing `3`. -/
def H1 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∃ (K : ℕ), 0 < K ∧ 3 ∣ K ∧
      ∃ (f₁ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ) (R : Subring ℂ) (I : Ideal R),
        (∀ γ ∈ Gamma0 K, ∀ τ : ℍ,
          ((f₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
            (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * f₁ τ) ∧
        (∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ R) ∧
        (qExpansion 1 f₁).coeff 1 = 1 ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ K) → ∀ τ : ℍ,
          (if p % 3 = 1 then (1 : ℂ) else -1) * f₁ (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f₁ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            lam p * f₁ τ) ∧
        I.IsMaximal ∧ (3 : R) ∈ I ∧
        ∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * K * N) →
          ∃ hmem : lam p ∈ R,
            (⟨lam p, hmem⟩ -
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R)) ∈ I

/-- Existence of the weight-1 modular form `E₁(χ_{-3})` on `Γ₁(3)` with quadratic nebentypus
`χ_{-3}` on `Γ₀(3)` and `q`-expansion congruent to `1` modulo `3`. -/
def H2 : Prop :=
  ∃ E₁ : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1,
    (∀ γ ∈ Gamma0 3, ∀ τ : ℍ,
      ((E₁ : ℍ → ℂ) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
        (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * E₁ τ) ∧
    (qExpansion 1 E₁).coeff 0 = 1 ∧
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, (qExpansion 1 E₁).coeff n = 3 * (m : ℂ)

/-- Deligne-Serre lifting lemma for `S₂(Γ₀(K))`: any weight-2 cusp form on `Γ₀(K)` with
`R`-integral `q`-expansion, first coefficient outside `I` (for a maximal ideal containing `3`),
and mod-`I` Hecke eigenrelations matching an integer sequence `a` outside `S` lifts to a
characteristic-0 weight-2 cusp eigenform on `Γ₀(K)` matching `a` modulo a maximal ideal containing `3`. -/
def H3 : Prop :=
  ∀ (K S : ℕ), 0 < K → 0 < S → K ∣ S →
    ∀ (h : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2) (lam : ℕ → ℂ) (a : ℕ → ℤ)
      (R : Subring ℂ) (I : Ideal R),
      I.IsMaximal → (3 : R) ∈ I →
      (∀ n : ℕ, (qExpansion 1 h).coeff n ∈ R) →
      (∃ h1 : (qExpansion 1 h).coeff 1 ∈ R, (⟨(qExpansion 1 h).coeff 1, h1⟩ : R) ∉ I) →
      (∀ p : ℕ, p.Prime → ¬ (p ∣ K) →
        lam p ∈ R ∧ ∀ n : ℕ,
          ∃ hLHS : (qExpansion 1 h).coeff (p * n) +
            (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
            lam p * (qExpansion 1 h).coeff n ∈ R,
            (⟨(qExpansion 1 h).coeff (p * n) +
              (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
              lam p * (qExpansion 1 h).coeff n, hLHS⟩ : R) ∈ I) →
      (∀ p : ℕ, p.Prime → ¬ (p ∣ S) →
        ∃ hlp : lam p ∈ R, (⟨lam p, hlp⟩ - (a p : R)) ∈ I) →
      ∃ (g : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2) (μ : ℕ → ℂ) (R₀ : Subring ℂ) (I₀ : Ideal R₀),
        g ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ K) → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            μ p * g τ) ∧
        I₀.IsMaximal ∧ (3 : R₀) ∈ I₀ ∧
        ∀ p : ℕ, p.Prime → ¬ (p ∣ S) →
          ∃ hmem : μ p ∈ R₀, (⟨μ p, hmem⟩ - (a p : R₀)) ∈ I₀

/-- Ribet-Carayol-Diamond level lowering: for a globally minimal semistable integral curve whose
3-division polynomial `Ψ₃` has no rational root, residual mod-3 modularity at any positive level
`K` lowers to a squarefree level `M` dividing `N = ∏_{p | Δ} p`. -/
def H4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    (∃ (K : ℕ), 0 < K ∧
      ∃ (g₀ : CuspForm ((Gamma0 K).map (mapGL ℝ)) 2) (μ₀ : ℕ → ℂ) (R₀ : Subring ℂ) (I₀ : Ideal R₀),
        g₀ ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ K) → ∀ τ : ℍ,
          (p : ℂ) * g₀ (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            μ₀ p * g₀ τ) ∧
        I₀.IsMaximal ∧ (3 : R₀) ∈ I₀ ∧
        ∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * K * N) →
          ∃ hmem : μ₀ p ∈ R₀,
            (⟨μ₀ p, hmem⟩ -
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R₀)) ∈ I₀) →
    ∃ (M : ℕ), 0 < M ∧ M ∣ N ∧
      ∃ (g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) (μ : ℕ → ℂ) (R : Subring ℂ) (I : Ideal R),
        g ≠ 0 ∧
        (∀ p : ℕ, p.Prime → ¬ (p ∣ M) → ∀ τ : ℍ,
          (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
            ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
            μ p * g τ) ∧
        I.IsMaximal ∧ (3 : R) ∈ I ∧
        ∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * N) →
          ∃ hmem : μ p ∈ R,
            (⟨μ p, hmem⟩ -
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R)) ∈ I

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro hlt heis hds hribet W hΔ hcop hpsi
  let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  have hN_pos : 0 < N := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  obtain ⟨K, hK_pos, h3K, f₁, lam, R, I, hf₁_neb, hf₁_R, hf₁_1, hf₁_hecke, hI_max, h3I, hcong⟩ :=
    hlt W hΔ hcop hpsi
  obtain ⟨E₁, hE₁_neb, hE₁_0, hE₁_mod3⟩ := heis
  have : NeZero K := ⟨hK_pos.ne'⟩
  have : NeZero 3 := ⟨by decide⟩
  obtain ⟨h, hh_eq⟩ := mul_wt1_cuspForm h3K f₁ E₁ hf₁_neb hE₁_neb
  have hh_fun : (h : ℍ → ℂ) = (f₁ : ℍ → ℂ) * (E₁ : ℍ → ℂ) := funext hh_eq
  have hΓ1K : (1 : ℝ) ∈ ((Gamma1 K).map (mapGL ℝ)).strictPeriods := by
    have h1 := ((Gamma1 K).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h1
  have hΓ13 : (1 : ℝ) ∈ ((Gamma1 3).map (mapGL ℝ)).strictPeriods := by
    have h1 := ((Gamma1 3).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 3] at h1
  have hqmul : qExpansion 1 h = qExpansion 1 f₁ * qExpansion 1 E₁ := by
    rw [hh_fun]
    exact UpperHalfPlane.qExpansion_mul
      (ModularFormClass.analyticAt_cuspFunction_zero f₁ one_pos hΓ1K)
      (ModularFormClass.analyticAt_cuspFunction_zero E₁ one_pos hΓ13)
  have hE₁_mem_R : ∀ n : ℕ, (qExpansion 1 E₁).coeff n ∈ R := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hE₁_0]; exact R.one_mem
    · obtain ⟨m, hm⟩ := hE₁_mod3 n hn
      rw [hm]
      exact R.mul_mem (ofNat_mem R 3) (intCast_mem R m)
  have hh_mem_R : ∀ n : ℕ, (qExpansion 1 h).coeff n ∈ R := by
    intro n
    rw [hqmul, PowerSeries.coeff_mul]
    refine R.sum_mem fun ij _ => R.mul_mem (hf₁_R ij.1) (hE₁_mem_R ij.2)
  have hh_cong_f₁ : ∀ n : ℕ,
      (⟨(qExpansion 1 h).coeff n, hh_mem_R n⟩ : R) -
        (⟨(qExpansion 1 f₁).coeff n, hf₁_R n⟩ : R) ∈ I := by
    intro n
    have hsum_val :
        (qExpansion 1 h).coeff n - (qExpansion 1 f₁).coeff n =
          ∑ i ∈ Finset.range n,
            (qExpansion 1 f₁).coeff i * (qExpansion 1 E₁).coeff (n - i) := by
      rw [hqmul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Nat.sub_self, hE₁_0, mul_one]
      ring
    have hsum_R :
        ((⟨(qExpansion 1 h).coeff n, hh_mem_R n⟩ : R) -
          (⟨(qExpansion 1 f₁).coeff n, hf₁_R n⟩ : R)) =
          ∑ i ∈ Finset.range n,
            (⟨(qExpansion 1 f₁).coeff i, hf₁_R i⟩ : R) *
              (⟨(qExpansion 1 E₁).coeff (n - i), hE₁_mem_R (n - i)⟩ : R) := by
      apply Subtype.ext
      push_cast
      exact hsum_val
    rw [hsum_R]
    refine I.sum_mem fun i hi => ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hj_pos : 1 ≤ n - i := by omega
    obtain ⟨m, hm⟩ := hE₁_mod3 (n - i) hj_pos
    have hE_in_I : (⟨(qExpansion 1 E₁).coeff (n - i), hE₁_mem_R (n - i)⟩ : R) ∈ I := by
      have heq : (⟨(qExpansion 1 E₁).coeff (n - i), hE₁_mem_R (n - i)⟩ : R) = (3 : R) * (m : R) := by
        apply Subtype.ext
        push_cast
        exact hm
      rw [heq]
      exact I.mul_mem_right (m : R) h3I
    exact I.mul_mem_left _ hE_in_I
  have hh1_not_I : ∃ h1 : (qExpansion 1 h).coeff 1 ∈ R,
      (⟨(qExpansion 1 h).coeff 1, h1⟩ : R) ∉ I := by
    refine ⟨hh_mem_R 1, fun hmem => ?_⟩
    have hsub := hh_cong_f₁ 1
    have h1_in_I : (1 : R) ∈ I := by
      have hf1_eq : (⟨(qExpansion 1 f₁).coeff 1, hf₁_R 1⟩ : R) = (1 : R) := by
        apply Subtype.ext
        exact hf₁_1
      rw [hf1_eq] at hsub
      have := I.sub_mem hmem hsub
      simpa using this
    exact hI_max.ne_top (Ideal.eq_top_of_isUnit_mem I h1_in_I isUnit_one)
  have hlam_mem : ∀ p : ℕ, p.Prime → ¬ (p ∣ K) → lam p ∈ R := by
    intro p hp hpK
    have hrec1 := hecke_wt1_eigen_coeff hp f₁
      (if p % 3 = 1 then (1 : ℂ) else -1) (lam p) (hf₁_hecke p hp hpK) 1
    simp only [mul_one, hp.not_dvd_one, ↓reduceIte, add_zero, hf₁_1] at hrec1
    rw [← hrec1]
    exact hf₁_R p
  have hh_mod_hecke :
      ∀ p : ℕ, p.Prime → ¬ (p ∣ K) →
        lam p ∈ R ∧ ∀ n : ℕ,
          ∃ hLHS : (qExpansion 1 h).coeff (p * n) +
            (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
            lam p * (qExpansion 1 h).coeff n ∈ R,
            (⟨(qExpansion 1 h).coeff (p * n) +
              (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
              lam p * (qExpansion 1 h).coeff n, hLHS⟩ : R) ∈ I := by
    intro p hp hpK
    have hlp : lam p ∈ R := hlam_mem p hp hpK
    refine ⟨hlp, fun n => ?_⟩
    have hp_not_3 : ¬ (3 ∣ p) := fun h3p => by
      have hp3 : 3 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
      subst hp3
      exact hpK h3K
    have hLHS_R : (qExpansion 1 h).coeff (p * n) +
        (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
        lam p * (qExpansion 1 h).coeff n ∈ R := by
      refine R.sub_mem (R.add_mem (hh_mem_R (p * n)) ?_) (R.mul_mem hlp (hh_mem_R n))
      split_ifs
      · exact R.mul_mem (natCast_mem R p) (hh_mem_R (n / p))
      · exact R.zero_mem
    refine ⟨hLHS_R, ?_⟩
    set ε : ℂ := if p % 3 = 1 then (1 : ℂ) else -1 with hε_def
    have hε_R : ε ∈ R := by
      rw [hε_def]
      split_ifs
      · exact R.one_mem
      · exact R.neg_mem R.one_mem
    have hrec := hecke_wt1_eigen_coeff hp f₁ ε (lam p) (hf₁_hecke p hp hpK) n
    have hp_sub_ε_I : (p : R) - (⟨ε, hε_R⟩ : R) ∈ I := by
      have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
      rcases hmod with h1 | h2
      · have hdvd : (3 : ℤ) ∣ ((p : ℤ) - 1) := by omega
        obtain ⟨t, ht⟩ := hdvd
        have heq : (p : R) - (⟨ε, hε_R⟩ : R) = (3 : R) * (t : R) := by
          apply Subtype.ext
          push_cast
          simp only [hε_def, h1, ↓reduceIte]
          exact_mod_cast ht
        rw [heq]
        exact I.mul_mem_right (t : R) h3I
      · have hne1 : p % 3 ≠ 1 := by omega
        have hdvd : (3 : ℤ) ∣ ((p : ℤ) + 1) := by omega
        obtain ⟨t, ht⟩ := hdvd
        have heq : (p : R) - (⟨ε, hε_R⟩ : R) = (3 : R) * (t : R) := by
          apply Subtype.ext
          push_cast
          simp only [hε_def, hne1, ↓reduceIte, sub_neg_eq_add]
          exact_mod_cast ht
        rw [heq]
        exact I.mul_mem_right (t : R) h3I
    set d_pn : R := (⟨(qExpansion 1 h).coeff (p * n), hh_mem_R (p * n)⟩ : R) -
      (⟨(qExpansion 1 f₁).coeff (p * n), hf₁_R (p * n)⟩ : R)
    set d_n : R := (⟨(qExpansion 1 h).coeff n, hh_mem_R n⟩ : R) -
      (⟨(qExpansion 1 f₁).coeff n, hf₁_R n⟩ : R)
    set d_div : R := (⟨(qExpansion 1 h).coeff (n / p), hh_mem_R (n / p)⟩ : R) -
      (⟨(qExpansion 1 f₁).coeff (n / p), hf₁_R (n / p)⟩ : R)
    by_cases hpn : p ∣ n
    · have hdecomp :
          (⟨(qExpansion 1 h).coeff (p * n) +
              (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
              lam p * (qExpansion 1 h).coeff n, hLHS_R⟩ : R) =
            d_pn +
            ((p : R) - (⟨ε, hε_R⟩ : R)) * (⟨(qExpansion 1 h).coeff (n / p), hh_mem_R (n / p)⟩ : R) +
            (⟨ε, hε_R⟩ : R) * d_div -
            (⟨lam p, hlp⟩ : R) * d_n := by
        apply Subtype.ext
        simp only [hpn, ↓reduceIte, d_pn, d_n, d_div]
        push_cast
        simp only [hpn, ↓reduceIte] at hrec
        linear_combination hrec
      rw [hdecomp]
      exact I.sub_mem
        (I.add_mem
          (I.add_mem (hh_cong_f₁ (p * n)) (I.mul_mem_right _ hp_sub_ε_I))
          (I.mul_mem_left _ (hh_cong_f₁ (n / p))))
        (I.mul_mem_left _ (hh_cong_f₁ n))
    · have hdecomp :
          (⟨(qExpansion 1 h).coeff (p * n) +
              (if p ∣ n then (p : ℂ) * (qExpansion 1 h).coeff (n / p) else 0) -
              lam p * (qExpansion 1 h).coeff n, hLHS_R⟩ : R) =
            d_pn - (⟨lam p, hlp⟩ : R) * d_n := by
        apply Subtype.ext
        simp only [hpn, ↓reduceIte, add_zero, d_pn, d_n]
        push_cast
        simp only [hpn, ↓reduceIte, add_zero] at hrec
        linear_combination hrec
      rw [hdecomp]
      exact I.sub_mem (hh_cong_f₁ (p * n)) (I.mul_mem_left _ (hh_cong_f₁ n))
  have hS_pos : 0 < 3 * K * N := by positivity
  have hK_dvd_S : K ∣ 3 * K * N := ⟨3 * N, by ring⟩
  let a : ℕ → ℤ := fun p =>
    (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)
  have hcong_a : ∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * K * N) →
      ∃ hlp : lam p ∈ R, (⟨lam p, hlp⟩ - (a p : R)) ∈ I := by
    intro p hp hpS
    obtain ⟨hmem, hI⟩ := hcong p hp hpS
    refine ⟨hmem, ?_⟩
    simpa [a] using hI
  obtain ⟨g₀, μ₀, R₀, I₀, hg₀_ne, hg₀_hecke, hI₀_max, h3I₀, hg₀_cong⟩ :=
    hds K (3 * K * N) hK_pos hS_pos hK_dvd_S h lam a R I hI_max h3I hh_mem_R hh1_not_I
      hh_mod_hecke hcong_a
  have hg₀_cong' : ∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * K * N) →
      ∃ hmem : μ₀ p ∈ R₀,
        (⟨μ₀ p, hmem⟩ -
          (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : R₀)) ∈ I₀ := by
    intro p hp hpS
    obtain ⟨hmem, hI⟩ := hg₀_cong p hp hpS
    refine ⟨hmem, ?_⟩
    simpa [a] using hI
  exact hribet W hΔ hcop hpsi ⟨K, hK_pos, g₀, μ₀, R₀, I₀, hg₀_ne, hg₀_hecke, hI₀_max, h3I₀, hg₀_cong'⟩

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
