import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Polynomial.RationalRoot

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2`
(Langlands-Tunnell weight-1 cusp form modularity with nebentypus `χ_{-3}` for globally minimal
semistable elliptic curves over `ℚ` with irreducible mod-3 representation) to four canonical
pillars:

1. `H1`: Algebraic Langlands-Tunnell lift `ι : GL (Fin 2) (ZMod 3) →* GL (Fin 2) ℂ` with
   determinant `χ_{-3} ∘ det`, traces in `ℤ[√(-2)]` reducing to `g.trace` modulo `√(-2) - 1`,
   and preserving irreducibility over `ℂ` on every subgroup of `GL₂(𝔽₃)` that acts irreducibly
   on `𝔽₃²` and contains an odd involution.
2. `H2`: Dihedral good-prime weight-1 modularity (Hecke 1926 / Maass 1949) for curves whose
   discriminant `W.Δ` is a perfect cube in `ℤ` (equivalently, the cubic resolvent `s³ + W.Δ` of
   the 3-division polynomial `Ψ₃` has a rational root, so projective mod-3 image is `V₄` or `D₄`).
3. `H3`: Octahedral good-prime weight-1 modularity (Langlands 1980 / Tunnell 1981) for curves
   whose discriminant `W.Δ` is not a cube in `ℤ` (so `s³ + W.Δ` is irreducible and the mod-3
   Galois image is all of `GL₂(𝔽₃)`).
4. `H4`: Atkin-Lehner-Li weight-1 newform projection and Deligne-Serre integrality: passing from
   a nonzero good-prime `T_p`-eigenform on `Γ₀(K)` with nebentypus `χ_{-3}` to a nonzero
   simultaneous `T_p`/`U_p`-eigenform of level `K' ∣ K` (`3 ∣ K'`) with algebraic-integer
   eigenvalues matching at all `p ∤ K`.

Unconditionally in `main`, we prove:
- the exact cubic resolvent identity `27 * R_{Ψ₃}((s + W.b₄) / 3) = s³ + W.Δ` for every
  Weierstrass curve `W`;
- the exact `q`-expansion formula for weight-1 Hecke operators `T_p` (with nebentypus `χ_{-3}`)
  and `U_p` on `CuspForm ((Gamma1 K).map (mapGL ℝ)) 1` via root-of-unity orthogonality;
- that any nonzero simultaneous weight-1 `T_p`/`U_p`-eigenform has nonzero first Fourier
  coefficient, and its normalization preserves nebentypus `χ_{-3}` and satisfies `c 1 = 1`,
  coprime multiplicativity, and the exact weight-1 good-prime and bad-prime Hecke recurrences;
- full integrality `∀ n, IsIntegral ℤ (c n)` from prime-eigenvalue integrality alone;
- existence of a global reduction homomorphism
  `φ : (integralClosure ℤ ℂ).toSubring →+* AlgebraicClosure (ZMod 3)` mapping `√(-2)` to `1`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical MatrixGroups ModularForm

private lemma cubic_resolvent_psi3_eq (W : WeierstrassCurve ℤ) (s : ℚ) :
    let p1 : ℚ := (W.b₂ : ℚ) / 3
    let p2 : ℚ := (W.b₄ : ℚ)
    let p3 : ℚ := (W.b₆ : ℚ)
    let p4 : ℚ := (W.b₈ : ℚ) / 3
    let t : ℚ := (s + (W.b₄ : ℚ)) / 3
    27 * (t ^ 3 - p2 * t ^ 2 + (p1 * p3 - 4 * p4) * t - (p1 ^ 2 * p4 - 4 * p2 * p4 + p3 ^ 2)) =
      s ^ 3 + (W.Δ : ℚ) := by
  dsimp only
  have hrel : (4 : ℚ) * (W.b₈ : ℚ) = (W.b₂ : ℚ) * (W.b₆ : ℚ) - (W.b₄ : ℚ) ^ 2 := by
    exact_mod_cast W.b_relation
  have hΔ : (W.Δ : ℚ) = -(W.b₂ : ℚ) ^ 2 * (W.b₈ : ℚ) - 8 * (W.b₄ : ℚ) ^ 3 -
      27 * (W.b₆ : ℚ) ^ 2 + 9 * (W.b₂ : ℚ) * (W.b₄ : ℚ) * (W.b₆ : ℚ) := by
    simp only [WeierstrassCurve.Δ]
    push_cast
    ring
  rw [hΔ]
  linear_combination (-3 * s + 6 * (W.b₄ : ℚ)) * hrel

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

private lemma hasSum_weight1_hecke_qExpansion {K p : ℕ} [NeZero K] (hp : p.Prime)
    (χ : ℂ) (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (τ : ℍ) :
    let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    HasSum
      (fun n : ℕ =>
        (c (p * n) + (if ¬ p ∣ K ∧ p ∣ n then χ * c (n / p) else 0)) •
          (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      ((if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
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
        (fun n : ℕ => (if ¬ p ∣ K ∧ p ∣ n then χ * c (n / p) else 0) * q ^ n)
        (if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
    by_cases hdiv : p ∣ K
    · simp only [hdiv, ↓reduceIte, not_true_eq_false, false_and, zero_mul]
      exact hasSum_zero
    · simp only [hdiv, ↓reduceIte, not_false_eq_true, true_and]
      have him1 : 0 < ((p : ℂ) * (τ : ℂ)).im := by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
        exact mul_pos hp_pos τ.im_pos
      have hq1 : Function.Periodic.qParam (1 : ℝ) (ofComplex ((p : ℂ) * (τ : ℂ))) = q ^ p := by
        rw [hq_def, Function.Periodic.qParam, Function.Periodic.qParam,
          ofComplex_apply_of_im_pos him1, ← Complex.exp_nat_mul]
        congr 1
        simp only [Complex.ofReal_one, div_one]
        ring
      have h1_base : HasSum (fun m : ℕ => χ * c m * q ^ (p * m))
          (χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) := by
        have hs := (hsum_all (ofComplex ((p : ℂ) * (τ : ℂ)))).mul_left χ
        refine hs.congr_fun fun m => ?_
        rw [hq1, ← pow_mul]
        ring
      have hcomp :
          ((fun n : ℕ => (if p ∣ n then χ * c (n / p) else 0) * q ^ n) ∘
            (fun m : ℕ => p * m)) =
            fun m : ℕ => χ * c m * q ^ (p * m) := by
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

private lemma weight1_hecke_eigen_coeff {K p : ℕ} [NeZero K] (hp : p.Prime)
    (χ : ℂ) (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℂ)
    (heig : ∀ τ : ℍ,
      (if p ∣ K then 0 else χ * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        lam * f τ)
    (n : ℕ) :
    let c : ℕ → ℂ := fun k => (qExpansion 1 f).coeff k
    c (p * n) + (if ¬ p ∣ K ∧ p ∣ n then χ * c (n / p) else 0) = lam * c n := by
  intro c
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h
  have hhas : ∀ τ : ℍ,
      HasSum
        (fun k : ℕ =>
          (c (p * k) + (if ¬ p ∣ K ∧ p ∣ k then χ * c (k / p) else 0)) •
            (Function.Periodic.qParam (1 : ℝ) τ) ^ k)
        ((lam • f) τ) := by
    intro τ
    have h := hasSum_weight1_hecke_qExpansion hp χ f τ
    rw [heig τ] at h
    exact h
  have huniq := ModularFormClass.qExpansion_coeff_unique (f := lam • f) hh hΓ hhas n
  have hsmul : (qExpansion 1 (lam • f)).coeff n = lam * c n := by
    rw [ModularForm.qExpansion_smul hh hΓ lam f]
    simp [c]
  exact huniq.trans hsmul

private lemma weight1_eigenform_coeff_one_ne_zero {K : ℕ} [NeZero K]
    (χ : ℕ → ℂ) (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (hf : f ≠ 0) (lam : ℕ → ℂ)
    (heig : ∀ p : ℕ, p.Prime → ∀ τ : ℍ,
      (if p ∣ K then 0 else χ p * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        lam p * f τ) :
    (qExpansion 1 f).coeff 1 ≠ 0 := by
  intro hc1
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h
  have hc0 : (qExpansion 1 f).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero f hh hΓ
  have hall : ∀ n : ℕ, (qExpansion 1 f).coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | m
      · exact hc0
      · exact hc1
      · have hne1 : m + 2 ≠ 1 := by omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        obtain ⟨k, hk⟩ := hpdvd
        have hk_lt : k < m + 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk0' : k = 0 := by omega
            rw [hk0', mul_zero] at hk
            omega
          nlinarith
        have hrec := weight1_hecke_eigen_coeff hp (χ p) f (lam p) (heig p hp) k
        dsimp only at hrec
        have hk_zero : (qExpansion 1 f).coeff k = 0 := ih k hk_lt
        have hkdiv_zero : (qExpansion 1 f).coeff (k / p) = 0 :=
          ih (k / p) (lt_of_le_of_lt (Nat.div_le_self k p) hk_lt)
        rw [hk_zero, mul_zero, hkdiv_zero, mul_zero, ite_self, add_zero] at hrec
        rwa [hk]
  have hq0 : qExpansion 1 (ModularFormClass.modularForm f) = 0 := by
    ext n
    simpa using hall n
  have hmod0 : ModularFormClass.modularForm f = 0 :=
    (ModularForm.qExpansion_eq_zero_iff hh hΓ (ModularFormClass.modularForm f)).mp hq0
  apply hf
  ext z
  exact DFunLike.congr_fun hmod0 z

private lemma smul_slash_weight1 (α : ℂ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (α • f) ∣[(1 : ℤ)] γ = α • (f ∣[(1 : ℤ)] γ) := by
  ext τ
  simp [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma normalized_weight1_eigenform_properties {K : ℕ} [NeZero K]
    (chi3 : ℤ → ℤ)
    (f : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (hf : f ≠ 0)
    (hf_char : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
      (f : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (f : ℍ → ℂ))
    (lam : ℕ → ℂ)
    (heig : ∀ p : ℕ, p.Prime → ∀ τ : ℍ,
      (if p ∣ K then 0 else (chi3 p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ)))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        lam p * f τ) :
    ∃ g : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1,
      (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
        (g : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (g : ℍ → ℂ)) ∧
      let c : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
      c 0 = 0 ∧
      c 1 = 1 ∧
      (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ k : ℕ,
        c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (chi3 p : ℂ) * c (p ^ k)) ∧
      (∀ p : ℕ, p.Prime → p ∣ K → ∀ k : ℕ,
        c (p ^ (k + 1)) = c p * c (p ^ k)) ∧
      (∀ p : ℕ, p.Prime → c p = lam p) := by
  let Γ := (Gamma1 K).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma1 K] at h
  have hc1_ne : (qExpansion 1 f).coeff 1 ≠ 0 :=
    weight1_eigenform_coeff_one_ne_zero (fun p => (chi3 p : ℂ)) f hf lam heig
  let α : ℂ := ((qExpansion 1 f).coeff 1)⁻¹
  let g : CuspForm Γ 1 := α • f
  have hg_char : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
      (g : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (g : ℍ → ℂ) := by
    intro γ hγ
    have hcoe : (g : ℍ → ℂ) = α • (f : ℍ → ℂ) := rfl
    rw [hcoe, smul_slash_weight1, hf_char γ hγ, smul_comm]
  let c : ℕ → ℂ := fun n => (qExpansion 1 g).coeff n
  have hcoeff_g : ∀ n : ℕ, c n = α * (qExpansion 1 f).coeff n := by
    intro n
    change (qExpansion 1 (α • f)).coeff n = α * (qExpansion 1 f).coeff n
    rw [ModularForm.qExpansion_smul hh hΓ α f]
    simp
  have hc0 : c 0 = 0 := CuspFormClass.qExpansion_coeff_zero g hh hΓ
  have hc1 : c 1 = 1 := by
    rw [hcoeff_g 1]
    exact inv_mul_cancel₀ hc1_ne
  have hrec : ∀ (p : ℕ), p.Prime → ∀ n : ℕ,
      c (p * n) + (if ¬ p ∣ K ∧ p ∣ n then (chi3 p : ℂ) * c (n / p) else 0) = lam p * c n := by
    intro p hp n
    have h := weight1_hecke_eigen_coeff hp (chi3 p : ℂ) f (lam p) (heig p hp) n
    dsimp only at h
    rw [hcoeff_g (p * n), hcoeff_g n]
    have hmul := congrArg (fun z : ℂ => α * z) h
    by_cases hcond : ¬ p ∣ K ∧ p ∣ n
    · rw [if_pos hcond] at hmul ⊢
      rw [hcoeff_g (n / p)]
      linear_combination hmul
    · rw [if_neg hcond, add_zero] at hmul ⊢
      linear_combination hmul
  have hprime : ∀ p : ℕ, p.Prime → c p = lam p := by
    intro p hp
    have h := hrec p hp 1
    have hndvd : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp
    simp only [mul_one, hndvd, and_false, ↓reduceIte, add_zero, hc1] at h
    exact h
  have hpp_good : ∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (chi3 p : ℂ) * c (p ^ k) := by
    intro p hp hpK k
    have h := hrec p hp (p ^ (k + 1))
    have hpow : p * p ^ (k + 1) = p ^ (k + 2) := by
      rw [pow_succ, pow_succ]
      ring
    have hdvd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
    have hdiv : p ^ (k + 1) / p = p ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
    rw [hpow, hdiv, ← hprime p hp] at h
    simp only [hpK, not_false_eq_true, hdvd, and_self, ↓reduceIte] at h
    linear_combination h
  have hpp_bad : ∀ p : ℕ, p.Prime → p ∣ K → ∀ k : ℕ,
      c (p ^ (k + 1)) = c p * c (p ^ k) := by
    intro p hp hpK k
    have h := hrec p hp (p ^ k)
    have hpow : p * p ^ k = p ^ (k + 1) := by
      rw [pow_succ']
    rw [hpow, ← hprime p hp] at h
    simp only [hpK, not_true_eq_false, false_and, ↓reduceIte, add_zero] at h
    exact h
  have hmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro n hcop
      rcases m with _ | _ | m'
      · simp [hc0]
      · simp [hc1]
      · have hne1 : m' + 2 ≠ 1 := by omega
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        obtain ⟨m₁, hm₁⟩ := hpdvd
        have hm₁_lt : m₁ < m' + 2 := by
          have hp2 : 2 ≤ p := hp.two_le
          have hm₁_pos : 0 < m₁ := by
            by_contra h0
            have hm₁0 : m₁ = 0 := by omega
            rw [hm₁0, mul_zero] at hm₁
            omega
          nlinarith
        have hcop_m₁ : m₁.Coprime n := by
          rw [hm₁] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).2
        have hcop_p : p.Coprime n := by
          rw [hm₁] at hcop
          exact (Nat.coprime_mul_iff_left.mp hcop).1
        have hp_ndvd_n : ¬ p ∣ n := by
          intro hpn
          have : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl hpn
          rw [hcop_p.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have h1 := hrec p hp (m₁ * n)
        have h2 := hrec p hp m₁
        have hih1 : c (m₁ * n) = c m₁ * c n := ih m₁ hm₁_lt n hcop_m₁
        rw [hm₁, mul_assoc]
        by_cases hpm₁ : p ∣ m₁
        · obtain ⟨m₂, hm₂⟩ := hpm₁
          have hm₂_lt : m₂ < m' + 2 := by
            have : m₂ ≤ m₁ := by
              rw [hm₂]
              exact Nat.le_mul_of_pos_left m₂ hp.pos
            omega
          have hcop_m₂ : m₂.Coprime n := by
            rw [hm₂] at hcop_m₁
            exact (Nat.coprime_mul_iff_left.mp hcop_m₁).2
          have hih2 : c (m₂ * n) = c m₂ * c n := ih m₂ hm₂_lt n hcop_m₂
          have hdiv1 : m₁ * n / p = m₂ * n := by
            rw [hm₂, mul_assoc, Nat.mul_div_right _ hp.pos]
          have hdiv2 : m₁ / p = m₂ := by
            rw [hm₂, Nat.mul_div_right _ hp.pos]
          have hdvd1 : p ∣ m₁ * n := by rw [hm₂, mul_assoc]; exact dvd_mul_right p (m₂ * n)
          have hdvd2 : p ∣ m₁ := by rw [hm₂]; exact dvd_mul_right p m₂
          by_cases hpK : p ∣ K
          · simp only [hpK, not_true_eq_false, false_and, ↓reduceIte, add_zero] at h1 h2
            rw [h1, hih1, ← mul_assoc, ← h2]
          · simp only [hpK, not_false_eq_true, hdvd1, hdvd2, and_self, ↓reduceIte,
              hdiv1, hdiv2] at h1 h2
            rw [hih1, hih2] at h1
            linear_combination h1 - c n * h2
        · have hndvd1 : ¬ p ∣ m₁ * n := fun h =>
            (hp.dvd_mul.mp h).elim hpm₁ hp_ndvd_n
          simp only [hpm₁, hndvd1, and_false, ↓reduceIte, add_zero] at h1 h2
          rw [h1, hih1, ← mul_assoc, ← h2]
  exact ⟨g, hg_char, hc0, hc1, hmul, hpp_good, hpp_bad, hprime⟩

private lemma isIntegral_all_coeffs_of_prime_eigenvalues
    {K : ℕ} {chi3 : ℤ → ℤ} {c : ℕ → ℂ}
    (hc0 : c 0 = 0)
    (hc1 : c 1 = 1)
    (hmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hpp_good : ∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (chi3 p : ℂ) * c (p ^ k))
    (hpp_bad : ∀ p : ℕ, p.Prime → p ∣ K → ∀ k : ℕ,
      c (p ^ (k + 1)) = c p * c (p ^ k))
    (hprime_int : ∀ p : ℕ, p.Prime → IsIntegral ℤ (c p)) :
    ∀ n : ℕ, IsIntegral ℤ (c n) := by
  have hpp_int : ∀ p : ℕ, p.Prime → ∀ k : ℕ, IsIntegral ℤ (c (p ^ k)) := by
    intro p hp k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | j
      · simpa [hc1] using (isIntegral_one : IsIntegral ℤ (1 : ℂ))
      · simpa using hprime_int p hp
      · by_cases hpK : p ∣ K
        · rw [hpp_bad p hp hpK (j + 1)]
          exact (hprime_int p hp).mul (ih (j + 1) (by omega))
        · rw [hpp_good p hp hpK j]
          exact ((hprime_int p hp).mul (ih (j + 1) (by omega))).sub
            ((isIntegral_intCast (chi3 p)).mul (ih j (by omega)))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | m
    · rw [hc0]
      exact isIntegral_zero
    · rw [hc1]
      exact isIntegral_one
    · have hn_pos : 0 < m + 2 := by omega
      have hne1 : m + 2 ≠ 1 := by omega
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      let k := (m + 2).factorization p
      let r := (m + 2) / p ^ k
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn_pos.ne' hpdvd
      have hdecomp : p ^ k * r = m + 2 := Nat.ordProj_mul_ordCompl_eq_self (m + 2) p
      have hpr : ¬ p ∣ r := Nat.not_dvd_ordCompl hp hn_pos.ne'
      have hcop : (p ^ k).Coprime r := (hp.coprime_iff_not_dvd.mpr hpr).pow_left k
      have hr_lt : r < m + 2 := by
        have hpk_ge2 : 2 ≤ p ^ k := by
          have hp2 : 2 ≤ p := hp.two_le
          have hle : p ^ 1 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
          rw [pow_one] at hle
          omega
        have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 => by
          rw [hr0, mul_zero] at hdecomp
          omega
        nlinarith
      rw [← hdecomp, hmul _ _ hcop]
      exact (hpp_int p hp k).mul (ih r hr_lt)

private lemma exists_algInt_mod3_hom [Fact (Nat.Prime 3)] :
    let A : Subring ℂ := (integralClosure ℤ ℂ).toSubring
    let w : ℂ := (Real.sqrt 2 : ℂ) * Complex.I
    ∃ φ : A →+* AlgebraicClosure (ZMod 3),
      ∀ (a b : ℤ) (hmem : (a : ℂ) + (b : ℂ) * w ∈ A),
        φ ⟨(a : ℂ) + (b : ℂ) * w, hmem⟩ = ((a + b : ℤ) : AlgebraicClosure (ZMod 3)) := by
  intro A w
  have hw_sq : w ^ 2 = (-2 : ℂ) := by
    dsimp only [w]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hw_int : IsIntegral ℤ w := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C 2, ?_, ?_⟩
    · have h1 : (Polynomial.X ^ 2 : Polynomial ℤ).Monic := Polynomial.monic_X_pow 2
      have hdeg : (Polynomial.C (2 : ℤ) : Polynomial ℤ).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree := by
        rw [Polynomial.degree_X_pow]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
      exact h1.add_of_left hdeg
    · simp [hw_sq]
  let wA : A := ⟨w, hw_int⟩
  let I : Ideal A := Ideal.span ({wA - 1} : Set A)
  have hI_ne_top : I ≠ ⊤ := by
    intro htop
    have h1mem : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1mem
    obtain ⟨x, hx⟩ := h1mem
    have hmul_c : (w - 1) * x.1 = 1 := by
      have h := congrArg (fun z : A => (z : ℂ)) hx
      simpa [wA] using h.symm
    have hw_sub_ne : w - 1 ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp only [w, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_im, Complex.zero_im, mul_one, zero_mul, add_zero,
        sub_zero] at him
      have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have h3x : 3 * x.1 = -(w + 1) := by
      have hmul0 : (w - 1) * (3 * x.1 + (w + 1)) = 0 := by
        linear_combination 3 * hmul_c + hw_sq
      have hzero : 3 * x.1 + (w + 1) = 0 := (mul_eq_zero.mp hmul0).resolve_left hw_sub_ne
      linear_combination hzero
    have hw_conj : starRingEnd ℂ w = -w := by
      dsimp only [w]
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have h3x_conj : 3 * starRingEnd ℂ x.1 = w - 1 := by
      have h := congrArg (starRingEnd ℂ) h3x
      rw [map_mul, map_ofNat, map_neg, map_add, hw_conj, map_one] at h
      linear_combination h
    have hprod_eq : x.1 * starRingEnd ℂ x.1 = ((1 / 3 : ℚ) : ℂ) := by
      have h9 : (3 * x.1) * (3 * starRingEnd ℂ x.1) = (3 : ℂ) := by
        rw [h3x, h3x_conj]
        linear_combination -hw_sq
      have h9' : (9 : ℂ) * (x.1 * starRingEnd ℂ x.1) = 3 := by linear_combination h9
      push_cast
      linear_combination (1 / 9 : ℂ) * h9'
    have hx_int : IsIntegral ℤ x.1 := x.2
    have hx_conj_int : IsIntegral ℤ (starRingEnd ℂ x.1) := by
      obtain ⟨p, hpmonic, hpeval⟩ := hx_int
      refine ⟨p, hpmonic, ?_⟩
      have h := congrArg (starRingEnd ℂ) hpeval
      rw [map_zero, Polynomial.hom_eval₂] at h
      have hcomp : (starRingEnd ℂ).comp (algebraMap ℤ ℂ) = algebraMap ℤ ℂ := by
        ext
        simp
      rwa [hcomp] at h
    have hrat_c_int : IsIntegral ℤ (((1 / 3 : ℚ) : ℂ)) := by
      rw [← hprod_eq]
      exact hx_int.mul hx_conj_int
    have hrat_int : IsIntegral ℤ (1 / 3 : ℚ) := by
      have hcomp : ((1 / 3 : ℚ) : ℂ) = algebraMap ℚ ℂ (1 / 3 : ℚ) := rfl
      rw [hcomp] at hrat_c_int
      exact (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp hrat_c_int
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrat_int
    have h3k : (3 : ℚ) * (k : ℚ) = 1 := by
      have hk' : (k : ℚ) = 1 / 3 := hk
      linarith
    have h3k_int : (3 : ℤ) * k = 1 := by exact_mod_cast h3k
    omega
  obtain ⟨m, hm_max, hI_le⟩ := Ideal.exists_le_maximal I hI_ne_top
  have hw_sub_mem : wA - 1 ∈ m := hI_le (Ideal.subset_span (Set.mem_singleton _))
  have h3_mem : (3 : A) ∈ m := by
    have hprod : -(wA + 1) * (wA - 1) = (3 : A) := by
      apply Subtype.ext
      change -(w + 1) * (w - 1) = (3 : ℂ)
      linear_combination -hw_sq
    rw [← hprod]
    exact m.mul_mem_left (-(wA + 1)) hw_sub_mem
  have : Ideal.IsMaximal m := hm_max
  let F := A ⧸ m
  let : Field F := Ideal.Quotient.field m
  have h3F : ((3 : ℕ) : F) = 0 := by
    have hmk : Ideal.Quotient.mk m ((3 : ℕ) : A) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (by simpa using h3_mem)
    simpa only [map_natCast] using hmk
  have hcharF : CharP F 3 := by
    have h3dvd : ringChar F ∣ 3 := (ringChar.spec F 3).mp h3F
    have hrc_ne1 : ringChar F ≠ 1 := by
      intro h1
      have h10 : ((1 : ℕ) : F) = 0 := by
        rw [← h1]
        exact ringChar.Nat.cast_ringChar
      simp at h10
    have hrc_eq : ringChar F = 3 := (Nat.prime_three.eq_one_or_self_of_dvd _ h3dvd).resolve_left hrc_ne1
    rw [← hrc_eq]
    exact ringChar.charP F
  have : CharP F 3 := hcharF
  let : Algebra (ZMod 3) F := ZMod.algebra F 3
  have halg : Algebra.IsAlgebraic (ZMod 3) F := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, hpmonic, hpeval⟩ := x.2
    have hpevalA : Polynomial.eval₂ (algebraMap ℤ A) x p = 0 := by
      apply Subtype.ext
      have hcomm : A.subtype (Polynomial.eval₂ (algebraMap ℤ A) x p) =
          Polynomial.eval₂ (algebraMap ℤ ℂ) x.1 p := by
        rw [Polynomial.hom_eval₂]
        congr 1
      change A.subtype (Polynomial.eval₂ (algebraMap ℤ A) x p) = 0
      rw [hcomm, hpeval]
    let q : Polynomial (ZMod 3) := p.map (Int.castRingHom (ZMod 3))
    have hq_monic : q.Monic := hpmonic.map (Int.castRingHom (ZMod 3))
    have hq_ne : q ≠ 0 := hq_monic.ne_zero
    have hq_eval : Polynomial.aeval (Ideal.Quotient.mk m x) q = 0 := by
      have hmk0 : Ideal.Quotient.mk m (Polynomial.eval₂ (algebraMap ℤ A) x p) = 0 := by
        rw [hpevalA, map_zero]
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (ZMod 3) F).comp (Int.castRingHom (ZMod 3)) =
          (Ideal.Quotient.mk m).comp (algebraMap ℤ A) := by
        ext
        simp
      rw [hcomp, ← Polynomial.hom_eval₂]
      exact hmk0
    exact ⟨q, hq_ne, hq_eval⟩
  have : Algebra.IsAlgebraic (ZMod 3) F := halg
  let ψ : F →ₐ[ZMod 3] AlgebraicClosure (ZMod 3) := IsAlgClosed.lift
  let φ : A →+* AlgebraicClosure (ZMod 3) := ψ.toRingHom.comp (Ideal.Quotient.mk m)
  refine ⟨φ, fun a b hmem => ?_⟩
  have hφ_w : φ wA = 1 := by
    have hsub0 : Ideal.Quotient.mk m (wA - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hw_sub_mem
    have hweq : Ideal.Quotient.mk m wA = 1 := by
      rw [map_sub, map_one, sub_eq_zero] at hsub0
      exact hsub0
    show ψ (Ideal.Quotient.mk m wA) = 1
    rw [hweq, map_one]
  have hmem_eq : (⟨(a : ℂ) + (b : ℂ) * w, hmem⟩ : A) = (a : A) + (b : A) * wA := by
    apply Subtype.ext
    simp [wA]
  rw [hmem_eq, map_add, map_mul, hφ_w, mul_one, map_intCast, map_intCast, ← Int.cast_add]

/-- Pillar 1 (Langlands-Tunnell algebraic lift): existence of an injective group homomorphism
`ι : GL (Fin 2) (ZMod 3) →* GL (Fin 2) ℂ` with determinant `χ_{-3} ∘ det`, traces in `ℤ[√(-2)]`
reducing to `g.trace` modulo `√(-2) - 1`, and preserving complex irreducibility on every subgroup
of `GL₂(𝔽₃)` that acts irreducibly on `𝔽₃²` and contains an odd involution. -/
def H1 : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  let w : ℂ := (Real.sqrt 2 : ℂ) * Complex.I
  ∃ ι : GL (Fin 2) (ZMod 3) →* GL (Fin 2) ℂ,
    Function.Injective ι ∧
    (∀ g : GL (Fin 2) (ZMod 3),
      (ι g).1.det = (chi3 (ZMod.val g.1.det : ℤ) : ℂ)) ∧
    (∀ g : GL (Fin 2) (ZMod 3),
      ∃ a b : ℤ, (ι g).1.trace = (a : ℂ) + (b : ℂ) * w ∧
        ((a + b : ℤ) : ZMod 3) = g.1.trace) ∧
    (∀ G : Subgroup (GL (Fin 2) (ZMod 3)),
      (∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ c : ZMod 3, g.1.mulVec v ≠ c • v) →
      (∃ c ∈ G, c ^ 2 = 1 ∧ c.1.det = 2) →
      ∑ g ∈ (Finset.univ.filter (· ∈ G)), ‖(ι g).1.trace‖ ^ 2 = (Nat.card G : ℝ))

/-- Pillar 2 (Dihedral weight-1 modularity, Hecke 1926 / Maass 1949): good-prime weight-1 cusp
eigenform modularity for globally minimal semistable curves with irreducible mod-3 representation
whose discriminant `W.Δ` is a cube in `ℤ` (dihedral projective mod-3 image `V₄` or `D₄`). -/
def H2 : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  let w : ℂ := (Real.sqrt 2 : ℂ) * Complex.I
  ∀ (ι : GL (Fin 2) (ZMod 3) →* GL (Fin 2) ℂ),
    Function.Injective ι →
    (∀ g : GL (Fin 2) (ZMod 3),
      (ι g).1.det = (chi3 (ZMod.val g.1.det : ℤ) : ℂ)) →
    (∀ g : GL (Fin 2) (ZMod 3),
      ∃ a b : ℤ, (ι g).1.trace = (a : ℂ) + (b : ℂ) * w ∧
        ((a + b : ℤ) : ZMod 3) = g.1.trace) →
    (∀ G : Subgroup (GL (Fin 2) (ZMod 3)),
      (∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ c : ZMod 3, g.1.mulVec v ≠ c • v) →
      (∃ c ∈ G, c ^ 2 = 1 ∧ c.1.det = 2) →
      ∑ g ∈ (Finset.univ.filter (· ∈ G)), ‖(ι g).1.trace‖ ^ 2 = (Nat.card G : ℝ)) →
    ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
      (¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
        3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) →
      (∃ d : ℤ, W.Δ = d ^ 3) →
      let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
      let ap (p : ℕ) : ℤ :=
        (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
      ∃ K : ℕ, 0 < K ∧ 3 ∣ K ∧ (∀ p : ℕ, p.Prime → p ∣ K → p ∣ 3 * N) ∧
        ∃ (h₀ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ),
          h₀ ≠ 0 ∧
          (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
            (h₀ : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (h₀ : ℍ → ℂ)) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ τ : ℍ,
            (chi3 p : ℂ) * h₀ (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                h₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              lam p * h₀ τ) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            ∃ g : GL (Fin 2) (ZMod 3),
              g.1.trace = (ap p : ZMod 3) ∧
              g.1.det = (p : ZMod 3) ∧
              lam p = (ι g).1.trace)

/-- Pillar 3 (Octahedral weight-1 modularity, Langlands 1980 / Tunnell 1981): good-prime weight-1
cusp eigenform modularity for globally minimal semistable curves with irreducible mod-3
representation whose discriminant `W.Δ` is not a cube in `ℤ` (full octahedral image `GL₂(𝔽₃)`). -/
def H3 : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  let w : ℂ := (Real.sqrt 2 : ℂ) * Complex.I
  ∀ (ι : GL (Fin 2) (ZMod 3) →* GL (Fin 2) ℂ),
    Function.Injective ι →
    (∀ g : GL (Fin 2) (ZMod 3),
      (ι g).1.det = (chi3 (ZMod.val g.1.det : ℤ) : ℂ)) →
    (∀ g : GL (Fin 2) (ZMod 3),
      ∃ a b : ℤ, (ι g).1.trace = (a : ℂ) + (b : ℂ) * w ∧
        ((a + b : ℤ) : ZMod 3) = g.1.trace) →
    (∀ G : Subgroup (GL (Fin 2) (ZMod 3)),
      (∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ c : ZMod 3, g.1.mulVec v ≠ c • v) →
      (∃ c ∈ G, c ^ 2 = 1 ∧ c.1.det = 2) →
      ∑ g ∈ (Finset.univ.filter (· ∈ G)), ‖(ι g).1.trace‖ ^ 2 = (Nat.card G : ℝ)) →
    ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
      (¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
        3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) →
      (¬ ∃ d : ℤ, W.Δ = d ^ 3) →
      let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
      let ap (p : ℕ) : ℤ :=
        (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
      ∃ K : ℕ, 0 < K ∧ 3 ∣ K ∧ (∀ p : ℕ, p.Prime → p ∣ K → p ∣ 3 * N) ∧
        ∃ (h₀ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ),
          h₀ ≠ 0 ∧
          (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
            (h₀ : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (h₀ : ℍ → ℂ)) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ τ : ℍ,
            (chi3 p : ℂ) * h₀ (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                h₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              lam p * h₀ τ) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            ∃ g : GL (Fin 2) (ZMod 3),
              g.1.trace = (ap p : ZMod 3) ∧
              g.1.det = (p : ZMod 3) ∧
              lam p = (ι g).1.trace)

/-- Pillar 4 (Atkin-Lehner-Li weight-1 newform projection & Deligne-Serre integrality):
any nonzero weight-1 cusp form on `Γ₀(K)` with nebentypus `χ_{-3}` (`3 ∣ K`) that is a
simultaneous good-prime `T_p`-eigenform (`p ∤ K`) determines a nonzero weight-1 cusp form of level
`K' ∣ K` (`3 ∣ K'`) with nebentypus `χ_{-3}` that is a simultaneous eigenform of all `T_p`
(`p ∤ K'`) and `U_p` (`p ∣ K'`) with algebraic-integer eigenvalues matching at all `p ∤ K`. -/
def H4 : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  ∀ (K : ℕ), 0 < K → 3 ∣ K →
    ∀ (h₀ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ),
      h₀ ≠ 0 →
      (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
        (h₀ : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (h₀ : ℍ → ℂ)) →
      (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ τ : ℍ,
        (chi3 p : ℂ) * h₀ (ofComplex ((p : ℂ) * (τ : ℂ))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
            h₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          lam p * h₀ τ) →
      ∃ (K' : ℕ), 0 < K' ∧ 3 ∣ K' ∧ K' ∣ K ∧
        ∃ (h₁ : CuspForm ((Gamma1 K').map (mapGL ℝ)) 1) (mu : ℕ → ℂ),
          h₁ ≠ 0 ∧
          (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K' →
            (h₁ : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (h₁ : ℍ → ℂ)) ∧
          (∀ p : ℕ, p.Prime → ∀ τ : ℍ,
            (if p ∣ K' then 0 else (chi3 p : ℂ) * h₁ (ofComplex ((p : ℂ) * (τ : ℂ)))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                h₁ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              mu p * h₁ τ) ∧
          (∀ p : ℕ, p.Prime → IsIntegral ℤ (mu p)) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ K → mu p = lam p)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hLift hDih hOct hNew
  dsimp only [OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H2]
  intro W hΔ hcop hno3
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let chi3 : ℤ → ℤ := fun d => if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
  let ap : ℕ → ℤ := fun p =>
    (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
  obtain ⟨ι, hι_inj, hι_det, hι_tr, hι_irred⟩ := hLift
  obtain ⟨K, hK_pos, h3K, hK_supp, h₀, lam, hh₀_ne, hh₀_char, hh₀_good, hlam_ap⟩ :
      ∃ K : ℕ, 0 < K ∧ 3 ∣ K ∧ (∀ p : ℕ, p.Prime → p ∣ K → p ∣ 3 * N) ∧
        ∃ (h₀ : CuspForm ((Gamma1 K).map (mapGL ℝ)) 1) (lam : ℕ → ℂ),
          h₀ ≠ 0 ∧
          (∀ γ : SL(2, ℤ), γ ∈ Gamma0 K →
            (h₀ : ℍ → ℂ) ∣[(1 : ℤ)] γ = (chi3 (γ 1 1) : ℂ) • (h₀ : ℍ → ℂ)) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ K → ∀ τ : ℍ,
            (chi3 p : ℂ) * h₀ (ofComplex ((p : ℂ) * (τ : ℂ))) +
              ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p,
                h₀ (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
              lam p * h₀ τ) ∧
          (∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            ∃ g : GL (Fin 2) (ZMod 3),
              g.1.trace = (ap p : ZMod 3) ∧
              g.1.det = (p : ZMod 3) ∧
              lam p = (ι g).1.trace) := by
    by_cases hcube : ∃ d : ℤ, W.Δ = d ^ 3
    · exact hDih ι hι_inj hι_det hι_tr hι_irred W hΔ hcop hno3 hcube
    · exact hOct ι hι_inj hι_det hι_tr hι_irred W hΔ hcop hno3 hcube
  obtain ⟨K', hK'_pos, h3K', hK'_dvd, h₁, mu, hh₁_ne, hh₁_char, hh₁_all, hmu_int, hmu_eq⟩ :=
    hNew K hK_pos h3K h₀ lam hh₀_ne hh₀_char hh₀_good
  have hK'_supp : ∀ p : ℕ, p.Prime → p ∣ K' → p ∣ 3 * N :=
    fun p hp hpK' => hK_supp p hp (dvd_trans hpK' hK'_dvd)
  have : NeZero K' := ⟨hK'_pos.ne'⟩
  obtain ⟨h, hh_char, hc0, hc1, hcmul, hcpp_good, hcpp_bad, hcprime⟩ :=
    normalized_weight1_eigenform_properties chi3 h₁ hh₁_ne hh₁_char mu hh₁_all
  dsimp only at hc0 hc1 hcmul hcpp_good hcpp_bad hcprime
  have hprime_int : ∀ p : ℕ, p.Prime → IsIntegral ℤ ((qExpansion 1 h).coeff p) := by
    intro p hp
    rw [hcprime p hp]
    exact hmu_int p hp
  have hc_int : ∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 h).coeff n) :=
    isIntegral_all_coeffs_of_prime_eigenvalues hc0 hc1 hcmul hcpp_good hcpp_bad hprime_int
  let A : Subring ℂ := (integralClosure ℤ ℂ).toSubring
  have hA : ∀ n : ℕ, (qExpansion 1 h).coeff n ∈ A := hc_int
  obtain ⟨φ, hφ_zw⟩ := exists_algInt_mod3_hom
  refine ⟨K', hK'_pos, h3K', hK'_supp, h, hh_char, hc1, hcmul, hcpp_good, hc_int, A, hA, φ, ?_⟩
  intro p hp hp3N
  have hpK : ¬ p ∣ K := fun h => hp3N (hK_supp p hp h)
  obtain ⟨g, hg_tr, _hg_det, hlam_eq⟩ := hlam_ap p hp hp3N
  obtain ⟨a, b, htr_eq, hab_mod⟩ := hι_tr g
  have hcp_eq : (qExpansion 1 h).coeff p =
      (a : ℂ) + (b : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I) := by
    rw [hcprime p hp, hmu_eq p hp hpK, hlam_eq, htr_eq]
  have hsub : (⟨(qExpansion 1 h).coeff p, hA p⟩ : A) =
      ⟨(a : ℂ) + (b : ℂ) * ((Real.sqrt 2 : ℂ) * Complex.I), hcp_eq ▸ hA p⟩ :=
    Subtype.ext hcp_eq
  rw [hsub, hφ_zw a b (hcp_eq ▸ hA p)]
  have hmod_eq : ((a + b : ℤ) : ZMod 3) = (ap p : ZMod 3) := hab_mod.trans hg_tr
  have hmap := congrArg (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) hmod_eq
  simpa only [map_intCast] using hmap

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
