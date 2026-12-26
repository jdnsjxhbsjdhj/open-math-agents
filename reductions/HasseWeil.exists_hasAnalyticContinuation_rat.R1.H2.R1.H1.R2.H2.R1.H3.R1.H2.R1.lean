import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

-- Credit: @bigdegenenergy

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1.H2`
(good-prime modularity for semistable short integral Weierstrass curves with irreducible mod-3
representation) to four canonical components:

1. `H1`: Existence of a globally minimal semistable integral model `W : WeierstrassCurve ℤ`
   (`W.Δ ≠ 0`, `IsCoprime W.c₄ W.Δ`) related by `C • E = W.baseChange ℚ`, matching the
   adic-completion conductor `N = ∏ p ∈ W.Δ.natAbs.primeFactors, p` and evaluating
   `E.LFunction p = p + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point`
   at all good primes `p ∤ W.Δ`.
2. `H2`: Residual mod-3 modularity (Langlands-Tunnell + Deligne-Serre + Ribet level-lowering)
   for globally minimal semistable integral models `W` with no rational root of the 3-division
   polynomial `3 x^4 + W.b₂ x^3 + 3 W.b₄ x^2 + 3 W.b₆ x + W.b₈`.
3. `H3`: Modularity lifting (Wiles / Taylor-Wiles `R = T` at `p = 3`), lifting residual mod-3
   modularity to a normalized weight-2 Hecke eigenform on `Γ₀(N)` matching good-prime point
   counts at all primes `p ∤ 3 * N`.
4. `H4`: Local-global compatibility at the prime `p = 3` when `3 ∤ N` (Carayol / Eichler-Shimura),
   upgrading eigenvalue agreement from `p ∤ 3 * N` to all good primes `p ∤ N`.

Unconditionally in `main`, we prove:
- exact weight-8 covariance of the 3-division polynomial `Ψ₃(C • W, x) = u⁻⁸ Ψ₃(W, u² x + r)`
  under admissible `VariableChange ℚ`, transferring irreducibility from the short model `E`
  to the globally minimal integral model `W`;
- the exact `q`-expansion sum of the weight-2 good-prime Hecke operator `T_p` on any
  `f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2`;
- that normalized `q`-expansion multiplicativity and good-prime quadratic recurrence imply
  both `f ≠ 0` and the exact analytic Hecke eigenform equation `T_p f τ = (E.LFunction p) * f τ`
  for every good prime `p ∤ N` and every `τ : ℍ`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1

open Complex Real UpperHalfPlane CongruenceSubgroup IsDedekindDomain NumberField
open WeierstrassCurve Matrix.SpecialLinearGroup
open scoped Classical

private lemma psi3_variableChange (W : WeierstrassCurve ℚ) (C : VariableChange ℚ) (x : ℚ) :
    3 * x ^ 4 + (C • W).b₂ * x ^ 3 + 3 * (C • W).b₄ * x ^ 2 + 3 * (C • W).b₆ * x + (C • W).b₈ =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 8 *
        (3 * ((C.u : ℚ) ^ 2 * x + C.r) ^ 4 +
          W.b₂ * ((C.u : ℚ) ^ 2 * x + C.r) ^ 3 +
          3 * W.b₄ * ((C.u : ℚ) ^ 2 * x + C.r) ^ 2 +
          3 * W.b₆ * ((C.u : ℚ) ^ 2 * x + C.r) +
          W.b₈) := by
  have hu : ((C.u⁻¹ : ℚˣ) : ℚ) * (C.u : ℚ) = 1 := C.u.inv_mul
  rw [WeierstrassCurve.variableChange_b₂, WeierstrassCurve.variableChange_b₄,
    WeierstrassCurve.variableChange_b₆, WeierstrassCurve.variableChange_b₈]
  have h2 : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (C.u : ℚ) ^ 2 = 1 := by
    rw [← mul_pow, hu, one_pow]
  have h4 : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (C.u : ℚ) ^ 4 = 1 := by
    rw [← mul_pow, hu, one_pow]
  have h6 : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6 * (C.u : ℚ) ^ 6 = 1 := by
    rw [← mul_pow, hu, one_pow]
  have h8 : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 8 * (C.u : ℚ) ^ 8 = 1 := by
    rw [← mul_pow, hu, one_pow]
  linear_combination
    -3 * x ^ 4 * h8
    - x ^ 3 * ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * (W.b₂ + 12 * C.r) * h6
    - 3 * x ^ 2 * ((C.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (W.b₄ + C.r * W.b₂ + 6 * C.r ^ 2) * h4
    - 3 * x * ((C.u⁻¹ : ℚˣ) : ℚ) ^ 6 * (W.b₆ + 2 * C.r * W.b₄ + C.r ^ 2 * W.b₂ + 4 * C.r ^ 3) * h2

private lemma no_root_psi3_of_variableChange (A B : ℤ) (C : VariableChange ℚ)
    (W : WeierstrassCurve ℤ)
    (hCE : C • (⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ) = W.baseChange ℚ)
    (hno : ¬ ∃ x : ℚ, 3 * x ^ 4 + 6 * (A : ℚ) * x ^ 2 + 12 * (B : ℚ) * x - (A : ℚ) ^ 2 = 0) :
    ¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0 := by
  rintro ⟨x, hx⟩
  let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hWb2 : (C • E).b₂ = (W.b₂ : ℚ) := by
    rw [hCE, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]; rfl
  have hWb4 : (C • E).b₄ = (W.b₄ : ℚ) := by
    rw [hCE, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₄]; rfl
  have hWb6 : (C • E).b₆ = (W.b₆ : ℚ) := by
    rw [hCE, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₆]; rfl
  have hWb8 : (C • E).b₈ = (W.b₈ : ℚ) := by
    rw [hCE, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₈]; rfl
  have hcov := psi3_variableChange E C x
  rw [hWb2, hWb4, hWb6, hWb8, hx] at hcov
  have hu_ne : ((C.u⁻¹ : ℚˣ) : ℚ) ^ 8 ≠ 0 := pow_ne_zero 8 (Units.ne_zero C.u⁻¹)
  have hy : 3 * ((C.u : ℚ) ^ 2 * x + C.r) ^ 4 +
      E.b₂ * ((C.u : ℚ) ^ 2 * x + C.r) ^ 3 +
      3 * E.b₄ * ((C.u : ℚ) ^ 2 * x + C.r) ^ 2 +
      3 * E.b₆ * ((C.u : ℚ) ^ 2 * x + C.r) +
      E.b₈ = 0 := by
    rcases mul_eq_zero.mp hcov.symm with h0 | h0
    · exact absurd h0 hu_ne
    · exact h0
  apply hno
  refine ⟨(C.u : ℚ) ^ 2 * x + C.r, ?_⟩
  have hEb2 : E.b₂ = 0 := by simp [E, WeierstrassCurve.b₂]
  have hEb4 : E.b₄ = 2 * (A : ℚ) := by simp [E, WeierstrassCurve.b₄]
  have hEb6 : E.b₆ = 4 * (B : ℚ) := by simp [E, WeierstrassCurve.b₆]
  have hEb8 : E.b₈ = -((A : ℚ) ^ 2) := by simp [E, WeierstrassCurve.b₈]
  rw [hEb2, hEb4, hEb6, hEb8] at hy
  linear_combination hy

private lemma prime_dvd_rad_iff {Δ : ℤ} (hΔ : Δ ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ Δ.natAbs.primeFactors, q) ↔ (p : ℤ) ∣ Δ := by
  have hne : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [Int.natCast_dvd]
  constructor
  · intro h
    rw [hp.prime.dvd_finsetProd_iff] at h
    obtain ⟨q, hq, hpq⟩ := h
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp hpq
    subst heq
    exact Nat.dvd_of_mem_primeFactors hq
  · intro h
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hne⟩)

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

private lemma hasSum_good_hecke_qExpansion {N p : ℕ} [NeZero N] (hp : p.Prime)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (τ : ℍ) :
    let c : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n
    HasSum
      (fun n : ℕ =>
        (c (p * n) + (if p ∣ n then (p : ℂ) * c (n / p) else 0)) *
          (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      ((p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
  intro c
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : 0 < Γ.strictWidthInfty := Γ.strictWidthInfty_pos
  have hΓ : Γ.strictWidthInfty ∈ Γ.strictPeriods := Γ.strictWidthInfty_mem_strictPeriods
  have hwidth : Γ.strictWidthInfty = 1 := strictWidthInfty_Gamma0 N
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
        (fun n : ℕ => (if p ∣ n then (p : ℂ) * c (n / p) else 0) * q ^ n)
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
        ((fun n : ℕ => (if p ∣ n then (p : ℂ) * c (n / p) else 0) * q ^ n) ∘
          (fun m : ℕ => p * m)) =
          fun m : ℕ => (p : ℂ) * c m * q ^ (p * m) := by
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
  ring

private lemma good_hecke_coeff_rel {c : ℕ → ℂ} {p : ℕ} (hp : p.Prime)
    (hc0 : c 0 = 0)
    (hmul : ∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n)
    (hrec : ∀ k : ℕ, c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k))
    (n : ℕ) :
    c (p * n) + (if p ∣ n then (p : ℂ) * c (n / p) else 0) = c p * c n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [hc0]
  · set k : ℕ := n.factorization p
    set m : ℕ := n / p ^ k
    have hord : p ^ k ∣ n := Nat.ordProj_dvd n p
    have hn_eq : p ^ k * m = n := Nat.mul_div_cancel' hord
    have hm_ndvd : ¬ p ∣ m := by
      intro hpm
      have hpow : p ^ (k + 1) ∣ n := by
        rw [pow_succ, ← hn_eq]
        exact mul_dvd_mul_left (p ^ k) hpm
      have hle : k + 1 ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization hn_pos.ne').mp hpow
      omega
    have hcop_pm : p.Coprime m := hp.coprime_iff_not_dvd.mpr hm_ndvd
    rcases k with _ | j
    · have hndvd_n : ¬ p ∣ n := by
        simpa [m] using hm_ndvd
      have hcop_pn : p.Coprime n := hp.coprime_iff_not_dvd.mpr hndvd_n
      simp only [hndvd_n, ↓reduceIte, add_zero]
      exact hmul p n hcop_pn
    · have hdvd_n : p ∣ n := by
        rw [← hn_eq, pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right p _) m
      have hpn_eq : p * n = p ^ (j + 2) * m := by
        rw [← hn_eq]
        ring
      have hdiv_eq : n / p = p ^ j * m := by
        have h1 : n = p * (p ^ j * m) := by
          rw [← hn_eq, pow_succ', mul_assoc]
        rw [h1, Nat.mul_div_right _ hp.pos]
      have hcop0 : (p ^ j).Coprime m := hcop_pm.pow_left j
      have hcop1 : (p ^ (j + 1)).Coprime m := hcop_pm.pow_left (j + 1)
      have hcop2 : (p ^ (j + 2)).Coprime m := hcop_pm.pow_left (j + 2)
      simp only [hdvd_n, ↓reduceIte]
      rw [hpn_eq, hdiv_eq, ← hn_eq, hmul _ _ hcop2, hmul _ _ hcop0, hmul _ _ hcop1, hrec j]
      ring

private lemma cuspForm_ne_zero_of_coeff_one {N : ℕ} [NeZero N]
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) (hc1 : (qExpansion 1 f).coeff 1 = 1) :
    f ≠ 0 := by
  intro hf0
  subst hf0
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  have h0 : (qExpansion 1 (0 : CuspForm Γ 2)).coeff 1 = 0 := by
    have hq : qExpansion 1 (0 : ModularForm Γ 2) = 0 :=
      (ModularForm.qExpansion_eq_zero_iff hh hΓ (0 : ModularForm Γ 2)).mpr rfl
    change (qExpansion 1 (0 : ModularForm Γ 2)).coeff 1 = 0
    rw [hq]
    simp
  rw [h0] at hc1
  exact zero_ne_one hc1

private lemma good_hecke_eigenform_of_qExpansion {N p : ℕ} [NeZero N] (hp : p.Prime)
    (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (hmul : ∀ m n : ℕ, m.Coprime n →
      (qExpansion 1 f).coeff (m * n) = (qExpansion 1 f).coeff m * (qExpansion 1 f).coeff n)
    (hrec : ∀ k : ℕ, (qExpansion 1 f).coeff (p ^ (k + 2)) =
      (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff (p ^ (k + 1)) -
        (p : ℂ) * (qExpansion 1 f).coeff (p ^ k))
    (τ : ℍ) :
    (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
      ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
      (qExpansion 1 f).coeff p * f τ := by
  let Γ := (Gamma0 N).map (mapGL ℝ)
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hΓ : (1 : ℝ) ∈ Γ.strictPeriods := by
    have h := Γ.strictWidthInfty_mem_strictPeriods
    rwa [strictWidthInfty_Gamma0 N] at h
  have hc0 : (qExpansion 1 f).coeff 0 = 0 := CuspFormClass.qExpansion_coeff_zero f hh hΓ
  have h1 := hasSum_good_hecke_qExpansion hp f τ
  dsimp only at h1
  have h2 : HasSum
      (fun n : ℕ =>
        ((qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) *
          (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      ((qExpansion 1 f).coeff p * f τ) := by
    have hs := (ModularForm.hasSum_qExpansion f hh hΓ τ).mul_left ((qExpansion 1 f).coeff p)
    refine hs.congr_fun fun n => ?_
    ring
  have h1' : HasSum
      (fun n : ℕ =>
        ((qExpansion 1 f).coeff p * (qExpansion 1 f).coeff n) *
          (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      ((p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ)))) := by
    refine h1.congr_fun fun n => ?_
    rw [good_hecke_coeff_rel (c := fun k => (qExpansion 1 f).coeff k) hp hc0 hmul hrec n]
  exact h1'.unique h2

private lemma transport_good_eigenform {N₁ N₂ : ℕ} (hN : N₁ = N₂)
    (f : CuspForm ((Gamma0 N₂).map (mapGL ℝ)) 2) (hf : f ≠ 0)
    (a : ℕ → ℂ)
    (heig : ∀ p : ℕ, p.Prime → ¬ p ∣ N₂ → ∀ τ : ℍ,
      (p : ℂ) * f (ofComplex ((p : ℂ) * (τ : ℂ))) +
        ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, f (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
        a p * f τ) :
    ∃ g : CuspForm ((Gamma0 N₁).map (mapGL ℝ)) 2,
      g ≠ 0 ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ N₁ → ∀ τ : ℍ,
        (p : ℂ) * g (ofComplex ((p : ℂ) * (τ : ℂ))) +
          ((p : ℂ)⁻¹) * ∑ j ∈ Finset.range p, g (ofComplex (((τ : ℂ) + (j : ℂ)) / (p : ℂ))) =
          a p * g τ := by
  subst hN
  exact ⟨f, hf, heig⟩

/-- Pillar 1: Every non-singular short integral Weierstrass curve with no additive reduction
admits a globally minimal semistable integral model `W : WeierstrassCurve ℤ` matching the
explicit conductor `N` and evaluating `E.LFunction p = p + 1 - Nat.card W(ZMod p)` at all good
primes `p ∤ W.Δ`. -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    let N : ℕ :=
      ∏ p ∈ (2 * (4 * A ^ 3 + 27 * B ^ 2).natAbs).primeFactors.filter (fun p =>
        ∃ hp : p.Prime,
          let v : HeightOneSpectrum (RingOfIntegers ℚ) :=
            (Rat.HeightOneSpectrum.primesEquiv (R := RingOfIntegers ℚ)).symm ⟨p, hp⟩
          ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
            (v.adicCompletionIntegers ℚ)).HasGoodReduction (v.adicCompletionIntegers ℚ)), p
    (∀ v : HeightOneSpectrum (RingOfIntegers ℚ),
      ¬ ((E.baseChange (v.adicCompletion ℚ)).minimal
        (v.adicCompletionIntegers ℚ)).HasAdditiveReduction (v.adicCompletionIntegers ℚ)) →
    ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      C • E = W.baseChange ℚ ∧
      W.Δ ≠ 0 ∧
      IsCoprime W.c₄ W.Δ ∧
      N = ∏ p ∈ W.Δ.natAbs.primeFactors, p ∧
      ∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ∣ W.Δ) →
        E.LFunction p =
          (p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)

/-- Pillar 2 (Langlands-Tunnell + Deligne-Serre + Ribet level-lowering): residual mod-3
modularity for globally minimal semistable integral curves with irreducible mod-3 representation. -/
def H2 : Prop :=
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
    ∃ M : ℕ, 0 < M ∧ M ∣ N ∧
      ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        eig M g ∧ (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 g).coeff n)) ∧
        ∃ (A : Subring ℂ) (hA : ∀ n : ℕ, (qExpansion 1 g).coeff n ∈ A)
          (φ : A →+* AlgebraicClosure (ZMod 3)),
          ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            φ ⟨(qExpansion 1 g).coeff p, hA p⟩ = (ap p : AlgebraicClosure (ZMod 3))

/-- Pillar 3 (Wiles / Taylor-Wiles `R = T` at `p = 3`): lifting residual mod-3 modularity to a
normalized weight-2 Hecke eigenform on `Γ₀(N)` matching good-prime traces away from `3 * N`. -/
def H3 : Prop :=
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
    (∃ M : ℕ, 0 < M ∧ M ∣ N ∧
      ∃ g : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2,
        eig M g ∧ (∀ n : ℕ, IsIntegral ℤ ((qExpansion 1 g).coeff n)) ∧
        ∃ (A : Subring ℂ) (hA : ∀ n : ℕ, (qExpansion 1 g).coeff n ∈ A)
          (φ : A →+* AlgebraicClosure (ZMod 3)),
          ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N →
            φ ⟨(qExpansion 1 g).coeff p, hA p⟩ = (ap p : AlgebraicClosure (ZMod 3))) →
    ∃ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      eig N f ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N → (qExpansion 1 f).coeff p = (ap p : ℂ)

/-- Pillar 4 (Carayol / Eichler-Shimura at `p = 3`): for a normalized weight-2 Hecke eigenform on
`Γ₀(N)` matching `W` at all primes `p ∤ 3 * N`, if `3 ∤ N` then its `3`-rd Fourier coefficient
also equals `3 + 1 - Nat.card W(ZMod 3)`. -/
def H4 : Prop :=
  let eig (M : ℕ) (h : CuspForm ((Gamma0 M).map (mapGL ℝ)) 2) : Prop :=
    let c := fun n => (qExpansion 1 h).coeff n
    c 1 = 1 ∧ (∀ m n : ℕ, m.Coprime n → c (m * n) = c m * c n) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ k : ℕ,
      c (p ^ (k + 2)) = c p * c (p ^ (k + 1)) - (p : ℂ) * c (p ^ k)) ∧
    (∀ p : ℕ, p.Prime → p ∣ M → ∀ k : ℕ, c (p ^ (k + 1)) = c p * c (p ^ k))
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    let ap (p : ℕ) : ℤ := (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point
    ¬ (3 ∣ N) →
    ∀ f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2,
      eig N f →
      (∀ p : ℕ, p.Prime → ¬ p ∣ 3 * N → (qExpansion 1 f).coeff p = (ap p : ℂ)) →
      (qExpansion 1 f).coeff 3 = (ap 3 : ℂ)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1.H2 := by
  intro hmin hres hlift hthree A B hAB _hred E N hsemi hno3
  obtain ⟨C, W, hCE, hΔ, hcop, hN_eq, hL_good⟩ := hmin A B hAB hsemi
  have hno3_W : ¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0 :=
    no_root_psi3_of_variableChange A B C W hCE hno3
  have hres_W := hres W hΔ hcop hno3_W
  obtain ⟨f, hf_eig, hfaway⟩ := hlift W hΔ hcop hno3_W hres_W
  obtain ⟨hf1, hfmul, hfgood, _hfbad⟩ := hf_eig
  have hN_pos : 0 < ∏ p ∈ W.Δ.natAbs.primeFactors, p := by
    apply Finset.prod_pos
    intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).pos
  have : NeZero (∏ p ∈ W.Δ.natAbs.primeFactors, p) := ⟨hN_pos.ne'⟩
  have hf_ne : f ≠ 0 := cuspForm_ne_zero_of_coeff_one f hf1
  have hf_good_all : ∀ p : ℕ, p.Prime → ¬ p ∣ (∏ q ∈ W.Δ.natAbs.primeFactors, q) →
      (qExpansion 1 f).coeff p = (E.LFunction p : ℂ) := by
    intro p hp hpN
    have hpΔ : ¬ ((p : ℤ) ∣ W.Δ) := fun h => hpN ((prime_dvd_rad_iff hΔ hp).mpr h)
    rw [hL_good p hp hpΔ]
    by_cases hp3 : p = 3
    · subst hp3
      exact hthree W hΔ hcop hpN f ⟨hf1, hfmul, hfgood, _hfbad⟩ hfaway
    · have hp3N : ¬ p ∣ 3 * (∏ q ∈ W.Δ.natAbs.primeFactors, q) := by
        intro hd
        rcases hp.dvd_mul.mp hd with h3 | hN'
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
        · exact hpN hN'
      exact hfaway p hp hp3N
  refine transport_good_eigenform hN_eq f hf_ne (fun p => (E.LFunction p : ℂ)) ?_
  intro p hp hpN τ
  have heig := good_hecke_eigenform_of_qExpansion hp f hfmul (hfgood p hp hpN) τ
  rwa [hf_good_all p hp hpN] at heig

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1
