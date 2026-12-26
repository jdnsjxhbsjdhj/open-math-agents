import OMAStatements.S_mo_212093
import Mathlib

/-!
Reduction of MathOverflow 212093 via the twisted Chebyshev function `ψ(N, χ)` and the
functional equation of primitive Dirichlet `L`-functions.

We reduce `HardyLittlewoodMeanValueHypotheses → GeneralizedRiemannHypothesis` to two
hypotheses:
- `H1`: the Hardy–Littlewood prime-pair and linear-pair mean-value conjectures imply
  square-root cancellation `‖ψ(N, χ) - δ_{q,1} N‖ = O(N ^ σ)` for every primitive
  Dirichlet character `χ` of modulus `q` and every `σ > 1/2`.
- `H2`: this square-root Chebyshev bound implies nonvanishing of `L(s, χ)` for every
  primitive Dirichlet character `χ` in the right half of the critical strip `1/2 < Re s < 1`.

Inside this reduction we prove the remaining bridge from primitive right-half nonvanishing
to full `GeneralizedRiemannHypothesis` using conductor reduction (`LFunction_changeLevel`),
nonvanishing of Euler factors for `Re s > 0`, and zero reflection across `s ↦ 1 - s` via
the functional equation `IsPrimitive.completedLFunction_one_sub`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_212093_R1

open OMA.S_mo_212093

private lemma euler_factor_ne_zero {M : ℕ} (χ : DirichletCharacter ℂ M)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : χ p * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖χ p * (p : ℂ) ^ (-s)‖ = 1 := by
    rw [h1, norm_one]
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hlt : (p : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hle : ‖χ p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ (-s.re) := by
    rw [norm_mul, hcpow]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (by positivity) _) (χ.norm_le_one p)
  linarith

private lemma primitive_LFunction_zero_of_LFunction_zero {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hzero : χ.LFunction s = 0) :
    haveI : NeZero χ.conductor := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) χ.conductor_dvd_level⟩
    χ.primitiveCharacter.LFunction s = 0 := by
  haveI : NeZero χ.conductor := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) χ.conductor_dvd_level⟩
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h1
  have hchg := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (Or.inr hs1)
  rw [χ.changeLevel_primitiveCharacter, hzero] at hchg
  have hprod : ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
    exact euler_factor_ne_zero χ.primitiveCharacter (Nat.prime_of_mem_primeFactors hp) h0
  exact (mul_eq_zero.mp hchg.symm).resolve_right hprod

private lemma gammaFactor_ne_zero_of_re_pos {M : ℕ} (χ : DirichletCharacter ℂ M)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  unfold DirichletCharacter.gammaFactor
  split_ifs
  · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · refine Complex.Gammaℝ_ne_zero_of_re_pos ?_
    simp only [Complex.add_re, Complex.one_re]
    linarith

private lemma primitive_LFunction_zero_reflect {M : ℕ} [NeZero M]
    (χ : DirichletCharacter ℂ M) (hχ : χ.IsPrimitive)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hzero : χ.LFunction s = 0) :
    χ⁻¹.LFunction (1 - s) = 0 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at h0
  have h1s0 : 1 - s ≠ 0 := by
    intro h
    have : s = 1 := (sub_eq_zero.mp h).symm
    subst this
    norm_num at h1
  have hrel := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
  rw [hzero] at hrel
  have hcomp : χ.completedLFunction s = 0 :=
    (div_eq_zero_iff.mp hrel.symm).resolve_right (gammaFactor_ne_zero_of_re_pos χ h0)
  have hχ_inv : χ⁻¹.IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hχ
  have hfe := hχ_inv.completedLFunction_one_sub s
  rw [inv_inv, hcomp, mul_zero] at hfe
  have hrel' := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inl h1s0)
  rw [hfe, zero_div] at hrel'
  exact hrel'

/-- Hypothesis 1: the Hardy–Littlewood mean-value hypotheses imply the square-root Chebyshev
error bound for all primitive Dirichlet characters. -/
def H1 : Prop :=
  HardyLittlewoodMeanValueHypotheses →
    ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ σ : ℝ, 1 / 2 < σ →
        ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
          ‖(∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (if q = 1 then (N : ℂ) else 0)‖ ≤ C * (N : ℝ) ^ σ

/-- Hypothesis 2: the square-root Chebyshev error bound for primitive Dirichlet characters
implies nonvanishing of primitive Dirichlet `L`-functions on `1/2 < Re s < 1`. -/
def H2 : Prop :=
  (∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ σ : ℝ, 1 / 2 < σ →
      ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
        ‖(∑ n ∈ Finset.Icc 1 N, χ n * (ArithmeticFunction.vonMangoldt n : ℂ)) -
          (if q = 1 then (N : ℂ) else 0)‖ ≤ C * (N : ℝ) ^ σ) →
    ∀ (q : ℕ) [NeZero q], ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → χ.LFunction s ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_212093.main := by
  intro h1 h2 hHL N _ χ s hzero h0 hlt
  haveI : NeZero χ.conductor := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) χ.conductor_dvd_level⟩
  have hprim := h2 (h1 hHL)
  have hzero0 : χ.primitiveCharacter.LFunction s = 0 :=
    primitive_LFunction_zero_of_LFunction_zero χ h0 hlt hzero
  have hχ0 : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  rcases lt_trichotomy s.re (1 / 2) with hlt_half | heq | hgt_half
  · have hzero_ref : χ.primitiveCharacter⁻¹.LFunction (1 - s) = 0 :=
      primitive_LFunction_zero_reflect χ.primitiveCharacter hχ0 h0 hlt hzero0
    have hχ0_inv : χ.primitiveCharacter⁻¹.IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
      exact hχ0
    have hre1 : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hre2 : (1 - s).re < 1 := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact (hprim χ.conductor χ.primitiveCharacter⁻¹ hχ0_inv (1 - s) hre1 hre2 hzero_ref).elim
  · exact heq
  · exact (hprim χ.conductor χ.primitiveCharacter hχ0 s hgt_half hlt hzero0).elim

end OMA.R_mo_212093_R1
