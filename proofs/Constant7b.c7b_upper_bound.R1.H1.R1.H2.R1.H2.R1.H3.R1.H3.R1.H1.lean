import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Proof of Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1
-- Credit: @bigdegenenergy
-- Upstream credits: @apullin, @longvvy, Mikhail Hogrefe (Azurite)
-- Proves Pillar H1: the lemniscatic elliptic-theta analytic package.

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

namespace GammaQuarter

open Real MeasureTheory Set

theorem beta_eq_gamma (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    (∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x) ^ (t - 1)) =
      Gamma s * Gamma t / Gamma (s + t) := by
  apply Complex.ofReal_injective
  push_cast
  have hb := Complex.betaIntegral_eq_Gamma_mul_div (s : ℂ) (t : ℂ)
    (by simpa using hs) (by simpa using ht)
  simp only [← Complex.Gamma_ofReal, Complex.ofReal_add, ← hb, Complex.betaIntegral]
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal,
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change 0 < x ∧ x < 1 at hx
  push_cast [Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  rfl

theorem integral_power_substitution (n : ℕ) (hn : 0 < n) (g : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, n * x ^ (n - 1) * g (x ^ n)) = ∫ x in (0 : ℝ)..1, g x := by
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun x : ℝ => x ^ n)
    (f' := fun x : ℝ => (n : ℝ) * x ^ (n - 1)) (g := g)
    (by fun_prop) (fun x _ => hasDerivAt_pow n x)
    (fun x hx => by
      have hx' : 0 < x := by simpa using hx.1
      positivity)
  simpa only [smul_eq_mul, Function.comp_apply, zero_pow hn.ne', one_pow] using h

noncomputable def lemniscaticIntegral : ℝ :=
  ∫ x in (0 : ℝ)..1, (√(1 - x ^ 4))⁻¹

-- The beta substitution underlying (2.6) in Waldschmidt, Transcendance de périodes,
-- arXiv:math/0502582, written in the coordinate for the curve y² = 1 - x⁴.
theorem four_mul_lemniscaticIntegral :
    4 * lemniscaticIntegral = Gamma (1 / 4) * √π / Gamma (3 / 4) := by
  let b : ℝ → ℝ := fun u => u ^ ((1 / 4 : ℝ) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)
  have hb : (∫ x in (0 : ℝ)..1, b x) = Gamma (1 / 4) * √π / Gamma (3 / 4) := by
    simpa only [Gamma_one_half_eq, show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num]
      using beta_eq_gamma (1 / 4) (1 / 2) (by norm_num) (by norm_num)
  rw [← hb, ← integral_power_substitution 4 (by decide) b, lemniscaticIntegral,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := hx
  have hbase : 0 ≤ 1 - x ^ (4 : ℕ) :=
    sub_nonneg.mpr (pow_le_one₀ hx₀.le hx₁.le)
  have hexp : (x ^ (4 : ℕ)) ^ (1 / 4 - 1 : ℝ) = (x ^ (3 : ℕ))⁻¹ := by
    rw [show x ^ (4 : ℕ) = x ^ (4 : ℝ) by norm_num, ← Real.rpow_mul hx₀.le,
      show (4 * (1 / 4 - 1) : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg hx₀.le]
    norm_num
  simp only [b, Nat.cast_ofNat, show 4 - 1 = (3 : ℕ) by decide, hexp,
    show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num,
    Real.rpow_neg hbase, ← Real.sqrt_eq_rpow]
  have hn : x ^ (3 : ℕ) ≠ 0 := pow_ne_zero _ hx₀.ne'
  rw [← mul_assoc, mul_assoc 4, mul_inv_cancel₀ hn, mul_one]

theorem pi_mul_lemniscaticIntegral_sq :
    π * lemniscaticIntegral ^ 2 = (Gamma (1 / 4)) ^ 4 / 32 := by
  have hd := Gamma_mul_Gamma_add_half (1 / 4)
  rw [show (1 / 4 + 1 / 2 : ℝ) = 3 / 4 by norm_num,
    show (2 * (1 / 4) : ℝ) = 1 / 2 by norm_num,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← sqrt_eq_rpow, Gamma_one_half_eq] at hd
  have hb : 4 * lemniscaticIntegral * Gamma (3 / 4) = Gamma (1 / 4) * √π :=
    (eq_div_iff (Gamma_pos_of_pos (by norm_num)).ne').mp four_mul_lemniscaticIntegral
  have he : 4 * lemniscaticIntegral * √π * √2 = (Gamma (1 / 4)) ^ 2 := by
    apply mul_right_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne'
    calc
      (4 * lemniscaticIntegral * √π * √2) * √π =
          4 * lemniscaticIntegral * (√π * √2 * √π) := by ring
      _ = 4 * lemniscaticIntegral * (Gamma (1 / 4) * Gamma (3 / 4)) := by rw [hd]
      _ = (4 * lemniscaticIntegral * Gamma (3 / 4)) * Gamma (1 / 4) := by ring
      _ = (Gamma (1 / 4)) ^ 2 * √π := by rw [hb]; ring
  calc
    π * lemniscaticIntegral ^ 2 = (4 * lemniscaticIntegral * √π * √2) ^ 2 / 32 := by
      simp only [mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    _ = _ := by rw [he]; ring

end GammaQuarter

namespace GammaQuarter

open Complex EisensteinSeries ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

noncomputable section

theorem S_smul_upper_I : ModularGroup.S • (UpperHalfPlane.I : ℍ) = UpperHalfPlane.I := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.ext_iff]
  change (-Complex.I)⁻¹ = Complex.I
  simp [Complex.inv_I]

-- Waldschmidt, Transcendance de périodes, arXiv:math/0502582, §3, specialization at i.
theorem G2_at_I : G2 UpperHalfPlane.I = (Real.pi : ℂ) := by
  have h := G2_S_transform UpperHalfPlane.I
  rw [S_smul_upper_I, UpperHalfPlane.coe_I, Complex.I_sq] at h
  simp only [inv_neg, inv_one, neg_one_mul, mul_div_cancel_right₀ _ Complex.I_ne_zero] at h
  linear_combination h / 2

theorem E6_at_I : E₆ UpperHalfPlane.I = 0 := by
  have hmem : (ModularGroup.S : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have h := SlashInvariantForm.slash_action_eqn'' E₆ hmem UpperHalfPlane.I
  have hi : Complex.I ^ (6 : ℤ) = -1 := by
    change Complex.I ^ ((6 : ℕ) : ℤ) = -1
    rw [zpow_natCast, show (6 : ℕ) = 4 + 2 by decide, pow_add, Complex.I_pow_four, Complex.I_sq,
      one_mul]
  have hd : UpperHalfPlane.denom (ModularGroup.S : GL (Fin 2) ℝ) UpperHalfPlane.I =
      Complex.I := ModularGroup.denom_S _
  rw [← ModularGroup.sl_moeb, S_smul_upper_I, hd, hi, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h

-- Standard square lattice normalization: cf. Chudnovsky, arXiv:2610.26539, §2.1.
def squarePeriods (r : ℝ) (hr : r ≠ 0) : PeriodPair where
  ω₁ := r
  ω₂ := (r : ℂ) * Complex.I
  indep := LinearIndependent.pair_iff.mpr fun a b h => by
    have h₁ := congrArg Complex.re h
    have h₂ := congrArg Complex.im h
    simp [Complex.mul_re, Complex.mul_im] at h₁ h₂
    exact ⟨h₁.resolve_right hr, h₂.resolve_right hr⟩

private def squareReindex (r : ℝ) (hr : r ≠ 0) :
    (Fin 2 → ℤ) ≃ (squarePeriods r hr).lattice :=
  (finTwoArrowEquiv ℤ).trans
    ((Equiv.prodComm ℤ ℤ).trans (squarePeriods r hr).latticeEquivProd.symm.toEquiv)

private theorem squareReindex_coe (r : ℝ) (hr : r ≠ 0) (v : Fin 2 → ℤ) :
    ((squareReindex r hr v : (squarePeriods r hr).lattice) : ℂ) =
      (r : ℂ) * (v 0 * Complex.I + v 1) := by
  change (((squarePeriods r hr).latticeEquivProd.symm (v 1, v 0)) : ℂ) = _
  rw [PeriodPair.latticeEquiv_symm_apply]
  change (v 1 : ℂ) * r + v 0 * (r * Complex.I) = _
  ring

theorem squarePeriods_G (r : ℝ) (hr : r ≠ 0) (k : ℕ) (hk : 3 ≤ k) :
    (r : ℂ) ^ k * (squarePeriods r hr).G k =
      2 * riemannZeta k * E hk UpperHalfPlane.I := by
  rw [PeriodPair.G, ← (squareReindex r hr).tsum_eq, ← tsum_mul_left]
  have h : ∀ v : Fin 2 → ℤ,
      (r : ℂ) ^ k * ((squareReindex r hr v : ℂ) ^ k)⁻¹ =
        eisSummand k v UpperHalfPlane.I := by
    intro v
    rw [squareReindex_coe, mul_pow, mul_inv_rev, mul_left_comm]
    simp [eisSummand, UpperHalfPlane.coe_I, ofReal_ne_zero.mpr hr, zpow_neg]
  rw [tsum_congr h, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk]
  have hE : E hk UpperHalfPlane.I =
      (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k UpperHalfPlane.I := rfl
  rw [hE]
  ring

theorem squarePeriods_g3 (r : ℝ) (hr : r ≠ 0) : (squarePeriods r hr).g₃ = 0 := by
  have h := squarePeriods_G r hr 6 (by decide)
  change _ = 2 * riemannZeta 6 * E₆ UpperHalfPlane.I at h
  rw [E6_at_I, mul_zero] at h
  rw [PeriodPair.g₃, (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (ofReal_ne_zero.mpr hr)),
    mul_zero]

theorem squarePeriods_g2 (r : ℝ) (hr : r ≠ 0) :
    3 * (r : ℂ) ^ 4 * (squarePeriods r hr).g₂ =
      4 * (Real.pi : ℂ) ^ 4 * E₄ UpperHalfPlane.I := by
  have h := squarePeriods_G r hr 4 (by decide)
  change _ = 2 * riemannZeta 4 * E₄ UpperHalfPlane.I at h
  rw [riemannZeta_four] at h
  unfold PeriodPair.g₂
  linear_combination 180 * h

open scoped ArithmeticFunction.sigma

private theorem q_at_I :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (UpperHalfPlane.I : ℂ)) =
      (Real.exp (-2 * Real.pi) : ℂ) := by
  rw [Complex.ofReal_exp, UpperHalfPlane.coe_I, mul_assoc, Complex.I_mul_I]
  congr 1
  push_cast
  ring

theorem E4_at_I_positive_real :
    ∃ a : ℝ, 0 < a ∧ E₄ UpperHalfPlane.I = (a : ℂ) := by
  let s : ℝ := ∑' n : ℕ+, (σ 3 n : ℝ) * Real.exp (-2 * Real.pi) ^ (n : ℕ)
  have hs : 0 ≤ s := tsum_nonneg fun n => by positivity
  refine ⟨1 + 240 * s, by linarith, ?_⟩
  have h := EisensteinSeries.q_expansion_riemannZeta (k := 4) (by decide) (by decide)
    UpperHalfPlane.I
  change E₄ UpperHalfPlane.I = _ at h
  rw [h, q_at_I]
  norm_num only [Nat.cast_ofNat]
  rw [riemannZeta_four]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcoef :
      (((Real.pi : ℂ) ^ 4 / 90)⁻¹ * (-2 * (Real.pi : ℂ) * Complex.I) ^ 4 / 6) = 240 := by
    rw [mul_pow, Complex.I_pow_four, mul_one, mul_pow]
    field_simp
    ring
  rw [hcoef]
  simp only [ofReal_add, ofReal_one, ofReal_mul, ofReal_ofNat, s, ofReal_tsum, ofReal_pow,
    ofReal_natCast, zpow_natCast]

theorem exists_squarePeriods_g2_four :
    ∃ (r : ℝ) (hr : 0 < r), (squarePeriods r hr.ne').g₂ = 4 := by
  obtain ⟨a, ha, hE⟩ := E4_at_I_positive_real
  let u : ℝ := Real.pi ^ 4 * a / 3
  have hu : 0 < u := by dsimp [u]; positivity
  let r := Real.sqrt (Real.sqrt u)
  have hr : 0 < r := by dsimp [r]; positivity
  have hc : r ^ 4 = u := by
    change Real.sqrt (Real.sqrt u) ^ 4 = u
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt hu.le]
  refine ⟨r, hr, ?_⟩
  have hc' : (r : ℂ) ^ 4 = (Real.pi : ℂ) ^ 4 * a / 3 := by exact_mod_cast hc
  have hy := squarePeriods_g2 r hr.ne'
  rw [hE, hc'] at hy
  have hz : (Real.pi : ℂ) ^ 4 * (a : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr Real.pi_ne_zero)) (ofReal_ne_zero.mpr ha.ne')
  apply mul_left_cancel₀ hz
  linear_combination hy

open Set Filter
open scoped Topology

private theorem latticeCompl_connected (L : PeriodPair) :
    IsPreconnected (L.lattice : Set ℂ)ᶜ := by
  let : Countable L.lattice := Countable.of_equiv (ℤ × ℤ) L.latticeEquivProd.symm.toEquiv
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank]
    norm_num [Complex.finrank_real_complex]
  exact ((Set.to_countable (L.lattice : Set ℂ)).isConnected_compl_of_one_lt_rank hr).isPreconnected

private theorem not_derivWeierstrassP_zero_on (L : PeriodPair) :
    ¬ (∀ z ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP z = 0) := by
  classical
  intro hd
  have had : (L.lattice : Set ℂ)ᶜ.EqOn (deriv L.weierstrassP) 0 := by
    rw [L.deriv_weierstrassP]
    exact fun _ hx => hd _ hx
  obtain ⟨c, hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (latticeCompl_connected L) L.differentiableOn_weierstrassP had
  have hnear : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ (L.lattice : Set ℂ)ᶜ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with z hz hn
    exact fun h => hz ⟨h, hn⟩
  have h := meromorphicOrderAt_congr (hnear.mono hc)
  rw [L.order_weierstrassP 0 (zero_mem _), meromorphicOrderAt_const] at h
  split at h <;> norm_num at h

-- Differentiate the cubic and extend across isolated zeros of ℘′ by analyticity.
-- See Chudnovsky, arXiv:2610.26539, §2.2.
theorem deriv_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  let f : ℂ → ℂ := fun w => 2 * deriv L.derivWeierstrassP w - 12 * L.weierstrassP w ^ 2 + L.g₂
  have ha := L.analyticOnNhd_derivWeierstrassP
  have hf : AnalyticOnNhd ℂ f (L.lattice : Set ℂ)ᶜ := by
    intro w hw
    exact ((analyticAt_const.mul (ha.deriv w hw)).sub
      (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP w hw).pow 2))).add analyticAt_const
  have hm : ∀ w ∈ (L.lattice : Set ℂ)ᶜ, L.derivWeierstrassP w * f w = 0 := by
    intro w hw
    have hx : HasDerivAt L.weierstrassP (L.derivWeierstrassP w) w := by
      rw [← L.deriv_weierstrassP]
      exact (L.analyticOnNhd_weierstrassP w hw).differentiableAt.hasDerivAt
    have hy := (ha w hw).differentiableAt.hasDerivAt
    have hnear : (fun t => L.derivWeierstrassP t ^ 2) =ᶠ[𝓝 w]
        fun t => 4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ :=
      Filter.Eventually.mono (L.isClosed_lattice.isOpen_compl.mem_nhds hw)
        fun t ht => L.derivWeierstrassP_sq t ht
    have hd := ((hy.pow 2).congr_of_eventuallyEq hnear.symm).unique
      ((((hx.pow 3).const_mul 4).sub (hx.const_mul L.g₂)).sub_const L.g₃)
    dsimp [f]
    norm_num at hd
    linear_combination hd
  have he := Or.resolve_left (ha.eq_zero_or_eq_zero_of_mul_eq_zero hf hm (latticeCompl_connected L))
    (not_derivWeierstrassP_zero_on L)
  have h := he z hz
  dsimp [f] at h
  linear_combination h / 2

private def flipFirst : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ) :=
  (finTwoArrowEquiv ℤ).trans
    (((Equiv.neg ℤ).prodCongr (Equiv.refl ℤ)).trans (finTwoArrowEquiv ℤ).symm)

private theorem squareReindex_conj (r : ℝ) (hr : r ≠ 0) (v : Fin 2 → ℤ) :
    conj (squareReindex r hr v : ℂ) = (squareReindex r hr (flipFirst v) : ℂ) := by
  rw [squareReindex_coe, squareReindex_coe]
  change conj ((r : ℂ) * (v 0 * Complex.I + v 1)) =
    (r : ℂ) * (((-v 0 : ℤ) : ℂ) * Complex.I + v 1)
  simp

private theorem squarePeriods_conj_tsum {r : ℝ} {hr : r ≠ 0} (g : ℂ → ℂ)
    (hg : ∀ w, conj (g w) = g (conj w)) :
    conj (∑' l : (squarePeriods r hr).lattice, g l) =
      ∑' l : (squarePeriods r hr).lattice, g l := by
  rw [← (squareReindex r hr).tsum_eq (fun l : (squarePeriods r hr).lattice => g l)]
  calc
    _ = ∑' v, g (squareReindex r hr (flipFirst v) : ℂ) := by
      rw [Complex.conj_tsum]
      exact tsum_congr fun v => by rw [hg, squareReindex_conj]
    _ = _ := flipFirst.tsum_eq (fun v => g (squareReindex r hr v : ℂ))

theorem squarePeriods_weierstrassP_real (r x : ℝ) (hr : r ≠ 0) :
    (↑((squarePeriods r hr).weierstrassP x).re : ℂ) =
      (squarePeriods r hr).weierstrassP x := by
  apply Complex.conj_eq_iff_re.mp
  unfold PeriodPair.weierstrassP
  exact squarePeriods_conj_tsum (fun l => 1 / ((x : ℂ) - l) ^ 2 - 1 / l ^ 2)
    (fun w => by simp)

theorem squarePeriods_derivWeierstrassP_real (r x : ℝ) (hr : r ≠ 0) :
    (↑((squarePeriods r hr).derivWeierstrassP x).re : ℂ) =
      (squarePeriods r hr).derivWeierstrassP x := by
  apply Complex.conj_eq_iff_re.mp
  unfold PeriodPair.derivWeierstrassP
  rw [map_neg, squarePeriods_conj_tsum (fun l => 2 / ((x : ℂ) - l) ^ 3) (fun w => by simp [map_ofNat])]

theorem ofReal_not_mem_squarePeriods {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo 0 r) :
    (x : ℂ) ∉ (squarePeriods r hr.ne').lattice := by
  intro h
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp h
  change (m : ℂ) * r + n * ((r : ℂ) * Complex.I) = x at hmn
  have he := congrArg Complex.re hmn
  simp [Complex.mul_re, Complex.mul_im] at he
  have hm : (0 : ℝ) < m := pos_of_mul_pos_left (he.symm ▸ hx.1) hr.le
  have hmI : 0 < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  exact hx.2.not_ge (by simpa [he] using mul_le_mul_of_nonneg_right hm1 hr.le)

def realW (L : PeriodPair) (x : ℝ) : ℝ :=
  (L.weierstrassP x).re

def realWp (L : PeriodPair) (x : ℝ) : ℝ :=
  (L.derivWeierstrassP x).re

theorem realW_hasDerivAt (L : PeriodPair) {x : ℝ} (hx : (x : ℂ) ∉ L.lattice) :
    HasDerivAt (realW L) (realWp L x) x := by
  have hw := (L.analyticOnNhd_weierstrassP (x : ℂ) hx).differentiableAt.hasDerivAt
  rw [L.deriv_weierstrassP] at hw
  exact hw.real_of_complex

theorem realW_tendsto_atTop (L : PeriodPair) :
    Tendsto (realW L) (𝓝[>] (0 : ℝ)) atTop := by
  have hreg : ContinuousAt (fun x : ℝ => (L.weierstrassPExcept 0 x).re) 0 := by
    have h := (L.analyticAt_weierstrassPExcept 0).continuousAt
    have hz : ContinuousAt (fun x : ℝ => (x : ℂ)) 0 := continuous_ofReal.continuousAt
    have hc : ContinuousAt (fun z : ℂ => L.weierstrassPExcept 0 z) ((0 : ℝ) : ℂ) := by
      simpa using h
    have ht : ContinuousAt (fun x : ℝ => L.weierstrassPExcept 0 (x : ℂ)) 0 :=
      ContinuousAt.comp hc hz
    exact ContinuousAt.comp continuous_re.continuousAt ht
  have hpow : Tendsto (fun x : ℝ => 1 / x ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
    simpa [Function.comp_def, one_div] using
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have ht := hreg.continuousWithinAt.tendsto.add_atTop hpow
  refine ht.congr fun x => ?_
  have hx := congrArg Complex.re (L.weierstrassPExcept_add (0 : L.lattice) (x : ℂ))
  simpa [realW, ← Complex.ofReal_pow, ← Complex.ofReal_div] using hx

theorem realWp_sq_normalized {r : ℝ} (hr : 0 < r) (hg₂ : (squarePeriods r hr.ne').g₂ = 4)
    {x : ℝ} (hx : x ∈ Ioo 0 r) :
    realWp (squarePeriods r hr.ne') x ^ 2 =
      4 * realW (squarePeriods r hr.ne') x ^ 3 - 4 * realW (squarePeriods r hr.ne') x := by
  apply Complex.ofReal_injective
  push_cast
  unfold realWp realW
  rw [squarePeriods_weierstrassP_real, squarePeriods_derivWeierstrassP_real]
  have h := (squarePeriods r hr.ne').derivWeierstrassP_sq x (ofReal_not_mem_squarePeriods hr hx)
  simpa [hg₂, squarePeriods_g3] using h

theorem realWp_hasDerivAt_normalized {r : ℝ} (hr : 0 < r)
    (hg₂ : (squarePeriods r hr.ne').g₂ = 4) {x : ℝ} (hx : x ∈ Ioo 0 r) :
    HasDerivAt (realWp (squarePeriods r hr.ne'))
      (6 * realW (squarePeriods r hr.ne') x ^ 2 - 2) x := by
  let L := squarePeriods r hr.ne'
  have hz : (x : ℂ) ∉ L.lattice := ofReal_not_mem_squarePeriods hr hx
  have hd := (L.analyticOnNhd_derivWeierstrassP x hz).differentiableAt.hasDerivAt
  rw [deriv_derivWeierstrassP L hz, show L.g₂ = 4 from hg₂] at hd
  have hreal : ((6 * (L.weierstrassP x) ^ 2 - 4 / 2).re) = 6 * realW L x ^ 2 - 2 := by
    rw [← squarePeriods_weierstrassP_real r x hr.ne']
    change ((6 * (((realW L x) : ℝ) : ℂ) ^ 2 - 4 / 2).re) = _
    rw [show (4 / 2 : ℂ) = 2 by norm_num]
    norm_cast
  have hdR : HasDerivAt (realWp L) (6 * (L.weierstrassP x) ^ 2 - 4 / 2).re x :=
    hd.real_of_complex
  rw [hreal] at hdR
  exact hdR

theorem realWp_half_eq_zero {r : ℝ} (hr : 0 < r) :
    realWp (squarePeriods r hr.ne') (r / 2) = 0 := by
  let L := squarePeriods r hr.ne'
  let l : L.lattice := ⟨L.ω₁, L.ω₁_mem_lattice⟩
  have h := L.derivWeierstrassP_add_coe (-((r / 2 : ℝ) : ℂ)) l
  have hh : -((r / 2 : ℝ) : ℂ) + (l : ℂ) = ((r / 2 : ℝ) : ℂ) := by
    change -((r / 2 : ℝ) : ℂ) + (r : ℂ) = _
    push_cast
    ring
  rw [hh, L.derivWeierstrassP_neg] at h
  change (L.derivWeierstrassP _).re = 0
  rw [CharZero.eq_neg_self_iff.mp h]
  rfl

theorem one_le_realW_normalized {r : ℝ} (hr : 0 < r)
    (hg₂ : (squarePeriods r hr.ne').g₂ = 4) {x : ℝ} (hx : x ∈ Ioo 0 r) :
    1 ≤ realW (squarePeriods r hr.ne') x := by
  let L := squarePeriods r hr.ne'
  let W := realW L
  change 1 ≤ W x
  by_contra! hwx
  have hlim := realW_tendsto_atTop L
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 x ∧ 1 ≤ W t :=
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 x from Ioo_mem_nhdsGT hx.1).and
      (tendsto_atTop.mp hlim 1)
  obtain ⟨t, ht, htw⟩ := he.exists
  have hc : ContinuousOn W (Icc t x) := fun z hz =>
    (realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr
      ⟨ht.1.trans_le hz.1, hz.2.trans_lt hx.2⟩)).continuousAt.continuousWithinAt
  let a : ℝ := (max 0 (W x) + 1) / 2
  have hap : 0 < a := by dsimp [a]; linarith [le_max_left 0 (W x)]
  have ha1 : a < 1 := by
    dsimp [a]
    linarith [max_lt (show (0 : ℝ) < 1 by norm_num) hwx]
  have hav : a ∈ Icc (W x) (W t) := by
    refine ⟨?_, ha1.le.trans htw⟩
    dsimp [a]
    linarith [le_max_right 0 (W x)]
  obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' ht.2.le hc hav
  have hn : z ∈ Ioo 0 r := ⟨ht.1.trans_le hz.1, hz.2.trans_lt hx.2⟩
  have heq' : W z = a := heq
  have hpoly := realWp_sq_normalized hr hg₂ hn
  change realWp L z ^ 2 = 4 * W z ^ 3 - 4 * W z at hpoly
  rw [heq'] at hpoly
  have hfac : 0 < (4 * a) * (1 - a ^ 2) := by
    have hs : a ^ 2 < 1 := by nlinarith [mul_pos hap (sub_pos.mpr ha1)]
    positivity
  nlinarith [sq_nonneg (realWp L z)]

theorem squarePeriods_real_branch {r : ℝ} (hr : 0 < r)
    (hg₂ : (squarePeriods r hr.ne').g₂ = 4) :
    realW (squarePeriods r hr.ne') (r / 2) = 1 ∧
      ∀ x ∈ Ioo 0 (r / 2),
        1 < realW (squarePeriods r hr.ne') x ∧ realWp (squarePeriods r hr.ne') x < 0 := by
  let L := squarePeriods r hr.ne'
  have hhalf : r / 2 ∈ Ioo 0 r := ⟨by positivity, by linarith⟩
  have hq : realWp L (r / 2) = 0 := realWp_half_eq_zero hr
  have hw : realW L (r / 2) = 1 := by
    have hge := one_le_realW_normalized hr hg₂ hhalf
    have hcur := realWp_sq_normalized hr hg₂ hhalf
    change realWp L (r / 2) ^ 2 = 4 * realW L (r / 2) ^ 3 - 4 * realW L (r / 2) at hcur
    rw [hq] at hcur
    by_contra! hne
    have hbig : 1 < realW L (r / 2) := lt_of_le_of_ne hge (Ne.symm hne)
    have hpos : 0 < 4 * realW L (r / 2) * (realW L (r / 2) ^ 2 - 1) := by
      apply mul_pos (mul_pos (by norm_num) (by linarith))
      nlinarith [mul_pos (show 0 < realW L (r / 2) by linarith) (sub_pos.mpr hbig)]
    nlinarith
  have hmon : StrictMonoOn (realWp L) (Ioo 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun z hz =>
      (realWp_hasDerivAt_normalized hr hg₂ hz).continuousAt.continuousWithinAt) ?_
    rw [isOpen_Ioo.interior_eq]
    intro z hz
    rw [(realWp_hasDerivAt_normalized hr hg₂ hz).deriv]
    nlinarith [one_le_realW_normalized hr hg₂ hz, sq_nonneg (realW L z - 1)]
  have hneg : ∀ x ∈ Ioo 0 (r / 2), realWp L x < 0 := by
    intro x hx
    have hx' : x ∈ Ioo 0 r := ⟨hx.1, hx.2.trans hhalf.2⟩
    simpa only [hq] using hmon hx' hhalf hx.2
  have hant : StrictAntiOn (realW L) (Ioc 0 (r / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun z hz =>
      (realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr
        ⟨hz.1, hz.2.trans_lt hhalf.2⟩)).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioc]
    intro z hz
    rw [(realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr
      ⟨hz.1, hz.2.trans hhalf.2⟩)).deriv]
    exact hneg z hz
  exact ⟨hw, fun x hx => ⟨hw ▸ hant (Ioo_subset_Ioc_self hx) ⟨hhalf.1, le_rfl⟩ hx.2,
    hneg x hx⟩⟩

-- In the coordinate 1/√℘, the normalized real branch has the derivative √(1 - u⁴).
-- The source of the coordinate choice is Chudnovsky, arXiv:2610.26539, §2.3.
theorem squarePeriods_half_eq_lemniscaticIntegral {r : ℝ} (hr : 0 < r)
    (hg₂ : (squarePeriods r hr.ne').g₂ = 4) :
    r / 2 = lemniscaticIntegral := by
  let L := squarePeriods r hr.ne'
  let W := realW L
  let u : ℝ → ℝ := fun t => (Real.sqrt (W t))⁻¹
  obtain ⟨hhalf, hbranch⟩ := squarePeriods_real_branch hr hg₂
  change W (r / 2) = 1 at hhalf
  have h₀ : u 0 = 0 := by simp [u, W, realW]
  have h₁ : u (r / 2) = 1 := by simp [u, hhalf]
  have hle : 0 ≤ r / 2 := by positivity
  have hC : ContinuousOn u (uIcc 0 (r / 2)) := by
    rw [uIcc_of_le hle]
    intro t ht
    rcases ht.1.eq_or_lt with he | he
    · subst t
      apply (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
      have hs : Tendsto Real.sqrt atTop atTop := by
        refine tendsto_atTop_atTop.mpr fun b => ⟨b ^ 2, fun a ha => ?_⟩
        exact (le_abs_self b).trans (Real.sqrt_sq_eq_abs b ▸ Real.sqrt_le_sqrt ha)
      have htend := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (hs.comp (realW_tendsto_atTop L))
      simpa only [ContinuousWithinAt, h₀, Function.comp_def, u, W] using htend
    · have ht' : t ∈ Ioo 0 r := ⟨he, by linarith [ht.2]⟩
      have hW := (realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr ht')).continuousAt
      have hWpos : 0 < W t := zero_lt_one.trans_le (one_le_realW_normalized hr hg₂ ht')
      exact ((hW.sqrt).inv₀ (Real.sqrt_pos.mpr hWpos).ne').continuousWithinAt
  have hu : ∀ t ∈ Ioo 0 (r / 2), u t ∈ Ioo 0 1 := by
    intro t ht
    have how : 1 < W t := (hbranch t ht).1
    have hs : 1 < Real.sqrt (W t) := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) how
    exact ⟨inv_pos.mpr (zero_lt_one.trans hs), inv_lt_one_of_one_lt₀ hs⟩
  have hD : ∀ t ∈ Ioo 0 (r / 2),
      HasDerivAt u (Real.sqrt (1 - u t ^ 4)) t := by
    intro t ht
    have ht' : t ∈ Ioo 0 r := ⟨ht.1, by linarith [ht.2]⟩
    have hp : 0 < W t := zero_lt_one.trans (hbranch t ht).1
    let s := Real.sqrt (W t)
    have hs : 0 < s := Real.sqrt_pos.mpr hp
    have hsq : s ^ 2 = W t := Real.sq_sqrt hp.le
    let q := realWp L t
    have hq : q < 0 := (hbranch t ht).2
    have hd := ((realW_hasDerivAt L (ofReal_not_mem_squarePeriods hr ht')).sqrt hp.ne').inv hs.ne'
    have hd' : HasDerivAt u (-(q / (2 * s)) / s ^ 2) t := hd
    suffices he : -(q / (2 * s)) / s ^ 2 = Real.sqrt (1 - u t ^ 4) by rwa [← he]
    have hpos : 0 ≤ -(q / (2 * s)) / s ^ 2 :=
      div_nonneg (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hq.le (by positivity))) (sq_nonneg s)
    apply (sq_eq_sq₀ hpos (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ (hu t ht).1.le (hu t ht).2.le))]
    have hcurve := realWp_sq_normalized hr hg₂ ht'
    change q ^ 2 = 4 * W t ^ 3 - 4 * W t at hcurve
    rw [← hsq] at hcurve
    change (-(q / (2 * s)) / s ^ 2) ^ 2 = 1 - s⁻¹ ^ 4
    calc
      _ = q ^ 2 / (4 * s ^ 6) := by field_simp [hs.ne']; ring
      _ = _ := by rw [hcurve]; field_simp [hs.ne']
  have hlocal : min (0 : ℝ) (r / 2) = 0 ∧ max (0 : ℝ) (r / 2) = r / 2 :=
    ⟨min_eq_left hle, max_eq_right hle⟩
  have hc := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := u) (f' := fun t => Real.sqrt (1 - u t ^ 4))
    (g := fun v => (Real.sqrt (1 - v ^ 4))⁻¹) hC
    (by simpa only [hlocal.1, hlocal.2] using hD)
    (fun t _ => Real.sqrt_nonneg _)
  rw [h₀, h₁, ← lemniscaticIntegral] at hc
  rw [← hc]
  calc
    r / 2 = ∫ _ in (0 : ℝ)..(r / 2), (1 : ℝ) := by simp
    _ = _ := ?_
  apply intervalIntegral.integral_congr_Ioo_of_le hle
  intro t ht
  have hpos : 0 < 1 - u t ^ 4 :=
    sub_pos.mpr (pow_lt_one₀ (hu t ht).1.le (hu t ht).2 (by decide))
  exact (inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne').symm

theorem lemniscaticIntegral_pos : 0 < lemniscaticIntegral := by
  have hp : 0 < Real.Gamma (1 / 4) * Real.sqrt Real.pi / Real.Gamma (3 / 4) := by positivity
  rw [← four_mul_lemniscaticIntegral] at hp
  linarith

theorem squarePeriods_lemniscatic_g2 :
    (squarePeriods (2 * lemniscaticIntegral)
      (mul_pos two_pos lemniscaticIntegral_pos).ne').g₂ = 4 := by
  obtain ⟨r, hr, hg⟩ := exists_squarePeriods_g2_four
  have h := squarePeriods_half_eq_lemniscaticIntegral hr hg
  have he : r = 2 * lemniscaticIntegral := by linarith
  subst r
  exact hg

end

end GammaQuarter

section PolyDeriv

open MvPolynomial

section ml1

variable {σ : Type*}

noncomputable def ml1 (p : MvPolynomial σ ℤ) : ℝ := ∑ s ∈ p.support, |((p.coeff s : ℤ) : ℝ)|

theorem ml1_nonneg (p : MvPolynomial σ ℤ) : 0 ≤ ml1 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem ml1_eq_sum_of_subset {p : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    ml1 p = ∑ s ∈ S, |((p.coeff s : ℤ) : ℝ)| := by
  refine Finset.sum_subset h fun s _ hs => ?_
  rw [MvPolynomial.notMem_support_iff.mp hs]
  simp

@[simp] theorem ml1_zero : ml1 (0 : MvPolynomial σ ℤ) = 0 := by simp [ml1]

theorem ml1_add_le (p q : MvPolynomial σ ℤ) : ml1 (p + q) ≤ ml1 p + ml1 q := by
  classical
  rw [ml1_eq_sum_of_subset (MvPolynomial.support_add (p := p) (q := q)),
    ml1_eq_sum_of_subset (Finset.subset_union_left (s₂ := q.support)),
    ml1_eq_sum_of_subset (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [MvPolynomial.coeff_add]
  push_cast
  exact abs_add_le _ _

theorem ml1_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    ml1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ml1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (ml1_add_le _ _).trans (by gcongr)

theorem ml1_monomial_le (s : σ →₀ ℕ) (a : ℤ) : ml1 (monomial s a) ≤ |(a : ℝ)| := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · simp [ml1, support_monomial, ha]

theorem ml1_mul_le (p q : MvPolynomial σ ℤ) : ml1 (p * q) ≤ ml1 p * ml1 q := by
  classical
  calc ml1 (p * q)
      = ml1 (∑ s ∈ p.support, ∑ t ∈ q.support, monomial (s + t) (p.coeff s * q.coeff t)) := by
        conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
        simp only [MvPolynomial.monomial_mul]
    _ ≤ ∑ s ∈ p.support, ∑ t ∈ q.support, |((p.coeff s : ℤ) : ℝ)| * |((q.coeff t : ℤ) : ℝ)| := by
        refine (ml1_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        refine (ml1_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
        refine (ml1_monomial_le _ _).trans (le_of_eq ?_)
        push_cast
        exact abs_mul _ _
    _ = ml1 p * ml1 q := by rw [ml1, ml1, Finset.sum_mul_sum]

theorem ml1_smul_le (a : ℤ) (p : MvPolynomial σ ℤ) : ml1 (a • p) ≤ |(a : ℝ)| * ml1 p := by
  rw [← C_mul']
  refine (ml1_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (ml1_nonneg p))
  exact ml1_monomial_le 0 a

def mdeg (s : σ →₀ ℕ) : ℕ := s.sum fun _ e => e

theorem mdeg_le_totalDegree {p : MvPolynomial σ ℤ} {s : σ →₀ ℕ} (h : s ∈ p.support) :
    mdeg s ≤ p.totalDegree := le_totalDegree h

theorem mdeg_sub_single [DecidableEq σ] {s : σ →₀ ℕ} {i : σ} (hi : i ∈ s.support) :
    mdeg (s - Finsupp.single i 1) + 1 = mdeg s := by
  have h1 : Finsupp.single i 1 ≤ s := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have h2 : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le h1).symm
  conv_rhs => rw [h2]
  unfold mdeg
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

variable (f : σ → MvPolynomial σ ℤ)

theorem totalDegree_mkDerivation_le (hf : ∀ i, (f i).totalDegree ≤ 2) (p : MvPolynomial σ ℤ) :
    (mkDerivation ℤ f p).totalDegree ≤ p.totalDegree + 1 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [mkDerivation_monomial]
  refine (totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  rw [smul_eq_mul]
  refine (totalDegree_mul _ _).trans ?_
  have h1 : (monomial (s - Finsupp.single i 1) ((s i : ℕ) : ℤ)).totalDegree
      ≤ mdeg (s - Finsupp.single i 1) := totalDegree_monomial_le _ _
  have h2 := mdeg_sub_single hi
  have h3 := mdeg_le_totalDegree hs
  have h4 := hf i
  omega

theorem ml1_mkDerivation_le {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i, ml1 (f i) ≤ K)
    (p : MvPolynomial σ ℤ) : ml1 (mkDerivation ℤ f p) ≤ K * p.totalDegree * ml1 p := by
  classical
  have hmono : ∀ s ∈ p.support, ml1 (mkDerivation ℤ f (monomial s (p.coeff s)))
      ≤ K * p.totalDegree * |((p.coeff s : ℤ) : ℝ)| := by
    intro s hs
    rw [mkDerivation_monomial]
    refine (ml1_smul_le _ _).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [Finsupp.sum]
    refine (ml1_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ s.support,
        ml1 (monomial (s - Finsupp.single i 1) ((s i : ℕ) : ℤ) • f i) ≤ K * (s i : ℕ) := by
      intro i _
      rw [smul_eq_mul, mul_comm K]
      refine (ml1_mul_le _ _).trans (mul_le_mul ?_ (hf i) (ml1_nonneg _) (by positivity))
      refine (ml1_monomial_le _ _).trans (le_of_eq ?_)
      push_cast
      exact abs_of_nonneg (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hK
    have := mdeg_le_totalDegree hs
    unfold mdeg at this
    rw [Finsupp.sum] at this
    exact_mod_cast this
  conv_lhs => rw [p.as_sum, map_sum]
  refine (ml1_sum_le _ _).trans ((Finset.sum_le_sum hmono).trans (le_of_eq ?_))
  rw [← Finset.mul_sum, ml1]

variable {f}

theorem totalDegree_iterate_le (hf : ∀ i, (f i).totalDegree ≤ 2) (p : MvPolynomial σ ℤ)
    (n : ℕ) : ((mkDerivation ℤ f)^[n] p).totalDegree ≤ p.totalDegree + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := totalDegree_mkDerivation_le f hf ((mkDerivation ℤ f)^[n] p)
    omega

theorem ml1_iterate_le {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i, ml1 (f i) ≤ K)
    (hf2 : ∀ i, (f i).totalDegree ≤ 2) (p : MvPolynomial σ ℤ) (n : ℕ) :
    ml1 ((mkDerivation ℤ f)^[n] p) ≤ (K * (p.totalDegree + n : ℕ)) ^ n * ml1 p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine (ml1_mkDerivation_le f hK hf _).trans ?_
    have hdeg := totalDegree_iterate_le hf2 p n
    have h1 : K * (((mkDerivation ℤ f)^[n] p).totalDegree : ℝ)
        ≤ K * (p.totalDegree + (n + 1) : ℕ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hdeg.trans (by omega)) hK
    have h2 : (K * (p.totalDegree + n : ℕ)) ^ n ≤ (K * (p.totalDegree + (n + 1) : ℕ)) ^ n :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ _)) hK) _
    calc K * ((mkDerivation ℤ f)^[n] p).totalDegree * ml1 ((mkDerivation ℤ f)^[n] p)
        ≤ K * (p.totalDegree + (n + 1) : ℕ) * ((K * (p.totalDegree + (n + 1) : ℕ)) ^ n * ml1 p) :=
          mul_le_mul h1 (ih.trans (mul_le_mul_of_nonneg_right h2 (ml1_nonneg p)))
            (ml1_nonneg _) (by positivity)
      _ = (K * (p.totalDegree + (n + 1) : ℕ)) ^ (n + 1) * ml1 p := by ring

end ml1

private noncomputable def dGen0 : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![X 1, monomial (Finsupp.single 0 2) 6 - C 2]

private noncomputable def dD0 :
    Derivation ℤ (MvPolynomial (Fin 2) ℤ) (MvPolynomial (Fin 2) ℤ) :=
  mkDerivation ℤ dGen0

private lemma totalDegree_dGen0_le (i : Fin 2) : (dGen0 i).totalDegree ≤ 2 := by
  fin_cases i
  · show (X 1 : MvPolynomial (Fin 2) ℤ).totalDegree ≤ 2
    rw [totalDegree_X]; omega
  · show (monomial (Finsupp.single (0 : Fin 2) 2) (6 : ℤ) - C 2).totalDegree ≤ 2
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_monomial_le _ _).trans ?_
      rw [Finsupp.sum_single_index rfl]
      exact le_rfl
    · rw [totalDegree_C]; omega

private lemma ml1_dGen0_le (i : Fin 2) : ml1 (dGen0 i) ≤ 8 := by
  fin_cases i
  · exact (ml1_monomial_le (Finsupp.single 1 1) 1).trans (by norm_num)
  · show ml1 (monomial (Finsupp.single (0 : Fin 2) 2) (6 : ℤ) - C 2) ≤ 8
    rw [sub_eq_add_neg, ← map_neg]
    refine (ml1_add_le _ _).trans ?_
    have h1 := ml1_monomial_le (Finsupp.single (0 : Fin 2) 2) (6 : ℤ)
    have h2 : ml1 (C (-2 : ℤ) : MvPolynomial (Fin 2) ℤ) ≤ 2 := by
      simpa [C_apply] using (ml1_monomial_le (0 : Fin 2 →₀ ℕ) (-2 : ℤ)).trans (by norm_num)
    norm_num at h1
    linarith

private lemma abs_eval_le_ml1 (p : MvPolynomial (Fin 2) ℤ) :
    |(MvPolynomial.eval (![(1 : ℤ), 0]) p : ℝ)| ≤ ml1 p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [eval_monomial]
  have hprod : ∏ i ∈ s.support, (![1, 0] : Fin 2 → ℤ) i ^ s i = 0 ∨
      ∏ i ∈ s.support, (![1, 0] : Fin 2 → ℤ) i ^ s i = 1 := by
    by_cases h1 : (1 : Fin 2) ∈ s.support
    · left
      apply Finset.prod_eq_zero h1
      have hpos : 0 < s 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h1)
      simp [zero_pow hpos.ne']
    · right
      refine Finset.prod_eq_one fun i hi => ?_
      fin_cases i
      · simp
      · exact absurd hi h1
  rcases hprod with h0 | h1
  · rw [Finsupp.prod, h0, mul_zero, Int.cast_zero, abs_zero]; exact abs_nonneg _
  · rw [Finsupp.prod, h1, mul_one]

private noncomputable def cCoef (l s : ℕ) : ℤ :=
  MvPolynomial.eval ![1, 0] ((dD0)^[s] (X 0 ^ l))

private lemma cCoef_1_0 : cCoef 1 0 = 1 := by
  simp [cCoef]

private lemma cCoef_1_1 : cCoef 1 1 = 0 := by
  simp [cCoef, dD0, mkDerivation_X, dGen0]

private lemma cCoef_1_2 : cCoef 1 2 = 4 := by
  have h1 : dD0 (X 0) = X 1 := by simp [dD0, mkDerivation_X, dGen0]
  have h2 : dD0 (X 1) = monomial (Finsupp.single 0 2) 6 - C 2 := by
    simp [dD0, mkDerivation_X, dGen0]
  simp only [cCoef, Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, pow_one,
    h1, h2, map_sub, eval_monomial, eval_C]
  simp

private lemma cCoef_bound (l s : ℕ) :
    |(cCoef l s : ℝ)| ≤ (s.factorial : ℝ) * (25 : ℝ) ^ (l + s) := by
  have hml1 : ml1 ((dD0)^[s] (X (0 : Fin 2) ^ l)) ≤
      (8 * ((X (0 : Fin 2) ^ l : MvPolynomial (Fin 2) ℤ).totalDegree + s : ℕ)) ^ s *
      ml1 (X (0 : Fin 2) ^ l) :=
    ml1_iterate_le (by norm_num) ml1_dGen0_le totalDegree_dGen0_le (X (0 : Fin 2) ^ l) s
  have hdeg : (X (0 : Fin 2) ^ l : MvPolynomial (Fin 2) ℤ).totalDegree ≤ l := by
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X, mul_one]
  have hml1_base : ml1 (X (0 : Fin 2) ^ l : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
    have heq : (X (0 : Fin 2) ^ l : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 l) 1 := by
      simp [X, monomial_pow, Finsupp.smul_single]
    rw [heq]
    exact (ml1_monomial_le _ _).trans (by norm_num)
  have hstep1 : |(cCoef l s : ℝ)| ≤ (8 * ((l + s : ℕ) : ℝ)) ^ s := by
    refine (abs_eval_le_ml1 _).trans (hml1.trans ?_)
    have h1 : (8 * (((X (0 : Fin 2) ^ l : MvPolynomial (Fin 2) ℤ).totalDegree + s : ℕ) : ℝ)) ^ s ≤
        (8 * ((l + s : ℕ) : ℝ)) ^ s := by
      apply pow_le_pow_left₀ (by positivity)
      have : ((X (0 : Fin 2) ^ l : MvPolynomial (Fin 2) ℤ).totalDegree + s : ℕ) ≤ l + s := by omega
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by norm_num)
    calc (8 * (((X (0 : Fin 2) ^ l : MvPolynomial (Fin 2) ℤ).totalDegree + s : ℕ) : ℝ)) ^ s *
          ml1 (X (0 : Fin 2) ^ l)
        ≤ (8 * ((l + s : ℕ) : ℝ)) ^ s * 1 := mul_le_mul h1 hml1_base (ml1_nonneg _) (by positivity)
      _ = (8 * ((l + s : ℕ) : ℝ)) ^ s := mul_one _
  have hstirling : ((l + s : ℕ) : ℝ) ^ s ≤ (s.factorial : ℝ) * Real.exp ((l + s : ℕ) : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (x := ((l + s : ℕ) : ℝ)) (Nat.cast_nonneg _) s
    have hfac : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
    rw [div_le_iff₀ hfac] at h1
    linarith
  have he_lt : Real.exp 1 ≤ (25 / 8 : ℝ) := by linarith [Real.exp_one_lt_d9]
  calc |(cCoef l s : ℝ)|
      ≤ (8 : ℝ) ^ s * ((l + s : ℕ) : ℝ) ^ s := by rwa [mul_pow] at hstep1
    _ ≤ (8 : ℝ) ^ s * ((s.factorial : ℝ) * Real.exp ((l + s : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hstirling (by positivity)
    _ = (s.factorial : ℝ) * ((8 : ℝ) ^ s * (Real.exp 1) ^ (l + s)) := by
        rw [← Real.exp_nat_mul, mul_one]; ring
    _ ≤ (s.factorial : ℝ) * ((8 : ℝ) ^ (l + s) * (25 / 8 : ℝ) ^ (l + s)) := by
        have h8 : (8 : ℝ) ^ s ≤ (8 : ℝ) ^ (l + s) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left s l)
        have he : (Real.exp 1) ^ (l + s) ≤ (25 / 8 : ℝ) ^ (l + s) :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he_lt (l + s)
        gcongr
    _ = (s.factorial : ℝ) * (25 : ℝ) ^ (l + s) := by rw [← mul_pow]; norm_num

private lemma hasDerivAt_aeval_wp (L : PeriodPair) (hg : L.g₂ = 4) {z : ℂ} (hz : z ∉ L.lattice)
    (Q : MvPolynomial (Fin 2) ℤ) :
    HasDerivAt (fun w => MvPolynomial.aeval ![L.weierstrassP w, L.derivWeierstrassP w] Q)
      (MvPolynomial.aeval ![L.weierstrassP z, L.derivWeierstrassP z] (dD0 Q)) z := by
  have hU : (L.lattice : Set ℂ)ᶜ ∈ nhds z := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have hpt : ∀ i : Fin 2, HasDerivAt (fun w => (![L.weierstrassP w, L.derivWeierstrassP w] : Fin 2 → ℂ) i)
      (MvPolynomial.aeval ![L.weierstrassP z, L.derivWeierstrassP z] (dGen0 i)) z := by
    intro i
    fin_cases i
    · show HasDerivAt L.weierstrassP (MvPolynomial.aeval ![L.weierstrassP z, L.derivWeierstrassP z] (X 1)) z
      have h := (L.differentiableOn_weierstrassP.differentiableAt hU).hasDerivAt
      rw [L.deriv_weierstrassP] at h
      simpa using h
    · show HasDerivAt L.derivWeierstrassP (MvPolynomial.aeval ![L.weierstrassP z, L.derivWeierstrassP z]
        (monomial (Finsupp.single 0 2) 6 - C 2)) z
      have h := (L.differentiableOn_derivWeierstrassP.differentiableAt hU).hasDerivAt
      rw [GammaQuarter.deriv_derivWeierstrassP L hz, hg] at h
      refine h.congr_deriv ?_
      simp [aeval_monomial]
      ring
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have h0 : dD0 (C a) = 0 := by rw [← MvPolynomial.algebraMap_eq]; exact dD0.map_algebraMap a
    rw [h0, map_zero]
    simpa using hasDerivAt_const z (a : ℂ)
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have h := hp.mul (hpt i)
    have hD : dD0 (X i) = dGen0 i := mkDerivation_X _ _ _
    simp only [map_mul, aeval_X, Derivation.leibniz, map_add, smul_eq_mul, hD]
    exact h.congr_deriv (by ring)

private lemma iteratedDeriv_aeval_wp (L : PeriodPair) (hg : L.g₂ = 4)
    (Q : MvPolynomial (Fin 2) ℤ) (s : ℕ) {z : ℂ} (hz : z ∉ L.lattice) :
    iteratedDeriv s (fun w => MvPolynomial.aeval ![L.weierstrassP w, L.derivWeierstrassP w] Q) z =
      MvPolynomial.aeval ![L.weierstrassP z, L.derivWeierstrassP z] ((dD0)^[s] Q) := by
  induction s generalizing z with
  | zero => simp
  | succ s ih =>
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hev : iteratedDeriv s (fun w => MvPolynomial.aeval ![L.weierstrassP w, L.derivWeierstrassP w] Q)
        =ᶠ[nhds z] fun w => MvPolynomial.aeval ![L.weierstrassP w, L.derivWeierstrassP w] ((dD0)^[s] Q) := by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact ih hw
    rw [hev.deriv_eq]
    exact (hasDerivAt_aeval_wp L hg hz _).deriv

end PolyDeriv

section LemniscaticTheta

open Real Complex Metric Set Filter Topology GammaQuarter

private noncomputable def ω₀ : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)

private lemma ω₀_eq_lemniscaticIntegral : ω₀ = lemniscaticIntegral := by
  unfold ω₀ lemniscaticIntegral
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  simp only [one_div]

private lemma ω₀_bounds : 1 ≤ ω₀ ∧ ω₀ ≤ 2 := by
  have hdom_ii : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) MeasureTheory.volume 0 1 := by
    have h1 := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (r := -(1 / 2 : ℝ)) (by norm_num)
    simpa using (h1.comp_sub_left 1).symm
  have hdom_on : MeasureTheory.IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hdom_ii
  have hdom_val : ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 / 2 : ℝ)))]
    norm_num
  have h1_on : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) :=
    MeasureTheory.integrableOn_const (hs := by simp)
  have h1_val : ∫ _t in Set.Ioo (0 : ℝ) 1, (1 : ℝ) = 1 := by
    simp
  have hf_le : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 ≤ 1 / Real.sqrt (1 - t ^ 4) ∧
      1 / Real.sqrt (1 - t ^ 4) ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have ht4 : t ^ 4 ≤ t := by
      have h1 : t ^ 3 ≤ 1 := pow_le_one₀ ht.1.le ht.2.le
      nlinarith [ht.1]
    have h1t4 : 1 - t ≤ 1 - t ^ 4 := by linarith
    have h0 : 0 < 1 - t ^ 4 := lt_of_lt_of_le h1t h1t4
    have hsq_pos : 0 < Real.sqrt (1 - t ^ 4) := Real.sqrt_pos.mpr h0
    constructor
    · rw [one_le_div hsq_pos, Real.sqrt_le_one]
      nlinarith [pow_nonneg ht.1.le 4]
    · rw [Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow, one_div]
      exact inv_anti₀ (Real.sqrt_pos.mpr h1t) (Real.sqrt_le_sqrt h1t4)
  have hf_on : MeasureTheory.IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
    have hcont_on : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
      refine ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun t ht => ?_
      have h0 : 0 < 1 - t ^ 4 := sub_pos.mpr (pow_lt_one₀ ht.1.le ht.2 (by decide))
      exact (Real.sqrt_pos.mpr h0).ne'
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4))
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hcont_on.aestronglyMeasurable measurableSet_Ioo
    refine hdom_on.mono' hmeas (Filter.Eventually.mono (MeasureTheory.ae_restrict_mem measurableSet_Ioo) fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (hf_le t ht).2
  constructor
  · rw [← h1_val]
    exact MeasureTheory.setIntegral_mono_on h1_on hf_on measurableSet_Ioo fun t ht => (hf_le t ht).1
  · rw [← hdom_val]
    exact MeasureTheory.setIntegral_mono_on hf_on hdom_on measurableSet_Ioo fun t ht => (hf_le t ht).2

private lemma ω₀_pos : 0 < ω₀ := lt_of_lt_of_le zero_lt_one ω₀_bounds.1

private noncomputable def L₀ : PeriodPair :=
  squarePeriods (2 * ω₀) (mul_pos two_pos ω₀_pos).ne'

private lemma L₀_g2 : L₀.g₂ = 4 := by
  dsimp [L₀]
  simp only [ω₀_eq_lemniscaticIntegral]
  exact squarePeriods_lemniscatic_g2

private lemma L₀_wp_half : L₀.weierstrassP (ω₀ : ℂ) = 1 := by
  have hr : 0 < 2 * ω₀ := by linarith [ω₀_pos]
  have hreal := squarePeriods_weierstrassP_real (2 * ω₀) ω₀ hr.ne'
  have hbr := (squarePeriods_real_branch hr L₀_g2).1
  have hhalf : (2 * ω₀) / 2 = ω₀ := by ring
  rw [hhalf] at hbr
  dsimp [L₀, realW] at hbr ⊢
  rw [← hreal, hbr]
  norm_cast

private lemma L₀_wp'_half : L₀.derivWeierstrassP (ω₀ : ℂ) = 0 := by
  have hr : 0 < 2 * ω₀ := by linarith [ω₀_pos]
  have hreal := squarePeriods_derivWeierstrassP_real (2 * ω₀) ω₀ hr.ne'
  have h0 := realWp_half_eq_zero hr
  have hhalf : (2 * ω₀) / 2 = ω₀ := by ring
  rw [hhalf] at h0
  dsimp [L₀, realWp] at h0 ⊢
  rw [← hreal, h0]
  norm_cast

private lemma lattice_mem_iff_gauss (z : ℂ) :
    2 * (ω₀ : ℂ) * z + (ω₀ : ℂ) ∈ L₀.lattice ↔
      ∃ a b : ℤ, z = (a : ℂ) + (1 / 2 : ℂ) + (b : ℂ) * Complex.I := by
  rw [PeriodPair.mem_lattice]
  have h2ω : 2 * (ω₀ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ω₀_pos.ne')
  constructor
  · rintro ⟨m, n, hmn⟩
    refine ⟨m - 1, n, ?_⟩
    change (m : ℂ) * ((2 * ω₀ : ℝ) : ℂ) + (n : ℂ) * (((2 * ω₀ : ℝ) : ℂ) * Complex.I) =
      2 * (ω₀ : ℂ) * z + (ω₀ : ℂ) at hmn
    push_cast at hmn ⊢
    apply mul_left_cancel₀ h2ω
    linear_combination -hmn
  · rintro ⟨a, b, rfl⟩
    refine ⟨a + 1, b, ?_⟩
    change ((a + 1 : ℤ) : ℂ) * ((2 * ω₀ : ℝ) : ℂ) + (b : ℂ) * (((2 * ω₀ : ℝ) : ℂ) * Complex.I) =
      2 * (ω₀ : ℂ) * ((a : ℂ) + 1 / 2 + (b : ℂ) * Complex.I) + (ω₀ : ℂ)
    push_cast
    ring

private lemma gauss_shift_mem_lattice (a b : ℤ) :
    2 * (ω₀ : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) ∈ L₀.lattice := by
  rw [PeriodPair.mem_lattice]
  refine ⟨a, b, ?_⟩
  change (a : ℂ) * ((2 * ω₀ : ℝ) : ℂ) + (b : ℂ) * (((2 * ω₀ : ℝ) : ℂ) * Complex.I) = _
  push_cast
  ring

private lemma gauss_not_pole (a b : ℤ) :
    2 * (ω₀ : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) + (ω₀ : ℂ) ∉ L₀.lattice := by
  rw [lattice_mem_iff_gauss]
  rintro ⟨m, n, heq⟩
  have hre := congrArg Complex.re heq
  simp at hre
  have h2 : (2 * a : ℤ) = 2 * m + 1 := by
    have : (2 * (a : ℝ)) = 2 * (m : ℝ) + 1 := by linarith
    exact_mod_cast this
  omega

-- Entire theta factor g(z) = exp((pi/2)*z^2 + pi*I*z) * jacobiTheta₂ (z + I/2) I
private noncomputable def gTheta (z : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) / 2 * z ^ 2 + (Real.pi : ℂ) * Complex.I * z) *
    jacobiTheta₂ (z + Complex.I / 2) Complex.I

private lemma differentiable_gTheta : Differentiable ℂ gTheta := by
  intro z
  have h1 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((Real.pi : ℂ) / 2 * w ^ 2 + (Real.pi : ℂ) * Complex.I * w)) z := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta₂ (w + Complex.I / 2) Complex.I) z :=
    (differentiableAt_jacobiTheta₂_fst (z + Complex.I / 2) (by norm_num)).comp z
      (differentiableAt_id.add (differentiableAt_const _))
  exact h1.mul h2

private lemma norm_gTheta_add_one (z : ℂ) :
    ‖gTheta (z + 1)‖ = Real.exp ((Real.pi / 2) * (‖z + 1‖ ^ 2 - ‖z‖ ^ 2)) * ‖gTheta z‖ := by
  unfold gTheta
  have hth : jacobiTheta₂ (z + 1 + Complex.I / 2) Complex.I = jacobiTheta₂ (z + Complex.I / 2) Complex.I := by
    rw [show z + 1 + Complex.I / 2 = (z + Complex.I / 2) + 1 by ring, jacobiTheta₂_add_left]
  rw [hth, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, ← mul_assoc, ← Real.exp_add]
  congr 2
  have hsq1 : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hsq0 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [hsq1, hsq0]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, sq]
  ring

private lemma norm_gTheta_add_I (z : ℂ) :
    ‖gTheta (z + Complex.I)‖ =
      Real.exp ((Real.pi / 2) * (‖z + Complex.I‖ ^ 2 - ‖z‖ ^ 2)) * ‖gTheta z‖ := by
  unfold gTheta
  have hth : jacobiTheta₂ (z + Complex.I + Complex.I / 2) Complex.I =
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (Complex.I + 2 * (z + Complex.I / 2))) *
        jacobiTheta₂ (z + Complex.I / 2) Complex.I := by
    rw [show z + Complex.I + Complex.I / 2 = (z + Complex.I / 2) + Complex.I by ring,
      jacobiTheta₂_add_left']
  rw [hth, ← mul_assoc, ← Complex.exp_add, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp,
    ← mul_assoc, ← Real.exp_add]
  congr 2
  have hsq1 : ‖z + Complex.I‖ ^ 2 = z.re ^ 2 + (z.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hsq0 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [hsq1, hsq0]
  have hexp_simp : (Real.pi : ℂ) / 2 * (z + Complex.I) ^ 2 + (Real.pi : ℂ) * Complex.I * (z + Complex.I) +
      -(Real.pi : ℂ) * Complex.I * (Complex.I + 2 * (z + Complex.I / 2)) =
      (Real.pi : ℂ) / 2 * z ^ 2 + (Real.pi : ℂ) / 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hexp_simp]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, sq]
  ring

private lemma norm_gTheta_shift_int (z : ℂ) (a : ℤ) :
    ‖gTheta (z + (a : ℂ))‖ =
      Real.exp ((Real.pi / 2) * (‖z + (a : ℂ)‖ ^ 2 - ‖z‖ ^ 2)) * ‖gTheta z‖ := by
  induction a using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih
    have heq : z + ((k + 1 : ℤ) : ℂ) = (z + (k : ℂ)) + 1 := by push_cast; ring
    rw [heq, norm_gTheta_add_one, ih, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  | pred k ih =>
    have h1 := norm_gTheta_add_one (z + ((-k - 1 : ℤ) : ℂ))
    have heq : z + ((-k - 1 : ℤ) : ℂ) + 1 = z + ((-k : ℤ) : ℂ) := by push_cast; ring
    rw [heq, ih] at h1
    have hmul := congrArg (fun x => Real.exp (-((Real.pi / 2) * (‖z + ((-k : ℤ) : ℂ)‖ ^ 2 - ‖z + ((-k - 1 : ℤ) : ℂ)‖ ^ 2))) * x) h1.symm
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add] at hmul
    rw [hmul]
    congr 2; ring

private lemma norm_gTheta_shift_intI (z : ℂ) (b : ℤ) :
    ‖gTheta (z + (b : ℂ) * Complex.I)‖ =
      Real.exp ((Real.pi / 2) * (‖z + (b : ℂ) * Complex.I‖ ^ 2 - ‖z‖ ^ 2)) * ‖gTheta z‖ := by
  induction b using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih
    have heq : z + ((k + 1 : ℤ) : ℂ) * Complex.I = (z + (k : ℂ) * Complex.I) + Complex.I := by push_cast; ring
    rw [heq, norm_gTheta_add_I, ih, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  | pred k ih =>
    have h1 := norm_gTheta_add_I (z + ((-k - 1 : ℤ) : ℂ) * Complex.I)
    have heq : z + ((-k - 1 : ℤ) : ℂ) * Complex.I + Complex.I = z + ((-k : ℤ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, ih] at h1
    have hmul := congrArg (fun x => Real.exp (-((Real.pi / 2) *
      (‖z + ((-k : ℤ) : ℂ) * Complex.I‖ ^ 2 - ‖z + ((-k - 1 : ℤ) : ℂ) * Complex.I‖ ^ 2))) * x) h1.symm
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add] at hmul
    rw [hmul]
    congr 2; ring

private lemma norm_gTheta_shift_gauss (z : ℂ) (a b : ℤ) :
    ‖gTheta (z + (a : ℂ) + (b : ℂ) * Complex.I)‖ =
      Real.exp ((Real.pi / 2) * (‖z + (a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 - ‖z‖ ^ 2)) * ‖gTheta z‖ := by
  rw [norm_gTheta_shift_intI (z + (a : ℂ)) b, norm_gTheta_shift_int z a, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

private lemma gTheta_half_eq_zero : gTheta (1 / 2 : ℂ) = 0 := by
  unfold gTheta
  suffices h0 : jacobiTheta₂ ((1 / 2 : ℂ) + Complex.I / 2) Complex.I = 0 by rw [h0, mul_zero]
  have h1 := jacobiTheta₂_add_left' (-(1 / 2 : ℂ) - Complex.I / 2) Complex.I
  have hlhs : -(1 / 2 : ℂ) - Complex.I / 2 + Complex.I = ((1 / 2 : ℂ) + Complex.I / 2) - 1 := by ring
  have hper : jacobiTheta₂ (((1 / 2 : ℂ) + Complex.I / 2) - 1) Complex.I =
      jacobiTheta₂ ((1 / 2 : ℂ) + Complex.I / 2) Complex.I := by
    have := jacobiTheta₂_add_left (((1 / 2 : ℂ) + Complex.I / 2) - 1) Complex.I
    simpa using this.symm
  rw [hlhs, hper] at h1
  have hexp : -(Real.pi : ℂ) * Complex.I * (Complex.I + 2 * (-(1 / 2 : ℂ) - Complex.I / 2)) =
      (Real.pi : ℂ) * Complex.I := by ring
  rw [hexp, Complex.exp_pi_mul_I] at h1
  have hneg : -(1 / 2 : ℂ) - Complex.I / 2 = -((1 / 2 : ℂ) + Complex.I / 2) := by ring
  rw [hneg, jacobiTheta₂_neg_left] at h1
  linear_combination h1 / 2

private lemma gTheta_pole_eq_zero (a b : ℤ) :
    gTheta ((a : ℂ) + (1 / 2 : ℂ) + (b : ℂ) * Complex.I) = 0 := by
  have heq : (a : ℂ) + (1 / 2 : ℂ) + (b : ℂ) * Complex.I = (1 / 2 : ℂ) + (a : ℂ) + (b : ℂ) * Complex.I := by ring
  rw [heq]
  have hn := norm_gTheta_shift_gauss (1 / 2 : ℂ) a b
  rw [gTheta_half_eq_zero, norm_zero, mul_zero] at hn
  exact norm_eq_zero.mp hn

private lemma norm_gTheta_zero_ge : 2 ≤ ‖gTheta 0‖ := by
  have hg0 : gTheta 0 = jacobiTheta₂ (Complex.I / 2) Complex.I := by simp [gTheta]
  rw [hg0, jacobiTheta₂]
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n (Complex.I / 2) Complex.I =
      ((Real.exp (-Real.pi * ((n : ℝ) ^ 2 + (n : ℝ)))) : ℂ) := by
    intro n
    unfold jacobiTheta₂_term
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (Complex.I / 2) +
          (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * Complex.I
        = (Real.pi : ℂ) * (n : ℂ) * (Complex.I * Complex.I) +
          (Real.pi : ℂ) * (n : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = -(Real.pi : ℂ) * ((n : ℂ) ^ 2 + (n : ℂ)) := by rw [hI2]; ring
  simp_rw [hterm]
  have hsum_c : Summable (fun n : ℤ => ((Real.exp (-Real.pi * ((n : ℝ) ^ 2 + (n : ℝ)))) : ℂ)) := by
    have h := (hasSum_jacobiTheta₂_term (Complex.I / 2) (by simp : 0 < Complex.I.im)).summable
    simpa only [hterm] using h
  have hsum_r : Summable (fun n : ℤ => Real.exp (-Real.pi * ((n : ℝ) ^ 2 + (n : ℝ)))) :=
    Complex.summable_ofReal.mp hsum_c
  rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs]
  have hle : (2 : ℝ) ≤ ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) ^ 2 + (n : ℝ))) := by
    have hfin := hsum_r.sum_le_tsum ({(0 : ℤ), -1} : Finset ℤ) (fun _ _ => (Real.exp_pos _).le)
    have hval : ∑ n ∈ ({(0 : ℤ), -1} : Finset ℤ), Real.exp (-Real.pi * ((n : ℝ) ^ 2 + (n : ℝ))) = 2 := by
      rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ -1)]
      norm_num
    linarith
  rw [abs_of_nonneg (by linarith)]
  exact hle

private noncomputable def E₀Fun (z : ℂ) : ℂ := (gTheta z) ^ 2

private lemma differentiable_E₀Fun : Differentiable ℂ E₀Fun :=
  differentiable_gTheta.pow 2

private lemma norm_E₀Fun_shift_gauss (z : ℂ) (a b : ℤ) :
    ‖E₀Fun (z + (a : ℂ) + (b : ℂ) * Complex.I)‖ =
      Real.exp (Real.pi * (‖z + (a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 - ‖z‖ ^ 2)) * ‖E₀Fun z‖ := by
  unfold E₀Fun
  rw [norm_pow, norm_pow, norm_gTheta_shift_gauss, mul_pow, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

private lemma norm_E₀Fun_gauss_ge (a b : ℤ) :
    (1 / 2 : ℝ) ≤ ‖E₀Fun ((a : ℂ) + (b : ℂ) * Complex.I)‖ := by
  have h := norm_E₀Fun_shift_gauss 0 a b
  simp only [zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h
  rw [h]
  have h1 : (1 : ℝ) ≤ Real.exp (Real.pi * ‖(a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2) :=
    Real.one_le_exp (by positivity)
  have h4 : (4 : ℝ) ≤ ‖E₀Fun 0‖ := by
    unfold E₀Fun
    rw [norm_pow]
    nlinarith [norm_gTheta_zero_ge]
  nlinarith

-- Define E₁ as the analytic extension of E₀(z) * L₀.weierstrassP (2 * ω₀ * z + ω₀)
private noncomputable def rawE₁ (z : ℂ) : ℂ :=
  E₀Fun z * L₀.weierstrassP (2 * (ω₀ : ℂ) * z + (ω₀ : ℂ))

private noncomputable def E₁Fun (z : ℂ) : ℂ :=
  limUnder (𝓝[≠] z) rawE₁

private lemma rawE₁_eq_of_notMem {z : ℂ} (hz : 2 * (ω₀ : ℂ) * z + (ω₀ : ℂ) ∉ L₀.lattice) :
    E₁Fun =ᶠ[𝓝 z] rawE₁ ∧ DifferentiableAt ℂ rawE₁ z := by
  have hopen : IsOpen {w : ℂ | 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ) ∉ L₀.lattice} :=
    L₀.isClosed_lattice.isOpen_compl.preimage (by fun_prop)
  have hdiff_on : ∀ w, 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ) ∉ L₀.lattice → DifferentiableAt ℂ rawE₁ w := by
    intro w hw
    have hwp : DifferentiableAt ℂ L₀.weierstrassP (2 * (ω₀ : ℂ) * w + (ω₀ : ℂ)) :=
      L₀.differentiableOn_weierstrassP.differentiableAt (L₀.isClosed_lattice.isOpen_compl.mem_nhds hw)
    exact (differentiable_E₀Fun w).mul (hwp.comp w (((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)))
  have hev : E₁Fun =ᶠ[𝓝 z] rawE₁ := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    unfold E₁Fun
    have hcont : ContinuousAt rawE₁ w := (hdiff_on w hw).continuousAt
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  exact ⟨hev, hdiff_on z hz⟩

private lemma E₁Fun_eq_rawE₁ {z : ℂ} (hz : 2 * (ω₀ : ℂ) * z + (ω₀ : ℂ) ∉ L₀.lattice) :
    E₁Fun z = rawE₁ z :=
  (rawE₁_eq_of_notMem hz).1.eq_of_nhds

private lemma differentiable_E₁Fun : Differentiable ℂ E₁Fun := by
  intro z₀
  by_cases hz : 2 * (ω₀ : ℂ) * z₀ + (ω₀ : ℂ) ∉ L₀.lattice
  · obtain ⟨hev, hdiff⟩ := rawE₁_eq_of_notMem hz
    exact hdiff.congr_of_eventuallyEq hev
  · push_neg at hz
    obtain ⟨a, b, rfl⟩ := (lattice_mem_iff_gauss z₀).mp hz
    set p : ℂ := (a : ℂ) + (1 / 2 : ℂ) + (b : ℂ) * Complex.I
    set l₀ : L₀.lattice := ⟨2 * (ω₀ : ℂ) * p + (ω₀ : ℂ), hz⟩
    have hgp : gTheta p = 0 := gTheta_pole_eq_zero a b
    have hgd : Differentiable ℂ (dslope gTheta p) := by
      rw [← differentiableOn_univ]
      exact (differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ p))).mpr
        differentiable_gTheta.differentiableOn
    have hg_fac : ∀ w : ℂ, gTheta w = (w - p) * dslope gTheta p w := fun w => by
      have := sub_smul_dslope gTheta p w
      rw [hgp, sub_zero, smul_eq_mul] at this
      exact this.symm
    let hLoc : ℂ → ℂ := fun w =>
      (w - p) ^ 2 * (dslope gTheta p w) ^ 2 * L₀.weierstrassPExcept l₀ (2 * (ω₀ : ℂ) * w + (ω₀ : ℂ)) +
        (dslope gTheta p w) ^ 2 / (2 * (ω₀ : ℂ)) ^ 2 -
        (w - p) ^ 2 * (dslope gTheta p w) ^ 2 / (l₀ : ℂ) ^ 2
    have hLoc_diff : DifferentiableAt ℂ hLoc p := by
      have hpe : DifferentiableAt ℂ (L₀.weierstrassPExcept l₀) (2 * (ω₀ : ℂ) * p + (ω₀ : ℂ)) :=
        (L₀.analyticAt_weierstrassPExcept l₀).differentiableAt
      have haff : DifferentiableAt ℂ (fun w : ℂ => 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ)) p :=
        ((differentiableAt_const _).mul differentiableAt_id).add (differentiableAt_const _)
      have hcomp : DifferentiableAt ℂ (fun w : ℂ => L₀.weierstrassPExcept (l₀ : ℂ) (2 * (ω₀ : ℂ) * w + (ω₀ : ℂ))) p := by
        simpa only [Function.comp_def] using hpe.comp p haff
      have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - p) ^ 2 * (dslope gTheta p w) ^ 2 *
          L₀.weierstrassPExcept l₀ (2 * (ω₀ : ℂ) * w + (ω₀ : ℂ))) p :=
        (((differentiableAt_id.sub (differentiableAt_const p)).pow 2).mul ((hgd p).pow 2)).mul hcomp
      have h2 : DifferentiableAt ℂ (fun w : ℂ => (dslope gTheta p w) ^ 2 / (2 * (ω₀ : ℂ)) ^ 2) p :=
        ((hgd p).pow 2).div_const _
      have h3 : DifferentiableAt ℂ (fun w : ℂ => (w - p) ^ 2 * (dslope gTheta p w) ^ 2 / (l₀ : ℂ) ^ 2) p :=
        ((((differentiableAt_id.sub (differentiableAt_const p)).pow 2).mul ((hgd p).pow 2)).div_const _)
      exact (h1.add h2).sub h3
    have hnear_notMem : ∀ᶠ w in 𝓝[≠] p, 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ) ∉ L₀.lattice := by
      have h2ω : 2 * (ω₀ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ω₀_pos.ne')
      have hnhds : (L₀.lattice : Set ℂ)ᶜ ∪ {(l₀ : ℂ)} ∈ 𝓝 (l₀ : ℂ) := by
        simpa [Set.compl_sdiff] using L₀.compl_lattice_sdiff_singleton_mem_nhds l₀
      have hcont : ContinuousAt (fun w : ℂ => 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ)) p := by fun_prop
      have hpre := hcont.preimage_mem_nhds hnhds
      filter_upwards [mem_nhdsWithin_of_mem_nhds hpre, self_mem_nhdsWithin (s := ({p} : Set ℂ)ᶜ)] with w hw hne
      intro hmem
      rcases hw with hnot | heq
      · exact hnot hmem
      · apply hne
        have heq' : 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ) = 2 * (ω₀ : ℂ) * p + (ω₀ : ℂ) := heq
        exact mul_left_cancel₀ h2ω (by linear_combination heq')
    have hraw_eq : rawE₁ =ᶠ[𝓝[≠] p] hLoc := by
      filter_upwards [self_mem_nhdsWithin (s := ({p} : Set ℂ)ᶜ)] with w hw
      have hne : w - p ≠ 0 := sub_ne_zero.mpr hw
      have h2ω : 2 * (ω₀ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ω₀_pos.ne')
      unfold rawE₁ E₀Fun
      rw [hg_fac w, mul_pow]
      have hwp := L₀.weierstrassPExcept_add l₀ (2 * (ω₀ : ℂ) * w + (ω₀ : ℂ))
      have hdiff_l : 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ) - (l₀ : ℂ) = 2 * (ω₀ : ℂ) * (w - p) := by
        dsimp [l₀]; ring
      rw [hdiff_l] at hwp
      rw [← hwp]
      dsimp [hLoc]
      field_simp [hne, h2ω]
      ring
    have hE1_p : E₁Fun p = hLoc p := by
      unfold E₁Fun
      exact ((hLoc_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hraw_eq.symm).limUnder_eq
    have hE1_ev : E₁Fun =ᶠ[𝓝 p] hLoc := by
      have hcomb : ∀ᶠ w in 𝓝[≠] p, E₁Fun w = hLoc w := by
        filter_upwards [hnear_notMem, hraw_eq] with w hw1 hw2
        rw [E₁Fun_eq_rawE₁ hw1, hw2]
      rw [eventually_nhdsWithin_iff] at hcomb
      filter_upwards [hcomb] with w hw
      by_cases hwp : w = p
      · subst hwp; exact hE1_p
      · exact hw hwp
    exact hLoc_diff.congr_of_eventuallyEq hE1_ev

private lemma norm_E₁Fun_shift_gauss (z : ℂ) (a b : ℤ) :
    ‖E₁Fun (z + (a : ℂ) + (b : ℂ) * Complex.I)‖ =
      Real.exp (Real.pi * (‖z + (a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 - ‖z‖ ^ 2)) * ‖E₁Fun z‖ := by
  let lhs : ℂ → ℝ := fun w => ‖E₁Fun (w + (a : ℂ) + (b : ℂ) * Complex.I)‖
  let rhs : ℂ → ℝ := fun w =>
    Real.exp (Real.pi * (‖w + (a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 - ‖w‖ ^ 2)) * ‖E₁Fun w‖
  have hlhs_cont : ContinuousAt lhs z := by
    have h1 : ContinuousAt (fun w : ℂ => E₁Fun (w + (a : ℂ) + (b : ℂ) * Complex.I)) z :=
      (differentiable_E₁Fun.continuous.continuousAt).comp (by fun_prop)
    exact continuous_norm.continuousAt.comp h1
  have hrhs_cont : ContinuousAt rhs z := by
    have h1 : ContinuousAt (fun w : ℂ => Real.exp (Real.pi * (‖w + (a : ℂ) + (b : ℂ) * Complex.I‖ ^ 2 - ‖w‖ ^ 2))) z := by
      fun_prop
    exact h1.mul (continuous_norm.continuousAt.comp differentiable_E₁Fun.continuous.continuousAt)
  have hev : lhs =ᶠ[𝓝[≠] z] rhs := by
    have hnear : ∀ᶠ w in 𝓝[≠] z, 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ) ∉ L₀.lattice := by
      by_cases hz : 2 * (ω₀ : ℂ) * z + (ω₀ : ℂ) ∉ L₀.lattice
      · exact mem_nhdsWithin_of_mem_nhds
          ((L₀.isClosed_lattice.isOpen_compl.preimage (by fun_prop : Continuous fun w : ℂ => 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ))).mem_nhds hz)
      · push_neg at hz
        set l₀ : L₀.lattice := ⟨2 * (ω₀ : ℂ) * z + (ω₀ : ℂ), hz⟩
        have h2ω : 2 * (ω₀ : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr ω₀_pos.ne')
        have hnhds : (L₀.lattice : Set ℂ)ᶜ ∪ {(l₀ : ℂ)} ∈ 𝓝 (l₀ : ℂ) := by
          simpa [Set.compl_diff] using L₀.compl_lattice_sdiff_singleton_mem_nhds l₀
        have hpre := (by fun_prop : ContinuousAt (fun w : ℂ => 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ)) z).preimage_mem_nhds hnhds
        filter_upwards [mem_nhdsWithin_of_mem_nhds hpre, self_mem_nhdsWithin (s := ({z} : Set ℂ)ᶜ)] with w hw hne
        intro hmem
        rcases hw with hnot | heq
        · exact hnot hmem
        · apply hne
          have heq' : 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ) = 2 * (ω₀ : ℂ) * z + (ω₀ : ℂ) := heq
          exact mul_left_cancel₀ h2ω (by linear_combination heq')
    filter_upwards [hnear] with w hw
    have hshift_not : 2 * (ω₀ : ℂ) * (w + (a : ℂ) + (b : ℂ) * Complex.I) + (ω₀ : ℂ) ∉ L₀.lattice := by
      intro hmem
      have hlat := gauss_shift_mem_lattice a b
      have hsub := L₀.lattice.sub_mem hmem hlat
      have heq : 2 * (ω₀ : ℂ) * (w + (a : ℂ) + (b : ℂ) * Complex.I) + (ω₀ : ℂ) -
          2 * (ω₀ : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I) = 2 * (ω₀ : ℂ) * w + (ω₀ : ℂ) := by ring
      rw [heq] at hsub
      exact hw hsub
    dsimp only [lhs, rhs]
    rw [E₁Fun_eq_rawE₁ hshift_not, E₁Fun_eq_rawE₁ hw]
    unfold rawE₁
    have hper : L₀.weierstrassP (2 * (ω₀ : ℂ) * (w + (a : ℂ) + (b : ℂ) * Complex.I) + (ω₀ : ℂ)) =
        L₀.weierstrassP (2 * (ω₀ : ℂ) * w + (ω₀ : ℂ)) := by
      set l : L₀.lattice := ⟨2 * (ω₀ : ℂ) * ((a : ℂ) + (b : ℂ) * Complex.I), gauss_shift_mem_lattice a b⟩
      have heq : 2 * (ω₀ : ℂ) * (w + (a : ℂ) + (b : ℂ) * Complex.I) + (ω₀ : ℂ) =
          (2 * (ω₀ : ℂ) * w + (ω₀ : ℂ)) + (l : ℂ) := by dsimp [l]; ring
      rw [heq, L₀.weierstrassP_add_coe]
    rw [hper, norm_mul, norm_mul, norm_E₀Fun_shift_gauss, mul_assoc]
  exact tendsto_nhds_unique (hlhs_cont.tendsto.mono_left nhdsWithin_le_nhds)
    ((hrhs_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

private lemma exists_E0_E1_growth :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      (∀ z : ℂ, ‖E₀Fun z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
      (∀ z : ℂ, ‖E₁Fun z‖ ≤ C₁ * Real.exp (Real.pi * ‖z‖ ^ 2)) := by
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn differentiable_E₀Fun.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn differentiable_E₁Fun.continuous.continuousOn
  refine ⟨max 1 (max M₀ M₁), le_max_left _ _, ?_, ?_⟩
  · intro z
    let a : ℤ := round z.re
    let b : ℤ := round z.im
    let u : ℂ := z - ((a : ℂ) + (b : ℂ) * Complex.I)
    have hu_re : |u.re| ≤ 1 / 2 := by
      have : u.re = z.re - (a : ℝ) := by simp [u]
      rw [this]
      exact abs_sub_round z.re
    have hu_im : |u.im| ≤ 1 / 2 := by
      have : u.im = z.im - (b : ℝ) := by simp [u]
      rw [this]
      exact abs_sub_round z.im
    have hu_mem : u ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hr2 : u.re ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs u.re, abs_nonneg u.re]
      have hi2 : u.im ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs u.im, abs_nonneg u.im]
      nlinarith [norm_nonneg u]
    have hz_eq : z = u + (a : ℂ) + (b : ℂ) * Complex.I := by dsimp [u]; ring
    rw [hz_eq, norm_E₀Fun_shift_gauss, ← hz_eq]
    have hexp_le : Real.exp (Real.pi * (‖z‖ ^ 2 - ‖u‖ ^ 2)) ≤ Real.exp (Real.pi * ‖z‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, sq_nonneg ‖u‖]
    have hMu : ‖E₀Fun u‖ ≤ max 1 (max M₀ M₁) :=
      (hM₀ u hu_mem).trans ((le_max_left M₀ M₁).trans (le_max_right 1 _))
    calc Real.exp (Real.pi * (‖z‖ ^ 2 - ‖u‖ ^ 2)) * ‖E₀Fun u‖
        ≤ Real.exp (Real.pi * ‖z‖ ^ 2) * max 1 (max M₀ M₁) :=
          mul_le_mul hexp_le hMu (norm_nonneg _) (Real.exp_pos _).le
      _ = max 1 (max M₀ M₁) * Real.exp (Real.pi * ‖z‖ ^ 2) := mul_comm _ _
  · intro z
    let a : ℤ := round z.re
    let b : ℤ := round z.im
    let u : ℂ := z - ((a : ℂ) + (b : ℂ) * Complex.I)
    have hu_re : |u.re| ≤ 1 / 2 := by
      have : u.re = z.re - (a : ℝ) := by simp [u]
      rw [this]
      exact abs_sub_round z.re
    have hu_im : |u.im| ≤ 1 / 2 := by
      have : u.im = z.im - (b : ℝ) := by simp [u]
      rw [this]
      exact abs_sub_round z.im
    have hu_mem : u ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hr2 : u.re ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs u.re, abs_nonneg u.re]
      have hi2 : u.im ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs u.im, abs_nonneg u.im]
      nlinarith [norm_nonneg u]
    have hz_eq : z = u + (a : ℂ) + (b : ℂ) * Complex.I := by dsimp [u]; ring
    rw [hz_eq, norm_E₁Fun_shift_gauss, ← hz_eq]
    have hexp_le : Real.exp (Real.pi * (‖z‖ ^ 2 - ‖u‖ ^ 2)) ≤ Real.exp (Real.pi * ‖z‖ ^ 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, sq_nonneg ‖u‖]
    have hMu : ‖E₁Fun u‖ ≤ max 1 (max M₀ M₁) :=
      (hM₁ u hu_mem).trans ((le_max_right M₀ M₁).trans (le_max_right 1 _))
    calc Real.exp (Real.pi * (‖z‖ ^ 2 - ‖u‖ ^ 2)) * ‖E₁Fun u‖
        ≤ Real.exp (Real.pi * ‖z‖ ^ 2) * max 1 (max M₀ M₁) :=
          mul_le_mul hexp_le hMu (norm_nonneg _) (Real.exp_pos _).le
      _ = max 1 (max M₀ M₁) * Real.exp (Real.pi * ‖z‖ ^ 2) := mul_comm _ _

private lemma iteratedDeriv_comp_affine {f : ℂ → ℂ} (c d : ℂ) (s : ℕ) (z : ℂ) :
    iteratedDeriv s (fun w => f (c * w + d)) z = c ^ s * iteratedDeriv s f (c * z + d) := by
  induction s generalizing z with
  | zero => simp
  | succ s ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, pow_succ']
    have hfun : iteratedDeriv s (fun w => f (c * w + d)) = fun w => c ^ s * iteratedDeriv s f (c * w + d) :=
      funext ih
    rw [hfun, deriv_const_mul_field]
    have hchain : deriv (fun w => iteratedDeriv s f (c * w + d)) z =
        c * deriv (iteratedDeriv s f) (c * z + d) := by
      have h1 := deriv_comp_mul_left (f := fun u => iteratedDeriv s f (u + d)) c z
      rw [smul_eq_mul, deriv_comp_add_const] at h1
      exact h1
    rw [hchain]
    ring

private lemma deriv_quot_at_gauss (a b : ℤ) (l s : ℕ) :
    iteratedDeriv s (fun z => (E₁Fun z / E₀Fun z) ^ l) ((a : ℂ) + (b : ℂ) * Complex.I) =
      (cCoef l s : ℂ) * (2 * (ω₀ : ℂ)) ^ s := by
  set z₀ : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hnot : 2 * (ω₀ : ℂ) * z₀ + (ω₀ : ℂ) ∉ L₀.lattice := gauss_not_pole a b
  have hE0_ne : E₀Fun z₀ ≠ 0 := by
    have hlow := norm_E₀Fun_gauss_ge a b
    intro h0; rw [h0, norm_zero] at hlow; linarith
  have hE0_ev : ∀ᶠ w in 𝓝 z₀, E₀Fun w ≠ 0 :=
    differentiable_E₀Fun.continuous.continuousAt.eventually_ne hE0_ne
  have hev_quot : (fun z => (E₁Fun z / E₀Fun z) ^ l) =ᶠ[𝓝 z₀]
      fun z => (L₀.weierstrassP (2 * (ω₀ : ℂ) * z + (ω₀ : ℂ))) ^ l := by
    filter_upwards [(rawE₁_eq_of_notMem hnot).1, hE0_ev] with w hw1 hw0
    rw [hw1]
    unfold rawE₁
    rw [mul_div_cancel_left₀ _ hw0]
  rw [hev_quot.iteratedDeriv_eq s]
  rw [iteratedDeriv_comp_affine (f := fun u => (L₀.weierstrassP u) ^ l) (2 * (ω₀ : ℂ)) (ω₀ : ℂ) s z₀]
  have haeval_eq : (fun u => (L₀.weierstrassP u) ^ l) =
      fun u => MvPolynomial.aeval ![L₀.weierstrassP u, L₀.derivWeierstrassP u]
        (MvPolynomial.X (0 : Fin 2) ^ l : MvPolynomial (Fin 2) ℤ) := by
    ext u; simp
  rw [haeval_eq, iteratedDeriv_aeval_wp L₀ L₀_g2 (MvPolynomial.X (0 : Fin 2) ^ l) s hnot]
  set lat : L₀.lattice := ⟨2 * (ω₀ : ℂ) * z₀, gauss_shift_mem_lattice a b⟩
  have hwp_val : L₀.weierstrassP (2 * (ω₀ : ℂ) * z₀ + (ω₀ : ℂ)) = 1 := by
    have heq : 2 * (ω₀ : ℂ) * z₀ + (ω₀ : ℂ) = (ω₀ : ℂ) + (lat : ℂ) := by dsimp [lat]; ring
    rw [heq, L₀.weierstrassP_add_coe, L₀_wp_half]
  have hwp'_val : L₀.derivWeierstrassP (2 * (ω₀ : ℂ) * z₀ + (ω₀ : ℂ)) = 0 := by
    have heq : 2 * (ω₀ : ℂ) * z₀ + (ω₀ : ℂ) = (ω₀ : ℂ) + (lat : ℂ) := by dsimp [lat]; ring
    rw [heq, L₀.derivWeierstrassP_add_coe, L₀_wp'_half]
  rw [hwp_val, hwp'_val]
  have hcast_eval : MvPolynomial.aeval ![(1 : ℂ), (0 : ℂ)] ((dD0)^[s] (MvPolynomial.X 0 ^ l)) = (cCoef l s : ℂ) := by
    unfold cCoef
    have hgen : ∀ P : MvPolynomial (Fin 2) ℤ,
        MvPolynomial.aeval ![(1 : ℂ), (0 : ℂ)] P = ((MvPolynomial.eval (![(1 : ℤ), 0]) P : ℤ) : ℂ) := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Int.cast_mul, hp]
        fin_cases i <;> simp
    exact hgen _
  rw [hcast_eval, mul_comm]

theorem main_H1 :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  obtain ⟨C₁, hC₁, hE0b, hE1b⟩ := exists_E0_E1_growth
  refine ⟨ω₀_bounds.1, ω₀_bounds.2, E₀Fun, E₁Fun, cCoef, C₁, 25, hC₁, by norm_num,
    differentiable_E₀Fun, differentiable_E₁Fun, hE0b, hE1b, norm_E₀Fun_gauss_ge,
    deriv_quot_at_gauss, cCoef_1_0, cCoef_1_1, cCoef_1_2, cCoef_bound⟩

end LemniscaticTheta

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1.main_H1
