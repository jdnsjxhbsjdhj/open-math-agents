import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Holomorphic continuation of the symmetric-square L-series `L(s, Sym^2 Delta)` to `Re(s) > 12`.

Proof outline:
1. Using the Hecke operators `T_p` on the 1-dimensional space `S_12(SL(2, Z))`, we prove
   multiplicativity of `discCoeff` and the prime-power recurrence
   `discCoeff (p ^ (k + 2)) = discCoeff p * discCoeff (p ^ (k + 1)) - p ^ 11 * discCoeff (p ^ k)`.
2. At every prime `p`, the squares `u_k ^ 2 = discCoeff (p ^ k) ^ 2` satisfy the exact
   formal power series identity
   `(sum_{k >= 0} (if Even k then p ^ (11 * k) else 0) X ^ k) * (sum_{k >= 0} u_k ^ 2 X ^ k)
      = (1 - p ^ 11 X) ^ (-1) * symPow2LocalSeries p`,
   yielding the global Dirichlet convolution identity
   `sqZeta22Arith * tauSqArith = shift11ZetaArith * symPow2Arith`.
3. From Mathlib's `CuspFormClass.exists_bound CuspForm.discriminant` (`|Delta(x + i y)| <= C / y ^ 6`)
   and Bessel's inequality on `[0, 1]`, we deduce `sum_{n <= N} |tau(n)| ^ 2 <= K * N ^ 12`.
   Dyadic summation shows `abscissaOfAbsConv tauSqArith <= 12`, so `LSeries tauSqArith` is
   holomorphic on `Re(s) > 12`.
4. Setting `F(s) = riemannZeta (2 * s - 22) * LSeries tauSqArith s / riemannZeta (s - 11)`
   gives a holomorphic function on `Re(s) > 12` (using `riemannZeta_ne_zero_of_one_lt_re`)
   agreeing with `LSeries symPow2Arith` on a right half-plane.
-/

namespace OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

open Function Complex Filter Asymptotics ModularForm SlashInvariantForm MatrixGroups ArithmeticFunction
open UpperHalfPlane hiding I
open scoped Real Topology ModularForm Manifold ComplexConjugate

noncomputable def discCoeff (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n

noncomputable def satakeAlpha (p : ℕ) : ℂ :=
  let t : ℝ := (discCoeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩

noncomputable def satakeBeta (p : ℕ) : ℂ :=
  let t : ℝ := (discCoeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩

noncomputable def geomSeries (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => z ^ k

noncomputable def symPow2LocalSeries (p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range 3, geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (2 - i))

noncomputable def symPow2Coeff (n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (symPow2LocalSeries p).coeff (n.factorization p)

noncomputable def localSeriesArith (F : ℕ → PowerSeries ℂ) : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else ∏ p ∈ n.primeFactors, (F p).coeff (n.factorization p)
  map_zero' := by simp

/- Section 1: Reality and Satake root identities for `discCoeff`. -/

private lemma iteratedDeriv_reflection (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_conj_conj, ← iteratedDeriv_succ]

lemma discCoeff_im_zero (n : ℕ) : (discCoeff n).im = 0 := by
  let F : ℂ → ℂ := fun q => q * ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24
  have reflection : conj ∘ F ∘ conj = F := by
    funext z
    change conj (conj z * ∏' i : ℕ, (1 - conj z ^ (i + 1)) ^ 24) = _
    rw [map_mul, Complex.conj_conj]
    have h := Complex.conjCLE.toHomeomorph.isClosedEmbedding.map_tprod
      (L := .unconditional _) (g := (starRingEnd ℂ)) (fun i : ℕ => (1 - conj z ^ (i + 1)) ^ 24)
    simp [F, h]
  have hlocal : cuspFunction 1 ModularForm.discriminant =ᶠ[𝓝 0] F := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact ModularForm.discriminant_cuspFunction_eqOn hz
  have h := congrFun (iteratedDeriv_reflection F n) 0
  rw [reflection] at h
  have hreal : conj (iteratedDeriv n F 0) = iteratedDeriv n F 0 := by
    simpa using h.symm
  apply Complex.conj_eq_iff_im.mp
  dsimp [discCoeff]
  rw [qExpansion_coeff, hlocal.iteratedDeriv_eq n]
  simp [hreal]

lemma discCoeff_eq_re (n : ℕ) : discCoeff n = ((discCoeff n).re : ℂ) :=
  Complex.ext rfl (by simp [discCoeff_im_zero n])

lemma satake_add (p : ℕ) : satakeAlpha p + satakeBeta p = discCoeff p := by
  set t : ℝ := (discCoeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  rw [discCoeff_eq_re p]
  by_cases h : 4 * P ≤ t ^ 2
  · dsimp [satakeAlpha, satakeBeta]
    rw [if_pos h, if_pos h, ← Complex.ofReal_add]
    congr 1
    ring
  · dsimp [satakeAlpha, satakeBeta]
    rw [if_neg h, if_neg h]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re]; ring
    · simp only [Complex.add_im, Complex.ofReal_im]; ring

lemma satake_mul (p : ℕ) : satakeAlpha p * satakeBeta p = (p : ℂ) ^ 11 := by
  set t : ℝ := (discCoeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  have hPC : ((P : ℝ) : ℂ) = (p : ℂ) ^ 11 := by dsimp [P]; push_cast; rfl
  by_cases h : 4 * P ≤ t ^ 2
  · dsimp [satakeAlpha, satakeBeta]
    rw [if_pos h, if_pos h, ← Complex.ofReal_mul, ← hPC]
    congr 1
    have hsq : Real.sqrt (t ^ 2 - 4 * P) ^ 2 = t ^ 2 - 4 * P := Real.sq_sqrt (by linarith)
    nlinarith
  · dsimp [satakeAlpha, satakeBeta]
    rw [if_neg h, if_neg h, ← hPC]
    have hlt : t ^ 2 < 4 * P := not_le.mp h
    have hsq : Real.sqrt (4 * P - t ^ 2) ^ 2 = 4 * P - t ^ 2 := Real.sq_sqrt (by linarith)
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.ofReal_im]
      ring

/- Section 2: Hecke operators `T_p` on `Delta` -> multiplicativity and prime-power recurrence. -/

private noncomputable def gInf (p : ℕ) (hp : (p : ℝ) ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by simp [hp])

private noncomputable def gFin (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)] (by simp [hp])

private lemma gInf_det (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp).det.val = (p : ℝ) := by simp [gInf]
private lemma gFin_det (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j).det.val = (p : ℝ) := by simp [gFin]
private lemma gInf_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp) 1 0 = 0 := by simp [gInf]
private lemma gFin_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j) 1 0 = 0 := by simp [gFin]

private lemma delta_slash_SL (γ : SL(2, ℤ)) :
    (ModularForm.discriminant ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ)) = ModularForm.discriminant :=
  CuspForm.discriminant.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩

private noncomputable def TpDeltaFun (p : ℕ) (hp : (p : ℝ) ≠ 0) : ℍ → ℂ :=
  (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) +
    ∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)

private lemma sl_mat_val (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := rfl

private def Tpow (p : ℕ) : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp⟩

private lemma gInf_mul_T (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) =
      (Tpow p : GL (Fin 2) ℝ) * gInf p hp := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gInf, Tpow, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gFin_mul_T_succ (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) :
    gFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) = gFin p hp (j + 1) := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j'
  fin_cases i <;> fin_cases j' <;>
    simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma gFin_mul_T_wrap (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
    gFin p hp (p - 1) * (ModularGroup.T : GL (Fin 2) ℝ) =
      (ModularGroup.T : GL (Fin 2) ℝ) * gFin p hp 0 := by
  have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    rw [Nat.cast_sub hp_pos, Nat.cast_one]; ring
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

private lemma TpDeltaFun_T_invariant (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
    (TpDeltaFun p hp ∣[(12 : ℤ)] ModularGroup.T) = TpDeltaFun p hp := by
  rw [SL_slash, TpDeltaFun, SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [← SlashAction.slash_mul, gInf_mul_T p hp, SlashAction.slash_mul, delta_slash_SL]
  · have hterm : ∀ j ∈ Finset.range p,
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j) ∣[(12 : ℤ)]
          (ModularGroup.T : GL (Fin 2) ℝ) =
        ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp ((j + 1) % p) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← SlashAction.slash_mul]
      by_cases hlt : j + 1 < p
      · rw [Nat.mod_eq_of_lt hlt, gFin_mul_T_succ]
      · have hjeq : j = p - 1 := by omega
        have hmod : (j + 1) % p = 0 := by rw [hjeq, Nat.sub_add_cancel hp_pos, Nat.mod_self]
        rw [hmod, hjeq, gFin_mul_T_wrap p hp_pos hp, SlashAction.slash_mul, delta_slash_SL]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => (j + 1) % p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      by_cases ha' : a + 1 < p <;> by_cases hb' : b + 1 < p
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab; omega
      · have hbe : b + 1 = p := by omega
        rw [Nat.mod_eq_of_lt ha', hbe, Nat.mod_self] at hab; omega
      · have hae : a + 1 = p := by omega
        rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hab; omega
      · omega
    · intro y hy
      rw [Finset.mem_range] at hy
      by_cases hy0 : y = 0
      · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hp_pos, Nat.mod_self, hy0]
      · refine ⟨y - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hy]

private lemma gInf_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gInf p hp * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * gFin p hp 0 := by
  apply Units.ext; simp only [Units.val_mul, sl_mat_val]; ext i j
  fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gFin_zero_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gFin p hp 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * gInf p hp := by
  apply Units.ext; simp only [Units.val_mul, sl_mat_val]; ext i j
  fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

private def invNeg (p j : ℕ) : ℕ := ((-(j : ZMod p))⁻¹).val

private lemma invNeg_mem_Ico {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    invNeg p j ∈ Finset.Ico 1 p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj ⊢
  have hne : (j : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinv_ne : (-(j : ZMod p))⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hne)
  have hval_ne : invNeg p j ≠ 0 := by
    intro h0
    apply hinv_ne
    rw [← ZMod.natCast_zmod_val (-(j : ZMod p))⁻¹]
    change ((invNeg p j : ℕ) : ZMod p) = 0
    rw [h0, Nat.cast_zero]
  exact ⟨by omega, ZMod.val_lt _⟩

private lemma invNeg_invNeg {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    invNeg p (invNeg p j) = j := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj
  dsimp [invNeg]
  rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt hj.2]

private lemma dvd_mul_invNeg_add_one {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    p ∣ j * invNeg p j + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj
  have hne : (j : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [← ZMod.natCast_eq_zero_iff]; push_cast; dsimp [invNeg]
  rw [ZMod.natCast_zmod_val, inv_neg, mul_neg, mul_inv_cancel₀ hne]; ring

private lemma gFin_mul_S_nonzero {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0)
    {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    ∃ γ : SL(2, ℤ),
      gFin p hpR j * (ModularGroup.S : GL (Fin 2) ℝ) =
        (γ : GL (Fin 2) ℝ) * gFin p hpR (invNeg p j) := by
  obtain ⟨q, hq⟩ := dvd_mul_invNeg_add_one hp hj
  have hdet : (j : ℤ) * (-(invNeg p j : ℤ)) - (-(q : ℤ)) * (p : ℤ) = 1 := by
    have hqZ : (j : ℤ) * (invNeg p j : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  let γ : SL(2, ℤ) := ⟨!![(j : ℤ), -(q : ℤ); (p : ℤ), -(invNeg p j : ℤ)], by
    simpa [Matrix.det_fin_two] using hdet⟩
  refine ⟨γ, ?_⟩
  have hqR : (j : ℝ) * (invNeg p j : ℝ) + -(q : ℝ) * (p : ℝ) = -1 := by
    have hqR' : (j : ℝ) * (invNeg p j : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    linarith
  apply Units.ext; simp only [Units.val_mul, sl_mat_val]; ext a b
  fin_cases a <;> fin_cases b <;>
    simp [gFin, γ, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  · linarith
  · ring

private lemma range_eq_insert_Ico {p : ℕ} (hp_pos : 0 < p) :
    Finset.range p = insert 0 (Finset.Ico 1 p) := by
  ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega

private lemma TpDeltaFun_S_invariant {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
    (TpDeltaFun p hpR ∣[(12 : ℤ)] ModularGroup.S) = TpDeltaFun p hpR := by
  have hp_pos : 0 < p := hp.pos
  have hsplit : TpDeltaFun p hpR =
      ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) +
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR 0)) +
      ∑ j ∈ Finset.Ico 1 p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) := by
    dsimp [TpDeltaFun]
    rw [range_eq_insert_Ico hp_pos, Finset.sum_insert (by simp), add_assoc]
  rw [hsplit, SL_slash, SlashAction.add_slash, SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
      gInf_mul_S p hpR, gFin_zero_mul_S p hpR,
      SlashAction.slash_mul, SlashAction.slash_mul, delta_slash_SL, add_comm]
  · have hterm : ∀ j ∈ Finset.Ico 1 p,
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) ∣[(12 : ℤ)]
          (ModularGroup.S : GL (Fin 2) ℝ) =
        ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR (invNeg p j) := by
      intro j hj
      obtain ⟨γ, hγ⟩ := gFin_mul_S_nonzero hp hpR hj
      rw [← SlashAction.slash_mul, hγ, SlashAction.slash_mul, delta_slash_SL]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => invNeg p j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj; exact invNeg_mem_Ico hp hj
    · intro a ha b hb hab
      have := congrArg (invNeg p) hab
      rwa [invNeg_invNeg hp ha, invNeg_invNeg hp hb] at this
    · intro y hy; exact ⟨invNeg p y, invNeg_mem_Ico hp hy, invNeg_invNeg hp hy⟩

private lemma TpDeltaFun_holo (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (TpDeltaFun p hp) := by
  dsimp [TpDeltaFun]
  have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
    CuspForm.discriminant.holo'.slash 12 (gInf p hp)
  have h2 : ∀ s : Finset ℕ,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ => (0 : ℂ))
      exact mdifferentiable_const
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (CuspForm.discriminant.holo'.slash 12 (gFin p hp a)).add ih
  exact h1.add (h2 (Finset.range p))

private lemma TpDeltaFun_isZeroAtImInfty (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    IsZeroAtImInfty (TpDeltaFun p hp) := by
  dsimp [TpDeltaFun]
  have h1 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
    ModularForm.discriminant_isZeroAtImInfty.slash 12 (gInf_one_zero p hp)
  have h2 : ∀ s : Finset ℕ,
      IsZeroAtImInfty (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
    intro s
    induction s using Finset.induction with
    | empty => rw [Finset.sum_empty]; exact tendsto_const_nhds
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have ha0 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp a) :=
        ModularForm.discriminant_isZeroAtImInfty.slash 12 (gFin_one_zero p hp a)
      simpa [IsZeroAtImInfty, ZeroAtFilter] using ha0.add ih
  simpa [IsZeroAtImInfty, ZeroAtFilter] using h1.add (h2 (Finset.range p))

private noncomputable def TpDelta {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) : CuspForm 𝒮ℒ 12 where
  toFun := TpDeltaFun p hpR
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
      (TpDeltaFun_T_invariant p hp.pos hpR) A
  holo' := TpDeltaFun_holo p hpR
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
      (TpDeltaFun_T_invariant p hp.pos hpR)]
    exact TpDeltaFun_isZeroAtImInfty p hpR

private lemma TpDelta_eq_smul {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
    ∃ c : ℂ, TpDelta hp hpR = c • CuspForm.discriminant := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
    (CuspForm.discriminantEquiv (TpDelta hp hpR))
  refine ⟨c, ?_⟩
  ext z
  have hz : (CuspForm.discriminantEquiv (TpDelta hp hpR)) z = c := congrFun hc z
  rw [CuspForm.discriminantEquiv_apply, div_eq_iff (ModularForm.discriminant_ne_zero z)] at hz
  simpa [mul_comm] using hz

private lemma gInf_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ =
      (p : ℂ) ^ 11 * ModularForm.discriminant (gInf p hpR • τ) := by
  have hdet : 0 < (gInf p hpR).det.val := by rw [gInf_det]; exact Nat.cast_pos.mpr hp_pos
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    gInf_det, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
  have hdenom : UpperHalfPlane.denom (gInf p hpR) τ = 1 := by simp [UpperHalfPlane.denom, gInf]
  rw [hdenom]; norm_num; ring

private lemma gFin_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ =
      (p : ℂ)⁻¹ * ModularForm.discriminant (gFin p hpR j • τ) := by
  have hdet : 0 < (gFin p hpR j).det.val := by rw [gFin_det]; exact Nat.cast_pos.mpr hp_pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    gFin_det, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
  have hdenom : UpperHalfPlane.denom (gFin p hpR j) τ = (p : ℂ) := by simp [UpperHalfPlane.denom, gFin]
  rw [hdenom]
  have h11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ (11 : ℕ) := by norm_num
  have h12 : (p : ℂ) ^ (-(12 : ℤ)) = ((p : ℂ) ^ (12 : ℕ))⁻¹ := by norm_num
  rw [h11, h12]; field_simp [hpC]

private lemma qParam_gInf {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) = Periodic.qParam 1 τ ^ p := by
  have hdet : 0 < (gInf p hpR).det.val := by rw [gInf_det]; exact Nat.cast_pos.mpr hp_pos
  have hcoe : (↑(gInf p hpR • τ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, gInf]
  rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul]
  congr 1; simp; ring

private lemma qParam_gFin {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
    Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) =
      Complex.exp (2 * π * I / (p : ℂ)) ^ j * Periodic.qParam (p : ℝ) τ := by
  have hdet : 0 < (gFin p hpR j).det.val := by rw [gFin_det]; exact Nat.cast_pos.mpr hp_pos
  have hcoe : (↑(gFin p hpR j • τ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (p : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, gFin]
  rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1; simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]; ring

private lemma qParam_pow_p {p : ℕ} (hp_pos : 0 < p) (τ : ℍ) :
    Periodic.qParam (p : ℝ) τ ^ p = Periodic.qParam 1 τ := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1; simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]; field_simp [hpC]

private lemma root_of_unity_sum {p : ℕ} (hp_pos : 0 < p) (n : ℕ) :
    (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j =
      if p ∣ n then 1 else 0 := by
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  have hζp : (ζ ^ n) ^ p = 1 := by
    dsimp [ζ]; rw [← pow_mul, ← Complex.exp_nat_mul]
    have hexp : ((n * p : ℕ) : ℂ) * (2 * ↑π * I / (p : ℂ)) = (n : ℂ) * (2 * ↑π * I) := by
      push_cast; field_simp [hpC]
    rw [hexp, Complex.exp_eq_one_iff]; exact ⟨(n : ℤ), by push_cast; rfl⟩
  by_cases hdvd : p ∣ n
  · rw [if_pos hdvd]
    obtain ⟨k, rfl⟩ := hdvd
    have hζn : ζ ^ (p * k) = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have hexp : ((p * k : ℕ) : ℂ) * (2 * ↑π * I / (p : ℂ)) = (k : ℂ) * (2 * ↑π * I) := by
        push_cast; field_simp [hpC]
      rw [hexp, Complex.exp_eq_one_iff]; exact ⟨(k : ℤ), by push_cast; rfl⟩
    simp [hζn, hpC]
  · rw [if_neg hdvd]
    have hne : ζ ^ n ≠ 1 := by
      intro h1; dsimp [ζ] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 : ℂ) * ↑π * I ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ h2pi
        calc (n : ℂ) / (p : ℂ) * (2 * ↑π * I) = (n : ℂ) * (2 * ↑π * I / (p : ℂ)) := by ring
          _ = (k : ℂ) * (2 * ↑π * I) := hk
      have hmulC : (n : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hrat
      have hmulZ : (n : ℤ) = k * (p : ℤ) := by
        have : ((n : ℤ) : ℂ) = ((k * (p : ℤ) : ℤ) : ℂ) := by push_cast; exact hmulC
        exact Int.cast_injective this
      exact hdvd (Int.ofNat_dvd.mp ⟨k, by linarith⟩)
    rw [geom_sum_eq hne, hζp, sub_self, zero_div, mul_zero]

private lemma TpDelta_hasSum {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    HasSum
      (fun k : ℕ =>
        ((if p ∣ k then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (k / p)
          else 0) + (qExpansion 1 ModularForm.discriminant).coeff (p * k)) •
          Periodic.qParam 1 τ ^ k)
      (TpDelta hp hpR τ) := by
  set a : ℕ → ℂ := fun n => (qExpansion 1 ModularForm.discriminant).coeff n
  have hΔ : ∀ z : ℍ, HasSum (fun n : ℕ => a n * Periodic.qParam 1 z ^ n)
      (ModularForm.discriminant z) :=
    fun z => ModularForm.hasSum_qExpansion one_pos one_mem_strictPeriods_SL (f := CuspForm.discriminant) z
  have h1 : HasSum
      (fun k : ℕ =>
        (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k)
      ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ) := by
    have hinf := (hΔ (gInf p hpR • τ)).mul_left ((p : ℂ) ^ 11)
    rw [← gInf_slash_apply hp.pos hpR τ] at hinf
    have hinj : Function.Injective (fun n : ℕ => p * n) := mul_right_injective₀ hp.ne_zero
    rw [← hinj.hasSum_iff]
    · have hcomp : ((fun k : ℕ =>
          (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k) ∘
          (fun n : ℕ => p * n)) =
          (fun n : ℕ => (p : ℂ) ^ 11 * (a n * Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) ^ n)) := by
        funext n
        simp only [Function.comp_apply, if_pos (dvd_mul_right p n), Nat.mul_div_right n hp.pos,
          qParam_gInf hp.pos hpR τ, pow_mul]
        ring
      rw [hcomp]; exact hinf
    · intro x hx
      have hndvd : ¬ p ∣ x := fun ⟨k, hk⟩ => hx ⟨k, hk.symm⟩
      simp [hndvd]
  have h2 : HasSum
      (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k)
      (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
    have hfin : ∀ j ∈ Finset.range p,
        HasSum
          (fun n : ℕ =>
            ((p : ℂ)⁻¹ * (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j) *
              (a n * Periodic.qParam (p : ℝ) τ ^ n))
          ((ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
      intro j _
      have hj := (hΔ (gFin p hpR j • τ)).mul_left ((p : ℂ)⁻¹)
      rw [← gFin_slash_apply hp.pos hpR j τ] at hj
      have heq :
          (fun n : ℕ =>
            ((p : ℂ)⁻¹ * (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j) *
              (a n * Periodic.qParam (p : ℝ) τ ^ n)) =
          (fun n : ℕ => (p : ℂ)⁻¹ * (a n * Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) ^ n)) := by
        funext n
        rw [qParam_gFin hp.pos hpR j τ, mul_pow, ← pow_mul, ← pow_mul, mul_comm n j]; ring
      rw [heq]; exact hj
    have hsum := hasSum_sum hfin
    have hsum' : HasSum
        (fun n : ℕ => (if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0))
        (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
      convert hsum using 1
      ext n
      rw [← Finset.sum_mul, ← Finset.mul_sum, root_of_unity_sum hp.pos n]
      split_ifs <;> simp
    have hinj : Function.Injective (fun k : ℕ => p * k) := mul_right_injective₀ hp.ne_zero
    rw [← hinj.hasSum_iff] at hsum'
    · have hcomp : ((fun n : ℕ => if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0) ∘
          (fun k : ℕ => p * k)) =
          (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k) := by
        funext k
        simp only [Function.comp_apply, if_pos (dvd_mul_right p k), pow_mul, qParam_pow_p hp.pos τ]
      rw [← hcomp]; exact hsum'
    · intro x hx
      have hndvd : ¬ p ∣ x := fun ⟨k, hk⟩ => hx ⟨k, hk.symm⟩
      simp [hndvd]
  have hadd := h1.add h2
  convert hadd using 1
  · funext k; dsimp [a]; simp only [add_mul]
  · change (TpDeltaFun p hpR) τ = _; simp [TpDeltaFun]

lemma hecke_coeff_identity {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (if p ∣ k then (p : ℂ) ^ 11 * discCoeff (k / p) else 0) + discCoeff (p * k) =
      discCoeff p * discCoeff k := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨c, hc⟩ := TpDelta_eq_smul hp hpR
  have hcoeff : ∀ n : ℕ,
      (if p ∣ n then (p : ℂ) ^ 11 * discCoeff (n / p) else 0) + discCoeff (p * n) =
      c * discCoeff n := by
    intro n
    have h1 := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := TpDelta hp hpR) (TpDelta_hasSum hp hpR) n
    rw [hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at h1
    simpa [discCoeff, PowerSeries.coeff_smul, smul_eq_mul, CuspForm.coe_discriminant] using h1
  have hc_eq : c = discCoeff p := by
    have h1 := hcoeff 1
    rw [if_neg hp.not_dvd_one, zero_add, mul_one] at h1
    have h1' : discCoeff 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
    rw [h1', mul_one] at h1
    exact h1.symm
  rw [← hc_eq]
  exact hcoeff k

lemma hecke_recurrence {p : ℕ} (hp : p.Prime) (m : ℕ) :
    discCoeff (p ^ (m + 2)) =
      discCoeff p * discCoeff (p ^ (m + 1)) - (p : ℂ) ^ 11 * discCoeff (p ^ m) := by
  have hpow := hecke_coeff_identity hp (p ^ (m + 1))
  have hdvd : p ∣ p ^ (m + 1) := dvd_pow_self p (Nat.succ_ne_zero m)
  have hdiv : p ^ (m + 1) / p = p ^ m := by rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hmul : p * p ^ (m + 1) = p ^ (m + 2) := by rw [← pow_succ']
  rw [if_pos hdvd, hdiv, hmul] at hpow
  linear_combination hpow

lemma discCoeff_prime_pow_mul {p : ℕ} (hp : p.Prime) (m k : ℕ) (hndvd : ¬ p ∣ k) :
    discCoeff (p ^ m * k) = discCoeff (p ^ m) * discCoeff k := by
  have hpair : ∀ m : ℕ,
      discCoeff (p ^ m * k) = discCoeff (p ^ m) * discCoeff k ∧
      discCoeff (p ^ (m + 1) * k) = discCoeff (p ^ (m + 1)) * discCoeff k := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [discCoeff, ModularForm.discriminant_qExpansion_coeff_one]
      · simp only [zero_add, pow_one]
        have h1 := hecke_coeff_identity hp k
        rw [if_neg hndvd, zero_add] at h1
        exact h1
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have h1 := hecke_coeff_identity hp (p ^ (m + 1) * k)
      have hdvd : p ∣ p ^ (m + 1) * k := dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero m)) k
      have hdiv : (p ^ (m + 1) * k) / p = p ^ m * k := by
        rw [show p ^ (m + 1) * k = (p ^ m * k) * p by ring, Nat.mul_div_cancel _ hp.pos]
      have hmul : p * (p ^ (m + 1) * k) = p ^ (m + 2) * k := by ring
      rw [if_pos hdvd, hdiv, hmul, ih.1, ih.2] at h1
      have hrec := hecke_recurrence hp m
      linear_combination h1 - discCoeff k * hrec
  exact (hpair m).1

lemma discCoeff_mul_coprime :
    ∀ m n : ℕ, Nat.Coprime m n → discCoeff (m * n) = discCoeff m * discCoeff n := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hcop
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : discCoeff 0 = 0 := by
        simpa [discCoeff, CuspForm.coe_discriminant] using
          CuspFormClass.qExpansion_coeff_zero (f := CuspForm.discriminant)
            (h := 1) one_pos one_mem_strictPeriods_SL
      simp [h0]
    · by_cases hm1 : m = 1
      · subst hm1
        simp [discCoeff, ModularForm.discriminant_qExpansion_coeff_one]
      · obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hm1
        set e : ℕ := m.factorization p
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hm0 hdvd
        have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
        obtain ⟨m', hm'⟩ := hpe_dvd
        have hm'_ndvd : ¬ p ∣ m' := by
          intro hpm'
          have hpow : p ^ (e + 1) ∣ m := by
            obtain ⟨q, rfl⟩ := hpm'
            refine ⟨q, ?_⟩
            rw [hm']; ring
          have hle := (hp.pow_dvd_iff_le_factorization hm0).mp hpow
          omega
        have hm'_lt : m' < m := by
          have hpe_gt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt he_pos)
          have hm'_pos : 0 < m' := by
            rcases Nat.eq_zero_or_pos m' with rfl | hpos
            · simp at hm'; exact absurd hm' hm0
            · exact hpos
          calc m' = 1 * m' := (one_mul m').symm
            _ < p ^ e * m' := Nat.mul_lt_mul_of_pos_right hpe_gt hm'_pos
            _ = m := hm'.symm
        have hp_ndvd_n : ¬ p ∣ n := by
          intro hpn
          have : p ∣ Nat.gcd m n := Nat.dvd_gcd hdvd hpn
          rw [hcop.gcd_eq_one] at this
          exact hp.not_dvd_one this
        have hndvd_mn : ¬ p ∣ m' * n := by
          intro hpmn
          rcases hp.dvd_mul.mp hpmn with h1 | h2
          · exact hm'_ndvd h1
          · exact hp_ndvd_n h2
        have hcop' : Nat.Coprime m' n := by
          have : m' ∣ m := ⟨p ^ e, by rw [hm', mul_comm]⟩
          exact hcop.coprime_dvd_left this
        calc discCoeff (m * n)
            = discCoeff (p ^ e * (m' * n)) := by rw [hm', mul_assoc]
          _ = discCoeff (p ^ e) * discCoeff (m' * n) := discCoeff_prime_pow_mul hp e (m' * n) hndvd_mn
          _ = discCoeff (p ^ e) * (discCoeff m' * discCoeff n) := by rw [ih m' hm'_lt n hcop']
          _ = (discCoeff (p ^ e) * discCoeff m') * discCoeff n := by ring
          _ = discCoeff (p ^ e * m') * discCoeff n := by rw [discCoeff_prime_pow_mul hp e m' hm'_ndvd]
          _ = discCoeff m * discCoeff n := by rw [← hm']

/- Section 3: Exact local power-series identity and global Dirichlet convolution identity. -/

private lemma coeff_X_mul_succ (f : PowerSeries ℂ) (k : ℕ) :
    (PowerSeries.X * f).coeff (k + 1) = f.coeff k := by
  have h := PowerSeries.coeff_X_pow_mul' (n := 1) f (k + 1)
  simpa using h

private lemma one_sub_mul_geomSeries (z : ℂ) :
    (1 - PowerSeries.C z * PowerSeries.X) * geomSeries z = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rcases k with _ | k
  · simp [geomSeries]
  · rw [coeff_X_mul_succ]
    simp [geomSeries, pow_succ']

private noncomputable def sqGeomSeries (P : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => if Even k then P ^ k else 0

private lemma one_sub_sq_mul_sqGeomSeries (P : ℂ) :
    (1 - PowerSeries.C (P ^ 2) * PowerSeries.X ^ 2) * sqGeomSeries P = 1 := by
  ext k
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  rcases k with _ | _ | k
  · simp [sqGeomSeries, PowerSeries.coeff_X_pow_mul']
  · simp [sqGeomSeries, PowerSeries.coeff_X_pow_mul']
  · rw [PowerSeries.coeff_X_pow_mul']
    have hge : 2 ≤ k + 2 := by omega
    rw [if_pos hge]
    simp only [show k + 1 + 1 - 2 = k by omega, sqGeomSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, Nat.succ_ne_zero, if_false]
    have hev : Even (k + 2) ↔ Even k := by
      rw [Nat.even_add]; simp
    by_cases hk : Even k
    · rw [if_pos (hev.mpr hk), if_pos hk]
      ring
    · rw [if_neg (mt hev.mp hk), if_neg hk]
      ring

private lemma sqGeomSeries_mul_one_add (P : ℂ) :
    sqGeomSeries P * (1 + PowerSeries.C P * PowerSeries.X) = geomSeries P := by
  have hdiff : (1 - PowerSeries.C P * PowerSeries.X) *
      (1 + PowerSeries.C P * PowerSeries.X) =
      1 - PowerSeries.C (P ^ 2) * PowerSeries.X ^ 2 := by
    rw [map_pow]
    ring
  have h1 : (1 - PowerSeries.C P * PowerSeries.X) *
      (sqGeomSeries P * (1 + PowerSeries.C P * PowerSeries.X)) = 1 := by
    calc (1 - PowerSeries.C P * PowerSeries.X) *
          (sqGeomSeries P * (1 + PowerSeries.C P * PowerSeries.X))
        = ((1 - PowerSeries.C P * PowerSeries.X) * (1 + PowerSeries.C P * PowerSeries.X)) *
          sqGeomSeries P := by ring
      _ = (1 - PowerSeries.C (P ^ 2) * PowerSeries.X ^ 2) * sqGeomSeries P := by rw [hdiff]
      _ = 1 := one_sub_sq_mul_sqGeomSeries P
  calc sqGeomSeries P * (1 + PowerSeries.C P * PowerSeries.X)
      = 1 * (sqGeomSeries P * (1 + PowerSeries.C P * PowerSeries.X)) := (one_mul _).symm
    _ = (geomSeries P * (1 - PowerSeries.C P * PowerSeries.X)) *
          (sqGeomSeries P * (1 + PowerSeries.C P * PowerSeries.X)) := by
          rw [mul_comm (geomSeries P), one_sub_mul_geomSeries P]
    _ = geomSeries P * ((1 - PowerSeries.C P * PowerSeries.X) *
          (sqGeomSeries P * (1 + PowerSeries.C P * PowerSeries.X))) := by ring
    _ = geomSeries P * 1 := by rw [h1]
    _ = geomSeries P := mul_one _

private lemma symPow2_local_factor_identity {p : ℕ} (hp : p.Prime) :
    sqGeomSeries ((p : ℂ) ^ 11) * PowerSeries.mk (fun k => discCoeff (p ^ k) ^ 2) =
      geomSeries ((p : ℂ) ^ 11) * symPow2LocalSeries p := by
  set α : ℂ := satakeAlpha p
  set β : ℂ := satakeBeta p
  set t : ℂ := discCoeff p
  set P : ℂ := (p : ℂ) ^ 11
  set u : ℕ → ℂ := fun k => discCoeff (p ^ k)
  have hαβ_add : α + β = t := satake_add p
  have hαβ_mul : α * β = P := satake_mul p
  have hu0 : u 0 = 1 := by simp [u, discCoeff, ModularForm.discriminant_qExpansion_coeff_one]
  have hu1 : u 1 = t := by simp [u, t]
  have hurec : ∀ k : ℕ, u (k + 2) = t * u (k + 1) - P * u k := hecke_recurrence hp
  set U : PowerSeries ℂ := PowerSeries.mk fun k => u k ^ 2
  set D : PowerSeries ℂ :=
    (1 - PowerSeries.C (α ^ 2) * PowerSeries.X) *
    (1 - PowerSeries.C (α * β) * PowerSeries.X) *
    (1 - PowerSeries.C (β ^ 2) * PowerSeries.X)
  have hS2 : symPow2LocalSeries p =
      geomSeries (β ^ 2) * geomSeries (α * β) * geomSeries (α ^ 2) := by
    dsimp [symPow2LocalSeries]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
    simp [α, β]
  have hDS2 : D * symPow2LocalSeries p = 1 := by
    rw [hS2]
    dsimp [D]
    calc ((1 - PowerSeries.C (α ^ 2) * PowerSeries.X) *
          (1 - PowerSeries.C (α * β) * PowerSeries.X) *
          (1 - PowerSeries.C (β ^ 2) * PowerSeries.X)) *
          (geomSeries (β ^ 2) * geomSeries (α * β) * geomSeries (α ^ 2))
        = ((1 - PowerSeries.C (α ^ 2) * PowerSeries.X) * geomSeries (α ^ 2)) *
          ((1 - PowerSeries.C (α * β) * PowerSeries.X) * geomSeries (α * β)) *
          ((1 - PowerSeries.C (β ^ 2) * PowerSeries.X) * geomSeries (β ^ 2)) := by ring
      _ = 1 * 1 * 1 := by
          rw [one_sub_mul_geomSeries, one_sub_mul_geomSeries, one_sub_mul_geomSeries]
      _ = 1 := by ring
  have hD_expand : D =
      1 - PowerSeries.C (t ^ 2 - P) * PowerSeries.X +
      PowerSeries.C (P * (t ^ 2 - P)) * PowerSeries.X ^ 2 -
      PowerSeries.C (P ^ 3) * PowerSeries.X ^ 3 := by
    have hc1 : α ^ 2 + α * β + β ^ 2 = t ^ 2 - P := by
      linear_combination (α + β + t) * hαβ_add - hαβ_mul
    have hc2 : α ^ 2 * (α * β) + α ^ 2 * β ^ 2 + α * β * β ^ 2 = P * (t ^ 2 - P) := by
      have htmp : α ^ 2 * (α * β) + α ^ 2 * β ^ 2 + α * β * β ^ 2 =
          (α * β) * (α ^ 2 + α * β + β ^ 2) := by ring
      rw [htmp, hc1, hαβ_mul]
    have hc3 : α ^ 2 * (α * β) * β ^ 2 = P ^ 3 := by
      have htmp : α ^ 2 * (α * β) * β ^ 2 = (α * β) ^ 3 := by ring
      rw [htmp, hαβ_mul]
    dsimp [D]
    rw [← hc2, ← hc1, ← hc3]
    simp only [map_add, map_mul, map_pow]
    ring
  have hDU : D * U = 1 + PowerSeries.C P * PowerSeries.X := by
    rw [hD_expand]
    ext k
    rw [sub_mul, add_mul, sub_mul, one_mul, map_sub, map_add, map_sub,
      mul_assoc, mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      map_add, PowerSeries.coeff_C_mul]
    rcases k with _ | _ | _ | k
    · simp [U, hu0]
    · simp only [PowerSeries.coeff_one, Nat.one_ne_zero, if_false, zero_add,
        PowerSeries.coeff_X, coeff_X_mul_succ, PowerSeries.coeff_X_pow_mul']
      simp [U, hu0, hu1]
    · simp only [PowerSeries.coeff_one, show (2 : ℕ) ≠ 0 by decide, if_false, zero_add,
        PowerSeries.coeff_X, show (2 : ℕ) ≠ 1 by decide, mul_zero,
        coeff_X_mul_succ, PowerSeries.coeff_X_pow_mul']
      have hu2 : u 2 = t ^ 2 - P := by
        have := hurec 0
        rw [hu1, hu0] at this
        linear_combination this
      simp only [show (2 : ℕ) ≤ 2 by decide, if_pos, Nat.sub_self,
        show ¬ ((3 : ℕ) ≤ 2) by decide, if_false, mul_zero, sub_zero, U, PowerSeries.coeff_mk,
        hu2, hu1, hu0]
      ring
    · simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, zero_add,
        PowerSeries.coeff_X, show k + 3 ≠ 1 by omega, mul_zero,
        coeff_X_mul_succ, PowerSeries.coeff_X_pow_mul',
        show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega, if_pos]
      simp only [show k + 3 - 2 = k + 1 by omega, show k + 3 - 3 = k by omega,
        U, PowerSeries.coeff_mk]
      have h1 : u (k + 3) = t * u (k + 2) - P * u (k + 1) := hurec (k + 1)
      have h2 : u (k + 2) = t * u (k + 1) - P * u k := hurec k
      linear_combination (u (k + 3) + t * u (k + 2) - P * u (k + 1)) * h1 +
        P * (u (k + 2) - t * u (k + 1) - P * u k) * h2
  calc sqGeomSeries P * U
      = sqGeomSeries P * (1 * U) := by rw [one_mul]
    _ = sqGeomSeries P * ((symPow2LocalSeries p * D) * U) := by rw [mul_comm (symPow2LocalSeries p), hDS2]
    _ = (sqGeomSeries P * (D * U)) * symPow2LocalSeries p := by ring
    _ = (sqGeomSeries P * (1 + PowerSeries.C P * PowerSeries.X)) * symPow2LocalSeries p := by rw [hDU]
    _ = geomSeries P * symPow2LocalSeries p := by rw [sqGeomSeries_mul_one_add P]

private lemma localSeriesArith_apply_ne_zero (F : ℕ → PowerSeries ℂ) {n : ℕ} (hn : n ≠ 0) :
    localSeriesArith F n = ∏ p ∈ n.primeFactors, (F p).coeff (n.factorization p) := by
  simp [localSeriesArith, hn]

private lemma localSeriesArith_apply_prime_pow (F : ℕ → PowerSeries ℂ)
    (hF0 : ∀ p, (F p).coeff 0 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    localSeriesArith F (p ^ k) = (F p).coeff k := by
  rw [localSeriesArith_apply_ne_zero F (pow_ne_zero k hp.ne_zero)]
  rcases k with _ | k
  · simp [hF0 p]
  · rw [Nat.primeFactors_pow p (Nat.succ_ne_zero k), hp.primeFactors, Finset.prod_singleton,
      Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]

private lemma localSeriesArith_isMultiplicative (F : ℕ → PowerSeries ℂ) :
    (localSeriesArith F).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [localSeriesArith], fun {m n} hm hn hcop => ?_⟩
  rw [localSeriesArith_apply_ne_zero F (mul_ne_zero hm hn),
    localSeriesArith_apply_ne_zero F hm, localSeriesArith_apply_ne_zero F hn,
    Nat.primeFactors_mul hm hn, Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, h0, add_zero]
  · refine Finset.prod_congr rfl fun p hp => ?_
    have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    rw [Nat.factorization_mul hm hn, Finsupp.add_apply, h0, zero_add]

private lemma localSeriesArith_mul (A B : ℕ → PowerSeries ℂ)
    (hA0 : ∀ p, (A p).coeff 0 = 1) (hB0 : ∀ p, (B p).coeff 0 = 1) :
    localSeriesArith A * localSeriesArith B = localSeriesArith (fun p => A p * B p) := by
  have hmul : (localSeriesArith A * localSeriesArith B).IsMultiplicative :=
    (localSeriesArith_isMultiplicative A).mul (localSeriesArith_isMultiplicative B)
  have hrhs : (localSeriesArith (fun p => A p * B p)).IsMultiplicative :=
    localSeriesArith_isMultiplicative _
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hmul _ hrhs]
  intro p k hp
  have hAB0 : ∀ q, (A q * B q).coeff 0 = 1 := fun q => by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hA0 q, hB0 q, mul_one]
  rw [localSeriesArith_apply_prime_pow _ hAB0 hp k, ArithmeticFunction.mul_apply,
    PowerSeries.coeff_mul]
  symm
  refine Finset.sum_bij (fun ij _ => (p ^ ij.1, p ^ ij.2)) ?_ ?_ ?_ ?_
  · intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨by rw [← pow_add, hij], pow_ne_zero k hp.ne_zero⟩
  · intro ab _ cd _ heq
    exact Prod.ext (Nat.pow_right_injective hp.two_le (congrArg Prod.fst heq))
      (Nat.pow_right_injective hp.two_le (congrArg Prod.snd heq))
  · intro de hde
    rw [Nat.mem_divisorsAntidiagonal] at hde
    obtain ⟨i, hi_le, hde1⟩ := (Nat.dvd_prime_pow hp).mp ⟨de.2, hde.1.symm⟩
    have he_eq : de.2 = p ^ (k - i) := by
      have hmul' : p ^ i * de.2 = p ^ i * p ^ (k - i) := by
        calc p ^ i * de.2 = de.1 * de.2 := by rw [hde1]
          _ = p ^ k := hde.1
          _ = p ^ (i + (k - i)) := by rw [Nat.add_sub_of_le hi_le]
          _ = p ^ i * p ^ (k - i) := pow_add p i (k - i)
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) hmul'
    exact ⟨(i, k - i), by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega,
      Prod.ext hde1.symm he_eq.symm⟩
  · intro ij _
    rw [localSeriesArith_apply_prime_pow A hA0 hp ij.1,
      localSeriesArith_apply_prime_pow B hB0 hp ij.2]

noncomputable def tauSqArith : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else discCoeff n ^ 2
  map_zero' := by simp

noncomputable def sqZeta22Arith : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else if IsSquare n then (n : ℂ) ^ 11 else 0
  map_zero' := by simp

noncomputable def shift11ZetaArith : ArithmeticFunction ℂ where
  toFun n := if n = 0 then 0 else (n : ℂ) ^ 11
  map_zero' := by simp

private lemma tauSqArith_isMultiplicative : tauSqArith.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [tauSqArith, discCoeff, ModularForm.discriminant_qExpansion_coeff_one],
    fun {m n} hm hn hcop => ?_⟩
  simp only [tauSqArith, ArithmeticFunction.coe_mk, if_neg (mul_ne_zero hm hn),
    if_neg hm, if_neg hn, discCoeff_mul_coprime m n hcop, mul_pow]

private lemma isSquare_mul_iff_of_coprime {m n : ℕ} (hcop : Nat.Coprime m n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  constructor
  · intro ⟨r, hr⟩
    have hm_dvd : m ∣ r * r := ⟨n, by linarith⟩
    have hcop_r : ∀ p : ℕ, p.Prime →
        Even ((m * n).factorization p) := by
      intro p _
      rw [hr, ← sq]
      by_cases hr0 : r = 0
      · subst hr0; simp
      · rw [Nat.factorization_pow]; exact even_two_mul _
    by_cases hm0 : m = 0
    · subst hm0; exact ⟨⟨0, by simp⟩, by rw [Nat.coprime_zero_left] at hcop; subst hcop; exact ⟨1, by simp⟩⟩
    · by_cases hn0 : n = 0
      · subst hn0; exact ⟨by rw [Nat.coprime_zero_right] at hcop; subst hcop; exact ⟨1, by simp⟩, ⟨0, by simp⟩⟩
      · have hsq_m : IsSquare m := by
          refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
          rw [← Finset.prod_mul_distrib]
          have hfac : ∀ p ∈ m.primeFactors,
              p ^ (m.factorization p / 2) * p ^ (m.factorization p / 2) = p ^ m.factorization p := by
            intro p hp
            have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hev := hcop_r p hp_pr
            have hnot : p ∉ n.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
            have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
            rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, h0, add_zero] at hev
            rw [← pow_add]
            congr 1
            obtain ⟨k, hk⟩ := hev
            omega
          rw [Finset.prod_congr rfl hfac, ← Nat.support_factorization]
          exact (Nat.prod_factorization_pow_eq_self hm0).symm
        have hsq_n : IsSquare n := by
          refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
          rw [← Finset.prod_mul_distrib]
          have hfac : ∀ p ∈ n.primeFactors,
              p ^ (n.factorization p / 2) * p ^ (n.factorization p / 2) = p ^ n.factorization p := by
            intro p hp
            have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hev := hcop_r p hp_pr
            have hnot : p ∉ m.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
            have h0 : m.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
            rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, h0, zero_add] at hev
            rw [← pow_add]
            congr 1
            obtain ⟨k, hk⟩ := hev
            omega
          rw [Finset.prod_congr rfl hfac, ← Nat.support_factorization]
          exact (Nat.prod_factorization_pow_eq_self hn0).symm
        exact ⟨hsq_m, hsq_n⟩
  · intro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a * b, by rw [ha, hb]; ring⟩

private lemma sqZeta22Arith_isMultiplicative : sqZeta22Arith.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [sqZeta22Arith], fun {m n} hm hn hcop => ?_⟩
  simp only [sqZeta22Arith, ArithmeticFunction.coe_mk, if_neg (mul_ne_zero hm hn),
    if_neg hm, if_neg hn]
  by_cases hsm : IsSquare m <;> by_cases hsn : IsSquare n
  · rw [if_pos ((isSquare_mul_iff_of_coprime hcop).mpr ⟨hsm, hsn⟩), if_pos hsm, if_pos hsn]
    push_cast; ring
  · rw [if_neg (fun h => hsn ((isSquare_mul_iff_of_coprime hcop).mp h).2), if_pos hsm, if_neg hsn, mul_zero]
  · rw [if_neg (fun h => hsm ((isSquare_mul_iff_of_coprime hcop).mp h).1), if_neg hsm, if_pos hsn, zero_mul]
  · rw [if_neg (fun h => hsm ((isSquare_mul_iff_of_coprime hcop).mp h).1), if_neg hsm, if_neg hsn, zero_mul]

private lemma shift11ZetaArith_isMultiplicative : shift11ZetaArith.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [shift11ZetaArith], fun {m n} hm hn _ => ?_⟩
  simp only [shift11ZetaArith, ArithmeticFunction.coe_mk, if_neg (mul_ne_zero hm hn),
    if_neg hm, if_neg hn]
  push_cast; ring

lemma global_convolution_identity :
    sqZeta22Arith * tauSqArith = shift11ZetaArith * localSeriesArith symPow2LocalSeries := by
  have hsq_eq : sqZeta22Arith = localSeriesArith (fun p => sqGeomSeries ((p : ℂ) ^ 11)) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      sqZeta22Arith_isMultiplicative _ (localSeriesArith_isMultiplicative _)]
    intro p k hp
    rw [localSeriesArith_apply_prime_pow _ (fun q => by simp [sqGeomSeries]) hp k]
    simp only [sqZeta22Arith, ArithmeticFunction.coe_mk, if_neg (pow_ne_zero k hp.ne_zero),
      sqGeomSeries, PowerSeries.coeff_mk]
    have hsq_iff : IsSquare (p ^ k) ↔ Even k := by
      constructor
      · intro ⟨r, hr⟩
        have hr0 : r ≠ 0 := by
          intro h0; subst h0; simp at hr; exact hp.ne_zero hr.1
        have hfac := congrArg (fun x => x.factorization p) hr
        rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one,
          Nat.factorization_mul hr0 hr0, Finsupp.add_apply] at hfac
        exact ⟨r.factorization p, hfac⟩
      · intro ⟨j, hj⟩
        exact ⟨p ^ j, by rw [hj, ← pow_add]⟩
    by_cases hk : Even k
    · rw [if_pos (hsq_iff.mpr hk), if_pos hk, Nat.cast_pow, ← pow_mul, ← pow_mul, mul_comm k 11]
    · rw [if_neg (mt hsq_iff.mp hk), if_neg hk]
  have htau_eq : tauSqArith = localSeriesArith (fun p => PowerSeries.mk fun k => discCoeff (p ^ k) ^ 2) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      tauSqArith_isMultiplicative _ (localSeriesArith_isMultiplicative _)]
    intro p k hp
    have h0 : ∀ q, (PowerSeries.mk fun j => discCoeff (q ^ j) ^ 2).coeff 0 = 1 := fun q => by
      simp [discCoeff, ModularForm.discriminant_qExpansion_coeff_one]
    rw [localSeriesArith_apply_prime_pow _ h0 hp k]
    simp [tauSqArith, hp.ne_zero]
  have hsh_eq : shift11ZetaArith = localSeriesArith (fun p => geomSeries ((p : ℂ) ^ 11)) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
      shift11ZetaArith_isMultiplicative _ (localSeriesArith_isMultiplicative _)]
    intro p k hp
    rw [localSeriesArith_apply_prime_pow _ (fun q => by simp [geomSeries]) hp k]
    simp [shift11ZetaArith, hp.ne_zero, geomSeries, ← pow_mul, mul_comm]
  have hS20 : ∀ q, (symPow2LocalSeries q).coeff 0 = 1 := by
    intro q
    dsimp [symPow2LocalSeries]
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul]
    simp [← PowerSeries.coeff_zero_eq_constantCoeff, geomSeries]
  rw [hsq_eq, htau_eq, hsh_eq,
    localSeriesArith_mul _ _ (fun q => by simp [sqGeomSeries])
      (fun q => by simp [discCoeff, ModularForm.discriminant_qExpansion_coeff_one]),
    localSeriesArith_mul _ _ (fun q => by simp [geomSeries]) hS20]
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (localSeriesArith_isMultiplicative _) _ (localSeriesArith_isMultiplicative _)]
  intro p k hp
  have hL0 : ∀ q : ℕ, (sqGeomSeries ((q : ℂ) ^ 11) * PowerSeries.mk fun j => discCoeff (q ^ j) ^ 2).coeff 0 = 1 := by
    intro q
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [sqGeomSeries, discCoeff, ModularForm.discriminant_qExpansion_coeff_one]
  have hR0 : ∀ q : ℕ, (geomSeries ((q : ℂ) ^ 11) * symPow2LocalSeries q).coeff 0 = 1 := by
    intro q
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hS20 q]
    simp [geomSeries]
  rw [localSeriesArith_apply_prime_pow _ hL0 hp k, localSeriesArith_apply_prime_pow _ hR0 hp k,
    symPow2_local_factor_identity hp]

/- Section 4: Bessel's inequality and dyadic summation -> `abscissaOfAbsConv tauSqArith <= 12`. -/

private lemma fourier_ortho (n m : ℕ) :
    ∫ x in (0 : ℝ)..1,
      Complex.exp (2 * ↑π * I * (n : ℂ) * (x : ℂ)) *
        conj (Complex.exp (2 * ↑π * I * (m : ℂ) * (x : ℂ))) =
    if n = m then 1 else 0 := by
  have hconj : ∀ x : ℝ, conj (Complex.exp (2 * ↑π * I * (m : ℂ) * (x : ℂ))) =
      Complex.exp (-(2 * ↑π * I * (m : ℂ) * (x : ℂ))) := by
    intro x
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  have hprod : ∀ x : ℝ,
      Complex.exp (2 * ↑π * I * (n : ℂ) * (x : ℂ)) *
        conj (Complex.exp (2 * ↑π * I * (m : ℂ) * (x : ℂ))) =
      Complex.exp ((2 * ↑π * I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ)) * (x : ℂ)) := by
    intro x
    rw [hconj x, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hprod]
  by_cases hnm : n = m
  · subst hnm
    simp
  · rw [if_neg hnm]
    set k : ℤ := (n : ℤ) - (m : ℤ)
    have hk_ne : k ≠ 0 := by
      intro h0
      apply hnm
      omega
    set c : ℂ := 2 * ↑π * I * (k : ℂ)
    have hc_ne : c ≠ 0 := by
      dsimp [c]
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk_ne]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (x : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
      have h2 := h1.cexp.div_const c
      have hsimp : Complex.exp (c * (x : ℂ)) * c / c = Complex.exp (c * (x : ℂ)) :=
        mul_div_cancel_right₀ _ hc_ne
      rwa [hsimp] at h2
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        MeasureTheory.volume 0 1 := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp c = 1 := by
      have : c = (k : ℂ) * (2 * ↑π * I) := by dsimp [c]; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1]

private lemma fourier_coeff_disc {y : ℝ} (hy : 0 < y) (n : ℕ) :
    discCoeff n * ((Real.exp (-2 * π * (n : ℝ) * y) : ℝ) : ℂ) =
      ∫ x in (0 : ℝ)..1,
        ModularForm.discriminant ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ *
          conj (Complex.exp (2 * ↑π * I * (n : ℂ) * (x : ℂ))) := by
  have hq := ModularFormClass.qExpansion_coeff_eq_intervalIntegral
    (f := CuspForm.discriminant) one_pos one_mem_strictPeriods_SL n hy
  simp only [CuspForm.coe_discriminant, Complex.ofReal_one, div_one, one_mul] at hq
  change discCoeff n =
    ∫ x in (0 : ℝ)..1,
      1 / Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ n *
        ModularForm.discriminant ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ at hq
  rw [hq, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hqval : Function.Periodic.qParam 1 ((x : ℂ) + (y : ℂ) * I) ^ n =
      Complex.exp (2 * ↑π * I * (n : ℂ) * (x : ℂ)) *
        ((Real.exp (-2 * π * (n : ℝ) * y) : ℝ) : ℂ) := by
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination (2 * ↑π * (n : ℂ) * (y : ℂ)) * hI2
  have hconj : conj (Complex.exp (2 * ↑π * I * (n : ℂ) * (x : ℂ))) =
      (Complex.exp (2 * ↑π * I * (n : ℂ) * (x : ℂ)))⁻¹ := by
    rw [← Complex.exp_conj, ← Complex.exp_neg]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    ring
  have hexp_ne : ((Real.exp (-2 * π * (n : ℝ) * y) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  have he_ne : Complex.exp (2 * ↑π * I * (n : ℂ) * (x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  rw [hqval, hconj]
  field_simp [hexp_ne, he_ne]

private lemma bessel_disc {y : ℝ} (hy : 0 < y) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖discCoeff n‖ ^ 2 * Real.exp (-4 * π * (n : ℝ) * y) ≤
      ∫ x in (0 : ℝ)..1,
        ‖ModularForm.discriminant ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩‖ ^ 2 := by
  let f : ℝ → ℂ := fun x => ModularForm.discriminant ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩
  let e : ℕ → ℝ → ℂ := fun n x => Complex.exp (2 * ↑π * I * (n : ℂ) * (x : ℂ))
  let c : ℕ → ℂ := fun n => discCoeff n * ((Real.exp (-2 * π * (n : ℝ) * y) : ℝ) : ℂ)
  let S : ℝ → ℂ := fun x => ∑ n ∈ Finset.range N, c n * e n x
  have hf_cont : Continuous f := by
    have hmap : Continuous (fun x : ℝ => (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ)) :=
      Continuous.upperHalfPlaneMk (by fun_prop) _
    exact CuspForm.discriminant.holo'.continuous.comp hmap
  have he_cont : ∀ n, Continuous (e n) := fun n => by dsimp [e]; fun_prop
  have hS_cont : Continuous S := continuous_finsetSum _ fun n _ => continuous_const.mul (he_cont n)
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, ‖f x - S x‖ ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hexpand : ∀ x : ℝ, ‖f x - S x‖ ^ 2 =
      ‖f x‖ ^ 2 - 2 * (f x * conj (S x)).re + ‖S x‖ ^ 2 := by
    intro x
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  have h1 : IntervalIntegrable (fun x : ℝ => ‖f x‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hf_cont.norm.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun x : ℝ => 2 * (f x * conj (S x)).re) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact continuous_const.mul (Complex.continuous_re.comp (hf_cont.mul (Complex.continuous_conj.comp hS_cont)))
  have h3 : IntervalIntegrable (fun x : ℝ => ‖S x‖ ^ 2) MeasureTheory.volume 0 1 :=
    (hS_cont.norm.pow 2).intervalIntegrable 0 1
  have hsplit : ∫ x in (0 : ℝ)..1, ‖f x - S x‖ ^ 2 =
      (∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2) -
        2 * (∫ x in (0 : ℝ)..1, (f x * conj (S x)).re) +
        (∫ x in (0 : ℝ)..1, ‖S x‖ ^ 2) := by
    simp_rw [hexpand]
    rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
      intervalIntegral.integral_const_mul]
  have hcross_C : ∫ x in (0 : ℝ)..1, f x * conj (S x) = ∑ n ∈ Finset.range N, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hsum_fn : (fun x : ℝ => f x * conj (S x)) =
        fun x => ∑ n ∈ Finset.range N, conj (c n) * (f x * conj (e n x)) := by
      funext x
      dsimp [S]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul]; ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [intervalIntegral.integral_const_mul, ← fourier_coeff_disc hy n]
      change conj (c n) * c n = ((‖c n‖ ^ 2 : ℝ) : ℂ)
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    · intro n _
      exact (continuous_const.mul (hf_cont.mul (Complex.continuous_conj.comp (he_cont n)))).intervalIntegrable 0 1
  have hcross : ∫ x in (0 : ℝ)..1, (f x * conj (S x)).re = ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
    have hint : IntervalIntegrable (fun x : ℝ => f x * conj (S x)) MeasureTheory.volume 0 1 :=
      (hf_cont.mul (Complex.continuous_conj.comp hS_cont)).intervalIntegrable 0 1
    have hre := Complex.reCLM.intervalIntegral_comp_comm hint
    change (∫ x in (0 : ℝ)..1, (f x * conj (S x)).re) = (∫ x in (0 : ℝ)..1, f x * conj (S x)).re at hre
    rw [hre, hcross_C, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hS_C : ∫ x in (0 : ℝ)..1, S x * conj (S x) = ∑ n ∈ Finset.range N, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hsum_fn : (fun x : ℝ => S x * conj (S x)) =
        fun x => ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (c n * conj (c m)) * (e n x * conj (e m x)) := by
      funext x
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul]; ring
    rw [hsum_fn, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [intervalIntegral.integral_finsetSum]
      · have hterm : ∀ m ∈ Finset.range N,
            ∫ x in (0 : ℝ)..1, (c n * conj (c m)) * (e n x * conj (e m x)) =
              if n = m then ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, fourier_ortho n m]
          split_ifs with hnm
          · subst hnm; rw [mul_one, Complex.mul_conj', Complex.ofReal_pow]
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hn]
      · intro m _
        exact (continuous_const.mul ((he_cont n).mul (Complex.continuous_conj.comp (he_cont m)))).intervalIntegrable 0 1
    · intro n _
      exact (continuous_finsetSum _ fun m _ =>
        continuous_const.mul ((he_cont n).mul (Complex.continuous_conj.comp (he_cont m)))).intervalIntegrable 0 1
  have hSnorm : ∫ x in (0 : ℝ)..1, ‖S x‖ ^ 2 = ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := by
    have hpt : (fun x : ℝ => ‖S x‖ ^ 2) = fun x => (S x * conj (S x)).re := by
      funext x
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hpt]
    have hint : IntervalIntegrable (fun x : ℝ => S x * conj (S x)) MeasureTheory.volume 0 1 :=
      (hS_cont.mul (Complex.continuous_conj.comp hS_cont)).intervalIntegrable 0 1
    have hre := Complex.reCLM.intervalIntegral_comp_comm hint
    change (∫ x in (0 : ℝ)..1, (S x * conj (S x)).re) = (∫ x in (0 : ℝ)..1, S x * conj (S x)).re at hre
    rw [hre, hS_C, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hcnorm : ∀ n : ℕ, ‖c n‖ ^ 2 = ‖discCoeff n‖ ^ 2 * Real.exp (-4 * π * (n : ℝ) * y) := by
    intro n
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow,
      ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  simp_rw [← hcnorm]
  linarith [hnonneg, hsplit, hcross, hSnorm]

lemma sum_sq_discCoeff_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2 ≤ K * (N : ℝ) ^ 12 := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound CuspForm.discriminant
  let C' : ℝ := max C 0
  have hC'_nn : 0 ≤ C' := le_max_right C 0
  have hbound : ∀ τ : ℍ, ‖ModularForm.discriminant τ‖ ≤ C' / τ.im ^ 6 := by
    intro τ
    have h1 := hC τ
    have h6 : ((12 : ℤ) / 2 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [h6, Real.rpow_natCast] at h1
    exact h1.trans (div_le_div_of_nonneg_right (le_max_left C 0) (pow_nonneg τ.im_pos.le 6))
  refine ⟨Real.exp (4 * π) * C' ^ 2 * (2 : ℝ) ^ 12, by positivity, fun N hN => ?_⟩
  set y : ℝ := 1 / ((N + 1 : ℕ) : ℝ)
  have hy : 0 < y := by dsimp [y]; positivity
  have hbess := bessel_disc hy (N + 1)
  have hint_le : ∫ x in (0 : ℝ)..1,
      ‖ModularForm.discriminant ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩‖ ^ 2 ≤
      C' ^ 2 / y ^ 12 := by
    have hf_cont : Continuous (fun x : ℝ =>
        ‖ModularForm.discriminant ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩‖ ^ 2) := by
      have hmap : Continuous (fun x : ℝ => (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ)) :=
        Continuous.upperHalfPlaneMk (by fun_prop) _
      exact (CuspForm.discriminant.holo'.continuous.comp hmap).norm.pow 2
    have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        ‖ModularForm.discriminant ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩‖ ^ 2 ≤ C' ^ 2 / y ^ 12 := by
      intro x _
      have hb := hbound ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩
      have him : (⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩ : ℍ).im = y := by simp
      rw [him] at hb
      calc ‖ModularForm.discriminant ⟨(x : ℂ) + (y : ℂ) * I, by simpa using hy⟩‖ ^ 2
          ≤ (C' / y ^ 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = C' ^ 2 / y ^ 12 := by rw [div_pow, ← pow_mul]
    have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hf_cont.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1) hpt
    simpa using hmono
  have hexp_ge : ∀ n ∈ Finset.range (N + 1),
      Real.exp (-4 * π) ≤ Real.exp (-4 * π * (n : ℝ) * y) := by
    intro n hn
    rw [Real.exp_le_exp]
    have hn_le : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans (Nat.le_succ N)
    have hny : (n : ℝ) * y ≤ 1 := by
      dsimp [y]
      rw [mul_one_div, div_le_one (by positivity)]
      exact hn_le
    nlinarith [Real.pi_pos]
  have hsum_ge : Real.exp (-4 * π) * ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2 ≤
      ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2 * Real.exp (-4 * π * (n : ℝ) * y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hexp_ge n hn) (sq_nonneg _)
  have hdiv_y : C' ^ 2 / y ^ 12 = C' ^ 2 * ((N + 1 : ℕ) : ℝ) ^ 12 := by
    dsimp [y]
    rw [one_div, inv_pow, div_inv_eq_mul]
  have hN1_le : ((N + 1 : ℕ) : ℝ) ^ 12 ≤ (2 : ℝ) ^ 12 * (N : ℝ) ^ 12 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast
    linarith
  have hinv_exp : Real.exp (4 * π) * Real.exp (-4 * π) = 1 := by
    rw [← Real.exp_add]; simp
  have hle1 : Real.exp (-4 * π) * ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2 ≤
      C' ^ 2 * ((2 : ℝ) ^ 12 * (N : ℝ) ^ 12) := by
    calc Real.exp (-4 * π) * ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2
        ≤ ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2 * Real.exp (-4 * π * (n : ℝ) * y) := hsum_ge
      _ ≤ C' ^ 2 / y ^ 12 := hbess.trans hint_le
      _ = C' ^ 2 * ((N + 1 : ℕ) : ℝ) ^ 12 := hdiv_y
      _ ≤ C' ^ 2 * ((2 : ℝ) ^ 12 * (N : ℝ) ^ 12) :=
          mul_le_mul_of_nonneg_left hN1_le (sq_nonneg C')
  have hmul_exp := mul_le_mul_of_nonneg_left hle1 (Real.exp_pos (4 * π)).le
  calc ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2
      = (Real.exp (4 * π) * Real.exp (-4 * π)) * ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2 := by
          rw [hinv_exp, one_mul]
    _ = Real.exp (4 * π) * (Real.exp (-4 * π) * ∑ n ∈ Finset.range (N + 1), ‖discCoeff n‖ ^ 2) := by ring
    _ ≤ Real.exp (4 * π) * (C' ^ 2 * ((2 : ℝ) ^ 12 * (N : ℝ) ^ 12)) := hmul_exp
    _ = Real.exp (4 * π) * C' ^ 2 * (2 : ℝ) ^ 12 * (N : ℝ) ^ 12 := by ring

lemma tauSq_LSeriesSummable_norm {s : ℂ} (hs : (12 : ℝ) < s.re) :
    Summable (fun n : ℕ => ‖LSeries.term (fun m => tauSqArith m) s n‖) := by
  obtain ⟨K, hK_nn, hK⟩ := sum_sq_discCoeff_le
  set σ : ℝ := s.re
  set q : ℝ := (2 : ℝ) ^ (12 - σ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 0 < 1 - q := by linarith
  have hterm_norm : ∀ n : ℕ, ‖LSeries.term (fun m => tauSqArith m) s n‖ =
      if n = 0 then 0 else ‖discCoeff n‖ ^ 2 / (n : ℝ) ^ σ := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn, LSeries.term_of_ne_zero hn, norm_div]
      simp only [tauSqArith, ArithmeticFunction.coe_mk, if_neg hn, norm_pow]
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
  have hblock : ∀ k : ℕ,
      ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ‖LSeries.term (fun m => tauSqArith m) s n‖ ≤
        (K * (2 : ℝ) ^ 12) * q ^ k := by
    intro k
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hle1 : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          ‖LSeries.term (fun m => tauSqArith m) s n‖ ≤
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          ‖discCoeff n‖ ^ 2 / ((2 ^ k : ℕ) : ℝ) ^ σ := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      have hn_pos : 0 < n := lt_of_lt_of_le (pow_pos (by norm_num) k) hn.1
      rw [hterm_norm n, if_neg (Nat.ne_of_gt hn_pos)]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos h2k_pos _) ?_
      exact Real.rpow_le_rpow h2k_pos.le (by exact_mod_cast hn.1) (by linarith)
    have hsub : Finset.Ico (2 ^ k) (2 ^ (k + 1)) ⊆ Finset.range (2 ^ (k + 1) + 1) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_range]
      omega
    have hle2 : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ‖discCoeff n‖ ^ 2 ≤
        K * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 12 := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => sq_nonneg ‖discCoeff n‖
      exact h1.trans (hK (2 ^ (k + 1)) (Nat.one_le_pow _ _ (by norm_num)))
    have hpow_eq : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 12 / ((2 ^ k : ℕ) : ℝ) ^ σ = (2 : ℝ) ^ 12 * q ^ k := by
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hnum : ((2 ^ (k + 1) : ℕ) : ℝ) ^ 12 = (2 : ℝ) ^ 12 * ((2 : ℝ) ^ (12 : ℝ)) ^ k := by
        rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          Nat.cast_pow, Nat.cast_ofNat, pow_succ (2 : ℝ) k, mul_pow, ← pow_mul, mul_comm k 12,
          pow_mul]
        ring
      have hden : ((2 ^ k : ℕ) : ℝ) ^ σ = ((2 : ℝ) ^ σ) ^ k := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul h2pos.le, mul_comm (k : ℝ) σ, Real.rpow_mul h2pos.le, Real.rpow_natCast]
      have hqeq : q = (2 : ℝ) ^ (12 : ℝ) / (2 : ℝ) ^ σ := by
        dsimp [q]
        rw [Real.rpow_sub h2pos]
      rw [hnum, hden, mul_div_assoc, ← div_pow, ← hqeq]
    calc ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ‖LSeries.term (fun m => tauSqArith m) s n‖
        ≤ ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ‖discCoeff n‖ ^ 2 / ((2 ^ k : ℕ) : ℝ) ^ σ := hle1
      _ = (∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), ‖discCoeff n‖ ^ 2) / ((2 ^ k : ℕ) : ℝ) ^ σ := by
          rw [Finset.sum_div]
      _ ≤ (K * ((2 ^ (k + 1) : ℕ) : ℝ) ^ 12) / ((2 ^ k : ℕ) : ℝ) ^ σ :=
          div_le_div_of_nonneg_right hle2 (Real.rpow_pos_of_pos h2k_pos _).le
      _ = K * (((2 ^ (k + 1) : ℕ) : ℝ) ^ 12 / ((2 ^ k : ℕ) : ℝ) ^ σ) := by ring
      _ = (K * (2 : ℝ) ^ 12) * q ^ k := by rw [hpow_eq]; ring
  have hdyadic : ∀ M : ℕ,
      ∑ n ∈ Finset.range (2 ^ M), ‖LSeries.term (fun m => tauSqArith m) s n‖ ≤
        (K * (2 : ℝ) ^ 12) / (1 - q) := by
    intro M
    have hsplit : ∀ m : ℕ,
        ∑ n ∈ Finset.range (2 ^ m), ‖LSeries.term (fun r => tauSqArith r) s n‖ =
          ∑ k ∈ Finset.range m, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            ‖LSeries.term (fun r => tauSqArith r) s n‖ := by
      intro m
      induction m with
      | zero => simp [hterm_norm]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hle_pow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
        have hdisj : Disjoint (Finset.range (2 ^ m)) (Finset.Ico (2 ^ m) (2 ^ (m + 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [Finset.mem_range] at hx1
          rw [Finset.mem_Ico] at hx2
          omega
        have hunion : Finset.range (2 ^ (m + 1)) =
            Finset.range (2 ^ m) ∪ Finset.Ico (2 ^ m) (2 ^ (m + 1)) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
          omega
        rw [hunion, Finset.sum_union hdisj]
    rw [hsplit M]
    have hgeom_sum : ∑ k ∈ Finset.range M, q ^ k ≤ 1 / (1 - q) := by
      rw [geom_sum_eq (ne_of_lt hq_lt)]
      have h1 : q ^ M - 1 = -(1 - q ^ M) := by ring
      have h2 : q - 1 = -(1 - q) := by ring
      rw [h1, h2, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le M]) h1q.le
    calc ∑ k ∈ Finset.range M, ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
            ‖LSeries.term (fun r => tauSqArith r) s n‖
        ≤ ∑ k ∈ Finset.range M, (K * (2 : ℝ) ^ 12) * q ^ k :=
          Finset.sum_le_sum fun k _ => hblock k
      _ = (K * (2 : ℝ) ^ 12) * ∑ k ∈ Finset.range M, q ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (K * (2 : ℝ) ^ 12) * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = (K * (2 : ℝ) ^ 12) / (1 - q) := by ring
  have hnorm_sum : Summable (fun n : ℕ => ‖LSeries.term (fun m => tauSqArith m) s n‖) := by
    refine summable_of_sum_range_le (c := (K * (2 : ℝ) ^ 12) / (1 - q))
      (fun _ => norm_nonneg _) fun N => ?_
    have hsub : Finset.range N ⊆ Finset.range (2 ^ N) :=
      Finset.range_mono (Nat.lt_two_pow_self.le)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _).trans (hdyadic N)
  exact hnorm_sum

lemma tauSq_LSeriesSummable {s : ℂ} (hs : (12 : ℝ) < s.re) :
    LSeriesSummable (fun n => tauSqArith n) s :=
  Summable.of_norm (tauSq_LSeriesSummable_norm hs)

/- Section 5: `LSeries sqZeta22Arith`, `LSeries shift11ZetaArith`, and convergence of `symPow2`. -/

private lemma sqZeta22_LSeriesHasSum {s : ℂ} (hs : (12 : ℝ) < s.re) :
    LSeriesHasSum (fun n => sqZeta22Arith n) s (riemannZeta (2 * s - 22)) := by
  have h2s : (1 : ℝ) < (2 * s - 22).re := by
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hzeta : LSeriesHasSum 1 (2 * s - 22) (riemannZeta (2 * s - 22)) := by
    rw [← LSeries_one_eq_riemannZeta h2s]
    exact (LSeriesSummable_one_iff.mpr h2s).LSeriesHasSum
  change HasSum (LSeries.term (fun n => sqZeta22Arith n) s) (riemannZeta (2 * s - 22))
  have hinj : Function.Injective (fun m : ℕ => m ^ 2) :=
    fun a b hab => by
      have := congrArg Nat.sqrt hab
      simpa [Nat.sqrt_eq] using this
  rw [← hinj.hasSum_iff]
  · have hcomp : (LSeries.term (fun n => sqZeta22Arith n) s ∘ fun m : ℕ => m ^ 2) =
        LSeries.term 1 (2 * s - 22) := by
      funext m
      simp only [Function.comp_apply]
      by_cases hm : m = 0
      · subst hm; simp
      · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
        rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm]
        simp only [sqZeta22Arith, ArithmeticFunction.coe_mk, if_neg hm2, Pi.one_apply]
        have hsq_m : IsSquare (m ^ 2) := ⟨m, sq m⟩
        rw [if_pos hsq_m]
        have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
        have hcpow : ((m ^ 2 : ℕ) : ℂ) ^ s = (m : ℂ) ^ (2 * s) := by
          have him : (Complex.log (m : ℂ) * (2 : ℂ)).im = 0 := by
            have hlog_im : (Complex.log (m : ℂ)).im = 0 := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg m),
                Complex.ofReal_im]
            simp [hlog_im]
          rw [Nat.cast_pow,
            show (m : ℂ) ^ (2 : ℕ) = (m : ℂ) ^ (2 : ℂ) by rw [← Complex.cpow_natCast]; norm_num,
            ← Complex.cpow_mul s (by rw [him]; linarith [Real.pi_pos])
              (by rw [him]; linarith [Real.pi_pos])]
        have hsplit : (m : ℂ) ^ (2 * s) = (m : ℂ) ^ (22 : ℕ) * (m : ℂ) ^ (2 * s - 22) := by
          rw [← Complex.cpow_natCast (m : ℂ) 22, ← Complex.cpow_add _ _ hmC]
          congr 1; norm_num
        have hnum : ((m ^ 2 : ℕ) : ℂ) ^ 11 = (m : ℂ) ^ (22 : ℕ) := by
          rw [Nat.cast_pow, ← pow_mul]
        have hne22 : (m : ℂ) ^ (22 : ℕ) ≠ 0 := pow_ne_zero 22 hmC
        rw [hcpow, hsplit, hnum]
        field_simp [hne22]
    rw [hcomp]
    exact hzeta
  · intro n hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · rw [LSeries.term_of_ne_zero hn0]
      have hnsq : ¬ IsSquare n := by
        intro ⟨m, hm⟩
        exact hn ⟨m, by dsimp; rw [sq, hm.symm]⟩
      simp [sqZeta22Arith, hn0, hnsq]

private lemma shift11Zeta_LSeriesHasSum {s : ℂ} (hs : (12 : ℝ) < s.re) :
    LSeriesHasSum (fun n => shift11ZetaArith n) s (riemannZeta (s - 11)) := by
  have hs11 : (1 : ℝ) < (s - 11).re := by
    simp only [Complex.sub_re, Complex.re_ofNat]
    linarith
  have hzeta : LSeriesHasSum 1 (s - 11) (riemannZeta (s - 11)) := by
    rw [← LSeries_one_eq_riemannZeta hs11]
    exact (LSeriesSummable_one_iff.mpr hs11).LSeriesHasSum
  have hterm : LSeries.term (fun n => shift11ZetaArith n) s = LSeries.term 1 (s - 11) := by
    funext n
    by_cases hn : n = 0
    · simp [hn]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      simp only [shift11ZetaArith, ArithmeticFunction.coe_mk, if_neg hn, Pi.one_apply]
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hpow : (n : ℂ) ^ s = (n : ℂ) ^ (11 : ℕ) * (n : ℂ) ^ (s - 11) := by
        rw [← Complex.cpow_natCast (n : ℂ) 11, ← Complex.cpow_add _ _ hnC]
        congr 1; norm_num
      have hne : (n : ℂ) ^ (11 : ℕ) ≠ 0 := pow_ne_zero 11 hnC
      rw [hpow]
      field_simp [hne]
  change HasSum (LSeries.term (fun n => shift11ZetaArith n) s) (riemannZeta (s - 11))
  rw [hterm]
  exact hzeta

private lemma symPow2_abscissa_exists :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → LSeriesSummable symPow2Coeff s := by
  have hbig : (fun n : ℕ => discCoeff n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (6 : ℝ) := by
    have h0 := CuspFormClass.qExpansion_isBigO CuspForm.discriminant
    rw [Subgroup.strictWidthInfty_SL2Z] at h0
    have h12 : ((12 : ℝ) / 2) = 6 := by norm_num
    simpa [discCoeff, CuspForm.coe_discriminant, h12] using h0
  rw [Asymptotics.isBigO_iff] at hbig
  obtain ⟨C, hC⟩ := hbig
  rw [Filter.eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  let finMax : ℝ := Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩ fun n => ‖discCoeff n‖
  set M : ℝ := max 1 (max C finMax)
  have hM : 1 ≤ M := le_max_left _ _
  have hhecke : ∀ n : ℕ, 1 ≤ n → ‖discCoeff n‖ ≤ M * (n : ℝ) ^ 6 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hn)
    by_cases hge : N ≤ n
    · have h1 := hN n hge
      have hrpow : ‖(n : ℝ) ^ (6 : ℝ)‖ = (n : ℝ) ^ 6 := by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
          show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrpow] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C finMax).trans (le_max_right _ _)) (by positivity))
    · have hlt : n < N + 1 := by omega
      have hle_fin : ‖discCoeff n‖ ≤ finMax :=
        Finset.le_sup' (f := fun k => ‖discCoeff k‖) (Finset.mem_range.mpr hlt)
      calc ‖discCoeff n‖ ≤ finMax := hle_fin
        _ ≤ M := (le_max_right C finMax).trans (le_max_right _ _)
        _ = M * 1 := (mul_one _).symm
        _ ≤ M * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hpow_ge1 (by linarith)
  have hsat : ∀ p : ℕ, 1 ≤ p → ‖satakeAlpha p‖ ≤ M * (p : ℝ) ^ 6 ∧ ‖satakeBeta p‖ ≤ M * (p : ℝ) ^ 6 := by
    intro p hp
    set t : ℝ := (discCoeff p).re
    set P : ℝ := (p : ℝ) ^ 11
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have ht_le : |t| ≤ M * (p : ℝ) ^ 6 := (Complex.abs_re_le_norm _).trans (hhecke p hp)
    have hP_le : P ≤ (M * (p : ℝ) ^ 6) ^ 2 := by
      have hp11 : (p : ℝ) ^ 11 ≤ (p : ℝ) ^ 12 := pow_le_pow_right₀ hp1 (by norm_num)
      have hM2 : (1 : ℝ) ≤ M ^ 2 := one_le_pow₀ hM
      have h12 : (p : ℝ) ^ 12 = ((p : ℝ) ^ 6) ^ 2 := by ring
      dsimp [P]; rw [mul_pow]; nlinarith [sq_nonneg ((p : ℝ) ^ 6)]
    by_cases h : 4 * P ≤ t ^ 2
    · have hsq_le : Real.sqrt (t ^ 2 - 4 * P) ≤ |t| := by
        calc Real.sqrt (t ^ 2 - 4 * P) ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt (by linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (p : ℝ)) 11])
          _ = |t| := Real.sqrt_sq_eq_abs t
      have hsq_nn : 0 ≤ Real.sqrt (t ^ 2 - 4 * P) := Real.sqrt_nonneg _
      constructor
      · dsimp [satakeAlpha]; rw [if_pos h, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |(t + Real.sqrt (t ^ 2 - 4 * P)) / 2| ≤ (|t| + Real.sqrt (t ^ 2 - 4 * P)) / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := abs_add_le t (Real.sqrt (t ^ 2 - 4 * P))
          rw [abs_of_nonneg hsq_nn] at this; linarith
        linarith
      · dsimp [satakeBeta]; rw [if_pos h, Complex.norm_real, Real.norm_eq_abs]
        have h1 : |(t - Real.sqrt (t ^ 2 - 4 * P)) / 2| ≤ (|t| + Real.sqrt (t ^ 2 - 4 * P)) / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := abs_sub t (Real.sqrt (t ^ 2 - 4 * P))
          rw [abs_of_nonneg hsq_nn] at this; linarith
        linarith
    · have hlt : t ^ 2 < 4 * P := not_le.mp h
      have hsq_eq : (Real.sqrt (4 * P - t ^ 2)) ^ 2 = 4 * P - t ^ 2 := Real.sq_sqrt (by linarith)
      have hM_pos : 0 ≤ M * (p : ℝ) ^ 6 := by positivity
      constructor
      · dsimp [satakeAlpha]; rw [if_neg h]
        have hnorm_sq : ‖(⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 = P := by
          have h1 := Complex.sq_norm (⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)
          change ‖(⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 =
            (t / 2) * (t / 2) + (Real.sqrt (4 * P - t ^ 2) / 2) * (Real.sqrt (4 * P - t ^ 2) / 2) at h1
          nlinarith [hsq_eq]
        nlinarith [norm_nonneg (⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ), hnorm_sq, hP_le]
      · dsimp [satakeBeta]; rw [if_neg h]
        have hnorm_sq : ‖(⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 = P := by
          have h1 := Complex.sq_norm (⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)
          change ‖(⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ)‖ ^ 2 =
            (t / 2) * (t / 2) + (-Real.sqrt (4 * P - t ^ 2) / 2) * (-Real.sqrt (4 * P - t ^ 2) / 2) at h1
          nlinarith [hsq_eq]
        nlinarith [norm_nonneg (⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩ : ℂ), hnorm_sq, hP_le]
  have hgeom3 : ∀ (z0 z1 z2 : ℂ) (B : ℝ), 0 ≤ B → ‖z0‖ ≤ B → ‖z1‖ ≤ B → ‖z2‖ ≤ B →
      ∀ k : ℕ, ‖(geomSeries z0 * geomSeries z1 * geomSeries z2).coeff k‖ ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 * B ^ k := by
    intro z0 z1 z2 B hB h0 h1 h2 k
    have hmul2 : ∀ m : ℕ, ‖(geomSeries z0 * geomSeries z1).coeff m‖ ≤ ((m + 1 : ℕ) : ℝ) * B ^ m := by
      intro m
      rw [PowerSeries.coeff_mul]
      calc ‖∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m, (geomSeries z0).coeff ab.1 * (geomSeries z1).coeff ab.2‖
          ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m, ‖(geomSeries z0).coeff ab.1 * (geomSeries z1).coeff ab.2‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal m, B ^ m := by
            refine Finset.sum_le_sum fun ab hab => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
            rw [norm_mul]; dsimp [geomSeries]
            rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, norm_pow, norm_pow, ← hab, pow_add]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h0 _)
              (pow_le_pow_left₀ (norm_nonneg _) h1 _) (by positivity) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) * B ^ m := by
            rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
    rw [PowerSeries.coeff_mul]
    calc ‖∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            (geomSeries z0 * geomSeries z1).coeff ab.1 * (geomSeries z2).coeff ab.2‖
        ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k,
            ‖(geomSeries z0 * geomSeries z1).coeff ab.1 * (geomSeries z2).coeff ab.2‖ := norm_sum_le _ _
      _ ≤ ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal k, ((k + 1 : ℕ) : ℝ) * B ^ k := by
          refine Finset.sum_le_sum fun ab hab => ?_
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
          rw [norm_mul]; dsimp [geomSeries]; rw [PowerSeries.coeff_mk, norm_pow]
          have ha1 := hmul2 ab.1
          have ha2 : ‖z2‖ ^ ab.2 ≤ B ^ ab.2 := pow_le_pow_left₀ (norm_nonneg _) h2 _
          have hk1 : ((ab.1 + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ab.1 + 1 ≤ k + 1)
          calc ‖(geomSeries z0 * geomSeries z1).coeff ab.1‖ * ‖z2‖ ^ ab.2
              ≤ (((ab.1 + 1 : ℕ) : ℝ) * B ^ ab.1) * B ^ ab.2 :=
                mul_le_mul ha1 ha2 (by positivity) (by positivity)
            _ = ((ab.1 + 1 : ℕ) : ℝ) * B ^ k := by rw [mul_assoc, ← pow_add, hab]
            _ ≤ ((k + 1 : ℕ) : ℝ) * B ^ k := mul_le_mul_of_nonneg_right hk1 (pow_nonneg hB _)
      _ = ((k + 1 : ℕ) : ℝ) ^ 2 * B ^ k := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]; ring
  set A : ℝ := 4 * M ^ 2
  set E : ℕ := Nat.ceil (max A 1)
  have hE : A ≤ (2 : ℝ) ^ E := by
    have h1 : A ≤ (E : ℝ) := (le_max_left A 1).trans (Nat.le_ceil _)
    have h2 : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => norm_num
      | succ m ih =>
        have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
        push_cast; rw [pow_succ]; linarith
    exact h1.trans (h2 E)
  set expNat : ℕ := E + 12
  refine ⟨(expNat : ℝ) + 1, fun s hs => ?_⟩
  have hbound : ∃ C₀ : ℝ, ∀ n : ℕ, n ≠ 0 → ‖symPow2Coeff n‖ ≤ C₀ * (n : ℝ) ^ (expNat : ℝ) := by
    refine ⟨1, fun n hn => ?_⟩
    dsimp [symPow2Coeff]
    rw [if_neg hn, one_mul, Real.rpow_natCast, norm_prod]
    have hfactor : ∀ p ∈ n.primeFactors,
        ‖(symPow2LocalSeries p).coeff (n.factorization p)‖ ≤
          ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hk_pos : 1 ≤ n.factorization p :=
        Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hp_pr hn (Nat.dvd_of_mem_primeFactors hp))
      have hsp := hsat p hp_pr.one_le
      set B : ℝ := M ^ 2 * (p : ℝ) ^ 12
      have hB_nn : 0 ≤ B := by positivity
      have hS2 : symPow2LocalSeries p =
          geomSeries (satakeBeta p ^ 2) * geomSeries (satakeAlpha p * satakeBeta p) *
            geomSeries (satakeAlpha p ^ 2) := by
        dsimp [symPow2LocalSeries]
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero]
        simp
      rw [hS2]
      have h0 : ‖satakeBeta p ^ 2‖ ≤ B := by
        rw [norm_pow]
        calc ‖satakeBeta p‖ ^ 2
            ≤ (M * (p : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsp.2 2
          _ = B := by dsimp [B]; ring
      have h1 : ‖satakeAlpha p * satakeBeta p‖ ≤ B := by
        rw [norm_mul]
        calc ‖satakeAlpha p‖ * ‖satakeBeta p‖
            ≤ (M * (p : ℝ) ^ 6) * (M * (p : ℝ) ^ 6) :=
              mul_le_mul hsp.1 hsp.2 (norm_nonneg _) (by positivity)
          _ = B := by dsimp [B]; ring
      have h2 : ‖satakeAlpha p ^ 2‖ ≤ B := by
        rw [norm_pow]
        calc ‖satakeAlpha p‖ ^ 2
            ≤ (M * (p : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsp.1 2
          _ = B := by dsimp [B]; ring
      have hg := hgeom3 _ _ _ B hB_nn h0 h1 h2 (n.factorization p)
      have hk2 : ((n.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n.factorization p) := by
        generalize n.factorization p = k at hk_pos
        induction k with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => norm_num
          | succ m' =>
            have h1' := ih (Nat.succ_pos m')
            have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ (m' + 1) := one_le_pow₀ (by norm_num)
            push_cast at h1' ⊢; rw [pow_succ]; linarith
      have hk4 : ((n.factorization p + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (n.factorization p) := by
        calc ((n.factorization p + 1 : ℕ) : ℝ) ^ 2
            ≤ ((2 : ℝ) ^ (n.factorization p)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk2 2
          _ = ((2 : ℝ) ^ 2) ^ (n.factorization p) := by rw [← pow_mul, mul_comm, pow_mul]
          _ = (4 : ℝ) ^ (n.factorization p) := by norm_num
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hA_le : A ≤ (p : ℝ) ^ E := hE.trans (pow_le_pow_left₀ (by norm_num) hp2 E)
      have h4B : 4 * B ≤ (p : ℝ) ^ expNat := by
        have : 4 * B = A * (p : ℝ) ^ 12 := by dsimp [A, B]; ring
        rw [this, show expNat = E + 12 by rfl, pow_add]
        exact mul_le_mul_of_nonneg_right hA_le (by positivity)
      calc ‖(geomSeries (satakeBeta p ^ 2) * geomSeries (satakeAlpha p * satakeBeta p) *
              geomSeries (satakeAlpha p ^ 2)).coeff (n.factorization p)‖
          ≤ ((n.factorization p + 1 : ℕ) : ℝ) ^ 2 * B ^ (n.factorization p) := hg
        _ ≤ (4 : ℝ) ^ (n.factorization p) * B ^ (n.factorization p) :=
            mul_le_mul_of_nonneg_right hk4 (pow_nonneg hB_nn _)
        _ = (4 * B) ^ (n.factorization p) := (mul_pow _ _ _).symm
        _ ≤ ((p : ℝ) ^ expNat) ^ (n.factorization p) := pow_le_pow_left₀ (by positivity) h4B _
        _ = ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]
    refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfactor).trans_eq ?_
    calc ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) ^ expNat
        = (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ)) ^ expNat := Finset.prod_pow _ _ _
      _ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) ^ expNat := by rw [Nat.cast_prod]
      _ = (n : ℝ) ^ expNat := by
          have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
            rw [← Nat.support_factorization]
            exact Nat.prod_factorization_pow_eq_self hn
          rw [hprod]
  have habsc : LSeries.abscissaOfAbsConv symPow2Coeff ≤ ((expNat : ℝ) + 1 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow hbound
  exact LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hs))


/- Section 6: Euler product non-vanishing of `LSeries tauSqArith` on `Re(s) > 12`. -/

private noncomputable def tauSqTermArith (s : ℂ) : ArithmeticFunction ℂ where
  toFun n := LSeries.term (fun m => tauSqArith m) s n
  map_zero' := by simp

private lemma natCast_pow_cpow (p e : ℕ) (s : ℂ) :
    ((p ^ e : ℕ) : ℂ) ^ s = ((p : ℂ) ^ s) ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, Nat.cast_mul, pow_succ, ← ih,
      ← Complex.ofReal_natCast (p ^ e), ← Complex.ofReal_natCast p,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

private lemma tauSqTermArith_isMultiplicative (s : ℂ) :
    (tauSqTermArith s).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, fun {m n} hm hn hcop => ?_⟩
  · change LSeries.term (fun k => tauSqArith k) s 1 = 1
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp [tauSqArith, discCoeff, ModularForm.discriminant_qExpansion_coeff_one]
  · change LSeries.term (fun k => tauSqArith k) s (m * n) =
      LSeries.term (fun k => tauSqArith k) s m * LSeries.term (fun k => tauSqArith k) s n
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm hn), LSeries.term_of_ne_zero hm,
      LSeries.term_of_ne_zero hn, tauSqArith_isMultiplicative.map_mul_of_coprime hcop,
      Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      mul_div_mul_comm]

private lemma tauSqTermArith_local_ne_zero {s : ℂ} (hs : (12 : ℝ) < s.re) (p : Nat.Primes) :
    ∑' e : ℕ, tauSqTermArith s (p.1 ^ e) ≠ 0 := by
  have hp : p.1.Prime := p.2
  set z : ℂ := ((p.1 : ℂ) ^ s)⁻¹
  set u : ℕ → ℂ := fun e => discCoeff (p.1 ^ e)
  set v : ℕ → ℂ := fun e => u e ^ 2 * z ^ e
  have hv_eq : ∀ e : ℕ, tauSqTermArith s (p.1 ^ e) = v e := by
    intro e
    change LSeries.term (fun m => tauSqArith m) s (p.1 ^ e) = u e ^ 2 * z ^ e
    rw [LSeries.term_of_ne_zero (pow_ne_zero e hp.ne_zero)]
    simp only [tauSqArith, ArithmeticFunction.coe_mk, if_neg (pow_ne_zero e hp.ne_zero),
      natCast_pow_cpow, div_eq_mul_inv, inv_pow, u, z]
  have hfun_eq : (fun e : ℕ => tauSqTermArith s (p.1 ^ e)) = v := funext hv_eq
  rw [hfun_eq]
  have hsum_v : Summable v := by
    rw [← hfun_eq]
    exact (tauSq_LSeriesSummable hs).comp_injective (Nat.pow_right_injective hp.two_le)
  set S : ℂ := ∑' e : ℕ, v e
  have hS : HasSum v S := hsum_v.hasSum
  set t : ℂ := discCoeff p.1
  set P : ℂ := (p.1 : ℂ) ^ 11
  set c1 : ℂ := P - t ^ 2
  set c2 : ℂ := P * (t ^ 2 - P)
  set c3 : ℂ := -(P ^ 3)
  have h0 : HasSum (fun k : ℕ => v (k + 3)) (S - ∑ i ∈ Finset.range 3, v i) :=
    (hasSum_nat_add_iff' 3).mpr hS
  have h1 : HasSum (fun k : ℕ => (c1 * z) * v (k + 2))
      ((c1 * z) * (S - ∑ i ∈ Finset.range 2, v i)) :=
    ((hasSum_nat_add_iff' 2).mpr hS).mul_left (c1 * z)
  have h2 : HasSum (fun k : ℕ => (c2 * z ^ 2) * v (k + 1))
      ((c2 * z ^ 2) * (S - ∑ i ∈ Finset.range 1, v i)) :=
    ((hasSum_nat_add_iff' 1).mpr hS).mul_left (c2 * z ^ 2)
  have h3 : HasSum (fun k : ℕ => (c3 * z ^ 3) * v k) ((c3 * z ^ 3) * S) :=
    hS.mul_left (c3 * z ^ 3)
  have hcomb : HasSum (fun k : ℕ =>
      v (k + 3) + (c1 * z) * v (k + 2) + (c2 * z ^ 2) * v (k + 1) + (c3 * z ^ 3) * v k)
      ((S - ∑ i ∈ Finset.range 3, v i) + (c1 * z) * (S - ∑ i ∈ Finset.range 2, v i) +
        (c2 * z ^ 2) * (S - ∑ i ∈ Finset.range 1, v i) + (c3 * z ^ 3) * S) :=
    ((h0.add h1).add h2).add h3
  have hterm_zero : (fun k : ℕ =>
      v (k + 3) + (c1 * z) * v (k + 2) + (c2 * z ^ 2) * v (k + 1) + (c3 * z ^ 3) * v k) =
      fun _ => (0 : ℂ) := by
    funext k
    have hr1 : u (k + 3) = t * u (k + 2) - P * u (k + 1) := hecke_recurrence hp (k + 1)
    have hr2 : u (k + 2) = t * u (k + 1) - P * u k := hecke_recurrence hp k
    have hcoeff : u (k + 3) ^ 2 + c1 * u (k + 2) ^ 2 + c2 * u (k + 1) ^ 2 + c3 * u k ^ 2 = 0 := by
      dsimp [c1, c2, c3]
      linear_combination (u (k + 3) + t * u (k + 2) - P * u (k + 1)) * hr1 +
        P * (u (k + 2) - t * u (k + 1) - P * u k) * hr2
    dsimp [v]
    have hpow : u (k + 3) ^ 2 * z ^ (k + 3) + (c1 * z) * (u (k + 2) ^ 2 * z ^ (k + 2)) +
        (c2 * z ^ 2) * (u (k + 1) ^ 2 * z ^ (k + 1)) + (c3 * z ^ 3) * (u k ^ 2 * z ^ k) =
        (u (k + 3) ^ 2 + c1 * u (k + 2) ^ 2 + c2 * u (k + 1) ^ 2 + c3 * u k ^ 2) * z ^ (k + 3) := by
      ring
    rw [hpow, hcoeff, zero_mul]
  rw [hterm_zero] at hcomb
  have hsum_zero : ((S - ∑ i ∈ Finset.range 3, v i) + (c1 * z) * (S - ∑ i ∈ Finset.range 2, v i) +
      (c2 * z ^ 2) * (S - ∑ i ∈ Finset.range 1, v i) + (c3 * z ^ 3) * S) = 0 :=
    hcomb.unique hasSum_zero
  have hu0 : u 0 = 1 := by
    dsimp [u, discCoeff]
    simpa using ModularForm.discriminant_qExpansion_coeff_one
  have hu1 : u 1 = t := by simp [u, t]
  have hu2 : u 2 = t ^ 2 - P := by
    have hr0 : u 2 = t * u 1 - P * u 0 := hecke_recurrence hp 0
    rw [hu1, hu0] at hr0
    linear_combination hr0
  have hmul_eq : (1 + c1 * z + c2 * z ^ 2 + c3 * z ^ 3) * S = 1 + P * z := by
    have hfin3 : ∑ i ∈ Finset.range 3, v i = v 0 + v 1 + v 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hfin2 : ∑ i ∈ Finset.range 2, v i = v 0 + v 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hfin1 : ∑ i ∈ Finset.range 1, v i = v 0 := Finset.sum_range_one _
    rw [hfin3, hfin2, hfin1] at hsum_zero
    dsimp [v, c1, c2, c3] at hsum_zero ⊢
    rw [hu0, hu1, hu2] at hsum_zero
    linear_combination hsum_zero
  have hPz_lt : ‖P * z‖ < 1 := by
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast hp.one_lt
    have hnorm_cpow : ‖(p.1 : ℂ) ^ s‖ = (p.1 : ℝ) ^ s.re := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    rw [norm_mul, norm_inv, hnorm_cpow]
    dsimp [P]
    rw [norm_pow, Complex.norm_natCast]
    have h11 : (p.1 : ℝ) ^ (11 : ℕ) = (p.1 : ℝ) ^ (11 : ℝ) := (Real.rpow_natCast _ 11).symm
    rw [h11, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hp_pos _)]
    exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
  have hrhs_ne : 1 + P * z ≠ 0 := by
    intro h0'
    have heq : P * z = -1 := eq_neg_of_add_eq_zero_right h0'
    have hn1 : ‖P * z‖ = 1 := by rw [heq, norm_neg, norm_one]
    linarith
  intro hS0
  rw [hS0, mul_zero] at hmul_eq
  exact hrhs_ne hmul_eq.symm

lemma tauSq_LSeries_ne_zero {s : ℂ} (hs : (12 : ℝ) < s.re) :
    LSeries (fun n => tauSqArith n) s ≠ 0 := by
  have hf : (tauSqTermArith s).IsMultiplicative := tauSqTermArith_isMultiplicative s
  have hnorm : Summable (fun n : ℕ => ‖tauSqTermArith s n‖) := tauSq_LSeriesSummable_norm hs
  have heuler : HasProd (fun p : Nat.Primes => ∑' e : ℕ, tauSqTermArith s (p.1 ^ e))
      (∑' n : ℕ, tauSqTermArith s n) :=
    hf.eulerProduct_hasProd hnorm
  set E : Nat.Primes → ℂ := fun p => ∑' e : ℕ, tauSqTermArith s (p.1 ^ e)
  have hE_ne : ∀ p : Nat.Primes, E p ≠ 0 := fun p => tauSqTermArith_local_ne_zero hs p
  have hφ_inj : Function.Injective (fun pk : Nat.Primes × ℕ => pk.1.1 ^ (pk.2 + 1)) := by
    intro a b hab
    change a.1.1 ^ (a.2 + 1) = b.1.1 ^ (b.2 + 1) at hab
    have hdvd : a.1.1 ∣ b.1.1 ^ (b.2 + 1) := ⟨a.1.1 ^ a.2, by rw [← pow_succ', hab]⟩
    have hdvd_p : a.1.1 ∣ b.1.1 := a.1.2.dvd_of_dvd_pow hdvd
    have hp_eq : a.1 = b.1 := Subtype.ext ((Nat.prime_dvd_prime_iff_eq a.1.2 b.1.2).mp hdvd_p)
    have hpow_eq : a.1.1 ^ (a.2 + 1) = a.1.1 ^ (b.2 + 1) := by rw [hab, hp_eq]
    have hk_eq : a.2 = b.2 := Nat.succ_inj.mp (Nat.pow_right_injective a.1.2.two_le hpow_eq)
    exact Prod.ext hp_eq hk_eq
  have hprod_norm : Summable (fun pk : Nat.Primes × ℕ => ‖tauSqTermArith s (pk.1.1 ^ (pk.2 + 1))‖) :=
    hnorm.comp_injective hφ_inj
  have hiter_norm : Summable (fun p : Nat.Primes => ∑' k : ℕ, ‖tauSqTermArith s (p.1 ^ (k + 1))‖) :=
    ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod_norm).2
  have hsub_sum : Summable (fun p : Nat.Primes => 1 - E p) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hiter_norm)
    have hsum_p : Summable (fun e : ℕ => tauSqTermArith s (p.1 ^ e)) :=
      (tauSq_LSeriesSummable hs).comp_injective (Nat.pow_right_injective p.2.two_le)
    have hsplit : E p = 1 + ∑' k : ℕ, tauSqTermArith s (p.1 ^ (k + 1)) := by
      dsimp [E]
      rw [hsum_p.tsum_eq_zero_add]
      have h0 : tauSqTermArith s (p.1 ^ 0) = 1 := by
        rw [pow_zero]
        exact hf.1
      rw [h0]
    have hdiff : 1 - E p = -(∑' k : ℕ, tauSqTermArith s (p.1 ^ (k + 1))) := by
      rw [hsplit]; ring
    rw [hdiff, norm_neg]
    have hsum_p_norm : Summable (fun k : ℕ => ‖tauSqTermArith s (p.1 ^ (k + 1))‖) :=
      ((summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod_norm).1 p
    exact norm_tsum_le_tsum_norm hsum_p_norm
  have hlog : Summable (fun p : Nat.Primes => Complex.log (E p)) := by
    have h := hsub_sum.clog_one_sub
    simpa [sub_sub_cancel] using h
  have hexp_prod : HasProd E (Complex.exp (∑' p : Nat.Primes, Complex.log (E p))) := by
    have h := hlog.hasSum.cexp
    have hfun : (Complex.exp ∘ fun p : Nat.Primes => Complex.log (E p)) = E := by
      funext p
      exact Complex.exp_log (hE_ne p)
    rwa [hfun] at h
  have heq : ∑' n : ℕ, tauSqTermArith s n = Complex.exp (∑' p : Nat.Primes, Complex.log (E p)) :=
    heuler.unique hexp_prod
  change ∑' n : ℕ, tauSqTermArith s n ≠ 0
  rw [heq]
  exact Complex.exp_ne_zero _

end OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  let F : ℂ → ℂ := fun s =>
    riemannZeta (2 * s - 22) *
      LSeries (fun n => OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSqArith n) s /
      riemannZeta (s - 11)
  have habsc : LSeries.abscissaOfAbsConv
      (fun n => OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSqArith n) ≤
      (12 : ℝ) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSq_LSeriesSummable
        (by simpa using hy)
  obtain ⟨σ₁, hσ₁⟩ :=
    OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.symPow2_abscissa_exists
  refine ⟨F, ?_, ?_, max 12 σ₁, ?_⟩
  · intro s hs
    have hs12 : (12 : ℝ) < s.re := hs
    have h2s_ne : 2 * s - 22 ≠ 1 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        sub_zero, Complex.one_re] at hre
      linarith
    have hs11_gt : (1 : ℝ) < (s - 11).re := by
      simp only [Complex.sub_re, Complex.re_ofNat]
      linarith
    have hs11_ne : s - 11 ≠ 1 := by
      intro heq
      rw [heq] at hs11_gt
      simp at hs11_gt
    have hz1 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (2 * z - 22)) s :=
      (differentiableAt_riemannZeta h2s_ne).comp s
        ((differentiableAt_id.const_mul 2).sub (differentiableAt_const 22))
    have hz2 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (z - 11)) s :=
      (differentiableAt_riemannZeta hs11_ne).comp s
        (differentiableAt_id.sub (differentiableAt_const 11))
    have hL_diff : DifferentiableAt ℂ
        (LSeries (fun n => OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSqArith n)) s := by
      have hopen : IsOpen {z : ℂ | LSeries.abscissaOfAbsConv
          (fun n => OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSqArith n) < z.re} :=
        isOpen_lt continuous_const (EReal.continuous_coe_iff.mpr Complex.continuous_re)
      have hmem : LSeries.abscissaOfAbsConv
          (fun n => OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSqArith n) <
          (s.re : EReal) :=
        habsc.trans_lt (EReal.coe_lt_coe_iff.mpr hs12)
      exact (LSeries_differentiableOn _).differentiableAt (hopen.mem_nhds hmem)
    have hden_ne : riemannZeta (s - 11) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs11_gt
    exact ((hz1.mul hL_diff).div hz2 hden_ne).differentiableWithinAt
  · intro s hs
    have hs12 : (12 : ℝ) < s.re := hs
    have h2s_gt : (1 : ℝ) < (2 * s - 22).re := by
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith
    have hs11_gt : (1 : ℝ) < (s - 11).re := by
      simp only [Complex.sub_re, Complex.re_ofNat]
      linarith
    dsimp [F]
    exact div_ne_zero
      (mul_ne_zero (riemannZeta_ne_zero_of_one_lt_re h2s_gt)
        (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSq_LSeries_ne_zero hs12))
      (riemannZeta_ne_zero_of_one_lt_re hs11_gt)
  · intro s hs
    have hs12 : (12 : ℝ) < s.re := lt_of_le_of_lt (le_max_left 12 σ₁) hs
    have hsσ₁ : σ₁ < s.re := lt_of_le_of_lt (le_max_right 12 σ₁) hs
    have hs11_gt : (1 : ℝ) < (s - 11).re := by
      simp only [Complex.sub_re, Complex.re_ofNat]; linarith
    have hden_ne : riemannZeta (s - 11) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs11_gt
    have hsq := OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.sqZeta22_LSeriesHasSum hs12
    have hsh := OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.shift11Zeta_LSeriesHasSum hs12
    have htau := OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSq_LSeriesSummable hs12
    have hsym := hσ₁ s hsσ₁
    have hlhs : LSeries
        (fun n => (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.sqZeta22Arith *
          OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSqArith) n) s =
        riemannZeta (2 * s - 22) *
          LSeries (fun n => OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSqArith n) s := by
      rw [ArithmeticFunction.LSeries_mul' hsq.LSeriesSummable htau, hsq.LSeries_eq]
    have hrhs : LSeries
        (fun n => (OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.shift11ZetaArith *
          OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.localSeriesArith
            OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.symPow2LocalSeries) n) s =
        riemannZeta (s - 11) *
          LSeries OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.symPow2Coeff s := by
      have hsym' : LSeriesSummable
          (fun n => OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.localSeriesArith
            OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.symPow2LocalSeries n) s := hsym
      rw [ArithmeticFunction.LSeries_mul' hsh.LSeriesSummable hsym', hsh.LSeries_eq]
      rfl
    have hconv := OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.global_convolution_identity
    have heq : riemannZeta (2 * s - 22) *
        LSeries (fun n => OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.tauSqArith n) s =
        riemannZeta (s - 11) *
          LSeries OMA.P_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.symPow2Coeff s := by
      rw [← hlhs, hconv, hrhs]
    dsimp [F]
    rw [div_eq_iff hden_ne]
    rw [mul_comm _ (riemannZeta (s - 11))]
    exact heq
