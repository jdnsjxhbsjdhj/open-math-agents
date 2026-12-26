import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1
import Mathlib.Analysis.Calculus.Deriv.Star

-- Credit: @bigdegenenergy

/-!
# Hecke-recurrence reduction of the Ramanujan-Petersson bound for Delta

We split the bound `((qExpansion 1 ModularForm.discriminant).coeff p).re ^ 2 <= 4 * p ^ 11`
into two independent statements:

* `H1`: the Hecke prime-power recurrence
  `c(p ^ (m + 2)) = c(p) * c(p ^ (m + 1)) - p ^ 11 * c(p ^ m)` for every prime `p`.
* `H2`: the sub-exponential prime-power growth bound
  `‖c(p ^ m)‖ ^ 2 ≤ C * ((1 + ε) * p ^ 11) ^ m` for every prime `p` and `ε > 0`.

If `c(p).re ^ 2 > 4 * p ^ 11` for some prime `p`, the characteristic quadratic
`X ^ 2 - |c(p).re| * X + p ^ 11` has distinct positive real roots `μ > ν > 0` with `μ ^ 2 > p ^ 11`.
Then `H1` gives `|c(p ^ m).re| = (μ ^ (m + 1) - ν ^ (m + 1)) / (μ - ν) ≥ μ ^ m`, so
`‖c(p ^ m)‖ ^ 2 ≥ (μ ^ 2) ^ m`, contradicting `H2` for small `ε > 0`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1

open UpperHalfPlane
open scoped ComplexConjugate Topology

/-- The Hecke prime-power recurrence for the q-expansion of the modular discriminant. -/
def H1 : Prop :=
  ∀ p : ℕ, Prime p → ∀ m : ℕ,
    (qExpansion 1 ModularForm.discriminant).coeff (p ^ (m + 2)) =
      (qExpansion 1 ModularForm.discriminant).coeff p *
        (qExpansion 1 ModularForm.discriminant).coeff (p ^ (m + 1)) -
      (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (p ^ m)

/-- Sub-exponential prime-power growth of the q-expansion coefficients of the modular discriminant. -/
def H2 : Prop :=
  ∀ p : ℕ, Prime p → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ m : ℕ,
    ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ m)‖ ^ 2 ≤
      C * ((1 + ε) * (p : ℝ) ^ 11) ^ m

private lemma iteratedDeriv_reflection (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_conj_conj, ← iteratedDeriv_succ]

private lemma discriminant_coeff_real (n : ℕ) :
    ((qExpansion 1 ModularForm.discriminant).coeff n).im = 0 := by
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
  rw [qExpansion_coeff, hlocal.iteratedDeriv_eq n]
  simp [hreal]

theorem main : H1 → H2 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1.H2 := by
  intro hrec hgrowth p hp
  by_contra hlt
  push Not at hlt
  set a : ℕ → ℝ := fun n => ((qExpansion 1 ModularForm.discriminant).coeff n).re
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos (Nat.prime_iff.mpr hp))
  set R : ℝ := (p : ℝ) ^ 11
  have hR_pos : 0 < R := pow_pos hp_pos 11
  have ha_rec : ∀ m : ℕ, a (p ^ (m + 2)) = a p * a (p ^ (m + 1)) - R * a (p ^ m) := by
    intro m
    have hc := congrArg Complex.re (hrec p hp m)
    simp only [Complex.sub_re, Complex.mul_re, discriminant_coeff_real, mul_zero, sub_zero] at hc
    have hpow : ((p : ℂ) ^ 11).re = R := by
      have : ((p : ℂ) ^ 11) = ((R : ℝ) : ℂ) := by dsimp [R]; push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hpow] at hc
    exact hc
  have ha1 : a 1 = 1 := by
    dsimp [a]
    rw [ModularForm.discriminant_qExpansion_coeff_one]
    simp
  set t : ℝ := |a p|
  set s : ℝ := if 0 ≤ a p then 1 else -1
  have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hs_mul : s * a p = t := by
    dsimp [s, t]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
  have ht_sq : 4 * R < t ^ 2 := by
    dsimp [t]
    rw [sq_abs]
    exact hlt
  have ht_pos : 0 < t := by
    nlinarith [abs_nonneg (a p)]
  set d : ℝ := Real.sqrt (t ^ 2 - 4 * R)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = t ^ 2 - 4 * R := Real.sq_sqrt (by linarith)
  set μ : ℝ := (t + d) / 2
  set ν : ℝ := (t - d) / 2
  have hμν_add : μ + ν = t := by dsimp [μ, ν]; ring
  have hμν_mul : μ * ν = R := by dsimp [μ, ν]; nlinarith [hd_sq]
  have hμ_gt_ν : ν < μ := by dsimp [μ, ν]; linarith
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hν_pos : 0 < ν := by nlinarith [hμν_mul]
  have hμ_sq_gt : R < μ ^ 2 := by nlinarith [hμν_mul]
  have hclosed : ∀ m : ℕ, (μ - ν) * (s ^ m * a (p ^ m)) = μ ^ (m + 1) - ν ^ (m + 1) := by
    have hpair : ∀ m : ℕ,
        (μ - ν) * (s ^ m * a (p ^ m)) = μ ^ (m + 1) - ν ^ (m + 1) ∧
        (μ - ν) * (s ^ (m + 1) * a (p ^ (m + 1))) = μ ^ (m + 2) - ν ^ (m + 2) := by
      intro m
      induction m with
      | zero =>
        constructor
        · simp [ha1]
        · simp only [zero_add, pow_one]
          rw [hs_mul, ← hμν_add]
          ring
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        rw [ha_rec k]
        have hstep : (μ - ν) * (s ^ (k + 2) * (a p * a (p ^ (k + 1)) - R * a (p ^ k))) =
            (s * a p) * ((μ - ν) * (s ^ (k + 1) * a (p ^ (k + 1)))) -
            R * s ^ 2 * ((μ - ν) * (s ^ k * a (p ^ k))) := by ring
        rw [hstep, hs_mul, hs_sq, ih.2, ih.1, ← hμν_add, ← hμν_mul]
        ring
    exact fun m => (hpair m).1
  have hlower : ∀ m : ℕ, (μ ^ 2) ^ m ≤ a (p ^ m) ^ 2 := by
    intro m
    have hνm : ν ^ m ≤ μ ^ m := pow_le_pow_left₀ hν_pos.le hμ_gt_ν.le m
    have h1 : (μ - ν) * μ ^ m ≤ μ ^ (m + 1) - ν ^ (m + 1) := by
      have : ν ^ (m + 1) ≤ ν * μ ^ m := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left hνm hν_pos.le
      rw [pow_succ']
      linarith
    have h2 : μ ^ m ≤ s ^ m * a (p ^ m) := by
      have hsub : 0 < μ - ν := by linarith
      nlinarith [hclosed m]
    have h3 : (μ ^ m) ^ 2 ≤ (s ^ m * a (p ^ m)) ^ 2 := by
      nlinarith [pow_nonneg hμ_pos.le m]
    have hsm : (s ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hs_sq, one_pow]
    calc (μ ^ 2) ^ m = (μ ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (s ^ m * a (p ^ m)) ^ 2 := h3
      _ = (s ^ m) ^ 2 * a (p ^ m) ^ 2 := mul_pow _ _ 2
      _ = a (p ^ m) ^ 2 := by rw [hsm, one_mul]
  set ε : ℝ := (μ ^ 2 - R) / (2 * R)
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := hgrowth p hp ε hε_pos
  have hB : (1 + ε) * R < μ ^ 2 := by
    dsimp [ε]
    field_simp
    linarith
  have hB_pos : 0 < (1 + ε) * R := by positivity
  set q : ℝ := μ ^ 2 / ((1 + ε) * R)
  have hq_gt : 1 < q := (one_lt_div hB_pos).mpr hB
  have hle_C : ∀ m : ℕ, q ^ m ≤ C := by
    intro m
    have hnorm : a (p ^ m) ^ 2 ≤ ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ m)‖ ^ 2 := by
      have hre := Complex.abs_re_le_norm ((qExpansion 1 ModularForm.discriminant).coeff (p ^ m))
      nlinarith [abs_nonneg (a (p ^ m)), sq_abs (a (p ^ m)),
        norm_nonneg ((qExpansion 1 ModularForm.discriminant).coeff (p ^ m))]
    have hbound : (μ ^ 2) ^ m ≤ C * ((1 + ε) * R) ^ m := (hlower m).trans (hnorm.trans (hC m))
    have hden_pos : 0 < ((1 + ε) * R) ^ m := pow_pos hB_pos m
    rw [show q ^ m = (μ ^ 2) ^ m / ((1 + ε) * R) ^ m by dsimp [q]; rw [div_pow]]
    exact (div_le_iff₀ hden_pos).mpr hbound
  have hbern : ∀ m : ℕ, 1 + (m : ℝ) * (q - 1) ≤ q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      push_cast
      have hq1 : 0 < q - 1 := by linarith
      have : (1 + (k : ℝ) * (q - 1)) * q ≤ q ^ k * q :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      rw [pow_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (q - 1)]
  obtain ⟨m, hm⟩ := exists_nat_gt (C / (q - 1))
  have hm1 : C < 1 + (m : ℝ) * (q - 1) := by
    have hq1 : 0 < q - 1 := by linarith
    have := (div_lt_iff₀ hq1).mp hm
    linarith
  linarith [hle_C m, hbern m]

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1
