import OMAStatements.S_mo_297054

/-!
Adapted under the MIT License from Mira-Cult/math, "Lean proof of the Krzyż coefficient conjecture"
(https://github.com/Mira-Cult/math/tree/85b63806bb4c38a7615f8bb7b33cc95835236d92/notes/analysis/krzyz/lean).
Original MIT License notice:
  Copyright (c) 2026 Mira and the respective contributors
  Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
  associated documentation files (the "Software"), to deal in the Software without restriction, including
  without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
  following conditions: The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.
Statement mo-297054 credited to @Dugongue.
This closed 5-file atomic reduction tree partitions the 150-module formal proof of Krzyż's conjecture
into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/

-- === MOD 0: Krzyz.Statement ===
noncomputable section
namespace Krzyz
public def Admissible (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ < 1
public def coeff (n : ℕ) (f : ℂ → ℂ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)
public def model (n : ℕ) (ζ ε z : ℂ) : ℂ :=
  ζ * Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))
public def IsRotation (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ ζ ε : ℂ, ‖ζ‖ = 1 ∧ ‖ε‖ = 1 ∧ Set.EqOn f (model n ζ ε) (Metric.ball 0 1)
public def IsExtremal (n : ℕ) (f : ℂ → ℂ) : Prop :=
  Admissible f ∧ ∀ g, Admissible g → ‖coeff n g‖ ≤ ‖coeff n f‖
public def Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ f, Admissible f →
    ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f)
end Krzyz
end

-- === MOD 1: Krzyz.Rotation ===
noncomputable section
namespace Krzyz
lemma mul_mem_disk {c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    c * z ∈ Metric.ball (0 : ℂ) 1 := by
  simp only [Metric.mem_ball, dist_zero_right, norm_mul] at hz ⊢
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc) hz
lemma coeff_scale {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {c : ℂ} (hc : ‖c‖ ≤ 1) (n : ℕ) :
    coeff n (fun z => f (c * z)) = c ^ n * coeff n f := by
  have hmap : Set.MapsTo (c * ·) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) :=
    fun _ hz => mul_mem_disk hc hz
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hu : UniqueDiffOn ℂ (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.uniqueDiffOn
  have he := iteratedDerivWithin_comp_const_smul (n := n) hzero hu
    (hf.contDiffOn Metric.isOpen_ball) c hmap
  have hd : DifferentiableOn ℂ (fun z => f (c * z)) (Metric.ball 0 1) :=
    hf.comp (by fun_prop) hmap
  rw [mul_zero, iteratedDerivWithin_eq_iteratedDeriv hu
    (hd.analyticOnNhd Metric.isOpen_ball 0 hzero).contDiffAt hzero,
    iteratedDerivWithin_eq_iteratedDeriv hu
    (hf.analyticOnNhd Metric.isOpen_ball 0 hzero).contDiffAt hzero, smul_eq_mul] at he
  unfold coeff
  rw [he, mul_div_assoc]
lemma coeff_rotate {f : ℂ → ℂ} (hf : Admissible f) (ζ : ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) (n : ℕ) :
    coeff n (fun z => ζ * f (c * z)) = ζ * (c ^ n * coeff n f) := by
  rw [← coeff_scale hf.1 hc.le]
  unfold coeff
  rw [iteratedDeriv_const_mul_field, mul_div_assoc]
lemma admissible_rotate {f : ℂ → ℂ} (hf : Admissible f)
    {ζ c : ℂ} (hζ : ‖ζ‖ = 1) (hc : ‖c‖ = 1) :
    Admissible (fun z => ζ * f (c * z)) := by
  have hm : Set.MapsTo (c * ·) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) :=
    fun _ hz => mul_mem_disk hc.le hz
  refine ⟨(differentiableOn_const ζ).mul (hf.1.comp (by fun_prop) hm), fun z hz => ?_⟩
  rw [norm_mul, hζ, one_mul]
  exact hf.2 _ (hm hz)
end Krzyz
end

-- === MOD 2: Krzyz.Normalize ===
noncomputable section
namespace Krzyz
public def Normalized (n : ℕ) (f : ℂ → ℂ) : Prop :=
  f 0 = (‖f 0‖ : ℂ) ∧ coeff n f = -(‖coeff n f‖ : ℂ)
public def exampleFn (n : ℕ) (z : ℂ) : ℂ := Complex.exp (-((1 + z ^ n) / (1 - z ^ n)))
lemma unit_nth_root {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ c ^ n = w := by
  obtain ⟨c, he⟩ := IsAlgClosed.exists_pow_nat_eq w hn
  refine ⟨c, ?_, he⟩
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (Nat.ne_of_gt hn)).mp
  rw [← norm_pow, he, hw, one_pow]
theorem exists_normalization {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsExtremal n f) (hp : 0 < ‖coeff n f‖) :
    ∃ ζ c : ℂ, ‖ζ‖ = 1 ∧ ‖c‖ = 1 ∧
      IsExtremal n (fun z => ζ * f (c * z)) ∧ Normalized n (fun z => ζ * f (c * z)) := by
  have h0 := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).1
  let ζ : ℂ := (‖f 0‖ : ℂ) / f 0
  have hζ : ‖ζ‖ = 1 := by
    unfold ζ
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self h0.ne']
  have hζ0 : ζ * f 0 = (‖f 0‖ : ℂ) := div_mul_cancel₀ _ (norm_pos_iff.mp h0)
  let w : ℂ := -(‖coeff n f‖ : ℂ) / (ζ * coeff n f)
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_mul,
      hζ, one_mul, div_self hp.ne']
  obtain ⟨c, hc, hc'⟩ := unit_nth_root hn hw
  have hcf : coeff n (fun z => ζ * f (c * z)) = -(‖coeff n f‖ : ℂ) := by
    rw [coeff_rotate hf.1 ζ hc, hc', mul_left_comm]
    exact div_mul_cancel₀ _ (mul_ne_zero (norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero))
        (norm_pos_iff.mp hp))
  have he : ‖coeff n (fun z => ζ * f (c * z))‖ = ‖coeff n f‖ := by
    rw [hcf, norm_neg, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  refine ⟨ζ, c, hζ, hc, ⟨admissible_rotate hf.1 hζ hc,
    fun g hg => (hf.2 g hg).trans_eq he.symm⟩, ?_, ?_⟩
  · simp only [mul_zero, hζ0, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  · rw [he, hcf]
theorem rotation_of_example {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ} {ζ c : ℂ}
    (hζ : ‖ζ‖ = 1) (hc : ‖c‖ = 1)
    (h : Set.EqOn (fun z => ζ * f (c * z)) (exampleFn n) (Metric.ball 0 1)) :
    IsRotation n f := by
  obtain ⟨d, hd, hd'⟩ := unit_nth_root (w := -1) hn (by simp)
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  refine ⟨ζ⁻¹, d * c⁻¹, by simp [hζ], by simp [hd, hi], fun z hz => ?_⟩
  have he := h (mul_mem_disk hi.le hz)
  have hcn := norm_pos_iff.mp (show 0 < ‖c‖ from hc.symm ▸ zero_lt_one)
  have hζn := norm_pos_iff.mp (show 0 < ‖ζ‖ from hζ.symm ▸ zero_lt_one)
  dsimp only at he
  rw [mul_inv_cancel_left₀ hcn] at he
  rw [← inv_mul_cancel_left₀ hζn (f z), he, model, mul_assoc d c⁻¹ z, mul_pow d, hd']
  simp [exampleFn, sub_eq_add_neg]
end Krzyz
end

-- === MOD 3: Krzyz.Roots ===
noncomputable section
namespace Krzyz
public def root (n : ℕ) (j : Fin n) : ℂ :=
  (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))) ^ j.val
private def rootBase (n : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))
private lemma rootBase_primitive {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitiveRoot (rootBase n) n := by
  apply Complex.isPrimitiveRoot_exp
  omega
lemma norm_root {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : ‖root n j‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  change ‖rootBase n ^ j.val‖ = 1
  rw [norm_pow, (rootBase_primitive hn).norm'_eq_one hn0, one_pow]
lemma root_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (root n) := by
  intro i j hij
  apply Fin.ext
  exact (rootBase_primitive hn).pow_inj i.isLt j.isLt (by simpa [root, rootBase] using hij)
lemma root_pow {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : root n j ^ n = 1 := by
  have hζ := rootBase_primitive hn
  calc
    root n j ^ n = (rootBase n ^ n) ^ j.val := by
      change (rootBase n ^ j.val) ^ n = (rootBase n ^ n) ^ j.val
      rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ = 1 := by simp [hζ.pow_eq_one]
lemma sum_root_pow {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 0 < k) (hk' : k < n) :
    ∑ j : Fin n, (root n j) ^ k = 0 := by
  let ζ := rootBase n
  have hζ := rootBase_primitive hn
  have hω : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hk'
  have hωpow : (ζ ^ k) ^ n = 1 := by
    rw [← pow_mul, Nat.mul_comm k n, pow_mul, hζ.pow_eq_one, one_pow]
  calc
    ∑ j : Fin n, (root n j) ^ k = ∑ j : Fin n, (ζ ^ k) ^ j.val := by
      apply Finset.sum_congr rfl
      intro j hj
      change (ζ ^ j.val) ^ k = (ζ ^ k) ^ j.val
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = ∑ i ∈ Finset.range n, (ζ ^ k) ^ i := Fin.sum_univ_eq_sum_range _ _
    _ = ((ζ ^ k) ^ n - 1) / (ζ ^ k - 1) := geom_sum_eq hω n
    _ = 0 := by simp [hωpow]
private lemma root_mul_z_ne_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin n) : root n j * z ≠ 1 := by
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hnorm : ‖root n j * z‖ = ‖z‖ := by rw [norm_mul, norm_root hn j, one_mul]
  intro h
  have h' := congrArg norm h
  rw [hnorm, norm_one] at h'
  linarith
private lemma zpow_ne_one {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : z ^ n ≠ 1 := by
  have hznorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hpow : ‖z‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg z) hznorm (by omega)
  intro h
  have h' : ‖z‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  linarith
private lemma finite_geom_root {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin n) :
    (1 - root n j * z) * (∑ k : Fin n, (root n j * z) ^ k.val) = 1 - z ^ n := by
  have htz : root n j * z ≠ 1 := root_mul_z_ne_one hn hz j
  have hpow : (root n j * z) ^ n = z ^ n := by rw [mul_pow, root_pow hn, one_mul]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq htz]
  rw [hpow]
  field_simp [htz]
  ring
private lemma sum_root_geometric {n : ℕ} (hn : 1 ≤ n) {z : ℂ} :
    ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) = (n : ℂ) := by
  have hmoment (k : Fin n) :
      ∑ j : Fin n, (root n j * z) ^ k.val = if k.val = 0 then (n : ℂ) else 0 := by
    calc
      ∑ j : Fin n, (root n j * z) ^ k.val =
          ∑ j : Fin n, root n j ^ k.val * z ^ k.val := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [mul_pow]
      _ = (∑ j : Fin n, root n j ^ k.val) * z ^ k.val := by rw [← Finset.sum_mul]
      _ = if k.val = 0 then (n : ℂ) else 0 := by
        by_cases hk : k.val = 0
        · simp [hk]
        · simp [hk, sum_root_pow hn (Nat.pos_of_ne_zero hk) k.isLt]
  calc
    ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) =
        ∑ k : Fin n, ∑ j : Fin n, (root n j * z) ^ k.val := Finset.sum_comm
    _ = ∑ k : Fin n, if k.val = 0 then (n : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hmoment k
    _ = n := by
      let k₀ : Fin n := ⟨0, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]
      · intro k hk hne
        have hk0 : k.val ≠ 0 := by
          intro heq
          exact hne (Fin.ext heq)
        simp [hk0]
      · simp [k₀]
private lemma sum_root_reciprocal {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ∑ j : Fin n, (1 - root n j * z)⁻¹ = (n : ℂ) / (1 - z ^ n) := by
  have hzn : z ^ n ≠ 1 := zpow_ne_one hn hz
  have hden : 1 - z ^ n ≠ 0 := sub_ne_zero.mpr hzn.symm
  calc
    ∑ j : Fin n, (1 - root n j * z)⁻¹ =
        ∑ j : Fin n, (∑ k : Fin n, (root n j * z) ^ k.val) / (1 - z ^ n) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hgeom := finite_geom_root hn hz j
      have hrootden : 1 - root n j * z ≠ 0 := sub_ne_zero.mpr (root_mul_z_ne_one hn hz j).symm
      field_simp [hden, hrootden]
      exact hgeom.symm
    _ = (∑ j : Fin n, ∑ k : Fin n, (root n j * z) ^ k.val) / (1 - z ^ n) := by
      rw [Finset.sum_div]
    _ = (n : ℂ) / (1 - z ^ n) := by rw [sum_root_geometric hn]
lemma average_kernel {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (∑ j : Fin n, ((1 / (n : ℝ) : ℝ) : ℂ) *
      ((1 + root n j * z) / (1 - root n j * z))) = (1 + z ^ n) / (1 - z ^ n) := by
  have hzn : z ^ n ≠ 1 := zpow_ne_one hn hz
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hcoef : ((1 / (n : ℝ) : ℝ) : ℂ) = (n : ℂ)⁻¹ := by
    push_cast
    simp only [one_div]
  have hkernel :
      ∑ j : Fin n, ((1 + root n j * z) / (1 - root n j * z)) =
        2 * ((n : ℂ) / (1 - z ^ n)) - n := by
    calc
      ∑ j : Fin n, ((1 + root n j * z) / (1 - root n j * z)) =
          ∑ j : Fin n, (2 * (1 - root n j * z)⁻¹ - 1) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hden : 1 - root n j * z ≠ 0 :=
          sub_ne_zero.mpr (root_mul_z_ne_one hn hz j).symm
        field_simp [hden]
        ring
      _ = 2 * ((n : ℂ) / (1 - z ^ n)) - n := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_root_reciprocal hn hz]
        simp
  rw [← Finset.mul_sum, hcoef, hkernel]
  field_simp [hnC, hzn]
  ring
end Krzyz
end

-- === MOD 4: Krzyz.Circle ===
noncomputable section
namespace Krzyz
open Filter Topology Complex
lemma derivative_on_real_axis {g : ℂ → ℂ} {d : ℂ} (hd : HasDerivAt g d 0)
    (h0 : g 0 = 0) (h : ∀ t : ℝ, 0 ≤ (g t).re ∧ (g t).im = 0) :
    d = 0 := by
  have hr : IsLocalMin (fun t : ℝ => (g t).re) 0 := by
    filter_upwards with t
    simpa only [ofReal_zero, h0, zero_re] using (h t).1
  have hi : IsLocalMin (fun t : ℝ => (I * g t).re) 0 := by
    filter_upwards with t
    simp only [ofReal_zero, h0, mul_zero, zero_re, I_mul_re, (h t).2, neg_zero, le_refl]
  have hc : HasDerivAt g d ((0 : ℝ) : ℂ) := by simpa using hd
  apply Complex.ext
  · exact hr.hasDerivAt_eq_zero hc.real_of_complex
  · simpa using hi.hasDerivAt_eq_zero (hc.const_mul I).real_of_complex
theorem double_zero (n : ℕ) (P : Polynomial ℂ) {z : ℂ} (hz : ‖z‖ = 1)
    (h0 : P.eval z = 0)
    (h : ∀ w : ℂ, ‖w‖ = 1 → ∃ r : ℝ, 0 ≤ r ∧ P.eval w = w ^ n * r) :
    P.derivative.eval z = 0 := by
  have zn : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; exact zero_lt_one)
  let u (t : ℂ) := z * Complex.exp (t * I)
  have hu : u 0 = z := by simp [u]
  have hunit (t : ℝ) : ‖u t‖ = 1 := by simp [u, hz, norm_exp_ofReal_mul_I]
  have hdu : HasDerivAt u (z * I) 0 := by
    simpa [u] using (((hasDerivAt_id' (0 : ℂ)).mul_const I).cexp.const_mul z)
  have hden : u 0 ^ n ≠ 0 := by rw [hu]; exact pow_ne_zero n zn
  have hd := ((P.hasDerivAt _).comp 0 hdu).fun_div (hdu.fun_pow n) hden
  have he := derivative_on_real_axis hd (by simp [hu, h0]) (by
    intro t
    obtain ⟨r, hr, hr'⟩ := h _ (hunit t)
    have hnz : u t ≠ 0 := norm_pos_iff.mp (by rw [hunit]; exact zero_lt_one)
    simp [hr', mul_div_cancel_left₀ _ (pow_ne_zero n hnz), hr])
  simpa [hu, h0, zn, pow_ne_zero n zn, Complex.I_ne_zero] using he
end Krzyz
end

-- === MOD 5: Krzyz.Zeros ===
noncomputable section
namespace Krzyz
public def trig (n : ℕ) (M : ℝ) (a : ℕ → ℂ) (z : ℂ) : ℝ :=
  M - 2 * (∑ k ∈ Finset.range n, a k * z ^ (k + 1)).re
public def trigPolynomial (n : ℕ) (M : ℝ) (a : ℕ → ℂ) : Polynomial ℂ :=
  Polynomial.C (M : ℂ) * Polynomial.X ^ n -
    ∑ k ∈ Finset.range n,
      (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
        Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1)))
lemma trigPolynomial_eval {n : ℕ} {M : ℝ} {a : ℕ → ℂ}
    {z : ℂ} (hz : ‖z‖ = 1) :
    (trigPolynomial n M a).eval z = z ^ n * (trig n M a z : ℂ) := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  have hpow {k : ℕ} (hk : k ∈ Finset.range n) : k + 1 ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  have hterm {k : ℕ} (hk : k ∈ Finset.range n) :
      z ^ n * (star (a k) * star (z ^ (k + 1))) =
        star (a k) * z ^ (n - (k + 1)) := by
    have hzstar : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
    calc
      z ^ n * (star (a k) * star (z ^ (k + 1))) =
          star (a k) * (z ^ n * (z ^ (k + 1))⁻¹) := by
        rw [star_pow, hzstar]
        simp [mul_assoc, mul_comm, inv_pow]
      _ = star (a k) * z ^ (n - (k + 1)) := by
        rw [← pow_sub₀ z hz0 (hpow hk)]
  have hsum₁ :
      (∑ k ∈ Finset.range n, a k * z ^ (n + k + 1)) =
        z ^ n * (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show n + k + 1 = n + (k + 1) by omega, pow_add]
    ring
  let B : ℂ := ∑ k ∈ Finset.range n, a k * z ^ (k + 1)
  have hsum₂ :
      (∑ k ∈ Finset.range n, star (a k) * z ^ (n - (k + 1))) =
        z ^ n * star B := by
    rw [show B = (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) by rfl, star_sum,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simpa [mul_comm, mul_left_comm, mul_assoc] using (hterm hk).symm
  have hre : B + star B = (2 * B.re : ℂ) := by
    simpa [Complex.ofReal_mul] using Complex.add_conj B
  unfold trigPolynomial trig
  rw [Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_add, Polynomial.eval_C_mul, Polynomial.eval_X_pow]
  rw [Finset.sum_add_distrib, hsum₁, hsum₂]
  have hB : (∑ k ∈ Finset.range n, a k * z ^ (k + 1)) = B := rfl
  rw [hB]
  push_cast
  rw [← hre]
  ring
theorem trigPolynomial_natDegree_le {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ) :
    (trigPolynomial n M a).natDegree ≤ 2 * n := by
  have hterm : ∀ k ∈ Finset.range n,
      (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
        Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))).natDegree ≤ 2 * n := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    calc
      _ ≤ max (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1)).natDegree
          (Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ ≤ 2 * n := max_le
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
        ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
  unfold trigPolynomial
  calc
    _ ≤ max (Polynomial.C (M : ℂ) * Polynomial.X ^ n).natDegree
        (∑ k ∈ Finset.range n,
          (Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
            Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1)))).natDegree :=
      Polynomial.natDegree_sub_le _ _
    _ ≤ 2 * n := max_le
      ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega))
      (Polynomial.natDegree_sum_le_of_forall_le (Finset.range n)
        (fun k => Polynomial.C (a k) * Polynomial.X ^ (n + k + 1) +
          Polynomial.C (star (a k)) * Polynomial.X ^ (n - (k + 1))) hterm)
private lemma conjugate_tail_sum_at_zero {n : ℕ} (hn : 1 ≤ n) (a : ℕ → ℂ) :
    (∑ k ∈ Finset.range n, star (a k) * (0 : ℂ) ^ (n - (k + 1))) =
      star (a (n - 1)) := by
  have hmem : n - 1 ∈ Finset.range n := by simp; omega
  rw [Finset.sum_eq_single (n - 1)]
  · simp [Nat.sub_add_cancel hn]
  · intro k hk hkn
    have hklt : k < n := Finset.mem_range.mp hk
    have hpos : 0 < n - (k + 1) := by omega
    simp [Nat.ne_of_gt hpos]
  · intro hnot
    exact (hnot hmem).elim
theorem trigPolynomial_eval_zero {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ) :
    (trigPolynomial n M a).eval 0 = -star (a (n - 1)) := by
  have hhead :
      (∑ k ∈ Finset.range n, a k * (0 : ℂ) ^ (n + k + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp
  unfold trigPolynomial
  rw [Polynomial.eval_sub, Polynomial.eval_C_mul, Polynomial.eval_X_pow,
    Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_add, Polynomial.eval_C_mul, Polynomial.eval_X_pow]
  rw [Finset.sum_add_distrib]
  rw [hhead, conjugate_tail_sum_at_zero hn]
  simp [Nat.ne_of_gt (by omega : 0 < n)]
theorem trigPolynomial_ne_zero {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ)
    (ha : a (n - 1) ≠ 0) : trigPolynomial n M a ≠ 0 := by
  intro h
  have heval := congrArg (fun p : Polynomial ℂ => p.eval 0) h
  rw [trigPolynomial_eval_zero hn M a] at heval
  simp [ha] at heval
theorem card_le_of_double_roots {n : ℕ} (p : Polynomial ℂ)
    (hpdeg : p.natDegree ≤ 2 * n) (hp0 : p ≠ 0) (S : Finset ℂ)
    (hS : ∀ z ∈ S, p.IsRoot z ∧ p.derivative.IsRoot z) : S.card ≤ n := by
  have hsub : S.val + S.val ≤ p.roots := by
    rw [Multiset.le_iff_count]
    intro z
    by_cases hz : z ∈ S
    · have hm : 1 < p.rootMultiplicity z :=
        (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp0).2 (hS z hz)
      have hzv : z ∈ S.val := by simpa using hz
      have hcount : S.val.count z = 1 :=
        Multiset.count_eq_one_of_mem S.nodup hzv
      have hdouble : (S.val + S.val).count z = 2 := by
        rw [Multiset.count_add, hcount]
      rw [hdouble, Polynomial.count_roots]
      omega
    · have hzv : z ∉ S.val := by simpa using hz
      simp [hzv]
  have hc := Multiset.card_le_card hsub
  simp only [Multiset.card_add, Finset.card_val] at hc
  have hc' := Polynomial.card_roots' p
  have htwice : 2 * S.card ≤ p.roots.card := by
    calc
      2 * S.card = S.card + S.card := by omega
      _ ≤ p.roots.card := hc
  omega
theorem unit_zero_count {n : ℕ} (hn : 1 ≤ n) (M : ℝ) (a : ℕ → ℂ)
    (ha : a (n - 1) ≠ 0) (h : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ trig n M a z)
    (S : Finset ℂ) (hs : ∀ z ∈ S, ‖z‖ = 1 ∧ trig n M a z = 0) : S.card ≤ n := by
  apply card_le_of_double_roots (trigPolynomial n M a) (trigPolynomial_natDegree_le hn M a)
    (trigPolynomial_ne_zero hn M a ha) S
  intro z hz
  obtain ⟨hu, he⟩ := hs z hz
  have h0 : (trigPolynomial n M a).eval z = 0 := by
    rw [trigPolynomial_eval hu, he, Complex.ofReal_zero, mul_zero]
  exact ⟨h0, double_zero n _ hu h0 (fun w hw => ⟨trig n M a w, h w hw,
    trigPolynomial_eval hw⟩)⟩
end Krzyz
end

-- === MOD 6: Krzyz.Atoms ===
noncomputable section
namespace Krzyz
public structure Atoms (N : ℕ) (f : ℂ → ℂ) where
  node : Fin N → ℂ
  distinct : Function.Injective node
  unit : ∀ j, ‖node j‖ = 1
  mass : Fin N → ℝ
  positive : ∀ j, 0 < mass j
  repr : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
    (-(∑ j, (mass j : ℂ) * ((1 + node j * z) / (1 - node j * z))))
variable {n N : ℕ} {f : ℂ → ℂ}
public def tau (n : ℕ) (f : ℂ → ℂ) : ℂ → ℝ :=
  trig n ‖coeff n f‖ (fun k => coeff (n - (k + 1)) f)
@[simp] lemma coeff_zero (f : ℂ → ℂ) : coeff 0 f = f 0 := by simp [coeff]
lemma mean_tau (hn : 1 ≤ n) (f : ℂ → ℂ) :
    ∑ j, tau n f (root n j) = (n : ℝ) * (‖coeff n f‖ - 2 * (f 0).re) := by
  have hsum :
      (∑ j : Fin n, ∑ k ∈ Finset.range n, coeff (n - (k + 1)) f * root n j ^ (k + 1)) =
      (n : ℂ) * f 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    obtain _ | m := n
    · omega
    rw [Finset.sum_range_succ]
    have hl (k) (hk : k ∈ Finset.range m) :
        coeff (m + 1 - (k + 1)) f * (∑ j, root (m + 1) j ^ (k + 1)) = 0 := by
      rw [sum_root_pow hn (Nat.succ_pos k) (Nat.succ_lt_succ (Finset.mem_range.mp hk)), mul_zero]
    rw [Finset.sum_eq_zero hl, zero_add]
    simp [root_pow hn, mul_comm]
  unfold tau trig
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum, hsum]
  simp [nsmul_eq_mul]
  ring
namespace Atoms
public def objective (a : Atoms N f) (n : ℕ) : ℝ := ∑ j, (a.mass j - 1 / (n : ℝ)) ^ 2
lemma equal_masses (a : Atoms N f) (h : a.objective n ≤ 0) :
    ∀ j, a.mass j = 1 / (n : ℝ) := by
  have hnonneg (j : Fin N) (_ : j ∈ Finset.univ) := sq_nonneg (a.mass j - 1 / (n : ℝ))
  have he := le_antisymm h (Finset.sum_nonneg hnonneg)
  intro j
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
    he j (Finset.mem_univ j)))
lemma eval_zero (a : Atoms n f) (hn : 1 ≤ n) (hm : ∀ i, a.mass i = 1 / (n : ℝ)) :
    f 0 = (Real.exp (-1) : ℂ) := by
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [a.repr 0 (Metric.mem_ball_self zero_lt_one), Complex.ofReal_exp]
  simp [hm, nsmul_eq_mul, hne]
lemma roots_vanish (a : Atoms n f) (hn : 1 ≤ n)
    (hm : ∀ i, a.mass i = 1 / (n : ℝ)) (he : ‖coeff n f‖ = 2 / Real.exp 1)
    (ht : ∀ z, ‖z‖ = 1 → 0 ≤ tau n f z) : ∀ j, tau n f (root n j) = 0 := by
  have hsum : ∑ j, tau n f (root n j) = 0 := by
    rw [mean_tau hn, a.eval_zero hn hm, he, Complex.ofReal_re, Real.exp_neg, div_eq_mul_inv,
      sub_self, mul_zero]
  exact fun j => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => ht _ (norm_root hn i))).mp
    hsum j (Finset.mem_univ _)
lemma nodes_eq_roots (a : Atoms n f) (hn : 1 ≤ n)
    (hs : ∀ i, tau n f (a.node i) = 0)
    (hr : ∀ j, tau n f (root n j) = 0)
    (hz : ∀ S : Finset ℂ, (∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0) → S.card ≤ n) :
    Finset.univ.image a.node = Finset.univ.image (root n) := by
  let A := Finset.univ.image a.node
  let R := Finset.univ.image (root n)
  have hA : A.card = n := by simp [A, Finset.card_image_of_injective _ a.distinct]
  have hR : R.card = n := by simp [R, Finset.card_image_of_injective _ (root_injective hn)]
  have hU : (A ∪ R).card ≤ n := by
    apply hz
    intro z h
    rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨a.unit i, hs i⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨norm_root hn j, hr j⟩
  exact (Finset.eq_of_subset_of_card_le Finset.subset_union_left (hU.trans_eq hA.symm)).trans
    (Finset.eq_of_subset_of_card_le Finset.subset_union_right (hU.trans_eq hR.symm)).symm
lemma eq_example_of_nodes (a : Atoms n f) (hn : 1 ≤ n)
    (hm : ∀ i, a.mass i = 1 / (n : ℝ))
    (he : Finset.univ.image a.node = Finset.univ.image (root n)) :
    Set.EqOn f (exampleFn n) (Metric.ball 0 1) := by
  intro z hz
  let H (w : ℂ) := ((1 / (n : ℝ) : ℝ) : ℂ) * ((1 + w * z) / (1 - w * z))
  have hav : (∑ j, H (a.node j)) = (1 + z ^ n) / (1 - z ^ n) := by
    rw [← Finset.sum_image (f := H) a.distinct.injOn, he,
      Finset.sum_image (f := H) (root_injective hn).injOn]
    exact average_kernel hn hz
  rw [a.repr z hz]
  simp_rw [hm]
  exact congrArg (fun w : ℂ => Complex.exp (-w)) hav
end Atoms
end Krzyz
end

-- === MOD 7: Krzyz.Kernel ===
noncomputable section
open Filter
open scoped Topology
namespace Krzyz
public def herglotz (u z : ℂ) : ℂ := (1 + u * z) / (1 - u * z)
lemma coeff_add {n : ℕ} {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) :
    coeff n (fun z => f z + g z) = coeff n f + coeff n g := by
  have hi := iteratedDeriv_add (n := n) hf.contDiffAt hg.contDiffAt
  change iteratedDeriv n (f + g) 0 / (n.factorial : ℂ) = _
  rw [hi]
  simp only [coeff]
  ring
lemma coeff_const_mul (n : ℕ) (u : ℂ) (f : ℂ → ℂ) :
    coeff n (fun z => u * f z) = u * coeff n f := by
  have hi := iteratedDeriv_const_mul_field (n := n) (x := (0 : ℂ)) u f
  dsimp [coeff]
  rw [hi]
  ring
lemma coeff_id_mul_shift (n : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    coeff (n + 1) (fun z => z * g z) = coeff n g := by
  unfold coeff
  have hpow : ContDiffAt ℂ (n + 1) (fun z : ℂ => z ^ 1) 0 := by fun_prop
  rw [show (fun z : ℂ => z * g z) = (fun z => z ^ 1) * g by
    funext z; simp]
  rw [iteratedDeriv_mul hpow hg.contDiffAt]
  simp only [iteratedDeriv_fun_pow_zero]
  simp [Nat.factorial_succ]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
lemma herglotz_analyticAt (u : ℂ) : AnalyticAt ℂ (herglotz u) 0 := by
  have hnum : AnalyticAt ℂ (fun z : ℂ => 1 + u * z) 0 := by fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => 1 - u * z) 0 := by fun_prop
  have hden0 : (fun z : ℂ => 1 - u * z) 0 ≠ 0 := by simp
  change AnalyticAt ℂ ((fun z : ℂ => 1 + u * z) / (fun z => 1 - u * z)) 0
  exact hnum.div hden hden0
lemma herglotz_mul_identity_eventually {u : ℂ} {f : ℂ → ℂ} :
    (fun z => herglotz u z * f z) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => f z + u * z * (f z + herglotz u z * f z)) := by
  have hc : ContinuousAt (fun z : ℂ => 1 - u * z) 0 := by fun_prop
  have hn : ∀ᶠ z : ℂ in 𝓝 0, 1 - u * z ≠ 0 := hc.eventually_ne (by simp)
  filter_upwards [hn] with z hz
  simp only [herglotz]
  field_simp [hz]
  ring
lemma coeff_recurrence (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (u : ℂ) :
    coeff (n + 1) (fun z => herglotz u z * f z) =
      coeff (n + 1) f + u * (coeff n f + coeff n (fun z => herglotz u z * f z)) := by
  let H : ℂ → ℂ := fun z => herglotz u z * f z
  have hH : AnalyticAt ℂ H 0 := by
    dsimp [H]
    exact (herglotz_analyticAt u).mul hf
  have hsum : AnalyticAt ℂ (fun z => f z + H z) 0 := hf.add hH
  have hscale : AnalyticAt ℂ (fun z => u * z * (f z + H z)) 0 := by
    have hu : AnalyticAt ℂ (fun z : ℂ => u * z) 0 := analyticAt_const.mul analyticAt_id
    exact hu.mul hsum
  have hmain :
      coeff (n + 1) H = coeff (n + 1) f + coeff (n + 1) (fun z => u * z * (f z + H z)) := by
    have hi := herglotz_mul_identity_eventually (u := u) (f := f)
    have hiter := hi.iteratedDeriv_eq (n + 1)
    have hiter' : iteratedDeriv (n + 1) H 0 =
        iteratedDeriv (n + 1) (fun z => f z + u * z * (f z + H z)) 0 := by
      simpa [H] using hiter
    unfold coeff
    rw [hiter', iteratedDeriv_fun_add hf.contDiffAt hscale.contDiffAt, add_div]
  have hzshift :
      coeff (n + 1) (fun z => u * z * (f z + H z)) =
        u * coeff n (fun z => f z + H z) := by
    have hfn : (fun z : ℂ => u * z * (f z + H z)) =
        (fun z => u * (z * (f z + H z))) := by funext z; ring
    rw [hfn, coeff_const_mul]
    exact congrArg (fun c : ℂ => u * c) (coeff_id_mul_shift n hsum)
  rw [hzshift, coeff_add hf hH] at hmain
  simpa [H] using hmain
theorem coeff_herglotz_mul (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (u : ℂ) :
    coeff n (fun z => herglotz u z * f z) =
      coeff n f + 2 * ∑ k ∈ Finset.range n,
        coeff (n - (k + 1)) f * u ^ (k + 1) := by
  induction n with
  | zero =>
      simp [coeff, herglotz]
  | succ n ih =>
      rw [coeff_recurrence n hf u, ih]
      have hsum :
          (∑ k ∈ Finset.range (n + 1),
            coeff ((n + 1) - (k + 1)) f * u ^ (k + 1)) =
          coeff n f * u + ∑ k ∈ Finset.range n,
            coeff (n - (k + 1)) f * u ^ (k + 2) := by
        rw [Finset.sum_range_succ']
        simp [Nat.succ_sub_succ_eq_sub, Nat.add_comm, Nat.add_left_comm]
        ring
      rw [hsum]
      simp_rw [show ∀ k : ℕ, coeff (n - (k + 1)) f * u ^ (k + 2) =
          (coeff (n - (k + 1)) f * u ^ (k + 1)) * u from
        fun k => by rw [pow_succ u (k + 1), mul_assoc]]
      rw [← Finset.sum_mul]
      ring
end Krzyz
end

-- === MOD 8: Krzyz.Phase ===
noncomputable section
namespace Krzyz.Phase
open Complex
open scoped ComplexConjugate
variable {n N : ℕ} {f : ℂ → ℂ}
public def lift (n : ℕ) (z : ℂ) : ℂ := exp (I * z / (n : ℂ))
public def period (n : ℕ) : ℝ := 2 * Real.pi * n
lemma lift_deriv (n : ℕ) (z : ℂ) :
    HasDerivAt (lift n) (lift n z * (I / n)) z := by
  simpa only [mul_one] using! ((((hasDerivAt_id' z).const_mul I).div_const (n : ℂ)).cexp)
lemma lift_norm (n : ℕ) (z : ℂ) : ‖lift n z‖ = Real.exp (-z.im / n) := by
  rw [lift, norm_exp, ← Complex.ofReal_natCast, div_ofReal_re, I_mul_re]
lemma lift_periodic (hn : 1 ≤ n) (z : ℂ) : lift n (z + period n) = lift n z := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  unfold lift
  have he : I * (z + (period n : ℂ)) / n = I * z / n + 2 * (Real.pi : ℂ) * I := by
    unfold period
    push_cast
    field_simp
  rw [he, Complex.exp_add, exp_two_pi_mul_I, mul_one]
lemma lift_disk (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    lift n z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, lift_norm, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hz) (by positivity)
lemma lift_norm_ne_one (hn : 1 ≤ n) {z : ℂ} (hz : z.im ≠ 0) : ‖lift n z‖ ≠ 1 := by
  rw [lift_norm, Ne, Real.exp_eq_one_iff]
  exact div_ne_zero (neg_ne_zero.mpr hz) (by positivity)
public def term (n : ℕ) (v z : ℂ) : ℂ := herglotz v (lift n z)
lemma term_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (term n v)
      (2 * (v * lift n z) * (I / n) / (1 - v * lift n z) ^ 2) z := by
  have hd := (lift_deriv n z).const_mul v
  have he := (hd.const_add 1).fun_div (hd.const_sub 1) (sub_ne_zero.mpr h.symm)
  exact (he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv (by ring)
public def Y (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  I * ∑ j, (a.mass j : ℂ) * term n (a.node j) z
public def Q (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ := z - Y a n z
public def slope (a : Atoms N f) (n : ℕ) (w : ℂ) : ℂ :=
  (∑ j, (a.mass j : ℂ) * (-2 * (a.node j * w) / (1 - a.node j * w) ^ 2)) - n
public def RegularAt (a : Atoms N f) (n : ℕ) (z : ℂ) : Prop :=
  ∀ j, a.node j * lift n z ≠ 1
variable (a : Atoms N f)
theorem phase_eq (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    exp (I * Y a n z) = f (lift n z) := by
  rw [a.repr _ (lift_disk hn hz), Y, ← mul_assoc, I_mul_I, neg_one_mul]
  rfl
theorem periodic (hn : 1 ≤ n) (z : ℂ) : Q a n (z + period n) = Q a n z + period n := by
  simp only [Q, Y, term, lift_periodic hn]
  ring
theorem hasDerivAt_Q {z : ℂ} (hn : 1 ≤ n) (hz : RegularAt a n z) :
    HasDerivAt (Q a n) (-(slope a n (lift n z)) / n) z := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (term_deriv (hz j)).const_mul (a.mass j : ℂ))
  have he := (hasDerivAt_id' z).fun_sub (hd.const_mul I)
  refine he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv ?_
  symm
  unfold slope
  rw [neg_sub, sub_div, div_self hn0, Finset.sum_div, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (I * I) * ((a.mass j : ℂ) * (2 * (a.node j * lift n z) /
          (1 - a.node j * lift n z) ^ 2)) / n := by rw [I_mul_I]; ring
    _ = _ := by ring
lemma regular_nonreal {z : ℂ} (hn : 1 ≤ n) (hz : z.im ≠ 0) : RegularAt a n z := by
  intro j he
  have h := congrArg norm he
  rw [norm_mul, a.unit j, one_mul, norm_one] at h
  exact lift_norm_ne_one hn hz h
theorem nonreal_deriv_ne_zero (hn : 1 ≤ n)
    (hroots : ∀ w, slope a n w = 0 → ‖w‖ = 1)
    {z : ℂ} (hz : z.im ≠ 0) : deriv (Q a n) z ≠ 0 := by
  rw [(hasDerivAt_Q a hn (regular_nonreal a hn hz)).deriv]
  exact div_ne_zero (neg_ne_zero.mpr (fun h => lift_norm_ne_one hn hz (hroots _ h)))
    (by exact_mod_cast Nat.ne_of_gt hn)
lemma analytic_lift (n : ℕ) (z : ℂ) : AnalyticAt ℂ (lift n) z := by
  unfold lift
  have hI : AnalyticAt ℂ (fun z : ℂ => I * z) z := analyticAt_const.mul analyticAt_id
  simpa only [div_eq_mul_inv] using
    (hI.fun_mul (analyticAt_const (v := (n : ℂ)⁻¹))).cexp'
lemma analytic_term {z v : ℂ} (hv : v * lift n z ≠ 1) : AnalyticAt ℂ (term n v) z := by
  have hm : AnalyticAt ℂ (fun z => v * lift n z) z := analyticAt_const.mul (analytic_lift n z)
  exact (analyticAt_const.add hm).div (analyticAt_const.sub hm) (sub_ne_zero.mpr hv.symm)
lemma analytic_Q {z : ℂ} (hz : RegularAt a n z) : AnalyticAt ℂ (Q a n) z := by
  have hs : AnalyticAt ℂ (fun z => ∑ j, (a.mass j : ℂ) * term n (a.node j) z) z :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul (analytic_term (hz j)))
  exact analyticAt_id.sub (analyticAt_const.mul hs)
lemma conj_lift (n : ℕ) (z : ℂ) : conj (lift n z) = (lift n (conj z))⁻¹ := by
  simp [lift, ← exp_conj, ← exp_neg, neg_div]
lemma conj_term {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (z : ℂ) :
    conj (term n v z) = -term n v (conj z) := by
  have hv0 := norm_pos_iff.mp (show 0 < ‖v‖ from hv.symm ▸ zero_lt_one)
  have hnz : v * lift n (conj z) ≠ 0 := mul_ne_zero hv0 (exp_ne_zero _)
  simp only [term, herglotz, map_div₀, map_add, map_one, map_mul, map_sub, conj_lift,
    ← inv_eq_conj hv, ← mul_inv]
  rw [← mul_div_mul_right _ _ hnz, add_mul, sub_mul, one_mul, inv_mul_cancel₀ hnz,
    add_comm _ (1 : ℂ), ← neg_sub, div_neg]
theorem conj_Q (n : ℕ) (z : ℂ) : Q a n (conj z) = conj (Q a n z) := by
  simp only [Q, Y, map_sub, map_mul, map_sum, Complex.conj_I, Complex.conj_ofReal,
    conj_term (a.unit _), mul_neg, Finset.sum_neg_distrib, neg_mul, neg_neg]
end Krzyz.Phase
end

-- === MOD 9: Krzyz.Variation ===
noncomputable section
open Filter Topology
namespace Krzyz
public def vary (K f : ℂ → ℂ) (t z : ℂ) : ℂ := Complex.exp (-t * K z) * f z
variable {K f : ℂ → ℂ}
@[simp] lemma vary_zero (K f : ℂ → ℂ) : vary K f 0 = f := by
  ext z
  simp [vary]
lemma analytic_vary (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    AnalyticAt ℂ (vary K f t) 0 :=
  ((analyticAt_const.mul hK).cexp').mul hf
lemma derive_vary (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) (t : ℂ) :
    iteratedDeriv (n+1) (vary K f t) 0 =
      iteratedDeriv n (vary K (deriv f) t) 0 -
        t * iteratedDeriv n (vary K (fun z => deriv K z * f z) t) 0 := by
  have hd : deriv (vary K f t) =ᶠ[𝓝 0] fun z =>
      vary K (deriv f) t z - t * vary K (fun w => deriv K w * f w) t z := by
    filter_upwards [hK.eventually_analyticAt, hf.eventually_analyticAt] with z hz hfz
    have h := ((hz.differentiableAt.hasDerivAt.const_mul (-t)).cexp).fun_mul
      hfz.differentiableAt.hasDerivAt
    unfold vary
    rw [h.deriv]
    ring
  have h1 := analytic_vary hK hf.deriv t
  have h2 := analytic_vary hK (hK.deriv.fun_mul hf) t
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n, iteratedDeriv_fun_sub h1.contDiffAt
    ((analyticAt_const (v := t)).fun_mul h2).contDiffAt, iteratedDeriv_const_mul_field]
lemma vary_derivative (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) :
    HasDerivAt (fun t => iteratedDeriv n (vary K f t) 0)
      (-iteratedDeriv n (fun z => K z * f z) 0) (0 : ℂ) := by
  induction n generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    have h := (((hasDerivAt_id' (0 : ℂ)).neg.mul_const (K 0)).cexp).mul_const (f 0)
    simpa [vary] using h
  | succ n ih =>
    have hd : deriv (fun z => K z * f z) =ᶠ[𝓝 0] fun z =>
        deriv K z * f z + K z * deriv f z := by
      filter_upwards [hK.eventually_analyticAt, hf.eventually_analyticAt] with z hz hfz
      exact (hz.differentiableAt.hasDerivAt.fun_mul hfz.differentiableAt.hasDerivAt).deriv
    have h := (ih hf.deriv).fun_sub
      ((hasDerivAt_id' (0 : ℂ)).fun_mul (ih (hK.deriv.fun_mul hf)))
    simp only [one_mul, zero_mul, add_zero, vary_zero] at h
    simp_rw [derive_vary n hK hf]
    rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n,
      iteratedDeriv_fun_add (hK.deriv.fun_mul hf).contDiffAt (hK.fun_mul hf.deriv).contDiffAt]
    refine h.congr_deriv ?_
    ring
theorem coeff_vary_derivative (n : ℕ) (hK : AnalyticAt ℂ K 0) (hf : AnalyticAt ℂ f 0) :
    HasDerivAt (fun t => coeff n (vary K f t))
      (-coeff n (fun z => K z * f z)) (0 : ℂ) := by
  simpa only [coeff, neg_div] using (vary_derivative n hK hf).div_const (n.factorial : ℂ)
end Krzyz
end

-- === MOD 10: Krzyz.Model ===
noncomputable section
namespace Krzyz
private def core (w : ℂ) : ℂ := Complex.exp (-((1 - w) / (1 + w)))
private lemma core_analytic : AnalyticAt ℂ core 0 := by
  unfold core
  apply AnalyticAt.cexp'
  apply AnalyticAt.neg
  apply AnalyticAt.div
  · exact analyticAt_const.sub analyticAt_id
  · exact analyticAt_const.add analyticAt_id
  · norm_num
private lemma core_deriv : deriv core 0 = Complex.exp (-1) * 2 := by
  have hnum : HasDerivAt (fun w : ℂ => 1 - w) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ => 1 + w) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)
  have hq : HasDerivAt (fun w : ℂ => (1 - w) / (1 + w)) (-2) 0 :=
    (hnum.fun_div hden (by norm_num)).congr_deriv (by norm_num)
  have hexp : HasDerivAt (fun w : ℂ => -((1 - w) / (1 + w))) 2 0 :=
    hq.fun_neg.congr_deriv (by norm_num)
  have h := HasDerivAt.comp (x := (0 : ℂ))
    (hh₂ := by simpa using (Complex.hasDerivAt_exp (-1 : ℂ))) hexp
  unfold core
  exact h.deriv
lemma cayley_re_pos {w : ℂ} (hw : ‖w‖ < 1) :
    0 < ((1 - w) / (1 + w)).re := by
  have hden : 1 + w ≠ 0 := by
    intro hz
    have hw' : w = -1 := (add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using hz))
    rw [hw'] at hw
    simp at hw
  have hdenSq : Complex.normSq (1 + w) ≠ 0 :=
    (Complex.normSq_pos.mpr hden).ne'
  have hformula : ((1 - w) / (1 + w)).re =
      (1 - Complex.normSq w) / Complex.normSq (1 + w) := by
    rw [Complex.div_re]
    simp only [Complex.one_re, Complex.one_im, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.normSq_apply]
    field_simp
    ring
  rw [hformula]
  apply div_pos
  · have hsquare : Complex.normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
    rw [hsquare]
    nlinarith [norm_nonneg w]
  · exact Complex.normSq_pos.mpr hden
private lemma pow_norm_lt_one {n : ℕ} (hn : 1 ≤ n) {ε z : ℂ}
    (hε : ‖ε‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(ε * z) ^ n‖ < 1 := by
  rw [norm_pow]
  apply pow_lt_one₀
  · positivity
  · rw [norm_mul, hε]
    have hz' : dist z 0 < 1 := Metric.mem_ball.mp hz
    simpa [dist_zero_right] using hz'
  · omega
private lemma model_diff_at {n : ℕ} (hn : 1 ≤ n) {ζ ε z : ℂ}
    (hε : ‖ε‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableAt ℂ (model n ζ ε) z := by
  have hp : DifferentiableAt ℂ (fun z : ℂ => (ε * z) ^ n) z := by fun_prop
  have hden : 1 + (ε * z) ^ n ≠ 0 := by
    intro h
    have hw : (ε * z) ^ n = -1 :=
      add_eq_zero_iff_eq_neg.mp (by simpa [add_comm] using h)
    have hnrm : ‖(ε * z) ^ n‖ = 1 := by rw [hw]; simp
    have hlt := pow_norm_lt_one hn hε hz
    linarith
  have he : DifferentiableAt ℂ (fun z : ℂ =>
      Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))) z := by
    fun_prop
  change DifferentiableAt ℂ (fun z => ζ *
      Complex.exp (-((1 - (ε * z) ^ n) / (1 + (ε * z) ^ n)))) z
  exact (differentiableAt_const ζ).mul he
theorem model_admissible {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ}
    (hζ : ‖ζ‖ = 1) (hε : ‖ε‖ = 1) : Admissible (model n ζ ε) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (model_diff_at hn hε hz).differentiableWithinAt
  · intro z hz
    let w : ℂ := (ε * z) ^ n
    have hw : ‖w‖ < 1 := pow_norm_lt_one hn hε hz
    have hq : 0 < ((1 - w) / (1 + w)).re := cayley_re_pos hw
    have hnorm : ‖model n ζ ε z‖ = Real.exp (-((1 - w) / (1 + w)).re) := by
      simp [model, w, Complex.norm_exp, hζ]
    rw [hnorm]
    exact ⟨Real.exp_pos _, (Real.exp_lt_one_iff).2 (by linarith)⟩
private lemma core_slope_formula {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ} :
    coeff n (model n ζ ε) = ζ * ε ^ n * (Complex.exp (-1) * 2) := by
  let G : ℂ → ℂ := fun z => dslope core 0 ((ε * z) ^ n)
  have hcore : AnalyticAt ℂ core 0 := core_analytic
  rcases hcore with ⟨p, hp⟩
  have hGanalytic : AnalyticAt ℂ (dslope core 0) 0 :=
    hp.has_fpower_series_dslope_fslope.analyticAt
  have hG : ContDiffAt ℂ n G 0 := by
    have hpoly : ContDiffAt ℂ n (fun z : ℂ => (ε * z) ^ n) 0 := by fun_prop
    change ContDiffAt ℂ n ((dslope core 0) ∘ (fun z : ℂ => (ε * z) ^ n)) 0
    have hzero : (ε * (0 : ℂ)) ^ n = 0 := by
      simp [Nat.ne_of_gt (by omega : 0 < n)]
    have hg0 : ContDiffAt ℂ n (dslope core 0) ((ε * (0 : ℂ)) ^ n) := by
      rw [hzero]
      exact hGanalytic.contDiffAt
    exact ContDiffAt.comp 0 hg0 hpoly
  have hpow : ContDiffAt ℂ n (fun z : ℂ => (ε * z) ^ n) 0 := by fun_prop
  have hds : G 0 = Complex.exp (-1) * 2 := by
    change dslope core 0 ((ε * (0 : ℂ)) ^ n) = _
    rw [show (ε * (0 : ℂ)) ^ n = 0 by simp [Nat.ne_of_gt (by omega : 0 < n)],
      dslope_same, core_deriv]
  have hformula : iteratedDeriv n (fun z : ℂ =>
      core ((ε * z) ^ n)) 0 = ε ^ n * (n.factorial : ℂ) *
        (Complex.exp (-1) * 2) := by
    have hfac : ∀ z : ℂ, core ((ε * z) ^ n) = core 0 +
        (ε * z) ^ n * G z := by
      intro z
      change core ((ε * z) ^ n) = core 0 +
        (ε * z) ^ n * dslope core 0 ((ε * z) ^ n)
      calc
        core ((ε * z) ^ n) = core 0 +
            (core ((ε * z) ^ n) - core 0) := by ring
        _ = core 0 + (ε * z) ^ n * dslope core 0 ((ε * z) ^ n) := by
          congr 1
          simpa [smul_eq_mul] using
            (sub_smul_dslope core 0 ((ε * z) ^ n)).symm
    have hconst : 0 < n := by omega
    rw [show (fun z : ℂ => core ((ε * z) ^ n)) =
        (fun z => core 0 + (ε * z) ^ n * G z) by funext z; exact hfac z]
    rw [iteratedDeriv_const_add hconst]
    change iteratedDeriv n ((fun z : ℂ => (ε * z) ^ n) * G) 0 = _
    rw [iteratedDeriv_mul hpow hG]
    have hpolyDeriv : ∀ i : ℕ,
        iteratedDeriv i (fun z : ℂ => (ε * z) ^ n) 0 =
          ε ^ n * iteratedDeriv i (fun z : ℂ => z ^ n) 0 := by
      intro i
      rw [show (fun z : ℂ => (ε * z) ^ n) =
          (fun z => ε ^ n * z ^ n) by funext z; rw [mul_pow]]
      exact iteratedDeriv_const_mul_field (ε ^ n) (fun z : ℂ => z ^ n)
    simp only [hpolyDeriv, iteratedDeriv_fun_pow_zero]
    simp [hds]
  unfold coeff
  rw [show (model n ζ ε) = (fun z => ζ * core ((ε * z) ^ n)) by
    funext z; rfl]
  rw [iteratedDeriv_const_mul_field ζ (fun z => core ((ε * z) ^ n)), hformula]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hfac]
theorem model_coeff_formula {n : ℕ} (hn : 1 ≤ n) {ζ ε : ℂ} :
    coeff n (model n ζ ε) = ζ * ε ^ n * (Complex.exp (-1) * 2) :=
  core_slope_formula hn
theorem norm_coeff_of_rotation {n : ℕ} (hn : 1 ≤ n) {f : ℂ → ℂ}
    (hf : IsRotation n f) : ‖coeff n f‖ = 2 / Real.exp 1 := by
  rcases hf with ⟨ζ, ε, hζ, hε, hEq⟩
  have hderiv : iteratedDeriv n f 0 = iteratedDeriv n (model n ζ ε) 0 := by
    have hlocal := hEq.iteratedDeriv_of_isOpen Metric.isOpen_ball n
    exact hlocal (by simp : (0 : ℂ) ∈ Metric.ball 0 1)
  have hcoeff : coeff n f = coeff n (model n ζ ε) := by
    unfold coeff
    rw [hderiv]
  have hunit : ‖ε ^ n‖ = 1 := by rw [norm_pow, hε, one_pow]
  rw [hcoeff, model_coeff_formula hn]
  calc
    ‖ζ * ε ^ n * (Complex.exp (-1) * 2)‖ = Real.exp (-1) * 2 := by
      simp [hζ, hunit, Complex.norm_exp]
    _ = 2 / Real.exp 1 := by rw [Real.exp_neg]; ring
end Krzyz
end

-- === MOD 11: Krzyz.Stationary ===
noncomputable section
open Topology Filter Set
namespace Krzyz
variable {n N : ℕ} {u z : ℂ} {f : ℂ → ℂ}
lemma disk_norm_mul (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖u * z‖ < 1 := by
  simpa only [Metric.mem_ball, dist_zero_right] using mul_mem_disk hu.le hz
lemma herglotz_re_pos (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 < (herglotz u z).re := by
  have h : ‖-(u * z)‖ < 1 := by rw [norm_neg]; exact disk_norm_mul hu hz
  simpa [herglotz, sub_eq_add_neg] using cayley_re_pos h
lemma herglotz_diff (hu : ‖u‖ = 1) :
    DifferentiableOn ℂ (herglotz u) (Metric.ball 0 1) := by
  intro z hz
  have hden : 1 - u * z ≠ 0 := sub_ne_zero.mpr (by
    intro he
    have h := disk_norm_mul hu hz
    rw [← he, norm_one] at h
    exact (lt_irrefl _ h))
  unfold herglotz
  apply DifferentiableAt.differentiableWithinAt
  fun_prop
lemma vary_diff (hu : ‖u‖ = 1) (hf : Admissible f) (t : ℝ) :
    DifferentiableOn ℂ (vary (herglotz u) f t) (Metric.ball 0 1) :=
  (((differentiableOn_const _).mul (herglotz_diff hu)).cexp).mul hf.1
lemma vary_norm (u : ℂ) (f : ℂ → ℂ) (t : ℝ) (z : ℂ) :
    ‖vary (herglotz u) f t z‖ = Real.exp (-t * (herglotz u z).re) * ‖f z‖ := by
  simp [vary, Complex.norm_exp]
theorem vary_admissible (hu : ‖u‖ = 1) (hf : Admissible f) {t : ℝ} (ht : 0 ≤ t) :
    Admissible (vary (herglotz u) f t) := by
  refine ⟨vary_diff hu hf t, fun z hz => ?_⟩
  rw [vary_norm]
  have h := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (herglotz_re_pos hu hz).le)
  exact ⟨mul_pos (Real.exp_pos _) (hf.2 z hz).1,
    (mul_le_of_le_one_left (norm_nonneg _) h).trans_lt (hf.2 z hz).2⟩
lemma Atoms.vary_admissible_at_node (a : Atoms N f) (hf : Admissible f)
    (i : Fin N) {t : ℝ} (ht : -a.mass i < t) :
    Admissible (vary (herglotz (a.node i)) f t) := by
  refine ⟨vary_diff (a.unit i) hf t, fun z hz => ?_⟩
  rw [vary_norm, a.repr z hz, Complex.norm_exp, ← Real.exp_add, Complex.neg_re, Complex.re_sum]
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h : a.mass i * (herglotz (a.node i) z).re ≤
      ∑ j, a.mass j * (herglotz (a.node j) z).re :=
    Finset.single_le_sum (f := fun j => a.mass j * (herglotz (a.node j) z).re)
      (fun j _ => (mul_pos (a.positive j) (herglotz_re_pos (a.unit j) hz)).le)
      (Finset.mem_univ i)
  rw [← sub_eq_add_neg]
  exact sub_neg.mpr ((mul_lt_mul_of_pos_right (neg_lt.mp ht)
    (herglotz_re_pos (a.unit i) hz)).trans_le h)
public def trial (n : ℕ) (u : ℂ) (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  (coeff n (vary (herglotz u) f t)).re
lemma trial_deriv (hu : ‖u‖ = 1) (hf : Admissible f) (h : Normalized n f) :
    HasDerivAt (trial n u f) (tau n f u) 0 := by
  have hz := Metric.mem_ball_self (x := (0 : ℂ)) (show (0 : ℝ) < 1 from zero_lt_one)
  have hc := coeff_herglotz_mul n (hf.1.analyticOnNhd Metric.isOpen_ball 0 hz) u
  have hd := coeff_vary_derivative n
    ((herglotz_diff hu).analyticOnNhd Metric.isOpen_ball 0 hz)
    (hf.1.analyticOnNhd Metric.isOpen_ball 0 hz)
  have he : (-coeff n (fun z => herglotz u z * f z)).re = tau n f u := by
    rw [hc, h.2, Complex.neg_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
    simp [tau, trig, Complex.mul_re]
    ring
  rw [← he]
  apply HasDerivAt.real_of_complex (e := fun t => coeff n (vary (herglotz u) f t)) (z := 0)
  simpa using hd
lemma trial_min (hf : IsExtremal n f) (h : Normalized n f) {t : ℝ}
    (ht : Admissible (vary (herglotz u) f t)) : trial n u f 0 ≤ trial n u f t := by
  have he := hf.2 _ ht
  have hp := (abs_le.mp (Complex.abs_re_le_norm (coeff n (vary (herglotz u) f t)))).1
  unfold trial
  rw [Complex.ofReal_zero, vary_zero, h.2, Complex.neg_re, Complex.ofReal_re]
  exact (neg_le_neg he).trans hp
theorem tau_nonneg (hf : IsExtremal n f) (h : Normalized n f)
    (hu : ‖u‖ = 1) : 0 ≤ tau n f u := by
  have hd := trial_deriv hu hf.1 h
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  rw [smul_eq_mul, zero_add]
  exact mul_nonneg (inv_nonneg.mpr hp.le)
    (sub_nonneg.mpr (trial_min hf h (vary_admissible hu hf.1 hp.le)))
theorem Atoms.tau_node (a : Atoms N f) (hf : IsExtremal n f)
    (h : Normalized n f) (i : Fin N) :
    tau n f (a.node i) = 0 := by
  have hmin : IsLocalMin (trial n (a.node i) f) 0 := by
    filter_upwards [lt_mem_nhds (neg_neg_of_pos (a.positive i))] with t ht
    exact trial_min hf h (a.vary_admissible_at_node hf.1 i ht)
  exact hmin.hasDerivAt_eq_zero (trial_deriv (a.unit i) hf.1 h)
theorem tau_zero_count (hn : 1 ≤ n) (hf : IsExtremal n f) (h : Normalized n f)
    (S : Finset ℂ) (hz : ∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0) : S.card ≤ n := by
  have htop : coeff (n - (n - 1 + 1)) f ≠ 0 := by
    rw [show n - (n - 1 + 1) = 0 by omega, coeff_zero]
    exact norm_pos_iff.mp (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).1
  exact unit_zero_count hn ‖coeff n f‖ (fun k => coeff (n - (k + 1)) f) htop
    (fun _ hu => tau_nonneg hf h hu) S hz
theorem rigidity_of_masses (hn : 1 ≤ n) (hf : IsExtremal n f) (h : Normalized n f)
    (a : Atoms n f) (hm : ∀ j, a.mass j = 1 / (n : ℝ)) (he : ‖coeff n f‖ = 2 / Real.exp 1) :
    Set.EqOn f (exampleFn n) (Metric.ball 0 1) := by
  have hr := a.roots_vanish hn hm he (fun _ hu => tau_nonneg hf h hu)
  have hall := a.nodes_eq_roots hn (a.tau_node hf h) hr (tau_zero_count hn hf h)
  exact a.eq_example_of_nodes hn hm hall
end Krzyz
end

-- === MOD 12: Krzyz.TraceData ===
noncomputable section
open Complex Filter Topology
namespace Krzyz.Trace
variable {N : ℕ}
public structure Direction (N : ℕ) where
  c : ℝ
  b : Fin N → ℝ
  u : Fin N → ℝ
public def spin (n : ℕ) (N : ℕ) : Direction N where
  c := -(n : ℝ)
  b := fun _ => 1
  u := fun _ => 0
public def U (v z : ℂ) : ℂ := -2 * (v * z) / (1 - v * z) ^ 2
public def A (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) : ℂ :=
  (∑ j, (m j : ℂ) * U (v j) z) - n
public def field (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  (d.c : ℂ) + ∑ j, ((m j : ℂ) * d.b j * U (v j) z + I * d.u j * herglotz (v j) z)
public def atomFn (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (z : ℂ) : ℂ :=
  ξ * exp (-(∑ j, (m j : ℂ) * herglotz (v j) z))
public def family (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N)
    (t z : ℂ) : ℂ :=
  ξ * exp (I * t * d.c) * exp (-(∑ j, ((m j : ℂ) + t * d.u j) *
    herglotz (v j * exp (I * t * d.b j)) z))
public structure Pair (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (d e : Direction N) : Prop where
  unit : ∀ j, d.b j ^ 2 + e.b j ^ 2 = 1
  tangent : ∀ j, d.b j * d.u j + e.b j * e.u j = 0
  positive : 0 < ∑ j, (d.u j ^ 2 + e.u j ^ 2)
  square : ∀ᶠ z in 𝓝 (0 : ℂ), field v m d z ^ 2 + field v m e z ^ 2 = A n v m z ^ 2
end Krzyz.Trace
end

-- === MOD 13: Krzyz.Deficit ===
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace Krzyz
public structure Period (N : ℕ) where
  domain : Set ℝ
  measurable : MeasurableSet domain
  pieces : Fin N → Set ℝ
  inside : ∀ i, pieces i ⊆ domain
  isOpen : ∀ i, IsOpen (pieces i)
  pairwise : Pairwise (Function.onFun Disjoint pieces)
  ρ : ℝ → ℝ
  ψ : ℝ → ℝ
  H : Fin N → ℝ → ℝ
namespace Period
variable {N n : ℕ} {M : ℝ} (p : Period N)
public def F (x : ℝ) : ℝ := p.ψ x - Real.cos x
public def K (i : Fin N) (x : ℝ) : ℝ := p.F x + p.ψ x - p.H i x
public def remainder : Set ℝ := p.domain \ ⋃ i, p.pieces i
public def outside : ℝ := ∫ x in p.remainder, p.ρ x * p.ψ x
public def pieceIntegral (i : Fin N) : ℝ := ∫ x in p.pieces i, p.ρ x * p.K i x
public structure Moments (n : ℕ) (M : ℝ) : Prop where
  intPsi : IntegrableOn (fun x => p.ρ x * p.ψ x) p.domain
  intCos : IntegrableOn (fun x => p.ρ x * Real.cos x) p.domain
  intCorrection : ∀ i, IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i)
  mean : (∫ x in p.domain, p.F x) = 2 * Real.pi * (n : ℝ) / Real.exp 1
  coeff : (∫ x in p.domain, p.ρ x * Real.cos x) = -(Real.pi * (n : ℝ) * M)
  balance : (∫ x in p.domain, p.F x) =
    (∫ x in p.domain, p.ρ x * p.F x) +
    ∑ i, ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)
public structure Comparison : Prop where
  density : ∀ i, ∀ x ∈ p.pieces i, 0 < p.ρ x
  outside : ∀ x ∈ p.remainder, 0 ≤ p.ρ x * p.ψ x
  lower : ∀ i, ∀ x ∈ p.pieces i, 0 ≤ p.K i x
lemma remainder_measurable : MeasurableSet p.remainder :=
  p.measurable.diff (MeasurableSet.iUnion fun i => (p.isOpen i).measurableSet)
lemma intPiece (h : p.Moments n M) (i : Fin N) :
    IntegrableOn (fun x => p.ρ x * p.K i x) (p.pieces i) := by
  have e : (fun x => p.ρ x * p.K i x) =
      fun x => p.ρ x * p.ψ x + p.ρ x * (p.F x - p.H i x) := by
    funext x
    unfold K
    ring
  rw [e]
  exact (h.intPsi.mono_set (p.inside i)).add (h.intCorrection i)
theorem deficit (h : p.Moments n M) :
    Real.pi * (n : ℝ) * (2 / Real.exp 1 - M) =
      p.outside + ∑ i, p.pieceIntegral i := by
  have hpart : (∫ x in p.domain, p.ρ x * p.ψ x) =
      p.outside + ∑ i, ∫ x in p.pieces i, p.ρ x * p.ψ x := by
    have hu : (⋃ i, p.pieces i) ⊆ p.domain := iUnion_subset p.inside
    have heq : p.domain = p.remainder ∪ ⋃ i, p.pieces i :=
      (sdiff_union_of_subset hu).symm
    rw [heq, remainder, setIntegral_union disjoint_sdiff_left
      (MeasurableSet.iUnion fun i => (p.isOpen i).measurableSet)
      (h.intPsi.mono_set sdiff_subset) (h.intPsi.mono_set hu)]
    rw [integral_iUnion_fintype (fun i => (p.isOpen i).measurableSet)
      p.pairwise (fun i => h.intPsi.mono_set (p.inside i))]
    rfl
  have hF : (∫ x in p.domain, p.ρ x * p.F x) =
      (∫ x in p.domain, p.ρ x * p.ψ x) - (∫ x in p.domain, p.ρ x * Real.cos x) := by
    simp only [F, mul_sub]
    exact integral_sub h.intPsi h.intCos
  have hK (i : Fin N) : p.pieceIntegral i = (∫ x in p.pieces i, p.ρ x * p.ψ x) +
      (∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)) := by
    rw [← integral_add (h.intPsi.mono_set (p.inside i)) (h.intCorrection i)]
    unfold pieceIntegral
    congr 1
    funext x
    unfold K
    ring
  have e := h.balance
  rw [h.mean, hF, hpart, h.coeff] at e
  simp_rw [hK]
  rw [Finset.sum_add_distrib]
  rw [mul_sub,
    show Real.pi * (n : ℝ) * (2 / Real.exp 1) = 2 * Real.pi * (n : ℝ) / Real.exp 1 by ring, e]
  ring
lemma outside_nonneg (c : p.Comparison) : 0 ≤ p.outside :=
  setIntegral_nonneg p.remainder_measurable c.outside
lemma pieceIntegral_nonneg (c : p.Comparison) (i : Fin N) : 0 ≤ p.pieceIntegral i :=
  setIntegral_nonneg (p.isOpen i).measurableSet fun x hx =>
    mul_nonneg (c.density i x hx).le (c.lower i x hx)
theorem bound (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison) :
    M ≤ 2 / Real.exp 1 := by
  have hp : 0 < Real.pi * (n : ℝ) := by positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hp
  rw [p.deficit h]
  exact add_nonneg (p.outside_nonneg c) (Finset.sum_nonneg fun i _ => p.pieceIntegral_nonneg c i)
public structure ModelPatches (n : ℕ) where
  patch : Fin n → Set ℝ
  positive : ∀ j, 0 < volume (patch j)
  inside : ∀ j, patch j ⊆ p.domain
  weight : ∀ j, ∀ x ∈ patch j, 0 < p.ρ x * p.ψ x
  continuous : ∀ i, ContinuousOn (p.K i) (p.pieces i)
  strict : ∀ (i : Fin N) (j k : Fin n), j ≠ k →
    (p.pieces i ∩ patch j).Nonempty → (p.pieces i ∩ patch k).Nonempty →
    ∃ x ∈ p.pieces i, 0 < p.K i x
lemma pieceIntegral_pos (h : p.Moments n M) (c : p.Comparison) (i : Fin N)
    (hc : ContinuousOn (p.K i) (p.pieces i))
    (hex : ∃ x ∈ p.pieces i, 0 < p.K i x) : 0 < p.pieceIntegral i := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (p.pieces i)] (fun x => p.ρ x * p.K i x) :=
    (ae_restrict_mem (p.isOpen i).measurableSet).mono fun x hx =>
      mul_nonneg (c.density i x hx).le (c.lower i x hx)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (p.intPiece h i)).mpr
  have ho := hc.isOpen_inter_preimage (p.isOpen i) (isOpen_Ioi (a := (0 : ℝ)))
  obtain ⟨x, hx, hx'⟩ := hex
  apply lt_of_lt_of_le (ho.measure_pos volume ⟨x, hx, hx'⟩)
  exact measure_mono fun y hy =>
    ⟨(mul_pos (c.density i y hy.1) (show 0 < p.K i y from hy.2)).ne', hy.1⟩
lemma meets_patch (h : p.Moments n M) (c : p.Comparison)
    (m : p.ModelPatches n) (hz : p.outside = 0) (j : Fin n) :
    ∃ i : Fin N, (p.pieces i ∩ m.patch j).Nonempty := by
  by_contra hmiss
  have hnonneg : 0 ≤ᵐ[volume.restrict p.remainder] (fun x => p.ρ x * p.ψ x) :=
    (ae_restrict_mem p.remainder_measurable).mono c.outside
  have hi : IntegrableOn (fun x => p.ρ x * p.ψ x) p.remainder :=
    h.intPsi.mono_set sdiff_subset
  apply (lt_irrefl (0 : ℝ))
  apply lt_of_lt_of_eq _ hz
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hi).mpr
  apply lt_of_lt_of_le (m.positive j)
  apply measure_mono
  intro x hx
  refine ⟨(m.weight j x hx).ne', m.inside j hx, ?_⟩
  intro hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  exact hmiss ⟨i, x, hi, hx⟩
theorem tight (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison)
    (hc : ∀ i, ContinuousOn (p.K i) (p.pieces i)) (hM : 2 / Real.exp 1 ≤ M) :
    p.outside = 0 ∧ ∀ i, ∀ x ∈ p.pieces i, p.K i x = 0 := by
  have he := p.deficit h
  rw [le_antisymm (p.bound hn h c) hM, sub_self, mul_zero] at he
  have ha := p.outside_nonneg c
  have hpiece (i : Fin N) (_ : i ∈ Finset.univ) := p.pieceIntegral_nonneg c i
  have hs := Finset.sum_nonneg hpiece
  have hz : ∑ i, p.pieceIntegral i = 0 := by linarith
  refine ⟨by linarith, fun i x hx => ?_⟩
  by_contra hne
  have hp := p.pieceIntegral_pos h c i (hc i) ⟨x, hx, (c.lower i x hx).lt_of_ne (Ne.symm hne)⟩
  exact hp.ne' ((Finset.sum_eq_zero_iff_of_nonneg hpiece).mp hz i (Finset.mem_univ i))
theorem full_degree (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison)
    (m : p.ModelPatches n) (hM : 2 / Real.exp 1 ≤ M) : n ≤ N := by
  obtain ⟨hz, he⟩ := p.tight hn h c m.continuous hM
  choose f hf using p.meets_patch h c m hz
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hj
    obtain ⟨x, hx, hp⟩ := m.strict (f j) j k hj (hf j) (hjk.symm ▸ hf k)
    exact hp.ne' (he _ x hx)
  simpa using Fintype.card_le_of_injective f hinj
end Period
end Krzyz
end

-- === MOD 14: Krzyz.Endpoint ===
noncomputable section
open Filter Topology Asymptotics
namespace Krzyz.Endpoint
variable {Q X : ℂ → ℂ} {a q₀ : ℂ} {l : Filter ℂ} {k : ℕ}
public structure Branch (Q X : ℂ → ℂ) (a : ℂ) (l : Filter ℂ) : Prop where
  approaches : Tendsto X l (𝓝 a)
  inverse : ∀ᶠ q in l, DifferentiableAt ℂ X q ∧ (Q ∘ X) =ᶠ[𝓝 q] id
lemma factor_derivative {H : ℂ → ℂ} (hH : AnalyticAt ℂ H a)
    (he : (fun z => Q z - q₀) =ᶠ[𝓝 a] fun z => (z - a) ^ (k + 1) * H z) :
    ∀ᶠ z in 𝓝 a, HasDerivAt (fun w => Q w - q₀)
      ((z - a) ^ k * (((k : ℂ) + 1) * H z + (z - a) * deriv H z)) z := by
  filter_upwards [he.eventuallyEq_nhds, hH.eventually_analyticAt] with z hz hHz
  have hd := (((hasDerivAt_id' z).sub_const a).fun_pow (k + 1)).fun_mul
    hHz.differentiableAt.hasDerivAt
  apply HasDerivAt.congr_of_eventuallyEq _ hz
  refine hd.congr_deriv ?_
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  ring
theorem powered_limit (b : Branch Q X a l) (hQ : AnalyticAt ℂ Q a)
    (ord : analyticOrderAt (fun z => Q z - q₀) a = ↑(k + 1 : ℕ)) :
    ∃ c : ℂ, c ≠ 0 ∧
      Tendsto (fun q => deriv X q ^ (k + 1) * (q - q₀) ^ k) l (𝓝 c) := by
  have hq : AnalyticAt ℂ (fun z => Q z - q₀) a := hQ.sub analyticAt_const
  obtain ⟨H, hH, hne, hf⟩ := hq.analyticOrderAt_eq_natCast.mp ord
  have he : (fun z => Q z - q₀) =ᶠ[𝓝 a] fun z => (z - a) ^ (k + 1) * H z := hf
  let B (z : ℂ) := ((k : ℂ) + 1) * H z + (z - a) * deriv H z
  have hb : B a ≠ 0 := by
    have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    simp [B, hn, hne]
  have hcont : ContinuousAt B a :=
    (continuousAt_const.mul hH.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul hH.deriv.continuousAt)
  refine ⟨H a ^ k / B a ^ (k + 1), div_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hb), ?_⟩
  have hlim := ((hH.continuousAt.tendsto.comp b.approaches).pow k).div
    ((hcont.tendsto.comp b.approaches).pow (k + 1)) (pow_ne_zero _ hb)
  apply hlim.congr'
  filter_upwards [b.inverse, b.approaches.eventually he,
    b.approaches.eventually (factor_derivative hH he),
    b.approaches.eventually (hcont.eventually_ne hb)] with q hi hqval hd hbq
  have hcomp : (fun z => z - q₀) =ᶠ[𝓝 q] (fun w => Q w - q₀) ∘ X := by
    filter_upwards [hi.2] with w hw
    exact congrArg (fun z => z - q₀) hw.symm
  have hchain : ((X q - a) ^ k * B (X q)) * deriv X q = 1 :=
    ((hd.comp q hi.1.hasDerivAt).congr_of_eventuallyEq hcomp).unique
      ((hasDerivAt_id' q).sub_const q₀)
  have hval : q - q₀ = (X q - a) ^ (k + 1) * H (X q) :=
    hcomp.eq_of_nhds.trans hqval
  change H (X q) ^ k / B (X q) ^ (k + 1) = _
  rw [hval, div_eq_iff (pow_ne_zero _ hbq)]
  calc
    H (X q) ^ k = H (X q) ^ k * (((X q - a) ^ k * B (X q)) * deriv X q) ^ (k + 1) := by
      rw [hchain, one_pow, mul_one]
    _ = _ := by
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_comm k (k + 1)]
      ring
private lemma power_bound {g : ℂ → ℂ} {d : ℕ} (hd : d ≠ 0) {r : ℝ}
    {C : ℝ} (hC : 1 ≤ C)
    (h : ∀ᶠ q in l, ‖g q‖ ^ d ≤ C * ‖q - q₀‖ ^ (r * (d : ℝ))) :
    g =O[l] (fun q => ‖q - q₀‖ ^ r) := by
  apply IsBigO.of_bound C
  filter_upwards [h] with q hq
  have hp := Real.rpow_nonneg (norm_nonneg (q - q₀)) r
  rw [Real.norm_of_nonneg hp]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (zero_le_one.trans hC) hp) hd).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg _)]
  exact hq.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hC hd) (by positivity))
theorem derivative_bound (b : Branch Q X a l) (hQ : AnalyticAt ℂ Q a)
    (ord : analyticOrderAt (fun z => Q z - q₀) a = ↑(k + 1 : ℕ))
    (hne : ∀ᶠ q in l, q ≠ q₀) :
    deriv X =O[l] (fun q => ‖q - q₀‖ ^ (-(k : ℝ) / ((k + 1 : ℕ) : ℝ))) := by
  obtain ⟨c, _, hc⟩ := powered_limit b hQ ord
  have hc1 : 1 ≤ ‖c‖ + 1 := by linarith [norm_nonneg c]
  apply power_bound (Nat.succ_ne_zero k) hc1
  filter_upwards [hne, hc.norm.eventually (gt_mem_nhds (show ‖c‖ < ‖c‖ + 1 by linarith))]
    with q hq he
  rw [norm_mul, norm_pow, norm_pow] at he
  have hn : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ hn, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hq)) k)).mpr he.le
theorem displacement_bound {d : ℕ} (hd : d ≠ 0) (b : Branch Q X a l)
    (hQ : AnalyticAt ℂ Q a) (ord : analyticOrderAt (fun z => Q z - q₀) a = (d : ℕ∞)) :
    (fun q => X q - a) =O[l] (fun q => ‖q - q₀‖ ^ (1 / (d : ℝ))) := by
  have hq : AnalyticAt ℂ (fun z => Q z - q₀) a := hQ.sub analyticAt_const
  obtain ⟨H, hH, hne, hf⟩ := hq.analyticOrderAt_eq_natCast.mp ord
  have hinv := (hH.continuousAt.tendsto.comp b.approaches).inv₀ hne
  have hc1 : 1 ≤ ‖(H a)⁻¹‖ + 1 := by linarith [norm_nonneg (H a)⁻¹]
  apply power_bound hd hc1
  filter_upwards [b.inverse, b.approaches.eventually hf,
    b.approaches.eventually (hH.continuousAt.eventually_ne hne),
    hinv.norm.eventually (gt_mem_nhds (show ‖(H a)⁻¹‖ < ‖(H a)⁻¹‖ + 1 by linarith))]
    with q hi he hn hbound
  have hval : q - q₀ = (X q - a) ^ d * H (X q) := by
    have hqX : Q (X q) = q := hi.2.eq_of_nhds
    exact (congrArg (fun w => w - q₀) hqX.symm).trans he
  have hn' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [div_mul_cancel₀ _ hn', Real.rpow_one]
  calc
    ‖X q - a‖ ^ d = ‖(H (X q))⁻¹‖ * ‖q - q₀‖ := by
      rw [hval, ← norm_mul, mul_left_comm, inv_mul_cancel₀ hn, mul_one, norm_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound.le (norm_nonneg _)
lemma contact_order (hQ : AnalyticAt ℂ Q a) (hc : deriv Q a = 0)
    (hh : iteratedDeriv 2 Q a ≠ 0 ∨ iteratedDeriv 3 Q a ≠ 0) :
    analyticOrderAt (fun z => Q z - Q a) a = ↑(2 : ℕ) ∨
    analyticOrderAt (fun z => Q z - Q a) a = ↑(3 : ℕ) := by
  have hq : AnalyticAt ℂ (fun z => Q z - Q a) a := hQ.sub analyticAt_const
  have hD (i : ℕ) (hi : i ≠ 0) :
      iteratedDeriv i (fun z => Q z - Q a) a = iteratedDeriv i Q a := by
    rw [iteratedDeriv_fun_sub hQ.contDiffAt (contDiffAt_const (c := Q a)),
      iteratedDeriv_const, if_neg hi, sub_zero]
  by_cases h2 : iteratedDeriv 2 Q a = 0
  · right
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hq).mpr
    refine ⟨?_, by rw [hD 3 (by decide)]; exact hh.resolve_left (not_ne_iff.mpr h2)⟩
    intro i hi
    interval_cases i
    · simp
    · rw [hD 1 one_ne_zero, iteratedDeriv_one, hc]
    · rw [hD 2 (by decide), h2]
  · left
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hq).mpr
    refine ⟨?_, by rw [hD 2 (by decide)]; exact h2⟩
    intro i hi
    interval_cases i
    · simp
    · rw [hD 1 one_ne_zero, iteratedDeriv_one, hc]
private lemma weaken_exponent (hl : Tendsto id l (𝓝[≠] q₀)) {r s : ℝ} (hrs : s ≤ r) :
    (fun q => ‖q - q₀‖ ^ r) =O[l] (fun q => ‖q - q₀‖ ^ s) := by
  have hlim : Tendsto id l (𝓝 q₀) := hl.mono_right nhdsWithin_le_nhds
  apply IsBigO.of_bound 1
  filter_upwards [hl.eventually self_mem_nhdsWithin,
    hlim.eventually (Metric.ball_mem_nhds q₀ zero_lt_one)] with q hq hball
  have hp : 0 < ‖q - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  have hs : ‖q - q₀‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (show dist q q₀ < 1 from hball).le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  exact Real.rpow_le_rpow_of_exponent_ge hp hs hrs
theorem estimates (b : Branch Q X a l) (hl : Tendsto id l (𝓝[≠] (Q a)))
    (hQ : AnalyticAt ℂ Q a) (hc : deriv Q a = 0)
    (hh : iteratedDeriv 2 Q a ≠ 0 ∨ iteratedDeriv 3 Q a ≠ 0) :
    (fun q => X q - a) =O[l] (fun q => ‖q - Q a‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[l] (fun q => ‖q - Q a‖ ^ ((-2 : ℝ) / 3)) := by
  have hne : ∀ᶠ q in l, q ≠ Q a := hl.eventually self_mem_nhdsWithin
  rcases contact_order hQ hc hh with h2 | h3
  · exact ⟨(displacement_bound (d := 2) (by decide) b hQ h2).trans
        (weaken_exponent hl (by norm_num)),
      (derivative_bound (k := 1) b hQ h2 hne).trans (weaken_exponent hl (by norm_num))⟩
  · exact ⟨(displacement_bound (d := 3) (by decide) b hQ h3).trans
        (weaken_exponent hl (by norm_num)),
      (derivative_bound (k := 2) b hQ h3 hne).trans (weaken_exponent hl (by norm_num))⟩
end Krzyz.Endpoint
end

-- === MOD 15: Krzyz.Inverse ===
noncomputable section
open Filter Topology Set Asymptotics
namespace Krzyz
public structure QuotientOn where
  K : Set ℂ
  compact : IsCompact K
  F : ℂ → ℂ
  D : ℂ → ℂ
  num : ContinuousOn F K
  den : ContinuousOn D K
  coprime : ∀ z ∈ K, D z = 0 → F z ≠ 0
namespace QuotientOn
variable (p : QuotientOn) {q z : ℂ} {T : Set ℂ}
public def Q (z : ℂ) : ℂ := p.F z / p.D z
public def Solves (q z : ℂ) : Prop := z ∈ p.K ∧ p.F z = q * p.D z
public def Regular (T : Set ℂ) : Prop :=
  ∀ q ∈ T, ∀ z, p.Solves q z →
    z ∈ interior p.K ∧ AnalyticAt ℂ p.Q z ∧ deriv p.Q z ≠ 0
lemma den_ne (h : p.Solves q z) : p.D z ≠ 0 := by
  intro hd
  exact p.coprime z h.1 hd (h.2.trans (by simp [hd]))
lemma value (h : p.Solves q z) : p.Q z = q := (div_eq_iff (p.den_ne h)).mpr h.2
lemma near (h : p.Solves q z) (hi : z ∈ interior p.K) :
    ∀ᶠ y in 𝓝 z, p.Solves (p.Q y) y := by
  have hk := mem_interior_iff_mem_nhds.mp hi
  have hc := p.den.continuousAt hk
  filter_upwards [hk, hc.eventually_ne (p.den_ne h)] with y hy hn
  exact ⟨hy, (div_mul_cancel₀ (p.F y) hn).symm⟩
lemma confine {U : Set ℂ} (hu : IsOpen U) (h : ∀ z, p.Solves q z → z ∈ U) :
    ∀ᶠ w in 𝓝 q, ∀ z, p.Solves w z → z ∈ U := by
  let A := p.K \ U
  have hA : IsCompact A := p.compact.diff hu
  let : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
  let R : Set (ℂ × ↥A) := {t | p.F t.2 = t.1 * p.D t.2}
  have hF : Continuous (fun t : ℂ × ↥A => p.F t.2) :=
    p.num.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun t => t.2.property.1)
  have hD : Continuous (fun t : ℂ × ↥A => p.D t.2) :=
    p.den.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun t => t.2.property.1)
  have hr : IsClosed R := isClosed_eq hF (continuous_fst.mul hD)
  have hc : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace _ hr
  have hn : q ∈ (Prod.fst '' R)ᶜ := by
    rintro ⟨⟨w, z⟩, he, rfl⟩
    exact z.property.2 (h _ ⟨z.property.1, he⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with w hw
  intro z hz
  by_contra hout
  exact hw ⟨(w, ⟨z, hz.1, hout⟩), hz.2, rfl⟩
lemma persist (r : p.Regular T) (hq : q ∈ T) (h : p.Solves q z)
    {U : Set ℂ} (hu : U ∈ 𝓝 z) : ∀ᶠ w in 𝓝 q, ∃ y ∈ U, p.Solves w y := by
  obtain ⟨hi, ha, hn⟩ := r q hq z h
  have he : map p.Q (𝓝 z) = 𝓝 q := (ha.hasStrictDerivAt.map_nhds_eq hn).trans
    (congrArg _ (p.value h))
  rw [← he]
  apply Eventually.mono (image_mem_map (m := p.Q) (inter_mem hu (p.near h hi)))
  rintro _ ⟨y, ⟨hy, hs⟩, rfl⟩
  exact ⟨y, hy, hs⟩
public def single : Set ℂ := {q | ∃! z, p.Solves q z}
lemma single_near (r : p.Regular T) (hq : q ∈ T) (h : q ∈ p.single) :
    q ∈ interior p.single := by
  obtain ⟨z, hz, hz'⟩ := h
  obtain ⟨_, ha, hn⟩ := r q hq z hz
  let g := ha.hasStrictDerivAt.localInverse p.Q (deriv p.Q z) z hn
  have hleft : ∀ᶠ y in 𝓝 z, g (p.Q y) = y := ha.hasStrictDerivAt.eventually_left_inverse hn
  let U := interior {y | g (p.Q y) = y}
  have hu : z ∈ U := mem_interior_iff_mem_nhds.mpr hleft
  have haU := p.confine (U := U) isOpen_interior
    (fun y hy => show y ∈ U from hz' y hy ▸ hu)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [haU, p.persist r hq hz (isOpen_interior.mem_nhds hu)] with w hw hex
  obtain ⟨x, hx, hs⟩ := hex
  have hid (y) (hy : p.Solves w y) : g w = y := by
    have hy' : g (p.Q y) = y := (show U ⊆ {z | g (p.Q z) = z} from interior_subset) (hw y hy)
    rwa [p.value hy] at hy'
  exact ⟨x, hs, fun y hy => (hid y hy).symm.trans (hid x hs)⟩
lemma multiple_near (r : p.Regular T) (hq : q ∈ T) (h : q ∉ p.single) :
    q ∈ interior p.singleᶜ := by
  apply mem_interior_iff_mem_nhds.mpr
  by_cases he : ∃ z, p.Solves q z
  · obtain ⟨z, hz⟩ := he
    have he' : ∃ y, p.Solves q y ∧ y ≠ z := by
      by_contra! hn
      exact h ⟨z, hz, hn⟩
    obtain ⟨y, hy, hne⟩ := he'
    obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation hne
    filter_upwards [p.persist r hq hy (hU.mem_nhds hu),
      p.persist r hq hz (hV.mem_nhds hv)] with w hx ht
    obtain ⟨x, hxU, hx'⟩ := hx
    obtain ⟨t, htV, ht'⟩ := ht
    intro hw
    exact disjoint_iff_forall_ne.mp hd hxU htV (ExistsUnique.unique hw hx' ht')
  · filter_upwards [p.confine (q := q) isOpen_empty (fun z hz => (he ⟨z, hz⟩).elim)] with w hw
    rintro ⟨z, hz, _⟩
    exact hw z hz
theorem unique (r : p.Regular T) (hT : IsPreconnected T)
    (hseed : ∃ q ∈ T, ∃! z, p.Solves q z) : ∀ q ∈ T, ∃! z, p.Solves q z := by
  have hd : Disjoint (interior p.single) (interior p.singleᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  have hc : T ⊆ interior p.single ∪ interior p.singleᶜ := by
    intro q hq
    by_cases h : q ∈ p.single
    · exact Or.inl (p.single_near r hq h)
    · exact Or.inr (p.multiple_near r hq h)
  obtain ⟨q, hq, he⟩ := hseed
  have hs := hT.subset_left_of_subset_union isOpen_interior isOpen_interior hd hc
    ⟨q, hq, p.single_near r hq he⟩
  exact fun _ hw => (show T ⊆ p.single from hs.trans interior_subset) hw
theorem branch (r : p.Regular T) (hT : IsPreconnected T) (ho : IsOpen T)
    (hseed : ∃ q ∈ T, ∃! z, p.Solves q z) :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X T ∧
      ∀ q ∈ T, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q) := by
  classical
  have hu := p.unique r hT hseed
  have hex : ∀ q ∈ T, ∃ z, p.Solves q z ∧ ∀ y, p.Solves q y → y = z := hu
  choose! X hX using hex
  refine ⟨X, DifferentiableOn.analyticOnNhd ?_ ho, hX⟩
  intro q hq
  have he := (hX q hq).1
  obtain ⟨hi, ha, hn⟩ := r q hq _ he
  have hlocal : ∀ᶠ z in 𝓝 (X q), X (p.Q z) = z := by
    have ht := ha.continuousAt.eventually (ho.eventually_mem (show p.Q (X q) ∈ T by
      rw [p.value he]; exact hq))
    filter_upwards [p.near he hi, ht] with z hz hz'
    exact ((hX _ hz').2 _ hz).symm
  have hd := ha.hasStrictDerivAt.to_local_left_inverse hn hlocal
  rw [p.value he] at hd
  exact hd.hasDerivAt.differentiableAt.differentiableWithinAt
theorem approaches_endpoint {X : ℂ → ℂ} {l : Filter ℂ} {a : ℂ} (ht : Tendsto id l (𝓝 q))
    (hX : ∀ᶠ w in l, p.Solves w (X w)) (h : ∀ z, p.Solves q z → z = a) :
    Tendsto X l (𝓝 a) := by
  apply tendsto_def.mpr
  intro S hS
  have he := p.confine (q := q) (U := interior S) isOpen_interior
    (fun z hz => show z ∈ interior S from (h z hz).symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  filter_upwards [ht.eventually he, hX] with w hw hwX
  exact (show interior S ⊆ S from interior_subset) (hw _ hwX)
theorem estimates {X : ℂ → ℂ} {l : Filter ℂ} {a : ℂ}
    (ho : IsOpen T) (hX : AnalyticOnNhd ℂ X T)
    (hs : ∀ w ∈ T, p.Solves w (X w))
    (hl : Tendsto id l (𝓝[≠] (p.Q a))) (hT : ∀ᶠ w in l, w ∈ T)
    (hu : ∀ z, p.Solves (p.Q a) z → z = a)
    (ha : AnalyticAt ℂ p.Q a) (hc : deriv p.Q a = 0)
    (hh : iteratedDeriv 2 p.Q a ≠ 0 ∨ iteratedDeriv 3 p.Q a ≠ 0) :
    (fun q => X q - a) =O[l] (fun q => ‖q - p.Q a‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[l] (fun q => ‖q - p.Q a‖ ^ ((-2 : ℝ) / 3)) := by
  apply Endpoint.estimates _ hl ha hc hh
  refine ⟨p.approaches_endpoint (hl.mono_right nhdsWithin_le_nhds)
    (hT.mono hs) hu, ?_⟩
  filter_upwards [hT] with w hw
  refine ⟨(hX w hw).differentiableAt, ?_⟩
  filter_upwards [ho.mem_nhds hw] with z hz
  exact p.value (hs z hz)
end QuotientOn
end Krzyz
end

-- === MOD 16: Krzyz.Pole ===
noncomputable section
open Filter Topology Set Bornology Asymptotics
namespace Krzyz.QuotientOn
variable (p : QuotientOn) {X : ℂ → ℂ} {u : ℂ}
public def reciprocal : QuotientOn where
  K := p.K
  compact := p.compact
  F := p.D
  D := p.F
  num := p.den
  den := p.num
  coprime := fun z hz hF hD => p.coprime z hz hD hF
lemma reciprocal_value (z : ℂ) : p.reciprocal.Q z = (p.Q z)⁻¹ := by
  simp [Q, reciprocal]
theorem tends_to_pole (hd : ∀ z, p.D z = z - u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q)) :
    Tendsto X (cobounded ℂ) (𝓝 u) := by
  have he {z : ℂ} (hz : p.reciprocal.Solves 0 z) : z = u := by
    have he' : p.D z = 0 * p.F z := hz.2
    rwa [hd, zero_mul, sub_eq_zero] at he'
  apply tendsto_def.mpr
  intro S hS
  have hu := p.reciprocal.confine (q := 0) (U := interior S) isOpen_interior
    (fun z hz => show z ∈ interior S from (he hz).symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  filter_upwards [tendsto_inv₀_cobounded.eventually hu, hs, eventually_ne_cobounded (0 : ℂ)]
    with q hq hsol hn
  have hx : p.reciprocal.Solves q⁻¹ (X q) := by
    refine ⟨hsol.1, ?_⟩
    change p.D (X q) = q⁻¹ * p.F (X q)
    rw [hsol.2, inv_mul_cancel_left₀ hn]
  exact (show interior S ⊆ S from interior_subset) (hq _ hx)
theorem scaled_derivative (hu : u ∈ p.K) (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q))
    (ha : ∀ᶠ q in cobounded ℂ,
      DifferentiableAt ℂ X q ∧ p.Q ∘ X =ᶠ[𝓝 q] id) :
    Tendsto (fun q => q ^ 2 * deriv X q) (cobounded ℂ) (𝓝 (-p.F u)) := by
  have hn := p.coprime u hu (by rw [hd, sub_self])
  have hx := p.tends_to_pole hd hs
  have hr : p.reciprocal.Q = (fun z => (z - u) / p.F z) := by
    funext z
    exact congrArg (· / p.F z) (hd z)
  have hg : AnalyticAt ℂ p.reciprocal.Q u := by
    rw [hr]
    exact (analyticAt_id.sub analyticAt_const).div hf hn
  have hval : deriv p.reciprocal.Q u = (p.F u)⁻¹ := by
    rw [hr, (((hasDerivAt_id' u).sub_const u).fun_div hf.differentiableAt.hasDerivAt hn).deriv]
    simp only [sub_self, zero_mul, sub_zero, one_mul]
    field_simp
  have hlim := ((hg.deriv.continuousAt.tendsto.comp hx).inv₀
    (hval.symm ▸ inv_ne_zero hn)).neg
  rw [hval, inv_inv] at hlim
  apply hlim.congr'
  filter_upwards [ha, eventually_ne_cobounded (0 : ℂ),
    hx.eventually hg.eventually_analyticAt] with q hq hqn hag
  have he : (fun t : ℂ => t⁻¹) =ᶠ[𝓝 q] p.reciprocal.Q ∘ X := by
    filter_upwards [hq.2] with w hw
    exact (congrArg Inv.inv hw.symm).trans (p.reciprocal_value _).symm
  have e : deriv p.reciprocal.Q (X q) * deriv X q = -(q ^ 2)⁻¹ :=
    ((hag.differentiableAt.hasDerivAt.comp q hq.1.hasDerivAt).congr_of_eventuallyEq he).unique
      (hasDerivAt_inv hqn)
  have hneq : deriv p.reciprocal.Q (X q) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at e
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hqn)) e.symm
  change -(deriv p.reciprocal.Q (X q))⁻¹ = q ^ 2 * deriv X q
  apply mul_left_cancel₀ hneq
  rw [mul_neg, mul_inv_cancel₀ hneq, mul_left_comm, e, mul_neg,
    mul_inv_cancel₀ (pow_ne_zero 2 hqn)]
theorem derivative_decay (hu : u ∈ p.K) (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q))
    (ha : ∀ᶠ q in cobounded ℂ,
      DifferentiableAt ℂ X q ∧ p.Q ∘ X =ᶠ[𝓝 q] id) :
    deriv X =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have h := p.scaled_derivative hu hd hf hs ha
  apply IsBigO.of_bound (‖-p.F u‖ + 1)
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    h.norm.eventually (gt_mem_nhds (show ‖-p.F u‖ < ‖-p.F u‖ + 1 by linarith))] with q hq he
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hq) 2), mul_comm]
  rw [norm_mul, norm_pow] at he
  exact he.le
end Krzyz.QuotientOn
end

-- === MOD 17: Krzyz.Slit ===
noncomputable section
open Set Filter Topology Bornology Asymptotics
namespace Krzyz.Slit
public def bypass (U : Set ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ z.re ∈ U}
private lemma bypass_connected {U : Set ℝ} (hc : Convex ℝ U) (hu : U.Nonempty) :
    IsPreconnected (bypass U) := by
  obtain ⟨x, hx⟩ := hu
  have hstar : StarConvex ℝ (x : ℂ) (bypass U) := by
    intro y hy a b ha hb hab
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [ha1, hb0, bypass] using hx
    rcases hy with hy|hy
    · left
      simp [hb0, hy]
    · right
      simpa only [Complex.add_re, Complex.smul_re, Complex.ofReal_re] using hc hx hy ha hb hab
  exact (hstar.isPathConnected (Or.inr hx)).isConnected.isPreconnected
public def target (l r : ℝ) : Set ℂ := bypass (Iio l) ∪ bypass (Ioi r)
lemma mem_target {z : ℂ} {l r : ℝ} :
    z ∈ target l r ↔ z.im ≠ 0 ∨ z.re < l ∨ r < z.re := by
  simp only [target, bypass, mem_union, mem_ofPred, mem_Iio, mem_Ioi]
  tauto
lemma connected (l r : ℝ) : IsPreconnected (target l r) := by
  apply IsPreconnected.union' _ (bypass_connected (convex_Iio l) nonempty_Iio)
    (bypass_connected (convex_Ioi r) nonempty_Ioi)
  exact ⟨Complex.I, Or.inl (by simp), Or.inl (by simp)⟩
lemma isOpen (l r : ℝ) : IsOpen (target l r) := by
  have h := isOpen_ne_fun Complex.continuous_im (continuous_const (y := (0 : ℝ)))
  exact (h.union (isOpen_lt Complex.continuous_re continuous_const)).union
    (h.union (isOpen_lt continuous_const Complex.continuous_re))
public structure Geometry (p : QuotientOn) (a u b l r : ℝ) : Prop where
  left : a < u
  right : u < b
  order : l < r
  atLeft : p.Q a = (l : ℂ)
  atRight : p.Q b = (r : ℂ)
  pole : p.D u = 0
  trace : ∀ x ∈ Icc a b, x ≠ u → (x : ℂ) ∈ p.K ∧ p.D x ≠ 0 ∧ (p.Q x).im = 0
  realFiber : ∀ z ∈ p.K, p.D z ≠ 0 → (p.Q z).im = 0 → (p.Q z).re ∉ Ioo l r →
    ∃ x ∈ Icc a b, z = (x : ℂ)
  downLeft : StrictAntiOn (fun x : ℝ => (p.Q x).re) (Ico a u)
  downRight : StrictAntiOn (fun x : ℝ => (p.Q x).re) (Ioc u b)
  regular : p.Regular (target l r)
namespace Geometry
variable {p : QuotientOn} {a u b l r : ℝ} (g : Geometry p a u b l r)
include g
lemma real_unique {q z w : ℂ} (hi : q.im = 0) (hout : q.re ∉ Ioo l r)
    (hz : p.Solves q z) (hw : p.Solves q w) : z = w := by
  have locate {t : ℂ} (ht : p.Solves q t) :
      ∃ x : ℝ, t = (x : ℂ) ∧ ((x ∈ Ico a u ∧ q.re ≤ l) ∨ (x ∈ Ioc u b ∧ r ≤ q.re)) := by
    have hv := p.value ht
    obtain ⟨x, hx, rfl⟩ := g.realFiber t ht.1 (p.den_ne ht)
      (by rwa [hv]) (by rwa [hv])
    refine ⟨x, rfl, ?_⟩
    have hne : x ≠ u := fun he => p.den_ne ht (he.symm ▸ g.pole)
    rcases lt_or_gt_of_ne hne with h|h
    · have hm := g.downLeft.antitoneOn ⟨le_rfl, g.left⟩ ⟨hx.1, h⟩ hx.1
      exact Or.inl ⟨⟨hx.1, h⟩, by simpa only [hv, g.atLeft, Complex.ofReal_re] using hm⟩
    · have hm := g.downRight.antitoneOn ⟨h, hx.2⟩ ⟨g.right, le_rfl⟩ hx.2
      exact Or.inr ⟨⟨h, hx.2⟩, by simpa only [hv, g.atRight, Complex.ofReal_re] using hm⟩
  obtain ⟨x, rfl, hx⟩ := locate hz
  obtain ⟨y, rfl, hy⟩ := locate hw
  have he := congrArg Complex.re ((p.value hz).trans (p.value hw).symm)
  apply congrArg Complex.ofReal
  rcases hx with ⟨hx, hx'⟩|⟨hx, hx'⟩ <;> rcases hy with ⟨hy, hy'⟩|⟨hy, hy'⟩
  · exact g.downLeft.injOn hx hy he
  · linarith [g.order]
  · linarith [g.order]
  · exact g.downRight.injOn hx hy he
lemma seed : ∃ q ∈ target l r, ∃! z, p.Solves q z := by
  obtain ⟨x, hax, hxu⟩ := exists_between g.left
  obtain ⟨hx, hd, hi⟩ := g.trace x ⟨hax.le, (hxu.trans g.right).le⟩ hxu.ne
  have hm := g.downLeft ⟨le_rfl, g.left⟩ ⟨hax.le, hxu⟩ hax
  have hl : (p.Q x).re < l := by simpa only [g.atLeft, Complex.ofReal_re] using hm
  have hs : p.Solves (p.Q x) x := ⟨hx, (div_mul_cancel₀ _ hd).symm⟩
  exact ⟨p.Q x, mem_target.mpr (Or.inr (Or.inl hl)), x, hs,
    fun _ h => g.real_unique hi (fun hc => hl.not_ge hc.1.le) h hs⟩
theorem branch : ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (target l r) ∧
    ∀ q ∈ target l r, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q) :=
  p.branch g.regular (connected l r) (isOpen l r) g.seed
lemma endpoint {x : ℝ} (hx : x ∈ ({a,b} : Set ℝ)) :
    (p.Q x ∉ target l r) ∧ ∀ z, p.Solves (p.Q x) z → z = (x : ℂ) := by
  have hb : x ∈ Icc a b ∧ x ≠ u ∧ ((p.Q x).re = l ∨ (p.Q x).re = r) := by
    have hab := g.left.trans g.right
    rcases hx with rfl|hx
    · exact ⟨⟨le_rfl, hab.le⟩, g.left.ne, Or.inl (by rw [g.atLeft, Complex.ofReal_re])⟩
    · obtain rfl : x = b := hx
      exact ⟨⟨hab.le, le_rfl⟩, g.right.ne', Or.inr (by rw [g.atRight, Complex.ofReal_re])⟩
  obtain ⟨hk, hd, him⟩ := g.trace x hb.1 hb.2.1
  have ho : (p.Q x).re ∉ Ioo l r := by
    intro h
    exact hb.2.2.elim (fun he => h.1.ne' he) (fun he => h.2.ne he)
  constructor
  · rw [mem_target]
    simp only [him, ne_eq, not_true_eq_false, false_or, not_or, not_lt]
    rcases hb.2.2 with h|h <;> rw [h] <;> constructor <;> linarith [g.order]
  · exact fun _ hz => g.real_unique him ho hz ⟨hk, (div_mul_cancel₀ _ hd).symm⟩
omit g in
lemma outside_compact (l r : ℝ) : ∀ᶠ q in cobounded ℂ, q ∈ target l r := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop (|l| + |r|))] with q hq
  rw [mem_target]
  by_contra! hn
  have h := Complex.norm_le_abs_re_add_abs_im q
  rw [hn.1, abs_zero, add_zero] at h
  have hb : |q.re| ≤ |l| + |r| := by
    rw [abs_le]
    constructor <;> linarith [hn.2.1, hn.2.2, le_abs_self r, neg_le_abs l, abs_nonneg l,
      abs_nonneg r]
  exact hq.not_ge (h.trans hb)
omit g in
public def Contact (p : QuotientOn) (x : ℝ) : Prop :=
  AnalyticAt ℂ p.Q x ∧ deriv p.Q x = 0 ∧
    (iteratedDeriv 2 p.Q x ≠ 0 ∨ iteratedDeriv 3 p.Q x ≠ 0)
theorem bounds {X : ℂ → ℂ} (ha : AnalyticOnNhd ℂ X (target l r))
    (hs : ∀ q ∈ target l r, p.Solves q (X q))
    {x : ℝ} (hx : x ∈ ({a,b} : Set ℝ)) (hc : Contact p x) :
    (fun q => X q - x) =O[𝓝[target l r] (p.Q x)]
      (fun q => ‖q - p.Q x‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[𝓝[target l r] (p.Q x)] (fun q => ‖q - p.Q x‖ ^ ((-2 : ℝ) / 3)) := by
  have hsub : target l r ⊆ {p.Q x}ᶜ := fun q hq (he : q = p.Q x) =>
    (g.endpoint hx).1 (he ▸ hq)
  have ht : Tendsto id (𝓝[target l r] (p.Q x)) (𝓝[≠] (p.Q x)) :=
    tendsto_id.mono_right (nhdsWithin_mono _ hsub)
  exact p.estimates (isOpen l r) ha hs ht self_mem_nhdsWithin
    (g.endpoint hx).2 hc.1 hc.2.1 hc.2.2
omit g in
theorem far_field {X : ℂ → ℂ} (ha : AnalyticOnNhd ℂ X (target l r))
    (hs : ∀ q ∈ target l r, p.Solves q (X q))
    (hu : (u : ℂ) ∈ p.K) (hd : ∀ z, p.D z = z - u) (hf : AnalyticAt ℂ p.F u) :
    Tendsto X (cobounded ℂ) (𝓝 (u : ℂ)) ∧
      deriv X =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have he := (outside_compact l r).mono hs
  refine ⟨p.tends_to_pole hd he, p.derivative_decay hu hd hf he ?_⟩
  filter_upwards [outside_compact l r] with q hq
  refine ⟨(ha _ hq).differentiableAt, ?_⟩
  filter_upwards [(isOpen _ _).mem_nhds hq] with w hw
  exact p.value (hs _ hw)
end Geometry
end Krzyz.Slit
end

-- === MOD 18: Krzyz.Boundary ===
noncomputable section
open Filter Topology Set ComplexConjugate
namespace Krzyz.Slit
variable {p : QuotientOn} {l r : ℝ} {X : ℂ → ℂ}
public def IsInverse (p : QuotientOn) (X : ℂ → ℂ) (l r : ℝ) : Prop :=
  ∀ q ∈ target l r, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q)
theorem real_outside (h : IsInverse p X l r)
    (hr : ∀ q z, p.Solves q z → p.Solves (conj q) (conj z))
    {t : ℝ} (ht : (t : ℂ) ∈ target l r) :
    (X t).im = 0 ∧ (deriv X t).im = 0 := by
  have he {w : ℂ} (hw : w ∈ target l r) : (conj ∘ X ∘ conj) w = X w := by
    have hc : conj w ∈ target l r := by simpa [mem_target] using hw
    exact (h w hw).2 _ (by simpa using hr _ _ (h _ hc).1)
  have heq : (conj ∘ X ∘ conj) =ᶠ[𝓝 (t : ℂ)] X :=
    eventuallyEq_of_mem ((isOpen l r).mem_nhds ht) fun _ hb => he hb
  constructor
  · simpa [Complex.conj_eq_iff_im] using he ht
  · have hd := heq.deriv_eq
    rw [deriv_conj_conj] at hd
    simpa [Complex.conj_eq_iff_im] using hd
public def upper : Set ℂ := {w | 0 < w.im}
lemma upper_open : IsOpen Krzyz.Slit.upper := isOpen_lt continuous_const Complex.continuous_im
theorem upper_value (h : IsInverse p X l r) {z : ℂ}
    (ha : AnalyticAt ℂ p.Q z) (hn : deriv p.Q z ≠ 0)
    (hside : ∀ᶠ y in 𝓝 z, 0 < (p.Q y).im → y ∈ p.K ∧ p.D y ≠ 0) :
    Tendsto X (𝓝[Krzyz.Slit.upper] (p.Q z)) (𝓝 z) ∧
    Tendsto (deriv X) (𝓝[Krzyz.Slit.upper] (p.Q z)) (𝓝 (deriv p.Q z)⁻¹) := by
  let g := ha.hasStrictDerivAt.localInverse p.Q (deriv p.Q z) z hn
  have hg : AnalyticAt ℂ g (p.Q z) := ha.analyticAt_localInverse hn
  have hval : g (p.Q z) = z := ha.hasStrictDerivAt.eventually_left_inverse hn |>.self_of_nhds
  have hder : deriv g (p.Q z) = (deriv p.Q z)⁻¹ :=
    (ha.hasStrictDerivAt.to_localInverse hn).hasDerivAt.deriv
  have ht : Tendsto g (𝓝 (p.Q z)) (𝓝 z) := by
    simpa only [hval] using hg.continuousAt.tendsto
  have he : ∀ᶠ w in 𝓝 (p.Q z), w ∈ Krzyz.Slit.upper → g w = X w := by
    filter_upwards [ht.eventually hside, ha.hasStrictDerivAt.eventually_right_inverse hn]
      with w hw hr
    intro hu
    have eq : p.Q (g w) = w := hr
    have hpos : 0 < (p.Q (g w)).im := by rw [eq]; exact hu
    obtain ⟨hk, hD⟩ := hw hpos
    exact (h w (mem_target.mpr (Or.inl (ne_of_gt hu)))).2 _
      ⟨hk, (div_eq_iff hD).mp eq⟩
  have heq : ∀ᶠ w in 𝓝[Krzyz.Slit.upper] (p.Q z), g =ᶠ[𝓝 w] X := by
    filter_upwards [self_mem_nhdsWithin, he.eventually_nhds.filter_mono nhdsWithin_le_nhds]
      with w hw hnear
    filter_upwards [hnear, upper_open.mem_nhds hw] with v hv hv'
    exact hv hv'
  have hd := hg.deriv.continuousAt.tendsto
  rw [hder] at hd
  exact ⟨(ht.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.eq_of_nhds),
    (hd.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.deriv_eq)⟩
theorem conjugate_trace (h : IsInverse p X l r) {t : ℝ} {Y : ℂ → ℂ}
    (hsym : ∀ w, p.Q (conj w) = conj (p.Q w))
    (hY : DifferentiableAt ℂ Y t) (hi : p.Q ∘ Y =ᶠ[𝓝 (t : ℂ)] id)
    (ha : AnalyticAt ℂ p.Q (conj (Y t)))
    (hside : ∀ᶠ y in 𝓝 (conj (Y t)), 0 < (p.Q y).im → y ∈ p.K ∧ p.D y ≠ 0) :
    Tendsto X (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (conj (Y t))) ∧
    Tendsto (deriv X) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (conj (deriv Y t))) := by
  let G := conj ∘ Y ∘ conj
  have hg : HasDerivAt G (conj (deriv Y t)) (t : ℂ) := by
    simpa only [Complex.conj_ofReal] using hY.hasDerivAt.conj_conj
  have he : G t = conj (Y t) := by simp [G]
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (t : ℂ)) (𝓝 (t : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (t : ℂ))).tendsto
  have hlocal : id =ᶠ[𝓝 (t : ℂ)] p.Q ∘ G := by
    filter_upwards [hc.eventually hi] with z hz
    change z = p.Q (conj (Y (conj z)))
    rw [hsym, show p.Q (Y (conj z)) = conj z from hz, starRingEnd_self_apply]
  have hq : p.Q (conj (Y t)) = (t : ℂ) := he ▸ hlocal.eq_of_nhds.symm
  have ha' : AnalyticAt ℂ p.Q (G t) := by rw [he]; exact ha
  have hd := ((ha'.differentiableAt.hasDerivAt.comp _ hg).congr_of_eventuallyEq
    hlocal).unique (hasDerivAt_id _)
  rw [he] at hd
  have hn := left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have hc' := upper_value h ha hn hside
  rwa [hq, inv_eq_of_mul_eq_one_right hd] at hc'
end Krzyz.Slit
end

-- === MOD 19: Krzyz.HalfPlane ===
noncomputable section
open Set Filter Topology Complex Asymptotics Bornology ComplexConjugate
namespace Krzyz.HalfPlane
open Krzyz.Slit (upper upper_open)
variable {B : ℂ → ℂ} {m : ℝ}
private def E_m19 (z : ℂ) := exp (-I * z)
private lemma enorm (z : ℂ) : ‖E_m19 z‖ = Real.exp z.im := by
  simp [E_m19, norm_exp]
private lemma ediff : Differentiable ℂ E_m19 := by unfold E_m19; fun_prop
lemma real_mem (x : ℝ) : (x : ℂ) ∈ closure Krzyz.Slit.upper := by
  rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
  exact le_of_eq (ofReal_im x).symm
theorem weak (hb : DiffContOnCl ℂ B Krzyz.Slit.upper)
    (hbound : ∃ C, ∀ z ∈ Krzyz.Slit.upper, (B z).im ≤ C)
    (hline : ∀ x : ℝ, (B x).im ≤ m) {z : ℂ} (hz : 0 ≤ z.im) : (B z).im ≤ m := by
  obtain ⟨C, hc⟩ := hbound
  let F (w : ℂ) := E_m19 (B (I * w))
  have hn (w : ℂ) (hw : 0 < w.re) : ‖F w‖ ≤ Real.exp C := by
    unfold F
    rw [enorm, Real.exp_le_exp]
    exact hc _ (by change 0 < (I * w).im; rwa [I_mul_im])
  have hd : DiffContOnCl ℂ F {w | 0 < w.re} := by
    have hd' : DiffContOnCl ℂ (fun w => B (I * w)) {w : ℂ | 0 < w.re} :=
      hb.comp (differentiable_id.const_mul I).diffContOnCl (by
        intro w hw
        change 0 < (I * w).im
        rwa [I_mul_im])
    exact ediff.diffContOnCl.comp hd' (mapsTo_univ _ _)
  have h : ‖F (-I * z)‖ ≤ Real.exp m := by
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real hd
    · refine ⟨0, by norm_num, 0, isBigO_iff.mpr ⟨Real.exp C, ?_⟩⟩
      filter_upwards [Filter.eventually_inf_principal.mpr (Eventually.of_forall
        fun (w : ℂ) (h : w ∈ {w : ℂ | 0 < w.re}) => hn w h)] with w hw
      simpa using hw
    · refine ⟨Real.exp C, eventually_map.mpr ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact hn _ (by rwa [ofReal_re])
    · intro x
      unfold F
      rw [enorm, Real.exp_le_exp, mul_comm _ I, ← mul_assoc, I_mul_I, neg_one_mul]
      simpa using hline (-x)
    · simpa using hz
  unfold F at h
  rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, enorm, Real.exp_le_exp] at h
  exact h
public def EvenExtension (B : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticAt ℂ H x ∧ (∀ z, (H (conj z)).im = (H z).im) ∧
    ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → B z = H z
theorem strong (hb : DiffContOnCl ℂ B Krzyz.Slit.upper)
    (hbound : ∃ C, ∀ z ∈ Krzyz.Slit.upper, (B z).im ≤ C)
    {x : ℝ} (hmax : ∀ y : ℝ, (B y).im ≤ (B x).im) (he : EvenExtension B x)
    (y : ℝ) : (B y).im = (B x).im := by
  obtain ⟨H, ha, hs, hloc⟩ := he
  have hx : B x = H x := hloc.self_of_nhds (by simp)
  have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
  have hm : IsLocalMax (norm ∘ (E_m19 ∘ H)) (x : ℂ) := by
    filter_upwards [hloc, hconj.eventually hloc] with z hz hz'
    change ‖E_m19 (H z)‖ ≤ ‖E_m19 (H x)‖
    rw [enorm, enorm, Real.exp_le_exp, ← hx]
    by_cases hi : 0 ≤ z.im
    · rw [← hz hi]
      exact weak hb hbound hmax hi
    have hi' : 0 ≤ (conj z).im := by simp; linarith
    rw [← hs z, ← hz' hi']
    exact weak hb hbound hmax hi'
  have hc := eventually_eq_of_isLocalMax_norm (ha.eventually_analyticAt.mono
    fun z hz => (ediff _).comp z hz.differentiableAt) hm
  have hl : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ Krzyz.Slit.upper → E_m19 (B z) = E_m19 (B x) := by
    filter_upwards [hc, hloc] with z hz heq
    intro hi
    rw [heq (show 0 < z.im from hi).le, hx]
    exact hz
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.mp (real_mem x) _ hl.eventually_nhds
  have heq : E_m19 ∘ B =ᶠ[𝓝 z] (fun _ => E_m19 (B x)) := by
    filter_upwards [hz, upper_open.mem_nhds hz'] with w hw hw' using hw hw'
  have hD : DiffContOnCl ℂ (E_m19 ∘ B) Krzyz.Slit.upper := ediff.diffContOnCl.comp hb (mapsTo_univ _ _)
  have hall := (hD.differentiableOn.analyticOnNhd upper_open).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_halfSpace_im_gt 0).isPreconnected hz' heq
  have hmap : MapsTo (E_m19 ∘ B) Krzyz.Slit.upper {E_m19 (B x)} := fun _ h => hall h
  have hcl := hmap.closure_of_continuousOn hD.continuousOn (real_mem y)
  rw [closure_singleton, mem_singleton_iff] at hcl
  have hn := congrArg norm hcl
  simpa only [Function.comp_apply, enorm, Real.exp_eq_exp] using hn
theorem real_constant (hb : DiffContOnCl ℂ B Krzyz.Slit.upper)
    (hbound : ∃ C, ∀ z ∈ Krzyz.Slit.upper, |(B z).im| ≤ C) (hline : ∀ y : ℝ, (B y).im = 0) :
    ∃ c : ℝ, ∀ z ∈ Krzyz.Slit.upper, B z = c := by
  obtain ⟨C, hc⟩ := hbound
  have him (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) : (B z).im = 0 := by
    have hi : 0 ≤ z.im := (show 0 < z.im from hz).le
    apply le_antisymm (weak hb ⟨C, fun w hw => (le_abs_self _).trans (hc w hw)⟩
      (fun x => (hline x).le) hi)
    have hneg : ∀ w ∈ Krzyz.Slit.upper, ((-B) w).im ≤ C := by
      intro w hw
      simpa using (neg_le_abs _).trans (hc w hw)
    simpa using weak hb.neg ⟨C, hneg⟩ (m := 0) (fun y => by simp [hline y]) hi
  have hd : EqOn (deriv B) 0 Krzyz.Slit.upper := by
    intro z hz
    have hmax : IsLocalMax (norm ∘ (E_m19 ∘ B)) z := by
      filter_upwards [upper_open.mem_nhds hz] with w hw
      simp only [Function.comp_apply, enorm, him w hw, him z hz, le_refl]
    have he : (fun _ => E_m19 (B z)) =ᶠ[𝓝 z] E_m19 ∘ B := by
      symm
      apply eventually_eq_of_isLocalMax_norm _ hmax
      filter_upwards [upper_open.mem_nhds hz] with w hw using (ediff _).comp w
        (hb.differentiableOn.differentiableAt (upper_open.mem_nhds hw))
    have hdb := hb.differentiableOn.differentiableAt (upper_open.mem_nhds hz)
    have hd' := (hdb.hasDerivAt.const_mul (-I)).cexp
    have hv := (hd'.congr_of_eventuallyEq he).unique (hasDerivAt_const _ _)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
      (exp_ne_zero _))).resolve_left (neg_ne_zero.mpr I_ne_zero)
  obtain ⟨c, h⟩ := upper_open.exists_is_const_of_deriv_eq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hb.differentiableOn hd
  have hi : I ∈ Krzyz.Slit.upper := by simp [Krzyz.Slit.upper]
  have hc0 : c.im = 0 := (congrArg im (h I hi)).symm.trans (him _ hi)
  exact ⟨c.re, fun w hw => (h w hw).trans (Complex.ext rfl (hc0.trans (ofReal_im c.re).symm))⟩
end Krzyz.HalfPlane
end

-- === MOD 20: Krzyz.Fixed ===
noncomputable section
open Set Filter Metric Complex Topology
namespace Krzyz.Fixed
variable {g : ℂ → ℂ} {w ζ : ℂ}
lemma multiplier (hg : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (hw : w ∈ ball (0 : ℂ) 1) (hf : g w = w) :
    ‖deriv g w‖ ≤ 1 := by
  rw [mem_ball, dist_zero_right] at hw
  by_contra! h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (1 - ‖w‖)) h
  have hb : ball w (1 - ‖w‖) ⊆ ball (0 : ℂ) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hi : MapsTo g^[k] (ball w (1 - ‖w‖)) (closedBall (g^[k] w) 2) := by
    intro z hz
    have hz' := hm.iterate k (hb hz)
    rw [mem_ball, dist_zero_right] at hz'
    rw [mem_closedBall, Function.iterate_fixed hf, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have hh := norm_deriv_le_div_of_mapsTo_ball ((hg.iterate hm k).mono hb) hi (sub_pos.mpr hw)
  have hd := hg.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hw))
  rw [(hd.hasDerivAt.iterate w hf k).deriv, norm_pow] at hh
  exact hk.not_ge hh
lemma simple (hg : DifferentiableOn ℂ g (ball 0 1))
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    (hw : w ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) (he : w = ζ * g w) :
    ζ * deriv g w ≠ 1 := by
  rw [mem_ball, dist_zero_right] at hζ
  intro h
  let ε := (1 - ‖ζ‖) / 3
  have hp : 0 < ε := by unfold ε; linarith
  let F (z : ℂ) := ζ * g z + ε * (z - w)
  have hd (z) (hz : z ∈ ball (0 : ℂ) 1) :
      HasDerivAt F (ζ * deriv g z + ε * 1) z :=
    ((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul _).add
      (((hasDerivAt_id' z).sub_const w).const_mul _)
  have hf : F w = w := by simp [F, ← he]
  have hm : MapsTo F (ball 0 1) (ball 0 1) := by
    intro z hz
    rw [mem_ball, dist_zero_right]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hp.le]
    have hz' := mem_ball_zero_iff.mp hz
    have hw' := mem_ball_zero_iff.mp hw
    have hsmall : ‖ζ‖ * ‖g z‖ ≤ ‖ζ‖ := mul_le_of_le_one_right (norm_nonneg _) (hbound z hz)
    have hdiff : ‖z - w‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hdiff hp.le
    unfold ε at *
    linarith
  have hi := multiplier (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hm hw hf
  rw [(hd w hw).deriv, h, mul_one, ← ofReal_one, ← ofReal_add, Complex.norm_of_nonneg (by positivity)] at hi
  linarith
public structure Factor (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball 0 1)
  bounded : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1
  nz : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0
namespace Factor
variable (h : Factor g) {r : ℝ}
public def quotient (hr : r < 1) : QuotientOn where
  K := closedBall 0 r
  compact := isCompact_closedBall _ _
  F := id
  D := g
  num := continuous_id.continuousOn
  den := fun z hz => (h.analytic z (closedBall_subset_ball hr hz)).continuousAt.continuousWithinAt
  coprime := fun z hz hzero => (h.nz z (closedBall_subset_ball hr hz) hzero).elim
include h
lemma smaller (hw : w ∈ ball (0 : ℂ) 1) (he : w = ζ * g w) : ‖w‖ ≤ ‖ζ‖ := by
  calc
    ‖w‖ = ‖ζ‖ * ‖g w‖ := (congrArg norm he).trans (norm_mul _ _)
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (h.bounded w hw)
lemma regular (hr : r < 1) : (h.quotient hr).Regular (ball 0 r) := by
  intro ζ hζ w hw
  have hw' : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr hw.1
  have he : w = ζ * g w := hw.2
  have ha := h.analytic w hw'
  have hn := h.nz w hw'
  refine ⟨ball_subset_interior_closedBall (mem_ball_zero_iff.mpr
    ((h.smaller hw' he).trans_lt (mem_ball_zero_iff.mp hζ))), analyticAt_id.div ha hn, ?_⟩
  have hsimple := simple h.analytic.differentiableOn h.bounded hw'
    (ball_subset_ball hr.le hζ) he
  change deriv (fun z => z / g z) w ≠ 0
  rw [((hasDerivAt_id' w).fun_div ha.differentiableAt.hasDerivAt hn).deriv]
  refine div_ne_zero ?_ (pow_ne_zero _ hn)
  have heq : 1 * g w - w * deriv g w = g w * (1 - ζ * deriv g w) := by
    calc
      _ = 1 * g w - (ζ * g w) * deriv g w := by nth_rw 2 [he]
      _ = _ := by ring
  rw [heq]
  exact mul_ne_zero hn (sub_ne_zero.mpr hsimple.symm)
lemma local_solution (hr : r < 1) (hr0 : 0 < r) :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (ball 0 r) ∧
      ∀ ζ ∈ ball (0 : ℂ) r, (X ζ ∈ ball (0 : ℂ) 1 ∧ X ζ = ζ * g (X ζ)) ∧
        ∀ w, w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w → w = X ζ := by
  have h0 : ∃! z, (h.quotient hr).Solves 0 z := by
    refine ⟨0, ⟨mem_closedBall_self hr0.le, ?_⟩, ?_⟩
    · change (0 : ℂ) = 0 * g 0
      rw [zero_mul]
    · intro z h0
      exact h0.2.trans (zero_mul _)
  obtain ⟨X, ha, he⟩ := (h.quotient hr).branch (h.regular hr)
    (convex_ball _ _).isPreconnected isOpen_ball ⟨0, mem_ball_self hr0, h0⟩
  refine ⟨X, ha, ?_⟩
  intro ζ hζ
  obtain ⟨hs, hu⟩ := he ζ hζ
  refine ⟨⟨closedBall_subset_ball hr hs.1, hs.2⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  exact hu w ⟨mem_closedBall_zero_iff.mpr
    ((h.smaller hw hw').trans (mem_ball_zero_iff.mp hζ).le), hw'⟩
theorem solve :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (ball 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, (X ζ ∈ ball (0 : ℂ) 1 ∧ X ζ = ζ * g (X ζ)) ∧
        ∀ w, w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w → w = X ζ := by
  have hex : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ w, (w ∈ ball (0 : ℂ) 1 ∧ w = ζ * g w) ∧
      ∀ v, v ∈ ball (0 : ℂ) 1 ∧ v = ζ * g v → v = w := by
    intro ζ hζ
    obtain ⟨r, hζr, hr⟩ := exists_between (mem_ball_zero_iff.mp hζ)
    obtain ⟨X, _, he⟩ := h.local_solution hr ((norm_nonneg _).trans_lt hζr)
    exact ⟨X ζ, he ζ (mem_ball_zero_iff.mpr hζr)⟩
  choose! X hx using hex
  refine ⟨X, ?_, hx⟩
  intro ζ hζ
  obtain ⟨r, hζr, hr⟩ := exists_between (mem_ball_zero_iff.mp hζ)
  obtain ⟨Y, ha, he⟩ := h.local_solution hr ((norm_nonneg _).trans_lt hζr)
  have hz := mem_ball_zero_iff.mpr hζr
  apply (ha ζ hz).congr
  filter_upwards [isOpen_ball.mem_nhds hz] with t ht
  exact (hx t (ball_subset_ball hr.le ht)).2 _ (he t ht).1
end Factor
end Krzyz.Fixed
end

-- === MOD 21: Krzyz.Primary ===
noncomputable section
open Metric Complex Set Filter Topology
namespace Krzyz.Phase
variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f)
public def diskY (w : ℂ) : ℂ := I * ∑ j, (a.mass j : ℂ) * herglotz (a.node j) w
lemma analytic_diskY : AnalyticOnNhd ℂ (diskY a) (ball 0 1) := by
  intro w hw
  have ha : AnalyticAt ℂ (fun w => ∑ j, (a.mass j : ℂ) * herglotz (a.node j) w) w :=
    Finset.analyticAt_fun_sum _ (fun j _ => analyticAt_const.mul
      ((herglotz_diff (a.unit j)).analyticOnNhd isOpen_ball w hw))
  exact analyticAt_const.mul ha
lemma im_diskY {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 0 ≤ (diskY a w).im := by
  rw [diskY, I_mul_im, re_sum]
  apply Finset.sum_nonneg
  intro j _
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (a.positive j).le (herglotz_re_pos (a.unit j) hw).le
lemma lift_factor (n : ℕ) : Fixed.Factor (fun w => lift n (diskY a w)) := by
  refine ⟨fun w hw => (analytic_lift n _).comp (analytic_diskY a w hw), ?_, fun w _ => exp_ne_zero _⟩
  intro w hw
  rw [lift_norm, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (im_diskY a hw)) (by positivity)
lemma lift_add (n : ℕ) (z w : ℂ) : lift n (z + w) = lift n z * lift n w := by
  simp only [lift, mul_add, add_div, Complex.exp_add]
open Krzyz.Slit (upper)
public def IsPrimary (n : ℕ) (X : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ X Krzyz.Slit.upper ∧ ∀ q ∈ Krzyz.Slit.upper, X q ∈ Krzyz.Slit.upper ∧ Q a n (X q) = q ∧
    (∀ z ∈ Krzyz.Slit.upper, Q a n z = q → z = X q) ∧ X (q + period n) = X q + period n
theorem primary (hn : 1 ≤ n) : ∃ X : ℂ → ℂ, IsPrimary a n X := by
  obtain ⟨W, ha, hw⟩ := (lift_factor a n).solve
  let X (q : ℂ) := q + diskY a (W (lift n q))
  refine ⟨X, ?_, ?_⟩
  · intro q hq
    have hq' := lift_disk hn hq
    have hc : AnalyticAt ℂ (fun w => diskY a (W w)) (lift n q) :=
      (analytic_diskY a _ (hw _ hq').1.1).comp (ha _ hq')
    exact analyticAt_id.add (hc.comp (analytic_lift n q))
  intro q hq
  obtain ⟨⟨hw', he⟩, hu⟩ := hw _ (lift_disk hn hq)
  have hl : lift n (X q) = W (lift n q) := (lift_add n q _).trans he.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 0 < (q + diskY a (W (lift n q))).im
    rw [add_im]
    exact add_pos_of_pos_of_nonneg hq (im_diskY a hw')
  · change X q - diskY a (lift n (X q)) = q
    rw [hl]
    exact add_sub_cancel_right _ _
  · intro z hz h
    have heq : z = q + diskY a (lift n z) := sub_eq_iff_eq_add.mp h
    have hwz : lift n z = W (lift n q) := by
      apply hu
      refine ⟨lift_disk hn hz, ?_⟩
      exact (congrArg (lift n) heq).trans (lift_add _ _ _)
    exact heq.trans (congrArg (fun w => q + diskY a w) hwz)
  · simp only [X, lift_periodic hn]
    ring
end Krzyz.Phase
end

-- === MOD 22: Krzyz.Positive ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Phase
open Krzyz.Slit (upper upper_open)
variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f) {z : ℂ}
private lemma cayley_re_m22 (w : ℂ) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, div_re]
  simp only [one_re, one_im, sub_re, add_re, sub_im, add_im, normSq_apply]
  ring
private lemma sinh_factor (b : ℝ) :
    Real.sinh b * (2 * Real.exp (-b)) = 1 - Real.exp (-b) ^ 2 := by
  rw [Real.sinh_eq, Real.exp_neg]
  field_simp
lemma term_slope_norm {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (z : ℂ) :
    Real.sinh (z.im / n) * ‖-2 * (v * lift n z) / (1 - v * lift n z) ^ 2‖ =
      (term n v z).re := by
  rw [term, herglotz, cayley_re_m22, norm_div, norm_pow, norm_mul, norm_neg, norm_ofNat,
    norm_mul, hv, one_mul, lift_norm, neg_div, ← mul_div_assoc, sinh_factor]
theorem slope_estimate (hn : 1 ≤ n) (hz : z ∈ Krzyz.Slit.upper) :
    Real.sinh (z.im / n) * ‖slope a n (lift n z) + n‖ ≤ (Y a n z).im := by
  have hp : 0 < z.im / n := div_pos hz (by positivity)
  rw [slope, sub_add_cancel, Y, I_mul_im, re_sum]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sinh_pos_iff.mpr hp).le)
  rw [Finset.mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro j _
  rw [norm_mul, Complex.norm_of_nonneg (a.positive j).le, mul_left_comm, term_slope_norm (a.unit j)]
  simp
theorem re_deriv_pos (hn : 1 ≤ n) (hz : z ∈ Krzyz.Slit.upper) (hq : 0 ≤ (Q a n z).im) :
    0 < (deriv (Q a n) z).re := by
  have hn' : (0 : ℝ) < n := by positivity
  have hb : 0 < z.im / n := div_pos hz hn'
  have hlt := (div_lt_iff₀ hn').mp (Real.self_lt_sinh_iff.mpr hb)
  rw [Q, sub_im] at hq
  have hs := (slope_estimate a hn hz).trans (sub_nonneg.mp hq)
  have hnorm := lt_of_mul_lt_mul_left (hs.trans_lt hlt) (Real.sinh_pos_iff.mpr hb).le
  have hr := (Complex.re_le_norm _).trans_lt hnorm
  rw [add_re, natCast_re] at hr
  rw [(hasDerivAt_Q a hn (regular_nonreal a hn (ne_of_gt hz))).deriv,
    ← Complex.ofReal_natCast, div_ofReal_re, neg_re]
  exact div_pos (by linarith) hn'
private lemma inv_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  rw [inv_re]
  exact div_pos hw (normSq_pos.mpr hn)
namespace IsPrimary
variable {a} {X : ℂ → ℂ} (h : IsPrimary a n X)
include h
theorem derivative (hn : 1 ≤ n) {q : ℂ} (hq : q ∈ Krzyz.Slit.upper) :
    deriv X q = (deriv (Q a n) (X q))⁻¹ ∧ 0 < (deriv X q).re := by
  obtain ⟨hz, hv, _⟩ := h.2 q hq
  have ha := analytic_Q a (regular_nonreal a hn (ne_of_gt hz))
  have he : id =ᶠ[𝓝 q] Q a n ∘ X := by
    filter_upwards [upper_open.mem_nhds hq] with w hw using (h.2 w hw).2.1.symm
  have hd := ((ha.differentiableAt.hasDerivAt.comp q
    (h.1 q hq).differentiableAt.hasDerivAt).congr_of_eventuallyEq he).unique (hasDerivAt_id _)
  have hd' := (inv_eq_of_mul_eq_one_right hd).symm
  refine ⟨hd', ?_⟩
  rw [hd']
  exact inv_re_pos (re_deriv_pos a hn hz (hv.symm ▸ (show 0 < q.im from hq).le))
theorem continuation (hn : 1 ≤ n) (hz : z ∈ Krzyz.Slit.upper) {t : ℝ} (ht : Q a n z = t) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G t ∧ G t = z ∧ Q a n ∘ G =ᶠ[𝓝 (t : ℂ)] id ∧
      0 < (deriv G t).re ∧ ∀ᶠ w in 𝓝[Krzyz.Slit.upper] (t : ℂ), G =ᶠ[𝓝 w] X := by
  have hp := re_deriv_pos a hn hz (by simp [ht])
  have ha := analytic_Q a (regular_nonreal a hn (ne_of_gt hz))
  have hd := ha.hasStrictDerivAt
  have hnz : deriv (Q a n) z ≠ 0 := by intro he; simp [he] at hp
  let G := hd.localInverse (Q a n) (deriv (Q a n) z) z hnz
  have hg : AnalyticAt ℂ G (Q a n z) := ha.analyticAt_localInverse hnz
  have hv : G (Q a n z) = z := (hd.eventually_left_inverse hnz).self_of_nhds
  have hi : Q a n ∘ G =ᶠ[𝓝 (Q a n z)] id := hd.eventually_right_inverse hnz
  have hg' : deriv G (Q a n z) = (deriv (Q a n) z)⁻¹ := (hd.to_localInverse hnz).hasDerivAt.deriv
  rw [← ht]
  refine ⟨G, hg, hv, hi, hg'.symm ▸ inv_re_pos hp, ?_⟩
  have hmem := hg.continuousAt.eventually (upper_open.eventually_mem (hv.symm ▸ hz))
  filter_upwards [self_mem_nhdsWithin, (hmem.and hi).eventually_nhds.filter_mono
    nhdsWithin_le_nhds] with w hw hnear
  filter_upwards [hnear, upper_open.mem_nhds hw] with y hy hy'
  exact (h.2 y hy').2.2.1 _ hy.1 hy.2
end IsPrimary
end Krzyz.Phase
end

-- === MOD 23: Krzyz.Residue ===
noncomputable section
open Filter Topology Set Complex Bornology
namespace Krzyz.Phase
variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f) {u : ℂ} {j : Fin N}
public def cleared (n : ℕ) (j : Fin N) (u z : ℂ) : ℂ :=
  if z = u then 2 * n * (a.mass j : ℂ) else (z - u) * Q a n z
theorem analytic_cleared (hn : 1 ≤ n) (hp : a.node j * lift n u = 1) :
    AnalyticAt ℂ (cleared a n j u) u := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  let D (z : ℂ) := 1 - a.node j * lift n z
  have hD : AnalyticAt ℂ D u := analyticAt_const.sub
    (analyticAt_const.mul (analytic_lift n u))
  have hu : D u = 0 := by simp only [D, hp, sub_self]
  let H := dslope D u
  have hH : AnalyticAt ℂ H u := by
    obtain ⟨p, h⟩ := hD
    exact h.has_fpower_series_dslope_fslope.analyticAt
  have hHu : H u = -(I / n) := by
    have hd := ((lift_deriv n u).const_mul (a.node j)).const_sub 1
    rw [show H u = deriv D u from dslope_same _ _]
    change deriv (fun z => 1 - a.node j * lift n z) u = _
    rw [hd.deriv, ← mul_assoc, hp, one_mul]
  have hH0 : H u ≠ 0 := hHu.symm ▸ neg_ne_zero.mpr (div_ne_zero I_ne_zero hn0)
  let E (z : ℂ) := (1 + a.node j * lift n z) / H z
  have hE : AnalyticAt ℂ E u :=
    (analyticAt_const.add (analyticAt_const.mul (analytic_lift n u))).div hH hH0
  have hEu : E u = 2 * I * n := by
    unfold E
    rw [hp, div_eq_iff hH0, hHu]
    field_simp
    ring_nf
    simp [I_sq]
  have hEz {z : ℂ} (h : z ≠ u) : E z = (z - u) * term n (a.node j) z := by
    unfold E H
    rw [dslope_of_ne _ h, slope_def_field, hu, sub_zero, div_div_eq_mul_div]
    unfold D term herglotz
    ring
  let R (z : ℂ) := ∑ i ∈ Finset.univ.erase j, (a.mass i : ℂ) * term n (a.node i) z
  have hR : AnalyticAt ℂ R u := by
    apply Finset.analyticAt_fun_sum
    intro i hi
    apply analyticAt_const.mul
    apply analytic_term
    intro he
    exact (Finset.mem_erase.mp hi).1
      (a.distinct (mul_right_cancel₀ (show lift n u ≠ 0 from exp_ne_zero _) (he.trans hp.symm)))
  let G (z : ℂ) := (z - u) * z - I * ((a.mass j : ℂ) * E z + (z - u) * R z)
  have hd : AnalyticAt ℂ (fun z => z - u) u := analyticAt_id.sub analyticAt_const
  have hG : AnalyticAt ℂ G u := (hd.mul analyticAt_id).sub
    (analyticAt_const.mul ((analyticAt_const.mul hE).add (hd.mul hR)))
  have he : cleared a n j u = G := by
    funext z
    by_cases hz : z = u
    · subst z
      simp only [cleared, ↓reduceIte, G, hEu, sub_self, zero_mul, add_zero]
      ring_nf
      simp [I_sq]
    · simp only [cleared, hz, ↓reduceIte, G, Q, Y, hEz hz]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      unfold R
      ring
  rwa [he]
public structure OnePole (n : ℕ) (j : Fin N) (u : ℂ) (K : Set ℂ) : Prop where
  degree : 1 ≤ n
  compact : IsCompact K
  inside : u ∈ K
  pole : a.node j * lift n u = 1
  regular : ∀ z ∈ K, z ≠ u → RegularAt a n z
namespace OnePole
variable {a} {K : Set ℂ} (s : OnePole a n j u K)
public def quotient : QuotientOn where
  K := K
  compact := s.compact
  F := cleared a n j u
  D := fun z => z - u
  num := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases h : z = u
    · subst z
      exact (analytic_cleared a s.degree s.pole).continuousAt
    have hdiff : ContinuousAt (fun w : ℂ => w - u) z := continuousAt_id.sub continuousAt_const
    apply ContinuousAt.congr (hdiff.mul
      (analytic_Q a (s.regular _ hz h)).continuousAt)
    filter_upwards [eventually_ne_nhds h] with y hy
    simp [cleared, hy]
  den := (continuous_id.sub continuous_const).continuousOn
  coprime := by
    intro z _ h
    have he : z = u := sub_eq_zero.mp h
    subst z
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt s.degree
    have hm : (a.mass j : ℂ) ≠ 0 := by exact_mod_cast (a.positive j).ne'
    simp [cleared, hn, hm]
theorem value {z : ℂ} (h : z ≠ u) : s.quotient.Q z = Q a n z := by
  change cleared a n j u z / (z - u) = _
  simp [cleared, h, sub_ne_zero.mpr h]
lemma germ {z : ℂ} (h : z ≠ u) : s.quotient.Q =ᶠ[𝓝 z] Q a n := by
  filter_upwards [eventually_ne_nhds h] with y hy using s.value hy
theorem regular_of_roots (T : Set ℂ)
    (hroots : ∀ w, slope a n w = 0 → ‖w‖ = 1)
    (hloc : ∀ z ∈ K, z ≠ u → Q a n z ∈ T → z ∈ interior K)
    (hreal : ∀ z ∈ K, z ≠ u → Q a n z ∈ T → z.im = 0 → deriv (Q a n) z ≠ 0) :
    s.quotient.Regular T := by
  intro q hq z hz
  have hu : z ≠ u := sub_ne_zero.mp (s.quotient.den_ne hz)
  have ht : Q a n z ∈ T := by rwa [← s.value hu, s.quotient.value hz]
  refine ⟨hloc z hz.1 hu ht, (analytic_Q a (s.regular z hz.1 hu)).congr (s.germ hu).symm, ?_⟩
  rw [(s.germ hu).deriv_eq]
  by_cases hr : z.im = 0
  · exact hreal z hz.1 hu ht hr
  exact nonreal_deriv_ne_zero a s.degree hroots hr
theorem limit_derivative {l r : ℝ} {X : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ X (Slit.target l r))
    (hs : ∀ q ∈ Slit.target l r, s.quotient.Solves q (X q)) :
    Tendsto (fun q => q ^ 2 * deriv X q) (cobounded ℂ) (𝓝 (-(2 * n * (a.mass j : ℂ)))) := by
  have he := Slit.Geometry.outside_compact l r
  have hv : s.quotient.F u = 2 * n * (a.mass j : ℂ) := by simp [quotient, cleared]
  rw [← hv]
  apply s.quotient.scaled_derivative s.inside (fun _ => rfl)
    (analytic_cleared a s.degree s.pole) (he.mono hs)
  filter_upwards [he] with q hq
  refine ⟨(ha _ hq).differentiableAt, ?_⟩
  filter_upwards [(Slit.isOpen _ _).mem_nhds hq] with w hw using s.quotient.value (hs _ hw)
end OnePole
end Krzyz.Phase
end

-- === MOD 24: Krzyz.Traces ===
noncomputable section
open Set Filter Topology Complex ComplexConjugate
namespace Krzyz.Phase.OnePole
open Krzyz.Slit (upper)
variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {u l r : ℝ}
    {K : Set ℂ} (s : OnePole a n j (u : ℂ) K) {X Z : ℂ → ℂ}
lemma reflection (w : ℂ) : s.quotient.Q (conj w) = conj (s.quotient.Q w) := by
  by_cases h : w = (u : ℂ)
  · subst w
    simp [QuotientOn.Q, quotient]
  · have h' : conj w ≠ (u : ℂ) := by
      intro he
      exact h (by simpa using congrArg (conj : ℂ → ℂ) he)
    rw [s.value h', s.value h, conj_Q]
theorem traces (hX : IsPrimary a n X) (hZ : Slit.IsInverse s.quotient Z l r)
    {t : ℝ} {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) (ht : Q a n z = t)
    (hside : ∀ᶠ w in 𝓝 (conj z), 0 < (Q a n w).im → w ∈ K) :
    ∃ D : ℂ, 0 < D.re ∧
      Tendsto X (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 z) ∧
      Tendsto (deriv X) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 D) ∧
      Tendsto Z (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (conj z)) ∧
      Tendsto (deriv Z) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (conj D)) := by
  obtain ⟨G, ha, hg, hi, hd, he⟩ := hX.continuation s.degree hz ht
  have hval : Tendsto G (𝓝 (t : ℂ)) (𝓝 z) := by simpa only [hg] using ha.continuousAt.tendsto
  refine ⟨deriv G t, hd,
    (hval.mono_left nhdsWithin_le_nhds).congr' (he.mono fun _ h => h.eq_of_nhds),
    (ha.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (he.mono fun _ h => h.deriv_eq), ?_⟩
  have hn : z.im ≠ 0 := ne_of_gt hz
  have hn' : (conj z).im ≠ 0 := by simpa using hn
  have hu {w : ℂ} (h : w.im ≠ 0) : w ≠ (u : ℂ) := by intro he; simp [he] at h
  have hi' : s.quotient.Q ∘ G =ᶠ[𝓝 (t : ℂ)] id := by
    filter_upwards [hi, hval.eventually (s.germ (hu hn))] with y hy hy'
    exact hy'.trans hy
  have ha' : AnalyticAt ℂ s.quotient.Q (conj (G t)) := by
    rw [hg]
    exact (analytic_Q a (regular_nonreal a s.degree hn')).congr (s.germ (hu hn')).symm
  have hs : ∀ᶠ y in 𝓝 (conj (G t)),
      0 < (s.quotient.Q y).im → y ∈ s.quotient.K ∧ s.quotient.D y ≠ 0 := by
    rw [hg]
    filter_upwards [hside, eventually_ne_nhds (hu hn')] with y hy hy'
    rw [s.value hy']
    exact fun h => ⟨hy h, sub_ne_zero.mpr hy'⟩
  simpa only [hg] using Slit.conjugate_trace hZ s.reflection ha.differentiableAt hi' ha' hs
end Krzyz.Phase.OnePole
end

-- === MOD 25: Krzyz.Germs ===
noncomputable section
open Set Filter Topology Complex ComplexConjugate
namespace Krzyz
open Slit (upper)
public def ConjugateGerms (X Z : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ X =ᶠ[𝓝[Krzyz.Slit.upper] (x : ℂ)] G ∧
    Z =ᶠ[𝓝[Krzyz.Slit.upper] (x : ℂ)] conj ∘ G ∘ conj
variable {X Z W U : ℂ → ℂ} {x : ℝ}
lemma ConjugateGerms.neg (h : ConjugateGerms X Z x) : ConjugateGerms (-X) (-Z) x := by
  obtain ⟨G, ha, hp, hs⟩ := h
  refine ⟨-G, ha.neg, hp.neg, ?_⟩
  filter_upwards [hs] with w hw
  simp [hw]
lemma ConjugateGerms.sub (h : ConjugateGerms X Z x) (h' : ConjugateGerms W U x) :
    ConjugateGerms (X - W) (Z - U) x := by
  obtain ⟨G, ha, hp, hs⟩ := h
  obtain ⟨H, hb, hq, ht⟩ := h'
  refine ⟨G - H, ha.sub hb, hp.sub hq, ?_⟩
  filter_upwards [hs, ht] with w hw hw'
  simp [hw, hw']
namespace Phase.OnePole
variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {u l r : ℝ}
    {K : Set ℂ} (s : OnePole a n j (u : ℂ) K)
theorem germs (hX : IsPrimary a n X) (hZ : Slit.IsInverse s.quotient Z l r)
    {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) (ht : Q a n z = x)
    (hside : ∀ᶠ w in 𝓝 (conj z), 0 < (Q a n w).im → w ∈ K) :
    ConjugateGerms X Z x := by
  obtain ⟨G, ha, hg, hi, _, he⟩ := hX.continuation s.degree hz ht
  refine ⟨G, ha, he.mono (fun _ h => h.eq_of_nhds.symm), ?_⟩
  let H := conj ∘ G ∘ conj
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
  have htend : Tendsto H (𝓝 (x : ℂ)) (𝓝 (conj z)) := by
    have hval : Tendsto G (𝓝 (x : ℂ)) (𝓝 z) := by simpa only [hg] using ha.continuousAt.tendsto
    exact (continuous_star.tendsto _).comp (hval.comp hc)
  have hn : conj z ≠ (u : ℂ) := by
    intro h
    have h0 := congrArg im h
    simp at h0
    exact (ne_of_gt hz) h0
  have hv : ∀ᶠ w in 𝓝 (x : ℂ), Q a n (H w) = w ∧
      (0 < (Q a n (H w)).im → H w ∈ K) ∧ H w ≠ (u : ℂ) := by
    filter_upwards [hc.eventually hi, htend.eventually hside,
      htend.eventually (eventually_ne_nhds hn)] with w hw hs hn'
    refine ⟨?_, hs, hn'⟩
    simp only [H, Function.comp_apply, conj_Q, show Q a n (G (conj w)) = conj w from hw,
      starRingEnd_self_apply]
  filter_upwards [self_mem_nhdsWithin, hv.filter_mono nhdsWithin_le_nhds] with w hw hw'
  obtain ⟨heq, hs, hn'⟩ := hw'
  have hk : H w ∈ K := hs (heq.symm ▸ (show 0 < w.im from hw))
  have hq : s.quotient.Q (H w) = w := (s.value hn').trans heq
  exact ((hZ w (Slit.mem_target.mpr (Or.inl (ne_of_gt hw)))).2 _
    ⟨hk, (div_eq_iff (show s.quotient.D (H w) ≠ 0 from sub_ne_zero.mpr hn')).mp hq⟩).symm
end Phase.OnePole
end Krzyz
end

-- === MOD 26: Krzyz.Reflection ===
noncomputable section
open Set Filter Topology Complex ComplexConjugate
namespace Krzyz.HalfPlane
open Krzyz.Slit (upper)
variable {D Z G : ℂ → ℂ} {x T : ℝ}
private lemma closed_side (hd : DiffContOnCl ℂ D Krzyz.Slit.upper) (hg : AnalyticAt ℂ G x)
    (he : D =ᶠ[𝓝[Krzyz.Slit.upper] (x : ℂ)] G) :
    ∀ᶠ w in 𝓝 (x : ℂ), 0 ≤ w.im → D w = G w := by
  have he' : ∀ᶠ w in 𝓝 (x : ℂ), w ∈ Krzyz.Slit.upper → D w = G w := eventually_nhdsWithin_iff.mp he
  filter_upwards [he'.eventually_nhds, hg.eventually_analyticAt] with w hw hw'
  intro hi
  have hcl : w ∈ closure Krzyz.Slit.upper := by rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]; exact hi
  let : NeBot (𝓝[Krzyz.Slit.upper] w) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique_of_eventuallyEq ((hd.continuousOn w hcl).mono subset_closure)
    hw'.continuousAt.continuousWithinAt (eventually_nhdsWithin_iff.mpr hw)
lemma even_of_conjugate (hd : DiffContOnCl ℂ D Krzyz.Slit.upper) (hz : DiffContOnCl ℂ Z Krzyz.Slit.upper)
    (h : ConjugateGerms D Z x) :
    (Z x).im = -(D x).im ∧ EvenExtension (D - Z) x := by
  obtain ⟨G, hg, hp, hs⟩ := h
  have hc : AnalyticAt ℂ (conj ∘ G ∘ conj) x := by
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
      simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
    have he : ∀ᶠ w in 𝓝 (x : ℂ), DifferentiableAt ℂ (conj ∘ G ∘ conj) w := by
      filter_upwards [ht.eventually hg.eventually_analyticAt] with w hw
      simpa using hw.differentiableAt.conj_conj
    exact analyticAt_iff_eventually_differentiableAt.mpr he
  have hd' := closed_side hd hg hp
  have hz' := closed_side hz hc hs
  constructor
  · rw [hd'.self_of_nhds (by simp), hz'.self_of_nhds (by simp)]
    simp
  refine ⟨G - (conj ∘ G ∘ conj), hg.sub hc, ?_, ?_⟩
  · intro w
    simp
    ring
  filter_upwards [hd', hz'] with w hw hw'
  exact fun hi => congrArg₂ (· - ·) (hw hi) (hw' hi)
public structure MatchingAt (D Z : ℂ → ℂ) (x : ℝ) : Prop where
  regular : DiffContOnCl ℂ Z Krzyz.Slit.upper
  bounded : ∃ C, ∀ z ∈ Krzyz.Slit.upper, |(Z z).im| ≤ C
  trace : ∀ y : ℝ, (Z y).im = 0 ∨ (Z y).im = -(D y).im
  exterior : ∃ y : ℝ, (Z y).im = 0
  germs : ConjugateGerms D Z x
public structure Matched (D : ℂ → ℂ) (T : ℝ) : Prop where
  pos : 0 < T
  periodic : Function.Periodic (fun y : ℝ => (D y).im) T
  regular : DiffContOnCl ℂ D Krzyz.Slit.upper
  bounded : ∃ C, ∀ z ∈ Krzyz.Slit.upper, |(D z).im| ≤ C
  pieces : ∀ x : ℝ, (D x).im ≠ 0 → ∃ Z, MatchingAt D Z x
namespace Matched
variable (h : Matched D T)
include h
lemma neg : Matched (-D) T := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨h.pos, ?_, h.regular.neg, ⟨C, ?_⟩, ?_⟩
  · intro y
    simpa using congrArg Neg.neg (h.periodic y)
  · intro z hz
    simpa using hC z hz
  intro x hx
  obtain ⟨Z, s⟩ := h.pieces x (by simpa using hx)
  obtain ⟨B, hB⟩ := s.bounded
  refine ⟨-Z, s.regular.neg, ⟨B, ?_⟩, ?_, ?_, s.germs.neg⟩
  · intro z hz
    simpa using hB z hz
  · intro y
    rcases s.trace y with hy|hy <;> simp [hy]
  · obtain ⟨y, hy⟩ := s.exterior
    exact ⟨y, by simp [hy]⟩
theorem nonpos (y : ℝ) : (D y).im ≤ 0 := by
  have hc : Continuous (fun z : ℝ => (D z).im) :=
    continuous_im.comp (h.regular.continuousOn.comp_continuous continuous_ofReal
      (fun x => real_mem x))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr h.pos.le) hc.continuousOn
  have hm (t : ℝ) : (D t).im ≤ (D x).im := by
    obtain ⟨w, hw, he⟩ := h.periodic.exists_mem_Ico h.pos t 0
    rw [zero_add] at hw
    exact he.le.trans (hx (Ico_subset_Icc_self hw))
  by_contra! hp
  have hx' := hp.trans_le (hm y)
  obtain ⟨Z, s⟩ := h.pieces x hx'.ne'
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨B, hB⟩ := s.bounded
  have hb : ∃ L, ∀ z ∈ Krzyz.Slit.upper, ((D - Z) z).im ≤ L := by
    refine ⟨C + B, fun z hz => ?_⟩
    rw [Pi.sub_apply, sub_im, sub_eq_add_neg]
    exact add_le_add ((le_abs_self _).trans (hC z hz)) ((neg_le_abs _).trans (hB z hz))
  obtain ⟨hinner, href⟩ := even_of_conjugate h.regular s.regular s.germs
  have hm' (t : ℝ) : ((D - Z) t).im ≤ ((D - Z) x).im := by
    simp only [Pi.sub_apply, sub_im, hinner]
    rcases s.trace t with ht|ht <;> linarith [hm t]
  obtain ⟨w, hw⟩ := s.exterior
  have he := strong (h.regular.sub s.regular) hb hm' href w
  simp only [Pi.sub_apply, sub_im, hinner, hw] at he
  linarith [hm w]
theorem boundary (x : ℝ) : (D x).im = 0 :=
  le_antisymm (h.nonpos x) (by simpa using h.neg.nonpos x)
theorem constant : ∃ c : ℝ, ∀ z ∈ Krzyz.Slit.upper, D z = c :=
  real_constant h.regular h.bounded h.boundary
end Matched
end Krzyz.HalfPlane
end

-- === MOD 27: Krzyz.Recover ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Phase
open Krzyz.Slit (upper upper_open)
variable {n N M : ℕ} {f g X W : ℂ → ℂ} {a : Atoms N f} {b : Atoms M g}
  {T c : ℝ}
public def modelAtoms (hn : 1 ≤ n) : Atoms n (exampleFn n) where
  node := root n
  distinct := root_injective hn
  unit := norm_root hn
  mass := fun _ => 1 / (n : ℝ)
  positive := fun _ => by positivity
  repr := by
    intro z hz
    rw [average_kernel hn hz]
    rfl
private lemma upper_sub {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) (c : ℝ) : z - c ∈ Krzyz.Slit.upper := by
  simpa [Krzyz.Slit.upper] using hz
theorem translated (hn : 1 ≤ n) (ha : IsPrimary a n X) (hb : IsPrimary b n W)
    (hc : ∀ w ∈ Krzyz.Slit.upper, (X - W) w = (c : ℂ)) :
    EqOn (Q a n) (fun z => Q b n (z - c)) Krzyz.Slit.upper := by
  have hq {k : ℕ} {p : ℂ → ℂ} (d : Atoms k p) (z : ℂ) (hz : z ∈ Krzyz.Slit.upper) :
      AnalyticAt ℂ (Q d n) z := analytic_Q d (regular_nonreal d hn (ne_of_gt hz))
  have ht : AnalyticOnNhd ℂ (fun z => Q b n (z - c)) Krzyz.Slit.upper := by
    intro z hz
    have hlin : AnalyticAt ℂ (fun w => w - (c : ℂ)) z := analyticAt_id.sub analyticAt_const
    exact (hq b _ (upper_sub hz c)).comp (f := fun w => w - (c : ℂ)) hlin
  have hi : I ∈ Krzyz.Slit.upper := by simp [Krzyz.Slit.upper]
  obtain ⟨hx, he, _⟩ := ha.2 I hi
  apply (show AnalyticOnNhd ℂ (Q a n) Krzyz.Slit.upper from hq a).eqOn_of_preconnected_of_eventuallyEq
    ht (convex_halfSpace_im_gt 0).isPreconnected hx
  have hmem := (hq a _ hx).continuousAt.eventually
    (upper_open.eventually_mem (show Q a n (X I) ∈ Krzyz.Slit.upper by rwa [he]))
  filter_upwards [upper_open.mem_nhds hx, hmem] with z hz hqz
  have hu : X (Q a n z) = z := ((ha.2 _ hqz).2.2.1 z hz rfl).symm
  have heq := hc _ hqz
  rw [Pi.sub_apply, hu] at heq
  have hv : z - (c : ℂ) = W (Q a n z) := by rw [← heq, sub_sub_cancel]
  change Q a n z = Q b n (z - c)
  rw [hv, (hb.2 _ hqz).2.1]
lemma pole_exists (a : Atoms N f) (hn : 1 ≤ n) (j : Fin N) :
    ∃ u : ℝ, a.node j * lift n u = 1 := by
  have hnorm : ‖(a.node j)⁻¹‖ = 1 := by simp [a.unit j]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hnorm
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  refine ⟨n * θ, ?_⟩
  have hx : I * (↑((n : ℝ) * θ) : ℂ) / n = ↑θ * I := by
    push_cast
    field_simp
  rw [lift, hx, hθ, mul_inv_cancel₀ (norm_pos_iff.mp (by rw [a.unit]; norm_num))]
private lemma boundary_eq {F G : ℂ → ℂ} {u : ℝ} (hF : ContinuousAt F u)
    (hG : ContinuousAt G u) (he : EqOn F G Krzyz.Slit.upper) : F u = G u := by
  let : NeBot (𝓝[Krzyz.Slit.upper] (u : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (HalfPlane.real_mem _)
  exact tendsto_nhds_unique_of_eventuallyEq (hF.tendsto.mono_left nhdsWithin_le_nhds)
    (hG.tendsto.mono_left nhdsWithin_le_nhds) (eventuallyEq_of_mem self_mem_nhdsWithin he)
private lemma off_real {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) (u : ℝ) : z ≠ (u : ℂ) := by
  intro h
  simp [h, Krzyz.Slit.upper] at hz
theorem match_mass (hn : 1 ≤ n)
    (he : EqOn (Q a n) (fun z => Q b n (z - c)) Krzyz.Slit.upper)
    (j : Fin N) : ∃ k, a.mass j = b.mass k := by
  obtain ⟨u, hu⟩ := pole_exists a hn j
  have ha := (analytic_cleared a hn hu).continuousAt
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hshift : ContinuousAt (fun z : ℂ => z - c) (u : ℂ) := continuousAt_id.sub continuousAt_const
  have hsome : ∃ k, b.node k * lift n (u - (c : ℂ)) = 1 := by
    by_contra! hnone
    have hq : ContinuousAt (fun z => Q b n (z - c)) (u : ℂ) :=
      (analytic_Q b (show RegularAt b n (u - (c : ℂ)) from hnone)).continuousAt.comp
        (f := fun z => z - (c : ℂ)) hshift
    have hv : ContinuousAt (fun z : ℂ => (z - u) * Q b n (z - c)) (u : ℂ) :=
      (continuousAt_id.sub continuousAt_const).mul hq
    have hb := boundary_eq ha hv (by
      intro z hz
      simp only [cleared, off_real hz u, ↓reduceIte, he hz])
    have hm : (a.mass j : ℂ) ≠ 0 := by exact_mod_cast (a.positive j).ne'
    simp [cleared, hn0, hm] at hb
  obtain ⟨k, hk⟩ := hsome
  let v : ℂ := (u : ℂ) - c
  have hb : ContinuousAt (fun z => cleared b n k v (z - c)) (u : ℂ) :=
    (analytic_cleared b hn hk).continuousAt.comp (f := fun z => z - (c : ℂ)) hshift
  have hc := boundary_eq ha hb (by
    intro z hz
    have hne : z - (c : ℂ) ≠ v := sub_left_injective.ne (off_real hz u)
    simp only [cleared, off_real hz u, hne, ↓reduceIte, he hz]
    rw [show z - c - v = z - u from by unfold v; ring])
  have hm : 2 * (n : ℂ) * (a.mass j : ℂ) = 2 * n * (b.mass k : ℂ) := by
    simpa [cleared, v] using hc
  refine ⟨k, ?_⟩
  exact_mod_cast (mul_left_cancel₀ (mul_ne_zero two_ne_zero hn0) hm)
theorem recover_masses (hn : 1 ≤ n)
    (ha : IsPrimary a n X) (hb : IsPrimary (modelAtoms hn) n W)
    (h : HalfPlane.Matched (X - W) T) : ∀ j, a.mass j = 1 / (n : ℝ) := by
  obtain ⟨_, hc⟩ := h.constant
  have he := translated hn ha hb hc
  intro j
  obtain ⟨k, hk⟩ := match_mass hn he j
  exact hk
end Krzyz.Phase
end

-- === MOD 28: Krzyz.Reduction ===
noncomputable section
namespace Krzyz
variable {n N : ℕ} {f : ℂ → ℂ}
theorem lower_of_extremal (hn : 1 ≤ n) (hf : IsExtremal n f) :
    2 / Real.exp 1 ≤ ‖coeff n f‖ := by
  have hr : IsRotation n (model n 1 1) :=
    ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
  exact (norm_coeff_of_rotation hn hr).symm.le.trans
    (hf.2 _ (model_admissible hn norm_one norm_one))
theorem bound_of_maximizer (hn : 1 ≤ n) (hf : IsExtremal n f)
    (p : Period N) (m : p.Moments n ‖coeff n f‖) (c : p.Comparison)
    {g : ℂ → ℂ} (hg : Admissible g) : ‖coeff n g‖ ≤ 2 / Real.exp 1 :=
  (hf.2 g hg).trans (p.bound hn m c)
public def HasDegree (n N : ℕ) : Prop :=
  ∃ f, IsExtremal n f ∧ Normalized n f ∧ Nonempty (Atoms N f)
public def RepresentsMaxima (n : ℕ) : Prop :=
  ∀ g, IsExtremal n g → Normalized n g →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ Nonempty (Atoms k g)
public structure Selected (n N : ℕ) where
  f : ℂ → ℂ
  extremal : IsExtremal n f
  normalized : Normalized n f
  a : Atoms N f
  maximal : ∀ g, IsExtremal n g → Normalized n g →
    ∀ b : Atoms N g, b.objective n ≤ a.objective n
  p : Period N
  moments : p.Moments n ‖coeff n f‖
  comparison : p.Comparison
  patches : p.ModelPatches n
  matchArcs : ∀ hn : 1 ≤ n, N = n → p.outside = 0 →
    (∀ i, ∀ x ∈ p.pieces i, p.K i x = 0) →
    ∃ X W, Phase.IsPrimary a n X ∧ Phase.IsPrimary (Phase.modelAtoms hn) n W ∧
      HalfPlane.Matched (X - W) (Phase.period n)
theorem Selected.recover (s : Selected n N) (hn : 1 ≤ n) (he : N = n) (ho : s.p.outside = 0)
    (ht : ∀ i, ∀ x ∈ s.p.pieces i, s.p.K i x = 0) :
    ∀ i, s.a.mass i = 1 / (n : ℝ) := by
  obtain ⟨X, W, ha, hb, hm⟩ := s.matchArcs hn he ho ht
  exact Phase.recover_masses hn ha hb hm
theorem Selected.minimum_eq (s : Selected n N) (hn : 1 ≤ n) (hN : N ≤ n) : N = n :=
  hN.antisymm (s.p.full_degree hn s.moments s.comparison s.patches
    (lower_of_extremal hn s.extremal))
theorem Selected.masses (s : Selected n n) (hn : 1 ≤ n)
    (hf : IsExtremal n f) (hnorm : Normalized n f) (b : Atoms n f) :
    ∀ j, b.mass j = 1 / (n : ℝ) := by
  obtain ⟨ho, ht⟩ := s.p.tight hn s.moments s.comparison s.patches.continuous
    (lower_of_extremal hn s.extremal)
  have hm := s.recover hn rfl ho ht
  have he : s.a.objective n = 0 := by simp [Atoms.objective, hm]
  exact b.equal_masses ((s.maximal f hf hnorm b).trans_eq he)
theorem minimum_degree (hn : 1 ≤ n) (hex : ∃ f, IsExtremal n f)
    (hr : RepresentsMaxima n) :
    ∃ N, 1 ≤ N ∧ N ≤ n ∧ HasDegree n N ∧
      ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k := by
  classical
  obtain ⟨f, hf⟩ := hex
  obtain ⟨ζ, c, _, _, he, hnrm⟩ := exists_normalization hn hf
    ((show 0 < 2 / Real.exp 1 by positivity).trans_le (lower_of_extremal hn hf))
  obtain ⟨k, hk, hkn, ha⟩ := hr _ he hnrm
  have h : ∃ k, 1 ≤ k ∧ k ≤ n ∧ HasDegree n k :=
    ⟨k, hk, hkn, _, he, hnrm, ha⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec h
  exact ⟨Nat.find h, h1, h2, h3, fun _ h₁ h₂ h₃ => Nat.find_min' h ⟨h₁, h₂, h₃⟩⟩
public def PhaseConstruction (n : ℕ) : Prop :=
  ∀ N, 1 ≤ N → N ≤ n → HasDegree n N →
    (∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) → Nonempty (Selected n N)
theorem conclusion_of_phase (hn : 1 ≤ n)
    (hex : ∃ f, IsExtremal n f) (hr : RepresentsMaxima n) (phase : PhaseConstruction n)
    (hf : Admissible f) : ‖coeff n f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff n f‖ = 2 / Real.exp 1 ↔ IsRotation n f) := by
  obtain ⟨N, hpos, hle, hdeg, hmin⟩ := minimum_degree hn hex hr
  obtain ⟨s⟩ := phase N hpos hle hdeg hmin
  have hN := s.minimum_eq hn hle
  subst N
  have hub {g} (hg : Admissible g) :=
    bound_of_maximizer hn s.extremal s.p s.moments s.comparison hg
  refine ⟨hub hf, ?_, norm_coeff_of_rotation hn⟩
  intro he
  have hfe : IsExtremal n f := ⟨hf, fun g hg => (hub hg).trans_eq he.symm⟩
  obtain ⟨ζ, c, hζ, hc, hext, hnrm⟩ := exists_normalization hn hfe (by rw [he]; positivity)
  apply rotation_of_example hn hζ hc
  obtain ⟨k, hk, hkn, ⟨b⟩⟩ := hr _ hext hnrm
  have hkn' := hkn.antisymm (hmin k hk hkn ⟨_, hext, hnrm, ⟨b⟩⟩)
  subst k
  exact rigidity_of_masses hn hext hnrm b (s.masses hn hext hnrm b)
    ((hub hext.1).antisymm (lower_of_extremal hn hext))
end Krzyz
end

-- === MOD 29: Krzyz.Support ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Trace
variable {N n : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ}
theorem compress (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j) :
    ∃ k, k ≤ N ∧ (k = N → (∀ j, 0 < m j) ∧ Function.Injective v) ∧
      Nonempty (Atoms k (atomFn 1 v m)) := by
  let S := Finset.univ.filter (fun j => 0 < m j)
  let P := S.image v
  let e := P.equivFin
  let node : Fin P.card → ℂ := fun j => (e.symm j).val
  let mass (w : ℂ) := ∑ i ∈ S with v i = w, m i
  have hS : S.card ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hP : P.card ≤ S.card := Finset.card_image_le
  refine ⟨P.card, hP.trans hS, ?_, ⟨⟨node, Subtype.val_injective.comp e.symm.injective,
    ?_, mass ∘ node, ?_, ?_⟩⟩⟩
  · intro h
    have hs : S = Finset.univ :=
      (Finset.card_eq_iff_eq_univ S).mp (by rw [Fintype.card_fin]; omega)
    have hi : Set.InjOn v (S : Set (Fin N)) := Finset.card_image_iff.mp (by change P.card = S.card; omega)
    rw [hs, Finset.coe_univ, injOn_univ] at hi
    refine ⟨?_, hi⟩
    intro j
    have hj : j ∈ S := hs.symm ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm j).property
    exact (congrArg norm hi).symm.trans (hv i)
  · intro j
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (e.symm j).property
    exact Finset.sum_pos (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2)
      ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
  · intro z _
    let F (w : ℂ) := (mass w : ℂ) * herglotz w z
    have hsum : ∑ i, (m i : ℂ) * herglotz (v i) z = ∑ i ∈ S, (m i : ℂ) * herglotz (v i) z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hi0 : m i = 0 := le_antisymm (not_lt.mp (fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (hm i)
      simp [hi0]
    have he : ∑ j, F (node j) = ∑ w ∈ P, F w := by
      rw [← Finset.sum_coe_sort P F]
      exact e.symm.sum_comp (fun w => F w.val)
    have hvP : ∀ i ∈ S, v i ∈ P := fun i hi => Finset.mem_image_of_mem _ hi
    unfold atomFn
    rw [one_mul, hsum, ← Finset.sum_fiberwise_of_maps_to hvP]
    change exp (-_) = exp (-(∑ j, F (node j)))
    rw [he]
    congr 2
    apply Finset.sum_congr rfl
    intro w _
    unfold F mass
    rw [ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
lemma support_full (hN : N ≤ n) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    (hf : IsExtremal n (atomFn 1 v m)) (h0 : Normalized n (atomFn 1 v m))
    (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) :
    (∀ j, 0 < m j) ∧ Function.Injective v := by
  obtain ⟨k, hk, he, ⟨a⟩⟩ := compress hv hm
  have hp : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    have hs := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    rw [a.repr _ (Metric.mem_ball_self zero_lt_one)] at hs
    simp at hs
  exact he (hk.antisymm (hmin k hp (hk.trans hN) ⟨_, hf, h0, ⟨a⟩⟩))
end Krzyz.Trace
end

-- === MOD 30: Krzyz.Rotating ===
noncomputable section
open Complex Filter Topology
namespace Krzyz.Trace
variable {N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ : ℂ}
lemma analytic_atom (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    AnalyticAt ℂ (atomFn ξ v m) 0 := by
  have h : AnalyticAt ℂ (fun z => ∑ j, (m j : ℂ) * herglotz (v j) z) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (herglotz_analyticAt _)
  exact analyticAt_const.mul h.neg.cexp'
lemma analytic_family (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    AnalyticAt ℂ (Function.uncurry (family ξ v m d)) ((0,0) : ℂ × ℂ) := by
  let p : ℂ × ℂ := (0,0)
  have ht : AnalyticAt ℂ (fun w : ℂ × ℂ => w.1) p := analyticAt_fst
  have hb (b : ℝ) : AnalyticAt ℂ (fun w : ℂ × ℂ => exp (I * w.1 * b)) p :=
    ((analyticAt_const.mul ht).mul analyticAt_const).cexp'
  have hk (j : Fin N) : AnalyticAt ℂ
      (fun w : ℂ × ℂ => herglotz (v j * exp (I * w.1 * d.b j)) w.2) p := by
    have hprod : AnalyticAt ℂ (fun w : ℂ × ℂ => v j * exp (I * w.1 * d.b j) * w.2) p :=
      (analyticAt_const.mul (hb (d.b j))).mul analyticAt_snd
    exact (analyticAt_const.add hprod).div (analyticAt_const.sub hprod) (by simp [p])
  have hs : AnalyticAt ℂ (fun w : ℂ × ℂ => ∑ j, ((m j : ℂ) + w.1 * d.u j) *
      herglotz (v j * exp (I * w.1 * d.b j)) w.2) p :=
    Finset.analyticAt_fun_sum _ fun j _ =>
      (analyticAt_const.add (ht.mul analyticAt_const)).mul (hk j)
  exact (analyticAt_const.mul (hb d.c)).mul hs.neg.cexp'
private lemma scale_germ (n : ℕ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    iteratedDeriv n (fun z => f (c * z)) 0 = c ^ n * iteratedDeriv n f 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : deriv (fun z => f (c * z)) =ᶠ[𝓝 0] fun z => c * deriv f (c * z) := by
      have hc : Tendsto (fun z : ℂ => c * z) (𝓝 0) (𝓝 0) := by
        exact Continuous.tendsto' (by fun_prop) _ _ (mul_zero c)
      filter_upwards [hc.eventually hf.eventually_analyticAt] with z hz
      have hd := hz.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id' z).const_mul c)
      simpa only [Function.comp_def, mul_one, one_mul, mul_comm c] using hd.deriv
    rw [iteratedDeriv_succ', h.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
      ih hf.deriv, iteratedDeriv_succ', pow_succ]
    ring
theorem spin_coeff (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (n : ℕ) (t : ℂ) :
    coeff n (family ξ v m (spin n N) t) = coeff n (atomFn ξ v m) := by
  have he : family ξ v m (spin n N) t =
      fun z => exp (-((n : ℂ) * (I * t))) * atomFn ξ v m (exp (I * t) * z) := by
    funext z
    simp only [family, atomFn, spin, ofReal_zero, ofReal_one, ofReal_neg,
      ofReal_natCast, mul_zero, add_zero, mul_one, herglotz, mul_assoc]
    rw [show I * (t * -(n : ℂ)) = -((n : ℂ) * (I * t)) from by ring]
    ring
  rw [he, coeff_const_mul]
  unfold coeff
  rw [scale_germ n (analytic_atom ξ v m), ← Complex.exp_nat_mul, Complex.exp_neg]
  field_simp
end Krzyz.Trace
end

-- === MOD 31: Krzyz.Perturb ===
noncomputable section
namespace Krzyz.Perturb
open Filter Topology Set
theorem exists_lexicographic_perturbation_limit
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [FirstCountableTopology K] [Nonempty K]
    (J H : K → ℝ) (hJ : Continuous J) (hH : Continuous H)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0)) :
    ∃ (chosen : ℕ → K) (a : K) (φ : ℕ → ℕ),
      (∀ n, IsMaxOn (fun x => J x + δ n * H x) univ (chosen n)) ∧
      StrictMono φ ∧
      Tendsto (chosen ∘ φ) atTop (𝓝 a) ∧
      IsMaxOn J univ a ∧
      (∀ y, IsMaxOn J univ y → H y ≤ H a) := by
  have hpert_exists : ∀ n, ∃ x : K,
      IsMaxOn (fun y => J y + δ n * H y) univ x := by
    intro n
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (hJ.add ((continuous_const : Continuous fun _ : K => δ n).mul hH)).continuousOn
    exact ⟨x, hx⟩
  let chosen : ℕ → K := fun n => Classical.choose (hpert_exists n)
  have hchosen (n : ℕ) :
      IsMaxOn (fun y => J y + δ n * H y) univ (chosen n) :=
    Classical.choose_spec (hpert_exists n)
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (chosen n))
  have hJmax_exists : ∃ y : K, IsMaxOn J univ y := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hJ.continuousOn
    exact ⟨y, hy⟩
  obtain ⟨y₀, hy₀max⟩ := hJmax_exists
  have hJbound : ∀ y : K, J y ≤ J y₀ := by
    intro y
    exact (isMaxOn_iff.mp hy₀max) y (Set.mem_univ y)
  let xsub : ℕ → K := fun n => chosen (φ n)
  have hxlim : Tendsto xsub atTop (𝓝 a) := by
    simpa [xsub, Function.comp_def] using hlim
  have hδsub : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hδlim.comp hφ.tendsto_atTop
  have hJlim : Tendsto (fun n => J (xsub n)) atTop (𝓝 (J a)) := by
    simpa [Function.comp_def, xsub] using (hJ.tendsto a).comp hlim
  have hHlim : Tendsto (fun n => H (xsub n)) atTop (𝓝 (H a)) := by
    simpa [Function.comp_def, xsub] using (hH.tendsto a).comp hlim
  have hdiff : Tendsto (fun n => H (xsub n) - H y₀) atTop
      (𝓝 (H a - H y₀)) := by
    simpa using hHlim.sub_const (H y₀)
  have hprod : Tendsto (fun n => δ (φ n) * (H (xsub n) - H y₀)) atTop
      (𝓝 0) := by
    simpa using hδsub.mul hdiff
  have hcomparison_limit :
      Tendsto (fun n => J (xsub n) + δ (φ n) * (H (xsub n) - H y₀))
        atTop (𝓝 (J a)) := by
    simpa using hJlim.add hprod
  have hJlower : J y₀ ≤ J a := by
    apply ge_of_tendsto' hcomparison_limit
    intro n
    have hpert := (isMaxOn_iff.mp (hchosen (φ n))) y₀ (Set.mem_univ y₀)
    have hJle := hJbound (xsub n)
    dsimp [xsub] at hpert hJle ⊢
    nlinarith [hpert, hJle]
  have haJmax : IsMaxOn J univ a := by
    apply isMaxOn_iff.mpr
    intro y hy
    exact (hJbound y).trans hJlower
  have haHmax : ∀ y, IsMaxOn J univ y → H y ≤ H a := by
    intro y hymax
    have hy₀le : J y₀ ≤ J y := (isMaxOn_iff.mp hymax) y₀ (Set.mem_univ y₀)
    have hyle : J y ≤ J y₀ := hJbound y
    have hJeq : J y = J y₀ := le_antisymm hyle hy₀le
    have hpoint : ∀ n, H y ≤ H (xsub n) := by
      intro n
      have hpert := (isMaxOn_iff.mp (hchosen (φ n))) y (Set.mem_univ y)
      have hJle := hJbound (xsub n)
      have hmul : δ (φ n) * H y ≤ δ (φ n) * H (xsub n) := by
        dsimp [xsub] at hpert hJle ⊢
        rw [hJeq] at hpert
        nlinarith [hpert, hJle]
      exact le_of_mul_le_mul_left hmul (hδpos (φ n))
    exact ge_of_tendsto' hHlim hpoint
  exact ⟨chosen, a, φ, hchosen, hφ, hxlim, haJmax, haHmax⟩
theorem exists_lexicographic_limit_with_closed_condition
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [FirstCountableTopology K] [Nonempty K]
    (J H : K → ℝ) (hJ : Continuous J) (hH : Continuous H)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (U C : Set K) (hUopen : IsOpen U) (hCclosed : IsClosed C)
    (hJinside : ∀ x, IsMaxOn J univ x → x ∈ U)
    (hpertgood : ∀ n x,
      IsMaxOn (fun y => J y + δ n * H y) univ x → x ∈ U → x ∈ C) :
    ∃ (chosen : ℕ → K) (a : K) (φ : ℕ → ℕ),
      (∀ n, IsMaxOn (fun x => J x + δ n * H x) univ (chosen n)) ∧
      StrictMono φ ∧
      Tendsto (chosen ∘ φ) atTop (𝓝 a) ∧
      IsMaxOn J univ a ∧
      (∀ y, IsMaxOn J univ y → H y ≤ H a) ∧
      a ∈ C := by
  obtain ⟨chosen, a, φ, hchosen, hφ, hlim, haJmax, haHmax⟩ :=
    exists_lexicographic_perturbation_limit J H hJ hH δ hδpos hδlim
  have haU : a ∈ U := hJinside a haJmax
  have hUevent : ∀ᶠ n in atTop, (chosen ∘ φ) n ∈ U :=
    hlim.eventually (hUopen.mem_nhds haU)
  have hCevent : ∀ᶠ n in atTop, (chosen ∘ φ) n ∈ C :=
    hUevent.mono fun n hn => hpertgood (φ n) (chosen (φ n)) (hchosen (φ n)) hn
  have haC : a ∈ C := hCclosed.mem_of_tendsto hlim hCevent
  exact ⟨chosen, a, φ, hchosen, hφ, hlim, haJmax, haHmax, haC⟩
end Krzyz.Perturb
end

-- === MOD 32: Krzyz.Parameter ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Trace
public abbrev Params (N : ℕ) := (Fin N → ℂ) × (Fin N → ℝ)
public def domain (N : ℕ) (L : ℝ) : Set (Params N) :=
  {p | (∀ j, ‖p.1 j‖ = 1) ∧ (∀ j, 0 ≤ p.2 j) ∧ (∑ j, p.2 j) ≤ L}
variable {n N : ℕ} {L δ : ℝ} {v : Fin N → ℂ} {m : Fin N → ℝ} {f : ℂ → ℂ}
theorem compact_domain (N : ℕ) (L : ℝ) : IsCompact (domain N L) := by
  have h1 : IsCompact (univ.pi (fun _ : Fin N => Metric.sphere (0 : ℂ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_sphere _ _)
  have h2 : IsCompact (univ.pi (fun _ : Fin N => Icc 0 L)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply (h1.prod h2).of_isClosed_subset
  · have h₁ : IsClosed {p : Params N | ∀ j, ‖p.1 j‖ = 1} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
    have h₂ : IsClosed {p : Params N | ∀ j, 0 ≤ p.2 j} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun j => isClosed_le continuous_const (by fun_prop)
    have h₃ : IsClosed {p : Params N | (∑ j, p.2 j) ≤ L} :=
      isClosed_le (by fun_prop) continuous_const
    exact h₁.inter (h₂.inter h₃)
  · rintro p ⟨hv, hm, hL⟩
    have hle (j : Fin N) : p.2 j ≤ L :=
      (Finset.single_le_sum (fun i _ => hm i) (Finset.mem_univ j)).trans hL
    exact ⟨fun j _ => by simpa only [Metric.mem_sphere, dist_zero_right] using hv j,
      fun j _ => ⟨hm j, hle j⟩⟩
public def gain (n : ℕ) (p : Params N) : ℝ := ‖coeff n (atomFn 1 p.1 p.2)‖
public def deviation (n : ℕ) (p : Params N) : ℝ := ∑ j, (p.2 j - 1 / (n : ℝ)) ^ 2
public def perturbed (n : ℕ) (δ : ℝ) (p : Params N) : ℝ := gain n p + δ * deviation n p
lemma continuous_deviation (n N : ℕ) : Continuous (deviation (N := N) n) := by
  unfold deviation
  fun_prop
lemma gain_of_representation (a : Atoms N f) (n : ℕ) :
    gain n (a.node, a.mass) = ‖coeff n f‖ := by
  have he : atomFn 1 a.node a.mass =ᶠ[𝓝 0] f := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    rw [a.repr z hz, atomFn, one_mul]
    rfl
  simp only [gain, coeff, he.iteratedDeriv_eq n]
lemma gain_zero (hn : 1 ≤ n) (v : Fin N → ℂ) :
    gain n (v, 0) = 0 := by
  have he : atomFn 1 v 0 = fun _ => 1 := by funext z; simp [atomFn]
  simp [gain, he, coeff, iteratedDeriv_const, Nat.ne_of_gt hn]
lemma atom_scale (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (n : ℕ) :
    coeff n (atomFn ξ v m) = ξ * coeff n (atomFn 1 v m) := by
  rw [← coeff_const_mul]
  congr 1
  funext z
  simp [atomFn]
lemma rotate_nodes (c : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    atomFn 1 (fun j => v j * c) m = fun z => atomFn 1 v m (c * z) := by
  funext z
  simp only [atomFn, herglotz, mul_assoc]
lemma normalize_nodes (hn : 1 ≤ n) (he : IsExtremal n (atomFn 1 v m)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ IsExtremal n (atomFn 1 (fun j => v j * c) m) ∧
      Normalized n (atomFn 1 (fun j => v j * c) m) := by
  let w := coeff n (atomFn 1 v m)
  have hp : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) (lower_of_extremal hn he)
  have hnorm : ‖-(‖w‖ : ℂ) / w‖ = 1 := by
    rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg _), div_self hp.ne']
  obtain ⟨c, hc, hpow⟩ := unit_nth_root hn hnorm
  refine ⟨c, hc, ?_⟩
  rw [rotate_nodes]
  have hcoeff : coeff n (fun z => atomFn 1 v m (c * z)) = -(‖w‖ : ℂ) := by
    rw [coeff_scale he.1.1 hc.le, hpow]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp hp)
  have hsize : ‖coeff n (fun z => atomFn 1 v m (c * z))‖ = ‖w‖ := by
    rw [hcoeff, norm_neg, Complex.norm_of_nonneg (norm_nonneg _)]
  refine ⟨⟨?_, fun g hg => (he.2 g hg).trans_eq hsize.symm⟩, ?_, ?_⟩
  · simpa using admissible_rotate he.1 (ζ := 1) norm_one hc
  · have ha : atomFn 1 v m 0 = (Real.exp (-(∑ j, m j)) : ℂ) := by
      simp [atomFn, herglotz]
    dsimp only
    rw [mul_zero, ha, Complex.norm_of_nonneg (Real.exp_pos _).le]
  · rw [hsize]
    exact hcoeff
end Krzyz.Trace
end

-- === MOD 33: Krzyz.Moving ===
noncomputable section
open Complex Filter Topology
namespace Krzyz.Trace
variable {N : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ z t : ℂ}
public def moving (v b t : ℂ) : ℂ := v * exp (I * t * b)
public def velocity (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z t : ℂ) : ℂ :=
  (d.c : ℂ) + ∑ j, (((m j : ℂ) + t * d.u j) * d.b j *
    U (moving (v j) (d.b j) t) z + I * d.u j * herglotz (moving (v j) (d.b j) t) z)
public def acceleration (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) : ℂ :=
  ∑ j, (2 * d.b j * d.u j * U (v j) z +
    I * m j * (d.b j : ℂ) ^ 2 * U (v j) z * herglotz (v j) z)
lemma moving_mul_deriv (v b z t : ℂ) :
    HasDerivAt (fun w => moving v b w * z) (I * b * (moving v b t * z)) t := by
  have h := (((((hasDerivAt_id' t).const_mul I).mul_const b).cexp).const_mul v).mul_const z
  refine h.congr_deriv ?_
  unfold moving
  ring
lemma kernel_deriv {v b : ℂ} (h : moving v b t * z ≠ 1) :
    HasDerivAt (fun w => herglotz (moving v b w) z)
      (-I * b * U (moving v b t) z) t := by
  have hd := moving_mul_deriv v b z t
  have he := (hd.const_add 1).fun_div (hd.const_sub 1) (sub_ne_zero.mpr h.symm)
  refine (he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold U
  ring
lemma angular_deriv {v b : ℂ} (h : moving v b t * z ≠ 1) :
    HasDerivAt (fun w => U (moving v b w) z)
      (I * b * U (moving v b t) z * herglotz (moving v b t) z) t := by
  have hd := moving_mul_deriv v b z t
  have hn := sub_ne_zero.mpr h.symm
  have he := (hd.const_mul (-2)).fun_div ((hd.const_sub 1).pow 2) (pow_ne_zero _ hn)
  refine (he.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  unfold U herglotz
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  field_simp
  ring
lemma velocity_deriv (d : Direction N) (h : ∀ j, v j * z ≠ 1) :
    HasDerivAt (velocity v m d z) (acceleration v m d z) 0 := by
  unfold velocity acceleration
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro j _
  have hn : moving (v j) (d.b j) 0 * z ≠ 1 := by simpa [moving] using h j
  have hv := (angular_deriv hn)
  have hu := kernel_deriv hn
  have hmu := (((hasDerivAt_id' (0 : ℂ)).mul_const (d.u j : ℂ)).const_add
    (m j : ℂ)).mul_const (d.b j : ℂ)
  refine ((hmu.fun_mul hv).fun_add (hu.const_mul (I * d.u j))).congr_deriv ?_
  simp only [moving, mul_zero, zero_mul, exp_zero, mul_one]
  ring_nf
  simp [I_sq]
  ring
lemma velocity_zero (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) (z : ℂ) :
    velocity v m d z 0 = field v m d z := by
  simp [velocity, moving, field]
lemma family_zero (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ) (d : Direction N) :
    family ξ v m d 0 = atomFn ξ v m := by
  funext z
  simp [family, atomFn]
lemma family_deriv (ξ : ℂ) (d : Direction N) (h : ∀ j, moving (v j) (d.b j) t * z ≠ 1) :
    HasDerivAt (fun w => family ξ v m d w z)
      (I * velocity v m d z t * family ξ v m d t z) t := by
  let J (j : Fin N) (w : ℂ) :=
    ((m j : ℂ) + w * d.u j) * herglotz (moving (v j) (d.b j) w) z
  let L (j : Fin N) := ((m j : ℂ) + t * d.u j) * d.b j * U (moving (v j) (d.b j) t) z +
    I * d.u j * herglotz (moving (v j) (d.b j) t) z
  have hd (j : Fin N) : HasDerivAt (J j) (-I * L j) t := by
    have hu := ((hasDerivAt_id' t).mul_const (d.u j : ℂ)).const_add (m j : ℂ)
    refine (hu.fun_mul (kernel_deriv (h j))).congr_deriv ?_
    unfold L
    ring_nf
    simp [I_sq]
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j)
  rw [← Finset.mul_sum] at he
  have hξ := (((hasDerivAt_id' t).const_mul I).mul_const (d.c : ℂ)).cexp.const_mul ξ
  refine ((hξ.fun_mul he.fun_neg.cexp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  change _ = I * ((d.c : ℂ) + ∑ j, L j) * (ξ * exp (I * t * d.c) * exp (-(∑ j, J j t)))
  ring
lemma second_at_zero (ξ : ℂ) (m : Fin N → ℝ) (d : Direction N) (h : ∀ j, v j * z ≠ 1) :
    iteratedDeriv 2 (fun w => family ξ v m d w z) 0 =
      (I * acceleration v m d z - field v m d z ^ 2) * atomFn ξ v m z := by
  have h0 : ∀ j, moving (v j) (d.b j) 0 * z ≠ 1 := by simpa [moving] using h
  have he : deriv (fun w => family ξ v m d w z) =ᶠ[𝓝 (0 : ℂ)]
      fun t => I * velocity v m d z t * family ξ v m d t z := by
    have hdom : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ j, moving (v j) (d.b j) t * z ≠ 1 :=
      eventually_all.mpr fun j => (moving_mul_deriv (v j) (d.b j) z 0).continuousAt.eventually_ne (h0 j)
    exact hdom.mono fun _ ht => (family_deriv ξ d (m := m) ht).deriv
  have hd := ((velocity_deriv d (m := m) h).const_mul I).fun_mul (family_deriv ξ d (m := m) h0)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one, he.deriv_eq,
    hd.deriv, velocity_zero, family_zero]
  ring_nf
  simp [I_sq]
  ring
end Krzyz.Trace
end

-- === MOD 34: Krzyz.Feasible ===
noncomputable section
open Complex Set Filter Topology
namespace Krzyz.Trace
variable {n N : ℕ} {L δ : ℝ} {v : Fin N → ℂ} {m : Fin N → ℝ} {ξ : ℂ}
public def shift (p : Params N) (d : Direction N) (t : ℝ) : Params N :=
  (fun j => moving (p.1 j) (d.b j) t, fun j => p.2 j + t * d.u j)
lemma turn_unit (t b : ℝ) : ‖exp (I * t * b)‖ = 1 := by
  rw [norm_exp]
  simp [mul_re]
lemma feasible {p : Params N} (hv : ∀ j, ‖p.1 j‖ = 1) (hm : ∀ j, 0 < p.2 j)
    (hL : ∑ j, p.2 j < L) (d : Direction N) :
    ∀ᶠ t in 𝓝 (0 : ℝ), shift p d t ∈ domain N L := by
  have hi : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < p.2 j + t * d.u j := by
    apply eventually_all.mpr
    intro j
    have hc : Continuous (fun t : ℝ => p.2 j + t * d.u j) := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hm j))
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∑ j, (p.2 j + t * d.u j) < L := by
    have hc : Continuous (fun t : ℝ => ∑ j, (p.2 j + t * d.u j)) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hL))
  filter_upwards [hi, hs] with t ht hl
  refine ⟨fun j => ?_, fun j => (ht j).le, hl.le⟩
  simp [shift, moving, turn_unit, hv]
lemma family_shift (ξ : ℂ) (p : Params N) (d : Direction N) (t : ℝ) :
    family ξ p.1 p.2 d t =
      atomFn (ξ * exp (I * t * d.c)) (shift p d t).1 (shift p d t).2 := by
  funext z
  simp only [atomFn, family, shift, moving, ofReal_add, ofReal_mul]
lemma supporting_phase (w : ℂ) : ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ -(ξ * w).re = ‖w‖ := by
  by_cases hw : w = 0
  · exact ⟨1, norm_one, by simp [hw]⟩
  refine ⟨-↑‖w‖ / w, ?_, ?_⟩
  · rw [norm_div, norm_neg, Complex.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hw)]
  · rw [div_mul_cancel₀ _ hw, neg_re, ofReal_re, neg_neg]
theorem path_max {p : Params N} (hp : IsMaxOn (perturbed n δ) (domain N L) p)
    (hv : ∀ j, ‖p.1 j‖ = 1) (hm : ∀ j, 0 < p.2 j) (hL : ∑ j, p.2 j < L) :
    ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ ∀ d : Direction N, IsLocalMax
      (fun t : ℝ => -(coeff n (family ξ p.1 p.2 d t)).re +
        δ * ∑ j, (p.2 j + t * d.u j - 1 / (n : ℝ)) ^ 2) 0 := by
  obtain ⟨ξ, hξ, hw⟩ := supporting_phase (coeff n (atomFn 1 p.1 p.2))
  refine ⟨ξ, hξ, fun d => ?_⟩
  filter_upwards [feasible hv hm hL d] with t ht
  rw [ofReal_zero, family_zero, atom_scale, hw]
  simp only [zero_mul, add_zero]
  apply le_trans _ (hp ht)
  apply add_le_add_left
  calc
    _ ≤ ‖coeff n (family ξ p.1 p.2 d t)‖ :=
      (neg_le_abs _).trans (abs_re_le_norm _)
    _ = gain n (shift p d t) := by
      rw [family_shift, atom_scale, norm_mul, norm_mul, hξ, turn_unit, one_mul, one_mul]
      rfl
end Krzyz.Trace
end

-- === MOD 35: Krzyz.Cutoff ===
noncomputable section
open Complex Metric Set Topology
namespace Krzyz.Trace
variable {N : ℕ}
lemma herglotz_re_ge_third {v z : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ = 1 / 2) :
    (1 / 3 : ℝ) ≤ (herglotz v z).re := by
  have hw : v * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv, hz] using
      (show (1 / 2 : ℝ) < 1 by norm_num)
  have h := le_re_herglotzRieszKernel
    (c := (0 : ℂ)) (R := (1 : ℝ)) (z := (1 : ℂ)) (w := v * z)
    (by simp) hw
  have h' : (1 - (1 / 2 : ℝ)) / (1 + 1 / 2) ≤ (herglotz v z).re := by
    simpa [herglotz, norm_mul, hv, hz] using h
  norm_num at h' ⊢
  exact h'
lemma atomFn_analyticOn {ξ : ℂ} (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) :
    AnalyticOnNhd ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hsum : AnalyticAt ℂ (fun w : ℂ => ∑ j, (m j : ℂ) * herglotz (v j) w) z := by
    apply Finset.analyticAt_fun_sum
    intro j _
    have hw : ‖v j * z‖ < 1 := by
      simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv j] using hz
    have hne : 1 - v j * z ≠ 0 := by
      intro he
      have he' : v j * z = 1 := (sub_eq_zero.mp he).symm
      have hnorm := congrArg norm he'
      rw [norm_one] at hnorm
      exact (ne_of_lt hw) hnorm
    exact analyticAt_const.mul
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hne)
  exact analyticAt_const.mul (hsum.neg.cexp')
lemma atomFn_norm_le (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    ‖atomFn ξ v m z‖ ≤ Real.exp (-(∑ j, m j) / 3) := by
  have hsum : (∑ j, m j) / 3 ≤ (∑ j, (m j : ℂ) * herglotz (v j) z).re := by
    rw [Complex.re_sum]
    calc
      (∑ j, m j) / 3 = ∑ j, m j / 3 := by rw [Finset.sum_div]
      _ ≤ ∑ j, ((m j : ℂ) * herglotz (v j) z).re := by
        apply Finset.sum_le_sum
        intro j _
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        simpa [div_eq_mul_inv] using
          (mul_le_mul_of_nonneg_left (herglotz_re_ge_third (hv j) hz) (hm j))
  rw [atomFn, norm_mul, hξ, one_mul, Complex.norm_exp, Complex.neg_re]
  simpa only [neg_div] using (Real.exp_le_exp.mpr (neg_le_neg hsum))
lemma atomFn_diffContOnCl (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) :
    DiffContOnCl ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) (1 / 2 : ℝ)) := by
  have hd : DifferentiableOn ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) 1) :=
    (atomFn_analyticOn v m hv).differentiableOn
  exact hd.diffContOnCl_ball (Metric.closedBall_subset_ball (by norm_num))
lemma atomFn_coeff_bound (n : ℕ) (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j) :
    ‖coeff n (atomFn ξ v m)‖ ≤
      Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n := by
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (show (0 : ℝ) < 1 / 2 by norm_num) (atomFn_diffContOnCl ξ v m hv)
    (fun z hz => atomFn_norm_le ξ v m hξ hv hm
      (by simpa [Metric.mem_sphere, dist_zero_right] using hz))
  unfold coeff
  rw [norm_div, Complex.norm_natCast]
  have hn : (0 : ℝ) < (n.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_iff₀ hn).mpr
  calc
    ‖iteratedDeriv n (atomFn ξ v m) 0‖ ≤
      (n.factorial : ℕ) * Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n := hbound
    _ = (Real.exp (-(∑ j, m j) / 3) / (1 / 2 : ℝ) ^ n) * n.factorial := by ring
theorem atomFn_mass_cutoff (n : ℕ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ (N : ℕ) (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ),
        ‖ξ‖ = 1 → (∀ j, ‖v j‖ = 1) → (∀ j, 0 ≤ m j) →
        L ≤ ∑ j, m j → ‖coeff n (atomFn ξ v m)‖ < 2 / Real.exp 1 := by
  have hden : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  have htarget : 0 < (2 / Real.exp 1) * (1 / 2 : ℝ) ^ n := by positivity
  have ht : Filter.Tendsto (fun L : ℝ => Real.exp (-L / 3)) Filter.atTop (nhds 0) := by
    exact Real.tendsto_exp_atBot.comp
      (by simpa only [neg_mul, one_mul, id_eq] using
        (Filter.Tendsto.atBot_div_const (by norm_num : (0 : ℝ) < 3)
          (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))))
  have hsmall : ∀ᶠ L : ℝ in Filter.atTop,
      Real.exp (-L / 3) < (2 / Real.exp 1) * (1 / 2 : ℝ) ^ n :=
    ht.eventually (gt_mem_nhds htarget)
  obtain ⟨L, hpos, hbound⟩ := (Filter.eventually_gt_atTop (0 : ℝ) |>.and hsmall).exists
  refine ⟨L, hpos, ?_⟩
  intro N ξ v m hξ hv hm hmass
  have hmono : Real.exp (-(∑ j, m j) / 3) ≤ Real.exp (-L / 3) :=
    Real.exp_le_exp.mpr (by linarith)
  have hquot : Real.exp (-L / 3) / (1 / 2 : ℝ) ^ n < 2 / Real.exp 1 := by
    exact (div_lt_iff₀ hden).mpr (by simpa [mul_comm] using hbound)
  exact lt_of_le_of_lt (atomFn_coeff_bound n ξ v m hξ hv hm)
    (lt_of_le_of_lt (div_le_div_of_nonneg_right hmono (le_of_lt hden)) hquot)
private abbrev AtomParams (N : ℕ) := ℂ × (Fin N → ℂ) × (Fin N → ℝ)
private def atomRadius (p : AtomParams N) : ℝ :=
  1 / (2 + 2 * ∑ j, ‖p.2.1 j‖)
private lemma atomRadius_pos (p : AtomParams N) : 0 < atomRadius p := by
  unfold atomRadius
  have hs : 0 ≤ ∑ j, ‖p.2.1 j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  positivity
private lemma atomRadius_node (p : AtomParams N) (j : Fin N) :
    ‖p.2.1 j‖ * (2 * atomRadius p) < 1 := by
  have hs : ‖p.2.1 j‖ ≤ ∑ k, ‖p.2.1 k‖ :=
    Finset.single_le_sum (fun k _ => norm_nonneg (p.2.1 k)) (Finset.mem_univ j)
  have hsum : 0 ≤ ∑ k, ‖p.2.1 k‖ := Finset.sum_nonneg (fun k _ => norm_nonneg _)
  unfold atomRadius
  have hd : 0 < 2 + 2 * ∑ k, ‖p.2.1 k‖ := by positivity
  rw [show ‖p.2.1 j‖ * (2 * (1 / (2 + 2 * ∑ k, ‖p.2.1 k‖))) =
    (2 * ‖p.2.1 j‖) / (2 + 2 * ∑ k, ‖p.2.1 k‖) by ring]
  apply (div_lt_iff₀ hd).2
  nlinarith
private lemma atomFn_analyticOn_ball {ξ : ℂ} (v : Fin N → ℂ) (m : Fin N → ℝ) (R : ℝ)
    (hv : ∀ j, ‖v j‖ * R < 1) :
    AnalyticOnNhd ℂ (atomFn ξ v m) (Metric.ball (0 : ℂ) R) := by
  intro z hz
  have hsum : AnalyticAt ℂ (fun w : ℂ => ∑ j, (m j : ℂ) * herglotz (v j) w) z := by
    apply Finset.analyticAt_fun_sum
    intro j _
    have hzr : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hw : ‖v j * z‖ < 1 := by
      rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hzr) (norm_nonneg _)) (hv j)
    have hne : 1 - v j * z ≠ 0 := by
      intro he
      have he' : v j * z = 1 := (sub_eq_zero.mp he).symm
      have hnorm := congrArg norm he'
      rw [norm_one] at hnorm
      exact (ne_of_lt hw) hnorm
    exact analyticAt_const.mul
      ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).div
        (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) hne)
  exact analyticAt_const.mul (hsum.neg.cexp')
private lemma atomFn_diffContOnCl_radius (p : AtomParams N) :
    DiffContOnCl ℂ (atomFn p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (atomRadius p)) := by
  have hR : 0 < atomRadius p := atomRadius_pos p
  have hd : DifferentiableOn ℂ (atomFn p.1 p.2.1 p.2.2)
      (Metric.ball (0 : ℂ) (2 * atomRadius p)) :=
    (atomFn_analyticOn_ball p.2.1 p.2.2 (2 * atomRadius p)
      (atomRadius_node p)).differentiableOn
  exact hd.diffContOnCl_ball (Metric.closedBall_subset_ball (by linarith))
private lemma continuous_atomRadius : Continuous (atomRadius (N := N)) := by
  unfold atomRadius
  have hs : Continuous (fun p : AtomParams N => ∑ j, ‖p.2.1 j‖) := by fun_prop
  apply continuous_const.div (by fun_prop)
  intro p
  have hsum : 0 ≤ ∑ j, ‖p.2.1 j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  positivity
private def atomCirclePoint (p : AtomParams N) (θ : ℝ) : ℂ :=
  circleMap 0 (atomRadius p) θ
private lemma continuous_atomCirclePoint :
    Continuous (fun x : AtomParams N × ℝ => atomCirclePoint x.1 x.2) := by
  unfold atomCirclePoint circleMap
  have hR : Continuous (fun x : AtomParams N × ℝ => atomRadius x.1) :=
    continuous_atomRadius.comp continuous_fst
  fun_prop
private lemma atomCirclePoint_ne_zero (p : AtomParams N) (θ : ℝ) :
    atomCirclePoint p θ ≠ 0 := by
  have hR := atomRadius_pos p
  unfold atomCirclePoint
  simpa [norm_circleMap_zero, abs_of_pos hR] using
    (show ‖circleMap (0 : ℂ) (atomRadius p) θ‖ ≠ 0 by
      simpa [norm_circleMap_zero, abs_of_pos hR] using ne_of_gt hR)
private lemma atomCirclePoint_node_ne (p : AtomParams N) (θ : ℝ) (j : Fin N) :
    1 - p.2.1 j * atomCirclePoint p θ ≠ 0 := by
  have hR := atomRadius_pos p
  have hw : ‖p.2.1 j * atomCirclePoint p θ‖ < 1 := by
    rw [norm_mul]
    simpa [atomCirclePoint, norm_circleMap_zero, abs_of_pos hR] using
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_left (show atomRadius p ≤ 2 * atomRadius p by linarith)
          (norm_nonneg _)) (atomRadius_node p j)
  intro he
  have he' : p.2.1 j * atomCirclePoint p θ = 1 := (sub_eq_zero.mp he).symm
  have hnorm := congrArg norm he'
  rw [norm_one] at hnorm
  exact (ne_of_lt hw) hnorm
private lemma continuous_atomFn_circle :
    Continuous (fun x : AtomParams N × ℝ =>
      atomFn x.1.1 x.1.2.1 x.1.2.2 (atomCirclePoint x.1 x.2)) := by
  unfold atomFn herglotz
  have hp : Continuous (fun x : AtomParams N × ℝ => atomCirclePoint x.1 x.2) :=
    continuous_atomCirclePoint
  have hs : Continuous (fun x : AtomParams N × ℝ =>
      ∑ j, (x.1.2.2 j : ℂ) *
        ((1 + x.1.2.1 j * atomCirclePoint x.1 x.2) /
          (1 - x.1.2.1 j * atomCirclePoint x.1 x.2))) := by
    apply continuous_finsetSum
    intro j _
    apply Continuous.mul (by fun_prop)
    apply Continuous.div (by fun_prop) (by fun_prop)
    exact fun x => atomCirclePoint_node_ne x.1 x.2 j
  exact (by fun_prop : Continuous (fun x : AtomParams N × ℝ => x.1.1)).mul
    (Complex.continuous_exp.comp hs.neg)
private def atomCauchyIntegrand (n : ℕ) (x : AtomParams N × ℝ) : ℂ :=
  (atomCirclePoint x.1 x.2 * I) *
    ((1 / atomCirclePoint x.1 x.2 ^ (n + 1)) *
      atomFn x.1.1 x.1.2.1 x.1.2.2 (atomCirclePoint x.1 x.2))
private lemma continuous_atomCauchyIntegrand (n : ℕ) :
    Continuous (atomCauchyIntegrand (N := N) n) := by
  unfold atomCauchyIntegrand
  have hp := continuous_atomCirclePoint (N := N)
  have hf := continuous_atomFn_circle (N := N)
  have hdiv : Continuous (fun x : AtomParams N × ℝ =>
      (1 : ℂ) / atomCirclePoint x.1 x.2 ^ (n + 1)) := by
    apply Continuous.div continuous_const (hp.pow _)
    intro x
    exact pow_ne_zero _ (atomCirclePoint_ne_zero x.1 x.2)
  exact (hp.mul continuous_const).mul (hdiv.mul hf)
private def atomCauchyIntegral (n : ℕ) (p : AtomParams N) : ℂ :=
  ∫ θ : ℝ in 0..2 * Real.pi, atomCauchyIntegrand n (p, θ)
private lemma continuous_atomCauchyIntegral (n : ℕ) :
    Continuous (atomCauchyIntegral (N := N) n) := by
  unfold atomCauchyIntegral
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p θ => atomCauchyIntegrand n (p, θ))
    (continuous_atomCauchyIntegrand n) 0 (2 * Real.pi)
private lemma atomCauchyIntegral_eq (n : ℕ) (p : AtomParams N) :
    atomCauchyIntegral n p =
      (2 * Real.pi * I) * coeff n (atomFn p.1 p.2.1 p.2.2) := by
  have hc := (atomFn_diffContOnCl_radius p).circleIntegral_one_div_sub_center_pow_smul
    (atomRadius_pos p) n
  have hi : (∮ z in C((0 : ℂ), atomRadius p),
      (1 / (z - 0) ^ (n + 1)) • atomFn p.1 p.2.1 p.2.2 z) =
      atomCauchyIntegral n p := by
    simp only [circleIntegral, atomCauchyIntegral, atomCauchyIntegrand,
      atomCirclePoint, deriv_circleMap, sub_zero, smul_eq_mul]
  rw [hi] at hc
  calc
    atomCauchyIntegral n p =
        (2 * Real.pi * I / n.factorial) * iteratedDeriv n
          (atomFn p.1 p.2.1 p.2.2) 0 := by simpa [smul_eq_mul] using hc
    _ = (2 * Real.pi * I) * coeff n (atomFn p.1 p.2.1 p.2.2) := by
      unfold coeff
      ring
theorem continuous_atomFn_coeff (N n : ℕ) :
    Continuous (fun p : ℂ × (Fin N → ℂ) × (Fin N → ℝ) =>
      coeff n (atomFn p.1 p.2.1 p.2.2)) := by
  have hc : Continuous (fun p : AtomParams N =>
      atomCauchyIntegral n p / (2 * Real.pi * I)) :=
    (continuous_atomCauchyIntegral n).div_const _
  convert hc using 1
  ext p
  rw [atomCauchyIntegral_eq]
  have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  field_simp
lemma herglotz_re_pos {v z : ℂ} (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) :
    0 < (herglotz v z).re := by
  have hw : v * z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right, norm_mul, hv] using hz
  have h := le_re_herglotzRieszKernel
    (c := (0 : ℂ)) (R := (1 : ℝ)) (z := (1 : ℂ)) (w := v * z)
    (by simp) hw
  have h' : (1 - ‖z‖) / (1 + ‖z‖) ≤ (herglotz v z).re := by
    simpa [herglotz, norm_mul, hv] using h
  exact lt_of_lt_of_le (div_pos (by linarith) (by positivity)) h'
theorem atomFn_admissible (ξ : ℂ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hξ : ‖ξ‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    (hpos : ∃ j, 0 < m j) : Admissible (atomFn ξ v m) := by
  constructor
  · exact (atomFn_analyticOn v m hv).differentiableOn
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hs : 0 < (∑ j, (m j : ℂ) * herglotz (v j) z).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos'
    · intro j _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (hm j) (le_of_lt (herglotz_re_pos (hv j) hz'))
    · obtain ⟨j, hj⟩ := hpos
      refine ⟨j, Finset.mem_univ _, ?_⟩
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos hj (herglotz_re_pos (hv j) hz')
  rw [atomFn, norm_mul, hξ, one_mul, Complex.norm_exp, Complex.neg_re]
  exact ⟨Real.exp_pos _, by simpa using (Real.exp_lt_exp.mpr (neg_lt_zero.mpr hs))⟩
end Krzyz.Trace
end

-- === MOD 36: Krzyz.ClosedRoots ===
noncomputable section
open Complex Filter Topology Metric Set
open scoped ComplexConjugate
namespace Krzyz.Trace
variable {N : ℕ}
private lemma denom_ne (v z : ℂ) (hv : ‖v‖ = 1) (hz : ‖z‖ < 1) : 1 - v * z ≠ 0 := by
  intro h
  have h' : v * z = 1 := sub_eq_zero.mp h |>.symm
  have hn := congrArg norm h'
  rw [norm_mul, hv, one_mul, norm_one] at hn
  exact (ne_of_lt hz) hn
private theorem no_zero_limit_local
    (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hDiff : ∀ k, DiffContOnCl ℂ (F k) (ball c r))
    (hFn : ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedBall c r, F k z ≠ 0)
    (hfc : ContinuousOn f (sphere c r))
    (hfs : ∀ z ∈ sphere c r, f z ≠ 0)
    (hconv : TendstoUniformlyOn F f atTop (sphere c r))
    (hc : Tendsto (fun k => F k c) atTop (𝓝 (0 : ℂ))) : False := by
  have hne : (sphere c r).Nonempty := by
    refine ⟨c + (r : ℂ), ?_⟩
    simp [Complex.norm_real, abs_of_pos hr]
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere c r).exists_isMinOn hne hfc.norm
  have hwpos : 0 < ‖f w‖ := norm_pos_iff.mpr (hfs w hw)
  have hlower : ∀ z ∈ sphere c r, ‖f w‖ ≤ ‖f z‖ := fun z hz => hmin hz
  have hε : 0 < ‖f w‖ / 2 := half_pos hwpos
  have hevent : ∀ᶠ k : ℕ in atTop, ∀ z ∈ sphere c r,
      dist (f z) (F k z) < ‖f w‖ / 2 :=
    Metric.tendstoUniformlyOn_iff.mp hconv _ hε
  have hevent0 : ∀ᶠ k : ℕ in atTop, ‖F k c‖ < ‖f w‖ / 2 := by
    simpa using hc.norm.eventually (eventually_lt_nhds (by simpa using hε))
  obtain ⟨k, ⟨hk, hk0⟩, hkF⟩ := ((hevent.and hevent0).and hFn).exists
  have hkbound : ∀ z ∈ sphere c r, ‖f w‖ / 2 ≤ ‖F k z‖ := by
    intro z hz
    have ht := hk z hz
    have htri : ‖f z‖ ≤ ‖f z - F k z‖ + ‖F k z‖ := by
      calc
        ‖f z‖ = ‖(f z - F k z) + F k z‖ := by simp
        _ ≤ _ := norm_add_le _ _
    rw [dist_eq_norm] at ht
    linarith [hlower z hz]
  have hkinv : ∀ z ∈ sphere c r, ‖(F k z)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    intro z hz
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hε (hkbound z hz)
  have hfront : ∀ z ∈ frontier (ball c r), ‖(F k z)⁻¹‖ ≤ (‖f w‖ / 2)⁻¹ := by
    simpa [frontier_ball c hr.ne'] using hkinv
  have hcenter := Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball c r) isBounded_ball ((hDiff k).inv (by
      simpa [closure_ball c hr.ne'] using hkF)) hfront
      (z := c) (by simp [closure_ball c hr.ne', mem_closedBall, hr.le])
  have hn := norm_mul_le (F k c) (F k c)⁻¹
  rw [mul_inv_cancel₀ (hkF c (by simp [mem_closedBall, hr.le])), norm_one] at hn
  have : ‖F k c‖ * (‖f w‖ / 2)⁻¹ < 1 := by
    calc
      _ < (‖f w‖ / 2) * (‖f w‖ / 2)⁻¹ :=
        mul_lt_mul_of_pos_right hk0 (inv_pos.mpr hε)
      _ = 1 := mul_inv_cancel₀ hε.ne'
  have hn' := hn.trans (mul_le_mul_of_nonneg_left hcenter (norm_nonneg (F k c)))
  exact not_lt_of_ge hn' this
private abbrev Param (N : ℕ) := {p : (Fin N → ℂ) × (Fin N → ℝ) // ∀ j, ‖p.1 j‖ = 1}
private abbrev Disk := {z : ℂ // ‖z‖ < 1}
private lemma U_joint_continuous (j : Fin N) :
    Continuous (fun p : Param N × Disk => U (p.1.1.1 j) p.2.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have hv : ‖p.1.1.1 j‖ = 1 := p.1.2 j
  have hz : ‖p.2.1‖ < 1 := p.2.2
  have hd := denom_ne (p.1.1.1 j) p.2.1 hv hz
  unfold U
  exact (by fun_prop : ContinuousAt (fun p : Param N × Disk => -2 * (p.1.1.1 j * p.2.1)) p).div
    (by fun_prop : ContinuousAt (fun p : Param N × Disk => (1 - p.1.1.1 j * p.2.1)^2) p)
    (pow_ne_zero _ hd)
private lemma A_joint_continuous (n : ℕ) :
    Continuous (fun p : Param N × Disk => A n p.1.1.1 p.1.1.2 p.2.1) := by
  unfold A
  apply Continuous.sub
  · apply continuous_finsetSum
    intro j hj
    exact (by fun_prop : Continuous (fun p : Param N × Disk => (p.1.1.2 j : ℂ))).mul
      (U_joint_continuous j)
  · fun_prop
private lemma A_uniform_on_compact (n : ℕ) (K : Set ℂ) (hKc : IsCompact K)
    (hK : ∀ z ∈ K, ‖z‖ < 1)
    (vseq : ℕ → Fin N → ℂ) (mseq : ℕ → Fin N → ℝ)
    (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1) (hu : ∀ j, ‖v j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j))) :
    TendstoUniformlyOn (fun k z => A n (vseq k) (mseq k) z) (A n v m) atTop K := by
  have hJ : Continuous (fun q : Param N × K => A n q.1.1.1 q.1.1.2 q.2.1) :=
    (A_joint_continuous n).comp (continuous_fst.prodMk ((continuous_subtype_val.subtype_mk (fun w : K => hK w.1 w.2)).comp continuous_snd))
  have hgen : ∀ (F : Param N × K → ℂ), Continuous F →
      ∀ (ps : ℕ → Param N) (p0 : Param N), Tendsto ps atTop (𝓝 p0) →
      TendstoUniformly (fun k (z : K) => F (ps k, z)) (fun z : K => F (p0, z)) atTop := by
    intro F hF ps p0 hps
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hmem : ∀ z : K, ∃ U ∈ 𝓝 p0, ∃ V ∈ 𝓝 z,
        ∀ p ∈ U, ∀ w ∈ V, dist (F (p0, w)) (F (p, w)) < ε := by
      intro z
      have hnhds : F ⁻¹' Metric.ball (F (p0, z)) (ε / 2) ∈ 𝓝 (p0, z) :=
        hF.continuousAt (Metric.ball_mem_nhds _ (half_pos hε))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
      obtain ⟨U, hU, V, hV, hUV⟩ := hnhds
      refine ⟨U, hU, V, hV, fun p hp w hw => ?_⟩
      have h1w : dist (F (p0, w)) (F (p0, z)) < ε / 2 := hUV ⟨mem_of_mem_nhds hU, hw⟩
      have h2w : dist (F (p, w)) (F (p0, z)) < ε / 2 := hUV ⟨hp, hw⟩
      calc dist (F (p0, w)) (F (p, w))
          ≤ dist (F (p0, w)) (F (p0, z)) + dist (F (p0, z)) (F (p, w)) := dist_triangle _ _ _
        _ = dist (F (p0, w)) (F (p0, z)) + dist (F (p, w)) (F (p0, z)) := by rw [dist_comm (F (p0, z))]
        _ < ε / 2 + ε / 2 := add_lt_add h1w h2w
        _ = ε := add_halves ε
    choose U hU V hV hUV using hmem
    haveI : CompactSpace K := isCompact_iff_compactSpace.mp hKc
    have hcov : (Set.univ : Set K) ⊆ ⋃ z : K, interior (V z) := fun z _ =>
      Set.mem_iUnion.mpr ⟨z, mem_interior_iff_mem_nhds.mpr (hV z)⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z => interior (V z)) (fun _ => isOpen_interior) hcov
    have hUint : (⋂ z ∈ s, U z) ∈ 𝓝 p0 := (Filter.biInter_finset_mem s).mpr fun z _ => hU z
    filter_upwards [hps hUint] with k hk z
    have hzmem : z ∈ ⋃ w ∈ s, interior (V w) := hs (Set.mem_univ _)
    rcases Set.mem_iUnion₂.mp hzmem with ⟨w, hw, hzw⟩
    exact hUV w (ps k) (Set.mem_iInter₂.mp hk w hw) z (interior_subset hzw)
  let ps : ℕ → Param N := fun k => ⟨(vseq k, mseq k), hu_seq k⟩
  let p0 : Param N := ⟨(v, m), hu⟩
  have hps : Tendsto ps atTop (𝓝 p0) := by
    apply tendsto_subtype_rng.mpr
    simpa only [ps, p0, nhds_prod_eq] using (tendsto_pi_nhds.mpr hv).prodMk (tendsto_pi_nhds.mpr hm)
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr (hgen _ hJ ps p0 hps)
private lemma U_differentiableOn (v : ℂ) (hv : ‖v‖ = 1) :
    DifferentiableOn ℂ (U v) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa using hz
  have hd := denom_ne v z hv hz'
  unfold U
  exact (by fun_prop : DifferentiableAt ℂ (fun z => -2 * (v * z)) z).div
    (by fun_prop : DifferentiableAt ℂ (fun z => (1 - v * z)^2) z)
    (pow_ne_zero _ hd) |>.differentiableWithinAt
private lemma A_differentiableOn (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hv : ∀ j, ‖v j‖ = 1) : DifferentiableOn ℂ (A n v m) (ball 0 1) := by
  unfold A
  apply DifferentiableOn.sub
  · exact DifferentiableOn.fun_sum fun j _ => (differentiableOn_const _).mul (U_differentiableOn (v j) (hv j))
  · fun_prop
private lemma unit_limit (vseq : ℕ → Fin N → ℂ) (v : Fin N → ℂ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j))) :
    ∀ j, ‖v j‖ = 1 := by
  intro j
  have ha : Tendsto (fun k => ‖vseq k j‖) atTop (𝓝 ‖v j‖) := (hv j).norm
  have hb : Tendsto (fun k => ‖vseq k j‖) atTop (𝓝 (1 : ℝ)) := by
    simp [hu_seq]
  exact tendsto_nhds_unique ha hb
private lemma A_at_zero (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ) :
    A n v m 0 = -(n : ℂ) := by
  simp [A, U]
private lemma A_tendsto_at (n : ℕ) (vseq : ℕ → Fin N → ℂ)
    (mseq : ℕ → Fin N → ℝ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1) (hu : ∀ j, ‖v j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j)))
    (z : ℂ) (hz : ‖z‖ < 1) :
    Tendsto (fun k => A n (vseq k) (mseq k) z) atTop (𝓝 (A n v m z)) := by
  have h := A_uniform_on_compact n ({z} : Set ℂ) isCompact_singleton
    (by intro w hw; rcases mem_singleton_iff.mp hw with rfl; exact hz)
    vseq mseq v m hu_seq hu hv hm
  exact tendstoUniformlyOn_singleton_iff_tendsto.mp h
theorem A_no_interior_zero_limit (n : ℕ) (hn : 1 ≤ n)
    (vseq : ℕ → Fin N → ℂ) (mseq : ℕ → Fin N → ℝ)
    (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu_seq : ∀ k j, ‖vseq k j‖ = 1)
    (hv : ∀ j, Tendsto (fun k => vseq k j) atTop (𝓝 (v j)))
    (hm : ∀ j, Tendsto (fun k => mseq k j) atTop (𝓝 (m j)))
    (hno : ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, ‖z‖ < 1 → A n (vseq k) (mseq k) z ≠ 0) :
    ∀ z : ℂ, ‖z‖ < 1 → A n v m z ≠ 0 := by
  have hu := unit_limit vseq v hu_seq hv
  have hdiff := A_differentiableOn n v m hu
  have han : AnalyticOnNhd ℂ (A n v m) (ball 0 1) :=
    hdiff.analyticOnNhd isOpen_ball
  intro c hc hc0
  have hcball : c ∈ ball (0 : ℂ) 1 := by simpa using hc
  rcases (han c hcball).eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hcball hzero
    have hz : A n v m 0 = 0 := heq (by simp)
    rw [A_at_zero] at hz
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega : n ≠ 0)
    exact hn0 (neg_eq_zero.mp hz)
  · have hne' := eventually_nhdsWithin_iff.mp hne
    obtain ⟨r0, hr0, hr0ball⟩ := Metric.mem_nhds_iff.mp hne'
    let r : ℝ := min (r0 / 2) ((1 - ‖c‖) / 2)
    have hr : 0 < r := lt_min (half_pos hr0) (half_pos (by linarith))
    have hrr0 : r < r0 := (min_le_left _ _).trans_lt (by linarith)
    have hrc : ‖c‖ + r < 1 := by dsimp [r]; linarith [min_le_right (r0 / 2) ((1 - ‖c‖) / 2)]
    have hclosed : closedBall c r ⊆ ball (0 : ℂ) 1 := by
      intro z hz
      have hzd : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
        calc
          ‖z‖ = ‖(z - c) + c‖ := by simp
          _ ≤ _ := norm_add_le _ _
      have : ‖z‖ < 1 := by linarith
      simpa using this
    have hsph : sphere c r ⊆ ball (0 : ℂ) 1 :=
      (sphere_subset_closedBall).trans hclosed
    have hfs : ∀ z ∈ sphere c r, A n v m z ≠ 0 := by
      intro z hz
      have hdist : dist z c = r := hz
      have hzb : z ∈ ball c r0 := by simpa [mem_ball] using (hdist.symm ▸ hrr0)
      have hzc : z ≠ c := by
        intro h; subst z; simp at hdist; linarith
      exact hr0ball hzb hzc
    have hconv := A_uniform_on_compact n (sphere c r) (isCompact_sphere c r)
      (by intro z hz; simpa using hsph hz) vseq mseq v m hu_seq hu hv hm
    have hFn : ∀ᶠ k : ℕ in atTop, ∀ z ∈ closedBall c r,
        A n (vseq k) (mseq k) z ≠ 0 := by
      filter_upwards [hno] with k hk
      intro z hz
      exact hk z (by simpa using hclosed hz)
    have hD : ∀ k, DiffContOnCl ℂ (A n (vseq k) (mseq k)) (ball c r) := by
      intro k
      exact (A_differentiableOn n (vseq k) (mseq k) (hu_seq k)).diffContOnCl_ball hclosed
    have hcont : ContinuousOn (A n v m) (sphere c r) :=
      hdiff.continuousOn.mono hsph
    have hlim : Tendsto (fun k => A n (vseq k) (mseq k) c) atTop (𝓝 (0 : ℂ)) := by
      simpa [hc0] using A_tendsto_at n vseq mseq v m hu_seq hu hv hm c hc
    exact no_zero_limit_local (fun k => A n (vseq k) (mseq k)) (A n v m)
      c r hr hD hFn hcont hfs hconv hlim
private lemma U_reciprocal (w : ℂ) (hw : w ≠ 0) (hw1 : w ≠ 1) :
    (-2 * w⁻¹) / (1 - w⁻¹)^2 = (-2 * w) / (1 - w)^2 := by
  have hd : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  field_simp
  ring
private lemma U_star_reciprocal (v z : ℂ) (hv : ‖v‖ = 1)
    (hz : z ≠ 0) (hd : 1 - v * z ≠ 0) :
    U v (conj z)⁻¹ = conj (U v z) := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hw0 : v * z ≠ 0 := mul_ne_zero hv0 hz
  have hw1 : v * z ≠ 1 := by intro h; exact hd (sub_eq_zero.mpr h.symm)
  have harg : v * (conj z)⁻¹ = (conj (v * z))⁻¹ := by
    rw [map_mul, mul_inv_rev, ← Complex.inv_eq_conj hv, inv_inv]
    exact mul_comm _ _
  rw [U, harg]
  have hrec := U_reciprocal (conj (v * z)) (by simpa using hw0)
    (by intro h; apply hw1; simpa using congrArg conj h)
  rw [hrec]
  simp [U, map_mul, map_ofNat]
theorem A_zero_norm_one (n : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ)
    (hu : ∀ j, ‖v j‖ = 1)
    (hno : ∀ z : ℂ, ‖z‖ < 1 → A n v m z ≠ 0)
    (z : ℂ) (hz : A n v m z = 0) : ‖z‖ = 1 := by
  have hzge : 1 ≤ ‖z‖ := le_of_not_gt (fun h => hno z h hz)
  rcases lt_or_eq_of_le hzge with hgt | heq
  · have hz0 : z ≠ 0 := by
      intro h
      norm_num [h] at hgt
    have hzsmall : ‖(conj z)⁻¹‖ < 1 := by
      rw [norm_inv, norm_conj]
      exact (inv_lt_one₀ (by positivity)).mpr hgt
    have hd (j : Fin N) : 1 - v j * z ≠ 0 := by
      intro h
      have h' : v j * z = 1 := (sub_eq_zero.mp h).symm
      have hnorm := congrArg norm h'
      rw [norm_mul, hu j, one_mul, norm_one] at hnorm
      exact (ne_of_gt hgt) hnorm
    have hstar : A n v m (conj z)⁻¹ = conj (A n v m z) := by
      simp [A, U_star_reciprocal, hu, hz0, hd, map_sum, map_mul, map_sub, map_natCast]
    exfalso
    exact (hno _ hzsmall) (by rw [hstar, hz]; simp)
  · exact heq.symm
end Krzyz.Trace
end

-- === MOD 37: Krzyz.Choose ===
noncomputable section
open Set Filter Topology Complex
namespace Krzyz.Trace
variable {N n : ℕ} {L : ℝ} {f : ℂ → ℂ} {p : Params N}
public def Cutoff (n : ℕ) (L : ℝ) : Prop :=
  ∀ (N : ℕ) (v : Fin N → ℂ) (m : Fin N → ℝ),
    (∀ j, ‖v j‖ = 1) → (∀ j, 0 ≤ m j) →
    L ≤ ∑ j, m j → gain n (v, m) < 2 / Real.exp 1
lemma exists_cutoff (n : ℕ) : ∃ L : ℝ, Cutoff n L := by
  obtain ⟨L, -, h⟩ := atomFn_mass_cutoff n
  exact ⟨L, fun N v m => h N 1 v m norm_one⟩
lemma continuous_gain (n N : ℕ) : Continuous (gain (N := N) n) :=
  ((continuous_atomFn_coeff N n).comp
    ((continuous_const (y := (1 : ℂ))).prodMk (continuous_id (X := Params N)))).norm
lemma Cutoff.mem (h : Cutoff n L) (hn : 1 ≤ n) (hf : IsExtremal n f) (a : Atoms N f) :
    (a.node, a.mass) ∈ domain N L := by
  refine ⟨a.unit, fun j => (a.positive j).le, le_of_not_gt fun hlt => ?_⟩
  have hsmall := h N a.node a.mass a.unit (fun j => (a.positive j).le) hlt.le
  rw [gain_of_representation a] at hsmall
  exact hsmall.not_ge (lower_of_extremal hn hf)
lemma gain_le (hn : 1 ≤ n) (hf : IsExtremal n f) (hp : p ∈ domain N L) :
    gain n p ≤ ‖coeff n f‖ := by
  by_cases hm : ∃ j, 0 < p.2 j
  · exact hf.2 _ (atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm)
  push_neg at hm
  have hz : p.2 = 0 := funext fun j => (hm j).antisymm (hp.2.1 j)
  rw [← Prod.mk.eta (p := p), hz, gain_zero hn]
  exact norm_nonneg _
theorem max_of_representation (hn : 1 ≤ n) (hf : IsExtremal n f) (a : Atoms N f) (L : ℝ) :
    IsMaxOn (gain n) (domain N L) (a.node, a.mass) := by
  refine isMaxOn_iff.mpr (fun q hq => ?_)
  rw [gain_of_representation a]
  exact gain_le hn hf hq
lemma extremal_of_gain_max (cut : Cutoff n L) (hn : 1 ≤ n) (hd : HasDegree n N)
    (hp : p ∈ domain N L) (hmax : IsMaxOn (gain n) (domain N L) p) :
    IsExtremal n (atomFn 1 p.1 p.2) ∧ (∑ j, p.2 j) < L := by
  obtain ⟨g, hg, -, ⟨b⟩⟩ := hd
  have hle : ‖coeff n g‖ ≤ gain n p :=
    (gain_of_representation b n).symm.le.trans (hmax (cut.mem hn hg b))
  have hlower := (lower_of_extremal hn hg).trans hle
  have hm : ∃ j, 0 < p.2 j := by
    by_contra! h
    have hz : p.2 = 0 := funext fun j => (h j).antisymm (hp.2.1 j)
    have he : gain n p = 0 := by
      change gain n (p.1, p.2) = 0
      rw [hz, gain_zero hn]
    exact (show 0 < 2 / Real.exp 1 by positivity).not_ge (hlower.trans_eq he)
  exact ⟨⟨atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm,
    fun g' hg' => (hg.2 g' hg').trans hle⟩,
    lt_of_not_ge fun h => (cut N p.1 p.2 hp.1 hp.2.1 h).not_ge hlower⟩
lemma interior_of_gain_max (cut : Cutoff n L) (hn : 1 ≤ n) (hN : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k)
    (hp : p ∈ domain N L) (hmax : IsMaxOn (gain n) (domain N L) p) :
    (∀ j, 0 < p.2 j) ∧ (∑ j, p.2 j) < L := by
  obtain ⟨he, hL⟩ := extremal_of_gain_max cut hn hd hp hmax
  obtain ⟨c, hc, hf, h0⟩ := normalize_nodes hn he
  have hu : ∀ j, ‖p.1 j * c‖ = 1 := fun j => by rw [norm_mul, hp.1, hc, one_mul]
  exact ⟨(support_full hN hu hp.2.1 hf h0 hmin).1, hL⟩
end Krzyz.Trace
end

-- === MOD 38: Krzyz.Log ===
noncomputable section
namespace Krzyz
theorem exists_log {f : ℂ → ℂ} (hf : Admissible f) :
    ∃ (ζ : ℂ) (p : ℂ → ℂ), ‖ζ‖ = 1 ∧
      DifferentiableOn ℂ p (Metric.ball 0 1) ∧ (p 0).im = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ζ * Complex.exp (-p z) := by
  have hnz : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0 :=
    fun z hz => norm_pos_iff.mp (hf.2 z hz).1
  have hd : DifferentiableOn ℂ (fun z => -deriv f z / f z) (Metric.ball 0 1) :=
    (hf.1.deriv Metric.isOpen_ball).neg.div hf.1 hnz
  obtain ⟨p, hp0, hp⟩ := hd.isExactOn_ball.with_val_at 0 (-(Real.log ‖f 0‖ : ℂ))
  let F (z : ℂ) := f z * Complex.exp (p z)
  have hF : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F 0 z := by
    intro z hz
    have h := (hf.1.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
    refine (h.fun_mul (hp z hz).cexp).congr_deriv ?_
    field_simp [hnz z hz]
    ring
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  have hu : ‖F 0‖ = 1 := by
    unfold F
    rw [norm_mul, Complex.norm_exp, hp0, Complex.neg_re, Complex.ofReal_re, Real.exp_neg,
      Real.exp_log (hf.2 _ h0).1, mul_inv_cancel₀ (hf.2 _ h0).1.ne']
  have he (z) (hz : z ∈ Metric.ball (0 : ℂ) 1) : f z = F 0 * Complex.exp (-p z) := by
    have hconst : F z = F 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected
      (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hF w hw).deriv) hz h0
    rw [← hconst]
    simp [F, mul_assoc, ← Complex.exp_add]
  refine ⟨F 0, p, hu, fun z hz => (hp z hz).differentiableAt.differentiableWithinAt,
    by simp [hp0], ?_, he⟩
  intro z hz
  have lt := (hf.2 z hz).2
  rw [he z hz, norm_mul, hu, one_mul, Complex.norm_exp, Complex.neg_re,
    Real.exp_lt_one_iff] at lt
  exact neg_neg_iff_pos.mp lt
end Krzyz
end

-- === MOD 39: Krzyz.First ===
noncomputable section
open Set Metric
open ComplexConjugate
open Filter
open scoped Topology
namespace Krzyz
theorem first_of_log {f : ℂ → ℂ} {ζ : ℂ} {p : ℂ → ℂ}
    (hζ : ‖ζ‖ = 1)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (him : (p 0).im = 0)
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re)
    (he : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = ζ * Complex.exp (-p z)) :
    ‖coeff 1 f‖ ≤ 2 / Real.exp 1 ∧
      (‖coeff 1 f‖ = 2 / Real.exp 1 → IsRotation 1 f) := by
  let t : ℝ := (p 0).re
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := by simp
  have ht : 0 < t := hpos 0 h0
  have hp0 : p 0 = (t : ℂ) := by
    apply Complex.ext
    · simp [t]
    · simp [him]
  let g : ℂ → ℂ := fun z => ((t : ℂ) - p z) / ((t : ℂ) + p z)
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1, (t : ℂ) + p z ≠ 0 := by
    intro z hz hz0
    have hr := congrArg Complex.re hz0
    rw [Complex.add_re, Complex.ofReal_re] at hr
    simp only [Complex.zero_re] at hr
    have := hpos z hz
    linarith
  have hmaps : MapsTo g (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : Complex.normSq ((t : ℂ) - p z) < Complex.normSq ((t : ℂ) + p z) := by
      rw [Complex.normSq_sub, Complex.normSq_add]
      have hre : (((t : ℂ) * conj (p z)).re) = t * (p z).re := by simp
      simp only [Complex.normSq_ofReal]
      rw [hre]
      nlinarith [ht, hpos z hz]
    have hnorm : ‖(t : ℂ) - p z‖ < ‖(t : ℂ) + p z‖ := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hsq
      nlinarith [norm_nonneg ((t : ℂ) - p z), norm_nonneg ((t : ℂ) + p z)]
    have hnormden : 0 < ‖(t : ℂ) + p z‖ := norm_pos_iff.mpr (hden z hz)
    dsimp [g]
    rw [norm_div]
    exact le_of_lt ((div_lt_one hnormden).2 hnorm)
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    apply DifferentiableOn.div
    · exact (differentiableOn_const _).sub hp
    · exact (differentiableOn_const _).add hp
    · exact hden
  have hg0 : g 0 = 0 := by simp [g, hp0]
  have hschwarz := Complex.norm_deriv_le_one_of_mapsTo_ball hdiff (by simpa [hg0] using hmaps) (by norm_num)
  have hgp : ‖deriv g 0‖ ≤ 1 := by simpa [hg0] using hschwarz
  have hpAt : HasDerivAt p (deriv p 0) 0 :=
    (hp.differentiableAt (Metric.ball_mem_nhds 0 (by norm_num))).hasDerivAt
  have hnumAt : HasDerivAt (fun z : ℂ => (t : ℂ) - p z) (-deriv p 0) 0 :=
    hpAt.const_sub (t : ℂ)
  have hdenAt : HasDerivAt (fun z : ℂ => (t : ℂ) + p z) (deriv p 0) 0 :=
    hpAt.const_add (t : ℂ)
  have hden0 : (t : ℂ) + p 0 ≠ 0 := by
    rw [hp0]
    rw [← Complex.ofReal_add]
    exact_mod_cast (ne_of_gt (show 0 < t + t by linarith))
  have hga := hnumAt.div hdenAt hden0
  have hgder : deriv g 0 = -deriv p 0 / ((2 * t : ℝ) : ℂ) := by
    have hh := hga.deriv
    rw [hp0] at hh
    change deriv ((fun z : ℂ => (t : ℂ) - p z) / (fun z => (t : ℂ) + p z)) 0 = _
    rw [hh]
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    field_simp [htC]
    push_cast
    ring
  have hExpAt : HasDerivAt (fun z : ℂ => ζ * Complex.exp (-p z))
      (ζ * (Complex.exp (-p 0) * (-deriv p 0))) 0 := by
    have hneg := hpAt.neg
    exact (Complex.hasDerivAt_exp (-p 0)).comp 0 hneg |>.const_mul ζ
  have hevent : f =ᶠ[𝓝 0] (fun z : ℂ => ζ * Complex.exp (-p z)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)] with z hz
    exact he z hz
  have hfAt : HasDerivAt f (ζ * (Complex.exp (-p 0) * (-deriv p 0))) 0 :=
    hExpAt.congr_of_eventuallyEq hevent
  have hcoeff : coeff 1 f = ζ * (Complex.exp (-p 0) * (-deriv p 0)) := by
    simp [Krzyz.coeff, iteratedDeriv_one, hfAt.deriv]
  have hcoeffNorm : ‖coeff 1 f‖ = Real.exp (-t) * ‖deriv p 0‖ := by
    rw [hcoeff, hp0]
    simp [Complex.norm_exp, hζ]
  have hnormden : ‖((2 * t : ℝ) : ℂ)‖ = 2 * t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpder : ‖deriv p 0‖ ≤ 2 * t := by
    rw [hgder, norm_div, norm_neg, hnormden] at hgp
    exact (div_le_one (by positivity)).1 hgp
  have htexp : t ≤ Real.exp (t - 1) := by
    have h := Real.add_one_le_exp (t - 1)
    linarith
  have hte : t * Real.exp (-t) ≤ Real.exp (-1) := by
    calc
      t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right htexp (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have hstage : Real.exp (-t) * (2 * t) ≤ 2 / Real.exp 1 := by
    calc
      Real.exp (-t) * (2 * t) = 2 * (t * Real.exp (-t)) := by ring
      _ ≤ 2 * Real.exp (-1) := mul_le_mul_of_nonneg_left hte (by norm_num)
      _ = 2 / Real.exp 1 := by rw [Real.exp_neg]; ring
  have hbound : ‖coeff 1 f‖ ≤ 2 / Real.exp 1 := by
    rw [hcoeffNorm]
    calc
      Real.exp (-t) * ‖deriv p 0‖ ≤ Real.exp (-t) * (2 * t) :=
        mul_le_mul_of_nonneg_left hpder (le_of_lt (Real.exp_pos _))
      _ = 2 * (t * Real.exp (-t)) := by ring
      _ ≤ 2 * Real.exp (-1) := mul_le_mul_of_nonneg_left hte (by norm_num)
      _ = 2 / Real.exp 1 := by rw [Real.exp_neg]; ring
  refine ⟨hbound, ?_⟩
  intro heq
  have hpder_eq : ‖deriv p 0‖ = 2 * t := by
    by_contra hne
    have hlt : ‖deriv p 0‖ < 2 * t := lt_of_le_of_ne hpder hne
    have hstrict : ‖coeff 1 f‖ < 2 / Real.exp 1 := by
      calc
        ‖coeff 1 f‖ = Real.exp (-t) * ‖deriv p 0‖ := hcoeffNorm
        _ < Real.exp (-t) * (2 * t) := mul_lt_mul_of_pos_left hlt (Real.exp_pos _)
        _ ≤ 2 / Real.exp 1 := hstage
    linarith
  have heq' : Real.exp (-t) * (2 * t) = 2 / Real.exp 1 := by
    rw [hcoeffNorm, hpder_eq] at heq
    exact heq
  have hte_eq : t * Real.exp (-t) = Real.exp (-1) := by
    have hmul : Real.exp (-t) * (2 * t) = 2 * Real.exp (-1) := by
      calc
        Real.exp (-t) * (2 * t) = 2 / Real.exp 1 := heq'
        _ = 2 * Real.exp (-1) := by rw [Real.exp_neg]; ring
    nlinarith [hmul]
  have ht_eq : t = 1 := by
    by_contra hne
    have hne' : t - 1 ≠ 0 := by intro h; apply hne; linarith
    have hstrict := Real.add_one_lt_exp hne'
    have hbase : t < Real.exp (t - 1) := by linarith
    have hstrict' : t * Real.exp (-t) < Real.exp (-1) := by
      calc
        t * Real.exp (-t) < Real.exp (t - 1) * Real.exp (-t) :=
          mul_lt_mul_of_pos_right hbase (Real.exp_pos _)
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    have hge : Real.exp (-1) ≤ t * Real.exp (-t) := by rw [hte_eq]
    exact (not_lt_of_ge hge hstrict')
  have hpder_eq1 : ‖deriv p 0‖ = 2 := by simpa [ht_eq] using hpder_eq
  have hgder_eq : ‖deriv g 0‖ = 1 := by
    rw [hgder, norm_div, norm_neg]
    simp [ht_eq, hpder_eq1]
  let ε : ℂ := deriv g 0
  have hε : ‖ε‖ = 1 := by simpa [ε] using hgder_eq
  have haff := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hdiff
    (by simpa [hg0] using hmaps) h0 (by simpa [dslope_same] using hgder_eq)
  have hgline : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z = ε * z := by
    intro z hz
    have h := haff hz
    simpa [hg0, ε, dslope_same, mul_comm] using h
  have hdenε : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + ε * z ≠ 0 := by
    intro z hz hzero
    have hzN : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
    have hprod : ‖ε * z‖ < 1 := by simpa [norm_mul, hε] using hzN
    have hzEq : ε * z = -1 := by linear_combination hzero
    have : ‖ε * z‖ = 1 := by rw [hzEq, norm_neg, norm_one]
    linarith
  have hform : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = (1 - ε * z) / (1 + ε * z) := by
    intro z hz
    have h := hgline z hz
    dsimp [g] at h
    rw [ht_eq] at h
    have hden1 : (1 : ℂ) + p z ≠ 0 := by simpa [ht_eq] using hden z hz
    have hcross : 1 - p z = ε * z * (1 + p z) := (div_eq_iff hden1).mp h
    have hcross' : 1 - ε * z = p z * (1 + ε * z) := by linear_combination hcross
    have hq : (1 - ε * z) / (1 + ε * z) = p z :=
      (div_eq_iff (hdenε z hz)).2 hcross'
    exact hq.symm
  refine ⟨ζ, ε, hζ, hε, ?_⟩
  intro z hz
  rw [he z hz, hform z hz]
  simp [Krzyz.model]
theorem first {f : ℂ → ℂ} (hf : Admissible f) :
    ‖coeff 1 f‖ ≤ 2 / Real.exp 1 ∧ (‖coeff 1 f‖ = 2 / Real.exp 1 ↔ IsRotation 1 f) := by
  obtain ⟨ζ, p, hζ, hp, him, hpos, he⟩ := exists_log hf
  obtain ⟨hub, hc⟩ := first_of_log hζ hp him hpos he
  exact ⟨hub, hc, norm_coeff_of_rotation le_rfl⟩
end Krzyz
end

-- === MOD 40: Krzyz.Published ===
noncomputable section
open Filter Topology
namespace Krzyz.Published
public def Class (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ ≤ 1
public def Attainment (n : ℕ) : Prop :=
  ∃ f, Class f ∧ ∀ g, Class g → ‖coeff n g‖ ≤ ‖coeff n f‖
public def Representation (n : ℕ) : Prop :=
  ∀ f, Class f → f 0 = (‖f 0‖ : ℂ) →
    (∀ g, Class g → g 0 = (‖g 0‖ : ℂ) → (coeff n g).re ≤ (coeff n f).re) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∃ (α : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, 0 < r j) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
        (∑ j, (r j : ℂ) * ((α j * z + 1) / (α j * z - 1)))
variable {n : ℕ} {f : ℂ → ℂ}
lemma of_admissible (hf : Admissible f) : Class f :=
  ⟨hf.1, fun z hz => ⟨(hf.2 z hz).1, (hf.2 z hz).2.le⟩⟩
lemma strict_or_zero (hn : 1 ≤ n) (hf : Class f) : Admissible f ∨ coeff n f = 0 := by
  by_cases h : ∃ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ = 1
  · right
    obtain ⟨z, hz, he⟩ := h
    have hm : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) z :=
      fun x hx => (hf.2 x hx).2.trans_eq he.symm
    have heq : f =ᶠ[𝓝 (0 : ℂ)] fun _ => f z :=
      eventuallyEq_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
        (Complex.eq_const_of_exists_max hf.1 hz hm)
    unfold coeff
    rw [heq.iteratedDeriv_eq n]
    rw [iteratedDeriv_const, if_neg (Nat.ne_of_gt hn), zero_div]
  · left
    exact ⟨hf.1, fun z hz => ⟨(hf.2 z hz).1, (hf.2 z hz).2.lt_of_ne
      (fun he => h ⟨z, hz, he⟩)⟩⟩
theorem exists_extremal (hn : 1 ≤ n) (h : Attainment n) : ∃ f, IsExtremal n f := by
  obtain ⟨f, hf, he⟩ := h
  rcases strict_or_zero hn hf with ha|hz
  · exact ⟨f, ha, fun g hg => he g (of_admissible hg)⟩
  · have hr : IsRotation n (model n 1 1) :=
      ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
    have hle := he _ (of_admissible (model_admissible hn (norm_one (α := ℂ)) (norm_one (α := ℂ))))
    rw [hz, norm_zero, norm_coeff_of_rotation hn hr] at hle
    exact False.elim (not_lt_of_ge hle (by positivity))
theorem merge {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (α : Fin k → ℂ) (r : Fin k → ℝ) (hα : ∀ j, ‖α j‖ = 1) (hr : ∀ j, 0 < r j)
    (he : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
      (-(∑ j, (r j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ Nonempty (Atoms m f) := by
  let S := Finset.univ.image α
  let e := S.equivFin
  let q : Fin k → Fin S.card := fun i => e ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩
  let node : Fin S.card → ℂ := fun j => (e.symm j).val
  have hinj : Function.Injective node := Subtype.val_injective.comp e.symm.injective
  have hnq (i : Fin k) : node (q i) = α i := by simp [node, q]
  have hsurj (j : Fin S.card) : ∃ i, q i = j := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm j).property
    exact ⟨i, hinj ((hnq i).trans hi)⟩
  have hpos : 1 ≤ S.card := Fin.pos (q ⟨0, hk⟩)
  have hle : S.card ≤ k := Finset.card_image_le.trans_eq (by simp)
  let mass (j : Fin S.card) := ∑ i : Fin k with q i = j, r i
  refine ⟨S.card, hpos, hle.trans hkn, ⟨⟨node, hinj, ?_, mass, ?_, ?_⟩⟩⟩
  · intro j
    obtain ⟨i, rfl⟩ := hsurj j
    rw [hnq, hα]
  · intro j
    obtain ⟨i, hi⟩ := hsurj j
    exact Finset.sum_pos (fun i _ => hr i)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro z hz
    rw [he z hz]
    congr 2
    rw [← Finset.sum_fiberwise Finset.univ q]
    apply Finset.sum_congr rfl
    intro j _
    unfold mass
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2, hnq]
theorem represents_maxima (hn : 1 ≤ n) (h : Representation n) : RepresentsMaxima n := by
  intro f he hnrm
  obtain ⟨c, hc, hc'⟩ := unit_nth_root (w := -1) hn (by simp)
  let g (z : ℂ) := f (c * z)
  have hg : Class g := of_admissible (by
    simpa [g] using admissible_rotate he.1 (norm_one (α := ℂ)) hc)
  have h0 : g 0 = (‖g 0‖ : ℂ) := by simpa only [g, mul_zero] using hnrm.1
  have hgcoeff : coeff n g = (‖coeff n f‖ : ℂ) := by
    unfold g
    rw [coeff_scale he.1.1 hc.le, hc', hnrm.2]
    simp
  have himax : ∀ w, Class w → w 0 = (‖w 0‖ : ℂ) → (coeff n w).re ≤ (coeff n g).re := by
    intro w hw _
    rw [hgcoeff, Complex.ofReal_re]
    apply (Complex.re_le_norm _).trans
    rcases strict_or_zero hn hw with ha|hz
    · exact he.2 w ha
    · rw [hz, norm_zero]
      exact norm_nonneg _
  obtain ⟨k, hk, hkn, α, r, hα, hr, hrepr⟩ := h g hg h0 himax
  apply merge hk hkn (fun i => α i * c⁻¹) r (by simp [hα, hc]) hr
  intro z hz
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  have hval := hrepr (c⁻¹ * z) (mul_mem_disk hi.le hz)
  have hcn : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  unfold g at hval
  rw [mul_inv_cancel_left₀ hcn] at hval
  rw [hval, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, add_comm _ (1 : ℂ), ← neg_sub (1 : ℂ), div_neg, mul_neg]
end Krzyz.Published
end

-- === MOD 41: Krzyz.Main ===
section
namespace Krzyz
theorem conjecture_of_phase
    (attainment : ∀ n : ℕ, 2 ≤ n → Published.Attainment n)
    (representation : ∀ n : ℕ, 2 ≤ n → Published.Representation n)
    (phase : ∀ n : ℕ, 2 ≤ n → PhaseConstruction n) : Conjecture := by
  intro n hn f hf
  rcases eq_or_lt_of_le hn with he|ht
  · subst n
    exact first hf
  exact conclusion_of_phase hn
    (Published.exists_extremal hn (attainment n ht))
    (Published.represents_maxima hn (representation n ht)) (phase n ht) hf
end Krzyz
end

-- === MOD 42: Krzyz.Jets ===
noncomputable section
open Set MeasureTheory Complex
open Krzyz.Trace
namespace Krzyz.Jet
public def dimension (d : ℕ) := Module.finrank ℝ (Fin d → ℂ) + 1
public def vector (d : ℕ) (u : ℂ) : Fin d → ℂ := fun i => u ^ ((i : ℕ) + 1)
public def hull (d : ℕ) : Set (Fin d → ℂ) :=
  convexHull ℝ (vector d '' {u : ℂ | ‖u‖ = 1})
public def moments (p : ℂ → ℂ) (d : ℕ) : Fin d → ℂ :=
  fun i => coeff ((i : ℕ) + 1) p / (2 * ((p 0).re : ℂ))
public def direction (t : ℝ) := Complex.exp (-I * t)
public def weight (p : ℂ → ℂ) (r t : ℝ) : ℝ :=
  (p (circleMap 0 r t)).re
public def Match (d : ℕ) (f g : ℂ → ℂ) : Prop :=
  ∀ j : ℕ, j ≤ d → coeff j f = coeff j g
public def AtomicJets : Prop :=
  ∀ (d : ℕ) (f : ℂ → ℂ), Admissible f → f 0 = (‖f 0‖ : ℂ) →
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ Match d f (atomFn 1 v m)
end Krzyz.Jet
end

-- === MOD 43: Krzyz.AnalyticJet ===
noncomputable section
open Filter Topology Complex
namespace Krzyz.Jet
private lemma iteratedDeriv_eq_zero_of_coeff_eq_zero {n : ℕ} {f : ℂ → ℂ}
    (h : Krzyz.coeff n f = 0) : iteratedDeriv n f 0 = 0 := by
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold Krzyz.coeff at h
  rcases (div_eq_zero_iff.mp h) with hn | hd
  · exact hn
  · exact (hfac hd).elim
private lemma exp_neg_coeff_of_zero_jet {d : ℕ} {r : ℂ → ℂ}
    (hr : AnalyticAt ℂ r 0) (hjet : ∀ j : ℕ, j ≤ d → Krzyz.coeff j r = 0) :
    ∀ j : ℕ, j ≤ d →
      Krzyz.coeff j (fun z => Complex.exp (-r z)) =
        Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) := by
  let F : ℂ → ℂ := fun z => Complex.exp (-r z)
  have hF : AnalyticAt ℂ F 0 := by
    dsimp [F]
    exact analyticAt_cexp.comp hr.neg
  have hr0 : r 0 = 0 := by
    have h := hjet 0 (by omega)
    simpa [Krzyz.coeff] using h
  have hball := hr.exists_ball_analyticOnNhd
  obtain ⟨R, hRpos, hR⟩ := hball
  have hder : deriv F =ᶠ[𝓝 (0 : ℂ)] fun z => -deriv r z * F z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hRpos] with z hz
    have hrz : AnalyticAt ℂ r z := hR z hz
    have hcomp := (Complex.hasDerivAt_exp (-r z)).comp z
      (hrz.neg.differentiableAt.hasDerivAt)
    have hchain : deriv (fun w => Complex.exp (-r w)) z =
        Complex.exp (-r z) * deriv (-r) z := hcomp.deriv
    simpa [F, deriv_neg, mul_comm] using hchain
  intro j hj
  obtain rfl | n := j
  · simp [Krzyz.coeff, hr0]
  · have hn : n + 1 ≤ d := by simpa using hj
    have hRder (i : ℕ) (hi : i ≤ n) : iteratedDeriv i (deriv r) 0 = 0 := by
      have hc := iteratedDeriv_eq_zero_of_coeff_eq_zero (hjet (i + 1) (by omega))
      simpa [iteratedDeriv_succ'] using hc
    have hprod : iteratedDeriv n (fun z => -deriv r z * F z) 0 = 0 := by
      have hmul := iteratedDeriv_mul (n := n)
        (f := fun z => (-1 : ℂ) * deriv r z) (g := F)
        ((analyticAt_const.mul hr.deriv).contDiffAt) hF.contDiffAt
      change iteratedDeriv n ((fun z => -deriv r z) * F) 0 = 0
      rw [show (fun z => -deriv r z) = (fun z => (-1 : ℂ) * deriv r z) by
        funext z; ring]
      rw [hmul]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ n := by
        have hlt := Finset.mem_range.mp hi
        omega
      rw [iteratedDeriv_const_mul_field]
      simp [hRder i hi']
    have hFiter : iteratedDeriv (n + 1) F 0 = 0 := by
      rw [iteratedDeriv_succ']
      rw [hder.iteratedDeriv_eq n]
      exact hprod
    have hFcoeff : Krzyz.coeff (n + 1) F = 0 := by
      unfold Krzyz.coeff
      rw [hFiter]
      simp
    have hconstDeriv : iteratedDeriv (n + 1) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
      simp [iteratedDeriv_succ']
    have hconst : Krzyz.coeff (n + 1) (fun _ : ℂ => (1 : ℂ)) = 0 := by
      unfold Krzyz.coeff
      rw [hconstDeriv]
      exact div_eq_zero_iff.mpr (Or.inl rfl)
    rw [show Krzyz.coeff (n + 1) F = Krzyz.coeff (n + 1) (fun z => Complex.exp (-r z)) by rfl,
      hFcoeff, hconst]
private lemma coeff_const_one (n : ℕ) :
    Krzyz.coeff n (fun _ : ℂ => (1 : ℂ)) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [Krzyz.coeff]
  | succ n =>
      have hder : iteratedDeriv (n + 1) (fun _ : ℂ => (1 : ℂ)) 0 = 0 := by
        simp [iteratedDeriv_succ']
      unfold Krzyz.coeff
      rw [hder]
      exact div_eq_zero_iff.mpr (Or.inl rfl)
private lemma coeff_fun_sum {k n : ℕ} (f : Fin k → ℂ → ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) 0) :
    Krzyz.coeff n (fun z => ∑ i, f i z) = ∑ i, Krzyz.coeff n (f i) := by
  have hiter := iteratedDeriv_fun_sum (I := Finset.univ) (n := n) (x := (0 : ℂ))
    (fun i _ => (hf i).contDiffAt)
  unfold Krzyz.coeff
  rw [hiter]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
private lemma coeff_herglotz {j : ℕ} (u : ℂ) (hj : 1 ≤ j) :
    Krzyz.coeff j (fun z => Krzyz.herglotz u z) = 2 * u ^ j := by
  have hrec := Krzyz.coeff_herglotz_mul j
    (f := fun _ : ℂ => (1 : ℂ)) analyticAt_const u
  have hsum : (∑ k ∈ Finset.range j,
      Krzyz.coeff (j - (k + 1)) (fun _ : ℂ => (1 : ℂ)) * u ^ (k + 1)) = u ^ j := by
    rw [Finset.sum_eq_single (j - 1)]
    · have hp : (j - 1) + 1 = j := by omega
      simp [coeff_const_one, hp]
    · intro k hk hkn
      have hklt : k < j := Finset.mem_range.mp hk
      have hne : j - (k + 1) ≠ 0 := by omega
      simp [coeff_const_one, hne]
    · intro hnot
      exfalso
      apply hnot
      exact Finset.mem_range.mpr (Nat.sub_lt hj (by omega))
  have hrec' : Krzyz.coeff j (fun z => Krzyz.herglotz u z * 1) =
      Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) + 2 * u ^ j := by
    simpa [hsum] using hrec
  have hconst : Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) = 0 := by
    have hj0 : j ≠ 0 := by omega
    rw [coeff_const_one]
    simp [hj0]
  have hrewrite : (fun z => Krzyz.herglotz u z * 1) =
      (fun z => Krzyz.herglotz u z) := by funext z; simp
  have hcoeffeq : Krzyz.coeff j (fun z => Krzyz.herglotz u z * 1) =
      Krzyz.coeff j (fun z => Krzyz.herglotz u z) := congrArg (Krzyz.coeff j) hrewrite
  rw [hcoeffeq, hconst] at hrec'
  simpa using hrec'
theorem match_kernel {d k : ℕ} {p : ℂ → ℂ} (v : Fin k → ℂ) (m : Fin k → ℝ)
    (him : (p 0).im = 0) (hs : ∑ i, m i = (p 0).re)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      Krzyz.coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j)) :
    Match d p (fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z) := by
  let q : ℂ → ℂ := fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z
  have hterm (i : Fin k) : AnalyticAt ℂ (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z) 0 :=
    analyticAt_const.mul (Krzyz.herglotz_analyticAt (v i))
  have hq : AnalyticAt ℂ q 0 := by
    dsimp [q]
    exact Finset.analyticAt_fun_sum _ fun i _ => hterm i
  have hsum (j : ℕ) : Krzyz.coeff j q =
      ∑ i, Krzyz.coeff j (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z) := by
    dsimp [q]
    exact coeff_fun_sum _ hterm
  have hp0 : p 0 = ∑ i, (m i : ℂ) := by
    apply Complex.ext
    · simpa [Complex.re_sum] using hs.symm
    · simpa [Complex.im_sum] using him
  have hq0 : q 0 = ∑ i, (m i : ℂ) := by
    dsimp [q]
    simp [Krzyz.herglotz]
  intro j hj
  by_cases hzero : j = 0
  · subst j
    have hcp : Krzyz.coeff 0 p = p 0 := by simp [Krzyz.coeff]
    have hcq : Krzyz.coeff 0 q = q 0 := by simp [Krzyz.coeff]
    rw [hcp, hcq, hp0, hq0]
  · have hjpos : 1 ≤ j := by omega
    have hqcoeff : Krzyz.coeff j q = 2 * ∑ i, (m i : ℂ) * v i ^ j := by
      rw [hsum]
      calc
        (∑ i, Krzyz.coeff j (fun z => (m i : ℂ) * Krzyz.herglotz (v i) z)) =
            ∑ i, (m i : ℂ) * Krzyz.coeff j (fun z => Krzyz.herglotz (v i) z) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Krzyz.coeff_const_mul]
        _ = ∑ i, 2 * ((m i : ℂ) * v i ^ j) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [coeff_herglotz (v i) hjpos]
              ring
        _ = 2 * ∑ i, (m i : ℂ) * v i ^ j := by rw [Finset.mul_sum]
    rw [hc j hjpos (by omega), hqcoeff]
theorem match_exp_neg {d : ℕ} {p q : ℂ → ℂ}
    (hp : AnalyticAt ℂ p 0) (hq : AnalyticAt ℂ q 0) (h : Match d p q) :
    Match d (fun z => Complex.exp (-p z)) (fun z => Complex.exp (-q z)) := by
  let r : ℂ → ℂ := fun z => p z - q z
  have hr : AnalyticAt ℂ r 0 := by dsimp [r]; exact hp.sub hq
  have hjet (j : ℕ) (hj : j ≤ d) : Krzyz.coeff j r = 0 := by
    change Krzyz.coeff j (fun z => p z + -q z) = 0
    have hadd : Krzyz.coeff j (fun z => p z + -q z) =
        Krzyz.coeff j p + Krzyz.coeff j (-q) := Krzyz.coeff_add hp hq.neg
    have hneg : -q = fun z => (-1 : ℂ) * q z := by
      funext z
      change -q z = (-1 : ℂ) * q z
      ring
    have hnegCoeff : Krzyz.coeff j (-q) = -Krzyz.coeff j q := by
      rw [hneg, Krzyz.coeff_const_mul]
      ring
    rw [hadd, hnegCoeff, h j hj]
    ring
  let u : ℂ → ℂ := fun z => Complex.exp (-q z)
  let v : ℂ → ℂ := fun z => Complex.exp (-r z) - 1
  have hu : AnalyticAt ℂ u 0 := by dsimp [u]; exact analyticAt_cexp.comp hq.neg
  have hv : AnalyticAt ℂ v 0 := by
    dsimp [v]
    exact (analyticAt_cexp.comp hr.neg).sub analyticAt_const
  have hvjet : ∀ j : ℕ, j ≤ d → Krzyz.coeff j v = 0 := by
    intro j hj
    have he := exp_neg_coeff_of_zero_jet hr hjet j hj
    have hE : AnalyticAt ℂ (fun z => Complex.exp (-r z)) 0 := analyticAt_cexp.comp hr.neg
    have hV : v = (fun z => Complex.exp (-r z)) + (fun _ : ℂ => (-1 : ℂ)) := by
      funext z
      dsimp [v]
      ring
    have hconstNeg : Krzyz.coeff j (fun _ : ℂ => (-1 : ℂ)) =
        -Krzyz.coeff j (fun _ : ℂ => (1 : ℂ)) := by
      have hfun : (fun _ : ℂ => (-1 : ℂ)) = fun z => (-1 : ℂ) * (1 : ℂ) := by
        funext z
        ring
      rw [hfun, Krzyz.coeff_const_mul]
      ring
    rw [hV]
    change Krzyz.coeff j (fun z => Complex.exp (-r z) + (-1 : ℂ)) = 0
    have hadd : Krzyz.coeff j (fun z => Complex.exp (-r z) + (-1 : ℂ)) =
        Krzyz.coeff j (fun z => Complex.exp (-r z)) +
          Krzyz.coeff j (fun _ : ℂ => (-1 : ℂ)) :=
      Krzyz.coeff_add hE analyticAt_const
    rw [hadd, he, hconstNeg]
    ring
  have hprodAnalytic : AnalyticAt ℂ (fun z => u z * v z) 0 := hu.mul hv
  have hprodcoeff : ∀ j : ℕ, j ≤ d → Krzyz.coeff j (fun z => u z * v z) = 0 := by
    intro j hj
    have hviter (k : ℕ) (hk : k ≤ d) : iteratedDeriv k v 0 = 0 :=
      iteratedDeriv_eq_zero_of_coeff_eq_zero (hvjet k hk)
    have hiter : iteratedDeriv j (fun z => u z * v z) 0 = 0 := by
      change iteratedDeriv j (u * v) 0 = 0
      rw [iteratedDeriv_mul (hu.contDiffAt) (hv.contDiffAt)]
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ j := by
        have hlt := Finset.mem_range.mp hi
        omega
      have hj' : j - i ≤ d := by omega
      simp [hviter (j - i) hj']
    unfold Krzyz.coeff
    rw [hiter]
    simp
  have hdecomp : (fun z => Complex.exp (-p z)) =
      fun z => Complex.exp (-q z) + u z * v z := by
    funext z
    dsimp [u, v, r]
    calc
      Complex.exp (-p z) = Complex.exp (-q z) * Complex.exp (-(p z - q z)) := by
        rw [← Complex.exp_add]
        congr 1
        ring
      _ = Complex.exp (-q z) +
          Complex.exp (-q z) * (Complex.exp (-(p z - q z)) - 1) := by ring
  intro j hj
  rw [hdecomp]
  have hadd : Krzyz.coeff j (fun z => Complex.exp (-q z) + u z * v z) =
      Krzyz.coeff j (fun z => Complex.exp (-q z)) + Krzyz.coeff j (u * v) :=
    Krzyz.coeff_add (analyticAt_cexp.comp hq.neg) hprodAnalytic
  have hprodzero := hprodcoeff j hj
  change Krzyz.coeff j (u * v) = 0 at hprodzero
  rw [hadd, hprodzero]
  simp
theorem match_exp_neg_atom {d k : ℕ} {p : ℂ → ℂ} {v : Fin k → ℂ} {m : Fin k → ℝ}
    (hp : AnalyticAt ℂ p 0) (him : (p 0).im = 0)
    (hs : ∑ i, m i = (p 0).re)
    (hc : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      Krzyz.coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j)) :
    Match d (fun z => Complex.exp (-p z)) (Krzyz.Trace.atomFn 1 v m) := by
  let q : ℂ → ℂ := fun z => ∑ i, (m i : ℂ) * Krzyz.herglotz (v i) z
  have hq : AnalyticAt ℂ q 0 := by
    dsimp [q]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analyticAt_const.mul (Krzyz.herglotz_analyticAt (v i))
  have hm : Match d p q := by
    have hmatch := match_kernel (p := p) v m him hs hc
    simpa [q] using hmatch
  have h := match_exp_neg hp hq hm
  have hfun : (fun z => Complex.exp (-q z)) = Krzyz.Trace.atomFn 1 v m := by
    funext z
    simp [q, Krzyz.Trace.atomFn]
  rw [← hfun]
  exact h
end Krzyz.Jet
end

-- === MOD 44: Krzyz.ConvexJets ===
noncomputable section
open Set
namespace Krzyz.Jet
theorem hull_weights {d : ℕ} {z : Fin d → ℂ} (h : z ∈ hull d) :
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ (∑ i, m i) = 1 ∧
      z = ∑ i, m i • vector d (v i) := by
  unfold hull at h
  obtain ⟨ι, hι, a, w, ha, hind, hw, hsum, hz⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hdim : Fintype.card ι ≤ dimension d :=
    hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hnodes (i : ι) : ∃ v : ℂ, ‖v‖ = 1 ∧ vector d v = a i :=
    ha (mem_range_self i)
  choose v hv he using hnodes
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, hdim, fun i => v (e i), fun i => w (e i),
    fun i => hv (e i), fun i => hw (e i), (e.sum_comp w).trans hsum, ?_⟩
  simp only [he]
  exact ((e.sum_comp (fun i => w i • a i)).trans hz).symm
theorem exists_atoms_of_mem_hull {p : ℂ → ℂ} {d : ℕ} (h : moments p d ∈ hull d)
    (_h0 : (p 0).im = 0) (hpos : 0 < (p 0).re) :
    ∃ k, k ≤ dimension d ∧ ∃ (v : Fin k → ℂ) (m : Fin k → ℝ),
      (∀ i, ‖v i‖ = 1) ∧ (∀ i, 0 < m i) ∧ (∑ i, m i) = (p 0).re ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ d → coeff j p = 2 * ∑ i, (m i : ℂ) * (v i ^ j) := by
  obtain ⟨k, hk, v, w, hv, hw, hsum, hz⟩ := hull_weights h
  refine ⟨k, hk, v, fun i => (p 0).re * w i, hv, fun i => mul_pos hpos (hw i), ?_, ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_one]
  intro j hj hjd
  let a : Fin d := ⟨j - 1, (Nat.sub_lt hj zero_lt_one).trans_le hjd⟩
  have ha : (a : ℕ) + 1 = j := Nat.sub_add_cancel hj
  have hcoord := congrFun hz a
  simp only [moments, Finset.sum_apply, Pi.smul_apply, vector, ha, Complex.real_smul] at hcoord
  have hden : (2 : ℂ) * (p 0).re ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hpos.ne')
  rw [(div_eq_iff hden).mp hcoord, mul_comm, mul_assoc]
  simp only [Complex.ofReal_mul, mul_assoc, Finset.mul_sum]
end Krzyz.Jet
end

-- === MOD 45: Krzyz.HullClosed ===
noncomputable section
open Set MeasureTheory Filter Topology Complex
open scoped Real
namespace Krzyz.Jet
private def weights (k : ℕ) : Set (Fin k → ℝ) :=
  Icc 0 1 ∩ {m | ∑ i, m i = 1}
private lemma weights_compact (k : ℕ) : IsCompact (weights k) := by
  apply IsCompact.inter_right isCompact_Icc
  exact isClosed_eq (by fun_prop) continuous_const
private def combinations (d k : ℕ) : Set (Fin d → ℂ) :=
  (fun a : (Fin k → ℝ) × (Fin k → ℂ) => ∑ i, a.1 i • vector d (a.2 i)) ''
    (weights k ×ˢ {v : Fin k → ℂ | ∀ i, ‖v i‖ = 1})
private lemma vector_continuous (d : ℕ) : Continuous (vector d) := by
  unfold vector
  fun_prop
private lemma combinations_compact (d k : ℕ) : IsCompact (combinations d k) := by
  have hunit : IsCompact {u : ℂ | ‖u‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : ℂ) 1
  have hvec : IsCompact {v : Fin k → ℂ | ∀ i, ‖v i‖ = 1} :=
    isCompact_pi_infinite (s := fun _ : Fin k => {u : ℂ | ‖u‖ = 1}) (fun _ => hunit)
  apply ((weights_compact k).prod hvec).image
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).smul
    ((vector_continuous d).comp ((continuous_apply i).comp continuous_snd))
theorem isCompact_hull (d : ℕ) : IsCompact (hull d) := by
  have he : hull d = ⋃ k : Fin (dimension d + 1), combinations d k.val := by
    ext z
    rw [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨k, hk, v, m, hv, hm, he, hs⟩ := hull_weights hz
      have hm1 : m ≤ 1 := by
        intro i
        exact (Finset.single_le_sum (f := m) (fun j _ => (hm j).le)
          (Finset.mem_univ i)).trans he.le
      have hm0 : 0 ≤ m := fun i => (hm i).le
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, (m, v), ⟨⟨⟨hm0, hm1⟩, he⟩, hv⟩, hs.symm⟩
    · rintro ⟨k, ⟨m, v⟩, ⟨⟨⟨hm, _⟩, he⟩, hv⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype m (fun i => vector d (v i)) hm he
        (fun i => ⟨v i, hv i, rfl⟩) rfl
  rw [he]
  exact isCompact_iUnion fun k => combinations_compact d k.val
private lemma direction_mem (d : ℕ) (t : ℝ) : vector d (direction t) ∈ hull d := by
  apply subset_convexHull ℝ _
  exact ⟨direction t, by simp [direction, Complex.norm_exp], rfl⟩
private lemma vector_curve_continuous (d : ℕ) :
    Continuous (fun t => vector d (direction t)) := by
  apply (vector_continuous d).comp
  unfold direction
  fun_prop
theorem weighted_average_mem (d : ℕ) {w : ℝ → ℝ} (hw : Continuous w)
    (hn : ∀ t, 0 ≤ w t) {a : ℝ} (ha : 0 < a)
    (he : (∫ t in (0 : ℝ)..2 * π, w t) = a) :
    a⁻¹ • (∫ t in (0 : ℝ)..2 * π, w t • vector d (direction t)) ∈ hull d := by
  by_contra hx
  obtain ⟨f, c, hf, hsep⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) (isCompact_hull d).isClosed hx
  let g (t : ℝ) := w t • vector d (direction t)
  have hg : Continuous g := hw.smul (vector_curve_continuous d)
  have hm : (∫ t in (0 : ℝ)..2 * π, f (g t)) ≤ ∫ t in (0 : ℝ)..2 * π, w t * c := by
    apply intervalIntegral.integral_mono_on (by positivity)
      ((f.continuous.comp hg).intervalIntegrable _ _)
      ((hw.mul continuous_const).intervalIntegrable _ _)
    intro t _
    change f (w t • vector d (direction t)) ≤ w t * c
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hf _ (direction_mem d t)).le (hn t)
  rw [f.intervalIntegral_comp_comm (hg.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, he] at hm
  rw [map_smul, smul_eq_mul] at hsep
  exact hsep.not_ge ((inv_mul_le_iff₀ ha).mpr hm)
private lemma circle_in_disk {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 :=
  Metric.sphere_subset_ball hr.2 (circleMap_mem_sphere 0 hr.1.le t)
private lemma weight_continuous {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : Continuous (weight p r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hd := hp.differentiableAt (Metric.isOpen_ball.mem_nhds (circle_in_disk hr t))
  exact Complex.continuous_re.continuousAt.comp
    (hd.continuousAt.comp (continuous_circleMap 0 r).continuousAt)
theorem radial_moments_mem_hull {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (h0 : (∫ t in (0 : ℝ)..2 * π, weight p r t) = 2 * π * (p 0).re)
    (hm : ∀ k : ℕ, 1 ≤ k →
      (∫ t in (0 : ℝ)..2 * π, (weight p r t : ℂ) * direction t ^ k) =
        (π : ℂ) * r ^ k * coeff k p) (d : ℕ) :
    (fun i : Fin d => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i) ∈ hull d := by
  have hp0 := hpos 0 (Metric.mem_ball_self zero_lt_one)
  have hw := weight_continuous hp hr
  have he : (fun i : Fin d => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i) =
      (2 * π * (p 0).re)⁻¹ • (∫ t in (0 : ℝ)..2 * π, weight p r t • vector d (direction t)) := by
    have hi : IntervalIntegrable (fun t => weight p r t • vector d (direction t))
        volume (0 : ℝ) (2 * π) := (hw.smul (vector_curve_continuous d)).intervalIntegrable _ _
    funext i
    have hproj := (ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℝ] ℂ).intervalIntegral_comp_comm hi
    simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, vector, Complex.real_smul] at hproj
    rw [Pi.smul_apply, Complex.real_smul, ← hproj, hm _ (Nat.succ_pos _), moments]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hc := Complex.ofReal_ne_zero.mpr hp0.ne'
    push_cast
    field_simp
  rw [he]
  exact weighted_average_mem d hw
    (fun t => (hpos _ (circle_in_disk hr t)).le) (by positivity) h0
theorem moments_mem_hull {p : ℂ → ℂ} (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    (hpos : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re)
    (h0 : ∀ r ∈ Ioo (0 : ℝ) 1, (∫ t in (0 : ℝ)..2 * π, weight p r t) = 2 * π * (p 0).re)
    (hm : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, 1 ≤ k →
      (∫ t in (0 : ℝ)..2 * π, (weight p r t : ℂ) * direction t ^ k) =
        (π : ℂ) * r ^ k * coeff k p) (d : ℕ) :
    moments p d ∈ hull d := by
  let v (r : ℝ) : Fin d → ℂ := fun i => (r : ℂ) ^ ((i : ℕ) + 1) * moments p d i
  have hc : Continuous v := by
    unfold v
    fun_prop
  have hv : v 1 = moments p d := by
    funext i
    simp [v]
  have ht : Tendsto v (𝓝[<] (1 : ℝ)) (𝓝 (moments p d)) := by
    rw [← hv]
    exact tendsto_nhdsWithin_of_tendsto_nhds hc.continuousAt
  apply (isCompact_hull d).isClosed.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact radial_moments_mem_hull hp hpos hr (h0 r hr) (hm r hr) d
end Krzyz.Jet
end

-- === MOD 46: Krzyz.MomentFourier ===
noncomputable section
open Set Filter Topology Complex ComplexConjugate MeasureTheory Metric
open scoped Interval
namespace Krzyz.Jet
private theorem circle_eq (r t : ℝ) :
    circleMap 0 r t = (r : ℂ) * exp (I * (t : ℂ)) := by
  simp [circleMap, mul_comm]
private theorem circle_dir (r t : ℝ) :
    circleMap 0 r t * direction t = (r : ℂ) := by
  simp only [circleMap, zero_add, direction]
  rw [mul_comm (t : ℂ) I]
  rw [mul_assoc, ← Complex.exp_add]
  simp
private theorem circle_ne_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    circleMap 0 r t ≠ 0 := by
  simp [circleMap, hr.ne']
private theorem circle_integrand_negative {r : ℝ} (hr : 0 < r)
    (p : ℂ → ℂ) (k : ℕ) (t : ℝ) :
    deriv (circleMap 0 r) t *
      ((1 / (circleMap 0 r t - 0) ^ (k + 1)) * p (circleMap 0 r t)) =
      I * (r : ℂ)⁻¹ ^ k * (p (circleMap 0 r t) * direction t ^ k) := by
  have hz := circle_ne_zero hr t
  have hc := circle_dir r t
  rw [deriv_circleMap]
  simp only [sub_zero]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hpow : (circleMap 0 r t)^k * direction t ^ k = (r : ℂ)^k := by
    simpa only [mul_pow] using congrArg (fun z : ℂ => z ^ k) hc
  field_simp [hz, hrC]
  calc
    circleMap 0 r t * p (circleMap 0 r t) =
      circleMap 0 r t * p (circleMap 0 r t) *
        (((circleMap 0 r t)^k * direction t ^ k) * (1 / (r : ℂ))^k) := by
          rw [hpow]
          simp [hrC]
    _ = circleMap 0 r t ^ (k + 1) * p (circleMap 0 r t) *
        (1 / (r : ℂ))^k * direction t ^ k := by rw [pow_succ]; ring
private theorem circle_moment_p (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
  have hd : DiffContOnCl ℂ p (Metric.ball (0 : ℂ) r) :=
    hp.diffContOnCl_ball (Metric.closedBall_subset_ball hr.2)
  have hc := hd.circleIntegral_one_div_sub_center_pow_smul hr.1 k
  have hcircle : (∮ z in C((0 : ℂ), r),
      (1 / (z - 0) ^ (k + 1)) • p z) =
      (I * (r : ℂ)⁻¹ ^ k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [circle_integrand_negative hr.1 p k]
    rw [← intervalIntegral.integral_const_mul]
  rw [hcircle] at hc
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  have hfactor : I * (r : ℂ)⁻¹ ^ k ≠ 0 :=
    mul_ne_zero I_ne_zero (pow_ne_zero _ (inv_ne_zero hrC))
  apply mul_left_cancel₀ hfactor
  calc
    (I * (r : ℂ)⁻¹ ^ k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) =
        (2 * Real.pi * I / k.factorial) * iteratedDeriv k p 0 := by
          simpa only [smul_eq_mul] using hc
    _ = (I * (r : ℂ)⁻¹ ^ k) *
        ((2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p) := by
          unfold coeff
          field_simp [hrC]
          have hu : (r : ℂ)^k * (r : ℂ)⁻¹ ^ k = 1 := by
            rw [← mul_pow]
            simp [hrC]
          calc
            iteratedDeriv k p 0 / ↑k.factorial =
                ((r : ℂ)^k * (r : ℂ)⁻¹ ^ k) *
                  (iteratedDeriv k p 0 / ↑k.factorial) := by rw [hu]; ring
            _ = (r : ℂ)^k * ((r : ℂ)⁻¹ ^ k * iteratedDeriv k p 0) /
                  ↑k.factorial := by ring
            _ = iteratedDeriv k p 0 * (1 / (r : ℂ))^k * (r : ℂ)^k /
                  ↑k.factorial := by simp only [one_div]; ring
private theorem circle_integrand_positive {r : ℝ} (p : ℂ → ℂ)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    deriv (circleMap 0 r) t *
      (p (circleMap 0 r t) * (circleMap 0 r t) ^ (k - 1)) =
      I * (r : ℂ)^k *
        (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
  rw [deriv_circleMap]
  calc
    circleMap 0 r t * I *
        (p (circleMap 0 r t) * (circleMap 0 r t) ^ (k - 1)) =
      I * p (circleMap 0 r t) *
        ((circleMap 0 r t) ^ (k - 1) * circleMap 0 r t) := by ring
    _ = I * p (circleMap 0 r t) * (circleMap 0 r t)^k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    _ = I * (r : ℂ)^k *
        (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
      rw [circle_eq, mul_pow]
      ring
private theorem circle_positive_zero (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) = 0 := by
  have hp' : DifferentiableOn ℂ
      (fun z : ℂ => p z * z^(k - 1)) (Metric.ball 0 1) :=
    hp.mul (by fun_prop)
  have hd : DiffContOnCl ℂ
      (fun z : ℂ => p z * z^(k - 1)) (Metric.ball 0 r) :=
    hp'.diffContOnCl_ball (Metric.closedBall_subset_ball hr.2)
  have hc := hd.circleIntegral_eq_zero hr.1.le
  have hcircle : (∮ z in C((0 : ℂ), r), p z * z^(k - 1)) =
      (I * (r : ℂ)^k) *
        (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
    rw [circleIntegral]
    simp only [smul_eq_mul]
    simp_rw [circle_integrand_positive p hk]
    rw [← intervalIntegral.integral_const_mul]
  rw [hcircle] at hc
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
  exact (mul_eq_zero.mp hc).resolve_left (mul_ne_zero I_ne_zero (pow_ne_zero _ hrC))
private theorem conj_exp_direction (t : ℝ) :
    conj (exp (I * (t : ℂ))) = direction t := by
  rw [← Complex.exp_conj]
  simp [direction]
private theorem circle_conj_zero (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      conj (p (circleMap 0 r t)) * direction t ^ k) = 0 := by
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      conj (p (circleMap 0 r t)) * direction t ^ k) =
      ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
        conj (p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
        congr 1
        funext t
        rw [map_mul, map_pow, conj_exp_direction]
    _ = conj (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
        p (circleMap 0 r t) * exp (I * (t : ℂ)) ^ k) := by
          rw [intervalIntegral.intervalIntegral_conj]
    _ = 0 := by rw [circle_positive_zero p hp hr hk]; simp
private theorem circle_continuous (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (fun t : ℝ => p (circleMap 0 r t)) := by
  have hmem (t : ℝ) : circleMap 0 r t ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_eq_norm, norm_circleMap_zero,
      abs_of_pos hr.1] using hr.2
  have hc : Continuous (fun t : ℝ => circleMap 0 r t) := by fun_prop
  exact hp.continuousOn.comp_continuous hc hmem
theorem weight_mean (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, weight p r t) =
      2 * Real.pi * (p 0).re := by
  have hmean : (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      p (circleMap 0 r t)) = (2 * Real.pi : ℂ) * p 0 := by
    simpa using circle_moment_p p hp hr 0
  have hc := circle_continuous p hp hr
  have hi : IntervalIntegrable (fun t : ℝ => p (circleMap 0 r t)) volume
      0 (2 * Real.pi) := hc.intervalIntegrable _ _
  have hre := intervalIntegral.intervalIntegral_re hi
  simp only [RCLike.re_eq_complex_re] at hre
  calc
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, weight p r t) =
      (∫ t : ℝ in (0 : ℝ)..2 * Real.pi, p (circleMap 0 r t)).re := by
        simpa only [weight] using hre
    _ = 2 * Real.pi * (p 0).re := by
      rw [hmean]
      simp [Complex.mul_re]
private theorem two_re (z : ℂ) : (2 : ℂ) * (z.re : ℂ) = z + conj z := by
  apply Complex.ext
  · simp
    ring
  · simp
theorem weight_moment (p : ℂ → ℂ)
    (hp : DifferentiableOn ℂ p (Metric.ball 0 1))
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) (hk : 1 ≤ k) :
    (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
  have hcP := circle_continuous p hp hr
  have hcDir : Continuous (fun t : ℝ => direction t ^ k) := by
    unfold direction
    fun_prop
  have hiP : IntervalIntegrable
      (fun t : ℝ => p (circleMap 0 r t) * direction t ^ k) volume
      0 (2 * Real.pi) := (hcP.mul hcDir).intervalIntegrable _ _
  have hiConj : IntervalIntegrable
      (fun t : ℝ => conj (p (circleMap 0 r t)) * direction t ^ k) volume
      0 (2 * Real.pi) :=
    ((Complex.continuous_conj.comp hcP).mul hcDir).intervalIntegrable _ _
  have hpoint (t : ℝ) :
      (2 : ℂ) * ((weight p r t : ℂ) * direction t ^ k) =
      p (circleMap 0 r t) * direction t ^ k +
        conj (p (circleMap 0 r t)) * direction t ^ k := by
    rw [← add_mul, ← two_re]
    simp only [weight]
    ring
  have he : (2 : ℂ) * (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
    calc
      _ = ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          (2 : ℂ) * ((weight p r t : ℂ) * direction t ^ k) := by
            rw [intervalIntegral.integral_const_mul]
      _ = ∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k +
          conj (p (circleMap 0 r t)) * direction t ^ k := by
            congr 1
            funext t
            exact hpoint t
      _ = (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          p (circleMap 0 r t) * direction t ^ k) +
          (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
          conj (p (circleMap 0 r t)) * direction t ^ k) :=
            intervalIntegral.integral_add hiP hiConj
      _ = (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := by
        rw [circle_moment_p p hp hr k, circle_conj_zero p hp hr hk]
        ring
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  calc
    (2 : ℂ) * (∫ t : ℝ in (0 : ℝ)..2 * Real.pi,
      (weight p r t : ℂ) * direction t ^ k) =
      (2 * Real.pi : ℂ) * (r : ℂ)^k * coeff k p := he
    _ = (2 : ℂ) * ((Real.pi : ℂ) * (r : ℂ)^k * coeff k p) := by ring
end Krzyz.Jet
end

-- === MOD 47: Krzyz.AtomicJets ===
noncomputable section
open Set Filter Topology Complex
open Krzyz.Trace
namespace Krzyz.Jet
lemma normalized_log {f : ℂ → ℂ} (hf : Admissible f) (h0 : f 0 = (‖f 0‖ : ℂ)) :
    ∃ p : ℂ → ℂ, DifferentiableOn ℂ p (Metric.ball 0 1) ∧ (p 0).im = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (p z).re) ∧
      EqOn f (fun z => exp (-p z)) (Metric.ball 0 1) := by
  obtain ⟨ζ, p, hζ, hp, him, hpos, he⟩ := exists_log hf
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hreal : ((p 0).re : ℂ) = p 0 := by apply Complex.ext <;> simp [him]
  have hphase : ζ = 1 := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero (-p 0))
    rw [one_mul, ← he _ hzero, h0, he _ hzero, norm_mul, hζ, one_mul, Complex.norm_exp,
      Complex.neg_re, Complex.ofReal_exp, Complex.ofReal_neg, hreal]
  refine ⟨p, hp, him, hpos, ?_⟩
  intro z hz
  simp only [he z hz, hphase, one_mul]
theorem atomic_jets : AtomicJets := by
  intro d f hf h0
  obtain ⟨p, hp, him, hpos, he⟩ := normalized_log hf h0
  have hzero : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have h := moments_mem_hull hp hpos (fun _ hr => weight_mean p hp hr)
    (fun _ hr => weight_moment p hp hr) d
  obtain ⟨k, hk, v, m, hv, hm, hs, hc⟩ := exists_atoms_of_mem_hull h him (hpos 0 hzero)
  refine ⟨k, hk, v, m, hv, hm, ?_⟩
  have ha := hp.analyticOnNhd Metric.isOpen_ball 0 hzero
  have hlocal : f =ᶠ[𝓝 (0 : ℂ)] fun z => exp (-p z) :=
    he.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzero)
  intro j hj
  refine Eq.trans ?_ (match_exp_neg_atom ha him hs hc j hj)
  unfold Krzyz.coeff
  rw [hlocal.iteratedDeriv_eq j]
end Krzyz.Jet
end

-- === MOD 48: Krzyz.JetLimit ===
noncomputable section
open Set Filter Topology
open Krzyz.Trace
namespace Krzyz.Jet
theorem match_all {n : ℕ} {L : ℝ} {f : ℂ → ℂ}
    (h : ∀ d : ℕ, ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      Match d f (Trace.atomFn 1 p.1 p.2)) :
    ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      ∀ j : ℕ, coeff j f = coeff j (Trace.atomFn 1 p.1 p.2) := by
  let J (k : ℕ) (p : Params k) (j : ℕ) := coeff j (atomFn 1 p.1 p.2)
  have hc (k : ℕ) : Continuous (J k) := by
    apply continuous_pi
    intro j
    exact (continuous_atomFn_coeff k j).comp
      ((continuous_const (y := (1 : ℂ))).prodMk (continuous_id (X := Params k)))
  have hclosed : IsClosed (⋃ k ∈ Iic n, J k '' domain k L) :=
    (finite_Iic n).isClosed_biUnion fun k _ => ((compact_domain k L).image (hc k)).isClosed
  choose k hk p hp hm using h
  have ht : Tendsto (fun d => J (k d) (p d)) atTop (𝓝 fun j => coeff j f) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with d hd using hm d j hd
  have hmem := hclosed.mem_of_tendsto ht (Eventually.of_forall fun d =>
    mem_iUnion₂.mpr ⟨k d, hk d, p d, hp d, rfl⟩)
  obtain ⟨m, hmn, q, hq, he⟩ := mem_iUnion₂.mp hmem
  exact ⟨m, hmn, q, hq, fun j => congrFun he.symm j⟩
end Krzyz.Jet
end

-- === MOD 49: Krzyz.SupportJet ===
noncomputable section
open Complex Set Filter Topology
namespace Krzyz.Jet
theorem card_le {n k : ℕ} {f : ℂ → ℂ} (a : Atoms k f)
    (hn : 1 ≤ n) (hf : IsExtremal n f) (hnorm : Normalized n f) : k ≤ n := by
  let S : Finset ℂ := Finset.univ.image a.node
  have hcard : S.card = k := by
    simp [S, Finset.card_image_of_injective _ a.distinct]
  have hz : ∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨a.unit i, a.tau_node hf hnorm i⟩
  exact hcard ▸ tau_zero_count hn hf hnorm S hz
theorem small_jets {n : ℕ} {f : ℂ → ℂ} {L : ℝ}
    (hn : 1 ≤ n) (h : AtomicJets) (hf : IsExtremal n f)
    (hnorm : Normalized n f) (cut : Trace.Cutoff n L) (d : ℕ) :
    ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      Match d f (Trace.atomFn 1 p.1 p.2) := by
  obtain ⟨K, _, v, m, hv, hm, hmatch⟩ :=
    h (max d n) f hf.1 hnorm.1
  let g : ℂ → ℂ := Trace.atomFn 1 v m
  have hpos : ∃ i : Fin K, 0 < m i := by
    by_contra hnone
    have hk : K = 0 := by
      by_contra hK
      exact hnone ⟨⟨0, Nat.pos_of_ne_zero hK⟩, hm _⟩
    have hzero : f 0 = g 0 := by
      simpa [Match, coeff_zero] using hmatch 0 (Nat.zero_le _)
    have hgzero : g 0 = 1 := by
      subst K
      simp [g, Trace.atomFn]
    have hfsmall := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    rw [hzero, hgzero] at hfsmall
    simp at hfsmall
  have hgadm : Admissible g :=
    Trace.atomFn_admissible 1 v m (by simp) hv (fun i => (hm i).le) hpos
  have hcoeff : coeff n f = coeff n g := hmatch n (Nat.le_max_right d n)
  have hgext : IsExtremal n g := by
    refine ⟨hgadm, ?_⟩
    intro q hq
    rw [← hcoeff]
    exact hf.2 q hq
  have hgnorm : Normalized n g := by
    constructor
    · have hzero : f 0 = g 0 := by
        simpa [Match, coeff_zero] using hmatch 0 (Nat.zero_le _)
      rw [← hzero]
      exact hnorm.1
    · rw [← hcoeff]
      exact hnorm.2
  obtain ⟨k, _, _, ⟨a⟩⟩ := Trace.compress hv (fun i => (hm i).le)
  have hkn : k ≤ n := card_le a hn hgext hgnorm
  refine ⟨k, hkn, (a.node, a.mass), cut.mem hn hgext a, ?_⟩
  have he : Trace.atomFn 1 a.node a.mass =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    change Trace.atomFn 1 a.node a.mass z = Trace.atomFn 1 v m z
    rw [a.repr z hz]
    simp [Trace.atomFn, Krzyz.herglotz]
  intro j hj
  have hjmatch := hmatch j (hj.trans (Nat.le_max_left d n))
  have hjcoeff : coeff j g = coeff j (Trace.atomFn 1 a.node a.mass) := by
    simp only [coeff, he.iteratedDeriv_eq j]
  exact hjmatch.trans hjcoeff
end Krzyz.Jet
end

-- === MOD 50: Krzyz.JetExtremal ===
noncomputable section
open Set Krzyz.Trace
namespace Krzyz.Jet
variable {n : ℕ} {L : ℝ} {f : ℂ → ℂ}
private def gains (n : ℕ) (L : ℝ) : Set ℝ :=
  ⋃ k ∈ Iic (dimension n), gain n '' domain k L
private theorem compact_gains (n : ℕ) (L : ℝ) : IsCompact (gains n L) :=
  (finite_Iic (dimension n)).isCompact_biUnion fun k _ =>
    (compact_domain k L).image (continuous_gain n k)
private theorem normalize_output (n : ℕ) (hf : Admissible f) :
    ∃ g, Admissible g ∧ g 0 = (‖g 0‖ : ℂ) ∧ ‖coeff n g‖ = ‖coeff n f‖ := by
  have h₀ := (hf.2 0 (Metric.mem_ball_self zero_lt_one)).1
  let ζ : ℂ := (‖f 0‖ : ℂ) / f 0
  have hζ : ‖ζ‖ = 1 := by
    rw [show ζ = (‖f 0‖ : ℂ) / f 0 from rfl, norm_div,
      Complex.norm_of_nonneg (norm_nonneg _), div_self h₀.ne']
  refine ⟨fun z => ζ * f z, ?_, ?_, ?_⟩
  · simpa only [one_mul] using admissible_rotate hf hζ (norm_one (α := ℂ))
  · rw [norm_mul, hζ, one_mul]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp h₀)
  · rw [coeff_const_mul, norm_mul, hζ, one_mul]
private theorem mem_gains (cut : Cutoff n L) (h : AtomicJets) (hf : Admissible f)
    (hbig : 2 / Real.exp 1 ≤ ‖coeff n f‖) : ‖coeff n f‖ ∈ gains n L := by
  obtain ⟨g, hg, h₀, hc⟩ := normalize_output n hf
  obtain ⟨k, hk, v, m, hv, hm, hjet⟩ := h n g hg h₀
  have he : gain n (v, m) = ‖coeff n f‖ := by
    change ‖coeff n (atomFn 1 v m)‖ = _
    rw [← hjet n le_rfl, hc]
  have hm' : ∀ j, 0 ≤ m j := fun j => (hm j).le
  have hL : ∑ j, m j < L := by
    apply lt_of_not_ge
    intro hmass
    exact (cut k v m hv hm' hmass).not_ge (hbig.trans_eq he.symm)
  exact mem_iUnion₂.mpr ⟨k, hk, (v, m), ⟨hv, hm', hL.le⟩, he⟩
theorem exists_extremal (hn : 1 ≤ n) (h : AtomicJets) : ∃ f, IsExtremal n f := by
  obtain ⟨L, cut⟩ := exists_cutoff n
  have hbase : 2 / Real.exp 1 ∈ gains n L := by
    have hr : IsRotation n (model n 1 1) :=
      ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
    rw [← norm_coeff_of_rotation hn hr]
    exact mem_gains cut h (model_admissible hn norm_one norm_one)
      (norm_coeff_of_rotation hn hr).ge
  obtain ⟨M, hM, hmax⟩ := (compact_gains n L).exists_isGreatest ⟨_, hbase⟩
  obtain ⟨k, -, p, hp, rfl⟩ := mem_iUnion₂.mp hM
  have hlower : 2 / Real.exp 1 ≤ gain n p := hmax hbase
  have hm : ∃ j, 0 < p.2 j := by
    by_contra! hz
    have he : p.2 = 0 := funext fun j => le_antisymm (hz j) (hp.2.1 j)
    have hzero : gain n p = 0 := by
      change gain n (p.1, p.2) = 0
      rw [he, gain_zero hn]
    exact (show 0 < 2 / Real.exp 1 by positivity).not_ge (hlower.trans_eq hzero)
  refine ⟨atomFn 1 p.1 p.2, atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm, ?_⟩
  intro g hg
  rcases le_total ‖coeff n g‖ (2 / Real.exp 1) with hsmall | hbig
  · exact hsmall.trans hlower
  · exact hmax (mem_gains cut h hg hbig)
theorem attainment (hn : 1 ≤ n) (h : AtomicJets) : Published.Attainment n := by
  obtain ⟨f, hf, hmax⟩ := exists_extremal hn h
  refine ⟨f, Published.of_admissible hf, ?_⟩
  intro g hg
  rcases Published.strict_or_zero hn hg with ha | hz
  · exact hmax g ha
  · rw [hz, norm_zero]
    exact norm_nonneg _
end Krzyz.Jet
end

-- === MOD 51: Krzyz.JetRepresentation ===
section
open Set Krzyz.Trace
namespace Krzyz.Jet
theorem disk_eq_of_coeff {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (he : ∀ j, coeff j f = coeff j g) :
    EqOn f g (Metric.ball 0 1) := by
  intro z hz
  rw [← Complex.taylorSeries_eq_on_ball hf hz, ← Complex.taylorSeries_eq_on_ball hg hz]
  refine tsum_congr fun j => ?_
  have hh : iteratedDeriv j f 0 = iteratedDeriv j g 0 :=
    (div_left_inj' (by exact_mod_cast (Nat.factorial_ne_zero j) : (j.factorial : ℂ) ≠ 0)).mp (he j)
  rw [hh]
theorem represents_maxima {n : ℕ} (hn : 1 ≤ n) (hj : AtomicJets) :
    RepresentsMaxima n := by
  intro f hf hnorm
  obtain ⟨L, cut⟩ := exists_cutoff n
  obtain ⟨k, hk, p, hp, he⟩ := match_all (small_jets hn hj hf hnorm cut)
  have eq := disk_eq_of_coeff hf.1.1
    (atomFn_analyticOn (ξ := 1) p.1 p.2 hp.1).differentiableOn he
  obtain ⟨j, hjk, -, ⟨a⟩⟩ := compress hp.1 hp.2.1
  let b : Atoms j f :=
    ⟨a.node, a.distinct, a.unit, a.mass, a.positive, fun z hz =>
      (eq hz).trans (a.repr z hz)⟩
  have hjpos : 1 ≤ j := by
    by_contra! hh
    obtain rfl : j = 0 := by omega
    have he₀ := b.repr 0 (Metric.mem_ball_self zero_lt_one)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, Complex.exp_zero] at he₀
    have hl := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    simp [he₀] at hl
  exact ⟨j, hjpos, hjk.trans hk, ⟨b⟩⟩
end Krzyz.Jet
end

-- === MOD 52: Krzyz.ClassicalInputs ===
noncomputable section
namespace Krzyz.Jet
theorem representation {n : ℕ} (hn : 1 ≤ n) (hj : AtomicJets) :
    Published.Representation n := by
  intro f hf h0 hmax
  obtain ⟨g, hg⟩ := exists_extremal hn hj
  have hp : 0 < ‖coeff n g‖ :=
    lt_of_lt_of_le (by positivity) (lower_of_extremal hn hg)
  obtain ⟨ζ, u, -, -, hG, hnorm⟩ := exists_normalization hn hg hp
  let G := fun z => ζ * g (u * z)
  obtain ⟨c, hc, hpow⟩ := unit_nth_root (w := -1) hn (by simp)
  have rotate (v : ℂ → ℂ) (hv : Admissible v) : Admissible (fun z => v (c * z)) := by
    simpa only [one_mul] using admissible_rotate hv (norm_one (α := ℂ)) hc
  have hle : ‖coeff n G‖ ≤ (coeff n f).re := by
    have hm := hmax _ (Published.of_admissible (rotate G hG.1))
      (by simpa only [G, mul_zero] using hnorm.1)
    rw [coeff_scale hG.1.1 hc.le, hpow, hnorm.2] at hm
    simpa only [neg_one_mul, neg_neg, Complex.ofReal_re] using hm
  have ha : Admissible f := by
    rcases Published.strict_or_zero hn hf with h|h
    · exact h
    · rw [h, Complex.zero_re] at hle
      exact False.elim ((hp.trans_le (hG.2 g hg.1)).not_ge hle)
  let v := fun z => f (c * z)
  have hv : coeff n v = -coeff n f := by
    rw [show v = (fun z => f (c * z)) from rfl, coeff_scale ha.1 hc.le, hpow, neg_one_mul]
  have hnv : ‖coeff n v‖ = ‖coeff n f‖ := by rw [hv, norm_neg]
  have hev : IsExtremal n v := by
    refine ⟨rotate f ha, fun w hw => ?_⟩
    rw [hnv]
    exact (hG.2 w hw).trans (hle.trans (Complex.re_le_norm _))
  have hreal : (coeff n f).re = ‖coeff n f‖ :=
    (Complex.re_le_norm _).antisymm ((hG.2 f ha).trans hle)
  have hnormv : Normalized n v := by
    refine ⟨by simpa only [v, mul_zero] using h0, ?_⟩
    have him : (coeff n f).im = 0 := Complex.abs_re_eq_norm.mp (by rw [hreal, abs_norm])
    rw [hnv, hv]
    congr 1
    apply Complex.ext <;> simp [him, hreal]
  obtain ⟨k, hk, hkn, ⟨a⟩⟩ := represents_maxima hn hj _ hev hnormv
  refine ⟨k, hk, hkn, fun i => a.node i * c⁻¹, a.mass,
    fun i => by simp [a.unit i, hc], a.positive, ?_⟩
  intro z hz
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  have hval := a.repr (c⁻¹ * z) (mul_mem_disk hi.le hz)
  have hcn : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  unfold v at hval
  rw [mul_inv_cancel_left₀ hcn] at hval
  rw [hval, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, add_comm _ (1 : ℂ), ← neg_sub (1 : ℂ), div_neg, mul_neg]
end Krzyz.Jet
end

-- === MOD 53: Krzyz.Curvature ===
noncomputable section
namespace Krzyz.Phase
open Complex Filter Topology
open scoped ComplexConjugate
variable {n N : ℕ} {f : ℂ → ℂ}
public def realSlope (a : Atoms N f) (n : ℕ) (x : ℝ) : ℝ :=
  (slope a n (lift n x)).re
lemma RegularAt.eventually {a : Atoms N f} {z : ℂ} (hz : RegularAt a n z) :
    ∀ᶠ w in 𝓝 z, RegularAt a n w :=
  eventually_all.mpr fun j =>
    ((lift_deriv n z).const_mul (a.node j)).continuousAt.eventually_ne (hz j)
private def cotTerm (n : ℕ) (v z : ℂ) : ℂ := I * term n v z
private def unitTerm (n : ℕ) (v z : ℂ) : ℂ := (1 + cotTerm n v z ^ 2) / 2
private lemma conj_cotTerm {v : ℂ} (hv : ‖v‖ = 1) (n : ℕ) (x : ℝ) :
    conj (cotTerm n v x) = cotTerm n v x := by
  simp only [cotTerm, map_mul, Complex.conj_I, conj_term hv, conj_ofReal, neg_mul_neg]
private lemma unitTerm_eq {v z : ℂ} (h : v * lift n z ≠ 1) :
    unitTerm n v z = -2 * (v * lift n z) / (1 - v * lift n z) ^ 2 := by
  have he := sub_ne_zero.mpr h.symm
  unfold unitTerm cotTerm term herglotz
  rw [mul_pow, I_sq]
  field_simp
  ring
private lemma cotTerm_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (cotTerm n v) (unitTerm n v z / n) z := by
  rw [unitTerm_eq h]
  refine (((term_deriv h).const_mul I).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  symm
  calc
    _ = (I * I) * (2 * (v * lift n z)) / (1 - v * lift n z) ^ 2 / n := by
      rw [I_mul_I]
      ring
    _ = _ := by ring
private lemma unitTerm_deriv {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (unitTerm n v) (cotTerm n v z * unitTerm n v z / n) z := by
  refine (((((cotTerm_deriv h).fun_pow 2).const_add 1).div_const 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring
private lemma unitTerm_deriv2 {v z : ℂ} (h : v * lift n z ≠ 1) :
    HasDerivAt (fun w => cotTerm n v w * unitTerm n v w / n)
      (unitTerm n v z * (unitTerm n v z + cotTerm n v z ^ 2) / (n : ℂ) ^ 2) z := by
  refine (((cotTerm_deriv h).fun_mul (unitTerm_deriv h)).div_const (n : ℂ)).congr_deriv ?_
  ring
variable (a : Atoms N f)
private def firstSum (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j, (a.mass j : ℂ) * (cotTerm n (a.node j) z * unitTerm n (a.node j) z / n)
private def secondSum (a : Atoms N f) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ j, (a.mass j : ℂ) * (unitTerm n (a.node j) z *
    (unitTerm n (a.node j) z + cotTerm n (a.node j) z ^ 2) / (n : ℂ) ^ 2)
private lemma slope_eq_sum {z : ℂ} (hz : RegularAt a n z) :
    slope a n (lift n z) =
      (∑ j, (a.mass j : ℂ) * unitTerm n (a.node j) z) - n := by
  unfold slope
  simp only [unitTerm_eq (hz _)]
private lemma slope_deriv {z : ℂ} (hz : RegularAt a n z) :
    HasDerivAt (fun w => slope a n (lift n w)) (firstSum a n z) z := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (unitTerm_deriv (hz j)).const_mul (a.mass j : ℂ))
  exact (hd.sub_const (n : ℂ)).congr_of_eventuallyEq (hz.eventually.mono fun _ hw =>
    slope_eq_sum a hw)
private lemma firstSum_deriv {z : ℂ} (hz : RegularAt a n z) :
    HasDerivAt (firstSum a n) (secondSum a n z) z :=
  HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (unitTerm_deriv2 (hz j)).const_mul (a.mass j : ℂ))
private lemma secondSum_re_pos (hn : 1 ≤ n) (hN : 1 ≤ N) (x : ℝ) :
    0 < (secondSum a n x).re := by
  unfold secondSum
  rw [Complex.re_sum]
  refine Finset.sum_pos ?_ ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  intro j _
  have hc := Complex.conj_eq_iff_re.mp (conj_cotTerm (a.unit j) n x)
  let c := (cotTerm n (a.node j) x).re
  let u := (1 + c ^ 2) / 2
  have hu : (u : ℂ) = unitTerm n (a.node j) x := by
    dsimp [u, c, unitTerm]
    push_cast
    rw [hc]
  have he : (a.mass j : ℂ) * (unitTerm n (a.node j) x *
      (unitTerm n (a.node j) x + cotTerm n (a.node j) x ^ 2) / (n : ℂ) ^ 2) =
      ((a.mass j * (u * (u + c ^ 2) / (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    push_cast
    rw [hu, show (c : ℂ) = cotTerm n (a.node j) x from hc]
  rw [he, Complex.ofReal_re]
  have hm := a.positive j
  have hu' : 0 < u := by dsimp [u]; positivity
  positivity
theorem analytic_slope_lift {z : ℂ} (hz : RegularAt a n z) :
    AnalyticAt ℂ (fun w => slope a n (lift n w)) z :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr <|
    hz.eventually.mono fun _ hw => (slope_deriv a hw).differentiableAt
private lemma slope_deriv2 {x : ℂ} (hx : RegularAt a n x) :
    iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x = secondSum a n x := by
  have he : deriv (fun z : ℂ => slope a n (lift n z)) =ᶠ[𝓝 x] firstSum a n :=
    hx.eventually.mono fun _ hz => (slope_deriv a hz).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
    he.deriv_eq, (firstSum_deriv a hx).deriv]
section RealAxis
variable {x : ℝ}
theorem ofReal_realSlope (hx : RegularAt a n x) :
    (realSlope a n x : ℂ) = slope a n (lift n x) := by
  unfold realSlope
  apply Complex.conj_eq_iff_re.mp
  rw [slope_eq_sum a hx]
  simp only [unitTerm, map_sub, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]
theorem hasDerivAt_realSlope (hx : RegularAt a n x) :
    HasDerivAt (realSlope a n) (deriv (fun z : ℂ => slope a n (lift n z)) x).re x :=
  (slope_deriv a hx).differentiableAt.hasDerivAt.real_of_complex
lemma deriv_realSlope_eq_re (hx : RegularAt a n x) :
    deriv (realSlope a n) x = (deriv (fun z : ℂ => slope a n (lift n z)) x).re :=
  (hasDerivAt_realSlope a hx).deriv
theorem ofReal_deriv_realSlope (hx : RegularAt a n x) :
    Complex.ofReal (deriv (realSlope a n) x) = deriv (fun z : ℂ => slope a n (lift n z)) x := by
  rw [deriv_realSlope_eq_re a hx, (slope_deriv a hx).deriv]
  apply Complex.conj_eq_iff_re.mp
  simp only [firstSum, unitTerm, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]
theorem hasDerivAt_deriv_realSlope (hx : RegularAt a n x) :
    HasDerivAt (deriv (realSlope a n))
      (iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x).re x := by
  rw [slope_deriv2 a hx]
  apply (firstSum_deriv a hx).real_of_complex.congr_of_eventuallyEq
  have hr : ∀ᶠ y : ℝ in 𝓝 x, RegularAt a n y :=
    Complex.continuous_ofReal.continuousAt.eventually hx.eventually
  filter_upwards [hr] with y hy
  rw [deriv_realSlope_eq_re a hy, (slope_deriv a hy).deriv]
theorem ofReal_deriv2_realSlope (hx : RegularAt a n x) :
    Complex.ofReal (deriv (deriv (realSlope a n)) x) =
      iteratedDeriv 2 (fun z : ℂ => slope a n (lift n z)) x := by
  rw [(hasDerivAt_deriv_realSlope a hx).deriv, slope_deriv2 a hx]
  apply Complex.conj_eq_iff_re.mp
  simp only [secondSum, unitTerm, map_sum, map_mul, map_div₀, map_add, map_one, map_pow,
    map_ofNat, map_natCast, Complex.conj_ofReal, conj_cotTerm (a.unit _)]
theorem realSlope_deriv2_pos (hn : 1 ≤ n) (hN : 1 ≤ N) (hx : RegularAt a n x) :
    0 < deriv (deriv (realSlope a n)) x := by
  rw [(hasDerivAt_deriv_realSlope a hx).deriv, slope_deriv2 a hx]
  exact secondSum_re_pos a hn hN x
theorem iteratedDeriv_two_realSlope_pos (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) : 0 < iteratedDeriv 2 (realSlope a n) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
  exact realSlope_deriv2_pos a hn hN hx
theorem strictConvexOn_realSlope (hn : 1 ≤ n) (hN : 1 ≤ N)
    {D : Set ℝ} (hD : Convex ℝ D) (hreg : ∀ y ∈ D, RegularAt a n y) :
    StrictConvexOn ℝ D (realSlope a n) := by
  apply strictConvexOn_of_deriv2_pos' hD
  · exact fun y hy => (hasDerivAt_realSlope a (hreg y hy)).continuousAt.continuousWithinAt
  · intro y hy
    exact realSlope_deriv2_pos a hn hN (hreg y hy)
end RealAxis
section Contact
private lemma iteratedDeriv_Q_succ {z : ℂ} (hn : 1 ≤ n) (hz : RegularAt a n z) (k : ℕ) :
    iteratedDeriv (k + 1) (Q a n) z =
      -iteratedDeriv k (fun w : ℂ => slope a n (lift n w)) z / n := by
  have he : deriv (Q a n) =ᶠ[𝓝 z] fun w => -slope a n (lift n w) / n :=
    hz.eventually.mono fun _ hw => (hasDerivAt_Q a hn hw).deriv
  rw [iteratedDeriv_succ', he.iteratedDeriv_eq k, iteratedDeriv_div_const, iteratedDeriv_fun_neg]
variable {x : ℝ}
theorem deriv_Q_eq_realSlope (hn : 1 ≤ n) (hx : RegularAt a n x) :
    deriv (Q a n) x = -(realSlope a n x : ℂ) / n := by
  rw [ofReal_realSlope a hx]
  exact (hasDerivAt_Q a hn hx).deriv
theorem iteratedDeriv_two_Q_eq (hn : 1 ≤ n) (hx : RegularAt a n x) :
    iteratedDeriv 2 (Q a n) x = -(Complex.ofReal (deriv (realSlope a n) x)) / n := by
  rw [iteratedDeriv_Q_succ a hn hx 1, iteratedDeriv_one, ofReal_deriv_realSlope a hx]
theorem iteratedDeriv_three_Q_eq (hn : 1 ≤ n) (hx : RegularAt a n x) :
    iteratedDeriv 3 (Q a n) x = -(Complex.ofReal (deriv (deriv (realSlope a n)) x)) / n := by
  rw [iteratedDeriv_Q_succ a hn hx 2, ofReal_deriv2_realSlope a hx]
theorem iteratedDeriv_three_Q_ne_zero (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) : iteratedDeriv 3 (Q a n) x ≠ 0 := by
  rw [iteratedDeriv_three_Q_eq a hn hx]
  exact div_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
    (realSlope_deriv2_pos a hn hN hx).ne')) (by exact_mod_cast Nat.ne_of_gt hn)
theorem analyticOrderAt_slope_lift_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x =
      if deriv (realSlope a n) x = 0 then 2 else 1 := by
  have ha := analytic_slope_lift a hx
  have hz : slope a n (lift n x) = 0 := by rw [← ofReal_realSlope a hx, hzero, ofReal_zero]
  split_ifs with hd
  · have he : deriv (fun z : ℂ => slope a n (lift n z)) x = 0 := by
      rw [← ofReal_deriv_realSlope a hx, hd, ofReal_zero]
    have he' : deriv (deriv (fun z : ℂ => slope a n (lift n z))) x ≠ 0 := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ', ← ofReal_deriv2_realSlope a hx]
      exact Complex.ofReal_ne_zero.mpr (realSlope_deriv2_pos a hn hN hx).ne'
    have ho := ha.deriv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero he he'
    simpa [hz, ho, one_add_one_eq_two] using ha.analyticOrderAt_deriv_add_one.symm
  · exact ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
      (by rw [← ofReal_deriv_realSlope a hx]; exact Complex.ofReal_ne_zero.mpr hd)
lemma analyticOrderAt_slope_lift_le_two (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x ≤ 2 := by
  rw [analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split <;> norm_num
lemma two_le_analyticOrderAt_slope_lift_iff (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    2 ≤ analyticOrderAt (fun z : ℂ => slope a n (lift n z)) x ↔
      deriv (realSlope a n) x = 0 := by
  rw [analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split_ifs with hd <;> norm_num [hd]
theorem analyticOrderAt_slope_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (slope a n) (lift n x) =
      if deriv (realSlope a n) x = 0 then 2 else 1 := by
  have hd : deriv (lift n) x ≠ 0 := by
    rw [(lift_deriv n x).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero Complex.I_ne_zero (by exact_mod_cast Nat.ne_of_gt hn))
  rw [← analyticOrderAt_comp_of_deriv_ne_zero (analytic_lift n x) hd]
  exact analyticOrderAt_slope_lift_at_real a hn hN hx hzero
theorem analyticOrderAt_Q_sub_at_real (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hx : RegularAt a n x) (hzero : realSlope a n x = 0) :
    analyticOrderAt (fun z => Q a n z - Q a n x) x =
      if deriv (realSlope a n) x = 0 then 3 else 2 := by
  have he : deriv (Q a n) =ᶠ[𝓝 (x : ℂ)]
      (fun _ => (-1 : ℂ) / n) * (fun z => slope a n (lift n z)) := by
    filter_upwards [hx.eventually] with z hz
    rw [(hasDerivAt_Q a hn hz).deriv, Pi.mul_apply]
    ring
  have hc : AnalyticAt ℂ (fun _ : ℂ => (-1 : ℂ) / n) x := analyticAt_const
  have hne : (-1 : ℂ) / n ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr one_ne_zero) (by exact_mod_cast Nat.ne_of_gt hn)
  rw [← (analytic_Q a hx).analyticOrderAt_deriv_add_one, analyticOrderAt_congr he,
    analyticOrderAt_mul hc (analytic_slope_lift a hx), hc.analyticOrderAt_eq_zero.mpr hne,
    zero_add, analyticOrderAt_slope_lift_at_real a hn hN hx hzero]
  split <;> norm_num
end Contact
end Krzyz.Phase
end

-- === MOD 54: Krzyz.ConvexZeros ===
section
namespace Krzyz.Phase
open Set
private lemma strictConvex_ordered_zeros {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y z : ℝ}
    (hx : x ∈ Ioo a b) (hz : z ∈ Ioo a b) (hxy : x < y) (hyz : y < z)
    (hfx : f x = 0) (hfy : f y = 0) (hfz : f z = 0) : False := by
  have hs := hf.slope_strict_mono_adjacent hx hz hxy hyz
  have hs' : (f y - f x) / (y - x) < (f z - f y) / (z - y) := by
    simpa [slope_def_field] using hs
  rw [hfx, hfy, hfz] at hs'
  norm_num at hs'
theorem strictConvex_zeros {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y z : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hz : z ∈ Ioo a b)
    (hfx : f x = 0) (hfy : f y = 0) (hfz : f z = 0) :
    x = y ∨ x = z ∨ y = z := by
  by_contra h
  have hxyne : x ≠ y := by
    intro heq
    exact h (Or.inl heq)
  have hxzne : x ≠ z := by
    intro heq
    exact h (Or.inr (Or.inl heq))
  have hyzne : y ≠ z := by
    intro heq
    exact h (Or.inr (Or.inr heq))
  rcases lt_or_gt_of_ne hxyne with hxy | hyx
  · rcases lt_or_gt_of_ne hyzne with hyz | hzy
    · exact strictConvex_ordered_zeros hf hx hz hxy hyz hfx hfy hfz
    · rcases lt_or_gt_of_ne hxzne with hxz | hzx
      · exact strictConvex_ordered_zeros hf hx hy hxz hzy hfx hfz hfy
      · exact strictConvex_ordered_zeros hf hz hy hzx hxy hfz hfx hfy
  · rcases lt_or_gt_of_ne hxzne with hxz | hzx
    · exact strictConvex_ordered_zeros hf hy hz hyx hxz hfy hfx hfz
    · rcases lt_or_gt_of_ne hyzne with hyz | hzy
      · exact strictConvex_ordered_zeros hf hy hx hyz hzx hfy hfz hfx
      · exact strictConvex_ordered_zeros hf hz hx hzy hyx hfz hfy hfx
theorem strictConvex_stationary_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b)
    (hfx : f x = 0) (hfy : f y = 0) (hstationary : HasDerivAt f 0 x) :
    x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · have hs := hf.lt_slope_of_hasDerivAt hx hy hxy hstationary
    have hzero : _root_.slope f x y = 0 := by simp [slope_def_field, hfx, hfy]
    simp [hzero] at hs
  · exact hxy
  · have hs := hf.slope_lt_of_hasDerivAt hy hx hyx hstationary
    have hzero : _root_.slope f y x = 0 := by simp [slope_def_field, hfx, hfy]
    simp [hzero] at hs
theorem strictConvex_deriv_boundary {a b : ℝ} {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Ioo a b) f) {x y : ℝ}
    (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y)
    (hfx : f x = 0) (hfy : f y = 0)
    (hdx : DifferentiableAt ℝ f x) (hdy : DifferentiableAt ℝ f y) :
    deriv f x < 0 ∧ 0 < deriv f y := by
  have hleft := hf.deriv_lt_slope hx hy hxy hdx
  have hright := hf.slope_lt_deriv hx hy hxy hdy
  have hzero : _root_.slope f x y = 0 := by simp [slope_def_field, hfx, hfy]
  constructor
  · rw [hzero] at hleft
    exact hleft
  · rw [hzero] at hright
    exact hright
end Krzyz.Phase
end

-- === MOD 55: Krzyz.Numerator ===
noncomputable section
namespace Krzyz.Phase
open Polynomial
open scoped Topology
variable {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f)
public def denominator (s : Finset (Fin N)) : Polynomial ℂ :=
  ∏ j ∈ s, (1 - C (a.node j) * X) ^ 2
public def numerator (n : ℕ) : Polynomial ℂ :=
  (∑ j, C ((a.mass j : ℂ) * (-2 * a.node j)) * X *
    denominator a (Finset.univ.erase j)) - C (n : ℂ) * denominator a Finset.univ
lemma denominator_eval (s : Finset (Fin N)) (w : ℂ) :
    (denominator a s).eval w = ∏ j ∈ s, (1 - a.node j * w) ^ 2 := by
  simp [denominator, eval_prod]
lemma denominator_natDegree (s : Finset (Fin N)) :
    (denominator a s).natDegree = 2 * s.card := by
  have h (j : Fin N) : (1 - C (a.node j) * X).natDegree = 1 := by
    have hj : a.node j ≠ 0 := norm_pos_iff.mp (by rw [a.unit j]; exact zero_lt_one)
    have hX := natDegree_C_mul_X _ hj
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_one, hX]; decide), hX]
  unfold denominator
  rw [natDegree_prod]
  · simp only [natDegree_pow, h, mul_one, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_comm _ _
  · intro j _
    exact pow_ne_zero _ (ne_zero_of_natDegree_gt (n := 0) (by rw [h]; decide))
lemma numerator_eval (n : ℕ) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    (numerator a n).eval w = slope a n w * ∏ j, (1 - a.node j * w) ^ 2 := by
  simp only [numerator, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X,
    denominator_eval, slope, sub_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_prod_erase _ (fun i => (1 - a.node i * w) ^ 2) (Finset.mem_univ j)]
  have hij := sub_ne_zero.mpr (hw j).symm
  field_simp
lemma numerator_eval_zero (n : ℕ) :
    (numerator a n).eval 0 = -(n : ℂ) := by
  rw [numerator_eval a n (by simp)]
  simp [slope]
theorem numerator_ne_zero (hn : 1 ≤ n) : numerator a n ≠ 0 := by
  intro he
  have h := numerator_eval_zero a n
  simp [he] at h
  omega
theorem numerator_natDegree (hn : 1 ≤ n) :
    (numerator a n).natDegree = 2 * N := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  by_cases hN : N = 0
  · subst N
    simp [numerator, denominator]
  have hd : (C (n : ℂ) * denominator a Finset.univ).natDegree = 2 * N := by
    rw [natDegree_C_mul hn', denominator_natDegree, Finset.card_univ, Fintype.card_fin]
  unfold numerator
  rw [natDegree_sub_eq_right_of_natDegree_lt, hd]
  rw [hd]
  apply lt_of_le_of_lt (b := 2 * N - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [denominator_natDegree, Finset.card_erase_of_mem hi, Finset.card_univ,
    Fintype.card_fin]
  refine (Nat.add_le_add_right natDegree_mul_le _).trans ?_
  rw [natDegree_C, natDegree_X]
  omega
theorem numerator_card_roots (hn : 1 ≤ n) : (numerator a n).roots.card = 2 * N := by
  rw [IsAlgClosed.card_roots_eq_natDegree, numerator_natDegree a hn]
theorem numerator_eval_ne_zero_of_pole (n : ℕ) {w : ℂ} {i : Fin N} (hi : a.node i * w = 1) :
    (numerator a n).eval w ≠ 0 := by
  have hw : w ≠ 0 := right_ne_zero_of_mul_eq_one hi
  have hv (s : Finset (Fin N)) (his : i ∈ s) : (denominator a s).eval w = 0 := by
    rw [denominator_eval]
    exact Finset.prod_eq_zero his (by simp [hi])
  have he : (denominator a (Finset.univ.erase i)).eval w ≠ 0 := by
    rw [denominator_eval, Finset.prod_ne_zero_iff]
    intro j hj
    apply pow_ne_zero
    exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hj).1
      (a.distinct (mul_right_cancel₀ hw (h.symm.trans hi.symm)))
  simp only [numerator, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_X,
    hv _ (Finset.mem_univ i), mul_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · have hm : (a.mass i : ℂ) ≠ 0 := by exact_mod_cast (a.positive i).ne'
    rw [mul_assoc _ _ w, mul_assoc _ _ w, hi]
    exact mul_ne_zero (mul_ne_zero hm (by norm_num)) he
  · intro j _ hji
    rw [hv _ (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩), mul_zero]
  · simp
theorem numerator_root_regular {w : ℂ} (hw : w ∈ (numerator a n).roots) :
    ∀ j, a.node j * w ≠ 1 := by
  have hz : (numerator a n).eval w = 0 := isRoot_of_mem_roots hw
  exact fun _ h => numerator_eval_ne_zero_of_pole a n h hz
theorem mem_numerator_roots_iff (hn : 1 ≤ n) {w : ℂ} :
    w ∈ (numerator a n).roots ↔ (∀ j, a.node j * w ≠ 1) ∧ slope a n w = 0 := by
  constructor
  · intro h
    have hw := numerator_root_regular a h
    have he : (numerator a n).eval w = 0 := isRoot_of_mem_roots h
    rw [numerator_eval a n hw] at he
    exact ⟨hw, (mul_eq_zero.mp he).resolve_right (Finset.prod_ne_zero_iff.mpr
      (fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hw i).symm)))⟩
  · rintro ⟨hw, hs⟩
    rw [mem_roots (numerator_ne_zero a hn), IsRoot.def, numerator_eval a n hw, hs, zero_mul]
private lemma polynomial_order (p : Polynomial ℂ) (hp : p ≠ 0) (w : ℂ) :
    analyticOrderAt (fun v => p.eval v) w = ↑(p.rootMultiplicity w) := by
  obtain ⟨q, hq, hnd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp w
  apply (p.differentiable.analyticAt w).analyticOrderAt_eq_natCast.mpr
  refine ⟨fun v => q.eval v, q.differentiable.analyticAt w,
    fun he => hnd (dvd_iff_isRoot.mpr he), .of_forall ?_⟩
  intro v
  calc
    _ = ((X - C w) ^ p.rootMultiplicity w * q).eval v := congrArg (eval v) hq
    _ = _ := by simp [smul_eq_mul]
lemma analytic_slope (n : ℕ) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    AnalyticAt ℂ (slope a n) w := by
  unfold slope
  refine (Finset.analyticAt_fun_sum _ ?_).sub analyticAt_const
  intro j _
  have h : AnalyticAt ℂ (fun v => a.node j * v) w := analyticAt_const.mul analyticAt_id
  exact analyticAt_const.mul ((analyticAt_const.mul h).div ((analyticAt_const.sub h).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr (hw j).symm)))
theorem analyticOrderAt_slope (hn : 1 ≤ n) {w : ℂ} (hw : ∀ j, a.node j * w ≠ 1) :
    analyticOrderAt (slope a n) w = ↑((numerator a n).rootMultiplicity w) := by
  have hd := (denominator a Finset.univ).differentiable.analyticAt w
  have hne : (denominator a Finset.univ).eval w ≠ 0 := by
    rw [denominator_eval, Finset.prod_ne_zero_iff]
    exact fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (hw i).symm)
  have he : (fun v => (numerator a n).eval v) =ᶠ[𝓝 w]
      slope a n * (fun v => (denominator a Finset.univ).eval v) := by
    have hreg : ∀ᶠ v in 𝓝 w, ∀ j, a.node j * v ≠ 1 :=
      Filter.eventually_all.mpr fun j =>
        (continuousAt_const.mul continuousAt_id).eventually_ne (hw j)
    filter_upwards [hreg] with v hv
    rw [Pi.mul_apply, numerator_eval a n hv, denominator_eval]
  rw [← polynomial_order _ (numerator_ne_zero a hn), analyticOrderAt_congr he,
    analyticOrderAt_mul (analytic_slope a n hw) hd,
    hd.analyticOrderAt_eq_zero.mpr hne, add_zero]
theorem analyticOrderAt_slope_lift (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (fun v => slope a n (lift n v)) z =
      ↑((numerator a n).rootMultiplicity (lift n z)) := by
  have hd : deriv (lift n) z ≠ 0 := by
    rw [(lift_deriv n z).deriv]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (div_ne_zero Complex.I_ne_zero (by exact_mod_cast Nat.ne_of_gt hn))
  exact (analyticOrderAt_comp_of_deriv_ne_zero (f := slope a n)
    (analytic_lift n z) hd).trans (analyticOrderAt_slope a hn hz)
theorem analyticOrderAt_deriv_Q (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (deriv (Q a n)) z =
      ↑((numerator a n).rootMultiplicity (lift n z)) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have he : deriv (Q a n) =ᶠ[𝓝 z]
      (slope a n ∘ lift n) * (fun _ => -(n : ℂ)⁻¹) := by
    have hreg : ∀ᶠ v in 𝓝 z, RegularAt a n v :=
      Filter.eventually_all.mpr fun j =>
        (continuousAt_const.mul (analytic_lift n z).continuousAt).eventually_ne (hz j)
    filter_upwards [hreg] with v hv
    rw [(hasDerivAt_Q a hn hv).deriv, Pi.mul_apply, Function.comp_apply, div_eq_mul_inv,
      neg_mul, mul_neg]
  have hc : AnalyticAt ℂ (fun _ : ℂ => -(n : ℂ)⁻¹) z := analyticAt_const
  rw [analyticOrderAt_congr he,
    analyticOrderAt_mul ((analytic_slope a n hz).comp (analytic_lift n z)) hc,
    hc.analyticOrderAt_eq_zero.mpr (neg_ne_zero.mpr (inv_ne_zero hn')), add_zero]
  exact analyticOrderAt_slope_lift a hn hz
theorem analyticOrderAt_Q_sub (hn : 1 ≤ n) {z : ℂ} (hz : RegularAt a n z) :
    analyticOrderAt (fun v => Q a n v - Q a n z) z =
      ↑((numerator a n).rootMultiplicity (lift n z) + 1 : ℕ) := by
  rw [← (analytic_Q a hz).analyticOrderAt_deriv_add_one, analyticOrderAt_deriv_Q a hn hz,
    Nat.cast_add, Nat.cast_one]
public def _milestoneProp_1 : Prop := ∀ {n N : ℕ} {f : ℂ → ℂ} (a : Atoms N f) (hn : 1 ≤ n), ∑ w ∈ (numerator a n).roots.toFinset, (numerator a n).rootMultiplicity w = 2 * N
end Krzyz.Phase
end

-- === MOD 56: Krzyz.EnumRoots ===
noncomputable section
namespace Krzyz.Phase
open Polynomial
variable {k n N : ℕ} {f : ℂ → ℂ}
theorem exists_root_enumeration (p : Polynomial ℂ) (h : p.roots.card = k) :
    ∃ r : Fin k → ℂ, (∀ i, r i ∈ p.roots) ∧
      ∀ w, (Finset.univ.filter (fun i => r i = w)).card = p.rootMultiplicity w := by
  let v : List.Vector ℂ k := ⟨p.roots.toList, p.roots.length_toList.trans h⟩
  refine ⟨v.get, fun i => Multiset.mem_toList.mp (v.get_mem i), fun w => ?_⟩
  rw [Fin.card_filter_univ_eq_vector_get_eq_count]
  change p.roots.toList.count w = _
  rw [← Multiset.coe_count, Multiset.coe_toList, count_roots]
theorem exists_numerator_roots (a : Atoms N f) (hn : 1 ≤ n) :
    ∃ r : Fin (2 * N) → ℂ, (∀ i, r i ∈ (numerator a n).roots) ∧
      ∀ w, (Finset.univ.filter (fun i => r i = w)).card =
        (numerator a n).rootMultiplicity w :=
  exists_root_enumeration _ (numerator_card_roots a hn)
theorem card_root_indices_le_two {p : Polynomial ℂ} {r : Fin k → ℂ}
    (hr : ∀ i, r i ∈ p.roots)
    (hf : ∀ w, (Finset.univ.filter (fun i => r i = w)).card = p.rootMultiplicity w)
    (P : ℂ → Prop)
    (htwo : ∀ x, x ∈ p.roots → P x → p.rootMultiplicity x ≤ 2)
    (heq : ∀ x y, x ∈ p.roots → y ∈ p.roots → P x → P y → 2 ≤ p.rootMultiplicity x → x = y)
    (htrip : ∀ x y z, x ∈ p.roots → y ∈ p.roots → z ∈ p.roots →
      P x → P y → P z → x = y ∨ x = z ∨ y = z)
    (s : Finset (Fin k)) (hs : ∀ i ∈ s, P (r i)) : s.card ≤ 2 := by
  have repeated (i j : Fin k) (hi : i ∈ s) (hij : i ≠ j) (h : r i = r j) : s.card ≤ 2 := by
    have hm : 2 ≤ p.rootMultiplicity (r i) := by
      rw [← hf]
      exact Finset.one_lt_card_iff.mpr ⟨i, j, by simp, by simp [h], hij⟩
    have hsub : s ⊆ Finset.univ.filter (fun l => r l = r i) := by
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ l,
        (heq _ _ (hr i) (hr l) (hs i hi) (hs l hl) hm).symm⟩
    exact (Finset.card_le_card hsub).trans ((hf _).le.trans (htwo _ (hr i) (hs i hi)))
  by_contra! hc
  obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp hc
  rcases htrip _ _ _ (hr i) (hr j) (hr l) (hs i hi) (hs j hj) (hs l hl) with h | h | h
  · exact hc.not_ge (repeated i j hi hij h)
  · exact hc.not_ge (repeated i l hi hil h)
  · exact hc.not_ge (repeated j l hj hjl h)
end Krzyz.Phase
end

-- === MOD 57: Krzyz.GapCount ===
noncomputable section
namespace Krzyz.Phase
open Set Complex
variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {u v x y : ℝ}
public def Gap (a : Atoms N f) (n : ℕ) (u v : ℝ) : Prop :=
  u < v ∧ ¬RegularAt a n u ∧ ¬RegularAt a n v ∧
    ∀ x ∈ Ioo u v, RegularAt a n x
public def InGap (n : ℕ) (u v : ℝ) (w : ℂ) : Prop :=
  ∃ x ∈ Ioo u v, lift n x = w
lemma period_pos (hn : 1 ≤ n) : 0 < period n := by
  unfold period
  positivity
lemma real_lift_periodic (hn : 1 ≤ n) :
    Function.Periodic (fun x : ℝ => lift n x) (period n) := by
  intro x
  simpa only [Complex.ofReal_add] using lift_periodic hn (x : ℂ)
lemma exists_real_lift (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x : ℝ, lift n x = w := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  refine ⟨w.arg * n, ?_⟩
  have h : I * ((↑(w.arg * n : ℝ)) : ℂ) / n = ↑w.arg * I := by
    push_cast
    field_simp
  rw [lift, h]
  simpa only [hw, Complex.ofReal_one, one_mul] using norm_mul_exp_arg_mul_I w
lemma exists_lift_Ico (hn : 1 ≤ n) (u : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x ∈ Ico u (u + period n), lift n x = w := by
  obtain ⟨y, hy⟩ := exists_real_lift hn hw
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos hn) y u
  exact ⟨_, hk, (((real_lift_periodic hn).zsmul k).sub_eq y).trans hy⟩
lemma lift_injOn_Ico (hn : 1 ≤ n) (u : ℝ) :
    InjOn (fun x : ℝ => lift n x) (Ico u (u + period n)) := by
  have hn0 : 0 < (n : ℝ) := by positivity
  have hlen : (u + period n) / n - u / n ≤ 2 * Real.pi := by
    rw [← sub_div, add_sub_cancel_left, period, mul_div_cancel_right₀ _ hn0.ne']
  have hmem : ∀ z ∈ Ico u (u + period n), z / n ∈ Ico (u / n) ((u + period n) / n) :=
    fun z hz => ⟨div_le_div_of_nonneg_right hz.1 hn0.le, div_lt_div_of_pos_right hz.2 hn0⟩
  have hcoe (z : ℝ) : (Circle.exp (z / n) : ℂ) = lift n z := by
    rw [Circle.coe_exp, lift, ofReal_div, ofReal_natCast, div_mul_eq_mul_div, mul_comm (z : ℂ)]
  intro x hx y hy hxy
  apply (div_left_inj' hn0.ne').mp
  apply Circle.exp_injOn_Ico hlen (hmem _ hx) (hmem _ hy)
  exact Subtype.ext ((hcoe x).trans (hxy.trans (hcoe y).symm))
lemma Gap.length_le_period (hg : Gap a n u v) (hn : 1 ≤ n) :
    v - u ≤ period n := by
  by_contra! h
  have hu : u + period n ∈ Ioo u v := ⟨lt_add_of_pos_right _ (period_pos hn), by linarith⟩
  have hr := hg.2.2.2 _ hu
  rw [RegularAt, ofReal_add, lift_periodic hn] at hr
  exact hg.2.1 hr
lemma Gap.lift_injOn (hg : Gap a n u v) (hn : 1 ≤ n) :
    InjOn (fun x : ℝ => lift n x) (Ioo u v) := by
  apply (lift_injOn_Ico hn u).mono
  intro z hz
  exact ⟨hz.1.le, hz.2.trans_le (by linarith [hg.length_le_period hn])⟩
lemma not_regularAt_iff {z : ℂ} :
    ¬RegularAt a n z ↔ ∃ j, a.node j * lift n z = 1 := by
  simp only [RegularAt, not_forall, ne_eq, not_not]
theorem exists_gap (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {x : ℝ}
    (hx : RegularAt a n x) : ∃ u v : ℝ, Gap a n u v ∧ x ∈ Ioo u v := by
  have hrep (j : Fin N) : ∃ p ∈ Ico x (x + period n), a.node j * lift n p = 1 := by
    have hunit : ‖(a.node j)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨p, hp, he⟩ := exists_lift_Ico hn x hunit
    have hne : a.node j ≠ 0 := norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    exact ⟨p, hp, by rw [he, mul_inv_cancel₀ hne]⟩
  choose p hp he using hrep
  have hall (z : ℝ) (hz : z ∈ Ico x (x + period n))
      (hs : ¬RegularAt a n z) : ∃ j, z = p j := by
    obtain ⟨j, hj⟩ := not_regularAt_iff.mp hs
    exact ⟨j, lift_injOn_Ico hn x hz (hp j)
      ((inv_eq_of_mul_eq_one_right hj).symm.trans (inv_eq_of_mul_eq_one_right (he j)))⟩
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨l, -, hmax⟩ := Finset.univ.exists_max_image p hne
  obtain ⟨r, -, hmin⟩ := Finset.univ.exists_min_image p hne
  have hleft : p l - period n < x := sub_lt_iff_lt_add.mpr (hp l).2
  have hright : x < p r := lt_of_le_of_ne (hp r).1 (fun e => hx r (e.symm ▸ he r))
  refine ⟨p l - period n, p r, ⟨hleft.trans hright, ?_, ?_, ?_⟩, hleft, hright⟩
  · apply not_regularAt_iff.mpr
    refine ⟨l, ?_⟩
    have ht : lift n ↑(p l - period n) = lift n ↑(p l) := (real_lift_periodic hn).sub_eq (p l)
    rw [ht, he]
  · exact fun hr => hr r (he r)
  · rintro z ⟨hzl, hzr⟩
    by_contra hs
    rcases lt_or_ge z x with hz | hz
    · have hm : z + period n ∈ Ico x (x + period n) :=
        ⟨(hp l).1.trans (sub_lt_iff_lt_add.mp hzl).le, add_lt_add_left hz _⟩
      have hs' : ¬RegularAt a n ↑(z + period n) := by
        rwa [RegularAt, ofReal_add, lift_periodic hn]
      obtain ⟨j, hj⟩ := hall _ hm hs'
      exact (sub_lt_iff_lt_add.mp hzl).not_ge (hj ▸ hmax j (Finset.mem_univ j))
    · obtain ⟨j, hj⟩ := hall z ⟨hz, hzr.trans (hp r).2⟩ hs
      exact hzr.not_ge (hj ▸ hmin j (Finset.mem_univ j))
private lemma lift_translate {u' : ℝ} (he : lift n u = lift n u') (d : ℝ) :
    lift n ↑(u + d) = lift n ↑(u' + d) := by
  unfold lift at *
  simp only [ofReal_add, mul_add, add_div, Complex.exp_add, he]
lemma Gap.length_eq_of_lift_eq {u' v' : ℝ} (hg : Gap a n u v) (hg' : Gap a n u' v')
    (he : lift n u = lift n u') : v - u = v' - u' := by
  rcases lt_trichotomy (v - u) (v' - u') with h | h | h
  · have hs := hg'.2.2.2 (u' + (v - u)) ⟨by linarith [hg.1], by linarith⟩
    rw [RegularAt, ← lift_translate he, add_sub_cancel] at hs
    exact False.elim (hg.2.2.1 hs)
  · exact h
  · have hs := hg.2.2.2 (u + (v' - u')) ⟨by linarith [hg'.1], by linarith⟩
    rw [RegularAt, lift_translate he, add_sub_cancel] at hs
    exact False.elim (hg'.2.2.1 hs)
lemma Gap.inGap_of_lift_eq {u' v' : ℝ} {w : ℂ} (hg : Gap a n u v) (hg' : Gap a n u' v')
    (he : lift n u = lift n u') (hw : InGap n u v w) : InGap n u' v' w := by
  obtain ⟨x, ⟨hxl, hxr⟩, rfl⟩ := hw
  have hlength := hg.length_eq_of_lift_eq hg' he
  refine ⟨u' + (x - u), ⟨by linarith, by linarith⟩, ?_⟩
  rw [← lift_translate he, add_sub_cancel]
private lemma cover_card_eq (s : Fin N → Finset (Fin (2 * N)))
    (hcover : ∀ i, ∃ j, i ∈ s j) (hbound : ∀ j, (s j).card ≤ 2) (j : Fin N) :
    (s j).card = 2 := by
  have hsub : Finset.univ ⊆ Finset.univ.biUnion s := by
    intro i _
    obtain ⟨k, hk⟩ := hcover i
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩
  have hle (k : Fin N) (_ : k ∈ Finset.univ) : (s k).card ≤ 2 := hbound k
  have heq : ∑ k, (s k).card = ∑ _k : Fin N, (2 : ℕ) := by
    apply le_antisymm (Finset.sum_le_sum hle)
    calc
      _ = (Finset.univ : Finset (Fin (2 * N))).card := by simp [Nat.mul_comm]
      _ ≤ (Finset.univ.biUnion s).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
  exact (Finset.sum_eq_sum_iff_of_le hle).mp heq j (Finset.mem_univ _)
theorem Gap.exists_pair (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (r : Fin (2 * N) → ℂ) (hunit : ∀ i, ‖r i‖ = 1)
    (havoid : ∀ i j, a.node j * r i ≠ 1)
    (hbound : ∀ u v, Gap a n u v → ∀ s : Finset (Fin (2 * N)),
      (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2) :
    ∃ i k, i ≠ k ∧ InGap n u v (r i) ∧ InGap n u v (r k) := by
  classical
  let s (j : Fin N) := Finset.univ.filter (fun i =>
    ∃ l b : ℝ, Gap a n l b ∧ a.node j * lift n l = 1 ∧ InGap n l b (r i))
  have hcover (i : Fin (2 * N)) : ∃ j, i ∈ s j := by
    obtain ⟨x, hx⟩ := exists_real_lift hn (hunit i)
    have hr : RegularAt a n x := by rw [RegularAt, hx]; exact havoid i
    obtain ⟨l, b, hgap, hm⟩ := exists_gap a hn hN hr
    obtain ⟨j, hj⟩ := not_regularAt_iff.mp hgap.2.1
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, b, hgap, hj, x, hm, hx⟩⟩
  have hall (j : Fin N) (l b : ℝ) (hgap : Gap a n l b) (hj : a.node j * lift n l = 1) :
      ∀ i ∈ s j, InGap n l b (r i) := by
    intro i hi
    obtain ⟨l', b', hgap', hj', hi'⟩ := (Finset.mem_filter.mp hi).2
    exact hgap'.inGap_of_lift_eq hgap
      ((inv_eq_of_mul_eq_one_right hj').symm.trans (inv_eq_of_mul_eq_one_right hj)) hi'
  have hle (j : Fin N) : (s j).card ≤ 2 := by
    by_cases h : s j = ∅
    · simp [h]
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨l, b, hgap, hj, -⟩ := (Finset.mem_filter.mp hi).2
    exact hbound l b hgap (s j) (hall j l b hgap hj)
  obtain ⟨j, hj⟩ := not_regularAt_iff.mp hg.2.1
  obtain ⟨i, k, hik, hs⟩ := Finset.card_eq_two.mp (cover_card_eq s hcover hle j)
  exact ⟨i, k, hik, hall j u v hg hj i (by simp [hs]), hall j u v hg hj k (by simp [hs])⟩
theorem Gap.exists_root (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (r : Fin (2 * N) → ℂ) (hunit : ∀ i, ‖r i‖ = 1)
    (havoid : ∀ i j, a.node j * r i ≠ 1)
    (hbound : ∀ u v, Gap a n u v → ∀ s : Finset (Fin (2 * N)),
      (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2) :
    ∃ i, InGap n u v (r i) := by
  obtain ⟨i, -, -, hi, -⟩ := hg.exists_pair hn hN r hunit havoid hbound
  exact ⟨i, hi⟩
end Krzyz.Phase
end

-- === MOD 58: Krzyz.GapRoots ===
noncomputable section
open Set Complex
namespace Krzyz.Phase
variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {u v : ℝ}
lemma realSlope_of_root (hn : 1 ≤ n) {x : ℝ}
    (hz : lift n x ∈ (numerator a n).roots) : realSlope a n x = 0 := by
  rw [realSlope, ((mem_numerator_roots_iff a hn).mp hz).2, zero_re]
theorem Gap.card_le_two (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    {r : Fin (2 * N) → ℂ} (hr : ∀ i, r i ∈ (numerator a n).roots)
    (hf : ∀ w, (Finset.univ.filter (fun i => r i = w)).card =
      (numerator a n).rootMultiplicity w) :
    ∀ s : Finset (Fin (2 * N)), (∀ i ∈ s, InGap n u v (r i)) → s.card ≤ 2 := by
  have hreg := hg.2.2.2
  have hc := strictConvexOn_realSlope a hn hN (convex_Ioo u v) hreg
  apply card_root_indices_le_two hr hf (InGap n u v)
  · rintro _ h ⟨x, hx, rfl⟩
    have hle := analyticOrderAt_slope_lift_le_two a hn hN (hreg x hx) (realSlope_of_root hn h)
    rw [analyticOrderAt_slope_lift a hn (hreg x hx)] at hle
    exact_mod_cast hle
  · rintro _ _ hx' hy' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hm
    have hzx := realSlope_of_root hn hx'
    have hd : deriv (realSlope a n) x = 0 := by
      rw [← two_le_analyticOrderAt_slope_lift_iff a hn hN (hreg x hx) hzx,
        analyticOrderAt_slope_lift a hn (hreg x hx)]
      exact_mod_cast hm
    have hd' := (hasDerivAt_realSlope a (hreg x hx)).differentiableAt.hasDerivAt
    rw [hd] at hd'
    rw [strictConvex_stationary_zero hc hx hy hzx (realSlope_of_root hn hy') hd']
  · rintro _ _ _ hx' hy' hz' ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    rcases strictConvex_zeros hc hx hy hz (realSlope_of_root hn hx')
      (realSlope_of_root hn hy') (realSlope_of_root hn hz') with h|h|h <;> simp [h]
theorem Gap.exists_slope_zero (hg : Gap a n u v) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hcircle : ∀ z, slope a n z = 0 → ‖z‖ = 1) :
    ∃ x ∈ Ioo u v, realSlope a n x = 0 := by
  obtain ⟨r, hr, hf⟩ := exists_numerator_roots a hn
  have hu (i) : ‖r i‖ = 1 := hcircle _ ((mem_numerator_roots_iff a hn).mp (hr i)).2
  obtain ⟨i, x, hx, he⟩ := hg.exists_root hn hN r hu (fun i => numerator_root_regular a (hr i))
    (fun _ _ h => h.card_le_two hn hN hr hf)
  exact ⟨x, hx, realSlope_of_root hn (he.symm ▸ hr i)⟩
end Krzyz.Phase
end

-- === MOD 59: Krzyz.Arcs ===
noncomputable section
namespace Krzyz.Phase
open Set
variable {n N : ℕ} {f : ℂ → ℂ}
public structure Arc (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ) (l u r : ℝ) : Prop where
  left : l < u
  right : u < r
  pole : ¬RegularAt a n u
  zeroLeft : w l = 0
  zeroRight : w r = 0
  positive : ∀ x ∈ Ioo l r, 0 < w x
  only : ∀ x ∈ Icc l r, ¬RegularAt a n x → x = u
variable {a : Atoms N f} {w : ℝ → ℝ} {l u r x l' u' r' : ℝ}
theorem Arc.unique (h : Arc a n w l u r) (h' : Arc a n w l' u' r')
    (hx : x ∈ Ioo l r) (hx' : x ∈ Ioo l' r') : l = l' ∧ u = u' ∧ r = r' := by
  have hl : l = l' := by
    rcases lt_trichotomy l l' with hlt | he | hgt
    · exact ((h.positive _ ⟨hlt, hx'.1.trans hx.2⟩).ne' h'.zeroLeft).elim
    · exact he
    · exact ((h'.positive _ ⟨hgt, hx.1.trans hx'.2⟩).ne' h.zeroLeft).elim
  have hr : r = r' := by
    rcases lt_trichotomy r r' with hlt | he | hgt
    · exact ((h'.positive _ ⟨hx'.1.trans hx.2, hlt⟩).ne' h.zeroRight).elim
    · exact he
    · exact ((h.positive _ ⟨hx.1.trans hx'.2, hgt⟩).ne' h'.zeroRight).elim
  exact ⟨hl, h'.only _ (by rw [← hl, ← hr]; exact ⟨h.left.le, h.right.le⟩) h.pole, hr⟩
theorem Arc.unique_pole (h : Arc a n w l u r) (h' : Arc a n w l' u r') :
    l = l' ∧ r = r' := by
  obtain ⟨hl, -, hr⟩ := h.unique h' ⟨h.left, h.right⟩ ⟨h'.left, h'.right⟩
  exact ⟨hl, hr⟩
theorem Arc.translate (h : Arc a n w l u r) (hn : 1 ≤ n)
    (hwper : Function.Periodic w (period n)) (k : ℤ) :
    Arc a n w (l + k • period n) (u + k • period n) (r + k • period n) := by
  let d := k • period n
  have hp : Function.Periodic (fun z : ℝ => lift n z) d := (real_lift_periodic hn).zsmul k
  have hw : Function.Periodic w d := hwper.zsmul k
  refine ⟨(add_lt_add_iff_right d).mpr h.left, (add_lt_add_iff_right d).mpr h.right,
    ?_, (hw l).trans h.zeroLeft, (hw r).trans h.zeroRight, ?_, ?_⟩
  · have heq : lift n ↑(u + k • period n) = lift n u := hp u
    rw [RegularAt, heq]
    exact h.pole
  · rintro z ⟨h1, h2⟩
    rw [← hw.sub_eq z]
    exact h.positive _ ⟨lt_sub_iff_add_lt.mpr h1, sub_lt_iff_lt_add.mpr h2⟩
  · rintro z ⟨h1, h2⟩ hz
    apply sub_eq_iff_eq_add.mp
    apply h.only _ ⟨le_sub_iff_add_le.mpr h1, sub_le_iff_le_add.mpr h2⟩
    have heq : lift n ↑(z - k • period n) = lift n z := hp.sub_eq z
    rw [RegularAt, heq]
    exact hz
theorem exists_gap_ending_at (a : Atoms N f) (hn : 1 ≤ n) (hu : ¬RegularAt a n u) :
    ∃ l, Gap a n l u := by
  obtain ⟨j₀, -⟩ := not_regularAt_iff.mp hu
  have hrep (j : Fin N) : ∃ p ∈ Ico u (u + period n), a.node j * lift n p = 1 := by
    have hunit : ‖(a.node j)⁻¹‖ = 1 := by rw [norm_inv, a.unit, inv_one]
    obtain ⟨p, hp, he⟩ := exists_lift_Ico hn u hunit
    have hne : a.node j ≠ 0 := norm_ne_zero_iff.mp (by rw [a.unit]; exact one_ne_zero)
    exact ⟨p, hp, by rw [he, mul_inv_cancel₀ hne]⟩
  choose p hp he using hrep
  obtain ⟨j, -, hmax⟩ := Finset.univ.exists_max_image p ⟨j₀, Finset.mem_univ _⟩
  refine ⟨p j - period n, sub_lt_iff_lt_add.mpr (hp j).2, ?_, hu, ?_⟩
  · apply not_regularAt_iff.mpr
    have heq : lift n ↑(p j - period n) = lift n ↑(p j) := (real_lift_periodic hn).sub_eq (p j)
    exact ⟨j, by rw [heq, he]⟩
  · rintro y ⟨hy, hy'⟩ i hi
    have hlt := sub_lt_iff_lt_add.mp hy
    have hm : y + period n ∈ Ico u (u + period n) :=
      ⟨(hp j).1.trans hlt.le, add_lt_add_left hy' _⟩
    have heq : lift n ↑(y + period n) = lift n y := real_lift_periodic hn y
    have hpi := lift_injOn_Ico hn u hm (hp i) (heq.trans
      ((inv_eq_of_mul_eq_one_right hi).symm.trans (inv_eq_of_mul_eq_one_right (he i))))
    exact hlt.not_ge (hpi ▸ hmax i (Finset.mem_univ i))
lemma exists_zero_between_poles (a : Atoms N f) (hn : 1 ≤ n)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hu : ¬RegularAt a n u) (hr : ¬RegularAt a n r) (hur : u < r) :
    ∃ x ∈ Ioo u r, w x = 0 := by
  obtain ⟨l, hg⟩ := exists_gap_ending_at a hn hr
  have hul : u ≤ l := le_of_not_gt fun h => hu (hg.2.2.2 _ ⟨h, hur⟩)
  obtain ⟨z, hz, he⟩ := hzero _ _ hg
  exact ⟨z, ⟨hul.trans_lt hz.1, hz.2⟩, he⟩
private lemma positive_component (hn : 1 ≤ n) (hw : Continuous w)
    (hwper : Function.Periodic w (period n)) (hnn : ∀ t, 0 ≤ w t)
    (hz : ∃ t, w t = 0) (hx : 0 < w x) :
    ∃ l r, x ∈ Ioo l r ∧ w l = 0 ∧ w r = 0 ∧ ∀ z ∈ Ioo l r, 0 < w z := by
  obtain ⟨t, ht⟩ := hz
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico (period_pos hn) t x
  let b := t - k • period n
  have hb : w b = 0 := ((hwper.zsmul k).sub_eq t).trans ht
  have ha : w (b - period n) = 0 := (hwper.sub_eq b).trans hb
  have hc : IsClosed {z | w z = 0} := isClosed_eq hw continuous_const
  obtain ⟨l, ⟨⟨hal, hlx⟩, hl⟩, hlast⟩ :=
    (isCompact_Icc.inter_right hc).exists_isGreatest
      ⟨b - period n, ⟨le_rfl, (sub_lt_iff_lt_add.mpr hk.2).le⟩, ha⟩
  obtain ⟨r, ⟨⟨hxr, hrb⟩, hr⟩, hfirst⟩ :=
    (isCompact_Icc.inter_right hc).exists_isLeast ⟨b, ⟨hk.1, le_rfl⟩, hb⟩
  change w l = 0 at hl
  change w r = 0 at hr
  have hleft : l < x := lt_of_le_of_ne hlx fun e => hx.ne' (e ▸ hl)
  have hright : x < r := lt_of_le_of_ne hxr fun e => hx.ne' (e.symm ▸ hr)
  refine ⟨l, r, ⟨hleft, hright⟩, hl, hr, ?_⟩
  rintro z ⟨hlz, hzr⟩
  apply lt_of_le_of_ne (hnn z)
  intro he
  rcases le_total z x with hzx | hxz
  · exact hlz.not_ge (hlast ⟨⟨hal.trans hlz.le, hzx⟩, he.symm⟩)
  · exact hzr.not_ge (hfirst ⟨⟨hxz, hzr.le.trans hrb⟩, he.symm⟩)
private lemma component_pole (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {z ∈ Ioo u v | w z = 0})
    (hx : 0 < w x) (hxlr : x ∈ Ioo l r) (hl : w l = 0) (hr : w r = 0) :
    ∃ u ∈ Ioo l r, ¬RegularAt a n u := by
  by_contra! h
  obtain ⟨p, q, hg, hpx, hxq⟩ := exists_gap a hn hN (h x hxlr)
  have hlreg : RegularAt a n l := by
    by_contra hs
    exact (hpole l hs).ne' hl
  have hrreg : RegularAt a n r := by
    by_contra hs
    exact (hpole r hs).ne' hr
  have hpl : p < l := by
    rcases lt_trichotomy p l with hp | hp | hp
    · exact hp
    · exact (hg.2.1 (hp.symm ▸ hlreg)).elim
    · exact (hg.2.1 (h p ⟨hp, hpx.trans hxlr.2⟩)).elim
  have hrq : r < q := by
    rcases lt_trichotomy r q with hq | hq | hq
    · exact hq
    · exact (hg.2.2.1 (hq ▸ hrreg)).elim
    · exact (hg.2.2.1 (h q ⟨hxlr.1.trans hxq, hq⟩)).elim
  have hle : l ∈ {z ∈ Ioo p q | w z = 0} := ⟨⟨hpl, hxlr.1.trans hxq⟩, hl⟩
  have hre : r ∈ {z ∈ Ioo p q | w z = 0} := ⟨⟨hpx.trans hxlr.2, hrq⟩, hr⟩
  exact hx.ne' ((hconv p q hg).ordConnected.out hle hre ⟨hxlr.1.le, hxlr.2.le⟩).2
theorem exists_arc (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {w : ℝ → ℝ}
    (hw : Continuous w) (hwper : Function.Periodic w (period n)) (hnn : ∀ x, 0 ≤ w x)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {x ∈ Ioo u v | w x = 0})
    {x : ℝ} (hx : 0 < w x) :
    ∃ l u r, Arc a n w l u r ∧ x ∈ Ioo l r := by
  have hz : ∃ t, w t = 0 := by
    by_cases hs : RegularAt a n x
    · obtain ⟨p, q, hg, -⟩ := exists_gap a hn hN hs
      obtain ⟨t, -, ht⟩ := hzero _ _ hg
      exact ⟨t, ht⟩
    · obtain ⟨p, hg⟩ := exists_gap_ending_at a hn hs
      obtain ⟨t, -, ht⟩ := hzero _ _ hg
      exact ⟨t, ht⟩
  obtain ⟨l, r, hxlr, hl, hr, hpos⟩ := positive_component hn hw hwper hnn hz hx
  obtain ⟨u, hu, hp⟩ := component_pole a hn hN hpole hconv hx hxlr hl hr
  refine ⟨l, u, r, ⟨hu.1, hu.2, hp, hl, hr, hpos, ?_⟩, hxlr⟩
  rintro v ⟨hlv, hvr⟩ hv
  rcases lt_trichotomy v u with h | h | h
  · obtain ⟨z, hz', he⟩ := exists_zero_between_poles a hn hzero hv hp h
    exact ((hpos z ⟨hlv.trans_lt hz'.1, hz'.2.trans hu.2⟩).ne' he).elim
  · exact h
  · obtain ⟨z, hz', he⟩ := exists_zero_between_poles a hn hzero hp hv h
    exact ((hpos z ⟨hu.1.trans hz'.1, hz'.2.trans_le hvr⟩).ne' he).elim
theorem exists_arc_at_pole (a : Atoms N f) (hn : 1 ≤ n) (hN : 1 ≤ N) {w : ℝ → ℝ}
    (hw : Continuous w) (hwper : Function.Periodic w (period n)) (hnn : ∀ x, 0 ≤ w x)
    (hpole : ∀ u : ℝ, ¬RegularAt a n u → 0 < w u)
    (hzero : ∀ u v, Gap a n u v → ∃ x ∈ Ioo u v, w x = 0)
    (hconv : ∀ u v, Gap a n u v → Convex ℝ {x ∈ Ioo u v | w x = 0})
    (hu : ¬RegularAt a n u) : ∃ l r, Arc a n w l u r := by
  obtain ⟨l, v, r, h, hmem⟩ := exists_arc a hn hN hw hwper hnn hpole hzero hconv (hpole u hu)
  have heq := h.only u ⟨hmem.1.le, hmem.2.le⟩ hu
  exact ⟨l, r, heq.symm ▸ h⟩
lemma Arc.length_le_period (h : Arc a n w l u r) (hn : 1 ≤ n)
    (hwper : Function.Periodic w (period n)) : r - l ≤ period n := by
  by_contra! hlt
  have hm : l + period n ∈ Ioo l r := ⟨lt_add_of_pos_right _ (period_pos hn), by linarith⟩
  exact (h.positive _ hm).ne' ((hwper l).trans h.zeroLeft)
end Krzyz.Phase
end

-- === MOD 60: Krzyz.GraphOrder ===
noncomputable section
open Complex Set Filter Topology
namespace Krzyz.Phase
variable {n N : ℕ} {f : ℂ → ℂ}
public def graphPoint (w : ℝ → ℝ) (x : ℝ) : ℂ := (x : ℂ) + (w x : ℂ) * I
public def chi (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Q a n (graphPoint w x)).re
lemma continuous_graphPoint {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (graphPoint w) := by
  unfold graphPoint
  fun_prop
lemma continuous_chi (a : Atoms N f) (n : ℕ) (w : ℝ → ℝ)
    (hw : Continuous w) (hreg : ∀ x, RegularAt a n (graphPoint w x)) :
    Continuous (chi a n w) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact Complex.continuous_re.continuousAt.comp
    ((analytic_Q a (hreg x)).continuousAt.comp
      ((continuous_graphPoint hw).continuousAt))
lemma graphPoint_periodic (w : ℝ → ℝ) (n : ℕ)
    (hw : ∀ x, w (x + period n) = w x) (x : ℝ) :
    graphPoint w (x + period n) = graphPoint w x + period n := by
  simp only [graphPoint, hw]
  push_cast
  ring
lemma chi_periodic (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : ∀ x, w (x + period n) = w x) (x : ℝ) :
    chi a n w (x + period n) = chi a n w x + period n := by
  rw [chi, graphPoint_periodic w n hw, periodic a hn]
  simp [chi]
private lemma primary_horizontal_strictMono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    {X : ℂ → ℂ} (hX : IsPrimary a n X) {ε : ℝ} (hε : 0 < ε) :
    StrictMono (fun t : ℝ => (X ((t : ℂ) + (ε : ℂ) * I)).re) := by
  apply strictMono_of_deriv_pos
  intro t
  have hq : ((t : ℂ) + (ε : ℂ) * I) ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, Complex.add_im, Complex.mul_im] using hε
  have hdX : HasDerivAt (fun q : ℂ => X (q + (ε : ℂ) * I))
      (deriv X ((t : ℂ) + (ε : ℂ) * I)) (t : ℂ) :=
    (((hX.1 _ hq).differentiableAt.hasDerivAt).comp (t : ℂ)
      ((hasDerivAt_id' (t : ℂ)).add_const ((ε : ℂ) * I))).congr_deriv (by ring)
  have hd : HasDerivAt
      (fun s : ℝ => (X ((s : ℂ) + (ε : ℂ) * I)).re)
      (deriv X ((t : ℂ) + (ε : ℂ) * I)).re t :=
    HasDerivAt.real_of_complex (z := t) hdX
  rw [hd.deriv]
  exact (hX.derivative hn hq).2
public def verticalPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
private lemma continuous_verticalPoint (x : ℝ) : Continuous (verticalPoint x) := by
  unfold verticalPoint
  fun_prop
private lemma verticalPoint_graph (w : ℝ → ℝ) (x : ℝ) :
    verticalPoint x (w x) = graphPoint w x := rfl
private lemma verticalPoint_im (x y : ℝ) : (verticalPoint x y).im = y := by
  simp [verticalPoint]
private lemma near_graph_lift (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im)
    (x : ℝ) (U : Set ℂ) (hU : IsOpen U) (hUg : Q a n (graphPoint w x) ∈ U) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ ε : ℝ, 0 < ε → ε < εmax →
      ∃ y : ℝ, w x < y ∧ (Q a n (verticalPoint x y)).im = ε ∧
        Q a n (verticalPoint x y) ∈ U := by
  have hcont : ContinuousAt (fun y : ℝ => Q a n (verticalPoint x y)) (w x) := by
    exact (analytic_Q a (by simpa [verticalPoint_graph] using hreg x)).continuousAt.comp
      ((continuous_verticalPoint x).continuousAt)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hcont.eventually (hU.mem_nhds hUg))
  let y₀ := w x + δ / 2
  have hy₀ : w x < y₀ := by dsimp [y₀]; linarith
  have hy₀ball : y₀ ∈ Metric.ball (w x) δ := by
    simp only [Metric.mem_ball, Real.dist_eq]
    dsimp [y₀]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hεmax : 0 < (Q a n (verticalPoint x y₀)).im := hside x y₀ hy₀
  refine ⟨(Q a n (verticalPoint x y₀)).im, hεmax, ?_⟩
  intro ε hε hε'
  have hci : ContinuousOn (fun y : ℝ => (Q a n (verticalPoint x y)).im)
      (Icc (w x) y₀) := by
    intro y hy
    have hregular : RegularAt a n (verticalPoint x y) := by
      by_cases he : y = w x
      · simpa [he, verticalPoint_graph] using hreg x
      · have hypos : 0 < y := by have := hw0 x; exact lt_of_le_of_lt this (lt_of_le_of_ne hy.1 (Ne.symm he))
        exact regular_nonreal a hn (by simpa [verticalPoint_im] using ne_of_gt hypos)
    exact (Complex.continuous_im.continuousAt.comp
      ((analytic_Q a hregular).continuousAt.comp
        ((continuous_verticalPoint x).continuousAt))).continuousWithinAt
  have him0 : (Q a n (verticalPoint x (w x))).im = 0 := by
    simpa [verticalPoint_graph] using htrace x
  have hmem : ε ∈ Icc ((Q a n (verticalPoint x (w x))).im)
      ((Q a n (verticalPoint x y₀)).im) := by
    rw [him0]
    exact ⟨le_of_lt hε, le_of_lt hε'⟩
  obtain ⟨y, hy, heq⟩ :=
    (intermediate_value_Icc (le_of_lt hy₀) hci hmem)
  have hygt : w x < y := by
    rcases hy with ⟨hyl, _⟩
    exact lt_of_le_of_ne hyl (by
      intro h
      subst y
      change (Q a n (verticalPoint x (w x))).im = ε at heq
      rw [him0] at heq
      linarith)
  refine ⟨y, hygt, heq, ?_⟩
  apply hball
  simp only [Metric.mem_ball, Real.dist_eq]
  rw [abs_of_nonneg (by linarith [hy.1])]
  dsimp [y₀] at hy
  linarith [hy.2]
theorem chi_mono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    Monotone (chi a n w) := by
  obtain ⟨X, hX⟩ := primary a hn
  intro x y hxy
  by_contra hnot
  have hrev : chi a n w y < chi a n w x := lt_of_not_ge hnot
  let b := (chi a n w x + chi a n w y) / 2
  have hbx : b < chi a n w x := by dsimp [b]; linarith
  have hby : chi a n w y < b := by dsimp [b]; linarith
  let Ux : Set ℂ := {q | b < q.re}
  let Uy : Set ℂ := {q | q.re < b}
  have hUx : IsOpen Ux := isOpen_Ioi.preimage Complex.continuous_re
  have hUy : IsOpen Uy := isOpen_Iio.preimage Complex.continuous_re
  obtain ⟨εx, hεx, hliftx⟩ := near_graph_lift a n hn w hw0 hreg htrace hside x Ux hUx
    (by exact hbx)
  obtain ⟨εy, hεy, hlifty⟩ := near_graph_lift a n hn w hw0 hreg htrace hside y Uy hUy
    (by exact hby)
  let ε := min εx εy / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεx' : ε < εx := by dsimp [ε]; have := min_le_left εx εy; linarith
  have hεy' : ε < εy := by dsimp [ε]; have := min_le_right εx εy; linarith
  obtain ⟨yx, hyx, hix, hUx'⟩ := hliftx ε hε hεx'
  obtain ⟨yy, hyy, hiy, hUy'⟩ := hlifty ε hε hεy'
  let qx := Q a n (verticalPoint x yx)
  let qy := Q a n (verticalPoint y yy)
  have hqxr : b < qx.re := hUx'
  have hqyr : qy.re < b := hUy'
  have hqord : qy.re < qx.re := lt_trans hqyr hqxr
  have hqx : qx = (qx.re : ℂ) + (ε : ℂ) * I := by
    apply Complex.ext <;> simp [qx, hix]
  have hqy : qy = (qy.re : ℂ) + (ε : ℂ) * I := by
    apply Complex.ext <;> simp [qy, hiy]
  have hqxU : qx ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, qx, hix] using hε
  have hqyU : qy ∈ Krzyz.Slit.upper := by simpa [Krzyz.Slit.upper, qy, hiy] using hε
  have hzxU : verticalPoint x yx ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, verticalPoint_im] using lt_of_le_of_lt (hw0 x) hyx
  have hzyU : verticalPoint y yy ∈ Krzyz.Slit.upper := by
    simpa [Krzyz.Slit.upper, verticalPoint_im] using lt_of_le_of_lt (hw0 y) hyy
  have hXx : verticalPoint x yx = X qx :=
    (hX.2 qx hqxU).2.2.1 _ hzxU rfl
  have hXy : verticalPoint y yy = X qy :=
    (hX.2 qy hqyU).2.2.1 _ hzyU rfl
  have hmonoX := primary_horizontal_strictMono a n hn hX hε hqord
  change (X ((qy.re : ℂ) + (ε : ℂ) * I)).re <
    (X ((qx.re : ℂ) + (ε : ℂ) * I)).re at hmonoX
  rw [← hqy, ← hqx, ← hXy, ← hXx] at hmonoX
  simp [verticalPoint] at hmonoX
  exact (not_lt_of_ge hxy) hmonoX
theorem chi_strictMono (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    StrictMono (chi a n w) := by
  have hmono := chi_mono a n hn w hw0 hreg htrace hside
  intro x y hxy
  have hle : chi a n w x ≤ chi a n w y := hmono hxy.le
  by_contra hnot
  have heq : chi a n w x = chi a n w y :=
    le_antisymm hle (le_of_not_gt hnot)
  let z₀ := graphPoint w x
  let c := Q a n z₀
  have hflat : ∀ t ∈ Ioo x y, chi a n w t = chi a n w x := by
    intro t ht
    exact le_antisymm (by rw [heq]; exact hmono ht.2.le) (hmono ht.1.le)
  have hcl : x ∈ closure (Ioo x y) := by
    rw [closure_Ioo (ne_of_lt hxy)]
    exact left_mem_Icc.mpr hxy.le
  have hclimg : z₀ ∈ closure ((graphPoint w) '' (Ioo x y)) :=
    mem_closure_image (continuous_graphPoint hw).continuousAt hcl
  have hsubset : (graphPoint w) '' (Ioo x y) ⊆
      {z : ℂ | Q a n z = c} \ {z₀} := by
    rintro z ⟨t, ht, rfl⟩
    constructor
    · apply Complex.ext
      · simpa [chi, c, z₀] using hflat t ht
      · simp [htrace t, htrace x, c, z₀]
    · change graphPoint w t ≠ z₀
      intro he
      have hr := congrArg Complex.re he
      simp [graphPoint, z₀] at hr
      linarith [ht.1]
  have hclzero : z₀ ∈ closure ({z : ℂ | Q a n z = c} \ {z₀}) :=
    closure_mono hsubset hclimg
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, Q a n z = c :=
    mem_closure_ne_iff_frequently_within.mp hclzero
  have hev : ∀ᶠ z in 𝓝 z₀, Q a n z = c :=
    ((analytic_Q a (hreg x)).frequently_eq_iff_eventually_eq analyticAt_const).mp hfreq
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  let z₁ := verticalPoint x (w x + δ / 2)
  have hz₁ : z₁ ∈ Metric.ball z₀ δ := by
    simp only [Metric.mem_ball, dist_eq_norm]
    change ‖((x : ℂ) + ((w x + δ / 2 : ℝ) : ℂ) * I) -
      ((x : ℂ) + (w x : ℂ) * I)‖ < δ
    have he : ((x : ℂ) + ((w x + δ / 2 : ℝ) : ℂ) * I) -
        ((x : ℂ) + (w x : ℂ) * I) = ((δ / 2 : ℝ) : ℂ) * I := by push_cast; ring
    rw [he, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < δ / 2)]
    linarith
  have heq₁ : Q a n z₁ = c := hball hz₁
  have hpos : 0 < (Q a n z₁).im := by
    exact hside x (w x + δ / 2) (by linarith)
  rw [heq₁] at hpos
  have hzero : c.im = 0 := htrace x
  linarith
private lemma shift_nat {g : ℝ → ℝ} {P : ℝ} (h : ∀ x, g (x + P) = g x + P)
    (x : ℝ) (k : ℕ) : g (x + k * P) = g x + k * P := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      g (x + (k + 1 : ℕ) * P) = g ((x + k * P) + P) := by push_cast; congr 1; ring
      _ = g (x + k * P) + P := h _
      _ = g x + (k + 1 : ℕ) * P := by rw [ih]; push_cast; ring
private lemma shift_neg_nat {g : ℝ → ℝ} {P : ℝ} (h : ∀ x, g (x + P) = g x + P)
    (x : ℝ) (k : ℕ) : g (x - k * P) = g x - k * P := by
  have hback (t : ℝ) : g (t - P) = g t - P := by
    have ht := h (t - P)
    have he : t - P + P = t := by ring
    rw [he] at ht
    linarith
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      g (x - (k + 1 : ℕ) * P) = g ((x - k * P) - P) := by push_cast; congr 1; ring
      _ = g (x - k * P) - P := hback _
      _ = g x - (k + 1 : ℕ) * P := by rw [ih]; push_cast; ring
lemma shift_surjective {g : ℝ → ℝ} {P : ℝ} (hP : 0 < P)
    (h : ∀ x, g (x + P) = g x + P) (hc : Continuous g) (hm : Monotone g) :
    Function.Surjective g := by
  have htop : Tendsto g atTop atTop := hm.tendsto_atTop_atTop (by
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt ((b - g 0) / P)
    refine ⟨(k : ℝ) * P, ?_⟩
    have hkc : (b - g 0) / P < k := by exact_mod_cast hk
    have hbp : b - g 0 < (k : ℝ) * P := (div_lt_iff₀ hP).mp hkc
    have he := shift_nat h 0 k
    simp only [zero_add] at he
    rw [he]
    linarith)
  have hbot : Tendsto g atBot atBot := hm.tendsto_atBot_atBot (by
    intro b
    obtain ⟨k, hk⟩ := exists_nat_gt ((g 0 - b) / P)
    refine ⟨-(k : ℝ) * P, ?_⟩
    have hkc : (g 0 - b) / P < k := by exact_mod_cast hk
    have hbp : g 0 - b < (k : ℝ) * P := (div_lt_iff₀ hP).mp hkc
    have he := shift_neg_nat h 0 k
    simp only [zero_sub] at he
    rw [show -(k : ℝ) * P = -((k : ℝ) * P) by ring, he]
    linarith)
  exact hc.surjective htop hbot
public noncomputable def chi_orderIso (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im) :
    ℝ ≃o ℝ :=
  let hs := chi_strictMono a n hn w hw hw0 hreg htrace hside
  hs.orderIsoOfSurjective (chi a n w)
    (shift_surjective (by unfold period; positivity)
      (chi_periodic a n hn w hper) (continuous_chi a n w hw hreg) hs.monotone)
@[simp] theorem chi_orderIso_apply (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (graphPoint w x))
    (htrace : ∀ x, (Q a n (graphPoint w x)).im = 0)
    (hside : ∀ x y, w x < y → 0 < (Q a n (verticalPoint x y)).im)
    (x : ℝ) :
    chi_orderIso a n hn w hw hper hw0 hreg htrace hside x = chi a n w x := rfl
end Krzyz.Phase
end

-- === MOD 61: Krzyz.GraphLimit ===
noncomputable section
open Complex Filter Topology Set Metric
namespace Krzyz.Phase
variable {N : ℕ} {f : ℂ → ℂ}
private def point (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
private lemma point_re (x y : ℝ) : (point x y).re = x := by simp [point]
private lemma point_im (x y : ℝ) : (point x y).im = y := by simp [point]
private lemma point_add_period (n : ℕ) (x y : ℝ) :
    point (x + period n) y = point x y + period n := by
  simp [point]
  ring
private lemma regular_epigraph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x)))
    (x y : ℝ) (hy : w x ≤ y) : RegularAt a n (point x y) := by
  by_cases hzero : y = 0
  · have he : w x = 0 := le_antisymm (hzero ▸ hy) (hw0 x)
    simpa [hzero, he] using hreg x
  · have hypos : 0 < y := lt_of_le_of_ne (le_trans (hw0 x) hy) (Ne.symm hzero)
    exact regular_nonreal a hn (by simpa [point_im] using hypos.ne')
private lemma period_pos_m61 (n : ℕ) (hn : 1 ≤ n) : 0 < period n := by
  unfold period
  positivity
private def lowSet (n : ℕ) (w : ℝ → ℝ) (H : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 (period n) ∧ p.2 ∈ Icc 0 H ∧ w p.1 ≤ p.2}
private lemma lowSet_compact (n : ℕ) (w : ℝ → ℝ) (H : ℝ) (hw : Continuous w) :
    IsCompact (lowSet n w H) := by
  have hr : IsCompact (Icc (0:ℝ) (period n) ×ˢ Icc (0:ℝ) H) :=
    isCompact_Icc.prod isCompact_Icc
  have hc : IsClosed {p : ℝ × ℝ | w p.1 ≤ p.2} :=
    isClosed_le (hw.comp continuous_fst) continuous_snd
  simpa [lowSet, Set.prod, Set.inter_def, Prod.le_def, and_assoc, and_left_comm, and_comm] using hr.inter_right hc
private lemma Y_continuousOn_lowSet (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x))) (H : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => Y a n (point p.1 p.2)) (lowSet n w H) := by
  intro p hp
  have hy : w p.1 ≤ p.2 := hp.2.2
  have hr := regular_epigraph a n hn w hw0 hreg p.1 p.2 hy
  have hQ := (analytic_Q a hr).continuousAt
  have hY : ContinuousAt (Y a n) (point p.1 p.2) := by
    have h := continuousAt_id.sub hQ
    convert h using 1
    funext z
    simp [Q]
  have hpoint : ContinuousAt (fun p : ℝ × ℝ => point p.1 p.2) p := by
    unfold point
    fun_prop
  exact (hY.comp (f := fun p : ℝ × ℝ => point p.1 p.2) hpoint).continuousWithinAt
private lemma Y_low_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x, RegularAt a n (point x (w x))) (H : ℝ) :
    ∃ C : ℝ, ∀ x y : ℝ, x ∈ Icc 0 (period n) → 0 ≤ y → y ≤ H →
      w x ≤ y → ‖Y a n (point x y)‖ ≤ C := by
  have hcompact := lowSet_compact n w H hw
  have hcont := Y_continuousOn_lowSet a n hn w hw0 hreg H
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hcompact.image_of_continuousOn hcont).isBounded
  refine ⟨C, ?_⟩
  intro x y hx hy0 hyH hwy
  exact hC _ ⟨(x, y), ⟨hx, ⟨hy0, hyH⟩, hwy⟩, rfl⟩
private lemma reduce_x (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hwper : ∀ x, w (x + period n) = w x)
    (x y : ℝ) : ∃ u ∈ Icc 0 (period n), w u = w x ∧
      Y a n (point u y) = Y a n (point x y) := by
  let g : ℝ → ℝ × ℂ := fun t => (w t, lift n (point t y))
  have hp : Function.Periodic g (period n) := by
    intro t
    dsimp [g]
    rw [hwper t, point_add_period, lift_periodic hn]
  obtain ⟨u, hu, hg⟩ := hp.exists_mem_Ico₀ (period_pos_m61 n hn) x
  have hw : w x = w u := congrArg Prod.fst hg
  have hl : lift n (point x y) = lift n (point u y) := congrArg Prod.snd hg
  refine ⟨u, Ico_subset_Icc_self hu, hw.symm, ?_⟩
  change diskY a (lift n (point u y)) = diskY a (lift n (point x y))
  exact congrArg (diskY a) hl.symm
private lemma high_lift (n : ℕ) (hn : 1 ≤ n) (x y : ℝ)
    (hy : (n : ℝ) * Real.log 2 ≤ y) :
    lift n (point x y) ∈ closedBall (0 : ℂ) (1 / 2) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiv : Real.log 2 ≤ y / (n : ℝ) := (le_div_iff₀ hnpos).mpr (by nlinarith)
  rw [mem_closedBall, dist_zero_right, lift_norm, point_im]
  calc
    Real.exp (-y / n) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by simpa [neg_div] using neg_le_neg hdiv)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
private lemma Y_high_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, ∀ x y : ℝ, (n : ℝ) * Real.log 2 ≤ y →
      ‖Y a n (point x y)‖ ≤ C := by
  let K : Set ℂ := closedBall 0 (1 / 2)
  have hcont : ContinuousOn (diskY a) K := by
    intro z hz
    have hz' : z ∈ ball (0 : ℂ) 1 := by
      have hzle : ‖z‖ ≤ (1 / 2 : ℝ) := by simpa [K] using hz
      simp only [mem_ball, dist_zero_right]
      linarith
    exact (analytic_diskY a z hz').continuousAt.continuousWithinAt
  have hK : IsCompact K := isCompact_closedBall (0 : ℂ) (1 / 2)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    ((hK.image_of_continuousOn hcont).isBounded)
  refine ⟨C, ?_⟩
  intro x y hy
  change ‖diskY a (lift n (point x y))‖ ≤ C
  exact hC _ ⟨_, high_lift n hn x y hy, rfl⟩
theorem Y_epigraph_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I)) :
    ∃ C : ℝ, ∀ z : ℂ, w z.re ≤ z.im → ‖Y a n z‖ ≤ C := by
  let H : ℝ := (n : ℝ) * Real.log 2
  obtain ⟨C₁, hC₁⟩ := Y_low_bounded a n hn w hw hw0 hreg H
  obtain ⟨C₂, hC₂⟩ := Y_high_bounded a n hn
  refine ⟨max C₁ C₂, ?_⟩
  intro z hz
  have hp : point z.re z.im = z := by
    apply Complex.ext <;> simp [point_re, point_im]
  by_cases hhigh : H ≤ z.im
  · calc
      ‖Y a n z‖ = ‖Y a n (point z.re z.im)‖ := by rw [hp]
      _ ≤ C₂ := hC₂ z.re z.im hhigh
      _ ≤ max C₁ C₂ := le_max_right _ _
  · obtain ⟨u, hu, hwu, hYu⟩ := reduce_x a n hn w hwper z.re z.im
    have hy0 : 0 ≤ z.im := le_trans (hw0 z.re) hz
    have hyH : z.im ≤ H := le_of_lt (lt_of_not_ge hhigh)
    have hwy : w u ≤ z.im := hwu ▸ hz
    calc
      ‖Y a n z‖ = ‖Y a n (point z.re z.im)‖ := by rw [hp]
      _ = ‖Y a n (point u z.im)‖ := congrArg norm hYu.symm
      _ ≤ C₁ := hC₁ u z.im hu hy0 hyH hwy
      _ ≤ max C₁ C₂ := le_max_left _ _
open Krzyz.Slit (upper)
theorem primary_displacement_bounded (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I))
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (X : ℂ → ℂ) (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ q ∈ Krzyz.Slit.upper, ‖X q - q‖ ≤ C := by
  obtain ⟨C, hC⟩ := Y_epigraph_bounded a n hn w hw hwper hw0 hreg
  refine ⟨C, ?_⟩
  intro q hq
  obtain ⟨hxu, hQ, _⟩ := hX.2 q hq
  have hpos : 0 < (Q a n (X q)).im := by rw [hQ]; exact hq
  have hepi : w (X q).re ≤ (X q).im :=
    le_of_lt ((hsign (X q) hxu).mp hpos)
  have heq : X q - q = Y a n (X q) := by
    calc
      X q - q = X q - Q a n (X q) := by rw [hQ]
      _ = Y a n (X q) := by simp [Q]
  rw [heq]
  exact hC (X q) hepi
private lemma complex_point_re_im (z : ℂ) : point z.re z.im = z := by
  apply Complex.ext <;> simp [point_re, point_im]
private lemma Q_continuousOn_epigraph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n (point x (w x))) :
    ContinuousOn (Q a n) {z : ℂ | w z.re ≤ z.im} := by
  intro z hz
  have hr : RegularAt a n z := by
    have h := regular_epigraph a n hn w hw0 hreg z.re z.im hz
    simpa [complex_point_re_im] using h
  exact (analytic_Q a hr).continuousAt.continuousWithinAt
private lemma unique_epigraph_real_fiber (a : Atoms N f) (n : ℕ)
    (w : ℝ → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hgraph : ∀ x, (Q a n (point x (w x))).im = 0)
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (hinj : Function.Injective (fun t : ℝ => (Q a n (point t (w t))).re))
    (x : ℝ) (z : ℂ) (hepi : w z.re ≤ z.im)
    (hQ : Q a n z = Q a n (point x (w x))) : z = point x (w x) := by
  have hz0 : 0 ≤ z.im := le_trans (hw0 z.re) hepi
  have hgr : z.im = w z.re := by
    by_cases hzero : z.im = 0
    · have : w z.re = 0 := le_antisymm (hzero ▸ hepi) (hw0 z.re)
      exact hzero.trans this.symm
    · have hzpos : 0 < z.im := lt_of_le_of_ne hz0 (Ne.symm hzero)
      have hnot : ¬ w z.re < z.im := by
        intro ht
        have hp : 0 < (Q a n z).im := (hsign z hzpos).mpr ht
        rw [hQ, hgraph x] at hp
        exact (lt_irrefl 0) hp
      exact le_antisymm (le_of_not_gt hnot) hepi
  have hzgraph : z = point z.re (w z.re) := by
    rw [← hgr, complex_point_re_im]
  have hreal : (Q a n (point z.re (w z.re))).re =
      (Q a n (point x (w x))).re := by
    rw [← hzgraph, hQ]
  have hxeq : z.re = x := hinj hreal
  simpa [hxeq] using hzgraph
theorem primary_tendsto_graph (a : Atoms N f) (n : ℕ) (hn : 1 ≤ n)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwper : ∀ x, w (x + period n) = w x)
    (hw0 : ∀ x, 0 ≤ w x)
    (hreg : ∀ x : ℝ, RegularAt a n ((x : ℂ) + (w x : ℂ) * I))
    (hgraph : ∀ x : ℝ, (Q a n ((x : ℂ) + (w x : ℂ) * I)).im = 0)
    (hsign : ∀ z : ℂ, 0 < z.im →
      (0 < (Q a n z).im ↔ w z.re < z.im))
    (hinj : Function.Injective
      (fun t : ℝ => (Q a n ((t : ℂ) + (w t : ℂ) * I)).re))
    (X : ℂ → ℂ) (hX : IsPrimary a n X) (x : ℝ) :
    Tendsto X (𝓝[Krzyz.Slit.upper] (Q a n ((x : ℂ) + (w x : ℂ) * I)))
      (𝓝 ((x : ℂ) + (w x : ℂ) * I)) := by
  let z₀ : ℂ := point x (w x)
  let q₀ : ℂ := Q a n z₀
  obtain ⟨C, hC⟩ := primary_displacement_bounded a n hn w hw hwper hw0 hreg hsign X hX
  let R : ℝ := max C 0 + ‖q₀‖ + 2
  let E : Set ℂ := {z | w z.re ≤ z.im}
  have hE : IsClosed E := isClosed_le (hw.comp Complex.continuous_re) Complex.continuous_im
  have hQC : ContinuousOn (Q a n) E := Q_continuousOn_epigraph a n hn w hw0 hreg
  have hunique : ∀ z ∈ E, Q a n z = q₀ → z = z₀ := by
    intro z hz hq
    exact unique_epigraph_real_fiber a n w hw0 hgraph hsign hinj x z hz hq
  change Tendsto X (𝓝[Krzyz.Slit.upper] q₀) (𝓝 z₀)
  apply tendsto_def.mpr
  intro S hS
  let U : Set ℂ := interior S
  have hzU : z₀ ∈ U := mem_interior_iff_mem_nhds.mpr hS
  let K : Set ℂ := (closedBall 0 R ∩ E) ∩ Uᶜ
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R).inter_right hE).inter_right isOpen_interior.isClosed_compl
  have hKQ : ContinuousOn (Q a n) K := hQC.mono (by
    intro z hz
    exact hz.1.2)
  have hIm : IsClosed (Q a n '' K) := (hK.image_of_continuousOn hKQ).isClosed
  have hqnot : q₀ ∉ Q a n '' K := by
    rintro ⟨z, hz, hq⟩
    have hz0 : z = z₀ := hunique z hz.1.2 hq
    exact hz.2 (hz0 ▸ hzU)
  have hfar : (Q a n '' K)ᶜ ∈ 𝓝[Krzyz.Slit.upper] q₀ :=
    mem_nhdsWithin_of_mem_nhds (hIm.isOpen_compl.mem_nhds hqnot)
  have hnear : ball q₀ 1 ∈ 𝓝[Krzyz.Slit.upper] q₀ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds q₀ (by norm_num))
  filter_upwards [hfar, hnear, self_mem_nhdsWithin] with q hfarq hnearq hqu
  obtain ⟨hxu, hQ, _⟩ := hX.2 q hqu
  have hpos : 0 < (Q a n (X q)).im := by rw [hQ]; exact hqu
  have hXE : X q ∈ E := le_of_lt ((hsign (X q) hxu).mp hpos)
  have hqdist : ‖q - q₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hnearq
  have hqnorm : ‖q‖ ≤ ‖q - q₀‖ + ‖q₀‖ := by
    calc
      ‖q‖ = ‖(q - q₀) + q₀‖ := by simp
      _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
  have hXnorm : ‖X q‖ ≤ ‖X q - q‖ + ‖q‖ := by
    calc
      ‖X q‖ = ‖(X q - q) + q‖ := by simp
      _ ≤ ‖X q - q‖ + ‖q‖ := norm_add_le _ _
  have hXR : X q ∈ closedBall (0 : ℂ) R := by
    simp only [mem_closedBall, dist_zero_right]
    have hC' := hC q hqu
    have hmax : C ≤ max C 0 := le_max_left _ _
    dsimp [R]
    linarith
  by_contra hnot
  have hnotU : X q ∉ U := by
    intro hu
    apply hnot
    exact (show interior S ⊆ S from interior_subset) hu
  exact hfarq ⟨X q, ⟨⟨hXR, hXE⟩, hnotU⟩, hQ⟩
end Krzyz.Phase
end

-- === MOD 62: Krzyz.Lens ===
noncomputable section
open Set Filter Topology Complex ComplexConjugate
namespace Krzyz.Phase
public def lens (w : ℝ → ℝ) (l r : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc l r ∧ |z.im| ≤ w z.re}
theorem isCompact_lens {w : ℝ → ℝ} (hw : Continuous w) (l r : ℝ) :
    IsCompact (lens w l r) := by
  have hc : IsClosed (lens w l r) :=
    (isClosed_Icc.preimage continuous_re).inter
      (isClosed_le continuous_im.abs (hw.comp continuous_re))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := l) (b := r)).bddAbove_image hw.continuousOn
  let F (p : ℝ × ℝ) : ℂ := p.1 + p.2 * I
  have hF : Continuous F := by unfold F; fun_prop
  have hk : IsCompact (Icc l r ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  apply (hk.image hF).of_isClosed_subset hc
  intro z hz
  have hi : |z.im| ≤ M := hz.2.trans (hM ⟨z.re, hz.1, rfl⟩)
  exact ⟨(z.re, z.im), ⟨hz.1, abs_le.mp hi⟩, re_add_im z⟩
variable {n N : ℕ} {f : ℂ → ℂ}
public structure LensData (a : Atoms N f) (n : ℕ) (j : Fin N) (w χ : ℝ → ℝ)
    (l u r : ℝ) : Prop where
  degree : 1 ≤ n
  pole : a.node j * lift n u = 1
  left : l < u
  right : u < r
  continuous : Continuous w
  zeroLeft : w l = 0
  zeroRight : w r = 0
  positive : ∀ x ∈ Ioo l r, 0 < w x
  regular : ∀ x ∈ Icc l r, x ≠ u → RegularAt a n x
  slopePos : ∀ x ∈ Ioo l r, x ≠ u → 0 < (slope a n (lift n x)).re
  below : ∀ z : ℂ, 0 < z.im → ((Q a n z).im < 0 ↔ z.im < w z.re)
  increasing : StrictMono χ
  arc : ∀ x : ℝ, Q a n (x + w x * I) = χ x
  roots : ∀ z, slope a n z = 0 → ‖z‖ = 1
namespace LensData
variable {a : Atoms N f} {j : Fin N} {w χ : ℝ → ℝ} {l u r : ℝ}
    (h : LensData a n j w χ l u r)
include h
lemma real_mem {x : ℝ} (hx : x ∈ Icc l r) : (x : ℂ) ∈ lens w l r := by
  refine ⟨hx, ?_⟩
  rw [ofReal_im, abs_zero, ofReal_re]
  rcases hx.1.eq_or_lt with he | hl
  · rw [← he, h.zeroLeft]
  rcases hx.2.eq_or_lt with he | hr
  · rw [he, h.zeroRight]
  exact (h.positive x ⟨hl, hr⟩).le
lemma open_of_positive {x : ℝ} (hx : x ∈ Icc l r) (hp : 0 < w x) : x ∈ Ioo l r := by
  refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩
  · intro he
    exact hp.ne (by rw [← he, h.zeroLeft])
  · intro he
    exact hp.ne (by rw [he, h.zeroRight])
theorem onePole : OnePole a n j (u : ℂ) (lens w l r) where
  degree := h.degree
  compact := isCompact_lens h.continuous l r
  inside := h.real_mem ⟨h.left.le, h.right.le⟩
  pole := h.pole
  regular := by
    intro z hz hne
    by_cases hi : z.im = 0
    · have he : z = (z.re : ℂ) := Complex.ext rfl hi
      have hx : z.re ≠ u := fun e => hne (he.trans (congrArg ofReal e))
      rw [he]
      exact h.regular z.re hz.1 hx
    exact regular_nonreal a h.degree hi
lemma lower {z : ℂ} (hz : z.im < 0) :
    0 < (Q a n z).im ↔ |z.im| < w z.re := by
  have hi : 0 < (conj z).im := by rw [conj_im]; exact neg_pos.mpr hz
  simpa only [conj_Q, conj_re, conj_im, neg_lt_zero, abs_of_neg hz] using h.below _ hi
lemma boundary {z : ℂ} (hz : |z.im| = w z.re) : Q a n z = χ z.re := by
  have top (y : ℂ) (hy : y.im = w y.re) : Q a n y = χ y.re := by
    have he := h.arc y.re
    rwa [← hy, re_add_im] at he
  by_cases hi : 0 ≤ z.im
  · rw [abs_of_nonneg hi] at hz
    exact top z hz
  rw [abs_of_neg (lt_of_not_ge hi)] at hz
  have he := top (conj z) (by rw [conj_im, conj_re]; exact hz)
  rw [conj_Q, conj_re] at he
  simpa using congrArg (conj : ℂ → ℂ) he
lemma real_fiber {z : ℂ} (hz : z ∈ lens w l r) (hi : z.im ≠ 0)
    (hr : (Q a n z).im = 0) : (Q a n z).re ∈ Ioo (χ l) (χ r) := by
  have he : |z.im| = w z.re := by
    apply hz.2.eq_of_not_lt
    intro ht
    rcases lt_or_gt_of_ne hi with hn | hp
    · exact hr.symm.not_lt ((h.lower hn).mpr ht)
    · rw [abs_of_pos hp] at ht
      exact hr.not_lt ((h.below z hp).mpr ht)
  have hx := h.open_of_positive hz.1 ((abs_pos.mpr hi).trans_le hz.2)
  rw [h.boundary he, ofReal_re]
  exact ⟨h.increasing hx.1, h.increasing hx.2⟩
lemma strict_height {z : ℂ} (hz : z ∈ lens w l r)
    (ht : Q a n z ∈ Slit.target (χ l) (χ r)) : |z.im| < w z.re := by
  apply hz.2.lt_of_ne
  intro he
  rw [h.boundary he, Slit.mem_target, ofReal_im, ofReal_re] at ht
  exact ht.elim (fun e => e rfl) (fun hv => hv.elim
    (h.increasing.monotone hz.1.1).not_gt (h.increasing.monotone hz.1.2).not_gt)
lemma interior_of_target {z : ℂ} (hz : z ∈ lens w l r)
    (ht : Q a n z ∈ Slit.target (χ l) (χ r)) : z ∈ interior (lens w l r) := by
  have hh := h.strict_height hz ht
  have hx := h.open_of_positive hz.1 ((abs_nonneg _).trans_lt hh)
  refine mem_interior.mpr ⟨(re ⁻¹' Ioo l r) ∩ {y : ℂ | |y.im| < w y.re},
    ?_, (isOpen_Ioo.preimage continuous_re).inter
      (isOpen_lt continuous_im.abs (h.continuous.comp continuous_re)), hx, hh⟩
  exact fun _ hy => ⟨Ioo_subset_Icc_self hy.1, hy.2.le⟩
lemma quotient_regular :
    h.onePole.quotient.Regular (Slit.target (χ l) (χ r)) := by
  apply h.onePole.regular_of_roots _ h.roots
    (fun _ hz _ ht => h.interior_of_target hz ht)
  intro z hz hne ht him
  have he : z = (z.re : ℂ) := Complex.ext rfl him
  have hu : z.re ≠ u := fun e => hne (he.trans (congrArg ofReal e))
  have hx := h.open_of_positive hz.1 ((abs_nonneg _).trans_lt (h.strict_height hz ht))
  rw [he, (hasDerivAt_Q a h.degree (h.regular z.re hz.1 hu)).deriv]
  refine div_ne_zero (neg_ne_zero.mpr ?_) (by exact_mod_cast Nat.ne_of_gt h.degree)
  intro hs
  have hh := h.slopePos z.re hx hu
  rw [hs, zero_re] at hh
  exact lt_irrefl _ hh
lemma down {S : Set ℝ} (hc : Convex ℝ S) (hs : S ⊆ Icc l r) (hu : u ∉ S) :
    StrictAntiOn (fun x : ℝ => (h.onePole.quotient.Q x).re) S := by
  have hd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt h.onePole.quotient.Q (-(slope a n (lift n x)) / n) x := by
    have hxu : x ≠ u := fun he => hu (he ▸ hx)
    exact (hasDerivAt_Q a h.degree (h.regular x (hs hx) hxu)).congr_of_eventuallyEq
      (h.onePole.germ (ofReal_injective.ne hxu))
  apply strictAntiOn_of_deriv_neg hc
    (fun x hx => (hd x hx).real_of_complex.continuousAt.continuousWithinAt)
  intro x hx
  have hxo := interior_mono hs hx
  rw [interior_Icc] at hxo
  have hxs := interior_subset hx
  have hp := h.slopePos x hxo (fun he => hu (he ▸ hxs))
  rw [(hd x hxs).real_of_complex.deriv, ← ofReal_natCast, div_ofReal_re, neg_re]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (by exact_mod_cast Nat.zero_lt_of_lt h.degree)
lemma at_endpoint {x : ℝ} (hx : x ≠ u) (hw : w x = 0) :
    h.onePole.quotient.Q x = χ x := by
  rw [h.onePole.value (ofReal_injective.ne hx)]
  simpa [hw] using h.arc x
theorem geometry : Slit.Geometry h.onePole.quotient l u r (χ l) (χ r) where
  left := h.left
  right := h.right
  order := h.increasing (h.left.trans h.right)
  atLeft := h.at_endpoint h.left.ne h.zeroLeft
  atRight := h.at_endpoint h.right.ne' h.zeroRight
  pole := sub_self _
  trace := by
    intro x hx hne
    refine ⟨h.real_mem hx, sub_ne_zero.mpr (ofReal_injective.ne hne), ?_⟩
    apply conj_eq_iff_im.mp
    rw [← h.onePole.reflection, conj_ofReal]
  realFiber := by
    intro z hz hd hi ho
    have hzu : z ≠ (u : ℂ) := sub_ne_zero.mp hd
    rw [h.onePole.value hzu] at hi ho
    have he : z.im = 0 := by
      by_contra hne
      exact ho (h.real_fiber hz hne hi)
    exact ⟨z.re, hz.1, Complex.ext rfl he⟩
  downLeft := h.down (convex_Ico l u)
    (fun _ hx => ⟨hx.1, (hx.2.trans h.right).le⟩) (fun hx => lt_irrefl _ hx.2)
  downRight := h.down (convex_Ioc u r)
    (fun _ hx => ⟨(h.left.trans hx.1).le, hx.2⟩) (fun hx => lt_irrefl _ hx.1)
  regular := h.quotient_regular
theorem side {x : ℝ} (hx : x ∈ Ioo l r) :
    ∀ᶠ y in 𝓝 (conj ((x : ℂ) + w x * I)), 0 < (Q a n y).im → y ∈ lens w l r := by
  have ho : IsOpen ((re ⁻¹' Ioo l r) ∩ (im ⁻¹' Iio 0)) :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Iio.preimage continuous_im)
  have he : conj ((x : ℂ) + w x * I) ∈ (re ⁻¹' Ioo l r) ∩ (im ⁻¹' Iio 0) := by
    simpa using And.intro hx (h.positive x hx)
  filter_upwards [ho.mem_nhds he] with y hy
  exact fun hp => ⟨Ioo_subset_Icc_self hy.1, ((h.lower hy.2).mp hp).le⟩
end LensData
end Krzyz.Phase
end

-- === MOD 63: Krzyz.Graph ===
noncomputable section
open Set Filter Topology Complex
open Krzyz.Slit (upper)
namespace Krzyz.Phase
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f}
public structure Graph (a : Atoms N f) (n : ℕ) where
  hn : 1 ≤ n
  hN : 1 ≤ N
  circle : ∀ z, slope a n z = 0 → ‖z‖ = 1
  w : ℝ → ℝ
  cont : Continuous w
  per : Function.Periodic w (period n)
  nonneg : ∀ x, 0 ≤ w x
  regular : ∀ x, RegularAt a n (graphPoint w x)
  real : ∀ x, (Q a n (graphPoint w x)).im = 0
  sign : ∀ z : ℂ, 0 < z.im → (0 < (Q a n z).im ↔ w z.re < z.im) ∧
    ((Q a n z).im < 0 ↔ z.im < w z.re)
  active : ∀ x, 0 < w x ↔ ¬RegularAt a n x ∨ 0 < realSlope a n x
namespace Graph
variable (g : Graph a n) {l u r x : ℝ}
lemma side (x y : ℝ) (hy : g.w x < y) :
    0 < (Q a n (verticalPoint x y)).im := by
  have hi : (verticalPoint x y).im = y := by simp [verticalPoint]
  exact (g.sign _ (by rw [hi]; exact (g.nonneg x).trans_lt hy)).1.mpr
    (by simpa [verticalPoint] using hy)
public def χ : ℝ ≃o ℝ := chi_orderIso a n g.hn g.w g.cont g.per g.nonneg g.regular g.real g.side
theorem trace (x : ℝ) : Q a n (graphPoint g.w x) = g.χ x :=
  Complex.ext (by rw [ofReal_re]; rfl) (by rw [ofReal_im, g.real])
theorem translate (x : ℝ) : g.χ (x + period n) = g.χ x + period n :=
  chi_periodic a n g.hn g.w g.per x
lemma inactive (x : ℝ) : g.w x = 0 ↔ RegularAt a n x ∧ realSlope a n x ≤ 0 := by
  have he : g.w x = 0 ↔ ¬0 < g.w x := ⟨fun h => by simp [h], fun h => le_antisymm (not_lt.mp h) (g.nonneg x)⟩
  rw [he, g.active, not_or, not_not, not_lt]
lemma at_pole {u : ℝ} (hu : ¬RegularAt a n u) : 0 < g.w u :=
  (g.active u).mpr (Or.inl hu)
lemma gap_zero (l r : ℝ) (h : Gap a n l r) : ∃ x ∈ Ioo l r, g.w x = 0 := by
  obtain ⟨x, hx, hz⟩ := h.exists_slope_zero g.hn g.hN g.circle
  exact ⟨x, hx, (g.inactive x).mpr ⟨h.2.2.2 x hx, hz.le⟩⟩
lemma gap_convex (l r : ℝ) (h : Gap a n l r) : Convex ℝ {x ∈ Ioo l r | g.w x = 0} := by
  have he : {x ∈ Ioo l r | g.w x = 0} = {x ∈ Ioo l r | realSlope a n x ≤ 0} := by
    ext x
    simp only [mem_ofPred, g.inactive]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun hx => ⟨hx.1, h.2.2.2 x hx.1, hx.2⟩⟩
  rw [he]
  exact (strictConvexOn_realSlope a g.hn g.hN (convex_Ioo l r) h.2.2.2).convexOn.convex_le 0
theorem cover (hx : 0 < g.w x) : ∃ l u r, Arc a n g.w l u r ∧ x ∈ Ioo l r :=
  exists_arc a g.hn g.hN g.cont g.per g.nonneg (fun _ => g.at_pole) g.gap_zero g.gap_convex hx
theorem arc_at (hu : ¬RegularAt a n u) : ∃ l r, Arc a n g.w l u r :=
  exists_arc_at_pole a g.hn g.hN g.cont g.per g.nonneg (fun _ => g.at_pole)
    g.gap_zero g.gap_convex hu
theorem lensData (h : Arc a n g.w l u r) {j : Fin N} (hj : a.node j * lift n u = 1) :
    LensData a n j g.w g.χ l u r := by
  have hr (t) (ht : t ∈ Icc l r) (hne : t ≠ u) : RegularAt a n t :=
    of_not_not fun hn => hne (h.only t ht hn)
  exact ⟨g.hn, hj, h.left, h.right, g.cont, h.zeroLeft, h.zeroRight, h.positive, hr,
    fun t ht hne => ((g.active t).mp (h.positive t ht)).resolve_left
      (not_not.mpr (hr t (Ioo_subset_Icc_self ht) hne)), fun z hz => (g.sign z hz).2,
    g.χ.strictMono, g.trace, g.circle⟩
public def X₀ (q : ℝ) := graphPoint g.w (g.χ.symm q)
theorem X₀_continuous : Continuous g.X₀ :=
  (continuous_graphPoint g.cont).comp g.χ.symm.continuous
theorem X₀_value (q : ℝ) : Q a n (g.X₀ q) = q := by
  rw [X₀, g.trace, g.χ.apply_symm_apply]
theorem X₀_regular (q : ℝ) : RegularAt a n (g.X₀ q) := g.regular _
theorem X₀_approach {X : ℂ → ℂ} (hX : IsPrimary a n X) (q : ℝ) :
    Tendsto X (𝓝[Krzyz.Slit.upper] (q : ℂ)) (𝓝 (g.X₀ q)) := by
  have h := primary_tendsto_graph a n g.hn g.w g.cont g.per g.nonneg g.regular g.real
    (fun _ hz => (g.sign _ hz).1) g.χ.injective X hX (g.χ.symm q)
  change Tendsto X (𝓝[Krzyz.Slit.upper] (Q a n (g.X₀ q))) (𝓝 (g.X₀ q)) at h
  rw [g.X₀_value] at h
  exact h
include g in
theorem displacement {X : ℂ → ℂ} (hX : IsPrimary a n X) :
    ∃ C : ℝ, ∀ q ∈ Krzyz.Slit.upper, ‖X q - q‖ ≤ C :=
  primary_displacement_bounded a n g.hn g.w g.cont g.per g.nonneg g.regular
    (fun _ hz => (g.sign _ hz).1) X hX
end Graph
end Krzyz.Phase
end

-- === MOD 64: Krzyz.GraphBoundary ===
noncomputable section
open Set Filter Topology Complex
open Krzyz.Slit (upper)
namespace Krzyz.Phase.Graph
variable {N n : ℕ} {f : ℂ → ℂ} {a : Atoms N f} (g : Graph a n)
    {l u r x t : ℝ}
public def D (t : ℝ) := (deriv (Q a n) (g.X₀ t))⁻¹
public def ρ (t : ℝ) := (g.D t).re
theorem X₀_im (t : ℝ) : (g.X₀ t).im = g.w (g.χ.symm t) := by
  simp [X₀, graphPoint]
theorem X₀_real (h : (g.X₀ t).im = 0) : g.X₀ t = (g.χ.symm t : ℂ) := by
  simp [X₀_im] at h
  simp [X₀, graphPoint, h]
theorem X₀_inj : Function.Injective g.X₀ := fun x y h =>
  ofReal_injective ((g.X₀_value x).symm.trans ((congrArg (Q a n) h).trans (g.X₀_value y)))
theorem derivative_limit {X : ℂ → ℂ} (hX : IsPrimary a n X)
    (hne : deriv (Q a n) (g.X₀ t) ≠ 0) :
    Tendsto (deriv X) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (g.D t)) := by
  have ha := analytic_Q a (g.X₀_regular t)
  have hd := ha.deriv.continuousAt.tendsto.comp (g.X₀_approach hX t)
  apply (hd.inv₀ hne).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz using (hX.derivative g.hn hz).1.symm
theorem derivative_pos (hne : deriv (Q a n) (g.X₀ t) ≠ 0) :
    0 < (deriv (Q a n) (g.X₀ t)).re := by
  rcases (show 0 ≤ (g.X₀ t).im from (g.X₀_im t).symm ▸ g.nonneg _).eq_or_lt with he|hp
  · have hv := g.X₀_real he.symm
    have hc := (g.inactive _).mp ((g.X₀_im t).symm.trans he.symm)
    rw [hv, deriv_Q_eq_realSlope a g.hn hc.1] at hne ⊢
    have hn : realSlope a n (g.χ.symm t) ≠ 0 := fun hh => hne (by simp [hh])
    rw [← Complex.ofReal_natCast, div_ofReal_re, neg_re, ofReal_re]
    exact div_pos (neg_pos.mpr (lt_of_le_of_ne hc.2 hn)) (by have := g.hn; positivity)
  exact re_deriv_pos a g.hn hp (by simp [g.X₀_value])
theorem regular_above (hp : 0 < (g.X₀ t).im) : deriv (Q a n) (g.X₀ t) ≠ 0 := by
  have h := re_deriv_pos a g.hn (z := g.X₀ t) hp (by simp [g.X₀_value])
  intro he
  simp [he] at h
theorem ρ_pos (hne : deriv (Q a n) (g.X₀ t) ≠ 0) : 0 < g.ρ t := by
  rw [ρ, D, inv_re]
  exact div_pos (g.derivative_pos hne) (normSq_pos.mpr hne)
theorem ρ_nonneg (t : ℝ) : 0 ≤ g.ρ t := by
  by_cases h : deriv (Q a n) (g.X₀ t) = 0
  · simp [ρ, D, h]
  exact (g.ρ_pos h).le
theorem endpoint_slope (h : Arc a n g.w l u r) (hx : x ∈ ({l,r} : Set ℝ)) :
    realSlope a n x = 0 := by
  have hx' : g.w x = 0 ∧ x ∈ Icc l r := by
    have hlr := h.left.trans h.right
    rcases hx with rfl | hx
    · exact ⟨h.zeroLeft, le_rfl, hlr.le⟩
    obtain rfl : x = r := hx
    exact ⟨h.zeroRight, hlr.le, le_rfl⟩
  obtain ⟨hr, hs⟩ := (g.inactive _).mp hx'.1
  have : (𝓝[Ioo l r] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo (h.left.trans h.right).ne]; exact hx'.2)
  refine le_antisymm hs (ge_of_tendsto
    ((hasDerivAt_realSlope a hr).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo l r))) ?_)
  have he : ∀ᶠ y : ℝ in 𝓝 x, RegularAt a n y :=
    (continuous_ofReal.tendsto x).eventually hr.eventually
  filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with y hy hy'
  exact (((g.active y).mp (h.positive y hy)).resolve_left (not_not.mpr hy')).le
theorem contact (h : Arc a n g.w l u r) {j : Fin N} (hj : a.node j * lift n u = 1)
    (hx : x ∈ ({l,r} : Set ℝ)) :
    Slit.Geometry.Contact (g.lensData h hj).onePole.quotient x := by
  have hw : g.w x = 0 := by
    rcases hx with rfl | hx
    · exact h.zeroLeft
    obtain rfl : x = r := hx
    exact h.zeroRight
  have hr := ((g.inactive x).mp hw).1
  have hne : (x : ℂ) ≠ u := fun he => hr j (by rw [he]; exact hj)
  have he := (g.lensData h hj).onePole.germ hne
  refine ⟨(analytic_Q a hr).congr he.symm, ?_, Or.inr ?_⟩
  · rw [he.deriv_eq, deriv_Q_eq_realSlope a g.hn hr, g.endpoint_slope h hx]
    simp
  rw [he.iteratedDeriv_eq]
  exact iteratedDeriv_three_Q_ne_zero a g.hn g.hN hr
end Krzyz.Phase.Graph
end

-- === MOD 65: Krzyz.Extend ===
noncomputable section
open Set Filter Topology Complex Asymptotics
namespace Krzyz.Slit
public def extend (F : ℂ → ℂ) (F₀ : ℝ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.im then F z else F₀ z.re
lemma extend_of_mem (F : ℂ → ℂ) (F₀ : ℝ → ℂ) {z : ℂ} (hz : z ∈ Krzyz.Slit.upper) :
    extend F F₀ z = F z := if_pos hz
@[simp] lemma extend_ofReal (F : ℂ → ℂ) (F₀ : ℝ → ℂ) (t : ℝ) :
    extend F F₀ t = F₀ t := by simp [extend]
variable {F : ℂ → ℂ} {F₀ : ℝ → ℂ}
private lemma mem_closure_upper (t : ℝ) : (t : ℂ) ∈ closure Krzyz.Slit.upper := by
  rw [Krzyz.Slit.upper, closure_setOfPred_lt_im]
  exact le_of_eq (Complex.ofReal_im t).symm
theorem continuousOn_extend (hc : ContinuousOn F Krzyz.Slit.upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (F₀ t))) :
    ContinuousOn (extend F F₀) (closure Krzyz.Slit.upper) := by
  have ht (z : ℂ) (hz : z ∈ closure Krzyz.Slit.upper) :
      Tendsto F (𝓝[Krzyz.Slit.upper] z) (𝓝 (extend F F₀ z)) := by
    by_cases hu : z ∈ Krzyz.Slit.upper
    · rw [extend_of_mem F F₀ hu]
      exact hc z hu
    rw [Krzyz.Slit.upper, closure_setOfPred_lt_im] at hz
    have hi : z.im = 0 := le_antisymm (le_of_not_gt hu) hz
    have he : z = (z.re : ℂ) := Complex.ext rfl hi
    rw [he, extend_ofReal]
    exact hlim z.re
  apply (continuousOn_extendFrom (Subset.refl (closure Krzyz.Slit.upper))
    (fun z hz => ⟨_, ht z hz⟩)).congr
  exact fun z hz => (extendFrom_eq hz (ht z hz)).symm
theorem diffContOnCl_extend (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (F₀ t))) :
    DiffContOnCl ℂ (extend F F₀) Krzyz.Slit.upper :=
  ⟨ha.differentiableOn.congr (fun _ hz => extend_of_mem F F₀ hz),
    continuousOn_extend ha.continuousOn hlim⟩
theorem continuous_trace (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (F₀ t))) :
    Continuous F₀ := by
  have h := (continuousOn_extend ha.continuousOn hlim).comp_continuous
    continuous_ofReal mem_closure_upper
  simpa [Function.comp_def] using h
theorem hasFDerivWithinAt_extend (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 g)) :
    HasFDerivWithinAt (extend F F₀) (g • (1 : ℂ →L[ℝ] ℂ)) (closure Krzyz.Slit.upper) (t : ℂ) := by
  have he := diffContOnCl_extend ha hlim
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv he.differentiableOn.real_of_complex
    (convex_halfSpace_im_gt 0) upper_open (fun z hz => (he.continuousOn z hz).mono subset_closure)
  apply (hd.smul_const (1 : ℂ →L[ℝ] ℂ)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hg : extend F F₀ =ᶠ[𝓝 z] F :=
    eventuallyEq_of_mem (upper_open.mem_nhds hz) (fun _ hw => extend_of_mem F F₀ hw)
  have hh := (ha z hz).differentiableAt.hasDerivAt.congr_of_eventuallyEq hg
  exact hh.complexToReal_fderiv.fderiv.symm
theorem hasDerivAt_trace (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 g)) :
    HasDerivAt F₀ g t := by
  have he := hasFDerivWithinAt_extend ha hlim t hd
  have ht := he.comp_hasDerivAt t (f := (ofRealCLM : ℝ → ℂ)) ofRealCLM.hasDerivAt
    (Eventually.of_forall mem_closure_upper)
  simpa [Function.comp_def] using ht
theorem isBigO_sub_trace (ha : AnalyticOnNhd ℂ F Krzyz.Slit.upper)
    (hlim : ∀ t : ℝ, Tendsto F (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 (F₀ t)))
    (t : ℝ) {g : ℂ} (hd : Tendsto (deriv F) (𝓝[Krzyz.Slit.upper] (t : ℂ)) (𝓝 g)) :
    (fun z => F z - F₀ t) =O[𝓝[Krzyz.Slit.upper] (t : ℂ)] (fun z => ‖z - t‖) := by
  have he := (hasFDerivWithinAt_extend ha hlim t hd).mono subset_closure
  apply he.isBigO_sub.norm_right.congr' _ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [extend_of_mem F F₀ hz, extend_ofReal]
end Krzyz.Slit
end


private theorem _krzyz_bridge (h : Krzyz.Conjecture) : type_of% @OMA.S_mo_297054.main := by
  intro f hf hb n hn
  have hcl : Krzyz.Published.Class f :=
    ⟨hf, fun z hz => ⟨norm_pos_iff.mpr (hb z hz).1, (hb z hz).2⟩⟩
  rcases Krzyz.Published.strict_or_zero hn hcl with ha | hz
  · exact (h n hn f ha).1
  · change ‖Krzyz.coeff n f‖ ≤ 2 / Real.exp 1
    rw [hz, norm_zero]
    positivity

namespace OMA.R_mo_297054_R4

def H1 : Prop := Krzyz.Phase._milestoneProp_1

def H2 : Prop := Krzyz.Phase._milestoneProp_1 → Krzyz.Conjecture

theorem main : H1 → H2 → type_of% @OMA.S_mo_297054.main := by
  intro h1 h2
  exact _krzyz_bridge (h2 (@h1))

end OMA.R_mo_297054_R4
