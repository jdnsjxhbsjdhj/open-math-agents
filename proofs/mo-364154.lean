import OMAStatements.S_mo_364154
import Mathlib

open OMA.S_mo_364154

namespace OMAMo364154Proof

private lemma p_ne_zero (p : ℕ) [Fact (Nat.Prime p)] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero

private lemma norm_p (p : ℕ) [Fact (Nat.Prime p)] : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  change (padicNormE (p : ℚ_[p]) : ℝ) = (p : ℝ)⁻¹
  have hp : (p : ℚ_[p]) = ((p : ℚ) : ℚ_[p]) := by push_cast; rfl
  rw [hp, padicNormE.eq_padic_norm', padicNorm.padicNorm_p_of_prime]
  push_cast; rfl

private lemma norm_one_add_of_lt {p : ℕ} [Fact (Nat.Prime p)] {x : ℚ_[p]} (hx : ‖x‖ < 1) :
    ‖(1 : ℚ_[p]) + x‖ = 1 := by
  apply le_antisymm
  · exact (IsUltrametricDist.norm_add_le_max 1 x).trans (max_le norm_one.le hx.le)
  · by_contra hc; push Not at hc
    have h1 : ‖(1 : ℚ_[p])‖ = ‖((1 : ℚ_[p]) + x) + (-x)‖ := by simp
    have h2 := h1 ▸ (IsUltrametricDist.norm_add_le_max ((1 : ℚ_[p]) + x) (-x))
    rw [norm_one, norm_neg] at h2
    linarith [max_lt hc hx]

private lemma norm_p_lt_one (p : ℕ) [Fact (Nat.Prime p)] : ‖(p : ℚ_[p])‖ < 1 := by
  rw [norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)

private lemma norm_lt_one_iff_le_p_inv (p : ℕ) [Fact (Nat.Prime p)] (x : ℚ_[p]) :
    ‖x‖ < 1 ↔ ‖x‖ ≤ (p : ℝ)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp [inv_nonneg]
  · constructor
    · intro h
      have hv : 0 < x.valuation := by
        rw [Padic.norm_eq_zpow_neg_valuation hx] at h
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
        have : (-x.valuation : ℤ) < 0 := by
          by_contra hc; push Not at hc
          have := zpow_le_zpow_right₀ hp1.le hc
          rw [zpow_zero] at this; linarith
        omega
      rw [Padic.norm_eq_zpow_neg_valuation hx]
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
      calc (p : ℝ) ^ (-x.valuation) ≤ (p : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ hp1.le (by omega)
        _ = (p : ℝ)⁻¹ := by simp
    · intro h
      exact lt_of_le_of_lt h (inv_lt_one_of_one_lt₀
        (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt))

private lemma sl2_det_val {p : ℕ} [Fact (Nat.Prime p)] (g : SL2Qp p) :
    g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
  have := Matrix.det_fin_two g.val; rw [g.prop] at this; exact this.symm

private lemma sl2_inv_val {p : ℕ} [Fact (Nat.Prime p)] (g : SL2Qp p) :
    g⁻¹.val = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
  have hd := sl2_det_val g
  have hdet : (!![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] : Matrix (Fin 2) (Fin 2) ℚ_[p]).det = 1 := by
    rw [Matrix.det_fin_two]; simp; linear_combination hd
  let b : SL2Qp p := ⟨!![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0], hdet⟩
  have hba : b * g = 1 := Subtype.ext <| by
    ext i j
    change (b.val * g.val) i j = (1 : Matrix (Fin 2) (Fin 2) ℚ_[p]) i j
    fin_cases i <;> fin_cases j <;>
      simp [b, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hd
    · ring
    · ring
    · linear_combination hd
  exact congr_arg Subtype.val (eq_inv_of_mul_eq_one_left hba).symm

private noncomputable def uPlus {p : ℕ} [Fact (Nat.Prime p)] (r : ℚ_[p]) : SL2Qp p :=
  ⟨!![1, r; 0, 1], by rw [Matrix.det_fin_two]; simp⟩

private noncomputable def uMinus {p : ℕ} [Fact (Nat.Prime p)] (r : ℚ_[p]) : SL2Qp p :=
  ⟨!![1, 0; r, 1], by rw [Matrix.det_fin_two]; simp⟩

private noncomputable def diagSL {p : ℕ} [Fact (Nat.Prime p)] (a : ℚ_[p]ˣ) : SL2Qp p :=
  ⟨!![(a : ℚ_[p]), 0; 0, (a : ℚ_[p])⁻¹], by rw [Matrix.det_fin_two]; simp [a.ne_zero]⟩

private lemma uPlus_mem_I {p : ℕ} [Fact (Nat.Prime p)] {r : ℚ_[p]} (hr : ‖r‖ ≤ 1) :
    uPlus (p := p) r ∈ iwahoriSub p := by
  refine ⟨by simp [uPlus], by simpa [uPlus] using hr, by simp [uPlus], by simp [uPlus]⟩

private lemma uMinus_mem_I {p : ℕ} [Fact (Nat.Prime p)] {r : ℚ_[p]} (hr : ‖r‖ < 1) :
    uMinus (p := p) r ∈ iwahoriSub p := by
  refine ⟨by simp [uMinus], by simp [uMinus], by simpa [uMinus] using hr, by simp [uMinus]⟩

private lemma diag_mem_I {p : ℕ} [Fact (Nat.Prime p)] {a : ℚ_[p]ˣ} (ha : ‖(a : ℚ_[p])‖ = 1) :
    diagSL (p := p) a ∈ iwahoriSub p := by
  refine ⟨by simp [diagSL, ha], by simp [diagSL], by simp [diagSL], ?_⟩
  simp [diagSL, ha]

private lemma diag_mem_N {p : ℕ} [Fact (Nat.Prime p)] (a : ℚ_[p]ˣ) :
    diagSL (p := p) a ∈ monomialSub p :=
  Or.inl ⟨rfl, rfl⟩

private lemma s1_mem_N (p : ℕ) [Fact (Nat.Prime p)] : s1 p ∈ monomialSub p :=
  Or.inr ⟨rfl, rfl⟩

private lemma s0_mem_N (p : ℕ) [Fact (Nat.Prime p)] : s0 p ∈ monomialSub p :=
  Or.inr ⟨rfl, rfl⟩

/-- Outer conjugation `τ g τ⁻¹` by `τ = !![0, -1; p, 0]`, swapping `s₁ ↔ s₀` while fixing `I, N`. -/
private noncomputable def tauConj {p : ℕ} [Fact (Nat.Prime p)] (g : SL2Qp p) : SL2Qp p :=
  ⟨!![g.val 1 1, -(p : ℚ_[p])⁻¹ * g.val 1 0; -(p : ℚ_[p]) * g.val 0 1, g.val 0 0], by
    have hd := sl2_det_val g
    have hp := p_ne_zero p
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hp]; linear_combination hd⟩

private lemma tauConj_mul {p : ℕ} [Fact (Nat.Prime p)] (g h : SL2Qp p) :
    tauConj (g * h) = tauConj g * tauConj h := by
  have hp := p_ne_zero p
  apply Subtype.ext; ext i j
  change _ = ((tauConj g).val * (tauConj h).val) i j
  fin_cases i <;> fin_cases j <;>
    simp [tauConj, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hp] <;> ring

private lemma tauConj_invol {p : ℕ} [Fact (Nat.Prime p)] (g : SL2Qp p) :
    tauConj (tauConj g) = g := by
  have hp := p_ne_zero p
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [tauConj, hp]

private lemma tauConj_s1 (p : ℕ) [Fact (Nat.Prime p)] : tauConj (s1 p) = s0 p := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [tauConj, s1, s0]

private lemma tauConj_mem_I {p : ℕ} [Fact (Nat.Prime p)] (g : SL2Qp p) :
    tauConj g ∈ iwahoriSub p ↔ g ∈ iwahoriSub p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
  have hp_n := norm_p p
  constructor
  · intro ⟨h1, h2, h3, h4⟩
    simp only [tauConj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, norm_mul, norm_neg, norm_inv, hp_n, inv_inv] at h1 h2 h3 h4
    refine ⟨h4, ?_, ?_, h1⟩
    · have h3' : ‖(p : ℚ_[p]) * g.val 0 1‖ ≤ (p : ℝ)⁻¹ :=
        (norm_lt_one_iff_le_p_inv p _).mp (by simpa [norm_mul, norm_neg] using h3)
      rw [norm_mul, hp_n] at h3'
      nlinarith [inv_pos.mpr hp_pos]
    · rw [norm_lt_one_iff_le_p_inv]
      have h2' : (p : ℝ) * ‖g.val 1 0‖ ≤ 1 := h2
      calc ‖g.val 1 0‖ = (p : ℝ)⁻¹ * ((p : ℝ) * ‖g.val 1 0‖) := by field_simp [hp_pos.ne']
        _ ≤ (p : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left h2' (inv_nonneg.mpr hp_pos.le)
        _ = (p : ℝ)⁻¹ := mul_one _
  · intro ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa [tauConj] using h4, ?_, ?_, by simpa [tauConj] using h1⟩
    · simp only [tauConj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_mul, norm_neg, norm_inv, hp_n, inv_inv]
      have h3' := (norm_lt_one_iff_le_p_inv p _).mp h3
      calc (p : ℝ) * ‖g.val 1 0‖ ≤ (p : ℝ) * (p : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left h3' hp_pos.le
        _ = 1 := mul_inv_cancel₀ hp_pos.ne'
    · simp only [tauConj, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_mul, norm_neg, hp_n]
      calc (p : ℝ)⁻¹ * ‖g.val 0 1‖ ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hp_pos.le)
        _ = (p : ℝ)⁻¹ := mul_one _
        _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : Nat.Prime p).one_lt)

private lemma tauConj_mem_N {p : ℕ} [Fact (Nat.Prime p)] (g : SL2Qp p) :
    tauConj g ∈ monomialSub p ↔ g ∈ monomialSub p := by
  have hp := p_ne_zero p
  change ((-(p : ℚ_[p])⁻¹ * g.val 1 0 = 0 ∧ -(p : ℚ_[p]) * g.val 0 1 = 0) ∨
      (g.val 1 1 = 0 ∧ g.val 0 0 = 0)) ↔
    ((g.val 0 1 = 0 ∧ g.val 1 0 = 0) ∨ (g.val 0 0 = 0 ∧ g.val 1 1 = 0))
  simp [hp, and_comm]

private lemma torus_iff {p : ℕ} [Fact (Nat.Prime p)] (g : SL2Qp p) :
    g ∈ iwahoriSub p ⊓ monomialSub p ↔
      g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ ‖g.val 0 0‖ = 1 := by
  constructor
  · rintro ⟨⟨h00, h01, h10, h11⟩, hN⟩
    have hd := sl2_det_val g
    rcases hN with ⟨hb, hc⟩ | ⟨ha, hd0⟩
    · refine ⟨hb, hc, ?_⟩
      rw [hb, hc, mul_zero, sub_zero] at hd
      have hm : ‖g.val 0 0‖ * ‖g.val 1 1‖ = 1 := by rw [← norm_mul, hd, norm_one]
      by_contra hne
      have hlt : ‖g.val 0 0‖ < 1 := lt_of_le_of_ne h00 hne
      have := mul_le_of_le_one_right (norm_nonneg (g.val 0 0)) h11
      linarith
    · exfalso
      rw [ha, hd0, mul_zero, zero_sub] at hd
      have hm : ‖g.val 0 1‖ * ‖g.val 1 0‖ = 1 := by
        rw [← norm_mul, ← norm_neg, hd, norm_one]
      have := lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg (g.val 1 0)) h01) h10
      linarith
  · rintro ⟨hb, hc, ha⟩
    have hd := sl2_det_val g
    rw [hb, hc, mul_zero, sub_zero] at hd
    have h11 : ‖g.val 1 1‖ = 1 := by
      have hm : ‖g.val 0 0‖ * ‖g.val 1 1‖ = 1 := by rw [← norm_mul, hd, norm_one]
      rw [ha, one_mul] at hm; exact hm
    exact ⟨⟨ha.le, by simp [hb], by simp [hc], h11.le⟩, Or.inl ⟨hb, hc⟩⟩

private lemma diag_norm_eq_one_I {p : ℕ} [Fact (Nat.Prime p)] (b : SL2Qp p)
    (hb : b ∈ iwahoriSub p) : ‖b.val 0 0‖ = 1 ∧ ‖b.val 1 1‖ = 1 := by
  have hd := sl2_det_val b
  have hlt : ‖b.val 0 1 * b.val 1 0‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hb.2.1) hb.2.2.1
  have hsum : b.val 0 0 * b.val 1 1 = 1 + b.val 0 1 * b.val 1 0 := by linear_combination hd
  have hprod : ‖b.val 0 0 * b.val 1 1‖ = 1 := by
    rw [hsum]; exact norm_one_add_of_lt hlt
  rw [norm_mul] at hprod
  constructor
  · by_contra hne
    have h0 : ‖b.val 0 0‖ < 1 := lt_of_le_of_ne hb.1 hne
    have := mul_le_of_le_one_right (norm_nonneg (b.val 0 0)) hb.2.2.2
    linarith
  · by_contra hne
    have h1 : ‖b.val 1 1‖ < 1 := lt_of_le_of_ne hb.2.2.2 hne
    have := mul_le_of_le_one_left (norm_nonneg (b.val 1 1)) hb.1
    linarith

private lemma s1_bn_axiom (p : ℕ) [Fact (Nat.Prime p)] (w : SL2Qp p) (hw : w ∈ monomialSub p) :
    leftCosetMul p (s1 p) w ⊆ doubleCoset p w ∪ doubleCoset p (s1 p * w) := by
  rintro g ⟨b, hb, rfl⟩
  obtain ⟨ha1, _⟩ := diag_norm_eq_one_I b hb
  have ha_ne : b.val 0 0 ≠ 0 := by intro h0; simp [h0] at ha1
  let a : ℚ_[p]ˣ := Units.mk0 (b.val 0 0) ha_ne
  let c : ℚ_[p] := b.val 1 0
  let x : ℚ_[p] := b.val 0 1
  let r : ℚ_[p] := x / (a : ℚ_[p])
  have hbfac : b = uMinus (c / (a : ℚ_[p])) * diagSL a * uPlus r := by
    have hd := sl2_det_val b
    apply Subtype.ext; ext i j
    change b.val i j = ((uMinus (c / (a : ℚ_[p]))).val * (diagSL a).val * (uPlus r).val) i j
    fin_cases i <;> fin_cases j <;>
      simp [uMinus, diagSL, uPlus, Matrix.mul_apply, Fin.sum_univ_two, a, c, x, r] <;>
      field_simp [ha_ne]
    · linear_combination hd
  have hconj_m : s1 p * uMinus (c / (a : ℚ_[p])) * (s1 p)⁻¹ = uPlus (-(c / (a : ℚ_[p]))) := by
    apply Subtype.ext; ext i j
    change (((s1 p).val * (uMinus (c / (a : ℚ_[p]))).val) * (s1 p)⁻¹.val) i j = _
    rw [sl2_inv_val]
    fin_cases i <;> fin_cases j <;> simp [s1, uMinus, uPlus, Matrix.mul_apply, Fin.sum_univ_two]
  have hconj_d : s1 p * diagSL a * (s1 p)⁻¹ = diagSL a⁻¹ := by
    apply Subtype.ext; ext i j
    change (((s1 p).val * (diagSL a).val) * (s1 p)⁻¹.val) i j = _
    rw [sl2_inv_val]
    fin_cases i <;> fin_cases j <;> simp [s1, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
  let i0 : SL2Qp p := uPlus (-(c / (a : ℚ_[p]))) * diagSL a⁻¹
  have hi0 : i0 ∈ iwahoriSub p := (iwahoriSub p).mul_mem
    (uPlus_mem_I (by simp [norm_neg, norm_div, a, c, ha1]; exact hb.2.2.1.le))
    (diag_mem_I (by simp [a, ha1]))
  have hred : s1 p * b * w = i0 * (s1 p * uPlus r * w) := by
    rw [hbfac]
    have hstep : s1 p * (uMinus (c / (a : ℚ_[p])) * diagSL a) = i0 * s1 p := by
      have : s1 p * (uMinus (c / (a : ℚ_[p])) * diagSL a) * (s1 p)⁻¹ = i0 := by
        calc s1 p * (uMinus (c / (a : ℚ_[p])) * diagSL a) * (s1 p)⁻¹
            = (s1 p * uMinus (c / (a : ℚ_[p])) * (s1 p)⁻¹) * (s1 p * diagSL a * (s1 p)⁻¹) := by
                group
          _ = i0 := by rw [hconj_m, hconj_d]
      exact eq_mul_of_mul_inv_eq this
    calc s1 p * (uMinus (c / (a : ℚ_[p])) * diagSL a * uPlus r) * w
        = (s1 p * (uMinus (c / (a : ℚ_[p])) * diagSL a)) * uPlus r * w := by group
      _ = i0 * s1 p * uPlus r * w := by rw [hstep]
      _ = i0 * (s1 p * uPlus r * w) := by group
  rw [hred]
  have hr_le : ‖r‖ ≤ 1 := by simp [r, norm_div, x, a, ha1]; exact hb.2.1
  by_cases hr_lt : ‖r‖ < 1
  · right
    have hcu : s1 p * uPlus r * (s1 p)⁻¹ = uMinus (-r) := by
      apply Subtype.ext; ext i j
      change (((s1 p).val * (uPlus r).val) * (s1 p)⁻¹.val) i j = _
      rw [sl2_inv_val]
      fin_cases i <;> fin_cases j <;> simp [s1, uPlus, uMinus, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨i0 * uMinus (-r), (iwahoriSub p).mul_mem hi0 (uMinus_mem_I (by simpa using hr_lt)),
      1, (iwahoriSub p).one_mem, ?_⟩
    have : s1 p * uPlus r = uMinus (-r) * s1 p := eq_mul_of_mul_inv_eq hcu
    rw [mul_one, show s1 p * uPlus r * w = (s1 p * uPlus r) * w from rfl, this]; group
  · have hr1 : ‖r‖ = 1 := le_antisymm hr_le (le_of_not_gt hr_lt)
    have hr_ne : r ≠ 0 := by intro h0; simp [h0] at hr1
    have hfac_u : s1 p * uPlus r = uPlus (-r⁻¹) * diagSL (Units.mk0 r hr_ne)⁻¹ * uMinus r⁻¹ := by
      apply Subtype.ext; ext i j
      change ((s1 p).val * (uPlus r).val) i j =
        ((uPlus (-r⁻¹)).val * (diagSL (Units.mk0 r hr_ne)⁻¹).val * (uMinus r⁻¹).val) i j
      fin_cases i <;> fin_cases j <;>
        simp [s1, uPlus, diagSL, uMinus, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hr_ne] <;> ring
    let i1 : SL2Qp p := i0 * (uPlus (-r⁻¹) * diagSL (Units.mk0 r hr_ne)⁻¹)
    have hi1 : i1 ∈ iwahoriSub p := (iwahoriSub p).mul_mem hi0
      ((iwahoriSub p).mul_mem (uPlus_mem_I (by simp [hr1])) (diag_mem_I (by simp [hr1])))
    have hw_inv : w⁻¹.val = !![w.val 1 1, -w.val 0 1; -w.val 1 0, w.val 0 0] := sl2_inv_val w
    have hdw := sl2_det_val w
    rcases hw with ⟨hw01, hw10⟩ | ⟨hw00, hw11⟩
    · -- w diagonal: w = diag(α, α⁻¹)
      have hαβ : w.val 0 0 * w.val 1 1 = 1 := by rw [hw01, hw10, mul_zero, sub_zero] at hdw; exact hdw
      have hα_ne : w.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
      have hβ : w.val 1 1 = (w.val 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hαβ
      by_cases hnorm : ‖w.val 0 0‖ < 1
      · -- k ≥ 1: put in I * w * I via w⁻¹ uMinus r⁻¹ w = uMinus (α² r⁻¹)
        left
        have hconj : w⁻¹ * uMinus r⁻¹ * w = uMinus (w.val 0 0 * w.val 0 0 * r⁻¹) := by
          apply Subtype.ext; ext i j
          change ((w⁻¹.val * (uMinus r⁻¹).val) * w.val) i j = _
          rw [hw_inv]
          fin_cases i <;> fin_cases j <;>
            simp [uMinus, Matrix.mul_apply, Fin.sum_univ_two, hw01, hw10, hβ] <;> field_simp [hα_ne] <;> ring
        have hmem : uMinus (w.val 0 0 * w.val 0 0 * r⁻¹) ∈ iwahoriSub p :=
          uMinus_mem_I (by
            simp only [norm_mul, norm_inv, hr1, inv_one, mul_one]
            exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hnorm.le) hnorm)
        refine ⟨i1, hi1, uMinus (w.val 0 0 * w.val 0 0 * r⁻¹), hmem, ?_⟩
        rw [← hconj, show s1 p * uPlus r * w = (s1 p * uPlus r) * w from rfl, hfac_u]
        dsimp only [i1]; group
      · -- k ≤ 0: put in I * (s1 w) * I via w⁻¹ uPlus r w = uPlus (α⁻² r)
        right
        have hge : 1 ≤ ‖w.val 0 0‖ := le_of_not_gt hnorm
        have hconj : w⁻¹ * uPlus r * w = uPlus ((w.val 0 0)⁻¹ * (w.val 0 0)⁻¹ * r) := by
          apply Subtype.ext; ext i j
          change ((w⁻¹.val * (uPlus r).val) * w.val) i j = _
          rw [hw_inv]
          fin_cases i <;> fin_cases j <;>
            simp [uPlus, Matrix.mul_apply, Fin.sum_univ_two, hw01, hw10, hβ] <;> field_simp [hα_ne] <;> ring
        have hmem : uPlus ((w.val 0 0)⁻¹ * (w.val 0 0)⁻¹ * r) ∈ iwahoriSub p :=
          uPlus_mem_I (by
            simp only [norm_mul, norm_inv, hr1, mul_one]
            have hi : ‖w.val 0 0‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
            exact mul_le_one₀ hi (inv_nonneg.mpr (norm_nonneg _)) hi)
        refine ⟨i0, hi0, uPlus ((w.val 0 0)⁻¹ * (w.val 0 0)⁻¹ * r), hmem, ?_⟩
        rw [← hconj]; group
    · -- w antidiagonal: w = !![0, -α⁻¹; α, 0]
      have hαβ : w.val 0 1 * w.val 1 0 = -1 := by
        rw [hw00, hw11, mul_zero, zero_sub] at hdw; linear_combination -hdw
      have hα_ne : w.val 1 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hαβ; exact zero_ne_one (by linear_combination -hαβ)
      have hβ : w.val 0 1 = -(w.val 1 0)⁻¹ := eq_neg_of_add_eq_zero_left
        (by
          have : w.val 0 1 * w.val 1 0 + 1 = 0 := by linear_combination hαβ
          field_simp [hα_ne]; linear_combination this)
      by_cases hnorm : ‖w.val 1 0‖ < 1
      · -- k ≥ 1: put in I * (s1 w) * I via w⁻¹ uPlus r w = uMinus (-α² r)
        right
        have hconj : w⁻¹ * uPlus r * w = uMinus (-(w.val 1 0 * w.val 1 0 * r)) := by
          apply Subtype.ext; ext i j
          change ((w⁻¹.val * (uPlus r).val) * w.val) i j = _
          rw [hw_inv]
          fin_cases i <;> fin_cases j <;>
            simp [uPlus, uMinus, Matrix.mul_apply, Fin.sum_univ_two, hw00, hw11, hβ] <;> field_simp [hα_ne] <;> ring
        have hmem : uMinus (-(w.val 1 0 * w.val 1 0 * r)) ∈ iwahoriSub p :=
          uMinus_mem_I (by
            simp only [norm_neg, norm_mul, hr1, mul_one]
            exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hnorm.le) hnorm)
        refine ⟨i0, hi0, uMinus (-(w.val 1 0 * w.val 1 0 * r)), hmem, ?_⟩
        rw [← hconj]; group
      · -- k ≤ 0: put in I * w * I via w⁻¹ uMinus r⁻¹ w = uPlus (-α⁻² r⁻¹)
        left
        have hge : 1 ≤ ‖w.val 1 0‖ := le_of_not_gt hnorm
        have hconj : w⁻¹ * uMinus r⁻¹ * w = uPlus (-((w.val 1 0)⁻¹ * (w.val 1 0)⁻¹ * r⁻¹)) := by
          apply Subtype.ext; ext i j
          change ((w⁻¹.val * (uMinus r⁻¹).val) * w.val) i j = _
          rw [hw_inv]
          fin_cases i <;> fin_cases j <;>
            simp [uPlus, uMinus, Matrix.mul_apply, Fin.sum_univ_two, hw00, hw11, hβ] <;> field_simp [hα_ne] <;> ring
        have hmem : uPlus (-((w.val 1 0)⁻¹ * (w.val 1 0)⁻¹ * r⁻¹)) ∈ iwahoriSub p :=
          uPlus_mem_I (by
            simp only [norm_neg, norm_mul, norm_inv, hr1, inv_one, mul_one]
            have hi : ‖w.val 1 0‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
            exact mul_le_one₀ hi (inv_nonneg.mpr (norm_nonneg _)) hi)
        refine ⟨i1, hi1, uPlus (-((w.val 1 0)⁻¹ * (w.val 1 0)⁻¹ * r⁻¹)), hmem, ?_⟩
        rw [← hconj, show s1 p * uPlus r * w = (s1 p * uPlus r) * w from rfl, hfac_u]
        dsimp only [i1]; group

private lemma s0_bn_axiom (p : ℕ) [Fact (Nat.Prime p)] (w : SL2Qp p) (hw : w ∈ monomialSub p) :
    leftCosetMul p (s0 p) w ⊆ doubleCoset p w ∪ doubleCoset p (s0 p * w) := by
  rintro g ⟨b, hb, rfl⟩
  have hmem := s1_bn_axiom p (tauConj w) ((tauConj_mem_N w).mpr hw)
    ⟨tauConj b, (tauConj_mem_I b).mpr hb, rfl⟩
  rcases hmem with ⟨b1, hb1, b2, hb2, heq⟩ | ⟨b1, hb1, b2, hb2, heq⟩
  · left
    refine ⟨tauConj b1, (tauConj_mem_I b1).mpr hb1, tauConj b2, (tauConj_mem_I b2).mpr hb2, ?_⟩
    have := congr_arg tauConj heq
    simp only [tauConj_mul, tauConj_s1, tauConj_invol] at this
    exact this
  · right
    refine ⟨tauConj b1, (tauConj_mem_I b1).mpr hb1, tauConj b2, (tauConj_mem_I b2).mpr hb2, ?_⟩
    have := congr_arg tauConj heq
    simp only [tauConj_mul, tauConj_s1, tauConj_invol] at this
    exact this

private lemma closure_I_N (p : ℕ) [Fact (Nat.Prime p)] :
    Subgroup.closure ((iwahoriSub p : Set (SL2Qp p)) ∪ (monomialSub p : Set (SL2Qp p))) = ⊤ := by
  set H := Subgroup.closure ((iwahoriSub p : Set (SL2Qp p)) ∪ (monomialSub p : Set (SL2Qp p)))
  have hI : ∀ g ∈ iwahoriSub p, g ∈ H := fun g hg => Subgroup.subset_closure (Or.inl hg)
  have hN : ∀ g ∈ monomialSub p, g ∈ H := fun g hg => Subgroup.subset_closure (Or.inr hg)
  have hdiag : ∀ a : ℚ_[p]ˣ, diagSL (p := p) a ∈ H := fun a => hN _ (diag_mem_N a)
  have huP : ∀ r : ℚ_[p], uPlus (p := p) r ∈ H := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have : uPlus (p := p) 0 = 1 := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp [uPlus]
      rw [this]; exact H.one_mem
    · let k : ℤ := min 0 r.valuation
      let pU : ℚ_[p]ˣ := Units.mk0 ((p : ℚ_[p]) ^ k) (zpow_ne_zero k (p_ne_zero p))
      let r' : ℚ_[p] := (p : ℚ_[p]) ^ (-2 * k) * r
      have hr'_le : ‖r'‖ ≤ 1 := by
        rw [show r' = (p : ℚ_[p]) ^ (-2 * k) * r from rfl, norm_mul, norm_zpow, norm_p,
          Padic.norm_eq_zpow_neg_valuation hr]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
        rw [show ((p : ℝ)⁻¹) ^ (-2 * k) = (p : ℝ) ^ (2 * k) by
          rw [inv_zpow, ← zpow_neg]; congr 1; omega]
        rw [← zpow_add₀ (by linarith : (p : ℝ) ≠ 0)]
        have : 2 * k + -r.valuation ≤ 0 := by omega
        calc (p : ℝ) ^ (2 * k + -r.valuation) ≤ (p : ℝ) ^ (0 : ℤ) :=
              zpow_le_zpow_right₀ hp1.le this
          _ = 1 := zpow_zero _
      have heq : uPlus (p := p) r = diagSL pU * uPlus r' * (diagSL pU)⁻¹ := by
        apply Subtype.ext; ext i j
        change (uPlus r).val i j = ((diagSL pU).val * (uPlus r').val * (diagSL pU)⁻¹.val) i j
        rw [sl2_inv_val]
        fin_cases i <;> fin_cases j <;>
          simp [diagSL, uPlus, Matrix.mul_apply, Fin.sum_univ_two, pU, r']
        · have hpk : (p : ℚ_[p]) ^ k ≠ 0 := zpow_ne_zero k (p_ne_zero p)
          exact (mul_inv_cancel₀ hpk).symm
        · have hpk : (p : ℚ_[p]) ^ k ≠ 0 := zpow_ne_zero k (p_ne_zero p)
          rw [show (p : ℚ_[p]) ^ (2 * k) = (p : ℚ_[p]) ^ k * (p : ℚ_[p]) ^ k by
            rw [← zpow_add₀ (p_ne_zero p), two_mul]]
          field_simp [hpk]
        · have hpk : (p : ℚ_[p]) ^ k ≠ 0 := zpow_ne_zero k (p_ne_zero p)
          exact (inv_mul_cancel₀ hpk).symm
      rw [heq]
      exact H.mul_mem (H.mul_mem (hdiag pU) (hI _ (uPlus_mem_I hr'_le))) (H.inv_mem (hdiag pU))
  rw [eq_top_iff]; intro g _
  by_cases hc : g.val 1 0 = 0
  · have hd := sl2_det_val g; rw [hc, mul_zero, sub_zero] at hd
    have ha_ne : g.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd
    let a : ℚ_[p]ˣ := Units.mk0 (g.val 0 0) ha_ne
    have hfac : g = diagSL a * uPlus (g.val 0 1 / g.val 0 0) := by
      apply Subtype.ext; ext i j
      change g.val i j = ((diagSL a).val * (uPlus (g.val 0 1 / g.val 0 0)).val) i j
      fin_cases i <;> fin_cases j <;>
        simp [diagSL, uPlus, Matrix.mul_apply, Fin.sum_univ_two, a, hc, eq_inv_of_mul_eq_one_right hd]
      exact (mul_div_cancel₀ (g.val 0 1) ha_ne).symm
    rw [hfac]; exact H.mul_mem (hdiag a) (huP _)
  · have hd := sl2_det_val g
    let cU : ℚ_[p]ˣ := Units.mk0 (g.val 1 0) hc
    let x : ℚ_[p] := g.val 1 1 / g.val 1 0
    let y : ℚ_[p] := g.val 0 0 / g.val 1 0
    have hfac : g = uPlus y * diagSL cU⁻¹ * s1 p * uPlus x := by
      apply Subtype.ext; ext i j
      change g.val i j = (((uPlus y).val * (diagSL cU⁻¹).val) * (s1 p).val * (uPlus x).val) i j
      fin_cases i <;> fin_cases j <;>
        simp [uPlus, diagSL, s1, Matrix.mul_apply, Fin.sum_univ_two, cU, x, y] <;>
        field_simp [hc] <;> try linear_combination -hd
    rw [hfac]
    exact H.mul_mem (H.mul_mem (H.mul_mem (huP y) (hdiag cU⁻¹)) (hN _ (s1_mem_N p))) (huP x)

private lemma bruhat_decomp (p : ℕ) [Fact (Nat.Prime p)] (g : SL2Qp p) :
    ∃ w ∈ monomialSub p, g ∈ doubleCoset p w := by
  let U : Set (SL2Qp p) := {x | ∃ w ∈ monomialSub p, x ∈ doubleCoset p w}
  have h1 : (1 : SL2Qp p) ∈ U := ⟨1, (monomialSub p).one_mem, 1, (iwahoriSub p).one_mem,
    1, (iwahoriSub p).one_mem, by simp⟩
  have hmul_I : ∀ b ∈ iwahoriSub p, ∀ x ∈ U, b * x ∈ U := by
    rintro b hb x ⟨w, hw, b1, hb1, b2, hb2, rfl⟩
    exact ⟨w, hw, b * b1, (iwahoriSub p).mul_mem hb hb1, b2, hb2, by group⟩
  have hmul_s : ∀ s ∈ ({s0 p, s1 p} : Set (SL2Qp p)), ∀ x ∈ U, s * x ∈ U := by
    rintro s hs x ⟨w, hw, b1, hb1, b2, hb2, rfl⟩
    have hbn : s * b1 * w ∈ doubleCoset p w ∪ doubleCoset p (s * w) := by
      rcases hs with rfl | rfl
      · exact s0_bn_axiom p w hw ⟨b1, hb1, rfl⟩
      · exact s1_bn_axiom p w hw ⟨b1, hb1, rfl⟩
    have hsN : s ∈ monomialSub p := by
      rcases hs with rfl | rfl; exact s0_mem_N p; exact s1_mem_N p
    rcases hbn with ⟨c1, hc1, c2, hc2, heq⟩ | ⟨c1, hc1, c2, hc2, heq⟩
    · refine ⟨w, hw, c1, hc1, c2 * b2, (iwahoriSub p).mul_mem hc2 hb2, ?_⟩
      calc s * (b1 * w * b2) = (s * b1 * w) * b2 := by group
        _ = (c1 * w * c2) * b2 := by rw [heq]
        _ = c1 * w * (c2 * b2) := by group
    · refine ⟨s * w, (monomialSub p).mul_mem hsN hw, c1, hc1, c2 * b2, (iwahoriSub p).mul_mem hc2 hb2, ?_⟩
      calc s * (b1 * w * b2) = (s * b1 * w) * b2 := by group
        _ = (c1 * (s * w) * c2) * b2 := by rw [heq]
        _ = c1 * (s * w) * (c2 * b2) := by group
  have hmul_N : ∀ n ∈ monomialSub p, ∀ x ∈ U, n * x ∈ U := by
    intro n hn x hx
    have hmul_T : ∀ t ∈ iwahoriSub p ⊓ monomialSub p, ∀ y ∈ U, t * y ∈ U :=
      fun t ht y hy => hmul_I t ht.1 y hy
    have hpow_mem : ∀ k : ℤ, ∀ y ∈ U, (s1 p * s0 p) ^ k * y ∈ U := by
      intro k
      induction k using Int.induction_on with
      | zero => intro y hy; simpa using hy
      | succ m ih =>
        intro y hy
        rw [show (s1 p * s0 p) ^ ((m : ℤ) + 1) * y = s1 p * (s0 p * ((s1 p * s0 p) ^ (m : ℤ) * y)) by
          rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by omega, zpow_add, zpow_one]; group]
        exact hmul_s _ (Or.inr rfl) _ (hmul_s _ (Or.inl rfl) _ (ih y hy))
      | pred m ih =>
        intro y hy
        have hinv_s : ∀ s ∈ ({s0 p, s1 p} : Set (SL2Qp p)), ∀ z ∈ U, s⁻¹ * z ∈ U := by
          intro s hs z hz
          have hs2 : s ^ 2 ∈ iwahoriSub p := by
            rcases hs with rfl | rfl
            · rw [sq]; exact ((torus_iff _).mpr ⟨
                by change ((s0 p).val * (s0 p).val) 0 1 = 0; simp [s0, Matrix.mul_apply, Fin.sum_univ_two, p_ne_zero p],
                by change ((s0 p).val * (s0 p).val) 1 0 = 0; simp [s0, Matrix.mul_apply, Fin.sum_univ_two, p_ne_zero p],
                by change ‖((s0 p).val * (s0 p).val) 0 0‖ = 1; simp [s0, Matrix.mul_apply, Fin.sum_univ_two, p_ne_zero p]⟩).1
            · rw [sq]; exact ((torus_iff _).mpr ⟨
                by change ((s1 p).val * (s1 p).val) 0 1 = 0; simp [s1, Matrix.mul_apply, Fin.sum_univ_two],
                by change ((s1 p).val * (s1 p).val) 1 0 = 0; simp [s1, Matrix.mul_apply, Fin.sum_univ_two],
                by change ‖((s1 p).val * (s1 p).val) 0 0‖ = 1; simp [s1, Matrix.mul_apply, Fin.sum_univ_two]⟩).1
          have hseq : s⁻¹ = (s ^ 2)⁻¹ * s := by group
          rw [hseq, mul_assoc]
          exact hmul_I _ ((iwahoriSub p).inv_mem hs2) _ (hmul_s s hs z hz)
        rw [show (s1 p * s0 p) ^ (-(m : ℤ) - 1) * y = (s0 p)⁻¹ * ((s1 p)⁻¹ * ((s1 p * s0 p) ^ (-(m : ℤ)) * y)) by
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
          have hcomm : (s1 p * s0 p) ^ (-(m : ℤ)) * (s1 p * s0 p)⁻¹ =
              (s1 p * s0 p)⁻¹ * (s1 p * s0 p) ^ (-(m : ℤ)) := by
            rw [← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
          rw [hcomm, mul_inv_rev]; group]
        exact hinv_s _ (Or.inl rfl) _ (hinv_s _ (Or.inr rfl) _ (ih y hy))
    have hdiag_fac : ∀ a : ℚ_[p]ˣ, diagSL (p := p) a =
        diagSL (Units.mk0 ((a : ℚ_[p]) * (-(p : ℚ_[p])) ^ (-(a : ℚ_[p]).valuation))
          (mul_ne_zero a.ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr (p_ne_zero p))))) *
        (s1 p * s0 p) ^ (a : ℚ_[p]).valuation := by
      intro a
      have hp := p_ne_zero p
      have hs10 : s1 p * s0 p = diagSL (Units.mk0 (-(p : ℚ_[p])) (neg_ne_zero.mpr hp)) := by
        apply Subtype.ext; ext i j
        change ((s1 p).val * (s0 p).val) i j = _
        fin_cases i <;> fin_cases j <;> simp [s1, s0, diagSL, Matrix.mul_apply, Fin.sum_univ_two, hp]
      have hmul_d : ∀ u v : ℚ_[p]ˣ, diagSL (p := p) u * diagSL (p := p) v = diagSL (p := p) (u * v) := by
        intro u v; apply Subtype.ext; ext i j
        change ((diagSL u).val * (diagSL v).val) i j = (diagSL (u * v)).val i j
        fin_cases i <;> fin_cases j <;> simp [diagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      have hpow_d : ∀ (u : ℚ_[p]ˣ) (k : ℤ), (diagSL (p := p) u) ^ k = diagSL (p := p) (u ^ k) := by
        intro u k
        have hone : diagSL (p := p) (1 : ℚ_[p]ˣ) = 1 := Subtype.ext <| by
          ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL]
        have hinv : (diagSL (p := p) u)⁻¹ = diagSL (p := p) u⁻¹ :=
          (eq_inv_of_mul_eq_one_left (show diagSL (p := p) u⁻¹ * diagSL (p := p) u = 1 by
            rw [hmul_d, inv_mul_cancel, hone])).symm
        induction k using Int.induction_on with
        | zero => simp [hone]
        | succ m ih => rw [zpow_add_one, ih, hmul_d, zpow_add_one]
        | pred m ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, hinv, hmul_d, zpow_add, zpow_neg_one]
      rw [hs10, hpow_d, hmul_d]
      apply Subtype.ext; ext i j
      have hnp : -(p : ℚ_[p]) ≠ 0 := neg_ne_zero.mpr hp
      fin_cases i <;> fin_cases j <;>
        simp [diagSL, Units.val_zpow_eq_zpow_val]
      · rw [mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hnp), mul_one]
      · rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hnp), one_mul]
    have hdu_T : ∀ a : ℚ_[p]ˣ, diagSL (p := p)
        (Units.mk0 ((a : ℚ_[p]) * (-(p : ℚ_[p])) ^ (-(a : ℚ_[p]).valuation))
          (mul_ne_zero a.ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr (p_ne_zero p))))) ∈ iwahoriSub p ⊓ monomialSub p := by
      intro a; rw [torus_iff]; refine ⟨rfl, rfl, ?_⟩
      simp only [diagSL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Units.val_mk0, norm_mul, norm_zpow, norm_neg, norm_p, Padic.norm_eq_zpow_neg_valuation a.ne_zero]
      rw [show ((p : ℝ)⁻¹) ^ (-(a : ℚ_[p]).valuation) = (p : ℝ) ^ ((a : ℚ_[p]).valuation) by
        rw [inv_zpow, ← zpow_neg, neg_neg]]
      rw [← zpow_add₀ (by exact_mod_cast (Fact.out : Nat.Prime p).ne_zero : (p : ℝ) ≠ 0),
        neg_add_cancel, zpow_zero]
    have hdn := sl2_det_val n
    rcases hn with ⟨h01, h10⟩ | ⟨h00, h11⟩
    · rw [h01, h10, mul_zero, sub_zero] at hdn
      let a : ℚ_[p]ˣ := Units.mk0 (n.val 0 0) (left_ne_zero_of_mul_eq_one hdn)
      have hn_eq : n = diagSL a := by
        apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
          simp [diagSL, a, h01, h10, eq_inv_of_mul_eq_one_right hdn]
      rw [hn_eq, hdiag_fac a, mul_assoc]
      exact hmul_T _ (hdu_T a) _ (hpow_mem _ x hx)
    · rw [h00, h11, mul_zero, zero_sub] at hdn
      have hn10 : n.val 1 0 ≠ 0 := by intro h0; rw [h0, mul_zero, neg_zero] at hdn; exact zero_ne_one hdn
      let a : ℚ_[p]ˣ := Units.mk0 (n.val 1 0) hn10
      have hn_eq : n = s1 p * diagSL a := by
        apply Subtype.ext; ext i j
        change n.val i j = ((s1 p).val * (diagSL a).val) i j
        fin_cases i <;> fin_cases j <;>
          simp [s1, diagSL, a, Matrix.mul_apply, Fin.sum_univ_two, h00, h11]
        have : n.val 0 1 * n.val 1 0 + 1 = 0 := by linear_combination -hdn
        exact eq_neg_of_add_eq_zero_left (by field_simp [a.ne_zero]; linear_combination this)
      rw [hn_eq, mul_assoc, hdiag_fac a, mul_assoc]
      exact hmul_s _ (Or.inr rfl) _ (hmul_T _ (hdu_T a) _ (hpow_mem _ x hx))
  -- Clean subgroup induction using symmetric generating set
  have hleft : ∀ y : SL2Qp p, y ∈ Subgroup.closure ((iwahoriSub p : Set (SL2Qp p)) ∪ (monomialSub p : Set (SL2Qp p))) →
      ∀ x ∈ U, y * x ∈ U := by
    intro y hy
    exact Subgroup.closure_induction (p := fun y _ => (∀ x ∈ U, y * x ∈ U) ∧ (∀ x ∈ U, y⁻¹ * x ∈ U))
      (fun y hy => by
        rcases hy with hyI | hyN
        · exact ⟨hmul_I y hyI, hmul_I y⁻¹ ((iwahoriSub p).inv_mem hyI)⟩
        · exact ⟨hmul_N y hyN, hmul_N y⁻¹ ((monomialSub p).inv_mem hyN)⟩)
      ⟨fun x hx => by simpa using hx, fun x hx => by simpa using hx⟩
      (fun a b _ _ ha hb => ⟨fun x hx => by rw [mul_assoc]; exact ha.1 _ (hb.1 x hx),
        fun x hx => by rw [mul_inv_rev, mul_assoc]; exact hb.2 _ (ha.2 x hx)⟩)
      (fun a _ ha => ⟨ha.2, fun x hx => by simpa using ha.1 x hx⟩)
      hy |>.1
  have hmem := hleft g (by rw [closure_I_N p]; trivial) 1 h1
  rwa [mul_one] at hmem

private lemma proP_normal (p : ℕ) [Fact (Nat.Prime p)] :
    ∀ g ∈ iwahoriSub p, ∀ x ∈ iwahoriProP p, g * x * g⁻¹ ∈ iwahoriProP p := by
  intro g hg x ⟨hxI, hx00, hx11⟩
  refine ⟨(iwahoriSub p).mul_mem ((iwahoriSub p).mul_mem hg hxI) ((iwahoriSub p).inv_mem hg), ?_, ?_⟩
  · have hgi := sl2_inv_val g
    have hd := sl2_det_val g
    have hval : (g * x * g⁻¹).val 0 0 - 1 =
        g.val 0 0 * g.val 1 1 * (x.val 0 0 - 1) -
        g.val 0 1 * g.val 1 0 * (x.val 1 1 - 1) -
        g.val 0 0 * g.val 1 0 * x.val 0 1 +
        g.val 0 1 * g.val 1 1 * x.val 1 0 := by
      change (((g.val * x.val) * g⁻¹.val) 0 0) - 1 = _
      rw [hgi]; simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hd
    rw [hval]
    have h1 : ‖g.val 0 0 * g.val 1 1 * (x.val 0 0 - 1)‖ < 1 := by
      rw [norm_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ hg.1 (norm_nonneg _) hg.2.2.2)) hx00
    have h2 : ‖g.val 0 1 * g.val 1 0 * (x.val 1 1 - 1)‖ < 1 := by
      rw [norm_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ hg.2.1 (norm_nonneg _) hg.2.2.1.le)) hx11
    have h3 : ‖g.val 0 0 * g.val 1 0 * x.val 0 1‖ < 1 := by
      rw [norm_mul, norm_mul]
      have h3a : ‖g.val 0 0‖ * ‖g.val 1 0‖ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hg.1) hg.2.2.1
      exact lt_of_le_of_lt (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hxI.2.1) h3a
    have h4 : ‖g.val 0 1 * g.val 1 1 * x.val 1 0‖ < 1 := by
      rw [norm_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ hg.2.1 (norm_nonneg _) hg.2.2.2)) hxI.2.2.1
    have hnorm_sub : ∀ a b : ℚ_[p], ‖a‖ < 1 → ‖b‖ < 1 → ‖a - b‖ < 1 := fun a b ha hb => by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max a (-b)).trans_lt (max_lt ha (by simpa using hb))
    exact hnorm_sub _ _ (hnorm_sub _ _ h1 h2) h3 |> fun h =>
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h4)
  · have hgi := sl2_inv_val g
    have hd := sl2_det_val g
    have hval : (g * x * g⁻¹).val 1 1 - 1 =
        g.val 0 0 * g.val 1 1 * (x.val 1 1 - 1) -
        g.val 0 1 * g.val 1 0 * (x.val 0 0 - 1) +
        g.val 0 0 * g.val 1 0 * x.val 0 1 -
        g.val 0 1 * g.val 1 1 * x.val 1 0 := by
      change (((g.val * x.val) * g⁻¹.val) 1 1) - 1 = _
      rw [hgi]; simp [Matrix.mul_apply, Fin.sum_univ_two]; linear_combination hd
    rw [hval]
    have h1 : ‖g.val 0 0 * g.val 1 1 * (x.val 1 1 - 1)‖ < 1 := by
      rw [norm_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ hg.1 (norm_nonneg _) hg.2.2.2)) hx11
    have h2 : ‖g.val 0 1 * g.val 1 0 * (x.val 0 0 - 1)‖ < 1 := by
      rw [norm_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ hg.2.1 (norm_nonneg _) hg.2.2.1.le)) hx00
    have h3 : ‖g.val 0 0 * g.val 1 0 * x.val 0 1‖ < 1 := by
      rw [norm_mul, norm_mul]
      have h3a : ‖g.val 0 0‖ * ‖g.val 1 0‖ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hg.1) hg.2.2.1
      exact lt_of_le_of_lt (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hxI.2.1) h3a
    have h4 : ‖g.val 0 1 * g.val 1 1 * x.val 1 0‖ < 1 := by
      rw [norm_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
        (mul_le_one₀ hg.2.1 (norm_nonneg _) hg.2.2.2)) hxI.2.2.1
    have hnorm_sub : ∀ a b : ℚ_[p], ‖a‖ < 1 → ‖b‖ < 1 → ‖a - b‖ < 1 := fun a b ha hb => by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max a (-b)).trans_lt (max_lt ha (by simpa using hb))
    exact hnorm_sub _ _ ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hnorm_sub _ _ h1 h2) h3)) h4

private lemma quot_iso (p : ℕ) [Fact (Nat.Prime p)] (hNorm : ((iwahoriProP p).subgroupOf (iwahoriSub p)).Normal) :
    Nonempty ((iwahoriSub p ⧸ (iwahoriProP p).subgroupOf (iwahoriSub p)) ≃* (ZMod p)ˣ) := by
  have htoZ_norm : ∀ (z : ℤ_[p]), PadicInt.toZMod z = 0 ↔ ‖(z : ℚ_[p])‖ < 1 := fun z => by
    have h1 : PadicInt.toZMod z = 0 ↔ z ∈ Ideal.span {(p : ℤ_[p])} := by
      rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    rw [h1, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]; rfl
  let g00 (g : iwahoriSub p) : ℤ_[p] := ⟨(g.val : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 0, g.prop.1⟩
  let g11 (g : iwahoriSub p) : ℤ_[p] := ⟨(g.val : Matrix (Fin 2) (Fin 2) ℚ_[p]) 1 1, g.prop.2.2.2⟩
  let φ00 (g : iwahoriSub p) : ZMod p := PadicInt.toZMod (g00 g)
  let φ11 (g : iwahoriSub p) : ZMod p := PadicInt.toZMod (g11 g)
  have hmul00 : ∀ g h : iwahoriSub p, φ00 (g * h) = φ00 g * φ00 h := by
    intro g h
    have hdiff : PadicInt.toZMod (g00 (g * h) - g00 g * g00 h) = 0 := by
      rw [htoZ_norm]
      have : ((g * h).val.val 0 0 - g.val.val 0 0 * h.val.val 0 0) = g.val.val 0 1 * h.val.val 1 0 := by
        change (g.val.val * h.val.val) 0 0 - _ = _; simp [Matrix.mul_apply, Fin.sum_univ_two]
      change ‖(g * h).val.val 0 0 - g.val.val 0 0 * h.val.val 0 0‖ < 1
      rw [this, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) g.prop.2.1) h.prop.2.2.1
    have hsub := RingHom.map_sub (PadicInt.toZMod (p := p)) (g00 (g * h)) (g00 g * g00 h)
    have hm := RingHom.map_mul (PadicInt.toZMod (p := p)) (g00 g) (g00 h)
    exact sub_eq_zero.mp (by rw [← hm, ← hsub]; exact hdiff)
  have hmul1 : ∀ g : iwahoriSub p, φ00 g * φ11 g = 1 := by
    intro g
    have hdiff : PadicInt.toZMod (g00 g * g11 g - 1) = 0 := by
      rw [htoZ_norm]
      have hd := sl2_det_val g.val
      change ‖g.val.val 0 0 * g.val.val 1 1 - 1‖ < 1
      rw [show g.val.val 0 0 * g.val.val 1 1 - 1 = g.val.val 0 1 * g.val.val 1 0 by linear_combination hd, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) g.prop.2.1) g.prop.2.2.1
    have hsub := RingHom.map_sub (PadicInt.toZMod (p := p)) (g00 g * g11 g) 1
    have hm := RingHom.map_mul (PadicInt.toZMod (p := p)) (g00 g) (g11 g)
    have ho := RingHom.map_one (PadicInt.toZMod (p := p))
    exact sub_eq_zero.mp (by rw [← ho, ← hm, ← hsub]; exact hdiff)
  let φ : iwahoriSub p →* (ZMod p)ˣ :=
    { toFun := fun g => Units.mkOfMulEqOne (φ00 g) (φ11 g) (hmul1 g)
      map_one' := Units.ext (by change PadicInt.toZMod (1 : ℤ_[p]) = 1; exact map_one _)
      map_mul' := fun g h => Units.ext (hmul00 g h) }
  have hsurj : Function.Surjective φ := by
    intro u
    let z : ℤ_[p] := (u.val.val : ℤ_[p])
    have hz_map : PadicInt.toZMod z = (u : ZMod p) := by simp [z]
    have hz_norm : ‖z‖ = 1 := by
      by_contra hne
      have hlt : ‖z‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one z) hne
      have h0 : PadicInt.toZMod z = 0 := (htoZ_norm z).mpr hlt
      rw [hz_map] at h0; exact u.ne_zero h0
    let zU : ℚ_[p]ˣ := Units.mk0 (z : ℚ_[p]) (by intro h0; change ‖(z : ℚ_[p])‖ = 1 at hz_norm; simp [h0] at hz_norm)
    refine ⟨⟨diagSL zU, diag_mem_I (by simpa [zU] using hz_norm)⟩, Units.ext hz_map⟩
  have hker : φ.ker = (iwahoriProP p).subgroupOf (iwahoriSub p) := by
    ext g; constructor
    · intro hg
      have h00_1 : φ00 g = 1 := congr_arg Units.val hg
      have h11_1 : φ11 g = 1 := by
        have := hmul1 g; rw [h00_1, one_mul] at this; exact this
      refine ⟨g.prop, ?_, ?_⟩
      · have h0 : PadicInt.toZMod (g00 g - 1) = 0 := by
          rw [RingHom.map_sub, RingHom.map_one]; exact sub_eq_zero.mpr h00_1
        exact (htoZ_norm (g00 g - 1)).mp h0
      · have h0 : PadicInt.toZMod (g11 g - 1) = 0 := by
          rw [RingHom.map_sub, RingHom.map_one]; exact sub_eq_zero.mpr h11_1
        exact (htoZ_norm (g11 g - 1)).mp h0
    · rintro ⟨_, h00, _⟩
      apply Units.ext; change φ00 g = 1
      have h0 : PadicInt.toZMod (g00 g - 1) = 0 := (htoZ_norm (g00 g - 1)).mpr h00
      rw [RingHom.map_sub, RingHom.map_one] at h0; exact sub_eq_zero.mp h0
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)⟩

private lemma normalizer_eq_I (p : ℕ) [Fact (Nat.Prime p)] (g : SL2Qp p) :
    (∀ x : SL2Qp p, x ∈ iwahoriProP p ↔ g * x * g⁻¹ ∈ iwahoriProP p) ↔ g ∈ iwahoriSub p := by
  constructor
  · intro hg
    obtain ⟨w, hw, b1, hb1, b2, hb2, rfl⟩ := bruhat_decomp p g
    have hN_I : ∀ h ∈ iwahoriSub p, ∀ x : SL2Qp p, x ∈ iwahoriProP p ↔ h * x * h⁻¹ ∈ iwahoriProP p := by
      intro h hh x; constructor
      · exact proP_normal p h hh x
      · intro hx
        have := proP_normal p h⁻¹ ((iwahoriSub p).inv_mem hh) _ hx
        simpa [mul_assoc] using this
    have hw_norm : ∀ x : SL2Qp p, x ∈ iwahoriProP p → w * x * w⁻¹ ∈ iwahoriProP p := by
      intro x hx
      have h0x : b2⁻¹ * x * b2 ∈ iwahoriProP p := by
        simpa [inv_inv] using (hN_I b2⁻¹ ((iwahoriSub p).inv_mem hb2) x).mp hx
      have h1 := (hg (b2⁻¹ * x * b2)).mp h0x
      have h2 := (hN_I b1⁻¹ ((iwahoriSub p).inv_mem hb1) _).mp h1
      have heq : b1⁻¹ * ((b1 * w * b2) * (b2⁻¹ * x * b2) * (b1 * w * b2)⁻¹) * (b1⁻¹)⁻¹ = w * x * w⁻¹ := by group
      rw [heq] at h2; exact h2
    have hu1 : uPlus (p := p) 1 ∈ iwahoriProP p :=
      ⟨uPlus_mem_I (by simp), by simp [uPlus], by simp [uPlus]⟩
    have hu2 : uMinus (p := p) (p : ℚ_[p]) ∈ iwahoriProP p :=
      ⟨uMinus_mem_I (norm_p_lt_one p), by simp [uMinus], by simp [uMinus]⟩
    have hw1 := (hw_norm _ hu1).1
    have hw2 := (hw_norm _ hu2).1
    have hw_inv := sl2_inv_val w
    have hdw := sl2_det_val w
    have hw_in_I : w ∈ iwahoriSub p := by
      rcases hw with ⟨hw01, hw10⟩ | ⟨hw00, hw11⟩
      · have hαβ : w.val 0 0 * w.val 1 1 = 1 := by rw [hw01, hw10, mul_zero, sub_zero] at hdw; exact hdw
        have hα_ne : w.val 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hαβ
        have hβ := eq_inv_of_mul_eq_one_right hαβ
        have h01 : ‖(w.val 0 0) ^ 2‖ ≤ 1 := by
          have := hw1.2.1
          change ‖((w.val * (uPlus (p := p) 1).val) * w⁻¹.val) 0 1‖ ≤ 1 at this
          rw [hw_inv] at this
          have hv : ((w.val * (uPlus (p := p) 1).val) * !![w.val 1 1, -w.val 0 1; -w.val 1 0, w.val 0 0]) 0 1 =
              (w.val 0 0) ^ 2 := by
            simp [uPlus, Matrix.mul_apply, Fin.sum_univ_two, hw01, hw10, sq]
          rw [hv] at this; exact this
        have h10 : ‖(w.val 0 0)⁻¹ * (w.val 0 0)⁻¹ * (p : ℚ_[p])‖ < 1 := by
          have := hw2.2.2.1
          change ‖((w.val * (uMinus (p := p) (p : ℚ_[p])).val) * w⁻¹.val) 1 0‖ < 1 at this
          rw [hw_inv] at this
          have hv : ((w.val * (uMinus (p := p) (p : ℚ_[p])).val) * !![w.val 1 1, -w.val 0 1; -w.val 1 0, w.val 0 0]) 1 0 =
              (w.val 0 0)⁻¹ * (w.val 0 0)⁻¹ * (p : ℚ_[p]) := by
            simp [uMinus, Matrix.mul_apply, Fin.sum_univ_two, hw01, hw10, hβ]; ring
          rw [hv] at this; exact this
        have hle1 : ‖w.val 0 0‖ ≤ 1 := by
          rw [sq, norm_mul] at h01; nlinarith [norm_nonneg (w.val 0 0)]
        have hge1 : 1 ≤ ‖w.val 0 0‖ := by
          have h10' := (norm_lt_one_iff_le_p_inv p _).mp h10
          rw [norm_mul, norm_mul, norm_inv, norm_p] at h10'
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
          have : ‖w.val 0 0‖⁻¹ * ‖w.val 0 0‖⁻¹ ≤ 1 := by nlinarith [inv_pos.mpr hp_pos]
          have hpos : 0 < ‖w.val 0 0‖ := norm_pos_iff.mpr hα_ne
          by_contra hc; push Not at hc
          have : 1 < ‖w.val 0 0‖⁻¹ := one_lt_inv₀ hpos |>.mpr hc
          nlinarith
        exact ((torus_iff w).mpr ⟨hw01, hw10, le_antisymm hle1 hge1⟩).1
      · exfalso
        have hαβ : w.val 0 1 * w.val 1 0 = -1 := by
          rw [hw00, hw11, mul_zero, zero_sub] at hdw; linear_combination -hdw
        have hα_ne : w.val 1 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hαβ; exact zero_ne_one (by linear_combination -hαβ)
        have hβ : w.val 0 1 = -(w.val 1 0)⁻¹ := eq_neg_of_add_eq_zero_left
          (by field_simp [hα_ne]; linear_combination hαβ)
        have h2 : ‖-(w.val 1 0)⁻¹ * (w.val 1 0)⁻¹ * (p : ℚ_[p])‖ ≤ 1 := by
          have := hw2.2.1
          change ‖((w.val * (uMinus (p : ℚ_[p])).val) * w⁻¹.val) 0 1‖ ≤ 1 at this
          rw [hw_inv] at this
          have hval : ((w.val * (uMinus (p : ℚ_[p])).val) * !![w.val 1 1, -w.val 0 1; -w.val 1 0, w.val 0 0]) 0 1 =
              -(w.val 1 0)⁻¹ * (w.val 1 0)⁻¹ * (p : ℚ_[p]) := by
            simp [uMinus, Matrix.mul_apply, Fin.sum_univ_two, hw00, hw11, hβ]; ring
          rw [← hval]; exact this
        have h10' : ((w.val * (uPlus (p := p) 1).val) * !![w.val 1 1, -w.val 0 1; -w.val 1 0, w.val 0 0]) 1 0 = -(w.val 1 0 * w.val 1 0) := by
          simp [uPlus, Matrix.mul_apply, Fin.sum_univ_two, hw00, hw11]
        have hlt := hw1.2.2.1
        change ‖((w.val * (uPlus (p := p) 1).val) * w⁻¹.val) 1 0‖ < 1 at hlt
        rw [hw_inv, h10', norm_neg, norm_mul] at hlt
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).pos
        have hα_lt : ‖w.val 1 0‖ < 1 := by nlinarith [norm_nonneg (w.val 1 0)]
        have hv : 1 ≤ (w.val 1 0).valuation := by
          rw [Padic.norm_eq_zpow_neg_valuation hα_ne] at hα_lt
          have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
          by_contra hc; push Not at hc
          have := zpow_le_zpow_right₀ hp1.le (show (0 : ℤ) ≤ -(w.val 1 0).valuation by omega)
          rw [zpow_zero] at this; linarith
        have h2' : ‖(w.val 1 0)⁻¹ * (w.val 1 0)⁻¹ * (p : ℚ_[p])‖ ≤ 1 := by
          simpa [norm_mul, norm_neg, norm_inv] using h2
        rw [norm_mul, norm_mul, norm_inv, norm_p, Padic.norm_eq_zpow_neg_valuation hα_ne] at h2'
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
        rw [show ((p : ℝ) ^ (-(w.val 1 0).valuation))⁻¹ = (p : ℝ) ^ ((w.val 1 0).valuation) by
          rw [← zpow_neg, neg_neg],
          show (p : ℝ)⁻¹ = (p : ℝ) ^ (-1 : ℤ) by simp,
          ← zpow_add₀ hp_pos.ne', ← zpow_add₀ hp_pos.ne'] at h2'
        have hpos_e : (0 : ℤ) < (w.val 1 0).valuation + (w.val 1 0).valuation + -1 := by omega
        have := zpow_lt_zpow_right₀ hp1 hpos_e
        rw [zpow_zero] at this; linarith
    exact (iwahoriSub p).mul_mem ((iwahoriSub p).mul_mem hb1 hw_in_I) hb2
  · intro hg x; constructor
    · exact proP_normal p g hg x
    · intro hx
      have := proP_normal p g⁻¹ ((iwahoriSub p).inv_mem hg) _ hx
      simpa [mul_assoc] using this

end OMAMo364154Proof

theorem OMA.solution : type_of% @OMA.S_mo_364154.main := by
  intro p _
  refine ⟨OMAMo364154Proof.torus_iff, ?_, OMAMo364154Proof.s0_mem_N p,
    OMAMo364154Proof.s1_mem_N p, ?_, ?_, ?_, OMAMo364154Proof.closure_I_N p,
    ?_, ?_, OMAMo364154Proof.bruhat_decomp p, OMAMo364154Proof.proP_normal p,
    fun hN => OMAMo364154Proof.quot_iso p hN, OMAMo364154Proof.normalizer_eq_I p⟩
  · intro w hw t ht
    rw [OMAMo364154Proof.torus_iff] at ht ⊢
    rcases ht with ⟨ht01, ht10, ht00⟩
    have hwi := OMAMo364154Proof.sl2_inv_val w
    have hdw := OMAMo364154Proof.sl2_det_val w
    have hdt := OMAMo364154Proof.sl2_det_val t
    rw [ht01, ht10, mul_zero, sub_zero] at hdt
    have ht11 : t.val 1 1 = (t.val 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdt
    rcases hw with ⟨hw01, hw10⟩ | ⟨hw00, hw11⟩
    · rw [hw01, hw10, mul_zero, sub_zero] at hdw
      have ha_ne := left_ne_zero_of_mul_eq_one hdw
      have hβ := eq_inv_of_mul_eq_one_right hdw
      refine ⟨?_, ?_, ?_⟩
      · change ((w.val * t.val) * w⁻¹.val) 0 1 = 0
        rw [hwi]; simp [Matrix.mul_apply, Fin.sum_univ_two, hw01, hw10, ht01, ht10, hβ]
      · change ((w.val * t.val) * w⁻¹.val) 1 0 = 0
        rw [hwi]; simp [Matrix.mul_apply, Fin.sum_univ_two, hw01, hw10, ht01, ht10, hβ]
      · change ‖((w.val * t.val) * w⁻¹.val) 0 0‖ = 1
        rw [hwi]; simp [Matrix.mul_apply, Fin.sum_univ_two, hw01, hw10, ht01, ht10, hβ, ht00, ha_ne]
    · rw [hw00, hw11, mul_zero, zero_sub] at hdw
      have ha_ne : w.val 1 0 ≠ 0 := by intro h0; rw [h0, mul_zero, neg_zero] at hdw; exact zero_ne_one hdw
      have hβ : w.val 0 1 = -(w.val 1 0)⁻¹ := eq_neg_of_add_eq_zero_left
        (by field_simp [ha_ne]; linear_combination -hdw)
      refine ⟨?_, ?_, ?_⟩
      · change ((w.val * t.val) * w⁻¹.val) 0 1 = 0
        rw [hwi]; simp [Matrix.mul_apply, Fin.sum_univ_two, hw00, hw11, ht01, ht10, hβ]
      · change ((w.val * t.val) * w⁻¹.val) 1 0 = 0
        rw [hwi]; simp [Matrix.mul_apply, Fin.sum_univ_two, hw00, hw11, ht01, ht10, hβ]
      · change ‖((w.val * t.val) * w⁻¹.val) 0 0‖ = 1
        rw [hwi]; simp [Matrix.mul_apply, Fin.sum_univ_two, hw00, hw11, ht01, ht10, hβ, ht11, ha_ne, ht00]
  · rw [OMAMo364154Proof.torus_iff, sq]
    have hp := OMAMo364154Proof.p_ne_zero p
    refine ⟨by change ((s0 p).val * (s0 p).val) 0 1 = 0; simp [s0, Matrix.mul_apply, Fin.sum_univ_two, hp],
      by change ((s0 p).val * (s0 p).val) 1 0 = 0; simp [s0, Matrix.mul_apply, Fin.sum_univ_two, hp],
      by change ‖((s0 p).val * (s0 p).val) 0 0‖ = 1; simp [s0, Matrix.mul_apply, Fin.sum_univ_two, hp]⟩
  · rw [OMAMo364154Proof.torus_iff, sq]
    refine ⟨by change ((s1 p).val * (s1 p).val) 0 1 = 0; simp [s1, Matrix.mul_apply, Fin.sum_univ_two],
      by change ((s1 p).val * (s1 p).val) 1 0 = 0; simp [s1, Matrix.mul_apply, Fin.sum_univ_two],
      by change ‖((s1 p).val * (s1 p).val) 0 0‖ = 1; simp [s1, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · intro k hk ht
    rw [OMAMo364154Proof.torus_iff] at ht
    have hp := OMAMo364154Proof.p_ne_zero p
    have hs01 : s0 p * s1 p = OMAMo364154Proof.diagSL
        (Units.mk0 (-(p : ℚ_[p])⁻¹) (neg_ne_zero.mpr (inv_ne_zero hp))) := by
      apply Subtype.ext; ext i j
      change ((s0 p).val * (s1 p).val) i j = _
      fin_cases i <;> fin_cases j <;>
        simp [s0, s1, OMAMo364154Proof.diagSL, Matrix.mul_apply, Fin.sum_univ_two, hp]
    have hpow : (s0 p * s1 p) ^ k = OMAMo364154Proof.diagSL
        ((Units.mk0 (-(p : ℚ_[p])⁻¹) (neg_ne_zero.mpr (inv_ne_zero hp))) ^ k) := by
      rw [hs01]
      set u : ℚ_[p]ˣ := Units.mk0 (-(p : ℚ_[p])⁻¹) (neg_ne_zero.mpr (inv_ne_zero hp))
      have hmul : ∀ a b : ℚ_[p]ˣ, OMAMo364154Proof.diagSL (p := p) a * OMAMo364154Proof.diagSL (p := p) b = OMAMo364154Proof.diagSL (p := p) (a * b) := by
        intro a b; apply Subtype.ext; ext i j
        change ((OMAMo364154Proof.diagSL a).val * (OMAMo364154Proof.diagSL b).val) i j = (OMAMo364154Proof.diagSL (a * b)).val i j
        fin_cases i <;> fin_cases j <;> simp [OMAMo364154Proof.diagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      have hone : OMAMo364154Proof.diagSL (p := p) (1 : ℚ_[p]ˣ) = 1 := Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [OMAMo364154Proof.diagSL]
      have hinv : (OMAMo364154Proof.diagSL (p := p) u)⁻¹ = OMAMo364154Proof.diagSL (p := p) u⁻¹ :=
        (eq_inv_of_mul_eq_one_left (show OMAMo364154Proof.diagSL (p := p) u⁻¹ * OMAMo364154Proof.diagSL (p := p) u = 1 by
          rw [hmul, inv_mul_cancel, hone])).symm
      clear hk ht
      induction k using Int.induction_on with
      | zero => simp [hone]
      | succ m ih => rw [zpow_add_one, ih, hmul, zpow_add_one]
      | pred m ih => rw [sub_eq_add_neg, zpow_add, zpow_neg_one, ih, hinv, hmul, zpow_add, zpow_neg_one]
    have hnorm := ht.2.2
    rw [hpow] at hnorm
    simp only [OMAMo364154Proof.diagSL, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, norm_neg, norm_inv, OMAMo364154Proof.norm_p, inv_inv] at hnorm
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have := zpow_lt_zpow_right₀ hp1 hlt; rw [zpow_zero] at this; linarith
    · have := zpow_lt_zpow_right₀ hp1 hgt; rw [zpow_zero] at this; linarith
  · rintro s (rfl | rfl) w hw
    · exact OMAMo364154Proof.s0_bn_axiom p w hw
    · exact OMAMo364154Proof.s1_bn_axiom p w hw
  · rintro s (rfl | rfl)
    · refine ⟨OMAMo364154Proof.uMinus (-(p : ℚ_[p])),
        OMAMo364154Proof.uMinus_mem_I (by simpa using OMAMo364154Proof.norm_p_lt_one p), ?_⟩
      intro hmem
      have hp := OMAMo364154Proof.p_ne_zero p
      have h01 := hmem.2.1
      change ‖(((s0 p).val * (OMAMo364154Proof.uMinus (-(p : ℚ_[p]))).val) * (s0 p).val) 0 1‖ ≤ 1 at h01
      have hv01 : (((s0 p).val * (OMAMo364154Proof.uMinus (-(p : ℚ_[p]))).val) * (s0 p).val) 0 1 =
          -(p : ℚ_[p])⁻¹ := by
        simp [s0, OMAMo364154Proof.uMinus, Matrix.mul_apply, Fin.sum_univ_two, hp]
      rw [hv01, norm_neg, norm_inv, OMAMo364154Proof.norm_p, inv_inv] at h01
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
      linarith
    · refine ⟨OMAMo364154Proof.uPlus 1, OMAMo364154Proof.uPlus_mem_I (by simp), ?_⟩
      intro hmem
      have h10 := hmem.2.2.1
      change ‖(((s1 p).val * (OMAMo364154Proof.uPlus (p := p) 1).val) * (s1 p).val) 1 0‖ < 1 at h10
      have hv : (((s1 p).val * (OMAMo364154Proof.uPlus (p := p) 1).val) * (s1 p).val) 1 0 = 1 := by
        simp [s1, OMAMo364154Proof.uPlus, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hv] at h10; simp at h10
