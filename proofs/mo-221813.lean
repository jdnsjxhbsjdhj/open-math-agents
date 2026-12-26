import OMAStatements.S_mo_221813

namespace OMA.P_mo_221813

open OMA.S_mo_221813
open scoped Classical

section Auxiliary

/-- Core exponential rigidity lemma: if `exp (a * t) = 1` for all `t : ℝ`, then `a = 0`. -/
private lemma eq_zero_of_exp_mul_real_eq_one {a : ℂ}
    (h : ∀ t : ℝ, Complex.exp (a * (t : ℂ)) = 1) : a = 0 := by
  have h1 : Complex.exp a = 1 := by
    simpa using h 1
  obtain ⟨k₁, hk₁⟩ := Complex.exp_eq_one_iff.mp h1
  by_cases hk : k₁ = 0
  · simp [hk] at hk₁
    exact hk₁
  · exfalso
    let m : ℕ := k₁.natAbs + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2 := h (1 / (m : ℝ))
    obtain ⟨k₂, hk₂⟩ := Complex.exp_eq_one_iff.mp h2
    have hpi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [hk₁] at hk₂
    have hmul : ((k₁ : ℂ) * (1 / (m : ℝ) : ℝ)) * (2 * (Real.pi : ℂ) * Complex.I) =
        (k₂ : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast at hk₂ ⊢
      linear_combination hk₂
    have hrat : (k₁ : ℂ) * ((1 / (m : ℝ) : ℝ) : ℂ) = (k₂ : ℂ) :=
      mul_right_cancel₀ hpi hmul
    have hre := congrArg Complex.re hrat
    simp only [Complex.mul_re, Complex.intCast_re, Complex.ofReal_re, Complex.intCast_im,
      Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hreal : (k₁ : ℝ) = (k₂ : ℝ) * (m : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      field_simp [hm_ne] at hre
      linarith
    have hint : k₁ = k₂ * (m : ℤ) := by
      exact_mod_cast hreal
    have habs : k₁.natAbs = k₂.natAbs * m := by
      have := congrArg Int.natAbs hint
      simpa [Int.natAbs_mul] using this
    have hk2_ne : k₂.natAbs ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at habs
      exact hk (Int.natAbs_eq_zero.mp habs)
    have hge : m ≤ k₂.natAbs * m := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hk2_ne)
    omega

end Auxiliary

section Part1

private lemma sgnFactor_one (ε : Bool) : sgnFactor ε 1 = 1 := by
  simp [sgnFactor]

private lemma sgnFactor_mul (ε : Bool) (x y : ℝˣ) :
    sgnFactor ε (x * y) = sgnFactor ε x * sgnFactor ε y := by
  have hx : (x : ℝ) ≠ 0 := x.ne_zero
  have hy : (y : ℝ) ≠ 0 := y.ne_zero
  cases ε with
  | false => simp [sgnFactor]
  | true =>
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos <;>
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · have hxy : ¬ (x : ℝ) * (y : ℝ) < 0 := not_lt.mpr (le_of_lt (mul_pos_of_neg_of_neg hx_neg hy_neg))
      simp [sgnFactor, hx_neg, hy_neg, hxy]
    · have hxy : (x : ℝ) * (y : ℝ) < 0 := mul_neg_of_neg_of_pos hx_neg hy_pos
      simp [sgnFactor, hx_neg, hxy, not_lt.mpr (le_of_lt hy_pos)]
    · have hxy : (x : ℝ) * (y : ℝ) < 0 := mul_neg_of_pos_of_neg hx_pos hy_neg
      simp [sgnFactor, hy_neg, hxy, not_lt.mpr (le_of_lt hx_pos)]
    · have hxy : ¬ (x : ℝ) * (y : ℝ) < 0 := not_lt.mpr (le_of_lt (mul_pos hx_pos hy_pos))
      simp [sgnFactor, not_lt.mpr (le_of_lt hx_pos), not_lt.mpr (le_of_lt hy_pos), hxy]

private lemma part1a (ε : Bool) (s : ℂ) :
    realHeckeChar ε s 1 = 1 ∧
    ∀ x y : ℝˣ, realHeckeChar ε s (x * y) = realHeckeChar ε s x * realHeckeChar ε s y := by
  refine ⟨by simp [realHeckeChar, sgnFactor_one], fun x y => ?_⟩
  simp only [realHeckeChar, sgnFactor_mul, Units.val_mul, abs_mul]
  have hx : |(x : ℝ)| ≠ 0 := abs_ne_zero.mpr x.ne_zero
  have hy : |(y : ℝ)| ≠ 0 := abs_ne_zero.mpr y.ne_zero
  rw [Real.log_mul hx hy, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

private lemma part1b (ε₁ ε₂ : Bool) (s₁ s₂ : ℂ)
    (h : ∀ x : ℝˣ, realHeckeChar ε₁ s₁ x = realHeckeChar ε₂ s₂ x) :
    ε₁ = ε₂ ∧ s₁ = s₂ := by
  have hε : ε₁ = ε₂ := by
    have hm1 := h (-1)
    simp only [realHeckeChar, sgnFactor, Units.val_neg, Units.val_one, abs_neg, abs_one,
      Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hm1
    have hlt : (-1 : ℝ) < 0 := by norm_num
    simp only [hlt, and_true] at hm1
    cases ε₁ <;> cases ε₂ <;> try rfl
    · exfalso; simp at hm1; norm_num at hm1
    · exfalso; simp at hm1; norm_num at hm1
  have hs : s₁ = s₂ := by
    have hexp : ∀ t : ℝ, Complex.exp ((s₁ - s₂) * (t : ℂ)) = 1 := by
      intro t
      let u : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
      have hu := h u
      have hpos : 0 < (u : ℝ) := Real.exp_pos t
      have hnotneg : ¬ (u : ℝ) < 0 := not_lt.mpr (le_of_lt hpos)
      have hlog : Real.log |(u : ℝ)| = t := by
        simp [u, abs_of_pos (Real.exp_pos t)]
      simp only [realHeckeChar, sgnFactor, hnotneg, and_false, ↓reduceIte, one_mul, hlog] at hu
      rw [sub_mul, Complex.exp_sub, hu, div_self (Complex.exp_ne_zero _)]
    exact sub_eq_zero.mp (eq_zero_of_exp_mul_real_eq_one hexp)
  exact ⟨hε, hs⟩

private lemma norm_sgnFactor (ε : Bool) (x : ℝˣ) : ‖sgnFactor ε x‖ = 1 := by
  unfold sgnFactor
  split_ifs <;> simp

private lemma part1c (ε : Bool) (s : ℂ) :
    (∀ x : ℝˣ, ‖realHeckeChar ε s x‖ = 1) ↔ s.re = 0 := by
  constructor
  · intro h
    let u : ℝˣ := Units.mk0 (Real.exp 1) (Real.exp_ne_zero 1)
    have hu := h u
    have hlog : Real.log |(u : ℝ)| = 1 := by
      simp [u, abs_of_pos (Real.exp_pos 1)]
    simp only [realHeckeChar, norm_mul, norm_sgnFactor, one_mul, hlog, Complex.ofReal_one,
      mul_one, Complex.norm_exp] at hu
    exact Real.exp_injective (by simpa using hu)
  · intro hs x
    simp only [realHeckeChar, norm_mul, norm_sgnFactor, one_mul, Complex.norm_exp,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hs, zero_mul,
      Real.exp_zero]

private lemma exp_zpow_log {x : ℝ} (hx : 0 < x) (n : ℤ) :
    Complex.exp ((n : ℂ) * (Real.log x : ℂ)) = (x : ℂ) ^ n := by
  rw [Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hx]

private lemma part1d (ε : Bool) (s : ℂ) (n : ℤ) :
    (∀ x : ℝˣ, 0 < (x : ℝ) → realHeckeChar ε s x = ((x : ℝ) : ℂ) ^ n) ↔ s = (n : ℂ) := by
  constructor
  · intro h
    have hexp : ∀ t : ℝ, Complex.exp ((s - (n : ℂ)) * (t : ℂ)) = 1 := by
      intro t
      let u : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
      have hpos : 0 < (u : ℝ) := Real.exp_pos t
      have hu := h u hpos
      have hnotneg : ¬ (u : ℝ) < 0 := not_lt.mpr (le_of_lt hpos)
      have hlog : Real.log |(u : ℝ)| = t := by
        simp [u, abs_of_pos (Real.exp_pos t)]
      simp only [realHeckeChar, sgnFactor, hnotneg, and_false, ↓reduceIte, one_mul, hlog] at hu
      have hrhs : ((u : ℝ) : ℂ) ^ n = Complex.exp ((n : ℂ) * (t : ℂ)) := by
        rw [← exp_zpow_log hpos n]
        simp [u]
      rw [hrhs] at hu
      rw [sub_mul, Complex.exp_sub, hu, div_self (Complex.exp_ne_zero _)]
    exact sub_eq_zero.mp (eq_zero_of_exp_mul_real_eq_one hexp)
  · intro hs x hx
    have hnotneg : ¬ (x : ℝ) < 0 := not_lt.mpr (le_of_lt hx)
    simp only [realHeckeChar, sgnFactor, hnotneg, and_false, ↓reduceIte, one_mul, hs,
      abs_of_pos hx]
    exact exp_zpow_log hx n

end Part1

section Part2

private lemma log_abs_unit_zpow {ε : ℝ} (hε : 1 < ε) (m : ℤ) :
    Real.log |(((Units.mk0 ε (by linarith) : ℝˣ) ^ m : ℝˣ) : ℝ)| = (m : ℝ) * Real.log ε := by
  have hpos : 0 < ε := by linarith
  have hval : (((Units.mk0 ε (by linarith) : ℝˣ) ^ m : ℝˣ) : ℝ) = ε ^ m := by
    simp [Units.val_zpow_eq_zpow_val]
  rw [hval, abs_of_pos (zpow_pos hpos m), Real.log_zpow]

private lemma part2 (ε : ℝ) (hε : 1 < ε) :
    let uε : ℝˣ := Units.mk0 ε (by linarith)
    (∀ s₁ s₂ : ℂ,
      realQuadArchChar s₁ s₂ uε uε⁻¹ = 1 ↔
        ∃ k : ℤ, s₁ - s₂ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / (Real.log ε : ℂ)) ∧
    (∀ (a₁ a₂ m : ℤ), m ≠ 0 →
      realQuadArchChar (a₁ : ℂ) (a₂ : ℂ) (uε ^ m) (uε ^ (-m)) = 1 → a₁ = a₂) ∧
    (∀ k : ℤ,
      (∀ x₁ x₂ : ℝˣ, ‖realQuadArchChar (heckeParam ε k) (-heckeParam ε k) x₁ x₂‖ = 1) ∧
      (∀ m : ℤ,
        realQuadArchChar (heckeParam ε k) (-heckeParam ε k) (uε ^ m) (uε ^ (-m)) = 1 ∧
        realQuadArchChar (heckeParam ε k) (-heckeParam ε k) (uε ^ m) (-(uε ^ (-m))) = 1) ∧
      (k ≠ 0 → ∀ n : ℤ, heckeParam ε k ≠ (n : ℂ))) := by
  intro uε
  have hlog_pos : 0 < Real.log ε := Real.log_pos hε
  have hlog_ne : (Real.log ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlog_pos)
  have hpos : 0 < ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂
    have hu1 : Real.log |(uε : ℝ)| = Real.log ε := by
      simp [uε, abs_of_pos hpos]
    have hu2 : Real.log |((uε⁻¹ : ℝˣ) : ℝ)| = -Real.log ε := by
      simp [uε, abs_of_pos (inv_pos.mpr hpos)]
    unfold realQuadArchChar
    rw [hu1, hu2, Complex.ofReal_neg, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      apply eq_div_iff hlog_ne |>.mpr
      linear_combination hk
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul := (eq_div_iff hlog_ne).mp hk
      linear_combination hmul
  · intro a₁ a₂ m hm h1
    unfold realQuadArchChar at h1
    rw [log_abs_unit_zpow hε m, log_abs_unit_zpow hε (-m)] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
    have hre := congrArg Complex.re hk
    have hrhs_re : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).re = 0 := by
      have hrew : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew]
      simp
    rw [hrhs_re] at hre
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.ofReal_re,
      Complex.intCast_im, Complex.ofReal_im, mul_zero, sub_zero, Int.cast_neg, neg_mul] at hre
    have hprod : ((a₁ : ℝ) - (a₂ : ℝ)) * (m : ℝ) * Real.log ε = 0 := by
      linarith
    have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hdiff : (a₁ : ℝ) - (a₂ : ℝ) = 0 := by
      rcases mul_eq_zero.mp hprod with h' | hlog0
      · rcases mul_eq_zero.mp h' with hsub | hm0
        · exact hsub
        · exact absurd hm0 hm_ne
      · exact absurd hlog0 (ne_of_gt hlog_pos)
    have hreal : (a₁ : ℝ) = (a₂ : ℝ) := sub_eq_zero.mp hdiff
    exact_mod_cast hreal
  · intro k
    have hrew_p : heckeParam ε k = (((k : ℝ) * Real.pi / Real.log ε : ℝ) : ℂ) * Complex.I := by
      unfold heckeParam
      push_cast
      ring
    have hre : (heckeParam ε k).re = 0 := by
      rw [hrew_p]
      simp
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂
      unfold realQuadArchChar
      rw [Complex.norm_exp]
      simp [Complex.add_re, Complex.mul_re, hre]
    · intro m
      have harg : heckeParam ε k * ((m : ℝ) * Real.log ε : ℂ) +
          -heckeParam ε k * (((-m : ℤ) : ℝ) * Real.log ε : ℂ) =
          ((k * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        unfold heckeParam
        push_cast
        field_simp [hlog_ne]
        ring
      have h1 : realQuadArchChar (heckeParam ε k) (-heckeParam ε k) (uε ^ m) (uε ^ (-m)) = 1 := by
        unfold realQuadArchChar
        rw [log_abs_unit_zpow hε m, log_abs_unit_zpow hε (-m), Complex.exp_eq_one_iff]
        exact ⟨k * m, by simpa using harg⟩
      have h2 : realQuadArchChar (heckeParam ε k) (-heckeParam ε k) (uε ^ m) (-(uε ^ (-m))) = 1 := by
        unfold realQuadArchChar
        have hneg : |((-(uε ^ (-m)) : ℝˣ) : ℝ)| = |(((uε ^ (-m)) : ℝˣ) : ℝ)| := by
          simp
        rw [hneg]
        exact h1
      exact ⟨h1, h2⟩
    · intro hk n hn
      have him := congrArg Complex.im hn
      have him_n : ((n : ℂ)).im = 0 := Complex.intCast_im n
      have him_p : (heckeParam ε k).im = (k : ℝ) * Real.pi / Real.log ε := by
        unfold heckeParam
        have hrew : (k : ℂ) * ((Real.pi : ℂ) * Complex.I) / (Real.log ε : ℂ) =
            (((k : ℝ) * Real.pi / Real.log ε : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hrew]
        simp
      rw [him_p, him_n] at him
      have hne : (k : ℝ) * Real.pi / Real.log ε ≠ 0 :=
        div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hk) Real.pi_ne_zero) (ne_of_gt hlog_pos)
      exact hne him

end Part2

section Part3

private lemma hasDerivAt_powerFn (s : ℂ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (powerFn s) (s * (y : ℂ)⁻¹ * powerFn s y) y := by
  have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((y : ℂ)⁻¹) y := by
    have h1 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log (ne_of_gt hy)
    have h2 : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((y⁻¹ : ℝ) : ℂ) y :=
      h1.ofReal_comp
    simpa [Complex.ofReal_inv] using h2
  have hmul : HasDerivAt (fun t : ℝ => s * (Real.log t : ℂ)) (s * (y : ℂ)⁻¹) y :=
    hlog.const_mul s
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (s * (Real.log t : ℂ)))
      (Complex.exp (s * (Real.log y : ℂ)) * (s * (y : ℂ)⁻¹)) y :=
    hmul.cexp
  change HasDerivAt (fun t : ℝ => Complex.exp (s * (Real.log t : ℂ)))
    (s * (y : ℂ)⁻¹ * Complex.exp (s * (Real.log y : ℂ))) y
  convert hexp using 1
  ring

private lemma part3a (s : ℂ) (y : ℝ) (hy : 0 < y) :
    -((y : ℂ) ^ 2) * deriv (deriv (powerFn s)) y = s * (1 - s) * powerFn s y := by
  have heq : deriv (powerFn s) =ᶠ[nhds y] fun t : ℝ => s * (t : ℂ)⁻¹ * powerFn s t := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    exact (hasDerivAt_powerFn s ht).deriv
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
  have hinv : HasDerivAt (fun t : ℝ => (t : ℂ)⁻¹) (-1 / (y : ℂ) ^ 2) y := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
    exact h1.inv hy_ne
  have hleft : HasDerivAt (fun t : ℝ => s * (t : ℂ)⁻¹) (s * (-1 / (y : ℂ) ^ 2)) y :=
    hinv.const_mul s
  have hprod := hleft.mul (hasDerivAt_powerFn s hy)
  have hderiv2 : deriv (deriv (powerFn s)) y =
      s * (-1 / (y : ℂ) ^ 2) * powerFn s y + s * (y : ℂ)⁻¹ * (s * (y : ℂ)⁻¹ * powerFn s y) := by
    rw [heq.deriv_eq]
    exact hprod.deriv
  rw [hderiv2]
  field_simp [hy_ne]
  ring

private lemma part3b (r : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (r : ℂ) * Complex.I
    s * (1 - s) = (((1 / 4 : ℝ) + r ^ 2 : ℝ) : ℂ) ∧
    (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) + r ^ 2 ∧
    ((1 / 4 : ℝ) + r ^ 2 = 1 / 4 ↔ r = 0) := by
  intro s
  refine ⟨?_, ?_, ?_⟩
  · dsimp [s]
    push_cast
    linear_combination -((r : ℂ) ^ 2) * Complex.I_sq
  · nlinarith [sq_nonneg r]
  · constructor
    · intro h
      have hsq : r ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hsq
    · intro h
      simp [h]

private lemma part3c (ε : ℝ) (hε : 1 < ε) (k : ℤ) :
    ((1 / 4 : ℝ) + ((k : ℝ) * Real.pi / Real.log ε) ^ 2 = 1 / 4 ↔ k = 0) ∧
    (k ≠ 0 → (1 / 4 : ℝ) < (1 / 4 : ℝ) + ((k : ℝ) * Real.pi / Real.log ε) ^ 2) := by
  have hlog_pos : 0 < Real.log ε := Real.log_pos hε
  have hiff : ((k : ℝ) * Real.pi / Real.log ε) = 0 ↔ k = 0 := by
    constructor
    · intro h
      have hm : (k : ℝ) * Real.pi = 0 := (div_eq_zero_iff.mp h).resolve_right (ne_of_gt hlog_pos)
      have hk : (k : ℝ) = 0 := (mul_eq_zero.mp hm).resolve_right Real.pi_ne_zero
      exact_mod_cast hk
    · intro hk
      simp [hk]
  refine ⟨?_, ?_⟩
  · constructor
    · intro h
      have hsq : ((k : ℝ) * Real.pi / Real.log ε) ^ 2 = 0 := by linarith
      exact hiff.mp (sq_eq_zero_iff.mp hsq)
    · intro hk
      simp [hk]
  · intro hk
    have hne : (k : ℝ) * Real.pi / Real.log ε ≠ 0 := mt hiff.mp hk
    have hpos : 0 < ((k : ℝ) * Real.pi / Real.log ε) ^ 2 := sq_pos_of_ne_zero hne
    linarith

end Part3

section Part4

private lemma part4a (k : ℤ) (w : ℂ) :
    complexHeckeChar k w 1 = 1 ∧
    ∀ z₁ z₂ : ℂˣ, complexHeckeChar k w (z₁ * z₂) =
      complexHeckeChar k w z₁ * complexHeckeChar k w z₂ := by
  refine ⟨by simp [complexHeckeChar], fun z₁ z₂ => ?_⟩
  simp only [complexHeckeChar, Units.val_mul, norm_mul]
  have h1 : ‖(z₁ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z₁.ne_zero
  have h2 : ‖(z₂ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z₂.ne_zero
  rw [Real.log_mul h1 h2, Complex.ofReal_add, mul_add, Complex.exp_add,
    Complex.ofReal_mul, mul_div_mul_comm, mul_zpow]
  ring

private lemma part4b (k₁ k₂ : ℤ) (w₁ w₂ : ℂ)
    (h : ∀ z : ℂˣ, complexHeckeChar k₁ w₁ z = complexHeckeChar k₂ w₂ z) :
    k₁ = k₂ ∧ w₁ = w₂ := by
  have hw : w₁ = w₂ := by
    have hexp : ∀ t : ℝ, Complex.exp ((w₁ - w₂) * (t : ℂ)) = 1 := by
      intro t
      let r : ℝ := Real.exp t
      have hr : 0 < r := Real.exp_pos t
      let u : ℂˣ := Units.mk0 (r : ℂ) (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
      have hu := h u
      have hnorm : ‖(u : ℂ)‖ = r := by
        simp [u, Complex.norm_real, abs_of_pos hr]
      have hdiv : (u : ℂ) / (‖(u : ℂ)‖ : ℂ) = 1 := by
        rw [hnorm]
        exact div_self (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))
      have hlog : Real.log ‖(u : ℂ)‖ = t := by
        rw [hnorm]
        exact Real.log_exp t
      simp only [complexHeckeChar, hdiv, one_zpow, one_mul, hlog] at hu
      rw [sub_mul, Complex.exp_sub, hu, div_self (Complex.exp_ne_zero _)]
    exact sub_eq_zero.mp (eq_zero_of_exp_mul_real_eq_one hexp)
  have hk : k₁ = k₂ := by
    have hexp : ∀ t : ℝ, Complex.exp ((((k₁ - k₂ : ℤ) : ℂ) * Complex.I) * (t : ℂ)) = 1 := by
      intro t
      let u : ℂˣ := Units.mk0 (Complex.exp ((t : ℂ) * Complex.I)) (Complex.exp_ne_zero _)
      have hu := h u
      have hnorm : ‖(u : ℂ)‖ = 1 := by
        simp [u]
      simp only [complexHeckeChar, hnorm, Complex.ofReal_one, div_one, Real.log_one,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hu
      change (Complex.exp ((t : ℂ) * Complex.I)) ^ k₁ = (Complex.exp ((t : ℂ) * Complex.I)) ^ k₂ at hu
      rw [← Complex.exp_int_mul, ← Complex.exp_int_mul] at hu
      have hsub : (((k₁ - k₂ : ℤ) : ℂ) * Complex.I) * (t : ℂ) =
          (k₁ : ℂ) * ((t : ℂ) * Complex.I) - (k₂ : ℂ) * ((t : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hsub, Complex.exp_sub, hu, div_self (Complex.exp_ne_zero _)]
    have hzero := eq_zero_of_exp_mul_real_eq_one hexp
    have hdiff : ((k₁ - k₂ : ℤ) : ℂ) = 0 := (mul_eq_zero.mp hzero).resolve_right Complex.I_ne_zero
    have hint : k₁ - k₂ = 0 := by exact_mod_cast hdiff
    exact sub_eq_zero.mp hint
  exact ⟨hk, hw⟩

private lemma complexHeckeChar_type_A0 (p q : ℤ) (z : ℂˣ) :
    complexHeckeChar (p - q) ((p + q : ℤ) : ℂ) z =
      (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ q := by
  have hz_ne : (z : ℂ) ≠ 0 := z.ne_zero
  have hr_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr hz_ne
  have hr_ne : (‖(z : ℂ)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr_pos)
  set u : ℂ := (z : ℂ) / (‖(z : ℂ)‖ : ℂ) with hu_def
  have hu_ne : u ≠ 0 := div_ne_zero hz_ne hr_ne
  have hz_eq : (z : ℂ) = u * (‖(z : ℂ)‖ : ℂ) := by
    rw [hu_def, div_mul_cancel₀ _ hr_ne]
  have hconj_eq : starRingEnd ℂ (z : ℂ) = u⁻¹ * (‖(z : ℂ)‖ : ℂ) := by
    have hnormsq : (z : ℂ) * starRingEnd ℂ (z : ℂ) = (‖(z : ℂ)‖ : ℂ) ^ 2 := by
      simpa [Complex.normSq_eq_norm_sq, sq] using Complex.mul_conj (z : ℂ)
    apply mul_left_cancel₀ hz_ne
    rw [hnormsq, hu_def, inv_div]
    field_simp [hz_ne, hr_ne]
  unfold complexHeckeChar
  rw [← hu_def, exp_zpow_log hr_pos (p + q), hconj_eq]
  conv_rhs => lhs; rw [hz_eq]
  rw [mul_zpow, mul_zpow, zpow_sub₀ hu_ne, zpow_add₀ hr_ne, inv_zpow]
  ring

private lemma part4c (k : ℤ) (w : ℂ) (p q : ℤ) :
    (∀ z : ℂˣ, complexHeckeChar k w z =
      (z : ℂ) ^ p * (starRingEnd ℂ (z : ℂ)) ^ q) ↔
    (k = p - q ∧ w = ((p + q : ℤ) : ℂ)) := by
  constructor
  · intro h
    refine part4b k (p - q) w ((p + q : ℤ) : ℂ) fun z => ?_
    rw [h z, complexHeckeChar_type_A0]
  · rintro ⟨rfl, rfl⟩ z
    exact complexHeckeChar_type_A0 p q z

end Part4

end OMA.P_mo_221813

open OMA.S_mo_221813 OMA.P_mo_221813

theorem OMA.solution : type_of% @OMA.S_mo_221813.main :=
  ⟨⟨part1a, part1b, part1c, part1d⟩,
   part2,
   ⟨part3a, part3b, part3c⟩,
   ⟨part4a, part4b, part4c⟩⟩
