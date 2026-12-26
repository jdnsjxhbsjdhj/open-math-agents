import OMAStatements.S_mo_482379

open OMA.S_mo_482379

namespace O264K

theorem fix_zero (a z : ℂ) (ha : a ≠ 1) (h : a * z = z) : z = 0 := by
  have : (a - 1) * z = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (sub_eq_zero.mp h1) ha
  · exact h1

theorem part1 (zR : ℝ) (zC : ℂ) :
    (∃ p : P, muR p = zR ∧ muC p = zC ∧ ∃ l : ℂ, ‖l‖ = 1 ∧ l ≠ 1 ∧ act l p = p) ↔
      (zR = 0 ∧ zC = 0) := by
  constructor
  · rintro ⟨⟨z1, z2, w1, w2⟩, hR, hC, l, _, hl1, hact⟩
    simp only [act, Prod.mk.injEq] at hact
    obtain ⟨a1, a2, a3, a4⟩ := hact
    have hl' : l⁻¹ ≠ 1 := by
      intro h
      exact hl1 (inv_eq_one.mp h)
    have e1 := fix_zero _ _ hl1 a1
    have e2 := fix_zero _ _ hl1 a2
    have e3 := fix_zero _ _ hl' a3
    have e4 := fix_zero _ _ hl' a4
    subst e1 e2 e3 e4
    simp [muR, muC] at hR hC
    exact ⟨hR.symm, hC.symm⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨(0, 0, 0, 0), by simp [muR], by simp [muC], -1, by simp, by norm_num, ?_⟩
    simp [act]

theorem part2 (zR : ℝ) (zC : ℂ) : ∃ p : P, muR p = zR ∧ muC p = zC := by
  set D := zR - 1 + Complex.normSq zC with hD
  by_cases h : 0 ≤ D
  · refine ⟨(1, ((Real.sqrt D : ℝ) : ℂ), zC, 0), ?_, ?_⟩
    · simp only [muR, Complex.normSq_ofReal, Real.mul_self_sqrt h]
      simp
      linarith
    · simp [muC]
  · have h' : 0 ≤ -D := by linarith
    refine ⟨(1, 0, zC, ((Real.sqrt (-D) : ℝ) : ℂ)), ?_, ?_⟩
    · simp only [muR, Complex.normSq_ofReal, Real.mul_self_sqrt h']
      simp
      linarith
    · simp [muC]

theorem part3 (x y : ℂ) : muR (phi x y) = 0 ∧ muC (phi x y) = 0 := by
  refine ⟨?_, ?_⟩
  · simp [muR, phi]
  · simp only [muC, phi]
    ring

theorem part4 (x y x' y' : ℂ) : (∃ l : ℂ, ‖l‖ = 1 ∧ act l (phi x y) = phi x' y') ↔
    ((x' = x ∧ y' = y) ∨ (x' = -x ∧ y' = -y)) := by
  constructor
  · rintro ⟨l, hl, h⟩
    simp only [act, phi, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have l0 : l ≠ 0 := by
      intro h0
      rw [h0] at hl
      simp at hl
    have e1 : (l - l⁻¹) * y = 0 := by linear_combination h2 - h3
    have e2 : (l - l⁻¹) * x = 0 := by linear_combination h1 + h4
    by_cases hd : l - l⁻¹ = 0
    · have hll : l * l = 1 := by
        rw [sub_eq_zero] at hd
        calc l * l = l * l⁻¹ := by rw [← hd]
          _ = 1 := mul_inv_cancel₀ l0
      rcases mul_self_eq_one_iff.mp hll with rfl | rfl
      · left
        simp at h1 h2
        exact ⟨h1.symm, h2.symm⟩
      · right
        constructor
        · linear_combination -h1
        · linear_combination -h2
    · have hx : x = 0 := (mul_eq_zero.mp e2).resolve_left hd
      have hy : y = 0 := (mul_eq_zero.mp e1).resolve_left hd
      subst hx hy
      left
      simp at h1 h2
      exact ⟨h1.symm, h2.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, by simp, by simp [act, phi]⟩
    · refine ⟨-1, by simp, ?_⟩
      simp [act, phi]

theorem part5 (p : P) (hR : muR p = 0) (hC : muC p = 0) :
    ∃ l x y : ℂ, ‖l‖ = 1 ∧ act l (phi x y) = p := by
  obtain ⟨z1, z2, w1, w2⟩ := p
  simp only [muR, muC] at hR hC
  by_cases hz : z1 = 0 ∧ z2 = 0
  · obtain ⟨rfl, rfl⟩ := hz
    have n1 := Complex.normSq_nonneg w1
    have n2 := Complex.normSq_nonneg w2
    simp at hR
    have hw1 : Complex.normSq w1 = 0 := by linarith
    have hw2 : Complex.normSq w2 = 0 := by linarith
    rw [Complex.normSq_eq_zero] at hw1 hw2
    subst hw1 hw2
    exact ⟨1, 0, 0, by simp, by simp [act, phi]⟩
  · have ht : ∃ t : ℂ, w1 = t * z2 ∧ w2 = -(t * z1) := by
      by_cases h1 : z1 = 0
      · have h2 : z2 ≠ 0 := fun h => hz ⟨h1, h⟩
        subst h1
        have : z2 * w2 = 0 := by simpa using hC
        have hw2 : w2 = 0 := (mul_eq_zero.mp this).resolve_left h2
        refine ⟨w1 / z2, by field_simp, by simp [hw2]⟩
      · refine ⟨-w2 / z1, ?_, by field_simp⟩
        field_simp
        linear_combination hC
    obtain ⟨t, hw1, hw2⟩ := ht
    have hpos : 0 < Complex.normSq z1 + Complex.normSq z2 := by
      by_cases h1 : z1 = 0
      · have h2 : z2 ≠ 0 := fun h => hz ⟨h1, h⟩
        have := Complex.normSq_pos.mpr h2
        have := Complex.normSq_nonneg z1
        linarith
      · have := Complex.normSq_pos.mpr h1
        have := Complex.normSq_nonneg z2
        linarith
    have hnt : Complex.normSq t = 1 := by
      rw [hw1, hw2, Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_mul] at hR
      have : (Complex.normSq t - 1) * (Complex.normSq z1 + Complex.normSq z2) = 0 := by
        linear_combination -hR
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · linarith
    have tn : ‖t‖ = 1 := by
      rw [Complex.normSq_eq_norm_sq] at hnt
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg t) (by norm_num)).mp hnt
    obtain ⟨l0, hl0⟩ := IsAlgClosed.exists_pow_nat_eq t (by norm_num : 0 < 2)
    have l0n : ‖l0‖ = 1 := by
      have : ‖l0‖ ^ 2 = 1 := by rw [← norm_pow, hl0, tn]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg l0) (by norm_num)).mp this
    have l0z : l0 ≠ 0 := by
      intro h
      rw [h] at l0n
      simp at l0n
    refine ⟨l0⁻¹, l0 * z1, l0 * z2, by rw [norm_inv, l0n, inv_one], ?_⟩
    simp only [act, phi, inv_inv, Prod.mk.injEq]
    refine ⟨by field_simp, by field_simp, ?_, ?_⟩
    · rw [hw1, ← hl0]
      ring
    · rw [hw2, ← hl0]
      ring

theorem part6 (x y u v u' v' : ℂ) : ip (gen (phi x y)) (phi u v) = 0 ∧
    ip (phi u v) (phi u' v') =
      2 * ((u * (starRingEnd ℂ) u').re + (v * (starRingEnd ℂ) v').re) := by
  refine ⟨?_, ?_⟩
  · simp [ip, gen, phi, Complex.mul_re, Complex.mul_im]
    ring
  · simp [ip, phi, Complex.mul_re, Complex.mul_im]
    ring

end O264K

open O264K in
theorem OMA.solution : type_of% @OMA.S_mo_482379.main :=
  ⟨part1, part2, part3, part4, part5, part6⟩
