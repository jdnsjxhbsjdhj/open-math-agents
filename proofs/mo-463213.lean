import OMAStatements.S_mo_463213
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_463213.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g hne
    dsimp only
    set D : Polynomial ℤ := 4 * f ^ 3 + 27 * g ^ 2
    have hsub : {t : ℤ | (-16 * D).eval t = 0} ⊆ (D.roots.toFinset : Set ℤ) := by
      intro t ht
      change (-16 * D).eval t = 0 at ht
      simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, mul_eq_zero] at ht
      have hDt : D.eval t = 0 := ht.resolve_left (by norm_num)
      simp [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, hDt]
    refine ⟨D.roots.toFinset.finite_toSet.subset hsub, ?_⟩
    calc (D.roots.toFinset.filter (fun t : ℤ ↦ (-16 * D).eval t = 0)).card
        ≤ D.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ D.roots.card := Multiset.toFinset_card_le _
      _ ≤ D.natDegree := Polynomial.card_roots' D
  · intro K _ h2 h3 a b
    constructor
    · intro hΔ
      by_cases ha : a = 0
      · subst ha
        have hb : b = 0 := by
          have hb2 : (27 : K) * b ^ 2 = 0 := by simpa using hΔ
          have h27 : (27 : K) ≠ 0 := by rw [show (27 : K) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hb2).resolve_left h27)
        exact ⟨0, by simp [hb], by simp⟩
      · refine ⟨-(3 * b) / (2 * a), ?_, ?_⟩
        · have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
          field_simp [h2a]
          linear_combination -b * hΔ
        · have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
          field_simp [h2a]
          linear_combination hΔ
    · rintro ⟨x, hx1, hx2⟩
      linear_combination (27 * x ^ 3 - 9 * a * x + 27 * b) * hx1 +
        (-9 * x ^ 4 - 3 * a * x ^ 2 - 18 * b * x + 4 * a ^ 2) * hx2
  · intro K _ h2 h3 a b hΔ
    dsimp only
    have h1728 : (1728 : K) ≠ 0 := by
      rw [show (1728 : K) = 2 ^ 6 * 3 ^ 3 by norm_num]
      exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
    have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
    have h27 : (27 : K) ≠ 0 := by rw [show (27 : K) = 3 ^ 3 by norm_num]; exact pow_ne_zero 3 h3
    constructor
    · rw [div_eq_zero_iff, or_iff_left hΔ, mul_eq_zero, or_iff_right h1728,
        mul_eq_zero, or_iff_right h4]
      exact pow_eq_zero_iff (by decide : 3 ≠ 0)
    · rw [div_eq_iff hΔ]
      constructor
      · intro h
        have h1 : (1728 : K) * ((27 : K) * b ^ 2) = 0 := by linear_combination -h
        have hb2 : (27 : K) * b ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left h1728
        have : b ^ 2 = 0 := (mul_eq_zero.mp hb2).resolve_left h27
        exact eq_zero_of_pow_eq_zero this
      · rintro rfl; ring
