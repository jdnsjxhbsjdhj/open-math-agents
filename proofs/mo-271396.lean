import OMAStatements.S_mo_271396
import Mathlib

open OMA.S_mo_271396

theorem OMA.solution : type_of% @OMA.S_mo_271396.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Symmetry, bi-additivity, and contractivity equivalence for -log |phi|
    intro A _ absPhi hpos hsym hmul
    dsimp only
    refine ⟨fun u v => by rw [hsym], fun u1 u2 v => ?_, fun u v1 v2 => ?_, fun u => ?_⟩
    · rw [hmul, Real.log_mul (hpos u1 v).ne' (hpos u2 v).ne']; ring
    · rw [hsym u (v1 + v2), hmul, Real.log_mul (hpos v1 u).ne' (hpos v2 u).ne',
          hsym v1 u, hsym v2 u]; ring
    · rw [neg_pos]
      exact Real.log_neg_iff (hpos u u)
  · -- (2) Discriminant / Cauchy-Schwarz inequality
    intro s t r hnn hs
    by_cases hs0 : s = 0
    · subst hs0
      have ht0 : t = 0 := by
        by_contra ht
        have h := hnn (-(r + 1) / (2 * t))
        have hsimp : 0 * (-(r + 1) / (2 * t)) ^ 2 + 2 * t * (-(r + 1) / (2 * t)) + r = -1 := by
          field_simp [ht]; ring
        linarith
      subst ht0; norm_num
    · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have h := hnn (-t / s)
      have hsimp : s * (-t / s) ^ 2 + 2 * t * (-t / s) + r = (s * r - t ^ 2) / s := by
        field_simp [hs_pos.ne']; ring
      rw [hsimp] at h
      have := (div_nonneg_iff.mp h).resolve_right (by intro hbad; linarith)
      linarith
  · -- (3) 2x2 Sylvester positive-definiteness criterion
    intro a b c
    constructor
    · intro hpos
      have ha : 0 < a := by simpa using hpos 1 0 (Or.inl one_ne_zero)
      have hdet : 0 < a * c - b ^ 2 := by
        have h := hpos (-b) a (Or.inr ha.ne')
        have hfac : a * (-b) ^ 2 + 2 * b * (-b) * a + c * a ^ 2 = a * (a * c - b ^ 2) := by ring
        rw [hfac] at h
        nlinarith
      exact ⟨ha, hdet⟩
    · rintro ⟨ha, hdet⟩ x y hxy
      have hsq : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
          (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
      have hrhs : 0 < (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by
        by_cases hy : y = 0
        · subst hy
          have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
          have : 0 < (a * x) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
          simpa using this
        · have : 0 < (a * c - b ^ 2) * y ^ 2 := mul_pos hdet (sq_pos_of_ne_zero hy)
          nlinarith [sq_nonneg (a * x + b * y)]
      nlinarith
