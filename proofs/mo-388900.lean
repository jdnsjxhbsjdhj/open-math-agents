import OMAStatements.S_mo_388900
import Mathlib

open OMA.S_mo_388900

theorem OMA.solution : type_of% @OMA.S_mo_388900.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Principal curvature, mean curvature, and |A|^2 cone scaling
    intro ks r hr
    have hH : meanCurv (ks.map fun x => x / r) = meanCurv ks / r := by
      unfold meanCurv
      induction ks with
      | nil => simp
      | cons x rest ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        ring
    have hA : normASq (ks.map fun x => x / r) = normASq ks / r ^ 2 := by
      have haux : ∀ l : List ℝ, normASq (l.map fun x => x / r) = normASq l / r ^ 2 := by
        intro l
        induction l with
        | nil => simp [normASq]
        | cons x rest ih =>
          unfold normASq at ih ⊢
          simp only [List.map_cons, List.sum_cons, ih, div_pow]
          ring
      exact haux ks
    refine ⟨hH, hA, ?_⟩
    rw [hH, div_eq_zero_iff]
    exact ⟨fun h => h.resolve_right hr.ne', Or.inl⟩
  · -- (2) Cone volume formula, radial derivative, and constant monotonicity density
    intro n volSigma ω
    have hvol : ∀ R : ℝ, coneVol n volSigma R = volSigma * R ^ (n + 1) / ((n : ℝ) + 1) := by
      intro R
      unfold coneVol
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hz : (0 : ℝ) ^ (n + 1) = 0 := zero_pow (Nat.succ_ne_zero n)
      rw [hz, sub_zero]
      ring
    refine ⟨hvol, fun R => ?_, fun hω R hR => ?_⟩
    · have hfun : coneVol n volSigma = fun t => volSigma * t ^ (n + 1) / ((n : ℝ) + 1) :=
        funext hvol
      rw [hfun]
      have hp : HasDerivAt (fun t : ℝ => t ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * R ^ n) R :=
        hasDerivAt_pow (n + 1) R
      have hm := (hp.const_mul volSigma).div_const ((n : ℝ) + 1)
      have hval : volSigma * (((n + 1 : ℕ) : ℝ) * R ^ n) / ((n : ℝ) + 1) = volSigma * R ^ n := by
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [hpos]
      rwa [hval] at hm
    · rw [hvol R]
      have hRn : R ^ (n + 1) ≠ 0 := pow_ne_zero _ hR.ne'
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hω.ne', hRn, hn1]
  · -- (3) Homology-sphere Euler characteristic
    intro n hn
    dsimp only
    let i0 : Fin n := ⟨0, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    have hne : i0 ≠ il := by
      simp only [i0, il, Fin.ext_iff, ne_eq]
      omega
    have hsum : ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) *
        (if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then (1 : ℤ) else 0) = 1 + (-1 : ℤ) ^ (n - 1) := by
      have hterm : ∀ i : Fin n,
          (-1 : ℤ) ^ (i : ℕ) * (if (i : ℕ) = 0 ∨ (i : ℕ) = n - 1 then (1 : ℤ) else 0) =
          (if i = i0 then (1 : ℤ) else 0) + (if i = il then (-1 : ℤ) ^ (n - 1) else 0) := by
        intro i
        by_cases h0 : i = i0
        · subst h0; simp [i0, il, hne]
        · by_cases hl : i = il
          · subst hl
            have hv0 : n - 1 ≠ 0 := by omega
            simp [il, hv0, hne.symm]
          · have hv0 : (i : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
            have hvl : (i : ℕ) ≠ n - 1 := fun h => hl (Fin.ext h)
            simp [hv0, hvl, h0, hl]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp
    refine ⟨hsum, fun hodd => ?_, fun heven => ?_⟩
    · rw [hsum]
      obtain ⟨m, rfl⟩ := hodd
      have h1 : (-1 : ℤ) ^ (2 * m + 1 - 1) = 1 := by
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this, pow_mul]; norm_num
      rw [h1]; norm_num
    · rw [hsum]
      obtain ⟨m, rfl⟩ := heven
      have hm : 1 ≤ m := by omega
      have h1 : (-1 : ℤ) ^ (m + m - 1) = -1 := by
        have : m + m - 1 = 2 * (m - 1) + 1 := by omega
        rw [this, pow_succ, pow_mul]; norm_num
      rw [h1]; norm_num
  · -- (4) Radial homogeneity of cone link projection
    intro E _ _ x r hx hr
    have hn : ‖r • x‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hx, mul_one]
    exact ⟨hn, by rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
