import OMAStatements.S_mo_36069

namespace OMA.P_mo_36069
open OMA.S_mo_36069
open Polynomial

end OMA.P_mo_36069

open OMA.P_mo_36069 OMA.S_mo_36069
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_36069.main := by
  intro k _ h2 f a b c d hb hd hb0 hd0
  refine ⟨?_, ?_⟩
  · intro u v
    rw [dvd_iff_isRoot, IsRoot.def]
    constructor
    · intro h
      have h' : (2 : k) * (v.eval a * b) = 0 := by linear_combination h
      rcases mul_eq_zero.mp ((mul_eq_zero.mp h').resolve_left h2) with h3 | h3
      · exact h3
      · exact absurd h3 hb0
    · intro h; rw [h]; ring
  · intro hac s L hs hL
    have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
    have hsa : s.eval a = 0 := by simp [hs]
    have hsc : s.eval c = 0 := by simp [hs]
    have hLa : L.eval a = b * (a - c) := by simp [hL]
    have hLc : L.eval c = d * (a - c) := by simp [hL]; ring
    have h1 : X - C a ∣ L ^ 2 - C ((a - c) ^ 2) * f := by
      rw [dvd_iff_isRoot, IsRoot.def]
      simp only [eval_sub, eval_pow, eval_mul, eval_C, hLa, ← hb]; ring
    have h3 : X - C c ∣ L ^ 2 - C ((a - c) ^ 2) * f := by
      rw [dvd_iff_isRoot, IsRoot.def]
      simp only [eval_sub, eval_pow, eval_mul, eval_C, hLc, ← hd]; ring
    obtain ⟨M, hM⟩ : s ∣ L ^ 2 - C ((a - c) ^ 2) * f := by
      rw [hs]
      exact (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr hac')).mul_dvd h1 h3
    have hMx : ∀ x : k, L.eval x ^ 2 - (a - c) ^ 2 * f.eval x = s.eval x * M.eval x := by
      intro x
      have := congrArg (eval x) hM
      simpa only [eval_sub, eval_pow, eval_mul, eval_C] using this
    have huniq : ∀ e w : k, s.eval e = 0 → L.eval e = w * (a - c) → w ≠ 0 →
        ∃! z : k, s.eval e * z ^ 2 - 2 * L.eval e * z + M.eval e = 0 := by
      intro e w hse hLe hw
      have hne : (2 : k) * L.eval e ≠ 0 := by
        rw [hLe]; exact mul_ne_zero h2 (mul_ne_zero hw hac')
      refine ⟨M.eval e / (2 * L.eval e), ?_, ?_⟩
      · show s.eval e * (M.eval e / (2 * L.eval e)) ^ 2 - 2 * L.eval e * (M.eval e / (2 * L.eval e)) + M.eval e = 0
        rw [hse, mul_div_cancel₀ _ hne]; ring
      · intro z hz
        rw [hse] at hz
        rw [eq_div_iff hne]
        linear_combination -hz
    refine ⟨M, hM, ?_, ?_, ?_, huniq a b hsa hLa hb0, huniq c d hsc hLc hd0, ?_, hsa, ?_, hsc, ?_⟩
    · intro hf
      by_cases hM0 : M = 0
      · simp [hM0]
      have hs2 : s.natDegree = 2 := by
        rw [hs, natDegree_mul (X_sub_C_ne_zero a) (X_sub_C_ne_zero c), natDegree_X_sub_C, natDegree_X_sub_C]
      have hs0 : s ≠ 0 := by
        rintro rfl; simp at hs2
      have hL1 : L.natDegree ≤ 1 := by
        rw [hL]
        compute_degree
      have hlhs : (L ^ 2 - C ((a - c) ^ 2) * f).natDegree ≤ f.natDegree := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ (natDegree_C_mul_le _ _))
        exact natDegree_pow_le.trans (by omega)
      rw [hM, natDegree_mul hs0 hM0, hs2] at hlhs
      omega
    · intro x y hy hsx
      refine ⟨((a - c) * y + L.eval x) / s.eval x, ?_, ?_⟩
      · have hz : s.eval x * (((a - c) * y + L.eval x) / s.eval x) = (a - c) * y + L.eval x := mul_div_cancel₀ _ hsx
        refine ⟨hz, ?_⟩
        have key : s.eval x * (s.eval x * (((a - c) * y + L.eval x) / s.eval x) ^ 2
            - 2 * L.eval x * (((a - c) * y + L.eval x) / s.eval x) + M.eval x) = 0 := by
          generalize ((a - c) * y + L.eval x) / s.eval x = z at hz ⊢
          linear_combination (s.eval x * z + (a - c) * y - L.eval x) * hz - hMx x + (a - c) ^ 2 * hy
        exact (mul_eq_zero.mp key).resolve_left hsx
      · intro z hz
        rw [eq_div_iff hsx, mul_comm]
        exact hz.1
    · intro x z hz
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hac')]
      linear_combination s.eval x * hz + hMx x
    · intro x1 y1 x2 y2 l hs1 hl hx ht
      have e0 := hx 0 (by norm_num)
      have e1 := hx 1 (by norm_num)
      simp only [pow_zero, mul_one, pow_one] at e0 e1
      rw [e0] at e1
      have hx12 : x2 = x1 := by
        have : l * s.eval x1 * (x2 - x1) = 0 := by linear_combination e1
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero hl hs1))
      subst hx12
      have hl1 : l = 1 := by
        have : (l - 1) * s.eval x2 = 0 := by linear_combination -e0
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hs1)
      subst hl1
      refine ⟨rfl, ?_⟩
      have : (a - c) * (y1 - y2) = 0 := by linear_combination -ht
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hac')
    · rw [hLa]
      have : (a - c) * b + b * (a - c) = 2 * b * (a - c) := by ring
      rw [this]; exact mul_ne_zero (mul_ne_zero h2 hb0) hac'
    · rw [hLc]
      have : (a - c) * d + d * (a - c) = 2 * d * (a - c) := by ring
      rw [this]; exact mul_ne_zero (mul_ne_zero h2 hd0) hac'
