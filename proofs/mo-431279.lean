import OMAStatements.S_mo_431279

open OMA.S_mo_431279

namespace OMA.P_mo_431279

open QuadraticAlgebra (norm norm_def isUnit_iff_norm_isUnit)

lemma L {x : R} {N : ℤ} (h : norm x ∣ N) (hN : N = 4 ∨ N = 9 ∨ N = 66 ∨ N = 121) :
    norm x = 1 ∨ norm x = N := by
  have nf : norm x = x.re ^ 2 + 30 * x.im ^ 2 := by rw [norm_def]; ring
  rw [nf] at h ⊢
  generalize x.re = a at h ⊢
  generalize x.im = b at h ⊢
  have := Int.le_of_dvd (by omega) h
  have : a ^ 2 + 30 * b ^ 2 ≤ 121 := by omega
  have h1 : -2 ≤ b := by nlinarith [sq_nonneg a]
  have h2 : b ≤ 2 := by nlinarith [sq_nonneg a]
  have h3 : -11 ≤ a := by nlinarith [sq_nonneg b]
  have h4 : a ≤ 11 := by nlinarith [sq_nonneg b]
  interval_cases a <;> interval_cases b <;> norm_num at h ⊢ <;> omega

lemma irr {z : R} (hk : norm z = 4 ∨ norm z = 9 ∨ norm z = 66 ∨ norm z = 121) :
    Irreducible z := by
  refine ⟨fun hu => ?_, fun x y h => ?_⟩
  · have := Int.isUnit_iff.1 (isUnit_iff_norm_isUnit.1 hu)
    omega
  · have hm : norm x * norm y = norm z := by rw [← map_mul, ← h]
    rcases L (Dvd.intro _ hm) hk with h1 | h1
    · exact .inl (isUnit_iff_norm_isUnit.2 (h1 ▸ isUnit_one))
    · rw [h1] at hm
      exact .inr (isUnit_iff_norm_isUnit.2 ((mul_eq_left₀ (by omega)).1 hm ▸ isUnit_one))

end OMA.P_mo_431279

open OMA.P_mo_431279

theorem OMA.solution : type_of% @OMA.S_mo_431279.main := by
  dsimp only
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : ℂ) two_pos
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (-5 : ℂ) two_pos
  refine ⟨by decide, by decide, irr (by decide), irr (by decide), irr (by decide),
    irr (by decide), irr (by decide), u, v, w, hu, hv, hw, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination v ^ 2 * w ^ 2 * hu - 2 * w ^ 2 * hv + 6 * hw
  · linear_combination -(v ^ 2) * (u ^ 2 * v ^ 2 + 11) * hu + 2 * (u ^ 2 * v ^ 2 + 11) * hv
      + u ^ 2 * v ^ 2 * hw
  · linear_combination -hu
  · linear_combination -hv
  · linear_combination v ^ 2 * hu - 2 * hv - hw
  · linear_combination v ^ 2 * hu - 2 * hv
  · linear_combination v ^ 2 * hu - 2 * hv
