import OMAStatements.S_mo_370813

/-!
Source: https://mathoverflow.net/questions/370813
Credit: @Kay0k1

Truncated p-series blueshift calculation. After Euler class inversion the relation a x^i + b x^j + u x^k = 0 with nilpotent lower coefficient and invertible leading coefficient forces b to be a unit. Killing b collapses the ring. No spectrum or general Tate comparison is constructed.
-/

open OMA.S_mo_370813

theorem OMA.solution : type_of% @OMA.S_mo_370813.main := by
  intro R _ x a b u i j k hx hu ha rel
  obtain ⟨m, hm⟩ := ha
  have div : b ∣ (u * x^k - (-(a * x^i))) :=
    ⟨-(x^j), by linear_combination rel⟩
  have d := div.trans (sub_dvd_pow_sub_pow (u*x^k) (-(a*x^i)) m)
  rw [neg_pow, mul_pow a, hm, zero_mul, mul_zero, sub_zero] at d
  have hb := isUnit_of_dvd_unit d ((hu.mul (hx.pow k)).pow m)
  refine ⟨hb, fun h r => ?_⟩
  obtain ⟨v, hv⟩ := hb
  calc
    r = (↑v * ↑v⁻¹) * r := by simp
    _ = 0 := by rw [hv, h, zero_mul, zero_mul]
