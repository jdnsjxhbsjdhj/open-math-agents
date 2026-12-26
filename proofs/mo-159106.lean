import OMAStatements.S_mo_159106

/-!
Source: https://mathoverflow.net/questions/159106
Credit: @Kay0k1

Mirabolic height obstruction on right coset covers; rank-one failure of decay.
Use a real-place contragredient action with a nonzero covector fixed
by the rational subgroup and a central ray acting by positive scalars.
Every covering set has unbounded covector height. A central-ray-invariant
function satisfying even first-order decay there must vanish everywhere.
In rank one the mirabolic is trivial and cuspidality imposes no proper
parabolic conditions, so the constant function gives a counterexample
for full height. No assertion about decay modulo center or higher-rank
cuspidality. The real-place action and ray are supplied as data.
-/

open OMA.S_mo_159106

theorem OMA.solution : type_of% @OMA.S_mo_159106.main := by
  intro G V _ _ _ ρ P v z D hv hp hz cover
  have grow (C a : ℝ) (ha : 0 < a) : ∃ t : ℝ, 0 < t ∧ C < t*a := by
    obtain ⟨t,ht⟩ := exists_gt (max 0 (C/a))
    exact ⟨t,(max_lt_iff.mp ht).1,(div_lt_iff₀ ha).mp (max_lt_iff.mp ht).2⟩
  have big (C : ℝ) : ∃ d ∈ D, C < ‖ρ d v‖ := by
    obtain ⟨t,ht,h⟩ := grow C _ (norm_pos_iff.mpr hv)
    obtain ⟨d,hd,p,hp',rfl⟩ := cover (z t)
    refine ⟨_,hd,?_⟩
    simpa [map_mul,ContinuousLinearMap.mul_apply,hp p hp',hz t ht,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht] using h
  refine ⟨big,?_,?_⟩
  · rintro f hf hzf ⟨C,hC⟩ g
    by_contra ne
    have ng : ρ g v ≠ 0 := by
      intro e
      have u := congrArg (ρ g⁻¹) e
      rw [← ContinuousLinearMap.mul_apply,← map_mul,inv_mul_cancel,map_one] at u
      exact hv (by simpa using u)
    obtain ⟨t,ht,h⟩ := grow C _ (mul_pos (norm_pos_iff.mpr ng) (norm_pos_iff.mpr ne))
    obtain ⟨d,hd,p,hp',rfl⟩ := cover (z t * g)
    have b := hC _ hd
    rw [hf _ p hp',hzf t ht] at b
    apply h.not_ge
    simpa [map_mul,ContinuousLinearMap.mul_apply,hp p hp',hz t ht,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht,mul_assoc] using b
  · rintro ⟨C,hC⟩
    obtain ⟨d,hd,h⟩ := big C
    exact h.not_ge (by simpa using hC d hd)
