import OMAStatements.S_mo_501721

open OMA.S_mo_501721 Topology

theorem OMA.solution : type_of% @OMA.S_mo_501721.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t
    constructor
    · have h1 : HasDerivAt (fun t : ℂ => t ^ 2 - 1) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).sub_const 1
      have h2 : HasDerivAt (fun t : ℂ => t * (t ^ 2 - 1)) (3 * t ^ 2 - 1) t := by
        have := (hasDerivAt_id t).mul h1
        refine this.congr_deriv ?_
        simp only [id]; ring
      exact h1.prodMk h2
    · intro h
      have a : 2 * t = 0 := congrArg Prod.fst h
      have b : 3 * t ^ 2 - 1 = 0 := congrArg Prod.snd h
      have t0 : t = 0 := by simpa using a
      rw [t0] at b; norm_num at b
  · ext ⟨x, y⟩
    constructor
    · rintro ⟨t, ht⟩
      simp only [F, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      simp only [Set.mem_ofPred_eq, Set.mem_setOf_eq]; ring
    · intro h
      change y ^ 2 = x ^ 2 * (x + 1) at h
      by_cases hx : x = 0
      · subst hx
        have hy : y = 0 := by
          have : y ^ 2 = 0 := by simpa using h
          exact pow_eq_zero_iff (two_ne_zero) |>.mp this
        subst hy
        exact ⟨1, by simp [F]⟩
      · refine ⟨y / x, ?_⟩
        have e : (y / x) ^ 2 - 1 = x := by
          rw [div_pow, h]; field_simp; ring
        simp only [F, e, Prod.mk.injEq, true_and]
        field_simp
  · intro s t
    constructor
    · intro h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      by_cases hz : t ^ 2 - 1 = 0
      · have hs : s ^ 2 - 1 = 0 := by rw [h1]; exact hz
        have ht' : (t - 1) * (t + 1) = 0 := by linear_combination hz
        have hs' : (s - 1) * (s + 1) = 0 := by linear_combination hs
        rcases mul_eq_zero.mp hs' with a | a <;> rcases mul_eq_zero.mp ht' with b | b
        · left; linear_combination a - b
        · right; left; exact ⟨by linear_combination a, by linear_combination b⟩
        · right; right; exact ⟨by linear_combination a, by linear_combination b⟩
        · left; linear_combination a - b
      · left; exact mul_right_cancel₀ hz h2
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · norm_num [F]
      · norm_num [F]
  · rw [LinearIndependent.pair_iff]
    intro a b h
    have h1 : a * 2 + b * (-2) = 0 := by simpa using congrArg Prod.fst h
    have h2 : a * 2 + b * 2 = 0 := by simpa using congrArg Prod.snd h
    constructor
    · linear_combination (h1 + h2) / 4
    · linear_combination (h2 - h1) / 4
  · intro X Z _ _ G hG p hp U hU
    obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
    refine ⟨(G '' Vᶜ)ᶜ, ?_, ?_⟩
    · refine (hG _ hV.isClosed_compl).isOpen_compl.mem_nhds ?_
      rintro ⟨q, hq, e⟩
      exact hq (hp q e ▸ hpV)
    · rintro z ⟨hz, q, rfl⟩
      by_cases hq : q ∈ V
      · exact ⟨q, hVU hq, rfl⟩
      · exact absurd ⟨q, hq, rfl⟩ hz
