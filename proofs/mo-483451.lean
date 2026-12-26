import OMAStatements.S_mo_483451

open OMA.S_mo_483451

theorem OMA.solution : type_of% @OMA.S_mo_483451.main := by
  intro n hn V _ _ v f e T hn2 hv hf hs hT
  obtain ⟨w, hw⟩ := hs 1
  have ker (t : ZMod n) : trivialSign (T t) ↔ n ∣ e ∨ t = 0 := by
    constructor
    · rintro (hp | hm)
      · have h := hp w
        rw [hT, hw, mul_one, add_eq_left, smul_eq_zero, mul_eq_zero,
          ZMod.natCast_eq_zero_iff] at h
        exact h.resolve_right hv
      · have h := congrArg f (hm w)
        rw [hT, map_add, map_smul, hf, smul_zero, add_zero, map_neg, hw] at h
        have hz : ((2 : ℕ) : ZMod n) = 0 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.cast_add, Nat.cast_one,
            ← sub_neg_eq_add, sub_eq_zero]
          exact h
        exact False.elim ((Nat.not_dvd_of_pos_of_lt (by decide) hn2)
          ((ZMod.natCast_eq_zero_iff 2 n).mp hz))
    · intro h
      left
      intro x
      rcases h with h | h
      · simp [hT, (ZMod.natCast_eq_zero_iff e n).mpr h]
      · simp [hT, h]
  refine ⟨ker, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ht⟩ hd
    exact ht ((ker t).mpr (.inl hd))
  · exact fun h => ⟨1, fun ht => one_ne_zero (((ker 1).mp ht).resolve_left h)⟩
  · intro he hlt t ht h
    exact Nat.not_dvd_of_pos_of_lt he hlt (((ker t).mp h).resolve_right ht)
