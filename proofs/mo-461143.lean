import OMAStatements.S_mo_461143

open OMA.S_mo_461143

private theorem squarefree_factor (k : ℕ) :
    ∀ n : ℤ, n.natAbs = k → n ≠ 0 →
      ∃ d s : ℤ, n = d * s ^ 2 ∧ s ≠ 0 ∧ Squarefree d := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n hk hn
    by_cases h : Squarefree n
    · exact ⟨n, 1, by ring, one_ne_zero, h⟩
    · simp only [Squarefree, not_forall, Classical.not_imp] at h
      obtain ⟨p, ⟨m, hm⟩, hp⟩ := h
      have hm0 : m ≠ 0 := by
        intro he
        apply hn
        simp [hm, he]
      have hp0 : p ≠ 0 := by
        intro he
        apply hn
        simp [hm, he]
      have hp1 : p.natAbs ≠ 1 := fun he => hp (Int.isUnit_iff_natAbs_eq.mpr he)
      have hp2 : 2 ≤ p.natAbs := by
        have hpa : p.natAbs ≠ 0 := by simpa using hp0
        omega
      have hma : 0 < m.natAbs := Nat.pos_of_ne_zero (by simpa using hm0)
      have hprod : k = p.natAbs * p.natAbs * m.natAbs := by
        simpa only [hk, Int.natAbs_mul] using congrArg Int.natAbs hm
      have hlt : m.natAbs < k := by
        rw [hprod]
        nlinarith only [hp2, hma, Nat.mul_le_mul_right m.natAbs
          (Nat.mul_le_mul hp2 hp2)]
      obtain ⟨d, s, hs, hs0, hd⟩ := ih m.natAbs hlt m rfl hm0
      exact ⟨d, p * s, by rw [hm, hs]; ring, mul_ne_zero hp0 hs0, hd⟩

theorem OMA.solution : type_of% @OMA.S_mo_461143.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ a b d₁ d₂ c x y
    refine ⟨⟨by ring, by ring⟩, ?_⟩
    intro hc
    have hleft : (c ^ 3 * y) ^ 2 = c ^ 6 * y ^ 2 := by ring
    have hright : (c ^ 2 * x) ^ 3 + c ^ 4 * a * (c ^ 2 * x) + c ^ 6 * b =
        c ^ 6 * (x ^ 3 + a * x + b) := by ring
    rw [hleft, hright]
    exact ⟨congrArg (c ^ 6 * ·), mul_left_cancel₀ (pow_ne_zero 6 hc)⟩
  · intro n hn
    exact squarefree_factor n.natAbs n rfl hn
  · intro d
    simp only [Squarefree, dvd_neg]
