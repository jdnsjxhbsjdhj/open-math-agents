import OMAStatements.S_mo_509185

open OMA.S_mo_509185

theorem OMA.solution : type_of% @OMA.S_mo_509185.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    have hc : (∑ k ∈ Finset.range (c + 1), (-1 : ℤ) ^ k * (Nat.choose c k : ℤ)) =
        (0 : ℤ) ^ c := by
      rw [← show (-1 : ℤ) + 1 = 0 by norm_num, add_pow]
      simp only [one_pow, mul_one]
    rw [hc]
    cases c <;> simp
  · intro R _ f g
    apply LinearMap.ext
    intro r
    change f * (g * r) + g * -(f * r) = 0
    ring
  · intro R _ _ f g hf hreg
    constructor
    · intro a b hab
      have h := congrArg Prod.snd hab
      change -(f * a) = -(f * b) at h
      exact mul_left_cancel₀ hf (neg_injective h)
    · ext p
      constructor
      · rintro ⟨r, rfl⟩
        change f * (g * r) + g * -(f * r) = 0
        ring
      · intro hp
        change f * p.1 + g * p.2 = 0 at hp
        have h : f * p.1 = g * (-p.2) := by
          rw [mul_neg]
          exact eq_neg_of_add_eq_zero_left hp
        obtain ⟨r, hr⟩ := hreg p.1 (-p.2) h
        refine ⟨r, Prod.ext ?_ ?_⟩
        · change g * r = p.1
          apply mul_left_cancel₀ hf
          rw [h, hr]
          ring
        · change -(f * r) = p.2
          rw [← hr, neg_neg]
  · intro r0 r1
    exact ⟨by rintro rfl; simp, fun _ k hk => Nat.choose_pos hk⟩
  · intro K _
    dsimp only
    let e : ThickPt K := TrivSqZeroExt.inr (R := K) (1 : K)
    change e ≠ 0 ∧ e * e = 0 ∧ ∀ x, e * x = 0 ↔ ∃ y, x = e * y
    have hm (x : ThickPt K) : e * x = TrivSqZeroExt.inr (R := K) x.fst := by
      ext <;> simp [e, TrivSqZeroExt.snd_mul]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have he := congrArg TrivSqZeroExt.snd h
      simpa [e] using he
    · rw [hm]
      simp [e]
    · intro x
      constructor
      · intro h
        have hx := congrArg TrivSqZeroExt.snd ((hm x).symm.trans h)
        have hzero : x.fst = 0 := by simpa using hx
        refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
        rw [hm]
        ext <;> simp [hzero]
      · rintro ⟨y, rfl⟩
        rw [hm (e * y), hm y]
        simp
