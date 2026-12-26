import OMAStatements.S_mo_216394

theorem OMA.solution : type_of% @OMA.S_mo_216394.main := by
  refine ⟨?_, ?_⟩
  · intro G U _ _ s hs n hn
    intro d3 f
    have hadd : ∀ a b : ZMod 2, s ^ (a + b).val = s ^ a.val * s ^ b.val := by
      intro a b
      have h2 : s ^ 2 = 1 := by rw [pow_two]; exact hs
      rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ h2]
    have hinv : ∀ a : ZMod 2, (s ^ a.val)⁻¹ = s ^ a.val := by
      intro a
      apply inv_eq_of_mul_eq_one_right
      rw [← mul_pow, hs, one_pow]
    have two : ∀ x : ZMod 2, x + x = 0 := by decide
    refine ⟨?_, ?_, ?_⟩
    · intro g h k l m
      simp only [f, hinv, ← hadd]
      have key : n h k * n l m + n (g * h) k * n l m + n g (h * k) * n l m
          + n g h * n (k * l) m + n g h * n k (l * m) + n g h * n k l = 0 := by
        have e1 := hn g h k
        have e2 := hn k l m
        linear_combination (n l m) * e1 + (n g h) * e2 - two (n g h * n l m)
      rw [key]
      simp
    · intro ν ω hν
      have split : ∀ g h k l, d3 (fun a b c => ν a b c * ω a b c) g h k l
          = d3 ν g h k l * d3 ω g h k l := by
        intro g h k l
        simp only [d3, mul_inv]
        ac_rfl
      constructor
      · intro H g h k l
        have := H g h k l
        rw [split, hν] at this
        exact mul_left_cancel (this.trans (mul_one _).symm)
      · intro H g h k l
        rw [split, hν, H, mul_one]
    · intro b hb g h k l
      simp only [d3, f, hinv, ← hadd]
      congr 2
      have e := hn h k l
      have e1 := hb g h
      linear_combination (b g) * e - (n k l) * e1 - two (b g * n k l)
  · intro g h k l ν
    have v0 : (0 : ZMod 2).val = 0 := rfl
    have v1 : (1 : ZMod 2).val = 1 := rfl
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    have cases2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases cases2 g with rfl | rfl <;> rcases cases2 h with rfl | rfl <;>
      rcases cases2 k with rfl | rfl <;> rcases cases2 l with rfl | rfl <;>
      simp [ν, h2, v0, v1, Complex.I_mul_I]
