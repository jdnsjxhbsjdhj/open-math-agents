import OMAStatements.S_mo_96360

theorem OMA.solution : type_of% @OMA.S_mo_96360.main := by
  intro R V _ _ _ p m1 m2 m3 sgn hp1 hp2 hpadd hpneg hpsmul hp3 hA1 hA2 hA3 l1 l2 l3
  have hpl2 : ∀ x y, p (l2 x y) = xor (p x) (p y) := by
    intro x y
    dsimp only [l2]
    rw [sub_eq_add_neg, hpadd]
    · exact hp2 x y
    · rw [hp2 x y, hpneg, hpsmul, hp2 y x, Bool.xor_comm]
  refine ⟨hA1, ?_, ?_, ?_⟩
  · intro x y
    dsimp only [l2, sgn]
    cases hx : p x <;> cases hy : p y <;> simp [sub_eq_add_neg, add_comm]
  · intro x y
    dsimp only [l1, l2]
    rw [map_sub, map_smul, hA2 x y, hA2 y x]
    dsimp only [sgn]
    rw [hp1 x, hp1 y]
    cases hx : p x <;> cases hy : p y <;> simp <;> abel
  · intro x y z
    dsimp only [l1, l2, l3]
    have h1 := hA3 x y z
    have h2 := hA3 x z y
    have h3 := hA3 y x z
    have h4 := hA3 y z x
    have h5 := hA3 z x y
    have h6 := hA3 z y x
    have hm1_l3 : m1 (m3 x y z - sgn (p y) (p z) • m3 x z y - sgn (p x) (p y) • m3 y x z +
          sgn (p x) (p y) • sgn (p x) (p z) • m3 y z x +
          sgn (p y) (p z) • sgn (p x) (p z) • m3 z x y -
          sgn (p x) (p y) • sgn (p x) (p z) • sgn (p y) (p z) • m3 z y x) =
        m1 (m3 x y z) - sgn (p y) (p z) • m1 (m3 x z y) - sgn (p x) (p y) • m1 (m3 y x z) +
          sgn (p x) (p y) • sgn (p x) (p z) • m1 (m3 y z x) +
          sgn (p y) (p z) • sgn (p x) (p z) • m1 (m3 z x y) -
          sgn (p x) (p y) • sgn (p x) (p z) • sgn (p y) (p z) • m1 (m3 z y x) := by
      simp [map_add, map_sub, map_smul]
    rw [hm1_l3]
    have hpxy : p (m2 x y - sgn (p x) (p y) • m2 y x) = xor (p x) (p y) := hpl2 x y
    have hpyz : p (m2 y z - sgn (p y) (p z) • m2 z y) = xor (p y) (p z) := hpl2 y z
    have hpzx : p (m2 z x - sgn (p z) (p x) • m2 x z) = xor (p z) (p x) := hpl2 z x
    rw [hpxy, hpyz, hpzx]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      hp1, sgn] at h1 h2 h3 h4 h5 h6 ⊢
    have h1' : m1 (m3 x y z) = -(m3 (m1 x) y z + (if p x && true then (-1 : R) else 1) • m3 x (m1 y) z +
        (if xor (p x) (p y) && true then (-1 : R) else 1) • m3 x y (m1 z) +
        m2 (m2 x y) z - m2 x (m2 y z)) := by
      exact eq_neg_of_add_eq_zero_left (by rw [← h1]; abel)
    have h2' : m1 (m3 x z y) = -(m3 (m1 x) z y + (if p x && true then (-1 : R) else 1) • m3 x (m1 z) y +
        (if xor (p x) (p z) && true then (-1 : R) else 1) • m3 x z (m1 y) +
        m2 (m2 x z) y - m2 x (m2 z y)) := by
      exact eq_neg_of_add_eq_zero_left (by rw [← h2]; abel)
    have h3' : m1 (m3 y x z) = -(m3 (m1 y) x z + (if p y && true then (-1 : R) else 1) • m3 y (m1 x) z +
        (if xor (p y) (p x) && true then (-1 : R) else 1) • m3 y x (m1 z) +
        m2 (m2 y x) z - m2 y (m2 x z)) := by
      exact eq_neg_of_add_eq_zero_left (by rw [← h3]; abel)
    have h4' : m1 (m3 y z x) = -(m3 (m1 y) z x + (if p y && true then (-1 : R) else 1) • m3 y (m1 z) x +
        (if xor (p y) (p z) && true then (-1 : R) else 1) • m3 y z (m1 x) +
        m2 (m2 y z) x - m2 y (m2 z x)) := by
      exact eq_neg_of_add_eq_zero_left (by rw [← h4]; abel)
    have h5' : m1 (m3 z x y) = -(m3 (m1 z) x y + (if p z && true then (-1 : R) else 1) • m3 z (m1 x) y +
        (if xor (p z) (p x) && true then (-1 : R) else 1) • m3 z x (m1 y) +
        m2 (m2 z x) y - m2 z (m2 x y)) := by
      exact eq_neg_of_add_eq_zero_left (by rw [← h5]; abel)
    have h6' : m1 (m3 z y x) = -(m3 (m1 z) y x + (if p z && true then (-1 : R) else 1) • m3 z (m1 y) x +
        (if xor (p z) (p y) && true then (-1 : R) else 1) • m3 z y (m1 x) +
        m2 (m2 z y) x - m2 z (m2 y x)) := by
      exact eq_neg_of_add_eq_zero_left (by rw [← h6]; abel)
    rw [h1', h2', h3', h4', h5', h6']
    cases hx : p x <;> cases hy : p y <;> cases hz : p z <;> simp <;> abel
