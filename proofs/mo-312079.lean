import OMAStatements.S_mo_312079

open OMA.S_mo_312079

theorem OMA.solution : type_of% @OMA.S_mo_312079.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H G _ _ c z hc2 hz2 hc hccomm hzcomm N
    have hcc : c * c = 1 := by simpa only [pow_two] using hc2
    have hzz : z * z = 1 := by simpa only [pow_two] using hz2
    have hci : c⁻¹ = c := inv_eq_of_mul_eq_one_right hcc
    have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_right hzz
    have mem (p : H × G) : p ∈ N ↔ p = (1, 1) ∨ p = (c, z) := Iff.rfl
    have hn : N.Normal := by
      constructor
      intro p hp q
      rcases (mem p).mp hp with hp | hp
      · subst p
        change q * 1 * q⁻¹ ∈ N
        rw [mul_one, mul_inv_cancel]
        exact N.one_mem
      · subst p
        have comm : q * (c, z) = (c, z) * q :=
          Prod.ext (hccomm q.1) (hzcomm q.2)
        rw [comm, mul_assoc, mul_inv_cancel, mul_one]
        exact (mem _).mpr (Or.inr rfl)
    letI : N.Normal := hn
    have eq_iff (a b : H × G) :
        QuotientGroup.mk (s := N) a = QuotientGroup.mk (s := N) b ↔
          a⁻¹ * b ∈ N := QuotientGroup.eq
    have twist (h : H) (g : G) :
        QuotientGroup.mk (s := N) (h, g) =
          QuotientGroup.mk (s := N) (c * h, z * g) := by
      apply (eq_iff _ _).mpr
      apply (mem _).mpr
      right
      apply Prod.ext
      · change h⁻¹ * (c * h) = c
        rw [← mul_assoc, hccomm h⁻¹, mul_assoc, inv_mul_cancel, mul_one]
      · change g⁻¹ * (z * g) = z
        rw [← mul_assoc, hzcomm g⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    refine ⟨hn, ?_, twist, ?_⟩
    · intro a b hab
      rcases (mem _).mp ((eq_iff _ _).mp hab) with he | he
      · exact inv_mul_eq_one.mp (congrArg Prod.snd he)
      · exact (hc (by simpa using (congrArg Prod.fst he).symm)).elim
    · intro h g
      constructor
      · rintro ⟨k, hk⟩
        rcases (mem _).mp ((eq_iff _ _).mp hk) with he | he
        · left
          have hh : h⁻¹ * 1 = 1 := congrArg Prod.fst he
          simpa using hh
        · right
          have hh : h⁻¹ * 1 = c := congrArg Prod.fst he
          rw [mul_one] at hh
          simpa only [inv_inv, hci] using congrArg Inv.inv hh
      · rintro (rfl | he)
        · exact ⟨g, rfl⟩
        · subst h
          exact ⟨z * g, by simpa only [hcc] using twist c g⟩
  · intro u
    constructor
    · intro hu
      constructor
      · rw [norm_pow, hu, one_pow]
      · ring
    · constructor
      · intro hu
        have hu' : (u - 1) * (u + 1) = 0 := by
          calc
            (u - 1) * (u + 1) = u ^ 2 - 1 := by ring
            _ = 0 := by rw [hu, sub_self]
        rcases mul_eq_zero.mp hu' with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      · rintro (rfl | rfl) <;> norm_num
  · norm_num
