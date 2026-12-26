import OMAStatements.S_mo_29425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_29425.main := by
  intro tau htau G hG act
  have hpi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b, t⟩ _ ⟨z, u⟩ h
    simp only [act, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ht : (t : ℂ) = 0 := by
      have h3 : (Real.pi : ℂ) * Complex.I * t = 0 := by linear_combination h2
      exact (mul_eq_zero.mp h3).resolve_left hpi
    have h4 : (a : ℂ) + b * tau = 0 := by linear_combination h1
    have hb : (b : ℝ) = 0 := by
      have h5 := congrArg Complex.im h4
      simp at h5
      exact_mod_cast h5.resolve_right htau
    have hb' : b = 0 := by exact_mod_cast hb
    subst hb'
    have ha : a = 0 := by
      have h6 : (a : ℂ) = 0 := by simpa using h4
      exact_mod_cast h6
    have ht' : t = 0 := by exact_mod_cast ht
    subst ha
    subst ht'
    rfl
  · rintro ⟨a, b, t⟩ hg z u
    obtain ⟨k, hk⟩ := (hG _).1 hg
    have hk' : a = t + 2 * k := by
      simp only at hk
      omega
    subst hk'
    simp only [act]
    rw [Complex.exp_add, mul_comm ((Real.pi : ℂ) * Complex.I) (t : ℂ), Complex.exp_int_mul,
      Complex.exp_pi_mul_I, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
    ring
  · intro z z'
    constructor
    · rintro ⟨⟨a, b, t⟩, hg, h⟩
      obtain ⟨k, hk⟩ := (hG _).1 hg
      simp only [act, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have ht : (t : ℂ) = 0 := by
        have h3 : (Real.pi : ℂ) * Complex.I * t = 0 := by linear_combination h2
        exact (mul_eq_zero.mp h3).resolve_left hpi
      have ht' : t = 0 := by exact_mod_cast ht
      have hk' : a = 2 * k := by
        simp only at hk
        omega
      subst hk'
      refine ⟨k, b, ?_⟩
      rw [← h1]
      push_cast
      ring
    · rintro ⟨c, d, h⟩
      refine ⟨(2 * c, d, 0), (hG _).2 (by simp), ?_⟩
      simp [act, h]
  · let pr : G →+ ℤ × ℤ :=
      { toFun := fun g => ((g : ℤ × ℤ × ℤ).1, (g : ℤ × ℤ × ℤ).2.1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let incl : ℤ × ℤ →+ G :=
      { toFun := fun m => ⟨(2 * m.1, m.2, 0), (hG _).2 (by simp)⟩
        map_zero' := rfl
        map_add' := fun m n => by
          apply Subtype.ext
          simp [mul_add] }
    let y : G →+ ℤ :=
      { toFun := fun g => ((g : ℤ × ℤ × ℤ).1 - (g : ℤ × ℤ × ℤ).2.2) / 2
        map_zero' := rfl
        map_add' := fun g h => by
          have h1 := (hG _).1 g.2
          have h2 := (hG _).1 h.2
          simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add]
          omega }
    have hy : ∀ m : ℤ × ℤ, (y.comp incl) m = m.1 := by
      intro m
      change (2 * m.1 - 0) / 2 = m.1
      omega
    have key : ¬ ∃ w : ℤ × ℤ →+ ℤ, (w.comp pr).comp incl = y.comp incl := by
      rintro ⟨w, hw⟩
      have h1 := DFunLike.congr_fun hw (1, 0)
      rw [hy] at h1
      change w (2, 0) = 1 at h1
      have h2 : w (2, 0) = w (1, 0) + w (1, 0) := by
        rw [← map_add]
        rfl
      omega
    refine ⟨pr, incl, fun _ => rfl, fun _ => rfl, ?_, ?_, y, hy, key, ?_, ?_⟩
    · rintro ⟨a, b⟩
      exact ⟨⟨(a, b, a), (hG _).2 (by simp)⟩, rfl⟩
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      have h1 : ((2 * a, b, 0) : ℤ × ℤ × ℤ) = (2 * c, d, 0) := congrArg Subtype.val h
      simp only [Prod.mk.injEq] at h1
      ext
      · change a = c
        omega
      · exact h1.2.1
    · rintro ⟨w, hw⟩
      exact key ⟨w, by rw [hw]⟩
    · refine ⟨AddMonoidHom.fst ℤ ℤ, ?_⟩
      apply DFunLike.ext
      intro m
      rw [AddMonoidHom.nsmul_apply, hy]
      change 2 * m.1 = 2 • m.1
      simp
