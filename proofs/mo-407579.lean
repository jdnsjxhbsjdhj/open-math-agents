import OMAStatements.S_mo_407579
open Real OMA.S_mo_407579

private lemma fixed (a : ℤ) (z : ℂ) : (∀ t, rot a t z = z) ↔ a = 0 ∨ z = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    by_contra hz
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have eq := h (π / a)
    unfold rot at eq
    rw [mul_div_cancel₀ _ ha'] at eq
    exact Circle.exp_pi_ne_one (Circle.coe_eq_one.mp
      (mul_right_cancel₀ hz (eq.trans (one_mul z).symm)))
  · rintro (rfl | rfl) t <;> simp [rot]

theorem OMA.solution : type_of% @OMA.S_mo_407579.main := by
  have tr (a b : ℤ) (t : ℝ) (p : ℂ × ℂ) :
      changeChart (act a b t p) = act (-a) (b + 2*a) t (changeChart p) := by
    apply Prod.ext
    · simp [changeChart, act, rot, neg_mul]
      exact mul_comm _ _
    · have e : ((b + 2*a : ℤ) : ℝ) * t = b*t + (a*t + a*t) := by push_cast; ring
      simp only [changeChart, act, rot, e, Circle.exp_add, Circle.coe_mul]
      ring
  have pts (a b : ℤ) (p : ℂ × ℂ) : (∀ t, act a b t p = p) ↔
      (a = 0 ∨ p.1 = 0) ∧ (b = 0 ∨ p.2 = 0) := by
    simp only [act, Prod.ext_iff, forall_and, fixed]
  refine ⟨tr, ?_, fun _ _ _ _ => rfl, pts, ?_, ?_⟩
  · intro j t p
    rw [tr, show 1 - j + 2*j = j+1 by ring]
  · intro j hj p
    have h : j+1 ≠ 0 := by omega
    rw [pts]
    simp [hj.ne', h, Prod.ext_iff]
  · intro j t w hw
    simp only [act, rot, mul_zero, Prod.mk.injEq, true_and, ← Circle.exp_eq_one,
      ← Circle.coe_eq_one]
    exact ⟨fun h => mul_right_cancel₀ hw (h.trans (one_mul w).symm),
      fun h => by rw [h, one_mul]⟩
