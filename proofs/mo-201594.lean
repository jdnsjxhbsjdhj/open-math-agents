import OMAStatements.S_mo_201594

/-!
Source: https://mathoverflow.net/questions/201594
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

In the exponential field C_exp the integers are definable without
parameters: z is an integer iff exp(z w) = 1 for every w with exp w = 1.
This is the definability of Z (hence of N and true arithmetic) underlying the
lower bound in the question. Scope: the definability lemma, not the exact
Turing degree of the theory.
-/

open OMA.S_mo_201594

theorem OMA.solution : type_of% @OMA.S_mo_201594.main := by
  intro z
  constructor
  · intro h
    have h1 := h (2 * Real.pi * Complex.I) (by simpa using Complex.exp_two_pi_mul_I)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    refine ⟨n, ?_⟩
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    apply mul_right_cancel₀ hne
    rw [hn]
  · rintro ⟨n, rfl⟩ w hw
    obtain ⟨m, rfl⟩ := Complex.exp_eq_one_iff.mp hw
    rw [Complex.exp_eq_one_iff]
    exact ⟨n*m, by push_cast; ring⟩
