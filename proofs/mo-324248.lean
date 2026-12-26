import OMAStatements.S_mo_324248

/-!
Source: https://mathoverflow.net/questions/324248
Credit: @Kay0k1

Conditional order bound for the orientation-preserving isometry group.
Assume each isometry commutes or anticommutes with J, and only the
identity commutes. Then every element is either the identity or one
fixed involution, so the order is at most two in every dimension.
The holonomy dichotomy itself is not proved here.
-/

open OMA.S_mo_324248

theorem OMA.solution : type_of% @OMA.S_mo_324248.main := by
  intro G V _ _ _ J dich rigid
  by_cases h : ∀ g : G, g = 1
  · exact ⟨1, one_mul _, fun g => Or.inl (h g)⟩
  push Not at h
  obtain ⟨a, ha⟩ := h
  have anti := (dich a).resolve_left (fun c => ha (rigid a c))
  have prod : ∀ g : G, (∀ x, g • J x = -J (g • x)) → g * a = 1 := by
    intro g hg
    apply rigid
    intro x
    rw [mul_smul, mul_smul, anti, smul_neg, hg, neg_neg]
  refine ⟨a, prod a anti, fun g => ?_⟩
  rcases dich g with c | c
  · exact Or.inl (rigid g c)
  · exact Or.inr (mul_right_cancel ((prod g c).trans (prod a anti).symm))
