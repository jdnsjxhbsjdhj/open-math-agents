import OMAStatements.S_mo_394191

/-!
# A torsor is trivialized by base change to itself

Source: https://mathoverflow.net/questions/394191
Credit: @Kay0k1

Proof that for a free action whose orbits are the fibres of the projection, the map
(g, p) |-> (p, g p) is a bijection of G x P onto the fibre product, compatible with the projection
and the G-action. Scope: sets and group actions only, no schemes or etale morphisms, and the
question of the post is not decided. Partial fit.
-/

open OMA.S_mo_394191

theorem OMA.solution : type_of% @OMA.S_mo_394191.main := by
  intro G P X _ _ pr hfree horb
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro gp _
    exact (horb gp.2 (gp.1 • gp.2)).mpr ⟨gp.1, rfl⟩
  · rintro ⟨g, p⟩ _ ⟨g', p'⟩ _ h
    simp only [comparison, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1
    have h3 : (g'⁻¹ * g) • p = p := by
      rw [mul_smul, h2, inv_smul_smul]
    have h4 := hfree _ _ h3
    have h5 : g = g' := by
      have := congrArg (fun t => g' * t) h4
      simpa using this
    rw [h5]
  · rintro ⟨p, q⟩ hpq
    obtain ⟨g, hg⟩ := (horb p q).mp hpq
    exact ⟨(g, p), Set.mem_univ _, by simp [comparison, hg]⟩
  · intro g p
    rfl
  · intro h g p
    simp [comparison, mul_smul]
