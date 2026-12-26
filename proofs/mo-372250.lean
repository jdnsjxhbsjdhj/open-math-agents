import OMAStatements.S_mo_372250

open OMA.S_mo_372250

theorem OMA.solution : type_of% @OMA.S_mo_372250.main := by
  intro G X _ _
  classical
  constructor
  · intro free Y _ p surj equiv
    rcases isEmpty_or_nonempty X with empty | ne
    · exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩
    let orbit := fun x : X => Set.range (fun g : G => g • x)
    have mem (x : X) : x ∈ orbit x := ⟨1, one_smul G x⟩
    have same (g : G) (x : X) : orbit (g • x) = orbit x := by
      ext z
      constructor
      · rintro ⟨a,rfl⟩
        exact ⟨a*g, mul_smul a g x⟩
      · rintro ⟨a,rfl⟩
        exact ⟨a*g⁻¹, by simp [mul_smul]⟩
    let rep := fun S : Set X => if h : S.Nonempty then h.choose else Classical.arbitrary X
    have hr (x : X) : rep (orbit x) ∈ orbit x := by
      have h : (orbit x).Nonempty := ⟨x, mem x⟩
      simp only [rep, dif_pos h]
      exact h.choose_spec
    choose a ha using fun x => (show ∃ g : G, g • x = rep (orbit x) from hr x)
    choose b hb using surj
    refine ⟨fun x => (a x)⁻¹ • b (rep (orbit x)), ?_, ?_⟩
    · intro x
      simp only [equiv, hb, ← ha x, inv_smul_smul]
    · intro g x
      have h : a (g • x) * g = a x := by
        symm
        apply inv_mul_eq_one.mp
        apply free _ x
        rw [mul_smul, mul_smul, ha, same, ← ha x, inv_smul_smul]
      change (a (g • x))⁻¹ • b (rep (orbit (g • x))) = g • (a x)⁻¹ • b (rep (orbit x))
      rw [same, ← h, mul_inv_rev, mul_smul, smul_inv_smul]
  · intro split g x h
    obtain ⟨s, _, hs⟩ := split (G × X) Prod.snd (fun z => ⟨(1,z),rfl⟩) (fun _ _ => rfl)
    have he : (s x).1 = g * (s x).1 := by
      have eq := hs g x
      rw [h] at eq
      exact congrArg Prod.fst eq
    exact mul_right_cancel (he.symm.trans (one_mul _).symm)
