import OMAStatements.S_mo_288932

/-!
Source: https://mathoverflow.net/questions/288932
Credit: @Kay0k1

Homological core of the six-term computation in the question: in a cyclic six-term exact sequence of abelian groups with K1 of the quotient zero and zero index map out of a free abelian K0 of the quotient, the map K1(J) to K1(F) is an isomorphism, K0(J) to K0(F) is injective, and K0(F) to K0(F/J) has a group section, so K0(F) is K0(J) plus the free group. This reduces K(F) to K(J) but does not compute K(J); no C*-algebras, inverse semigroups or K-functors are formalized, the exact sequence and vanishing are hypotheses.
-/

open OMA.S_mo_288932 in
theorem OMA.solution : type_of% @OMA.S_mo_288932.main := by
  intro J0 F0 Q0 J1 F1 Q1 _ _ _ _ _ _ a b d0 c e d1 hab hbd hdc hce hed hda hd0 hQ1 ι φ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero c).2 (fun x hx => ?_)
    obtain ⟨y, rfl⟩ := (hdc x).1 hx
    exact hd0 y
  · intro y
    exact (hce y).1 (hQ1 _)
  · refine (injective_iff_map_eq_zero a).2 (fun x hx => ?_)
    obtain ⟨y, rfl⟩ := (hda x).1 hx
    rw [hQ1 y, map_zero]
  · have hsurj : ∀ q, ∃ y, b y = q := fun q => (hbd q).1 (hd0 q)
    choose t ht using hsurj
    let s' : (ι →₀ ℤ) →+ F0 :=
      Finsupp.liftAddHom (fun i => zmultiplesHom F0 (t (φ.symm (Finsupp.single i 1))))
    have key : b.comp s' = φ.symm.toAddMonoidHom := by
      ext i
      simp [s', ht]
    refine ⟨s'.comp φ.toAddMonoidHom, fun x => ?_⟩
    have := DFunLike.congr_fun key (φ x)
    simpa using this
