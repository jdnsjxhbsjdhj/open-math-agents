import OMAStatements.S_mo_507484

theorem OMA.solution : type_of% @OMA.S_mo_507484.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I _ S L F G e hF
    refine ⟨?_, ?_⟩
    · intro a b hab
      apply (e.equiv L.Carrier).symm.injective
      apply hF.1
      apply Subtype.ext
      funext i
      have hi := congr_arg (fun s => s.1 i) hab
      have ha := e.natural (L.proj i) ((e.equiv L.Carrier).symm a)
      have hb := e.natural (L.proj i) ((e.equiv L.Carrier).symm b)
      rw [Equiv.apply_symm_apply] at ha hb
      apply (e.equiv (S.Space i)).injective
      change e.equiv (S.Space i) (F.push (L.proj i) ((e.equiv L.Carrier).symm a)) =
             e.equiv (S.Space i) (F.push (L.proj i) ((e.equiv L.Carrier).symm b))
      rw [ha, hb]
      exact hi
    · intro t
      let s : OMA.S_mo_507484.LimitObj F :=
        ⟨fun i => (e.equiv (S.Space i)).symm (t.1 i),
         fun {i j} h => by
           apply (e.equiv (S.Space i)).injective
           rw [e.natural (S.trans h), Equiv.apply_symm_apply, Equiv.apply_symm_apply]
           exact t.2 h⟩
      rcases hF.2 s with ⟨a, ha⟩
      refine ⟨e.equiv L.Carrier a, ?_⟩
      apply Subtype.ext
      funext i
      have hi := congr_arg (fun u => u.1 i) ha
      change G.push (L.proj i) (e.equiv L.Carrier a) = t.1 i
      rw [← e.natural (L.proj i) a]
      change e.equiv (S.Space i) ((OMA.S_mo_507484.toLim F a).1 i) = t.1 i
      rw [hi]
      exact Equiv.apply_symm_apply (e.equiv (S.Space i)) (t.1 i)
  · intro I _ S L F G hF hG
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have h1 : OMA.S_mo_507484.toLim F p.1 = OMA.S_mo_507484.toLim F q.1 := by
        apply Subtype.ext
        funext i
        exact congr_arg (fun u => (u.1 i).1) hpq
      have h2 : OMA.S_mo_507484.toLim G p.2 = OMA.S_mo_507484.toLim G q.2 := by
        apply Subtype.ext
        funext i
        exact congr_arg (fun u => (u.1 i).2) hpq
      exact Prod.ext (hF.1 h1) (hG.1 h2)
    · intro t
      let s1 : OMA.S_mo_507484.LimitObj F :=
        ⟨fun i => (t.1 i).1, fun {i j} h => congr_arg Prod.fst (t.2 h)⟩
      let s2 : OMA.S_mo_507484.LimitObj G :=
        ⟨fun i => (t.1 i).2, fun {i j} h => congr_arg Prod.snd (t.2 h)⟩
      rcases hF.2 s1 with ⟨a, ha⟩
      rcases hG.2 s2 with ⟨b, hb⟩
      refine ⟨(a, b), ?_⟩
      apply Subtype.ext
      funext i
      exact Prod.ext (congr_arg (fun u => u.1 i) ha) (congr_arg (fun u => u.1 i) hb)
  · intro I _ S L F hF s
    rcases hF.2 s with ⟨a, ha⟩
    refine ⟨a, ha, ?_⟩
    intro b hb
    exact hF.1 (hb.trans ha.symm)
  · intro R
    refine ⟨?_, ?_⟩
    · intro a b hab
      exact congr_arg (fun u => u.1 PUnit.unit) hab
    · intro s
      refine ⟨s.1 PUnit.unit, ?_⟩
      apply Subtype.ext
      funext i
      cases i
      rfl
