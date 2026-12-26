import OMAStatements.S_mo_330332

/-!
# Incompleteness obstruction to settling all questions by strong infinity axioms

Source: https://mathoverflow.net/questions/330332
Credit: @Kay0k1

The arithmetic sentence attached to a program code c says that c does not halt on input 0.
A set P of codes models the non-halting sentences certified by a theory. When the theory has a
computably enumerable list of axioms, P is computably enumerable. We prove that a sound such P
misses a true sentence, and that the same holds for the union of any computably enumerable
indexed hierarchy of sound theories, such as a scheme of stronger and stronger infinity axioms.
The statement does not formalize Ultimate L, large cardinals or provability in set theory.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330332.main := by
  have one : ∀ P : Nat.Partrec.Code → Prop, REPred P →
      (∀ c, P c → ¬ (Nat.Partrec.Code.eval c 0).Dom) →
      ∃ c, ¬ (Nat.Partrec.Code.eval c 0).Dom ∧ ¬ P c := by
    intro P hP hs
    by_contra h
    exact ComputablePred.halting_problem_not_re 0 (hP.of_eq fun c =>
      ⟨hs c, fun hc => by_contra fun hn => h ⟨c, hc, hn⟩⟩)
  refine ⟨one, ?_⟩
  intro P hP hs
  have hU : REPred fun c => ∃ n, P n c := by
    obtain ⟨g, hg, hdom⟩ : ∃ g : ℕ × Nat.Partrec.Code →. Unit, Partrec g ∧
        ∀ p, (g p).Dom ↔ P p.1 p.2 :=
      ⟨_, hP, fun p => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩⟩
    have hG : Nat.Partrec fun n => Part.bind (Encodable.decode (α := ℕ × Nat.Partrec.Code) n)
        fun a => (g a).map Encodable.encode := hg
    obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.1 hG
    have hdomE : ∀ p : ℕ × Nat.Partrec.Code,
        (Nat.Partrec.Code.eval e (Encodable.encode p)).Dom ↔ P p.1 p.2 := by
      intro p
      have hd : Encodable.decode (α := ℕ × Nat.Partrec.Code) (Encodable.encode p) = some p :=
        Encodable.encodek p
      rw [← hdom p, congrFun he (Encodable.encode p)]
      rw [hd]
      change (Part.bind (Part.some p) fun a => Part.map Encodable.encode (g a)).Dom ↔ (g p).Dom
      rw [Part.bind_some]
      rfl
    let f : Nat.Partrec.Code → ℕ → Option ℕ := fun c m =>
      Nat.Partrec.Code.evaln m.unpair.1 e (Encodable.encode (m.unpair.2, c))
    have hf : Computable₂ f := by
      have h1 : Primrec fun q : Nat.Partrec.Code × ℕ =>
          ((q.2.unpair.1, e), Encodable.encode (q.2.unpair.2, q.1)) :=
        Primrec.pair
          (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)) (Primrec.const e))
          (Primrec.encode.comp
            (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)) Primrec.fst))
      exact (Nat.Partrec.Code.primrec_evaln.comp h1).to_comp
    refine (Partrec.rfindOpt hf).dom_re.of_eq fun c => ?_
    rw [Nat.rfindOpt_dom]
    constructor
    · rintro ⟨m, a, ha⟩
      refine ⟨m.unpair.2, (hdomE (m.unpair.2, c)).1 ?_⟩
      exact Part.dom_iff_mem.2 ⟨a, Nat.Partrec.Code.evaln_sound ha⟩
    · rintro ⟨n, hn⟩
      obtain ⟨a, ha⟩ := Part.dom_iff_mem.1 ((hdomE (n, c)).2 hn)
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 ha
      refine ⟨Nat.pair k n, a, ?_⟩
      simpa [f, Nat.unpair_pair] using hk
  obtain ⟨c, hc, hn⟩ := one _ hU (fun c ⟨n, h⟩ => hs n c h)
  exact ⟨c, hc, fun n h => hn ⟨n, h⟩⟩
