import OMAStatements.S_mo_405411

open OMA.S_mo_405411 Nat.Partrec Nat.Partrec.Code

lemma gap_fixed : ∃ f : Code → Code, Computable f ∧
    ∀ e : Code, (f e).eval 0 = e.eval (Encodable.encode (f e)) := by
  have hF : Partrec₂ (fun (c : Code) (p : ℕ) =>
      (Denumerable.ofNat Code p.unpair.1).eval (Encodable.encode (curry c p.unpair.1))) := by
    have h1 : Computable (fun q : Code × ℕ => Denumerable.ofNat Code q.2.unpair.1) :=
      (Computable.ofNat Code).comp
        (Computable.fst.comp (Computable.unpair.comp Computable.snd))
    have h2 : Computable (fun q : Code × ℕ => Encodable.encode (curry q.1 q.2.unpair.1)) :=
      Computable.encode.comp (primrec₂_curry.to_comp.comp Computable.fst
        (Computable.fst.comp (Computable.unpair.comp Computable.snd)))
    exact eval_part.comp h1 h2
  obtain ⟨c₀, hc⟩ := fixed_point₂ hF
  refine ⟨fun e => curry c₀ (Encodable.encode e), ?_, ?_⟩
  · exact primrec₂_curry.to_comp.comp (Computable.const c₀) Computable.encode
  · intro e
    simp only [eval_curry]
    rw [hc]
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode]

lemma late_halt (N k : ℕ) (hk : k ≤ N) : (Code.const (N + 2)).evaln k 0 = Option.none := by
  rcases h : (Code.const (N + 2)).evaln k 0 with _ | x
  · rfl
  exfalso
  cases k with
  | zero => simp [evaln] at h
  | succ k =>
    have h' : x ∈ (comp succ (Code.const (N + 1))).evaln (k + 1) 0 := h
    simp only [evaln, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff] at h'
    obtain ⟨_, _, y, hy, hx⟩ := h'
    obtain ⟨_, hg, _⟩ := hx
    have hyk : y ≤ k := by
      by_contra hc
      simp [guard, hc] at hg
    have hy' : y = N + 1 := by
      have := evaln_sound hy
      rw [eval_const] at this
      exact Part.mem_some_iff.mp this
    omega

theorem OMA.solution : type_of% @OMA.S_mo_405411.main := by
  intro Gapped hG
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h2 := h.not
    refine ComputablePred.halting_problem 0 (h2.of_eq fun c => ?_)
    rw [hG c, not_not]
  · obtain ⟨f, hf, heq⟩ := gap_fixed
    refine ⟨f, hf, ?_⟩
    intro e PG PL henum hsG hsL
    have hnot : ¬ PG (f e) := by
      intro hp
      have hd : ((f e).eval 0).Dom := by
        rw [heq e]
        exact (henum _).mpr hp
      exact (hG _).mp (hsG _ hp) hd
    have hgap : Gapped (f e) := by
      rw [hG, heq e, henum]
      exact hnot
    exact ⟨hgap, hnot, fun hl => hsL _ hl hgap⟩
  · intro N
    obtain ⟨c, hc⟩ := exists_code.1 _root_.Nat.Partrec.none
    refine ⟨c, Code.const (N + 2), ?_, ?_, ?_⟩
    · rw [hG, hc]
      simp
    · rw [hG, eval_const]
      simp
    · intro k hk
      rw [late_halt N k hk]
      rcases h : c.evaln k 0 with _ | x
      · rfl
      · have := evaln_sound h
        rw [hc] at this
        exact absurd this (Part.notMem_none _)
