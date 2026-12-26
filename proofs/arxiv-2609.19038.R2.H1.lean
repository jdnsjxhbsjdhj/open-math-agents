import OMAReductions.R_arxiv_2609_19038_R2

/-!
Adapt the word process from Ruijun Wang, arXiv:2612.06963, Lemma 2.1.
Allow different outgoing witnesses to cover different parts of a word,
requiring only that their combined monotone cover be impossible.
-/

theorem OMA.solution : OMA.R_arxiv_2609_19038_R2.H1 := by
  classical
  intro n k q N W hN cover X _ _ _ _ F hF ⟨c,hc⟩
  let view (p : X → ℕ) (x : X) := W (c x) (p x)
  let bad (p : X → ℕ) (x : X) := ∃ i, x ≠ F i x ∧ W (c x) (p x) = W (c (F i x)) (p (F i x))
  let p : ℕ → X → ℕ := Nat.rec (fun _ => 0)
    (fun _ v x => if bad v x then v x + 1 else v x)
  have step t x : p (t+1) x = if bad (p t) x then p t x + 1 else p t x := rfl
  have mono x : Monotone fun t => p t x :=
    monotone_nat_of_le_succ fun t => by rw [step]; split <;> omega
  have hit x t r (h : r < p t x) : ∃ s < t, p s x = r ∧ bad (p s) x := by
    induction t with
    | zero => cases h
    | succ t ih =>
      rw [step] at h
      obtain h' | h' := Nat.lt_or_ge r (p t x)
      · obtain ⟨s,_,e⟩ := ih h'
        exact ⟨s,by omega,e⟩
      · split at h
        · exact ⟨t,by omega,by omega,‹_›⟩
        · omega
  have bound : ∀ t x, p t x < N := fun t => t.strongRecOn fun t ih x => by
    by_contra! h
    obtain ⟨_,_,_,i0,_⟩ := hit x t 0 (by omega)
    have : Nonempty (Fin n) := ⟨i0⟩
    choose! s hs hp i hi hv using hit x t
    apply cover (c x) (c ∘ (F · x)) i (fun r => p (s r) (F (i r) x))
    · intro r hr
      have h1 := hr.trans_le h
      exact ⟨ih _ (hs r h1) _, c.valid ⟨hi r h1,.inl ⟨_,rfl⟩⟩, (hp r h1 ▸ hv r h1 :)⟩
    · intro r u hru hu e
      rw [e]
      exact mono _ ((mono x).reflect_lt (by rw [hp r (by omega),hp u (by omega)]; omega)).le
  have mv (v : X → ℕ) (hv : Measurable v) : Measurable (view v) :=
    (measurable_of_countable ↿W).comp ((measurable_to_countable' hc).prodMk hv)
  have mp : ∀ t, Measurable (p t) := fun t => t.rec measurable_const fun t ih =>
    Measurable.ite (Measurable.exists fun i => (measurable_id.eq (hF i)).not.and
      ((mv _ ih).eq ((mv _ ih).comp (hF i)))).setOf (ih.add_const 1) ih
  let L x := ⨆ t, p t x
  have stable x : ∀ᶠ t in Filter.atTop, p t x = L x :=
    tendsto_atTop_ciSup (mono x) ⟨N,by rintro _ ⟨i,rfl⟩; exact (bound i x).le⟩
      ((isOpen_discrete {L x}).mem_nhds rfl)
  refine ⟨.mk (view L) ?_, fun a => mv L (.iSup mp) (measurableSet_singleton a)⟩
  suffices ∀ x i, x ≠ F i x → view L x ≠ view L (F i x) by
    rintro x y ⟨hne,⟨i,rfl⟩|⟨i,rfl⟩⟩
    exacts [this x i hne, (this y i hne.symm).symm]
  intro x i hi he
  obtain ⟨t,ht⟩ := Filter.eventually_atTop.1 ((stable x).and (stable (F i x)))
  obtain ⟨h1,h2⟩ := ht t le_rfl
  have := step t x
  rw [(ht (t+1) (by omega)).1,if_pos] at this
  · omega
  exact ⟨i,hi,h2 ▸ h1 ▸ he⟩
