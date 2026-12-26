import OMAStatements.S_mo_223844

open OMA.S_mo_223844

private theorem transfer {k K : Type} [Field k] [Field K] {p n : ℕ} [hp : Fact p.Prime]
    [CharP k p] {V : Bool → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (T : Theory k K p n V) : Nonempty (V false ≃ₗ[K] V true) := by
  let f : k × k → k × k := fun z => (z.1 ^ p, z.2 + z.1 ^ n)
  let g : k × k → k × k := fun z => (z.1, z.2 ^ p - z.1 ^ n)
  have a : admissible p n false true f := by
    refine ⟨.pow .fst p, .add .snd (.pow .fst n), ?_⟩
    intro z
    change (z.2 + z.1 ^ n) ^ p = (z.1 ^ p) ^ n ↔ z.2 = 0
    rw [add_pow_char, ← pow_mul, ← pow_mul, Nat.mul_comm n p,
      add_eq_right, pow_eq_zero_iff hp.out.ne_zero]
  have b : admissible p n true false g := by
    refine ⟨.fst, .sub (.pow .snd p) (.pow .fst n), ?_⟩
    intro z
    exact sub_eq_zero
  have gf : g ∘ f = fr p := by
    funext z
    simp only [Function.comp_apply, f, g, fr, add_pow_char, ← pow_mul, Nat.mul_comm n p,
      add_sub_cancel_right]
  have fg : f ∘ g = fr p := by
    funext z
    simp only [Function.comp_apply, f, g, fr, sub_add_cancel]
  have invert {i j : Bool} {u v : k × k → k × k} (d : admissible p n i j u)
      (e : admissible p n j i v) (eq : v ∘ u = fr p) :
      Function.Bijective ((T.pull d) ∘ (T.pull e)) := by
    have h : admissible p n i i (v ∘ u) := by
      refine ⟨?_, ?_, fun z => (e.2.2 (u z)).trans (d.2.2 z)⟩ <;> rw [eq]
      · exact .pow .fst p
      · exact .pow .snd p
    have fact : ∀ w : k × k → k × k, w = fr p → ∀ hw : admissible p n i i w,
        Function.Bijective (T.pull hw) := by
      rintro w rfl hw
      exact T.frobenius hw
    rw [show (T.pull d) ∘ (T.pull e) = ⇑(T.pull h) from funext (T.comp d e h)]
    exact fact _ eq h
  exact ⟨LinearEquiv.ofBijective (T.pull b)
    ⟨(invert a b gf).1.of_comp, (invert b a fg).2.of_comp⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_223844.main := by
  intro k K _ _ p n _ _ A B _ _ _ _ S T h
  obtain ⟨s⟩ := transfer S
  obtain ⟨t⟩ := transfer T
  obtain ⟨e⟩ := h
  exact ⟨s.symm.trans (e.trans t)⟩
