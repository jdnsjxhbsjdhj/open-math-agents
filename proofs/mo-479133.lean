import OMAStatements.S_mo_479133

theorem OMA.solution : type_of% @OMA.S_mo_479133.main := by
  have inj (C D : Type) (f : C → D) (hf : Function.Surjective f) :
      Function.Injective (fun p : OMA.S_mo_479133.AutMap f => p.1.1) := by
    intro p q e
    change p.1.1 = q.1.1 at e
    apply Subtype.ext
    refine Prod.ext e ?_
    apply Equiv.ext
    intro y
    obtain ⟨x,rfl⟩ := hf y
    rw [← p.2 x, ← q.2 x, e]
  refine ⟨inj, ?_, ?_⟩
  · intro C D f H hf hH
    exact hH.preimage (inj C D f hf).injOn
  · intro g h d R hd e
    have low (hh : 1 ≤ h) : h ≤ g := by
      have a : 0 ≤ (d : ℤ) - 1 := by omega
      have b : 0 ≤ 2 * (h : ℤ) - 2 := by omega
      have t := mul_nonneg a b
      nlinarith [show (0 : ℤ) ≤ R by omega]
    refine ⟨low, fun hh => hh.trans (low (by omega)), ?_⟩
    rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      norm_num at e
      omega
    · rintro rfl
      norm_num at e
      omega
    · intro hh
      apply Int.ofNat_inj.mp
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ h)]
      push_cast at *
      linarith
