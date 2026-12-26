import OMAStatements.S_mo_457552

open OMA.S_mo_457552

theorem OMA.solution : type_of% @OMA.S_mo_457552.main := by
  have dev : ∀ (R : Type _) [CommRing R] [IsNoetherianRing R]
      (C : Ideal R → Prop), C ⊤ →
      (∀ (I : Ideal R) (a : R), C (Submodule.colon I (Ideal.span {a})) →
        C (I ⊔ Ideal.span {a}) → C I) →
      (∀ P : Ideal R, P.IsPrime → C P) → ∀ I : Ideal R, C I := by
    intro R _ _ C ht hs hp I
    classical
    refine IsNoetherian.induction (P := C) ?_ I
    intro I ih
    by_cases htop : I = ⊤
    · simpa [htop] using ht
    by_cases hprime : Ideal.IsPrime I
    · exact hp I hprime
    have hbad : ∃ a b : R, a * b ∈ I ∧ a ∉ I ∧ b ∉ I := by
      by_contra hn
      apply hprime
      refine ⟨htop, ?_⟩
      intro a b hab
      by_cases ha : a ∈ I
      · exact Or.inl ha
      · exact Or.inr (by_contra fun hb => hn ⟨a, b, hab, ha, hb⟩)
    obtain ⟨a, b, hab, ha, hb⟩ := hbad
    have hle : I ≤ Submodule.colon I (Ideal.span {a}) := by
      intro x hx
      rw [Submodule.mem_colon]
      intro y hy
      simpa [smul_eq_mul, mul_comm] using Ideal.mul_mem_left I y hx
    have hb' : b ∈ Submodule.colon I (Ideal.span {a}) := by
      rw [Submodule.mem_colon]
      intro y hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
        Ideal.mul_mem_left I c hab
    apply hs I a
    · apply ih
      exact lt_of_le_of_ne hle (fun h => hb (h.ge hb'))
    · apply ih
      exact lt_of_le_of_ne le_sup_left (fun h => ha
        (h.ge ((le_sup_right : Ideal.span {a} ≤ I ⊔ Ideal.span {a}) (Ideal.mem_span_singleton_self a))))
  refine ⟨?_, dev, ?_⟩
  · intro R _ I a
    let A : Ideal R := Ideal.span {a}
    let J : Ideal R := Submodule.colon I A
    have hJ (r : R) : r ∈ J ↔ r * a ∈ I := by
      change r ∈ Submodule.colon I A ↔ _
      rw [Submodule.mem_colon]
      constructor
      · intro h
        simpa [smul_eq_mul, mul_comm] using h a (Ideal.subset_span (Set.mem_singleton a))
      · intro h y hy
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        simpa [smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
          Ideal.mul_mem_left I c h
    let m : R →ₗ[R] R := (LinearMap.id : R →ₗ[R] R).smulRight a
    let f := J.liftQ (I.mkQ.comp m) (by
      intro r hr
      change (Submodule.Quotient.mk (r * a) : R ⧸ I) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((hJ r).mp hr))
    let g := I.liftQ (I ⊔ A).mkQ (by
      intro r hr
      exact (Submodule.Quotient.mk_eq_zero _).mpr ((le_sup_left : I ≤ I ⊔ A) hr))
    have hf (r : R) : f (Submodule.Quotient.mk r) = Submodule.Quotient.mk (r * a) := rfl
    have hg (r : R) : g (Submodule.Quotient.mk r) = Submodule.Quotient.mk r := rfl
    refine ⟨f, g, hf, hg, ?_, ?_, ?_⟩
    · apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro x hx
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective J x
      rw [LinearMap.mem_ker, hf, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact (hJ r).mpr hx
    · apply le_antisymm
      · rintro x ⟨y, rfl⟩
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective J y
        rw [LinearMap.mem_ker, hf, hg, Submodule.Quotient.mk_eq_zero]
        exact (le_sup_right : A ≤ I ⊔ A) (Ideal.mul_mem_left A r (Ideal.mem_span_singleton_self a))
      · intro x hx
        obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective I x
        rw [LinearMap.mem_ker, hg, Submodule.Quotient.mk_eq_zero] at hx
        obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
        refine ⟨Submodule.Quotient.mk c, ?_⟩
        rw [hf]
        change I.mkQ (c * a) = I.mkQ (i + c * a)
        rw [map_add]
        have : I.mkQ i = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hi
        rw [this, zero_add]
    · intro x
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (I ⊔ A) x
      exact ⟨Submodule.Quotient.mk r, hg r⟩
  · intro R _ _ _ C ht hs hm
    exact dev R C ht hs (fun P hP => hm P hP.isMaximal')
