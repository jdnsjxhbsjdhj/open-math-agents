import OMAStatements.S_mo_424218

open OMA.S_mo_424218


theorem OMA.solution : type_of% @OMA.S_mo_424218.main := by
  classical
  have split (R A B C D : Type _) [CommRing R] [AddCommGroup A] [Module R A]
      [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
      [AddCommGroup D] [Module R D] (i : A →ₗ[R] B) (a : B →ₗ[R] R)
      (d : R →ₗ[R] C) (j : C →ₗ[R] D) (hi : Function.Injective i)
      (hia : LinearMap.ker a = LinearMap.range i)
      (had : LinearMap.ker d = LinearMap.range a)
      (hdj : LinearMap.ker j = LinearMap.range d) (hj : Function.Surjective j) :
      (Function.Surjective a → d = 0 ∧ Function.Bijective j) ∧
      (a = 0 → Function.Bijective i ∧ Function.Injective d) := by
    constructor
    · intro ha
      have hd : d = 0 := by
        apply LinearMap.ext
        intro x
        change d x = 0
        have hx : x ∈ LinearMap.ker d := by
          rw [had]
          exact ha x
        exact LinearMap.mem_ker.mp hx
      refine ⟨hd, ⟨LinearMap.ker_eq_bot.mp ?_, hj⟩⟩
      rw [hdj, hd, LinearMap.range_zero]
    · intro ha
      refine ⟨⟨hi, LinearMap.range_eq_top.mp ?_⟩, LinearMap.ker_eq_bot.mp ?_⟩
      · rw [← hia, ha, LinearMap.ker_zero]
      · rw [had, ha, LinearMap.range_zero]
  refine ⟨split, ?_, ?_, ?_⟩
  · intro k A B C D _ _ _ _ _ _ _ _ _ _ _ _ _ i a d j hi hia had hdj hj
    have hs := split k A B C D i a d j hi hia had hdj hj
    have dim (V W : Type _) [AddCommGroup V] [Module k V]
        [AddCommGroup W] [Module k W] [FiniteDimensional k V]
        (f : V →ₗ[k] W) :
        Module.finrank k (LinearMap.range f) + Module.finrank k (LinearMap.ker f) =
          Module.finrank k V := LinearMap.finrank_range_add_finrank_ker f
    constructor
    · intro ha
      have hsur : Function.Surjective a := by
        have hex : ∃ x, a x ≠ 0 := by
          by_contra! hn
          exact ha (LinearMap.ext fun x => hn x)
        obtain ⟨x, hx⟩ := hex
        intro y
        refine ⟨(y / a x) • x, ?_⟩
        rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
      obtain ⟨hd, hjb⟩ := hs.1 hsur
      have hr : Module.finrank k (LinearMap.range i) = Module.finrank k A :=
        (LinearEquiv.ofInjective i hi).finrank_eq.symm
      have hdim := dim B k a
      rw [LinearMap.range_eq_top.mpr hsur, finrank_top,
        CommSemiring.finrank_self, hia, hr] at hdim
      exact ⟨hd, hjb, by omega, (LinearEquiv.ofBijective j hjb).finrank_eq⟩
    · intro ha
      obtain ⟨hib, hd⟩ := hs.2 ha
      have hr : Module.finrank k (LinearMap.range d) = 1 := by
        rw [← (LinearEquiv.ofInjective d hd).finrank_eq, CommSemiring.finrank_self]
      have hdim := dim C D j
      rw [LinearMap.range_eq_top.mpr hj, finrank_top, hdj, hr] at hdim
      exact ⟨hib, hd, (LinearEquiv.ofBijective i hib).finrank_eq, hdim.symm⟩
  · intro R H _ _ _ w g ha hs
    let f : H →ₗ[R] R := w.flip g
    have hfg : f g = 0 := ha g
    have hp (x : H) : plMonodromy w g x = x + f x • g := rfl
    have hm (x : H) : plMonodromyInv w g x = x - f x • g := rfl
    have hnil (x : H) : f (f x • g) = 0 := by simp [hfg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext x
      change plMonodromy w g (plMonodromyInv w g x) = x
      simp [hp, hm, hnil]
    · ext x
      change plMonodromyInv w g (plMonodromy w g x) = x
      simp [hp, hm, hnil]
    · simp [hp, hfg]
    · have h (x : H) : (plMonodromy w g - (LinearMap.id : H →ₗ[R] H)) x = f x • g := by
        change plMonodromy w g x - x = _
        rw [hp, add_comm, add_sub_cancel_right]
      ext x
      change (plMonodromy w g - (LinearMap.id : H →ₗ[R] H)) ((plMonodromy w g - (LinearMap.id : H →ₗ[R] H)) x) = 0
      rw [h, h, hnil, zero_smul]
    · intro x y
      change w (x + w x g • g) (y + w y g • g) = _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, ha, mul_zero, add_zero]
      rw [hs g y]
      ring
    · intro ht x
      rw [hp]
      constructor
      · intro hx
        apply ht
        exact add_left_cancel (hx.trans (add_zero x).symm)
      · intro hx
        change f x = 0 at hx
        simp [hx]
  · have hv (p : ℤ × ℤ) : stdSymp.flip ((1 : ℤ), (0 : ℤ)) p = -p.2 := by
      change p.1 * 0 - p.2 * 1 = _
      ring
    have hp (a b : ℤ) : plMonodromy stdSymp ((1 : ℤ), (0 : ℤ)) (a, b) = (a - b, b) := by
      change (a, b) + stdSymp.flip ((1 : ℤ), (0 : ℤ)) (a, b) • ((1 : ℤ), (0 : ℤ)) = _
      rw [hv]
      ext <;> simp [sub_eq_add_neg]
    refine ⟨?_, ?_, ?_⟩
    · intro y
      exact ⟨(0, -y), by rw [hv]; exact neg_neg y⟩
    · rintro ⟨a, b⟩
      rw [hv]
      constructor
      · intro hb
        have : b = 0 := neg_eq_zero.mp hb
        subst b
        exact ⟨a, by ext <;> simp⟩
      · rintro ⟨n, hn⟩
        rw [hn]
        simp
    · intro n a b
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply, ih, hp, Nat.cast_succ]
        congr 1
        ring
