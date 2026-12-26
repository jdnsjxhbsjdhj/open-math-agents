import OMAStatements.S_mo_338131

-- Problem: What is known at $\ell = p$ about realizing Jacquet-Langlands & local Langlands as the cohomology of Lubin-Tate space with level structure?
-- Upstream: formal-conjectures statements/mo-338131.lean:0 (declaration OMA.S_mo_338131.main)

open OMA.S_mo_338131

theorem OMA.solution : type_of% @OMA.S_mo_338131.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p x y h
    have hv : x.val = y.val := congrArg CompletedCohomology.val h
    cases x
    cases y
    cases hv
    rfl
  · intro p hp
    have hp1 : 1 < p := hp.one_lt
    refine ⟨⟨fun s k => ((p ^ k : ℕ) : ZMod (p ^ s)), ?_, ?_⟩, ?_⟩
    · intro s k
      exact map_natCast (projMod p s) (p ^ k)
    · intro s
      refine ⟨s, fun k hk => ?_⟩
      rw [CharP.cast_eq_zero_iff (ZMod (p ^ s)) (p ^ s)]
      exact Nat.pow_dvd_pow p hk
    · intro r y hy
      obtain ⟨m, hm⟩ := y.uniformLevel
      have h1 := congrArg (fun z => z.val (r + m + 1) m) hy
      simp only [naiveToCompleted, smulCompleted] at h1
      rw [hm (r + m + 1) m le_rfl, ← Nat.cast_mul, ← pow_add] at h1
      have h2 := (CharP.cast_eq_zero_iff (ZMod (p ^ (r + m + 1))) (p ^ (r + m + 1)) (p ^ (r + m))).1 h1.symm
      have h3 := (Nat.pow_dvd_pow_iff_le_right hp1).1 h2
      omega
  · intro p hp x hx
    have hp0 : 0 < p := hp.pos
    have key : ∀ s k, x.val s k = 0 := by
      intro s k
      have h1 := congrArg (fun z => z.val (s + 1) k) hx
      simp only [smulCompleted, zeroCompleted] at h1
      rw [← x.compat s k]
      have : NeZero (p ^ (s + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have ha' : (((x.val (s + 1) k).val : ℕ) : ZMod (p ^ (s + 1))) = x.val (s + 1) k :=
        ZMod.natCast_zmod_val _
      rw [← ha'] at h1 ⊢
      rw [← Nat.cast_mul, CharP.cast_eq_zero_iff (ZMod (p ^ (s + 1))) (p ^ (s + 1))] at h1
      rw [map_natCast, CharP.cast_eq_zero_iff (ZMod (p ^ s)) (p ^ s)]
      exact Nat.dvd_of_mul_dvd_mul_left hp0 (by rw [← pow_succ']; exact h1)
    cases x with
    | mk val compat finiteLevel =>
      have hval : val = fun _ _ => 0 := by
        funext s k
        exact key s k
      subst hval
      rfl
  · intro H K _ _ _
    classical
    constructor
    · rintro ⟨φ, hinv, hnorm⟩ hc
      have hs : ∀ y : H, φ (Pi.single y 1) = φ (Pi.single 1 1) := by
        intro y
        rw [← hinv y (Pi.single 1 1)]
        congr 1
        funext x
        simp only [regAct, Pi.single_apply, inv_mul_eq_one]
        by_cases hxy : x = y
        · subst hxy
          simp
        · simp [hxy, Ne.symm hxy]
      have hn : normVec H K = ∑ y : H, Pi.single y (1 : K) := by
        funext x
        simp [normVec, Finset.sum_apply, Pi.single_apply]
      rw [hn, map_sum] at hnorm
      simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, zero_mul] at hnorm
      exact zero_ne_one hnorm
    · intro hc
      refine ⟨{ toFun := fun f => (Fintype.card H : K)⁻¹ * ∑ x, f x,
                map_add' := ?_, map_smul' := ?_ }, ?_, ?_⟩
      · intro f g
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        ring
      · intro c f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← Finset.mul_sum]
        ring
      · intro h f
        simp only [LinearMap.coe_mk, AddHom.coe_mk, regAct]
        congr 1
        exact Equiv.sum_comp (Equiv.mulLeft h⁻¹) f
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, normVec, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one]
        exact inv_mul_cancel₀ hc
