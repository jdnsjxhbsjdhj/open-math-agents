import OMAStatements.S_mo_69922

open OMA.S_mo_69922 Complex

lemma act_mul (g h : Gam) (p : ℝ × ℝ × ℝ) : act (mul g h) p = act g (act h p) := by
  obtain ⟨t, m, k⟩ := g
  obtain ⟨t', m', k'⟩ := h
  obtain ⟨x, y, s⟩ := p
  simp only [act, mul, Prod.mk.injEq]
  push_cast
  refine ⟨by ring, by ring, by ring⟩

lemma act_one (p : ℝ × ℝ × ℝ) : act (0, 0, 0) p = p := by
  simp [act]

lemma act_free (g : Gam) (p : ℝ × ℝ × ℝ) (h : act g p = p) : g = (0, 0, 0) := by
  obtain ⟨t, m, k⟩ := g
  obtain ⟨x, y, s⟩ := p
  simp only [act, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hm : (m : ℝ) = 0 := by linarith
  have hk : (k : ℝ) = 0 := by linarith
  have ht : t = 0 := by rw [hm] at h3; linarith
  have hm' : m = 0 := by exact_mod_cast hm
  have hk' : k = 0 := by exact_mod_cast hk
  rw [ht, hm', hk']

theorem OMA.solution : type_of% @OMA.S_mo_69922.main := by
  refine ⟨act_mul, act_one, act_free, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y, s⟩ ⟨x', y', s'⟩
    constructor
    · rintro ⟨⟨t, m, k⟩, h⟩
      simp only [act, Prod.mk.injEq] at h
      exact ⟨⟨m, h.1.symm⟩, ⟨k, h.2.1.symm⟩⟩
    · rintro ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
      refine ⟨(s' - s - m * y, m, k), ?_⟩
      simp only at hm hk
      simp only [act, Prod.mk.injEq]
      exact ⟨hm.symm, hk.symm, by ring⟩
  · intro t t'
    simp only [mul, Prod.mk.injEq]
    push_cast
    exact ⟨by ring, by simp, by simp⟩
  · intro E _ _ ρ ρ1 ρm p
    have hp : p ∈ Orbit p := ⟨_, act_one p⟩
    refine ⟨?_, ?_⟩
    · intro v
      have hc : ∀ q : Orbit p, ∃ g, act g p = q.1 := fun q => q.2
      choose c hc using hc
      have uniq : ∀ g g' : Gam, act g p = act g' p → g = g' := by
        intro g g' h
        obtain ⟨t, m, k⟩ := g
        obtain ⟨t', m', k'⟩ := g'
        obtain ⟨x, y, s⟩ := p
        simp only [act, Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        have hm : m = m' := by
          have : (m : ℝ) = m' := by linarith
          exact_mod_cast this
        have hk : k = k' := by
          have : (k : ℝ) = k' := by linarith
          exact_mod_cast this
        subst hm hk
        have : t = t' := by linarith
        rw [this]
      refine ⟨fun q => ρ (c q) v, ⟨?_, ?_⟩, ?_⟩
      · intro q hq
        have : c q = (0, 0, 0) := uniq _ _ (by rw [hc q, hq, act_one])
        simp only [this, ρ1, LinearMap.id_apply]
      · intro g q q' h
        have : c q' = mul g (c q) := uniq _ _ (by rw [act_mul, hc, hc, h])
        simp only [this, ρm, LinearMap.comp_apply]
      · rintro f ⟨f0, feq⟩
        funext q
        have := feq (c q) ⟨p, hp⟩ q (hc q)
        rw [this, f0 ⟨p, hp⟩ rfl]
    · intro B hB f f' hf hf' q q'
      have key : ∀ q : Orbit p, B (f q) (f' q) = B (f ⟨p, hp⟩) (f' ⟨p, hp⟩) := by
        intro q
        obtain ⟨g, hg⟩ := q.2
        rw [hf g ⟨p, hp⟩ q hg, hf' g ⟨p, hp⟩ q hg, hB]
      rw [key q, key q']
  · intro n _ d
    let e : ℝ → ℂ := fun t => exp (2 * Real.pi * I * (d * t / n))
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have eadd : ∀ a b, e (a + b) = e a * e b := by
      intro a b
      simp only [e, ← exp_add]
      congr 1; push_cast; ring
    have eper : ∀ (a : ℝ) (z : ℤ), e (a + n * z) = e a := by
      intro a z
      rw [eadd]
      have : e (n * z) = 1 := by
        simp only [e]
        rw [← exp_int_mul_two_pi_mul_I (d * z)]
        congr 1; push_cast; field_simp
      rw [this, mul_one]
    have enorm : ∀ a, starRingEnd ℂ (e a) * e a = 1 := by
      intro a
      have h1 : starRingEnd ℂ (e a) = exp (-(2 * Real.pi * I * (d * a / n))) := by
        simp only [e, ← exp_conj]
        congr 1
        simp [map_ofNat]
      rw [h1]
      simp only [e, ← exp_add, neg_add_cancel, exp_zero]
    have shift : ∀ (j : ZMod n) (m k : ℤ) (t : ℝ),
        e (t + k * ((j + (m : ZMod n)).val : ℝ)) = e (t + k * ((j.val : ℝ) + m)) := by
      intro j m k t
      have : (n : ℤ) ∣ ((j.val : ℤ) + m) - ((j + (m : ZMod n)).val : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp [ZMod.natCast_val, ZMod.cast_id]
      obtain ⟨z, hz⟩ := this
      have hz' : ((j.val : ℝ) + m) = ((j + (m : ZMod n)).val : ℝ) + n * z := by
        have : ((j.val : ℤ) + m) = ((j + (m : ZMod n)).val : ℤ) + n * z := by omega
        exact_mod_cast this
      rw [hz']
      have : t + k * (((j + (m : ZMod n)).val : ℝ) + n * z)
          = (t + k * ((j + (m : ZMod n)).val : ℝ)) + n * ((k * z : ℤ) : ℝ) := by
        push_cast; ring
      rw [this, eper]
    let ρ : Gam → (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ) := fun g =>
      { toFun := fun v j => e (g.1 + g.2.2 * (j.val : ℝ)) * v (j + (g.2.1 : ZMod n))
        map_add' := fun v w => by funext j; simp [mul_add]
        map_smul' := fun c v => by funext j; simp; ring }
    have ρa : ∀ g v j, ρ g v j = e (g.1 + g.2.2 * (j.val : ℝ)) * v (j + (g.2.1 : ZMod n)) :=
      fun _ _ _ => rfl
    have e0 : e 0 = 1 := by simp [e]
    refine ⟨ρ, ?_, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun v => funext fun j => ?_
      simp [ρa, e0]
    · rintro ⟨t, m, k⟩ ⟨t', m', k'⟩
      refine LinearMap.ext fun v => funext fun j => ?_
      simp only [LinearMap.comp_apply, ρa, mul]
      rw [shift, ← mul_assoc, ← eadd]
      congr 1
      · congr 1; push_cast; ring
      · push_cast; rw [add_assoc]
    · intro g v w
      refine Fintype.sum_equiv (Equiv.addRight (g.2.1 : ZMod n)) _ _ fun j => ?_
      simp only [ρa, map_mul, Equiv.coe_addRight]
      rw [mul_mul_mul_comm, enorm, one_mul]
    · intro t
      refine LinearMap.ext fun v => funext fun j => ?_
      simp [ρa, e]
