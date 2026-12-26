import OMAStatements.S_mo_504469

private lemma smul_sub_eq {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    (act : OMA.S_mo_504469.GMod G M) (g : G) (a b : M) :
    act.smul g (a - b) = act.smul g a - act.smul g b := by
  have h0 : act.smul g 0 = 0 := by
    have := act.smul_add g 0 0
    rw [add_zero] at this
    have h := congr_arg (fun x => x - act.smul g 0) this
    simpa using h.symm
  have hneg : act.smul g (-b) = -act.smul g b := by
    have hadd := act.smul_add g b (-b)
    rw [add_neg_cancel, h0] at hadd
    exact eq_neg_of_add_eq_zero_right hadd.symm
  rw [sub_eq_add_neg, act.smul_add, hneg, ← sub_eq_add_neg]

theorem OMA.solution : type_of% @OMA.S_mo_504469.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ M _ act m
    funext p
    rcases p with ⟨g, h⟩
    simp only [OMA.S_mo_504469.d1, OMA.S_mo_504469.d0, Pi.zero_apply,
      smul_sub_eq, act.mul_smul]
    abel
  · intro G _ M _ act f
    funext t
    rcases t with ⟨g, h, k⟩
    simp only [OMA.S_mo_504469.d2, OMA.S_mo_504469.d1, Pi.zero_apply,
      act.smul_add, smul_sub_eq, act.mul_smul, mul_assoc]
    abel
  · intro G _ M _ act m
    constructor
    · intro hm g
      have hg := congr_fun hm g
      simp only [OMA.S_mo_504469.d0, Pi.zero_apply, sub_eq_zero] at hg
      exact hg
    · intro hm
      funext g
      simp only [OMA.S_mo_504469.d0, Pi.zero_apply, hm g, sub_self]
  · intro G _ M _
    let toHom : OMA.S_mo_504469.Z1 (OMA.S_mo_504469.trivialGMod G M) →
        (G →* Multiplicative M) := fun f =>
      { toFun := fun g => Multiplicative.ofAdd (f.1 g)
        map_mul' := fun g h => by
          have hgh := congr_fun f.2 (g, h)
          simp only [OMA.S_mo_504469.d1, OMA.S_mo_504469.trivialGMod,
            Pi.zero_apply] at hgh
          have heq : f.1 (g * h) = f.1 g + f.1 h := by
            have := congr_arg (fun x => x + f.1 (g * h)) hgh
            simp only [zero_add] at this
            rw [← this]
            abel
          rw [heq, ofAdd_add]
        map_one' := by
          have h1 := congr_fun f.2 (1, 1)
          simp only [OMA.S_mo_504469.d1, OMA.S_mo_504469.trivialGMod,
            Pi.zero_apply, mul_one] at h1
          have hz : f.1 1 = 0 := by simpa using h1
          rw [hz, ofAdd_zero] }
    let toFunQ : OMA.S_mo_504469.H1 (OMA.S_mo_504469.trivialGMod G M) →
        (G →* Multiplicative M) :=
      Quotient.lift toHom (fun f1 f2 h => by
        rcases h with ⟨m, hm⟩
        ext g
        have hg := hm g
        simp only [OMA.S_mo_504469.d0, OMA.S_mo_504469.trivialGMod,
          sub_self, sub_eq_zero] at hg
        exact congr_arg Multiplicative.ofAdd hg)
    let invFunQ : (G →* Multiplicative M) →
        OMA.S_mo_504469.H1 (OMA.S_mo_504469.trivialGMod G M) := fun φ =>
      Quotient.mk (OMA.S_mo_504469.cohom1Setoid (OMA.S_mo_504469.trivialGMod G M))
        ⟨fun g => Multiplicative.toAdd (φ g), by
          funext p
          rcases p with ⟨g, h⟩
          simp only [OMA.S_mo_504469.d1, OMA.S_mo_504469.trivialGMod,
            Pi.zero_apply, map_mul, toAdd_mul]
          abel⟩
    refine ⟨{ toFun := toFunQ, invFun := invFunQ, left_inv := ?_, right_inv := ?_ }⟩
    · intro q
      refine Quotient.inductionOn q ?_
      intro f
      apply Quotient.sound
      refine ⟨0, fun g => ?_⟩
      change Multiplicative.toAdd (Multiplicative.ofAdd (f.1 g)) - f.1 g = 0 - 0
      simp
    · intro φ
      ext g
      change Multiplicative.ofAdd (Multiplicative.toAdd (φ g)) = φ g
      simp
  · intro G H _ _ M _ e
    let forward : OMA.S_mo_504469.Z1 (OMA.S_mo_504469.trivialGMod G M) →
        OMA.S_mo_504469.Z1 (OMA.S_mo_504469.trivialGMod H M) := fun f =>
      ⟨fun h => f.1 (e.symm h), by
        funext p
        rcases p with ⟨h1, h2⟩
        have hh := congr_fun f.2 (e.symm h1, e.symm h2)
        simpa [OMA.S_mo_504469.d1, OMA.S_mo_504469.trivialGMod, map_mul] using hh⟩
    let backward : OMA.S_mo_504469.Z1 (OMA.S_mo_504469.trivialGMod H M) →
        OMA.S_mo_504469.Z1 (OMA.S_mo_504469.trivialGMod G M) := fun f =>
      ⟨fun g => f.1 (e g), by
        funext p
        rcases p with ⟨g1, g2⟩
        have hh := congr_fun f.2 (e g1, e g2)
        simpa [OMA.S_mo_504469.d1, OMA.S_mo_504469.trivialGMod, map_mul] using hh⟩
    refine ⟨{
      toFun := Quotient.lift (fun f => Quotient.mk _ (forward f)) (fun f1 f2 h => by
        apply Quotient.sound
        rcases h with ⟨m, hm⟩
        exact ⟨m, fun x => hm (e.symm x)⟩)
      invFun := Quotient.lift (fun f => Quotient.mk _ (backward f)) (fun f1 f2 h => by
        apply Quotient.sound
        rcases h with ⟨m, hm⟩
        exact ⟨m, fun x => hm (e x)⟩)
      left_inv := fun q => Quotient.inductionOn q (fun f => by
        apply Quotient.sound
        refine ⟨0, fun g => ?_⟩
        simp [forward, backward, OMA.S_mo_504469.d0, OMA.S_mo_504469.trivialGMod])
      right_inv := fun q => Quotient.inductionOn q (fun f => by
        apply Quotient.sound
        refine ⟨0, fun h => ?_⟩
        simp [forward, backward, OMA.S_mo_504469.d0, OMA.S_mo_504469.trivialGMod]) }⟩
