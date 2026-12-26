import OMAStatements.S_mo_344133

open OMA.S_mo_344133

theorem OMA.solution : type_of% @OMA.S_mo_344133.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro H G1 G2 P Q _ _ _ _ _ f1 f2 i1 i2 j1 j2 hp hq
    obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := hp.2 Q j1 j2 hq.1
    obtain ⟨v, ⟨hv1, hv2⟩, hv⟩ := hq.2 P i1 i2 hp.1
    have cancelP : v.comp u = MonoidHom.id P := by
      obtain ⟨w, _, hw⟩ := hp.2 P i1 i2 hp.1
      exact (hw _ ⟨by rw [MonoidHom.comp_assoc, hu1, hv1],
        by rw [MonoidHom.comp_assoc, hu2, hv2]⟩).trans
        (hw _ ⟨by ext x; rfl, by ext x; rfl⟩).symm
    have cancelQ : u.comp v = MonoidHom.id Q := by
      obtain ⟨w, _, hw⟩ := hq.2 Q j1 j2 hq.1
      exact (hw _ ⟨by rw [MonoidHom.comp_assoc, hv1, hu1],
        by rw [MonoidHom.comp_assoc, hv2, hu2]⟩).trans
        (hw _ ⟨by ext x; rfl, by ext x; rfl⟩).symm
    let e : P ≃* Q :=
      { toFun := u
        invFun := v
        left_inv := fun x => DFunLike.congr_fun cancelP x
        right_inv := fun x => DFunLike.congr_fun cancelQ x
        map_mul' := u.map_mul }
    exact ⟨e, hu1, hu2⟩
  · intro H G1 G2 _ _ _ f1 f2
    constructor
    · ext x
      change f2 (f1.symm (f1 x)) = f2 x
      rw [f1.symm_apply_apply]
    · intro T _ g1 g2 h
      refine ⟨g2, ⟨?_, ?_⟩, ?_⟩
      · ext x
        have hx := DFunLike.congr_fun h (f1.symm x)
        change g1 (f1 (f1.symm x)) = g2 (f2 (f1.symm x)) at hx
        rw [f1.apply_symm_apply] at hx
        exact hx.symm
      · ext x
        rfl
      · intro u hu
        ext x
        exact DFunLike.congr_fun hu.2 x
  · let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    change a ≠ 1 ∧ b ≠ 1 ∧ a * b ≠ b * a ∧ _
    have h : a * b ≠ b * a := by
      let p : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
        FreeGroup.lift (fun i : Fin 2 =>
          if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2)
      intro he
      have hp := congrArg p he
      simp [p, a, b] at hp
      have hp0 := congrArg (fun e : Equiv.Perm (Fin 3) => e 0) hp
      exact (by decide : (fun e : Equiv.Perm (Fin 3) => e 0)
        (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
        (fun e : Equiv.Perm (Fin 3) => e 0)
        (Equiv.swap 1 2 * Equiv.swap 0 1)) hp0
    refine ⟨fun ha => h (by simp [ha]), fun hb => h (by simp [hb]), h, ?_⟩
    rintro ⟨x, y⟩
    refine ⟨a ^ Multiplicative.toAdd x * b ^ Multiplicative.toAdd y, ?_⟩
    simp [a, b]
    constructor
    · change Multiplicative.ofAdd (Multiplicative.toAdd x • (1 : ℤ)) = x
      rw [zsmul_eq_mul, mul_one]
      rfl
    · change Multiplicative.ofAdd (Multiplicative.toAdd y • (1 : ℤ)) = y
      rw [zsmul_eq_mul, mul_one]
      rfl
  · intro χY χY1 χY2 χX h hz
    omega
