import OMAStatements.S_mo_69497

theorem OMA.solution : type_of% @OMA.S_mo_69497.main := by
  intro k A _ _ _ ε
  letI : Module A k := Module.compHom k ε.toRingHom
  intro I
  have hs : ∀ (a : A) (c : k), a • c = ε a * c := fun a c => rfl
  have key : ∀ (f : k →ₗ[A] A) (c : k), f c = c • f 1 := by
    intro f c
    have : c = (algebraMap k A c) • (1 : k) := by
      rw [hs]; simp
    rw [this, f.map_smul, smul_eq_mul, Algebra.smul_def]
    simp
  have mem : ∀ f : k →ₗ[A] A, f 1 ∈ I := by
    intro f a
    show a * f 1 = ε a • f 1
    rw [← smul_eq_mul, ← f.map_smul, hs, mul_one, key]
  refine ⟨{ toFun := fun f => ⟨f 1, mem f⟩
            map_add' := fun f g => rfl
            map_smul' := fun c f => rfl
            invFun := fun b =>
              { toFun := fun c => c • (b : A)
                map_add' := fun x y => add_smul _ _ _
                map_smul' := fun a c => by
                  have hb := b.2 a
                  simp only [RingHom.id_apply, smul_eq_mul]
                  rw [hs, mul_smul, Algebra.mul_smul_comm]
                  rw [hb, smul_comm] }
            left_inv := fun f => by
              ext c; exact (key f c).symm
            right_inv := fun b => by
              apply Subtype.ext; exact one_smul k (b : A) }, fun f => rfl⟩
