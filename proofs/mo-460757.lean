import OMAStatements.S_mo_460757

open OMA.S_mo_460757

theorem node_mem_iff (k : Type) [Field k] (z : Polynomial k × Polynomial k) :
    z ∈ nodeRing k ↔ z.1.eval 0 = z.2.eval 0 := by
  simp [nodeRing, AlgHom.mem_equalizer, Polynomial.coe_aeval_eq_eval]

theorem aeval_zero_poly (k : Type) [Field k] (p : Polynomial k) :
    Polynomial.aeval (0 : Polynomial k) p = Polynomial.C (p.eval 0) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  rfl

theorem fst_aeval (k : Type) [Field k] (w : nodeRing k) (p : Polynomial k) :
    ((Polynomial.aeval w p : nodeRing k) : Polynomial k × Polynomial k).1 =
      Polynomial.aeval (w : Polynomial k × Polynomial k).1 p := by
  rw [Polynomial.aeval_subalgebra_coe]
  exact (Polynomial.aeval_algHom_apply (AlgHom.fst k (Polynomial k) (Polynomial k)) _ p).symm

theorem snd_aeval (k : Type) [Field k] (w : nodeRing k) (p : Polynomial k) :
    ((Polynomial.aeval w p : nodeRing k) : Polynomial k × Polynomial k).2 =
      Polynomial.aeval (w : Polynomial k × Polynomial k).2 p := by
  rw [Polynomial.aeval_subalgebra_coe]
  exact (Polynomial.aeval_algHom_apply (AlgHom.snd k (Polynomial k) (Polynomial k)) _ p).symm

theorem OMA.solution : type_of% @OMA.S_mo_460757.main := by
  intro k _
  have hx : ((Polynomial.X, 0) : Polynomial k × Polynomial k) ∈ nodeRing k := by
    rw [node_mem_iff]; simp
  have hy : ((0, Polynomial.X) : Polynomial k × Polynomial k) ∈ nodeRing k := by
    rw [node_mem_iff]; simp
  let xA : nodeRing k := ⟨_, hx⟩
  let yA : nodeRing k := ⟨_, hy⟩
  refine ⟨?_, ?_⟩
  · intro D
    have hxy : xA * yA = 0 := Subtype.ext (by simp [xA, yA])
    have hl := D.leibniz xA yA
    rw [hxy, map_zero] at hl
    have hl1 := congrArg (fun w : nodeRing k => (w : Polynomial k × Polynomial k).1) hl
    have hl2 := congrArg (fun w : nodeRing k => (w : Polynomial k × Polynomial k).2) hl
    simp [xA, yA, smul_eq_mul] at hl1 hl2
    -- hl1 : (D yA).1 = 0, hl2 : (D xA).2 = 0
    set a := ((D xA : nodeRing k) : Polynomial k × Polynomial k).1 with ha_def
    set b := ((D yA : nodeRing k) : Polynomial k × Polynomial k).2 with hb_def
    have hxm := (node_mem_iff k _).mp (D xA).2
    have hym := (node_mem_iff k _).mp (D yA).2
    have ha : a.eval 0 = 0 := by rw [ha_def, hxm, hl2]; simp
    have hb : b.eval 0 = 0 := by rw [hb_def, ← hym, hl1]; simp
    have hdec : ∀ z : nodeRing k, z = Polynomial.aeval xA (z : Polynomial k × Polynomial k).1 +
        Polynomial.aeval yA ((z : Polynomial k × Polynomial k).2 -
          Polynomial.C ((z : Polynomial k × Polynomial k).2.eval 0)) := by
      intro z
      have hz := (node_mem_iff k _).mp z.2
      apply Subtype.ext
      apply Prod.ext
      · rw [Subalgebra.coe_add, Prod.fst_add, fst_aeval, fst_aeval]
        simp only [xA, yA, Polynomial.aeval_X_left_apply, aeval_zero_poly]
        simp
      · rw [Subalgebra.coe_add, Prod.snd_add, snd_aeval, snd_aeval]
        simp only [xA, yA, Polynomial.aeval_X_left_apply, aeval_zero_poly]
        rw [hz]
        simp
    have hform : ∀ z : nodeRing k, ((D z : nodeRing k) : Polynomial k × Polynomial k) =
        (a * Polynomial.derivative (z : Polynomial k × Polynomial k).1,
          b * Polynomial.derivative (z : Polynomial k × Polynomial k).2) := by
      intro z
      conv_lhs => rw [hdec z]
      rw [map_add, D.map_aeval, D.map_aeval]
      apply Prod.ext
      · rw [Subalgebra.coe_add, Prod.fst_add, smul_eq_mul, smul_eq_mul, Subalgebra.coe_mul,
          Subalgebra.coe_mul, Prod.fst_mul, Prod.fst_mul, fst_aeval, fst_aeval, hl1]
        simp only [xA, yA, Polynomial.aeval_X_left_apply]
        ring
      · rw [Subalgebra.coe_add, Prod.snd_add, smul_eq_mul, smul_eq_mul, Subalgebra.coe_mul,
          Subalgebra.coe_mul, Prod.snd_mul, Prod.snd_mul, snd_aeval, snd_aeval, hl2]
        simp only [xA, yA, Polynomial.aeval_X_left_apply]
        simp only [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]
        ring
    refine ⟨(a, b), ⟨ha, hb, hform⟩, ?_⟩
    rintro ⟨p₁, p₂⟩ ⟨-, -, hp⟩
    have e1 := hp xA
    have e2 := hp yA
    rw [hform] at e1 e2
    simp only [xA, yA, Polynomial.derivative_X, Polynomial.derivative_zero, mul_one,
      mul_zero, Prod.mk.injEq] at e1 e2
    exact Prod.ext e1.1.symm e2.2.symm
  · intro a b ha hb
    let L : nodeRing k →ₗ[k] nodeRing k :=
      { toFun := fun z => ⟨(a * Polynomial.derivative (z : Polynomial k × Polynomial k).1,
            b * Polynomial.derivative (z : Polynomial k × Polynomial k).2), by
              rw [node_mem_iff]; simp [Polynomial.eval_mul, ha, hb]⟩
        map_add' := by
          intro z w
          apply Subtype.ext
          apply Prod.ext <;> simp [mul_add]
        map_smul' := by
          intro c z
          apply Subtype.ext
          apply Prod.ext <;> simp [Polynomial.smul_eq_C_mul] <;> ring }
    refine ⟨Derivation.mk' L ?_, fun z => rfl⟩
    intro z w
    apply Subtype.ext
    apply Prod.ext <;> simp [L, smul_eq_mul, Polynomial.derivative_mul] <;> ring
