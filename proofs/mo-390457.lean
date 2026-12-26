import OMAStatements.S_mo_390457

open OMA.S_mo_390457

theorem OMA.solution : type_of% @OMA.S_mo_390457.main := by
  have scalar_kernel (k : Type _) [Field k]
      (g : Matrix.GeneralLinearGroup (Fin 2) k) :
      (∀ v : Fin 2 → k, v ≠ 0 → ∃ c : k, g.val.mulVec v = c • v) ↔
        g ∈ scalarSub k := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := h ![1, 0] (by
        intro he
        have := congrFun he 0
        simpa using this)
      obtain ⟨b, hb⟩ := h ![0, 1] (by
        intro he
        have := congrFun he 1
        simpa using this)
      obtain ⟨d, hd⟩ := h ![1, 1] (by
        intro he
        have := congrFun he 0
        simpa using this)
      have h00 : g.val 0 0 = a := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 0
      have h10 : g.val 1 0 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun ha 1
      have h01 : g.val 0 1 = 0 := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 0
      have h11 : g.val 1 1 = b := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hb 1
      have had : a = d := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01] using congrFun hd 0
      have hbd : b = d := by
        simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11] using congrFun hd 1
      have hg : g.val = a • (1 : Matrix (Fin 2) (Fin 2) k) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.one_apply, h00, h01, h10, h11, had, hbd]
      have ha0 : a ≠ 0 := by
        intro hz
        have hz' : g.val = 0 := by simpa [hz] using hg
        have hm := g.val_inv
        rw [hz', zero_mul] at hm
        exact zero_ne_one hm
      exact ⟨Units.mk0 a ha0, hg⟩
    · rintro ⟨c, hc⟩ v _
      refine ⟨c, ?_⟩
      change g.val = (c : k) • 1 at hc
      rw [hc, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨scalar_kernel, ?_, ?_⟩
  · intro k _ q h
    have hm := (scalar_kernel k (Quotient.out q)).mp h
    have he : (QuotientGroup.mk (Quotient.out q) :
        Matrix.GeneralLinearGroup (Fin 2) k ⧸ scalarSub k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hm
    exact (Quotient.out_eq q).symm.trans he
  · intro G _
    have equivariant (p : torsorAut G) (x g : G) :
        p.val (x * g) = p.val x * g := p.property x g
    refine ⟨{
      toFun := fun p => p.val 1
      invFun := fun a => ⟨Equiv.mulLeft a, fun x g => (mul_assoc a x g).symm⟩
      left_inv := ?_
      right_inv := fun a => mul_one a
      map_mul' := ?_ }⟩
    · intro p
      apply Subtype.ext
      apply Equiv.ext
      intro x
      change p.val 1 * x = p.val x
      simpa using (equivariant p 1 x).symm
    · intro p q
      change p.val (q.val 1) = p.val 1 * q.val 1
      simpa using equivariant p 1 (q.val 1)
