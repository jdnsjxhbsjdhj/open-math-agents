import OMAStatements.S_mo_238499

open OMA.S_mo_238499

theorem OMA.solution : type_of% @OMA.S_mo_238499.main := by
  constructor
  · intro KZ KX KE KXt KE' _ _ _ _ _ pStar jLower qStar iLower eSplit
      hq_sec hsurj hexact
    let toF : KX × KE' →+ KXt :=
      { toFun := fun p => pStar p.1 + iLower (eSplit.symm (0, p.2))
        map_zero' := by
          have hz : ((0 : KZ), (0 : KE')) = (0 : KZ × KE') := rfl
          simp only [Prod.fst_zero, Prod.snd_zero, hz, map_zero, add_zero]
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, map_add]
          have hp : ((0 : KZ), p.2 + q.2) = ((0 : KZ), p.2) + ((0 : KZ), q.2) := by
            ext <;> simp
          rw [hp, map_add, map_add]
          abel }
    have hbij : Function.Bijective toF := by
      constructor
      · intro p q hpq
        have hsub : toF (p - q) = 0 := by
          rw [map_sub, hpq, sub_self]
        obtain ⟨z, hzx, hze⟩ := (hexact (p.1 - q.1) (eSplit.symm (0, p.2 - q.2))).mp hsub
        have hz0 : z = 0 := by
          have := congrArg (fun e => (eSplit e).1) hze
          simp only [map_neg, hq_sec, eSplit.apply_symm_apply, Prod.fst_neg] at this
          exact neg_eq_zero.mp this
        have hx : p.1 = q.1 := by
          rw [hz0, map_zero] at hzx
          exact sub_eq_zero.mp hzx.symm
        have he : p.2 = q.2 := by
          have := congrArg (fun e => (eSplit e).2) hze
          simp only [map_neg, hq_sec, eSplit.apply_symm_apply, Prod.snd_neg, neg_zero] at this
          exact sub_eq_zero.mp this.symm
        exact Prod.ext hx he
      · intro y
        obtain ⟨x, e, rfl⟩ := hsurj y
        let z : KZ := (eSplit e).1
        let e' : KE' := (eSplit e).2
        have he_eq : e = qStar z + eSplit.symm (0, e') := by
          apply eSplit.injective
          simp only [map_add, hq_sec, eSplit.apply_symm_apply]
          ext <;> simp [z, e']
        have hzero : pStar (jLower z) + iLower (-qStar z) = 0 :=
          (hexact (jLower z) (-qStar z)).mpr ⟨z, rfl, rfl⟩
        have hswap : iLower (qStar z) = pStar (jLower z) := by
          rw [map_neg] at hzero
          exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hzero)).symm
        refine ⟨(x + jLower z, e'), ?_⟩
        rw [he_eq, map_add]
        change pStar (x + jLower z) + iLower (eSplit.symm (0, e')) =
          pStar x + (iLower (qStar z) + iLower (eSplit.symm (0, e')))
        rw [map_add, hswap]
        abel
    exact ⟨(AddEquiv.ofBijective toF hbij).symm⟩
  · intro r hr
    constructor
    · intro f g
      simp only [aug, truncMul]
      rw [Finset.sum_eq_single_of_mem ⟨0, hr⟩ (Finset.mem_univ _)]
      · rw [Finset.sum_eq_single_of_mem ⟨0, hr⟩ (Finset.mem_univ _)]
        · simp
        · intro j _ hj
          have hne : (0 : ℕ) + j.val ≠ 0 := by
            intro h; apply hj; exact Fin.ext (by dsimp; omega)
          exact if_neg hne
      · intro i _ hi
        apply Finset.sum_eq_zero
        intro j _
        have hne : i.val + j.val ≠ 0 := by
          intro h; apply hi; exact Fin.ext (by dsimp; omega)
        exact if_neg hne
    · refine ⟨{ toFun := fun f => (f ⟨0, hr⟩, fun k => f ⟨k.val + 1, by omega⟩)
                invFun := fun p i =>
                  if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
                left_inv := fun f => by
                  funext i
                  by_cases hi : i.val = 0
                  · simp only [hi, dif_pos]
                    congr 1; exact Fin.ext hi.symm
                  · simp [hi]; congr 1; exact Fin.ext (by dsimp; omega)
                right_inv := fun ⟨a, b⟩ => by
                  ext
                  · simp
                  · rename_i k
                    simp
                map_add' := fun f g => by
                  ext <;> simp }⟩
