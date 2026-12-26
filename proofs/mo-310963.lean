import OMAStatements.S_mo_310963
import Mathlib

open BigOperators OMA.S_mo_310963

private theorem insertNth_zero_val {n : ℕ} (i : Fin (n + 2)) (v : Fin (n + 1) → ℝ) (k : Fin (n + 2)) :
    Fin.insertNth (α := fun _ => ℝ) i 0 v k =
      if hlt : k.val < i.val then v ⟨k.val, by omega⟩
      else if heq : k.val = i.val then 0
      else v ⟨k.val - 1, by omega⟩ := by
  refine Fin.succAboveCases i ?_ ?_ k
  · rw [Fin.insertNth_apply_same]
    simp
  · intro m
    rw [Fin.insertNth_apply_succAbove]
    by_cases hm : m.val < i.val
    · have hs : (i.succAbove m).val = m.val := by
        simp [Fin.succAbove, Fin.lt_def, hm]
      rw [dif_pos (by simp [hs, hm])]
      exact congrArg v (Fin.ext (by simp [hs]))
    · have hs : (i.succAbove m).val = m.val + 1 := by
        simp only [Fin.succAbove]
        have hnot : ¬ m.castSucc < i := by
          simp only [Fin.lt_def, Fin.val_castSucc]; omega
        rw [if_neg hnot]; rfl
      rw [dif_neg (by simp [hs]; omega), dif_neg (by simp [hs]; omega)]
      exact congrArg v (Fin.ext (by simp [hs]))

private theorem faceMap_comp_faceMap (n : ℕ) (i j : Fin (n + 2)) (hij : i.val ≤ j.val) :
    (faceMap (n + 1) j.succ).comp (faceMap n i) = (faceMap (n + 1) i.castSucc).comp (faceMap n j) := by
  ext t k
  change Fin.insertNth (α := fun _ => ℝ) j.succ 0 (Fin.insertNth (α := fun _ => ℝ) i 0 t.1) k =
    Fin.insertNth (α := fun _ => ℝ) i.castSucc 0 (Fin.insertNth (α := fun _ => ℝ) j 0 t.1) k
  rw [insertNth_zero_val, insertNth_zero_val]
  by_cases h1 : k.val < i.val
  · have h2 : k.val < j.succ.val := by simp [Fin.val_succ]; omega
    have h3 : k.val < i.castSucc.val := by simp [Fin.val_castSucc]; omega
    rw [dif_pos h2]
    rw [insertNth_zero_val, dif_pos h1]
    conv_rhs => rw [insertNth_zero_val]
    rw [dif_pos h3, insertNth_zero_val, dif_pos (by dsimp; omega)]
  · by_cases h2 : k.val = i.val
    · have h3 : k.val < j.succ.val := by simp [Fin.val_succ]; omega
      have h4 : ¬ k.val < i.castSucc.val := by simp [Fin.val_castSucc]; omega
      have h5 : k.val = i.castSucc.val := by simp [Fin.val_castSucc]; omega
      rw [dif_pos h3]
      rw [insertNth_zero_val, dif_neg h1, dif_pos h2]
      conv_rhs => rw [insertNth_zero_val]
      rw [dif_neg h4, dif_pos h5]
    · have hlt_i : i.val < k.val := by omega
      have h4 : ¬ k.val < i.castSucc.val := by simp [Fin.val_castSucc]; omega
      have h5 : ¬ k.val = i.castSucc.val := by simp [Fin.val_castSucc]; omega
      conv_rhs => rw [insertNth_zero_val]
      rw [dif_neg h4, dif_neg h5]
      by_cases h3 : k.val < j.val + 1
      · have h3' : k.val < j.succ.val := by simpa [Fin.val_succ] using h3
        rw [dif_pos h3', insertNth_zero_val]
        rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
        conv_rhs => rw [insertNth_zero_val]
        rw [dif_pos (by simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ] at h4 h5 h3' ⊢; omega)]
      · by_cases h6 : k.val = j.val + 1
        · have h3' : ¬ k.val < j.succ.val := by simp [Fin.val_succ]; omega
          have h6' : k.val = j.succ.val := by simp [Fin.val_succ]; omega
          rw [dif_neg h3', dif_pos h6', insertNth_zero_val, dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
        · have h3' : ¬ k.val < j.succ.val := by simp [Fin.val_succ]; omega
          have h6' : ¬ k.val = j.succ.val := by simp [Fin.val_succ]; omega
          rw [dif_neg h3', dif_neg h6', insertNth_zero_val]
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          rw [dif_neg (by simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ] at h4 h5 h3' h6' ⊢; omega),
              dif_neg (by simp only [Fin.val_mk, Fin.val_castSucc, Fin.val_succ] at h4 h5 h3' h6' ⊢; omega)]

private theorem pair_cancel_add {M : Type*} [AddCommGroup M] (n : ℕ) (f : Fin (n + 2) → Fin (n + 3) → M)
    (hrel : ∀ (i j : Fin (n + 2)), i.val ≤ j.val → f i j.succ = f j i.castSucc) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), (-1 : ℤ) ^ (i.val + j.val) • f i j = 0 := by
  let S := Fin (n + 2) × Fin (n + 3)
  let A : Finset S := Finset.univ.filter fun p => p.1.val < p.2.val
  let B : Finset S := Finset.univ.filter fun p => p.2.val ≤ p.1.val
  have hpart : (Finset.univ : Finset S) = A ∪ B := by
    ext p; simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p hA hB
    have := (Finset.mem_filter.mp hA).2; have := (Finset.mem_filter.mp hB).2; omega
  rw [show (∑ i : Fin (n + 2), ∑ j : Fin (n + 3), (-1 : ℤ) ^ (i.val + j.val) • f i j) =
      ∑ p : S, (-1 : ℤ) ^ (p.1.val + p.2.val) • f p.1 p.2 from
      (Fintype.sum_prod_type (fun p : S => (-1 : ℤ) ^ (p.1.val + p.2.val) • f p.1 p.2)).symm]
  rw [hpart, Finset.sum_union hdisj]
  have hAB : ∑ p ∈ A, (-1 : ℤ) ^ (p.1.val + p.2.val) • f p.1 p.2 =
      -(∑ p ∈ B, (-1 : ℤ) ^ (p.1.val + p.2.val) • f p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp => (⟨p.2.val - 1, by
        have h1 := (Finset.mem_filter.mp hp).2; have h2 := p.2.isLt; omega⟩, p.1.castSucc)) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hf1 : p₁.1 = p₂.1 := Fin.ext (by simpa using congrArg (fun q : S => q.2.val) heq)
      have hf2 : p₁.2 = p₂.2 := Fin.ext (by
        have := congrArg (fun q : S => q.1.val) heq; dsimp at this; omega)
      exact Prod.ext hf1 hf2
    · intro q hq
      have hle := (Finset.mem_filter.mp hq).2
      let i : Fin (n + 2) := ⟨q.2.val, by have := q.1.isLt; omega⟩
      let j : Fin (n + 3) := q.1.succ
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i, j]; omega⟩, ?_⟩
      apply Prod.ext
      · apply Fin.ext; dsimp [j]
      · apply Fin.ext; dsimp [i]
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      let j' : Fin (n + 2) := ⟨p.2.val - 1, by have := p.2.isLt; omega⟩
      have hle : p.1.val ≤ j'.val := by dsimp [j']; omega
      have hsucc : j'.succ = p.2 := Fin.ext (by dsimp [j']; omega)
      have hf : f p.1 p.2 = f j' p.1.castSucc := by
        simpa [hsucc] using hrel p.1 j' hle
      have hexp : p.1.val + p.2.val = (j'.val + p.1.val) + 1 := by dsimp [j']; omega
      rw [hf, hexp, pow_succ]
      simp only [mul_neg, mul_one, neg_smul, j', Fin.val_castSucc]
  rw [hAB, neg_add_cancel]

theorem OMA.solution : type_of% @OMA.S_mo_310963.main := by
  intro G X _ _ _ _ F
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ n c
    let faceH := fun (m : ℕ) (i : Fin (m + 2)) =>
      Finsupp.mapDomain.addMonoidHom (fun σ : SingSimp X (m + 1) => σ.comp (faceMap m i)) (M := A)
    have hev : ∀ (m : ℕ) (x : SingChain X A (m + 1)),
        singDiff G X A m x = ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • faceH m i x := by
      intro m x
      change (∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • faceH m i) x = _
      have hsum : ∀ (s : Finset (Fin (m + 2))) (g : Fin (m + 2) → SingChain X A (m + 1) →+ SingChain X A m),
          (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := fun s g => by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidHom.add_apply, ih]
      rw [hsum]
      simp only [AddMonoidHom.smul_apply]
    rw [hev n, hev (n + 1)]
    have hrew : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • faceH n i (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val • faceH (n + 1) j c) =
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), (-1 : ℤ) ^ (i.val + j.val) • faceH n i (faceH (n + 1) j c) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, smul_smul, pow_add]
    rw [hrew]
    refine pair_cancel_add n (fun i j => faceH n i (faceH (n + 1) j c)) ?_
    intro i j hij
    change Finsupp.mapDomain (fun σ => σ.comp (faceMap n i)) (Finsupp.mapDomain (fun σ => σ.comp (faceMap (n + 1) j.succ)) c) =
      Finsupp.mapDomain (fun σ => σ.comp (faceMap n j)) (Finsupp.mapDomain (fun σ => σ.comp (faceMap (n + 1) i.castSucc)) c)
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1; funext σ
    change σ.comp ((faceMap (n + 1) j.succ).comp (faceMap n i)) =
      σ.comp ((faceMap (n + 1) i.castSucc).comp (faceMap n j))
    rw [faceMap_comp_faceMap n i j hij]
  · intro B _ _ p φ
    letI := F.instAdd p; letI := F.instMod p
    letI := F.instAdd (p + 1); letI := F.instMod (p + 1)
    letI := F.instAdd (p + 2); letI := F.instMod (p + 2)
    ext x
    change φ (F.d p (F.d (p + 1) x)) = 0
    rw [F.d_sq p x, map_zero]
  · intro A _ p q φ
    letI := F.instAdd p; letI := F.instMod p
    letI := F.instAdd (p + 1); letI := F.instMod (p + 1)
    letI := singChainZGModule G X A q
    letI := singChainZGModule G X A (q + 1)
    ext x
    rfl
  · intro p q hP A₁ A₂ A₃ _ _ _ i π hinj hsurj hexact
    letI := F.instAdd p; letI := F.instMod p
    letI := singChainZGModule G X A₁ q
    letI := singChainZGModule G X A₂ q
    letI := singChainZGModule G X A₃ q
    let postI : GrpCochain G F (SingChain X A₁ q) p →+ GrpCochain G F (SingChain X A₂ q) p :=
      { toFun := fun φ => (mapCoeff G X i q).comp φ
        map_zero' := by ext x; simp
        map_add' := fun _ _ => by ext x; simp }
    let postP : GrpCochain G F (SingChain X A₂ q) p →+ GrpCochain G F (SingChain X A₃ q) p :=
      { toFun := fun φ => (mapCoeff G X π q).comp φ
        map_zero' := by ext x; simp
        map_add' := fun _ _ => by ext x; simp }
    have hmi_inj : Function.Injective (mapCoeff G X i q) := by
      intro c₁ c₂ h
      ext σ
      exact hinj (by simpa [mapCoeff] using congrArg (fun c : SingChain X A₂ q => c σ) h)
    have hmp_surj : Function.Surjective (mapCoeff G X π q) := by
      intro c
      let sec : A₃ → A₂ := fun a => (hsurj a).choose
      have hsec : ∀ a, π (sec a) = a := fun a => (hsurj a).choose_spec
      refine ⟨c.sum fun σ a => Finsupp.single σ (sec a), ?_⟩
      change Finsupp.mapRange π π.map_zero (c.sum fun σ a => Finsupp.single σ (sec a)) = c
      have hmr : (Finsupp.mapRange.addMonoidHom π) (c.sum fun σ a => Finsupp.single σ (sec a)) =
          c.sum fun σ a => (Finsupp.mapRange.addMonoidHom π) (Finsupp.single σ (sec a)) :=
        map_finsuppSum (Finsupp.mapRange.addMonoidHom π) c _
      change (Finsupp.mapRange.addMonoidHom π) (c.sum fun σ a => Finsupp.single σ (sec a)) = c
      rw [hmr]
      have hterm : (c.sum fun σ a => (Finsupp.mapRange.addMonoidHom π) (Finsupp.single σ (sec a))) =
          c.sum fun σ a => Finsupp.single σ a := by
        refine Finsupp.sum_congr fun σ _ => ?_
        change Finsupp.mapRange π π.map_zero (Finsupp.single σ (sec (c σ))) = Finsupp.single σ (c σ)
        rw [Finsupp.mapRange_single, hsec]
      rw [hterm, Finsupp.sum_single]
    refine ⟨?_, ?_, ?_⟩
    · intro φ₁ φ₂ h
      apply LinearMap.ext; intro x
      have hx : mapCoeff G X i q (φ₁ x) = mapCoeff G X i q (φ₂ x) :=
        congrArg (fun ψ => ψ x) h
      exact hmi_inj hx
    · intro ψ
      haveI : Module.Projective (ZG G) (F.obj p) := hP
      obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (mapCoeff G X π q) ψ hmp_surj
      exact ⟨φ, hφ⟩
    · ext ψ; constructor
      · rintro ⟨φ, rfl⟩
        rw [AddMonoidHom.mem_ker]
        ext x σ
        change π (i (φ x σ)) = 0
        have hmem : i (φ x σ) ∈ i.range := ⟨φ x σ, rfl⟩
        rw [hexact] at hmem
        exact AddMonoidHom.mem_ker.mp hmem
      · intro hker
        rw [AddMonoidHom.mem_ker] at hker
        have hpoint : ∀ (x : F.obj p) (σ : SingSimp X q), ∃ a₁ : A₁, i a₁ = ψ x σ := by
          intro x σ
          have hzero : π (ψ x σ) = 0 := by
            have := congrArg (fun θ => θ x σ) hker
            simpa [postP, mapCoeff] using this
          have hmem : ψ x σ ∈ π.ker := hzero
          rw [← hexact] at hmem
          exact hmem
        classical
        let liftFun : F.obj p → SingChain X A₁ q := fun x =>
          (ψ x).sum fun σ a₂ => Finsupp.single σ (if h : ∃ a₁ : A₁, i a₁ = a₂ then h.choose else 0)
        have hlift_eq : ∀ x : F.obj p, mapCoeff G X i q (liftFun x) = ψ x := by
          intro x
          change (Finsupp.mapRange.addMonoidHom i) ((ψ x).sum fun σ a₂ =>
            Finsupp.single σ (if h : ∃ a₁ : A₁, i a₁ = a₂ then h.choose else 0)) = ψ x
          rw [map_finsuppSum]
          have hterm : ((ψ x).sum fun σ a₂ => (Finsupp.mapRange.addMonoidHom i)
              (Finsupp.single σ (if h : ∃ a₁ : A₁, i a₁ = a₂ then h.choose else 0))) =
              (ψ x).sum fun σ a₂ => Finsupp.single σ a₂ := by
            refine Finsupp.sum_congr fun σ _ => ?_
            have hEx := hpoint x σ
            change Finsupp.mapRange i i.map_zero (Finsupp.single σ (if h : ∃ a₁ : A₁, i a₁ = ψ x σ then h.choose else 0)) =
              Finsupp.single σ (ψ x σ)
            rw [Finsupp.mapRange_single, dif_pos hEx, hEx.choose_spec]
          rw [hterm, Finsupp.sum_single]
        let φ : GrpCochain G F (SingChain X A₁ q) p :=
          { toFun := liftFun
            map_add' := fun x y => hmi_inj (by rw [map_add, hlift_eq, hlift_eq, hlift_eq, map_add])
            map_smul' := fun r x => hmi_inj (by
              dsimp only [RingHom.id_apply]
              rw [map_smul, hlift_eq, hlift_eq, map_smul]) }
        refine ⟨φ, ?_⟩
        apply LinearMap.ext; intro x
        exact hlift_eq x
