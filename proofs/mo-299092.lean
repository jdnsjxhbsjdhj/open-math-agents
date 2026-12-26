import OMAStatements.S_mo_299092
import Mathlib

open OMA.S_mo_299092

private def swapDistrib : DistribMulAction (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) where
  smul := swapAct
  one_smul v := by
    change swapAct 1 v = v
    simp [swapAct]
  mul_smul a b v := by
    change swapAct (a * b) v = swapAct a (swapAct b v)
    simp only [swapAct, toAdd_mul]
    have ha : Multiplicative.toAdd a = 0 ∨ Multiplicative.toAdd a = 1 := by
      generalize Multiplicative.toAdd a = x; fin_cases x
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hb : Multiplicative.toAdd b = 0 ∨ Multiplicative.toAdd b = 1 := by
      generalize Multiplicative.toAdd b = y; fin_cases y
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, h11]
  smul_zero g := by
    change swapAct g (0, 0) = (0, 0)
    simp only [swapAct]; split_ifs <;> rfl
  smul_add g u v := by
    change swapAct g (u + v) = swapAct g u + swapAct g v
    simp only [swapAct]; split_ifs <;> rfl

private lemma swapComm :
    @SMulCommClass (Multiplicative (ZMod 2)) (ZMod 2) (ZMod 2 × ZMod 2) swapDistrib.toSMul _ :=
  @SMulCommClass.mk (Multiplicative (ZMod 2)) (ZMod 2) (ZMod 2 × ZMod 2) swapDistrib.toSMul _
    (fun g c v => by
      change swapAct g (c • v) = c • swapAct g v
      simp only [swapAct]; split_ifs <;> rfl)

theorem OMA.solution : type_of% @OMA.S_mo_299092.main := by
  refine ⟨?_, ?_⟩
  · intro G V _ _ _ _ _ _
    have hcard_ne : (Fintype.card G : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
    have hleft : ∀ (h : G) (v : V), reynolds G V (h • v) = reynolds G V v := by
      intro h v
      change ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, g • (h • v) =
        ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, g • v
      congr 1
      simp_rw [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulRight h) (fun g : G => g • v)
    have hfix : ∀ (h : G) (v : V), h • reynolds G V v = reynolds G V v := by
      intro h v
      change h • (((Fintype.card G : ℚ)⁻¹) • ∑ g : G, g • v) =
        ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, g • v
      rw [smul_comm, Finset.smul_sum]
      congr 1
      simp_rw [← mul_smul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • v)
    have he_inv : ∀ v ∈ invSubmodule ℚ G V, reynolds G V v = v := by
      intro v hv
      change ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, g • v = v
      have hsum : ∑ g : G, g • v = (Fintype.card G : ℚ) • v := by
        calc ∑ g : G, g • v = ∑ _g : G, v := Finset.sum_congr rfl fun g _ => hv g
          _ = (Fintype.card G) • v := by rw [Finset.sum_const, Finset.card_univ]
          _ = (Fintype.card G : ℚ) • v := by rw [Nat.cast_smul_eq_nsmul]
      rw [hsum, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
    have hidem : ∀ v : V, reynolds G V (reynolds G V v) = reynolds G V v :=
      fun v => he_inv _ (fun h => hfix h v)
    have hrange : LinearMap.range (reynolds G V) = invSubmodule ℚ G V := by
      ext v
      constructor
      · rintro ⟨u, rfl⟩ h; exact hfix h u
      · intro hv; exact ⟨v, he_inv v hv⟩
    have hker : LinearMap.ker (reynolds G V) = augSubmodule ℚ G V := by
      ext v
      constructor
      · intro hv
        rw [LinearMap.mem_ker] at hv
        have hsum_mem : v - reynolds G V v ∈ augSubmodule ℚ G V := by
          have heq : v - reynolds G V v =
              ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, (v - g • v) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
            rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
            rfl
          rw [heq]
          apply Submodule.smul_mem
          apply Submodule.sum_mem
          intro g _
          have hmem : g • v - v ∈ augSubmodule ℚ G V :=
            Submodule.subset_span ⟨g, v, rfl⟩
          simpa [neg_sub] using Submodule.neg_mem _ hmem
        rw [hv, sub_zero] at hsum_mem
        exact hsum_mem
      · intro hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨g, u, rfl⟩
          rw [LinearMap.mem_ker, map_sub, hleft g u, sub_self]
        · exact map_zero _
        · intro x y _ _ hx hy
          rw [LinearMap.mem_ker] at hx hy ⊢
          rw [map_add, hx, hy, add_zero]
        · intro c x _ hx
          rw [LinearMap.mem_ker] at hx ⊢
          rw [map_smul, hx, smul_zero]
    have hsplit : V ≃ₗ[ℚ] (invSubmodule ℚ G V × LinearMap.ker (reynolds G V)) :=
      { toFun := fun v => (⟨reynolds G V v, fun h => hfix h v⟩,
          ⟨v - reynolds G V v, by rw [LinearMap.mem_ker, map_sub, hidem, sub_self]⟩)
        invFun := fun p => p.1.1 + p.2.1
        map_add' := fun u v => by
          ext <;> simp [map_add] <;> abel
        map_smul' := fun c v => by
          ext <;> simp [map_smul, smul_sub]
        left_inv := fun v => by simp
        right_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
          rw [LinearMap.mem_ker] at hb
          have ha' : reynolds G V a = a := he_inv a ha
          ext
          · simp [map_add, ha', hb]
          · simp [map_add, ha', hb] }
    have hcoinv : (V ⧸ augSubmodule ℚ G V) ≃ₗ[ℚ] invSubmodule ℚ G V := by
      let f : V →ₗ[ℚ] invSubmodule ℚ G V :=
        (reynolds G V).codRestrict (invSubmodule ℚ G V) (fun v h => hfix h v)
      have hfker : augSubmodule ℚ G V ≤ LinearMap.ker f := by
        rw [← hker]
        intro v hv
        rw [LinearMap.mem_ker] at hv ⊢
        ext; exact hv
      refine LinearEquiv.ofBijective (Submodule.liftQ (augSubmodule ℚ G V) f hfker) ⟨?_, ?_⟩
      · intro x y hxy
        induction x using Submodule.Quotient.induction_on with | _ u =>
        induction y using Submodule.Quotient.induction_on with | _ v =>
        apply (Submodule.Quotient.eq _).mpr
        rw [← hker, LinearMap.mem_ker, map_sub]
        have := congrArg Subtype.val hxy
        change reynolds G V u = reynolds G V v at this
        exact sub_eq_zero.mpr this
      · rintro ⟨a, ha⟩
        exact ⟨Submodule.Quotient.mk a, by ext; exact he_inv a ha⟩
    have hdisj : invSubmodule ℚ G V ⊓ augSubmodule ℚ G V = ⊥ := by
      rw [eq_bot_iff]
      rintro v ⟨hinv, haug⟩
      rw [← hker] at haug
      change reynolds G V v = 0 at haug
      have := he_inv v hinv
      rw [haug] at this
      exact this.symm
    exact ⟨hleft, hfix, hidem, hrange, hker, ⟨hsplit⟩, ⟨hcoinv⟩, hdisj⟩
  · refine ⟨swapDistrib, swapComm, ?_⟩
    set invM := @invSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2)
      _ _ _ _ swapDistrib swapComm
    set augM := @augSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2)
      _ _ _ _ swapDistrib
    have hdiag : ∀ v : ZMod 2 × ZMod 2, v ∈ invM ↔ v.1 = v.2 := by
      intro v
      constructor
      · intro hv
        have h1 : swapAct (Multiplicative.ofAdd 1) v = v := hv (Multiplicative.ofAdd 1)
        simp [swapAct] at h1
        exact (Prod.mk.inj h1).1.symm
      · intro heq g
        change swapAct g v = v
        simp only [swapAct]
        split_ifs
        · rfl
        · exact Prod.ext heq.symm heq
    have haug_diag : augM = invM := by
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨g, v, rfl⟩
        rw [SetLike.mem_coe, hdiag]
        change (swapAct g v - v).1 = (swapAct g v - v).2
        simp only [swapAct]
        split_ifs
        · simp
        · change v.2 - v.1 = v.1 - v.2
          generalize v.1 = a; generalize v.2 = b
          fin_cases a <;> fin_cases b <;> decide
      · intro v hv
        rw [hdiag] at hv
        have hv_eq : v = v.1 • (1, 1) := by
          ext <;> simp [hv]
        rw [hv_eq]
        apply Submodule.smul_mem
        have hgen : (1, 1) = swapAct (Multiplicative.ofAdd 1) (1, 0) - (1, 0) := by
          simp only [swapAct]; decide
        rw [hgen]
        exact Submodule.subset_span ⟨Multiplicative.ofAdd 1, (1, 0), rfl⟩
    have hne_bot : invM ≠ ⊥ := by
      intro hbot
      have hmem : ((1, 1) : ZMod 2 × ZMod 2) ∈ invM := (hdiag _).mpr rfl
      rw [hbot, Submodule.mem_bot] at hmem
      have : (1 : ZMod 2) = 0 := congrArg Prod.fst hmem
      exact one_ne_zero this
    have hnot_inj : ¬ Function.Injective ((Submodule.mkQ augM).comp invM.subtype) := by
      intro hinj
      let d : invM := ⟨(1, 1), (hdiag _).mpr rfl⟩
      have heq : Submodule.Quotient.mk d.1 = (0 : (ZMod 2 × ZMod 2) ⧸ augM) := by
        rw [Submodule.Quotient.mk_eq_zero, haug_diag]; exact d.2
      have hd0 : d = 0 := hinj (by simpa using heq)
      have : (1 : ZMod 2) = 0 := congrArg (fun x => x.1.1) hd0
      exact one_ne_zero this
    have hno_comp : ¬ ∃ W : Submodule (ZMod 2) (ZMod 2 × ZMod 2),
        (∀ g : Multiplicative (ZMod 2), ∀ w ∈ W, swapDistrib.smul g w ∈ W) ∧
        IsCompl invM W := by
      rintro ⟨W, hWinv, hcompl⟩
      have hsup : ((1, 0) : ZMod 2 × ZMod 2) ∈ invM ⊔ W := by
        rw [hcompl.sup_eq_top]; trivial
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp hsup
      have hgw : swapAct (Multiplicative.ofAdd 1) w ∈ W := hWinv _ w hw
      have hdiff : swapAct (Multiplicative.ofAdd 1) w - w ∈ W := W.sub_mem hgw hw
      have hu_eq : u.1 = u.2 := (hdiag u).mp hu
      have hd_eq : swapAct (Multiplicative.ofAdd 1) w - w = (1, 1) := by
        have hw_eq : w = (1, 0) - u := eq_sub_of_add_eq' huw
        rw [hw_eq]
        simp only [swapAct, toAdd_ofAdd, one_ne_zero, ↓reduceIte]
        ext
        · change (0 - u.2) - (1 - u.1) = 1
          rw [hu_eq]; ring_nf; decide
        · change (1 - u.1) - (0 - u.2) = 1
          rw [hu_eq]; ring_nf
      rw [hd_eq] at hdiff
      have hmem_inf : ((1, 1) : ZMod 2 × ZMod 2) ∈ invM ⊓ W :=
        ⟨(hdiag _).mpr rfl, hdiff⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
      exact one_ne_zero (congrArg Prod.fst hmem_inf)
    exact ⟨fun _ _ => rfl, by simp only [swapAct]; decide, haug_diag.symm, hne_bot, hnot_inj, hno_comp⟩
