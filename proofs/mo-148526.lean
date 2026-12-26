import OMAStatements.S_mo_148526

open Module

theorem OMA.solution : type_of% @OMA.S_mo_148526.main := by
  intro k K _ _ _ _ V W _ _ hV hW
  obtain ⟨b,hb,hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  let P := V * V
  have : FiniteDimensional k P := FiniteDimensional.of_injective
    (Submodule.inclusion hW) (Submodule.inclusion_injective hW)
  have bound (n : ℕ) (A B : Submodule k K) [FiniteDimensional k A] [FiniteDimensional k B]
      (ha : b ∈ A) (hb' : b ∈ B) (ht : A * B ≤ P) (hd : finrank k B = n) :
      finrank k A + finrank k B ≤ finrank k P + 1 := by
    induction n using Nat.strong_induction_on generalizing A B with
    | h n ih =>
      by_cases h : ∀ x : K, x * b ∈ A → ∀ y ∈ B, x * y ∈ A
      · have : Nontrivial A := ⟨⟨⟨b,ha⟩,0,fun he => hb0 (congrArg Subtype.val he)⟩⟩
        have small : finrank k B ≤ 1 := by
          apply finrank_le_one (⟨b,hb'⟩ : B)
          intro y
          let t := (y : K) / b
          have stable : ∀ z ∈ A, t * z ∈ A := by
            intro z hz
            have h' := h (z / b) (by rw [div_mul_cancel₀ z hb0]; exact hz) y y.property
            rw [show t * z = z / b * y by unfold t; simp only [div_eq_mul_inv]; ring]
            exact h'
          let L := (LinearMap.mulLeft k t).restrict stable
          obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue L
          obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
          have hv0 : (v : K) ≠ 0 := fun he => hv.2 (Subtype.ext he)
          have eq : t * v.val = c • v.val := congrArg Subtype.val hv.apply_eq_smul
          rw [Algebra.smul_def] at eq
          have he := mul_right_cancel₀ hv0 eq
          refine ⟨c,Subtype.ext ?_⟩
          change c • b = (y : K)
          rw [Algebra.smul_def, ← he]
          exact div_mul_cancel₀ _ hb0
        let m := LinearMap.mulLeft k b
        have hi : Function.Injective m := fun _ _ e => mul_left_cancel₀ hb0 e
        have hl : A.map m ≤ P := by
          rintro _ ⟨z,hz,rfl⟩
          change b * z ∈ P
          rw [mul_comm]
          exact Submodule.mul_le.mp ht z hz b hb'
        exact Nat.add_le_add ((Submodule.equivMapOfInjective m hi A).finrank_eq.le.trans
          (Submodule.finrank_mono hl)) small
      · push Not at h
        obtain ⟨x,hx,y,hy,hxy⟩ := h
        have hx0 : x ≠ 0 := by
          intro he
          apply hxy
          rw [he,zero_mul]
          exact A.zero_mem
        let m := LinearMap.mulLeft k x
        have hi : Function.Injective m := fun _ _ e => mul_left_cancel₀ hx0 e
        let D := B ⊓ A.comap m
        let C := B.map m ⊔ A
        have lt : D < B := lt_of_le_not_ge inf_le_left (fun hh => hxy (hh hy).2)
        have : FiniteDimensional k D := FiniteDimensional.of_injective
          (Submodule.inclusion lt.le) (Submodule.inclusion_injective lt.le)
        have prod : C * D ≤ P := by
          apply Submodule.mul_le.mpr
          intro u hu v hv
          obtain ⟨w,⟨z,hz,rfl⟩,a,ha',rfl⟩ := Submodule.mem_sup.mp hu
          rw [add_mul]
          apply P.add_mem
          · change x * z * v ∈ P
            rw [show x * z * v = x * v * z by ring]
            exact Submodule.mul_le.mp ht _ hv.2 _ hz
          · exact Submodule.mul_le.mp ht _ ha' _ hv.1
        have step := ih (finrank k D) ((Submodule.finrank_lt_finrank_of_lt lt).trans_eq hd)
          C D (show b ∈ C from (le_sup_right : A ≤ C) ha) ⟨hb',hx⟩ prod rfl
        have he := Submodule.finrank_sup_add_finrank_inf_eq (B.map m) A
        rw [Submodule.map_inf_eq_map_inf_comap,
          ← (Submodule.equivMapOfInjective m hi D).finrank_eq,
          ← (Submodule.equivMapOfInjective m hi B).finrank_eq, add_comm (finrank k B)] at he
        exact he.ge.trans step
  have low := bound _ V V hb hb le_rfl rfl
  have hdim := ((V * V).submoduleOf W).finrank_quotient_add_finrank
  rw [(Submodule.submoduleOfEquivOfLe hW).finrank_eq] at hdim
  unfold P at low
  omega
