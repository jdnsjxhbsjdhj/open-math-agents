import OMAStatements.S_mo_333395
import Mathlib

open CategoryTheory OMA.S_mo_333395

private lemma actionGpd_part (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    Nonempty (Quotient (pi0Setoid (ActionGpd G X)) ≃ MulAction.orbitRel.Quotient G X) ∧
    ∀ x : X, Nonempty (Aut (ActionGpd.mk (G := G) x) ≃* MulAction.stabilizer G x) := by
  refine ⟨⟨
    { toFun := Quotient.lift (fun x => Quotient.mk _ (ActionGpd.val x)) (by
        rintro x y ⟨g, hg⟩
        apply Quotient.sound
        exact ⟨g⁻¹, by dsimp only; rw [← hg, inv_smul_smul]⟩)
      invFun := Quotient.lift (fun x => Quotient.mk _ (ActionGpd.mk x)) (by
        rintro x y ⟨g, hg⟩
        apply Quotient.sound
        exact ⟨⟨g⁻¹, by dsimp only at hg; change g⁻¹ • x = y; rw [← hg, inv_smul_smul]⟩⟩)
      left_inv := fun q => by
        induction q using Quotient.inductionOn with | h x => rfl
      right_inv := fun q => by
        induction q using Quotient.inductionOn with | h x => rfl }⟩, ?_⟩
  intro x
  refine ⟨
    { toFun := fun α => ⟨α.hom.1, α.hom.2⟩
      invFun := fun g =>
        ⟨⟨g.1, g.2⟩, ⟨g.1⁻¹, by
          change g.1⁻¹ • x = x
          calc g.1⁻¹ • x = g.1⁻¹ • (g.1 • x) := by rw [show g.1 • x = x from g.2]
            _ = x := inv_smul_smul g.1 x⟩,
          Subtype.ext (inv_mul_cancel g.1), Subtype.ext (mul_inv_cancel g.1)⟩
      left_inv := fun α => by ext; rfl
      right_inv := fun g => Subtype.ext rfl
      map_mul' := fun α β => Subtype.ext rfl }⟩

private lemma pbun_part (Γ G : Type u) [Group Γ] [Group G] :
    letI : MulAction G (Γ →* G) := conjAction Γ G
    (∀ φ : Γ →* G, Nonempty (Aut (ActionGpd.mk (G := G) φ) ≃* Subgroup.centralizer (Set.range φ))) ∧
    (precompFunctor (G := G) (1 : MulAut Γ) = 𝟭 (ActionGpd G (Γ →* G))) ∧
    (∀ α β : MulAut Γ, precompFunctor (G := G) (α * β) =
      precompFunctor (G := G) β ⋙ precompFunctor (G := G) α) ∧
    (∀ γ₀ : Γ, Nonempty (precompFunctor (G := G) (MulAut.conj γ₀) ≅ 𝟭 (ActionGpd G (Γ →* G)))) ∧
    (∃ act : OutGrp Γ → Quotient (pi0Setoid (ActionGpd G (Γ →* G))) →
        Quotient (pi0Setoid (ActionGpd G (Γ →* G))),
      (∀ α : MulAut Γ, ∀ φ : Γ →* G,
        act (QuotientGroup.mk α) (Quotient.mk _ (ActionGpd.mk φ)) =
          Quotient.mk _ ((precompFunctor (G := G) α).obj (ActionGpd.mk φ))) ∧
      (∀ q, act 1 q = q) ∧
      (∀ a b q, act (a * b) q = act a (act b q))) := by
  letI : MulAction G (Γ →* G) := conjAction Γ G
  have hinner : ∀ γ₀ : Γ,
      Nonempty (precompFunctor (G := G) (MulAut.conj γ₀) ≅ 𝟭 (ActionGpd G (Γ →* G))) := by
    intro γ₀
    let η : precompFunctor (G := G) (MulAut.conj γ₀) ⟶ 𝟭 (ActionGpd G (Γ →* G)) :=
      { app := fun φ => ⟨(ActionGpd.val φ) γ₀, by
          ext γ
          change (ActionGpd.val φ) γ₀ * (ActionGpd.val φ) (γ₀⁻¹ * γ * γ₀) * ((ActionGpd.val φ) γ₀)⁻¹ =
            (ActionGpd.val φ) γ
          simp [map_mul, map_inv, mul_assoc]⟩
        naturality := fun φ ψ f => by
          apply Subtype.ext
          have hf := congrArg (fun k : Γ →* G => k γ₀) f.2
          change (ActionGpd.val ψ) γ₀ * f.1 = f.1 * (ActionGpd.val φ) γ₀
          change f.1 * (ActionGpd.val φ) γ₀ * f.1⁻¹ = (ActionGpd.val ψ) γ₀ at hf
          calc (ActionGpd.val ψ) γ₀ * f.1
              = (f.1 * (ActionGpd.val φ) γ₀ * f.1⁻¹) * f.1 := by rw [hf]
            _ = f.1 * (ActionGpd.val φ) γ₀ := by simp [mul_assoc] }
    let ζ : 𝟭 (ActionGpd G (Γ →* G)) ⟶ precompFunctor (G := G) (MulAut.conj γ₀) :=
      { app := fun φ => ⟨((ActionGpd.val φ) γ₀)⁻¹, by
          ext γ
          change ((ActionGpd.val φ) γ₀)⁻¹ * (ActionGpd.val φ) γ * (((ActionGpd.val φ) γ₀)⁻¹)⁻¹ =
            (ActionGpd.val φ) (γ₀⁻¹ * γ * γ₀)
          simp [map_mul, map_inv, mul_assoc]⟩
        naturality := fun φ ψ f => by
          apply Subtype.ext
          have hf := congrArg (fun k : Γ →* G => k γ₀) f.2
          change ((ActionGpd.val ψ) γ₀)⁻¹ * f.1 = f.1 * ((ActionGpd.val φ) γ₀)⁻¹
          change f.1 * (ActionGpd.val φ) γ₀ * f.1⁻¹ = (ActionGpd.val ψ) γ₀ at hf
          have hinv : ((ActionGpd.val ψ) γ₀)⁻¹ = f.1 * ((ActionGpd.val φ) γ₀)⁻¹ * f.1⁻¹ := by
            rw [← hf]; simp [mul_assoc]
          rw [hinv]; simp [mul_assoc] }
    refine ⟨⟨η, ζ, ?_, ?_⟩⟩
    · ext φ; apply Subtype.ext; change ((ActionGpd.val φ) γ₀)⁻¹ * (ActionGpd.val φ) γ₀ = 1; simp
    · ext φ; apply Subtype.ext; change (ActionGpd.val φ) γ₀ * ((ActionGpd.val φ) γ₀)⁻¹ = 1; simp
  have heqToHom_cancel : ∀ {a b c d : ActionGpd G (Γ →* G)} (h₁ : a = b) (h₂ : c = d)
      (g : b ⟶ c), (eqToHom h₁ ≫ g ≫ eqToHom h₂).1 = g.1 := by
    rintro a b c d rfl rfl g; simp
  have hcomp : ∀ α β : MulAut Γ,
      precompFunctor (G := G) (α * β) = precompFunctor (G := G) β ⋙ precompFunctor (G := G) α := by
    intro α β
    refine CategoryTheory.Functor.ext (fun φ => ?_) (fun φ ψ f => ?_)
    · change (ActionGpd.val φ).comp ((α * β)⁻¹.toMonoidHom) =
        ((ActionGpd.val φ).comp β⁻¹.toMonoidHom).comp α⁻¹.toMonoidHom
      ext γ
      change (ActionGpd.val φ) ((β⁻¹ * α⁻¹) γ) = (ActionGpd.val φ) (β⁻¹ (α⁻¹ γ))
      rfl
    · apply Subtype.ext
      exact (heqToHom_cancel _ _ ((precompFunctor β ⋙ precompFunctor α).map f)).symm
  refine ⟨?_, ?_, hcomp, hinner, ?_⟩
  · intro φ
    refine ⟨
      { toFun := fun α => ⟨α.hom.1, by
          rintro _ ⟨γ, rfl⟩
          have h := congrArg (fun k : Γ →* G => k γ) α.hom.2
          change α.hom.1 * φ γ * α.hom.1⁻¹ = φ γ at h
          calc φ γ * α.hom.1 = (α.hom.1 * φ γ * α.hom.1⁻¹) * α.hom.1 := by rw [h]
            _ = α.hom.1 * φ γ := by simp [mul_assoc]⟩
        invFun := fun g =>
          let hg : g.1 • φ = φ := by
            ext γ
            change g.1 * φ γ * g.1⁻¹ = φ γ
            have := g.2 (φ γ) ⟨γ, rfl⟩
            rw [← this]; simp [mul_assoc]
          ⟨⟨g.1, hg⟩, ⟨g.1⁻¹, by
            change g.1⁻¹ • φ = φ
            calc g.1⁻¹ • φ = g.1⁻¹ • (g.1 • φ) := by rw [hg]
              _ = φ := inv_smul_smul g.1 φ⟩,
            Subtype.ext (inv_mul_cancel g.1), Subtype.ext (mul_inv_cancel g.1)⟩
        left_inv := fun α => by ext; rfl
        right_inv := fun g => Subtype.ext rfl
        map_mul' := fun α β => Subtype.ext rfl }⟩
  · refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => Subtype.ext
      (heqToHom_cancel _ _ f).symm)
  · -- Descending Out(Γ) action on π₀(PBun(Γ, G))
    let actRaw : MulAut Γ → Quotient (pi0Setoid (ActionGpd G (Γ →* G))) →
        Quotient (pi0Setoid (ActionGpd G (Γ →* G))) :=
      fun α => Quotient.lift (fun φ => Quotient.mk _ ((precompFunctor (G := G) α).obj φ))
        (by rintro φ ψ ⟨f⟩; apply Quotient.sound; exact ⟨(precompFunctor (G := G) α).map f⟩)
    let act : OutGrp Γ → Quotient (pi0Setoid (ActionGpd G (Γ →* G))) →
        Quotient (pi0Setoid (ActionGpd G (Γ →* G))) :=
      fun a => Quotient.liftOn' a actRaw (by
        intro α β hαβ
        funext q
        induction q using Quotient.inductionOn with | h φ =>
        apply Quotient.sound
        have hrel : α⁻¹ * β ∈ innerSubgroup Γ := QuotientGroup.leftRel_apply.mp hαβ
        rcases hrel with ⟨γ₀, hγ₀⟩
        have hβ : β = α * MulAut.conj γ₀ := by
          calc β = α * (α⁻¹ * β) := by simp
            _ = α * MulAut.conj γ₀ := by rw [← hγ₀]
        rw [hβ, hcomp]
        rcases hinner γ₀ with ⟨e⟩
        exact ⟨(precompFunctor (G := G) α).map (e.inv.app φ)⟩)
    refine ⟨act, fun _ _ => rfl, ?_, ?_⟩
    · intro q
      induction q using Quotient.inductionOn with | h φ =>
      change Quotient.mk _ ((precompFunctor (G := G) 1).obj φ) = Quotient.mk _ φ
      apply Quotient.sound
      exact ⟨⟨1, by ext γ; change 1 * (ActionGpd.val φ) γ * 1⁻¹ = (ActionGpd.val φ) γ; simp⟩⟩
    · intro a b q
      induction a using QuotientGroup.induction_on with | H α =>
      induction b using QuotientGroup.induction_on with | H β =>
      induction q using Quotient.inductionOn with | h φ =>
      change Quotient.mk _ ((precompFunctor (G := G) (α * β)).obj φ) =
        Quotient.mk _ ((precompFunctor (G := G) α).obj ((precompFunctor (G := G) β).obj φ))
      rw [hcomp]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_333395.main :=
  ⟨actionGpd_part, pbun_part⟩
