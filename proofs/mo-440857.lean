import OMAStatements.S_mo_440857

/-!
# PEL type-C similitude group and coarse moduli quotient universal property

Source: https://mathoverflow.net/questions/440857
Credit: @Kay0k1

Proof of the subgroup and similitude character properties for GU_B(L, phi) and the universal
property and induced G/K-action for the orbit quotient M / K.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440857.main := by
  constructor
  · intro R B L _ _ _ _ _ _ _ _ star _ _ φ _ _ hne
    dsimp only
    let isSim : (L ≃ₗ[R] L) → Prop := fun g =>
      (∀ b : B, ∀ x : L, g (b • x) = b • g x) ∧
      ∃ μ : Rˣ, ∀ x y : L, φ (g x) (g y) = (μ : R) * φ x y
    let GU : Subgroup (L ≃ₗ[R] L) :=
      { carrier := { g | isSim g }
        one_mem' := ⟨fun _ _ => rfl, ⟨1, fun x y => by simp⟩⟩
        mul_mem' := by
          rintro g h ⟨hgB, μg, hμg⟩ ⟨hhB, μh, hμh⟩
          refine ⟨fun b x => ?_, ⟨μg * μh, fun x y => ?_⟩⟩
          · change g (h (b • x)) = b • g (h x)
            rw [hhB, hgB]
          · change φ (g (h x)) (g (h y)) = ((μg * μh : Rˣ) : R) * φ x y
            rw [hμg, hμh, Units.val_mul, mul_assoc]
        inv_mem' := by
          rintro g ⟨hgB, μg, hμg⟩
          refine ⟨fun b x => ?_, ⟨μg⁻¹, fun x y => ?_⟩⟩
          · apply g.injective
            change g (g.symm (b • x)) = g (b • g.symm x)
            rw [g.apply_symm_apply, hgB, g.apply_symm_apply]
          · have h := hμg (g.symm x) (g.symm y)
            rw [g.apply_symm_apply, g.apply_symm_apply] at h
            calc φ (g.symm x) (g.symm y)
                = (1 : R) * φ (g.symm x) (g.symm y) := (one_mul _).symm
              _ = ((↑(μg⁻¹) : R) * (↑μg : R)) * φ (g.symm x) (g.symm y) := by
                  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
              _ = (↑(μg⁻¹) : R) * ((↑μg : R) * φ (g.symm x) (g.symm y)) := mul_assoc _ _ _
              _ = (↑(μg⁻¹) : R) * φ x y := by rw [← h] }
    have hμ_uniq : ∀ (g : GU) (μ₁ μ₂ : Rˣ),
        (∀ x y : L, φ (g.1 x) (g.1 y) = (μ₁ : R) * φ x y) →
        (∀ x y : L, φ (g.1 x) (g.1 y) = (μ₂ : R) * φ x y) →
        μ₁ = μ₂ := by
      intro g μ₁ μ₂ h1 h2
      rcases hne with ⟨x, y, hxy⟩
      have heq : (μ₁ : R) * φ x y = (μ₂ : R) * φ x y := (h1 x y).symm.trans (h2 x y)
      exact Units.ext (mul_right_cancel₀ hxy heq)
    let μfun : GU → Rˣ := fun g => Classical.choose g.2.2
    have hμspec : ∀ (g : GU) (x y : L), φ (g.1 x) (g.1 y) = (μfun g : R) * φ x y :=
      fun g => Classical.choose_spec g.2.2
    let μhom : GU →* Rˣ :=
      { toFun := μfun
        map_one' := hμ_uniq 1 (μfun 1) 1 (hμspec 1) (fun x y => by simp)
        map_mul' := fun g h => hμ_uniq (g * h) (μfun (g * h)) (μfun g * μfun h)
          (hμspec (g * h)) (fun x y => by
            change φ (g.1 (h.1 x)) (g.1 (h.1 y)) = ((μfun g * μfun h : Rˣ) : R) * φ x y
            rw [hμspec g, hμspec h, Units.val_mul, mul_assoc]) }
    refine ⟨GU, μhom, fun _ => Iff.rfl, hμspec, ?_⟩
    intro g
    constructor
    · intro hker x y
      have h1 : μfun g = 1 := hker
      simpa [h1] using hμspec g x y
    · intro hpres
      change μfun g = 1
      exact hμ_uniq g (μfun g) 1 (hμspec g) (fun x y => by simpa using hpres x y)
  · intro G M _ _ K _
    dsimp only
    constructor
    · intro S f hf
      refine ⟨Quotient.lift f (fun a b hab => ?_), ?_, ?_⟩
      · rcases hab with ⟨⟨k, hk⟩, rfl⟩
        exact hf k hk b
      · intro m; rfl
      · intro fbar hfbar
        funext x
        refine Quotient.inductionOn x fun m => ?_
        exact hfbar m
    · let rel : Setoid M := MulAction.orbitRel K M
      let Q := Quotient rel
      let q : M → Q := Quotient.mk rel
      let act : G ⧸ K → Q → Q :=
        Quotient.lift
          (fun g : G => Quotient.lift (fun m : M => q (g • m)) (fun m₁ m₂ hm => by
            apply Quotient.sound
            rcases hm with ⟨⟨k, hk⟩, rfl⟩
            exact ⟨⟨g * k * g⁻¹, ‹K.Normal›.conj_mem k hk g⟩, by simp [mul_smul]⟩))
          (fun g₁ g₂ hg => by
            funext x
            refine Quotient.inductionOn x fun m => ?_
            apply Quotient.sound
            have hg' : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp hg
            have hmem : g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ ∈ K :=
              ‹K.Normal›.conj_mem (g₁⁻¹ * g₂) hg' g₁
            refine ⟨⟨g₁ * (g₁⁻¹ * g₂)⁻¹ * g₁⁻¹, by
              have : (g₁ * (g₁⁻¹ * g₂) * g₁⁻¹)⁻¹ = g₁ * (g₁⁻¹ * g₂)⁻¹ * g₁⁻¹ := by group
              rw [← this]; exact K.inv_mem hmem⟩, ?_⟩
            change (g₁ * (g₁⁻¹ * g₂)⁻¹ * g₁⁻¹) • (g₂ • m) = g₁ • m
            simp only [← mul_smul]
            congr 1; group)
      refine ⟨act, ?_, ?_, ?_, ?_⟩
      · intro m
        change q ((1 : G) • m) = q m
        simp
      · intro g₁ g₂ x
        refine QuotientGroup.induction_on g₁ fun a => ?_
        refine QuotientGroup.induction_on g₂ fun b => ?_
        refine Quotient.inductionOn x fun m => ?_
        change q ((a * b) • m) = q (a • (b • m))
        rw [mul_smul]
      · intro g m; rfl
      · intro g m
        change Quotient.mk rel (g • m) = Quotient.mk rel m ↔ ∃ k ∈ K, g • m = k • m
        rw [Quotient.eq]
        constructor
        · rintro ⟨⟨k, hk⟩, h⟩
          exact ⟨k, hk, h.symm⟩
        · rintro ⟨k, hk, h⟩
          exact ⟨⟨k, hk⟩, h.symm⟩
