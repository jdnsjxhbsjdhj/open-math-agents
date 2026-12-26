import OMAStatements.S_mo_334886
import Mathlib

open CategoryTheory Limits OMA.S_mo_334886

theorem OMA.solution : type_of% @OMA.S_mo_334886.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro 𝒞 _ P U X p₁ p₂ f hpb
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨hpb.lift (𝟙 U) (𝟙 U) rfl, ⟨hpb.lift_fst _ _ _, hpb.lift_snd _ _ _⟩, ?_⟩
      rintro δ' ⟨h1, h2⟩
      apply hpb.hom_ext
      · rw [h1, hpb.lift_fst]
      · rw [h2, hpb.lift_snd]
    · refine ⟨hpb.lift p₂ p₁ hpb.w.symm, ⟨hpb.lift_fst _ _ _, hpb.lift_snd _ _ _⟩, ?_⟩
      rintro τ' ⟨h1, h2⟩
      apply hpb.hom_ext
      · rw [h1, hpb.lift_fst]
      · rw [h2, hpb.lift_snd]
    · intro τ h1 h2
      apply hpb.hom_ext
      · rw [Category.assoc, h1, h2, Category.id_comp]
      · rw [Category.assoc, h2, h1, Category.id_comp]
    · intro s hs
      have ht_w : 𝟙 U ≫ f = (f ≫ s) ≫ f := by
        rw [Category.id_comp, Category.assoc, hs, Category.comp_id]
      let t : U ⟶ P := hpb.lift (𝟙 U) (f ≫ s) ht_w
      have ht1 : t ≫ p₁ = 𝟙 U := hpb.lift_fst _ _ _
      have ht2 : t ≫ p₂ = f ≫ s := hpb.lift_snd _ _ _
      refine ⟨⟨Cofork.IsColimit.mk _ (fun c => s ≫ c.π) (fun c => by
          change f ≫ s ≫ c.π = c.π
          calc f ≫ s ≫ c.π = (f ≫ s) ≫ c.π := (Category.assoc _ _ _).symm
            _ = (t ≫ p₂) ≫ c.π := by rw [ht2]
            _ = t ≫ (p₂ ≫ c.π) := Category.assoc _ _ _
            _ = t ≫ (p₁ ≫ c.π) := by rw [c.condition]
            _ = (t ≫ p₁) ≫ c.π := (Category.assoc _ _ _).symm
            _ = 𝟙 U ≫ c.π := by rw [ht1]
            _ = c.π := Category.id_comp _)
        (fun c m hm => by
          change m = s ≫ c.π
          have hm' : f ≫ m = c.π := hm
          calc m = 𝟙 X ≫ m := (Category.id_comp _).symm
            _ = (s ≫ f) ≫ m := by rw [hs]
            _ = s ≫ (f ≫ m) := Category.assoc _ _ _
            _ = s ≫ c.π := by rw [hm'])⟩, ?_⟩
      intro 𝒟 _ F
      have hFs : F.map s ≫ F.map f = 𝟙 (F.obj X) := by
        rw [← F.map_comp, hs, F.map_id]
      have hFt1 : F.map t ≫ F.map p₁ = 𝟙 (F.obj U) := by
        rw [← F.map_comp, ht1, F.map_id]
      have hFt2 : F.map t ≫ F.map p₂ = F.map f ≫ F.map s := by
        rw [← F.map_comp, ht2, F.map_comp]
      exact ⟨Cofork.IsColimit.mk _ (fun c => F.map s ≫ c.π) (fun c => by
          change F.map f ≫ F.map s ≫ c.π = c.π
          calc F.map f ≫ F.map s ≫ c.π = (F.map f ≫ F.map s) ≫ c.π := (Category.assoc _ _ _).symm
            _ = (F.map t ≫ F.map p₂) ≫ c.π := by rw [hFt2]
            _ = F.map t ≫ (F.map p₂ ≫ c.π) := Category.assoc _ _ _
            _ = F.map t ≫ (F.map p₁ ≫ c.π) := by rw [c.condition]
            _ = (F.map t ≫ F.map p₁) ≫ c.π := (Category.assoc _ _ _).symm
            _ = 𝟙 (F.obj U) ≫ c.π := by rw [hFt1]
            _ = c.π := Category.id_comp _)
        (fun c m hm => by
          change m = F.map s ≫ c.π
          have hm' : F.map f ≫ m = c.π := hm
          calc m = 𝟙 (F.obj X) ≫ m := (Category.id_comp _).symm
            _ = (F.map s ≫ F.map f) ≫ m := by rw [hFs]
            _ = F.map s ≫ (F.map f ≫ m) := Category.assoc _ _ _
            _ = F.map s ≫ c.π := by rw [hm'])⟩
  · intro U X f hsurj
    refine ⟨fun Z g hg => ?_, ?_⟩
    · let h : X → Z := fun x => g (hsurj x).choose
      have hcomp : ∀ u : U, h (f u) = g u := fun u => by
        exact hg ⟨((hsurj (f u)).choose, u), (hsurj (f u)).choose_spec⟩
      refine ⟨h, hcomp, fun h' hh' => funext fun x => ?_⟩
      obtain ⟨u, rfl⟩ := hsurj x
      rw [hh' u, hcomp u]
    · refine ⟨Equiv.ofBijective
        (Quotient.lift f (fun _ _ h => h))
        ⟨fun a b hab => by
           induction a using Quotient.inductionOn with
           | h u =>
             induction b using Quotient.inductionOn with
             | h v =>
               exact Quotient.sound hab,
         fun x => by
           obtain ⟨u, rfl⟩ := hsurj x
           exact ⟨Quotient.mk _ u, rfl⟩⟩⟩
  · refine ⟨PEmpty, PUnit, PEmpty.elim, ?_⟩
    intro h
    obtain ⟨h₀, _, huniq⟩ := h Bool PEmpty.elim (fun a => PEmpty.elim a.1.1)
    have ht : (fun _ : PUnit => true) = h₀ := huniq _ (fun u => PEmpty.elim u)
    have hf : (fun _ : PUnit => false) = h₀ := huniq _ (fun u => PEmpty.elim u)
    have := congrFun (ht.trans hf.symm) PUnit.unit
    exact Bool.noConfusion this
