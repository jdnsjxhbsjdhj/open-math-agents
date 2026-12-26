import OMAStatements.S_mo_138014
import Mathlib

open OMA.S_mo_138014 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_138014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) 1-cocycle identities f 1 = 1 and f g⁻¹ = (g⁻¹ · f g)⁻¹
    intro G H _ _ act f hf
    have hf1 : f 1 = 1 := by
      have h := hf 1 1
      rw [mul_one, map_one, MulAut.one_apply] at h
      exact (left_eq_mul.mp h)
    refine ⟨hf1, fun g => ?_⟩
    have h := hf g⁻¹ g
    rw [inv_mul_cancel, hf1] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  · -- (2) Cohomologous equivalence preserves 1-cocycles
    intro G H _ _ act
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro f; exact ⟨1, fun g => by simp⟩
    · rintro f₁ f₂ ⟨a, ha⟩
      refine ⟨a⁻¹, fun g => ?_⟩
      rw [ha g, map_inv]; group
    · rintro f₁ f₂ f₃ ⟨a, ha⟩ ⟨b, hb⟩
      refine ⟨a * b, fun g => ?_⟩
      rw [hb g, ha g, map_mul]; group
    · rintro f₁ f₂ ⟨a, ha⟩
      have hdir : ∀ (u v : G → H) (c : H),
          (∀ g, v g = c⁻¹ * u g * act g c) → IsOneCocycle act u → IsOneCocycle act v := by
        intro u v c hc hu g h
        rw [hc (g * h), hc g, hc h, hu g h, map_mul (act g), map_mul (act g),
            map_inv (act g), map_mul act, MulAut.mul_apply]
        group
      refine ⟨hdir f₁ f₂ a ha, hdir f₂ f₁ a⁻¹ (fun g => ?_)⟩
      rw [ha g, map_inv]; group
  · -- (3) Trivial action => group homomorphism law
    intro G H _ _ f
    simp [IsOneCocycle]
  · -- (4) Groupoid conjugation isomorphism Aut X ≃* Aut Y
    intro 𝒞 _ X Y e
    refine ⟨{
      toFun := fun α =>
        { hom := Groupoid.inv e ≫ α.hom ≫ e
          inv := Groupoid.inv e ≫ α.inv ≫ e
          hom_inv_id := by
            calc (Groupoid.inv e ≫ α.hom ≫ e) ≫ Groupoid.inv e ≫ α.inv ≫ e
                = Groupoid.inv e ≫ α.hom ≫ (e ≫ Groupoid.inv e) ≫ α.inv ≫ e := by
                    simp only [Category.assoc]
              _ = Groupoid.inv e ≫ (α.hom ≫ α.inv) ≫ e := by
                    rw [Groupoid.comp_inv, Category.id_comp]; simp only [Category.assoc]
              _ = 𝟙 Y := by rw [α.hom_inv_id, Category.id_comp, Groupoid.inv_comp]
          inv_hom_id := by
            calc (Groupoid.inv e ≫ α.inv ≫ e) ≫ Groupoid.inv e ≫ α.hom ≫ e
                = Groupoid.inv e ≫ α.inv ≫ (e ≫ Groupoid.inv e) ≫ α.hom ≫ e := by
                    simp only [Category.assoc]
              _ = Groupoid.inv e ≫ (α.inv ≫ α.hom) ≫ e := by
                    rw [Groupoid.comp_inv, Category.id_comp]; simp only [Category.assoc]
              _ = 𝟙 Y := by rw [α.inv_hom_id, Category.id_comp, Groupoid.inv_comp] }
      invFun := fun β =>
        { hom := e ≫ β.hom ≫ Groupoid.inv e
          inv := e ≫ β.inv ≫ Groupoid.inv e
          hom_inv_id := by
            calc (e ≫ β.hom ≫ Groupoid.inv e) ≫ e ≫ β.inv ≫ Groupoid.inv e
                = e ≫ β.hom ≫ (Groupoid.inv e ≫ e) ≫ β.inv ≫ Groupoid.inv e := by
                    simp only [Category.assoc]
              _ = e ≫ (β.hom ≫ β.inv) ≫ Groupoid.inv e := by
                    rw [Groupoid.inv_comp, Category.id_comp]; simp only [Category.assoc]
              _ = 𝟙 X := by rw [β.hom_inv_id, Category.id_comp, Groupoid.comp_inv]
          inv_hom_id := by
            calc (e ≫ β.inv ≫ Groupoid.inv e) ≫ e ≫ β.hom ≫ Groupoid.inv e
                = e ≫ β.inv ≫ (Groupoid.inv e ≫ e) ≫ β.hom ≫ Groupoid.inv e := by
                    simp only [Category.assoc]
              _ = e ≫ (β.inv ≫ β.hom) ≫ Groupoid.inv e := by
                    rw [Groupoid.inv_comp, Category.id_comp]; simp only [Category.assoc]
              _ = 𝟙 X := by rw [β.inv_hom_id, Category.id_comp, Groupoid.comp_inv] }
      left_inv := fun α => by ext; simp [Category.assoc]
      right_inv := fun β => by ext; simp [Category.assoc]
      map_mul' := fun α₁ α₂ => by
        ext
        simp only [Aut.Aut_mul_def]
        calc Groupoid.inv e ≫ (α₂.hom ≫ α₁.hom) ≫ e
            = Groupoid.inv e ≫ α₂.hom ≫ 𝟙 X ≫ α₁.hom ≫ e := by
                rw [Category.id_comp]; simp only [Category.assoc]
          _ = (Groupoid.inv e ≫ α₂.hom ≫ e) ≫ (Groupoid.inv e ≫ α₁.hom ≫ e) := by
                rw [← Groupoid.comp_inv e]; simp only [Category.assoc] },
      fun _ => rfl⟩
