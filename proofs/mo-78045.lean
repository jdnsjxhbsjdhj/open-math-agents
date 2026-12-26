import OMAStatements.S_mo_78045
import Mathlib.Tactic.Module

theorem OMA.solution : type_of% @OMA.S_mo_78045.main := by
  intro P H _ _ _ _ ρ F
  refine ⟨?_,?k,?m,?_⟩
  · refine Function.bijective_iff_has_inverse.2 ⟨fun z => (2:ℂ)⁻¹ • (z.1+z.2,z.1-z.2),?_,?_⟩ <;>
      intro z <;> ext <;> dsimp <;> module
  · refine fun T => ⟨fun ⟨d,f⟩ => ⟨.fst ℂ H H ∘L T ∘L .inl ℂ H H,.snd ℂ H H ∘L T ∘L .inr ℂ H H,
      fun p x => by simpa using congr($(d p x 0).1),fun p y => by simpa using congr($(d p 0 y).2),
      fun x y => ?z⟩,fun ⟨A,B,a,b,h⟩ => ⟨fun p x y => by rw [h,h,a,b],by simp [h]⟩⟩
    have u := congr($(f x 0).2)
    have v := congr($(f 0 y).1)
    have w := map_neg T (0,y)
    simp at w
    simp [w,eq_neg_iff_add_eq_zero,neg_eq_iff_eq_neg,← two_smul ℂ] at u v
    rw [← T.comp_inl_add_comp_inr]
    ext <;> simp [u,v]
  · refine fun T => ⟨fun ⟨c,d⟩ => ?_,fun ⟨u,v,h⟩ => ⟨⟨by simp [h],by simp [h]⟩,fun S s ⟨x,y⟩ => ?_⟩⟩
    · obtain ⟨A,B,a,b,h⟩ := (?k T).1 c
      have t S s x := d (.prodMap S S) ((?k _).2 ⟨S,S,s,s,fun _ _ => rfl⟩) (x,x)
      simp [h,forall_and] at t
      exact (F A ⟨a,t.1⟩).imp fun u hu => (F B ⟨b,t.2⟩).imp fun v hv x y => by rw [h,hu,hv]
    · obtain ⟨A,B,-,-,g⟩ := (?k S).1 s
      simp [g,h]
  · obtain ⟨x,hx⟩ := exists_ne (0 : H)
    exact ⟨.prodMap 1 0,(?m _).2 ⟨1,0,by simp⟩,
      fun ⟨c,h⟩ => hx (congr($(h (x,x)).1).trans congr($(h (x,x)).2).symm)⟩
