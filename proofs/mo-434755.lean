import OMAStatements.S_mo_434755

/-!
Source: https://mathoverflow.net/questions/434755
Credit: @Kay0k1

The adjoint of the Hopf invariant factors through `L.map hE`, and the splittings are natural.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_434755

section

variable {St : Type*} [Category St] {F : Type*} [CommRing F] (H : Stᵒᵖ ⥤ ModuleCat F)

lemma map_comp_app {X Y Z : St} (f : X ⟶ Y) (g : Y ⟶ Z) (x : H.obj (op Z)) :
    (H.map (f ≫ g).op).hom x = (H.map f.op).hom ((H.map g.op).hom x) := by
  rw [op_comp, H.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

lemma map_id_app {X : St} (x : H.obj (op X)) : (H.map (𝟙 X).op).hom x = x := by
  rw [op_id, H.map_id, ModuleCat.hom_id, LinearMap.id_apply]

lemma im_comp_le {X Y Z : St} (f : X ⟶ Y) (g : Y ⟶ Z) : im H (f ≫ g) ≤ im H f := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(H.map g.op).hom x, (map_comp_app H f g x).symm⟩

lemma im_iso {X Y : St} (f : X ⟶ Y) [IsIso f] : im H f = ⊤ := by
  refine eq_top_iff.2 fun x _ => ⟨(H.map (inv f).op).hom x, ?_⟩
  rw [← map_comp_app, IsIso.hom_inv_id, map_id_app]

lemma inj_iso {X Y : St} (f : X ⟶ Y) [IsIso f] {x y : H.obj (op Y)}
    (h : (H.map f.op).hom x = (H.map f.op).hom y) : x = y := by
  have := congrArg (H.map (inv f).op).hom h
  rwa [← map_comp_app, ← map_comp_app, IsIso.inv_hom_id, map_id_app, map_id_app] at this

end

end OMA.S_mo_434755

open OMA.S_mo_434755 in
theorem OMA.solution : type_of% @OMA.S_mo_434755.main := by
  classical
  intro Sp _ St _ _ L R adj F _ H K DC DE _ _ d C E i hC hE hn iC iE
  have eE : (adj.homEquiv _ _).symm hE = L.map hE ≫ adj.counit.app _ := adj.homEquiv_counit _ _ _
  have nat : L.map i ≫ (adj.homEquiv _ _).symm hE
      = (adj.homEquiv _ _).symm hC ≫ Limits.Sigma.map d := by
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm, hn]
  have top : im H (L.map hE) = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← im_iso H ((adj.homEquiv _ _).symm hE), eE]
    exact im_comp_le H _ _
  have all : im H (L.map (i ≫ hE)) = im H (L.map i) := by
    rw [L.map_comp]
    refine le_antisymm (im_comp_le H _ _) ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ : y ∈ im H (L.map hE) := top ▸ Submodule.mem_top
    exact ⟨z, by rw [map_comp_app, hz]⟩
  refine ⟨top, all, fun k x => ?_⟩
  rw [all]
  have pi_nat : Limits.Sigma.map d ≫ Limits.Sigma.π DE k = Limits.Sigma.π DC k ≫ d k := by
    refine Limits.Sigma.hom_ext _ _ fun l => ?_
    rw [Limits.Sigma.ι_map_assoc]
    by_cases h : l = k
    · subst h
      rw [Limits.Sigma.ι_π_eq_id, Limits.Sigma.ι_π_eq_id_assoc, Category.comp_id]
    · rw [Limits.Sigma.ι_π_of_ne _ h, Limits.Sigma.ι_π_of_ne_assoc _ h, comp_zero, zero_comp]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ : y ∈ im H ((adj.homEquiv _ _).symm hE) := by
      rw [im_iso H ((adj.homEquiv _ _).symm hE)]
      exact Submodule.mem_top
    rw [← map_comp_app, nat, map_comp_app] at hy
    have h2 : ext H DC ((adj.homEquiv _ _).symm hC) k x
        = (H.map ((adj.homEquiv _ _).symm hC).op).hom ((H.map (Limits.Sigma.π DC k).op).hom x) := by
      rw [← map_comp_app]
      unfold ext
      congr!
    rw [h2] at hy
    have h3 := congrArg (H.map (Limits.Sigma.ι DC k).op).hom (inj_iso H _ hy)
    rw [← map_comp_app, ← map_comp_app, Limits.Sigma.ι_map, Limits.Sigma.ι_π_eq_id, map_id_app,
      map_comp_app] at h3
    exact ⟨_, h3⟩
  · rintro ⟨y, rfl⟩
    refine ⟨(H.map ((adj.homEquiv _ _).symm hE ≫ Limits.Sigma.π DE k).op).hom y, ?_⟩
    rw [← map_comp_app, ← Category.assoc, nat, Category.assoc, pi_nat, ← Category.assoc,
      map_comp_app]
    unfold ext
    congr!
