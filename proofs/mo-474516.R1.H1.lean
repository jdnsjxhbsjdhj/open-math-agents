import OMAReductions.R_mo_474516_R1
import Mathlib

-- Credit: @longvvy

namespace OMA.P_mo_474516_R1_H1

open CategoryTheory Representation

private lemma ind_mk_smul_subgroup {G : Type} [Group G] (S : Subgroup G)
    {V : Type} [AddCommGroup V] (ρ : Representation ℤ S V) (s : S) (a : V) :
    (ρ.ind S.subtype).asModuleEquiv.symm (IndV.mk S.subtype ρ 1 (ρ s a)) =
      (MonoidAlgebra.of ℤ G (s : G)) •
        (ρ.ind S.subtype).asModuleEquiv.symm (IndV.mk S.subtype ρ 1 a) := by
  have hcoinv :
      Coinvariants.mk (Representation.tprod ((leftRegular ℤ G).comp S.subtype) ρ)
        (TensorProduct.tmul ℤ (MonoidAlgebra.single ((s : G) * (s : G)⁻¹) (1 : ℤ)) (ρ s a)) =
      Coinvariants.mk (Representation.tprod ((leftRegular ℤ G).comp S.subtype) ρ)
        (TensorProduct.tmul ℤ (MonoidAlgebra.single (s : G)⁻¹ (1 : ℤ)) a) := by
    have h := Coinvariants.mk_self_apply
      (Representation.tprod ((leftRegular ℤ G).comp S.subtype) ρ)
      s (TensorProduct.tmul ℤ (MonoidAlgebra.single (s : G)⁻¹ (1 : ℤ)) a)
    simpa [Representation.tprod_apply, Representation.leftRegular] using h
  rw [mul_inv_cancel] at hcoinv
  have hact : (ρ.ind S.subtype) (s : G) (IndV.mk S.subtype ρ 1 a) =
      IndV.mk S.subtype ρ (s : G)⁻¹ a := by
    simp
  have hval : IndV.mk S.subtype ρ 1 (ρ s a) =
      (ρ.ind S.subtype) (s : G) (IndV.mk S.subtype ρ 1 a) := by
    rw [hact]
    exact hcoinv
  rw [hval]
  exact Representation.asModuleEquiv_symm_map_rho (ρ.ind S.subtype) (s : G) _

private lemma module_finite_ind {G : Type} [Group G] (S : Subgroup G)
    {V : Type} [AddCommGroup V] (ρ : Representation ℤ S V)
    (hfin : Module.Finite (MonoidAlgebra ℤ S) ρ.asModule) :
    Module.Finite (MonoidAlgebra ℤ G) (ρ.ind S.subtype).asModule := by
  classical
  rcases hfin.fg_top with ⟨F, hF⟩
  let eS := ρ.asModuleEquiv
  let eG := (ρ.ind S.subtype).asModuleEquiv
  let embed : V →ₗ[ℤ] (ρ.ind S.subtype).asModule :=
    eG.symm.toLinearMap ∘ₗ IndV.mk S.subtype ρ 1
  let FG : Finset (ρ.ind S.subtype).asModule := F.image (fun x => embed (eS x))
  refine ⟨⟨FG, ?_⟩⟩
  let M : Submodule (MonoidAlgebra ℤ G) (ρ.ind S.subtype).asModule :=
    Submodule.span (MonoidAlgebra ℤ G) (FG : Set (ρ.ind S.subtype).asModule)
  have hembed_mem : ∀ x : ρ.asModule, embed (eS x) ∈ M := by
    let N : Submodule (MonoidAlgebra ℤ S) ρ.asModule :=
      { carrier := {x | embed (eS x) ∈ M}
        add_mem' := fun {a b} ha hb => by
          change embed (eS (a + b)) ∈ M
          rw [map_add, map_add]
          exact M.add_mem ha hb
        zero_mem' := by
          change embed (eS 0) ∈ M
          rw [map_zero, map_zero]
          exact M.zero_mem
        smul_mem' := fun r x hx => by
          change embed (eS (r • x)) ∈ M
          induction r using MonoidAlgebra.induction_on with
          | of s =>
            have h1 : eS (MonoidAlgebra.of ℤ S s • x) = ρ s (eS x) := by
              have h := Representation.asModuleEquiv_symm_map_rho ρ s (eS x)
              rw [eS.symm_apply_apply] at h
              rw [← h, eS.apply_symm_apply]
            rw [h1]
            have h2 : embed (ρ s (eS x)) =
                MonoidAlgebra.of ℤ G (s : G) • embed (eS x) :=
              ind_mk_smul_subgroup S ρ s (eS x)
            rw [h2]
            exact M.smul_mem _ hx
          | add r₁ r₂ ih₁ ih₂ =>
            rw [add_smul, map_add, map_add]
            exact M.add_mem ih₁ ih₂
          | smul c r ih =>
            rw [smul_assoc, map_zsmul, map_zsmul]
            exact M.smul_of_tower_mem c ih }
    have hF_le : (F : Set ρ.asModule) ⊆ N := by
      intro x hx
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    have htop : (⊤ : Submodule (MonoidAlgebra ℤ S) ρ.asModule) ≤ N := by
      rw [← hF]
      exact Submodule.span_le.mpr hF_le
    intro x
    exact htop trivial
  have hmk_mem : ∀ (g : G) (a : V), eG.symm (IndV.mk S.subtype ρ g a) ∈ M := by
    intro g a
    have h1 : embed a ∈ M := by
      simpa [eS] using hembed_mem (eS.symm a)
    have hact : eG.symm (IndV.mk S.subtype ρ g a) =
        MonoidAlgebra.of ℤ G g⁻¹ • embed a := by
      have hact' : (ρ.ind S.subtype) g⁻¹ (IndV.mk S.subtype ρ 1 a) = IndV.mk S.subtype ρ g a := by
        simp
      rw [← hact']
      exact Representation.asModuleEquiv_symm_map_rho (ρ.ind S.subtype) g⁻¹ _
    rw [hact]
    exact M.smul_mem _ h1
  rw [eq_top_iff]
  intro y _
  have hsurj : Function.Surjective
      (Coinvariants.mk (Representation.tprod ((leftRegular ℤ G).comp S.subtype) ρ)) :=
    Coinvariants.mk_surjective _
  rcases hsurj (eG y) with ⟨t, ht⟩
  have hy : y = eG.symm (Coinvariants.mk _ t) := by
    rw [ht]; exact (eG.symm_apply_apply y).symm
  rw [hy]
  clear ht hy
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact M.zero_mem
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [map_add]
    exact M.add_mem ih₁ ih₂
  | tmul r a =>
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      change eG.symm (IndV.mk S.subtype ρ g a) ∈ M
      exact hmk_mem g a
    | add r₁ r₂ ih₁ ih₂ =>
      simp only [TensorProduct.add_tmul, map_add]
      exact M.add_mem ih₁ ih₂
    | smul c r ih =>
      rw [← TensorProduct.smul_tmul', map_zsmul, map_zsmul]
      exact M.smul_of_tower_mem c ih

end OMA.P_mo_474516_R1_H1

theorem OMA.solution : OMA.R_mo_474516_R1.H1 := by
  intro G _ hG S V _ ρ hfin
  classical
  have hfin_ind : Module.Finite (MonoidAlgebra ℤ G) (ρ.ind S.subtype).asModule :=
    OMA.P_mo_474516_R1_H1.module_finite_ind S ρ hfin
  have hH1_ind : Module.Finite ℤ (groupHomology (Rep.of (ρ.ind S.subtype)) 1) :=
    hG (Representation.IndV S.subtype ρ) (ρ.ind S.subtype) hfin_ind
  let iso := groupHomology.indIso S (Rep.of ρ) 1
  let e : groupHomology (Rep.ind S.subtype (Rep.of ρ)) 1 ≃ₗ[ℤ] groupHomology (Rep.of ρ) 1 :=
    LinearEquiv.ofLinearMap iso.hom.hom iso.inv.hom
      (by ext x; exact congrArg (fun f => f.hom x) iso.inv_hom_id)
      (by ext x; exact congrArg (fun f => f.hom x) iso.hom_inv_id)
  exact Module.Finite.equiv e
