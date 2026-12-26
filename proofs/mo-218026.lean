import OMAStatements.S_mo_218026

-- Credit: @pankajarm

open OMA.S_mo_218026

namespace OMA.P_mo_218026
open CategoryTheory
universe u

structure Cd (A : Type u) where
  as : A

instance instCd (A : Type u) : SmallCategory (Cd A) where
  Hom _ _ := PUnit.{u+1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

def nt {C : Type u} [SmallCategory C] {A : Type u} (F G : C ⥤ Cd A) : F ⟶ G where
  app _ := PUnit.unit

lemma nt_eq {C : Type u} [SmallCategory C] {A : Type u} {F G : C ⥤ Cd A} (α β : F ⟶ G) :
    α = β := by
  ext x
  rfl

def ntIso {C : Type u} [SmallCategory C] {A : Type u} (F G : C ⥤ Cd A) : F ≅ G where
  hom := nt F G
  inv := nt G F
  hom_inv_id := nt_eq _ _
  inv_hom_id := nt_eq _ _

lemma cd_eq (a b : Cd PUnit.{u+1}) : a = b := by
  cases a; cases b; rfl

lemma fun_eq {C : Type u} [SmallCategory C] (F G : C ⥤ Cd PUnit.{u+1}) : F = G :=
  CategoryTheory.Functor.ext (fun _ => cd_eq _ _) (fun _ _ _ => rfl)

lemma gcf {A : Type u} (p : Cd A ⥤ Cd PUnit.{u+1}) : GCF p := by
  intro X _ e b α
  refine ⟨e, fun_eq _ _, 𝟙 e, nt_eq _ _, ?_⟩
  intro t k ψ _
  exact ⟨ntIso e t, nt_eq _ _, nt_eq _ _⟩

def toPt (A : Type u) : Cd A ⥤ Cd PUnit.{u+1} where
  obj _ := ⟨PUnit.unit⟩
  map _ := PUnit.unit

def qq : Cd PUnit.{u+1} ⥤ Cd (ULift.{u} Bool) where
  obj _ := ⟨ULift.up false⟩
  map _ := PUnit.unit

def bb : Cd PUnit.{u+1} ⥤ Cd (ULift.{u} Bool) where
  obj _ := ⟨ULift.up true⟩
  map _ := PUnit.unit

end OMA.P_mo_218026

open OMA.P_mo_218026 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218026.main) := by
  intro H
  have hq := H (Cd PUnit) (Cd (ULift Bool)) (Cd PUnit) qq (toPt _) (gcf _) (gcf _)
  obtain ⟨s, h, _⟩ := hq (Cd PUnit) (CategoryTheory.Functor.id _) bb (nt _ _)
  have h2 := congrArg (fun F => (F.obj ⟨PUnit.unit⟩).as.down) h
  exact Bool.false_ne_true h2
