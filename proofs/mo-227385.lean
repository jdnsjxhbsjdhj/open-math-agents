import OMAStatements.S_mo_227385
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_227385
universe u
variable {R : Type u} [CommRing R]

lemma hid (C : ChainCx R) (n : ℤ) (x : Homol C n) : homolMap (idCM C) n x = x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma hcomp {C D E : ChainCx R} (g : ChainMap D E) (f : ChainMap C D) (n : ℤ) (x : Homol C n) :
    homolMap (compCM g f) n x = homolMap g n (homolMap f n x) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma hcomp' {C D E : ChainCx R} (g : ChainMap D E) (f : ChainMap C D) (n : ℤ) :
    ⇑(homolMap (compCM g f) n) = homolMap g n ∘ homolMap f n :=
  funext (hcomp g f n)

lemma hhom {C D : ChainCx R} (f g : ChainMap C D) (H : IsChainHomotopic f g) (n : ℤ) :
    homolMap f n = homolMap g n := by
  obtain ⟨h, hh⟩ := H
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine (Submodule.Quotient.eq _).2 ?_
  change ∃ y, (dPred D n).hom y = f.f n x.1 - g.f n x.1
  refine ⟨h n x.1, ?_⟩
  have hx : C.d n x.1 = 0 := x.2
  rw [hh n x.1, hx, map_zero, add_zero]

lemma comm_cast {C D : ChainCx R} (f : ChainMap C D) (m n : ℤ) (hm : m = n) :
    f.f m ≫ eqToHom (congrArg D.obj hm) = eqToHom (congrArg C.obj hm) ≫ f.f n := by
  subst hm; simp

lemma comm_dPred {C D : ChainCx R} (f : ChainMap C D) (n : ℤ) :
    f.f (n + 1) ≫ dPred D n = dPred C n ≫ f.f n := by
  dsimp only [dPred]
  rw [← Category.assoc, f.comm (n + 1), Category.assoc,
    comm_cast f ((n + 1) - 1) n (by omega), ← Category.assoc]

lemma htrans {C D : ChainCx R} {f g k : ChainMap C D} (H : IsChainHomotopic f g)
    (K : IsChainHomotopic g k) : IsChainHomotopic f k := by
  obtain ⟨h, hh⟩ := H
  obtain ⟨l, hl⟩ := K
  refine ⟨fun n => h n + l n, fun n x => ?_⟩
  have e : f.f n x - k.f n x = (f.f n x - g.f n x) + (g.f n x - k.f n x) := by abel
  rw [e, hh, hl]
  simp only [Preadditive.add_comp, ModuleCat.hom_add, LinearMap.add_apply, map_add]
  abel

lemma hpre {C D E : ChainCx R} {f g : ChainMap D E} (H : IsChainHomotopic f g)
    (k : ChainMap C D) : IsChainHomotopic (compCM f k) (compCM g k) := by
  obtain ⟨h, hh⟩ := H
  refine ⟨fun n => k.f n ≫ h n, fun n x => ?_⟩
  have hc : D.d n (k.f n x) = k.f (n - 1) (C.d n x) := ConcreteCategory.congr_hom (k.comm n) x
  refine (hh n (k.f n x)).trans ?_
  rw [hc]
  rfl

lemma hpost {C D E : ChainCx R} {f g : ChainMap C D} (H : IsChainHomotopic f g)
    (k : ChainMap D E) : IsChainHomotopic (compCM k f) (compCM k g) := by
  obtain ⟨h, hh⟩ := H
  refine ⟨fun n => h n ≫ k.f (n + 1), fun n x => ?_⟩
  change k.f n (f.f n x) - k.f n (g.f n x) = _
  rw [← map_sub, hh, map_add]
  congr 1
  · exact (ConcreteCategory.congr_hom (comm_dPred k n) (h n x)).symm
  · exact (ConcreteCategory.congr_hom (comm_cast k (n - 1 + 1) n (by omega))
      (h (n - 1) (C.d n x))).symm

lemma hrefl {C D : ChainCx R} (f : ChainMap C D) : IsChainHomotopic f f :=
  ⟨fun _ => 0, fun n x => by simp⟩

lemma inv {C D : ChainCx R} (f : ChainMap C D) (g : ChainMap D C)
    (H : IsChainHomotopic (compCM g f) (idCM C)) (n : ℤ) :
    Function.LeftInverse (homolMap g n) (homolMap f n) := fun x => by
  rw [← hcomp, hhom _ _ H, hid]

end OMA_Helpers

open OMA.S_mo_227385 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_227385.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ C n
    rw [show ⇑(homolMap (idCM C) n) = id from funext (hid C n)]
    exact Function.bijective_id
  · intro R _ C D E f g
    refine ⟨fun hf hg n => ?_, fun hf h n => ?_, fun hg h n => ?_⟩
    · rw [hcomp']; exact (hg n).comp (hf n)
    · have := h n
      rw [hcomp'] at this
      exact (Function.Bijective.of_comp_iff _ (hf n)).1 this
    · have := h n
      rw [hcomp'] at this
      exact (Function.Bijective.of_comp_iff' (hg n) _).1 this
  · intro R _ C D f g H n
    exact hhom f g H n
  · rintro R _ C D f ⟨g, h1, h2⟩
    have a := inv f g h1
    have b := inv g f h2
    exact ⟨fun n => ⟨(a n).injective, (b n).surjective⟩, g,
      fun n => ⟨(b n).injective, (a n).surjective⟩, fun n => ⟨a n, b n⟩⟩
  · intro R _ C
    exact ⟨idCM C, hrefl (idCM C), hrefl (idCM C)⟩
  · rintro R _ C D E f g ⟨f', f1, f2⟩ ⟨g', g1, g2⟩
    exact ⟨compCM f' g', htrans (hpost (hpre g1 f) f') f1, htrans (hpost (hpre f2 g') g) g2⟩
