import OMAStatements.S_mo_339524
import Mathlib

open MulOpposite OMA.S_mo_339524

namespace OMA_Helpers

theorem cls_eq {G P F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] (p : P) (g : G) (x : F) :
    cls G (op g • p, x) = cls G (p, g • x) :=
  Quotient.sound (s := balSetoid G P F) ⟨g, rfl, rfl⟩

theorem exists_rep {G P F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F]
    (p : P) (v : Assoc G P F) (h : proj v = pt G p) : ∃ x : F, v = cls G (p, x) := by
  induction v using Quotient.inductionOn with
  | h a =>
    obtain ⟨q, x⟩ := a
    obtain ⟨g, hg⟩ := (Quotient.exact h : ∃ g : Gᵐᵒᵖ, g • p = q)
    have hg' : g • p = q := hg
    subst hg'
    exact ⟨g.unop • x, cls_eq p g.unop x⟩

theorem quot_cls (G P F : Type) [Group G] [MulAction Gᵐᵒᵖ P] [MulAction G F] [TopologicalSpace P]
    [TopologicalSpace F] : Topology.IsQuotientMap (cls G : P × F → Assoc G P F) :=
  isQuotientMap_quot_mk

theorem cont_map {G P Q F : Type} [Group G] [MulAction Gᵐᵒᵖ P] [MulAction Gᵐᵒᵖ Q] [MulAction G F]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace F] (f : P →[Gᵐᵒᵖ] Q)
    (hf : Continuous f) : Continuous (Assoc.map F f) := by
  rw [(quot_cls G P F).continuous_iff]
  exact (quot_cls G Q F).continuous.comp
    ((hf.comp continuous_fst).prodMk continuous_snd)

def toProd (G P F : Type) [Group G] [MulAction G F] : Assoc G (Triv P G) F → P × F :=
  Quotient.lift (fun a => (a.1.1, a.1.2 • a.2)) (by
    rintro ⟨⟨p, k⟩, x⟩ ⟨⟨q, l⟩, y⟩ ⟨g, h1, h2⟩
    have h3 : p = q := congrArg Prod.fst h1
    have h4 : k = l * g := congrArg Prod.snd h1
    have h5 : y = g • x := h2
    subst h3 h4 h5
    exact Prod.ext rfl (mul_smul _ _ _))

def homeo (G P F : Type) [Group G] [TopologicalSpace G] [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] [TopologicalSpace P] :
    Assoc G (Triv P G) F ≃ₜ P × F where
  toFun := toProd G P F
  invFun a := cls G (((a.1, 1) : P × G), a.2)
  left_inv v := by
    induction v using Quotient.inductionOn with
    | h a =>
      obtain ⟨⟨p, g⟩, x⟩ := a
      refine Quotient.sound (s := balSetoid G (Triv P G) F) ⟨g⁻¹, ?_, ?_⟩
      · exact Prod.ext rfl (mul_inv_cancel g).symm
      · exact (inv_smul_smul g x).symm
  right_inv a := Prod.ext rfl (one_smul G a.2)
  continuous_toFun := by
    rw [(quot_cls G (Triv P G) F).continuous_iff]
    have : Continuous (fun a : (P × G) × F => (a.1.1, a.1.2 • a.2)) := by fun_prop
    exact this
  continuous_invFun := by
    refine (quot_cls G (Triv P G) F).continuous.comp ?_
    have : Continuous (fun a : P × F => (((a.1, 1) : P × G), a.2)) := by fun_prop
    exact this

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_339524.main := by
  intro G F _ _ _ _ _ _
  refine ⟨?_, ?_⟩
  · intro P Q R _ _ _ _ _ _ f h
    refine ⟨?_, ?_, cont_map f, ?_, ?_⟩
    · funext v
      induction v using Quotient.inductionOn with
      | h a => rfl
    · funext v
      induction v using Quotient.inductionOn with
      | h a => rfl
    · intro v
      induction v using Quotient.inductionOn with
      | h a => rfl
    · intro hfree b w hw
      induction b using Quotient.inductionOn with
      | h p =>
        obtain ⟨x, rfl⟩ := exists_rep (f p) w hw
        refine ⟨cls G (p, x), ⟨rfl, rfl⟩, ?_⟩
        rintro v ⟨hv1, hv2⟩
        obtain ⟨y, rfl⟩ := exists_rep p v hv1
        obtain ⟨g, h1, h2⟩ := (Quotient.exact hv2 : ∃ g : G, f p = op g • f p ∧ x = g • y)
        have hg := hfree g (f p) h1.symm
        subst hg
        have h3 : x = (1 : G) • y := h2
        rw [h3, one_smul]
  · intro P _ _ _
    refine ⟨homeo G P F, fun p g x => rfl, ?_, ?_, quot_cls G P F, ?_⟩
    · intro v
      induction v using Quotient.inductionOn with
      | h a => exact cls_eq a.1.1 a.1.2 a.2
    · apply cont_map
      have : Continuous (fun a : P × G => op a.2 • a.1) := by fun_prop
      exact this
    · intro Z _ k hk hb
      refine ⟨Quotient.lift k ?_, ⟨?_, fun a => rfl⟩, ?_⟩
      · rintro ⟨p, x⟩ ⟨q, y⟩ ⟨g, h1, h2⟩
        have h1' : p = op g • q := h1
        have h2' : y = g • x := h2
        subst h1' h2'
        exact hb q g x
      · exact (quot_cls G P F).continuous_iff.2 hk
      · rintro l ⟨-, hl⟩
        funext v
        induction v using Quotient.inductionOn with
        | h a => exact hl a
