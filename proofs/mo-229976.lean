import OMAStatements.S_mo_229976
import Mathlib

open CategoryTheory OMA.S_mo_229976

namespace OMA_Helpers

variable {G H : Type} [Group G] [Group H]

def cellIso (X : XMod G H) (a b : Arr X) (e : H) (h : b.val = X.t e * a.val) : a ≅ b where
  hom := ⟨e, h⟩
  inv := ⟨e⁻¹, by rw [h, map_inv, inv_mul_cancel_left]⟩
  hom_inv_id := Subtype.ext (inv_mul_cancel e)
  inv_hom_id := Subtype.ext (mul_inv_cancel e)

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_229976.main := by
  intro G H _ _ X B _
  refine ⟨?_, ?_, ?_⟩
  · intro F F2 g phi
    constructor
    · rintro ⟨s, h0, h1⟩
      obtain rfl : (fun a => m0 s a) = g := funext h0
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a b f
        beta_reduce
        rw [← h1]
        exact (s.naturality f).hom.2
      · intro a b f f2 th
        beta_reduce
        rw [← h1, ← h1]
        exact congrArg Subtype.val (s.naturality_naturality th)
      · intro a
        beta_reduce
        rw [← h1]
        have h : X.act (m0 s a) (v2 X (F2.mapId a).hom) * v2 X (s.naturality (𝟙 a)).hom
          = (1 * 1) * v2 X (F.mapId a).hom := congrArg Subtype.val (s.naturality_id a)
        simpa using h
      · intro a b c f k
        beta_reduce
        rw [← h1, ← h1, ← h1]
        have h : X.act (m0 s a) (v2 X (F2.mapComp f k).hom) * v2 X (s.naturality (f ≫ k)).hom
          = ((((1 * v2 X (s.naturality f).hom) * 1) *
              X.act (m1 F f) (v2 X (s.naturality k).hom)) * 1) * v2 X (F.mapComp f k).hom :=
          congrArg Subtype.val (s.naturality_comp f k)
        simpa using h
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨{ app := fun a => (⟨g a⟩ : Arr X)
                naturality := fun {a b} f =>
                  cellIso X ⟨m1 F f * g b⟩ ⟨g a * m1 F2 f⟩ (phi f) (h1 a b f)
                naturality_naturality := fun {a b f f2} th => Subtype.ext (h2 a b f f2 th)
                naturality_id := fun a => Subtype.ext ?_
                naturality_comp := fun {a b c} f k => Subtype.ext ?_ },
              fun a => rfl, fun a b f => rfl⟩
      · change X.act (g a) (v2 X (F2.mapId a).hom) * phi (𝟙 a)
          = (1 * 1) * v2 X (F.mapId a).hom
        simpa using h3 a
      · change X.act (g a) (v2 X (F2.mapComp f k).hom) * phi (f ≫ k)
          = ((((1 * phi f) * 1) * X.act (m1 F f) (phi k)) * 1) * v2 X (F.mapComp f k).hom
        simpa using h4 a b c f k
  · intro F F2 s s2 h
    constructor
    · rintro ⟨m, hm⟩
      obtain rfl : (fun a => v2 X (m.app a)) = h := funext hm
      exact ⟨fun a => (m.app a).2, fun a b f => congrArg Subtype.val (m.naturality f)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨{ app := fun a => (⟨h a, h1 a⟩ : Cell X (s.app a) (s2.app a))
               naturality := fun {a b} f => Subtype.ext (h2 a b f) }, fun a => rfl⟩
  · intro F F2 F3 s s2
    refine ⟨fun a => rfl, fun a b f => ?_⟩
    have h : v2 X ((s.vcomp s2).naturality f).hom =
        (((1 * X.act (m0 s a) (v2 X (s2.naturality f).hom)) * 1) *
          v2 X (s.naturality f).hom) * 1 := rfl
    simpa using h
