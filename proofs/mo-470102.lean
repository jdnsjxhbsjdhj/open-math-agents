import OMAStatements.S_mo_470102
import Mathlib

open OMA.S_mo_470102 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_470102.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ le0 ge0 leM1 ge1 A B Cobj hexR hexL hle0 hge0 ⟨hA1, hA2⟩ ⟨hC1, hC2⟩
    constructor
    · rw [hle0]; intro Y hY
      exact hexR Y hY ((hle0 A).mp hA1 Y hY) ((hle0 Cobj).mp hC1 Y hY)
    · rw [hge0]; intro X hX
      exact hexL X hX ((hge0 A).mp hA2 X hX) ((hge0 Cobj).mp hC2 X hX)
  · intro C _ le0 X A1 A2 i1 i2 hA1 hA2 hbij1 hbij2
    obtain ⟨f, hf⟩ := (hbij2 A1 hA1).2 i1
    obtain ⟨g, hg⟩ := (hbij1 A2 hA2).2 i2
    dsimp only at hf hg
    have hfg : f ≫ g = 𝟙 A1 := (hbij1 A1 hA1).1 (by
      dsimp only
      rw [Category.assoc, hg, hf, Category.id_comp])
    have hgf : g ≫ f = 𝟙 A2 := (hbij2 A2 hA2).1 (by
      dsimp only
      rw [Category.assoc, hf, hg, Category.id_comp])
    refine ⟨{ hom := f, inv := g, hom_inv_id := hfg, inv_hom_id := hgf }, hf, ?_⟩
    intro e he
    apply Iso.ext
    exact (hbij2 A1 hA1).1 (he.trans hf.symm)
  · intro n
    refine ⟨by ring, by
      have : n * (2 * n + 1) = 2 * n ^ 2 + n := by ring
      omega, ?_⟩
    rintro rfl
    decide
