import OMAStatements.S_mo_473644
import Mathlib

open OMA.S_mo_473644

theorem OMA.solution : type_of% @OMA.S_mo_473644.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B R
    constructor
    · intro h
      choose f hf huniq using h
      refine ⟨f, ?_, ?_⟩
      · ext ⟨a, b⟩
        constructor
        · intro hab; exact huniq a b hab
        · intro hb; change b = f a at hb; rw [hb]; exact hf a
      · intro g hg
        funext a
        have hmem : (a, g a) ∈ R := by rw [hg]; rfl
        exact huniq a (g a) hmem
    · rintro ⟨f, rfl, _⟩ a
      exact ⟨f a, rfl, fun _ hb => hb⟩
  · intro A B _ _ R
    constructor
    · intro h
      choose f hf huniq using h
      have hadd : ∀ a1 a2 : A, f (a1 + a2) = f a1 + f a2 := fun a1 a2 =>
        (huniq (a1 + a2) (f a1 + f a2) (R.add_mem (hf a1) (hf a2))).symm
      let fH : A →+ B := AddMonoidHom.mk' f hadd
      refine ⟨fH, ?_, ?_⟩
      · ext ⟨a, b⟩
        constructor
        · intro hab; exact huniq a b hab
        · intro hb; change b = f a at hb; rw [hb]; exact hf a
      · intro g hg
        apply AddMonoidHom.ext; intro a
        have hmem : (a, g a) ∈ R := by rw [hg]; rfl
        exact huniq a (g a) hmem
    · rintro ⟨f, rfl, _⟩ a
      exact ⟨f a, rfl, fun _ hb => hb⟩
  · intro A B C _ _ _
    refine ⟨{ toFun := fun φ =>
                ⟨fun a b => φ a b,
                  fun a => map_zero (φ a),
                  fun b => by dsimp only; rw [map_zero]; rfl,
                  fun a1 a2 b => by dsimp only; rw [map_add]; rfl,
                  fun a b1 b2 => map_add (φ a) b1 b2⟩
              invFun := fun P =>
                { toFun := fun a =>
                    { toFun := fun b => P.1 a b
                      map_zero' := P.2.1 a
                      map_add' := fun b1 b2 => P.2.2.2.2 a b1 b2 }
                  map_zero' := by apply AddMonoidHom.ext; intro b; exact P.2.2.1 b
                  map_add' := fun a1 a2 => by apply AddMonoidHom.ext; intro b; exact P.2.2.2.1 a1 a2 b }
              left_inv := fun φ => by apply AddMonoidHom.ext; intro a; apply AddMonoidHom.ext; intro b; rfl
              right_inv := fun P => rfl }⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by dsimp only at h ⊢; omega)
    · exact ⟨1, -1, by norm_num, Or.inl rfl, Or.inr rfl⟩
    · rintro ⟨f, hf⟩
      have h1 : (1 : ℤ) = f 1 := by
        have : ((1 : ℤ), (1 : ℤ)) ∈ { p : ℤ × ℤ | p.2 = p.1 ∨ p.2 = -p.1 } := Or.inl rfl
        rw [hf] at this; exact this
      have h2 : (-1 : ℤ) = f 1 := by
        have : ((1 : ℤ), (-1 : ℤ)) ∈ { p : ℤ × ℤ | p.2 = p.1 ∨ p.2 = -p.1 } := Or.inr rfl
        rw [hf] at this; exact this
      omega
