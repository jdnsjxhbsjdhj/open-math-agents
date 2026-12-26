import OMAStatements.S_mo_117095
import Mathlib

open OMA.S_mo_117095 in
theorem OMA.solution : type_of% @OMA.S_mo_117095.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X A₁ A₂ _ _ _ a₁ a₂ h₁ h₂
    obtain ⟨g, hg, hgu⟩ := h₁ A₂ a₂
    obtain ⟨h, hh, -⟩ := h₂ A₁ a₁
    have e1 : h.comp g = AddMonoidHom.id A₁ :=
      (h₁ A₁ a₁).unique (by rw [AddMonoidHom.comp_assoc, hg, hh]) (AddMonoidHom.id_comp _)
    have e2 : g.comp h = AddMonoidHom.id A₂ :=
      (h₂ A₂ a₂).unique (by rw [AddMonoidHom.comp_assoc, hh, hg]) (AddMonoidHom.id_comp _)
    refine ⟨AddMonoidHom.toAddEquiv g h e1 e2, ?_, ?_⟩
    · ext x
      exact DFunLike.congr_fun hg x
    · intro e he
      have := hgu _ he
      ext x
      exact DFunLike.congr_fun this x
  · intro X Y A B _ _ _ _ a b ha hb C _ f
    obtain ⟨g, hg, hgu⟩ := ha C (f.comp (AddMonoidHom.inl X Y))
    obtain ⟨h, hh, hhu⟩ := hb C (f.comp (AddMonoidHom.inr X Y))
    refine ⟨g.coprod h, ?_, ?_⟩
    · refine DFunLike.ext _ _ ?_
      rintro ⟨x, y⟩
      have hx : g (a x) = f (x, 0) := DFunLike.congr_fun hg x
      have hy : h (b y) = f (0, y) := DFunLike.congr_fun hh y
      change g (a x) + h (b y) = f (x, y)
      rw [hx, hy, ← map_add]
      simp
    · intro k hk
      have k1 := hgu (k.comp (AddMonoidHom.inl A B)) (by
        ext x
        simpa using DFunLike.congr_fun hk (x, 0))
      have k2 := hhu (k.comp (AddMonoidHom.inr A B)) (by
        ext x
        simpa using DFunLike.congr_fun hk (0, x))
      rw [← k1, ← k2]
      ext x <;> simp
  · intro S E _ _ hS B _ f
    refine ⟨f.comp (AddMonoidHom.inr S E), ?_, ?_⟩
    · refine DFunLike.ext _ _ ?_
      rintro ⟨s, x⟩
      change f (0, x) = f (s, x)
      rw [Subsingleton.elim s 0]
    · intro k hk
      ext x
      simpa using DFunLike.congr_fun hk (0, x)
  · intro S₁ S₂ E _ _ _ _ _
    refine ⟨AddEquiv.refl E, ?_⟩
    ext x <;> simp
  · intro v w
    simp only [latH]; ring
  · intro v w
    simp only [latOdd]; ring
  · intro v
    exact ⟨v 0 * v 1, by simp only [latH]; ring⟩
  · intro h
    have := h (Pi.single 0 1)
    simp [latOdd] at this
  · simp [Matrix.det_fin_two, latH]
  · simp [Matrix.det_fin_two, latOdd]
  · rintro ⟨e, he⟩
    have h := he (e.symm (Pi.single 0 1)) (e.symm (Pi.single 0 1))
    simp [latOdd, latH] at h
    have h2 := mul_comm (e.symm (Pi.single 0 1) 0) (e.symm (Pi.single 0 1) 1)
    omega
