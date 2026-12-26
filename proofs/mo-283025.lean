import OMAStatements.S_mo_283025
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_283025.main := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨inferInstanceAs (Nontrivial (ℕ →₀ ℤ)), ⟨AddEquiv.refl _⟩, ?_, ?_⟩
    · refine ⟨(2 : ℕ) • AddMonoidHom.id (ℕ →₀ ℤ), ?_, ?_⟩
      · intro f g h
        ext n
        have h2 := DFunLike.congr_fun h n
        simp at h2
        omega
      · intro h
        obtain ⟨f, hf⟩ := h (Finsupp.single 0 1)
        have h2 := DFunLike.congr_fun hf 0
        simp at h2
        omega
    · refine ⟨Finsupp.comapDomain.addMonoidHom Nat.succ_injective, ?_, ?_⟩
      · intro g
        exact ⟨Finsupp.mapDomain Nat.succ g,
          Finsupp.comapDomain_mapDomain Nat.succ Nat.succ_injective g⟩
      · intro h
        have h1 : (Finsupp.single 0 1 : ℕ →₀ ℤ) = 0 := by
          apply h
          ext n
          simp [Finsupp.comapDomain.addMonoidHom]
        have h2 := DFunLike.congr_fun h1 0
        simp at h2
  · refine ⟨(2 : ℕ) • AddMonoidHom.id ℤ, ?_, ?_⟩
    · intro a b h
      simp at h
      omega
    · intro h
      obtain ⟨a, ha⟩ := h 1
      simp at ha
      omega
  · intro A B _ _ _ e μ hμ
    refine ⟨?_, hμ⟩
    have hs : Function.Surjective ((e.symm.toAddMonoidHom.comp μ).toIntLinearMap) :=
      e.symm.surjective.comp hμ
    have hi := IsNoetherian.injective_of_surjective_endomorphism _ hs
    intro a b h
    apply hi
    exact congrArg e.symm h
