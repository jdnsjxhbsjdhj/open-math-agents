import OMAStatements.S_mo_402194

open OMA.S_mo_402194

theorem OMA.solution : type_of% @OMA.S_mo_402194.main := by
  intro k G H _ _ _ _ _ t u
  classical
  have move {I J : Type} (e : (I →₀ k) ≃ₗ[k] (J →₀ k)) (i : I) : Nonempty J := by
    by_contra h
    have hz : e (Finsupp.single i 1) = e 0 := by
      ext j
      exact (h ⟨j⟩).elim
    have he := DFunLike.congr_fun (e.injective hz) i
    simp at he
  have selfClass (P : Type) [Group P] : Nonempty (Classes P P) :=
    ⟨Quot.mk _ ⟨MonoidHom.id P, fun _ _ h => h⟩⟩
  have rep {P Q : Type} [Group P] [Group Q] (x : Classes P Q) : Nonempty (Emb P Q) := by
    induction x using Quot.inductionOn with
    | _ v => exact ⟨v⟩
  obtain ⟨⟨g,hg⟩⟩ := rep (move t.some (selfClass G).some).some
  obtain ⟨⟨h,hh⟩⟩ := rep (move u.some.symm (selfClass H).some).some
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective (hh.comp hg) (h y)
    exact ⟨x,hh hx⟩
  exact ⟨MulEquiv.ofBijective g ⟨hg,hs⟩⟩
