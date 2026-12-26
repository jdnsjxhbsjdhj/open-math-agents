import OMAStatements.S_mo_155179

-- Credit: @bigdegenenergy

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  refine fun A _ _ e => ⟨fun ⟨m, h, h₁, h₂, u₁, u₂⟩ => ⟨Set.range fun a => AddMonoidHom.mk' (m a) (h₂ a), fun a => ⟨_, ⟨a, rfl⟩, u₂ a⟩, fun b => ⟨.mk' (m · b) fun a c => h₁ a c b, u₁ b, by
    rintro f ⟨a, rfl⟩ x
    exact (h a x b).symm⟩⟩, fun ⟨S, hS, hC⟩ => ?_⟩
  choose F hF hFe using hS
  choose G hGe hG using hC
  have k a b : F a b = G b a := by
    have := hG b _ (hF a) e
    rwa [hFe, hGe] at this
  exact ⟨(F · ·), fun a b c => by simpa [k] using (hG c _ (hF a) b).symm, fun a b c => by simp [k], fun a => map_add _, fun a => (k e a).trans (hGe a), hFe⟩
