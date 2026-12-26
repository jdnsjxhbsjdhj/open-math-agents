import OMAStatements.S_mo_333123

/-!
Source: https://mathoverflow.net/questions/333123
Credit: @Kay0k1

Diagram chase behind independence of the image of K'(model) -> K(generic fibre): for two models A1, A2 dominated by a third A3 with push-forwards p_i compatible with restriction to the generic fibre (j_i o p_i = j_3), the image from A3 lies in both images; if moreover each p_i has a section s_i (a pull-back with p_i o s_i = id, which is what regularity supplies via the projection formula), all three images coincide. Scope: abstract linear algebra of the argument; K-theory, the existence of pull-backs and the projection formula are hypotheses, not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333123.main := by
  intro R A1 A2 A3 B _ _ _ _ _ _ _ _ _ j1 j2 j3 p1 p2 h1 h2
  have e1 : ∀ x, j1 (p1 x) = j3 x := fun x => LinearMap.congr_fun h1 x
  have e2 : ∀ x, j2 (p2 x) = j3 x := fun x => LinearMap.congr_fun h2 x
  refine ⟨?_, ?_⟩
  · rintro b ⟨x, rfl⟩
    exact Submodule.mem_inf.mpr ⟨⟨p1 x, e1 x⟩, ⟨p2 x, e2 x⟩⟩
  · intro s1 s2 hs1 hs2
    have f1 : ∀ a, p1 (s1 a) = a := fun a => LinearMap.congr_fun hs1 a
    have f2 : ∀ a, p2 (s2 a) = a := fun a => LinearMap.congr_fun hs2 a
    refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
    · rintro b ⟨a, rfl⟩
      exact ⟨s1 a, by rw [← e1, f1]⟩
    · rintro b ⟨x, rfl⟩
      exact ⟨p1 x, e1 x⟩
    · rintro b ⟨a, rfl⟩
      exact ⟨s2 a, by rw [← e2, f2]⟩
    · rintro b ⟨x, rfl⟩
      exact ⟨p2 x, e2 x⟩
