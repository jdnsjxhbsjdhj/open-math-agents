import OMAStatements.S_mo_166016

theorem OMA.solution : type_of% @OMA.S_mo_166016.main := by
  intro G V _ _ X hX S hS v
  constructor
  · intro hc
    exact ⟨fun u => ⟨1, hc.preconnected _ _⟩, fun s _ => hc.preconnected _ _⟩
  · rintro ⟨horb, hgen⟩
    have hact : ∀ (g : G) (a b : V), X.Reachable a b → X.Reachable (g • a) (g • b) := by
      intro g a b hab
      let f : X →g X := ⟨fun z => g • z, fun {p q} h => hX g p q h⟩
      exact hab.map f
    let H : Subgroup G :=
      { carrier := {g | X.Reachable v (g • v)}
        one_mem' := by
          show X.Reachable v ((1 : G) • v)
          rw [one_smul]
        mul_mem' := by
          intro a b ha hb
          show X.Reachable v ((a * b) • v)
          rw [mul_smul]
          exact SimpleGraph.Reachable.trans ha (hact a _ _ hb)
        inv_mem' := by
          intro a ha
          show X.Reachable v (a⁻¹ • v)
          have h1 := hact a⁻¹ _ _ ha
          rw [inv_smul_smul] at h1
          exact h1.symm }
    have hH : ∀ g : G, X.Reachable v (g • v) := by
      intro g
      have hle : Subgroup.closure S ≤ H := (Subgroup.closure_le H).2 (fun s hs => hgen s hs)
      rw [hS] at hle
      exact hle (Subgroup.mem_top g)
    have hall : ∀ u : V, X.Reachable v u := by
      intro u
      obtain ⟨g, hg⟩ := horb u
      have h1 := hact g⁻¹ _ _ hg
      rw [inv_smul_smul] at h1
      exact (hH g⁻¹).trans h1
    have : Nonempty V := ⟨v⟩
    exact ⟨fun a b => (hall a).symm.trans (hall b)⟩
