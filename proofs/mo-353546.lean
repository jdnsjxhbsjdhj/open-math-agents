import OMAStatements.S_mo_353546

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_353546.main := by
  intro G _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨μ, a, b, h⟩ x y
    have key : ∀ g k : G, (a * g * a⁻¹) * (b * k * b⁻¹) = (b * k * b⁻¹) * (a * g * a⁻¹) := by
      intro g k
      let s : SingleObj G × SingleObj G := (SingleObj.star G, SingleObj.star G)
      let l : G → (s ⟶ s) := fun g => (g, 1)
      let r : G → (s ⟶ s) := fun k => (1, k)
      have e : l g ≫ r k = r k ≫ l g := by
        refine Prod.ext ?_ ?_
        · change (1 : G) * g = g * 1
          simp
        · change k * (1 : G) = 1 * k
          simp
      have e' := congrArg (fun f => μ.map f) e
      simp only [Functor.map_comp] at e'
      have h1 : μ.map (l g) = (a * g * a⁻¹ : G) := (h g).1
      have h2 : μ.map (r k) = (b * k * b⁻¹ : G) := (h k).2
      rw [h1, h2] at e'
      change (b * k * b⁻¹) * (a * g * a⁻¹) = (a * g * a⁻¹) * (b * k * b⁻¹) at e'
      exact e'.symm
    have := key (a⁻¹ * x * a) (b⁻¹ * y * b)
    simpa [mul_assoc] using this
  · intro hc
    refine ⟨{ obj := fun _ => SingleObj.star G
              map := fun f => ((f.1 : G) * (f.2 : G) : G)
              map_id := fun _ => ?_
              map_comp := fun f g => ?_ }, 1, 1, fun g => ⟨?_, ?_⟩⟩
    · change (1 : G) * 1 = (1 : G)
      simp
    · letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hc }
      change ((g.1 : G) * (f.1 : G)) * ((g.2 : G) * (f.2 : G)) = ((g.1 : G) * (g.2 : G)) * ((f.1 : G) * (f.2 : G))
      exact mul_mul_mul_comm _ _ _ _
    · change g * 1 = 1 * g * 1⁻¹
      simp
    · change 1 * g = 1 * g * 1⁻¹
      simp
  · refine ⟨Discrete.functor (fun g : G => Discrete.functor (fun h : G => Discrete.mk (g * h))) |> fun F => Functor.uncurry.obj F, fun g h => rfl⟩
