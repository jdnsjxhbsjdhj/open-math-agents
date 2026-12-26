import OMAStatements.S_mo_119218

theorem OMA.solution : type_of% @OMA.S_mo_119218.main := by
  intro G A _ _ _ c hc h1 h2
  have memaug : ∀ ξ : G →₀ ℤ, ξ ∈ OMA.S_mo_119218.aug G ↔
      Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) ξ = 0 := fun ξ => Iff.rfl
  have trans : ∀ (g : G), ∀ ξ ∈ OMA.S_mo_119218.aug G,
      Finsupp.mapDomain (fun h => g * h) ξ ∈ OMA.S_mo_119218.aug G := by
    intro g ξ hξ
    rw [memaug, Finsupp.linearCombination_mapDomain]
    exact hξ
  have constsum : ∀ (a : A), ∀ ξ ∈ OMA.S_mo_119218.aug G,
      Finsupp.linearCombination ℤ (fun _ : G => a) ξ = 0 := by
    intro a ξ hξ
    have e : ∀ η : G →₀ ℤ, Finsupp.linearCombination ℤ (fun _ : G => a) η =
        (Finsupp.linearCombination ℤ (fun _ : G => (1 : ℤ)) η) • a := by
      intro η
      induction η using Finsupp.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add, map_add, hp, hq, add_smul]
      | single g n => simp
    rw [e, (memaug ξ).1 hξ, zero_smul]
  have smulL : ∀ (g : G) (u : G → A) (ξ : G →₀ ℤ),
      g • Finsupp.linearCombination ℤ u ξ = Finsupp.linearCombination ℤ (fun k => g • u k) ξ := by
    intro g u ξ
    induction ξ using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, smul_add, hp, hq]
    | single k n =>
      simp only [Finsupp.linearCombination_single]
      exact smul_comm g n (u k)
  have addL : ∀ (u v : G → A) (ξ : G →₀ ℤ),
      Finsupp.linearCombination ℤ (fun k => u k + v k) ξ =
        Finsupp.linearCombination ℤ u ξ + Finsupp.linearCombination ℤ v ξ := by
    intro u v ξ
    induction ξ using Finsupp.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]; abel
    | single k n => simp [smul_add]
  have subL : ∀ (u v : G → A) (ξ : G →₀ ℤ),
      Finsupp.linearCombination ℤ (fun k => u k - v k) ξ =
        Finsupp.linearCombination ℤ u ξ - Finsupp.linearCombination ℤ v ξ := by
    intro u v ξ
    rw [eq_sub_iff_add_eq, ← addL]
    simp
  refine ⟨trans, ?_, ?_, ?_, ?_⟩
  · intro p hp
    constructor
    · have e1 : c 1 = fun _ => 0 := funext h2
      have e2 : (fun h : G => 1 * h) = id := funext one_mul
      unfold OMA.S_mo_119218.act
      rw [e1, e2, Finsupp.mapDomain_id, constsum 0 _ hp, one_smul, add_zero]
    · intro g h
      unfold OMA.S_mo_119218.act
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [Finsupp.linearCombination_mapDomain, smul_add, smulL, add_assoc, ← addL, mul_smul]
        congr 1
        have e : ((fun k => g • c h k) + fun k => c g (h * k)) =
            fun k => c (g * h) k + c g h := by
          funext k
          have := hc g h k
          rw [← sub_eq_zero]
          rw [← this]
          simp only [Pi.add_apply]
          abel
        have e' : (fun k => g • c h k + (c g ∘ fun x => h * x) k) =
            fun k => c (g * h) k + c g h := e
        rw [e', addL, constsum _ _ hp, add_zero]
      · dsimp only
        rw [← Finsupp.mapDomain_comp]
        congr 1
        funext k
        exact mul_assoc g h k
  · intro g p q
    unfold OMA.S_mo_119218.act
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, smul_add, map_add]
      abel
    · simp only [Prod.snd_add, Finsupp.mapDomain_add]
  · rintro ⟨φ, hφ⟩
    let ξ : G → (G →₀ ℤ) := fun h => Finsupp.single h 1 - Finsupp.single 1 1
    have hξ : ∀ h, ξ h ∈ OMA.S_mo_119218.aug G := by
      intro h
      rw [memaug]
      simp [ξ]
    refine ⟨fun h => -φ (ξ h), by simp [ξ], fun g h => ?_⟩
    have e := congrArg Prod.fst (hφ g (ξ h) (hξ h))
    have m : Finsupp.mapDomain (fun k => g * k) (ξ h) = ξ (g * h) - ξ g := by
      have : Finsupp.mapDomain (fun k => g * k) (ξ h) =
          Finsupp.single (g * h) 1 - Finsupp.single g 1 := by
        rw [show ξ h = Finsupp.single h 1 - Finsupp.single 1 1 from rfl, sub_eq_add_neg,
          Finsupp.mapDomain_add, ← Finsupp.single_neg, Finsupp.mapDomain_single,
          Finsupp.mapDomain_single, mul_one, Finsupp.single_neg, ← sub_eq_add_neg]
      rw [this]
      simp only [ξ]
      abel
    have t : Finsupp.linearCombination ℤ (c g) (ξ h) = c g h := by
      simp [ξ, h1]
    unfold OMA.S_mo_119218.act at e
    dsimp only at e
    rw [t, m] at e
    rw [eq_sub_of_add_eq' e, map_sub, smul_neg]
    simp only [sub_neg_eq_add, neg_neg]
    abel
  · rintro ⟨f, _, hf⟩
    refine ⟨-(Finsupp.linearCombination ℤ f).toAddMonoidHom, fun g ξ hξ => ?_⟩
    unfold OMA.S_mo_119218.act
    refine Prod.ext ?_ rfl
    have e : c g = fun h => g • f h - f (g * h) + f g := funext (hf g)
    change g • (-(Finsupp.linearCombination ℤ f ξ)) + Finsupp.linearCombination ℤ (c g) ξ =
      -(Finsupp.linearCombination ℤ f (Finsupp.mapDomain (fun h => g * h) ξ))
    rw [e, addL, subL, constsum _ _ hξ, add_zero, Finsupp.linearCombination_mapDomain,
      smul_neg, smulL]
    have : (f ∘ fun h => g * h) = fun k => f (g * k) := rfl
    rw [this]
    abel
