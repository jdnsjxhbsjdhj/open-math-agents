import OMAStatements.S_mo_355653

open OMA.S_mo_355653

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355653.main) := by
  intro h
  let H := Multiplicative ℤ
  letI : Group H := inferInstanceAs (Group (Multiplicative ℤ))
  letI : TopologicalSpace H := ⊥
  letI : DiscreteTopology H := ⟨rfl⟩
  letI : TopologicalSpace (Option H) := ⊥
  letI : DiscreteTopology (Option H) := ⟨rfl⟩
  letI : TopologicalSpace Unit := ⊥
  letI : DiscreteTopology Unit := ⟨rfl⟩
  let p : H → Unit := fun _ => ()
  let r : Option H → H := fun x => x.getD 1
  have hp : Principal (G := H) p := by
    refine ⟨continuous_const, ⟨continuous_of_discreteTopology⟩, fun _ _ => rfl, fun _ =>
      ⟨Set.univ, isOpen_univ, ⟨⟩, fun _ => 1, continuous_const, fun _ => Subsingleton.elim _ _⟩,
      fun z => z.val.1 * z.val.2⁻¹, continuous_of_discreteTopology, fun z g => ?_⟩
    change g * z.val.2 = z.val.1 ↔ z.val.1 * z.val.2⁻¹ = g
    exact eq_mul_inv_iff_mul_eq.symm.trans eq_comm
  have hr : NormalCover r := by
    refine ⟨IsCoveringMap.of_discreteTopology r, fun g => ⟨some g, rfl⟩, ?_⟩
    intro x y hxy
    letI : DecidableEq (Option H) := Classical.decEq _
    refine ⟨(Equiv.swap x y).toHomeomorphOfDiscrete, ?_, ?_⟩
    · intro z
      change r (Equiv.swap x y z) = r z
      rw [Equiv.swap_apply_def]
      split_ifs with hx hy
      · simpa [hx] using hxy.symm
      · simpa [hy] using hxy
      · rfl
    · exact Equiv.swap_apply_left x y
  obtain ⟨G', B', gG, tG, tgG, tB, act, p', qG, qB,
    hp', hqG, hqB, hb, ha⟩ := h H H Unit (Option H) p r hp hr
  letI : Group G' := gG
  letI : MulAction G' (Option H) := act
  let k : H := Multiplicative.ofAdd (1 : ℤ)
  have hk : k ≠ 1 := by decide
  obtain ⟨g, hg⟩ := hqG.2.1 k
  have unique : ∀ x : Option H, r x = k → x = some k := by
    rintro (_ | a) hx
    exacts [(hk hx.symm).elim, congrArg some hx]
  have h₀ (x : Option H) (hx : r x = 1) : r (g • x) = k := by
    rw [ha, hg, hx]
    exact mul_one k
  cases smul_left_cancel g ((unique _ (h₀ none rfl)).trans (unique _ (h₀ (some 1) rfl)).symm)
