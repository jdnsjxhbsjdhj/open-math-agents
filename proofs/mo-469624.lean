import OMAStatements.S_mo_469624

open OMA.S_mo_469624

theorem OMA.solution : type_of% @OMA.S_mo_469624.main := by
  classical
  intro E _ _ _ _ _ _ _ G _ _ ρ x y hne
  letI : Fintype G := Fintype.ofFinite G
  have hsep : ∀ k : G, ∃ l : E →L[ℝ] ℝ, l (ρ k y) ≠ l x := fun k => by
    obtain ⟨l, hl⟩ := geometric_hahn_banach_point_point (hne k)
    exact ⟨l, ne_of_lt hl⟩
  let l : G → (E →L[ℝ] ℝ) := fun k => (hsep k).choose
  have hl : ∀ k : G, l k (ρ k y) ≠ l k x := fun k => (hsep k).choose_spec
  let L : E →L[ℝ] ((G × G) → ℝ) := ContinuousLinearMap.pi fun p => (l p.1).comp (ρ p.2)
  let φ : ((G × G) → ℝ) → ℝ := fun v =>
    ∏ k : G, ∑ p : G × G, (v p - L y (p.1, p.2 * k)) ^ 2
  refine ⟨G × G, inferInstance, L, φ, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · intro g z
    dsimp only [φ]
    refine Fintype.prod_equiv (Equiv.mulLeft g⁻¹) _ _ fun k => ?_
    refine Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl G) (Equiv.mulRight g)) _ _ fun p => ?_
    congr 2
    · change (l p.1) (ρ p.2 (ρ g z)) = (l p.1) (ρ (p.2 * g) z)
      rw [map_mul]; rfl
    · change L y (p.1, p.2 * k) = L y (p.1, p.2 * g * (g⁻¹ * k))
      rw [show p.2 * g * (g⁻¹ * k) = p.2 * k by group]
  · intro z
    exact Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · refine Finset.prod_eq_zero (Finset.mem_univ (1 : G)) ?_
    simp
  · refine Finset.prod_pos fun k _ => ?_
    have hmem : (k, (1 : G)) ∈ (Finset.univ : Finset (G × G)) := Finset.mem_univ _
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun p _ => sq_nonneg _) hmem)
    have hne_val : L x (k, 1) - L y (k, 1 * k) ≠ 0 := by
      rw [one_mul]
      change l k (ρ 1 x) - l k (ρ k y) ≠ 0
      rw [map_one]
      exact sub_ne_zero.mpr (hl k).symm
    exact sq_pos_of_ne_zero hne_val
