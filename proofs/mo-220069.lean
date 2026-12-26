import OMAStatements.S_mo_220069

open OMA.S_mo_220069

open scoped Pointwise

private theorem cosets {G : Type} [Group G] (J : Subgroup G)
    (hj : prof (J : Set G) = J) (T : Finset G) (x : G)
    (hx : x ∈ prof {y | ∃ t ∈ T, t⁻¹ * y ∈ J}) :
    ∃ t ∈ T, t⁻¹ * x ∈ J := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨y, ⟨t, ht, _⟩, _⟩ := hx (Equiv.Perm Unit) 1
    simp at ht
  | @insert a s ha ih =>
    by_cases h : a⁻¹ * x ∈ prof (J : Set G)
    · rw [hj] at h
      exact ⟨a, Finset.mem_insert_self _ _, h⟩
    unfold prof at h
    simp only [Set.mem_ofPred_eq] at h
    push Not at h
    obtain ⟨F, gF, fF, f, hf⟩ := h
    suffices x ∈ prof {y | ∃ t ∈ s, t⁻¹ * y ∈ J} by
      obtain ⟨t, ht, he⟩ := ih this
      exact ⟨t, Finset.mem_insert_of_mem ht, he⟩
    intro B _ _ b
    obtain ⟨y, ⟨t, ht, hy⟩, e⟩ := hx (F × B) (f.prod b)
    rcases Finset.mem_insert.mp ht with rfl | ht
    · have ef : f y = f x := congrArg Prod.fst e
      exact (hf _ hy (by rw [map_mul, map_mul, ef])).elim
    exact ⟨y, ⟨t, ht, hy⟩, congrArg Prod.snd e⟩

theorem OMA.solution : type_of% @OMA.S_mo_220069.main := by
  intro G _ sep H K L hk hl hn T ht
  have eq : (H : Set G) * (K : Set G) = {x | ∃ t ∈ T, t⁻¹ * x ∈ L ⊔ K} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← SetLike.mem_coe, L.coe_mul_of_left_le_normalizer_right K hn]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨t, hT, hL⟩ := (ht y).mp hy
      exact ⟨t, hT, _, hL, z, hz, mul_assoc _ _ _⟩
    · rintro ⟨t, hT, l, hl', z, hz, e⟩
      refine ⟨t*l, (ht _).mpr ⟨t,hT, by simpa using hl'⟩, z,hz, ?_⟩
      change t * l * z = x
      change l * z = t⁻¹ * x at e
      rw [mul_assoc, e, mul_inv_cancel_left]
  rw [eq]
  exact Set.Subset.antisymm (fun x hx => cosets _ (sep _ (hl.sup hk)) T x hx)
    (fun x hx _ _ _ _ => ⟨x, hx, rfl⟩)
