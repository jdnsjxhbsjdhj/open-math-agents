import OMAReductions.R_Erdos743_erdos_743_R1_H2_R2_H2_R1

-- Step Erdos743.erdos_743.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos743.erdos_743.R1.H2.R2.H2.R1
-- Credit: @Furanmai
-- Relabelling argument suggested by @kumagi in reduction #371723.
-- Lean proof by Codex (gpt-6.3-astra).
-- H1 := ∀ (n : ℕ) (T : (k : ℕ) → SimpleGraph (Fin k)),     IsPacking n (Set.Icc 2 n) T →     ∀ (c : Fin (n+1)) (s : Set.Icc 2 n) (g h : Fin s → Fin (n+1)),     Function.Injective g → Function.Injective h → (∀ x,g x≠c) →     (∀ e∈(T (n+1)).edgeSet,c∉e→e∈((T s).map g).edgeSet) →     (∀ e∈((T s).map h).edgeSet,c∈e) →     Disjoint ((T s).map h).edgeSet (T (n+1)).edgeSet →     ∃ f : (k : Set.Icc 2 n) → Fin k → Fin (n + 1),       (∀ k, Function.Injective (f k)) ∧       (∀ k l : Set.Icc 2 n, k.val < l.val →         Disjoint ((T k).map (f k)).edgeSet ((T l).map (f l)).edgeSet) ∧       ∀ k : Set.Icc 2 n, Disjoint ((T k).map (f k)).edgeSet (T (n + 1)).edgeSet

theorem OMA.solution : OMA.R_Erdos743_erdos_743_R1_H2_R2_H2_R1.H1 := by
  classical
  intro n T hp c s g h gi hi gc cover touch avoid
  obtain ⟨f, inj, pack⟩ := hp
  -- Align the selected copy with g, within the complement of c.
  let e := finSuccAboveEquiv c
  let b : Fin s → {x : Fin (n + 1) // x ≠ c} := fun i => ⟨g i, gc i⟩
  have bi : Function.Injective b := fun _ _ eq => gi (congrArg Subtype.val eq)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (f s) (e.symm ∘ b) (inj s)
    (e.symm.injective.comp bi)
  let J : Fin n ↪ Fin (n + 1) := ⟨fun i => (e (σ i)).val,
    Subtype.val_injective.comp (e.injective.comp σ.injective)⟩
  let F : (k : Set.Icc 2 n) → Fin k → Fin (n + 1) := fun k => J ∘ f k
  have align : F s = g := by
    funext i
    change (e (σ (f s i))).val = g i
    rw [hσ]
    exact congrArg Subtype.val (e.apply_symm_apply (b i))
  have edges (k : Set.Icc 2 n) :
      ((T k).map (F k)).edgeSet = J.sym2Map '' ((T k).map (f k)).edgeSet := by
    dsimp only [F]
    rw [← SimpleGraph.map_map, SimpleGraph.edgeSet_map J]
  have off (k : Set.Icc 2 n) (z) (hz : z ∈ ((T k).map (F k)).edgeSet) : c ∉ z := by
    rw [edges] at hz
    obtain ⟨u, _, rfl⟩ := hz
    change c ∉ Sym2.map J u
    rw [Sym2.mem_map]
    rintro ⟨i, _, hc⟩
    exact (e (σ i)).property hc
  have old (k l : Set.Icc 2 n) (ne : k ≠ l) :
      Disjoint ((T k).map (F k)).edgeSet ((T l).map (F l)).edgeSet := by
    rw [edges, edges]
    apply Set.disjoint_image_of_injective J.sym2Map.injective
    rcases lt_or_gt_of_ne (show k.val ≠ l.val from fun eq => ne (Subtype.ext eq)) with lt | gt
    · exact pack k l lt
    · exact (pack l k gt).symm
  have star (k : Set.Icc 2 n) :
      Disjoint ((T s).map h).edgeSet ((T k).map (F k)).edgeSet :=
    Set.disjoint_left.mpr fun {z} hs hk => off k z hk (touch z hs)
  -- Only the selected index moves. Every other copy still avoids c.
  refine ⟨Function.update F s h, ?_, ?_, ?_⟩
  · intro k
    by_cases eq : k = s
    · subst k
      rw [Function.update_self]
      exact hi
    · rw [Function.update_of_ne eq]
      exact J.injective.comp (inj k)
  · intro k l hkl
    have ne : k ≠ l := fun eq => (ne_of_lt hkl) (congrArg Subtype.val eq)
    by_cases ks : k = s
    · subst k
      rw [Function.update_self, Function.update_of_ne ne.symm]
      exact star l
    rw [Function.update_of_ne ks]
    by_cases ls : l = s
    · subst l
      rw [Function.update_self]
      exact (star k).symm
    rw [Function.update_of_ne ls]
    exact old k l ne
  · intro k
    by_cases eq : k = s
    · subst k
      rw [Function.update_self]
      exact avoid
    rw [Function.update_of_ne eq]
    have dis := old k s eq
    rw [align] at dis
    exact Set.disjoint_left.mpr fun {z} hk hz =>
      Set.disjoint_left.mp dis hk (cover z hz (off k z hk))

