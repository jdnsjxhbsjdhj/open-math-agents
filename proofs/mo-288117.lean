import OMAStatements.S_mo_288117

lemma sub_of_index {G : Type} [Group G] (H : Subgroup G) (f : H →* Multiplicative ℤ)
    (hf : Function.Surjective f) (m : ℕ) :
    ∃ K : Subgroup G, K ≤ H ∧ K.relIndex H = m := by
  set S : Subgroup (Multiplicative ℤ) := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (m : ℤ))
  refine ⟨(S.comap f).map H.subtype, Subgroup.map_subtype_le _, ?_⟩
  rw [Subgroup.relIndex, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective,
    Subgroup.index_comap_of_surjective S hf]
  show (AddSubgroup.zmultiples (m : ℤ)).index = m
  rw [Int.index_zmultiples, Int.natAbs_natCast]

theorem OMA.solution : type_of% @OMA.S_mo_288117.main := by
  intro G _ H1 H2 g1 g2 h1 h2 ⟨f1, hf1⟩ ⟨f2, hf2⟩ hnc k hk
  obtain ⟨K1, hK1, i1⟩ := sub_of_index H1 f1 hf1 (k * (g2 - 1))
  obtain ⟨K2, hK2, i2⟩ := sub_of_index H2 f2 hf2 (k * (g1 - 1))
  have hg1 : 1 ≤ g1 - 1 := by omega
  have hg2 : 1 ≤ g2 - 1 := by omega
  refine ⟨K1, K2, hK1, hK2, i1, i2, by rw [i1]; ring, by rw [i2], ?_, ?_⟩
  · have := Nat.mul_le_mul (Nat.mul_le_mul (le_refl k) hg1) hg2
    omega
  · intro γ heq
    apply hnc γ
    have c1 : Subgroup.Commensurable K1 H1 := by
      refine ⟨?_, ?_⟩
      · rw [i1]; exact (Nat.mul_pos hk hg2).ne'
      · rw [Subgroup.relIndex_eq_one.2 hK1]; exact one_ne_zero
    have c2 : Subgroup.Commensurable (K2.map (MulAut.conj γ).toMonoidHom)
        (H2.map (MulAut.conj γ).toMonoidHom) := by
      have inj : Function.Injective (MulAut.conj γ).toMonoidHom := (MulAut.conj γ).injective
      refine ⟨?_, ?_⟩
      · rw [Subgroup.relIndex_map_map_of_injective _ _ inj, i2]
        exact (Nat.mul_pos hk hg1).ne'
      · rw [Subgroup.relIndex_map_map_of_injective _ _ inj, Subgroup.relIndex_eq_one.2 hK2]
        exact one_ne_zero
    rw [heq] at c2
    exact c1.symm.trans c2
