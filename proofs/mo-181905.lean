import OMAStatements.S_mo_181905

open OMA.S_mo_181905

theorem OMA.solution : type_of% @OMA.S_mo_181905.main := by
  classical
  have sums (F : Type) [Field F] [Fintype F] [DecidableEq F]
      (ψ : AddChar F ℂ) (hn : ∃ a : F, ψ a ≠ 1) :
      (∑ x : F, ψ x = 0) ∧ (∑ x : Fˣ, ψ (x : F) = -1) ∧
        (∀ n : ℕ, (∑ x : Fin n → Fˣ, ψ (∑ i : Fin n, (x i : F))) =
          (-1 : ℂ) ^ n) := by
    obtain ⟨a, ha⟩ := hn
    have ht : (∑ x : F, ψ (x + a)) = ∑ x : F, ψ x :=
      Equiv.sum_comp (Equiv.addRight a) ψ
    have hz : (∑ x : F, ψ x) = 0 := by
      simp only [AddChar.map_add_eq_mul, ← Finset.sum_mul] at ht
      exact (mul_eq_zero.mp (show (∑ x : F, ψ x) * (ψ a - 1) = 0 by
        rw [mul_sub, mul_one, ht, sub_self])).resolve_right (sub_ne_zero.mpr ha)
    have hu : (∑ x : Fˣ, ψ (x : F)) = -1 := by
      have he : (∑ x : Fˣ, ψ (x : F)) = ∑ x ∈ (Finset.univ.erase (0 : F)), ψ x := by
        refine Finset.sum_bij (fun x _ => (x : F)) ?_ ?_ ?_ ?_
        · intro x hx
          simp [Units.ne_zero]
        · intro x hx y hy h
          exact Units.ext h
        · intro x hx
          have hx' : x ≠ 0 := (Finset.mem_erase.mp hx).1
          exact ⟨Units.mk0 x hx', Finset.mem_univ _, rfl⟩
        · intros
          rfl
      have h := Finset.sum_erase_add Finset.univ ψ (Finset.mem_univ (0 : F))
      rw [hz, AddChar.map_zero_eq_one, ← he] at h
      exact eq_neg_of_add_eq_zero_left h
    refine ⟨hz, hu, ?_⟩
    intro n
    have mapSum (s : Finset (Fin n)) (f : Fin n → F) :
        ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
      induction s using Finset.induction_on with
      | empty => simp [AddChar.map_zero_eq_one]
      | insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
    simp_rw [mapSum]
    rw [← hu]
    symm
    simpa using (Finset.sum_pow' Finset.univ (fun x : Fˣ => ψ (x : F)) n)
  refine ⟨sums, ?_, ?_⟩
  · intro F T _ _ _ _ _ n p ψ hn
    unfold kloostermanFiber
    rw [Finset.sum_fiberwise]
    exact (sums F ψ hn).2.2 n
  · intro H n h i hi
    apply h
    intro he
    exact hi (by omega)
