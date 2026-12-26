import OMAStatements.S_mo_136823

open OMA.S_mo_136823
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_136823.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K L _ _ _ x hx _
    exact (show IsIntegral K x from hx).inv
  · intro F _ n
    have hsurj (i : Fin n) : Function.Surjective (Pi.evalRingHom (fun _ : Fin n => F) i) :=
      fun x => ⟨fun _ => x, rfl⟩
    have hmax (i : Fin n) : (compIdeal F n i).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective _ (hsurj i)
    have hmem (i : Fin n) (f : Fin n → F) : f ∈ compIdeal F n i ↔ f i = 0 := Iff.rfl
    have hdistinct (i j : Fin n) (h : compIdeal F n i = compIdeal F n j) : i = j := by
      by_contra hij
      have he := (hmem j (Pi.single i (1 : F))).2 (Pi.single_eq_of_ne (Ne.symm hij) _)
      rw [← h] at he
      exact (one_ne_zero : (1 : F) ≠ 0) (by simpa using (hmem i _).1 he)
    have hsum : (∑ i : Fin n, Pi.single i (1 : F)) = 1 := by
      classical
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    refine ⟨fun i => ⟨hmax i, ⟨RingHom.quotientKerEquivOfSurjective (hsurj i)⟩⟩,
      hdistinct, ?_, hsum⟩
    intro P hp
    have hex : ∃ i : Fin n, Pi.single i (1 : F) ∉ P := by
      by_contra! hall
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P
        (hsum ▸ P.sum_mem (fun i _ => hall i)) isUnit_one)
    obtain ⟨i, hi⟩ := hex
    have hle : compIdeal F n i ≤ P := by
      intro f hf
      have hz : f * Pi.single i (1 : F) = 0 := by
        funext j
        by_cases h : j = i
        · subst j
          simp [(hmem i f).1 hf]
        · simp [Pi.single_eq_of_ne h]
      exact (hp.mem_or_mem (hz ▸ P.zero_mem)).resolve_right hi
    have heq : P = compIdeal F n i := ((hmax i).eq_of_le hp.ne_top hle).symm
    exact ⟨i, heq, fun j hj => hdistinct j i (hj.symm.trans heq)⟩
  · apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_add_C]
      decide
    · intro x
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      fin_cases x <;> decide
