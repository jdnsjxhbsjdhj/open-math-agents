import OMAStatements.S_mo_120916

theorem OMA.solution : type_of% @OMA.S_mo_120916.main := by
  have h : ∀ r, 3 ≤ r → 2 * r < 2 ^ r := Nat.le_induction (by decide) fun k hk ih => by rw [pow_succ]; omega
  have h1 : ∀ r : ℕ, 2 * r ≤ 2 ^ r ∧ (2 * r = 2 ^ r ↔ r = 1 ∨ r = 2) := fun r =>
    (lt_or_ge r 3).elim (fun _ => by interval_cases r <;> decide) fun k => by have := h r k; omega
  refine ⟨h1, fun n r s B hn hle havg => ?_, fun r T _ S _ ⟨ι, hι⟩ => ?_,
    fun K V _ _ _ _ _ _ _ _ => Dvd.intro _ (Module.finrank_mul_finrank ℚ K V), by norm_num, by norm_num⟩
  · have : (0:ℝ) < n := by exact_mod_cast hn
    rw [div_le_iff₀ this] at havg ⊢
    have : ∑ i, (2 * r i : ℝ) ≤ ∑ i, (s i : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast (h1 (r i)).1.trans (hle i)
    rw [← Finset.mul_sum] at this
    linarith
  · have := Fintype.card_le_of_injective (ι ∘ fun x : Fin r → Fin 2 => QuotientAddGroup.mk (fun i => ((x i : ℕ) : ℤ), (0 : T))) (hι.comp fun x y h => by
      obtain ⟨⟨w, t⟩, hw⟩ := QuotientAddGroup.eq.1 h
      ext i
      have := congrFun (congrArg Prod.fst hw) i
      simp at this
      omega)
    simpa using this
