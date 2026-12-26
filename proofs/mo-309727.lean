import OMAStatements.S_mo_309727

open OMA.S_mo_309727

theorem OMA.solution : type_of% @OMA.S_mo_309727.main := by
  intro C _ m d R tr ev sep trace bound
  have b (c : C) (i : Fin m) : |tr c i| ≤ (d : ℤ) * R := by
    have h : ‖(tr c i : ℂ)‖ ≤ (d : ℝ) * R := by
      rw [trace]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (fun j _ => bound c i j)).trans (by simp))
    rw [Complex.norm_intCast] at h
    exact_mod_cast h
  let code : C → Fin m → Fin (2 * d * R + 1) := fun c i =>
    ⟨(tr c i + (d : ℤ) * R).toNat, by
      have h := abs_le.mp (b c i)
      push_cast
      rw [mul_assoc]
      omega⟩
  have inj : Function.Injective code := by
    intro c c' h
    apply sep
    funext i
    have eq := congrArg Fin.val (congrFun h i)
    simp only [code] at eq
    have h₁ := abs_le.mp (b c i)
    have h₂ := abs_le.mp (b c' i)
    omega
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective code inj
