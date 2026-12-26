import OMAStatements.S_mo_397104
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397104.main := by
  intro K _ n hn V _ _ _ d hinj hsurj hexact
  have htele : ∀ k : Fin n,
      (Module.finrank K (V k.castSucc) : ℤ) =
        (Module.finrank K (LinearMap.ker (d k)) : ℤ) +
        (Module.finrank K (LinearMap.range (d k)) : ℤ) := fun k ↦ by
    have h := LinearMap.finrank_range_add_finrank_ker (d k)
    omega
  have hsum_zero : (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * (Module.finrank K (V i) : ℤ)) = 0 := by
    let r : ℕ → ℤ := fun j ↦
      if hj : j < n then (Module.finrank K (LinearMap.range (d ⟨j, hj⟩)) : ℤ) else 0
    have hV : ∀ i : Fin (n + 1),
        (Module.finrank K (V i) : ℤ) =
          (if i.val = 0 then 0 else r (i.val - 1)) + r i.val := by
      intro i
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, zero_add]
        have hi_lt : i.val < n := by omega
        have hk : Module.finrank K (LinearMap.ker (d ⟨0, by omega⟩)) = 0 :=
          Submodule.finrank_eq_zero.mpr (LinearMap.ker_eq_bot.mpr hinj)
        have ht := htele ⟨0, by omega⟩
        rw [hk] at ht
        simp only [r, dif_pos hi_lt]
        have heq : (⟨i.val, hi_lt⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hi0
        rw [heq]
        have hi_eq : i = (⟨0, by omega⟩ : Fin n).castSucc := Fin.ext hi0
        rw [hi_eq]
        omega
      · rw [if_neg hi0]
        by_cases hilt : i.val < n
        · simp only [r, dif_pos (show i.val - 1 < n by omega), dif_pos hilt]
          have hex := hexact (i.val - 1) (by omega)
          have hcast : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = ⟨i.val, hilt⟩ := Fin.ext (by dsimp only; omega)
          have hker_eq : Module.finrank K (LinearMap.ker (d ⟨i.val, hilt⟩)) =
              Module.finrank K (LinearMap.range (d ⟨i.val - 1, by omega⟩)) := by
            rw [← hcast]
            exact congrArg (fun S : Submodule K (V (⟨i.val - 1 + 1, by omega⟩ : Fin n).castSucc) ↦ Module.finrank K S) hex.symm
          have ht := htele ⟨i.val, hilt⟩
          rw [hker_eq] at ht
          exact ht
        · have hin : i.val = n := by omega
          simp only [r, dif_pos (show i.val - 1 < n by omega), dif_neg hilt, add_zero]
          have hi_eq : i = (⟨n - 1, by omega⟩ : Fin n).succ := Fin.ext (by change i.val = n - 1 + 1; omega)
          have hidx : (⟨i.val - 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hVeq : Module.finrank K (V i) = Module.finrank K (V (⟨n - 1, by omega⟩ : Fin n).succ) :=
            congrArg (fun j : Fin (n + 1) ↦ Module.finrank K (V j)) hi_eq
          rw [hidx, hVeq, LinearMap.range_eq_top.mpr hsurj, finrank_top]
    calc (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * (Module.finrank K (V i) : ℤ))
        = ∑ i : Fin (n + 1),
            ((-1 : ℤ) ^ i.val * (if i.val = 0 then 0 else r (i.val - 1)) +
             (-1 : ℤ) ^ i.val * r i.val) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hV i, mul_add]
      _ = (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * (if i.val = 0 then 0 else r (i.val - 1))) +
          (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.val * r i.val) := Finset.sum_add_distrib
      _ = (∑ j : Fin n, (-1 : ℤ) ^ (j.val + 1) * r j.val) +
          (∑ j : Fin n, (-1 : ℤ) ^ j.val * r j.val) := by
          congr 1
          · rw [Fin.sum_univ_succ]; simp
          · rw [Fin.sum_univ_castSucc]
            simp [r, dif_neg (lt_irrefl n)]
      _ = ∑ j : Fin n, ((-1 : ℤ) ^ (j.val + 1) * r j.val + (-1 : ℤ) ^ j.val * r j.val) :=
          (Finset.sum_add_distrib).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [pow_succ]; ring
  exact ⟨hsum_zero, fun k ↦ LinearMap.finrank_range_add_finrank_ker (d k)⟩
