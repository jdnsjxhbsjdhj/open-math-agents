import OMAStatements.S_mo_110557
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_110557.main := by
  refine ⟨fun g => Iff.rfl, ?_, ?_, ?_⟩
  · intro k g hg
    have hk : ∑ i : Fin k, 1 = k := by simp
    constructor
    · intro h
      by_contra hne
      push Not at hne
      have h1 : ∑ i : Fin k, g i ≤ ∑ i : Fin k, 1 :=
        Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (hne i)
      omega
    · rintro ⟨i, hi⟩
      have h1 : ∑ i : Fin k, 1 < ∑ i : Fin k, g i :=
        Finset.sum_lt_sum (fun j _ => hg j) ⟨i, Finset.mem_univ i, hi⟩
      omega
  · intro K _ V W _ _ _ _ _ _ f h
    obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt h)
    exact ⟨v, hne, hv⟩
  · rintro X C π γ c h ⟨x, hx⟩ hr
    obtain ⟨z, rfl⟩ := Set.range_eq_univ.1 hr x
    exact hx (h z)
