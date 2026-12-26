import OMAReductions.R_oeis_a375889_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a375889_R1.H2 := by
  open S_oeis_a375889 in
  have M : ∀ k i, i < k → a i ∈ pre k := fun k i h => by
    induction h <;> simp_all [pre, a]
  have N : ∀ l L, 1 < L → next (l ++ [L]) ∈ {m | 0 < m ∧ m ∉ l ++ [L]} := by
    intro l L hL
    rw [next, if_neg, if_neg, List.getLastD_concat]
    · obtain ⟨K, hK⟩ : ∃ K, L + (l ++ [L]).sum < 2 ^ K := ⟨_, Nat.lt_two_pow_self⟩
      have := Nat.le_mul_of_pos_right (2 ^ K) (by omega : 0 < L)
      have h2 : L < 2 ^ K := by omega
      refine Set.mem_of_mem_of_subset (Nat.sInf_mem ⟨2 ^ K * L + L, by omega,
        fun h => by have := List.le_sum_of_mem h; omega, by simp [hL], ?_⟩) fun m h => ⟨h.1, h.2.1⟩
      rw [← Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ h2), Nat.and_mod_two_pow]
      simp [Nat.mod_eq_of_lt h2]
    all_goals simp [List.append_eq_singleton_iff, hL.ne']
  have P : ∀ n, a n ∈ {m | 0 < m ∧ m ∉ pre n} := fun n => by
    induction n using Nat.twoStepInduction with
    | more n _ ih => exact N _ (a (n + 1)) (Nat.lt_of_le_of_ne ih.1 fun h => ih.2 (h ▸ M _ 0 n.succ_pos))
    | _ => decide
  exact Function.Injective.of_lt_imp_ne fun i j h e => (P j).2 (e ▸ M j i h)
