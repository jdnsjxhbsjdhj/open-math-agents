import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R1

/-!
Separate growth from local regularity. The quantitative lower bound cited in
FormalConjectures/ErdosProblems/138 implies H1. H2 is a conjectural local
estimate on three consecutive numbers. It allows arbitrary drops that end
above the chosen cutoff. Below it the permitted losses telescope.
-/

namespace OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R2

open Erdos138

/-- Integer-base consequence of the known superexponential lower bound. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → B ^ n < W n

/-- Local control of downward steps ending in a bounded range.
The allowed loss is 1 / ((n+1)(n+2)). -/
def H2 : Prop :=
  let ratio := fun n : ℕ => (W (n + 1) : ℚ) / W n
  let tail := fun n : ℕ => 1 / ((n : ℚ) + 1)
  ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ratio (n + 1) ≤ B →
    ratio n - ratio (n + 1) ≤ tail n - tail (n + 1)

lemma large_step (hg : H1) (B N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ B * W n < W (n + 1) := by
  by_contra! h
  let D := B + W (N + 1) + 1
  have hD : 1 ≤ D := by unfold D; omega
  have bound (j : ℕ) : W (N + 1 + j) ≤ D ^ (N + 1 + j) := by
    induction j with
    | zero =>
      simp only [Nat.add_zero]
      exact le_trans (by unfold D; omega : W (N + 1) ≤ D)
        (Nat.le_self_pow (by omega) D)
    | succ j ih =>
      rw [← Nat.add_assoc, pow_succ, mul_comm _ D]
      exact le_trans (h _ (by omega)) (Nat.mul_le_mul (by unfold D; omega) ih)
  obtain ⟨L, hL⟩ := hg D
  exact (not_lt_of_ge (bound L)) (hL _ (by omega))

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_quotient_R1.H2 := by
  intro hg hd M
  let ratio := fun n : ℕ => (W (n + 1) : ℚ) / W n
  let tail := fun n : ℕ => 1 / ((n : ℚ) + 1)
  change ∀ B : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ratio (n + 1) ≤ B →
    ratio n - ratio (n + 1) ≤ tail n - tail (n + 1) at hd
  obtain ⟨N, hN⟩ := hd (M + 1)
  obtain ⟨P, hP⟩ := hg 0
  obtain ⟨s, hs, hj⟩ := large_step hg (M + 1) (max N P)
  have pos (k : ℕ) (hk : s ≤ k) : (0 : ℚ) < W k := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) (hP k (by omega))
  have small (k : ℕ) : tail k ≤ 1 := by
    unfold tail
    rw [div_le_iff₀ (by positivity)]
    simp
  have stable (k : ℕ) (hk : s ≤ k) : (M : ℚ) + tail k < ratio k := by
    induction k, hk using Nat.le_induction with
    | base =>
      refine lt_of_le_of_lt (add_le_add_right (small s) (M : ℚ)) ?_
      unfold ratio
      rw [lt_div_iff₀ (pos s le_rfl)]
      exact_mod_cast hj
    | succ k hk ih =>
      by_cases hb : ratio (k + 1) ≤ ((M + 1 : ℕ) : ℚ)
      · linarith [hN k (by omega) hb]
      · push_cast at hb
        linarith [small (k + 1)]
  refine ⟨s, fun k hk _ => ?_⟩
  have hr : (M : ℚ) < ratio k :=
    lt_trans (lt_add_of_pos_right _ (by unfold tail; positivity)) (stable k hk)
  unfold ratio at hr
  rw [lt_div_iff₀ (pos k hk)] at hr
  have hl : M * W k < W (k + 1) := by exact_mod_cast hr
  have hm : M * W k ∉ monoAP_guarantee_set 2 (k + 1) :=
    fun h => not_le_of_gt hl (Nat.sInf_le h)
  simpa only [monoAP_guarantee_set, Set.mem_setOf_eq, not_forall] using hm

end OMA.R_Erdos138_erdos_138_variants_quotient_R1_H2_R2
