import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3

open Filter Erdos1160

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R3

/-- A positive quadratic lower bound on the binary logarithmic gain
in a single doubling of the order of a 2-group. -/
def H1 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ᶠ j : ℕ in atTop,
    2 ^ (j * j / d) * g (2 ^ j) ≤ g (2 ^ (j + 1))

/-- Subquadratic logarithmic overhead for adjoining a fixed odd part.
The comparison uses the order of a Sylow 2-subgroup. -/
def H2 : Prop :=
  ∀ u : ℕ, Odd u → 1 < u → ∀ d : ℕ, 0 < d → ∀ᶠ j : ℕ in atTop,
    g (2 ^ j * u) ≤ 2 ^ (j * j / d) * g (2 ^ j)

lemma split_multiplier (q : ℕ) (hq : 0 < q) :
    ∃ a u : ℕ, Odd u ∧ q = 2 ^ a * u := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases Nat.even_or_odd q with he | ho
    · obtain ⟨t, ht⟩ := he
      obtain ⟨a, u, hu, ha⟩ := ih t (by omega) (by omega)
      exact ⟨a + 1, u, hu, by rw [ht, ha, pow_succ]; ring⟩
    · exact ⟨0, q, ho, by simp⟩

lemma budget (j d : ℕ) (hd : 0 < d) (hj : 4 * d ≤ j) :
    j + j + j * j / (2 * d) ≤ j * j / d := by
  have h := Nat.mul_le_mul_left j hj
  have h' := Nat.div_mul_le_self (j * j) (2 * d)
  apply (Nat.le_div_iff_mul_le hd).2
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3.H2 := by
  rintro ⟨d, hd, hg⟩ hu r q _ hq hlt
  obtain ⟨a, u, ho, rfl⟩ := split_multiplier q hq
  have up : 0 < u := by obtain ⟨t, ht⟩ := ho; omega
  have ar : a < r := by
    by_contra! h
    exact (not_le_of_gt hlt) ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.le_mul_of_pos_right _ up))
  have hc : ∀ᶠ j : ℕ in atTop, g (2 ^ j * u) ≤
      2 ^ (j * j / (2 * d)) * g (2 ^ j) := by
    by_cases h : u = 1
    · filter_upwards with j
      rw [h, mul_one]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    exact hu u ho (by omega) _ (by omega)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.and hc)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop r,
    eventually_ge_atTop (4 * d)] with k hk kr kd
  have mono : MonotoneOn (fun j : ℕ => g (2 ^ j)) (Set.Ici N) := by
    intro i hi j _ hij
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      exact (ih (le_trans hi hij)).trans ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
        (hN j (le_trans hi hij)).1)
  rw [← mul_assoc, ← pow_add]
  obtain ⟨gain, cost⟩ := hN (k + a) (by omega)
  refine (Nat.mul_le_mul_left _ cost).trans ?_
  rw [← mul_assoc, ← pow_add]
  refine le_trans ?_ (gain.trans (mono (show N ≤ k + a + 1 by omega)
    (show N ≤ k + r by omega) (by omega)))
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact le_trans (Nat.add_le_add_right (by omega : k + r ≤ k + a + (k + a)) _)
    (budget (k + a) d hd (by omega))

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H2_R3
