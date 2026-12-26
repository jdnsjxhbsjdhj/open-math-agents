import OMAReductions.R_Erdos382_erdos_382_parts_i_R1

open Filter

namespace OMA.R_Erdos382_erdos_382_parts_i_R1_H1_R1

/-- A coarse moment bound for consecutive prime gaps. The quadratic budget
is independent of the order, but the threshold may depend on it. -/
def H1 : Prop := ∀ k : ℕ, 0 < k → ∀ᶠ N : ℕ in atTop,
  (∑ i ∈ Finset.range (N + 1),
    ((Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i : ℕ) : ℝ) ^ k) ≤ (N : ℝ) ^ 2

/-- Elementary bracketing by the prime enumeration. Take the largest index
whose prime is at most u, using that the nth prime is at least n. -/
def H2 : Prop := ∀ u : ℕ, 2 ≤ u → ∃ i : ℕ, i ≤ u ∧
  Nat.nth Nat.Prime i ≤ u ∧ u < Nat.nth Nat.Prime (i + 1) ∧
  (Nat.nth Nat.Prime (i + 1)).Prime

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_i_R1.H1 := by
  intro hm hb ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hkpos : 0 < k := by
    exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 2 / ε) hk)
  have hexp : 2 < ε * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hk
  filter_upwards [hm k hkpos, eventually_ge_atTop 2] with u hsum hu
  obtain ⟨i, hi, hlo, hhi, hp⟩ := hb u hu
  refine ⟨_, hp, hhi, ?_⟩
  let d := Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i
  have hd : (d : ℝ) ^ k ≤ (u : ℝ) ^ 2 := by
    refine le_trans ?_ hsum
    exact Finset.single_le_sum (f := fun j : ℕ =>
      ((Nat.nth Nat.Prime (j + 1) - Nat.nth Nat.Prime j : ℕ) : ℝ) ^ k)
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hpow : (u : ℝ) ^ 2 ≤ ((u : ℝ) ^ ε) ^ k := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    have hone : (1 : ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
    simpa using Real.rpow_le_rpow_of_exponent_le hone hexp.le
  have hsmall : (d : ℝ) ≤ (u : ℝ) ^ ε := by
    by_contra! h
    exact (not_lt_of_ge (hd.trans hpow)) (pow_lt_pow_left₀ h (by positivity) hkpos.ne')
  have hle : Nat.nth Nat.Prime (i + 1) ≤ u + d := by unfold d; omega
  exact le_trans (by exact_mod_cast hle :
    (Nat.nth Nat.Prime (i + 1) : ℝ) ≤ (u : ℝ) + d) (add_le_add_right hsmall _)

end OMA.R_Erdos382_erdos_382_parts_i_R1_H1_R1
