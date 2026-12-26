import OMAReductions.R_Erdos158_erdos_158_R2

namespace OMA.R_Erdos158_erdos_158_R2_H2_R1

/-- A finite square sum estimate for a recurrence with contraction factor one half. -/
def H1 : Prop :=
  ∀ (m : ℕ) (f d : ℕ → ℕ), f 0 = 0 →
    (∀ i < m, 2 * f (i+1) = f i + 2 * d i) →
    ∑ i ∈ Finset.range m, f (i+1) ^ 2 ≤ 4 * ∑ i ∈ Finset.range m, d i ^ 2

theorem contraction : H1 := by
  intro m f d h0 h
  suffices (∑ i ∈ Finset.range m, f (i+1) ^ 2) + f m ^ 2 ≤
      4 * ∑ i ∈ Finset.range m, d i ^ 2 by omega
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    specialize ih (fun i hi => h i (by omega))
    have e := congrArg (fun x : ℕ => x ^ 2) (h m (by omega))
    have b : 2 * f (m+1) ^ 2 ≤ f m ^ 2 + 4 * d m ^ 2 := by
      nlinarith [Nat.pow_le_pow_left (Nat.le_add_right (f m) (2 * d m)) 2,
        add_sq_le (a := f m) (b := 2 * d m)]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    omega

/-- On arbitrarily long runs of geometric intervals, the sum of squared
interval counts divided by the corresponding right endpoints stays bounded.
The weights clear all denominators using the common scale W * 4^m. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ∃ C : ℕ, ∀ L : ℕ,
    ∃ W m : ℕ, 0 < W ∧ L ≤ W ∧ L ≤ m ∧
      let count : ℕ → ℕ := fun j : ℕ => Nat.casesOn j (0 : ℕ) (fun i => (A ∩ Set.Iio (W * 4 ^ i)).ncard)
      (∑ i ∈ Finset.range m,
        (2 ^ (m-i) * (count (i+1) - count i)) ^ 2) ≤ C * (W * 4 ^ m)

theorem main : H1 → H2 → OMA.R_Erdos158_erdos_158_R2.H2 := by
  intro h1 h2 A ha hb k N₀
  obtain ⟨C, hc⟩ := h2 A ha hb
  obtain ⟨W, m, hw, hW, hm, bound⟩ := hc (N₀ + 4 * k^2 * C + 1)
  let count : ℕ → ℕ := fun j : ℕ => Nat.casesOn j (0 : ℕ) (fun i => (A ∩ Set.Iio (W * 4 ^ i)).ncard)
  let f := fun i : ℕ => 2 ^ (m+1-i) * count i
  let d := fun i : ℕ => 2 ^ (m-i) * (count (i+1) - count i)
  have recu : ∀ i < m, 2 * f (i+1) = f i + 2 * d i := by
    intro i hi
    have mono : count i ≤ count (i+1) := by
      cases i with
      | zero => simp [count]
      | succ j =>
        simp only [count]
        apply Set.ncard_le_ncard _ ((Set.finite_Iio _).subset Set.inter_subset_right)
        apply Set.inter_subset_inter_right
        exact Set.Iio_subset_Iio (Nat.mul_le_mul_left W (Nat.pow_le_pow_right (by decide) (by omega)))
    dsimp [f, d]
    rw [show m+1-(i+1) = m-i by omega, show m+1-i = m-i+1 by omega, pow_succ,
      Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    have le := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2^(m-i)) mono)
    rw [show 2^(m-i) * 2 * count i = 2 * (2^(m-i) * count i) by ring]
    omega
  have upper := (h1 m f d (by simp [f, count]) recu).trans (Nat.mul_le_mul_left 4 bound)
  by_contra! bad
  have lower : m * (W * 4^m) ≤ k^2 * ∑ i ∈ Finset.range m, f (i+1)^2 := by
    rw [Finset.mul_sum]
    conv_lhs => rw [← Finset.card_range m, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hn : N₀ ≤ W * 4^i := le_trans (by omega : N₀ ≤ W)
      (Nat.le_mul_of_pos_right _ (by positivity))
    have b := Nat.mul_le_mul_left (4^(m-i)) (bad (W * 4^i) hn)
    dsimp [f]
    rw [show m+1-(i+1) = m-i by omega, mul_pow, ← pow_mul, mul_comm (m-i) 2,
      pow_mul, show (2:ℕ)^2 = 4 by decide]
    simp only [count]
    calc
      _ = 4^(m-i) * (W * 4^i) := by
        rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hi'.le, Finset.card_range]
      _ ≤ _ := b.trans_eq (by ring)
  have lt := Nat.mul_lt_mul_of_pos_right (show 4*k^2*C < m by omega)
    (show 0 < W * 4^m by positivity)
  exact lt.not_ge (lower.trans ((Nat.mul_le_mul_left (k^2) upper).trans_eq (by ring)))

end OMA.R_Erdos158_erdos_158_R2_H2_R1
