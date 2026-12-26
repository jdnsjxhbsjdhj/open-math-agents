import OMAReductions.R_Erdos120_erdos_120_R2_H2_R1

namespace OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R1

open Filter Topology MeasureTheory Erdos120

/-- Summable deletion lemma. At stage m delete intervals of radius 3/Q
around the selected grid points. The total length is at most
∑ m, 6 / (16 * 2^m) = 3/4, leaving positive measure in [0,1]. -/
def H1 : Prop :=
  ∀ (Q : ℕ → ℕ) (S : ℕ → Finset ℤ), (∀ m, 0 < Q m) →
    (∀ m, 16 * 2 ^ m * (S m).card ≤ Q m) →
    ∃ E : Set ℝ, MeasurableSet E ∧ 0 < volume E ∧ E ⊆ Set.Icc 0 1 ∧
      ∀ x ∈ E, ∀ m : ℕ, ∀ k ∈ S m, 3 < |(Q m : ℝ) * x - k|

/-- Finite hitting problem. For each precision m choose a mesh and a finite
prefix. For every signed integer slope i in the specified band and every
integer anchor j, hit one rounded offset from j using a common sparse set. -/
def H2 : Prop :=
  ∀ b : ℕ → ℝ, StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    (∃ η : ℝ, 0 < η ∧ ∀ R : ℕ, 1 ≤ R → ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ k₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ u v : ℕ, k₀ ≤ u ∧ u + R ≤ v ∧ v ≤ k₀ + N ∧
          ((Real.log (N : ℝ)) ^ η) ^ (v - u) < b u / b v) →
    ∀ m : ℕ, ∃ Q N : ℕ, ∃ S : Finset ℤ, m + 1 ≤ Q ∧
      16 * 2 ^ m * S.card ≤ Q ∧
      ∀ i j : ℤ, (Q : ℝ) ≤ (m + 1 : ℝ) * |(i : ℝ)| →
        |(i : ℝ)| ≤ 3 * Q → 0 ≤ j → j ≤ (Q : ℤ) →
        ∃ n : ℕ, n ≤ N ∧ j + ⌊(i : ℝ) * (b n - 1)⌋ ∈ S

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R2_H2_R1.H2 := by
  intro hdel hgrid b ha hp h0 hh hr hj
  choose Q N S hQ hsize hit using hgrid b ha hp h0 hh hr hj
  obtain ⟨E, hE, hv, hunit, hsep⟩ := hdel Q S (fun m => by have := hQ m; omega) hsize
  refine ⟨E, hE, hv, ?_⟩
  intro a t hne hsub
  have mem (n : ℕ) : a * b n + t ∈ E := hsub ⟨b n, ⟨n, rfl⟩, rfl⟩
  have hx := hunit (mem 0)
  rw [h0, mul_one] at hx
  have hy := hunit (mem 1)
  have hb := hh 0
  rw [h0] at hb
  have hab : |a| ≤ 2 := by
    rcases hx with ⟨hl, hu⟩
    rcases hy with ⟨hl', hu'⟩
    apply abs_le.mpr
    constructor <;> nlinarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / |a|)
  have hlarge := (div_lt_iff₀ (abs_pos.mpr hne)).mp hm
  let q : ℝ := Q m
  have hq : (m : ℝ) + 1 ≤ q := by unfold q; exact_mod_cast hQ m
  have hqp : 0 < q := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
  let i : ℤ := ⌊q * a⌋
  let j : ℤ := ⌊q * (a + t)⌋
  have hi : |q * a - (i : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (q * a)]
  have hlo : q ≤ (m + 1 : ℝ) * |(i : ℝ)| := by
    have ht := abs_sub_abs_le_abs_sub (q * a) (i : ℝ)
    rw [abs_mul, abs_of_pos hqp] at ht
    have haux : 2 < ((m : ℝ) + 1) * |a| := by linarith [abs_pos.mpr hne]
    nlinarith [mul_lt_mul_of_pos_left haux hqp,
      mul_le_mul_of_nonneg_left (ht.trans hi) (show 0 ≤ (m : ℝ) + 1 by positivity)]
  have hup : |(i : ℝ)| ≤ 3 * q := by
    have ht := abs_sub_abs_le_abs_sub (i : ℝ) (q * a)
    rw [abs_sub_comm (i : ℝ), abs_mul, abs_of_pos hqp] at ht
    nlinarith [mul_le_mul_of_nonneg_left hab hqp.le, Nat.cast_nonneg (α := ℝ) m]
  have hj0 : 0 ≤ j := Int.floor_nonneg.mpr (mul_nonneg hqp.le hx.1)
  have hjq : j ≤ (Q m : ℤ) := by
    have h : (j : ℝ) ≤ q := (Int.floor_le _).trans (mul_le_of_le_one_right hqp.le hx.2)
    dsimp [q] at h
    exact_mod_cast h
  obtain ⟨n, _, hk⟩ := hit m i j hlo hup hj0 hjq
  apply (not_le.mpr (hsep _ (mem n) m _ hk))
  push_cast
  have hd : |b n - 1| ≤ 1 := by
    have hn := ha.antitone (Nat.zero_le n)
    rw [h0] at hn
    exact abs_le.mpr (by constructor <;> linarith [hp n])
  have herr := mul_le_mul hi hd (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul, abs_le] at herr
  have hjl : (j : ℝ) ≤ q * (a + t) := Int.floor_le _
  have hju : q * (a + t) < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hkl := Int.floor_le ((i : ℝ) * (b n - 1))
  have hku := Int.lt_floor_add_one ((i : ℝ) * (b n - 1))
  change |q * (a * b n + t) - _| ≤ 3
  apply abs_le.mpr
  constructor <;> linarith

end OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R1
