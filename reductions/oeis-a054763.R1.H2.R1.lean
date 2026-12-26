import OMAReductions.R_oeis_a054763_R1

namespace OMA.R_oeis_a054763_R1_H2_R1

open OMA.S_oeis_a054763

/-- For `k ≥ 3`, `a(k) = 0` holds iff consecutive primes share their residue modulo `6`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    (a k = 0 ↔ Nat.nth Nat.Prime k % 6 = Nat.nth Nat.Prime (k - 1) % 6)

/-- Equidistribution core expressed via consecutive prime residue equality modulo `6` on `[3, N]`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ max 3 N₀,
    ((k : ℤ) + 1) *
      (|2 * (((((Finset.Icc 3 N).filter
          (fun j => Nat.nth Nat.Prime j % 6 = Nat.nth Nat.Prime (j - 1) % 6)).card : ℕ) : ℤ)) -
        (N : ℤ)| + 4) < 2 * (N : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a054763_R1.H2 := by
  intro h1 h2 k
  obtain ⟨N₀, hN₀⟩ := h2 k
  refine ⟨max 3 N₀, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left 3 N₀).trans hN
  have hsplit : Finset.Icc 1 N = Finset.Icc 1 2 ∪ Finset.Icc 3 N := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint ((Finset.Icc 1 2).filter (fun j => a j = 0))
      ((Finset.Icc 3 N).filter (fun j => a j = 0)) := by
    refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
    have h1j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj1).1).2
    have h2j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj2).1).1
    omega
  have hcard_union :
      ((Finset.Icc 1 N).filter (fun j => a j = 0)).card =
        ((Finset.Icc 1 2).filter (fun j => a j = 0)).card +
        ((Finset.Icc 3 N).filter (fun j => a j = 0)).card := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have hhead_le : ((Finset.Icc 1 2).filter (fun j => a j = 0)).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans (by decide)
  have htail_eq :
      (Finset.Icc 3 N).filter (fun j => a j = 0) =
      (Finset.Icc 3 N).filter
        (fun j => Nat.nth Nat.Prime j % 6 = Nat.nth Nat.Prime (j - 1) % 6) := by
    refine Finset.filter_congr fun j hj => ?_
    exact h1 j (Finset.mem_Icc.mp hj).1
  set chead := ((Finset.Icc 1 2).filter (fun j => a j = 0)).card
  set ctail := ((Finset.Icc 3 N).filter
    (fun j => Nat.nth Nat.Prime j % 6 = Nat.nth Nat.Prime (j - 1) % 6)).card
  rw [hcard_union, htail_eq]
  have htri :
      |2 * (((chead + ctail : ℕ) : ℤ)) - 1 * ((N : ℕ) : ℤ)| ≤
        |2 * ((ctail : ℤ)) - (N : ℤ)| + 4 := by
    have hch : (0 : ℤ) ≤ (chead : ℤ) ∧ (chead : ℤ) ≤ 2 := ⟨by positivity, by exact_mod_cast hhead_le⟩
    rw [Nat.cast_add]
    rcases abs_cases (2 * ((chead : ℤ) + (ctail : ℤ)) - 1 * (N : ℤ)) with ⟨_, hpos⟩ | ⟨_, hneg⟩ <;>
    rcases abs_cases (2 * (ctail : ℤ) - (N : ℤ)) with ⟨_, hpos2⟩ | ⟨_, hneg2⟩ <;>
    linarith
  have hk_pos : (0 : ℤ) < (k : ℤ) + 1 := by positivity
  have hmul_le := mul_le_mul_of_nonneg_left htri hk_pos.le
  exact lt_of_le_of_lt hmul_le (hN₀ N hN)

end OMA.R_oeis_a054763_R1_H2_R1
