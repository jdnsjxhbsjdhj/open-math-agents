import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1

namespace OMA.R_Erdos1083_erdos_1083_R1_H2_R1_H2_R1

open scoped EuclideanGeometry

/-- Finite Cauchy–Schwarz against the constant function one. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ) (w : ℝ → ℕ),
    (∑ r ∈ S, w r) ^ 2 ≤ S.card * ∑ r ∈ S, (w r) ^ 2

/-- Retain a positive fraction of unordered pairs with few equal-distance
collisions. The weights count retained pairs at each radius, allowing very
popular radii to be discarded. One extra power of n absorbs the density loss. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ m : ℕ, d ≤ m → ∃ C N : ℕ,
    ∀ P : Finset (ℝ^d), N ≤ P.card → ∃ w : ℝ → ℕ,
      (∀ r ∈ distanceSet P, w r ≤ distanceMultiplicity P r) ∧
      P.card ^ 2 ≤ C * (∑ r ∈ distanceSet P, w r) ∧
      P.card ^ (2 * m - d + 1) * (∑ r ∈ distanceSet P, (w r) ^ 2) ^ (m * d)
        ≤ P.card ^ (4 * (m * d))

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H2 := by
  intro cs geom d hd m hm
  obtain ⟨C, N, h⟩ := geom d hd m hm
  let k := m * d
  let a := 2 * m - d
  refine ⟨max N ((C ^ 2) ^ k) + 1, ?_⟩
  intro n hn
  have hn0 : 0 < n := by omega
  have hc : (C ^ 2) ^ k ≤ n := by omega
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨Q, hQ⟩ := Finset.exists_card_eq (α := ℝ^d) n
  obtain ⟨P, hp, he⟩ := Nat.sInf_mem
    (s := {t : ℕ | ∃ S : Finset (ℝ^d), S.card = n ∧ distinctDistances S = t})
    ⟨_, Q, hQ, rfl⟩
  change distinctDistances P = minimalDistinctDistances (ℝ^d) n at he
  obtain ⟨w, _, mass, energy⟩ := h P (by omega)
  rw [hp] at mass energy
  let E := ∑ r ∈ distanceSet P, (w r) ^ 2
  let D := (distanceSet P).card
  have b : n ^ 4 ≤ C ^ 2 * (D * E) := calc
    n ^ 4 = (n ^ 2) ^ 2 := by ring
    _ ≤ (C * (∑ r ∈ distanceSet P, w r)) ^ 2 := Nat.pow_le_pow_left mass 2
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (cs _ w)
  rw [← he]
  change n ^ a ≤ D ^ k
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n ^ (4 * k) by positivity)
  calc
    n ^ a * n ^ (4 * k) = n ^ a * (n ^ 4) ^ k := by rw [pow_mul]
    _ ≤ n ^ a * (n * (D * E) ^ k) := by
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left b k).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hc)
    _ = D ^ k * (n ^ (a + 1) * E ^ k) := by rw [mul_pow, pow_succ]; ac_rfl
    _ ≤ D ^ k * n ^ (4 * k) := Nat.mul_le_mul_left _ energy

end OMA.R_Erdos1083_erdos_1083_R1_H2_R1_H2_R1
