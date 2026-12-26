import OMAReductions.R_Erdos367_erdos_367_parts_i_R1_H2_R1

namespace OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1_H2_R1

open Erdos367 UniqueFactorizationMonoid

/-- At a prime of multiplicity e ≥ 2 the required exponent inequality is e + 2 ≤ 2e.
At multiplicity one both sides have exponent two. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → B 2 m * radical m ^ 2 ≤ m ^ 2

/-- A polynomial radical bound for the rising factorial M.
Equivalently, the repeated factor M / rad(M) is at most n^(1+1/s). -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ s : ℕ, 1 ≤ s → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∏ m ∈ Finset.Ico n (n + k), m) ^ s ≤
      n ^ (s + 1) * radical (∏ m ∈ Finset.Ico n (n + k), m) ^ s

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1.H2 := by
  intro hlocal hrad k hk r hr
  obtain ⟨N, hN⟩ := hrad k hk (2 * r) (by omega)
  refine ⟨max N 1, ?_⟩
  intro n hn
  let S := Finset.Ico n (n + k)
  let M := ∏ m ∈ S, m
  let P := ∏ m ∈ S, B 2 m
  have hd : radical M ≤ ∏ m ∈ S, radical m :=
    Nat.le_of_dvd (Finset.prod_pos fun m _ => Nat.radical_pos m)
      (radical_prod_dvd (f := fun m : ℕ => m) (s := S))
  have h : P * radical M ^ 2 ≤ M ^ 2 := by
    calc
      _ ≤ P * (∏ m ∈ S, radical m) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
      _ = ∏ m ∈ S, B 2 m * radical m ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow]
      _ ≤ ∏ m ∈ S, m ^ 2 := by
        apply Finset.prod_le_prod' 
        intro m hm
        apply hlocal
        have := (Finset.mem_Ico.mp hm).1
        omega
      _ = M ^ 2 := Finset.prod_pow _ _ _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.radical_pos M) (2 * r))
  calc
    P ^ r * radical M ^ (2 * r) = (P * radical M ^ 2) ^ r := by
      rw [pow_mul, mul_pow]
    _ ≤ (M ^ 2) ^ r := Nat.pow_le_pow_left h _
    _ = M ^ (2 * r) := (pow_mul _ _ _).symm
    _ ≤ _ := hN n (by omega)

end OMA.R_Erdos367_erdos_367_parts_i_R1_H2_R1_H2_R1
