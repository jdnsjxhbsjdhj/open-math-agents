import OMAReductions.R_Erdos1065_erdos_1065_parts_ii_R1

namespace OMA.R_Erdos1065_erdos_1065_parts_ii_R1_H2_R1

-- Lower bound for the sifted set at the cube-root cutoff.
def H1 : Prop :=
  ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧
    let core := fun p : ℕ =>
      (p - 1) / (2 ^ (p - 1).factorization 2 * 3 ^ (p - 1).factorization 3)
    let S := (Finset.Ioc x (x ^ 3)).filter fun p => p.Prime ∧ x < (core p).minFac
    2 * x < S.card

-- One-sided parity estimate with an additive error, allowing sparse sets.
def H2 : Prop :=
  ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    let core := fun p : ℕ =>
      (p - 1) / (2 ^ (p - 1).factorization 2 * 3 ^ (p - 1).factorization 3)
    let S := (Finset.Ioc x (x ^ 3)).filter fun p => p.Prime ∧ x < (core p).minFac
    2 * (S.filter fun p => (core p).primeFactorsList.length % 2 = 0).card ≤ S.card + 2 * x

-- Three prime factors above x would force their product above x cubed.
def H3 : Prop :=
  ∀ x n : ℕ, 5 ≤ x → n ≤ x ^ 3 → x < n.minFac → n.primeFactorsList.length ≤ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos1065_erdos_1065_parts_ii_R1.H2 := by
  intro lower parity bound N
  obtain ⟨X, hX⟩ := parity
  obtain ⟨x, hx, hsize⟩ := lower (max X (max N 5))
  let core := fun p : ℕ =>
    (p - 1) / (2 ^ (p - 1).factorization 2 * 3 ^ (p - 1).factorization 3)
  let S := (Finset.Ioc x (x ^ 3)).filter fun p => p.Prime ∧ x < (core p).minFac
  change 2 * x < S.card at hsize
  have he := hX x (by omega)
  change 2 * (S.filter fun p => (core p).primeFactorsList.length % 2 = 0).card ≤
    S.card + 2 * x at he
  have witness : ∃ p ∈ S, (core p).primeFactorsList.length % 2 ≠ 0 := by
    by_contra! hall
    rw [Finset.filter_true_of_mem hall] at he
    omega
  obtain ⟨p, hp, hodd⟩ := witness
  obtain ⟨hi, hprime, hrough⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hi
  refine ⟨p, by omega, by omega, hprime, Or.inr ?_⟩
  have hle : core p ≤ x ^ 3 :=
    (Nat.div_le_self _ _).trans ((Nat.sub_le p 1).trans hhi)
  have hlen := bound x (core p) (by omega) hle hrough
  have hone : (core p).primeFactorsList.length = 1 := by omega
  exact ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hone

end OMA.R_Erdos1065_erdos_1065_parts_ii_R1_H2_R1
