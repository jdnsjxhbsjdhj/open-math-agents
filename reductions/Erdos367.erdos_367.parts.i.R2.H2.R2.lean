import OMAReductions.R_Erdos367_erdos_367_parts_i_R2

namespace OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R2

open UniqueFactorizationMonoid

/-- A repeated prime of multiplicity a costs at most 2(a-1) powers. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Erdos367.B 2 m * radical m ^ 2 ≤ m ^ 2

/-- The distinct primes dividing the rising factorial have product at least
n^(k-1-1/s) eventually. This polynomial radical estimate ignores multiplicities. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ s : ℕ, 1 ≤ s → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ^ (k * s) ≤ radical (∏ m ∈ Finset.Ico n (n + k), m) ^ s * n ^ (s + 1)

theorem local_bound : H1 := by
  intro m hm
  have he : (∏ p ∈ m.factorization.support, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  unfold Erdos367.B
  rw [Nat.radical_eq_prod_primeFactors, ← Nat.support_factorization,
    Finset.prod_filter, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine le_trans ?_ (le_of_eq (congrArg (fun x : ℕ => x ^ 2) he))
  simp only [← Finset.prod_pow]
  refine Finset.prod_le_prod' ?_
  intro p hp
  have hpos := (Nat.mem_primeFactors.mp hp).1.pos
  have hn := Finsupp.mem_support_iff.mp hp
  rw [← pow_mul]
  split
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hpos (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right hpos (by omega)

theorem main : H1 → H2 → OMA.R_Erdos367_erdos_367_parts_i_R2.H2 := by
  intro h1 h2 k hk r hr
  obtain ⟨N, hN⟩ := h2 k hk (4 * r) (by omega)
  refine ⟨max N (max k (2 ^ (k * (4 * r)))), ?_⟩
  intro n hn
  have hnk : k ≤ n := by omega
  have hn0 : 0 < n := by omega
  let I := Finset.Ico n (n + k)
  let P := ∏ m ∈ I, m
  let D := radical P
  let A := ∏ m ∈ I, Erdos367.B 2 m
  have hd : D ≤ ∏ m ∈ I, radical m :=
    Nat.le_of_dvd (Finset.prod_pos fun _ _ => Nat.pos_of_ne_zero radical_ne_zero)
      radical_prod_dvd
  have hb : A * D ^ 2 ≤ P ^ 2 := by
    refine le_trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hd 2)) ?_
    unfold A P
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_le_prod' fun m hm => h1 m (hn0.trans_le (Finset.mem_Ico.mp hm).1)
  have hp : P ≤ (2 * n) ^ k := by
    calc
      P ≤ ∏ _m ∈ I, 2 * n := Finset.prod_le_prod' fun m hm => by
        have := (Finset.mem_Ico.mp hm).2
        omega
      _ = _ := by simp [I, Nat.card_Ico]
  have hl : n ^ (k * (4 * r)) ≤ D ^ (4 * r) * n ^ (4 * r + 1) :=
    hN n (by omega)
  have hc : 2 ^ (k * (4 * r)) ≤ n := by omega
  have hd0 : 0 < D := Nat.pos_of_ne_zero radical_ne_zero
  change A ^ r ≤ _
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < D ^ (4 * r) by positivity)
  calc
    (A ^ r) ^ 2 * D ^ (4 * r) = (A * D ^ 2) ^ (2 * r) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring_nf
    _ ≤ (P ^ 2) ^ (2 * r) := Nat.pow_le_pow_left hb _
    _ = P ^ (4 * r) := by rw [← pow_mul]; ring_nf
    _ ≤ ((2 * n) ^ k) ^ (4 * r) := Nat.pow_le_pow_left hp _
    _ = 2 ^ (k * (4 * r)) * n ^ (k * (4 * r)) := by rw [← pow_mul, mul_pow]
    _ ≤ n * (D ^ (4 * r) * n ^ (4 * r + 1)) := Nat.mul_le_mul hc hl
    _ = (n ^ (2 * r + 1)) ^ 2 * D ^ (4 * r) := by ring

end OMA.R_Erdos367_erdos_367_parts_i_R2_H2_R2
