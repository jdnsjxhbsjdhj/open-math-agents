import OMAReductions.R_Erdos935_erdos_935_parts_i_R2

namespace OMA.R_Erdos935_erdos_935_parts_i_R2_H2_R1

open Filter UniqueFactorizationMonoid

/-- Elementary comparison. At multiplicity one both sides contribute p²,
and at multiplicity a ≥ 2 the exponents compare by a + 2 ≤ 2a. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Erdos367.B 2 m * radical m ^ 2 ≤ m ^ 2

/-- The radical lower bound for products of at least three consecutive integers.
For each fixed ℓ and k, the radical grows at least as fast as n^(ℓ - 1/k)
up to a multiplicative constant. All exponents here are natural numbers. -/
def H2 : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    n ^ (ℓ * k) ≤ C * n * radical (∏ m ∈ Finset.Icc n (n + ℓ), m) ^ k

lemma comparison : H1 := by
  intro m hm
  have he : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  rw [Nat.radical_eq_prod_primeFactors]
  unfold Erdos367.B
  conv_rhs => rw [← he]
  rw [Nat.support_factorization, Finset.prod_filter, ← Finset.prod_pow,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_le_prod' ?_
  intro p hp
  have ha : m.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_le
  rw [← pow_mul]
  split
  · rw [← pow_add]
    exact Nat.pow_le_pow_right hp1 (by omega)
  · rw [one_mul]
    exact Nat.pow_le_pow_right hp1 (by omega)

lemma interval_bound (n ℓ : ℕ) (hn : ℓ ≤ n) :
    (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤ (2 * n) ^ (ℓ + 1) := by
  calc
    _ ≤ ∏ _m ∈ Finset.Icc n (n + ℓ), 2 * n := by
      refine Finset.prod_le_prod' fun m hm => ?_
      have := (Finset.mem_Icc.mp hm).2
      omega
    _ = _ := by rw [Finset.prod_const, Nat.card_Icc, show n + ℓ + 1 - n = ℓ + 1 by omega]

/-- With two factors, divisibility alone suffices. -/
lemma two_factors (j : ℕ) : ∀ᶠ n : ℕ in atTop,
    Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + 1), m) ^ j < n ^ (2 * j + 1) := by
  filter_upwards [eventually_gt_atTop (2 ^ (2 * j) : ℕ)] with n hn
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn
  let M := ∏ m ∈ Finset.Icc n (n + 1), m
  have hM : 0 < M := Finset.prod_pos fun m hm => hn0.trans_le (Finset.mem_Icc.mp hm).1
  have hd : Erdos367.B 2 M ∣ M := by
    unfold Erdos367.B
    rw [Nat.support_factorization]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hM.ne']
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  calc
    Erdos367.B 2 M ^ j ≤ ((2 * n) ^ (1 + 1)) ^ j :=
      Nat.pow_le_pow_left ((Nat.le_of_dvd hM hd).trans (interval_bound n 1 hn0)) _
    _ = n ^ (2 * j) * 2 ^ (2 * j) := by rw [← pow_mul, mul_pow, mul_comm]
    _ < n ^ (2 * j + 1) := by rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hn (pow_pos hn0 _)

/-- Use k = 4j so the factor n in the radical estimate leaves one more
power of n to absorb all constants after squaring the desired inequality. -/
theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_i_R2.H2 := by
  intro hcomp hgrowth j hj ℓ hℓ
  by_cases h : ℓ = 1
  · subst ℓ
    exact two_factors j
  let k := 2 * (j * 2)
  obtain ⟨C, hC⟩ := hgrowth ℓ (by omega) k (by unfold k; omega)
  let D := (2 ^ (ℓ + 1)) ^ k
  filter_upwards [hC, eventually_ge_atTop ℓ, eventually_gt_atTop (D * C)] with n hr hn hlarge
  have hn0 : 0 < n := lt_of_lt_of_le (by omega : 0 < ℓ) hn
  let M := ∏ m ∈ Finset.Icc n (n + ℓ), m
  have hM : 0 < M := Finset.prod_pos fun m hm => hn0.trans_le (Finset.mem_Icc.mp hm).1
  have hu : M ^ k ≤ D * (n ^ (ℓ * k) * n ^ k) := by
    have hb := Nat.pow_le_pow_left (interval_bound n ℓ hn) k
    rw [mul_pow, mul_pow, ← pow_mul n, add_mul, one_mul, pow_add n] at hb
    exact hb
  have hs : (Erdos367.B 2 M ^ j) ^ 2 * radical M ^ k ≤ M ^ k := by
    have hc := Nat.pow_le_pow_left (hcomp M hM) (j * 2)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hc
    rw [← pow_mul]
    exact hc
  have hr' : n ^ (ℓ * k) ≤ C * n * radical M ^ k := hr
  by_contra! hbad
  have hlt : (Erdos367.B 2 M ^ j) ^ 2 * radical M ^ k <
      (n ^ (2 * j + 1)) ^ 2 * radical M ^ k := by
    calc
      _ ≤ D * (n ^ (ℓ * k) * n ^ k) := hs.trans hu
      _ ≤ D * (C * n * radical M ^ k * n ^ k) := by gcongr
      _ = D * C * (n * radical M ^ k * n ^ k) := by ac_rfl
      _ < n * (n * radical M ^ k * n ^ k) :=
        Nat.mul_lt_mul_of_pos_right hlarge
          (Nat.mul_pos (Nat.mul_pos hn0 (pow_pos (Nat.radical_pos M) _)) (pow_pos hn0 _))
      _ = _ := by
        rw [← pow_mul, show (2 * j + 1) * 2 = k + 2 by unfold k; omega, pow_add, sq]
        ac_rfl
  exact hlt.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbad 2))

end OMA.R_Erdos935_erdos_935_parts_i_R2_H2_R1
