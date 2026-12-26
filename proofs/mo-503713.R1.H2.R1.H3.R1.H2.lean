import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1

/-!
# Proof of `mo-503713.R1.H2.R1.H3.R1.H2`

We define fixed-degree polynomial reversal `rev d p = ∑ j ∈ range (d + 1), C (p.coeff j) * X ^ (d - j)`
on `Polynomial ℤ`, prove its linearity and multiplicativity `rev (d₁ + d₂) (p * q) = rev d₁ p * rev d₂ q`
for `p.natDegree ≤ d₁` and `q.natDegree ≤ d₂`, and apply `rev (2 * n + 1)` to both sides of
`1 - X * A * (2 * A + 1) = ∏ i, (1 - C (t i) * X)` with `S = rev n A`.
-/

namespace OMA.P_mo_503713_R1_H2_R1_H3_R1_H2

open Polynomial Finset

private noncomputable def rev (d : ℕ) (p : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (d - j)

private lemma rev_coeff (d : ℕ) (p : Polynomial ℤ) (k : ℕ) :
    (rev d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  unfold rev
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hkd : k ≤ d
  · rw [if_pos hkd]
    rw [Finset.sum_eq_single (d - k)]
    · rw [if_pos (by omega)]
    · intro j hj hne
      simp only [Finset.mem_range] at hj
      rw [if_neg (by omega)]
    · intro hnot
      simp only [Finset.mem_range] at hnot
      omega
  · rw [if_neg hkd]
    refine Finset.sum_eq_zero fun j hj => ?_
    simp only [Finset.mem_range] at hj
    rw [if_neg (by omega)]

private lemma rev_natDegree_le (d : ℕ) (p : Polynomial ℤ) :
    (rev d p).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [rev_coeff, if_neg (by omega)]

private lemma rev_sub (d : ℕ) (p q : Polynomial ℤ) :
    rev d (p - q) = rev d p - rev d q := by
  ext k
  rw [Polynomial.coeff_sub, rev_coeff, rev_coeff, rev_coeff]
  split_ifs <;> simp

private lemma rev_C_mul (d : ℕ) (c : ℤ) (p : Polynomial ℤ) :
    rev d (Polynomial.C c * p) = Polynomial.C c * rev d p := by
  ext k
  rw [Polynomial.coeff_C_mul, rev_coeff, rev_coeff, Polynomial.coeff_C_mul]
  split_ifs <;> simp

private lemma rev_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → Polynomial ℤ) :
    rev d (∑ i ∈ s, f i) = ∑ i ∈ s, rev d (f i) := by
  ext k
  rw [rev_coeff, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [rev_coeff]
  split_ifs <;> simp

private lemma rev_monomial {d i : ℕ} (hi : i ≤ d) (c : ℤ) :
    rev d (Polynomial.C c * Polynomial.X ^ i) = Polynomial.C c * Polynomial.X ^ (d - i) := by
  ext k
  rw [rev_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
  by_cases hkd : k ≤ d
  · rw [if_pos hkd]
    by_cases h : d - k = i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  · rw [if_neg hkd, if_neg (by omega)]

private lemma rev_one (d : ℕ) : rev d (1 : Polynomial ℤ) = Polynomial.X ^ d := by
  simpa using rev_monomial (d := d) (i := 0) (Nat.zero_le d) 1

private lemma rev_one_X : rev 1 (Polynomial.X : Polynomial ℤ) = 1 := by
  simpa using rev_monomial (d := 1) (i := 1) le_rfl 1

private lemma rev_linear (c : ℤ) :
    rev 1 (1 - Polynomial.C c * Polynomial.X) = Polynomial.X - Polynomial.C c := by
  rw [rev_sub, rev_one, pow_one, rev_C_mul, rev_one_X, mul_one]

private lemma eq_sum_range_of_natDegree_le {d : ℕ} {p : Polynomial ℤ} (hp : p.natDegree ≤ d) :
    p = ∑ i ∈ Finset.range (d + 1), Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
  ext k
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private lemma rev_mul {d₁ d₂ : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    rev (d₁ + d₂) (p * q) = rev d₁ p * rev d₂ q := by
  have hp_eq := eq_sum_range_of_natDegree_le hp
  have hq_eq := eq_sum_range_of_natDegree_le hq
  conv_lhs => rw [hp_eq, hq_eq, Finset.sum_mul_sum]
  rw [rev_sum]
  have h1 : ∀ i ∈ Finset.range (d₁ + 1),
      rev (d₁ + d₂) (∑ j ∈ Finset.range (d₂ + 1),
        (Polynomial.C (p.coeff i) * Polynomial.X ^ i) *
          (Polynomial.C (q.coeff j) * Polynomial.X ^ j)) =
      ∑ j ∈ Finset.range (d₂ + 1),
        (Polynomial.C (p.coeff i) * Polynomial.X ^ (d₁ - i)) *
          (Polynomial.C (q.coeff j) * Polynomial.X ^ (d₂ - j)) := by
    intro i hi
    simp only [Finset.mem_range] at hi
    rw [rev_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hj
    have hmul : (Polynomial.C (p.coeff i) * Polynomial.X ^ i) *
        (Polynomial.C (q.coeff j) * Polynomial.X ^ j) =
        Polynomial.C (p.coeff i * q.coeff j) * Polynomial.X ^ (i + j) := by
      rw [map_mul, pow_add]
      ring
    rw [hmul, rev_monomial (by omega)]
    rw [show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, map_mul, pow_add]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul_sum]
  rfl

private lemma rev_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    (∏ i ∈ s, (1 - Polynomial.C (f i) * Polynomial.X)).natDegree ≤ s.card ∧
    rev s.card (∏ i ∈ s, (1 - Polynomial.C (f i) * Polynomial.X)) =
      ∏ i ∈ s, (Polynomial.X - Polynomial.C (f i)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [rev_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hdeg1 : (1 - Polynomial.C (f a) * Polynomial.X).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp
      · exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    refine ⟨?_, ?_⟩
    · exact (Polynomial.natDegree_mul_le).trans (by have := ih.1; omega)
    · rw [show s.card + 1 = 1 + s.card by omega]
      rw [rev_mul hdeg1 ih.1, rev_linear, ih.2]

end OMA.P_mo_503713_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1.H2 := by
  open Polynomial in
  open OMA.P_mo_503713_R1_H2_R1_H3_R1_H2 in
  intro n A hAdeg t hEq
  refine ⟨rev n A, rev_natDegree_le n A, ?_⟩
  have hApply := congrArg (rev (2 * n + 1)) hEq
  have hRHS : rev (2 * n + 1) (∏ i : Fin (2 * n + 1), (1 - C (t i) * X)) =
      ∏ i : Fin (2 * n + 1), (X - C (t i)) := by
    have h := (rev_prod_linear (Finset.univ : Finset (Fin (2 * n + 1))) t).2
    simpa only [Finset.card_univ, Fintype.card_fin] using h
  rw [hRHS] at hApply
  rw [← hApply]
  have hring : 1 - X * A * (2 * A + 1) = (1 - X * A * 1) - C 2 * (X * (A * A)) := by
    rw [map_ofNat]
    ring
  rw [hring, rev_sub, rev_sub, rev_C_mul, map_ofNat, rev_one]
  have hdegX : (X : Polynomial ℤ).natDegree ≤ 1 := Polynomial.natDegree_X_le
  have hdegXA : (X * A).natDegree ≤ 1 + n :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hdegX hAdeg)
  have hdegAA : (A * A).natDegree ≤ n + n :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hAdeg hAdeg)
  have hterm1 : rev (2 * n + 1) (X * A * 1) = X ^ n * rev n A := by
    rw [show 2 * n + 1 = (1 + n) + n by omega]
    rw [rev_mul hdegXA (by simp : (1 : Polynomial ℤ).natDegree ≤ n)]
    rw [rev_mul hdegX hAdeg, rev_one_X, one_mul, rev_one, mul_comm]
  have hterm2 : rev (2 * n + 1) (X * (A * A)) = (rev n A) ^ 2 := by
    rw [show 2 * n + 1 = 1 + (n + n) by omega]
    rw [rev_mul hdegX hdegAA, rev_one_X, one_mul, rev_mul hAdeg hAdeg, sq]
  rw [hterm1, hterm2]
