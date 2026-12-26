import OMAReductions.R_Erdos1073_erdos_1073_R1

namespace OMA.R_Erdos1073_erdos_1073_R1_H1_R3

open Filter Asymptotics Nat
open scoped Classical

-- Sparsity of exceptional factorial indices.
def H1 : Prop :=
  ∃ a : ℕ → ℝ, a =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x : ℕ,
      -- Only primes small enough to have a partner greater than n are relevant.
      let factors (n : ℕ) : Finset ℕ :=
        (Finset.range x).filter fun p =>
          p.Prime ∧ p ∣ n ! + 1 ∧ (n + 1) * p < x

      -- Count an index once, regardless of how many pairs it contributes.
      let indices : Finset ℕ :=
        (Finset.range x).filter fun n =>
          n * n < x ∧ ∃ p ∈ factors n, ∃ q ∈ factors n, p ≠ q ∧ p * q < x

      (indices.card : ℝ) ≤ (x : ℝ) ^ a x

-- Uniform local estimate for the truncated number of distinct prime factors.
-- No simultaneous congruences or counting over indices occur here.
def H2 : Prop :=
  ∃ b : ℕ → ℝ, b =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x n : ℕ, n * n < x →
      -- Only primes small enough to have a partner greater than n are relevant.
      let factors (n : ℕ) : Finset ℕ :=
        (Finset.range x).filter fun p =>
          p.Prime ∧ p ∣ n ! + 1 ∧ (n + 1) * p < x

      ((factors n).card : ℝ) ≤ (x : ℝ) ^ b x

def H3 : Prop :=
  ∀ n p : ℕ, p.Prime → p ∣ n ! + 1 → n < p

theorem factorial_exclusion : H3 := by
  intro n p hp hd
  by_contra! h
  have hone : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_factorial hp.pos h)).mpr hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hone)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1073_erdos_1073_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨a, ha, hA⟩ := h1
  obtain ⟨b, hb, hB⟩ := h2
  refine ⟨fun x => a x + (b x + b x), ha.add (hb.add hb), ?_⟩
  intro x
  by_cases hx : x = 0
  · subst x
    simp only [Nat.not_lt_zero, false_and, Set.setOf_false, Set.ncard_empty, Nat.cast_zero]
    exact Real.rpow_nonneg le_rfl _
  -- Only primes small enough to have a partner greater than n are relevant.
  let factors (n : ℕ) : Finset ℕ :=
    (Finset.range x).filter fun p =>
      p.Prime ∧ p ∣ n ! + 1 ∧ (n + 1) * p < x

  -- Count an index once, regardless of how many pairs it contributes.
  let indices : Finset ℕ :=
    (Finset.range x).filter fun n =>
      n * n < x ∧ ∃ p ∈ factors n, ∃ q ∈ factors n, p ≠ q ∧ p * q < x

  let products (n : ℕ) : Finset ℕ :=
    ((factors n) ×ˢ (factors n)).image fun z => z.1 * z.2

  let S := indices.biUnion products
  have cover : {u : ℕ | u < x ∧ u.Composite ∧
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p * q ∧
        ∃ n, n ! + 1 ≡ 0 [MOD u])} ⊆ (↑S : Set ℕ) := by
    rintro u ⟨hu, _, p, q, hp, hq, hne, rfl, n, hn⟩
    have hd := Nat.modEq_zero_iff_dvd.mp hn
    have dp := dvd_trans (dvd_mul_right p q) hd
    have dq := dvd_trans (dvd_mul_left q p) hd
    have np := h3 n p hp dp
    have nq := h3 n q hq dq
    have xp : (n + 1) * p < x := by
      rw [mul_comm]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left p nq) hu
    have xq : (n + 1) * q < x :=
      lt_of_le_of_lt (Nat.mul_le_mul_right q np) hu
    have px : p < x := lt_of_le_of_lt (Nat.le_mul_of_pos_left p (by omega)) xp
    have qx : q < x := lt_of_le_of_lt (Nat.le_mul_of_pos_left q (by omega)) xq
    have fp : p ∈ factors n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr px, hp, dp, xp⟩
    have fq : q ∈ factors n :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr qx, hq, dq, xq⟩
    have nn := lt_of_le_of_lt (Nat.mul_le_mul np.le nq.le) hu
    have ni : n ∈ indices := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (np.trans px), nn, p, fp, q, fq, hne, hu⟩
    exact Finset.mem_biUnion.mpr ⟨n, ni, Finset.mem_image.mpr
      ⟨(p,q), Finset.mem_product.mpr ⟨fp, fq⟩, rfl⟩⟩
  have hcard := Set.ncard_le_ncard cover S.finite_toSet
  rw [Set.ncard_coe_finset] at hcard
  have pos : 0 < (x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
  rw [Real.rpow_add pos, Real.rpow_add pos]
  refine le_trans (Nat.cast_le.mpr hcard) ?_
  have sumle : S.card ≤ ∑ n ∈ indices, (products n).card :=
    Finset.card_biUnion_le
  refine le_trans (Nat.cast_le.mpr sumle) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _n ∈ indices, (x : ℝ) ^ b x * (x : ℝ) ^ b x := by
      apply Finset.sum_le_sum
      intro n hn
      have bound := hB x n (Finset.mem_filter.mp hn).2.1
      have hl : (products n).card ≤ (factors n).card * (factors n).card := by
        unfold products
        exact Finset.card_image_le.trans (le_of_eq (Finset.card_product _ _))
      refine le_trans (Nat.cast_le.mpr hl) ?_
      rw [Nat.cast_mul]
      exact mul_self_le_mul_self (by positivity) bound
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hA x) (by positivity)

end OMA.R_Erdos1073_erdos_1073_R1_H1_R3
