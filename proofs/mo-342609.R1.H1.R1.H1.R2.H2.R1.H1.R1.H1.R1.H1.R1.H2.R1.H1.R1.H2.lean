import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace FiveSupport3221

open ArithmeticFunction Finset

private def ratio (p e : ℕ) : ℚ :=
  (∑ j ∈ range (e + 1), (p : ℚ) ^ j) / (p : ℚ) ^ e

private theorem ratio_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ratio p e = (sigma 1 (p ^ e) : ℚ) / (p ^ e : ℚ) := by
  rw [sigma_one_apply_prime_pow hp]
  simp [ratio]

private theorem ratio_nonneg (p e : ℕ) : 0 ≤ ratio p e := by
  unfold ratio
  positivity

private theorem ratio_mono {p : ℕ} (hp : 0 < p) : Monotone (ratio p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hstep : ratio p (e + 1) = ratio p e + 1 / (p : ℚ) ^ (e + 1) := by
    unfold ratio
    rw [sum_range_succ']
    simp only [pow_zero, pow_succ _ (_ : ℕ), ← sum_mul]
    field_simp
  rw [hstep]
  exact le_add_of_nonneg_right (by positivity)

private theorem ratio_le {p : ℕ} (hp : 1 < p) (e : ℕ) :
    ratio p e ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  unfold ratio
  apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
  rw [geom_sum_mul, pow_succ]
  linarith

private def support (q : ℕ) : Finset ℕ := {5, 7, 11, 3221, q}

private def minExp (b5 b7 : Bool) (p : ℕ) : ℕ :=
  if p = 11 ∨ (p = 5 ∧ b5 = true) ∨ (p = 7 ∧ b7 = true) then 4 else 2

private def upperRatio (b5 b7 : Bool) (p : ℕ) : ℚ :=
  if (p = 5 ∧ b5 = false) ∨ (p = 7 ∧ b7 = false) then ratio p 2
  else (p : ℚ) / ((p : ℚ) - 1)

private def targetRatio (s : Finset ℕ) : ℚ :=
  1 + ∏ p ∈ s, (1 - (p : ℚ)⁻¹)

private def rulesOut (q : ℕ) (b5 b7 : Bool) : Prop :=
  targetRatio (support q) < ∏ p ∈ support q, ratio p (minExp b5 b7 p) ∨
    (∏ p ∈ support q, upperRatio b5 b7 p) < targetRatio (support q)

private instance (q : ℕ) (b5 b7 : Bool) : Decidable (rulesOut q b5 b7) := by
  unfold rulesOut
  infer_instance

private theorem tab00 :
    ∀ t : Fin 61, Nat.Prime (61 + t.val) → rulesOut (61 + t.val) false false := by
  decide +kernel

private theorem tab01 :
    ∀ t : Fin 61, Nat.Prime (61 + t.val) → rulesOut (61 + t.val) false true := by
  decide +kernel

private theorem tab10 :
    ∀ t : Fin 61, Nat.Prime (61 + t.val) → rulesOut (61 + t.val) true false := by
  decide +kernel

private theorem tab11 :
    ∀ t : Fin 61, Nat.Prime (61 + t.val) → rulesOut (61 + t.val) true true := by
  decide +kernel

private theorem table (q : Fin 61) (hp : Nat.Prime (61 + q.val)) (b5 b7 : Bool) :
    rulesOut (61 + q.val) b5 b7 := by
  cases b5 <;> cases b7
  · exact tab00 q hp
  · exact tab01 q hp
  · exact tab10 q hp
  · exact tab11 q hp

private theorem q_lt {q : ℕ} (h61 : 61 ≤ q) (hne : q ≠ 3221)
    (h : (∏ p ∈ support q, (p - 1)) *
        ((∏ p ∈ support q, p) + ∏ p ∈ support q, (p - 1)) <
      (∏ p ∈ support q, p) * (∏ p ∈ support q, p)) :
    q < 122 := by
  have h5 : q ≠ 5 := by omega
  have h7 : q ≠ 7 := by omega
  have h11 : q ≠ 11 := by omega
  simp [support, ne_comm, h5, h7, h11, hne] at h
  by_contra! hn
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 122 := ⟨q - 122, by omega⟩
  have e : k + 122 - 1 = k + 121 := by omega
  rw [e] at h
  nlinarith [Nat.zero_le (k * k)]

private theorem exponent_even {u p : ℕ} (hu : u ≠ 0) (hs : IsSquare u) :
    Even (u.factorization p) := by
  obtain ⟨r, hr⟩ := hs
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hu hr
  rw [hr, Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
  exact ⟨_, rfl⟩

private theorem ratio_product {u : ℕ} (hu : u ≠ 0)
    (heq : sigma 1 u = u + u.totient) :
    (∏ p ∈ u.primeFactors, ratio p (u.factorization p)) = targetRatio u.primeFactors := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hprod : (∏ p ∈ u.primeFactors, ratio p (u.factorization p)) =
      (sigma 1 u : ℚ) / (u : ℚ) := by
    calc
      _ = ∏ p ∈ u.primeFactors,
          (sigma 1 (p ^ u.factorization p) : ℚ) / (p : ℚ) ^ u.factorization p :=
        Finset.prod_congr rfl (fun p hp => ratio_eq (Nat.prime_of_mem_primeFactors hp) _)
      _ = _ := by
        have hden : (∏ p ∈ u.primeFactors, (p : ℚ) ^ u.factorization p) = (u : ℚ) := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hu).symm
        have hnum : (∏ p ∈ u.primeFactors, (sigma 1 (p ^ u.factorization p) : ℚ)) =
            (sigma 1 u : ℚ) := by exact_mod_cast hs.symm
        rw [Finset.prod_div_distrib, hnum, hden]
  rw [hprod, heq, Nat.cast_add, add_div, div_self (by exact_mod_cast hu)]
  unfold targetRatio
  congr 1
  apply (div_eq_iff (by exact_mod_cast hu)).mpr
  rw [mul_comm]
  exact Nat.totient_eq_mul_prod_factors u

theorem solve : OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro u ho hs _ _ _ h5 _ h7 _ h11 _ _ hup _ hb he _ ⟨h3221, hc⟩ heq
  have hu : u ≠ 0 := by rintro rfl; exact absurd ho (by decide)
  have m5 := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hu⟩
  have m7 := Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hu⟩
  have m11 := Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hu⟩
  have m3221 := Nat.mem_primeFactors.mpr ⟨OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime3221, h3221, hu⟩
  obtain ⟨q, mq, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({5, 7, 11, 3221} : Finset ℕ).card < u.primeFactors.card by rw [hc]; decide)
  have nq : q ≠ 5 ∧ q ≠ 7 ∧ q ≠ 11 ∧ q ≠ 3221 := by simpa using hn
  have hsupp : support q = u.primeFactors := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      simp only [support, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hc]
      simp [support, ne_comm, nq.1, nq.2.1, nq.2.2.1, nq.2.2.2]
  have h61 : 61 ≤ q := by
    rcases hb q mq with h | h | h | h
    · exact absurd h nq.1
    · exact absurd h nq.2.1
    · exact absurd h nq.2.2.1
    · exact h
  have hq := q_lt h61 nq.2.2.2 (hsupp.symm ▸ hup)
  let b5 := decide (u.factorization 5 ≠ 2)
  let b7 := decide (u.factorization 7 ≠ 2)
  have hexp (p : ℕ) (hp : p ∈ u.primeFactors) :
      2 ≤ u.factorization p ∧ (u.factorization p ≠ 2 → 4 ≤ u.factorization p) := by
    change p ∈ u.factorization.support at hp
    have hpos : 0 < u.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    obtain ⟨t, ht⟩ := exponent_even hu hs (p := p)
    omega
  have hlow : (∏ p ∈ u.primeFactors, ratio p (minExp b5 b7 p)) ≤
      ∏ p ∈ u.primeFactors, ratio p (u.factorization p) := by
    apply Finset.prod_le_prod (fun _ _ => ratio_nonneg _ _)
    intro p hp
    apply ratio_mono (Nat.prime_of_mem_primeFactors hp).pos
    unfold minExp
    split
    · rename_i h
      rcases h with rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · omega
      · exact (hexp 5 hp).2 (of_decide_eq_true h)
      · exact (hexp 7 hp).2 (of_decide_eq_true h)
    · exact (hexp p hp).1
  have hhigh : (∏ p ∈ u.primeFactors, ratio p (u.factorization p)) ≤
      ∏ p ∈ u.primeFactors, upperRatio b5 b7 p := by
    apply Finset.prod_le_prod (fun _ _ => ratio_nonneg _ _)
    intro p hp
    unfold upperRatio
    split
    · rename_i h
      rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · have h' : u.factorization 5 = 2 := Decidable.not_not.mp (of_decide_eq_false h)
        rw [h']
      · have h' : u.factorization 7 = 2 := Decidable.not_not.mp (of_decide_eq_false h)
        rw [h']
    · exact ratio_le (Nat.prime_of_mem_primeFactors hp).one_lt _
  have ht := ratio_product hu heq
  rw [ht, ← hsupp] at hlow hhigh
  let i : Fin 61 := ⟨q - 61, by omega⟩
  have hi : 61 + i.val = q := by dsimp [i]; omega
  have htest := table i (hi.symm ▸ Nat.prime_of_mem_primeFactors mq) b5 b7
  rw [hi] at htest
  rcases htest with htest | htest
  · exact (not_lt_of_ge hlow) htest
  · exact (not_lt_of_ge hhigh) htest

end FiveSupport3221

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := FiveSupport3221.solve
