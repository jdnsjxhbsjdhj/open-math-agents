import OMAStatements.S_oeis_a256775

-- Reduction oeis-a256775.R1 of A256775: Primes of the form n^2 + 81.
-- Credit: @TehCoesy
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a256775_R1

open scoped Classical

-- A lower estimate along an unbounded sequence of dyadic intervals.
-- Count values with no prime divisor at or below their cube root.
def H1 : Prop := ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    2 * X < 3 * Nat.log 2 X * ((Finset.Ioc X (2 * X)).filter fun n =>
      n ^ 2 + 81 < (n ^ 2 + 81).minFac ^ 3).card

-- An eventual upper estimate for balanced prime pairs on the surface
-- pq - n² = 81. Order the two factors so each n is counted just once.
def H2 : Prop := ∃ X₀ : ℕ, ∀ X ≥ X₀,
    3 * Nat.log 2 X * ((Finset.Ioc X (2 * X)).filter fun n =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧
        n ^ 2 + 81 = p * q ∧ p * q < p ^ 3).card ≤ 2 * X

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b704163d1dd9f1cdb8830c05fa14021a6f52f9ef/reductions/OeisA38771.conjecture2.R1.H1.R1.lean#L24-L51 (via LTS Wiki)
-- Adapted to retain the ordered factors and the size bound.
lemma balanced {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime) (hu : m < m.minFac ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ m = p * q ∧ p * q < p ^ 3 := by
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  obtain ⟨q, he⟩ := Nat.minFac_dvd m
  have hlt := (Nat.not_prime_iff_minFac_lt hm).mp hc
  have hq : 2 ≤ q := by
    by_contra! h
    have := Nat.mul_le_mul_left m.minFac (show q ≤ 1 by omega)
    rw [mul_one] at this
    omega
  have hd : q ∣ m := ⟨m.minFac, he.trans (Nat.mul_comm _ _)⟩
  refine ⟨m.minFac, q, hp, ?_, Nat.minFac_le_of_dvd hq hd, he, he.symm.trans_lt hu⟩
  by_contra hn
  have hprime := Nat.minFac_prime (by omega : q ≠ 1)
  have hle := Nat.minFac_le_of_dvd hprime.two_le ((Nat.minFac_dvd q).trans hd)
  have hsq := (Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) hn)
  apply (not_le_of_gt hu)
  calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by ring
    _ ≤ m.minFac * q := Nat.mul_le_mul_left _ hsq
    _ = m := he.symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256775.main := by
  intro lower upper
  obtain ⟨X₀, hupper⟩ := upper
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨X, hX, hmany⟩ := lower (B + X₀)
  by_contra hnone
  apply (not_le_of_gt hmany)
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) (hupper X (by omega))
  intro n hn
  obtain ⟨hi, hu⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hi, balanced (by omega) ?_ hu⟩
  intro hp
  have hxn := (Finset.mem_Ioc.mp hi).1
  have hsq : n ≤ n ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left n (by omega)
  exact hnone ⟨n ^ 2 + 81, ⟨hp, n, rfl⟩, by omega⟩

end OMA.R_oeis_a256775_R1
