import OMAReductions.R_oeis_a220431_R1

-- Reduction oeis-a220431.R1.H2.R2
-- Credit: @Genbox

/-!
For a twin-prime center x put z = x(n-x)-1. Compare two sieves.
The wide sieve keeps z with least prime factor above z^(3/10).
The narrow sieve raises the cutoff to z^(1/3). Any composite
surviving the latter has the form p*q with p ≤ q < p².

H1 asks for retention of more than two thirds of the wide count.
H2 bounds the balanced semiprime contribution by two thirds of the
same count. Its numerator uses a factorization, with no least-factor
test. Neither bound assumes primality of the quadratic value.

The cutoffs are empirical. Both inequalities were tested for
1004 ≤ n ≤ 60000. The minimum of 3*S-2*W was 4 at 1457 and
the minimum of 2*W-3*B was 1 at 1093. The uniform estimates remain open.
-/

namespace OMA.R_oeis_a220431_R1_H2_R2

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 1003 < n →
    let X := (Ico 2 n).filter fun x => (3*x-1).Prime ∧ (3*x+1).Prime
    let W := X.filter fun x => (x*(n-x)-1)^3 < (x*(n-x)-1).minFac^10
    let S := X.filter fun x => x*(n-x)-1 < (x*(n-x)-1).minFac^3
    2 * W.card < 3 * S.card

def H2 : Prop :=
  ∀ n : ℕ, 1003 < n →
    let X := (Ico 2 n).filter fun x => (3*x-1).Prime ∧ (3*x+1).Prime
    let W := X.filter fun x => (x*(n-x)-1)^3 < (x*(n-x)-1).minFac^10
    let B := X.filter fun x => ∃ p q : ℕ,
      p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ x*(n-x) = p*q+1
    3 * B.card ≤ 2 * W.card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edb3fa0da8128ded385d549264aa50002e93a249/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private theorem balanced {z : ℕ} (hz : 1 < z) (hc : ¬ z.Prime)
    (hr : z < z.minFac^3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ z = p*q := by
  obtain ⟨q, hq, hpq, he⟩ := semiprime_of_rough_composite hz hc hr
  refine ⟨z.minFac, q, Nat.minFac_prime (by omega), hq, hpq, ?_, he⟩
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le z.minFac)
  calc
    z.minFac * q = z := he.symm
    _ < z.minFac^3 := hr
    _ = z.minFac * z.minFac^2 := pow_succ' _ _

theorem main : H1 → H2 → OMA.R_oeis_a220431_R1.H2 := by
  intro keep bound n _ hn
  let X := (Ico 2 n).filter fun x => (3*x-1).Prime ∧ (3*x+1).Prime
  let S := X.filter fun x => x*(n-x)-1 < (x*(n-x)-1).minFac^3
  let B := X.filter fun x => ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p^2 ∧ x*(n-x) = p*q+1
  have more : 3 * B.card < 3 * S.card := lt_of_le_of_lt (bound n hn) (keep n hn)
  have miss : ¬ S ⊆ B := fun h => more.not_ge (Nat.mul_le_mul_left 3 (card_le_card h))
  obtain ⟨x, hx, hout⟩ := Set.not_subset.mp (show ¬ (S : Set ℕ) ⊆ (B : Set ℕ) from miss)
  obtain ⟨hX, hr⟩ := mem_filter.mp (show x ∈ S from hx)
  obtain ⟨hi, hpair⟩ := mem_filter.mp hX
  obtain ⟨hl, hu⟩ := mem_Ico.mp hi
  refine ⟨x, n-x, by omega, by omega, by omega, hpair.1, hpair.2, ?_⟩
  have hz : 1 < x*(n-x)-1 := by
    have h := Nat.mul_le_mul_left x (show 1 ≤ n-x by omega)
    have h' := Nat.mul_le_mul_right (n-x) hl
    omega
  by_contra hc
  obtain ⟨p,q,hp,hq,hpq,hlt,he⟩ := balanced hz hc hr
  exact hout (show x ∈ B from mem_filter.mpr ⟨hX, p,q,hp,hq,hpq,hlt, by omega⟩)

end OMA.R_oeis_a220431_R1_H2_R2
