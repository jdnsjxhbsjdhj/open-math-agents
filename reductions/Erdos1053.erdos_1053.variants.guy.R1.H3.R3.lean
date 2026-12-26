import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1

/-!
For a fixed number of prime factors, consider the gap between k and the
abundancy indices of deficient odd squares (relative to k). Removing p²
from a solution keeps it in this class and makes the index strictly smaller.
A gap of 1/D will force every full prime power in the solution to be at
most (2kD)².
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R3

/-- Bound only the number of distinct primes, with no restriction on
their sizes or multiplicities. -/
def H1 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → Odd k → ∃ r : ℕ, ∀ (n : ℕ),
    Nat.IsPerfectFor n 1 k → Odd n → IsSquare n → n.primeFactors.card ≤ r

/-- One-sided separation of abundancy indices for odd squares of bounded
support. The inequality clears the denominators in k - σ(m)/m ≥ 1/D.
This is a finite-product limit problem. A prime tending to infinity gives
a limiting factor 1. A fixed odd prime with growing exponent gives p/(p-1),
whose even denominator cannot cancel against the odd numerators of the
other limiting factors. -/
def H2 : Prop :=
  ∀ (k r : ℕ), 3 ≤ k → Odd k → ∃ D : ℕ, 0 < D ∧ ∀ (m : ℕ),
    Odd m → IsSquare m → m.primeFactors.card ≤ r → σ 1 m < k * m →
      D * σ 1 m + m ≤ D * (k * m)

section Proof

private theorem truncate_sigma {p c : ℕ} (e : ℕ) (hp : p.Prime) (hc : Nat.Coprime p c) :
    σ 1 (p^(e+2) * c) = p^2 * σ 1 (p^e * c) + (p+1) * σ 1 c := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
      sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
      geom_sum_succ, geom_sum_succ]
  ring

private theorem bound_power {n k p e c D : ℕ}
    (hn : 0 < n) (hk : 3 ≤ k) (h : σ 1 n = k * n)
    (hp : p.Prime) (hc : Nat.Coprime p c) (he : n = p^(e+2) * c)
    (gap : σ 1 (p^e * c) < k * (p^e * c) →
      D * σ 1 (p^e * c) + p^e * c ≤ D * (k * (p^e * c))) :
    p^(e+2) ≤ (2*k*D)^2 := by
  let m := p^e * c
  have hm : n = p^2 * m := by rw [he, pow_add]; unfold m; ring
  have hsum : k * n = p^2 * σ 1 m + (p+1) * σ 1 c := by
    rw [← h, he]
    exact truncate_sigma e hp hc
  have hprod : (∑ i ∈ range (e+2+1), p^i) * σ 1 c = k * n := by
    rw [← h, he, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _),
      sigma_one_apply_prime_pow hp]
  have hpos : 0 < σ 1 c := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hprod
    exact (Nat.mul_pos (by omega : 0 < k) hn).ne hprod
  have hlt : σ 1 m < k * m := by
    apply Nat.lt_of_mul_lt_mul_left (a := p^2)
    calc
      p^2 * σ 1 m < k * n := by
        rw [hsum]
        exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hpos)
      _ = p^2 * (k * m) := by rw [hm]; ring
  have hnle : n ≤ D * ((p+1) * σ 1 c) := by
    have hg : D * σ 1 m + m ≤ D * (k * m) := gap hlt
    apply Nat.le_of_add_le_add_left (a := D * (p^2 * σ 1 m))
    calc
      D * (p^2 * σ 1 m) + n = p^2 * (D * σ 1 m + m) := by rw [hm]; ring
      _ ≤ p^2 * (D * (k * m)) := Nat.mul_le_mul_left _ hg
      _ = D * (k * n) := by rw [hm]; ring
      _ = _ := by rw [hsum, mul_add]
  have hpow : p^(e+2) ≤ (2*k*D) * p := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      p^(e+2) * σ 1 c ≤ (∑ i ∈ range (e+2+1), p^i) * σ 1 c := by
        rw [sum_range_succ]
        exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      _ = k * n := hprod
      _ ≤ k * (D * ((p+1) * σ 1 c)) := Nat.mul_le_mul_left _ hnle
      _ ≤ k * (D * ((2*p) * σ 1 c)) := by
        have := hp.two_le
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by ring
  have hsmall : p ≤ 2*k*D := by
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    rw [← pow_two]
    exact (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ e+2)).trans hpow
  rw [pow_two]
  exact hpow.trans (Nat.mul_le_mul_left _ hsmall)

theorem main : H1 → H2 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1.H3 := by
  intro h1 h2 k hk ho
  obtain ⟨r, hr⟩ := h1 k hk ho
  obtain ⟨D, hD, gap⟩ := h2 k r hk ho
  refine (Set.finite_Iic (((2*k*D)^2)^r)).subset ?_
  rintro n ⟨hn, hodd, hsq⟩
  have hn0 : n ≠ 0 := hn.1.ne'
  have hsig : σ 1 n = k * n := by simpa [Nat.IsPerfectFor] using hn.2
  have hcard := hr n hn hodd hsq
  have hb (p : ℕ) (hp : p ∈ n.primeFactors) : p ^ n.factorization p ≤ (2*k*D)^2 := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := (hprime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hp)
    obtain ⟨x, hx⟩ := hsq
    have hx0 : x ≠ 0 := by intro hz; simp [hx, hz] at hn0
    have hexp : n.factorization p = x.factorization p + x.factorization p := by
      rw [hx, Nat.factorization_mul hx0 hx0, Finsupp.add_apply]
    obtain ⟨a, ha⟩ : ∃ a : ℕ, x.factorization p = a + 1 :=
      ⟨x.factorization p - 1, by omega⟩
    have he : n.factorization p = a+a+2 := by omega
    let c := ordCompl[p] n
    have hc : IsSquare c := by
      refine ⟨ordCompl[p] x, ?_⟩
      unfold c
      rw [hx, Nat.ordCompl_mul]
    have hdecomp : n = p^(a+a+2) * c := by
      rw [← he]
      exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    rw [he]
    apply bound_power hn.1 hk hsig hprime (Nat.coprime_ordCompl hprime hn0) hdecomp
    have hd : p^(a+a) * c ∣ n := by
      rw [hdecomp, pow_add p (a+a) 2]
      exact mul_dvd_mul_right (dvd_mul_right _ _) _
    apply gap _ (Odd.of_dvd_nat hodd hd) _ ((card_le_card (Nat.primeFactors_mono hd hn0)).trans hcard)
    rw [pow_add]
    exact IsSquare.mul ⟨p^a, rfl⟩ hc
  change n ≤ ((2*k*D)^2)^r
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn0).symm
    _ ≤ ∏ _p ∈ n.primeFactors, (2*k*D)^2 := prod_le_prod' hb
    _ = ((2*k*D)^2)^n.primeFactors.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hD) 2) hcard

end Proof

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H3_R3
