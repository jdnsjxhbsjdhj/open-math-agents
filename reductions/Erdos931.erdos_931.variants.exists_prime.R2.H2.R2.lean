import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R2

open Finset

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R2

/-- The finite initial prime gap check. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 10000 → ∃ p ∈ Icc n (n + 39), p.Prime


/-- In a long prime gap, a smooth right block whose primes are all
reachable must force an extra prime into the shortest covering prefix. -/
def H2 : Prop :=
  ∀ n d k : ℕ, 10000 < n → 38 < d → d < n → k ∈ Icc 3 d →
    (∀ p ∈ Icc n (n+d), ¬p.Prime) →
    let P := (∏ j ∈ Icc 1 k, (n+d+j)).primeFactors
    (∀ j ∈ Icc 1 k, ∀ p : ℕ, p.Prime → p ∣ n+d+j → p < d+j) →
    let r := max k (P.sup fun p => p - n % p)
    r ≤ d →
    ∃ q : ℕ, q.Prime ∧ q - n % q ≤ r ∧ q ∉ P

lemma first_hit (n p : ℕ) (hp : 0 < p) :
    0 < p - n % p ∧ p ∣ n + (p - n % p) := by
  have h := Nat.mod_lt n hp
  refine ⟨by omega, ⟨n / p + 1, ?_⟩⟩
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.mod_add_div n p
  omega

lemma hit_le (n p i : ℕ) (hi : 0 < i) (h : p ∣ n+i) :
    p - n % p ≤ i := by
  have hd : p ∣ n % p + i := by
    have he : n % p + i = n+i - p * (n/p) := by
      have := Nat.mod_add_div n p
      omega
    rw [he]
    exact Nat.dvd_sub h (dvd_mul_right _ _)
  have := Nat.le_of_dvd (by omega : 0 < n % p + i) hd
  omega

lemma gap (small : H1) (large : H2) (n d k l : ℕ) (hd : 38 < d)
    (hk : k ∈ Icc 3 d) (hl : l ∈ Icc k d)
    (he : (∏ i ∈ Icc 1 l, (n+i)).primeFactors =
      (∏ j ∈ Icc 1 k, (n+d+j)).primeFactors) :
    ∃ p ∈ Icc n (n+d), p.Prime := by
  by_cases hn : n ≤ 10000
  · obtain ⟨p, hp, hpr⟩ := small n hn
    obtain ⟨a,b⟩ := mem_Icc.mp hp
    exact ⟨p, mem_Icc.mpr ⟨a, by omega⟩, hpr⟩
  by_cases hdn : n ≤ d
  · obtain ⟨p, hp, a, b⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    exact ⟨p, mem_Icc.mpr ⟨a.le, by omega⟩, hp⟩
  by_contra h
  push Not at h
  let P := (∏ j ∈ Icc 1 k, (n+d+j)).primeFactors
  have hit (p : ℕ) (hp : p ∈ P) : ∃ i ∈ Icc 1 l, p ∣ n+i := by
    change p ∈ (∏ j ∈ Icc 1 k, (n+d+j)).primeFactors at hp
    rw [← he, Nat.mem_primeFactors] at hp
    exact (hp.1.prime.dvd_finsetProd_iff _).mp hp.2.1
  obtain ⟨hkl,hld⟩ := mem_Icc.mp hl
  have bound : max k (P.sup fun p => p - n % p) ≤ l := by
    refine max_le hkl (Finset.sup_le fun p hp => ?_)
    obtain ⟨i, hi, hpi⟩ := hit p hp
    exact (hit_le n p i (mem_Icc.mp hi).1 hpi).trans (mem_Icc.mp hi).2
  have smooth (j : ℕ) (hj : j ∈ Icc 1 k) (p : ℕ) (hp : p.Prime)
      (hdv : p ∣ n+d+j) : p < d+j := by
    have hm : p ∈ P := Nat.mem_primeFactors.mpr
      ⟨hp, hdv.trans (dvd_prod_of_mem (fun t => n+d+t) hj),
        prod_ne_zero_iff.mpr fun t _ => by omega⟩
    obtain ⟨i, hi, hpi⟩ := hit p hm
    obtain ⟨a,b⟩ := mem_Icc.mp hi
    have := (mem_Icc.mp hj).1
    have := Nat.le_of_dvd (by omega : 0 < n+d+j - (n+i)) (Nat.dvd_sub hdv hpi)
    omega
  obtain ⟨q, hq, hle, hmiss⟩ :=
    large n d k (by omega) hd (by omega) hk h smooth (bound.trans hld)
  obtain ⟨ha,hb⟩ := first_hit n q hq.pos
  apply hmiss
  rw [← he, Nat.mem_primeFactors]
  exact ⟨hq, hb.trans (dvd_prod_of_mem (fun i => n+i)
    (mem_Icc.mpr ⟨ha, hle.trans bound⟩)), prod_ne_zero_iff.mpr fun i _ => by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R2.H2 := by
  intro small large d hd k hk
  dsimp only
  intro D hD hns
  have hpos : 0 < (D : ℤ) := by exact_mod_cast Nat.pos_of_mem_divisors hD
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hpos hns
  have hx := ha.1
  have hy := ha.2.1
  refine ⟨a.x.toNat, a.y.toNat, by omega, by omega, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg ha.x_pos.le, Int.toNat_of_nonneg hy.le]
    exact a.prop
  intro u hu v hv huv
  let b := Pell.Solution₁.mk (d := (D : ℤ)) u v huv
  have bx : 1 < b.x := by
    change 1 < (u : ℤ)
    have := (mem_Icc.mp hu).1
    omega
  have bypos : 0 < b.y := by
    change 0 < (v : ℤ)
    have := (mem_Icc.mp hv).1
    omega
  let S := insert 2 (∏ j ∈ Icc 0 k, (d - 1 + j)).primeFactors
  have hs (p : ℕ) (hp : p ∈ S) : p.Prime := by
    rcases mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact (Nat.mem_primeFactors.mp hp).1
  obtain ⟨E,T,hE,hT⟩ :=
    OMA.R_Erdos931_erdos_931_variants_exists_prime_R2.exists_index_certificate b bx bypos S hs
  have him (j : ℕ) : ((⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ))^j).im = (b^j).y := by
    change ((b : ℤ√(D : ℤ))^j).im = _
    rw [← (SubmonoidClass.coe_pow b j : (↑(b ^ j) : ℤ√(D : ℤ)) = _)]
    rfl
  simp only [him]
  refine ⟨E,T,hE,hT,?_⟩
  intro e _ _ l hl he
  exact gap small large _ d k l hd hk hl he

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R2
