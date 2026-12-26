import OMAReductions.R_Erdos388_erdos_388_R1_H2_R2

namespace OMA.R_Erdos388_erdos_388_R1_H2_R2_H3_R1

private theorem small_start (k m s : ℕ) (hk : 0 < k) (hs : 4*s ≤ k)
    (h : (m+1)^(k-s) ≤ k^k) : (m+1)^3 ≤ k^4 := by
  apply le_of_pow_le_pow_left₀ hk.ne' (by omega : 0 ≤ k^4)
  calc
    ((m+1)^3)^k = (m+1)^(3*k) := by rw [pow_mul]
    _ ≤ (m+1)^((k-s)*4) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((m+1)^(k-s))^4 := pow_mul _ _ _
    _ ≤ (k^k)^4 := Nat.pow_le_pow_left h _
    _ = (k^4)^k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k]

private theorem gap (k m d A : ℕ) (hk : (A+2)^6 < k)
    (hm : (m+1)^3 ≤ k^4) (hd : k^3 < (m+d)^2) : (A+1)*k < d := by
  by_contra! h
  have ha : m+d ≤ (A+2) * max (m+1) k := by
    calc
      _ ≤ max (m+1) k + (A+1) * max (m+1) k :=
        Nat.add_le_add (by omega) (h.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))
      _ = _ := by ring
  have hb : (max (m+1) k)^3 ≤ k^4 := by
    rcases le_total (m+1) k with h' | h'
    · rw [max_eq_right h']
      exact Nat.pow_le_pow_right (by omega) (by decide)
    · rwa [max_eq_left h']
  have bad : k^9 < k^9 := calc
    k^9 = (k^3)^3 := by ring
    _ < ((m+d)^2)^3 := Nat.pow_lt_pow_left hd (by decide)
    _ = (m+d)^6 := by ring
    _ ≤ ((A+2) * max (m+1) k)^6 := Nat.pow_le_pow_left ha _
    _ = (A+2)^6 * ((max (m+1) k)^3)^2 := by ring
    _ ≤ k * (k^4)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hb _)
    _ = k^9 := by ring
  exact (lt_irrefl _ bad)

/-- The elementary deletion estimate. For each prime in S delete a term
with maximal valuation. The remaining product divides k! by counting
multiples of each prime power relative to the deleted index. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (S : Finset ℕ),
    (∀ i ∈ Finset.Icc 1 k, ∀ p : ℕ, p.Prime → p ∣ m+i → p ∈ S) →
    (m+1)^(k-S.card) ≤ k^k

/-- A weak consequence of the prime counting function being sublinear. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
    4 * ((Finset.Icc 1 ((A+1)*k)).filter Nat.Prime).card ≤ k

/-- It suffices to control any one tail of the displacement ratio.
The constant A may be chosen as large as needed. -/
def H3 : Prop :=
  ∃ A B : ℕ, ∀ k l D m : ℕ, 3 < l → l < k → A*k < D →
    k^3 < (m+D+l)^2 →
    (∏ i ∈ Finset.Icc 1 k, (m+i)) = (∏ j ∈ Finset.Icc 1 l, (m+D+j)) →
    k / k.gcd l ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos388_erdos_388_R1_H2_R2.H3 := by
  rintro del density ⟨A, B, far⟩
  obtain ⟨N, count⟩ := density A
  refine ⟨max B (max N ((A+2)^6)), ?_⟩
  intro k l D m hl lt sep size _ dvd single
  by_cases small : k ≤ max N ((A+2)^6)
  · exact (Nat.div_le_self _ _).trans (small.trans (le_max_right _ _))
  have eqn : (∏ i ∈ Finset.Icc 1 k, (m+i)) = ∏ j ∈ Finset.Icc 1 l, (m+D+j) := by
    apply (EqualBlocks.block_eq_iff_binomial lt.le).mpr
    have h := Set.ext_iff.mp single m
    exact h.mpr rfl
  let S := (Finset.Icc 1 (D+l)).filter Nat.Prime
  have bound : (m+1)^(k-S.card) ≤ k^k := by
    apply del
    intro i hi p hp hpi
    obtain ⟨j, hj, hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp (hpi.trans (dvd i hi))
    have := Finset.mem_Icc.mp hi
    have := Finset.mem_Icc.mp hj
    have ple := Nat.le_of_dvd (by omega : 0 < D+j-i) hdiv
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, by omega⟩, hp⟩
  have wide : (A+1)*k < D+l := by
    by_contra! h
    have sub : S ⊆ (Finset.Icc 1 ((A+1)*k)).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h)
    have hc := count k (by omega)
    have hs := Finset.card_le_card sub
    have hm := small_start k m S.card (by omega) (by omega) bound
    rw [Nat.add_assoc] at size
    exact (not_lt_of_ge h) (gap k m (D+l) A (by omega) hm size)
  rw [Nat.add_mul, one_mul] at wide
  exact (far k l D m hl lt (by omega) size eqn).trans (le_max_left _ _)

end OMA.R_Erdos388_erdos_388_R1_H2_R2_H3_R1
