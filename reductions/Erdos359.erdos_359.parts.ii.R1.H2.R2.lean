import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1

namespace OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R2

open Finset

/-- Greedy coverage, including singleton blocks. Induct on k and apply
minimality of the next term to each integer strictly inside the new gap. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ k m : ℕ, 1 ≤ m → m ≤ A k →
    ∃ a d : ℕ, a ≤ k ∧ m = ∑ i ∈ Icc a (a + d), A i

/-- A lower bound for the complement of long block sums at an adjustable
cutoff. This concerns the value interval [1,X] without an index threshold. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 → ∀ r : ℕ, 1 ≤ r →
    ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∃ (L : ℕ) (S : Finset ℕ), L ^ (3*(r+1)) ≤ X ∧
      X ≤ L * S.card ∧ ∀ m ∈ S, m ∈ Icc 1 X ∧
        ∀ a d : ℕ, L ≤ d → m ≠ ∑ i ∈ Icc a (a + d), A i

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_parts_ii_R1.H2 := by
  classical
  intro cover sieve A hA r hr
  obtain ⟨N, hN⟩ := sieve A hA r hr
  refine ⟨max N (2 ^ (3*(r+1))), ?_⟩
  intro k hk
  have hkA : k ≤ A k := hA.2.1.id_le k
  have hlarge := (le_max_right N (2 ^ (3*(r+1)))).trans hk
  obtain ⟨L, S, hL, hmiss, hS⟩ := hN (A k) (((le_max_left _ _).trans hk).trans hkA)
  let f : ℕ × ℕ → ℕ := fun p => ∑ i ∈ Icc p.1 (p.1 + p.2), A i
  have hsub : S ⊆ ((range (k+1)) ×ˢ (range L)).image f := by
    intro m hm
    obtain ⟨hm', hn⟩ := hS m hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm'
    obtain ⟨a, d, ha, he⟩ := cover A hA k m hl hu
    have hd : d < L := lt_of_not_ge fun h => hn a d h he
    exact mem_image.mpr ⟨(a,d), mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ha), mem_range.mpr hd⟩, he.symm⟩
  have hc : S.card ≤ (k+1)*L := by
    simpa only [card_product, card_range] using (card_le_card hsub).trans card_image_le
  have hkpos : 0 < k := lt_of_lt_of_le (by positivity) hlarge
  have hb : A k ≤ (2 * L^2) * k := calc
    A k ≤ L * ((k+1)*L) := hmiss.trans (Nat.mul_le_mul_left _ hc)
    _ ≤ L * ((2*k)*L) := by gcongr; omega
    _ = _ := by ring
  have haux : (2 * L^2) ^ (r+1) ≤ A k := by
    by_cases h : L ≤ 1
    · have ht : 2 * L^2 ≤ 2 := by interval_cases L <;> decide
      exact (Nat.pow_le_pow_left ht _).trans ((Nat.pow_le_pow_right
        (by decide : 0 < 2) (by omega : r+1 ≤ 3*(r+1))).trans (hlarge.trans hkA))
    · calc
        (2 * L^2) ^ (r+1) ≤ (L * L^2) ^ (r+1) := by gcongr; omega
        _ = L ^ (3*(r+1)) := by rw [pow_mul]; ring
        _ ≤ A k := hL
  apply le_of_mul_le_mul_right _ (hkpos.trans_le hkA)
  calc
    A k ^ r * A k = A k ^ (r+1) := (pow_succ _ _).symm
    _ ≤ ((2 * L^2) * k) ^ (r+1) := Nat.pow_le_pow_left hb _
    _ = k ^ (r+1) * (2 * L^2) ^ (r+1) := by rw [mul_pow, mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ haux

end OMA.R_Erdos359_erdos_359_parts_ii_R1_H2_R2
