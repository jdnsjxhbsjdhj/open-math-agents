import OMAReductions.R_Erdos388_erdos_388_variants_general_R1

/-!
Above the multiplier threshold, an extra right factor would already
outweigh the multiplier. Separate the remaining integral point problem
for each pair of degrees from uniform control of the larger degree.
-/

namespace OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ m k : ℕ, (m + 1) ^ k ≤ (∏ i ∈ Icc 1 k, (m + i)) ∧
    (∏ i ∈ Icc 1 k, (m + i)) ≤ (m + k) ^ k

def H2 : Prop :=
  ∀ a b k l : ℕ, 0 < a → 0 < b → 2 < l → l ≤ k →
    ∃ C : ℕ, ∀ x y : ℕ, x + k ≤ y →
      a * (∏ i ∈ Icc 1 k, (x + i)) = b * (∏ j ∈ Icc 1 l, (y + j)) → y ≤ C

def H3 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → ∃ K : ℕ, ∀ x k y l : ℕ,
    2 < l → l ≤ k → x + k ≤ y → a ≤ y → l < y →
    (∀ p ∈ (∏ j ∈ Icc 1 l, (y + j)).primeFactors, p ≤ y) →
    a * (∏ i ∈ Icc 1 k, (x + i)) = b * (∏ j ∈ Icc 1 l, (y + j)) → k ≤ K

section Proof

theorem product_bounds : H1 := by
  intro m k
  have hc : (Icc 1 k).card = k := by simp
  constructor
  · calc
      _ = ∏ _i ∈ Icc 1 k, (m + 1) := by rw [prod_const, hc]
      _ ≤ _ := prod_le_prod' fun i hi => Nat.add_le_add_left (mem_Icc.mp hi).1 m
  · calc
      _ ≤ ∏ _i ∈ Icc 1 k, (m + k) :=
        prod_le_prod' fun i hi => Nat.add_le_add_left (mem_Icc.mp hi).2 m
      _ = _ := by rw [prod_const, hc]

theorem main : H1 → H2 → H3 → OMA.R_Erdos388_erdos_388_variants_general_R1.H2 := by
  intro bounds fixed uniform a b ha hb
  obtain ⟨K, hK⟩ := uniform a b ha hb
  have localBound : ∀ k l : ℕ, ∃ C : ℕ, ∀ x y : ℕ, 2 < l → l ≤ k → x + k ≤ y →
      a * (∏ i ∈ Icc 1 k, (x + i)) = b * (∏ j ∈ Icc 1 l, (y + j)) → y ≤ C := by
    intro k l
    by_cases h : 2 < l ∧ l ≤ k
    · obtain ⟨C, hc⟩ := fixed a b k l ha hb h.1 h.2
      exact ⟨C, fun x y _ _ => hc x y⟩
    · exact ⟨0, fun _ _ hl hk => (h ⟨hl, hk⟩).elim⟩
  choose C hC using localBound
  let M := (Iic K).sup fun k => (Iic K).sup (C k)
  apply ((Set.finite_Iic M).prod ((Set.finite_Iic K).prod
    ((Set.finite_Iic M).prod (Set.finite_Iic K)))).subset
  rintro ⟨x,k,y,l⟩ ⟨_, hl, hxy, hay, hly, hp, he⟩
  have hlk : l ≤ k := by
    by_contra! h
    have bad : a * (∏ i ∈ Icc 1 k, (x + i)) < b * (∏ j ∈ Icc 1 l, (y + j)) := by
      calc
        _ ≤ a * (y + 1) ^ k := Nat.mul_le_mul_left a ((bounds x k).2.trans
          (Nat.pow_le_pow_left (by omega) k))
        _ < (y + 1) * (y + 1) ^ k := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
        _ = (y + 1) ^ (k + 1) := (pow_succ' _ _).symm
        _ ≤ (y + 1) ^ l := Nat.pow_le_pow_right (by omega) h
        _ ≤ _ := (bounds y l).1.trans (Nat.le_mul_of_pos_left _ hb)
    exact bad.ne he
  have hk := hK x k y l hl hlk hxy hay hly hp he
  have hlK := hlk.trans hk
  have hy : y ≤ M := (hC k l x y hl hlk hxy he).trans
    ((le_sup (f := C k) (mem_Iic.mpr hlK)).trans
      (le_sup (f := fun t => (Iic K).sup (C t)) (mem_Iic.mpr hk)))
  exact ⟨show x ≤ M by omega, hk, hy, hlK⟩

end Proof

end OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R2
