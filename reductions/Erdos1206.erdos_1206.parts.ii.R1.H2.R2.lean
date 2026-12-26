import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1

namespace OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R2

open scoped Classical

/-- Diagonal compactness for rows with finite coordinate ranges. Each
prefix of the limit occurs in a row long enough to certify that prefix. -/
def H1 : Prop :=
  ∀ (B : ℕ → ℕ) (u : ℕ → ℕ → ℕ), (∀ n i : ℕ, u n i ≤ B i) →
    ∃ f : ℕ → ℕ, ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ ∀ i : ℕ, i < m → f i = u n i

/-- Finite packing problem. Only the first n entries matter. The bound
on the ith entry prevents the points from drifting to the far end.
Only pairs in increasing index order (including the diagonal) are tested. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, ∃ u : ℕ → ℕ,
    (∀ i : ℕ, i < n → u i ≤ K * (i + 1)) ∧
    (∀ i j : ℕ, i < j → j < n → u i < u j) ∧
    ∀ i j k l : ℕ, i ≤ j → j < n → k ≤ l → l < n →
      u i ^ 3 + u j ^ 3 = u k ^ 3 + u l ^ 3 → i = k

theorem main : H1 → H2 → OMA.R_Erdos1206_erdos_1206_parts_ii_R1.H2 := by
  intro compact pack
  obtain ⟨K, hK, rows⟩ := pack
  choose u bound inc unique using rows
  obtain ⟨f, hf⟩ := compact (fun i => K * (i + 1))
    (fun n i => if i < n then u n i else 0) (by
      intro n i
      split
      · exact bound n i ‹_›
      · exact Nat.zero_le _)
  have agree (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ ∀ i : ℕ, i < m → f i = u n i := by
    obtain ⟨n, hn, he⟩ := hf m
    exact ⟨n, hn, fun i hi => (he i hi).trans (if_pos (lt_of_lt_of_le hi hn))⟩
  have mono : StrictMono f := by
    intro i j hij
    obtain ⟨n, hn, he⟩ := agree (j + 1)
    rw [he i (by omega), he j (by omega)]
    exact inc n i j hij hn
  have ordered (i j k l : ℕ) (hij : i ≤ j) (hkl : k ≤ l)
      (eq : f i ^ 3 + f j ^ 3 = f k ^ 3 + f l ^ 3) :
      f i = f k ∧ f j = f l := by
    obtain ⟨n, hn, he⟩ := agree (j + l + 1)
    have e : i = k := by
      apply unique n i j k l hij (by omega) hkl (by omega)
      rwa [he i (by omega), he j (by omega), he k (by omega), he l (by omega)] at eq
    subst k
    exact ⟨rfl, Nat.pow_left_injective (by decide : 3 ≠ 0) (Nat.add_left_cancel eq)⟩
  refine ⟨Set.range f, ?_, 2 * K, 2 * K, by omega, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ eq
    rcases le_total i j with a | a <;> rcases le_total k l with b | b
    · exact Or.inl (ordered i j k l a b eq)
    · rw [add_comm (f k ^ 3)] at eq
      exact Or.inr (ordered i j l k a b eq)
    · rw [add_comm (f i ^ 3)] at eq
      exact Or.inr (ordered j i k l a b eq).symm
    · rw [add_comm (f i ^ 3), add_comm (f k ^ 3)] at eq
      exact Or.inl (ordered j i l k a b eq).symm
  · intro N hN
    let s := (Finset.range N).filter (· ∈ Set.range f)
    have next : N ≤ K * (s.card + 1) := by
      by_contra! bad
      have sub : (Finset.range (s.card + 1)).image f ⊆ s := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have h := Finset.mem_range.mp hi
        obtain ⟨n, hn, he⟩ := agree (i + 1)
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, i, rfl⟩
        rw [he i (by omega)]
        exact lt_of_le_of_lt ((bound n i hn).trans (Nat.mul_le_mul_left K h)) bad
      have hc := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ mono.injective, Finset.card_range] at hc
      omega
    change N ≤ 2 * K * s.card
    rw [Nat.mul_add, Nat.mul_one] at next
    rw [mul_assoc]
    omega

end OMA.R_Erdos1206_erdos_1206_parts_ii_R1_H2_R2
