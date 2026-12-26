import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1

namespace OMA.R_Erdos423_erdos_423_R1_H3_R1_H2_R1

open Erdos423 Finset

/-- Greedy closure. A block sum cannot be skipped once its last term is chosen. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsHofstadterSeq a → ∀ i j : ℕ, 1 ≤ i → i < j →
    ∃ r : ℕ, 1 ≤ r ∧ a r = ∑ t ∈ Icc i j, a t

/-- A finite enlargement of any fixed list of lengths covers at least half
of the remaining exceptions, uniformly on sufficiently long initial intervals. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsHofstadterSeq a →
  let missed (L X : ℕ) : Finset ℕ := by
    classical
    exact (Icc 1 X).filter fun x => ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧
      j + 1 ≤ i + L ∧ x = ∑ t ∈ Icc i j, a t
  ∀ L : ℕ, 2 ≤ L →
    ∃ B N : ℕ, L < B ∧ ∀ X : ℕ, N ≤ X →
      2 * (missed B X).card ≤ (missed L X).card

theorem main : H1 → H2 → OMA.R_Erdos423_erdos_423_R1_H3_R1.H2 := by
  classical
  intro close halve a ha m hm
  let missed (L X : ℕ) : Finset ℕ := by
    classical
    exact (Icc 1 X).filter fun x => ¬ ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧
      j + 1 ≤ i + L ∧ x = ∑ t ∈ Icc i j, a t
  have sieve : ∀ d : ℕ, ∃ L N : ℕ, 2 ≤ L ∧ ∀ X : ℕ, N ≤ X →
      (d + 1) * (missed L X).card ≤ X := by
    intro d
    induction d with
    | zero =>
      refine ⟨2, 0, le_rfl, fun X _ => ?_⟩
      simpa [Nat.card_Icc] using
        (card_le_card (show missed 2 X ⊆ Icc 1 X from filter_subset _ _))
    | succ d ih =>
      obtain ⟨L, N, hL, bound⟩ := ih
      obtain ⟨B, M, hB, step⟩ := halve a ha L hL
      refine ⟨B, max N M, by omega, fun X hX => ?_⟩
      calc
        _ ≤ ((d + 1) * 2) * (missed B X).card :=
          Nat.mul_le_mul_right _ (by omega)
        _ ≤ X := by
          rw [Nat.mul_assoc]
          exact (Nat.mul_le_mul_left _ (step X (by omega))).trans (bound X (by omega))
  obtain ⟨L, N, _, bound⟩ := sieve m
  refine ⟨N, fun k hk => ?_⟩
  let n := 2 ^ k
  let X := n + n / m
  have hn : k < n := Nat.lt_two_pow_self
  have hb := bound X (hk.trans (hn.le.trans (Nat.le_add_right _ _)))
  have hx : m * X ≤ (m + 1) * n := by
    unfold X
    rw [Nat.mul_add, Nat.add_mul, one_mul]
    exact Nat.add_le_add_left (Nat.mul_div_le n m) _
  suffices h : a n ≤ X from (Nat.mul_le_mul_left m h).trans hx
  by_contra! h
  have sub : Icc 1 X ⊆ missed L X ∪ (Ico 1 n).image a := by
    intro x hmem
    apply mem_union.mpr
    by_cases hx' : x ∈ missed L X
    · exact Or.inl hx'
    right
    unfold missed at hx'
    rw [mem_filter, and_iff_right hmem, not_not] at hx'
    obtain ⟨i, j, hi, hij, _, he⟩ := hx'
    obtain ⟨r, hr, her⟩ := close a ha i j hi hij
    have heq := her.trans he.symm
    exact mem_image.mpr ⟨r, mem_Ico.mpr ⟨hr,
      (IsHofstadterSeq.lt_iff_lt ha hr (by omega : 1 ≤ n)).mp
        (by rw [heq]; exact lt_of_le_of_lt (mem_Icc.mp hmem).2 h)⟩, heq⟩
  have hc := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [Nat.card_Icc, Nat.card_Ico] at hc
  have hd : n < (n / m + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  rw [Nat.mul_comm (m + 1), Nat.mul_add, Nat.mul_one] at hb
  have finish : ∀ u q c : ℕ, 0 < u → u + q + 1 - 1 ≤ c + (u - 1) →
      u < (q + 1) * m → c * m + c ≤ u + q → False := by
    intro u q c hu hcount hdiv hbound
    have hq : q + 1 ≤ c := by omega
    have hmul := Nat.mul_le_mul_right m hq
    omega
  exact finish n (n / m) (missed L X).card (Nat.zero_le k |>.trans_lt hn) hc hd hb

end OMA.R_Erdos423_erdos_423_R1_H3_R1_H2_R1
