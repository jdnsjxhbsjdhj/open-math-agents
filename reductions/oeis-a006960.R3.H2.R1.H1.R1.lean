import OMAReductions.R_oeis_a006960_R3_H2_R1

-- Reduction oeis-a006960.R3.H2.R1.H1.R1 of step oeis-a006960.R3.H2.R1.H1
-- Credit: @MacChan1203

namespace OMA.R_oeis_a006960_R3_H2_R1_H1_R1

open OMA.S_oeis_a006960
open OMA.R_oeis_a006960_R3 (ofDigits_column)

/- Separate the two alignments of the preceding addition. An overflow
shifts the reflection axis by half a column. In each alignment the
remaining orbit question concerns only three consecutive raw sums.
For instance 13783 has the block 11,14,11. The orbit restriction matters
because the isolated high column of 151 supplies no such block. -/
def H1 : Prop :=
  ∀ k : ℕ,
    let p := revAdd^[k] 196
    let n := revAdd p
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    n < 10 ^ (Nat.digits 10 p).length →
    revAdd n < 10 ^ L → (∃ j < L, 10 ≤ s j) →
    s 0 ≤ 4 → (∀ i < L, s i ≤ 4 ∨ 10 ≤ s i ∧ s i ≤ 14) →
    ∃ t : ℕ, t + 2 < L ∧ 10 ≤ s t ∧
      (s (t + 1) = 4 ∨ s (t + 1) = 14) ∧ 10 ≤ s (t + 2)

def H2 : Prop :=
  ∀ k : ℕ,
    let p := revAdd^[k] 196
    let n := revAdd p
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    10 ^ (Nat.digits 10 p).length ≤ n →
    revAdd n < 10 ^ L → (∃ j < L, 10 ≤ s j) →
    s 0 ≤ 4 → (∀ i < L, s i ≤ 4 ∨ 10 ≤ s i ∧ s i ≤ 14) →
    ∃ t : ℕ, t + 2 < L ∧ 10 ≤ s t ∧
      (s (t + 1) = 4 ∨ s (t + 1) = 14) ∧ 10 ≤ s (t + 2)


-- A high column generates a carry regardless of lower columns.
lemma high_column (a b i : ℕ)
    (h : 10 ≤ a / 10 ^ i % 10 + b / 10 ^ i % 10) :
    (a + b) / 10 ^ (i + 1) - (a / 10 ^ (i + 1) + b / 10 ^ (i + 1)) = 1 := by
  have lo := Nat.div_add_div_le_add_div (x := a) (y := b) (z := 10 ^ i)
  have hi : (a + b) / 10 ^ (i + 1) ≤ a / 10 ^ (i + 1) + b / 10 ^ (i + 1) + 1 := by
    rw [Nat.add_div (Nat.pow_pos_iff.mpr (Or.inl (by decide : 0 < 10)))]
    split <;> omega
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul] at hi ⊢
  omega

theorem main : H1 → H2 → OMA.R_oeis_a006960_R3_H2_R1.H1 := by
  intro h1 h2 k
  cases k with
  | zero =>
    dsimp only [Function.iterate_zero_apply]
    intro _ _ outer
    change 196 % 10 + _ ≤ 4 at outer
    omega
  | succ k =>
    simp only [Function.iterate_succ_apply']
    let p := revAdd^[k] 196
    let n := revAdd p
    let L := (Nat.digits 10 n).length
    let s := fun i : ℕ => n / 10 ^ i % 10 + n / 10 ^ (L - 1 - i) % 10
    let c := fun i : ℕ => revAdd n / 10 ^ i - (n / 10 ^ i + reverse n / 10 ^ i)
    change revAdd n < 10 ^ L → (∃ j < L, 10 ≤ s j) →
      s 0 ≤ 4 → (∀ i < L, s i ≤ 4 ∨ 9 ≤ s i ∧ s i ≤ 14) →
      (∀ i < L, s i ≠ 9) →
      ∃ i < L, ((s i = 4 ∨ s i = 14) ∧ c i = 1 ∧ c (L - 1 - i) = 1)
    intro width high outer bands noNine
    have clean : ∀ i < L, s i ≤ 4 ∨ 10 ≤ s i ∧ s i ≤ 14 := by
      intro i hi
      have := bands i hi
      have hn := noNine i hi
      omega
    have block : ∃ t : ℕ, t + 2 < L ∧ 10 ≤ s t ∧
        (s (t + 1) = 4 ∨ s (t + 1) = 14) ∧ 10 ≤ s (t + 2) := by
      rcases lt_or_ge n (10 ^ (Nat.digits 10 p).length) with hp | hp
      · exact h1 k hp width high outer clean
      · exact h2 k hp width high outer clean
    obtain ⟨t, ht, left, mid, right⟩ := block
    -- Reverse digit lookup from @k-karthik-pai, parent reduction #268620.
    have carry (i : ℕ) (hi : i < L) (hs : 10 ≤ s i) : c (i + 1) = 1 := by
      apply high_column n (reverse n) i
      unfold reverse
      rw [ofDigits_column _ _ (fun d hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd)),
        List.getD_reverse i hi, Nat.getD_digits (b := 10) n _ (by decide)]
      exact hs
    refine ⟨t + 1, by omega, mid, carry t (by omega) left, ?_⟩
    rw [show L - 1 - (t + 1) = L - 1 - (t + 2) + 1 by omega]
    apply carry (L - 1 - (t + 2)) (by omega)
    dsimp only [s] at right ⊢
    rw [show L - 1 - (L - 1 - (t + 2)) = t + 2 by omega]
    omega

end OMA.R_oeis_a006960_R3_H2_R1_H1_R1
