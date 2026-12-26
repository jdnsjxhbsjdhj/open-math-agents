import OMAReductions.R_oeis_a284918_R1

/-!
Split H2 at v = 300.
-/

namespace OMA.R_oeis_a284918_R1_H2_R1

open OMA.S_oeis_a284918 Filter

def H1 : Prop :=
  ∀ v n : ℕ, v ≤ 300 → 0 < v →
    (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) →
    ∃ m : ℕ, n ≤ m ∧ m%2 = n%2 ∧
      (∀ i < m, ∀ j < m, i ≠ j → d (seqList m ++ [v]) i m ≠ d (seqList m) i j) ∧
      Set.InjOn (d (seqList m ++ [v]) m) (Set.Iio m)

def H2 : Prop :=
  ∀ v n : ℕ, 300 < v → 0 < v →
    (∀ i < n, ∀ j < n, i ≠ j → d (seqList n ++ [v]) i n ≠ d (seqList n) i j) →
    ∃ m : ℕ, n ≤ m ∧ m%2 = n%2 ∧
      (∀ i < m, ∀ j < m, i ≠ j → d (seqList m ++ [v]) i m ≠ d (seqList m) i j) ∧
      Set.InjOn (d (seqList m ++ [v]) m) (Set.Iio m)

theorem main : H1 → H2 → OMA.R_oeis_a284918_R1.H2 := by
  intro h1 h2 v n
  by_cases hle : v ≤ 300
  · exact h1 v n hle
  · exact h2 v n (by omega)

end OMA.R_oeis_a284918_R1_H2_R1
