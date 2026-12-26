import OMAReductions.R_oeis_a308617_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a308617_R1_H1_R1_H1_R1

open Nat Finset OMA.S_oeis_a308617

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x y z : ℕ,
      x ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      y ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      z ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      x ≠ y → x ≠ z → y ≠ z →
      ¬ (x.factorization p = 1 ∧ y.factorization p = 1 ∧ z.factorization p = 1)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 8 < p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i = p →
    ∀ x y z : ℕ,
      x ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      y ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      z ∈ ((Icc (i / 2) (2 * i)).filter (fun x => p ∣ x ∧ a088387 x = p ∧
        ∀ t ∈ Icc (min i x) (max i x), ¬ t.Prime)) →
      x ≠ y → x ≠ z → y ≠ z →
      ¬ (x.factorization p = 1 ∧ y.factorization p = 1 ∧ z.factorization p = 1)

theorem main : H1 → H2 → OMA.R_oeis_a308617_R1_H1_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a308617_R1_H1_R1_H1_R1
