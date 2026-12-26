import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ 49152 →
    (Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ Real.sqrt 2 ∧
     Real.sqrt y * |(∑ j ∈ Ioc 0 ⌊y⌋₊,
       (moebius j : ℝ) / (j : ℝ) * Real.log (y / (j : ℝ))) - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ 0.56)

def H2 : Prop :=
  (∀ y : ℝ, 0 < y → y ≤ 49152 →
    (Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ Real.sqrt 2 ∧
     Real.sqrt y * |(∑ j ∈ Ioc 0 ⌊y⌋₊,
       (moebius j : ℝ) / (j : ℝ) * Real.log (y / (j : ℝ))) - 1| ≤ 1) ∧
    (4 ≤ y → Real.sqrt y * |∑ j ∈ Ioc 0 ⌊y⌋₊, (moebius j : ℝ) / (j : ℝ)| ≤ 0.56)) →
  ∀ (cap : ℝ) (n : ℕ), n ≠ 0 → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    1048576 ≤ D → (D : ℝ) ≤ cap →
    (∀ x : ℝ, 11815 ≤ x → x ≤ cap →
      |∑ d ∈ Ioc 0 ⌊x⌋₊, (moebius d : ℝ) / (d : ℝ)| ≤ 0.03 / Real.log x) →
    1 < -(∑ d ∈ (Icc 1 D).filter (fun d => d.Coprime n),
      (moebius d : ℝ) * Real.log d / (Nat.totient d : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3.H3 := by
  intro small applyBound n hn he
  dsimp only
  intro hd estimate
  apply applyBound small _ n (by omega) he hd le_rfl
  intro x hx hxD
  have same : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by
    ext d
    simp only [mem_Icc, mem_Ioc]
    omega
  simpa only [same] using estimate x hx hxD
end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R3_H3_R1
