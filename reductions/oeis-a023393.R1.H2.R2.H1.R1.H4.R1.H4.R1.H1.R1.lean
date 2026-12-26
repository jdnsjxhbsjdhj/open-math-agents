import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1

/-!
Partition the first high radial band by the two smallest radii, without
changing the outer circle, the angles, or either sign of separation.
The two extremes of the second radius use uniform angular obstructions.
Only the middle range with the first radius at most 1.200 needs the four
mixed shared-radius charts; the other half of the middle is uniform.
Cutoffs are 1.550, 1.700, and 1.200, with each boundary assigned once.
Credit: Dot / Deeper, GPT-6.2 Sol (max).
-/
namespace OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1

def H1 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3740/1000:ℝ) ≤ r 6 ∧ r 6 < (3785/1000:ℝ)) →
    r 1 ≤ (1550/1000:ℝ) → False

def H2 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3740/1000:ℝ) ≤ r 6 ∧ r 6 < (3785/1000:ℝ)) →
    ((1550/1000:ℝ) < r 1 ∧ r 1 < (1700/1000:ℝ) ∧ r 0 ≤ (1200/1000:ℝ)) → False

def H3 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3740/1000:ℝ) ≤ r 6 ∧ r 6 < (3785/1000:ℝ)) →
    ((1550/1000:ℝ) < r 1 ∧ r 1 < (1700/1000:ℝ) ∧ (1200/1000:ℝ) < r 0) → False

def H4 : Prop :=
  let D : ℝ → ℝ → ℝ → ℝ := fun a b z => a^2+b^2-2*a*b*z
  ∀ r θ : Fin 14 → ℝ,
    Monotone r →
    (∀ i, 1 ≤ r i) →
    (∀ i : Fin 14, 7 ≤ i → r i = (5013/1000:ℝ)) →
    (∀ i, 0 ≤ θ i ∧ θ i ≤ Real.pi) →
    (∀ i j, i ≠ j →
      4 ≤ D (r i) (r j) (Real.cos (θ j-θ i)) ∧
      4 ≤ D (r i) (r j) (-Real.cos (θ j-θ i))) →
    ((3740/1000:ℝ) ≤ r 6 ∧ r 6 < (3785/1000:ℝ)) →
    (1700/1000:ℝ) ≤ r 1 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1.H1 := by
  intro low middleLow middleHigh high r θ hm hu ho ht hd hband
  by_cases L : r 1 ≤ (1550/1000:ℝ)
  · exact low r θ hm hu ho ht hd hband L
  by_cases U : (1700/1000:ℝ) ≤ r 1
  · exact high r θ hm hu ho ht hd hband U
  have A : (1550/1000:ℝ) < r 1 := lt_of_not_ge L
  have B : r 1 < (1700/1000:ℝ) := lt_of_not_ge U
  by_cases T : r 0 ≤ (1200/1000:ℝ)
  · exact middleLow r θ hm hu ho ht hd hband ⟨A,B,T⟩
  exact middleHigh r θ hm hu ho ht hd hband ⟨A,B,lt_of_not_ge T⟩

end OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1_H1_R1
