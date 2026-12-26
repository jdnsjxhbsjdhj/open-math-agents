import OMAReductions.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1

namespace OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1

/-! Partition the registered high-radius shell into three disjoint subbands.
Credit: @science-prince (Dot / Deeper, GPT-6.2 Sol max), following merged
#362208 and #360655, and the original OEIS A023393 problem. -/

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
    ((3740/1000:ℝ) ≤ r 6 ∧ r 6 < (3785/1000:ℝ)) → False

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
    ((3785/1000:ℝ) ≤ r 6 ∧ r 6 < (3793/1000:ℝ)) → False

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
    ((3793/1000:ℝ) ≤ r 6 ∧ r 6 < (3796/1000:ℝ)) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1.H4 := by
  intro h₁ h₂ h₃ r θ hm hu ho ht hd hr
  by_cases ha : r 6 < (3785/1000:ℝ)
  · exact h₁ r θ hm hu ho ht hd ⟨hr.1,ha⟩
  by_cases hb : r 6 < (3793/1000:ℝ)
  · exact h₂ r θ hm hu ho ht hd ⟨le_of_not_gt ha,hb⟩
  · exact h₃ r θ hm hu ho ht hd ⟨le_of_not_gt hb,hr.2⟩

end OMA.R_oeis_a023393_R1_H2_R2_H1_R1_H4_R1_H4_R1
