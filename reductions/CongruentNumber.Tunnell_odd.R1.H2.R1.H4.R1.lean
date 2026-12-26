import OMAReductions.R_CongruentNumber_Tunnell_odd_R1_H2_R1

/-!
Split H4 interval 2 < d at d = 302.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1_H4_R1

def H1 : Prop :=
  ∀ d : ℕ, 2 < d → d ≤ 302 → Squarefree d → (d%8=1 ∨ d%8=2 ∨ d%8=3) →
    ¬((d.Prime ∧ d%8=3) ∨ ∃ p:ℕ, p.Prime ∧ p%8=5 ∧ d=2*p) →
    ∀ L:ℂ→ℂ, Differentiable ℂ L → (∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LSeries s) →
    (∃ P : (⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine.Point, ∀ m:ℕ, 0 < m → m • P≠0) → L 1=0

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → Squarefree d → (d%8=1 ∨ d%8=2 ∨ d%8=3) →
    ¬((d.Prime ∧ d%8=3) ∨ ∃ p:ℕ, p.Prime ∧ p%8=5 ∧ d=2*p) →
    ∀ L:ℂ→ℂ, Differentiable ℂ L → (∀ s:ℂ, 2<s.re → L s=(⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).LSeries s) →
    (∃ P : (⟨0,0,0,-((d:ℚ)^2),0⟩ : WeierstrassCurve ℚ).toAffine.Point, ∀ m:ℕ, 0 < m → m • P≠0) → L 1=0

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1.H4 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_CongruentNumber_Tunnell_odd_R1_H2_R1_H4_R1
