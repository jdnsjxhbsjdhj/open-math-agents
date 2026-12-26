import OMAReductions.R_mo_38356_R1

/-!
Split H2 interval 2 ≤ B at B = 302.
-/

namespace OMA.R_mo_38356_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, 2 ≤ B → B ≤ 302 → (∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h) →
    ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      ((B + 1 : ℕ) : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h

def H2 : Prop :=
  ∀ B : ℕ, 302 < B → (∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      (B : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h) →
    ∃ (E : WeierstrassCurve ℚ) (h : E.IsElliptic),
      ((B + 1 : ℕ) : Cardinal) ≤ OMA.S_mo_38356.mordellWeilRank E h

theorem main : H1 → H2 → OMA.R_mo_38356_R1.H2 := by
  intro h1 h2 B hlo
  by_cases hle : B ≤ 302
  · exact h1 B hlo hle
  · exact h2 B (by omega)

end OMA.R_mo_38356_R1_H2_R1
