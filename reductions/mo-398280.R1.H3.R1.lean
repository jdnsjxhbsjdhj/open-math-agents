import OMAReductions.R_mo_398280_R1

/-!
Split H3 at N = 300.
-/

namespace OMA.R_mo_398280_R1_H3_R1

open OMA.S_mo_398280 (level eis degreeProducts)

def H1 : Prop :=
  ∀ N k : ℕ, N ≤ 300 → 3 ≤ N → 2 ≤ k → ∀ f : ModularForm (level N) ((k + 2 : ℕ) : ℤ),
    UpperHalfPlane.qExpansion (N : ℝ) f ∈
      Submodule.span ℂ {P : PowerSeries ℂ |
        ∃ (g : ModularForm (level N) 2) (h : ModularForm (level N) (k : ℤ)),
          P = UpperHalfPlane.qExpansion (N : ℝ) g * UpperHalfPlane.qExpansion (N : ℝ) h}

def H2 : Prop :=
  ∀ N k : ℕ, 300 < N → 3 ≤ N → 2 ≤ k → ∀ f : ModularForm (level N) ((k + 2 : ℕ) : ℤ),
    UpperHalfPlane.qExpansion (N : ℝ) f ∈
      Submodule.span ℂ {P : PowerSeries ℂ |
        ∃ (g : ModularForm (level N) 2) (h : ModularForm (level N) (k : ℤ)),
          P = UpperHalfPlane.qExpansion (N : ℝ) g * UpperHalfPlane.qExpansion (N : ℝ) h}

theorem main : H1 → H2 → OMA.R_mo_398280_R1.H3 := by
  intro h1 h2 N k
  by_cases hle : N ≤ 300
  · exact h1 N k hle
  · exact h2 N k (by omega)

end OMA.R_mo_398280_R1_H3_R1
