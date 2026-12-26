import OMAReductions.R_oeis_a014120_R1

namespace OMA.R_oeis_a014120_R1_H2_R1

open OMA.S_oeis_a014120

/-- Persistence step shift `HasPersistence m 21 ↔ HasPersistence (f m) 20` for `m ≥ 10`,
    together with direct exclusion of `m < 25`. -/
def H1 : Prop :=
  (∀ m : ℕ, 10 ≤ m → (HasPersistence m 21 ↔ HasPersistence (f m) 20)) ∧
  (∀ m < 25, ¬ HasPersistence m 21)

/-- Shifted persistence exclusion on `25 ≤ m < N21`. -/
def H2 : Prop :=
  ∀ m : ℕ, 25 ≤ m → m < N21 → ¬ HasPersistence (f m) 20

theorem main : H1 → H2 → OMA.R_oeis_a014120_R1.H2 := by
  intro h1 h2 m hm hp
  by_cases h25 : m < 25
  · exact h1.2 m h25 hp
  · have h10 : 10 ≤ m := by omega
    exact h2 m (by omega) hm ((h1.1 m h10).mp hp)

end OMA.R_oeis_a014120_R1_H2_R1
