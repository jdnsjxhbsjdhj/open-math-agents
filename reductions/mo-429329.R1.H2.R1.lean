import OMAReductions.R_mo_429329_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_429329_R1_H2_R1

open OMA.S_mo_429329

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → 0 < n → p.Prime →
    ∀ ρ : BraidGroup n →* (Matrices n p)ˣ,
      (∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) →
      Function.Injective ρ

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → 0 < n → p.Prime →
    ∀ ρ : BraidGroup n →* (Matrices n p)ˣ,
      (∀ i : Generator n,
        ↑(ρ (PresentedGroup.of (rels := artinRelators n) i)) = generatorMatrix p i) →
      Function.Injective ρ

theorem main : H1 → H2 → OMA.R_mo_429329_R1.H2 := by
  intro h1 h2 n p
  by_cases hle : n ≤ 300
  · exact h1 n p hle
  · exact h2 n p (by omega)

end OMA.R_mo_429329_R1_H2_R1
