import OMAReductions.R_Green39_green_39_R1_H2_R1

/-!
Split H1 interval 0 < m at m = 300.
-/

namespace OMA.R_Green39_green_39_R1_H2_R1_H1_R1

open scoped Pointwise

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ∃ P : ℕ, ∀ p : ℕ, (hp : p.Prime) → P ≤ p →
    haveI : NeZero p := ⟨hp.ne_zero⟩
    m * ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
      (fun A => 2 * (A + A).card ≤ p)).card
      ≤ p.choose (Nat.sqrt p)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ P : ℕ, ∀ p : ℕ, (hp : p.Prime) → P ≤ p →
    haveI : NeZero p := ⟨hp.ne_zero⟩
    m * ((Finset.powersetCard (Nat.sqrt p) (Finset.univ : Finset (ZMod p))).filter
      (fun A => 2 * (A + A).card ≤ p)).card
      ≤ p.choose (Nat.sqrt p)

theorem main : H1 → H2 → OMA.R_Green39_green_39_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Green39_green_39_R1_H2_R1_H1_R1
