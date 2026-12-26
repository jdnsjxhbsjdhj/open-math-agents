import OMAStatements.S_mo_446506
import Mathlib.NumberTheory.SumTwoSquares

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_446506_R1

/-- When `4 * a + 1` is prime, the fourth-power witness can be fixed at `1`. -/
def H1 : Prop :=
  ∀ a : ℕ, Nat.Prime (4 * a + 1) →
    ∃ x y : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + 1

/-- The open remainder is the case where `4 * a + 1` is composite. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 < 4 * a + 1 → ¬ Nat.Prime (4 * a + 1) →
    ∃ x y z : ℕ, 16 * a + 5 = x ^ 2 + y ^ 2 + z ^ 4

/-- Fermat's two-square theorem supplies the witnesses in the prime case. -/
lemma prime_case : H1 := by
  unfold H1
  intro a hp
  letI : Fact (Nat.Prime (4 * a + 1)) := ⟨hp⟩
  have hmod : (4 * a + 1) % 4 ≠ 3 := by omega
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq hmod
  refine ⟨2 * u, 2 * v, ?_⟩
  calc
    16 * a + 5 = 4 * (4 * a + 1) + 1 := by ring
    _ = 4 * (u ^ 2 + v ^ 2) + 1 := by rw [huv]
    _ = (2 * u) ^ 2 + (2 * v) ^ 2 + 1 := by ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_446506.main := by
  intro h1 h2 a
  by_cases ha : a = 0
  · subst a
    exact ⟨2, 0, 1, by norm_num⟩
  · by_cases hp : Nat.Prime (4 * a + 1)
    · obtain ⟨x, y, hxy⟩ := h1 a hp
      exact ⟨x, y, 1, by simpa only [one_pow] using hxy⟩
    · exact h2 a (by omega) hp

end OMA.R_mo_446506_R1
