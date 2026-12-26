import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split by the position of the innermost unequal reflection pair `(139 - q, 139 + q)` around the centre 139.
The pairs inside it are equal, so they fold. A reflection makes `139 - q` red and keeps `128` and `150` red. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `10 ≤ q ≤ 10`. -/
def H1 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 10 ≤ q → q ≤ 10 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `9 ≤ q ≤ 9`. -/
def H2 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 9 ≤ q → q ≤ 9 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `8 ≤ q ≤ 8`. -/
def H3 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 8 ≤ q → q ≤ 8 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `7 ≤ q ≤ 7`. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 7 ≤ q → q ≤ 7 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro k1 k2 k3 k4 c q hlo hhi h1 h2 h3 h4 hs hav
  have h5 : 7 ≤ q := hlo
  have h6 : q ≤ 10 := hhi
  have hr : (10 ≤ q ∧ q ≤ 10) ∨ (9 ≤ q ∧ q ≤ 9) ∨ (8 ≤ q ∧ q ≤ 8) ∨ (7 ≤ q ∧ q ≤ 7) := by omega
  rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 c q ha hb h1 h2 h3 h4 hs hav
  · exact k2 c q ha hb h1 h2 h3 h4 hs hav
  · exact k3 c q ha hb h1 h2 h3 h4 hs hav
  · exact k4 c q ha hb h1 h2 h3 h4 hs hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1
