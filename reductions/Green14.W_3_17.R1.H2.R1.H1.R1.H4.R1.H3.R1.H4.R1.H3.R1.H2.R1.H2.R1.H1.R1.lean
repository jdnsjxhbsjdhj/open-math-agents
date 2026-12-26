import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Split by the position of the innermost unequal reflection pair `(139 - q, 139 + q)` around the centre 139.
The pairs inside it are equal, so they fold. A reflection makes `139 - q` red and keeps `128` and `150` red. -/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `22 ≤ q ≤ 116`. -/
def H1 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 22 ≤ q → q ≤ 116 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `16 ≤ q ≤ 21`. -/
def H2 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 16 ≤ q → q ≤ 21 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `14 ≤ q ≤ 15`. -/
def H3 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 14 ≤ q → q ≤ 15 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

/-- The innermost unequal pair is `(139 - q, 139 + q)` with `12 ≤ q ≤ 13`. -/
def H4 : Prop :=
  ∀ (c : ℕ → Bool) (q : ℕ), 12 ≤ q → q ≤ 13 →
    c 128 = true → c 150 = true → c (139 - q) = true → c (139 + q) = false →
    (∀ i : ℕ, i < q → c (139 - i) = c (139 + i)) →
    (∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) →
    False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k1 k2 k3 k4 c q hlo hhi h1 h2 h3 h4 hs hav
  have h5 : 12 ≤ q := hlo
  have h6 : q ≤ 116 := hhi
  have hr : (22 ≤ q ∧ q ≤ 116) ∨ (16 ≤ q ∧ q ≤ 21) ∨ (14 ≤ q ∧ q ≤ 15) ∨ (12 ≤ q ∧ q ≤ 13) := by omega
  rcases hr with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact k1 c q ha hb h1 h2 h3 h4 hs hav
  · exact k2 c q ha hb h1 h2 h3 h4 hs hav
  · exact k3 c q ha hb h1 h2 h3 h4 hs hav
  · exact k4 c q ha hb h1 h2 h3 h4 hs hav

end OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
