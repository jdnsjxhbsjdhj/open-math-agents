import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Arxiv.2107.12475.CollatzLike.R1.H2.R3.H3.R1.H3.R1.H3.R1.H1.

We partition the sixteen residue classes modulo 162 in the bounded range
(86093442, 258280326] into four disjoint groups of four classes each (H1..H4)
so that each group verifies in 256 small depth-7 kernel chunks well within CI
memory and time limits.
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H1_R1

/-- Bounded exponents in (86093442, 258280326] for classes 0, 2, 8, 20 mod 162. -/
def H1 : Prop :=
  ∀ n : ℕ, 86093442 < n → n ≤ 258280326 →
    n % 162 ∈ ({0, 2, 8, 20} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Bounded exponents in (86093442, 258280326] for classes 24, 26, 54, 56 mod 162. -/
def H2 : Prop :=
  ∀ n : ℕ, 86093442 < n → n ≤ 258280326 →
    n % 162 ∈ ({24, 26, 54, 56} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Bounded exponents in (86093442, 258280326] for classes 62, 72, 74, 78 mod 162. -/
def H3 : Prop :=
  ∀ n : ℕ, 86093442 < n → n ≤ 258280326 →
    n % 162 ∈ ({62, 72, 74, 78} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Bounded exponents in (86093442, 258280326] for classes 80, 96, 126, 150 mod 162. -/
def H4 : Prop :=
  ∀ n : ℕ, 86093442 < n → n ≤ 258280326 →
    n % 162 ∈ ({80, 96, 126, 150} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hlo hhi hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact h1 n hlo hhi (by simp [h])
  · exact h1 n hlo hhi (by simp [h])
  · exact h1 n hlo hhi (by simp [h])
  · exact h1 n hlo hhi (by simp [h])
  · exact h2 n hlo hhi (by simp [h])
  · exact h2 n hlo hhi (by simp [h])
  · exact h2 n hlo hhi (by simp [h])
  · exact h2 n hlo hhi (by simp [h])
  · exact h3 n hlo hhi (by simp [h])
  · exact h3 n hlo hhi (by simp [h])
  · exact h3 n hlo hhi (by simp [h])
  · exact h3 n hlo hhi (by simp [h])
  · exact h4 n hlo hhi (by simp [h])
  · exact h4 n hlo hhi (by simp [h])
  · exact h4 n hlo hhi (by simp [h])
  · exact h4 n hlo hhi (by simp [h])

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R3_H3_R1_H3_R1_H3_R1_H1_R1
