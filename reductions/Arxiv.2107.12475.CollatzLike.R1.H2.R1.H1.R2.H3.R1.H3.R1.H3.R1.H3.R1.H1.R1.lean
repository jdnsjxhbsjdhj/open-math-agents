import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of Arxiv.2107.12475.CollatzLike.R1.H2.R1.H1.R2.H3.R1.H3.R1.H3.R1.H3.R1.H1.

Splits the fourteen open residue classes modulo 162 in the bounded window
(258280326, 774840978] into four disjoint groups so each Hensel lifting
verification stays well within memory limits:
* H1: classes {2, 8, 20, 24} mod 162
* H2: classes {26, 56, 62, 72} mod 162
* H3: classes {74, 78, 80} mod 162
* H4: classes {96, 126, 150} mod 162
-/

namespace OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1

/-- Bounded exponents in (258280326, 774840978] for classes {2, 8, 20, 24} mod 162. -/
def H1 : Prop :=
  ∀ n : ℕ, 258280326 < n → n ≤ 774840978 →
    n % 162 ∈ ({2, 8, 20, 24} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Bounded exponents in (258280326, 774840978] for classes {26, 56, 62, 72} mod 162. -/
def H2 : Prop :=
  ∀ n : ℕ, 258280326 < n → n ≤ 774840978 →
    n % 162 ∈ ({26, 56, 62, 72} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Bounded exponents in (258280326, 774840978] for classes {74, 78, 80} mod 162. -/
def H3 : Prop :=
  ∀ n : ℕ, 258280326 < n → n ≤ 774840978 →
    n % 162 ∈ ({74, 78, 80} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

/-- Bounded exponents in (258280326, 774840978] for classes {96, 126, 150} mod 162. -/
def H4 : Prop :=
  ∀ n : ℕ, 258280326 < n → n ≤ 774840978 →
    n % 162 ∈ ({96, 126, 150} : Finset ℕ) →
    2 ∈ Nat.digits 3 (2 ^ n)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 n hlo hhi hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h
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
  · exact h4 n hlo hhi (by simp [h])
  · exact h4 n hlo hhi (by simp [h])
  · exact h4 n hlo hhi (by simp [h])

end OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R2_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
