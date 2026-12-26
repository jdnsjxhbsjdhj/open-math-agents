import FormalConjectures.OEIS.«182510»

/-!
Reduce the zero-count conjecture to a fixed modular sieve and the exclusion of
zeros at sufficiently large indices in the remaining residue classes.
-/

namespace OMA.R_OeisA182510_conjecture1_R3

open OeisA182510

private def residues : List ℕ :=
  [0, 6, 11, 23, 36, 42, 48, 54, 33024, 33030, 36851, 36863, 36875, 36887, 49139, 49151, 49163, 49175, 86003, 86015, 86027, 86039, 98291, 98302, 98303, 98315, 98327, 99060, 99066, 135155, 135167, 135179, 135191, 147443, 147455, 147467, 147479, 171300, 171306, 171312, 171318, 184307, 184319, 184331, 184343, 196595, 196596, 196602, 196606, 196607]

/-- Every zero lies in one of 50 specified classes modulo 196608. -/
def H1 : Prop := ∀ n : ℕ, a n = 0 → n % 196608 ∈ residues

/-- Exclude zeros after the known eight in the same residue classes. -/
def H2 : Prop := ∀ n : ℕ, 55 ≤ n → n % 196608 ∈ residues → a n ≠ 0

theorem main : H1 → H2 → type_of% @OeisA182510.conjecture1 := by
  intro sieve tail
  let Z : Finset ℕ := {0,6,11,23,36,42,48,54}
  have hsmall : ∀ n : Fin 55, a n = 0 ↔ n.val ∈ Z := by decide
  have heq : {n : ℕ | a n = 0} = (Z : Set ℕ) := by
    ext n
    change a n = 0 ↔ n ∈ Z
    by_cases hn : n < 55
    · exact hsmall ⟨n, hn⟩
    · constructor
      · intro hz
        exact (tail n (by omega) (sieve n hz) hz).elim
      · intro hz
        simp [Z] at hz
        omega
  rw [heq, Set.ncard_coe_finset]
  decide

end OMA.R_OeisA182510_conjecture1_R3
