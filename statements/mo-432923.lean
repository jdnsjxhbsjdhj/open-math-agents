import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/432923
Credit: @Kay0k1

Spherical K-type comparison in rank one. For SL2(C) viewed as real,
the complexified compact algebra is diagonal sl2. Compute its fixed
vectors in Hom of a Verma module and a contragredient Verma module
using the E,F,H intertwining equations in PBW and dual PBW bases.
The matrix entry x i j is the coefficient of dual vector j in the
image of vector i. The answer, including singular parameters, is a
line exactly for equal highest weights and zero otherwise. This tests
the spherical condition (zero compact character difference), not an
identification of entire principal series or Langlands modules.
-/

namespace OMA.S_mo_432923

def Fixed (l m : ℂ) (x : ℕ → ℕ → ℂ) : Prop :=
  (∀ j, x 0 (j+1) = 0) ∧ (∀ i, x (i+1) 0 = 0) ∧
  (∀ i j : ℕ, x (i+1) (j+1) = ((j : ℂ)+1)*(m-j)*x i j) ∧
  (∀ i j : ℕ, x (i+1) (j+1) = ((i : ℂ)+1)*(l-i)*x i j) ∧
  (∀ i j : ℕ, (l-2*i)*x i j = (m-2*j)*x i j)

noncomputable def coeff (m c : ℂ) : ℕ → ℂ
  | 0 => c
  | n+1 => ((n : ℂ)+1)*(m-n)*coeff m c n

theorem main :
    ∀ (l m : ℂ) (x : ℕ → ℕ → ℂ), Fixed l m x ↔
      ∃ c : ℂ, (l = m ∨ c = 0) ∧
        ∀ i j, x i j = if i = j then coeff m c i else 0 := by
  sorry

end OMA.S_mo_432923
