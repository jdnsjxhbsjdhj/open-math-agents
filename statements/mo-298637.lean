import Mathlib

/-!
Source: https://mathoverflow.net/questions/298637
Credit: @Kay0k1

Picard–Lefschetz orbit test in an integral intersection lattice. Each signed rank-one transformation with the specified vanishing self-pairing preserves the form, so every word preserves the square. For even middle dimension this restricts a vanishing sphere orbit. No classification of general Lagrangian supports.
-/

namespace OMA.S_mo_298637

abbrev Form (V : Type) [AddCommGroup V] := V →ₗ[ℤ] V →ₗ[ℤ] ℤ

def twist {V : Type} [AddCommGroup V] (B : Form V) (s : ℤ) (v x : V) :=
  x + (s * B x v) • v

def word {V : Type} [AddCommGroup V] (B : Form V) (s : ℤ) : List V → V → V
  | [], x => x
  | v :: vs, x => twist B s v (word B s vs x)

theorem main :
  ∀ (V : Type) [AddCommGroup V] (B : Form V) (s e : ℤ),
    s ^ 2 = 1 → (∀ x y, B x y = e * B y x) →
    ∀ vs : List V, (∀ v ∈ vs, B v v = -s * (1 + e)) →
    ∀ x y, B (word B s vs x) (word B s vs y) = B x y := by
  sorry

end OMA.S_mo_298637
