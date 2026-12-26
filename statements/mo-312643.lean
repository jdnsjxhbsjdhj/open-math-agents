import Mathlib

/-!
# GL_n(O) is the full stabilizer of the standard lattice

Source: https://mathoverflow.net/questions/312643
Credit: @Kay0k1

Model case G = GL_n of the post. For the subgroup sense of parahoric, the content is that
G(R) inside G(K) is the full stabilizer of a (hyperspecial) vertex of the building, which for
GL_n is the homothety class of the standard lattice R^n. Proved for any subring O of a field
K (in particular a Henselian discrete valuation ring in its fraction field) and any
invertible matrix g with inverse h: g maps O^n bijectively onto itself (v has entries in O
if and only if g v does) if and only if all entries of g and of h lie in O; and in that case
det g and det h lie in O with det g * det h = 1, so det g is a unit of O. Scope and caveat
(partial fit): GL_n only and the lattice stabilizer description only. Bruhat-Tits buildings,
connectedness of the stabilizer group scheme, general reductive G and the group scheme sense
of parahoric are not formalized.
-/

namespace OMA.S_mo_312643

theorem main :
    ∀ (K : Type) [Field K] (O : Subring K) (n : ℕ) (g h : Matrix (Fin n) (Fin n) K),
      g * h = 1 → h * g = 1 →
      (((∀ v : Fin n → K, (∀ i, v i ∈ O) ↔ (∀ i, (g.mulVec v) i ∈ O)) ↔
        ((∀ i j, g i j ∈ O) ∧ (∀ i j, h i j ∈ O))) ∧
      ((∀ i j, g i j ∈ O) → (∀ i j, h i j ∈ O) →
        g.det ∈ O ∧ h.det ∈ O ∧ g.det * h.det = 1)) := by
  sorry

end OMA.S_mo_312643
