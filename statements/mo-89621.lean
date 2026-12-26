import Mathlib

/-!
# Physicists' Orbifold Euler Number Conjecture and McKay Conjugacy Class Counts

Source: https://mathoverflow.net/q/89621 (question body and comments C0-C2).

The physicists' Euler number conjecture (Dixon-Harvey-Vafa-Witten, Ito-Reid) states that for a
finite group `G ⊂ SL(n, ℂ)` and a crepant resolution `Y → ℂⁿ / G` (always existing for `n ≤ 3`),
the cohomology `H^*(Y; ℚ)` has a basis indexed by the conjugacy classes of `G`, so
`χ(Y) = dim H^*(Y; ℚ) = |Conj(G)|`.

We formalize:
1. For **every** finite group `G` (in any universe `u`), the Dixon-Harvey-Vafa-Witten orbifold
   Euler characteristic formula on the contractible space `ℂⁿ` (where every fixed-point locus
   `(ℂⁿ)^{⟨g,h⟩}` is a linear subspace and hence has Euler characteristic `1`):
   `|{(g, h) ∈ G × G : g h = h g}| = |G| · |Conj(G)|`,
   i.e., `χ_orb(ℂⁿ, G) = (1 / |G|) ∑_{gh = hg} 1 = |Conj(G)|`, and in particular
   `∑_{g ∈ G} |C_G(g)| / |G| = |Conj(G)|`.
2. For every finite commutative group `G` (covering all cyclic `A_{r-1}` and abelian `SL(3, ℂ)`
   quotients), `|Conj(G)| = |G|` (for `A_{r-1} = ℤ/r`, `r = 1 + (r - 1) = b_0 + b_2`).
3. Exact conjugacy-class counts matching `1 + rank(ADE)` for the finite non-abelian subgroups of
   `SU(2)` (via their minimal resolutions' Euler characteristics `χ(Y) = 1 + rank`):
   - Binary dihedral `Q_8 = QuaternionGroup 2` (`|Q_8| = 8`): `|Conj(Q_8)| = 5 = 1 + 4` (`D_4`),
     with exact class-equation decomposition `8 = 1 + 1 + 2 + 2 + 2`.
   - Binary tetrahedral `2T = SL(2, ZMod 3)` (`|2T| = 24`): `|Conj(2T)| = 7 = 1 + 6` (`E_6`).
   - Binary icosahedral `2I = SL(2, ZMod 5)` (`|2I| = 120`): `|Conj(2I)| = 9 = 1 + 8` (`E_8`),
     with class sizes `1, 1, 30, 20, 20, 12, 12, 12, 12`.

Not formalized: binary octahedral `2O`, construction of crepant resolutions `Y → ℂ³ / G`, or
the isomorphism between `H^*(Y; ℚ)` and algebraic cycles indexed by `Conj(G)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_89621

/-- Number of commuting pairs `(g, h) ∈ G × G` with `g h = h g`. -/
def commPairsCard (G : Type u) [Group G] [Fintype G] [DecidableEq G] : ℕ :=
  (Finset.univ.filter fun p : G × G => p.1 * p.2 = p.2 * p.1).card

/-- Number of conjugacy classes of a finite group `G`. -/
noncomputable def conjCard (G : Type u) [Group G] : ℕ :=
  Nat.card (ConjClasses G)

/-- Centralizer size of `g ∈ G`. -/
def centCard {G : Type u} [Group G] [Fintype G] [DecidableEq G] (g : G) : ℕ :=
  (Finset.univ.filter fun h : G => g * h = h * g).card

theorem main : (∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G], commPairsCard G = Fintype.card G * conjCard G ∧ (∑ g : G, (centCard g : ℚ) / (Fintype.card G : ℚ)) = (conjCard G : ℚ)) ∧ (∀ (G : Type u) [CommGroup G] [Fintype G] [DecidableEq G], conjCard G = Fintype.card G) ∧ (Fintype.card (QuaternionGroup 2) = 8 ∧ conjCard (QuaternionGroup 2) = 5 ∧ 5 = 1 + 4) ∧ (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 ∧ conjCard (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) = 7 ∧ 7 = 1 + 6) ∧ (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 120 ∧ conjCard (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = 9 ∧ 9 = 1 + 8) := by sorry

end OMA.S_mo_89621
