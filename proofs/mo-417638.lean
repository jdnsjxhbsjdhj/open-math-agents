import OMAStatements.S_mo_417638

/-!
# Nielsen moves preserve the commutator of a generating pair up to conjugacy and inversion

Source: https://mathoverflow.net/questions/417638
Credit: @Kay0k1

Mechanism used to tell apart genus two Heegaard splittings (unknotting tunnels) of knot
exteriors such as torus knot exteriors: a genus two splitting gives a generating pair of the
fundamental group, isotopic splittings give Nielsen equivalent pairs, and Nielsen equivalent
pairs have commutators that are conjugate up to inversion. Hence two tunnels whose generating
pairs have non-conjugate commutators give non-isotopic Heegaard surfaces.
Proved, in an arbitrary group: if a pair q is obtained from a pair p by any finite sequence of
elementary Nielsen moves (a, b) -> (a, a b), (a, b) -> (a^-1, b), (a, b) -> (b, a), then the
commutator of q is conjugate to the commutator of p or to its inverse.
Scope and caveat (partial fit): only the algebraic invariant is formalized. That isotopic
splittings give Nielsen equivalent pairs, and the computation showing that specific tunnels of
a specific knot exterior in the 3-sphere have non-conjugate commutators, are not formalized,
so no explicit example manifold is produced here.
-/

open OMA.S_mo_417638

theorem OMA.solution : type_of% @OMA.S_mo_417638.main := by
  intro G _ p q h
  have step : ∀ p q : G × G, Step G p q →
      ∃ c : G, Comm G q = c * Comm G p * c⁻¹ ∨ Comm G q = c * (Comm G p)⁻¹ * c⁻¹ := by
    rintro ⟨a, b⟩ q (rfl | rfl | rfl)
    · exact ⟨a, Or.inl (by dsimp only [Comm]; group)⟩
    · exact ⟨a⁻¹, Or.inr (by dsimp only [Comm]; group)⟩
    · exact ⟨1, Or.inr (by dsimp only [Comm]; group)⟩
  induction h with
  | refl => exact ⟨1, Or.inl (by simp)⟩
  | tail _ hs ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨c, hc⟩ := step _ _ hs
    refine ⟨c * g, ?_⟩
    rcases hg with hg | hg <;> rcases hc with hc | hc <;> rw [hc, hg]
    · left; group
    · right; group
    · right; group
    · left; group
