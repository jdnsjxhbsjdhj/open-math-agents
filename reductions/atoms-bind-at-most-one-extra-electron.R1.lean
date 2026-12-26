import OMAStatements.S_atoms_bind_at_most_one_extra_electron

-- Reduction atoms-bind-at-most-one-extra-electron.R1 of: can an atom ever hold two extra electrons?
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 is known (E. H. Lieb, Phys. Rev. A 29 (1984) 3018; the monotonicity is the easy half of the HVZ theorem):
--    an extra electron never raises the energy, and N = n + 1 >= 2 Z + 1 electrons are never bound.
--    It settles Z = 1 and leaves the window Z + 2 <= N <= 2 Z.
-- H2 is helium: a nucleus of charge 2 does not bind a fourth electron. Claimed in computer-assisted preprints
--    (hexagonmath.org/2611.00041 and hexagonmath.org/2611.00325, October and November 2026, not refereed);
--    a Lean proof by a different, shorter argument is ready.
-- H3 is lithium with N = 5, 6 and beryllium with N = 6, 7, 8. Lithium is claimed in hexagonmath.org/2611.00325 and
--    beryllium with N = 7, 8 in doi.org/10.5281/zenodo.25106413 (not refereed); beryllium with N = 6 is open.
-- H4 is the window for every Z >= 5: open.
-- In H2, H3, H4 only the inequality that matters (no binding) is asked for; H1 gives the other one.

namespace OMA.R_atoms_bind_at_most_one_extra_electron_R1

/-- Known: the energy does not increase with the number of electrons, and Lieb's bound (1984). -/
def H1 : Prop :=
  (∀ Z n : ℕ, OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy (n + 1) Z ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy n Z) ∧
  (∀ Z n : ℕ, 1 ≤ Z → 2 * Z ≤ n → OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy n Z ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy (n + 1) Z)

/-- Helium does not bind a fourth electron. -/
def H2 : Prop := OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 3 2 ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 4 2

/-- Lithium binds neither a fifth nor a sixth electron; beryllium binds neither a sixth, a seventh nor an eighth. -/
def H3 : Prop :=
  (OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 4 3 ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 5 3 ∧
    OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 5 3 ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 6 3) ∧
  OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 5 4 ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 6 4 ∧
  OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 6 4 ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 7 4 ∧
  OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 7 4 ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy 8 4

/-- The window `Z + 2 ≤ n + 1 ≤ 2 Z` left open by Lieb's bound, from boron on. -/
def H4 : Prop :=
  ∀ Z n : ℕ, 5 ≤ Z → Z + 1 ≤ n → n + 1 ≤ 2 * Z →
    OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy n Z ≤ OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy (n + 1) Z

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_atoms_bind_at_most_one_extra_electron.main := by
  intro h1 h2 h3 h4 Z N hZ hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  refine le_antisymm (h1.1 Z n) ?_
  change OMA.S_atoms_bind_at_most_one_extra_electron.atomEnergy n Z ≤ _
  by_cases hL : 2 * Z ≤ n
  · exact h1.2 Z n hZ hL
  by_cases h5 : 5 ≤ Z
  · exact h4 Z n h5 (by omega) (by omega)
  have : (Z = 2 ∧ n = 3) ∨ (Z = 3 ∧ n = 4) ∨ (Z = 3 ∧ n = 5) ∨
      (Z = 4 ∧ n = 5) ∨ (Z = 4 ∧ n = 6) ∨ (Z = 4 ∧ n = 7) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · exact h3.1.1
  · exact h3.1.2
  · exact h3.2.1
  · exact h3.2.2.1
  · exact h3.2.2.2

end OMA.R_atoms_bind_at_most_one_extra_electron_R1
