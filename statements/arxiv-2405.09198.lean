import Mathlib

/-!
# An energy barrier for the Blume-Capel model with exchange dynamics

Source: https://arxiv.org/abs/2405.09198
Credit: @Kay0k1

The article studies the Blume-Capel model (spins -1, 0, 1 on the square lattice) with conservative dynamics and shows that the
homogeneous minus state is metastable in a region of the parameter plane.

Conventions.  A configuration is minus outside a finite set B of sites.  With the coupling J, the chemical potential lam and the
magnetic field h, energy is the Hamiltonian
  J (sum over neighbours of (s x - s y)^2) - lam (sum of (s x)^2) - h (sum of s x)
minus its value at the homogeneous minus state.  A step of the dynamics exchanges the spins at two neighbouring sites of B, or changes
the spin at a site of B that has a neighbour outside B (exchange with a reservoir).

main shows, for J > 0 and 0 ≤ lam ≤ h:
1. a configuration with n sites that are not minus has energy at least
     barrier n = min (4 J √n - (h - lam) n) (8 J √n - 2 h n);
2. the minus state is a strict local minimum: the energy is positive if 0 < n and h^2 n < 16 J^2;
3. the plus state on a square of side L has energy 16 J L - 2 h L^2, which is negative for large L;
4. each path of the dynamics from the minus state to the plus state on B passes, for each n ≤ |B|, a configuration with n sites that
   are not minus, so with energy at least barrier n.
-/

namespace OMA.S_arxiv_2405_09198

/-- Configurations of spins -1, 0, 1 on the square lattice. -/
abbrev Config := ℤ × ℤ → SignType

/-- The energy relative to the homogeneous minus state. -/
noncomputable def energy (J lam h : ℝ) (s : Config) : ℝ :=
  J * ((∑ᶠ x : ℤ × ℤ, (((s (x.1 + 1, x.2) : ℤ) - (s x : ℤ)) ^ 2 + ((s (x.1, x.2 + 1) : ℤ) - (s x : ℤ)) ^ 2) : ℤ) : ℝ)
    - lam * ((∑ᶠ x : ℤ × ℤ, ((s x : ℤ) ^ 2 - 1) : ℤ) : ℝ) - h * ((∑ᶠ x : ℤ × ℤ, ((s x : ℤ) + 1) : ℤ) : ℝ)

/-- The homogeneous minus state. -/
def minusState : Config := fun _ => -1

/-- The state that is plus on B and minus outside B. -/
def plusState (B : Finset (ℤ × ℤ)) : Config := fun x => if x ∈ B then 1 else -1

/-- The number of sites that are not minus. -/
noncomputable def count (s : Config) : ℕ := {x | s x ≠ -1}.ncard

/-- Nearest neighbours. -/
def Adj (x y : ℤ × ℤ) : Prop := |x.1 - y.1| + |x.2 - y.2| = 1

/-- One step of the dynamics in B: an exchange inside B, or a new spin at a site next to the outside of B. -/
def Step (B : Finset (ℤ × ℤ)) (s s' : Config) : Prop :=
  (∃ x ∈ B, ∃ y ∈ B, Adj x y ∧ s' = s ∘ Equiv.swap x y) ∨
  (∃ x ∈ B, (∃ y, y ∉ B ∧ Adj x y) ∧ ∃ a : SignType, s' = Function.update s x a)

/-- The lower bound for the energy of a configuration with n sites that are not minus. -/
noncomputable def barrier (J lam h : ℝ) (n : ℕ) : ℝ := min (4 * J * √n - (h - lam) * n) (8 * J * √n - 2 * h * n)

theorem main : ∀ J lam h : ℝ, 0 < J → 0 ≤ lam → lam ≤ h →
    -- the lower bound
    (∀ s : Config, {x | s x ≠ -1}.Finite → barrier J lam h (count s) ≤ energy J lam h s) ∧
    -- the minus state is a strict local minimum
    energy J lam h minusState = 0 ∧
    (∀ s : Config, {x | s x ≠ -1}.Finite → 0 < count s → h ^ 2 * count s < 16 * J ^ 2 → 0 < energy J lam h s) ∧
    -- the energy of the plus state on a square
    (∀ L : ℕ, energy J lam h (plusState (Finset.Ico (0 : ℤ) L ×ˢ Finset.Ico (0 : ℤ) L)) = 16 * J * L - 2 * h * L ^ 2) ∧
    -- the barrier between the minus state and the plus state
    (∀ (B : Finset (ℤ × ℤ)) (T : ℕ) (w : ℕ → Config), w 0 = minusState → w T = plusState B → (∀ i < T, Step B (w i) (w (i + 1))) →
      ∀ n ≤ B.card, ∃ i ≤ T, count (w i) = n ∧ barrier J lam h n ≤ energy J lam h (w i)) := by
  sorry

end OMA.S_arxiv_2405_09198
