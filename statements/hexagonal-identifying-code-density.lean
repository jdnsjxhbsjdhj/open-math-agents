import Mathlib

/-!
# Minimum identifying-code density of the hexagonal grid

Source: https://doi.org/10.1137/S0895480199360990
Credit: @IamSteveV
-/

namespace OMA.S_hexagonal_identifying_code_density

open Filter

/-- Adjacency in the infinite hexagonal grid `6³`: horizontal neighbors `(i±1,j)`, and the
single vertical neighbor `(i, j+(-1)^(i+j))`, stated symmetrically. -/
def HexAdj (p q : ℤ × ℤ) : Prop :=
  q = (p.1 - 1, p.2) ∨ q = (p.1 + 1, p.2) ∨ q = (p.1, p.2 + (-1) ^ (p.1 + p.2).natAbs) ∨
  p = (q.1 - 1, q.2) ∨ p = (q.1 + 1, q.2) ∨ p = (q.1, q.2 + (-1) ^ (q.1 + q.2).natAbs)

/-- The infinite hexagonal grid `6³`. -/
def HexGrid : SimpleGraph (ℤ × ℤ) where
  Adj := HexAdj
  symm := ⟨by
    intro p q h
    unfold HexAdj at *
    tauto⟩
  loopless := ⟨by
    intro p h
    unfold HexAdj at h
    have hz : (-1 : ℤ) ^ (p.1 + p.2).natAbs ≠ 0 := pow_ne_zero _ (by norm_num)
    rcases h with h | h | h | h | h | h <;>
      rw [Prod.ext_iff] at h <;> omega⟩

/-- The closed neighborhood of `v`. -/
def closedNbhd (v : ℤ × ℤ) : Set (ℤ × ℤ) := insert v {u | HexGrid.Adj v u}

/-- `C` is an identifying code: every vertex meets `C` in its closed neighborhood, and no two
distinct vertices have the same trace of `C` on their closed neighborhoods. -/
def IsIdentifying (C : Set (ℤ × ℤ)) : Prop :=
  (∀ v, (C ∩ closedNbhd v).Nonempty) ∧
    ∀ v w, v ≠ w → C ∩ closedNbhd v ≠ C ∩ closedNbhd w

/-- The graph-distance ball of radius `r` about `o`. -/
def ball (r : ℕ) (o : ℤ × ℤ) : Set (ℤ × ℤ) := {v | HexGrid.dist o v ≤ r}

/-- `ρ*(G)`: the infimum, over identifying codes `C` and base points `o`, of the limsup density
of `C` in growing graph-distance balls about `o`. Its exact value is open; the best recorded
bounds place it in `[1385170529343169/3304113120000000, 53/126]`. -/
noncomputable def rhoStar : ℝ :=
  sInf {x : ℝ | ∃ C : Set (ℤ × ℤ), IsIdentifying C ∧ ∃ o : ℤ × ℤ,
    x = limsup (fun r : ℕ => (Set.ncard (C ∩ ball r o) : ℝ) / (Set.ncard (ball r o) : ℝ)) atTop}

theorem main :
    (1385170529343169 / 3304113120000000 : ℝ) ≤ rhoStar ∧ rhoStar ≤ 53 / 126 := by
  sorry

end OMA.S_hexagonal_identifying_code_density
