import OMAReductions.R_mo_501564_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_501564_R1_H1_R1

open MvPolynomial

/-- In every sufficiently late window, some fixed small multiple of an entry
has a Pell solution outside the residue classes of the two trivial points. -/
def H1 : Prop :=
  ∃ (bound k gap : ℕ), 0 < k ∧ ∀ t : ℤ, 2 ≤ t →
    ∃ i ∈ Finset.range (gap + 1), ∃ a : Fin bound, ∃ u v : ℤ,
      u ^ 2 - ((a.val : ℤ) + 1) * (t + (i : ℤ)) * v ^ 2 = 1 ∧
      ¬ (Int.ModEq (k : ℤ) v 0 ∧ (Int.ModEq (k : ℤ) u 1 ∨ Int.ModEq (k : ℤ) u (-1)))

/-- A residue class avoiding the trivial points gives one bounded-below
rational branch. An inadmissible class can be assigned an empty branch. -/
def H2 : Prop :=
  ∀ k a b s : ℤ, 0 < s →
    ∃ p q : MvPolynomial (Fin 2) ℤ,
      (∀ x y m : ℤ, eval ![x, y] p = m * eval ![x, y] q → -1 ≤ m) ∧
      ∀ u v m : ℤ, Int.ModEq k a u → Int.ModEq k b v →
        ¬ (Int.ModEq k b 0 ∧ (Int.ModEq k a 1 ∨ Int.ModEq k a (-1))) →
        u ^ 2 - s * m * v ^ 2 = 1 →
        ∃ x y : ℤ, eval ![x, y] p = m * eval ![x, y] q

theorem main : H1 → H2 → OMA.R_mo_501564_R1.H1 := by
  classical
  rintro ⟨bound, k, gap, hk, hcover⟩ hbranch
  let J := Fin bound × Fin k × Fin k
  have branches (j : J) := hbranch (k : ℤ) (j.2.1.val : ℤ) (j.2.2.val : ℤ)
    ((j.1.val : ℤ) + 1) (by positivity)
  choose p q hlower hwitness using branches
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨_, p ∘ e.symm, q ∘ e.symm, -1, 2, gap, ?_, ?_⟩
  · intro j
    exact hlower (e.symm j)
  · intro t ht
    obtain ⟨i, hi, a, u, v, heq, hav⟩ := hcover t ht
    have hk' : 0 < (k : ℤ) := by exact_mod_cast hk
    let r (z : ℤ) : Fin k := ⟨(z % (k : ℤ)).toNat, by
      have hnonneg := Int.emod_nonneg z (ne_of_gt hk')
      have hlt := Int.emod_lt_of_pos z hk'
      omega⟩
    have hr (z : ℤ) : Int.ModEq (k : ℤ) ((r z).val : ℤ) z := by
      change Int.ModEq (k : ℤ) ((z % (k : ℤ)).toNat : ℤ) z
      rw [Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hk'))]
      exact Int.mod_modEq z k
    have hav' : ¬ (Int.ModEq (k : ℤ) ((r v).val : ℤ) 0 ∧
        (Int.ModEq (k : ℤ) ((r u).val : ℤ) 1 ∨ Int.ModEq (k : ℤ) ((r u).val : ℤ) (-1))) := by
      rintro ⟨hv, hu | hu⟩
      · exact hav ⟨(hr v).symm.trans hv, Or.inl ((hr u).symm.trans hu)⟩
      · exact hav ⟨(hr v).symm.trans hv, Or.inr ((hr u).symm.trans hu)⟩
    let j : J := (a, r u, r v)
    obtain ⟨x, y, hxy⟩ := hwitness j u v (t + (i : ℤ)) (hr u) (hr v) hav' heq
    refine ⟨i, hi, e j, x, y, ?_⟩
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hxy

end OMA.R_mo_501564_R1_H1_R1
