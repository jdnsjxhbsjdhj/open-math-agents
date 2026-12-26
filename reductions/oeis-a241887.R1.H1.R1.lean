import OMAReductions.R_oeis_a241887_R1
import Mathlib

/-!
# Reading an output from the return gap of a swap address
Credit: @Zihanbubu. Source: https://oeis.org/A241887 and
https://oeis.org/A065806. Parent reduction by @albertpotter2300.

Write J(t) for the address exchanged with t. A normal write stores
t at the lower address J(t). If the next visit is at m then the
following output is m-t+2. For fixed d the heuristic on A065806
suggests a harmonic sum for coincidences d apart but a summable
one for coincidences with a third, intermediate visit. Neither
estimate nor any independence is assumed as a fact here.
-/

namespace OMA.R_oeis_a241887_R1_H1_R1
open Filter Finset OMA.S_oeis_a241887
open scoped Topology

def H1 : Prop :=
  let J := fun i : ℕ => state i (i : ℤ) - state i ((i : ℤ) - 1)
  (∀ i : ℕ, ∀ x : ℤ, x < -1 ∨ (i : ℤ) + 1 ≤ x → state i x = x) →
  ∀ t m : ℕ, t < m → state t (t : ℤ) = t → J t < t → J m = J t →
    (∀ r : ℕ, t < r → r < m → J r ≠ J t) →
    a (m+2) = (m : ℤ) - t + 2

def H2 : Prop :=
  let J := fun i : ℕ => state i (i : ℤ) - state i ((i : ℤ) - 1)
  ∀ d : ℕ, 10 ≤ d → d % 2 = 0 →
    Set.Infinite {t : ℕ | state t (t : ℤ) = t ∧ J t < t ∧ J (t+d) = J t}

def H3 : Prop :=
  let J := fun i : ℕ => state i (i : ℤ) - state i ((i : ℤ) - 1)
  ∀ d : ℕ, 10 ≤ d → d % 2 = 0 →
    Set.Finite {t : ℕ | state t (t : ℤ) = t ∧ J t < t ∧ J (t+d) = J t ∧
      ∃ r : ℕ, t < r ∧ r < t+d ∧ J r = J t}

theorem main : H1 → H2 → H3 → OMA.R_oeis_a241887_R1.H1 := by
  intro hread hpairs htriples _ hfix _ k hk he
  let d := (k - 2).toNat
  have hd : 10 ≤ d := by unfold d; omega
  have hd' : d % 2 = 0 := by unfold d; omega
  have h := (hpairs d hd hd').exists_notMem_finite (htriples d hd hd')
  obtain ⟨t,⟨ht,hj,eq⟩,no⟩ := h
  have e := hread hfix t (t+d) (by omega) ht hj eq (by
    intro r hr hm er
    exact no ⟨ht,hj,eq,r,hr,hm,er⟩)
  refine ⟨t+d+2, by omega, e.trans ?_⟩
  unfold d
  omega

end OMA.R_oeis_a241887_R1_H1_R1
