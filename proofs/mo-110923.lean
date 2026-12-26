import OMAStatements.S_mo_110923

/-!
# Coadjoint orbits of the Heisenberg group: a punctured line of planes and a plane of points

Source: https://mathoverflow.net/questions/110923
Credit: @Kay0k1

The question asks for an algebraic structure on the set of irreducible representations of an
algebraic group, with the orbit method (irreducibles correspond to coadjoint orbits) as
motivation and the Heisenberg group of unitriangular 3 by 3 matrices as Example 2, where the
set is described as a punctured line glued with a plane. Main computes the coadjoint orbit
space of that group over an arbitrary field k: writing a functional on the Lie algebra of
strictly upper triangular matrices as (p, q, r), two functionals lie in one orbit exactly
when they have the same central coordinate r and, if r = 0, are equal. So the orbit space is
the disjoint union of the punctured line (one plane orbit for each nonzero r) and the plane
(one point orbit for each (p, q) with r = 0), which is the set in Example 2. Scope: only this
set level orbit computation for the Heisenberg group is formalized; representations, the
orbit method bijection, the topology of the gluing and the general question about an
algebraic structure on the set of irreducibles are not treated. Weak to medium fit, flagged
for the coordinator.
-/

open OMA.S_mo_110923

theorem hg_inv (k : Type) [Field k] (x y z : k) :
    (hg k x y z)⁻¹ = hg k (-x) (-y) (x * y - z) := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hg, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

theorem ev_conj (k : Type) [Field k] (p q r x y z a b c : k) :
    ev k p q r ((hg k x y z)⁻¹ * hn k a b c * hg k x y z)
      = (p + r * y) * a + (q - r * x) * b + r * c := by
  rw [hg_inv]
  simp [ev, hg, hn, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem ev_hn (k : Type) [Field k] (p q r a b c : k) :
    ev k p q r (hn k a b c) = p * a + q * b + r * c := by
  simp [ev, hn]

theorem OMA.solution : type_of% @OMA.S_mo_110923.main := by
  intro k _ p q r p2 q2 r2
  constructor
  · rintro ⟨x, y, z, h⟩
    have h100 := h 1 0 0
    have h010 := h 0 1 0
    have h001 := h 0 0 1
    rw [ev_hn, ev_conj] at h100 h010 h001
    have hr : r2 = r := by linear_combination h001
    refine ⟨hr, fun hr0 => ⟨?_, ?_⟩⟩
    · linear_combination h100 + y * hr0
    · linear_combination h010 - x * hr0
  · rintro ⟨hr, h0⟩
    by_cases hr0 : r = 0
    · obtain ⟨hp, hq⟩ := h0 hr0
      refine ⟨0, 0, 0, fun a b c => ?_⟩
      rw [ev_hn, ev_conj]
      linear_combination a * hp + b * hq + c * hr
    · have e1 : r * ((p2 - p) / r) = p2 - p := mul_div_cancel₀ (p2 - p) hr0
      have e2 : r * ((q - q2) / r) = q - q2 := mul_div_cancel₀ (q - q2) hr0
      refine ⟨(q - q2) / r, (p2 - p) / r, 0, fun a b c => ?_⟩
      rw [ev_hn, ev_conj, e1, e2, hr]
      ring
