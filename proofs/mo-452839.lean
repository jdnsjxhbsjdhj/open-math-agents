import OMAStatements.S_mo_452839

/-!
Source: https://mathoverflow.net/questions/452839
Credit: @Kay0k1

Linear-algebraic compatibility lemma for symplectic complex structures on
a tangent space (V, omega): if phi intertwines J0 and J1 and preserves omega,
then phi is an isometry of the induced metrics g_J(u, v) = omega(u, J v), and
J0 preserves omega.
-/

-- Shorter proof by KoaOkano.
open OMA.S_mo_452839

theorem OMA.solution : type_of% @OMA.S_mo_452839.main := by
  intro V _ _ ω hω J K φ hJ hs hφ hp
  constructor
  · intro u v
    unfold inducedMetric
    rw [← hφ, hp]
  · intro u v
    have h := hs (J u) v
    unfold inducedMetric at h
    rw [hJ, map_neg, hω v u, neg_neg] at h
    exact h
