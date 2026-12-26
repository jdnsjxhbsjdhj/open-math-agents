import OMAStatements.S_mo_183101

/-!
Source: https://mathoverflow.net/questions/183101
Credit: @Kay0k1

Spherical symmetry in hypersurface dimension n: normalized higher Hawking mass r^(n-1)/2 times the mean-curvature deficit recovers the Schwarzschild mass parameter for the specified radial lapse. No general monotonicity theorem.
-/

open OMA.S_mo_183101

theorem OMA.solution : type_of% @OMA.S_mo_183101.main := by
  intro n r ω m v hn hr hw hv A H
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ha : 0 < A := by unfold A; positivity
  have e : r^2*(A*H^2)/((n : ℝ)^2*A) = v^2 := by
    unfold H
    field_simp
  rw [e, hv]
  field_simp <;> ring
