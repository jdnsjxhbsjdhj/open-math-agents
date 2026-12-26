import OMAStatements.S_mo_289610

/-!
# The projection from an elliptic cone does not extend over the vertex

Source: https://mathoverflow.net/questions/289610
Credit: @Kay0k1

The post asks for examples of spaces with worse than rational singularities whose Albanese
morphism is not well defined. The standard example is the cone X over an elliptic curve E:
its resolution is a line bundle over E, whose Albanese map is the projection to E, and this
projection restricts to an isomorphism on the exceptional curve, which is contracted to the
vertex of X; so the map does not descend to X. Main verifies this failure concretely on the
real affine cone y^2 z = x^3 - x z^2 over the curve E : y^2 = x^3 - x. The function x / z
is a coordinate of the projection from the cone to E, and main shows it has no limit at the
vertex: for no real number L is x / z close to L at all points of the cone with z nonzero
near the origin. The proof uses the two rulings through the points (1 : 0 : 1) and
(0 : 0 : 1) of E, on which the function is constantly 1 and 0.
Scope: non-extendability of this one coordinate function at the vertex of one real affine
cone. Kahler spaces, rational singularities, the Albanese variety and its universal property
are not formalized. Weak fit, flagged.
-/

open OMA.S_mo_289610

theorem OMA.solution : type_of% @OMA.S_mo_289610.main := by
  intro L h
  obtain ⟨δ, hδ, H⟩ := h (1 / 2) (by norm_num)
  have hpos : 0 < δ / 2 := by linarith
  have hd : |δ / 2| < δ := by rw [abs_of_pos hpos]; linarith
  have h0 : |(0 : ℝ)| < δ := by simpa using hδ
  have a := H (δ / 2) 0 (δ / 2) (by ring) hpos.ne' hd h0 hd
  have b := H 0 0 (δ / 2) (by ring) hpos.ne' h0 h0 hd
  rw [div_self hpos.ne'] at a
  rw [zero_div] at b
  rw [abs_lt] at a b
  linarith [a.1, a.2, b.1, b.2]
