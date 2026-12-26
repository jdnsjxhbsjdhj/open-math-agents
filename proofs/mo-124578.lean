import OMAStatements.S_mo_124578

/-!
# Every projective hypersurface over F_p lifts to a hypersurface over Z_p

Source: https://mathoverflow.net/questions/124578
Credit: @Kay0k1

The post asks under which conditions a smooth projective variety X over the finite field
F_p is the special fibre of a projective variety over Q_p (via a model over Z_p). In
general there are obstructions, but for hypersurfaces there are none, because the equation
can be lifted coefficient by coefficient. Main proves this unobstructed case: for every
prime p and every homogeneous polynomial f of degree d in n variables over Z/p there is a
homogeneous polynomial F of the same degree d over the p-adic integers whose reduction
modulo p is exactly f. The hypersurface F = 0 over Z_p then has special fibre f = 0 and
generic fibre a hypersurface of the same degree over Q_p.
Scope: only the lifting of a single homogeneous equation (hence of hypersurfaces, and
equation by equation of complete intersections). Flatness and smoothness of the lifted
family, and the obstructed general case the post asks about, are not formalized.
Partial fit, flagged.
-/

open OMA.S_mo_124578

theorem OMA.solution : type_of% @OMA.S_mo_124578.main := by
  intro p _ n d f hf
  obtain ⟨F0, hF0⟩ := MvPolynomial.map_surjective (PadicInt.toZMod (p := p))
    (ZMod.ringHom_surjective _) f
  refine ⟨MvPolynomial.homogeneousComponent d F0,
    MvPolynomial.homogeneousComponent_isHomogeneous d F0, ?_⟩
  ext s
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent]
  split_ifs with h
  · rw [← hF0, MvPolynomial.coeff_map]
  · rw [map_zero, hf.coeff_eq_zero h]
