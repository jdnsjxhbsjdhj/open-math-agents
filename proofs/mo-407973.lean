import OMAStatements.S_mo_407973

/-!
Source: https://mathoverflow.net/questions/407973
Credit: @Kay0k1

Scoped step: Maurer-Cartan twisting squares to zero. In an associative ring with a parity
automorphism s (Koszul signs), an odd s-derivation d with d d = 0 and an odd Maurer-Cartan
element a (d a + a a = 0), the twisted operator D x = d x + a x - s(x) a satisfies D D = 0.
This is the classical dg algebraic twisting only; nothing is proved about operads in spectra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_407973.main := by
  intro A _ s d a hs hds hL hd ha hMC x
  have h : d a = -(a * a) := eq_neg_of_add_eq_zero_left hMC
  simp only [map_add, map_sub, map_mul, hL, hd, hds, hs, ha, h]
  noncomm_ring
