import OMAStatements.S_mo_208936

/-!
Source: https://mathoverflow.net/questions/208936
Credit: @Kay0k1

Hyperbolic plane one-form heat equation in a commuting derivative model. With W multiplication by y squared, the divergence and curl formula for the Hodge heat generator carries a pair of scalar heat solutions to the exact plus rotated-exact solution. No initial delta normalization, harmonic projection or full kernel is asserted.
-/

open OMA.S_mo_208936

theorem OMA.solution : type_of% @OMA.S_mo_208936.main := by
  intro V _ X Y T W xy tx ty f g hf hg
  have div : X (X f - Y g) + Y (Y f + X g) = X (X f) + Y (Y f) := by
    rw [map_sub, map_add, xy g]
    abel
  have curl : X (Y f + X g) - Y (X f - Y g) = X (X g) + Y (Y g) := by
    rw [map_add, map_sub, xy f]
    abel
  rw [heat, div, curl, map_sub T, map_add T, tx f, ty g, ty f, tx g, hf, hg]
