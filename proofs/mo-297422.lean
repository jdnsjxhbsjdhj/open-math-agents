import OMAStatements.S_mo_297422

/-!
# A real surface with dense-looking but disconnected real points

Source: https://mathoverflow.net/questions/297422
Credit: @Kay0k1

The post asks for techniques proving that a geometrically unirational variety with
infinitely many rational points is not unirational over the base field, other than
non-density of rational points. Over the real numbers one such technique is topological:
for a smooth projective unirational variety the set of real points is connected, so a
disconnected real locus obstructs unirationality even when real points are plentiful. Main
verifies the two inputs for the affine conic bundle surface S : y^2 + z^2 = x (x - 1) (x + 1),
which is geometrically rational: (1) S has a real point over every x >= 1, so real points
are abundant; (2) the real locus of S is not connected, because no real point has
0 < x < 1 while the points (0,0,0) and (1,0,0) lie on S.
Scope: the two facts about this explicit affine real surface. The implication from
unirationality to connectedness of the real locus (which needs a smooth projective model),
twists by finite groups and general infinite base fields are not formalized, and no general
technique is established. Weak fit, flagged.
-/

open OMA.S_mo_297422

theorem OMA.solution : type_of% @OMA.S_mo_297422.main := by
  constructor
  · intro x hx
    have hn : 0 ≤ x * (x - 1) * (x + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    refine ⟨Real.sqrt (x * (x - 1) * (x + 1)), ?_⟩
    show (Real.sqrt (x * (x - 1) * (x + 1))) ^ 2 + (0 : ℝ) ^ 2 = x * (x - 1) * (x + 1)
    rw [Real.sq_sqrt hn]
    ring
  · intro hpc
    have him := hpc.image Prod.fst continuous_fst.continuousOn
    have h0 : (0 : ℝ) ∈ Prod.fst '' S := ⟨(0, 0, 0), by simp [S], rfl⟩
    have h1 : (1 : ℝ) ∈ Prod.fst '' S := ⟨(1, 0, 0), by simp [S], rfl⟩
    have hmid := him.Icc_subset h0 h1
      (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num)
    obtain ⟨⟨x, y, z⟩, hq, hx⟩ := hmid
    change y ^ 2 + z ^ 2 = x * (x - 1) * (x + 1) at hq
    have hx' : x = 1 / 2 := hx
    rw [hx'] at hq
    nlinarith [sq_nonneg y, sq_nonneg z]
