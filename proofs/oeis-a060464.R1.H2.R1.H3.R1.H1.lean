import OMAReductions.R_oeis_a060464_R1_H2_R1_H3_R1

/-!
# Three cubes for the integers congruent to 7 modulo 9 in (360, 660]

The certificate includes all 33 inputs in this residue class. Each row
is checked as an exact equality in ℤ, independently of the extra exclusions
in the reduction. Numerical witnesses from A.-S. Elsenhans and J. Jahnel,
19 April 2007.
https://wwwuser.gwdguser.de/~jjahnel/Arbeiten/Liste/threecubes_20070419.txt
-/
-- Step oeis-a060464.R1.H2.R1.H3.R1.H1
-- Credit: @MonMothma1ABY
-- Formalization by @eitanteperman, reductions by @jarrettbranch, @7fff-zip and @walterreade.

def OMA.cubeRow7 (i : Fin 33) : ℤ × ℤ × ℤ :=
  ([(857735, -117360, -857002),
   (14, 12, -16),
   (8, 6, -7),
   (9, 2, -7),
   (164, -85, -156),
   (17, 11, -18),
   (8, -3, -4),
   (29, 18, -31),
   (331574, 264488, -380193),
   (8, 0, -4),
   (72, -31, -70),
   (6, 5, 5),
   (8, 3, -4),
   (8, -1, -3),
   (8, 2, -3),
   (185, -126, -163),
   (8, 0, -1),
   (8, 2, 0),
   (20, -15, -16),
   (8, 3, -1),
   (8, 3, 2),
   (1379046, 59543, -1379083),
   (17, 17, -21),
   (14, 3, -13),
   (48969, -17419, -48223),
   (185, 47, -186),
   (9, -4, -4),
   (8, 5, -3),
   (29, 23, -33),
   (951, 776, -1099),
   (8, 5, 0),
   (218, -171, -175),
   (47, -18, -46)] : List (ℤ × ℤ × ℤ)).getD i.val (0, 0, 0)

theorem OMA.solution : OMA.R_oeis_a060464_R1_H2_R1_H3_R1.H1 := by
  have cert : ∀ i : Fin 33,
      let t := OMA.cubeRow7 i
      ((9 * i.val + 367 : ℕ) : ℤ) = t.1^3 + t.2.1^3 + t.2.2^3 := by
    decide +kernel
  intro n hlo hhi hr _ _ _
  let i : Fin 33 := ⟨n / 9 - 40, by omega⟩
  have he : n = 9 * i.val + 367 := by
    dsimp only [i]
    omega
  rw [he]
  exact ⟨_, _, _, cert i⟩
