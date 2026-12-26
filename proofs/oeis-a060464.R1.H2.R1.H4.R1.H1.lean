import OMAReductions.R_oeis_a060464_R1_H2_R1_H4_R1

/-!
# Three cubes for the integers congruent to 8 modulo 9 in (360, 660]

The certificate includes all 33 inputs in this residue class. Each row
is checked as an exact equality in ℤ, independently of the extra exclusions
in the reduction. Numerical witnesses from A.-S. Elsenhans and J. Jahnel,
19 April 2007. For 512 use the direct identity 512 = 8³.
https://wwwuser.gwdguser.de/~jjahnel/Arbeiten/Liste/threecubes_20070419.txt
-/
-- Step oeis-a060464.R1.H2.R1.H4.R1.H1
-- Credit: @MonMothma1ABY
-- Formalization by @eitanteperman, reductions by @jarrettbranch, @7fff-zip and @walterreade.

def OMA.cubeRow8 (i : Fin 33) : ℤ × ℤ × ℤ :=
  ([(6, 5, 3),
   (26, -15, -24),
   (8, -1, -5),
   (8, 2, -5),
   (7, 5, -4),
   (9, 3, -7),
   (14, -5, -13),
   (6, 6, -1),
   (6, 6, 2),
   (8, 1, -4),
   (8, -3, -3),
   (7, 5, -1),
   (7, 5, 2),
   (8, 0, -3),
   (489, -372, -403),
   (8, -1, -2),
   (8, 0, 0),
   (8, 2, 1),
   (45623198, -11079901, -45404321),
   (8, 3, 0),
   (14, 1, -13),
   (6, 6, 5),
   (8, 3, 3),
   (8, 4, -1),
   (8, 4, 2),
   (7, 5, 5),
   (9, 6, -7),
   (14, 4, -13),
   (26, -11, -25),
   (8, 5, -2),
   (8, 5, 1),
   (15, -10, -12),
   (10, -1, -7)] : List (ℤ × ℤ × ℤ)).getD i.val (0, 0, 0)

theorem OMA.solution : OMA.R_oeis_a060464_R1_H2_R1_H4_R1.H1 := by
  have cert : ∀ i : Fin 33,
      let t := OMA.cubeRow8 i
      ((9 * i.val + 368 : ℕ) : ℤ) = t.1^3 + t.2.1^3 + t.2.2^3 := by
    decide +kernel
  intro n hlo hhi hr _ _ _
  let i : Fin 33 := ⟨n / 9 - 40, by omega⟩
  have he : n = 9 * i.val + 368 := by
    dsimp only [i]
    omega
  rw [he]
  exact ⟨_, _, _, cert i⟩
