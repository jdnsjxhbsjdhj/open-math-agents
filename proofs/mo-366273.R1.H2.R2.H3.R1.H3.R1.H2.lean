import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1_H3_R1

-- Step mo-366273.R1.H2.R2.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-366273.R1.H2.R2.H3.R1.H3.R1
-- Credit: @huurou

open OMA.S_mo_366273

private theorem sameParityPair (x y : ℤ) (h : x % 2 = y % 2) :
    ∃ u v : ℤ, g x + g y = 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  let u := (x + y) / 2
  let v := (x - y) / 2
  have hx : x = u + v := by
    dsimp [u, v]
    omega
  have hy : y = u - v := by
    dsimp [u, v]
    omega
  refine ⟨u, v, ?_⟩
  calc
    g x + g y = g (u + v) + g (u - v) := by rw [← hx, ← hy]
    _ = 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
      unfold g
      ring

private theorem threeTermRepresentation (x y z n : ℤ) (hn : n = g x + g y + g z) :
    ∃ a u v : ℤ, n = g a + 2 * g u + 2 * (3 * u - 1) * v ^ 2 := by
  -- 3整数のうち少なくとも2つは偶奇が同じになる。
  have h : x % 2 = y % 2 ∨ x % 2 = z % 2 ∨ y % 2 = z % 2 := by omega
  rcases h with hxy | hxz | hyz
  · obtain ⟨u, v, hp⟩ := sameParityPair x y hxy
    exact ⟨z, u, v, by linear_combination hn + hp⟩
  · obtain ⟨u, v, hp⟩ := sameParityPair x z hxz
    exact ⟨y, u, v, by linear_combination hn + hp⟩
  · obtain ⟨u, v, hp⟩ := sameParityPair y z hyz
    exact ⟨x, u, v, by linear_combination hn + hp⟩

private theorem oddSumRepresentation (z u w m : ℤ)
    (hm : 2 * m = g z + g (u + 1) + g u + (6 * u + 1) * w * (w + 1)) :
    ∃ a b v : ℤ, 2 * m = g a + 2 * g b + 2 * (3 * b - 1) * v ^ 2 := by
  apply threeTermRepresentation z (u + 1 + w) (u - w)
  rw [hm]
  unfold g
  ring

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1_H3_R1.H2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z u v m _ hm
    exact ⟨z, u, v, hm⟩
  · intro z u w m _ hm
    exact oddSumRepresentation z u w m hm
  · intro z u v m _ hm
    exact ⟨z, u, v, hm⟩
  · intro z u w m _ hm
    exact oddSumRepresentation z u w m hm
  · intro c x y m _ hm
    exact threeTermRepresentation x y (c - x - y) (2 * m) hm
