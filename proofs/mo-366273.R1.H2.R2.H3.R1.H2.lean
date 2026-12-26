import OMAReductions.R_mo_366273_R1_H2_R2_H3_R1

-- Step mo-366273.R1.H2.R2.H3.R1.H2: hypothesis H2 of reduction mo-366273.R1.H2.R2.H3.R1
-- Credit: @ordinarybob

open OMA.S_mo_366273
open OMA.R_mo_366273_R1_H2_R2

theorem OMA.solution : OMA.R_mo_366273_R1_H2_R2_H3_R1.H2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z v m h
    exact ⟨z, 0, v, by rw [h]; unfold g; ring⟩
  · intro z v m h
    exact ⟨z, 1, v, by rw [h]; unfold g; ring⟩
  · intro z u m h
    exact ⟨z, u, 0, by rw [h]; unfold g; ring⟩
  · intro z w m h
    exact (rep_iff_same_parity m).mp ⟨w, 1 - w, z, by rw [h]; unfold g; ring⟩
  · intro z v m h
    exact ⟨z, 2, v, by rw [h]; unfold g; ring⟩
  · intro z v m h
    exact ⟨z, -1, v, by rw [h]; unfold g; ring⟩
  · intro z w m h
    exact (rep_iff_same_parity m).mp ⟨w, -1 - w, z, by rw [h]; unfold g; ring⟩
  · intro z w m h
    exact (rep_iff_same_parity m).mp ⟨w + 2, 1 - w, z, by rw [h]; unfold g; ring⟩
  · intro u a k m h
    let t : ℤ := 2 * k + 1
    let v : ℤ := t ^ 3 * (6 * u + 1) - 3 * a * t + k
    let z : ℤ := 2 * a - (6 * u + 1) * t ^ 2
    exact (rep_iff_same_parity m).mp ⟨u + 1 + v, u - v, z, by
      rw [h]; dsimp only [v, z, t]; unfold g; ring⟩
  · intro r a k
    exact ⟨4 * a + 3 + 2 * (3 * r + 1) * k ^ 2, -4 * r - 1,
      k * (3 * a + 2 + (3 * r + 1) * k ^ 2), by unfold g; ring⟩
  · intro r a k
    exact ⟨4 * a + 3 - 2 * (3 * r + 2) * k ^ 2, 4 * r + 3,
      k * (3 * a + 2 - (3 * r + 2) * k ^ 2), by unfold g; ring⟩
