import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @wholien
-- Each 16-bit entry stores two six-bit triangular indices and a four-bit exponent.
-- The power of 125 can be omitted throughout this interval.
private def entry (i : ℕ) := (0x2e8a1e120e120e8a1aa90aa93e891d970d973c601e4e0e4e1e890e894c9e1c600c602e111dd40dd40e111e880e883e871e4d0e4d2c9e2e871c9e0c9e0e870d960c213d1a2e862e4c1e860e860e4c0dd30d1a3e841e850e852a691be20be20a690e841e4b0e4b1e830e830e0f1e820e821e810e810e800c9d1e4a0e4a0d572d191cdb0cdb0d191e0e0e0e3dd11e490e493c5e1d940d941dd10dd12e481c5e0c5e0e481e0d0e0d2aa71d560d560aa71e470e472cda1d180d180cda0dd00d930e461c1f0c1f2e453e441e450e453dcf1b630b631e440e440e0b1dcf0dcf0e433e0a1e420e421e410e410e401e0a0e0a1ae50ae52dce2aa61dce0dce0aa61ba10ba10e090a281d910d913b624d902e082dcd1e080e080dcd0b622cd83d901cd80cd81e070e072b231d900d900b23 >>> (16*i)) % 65536

set_option maxRecDepth 4000 in
private theorem checked : ∀ i < 150,
    let a := entry i % 64; let b := entry i / 64 % 64; let c := entry i / 4096
    1621 + i = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨i, h, rfl⟩ : ∃ i < 150, n = 1621 + i := ⟨n-1621, by omega, by omega⟩
  refine ⟨entry i % 64, entry i / 64 % 64, entry i / 4096, 0, ?_⟩
  simpa using checked i h
