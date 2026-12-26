import OMAReductions.R_oeis_a237710_R1_H2_R1

-- Every twelve-bit field stores a prime in its low nine bits
-- and the square root of the corresponding prime count above them.
private def entry (i : ℕ) : ℕ :=
  (0x52552552570f70f70f70f32512551b51b51b51b51951951551531b11b31911950f50f31511550d50d6fb6fb30f10f30d10d6f16f15015013071076ef6ef4fb4fb3011016e96e96e56e52fb0fb4f14f14f14f14ef4ef8bf8bf2f10f12ef0ef4e54e54e54e52e90e94df4df2e50e52e30e36c76c72df0df6c76c74d34d34d34d36c16c16bf6bf2d30d389d89d4c74c74c74c74c54c54c14c12c70c72c50c56ad6ad2c10c12bf0bf4b54b54b54b54b34b369d69d2b50b52b30b36976974a74a72ad0ad4a34a34a34a32a70a749d49d2a30a368b68b49749729d09d49549568368329709729509548b48b48b48b48948985985928b08b28908947f47f47f47f28308366b66b27f07f66766766566547147147147146d46d46d46d27107146746726d06d26b06b461461267067265065649 >>> (12*i)) % 4096

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
private theorem valid : ∀ i : Fin 202,
    let n := 101+i.val
    let p := entry i.val % 512
    let s := entry i.val / 512
    p.Prime ∧ p < n ∧ Nat.primeCounting (n-p) = s*s := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a237710_R1_H2_R1.H1 := by
  intro n _ hu hl
  have h := valid ⟨n-101, by omega⟩
  dsimp only at h
  rw [show 101+(n-101) = n by omega] at h
  exact ⟨_,h.1,h.2.1,_,h.2.2⟩
