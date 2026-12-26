import OMAReductions.R_oeis_a079629_R2_H2_R1
import Mathlib

-- Put the upper bound first so the kernel only tests divisors up to √p.
private theorem prime_iff {p : ℕ} :
    p.Prime ↔ 2 ≤ p ∧ ∀ d ≤ p.sqrt, 2 ≤ d → ¬ d ∣ p := by
  rw [Nat.prime_def_le_sqrt]
  exact and_congr_right fun _ =>
    ⟨fun h d hd h₂ => h d h₂ hd, fun h d h₂ hd => h d hd h₂⟩

-- Among the 250 candidates in the residue class, only these 13 can start twin pairs.
private theorem starts : ∀ i : Fin 250,
    (1027 + 4 * i.val).Prime → (1027 + 4 * i.val + 2).Prime →
      1027 + 4 * i.val ∈ ([1031, 1091, 1151, 1319, 1427, 1451, 1487,
                           1607, 1619, 1667, 1787, 1871, 1931] : List ℕ) := by
  simp only [prime_iff]
  decide +kernel

-- Use separate primality certificates for the larger witnesses.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a079629_R2_H2_R1.H1 := by
  intro p hlo hhi hp hp₂ hmod
  let i : Fin 250 := ⟨(p - 1027) / 4, by omega⟩
  have heq : 1027 + 4 * i.val = p := by
    change 1027 + 4 * ((p - 1027) / 4) = p
    omega
  have h := starts i
  rw [heq] at h
  specialize h hp hp₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1062977, by norm_num⟩
  · exact ⟨1190489, by norm_num⟩
  · exact ⟨1324949, by norm_num⟩
  · exact ⟨1739867, by norm_num⟩
  · exact ⟨2036339, by norm_num⟩
  · exact ⟨2105417, by norm_num⟩
  · exact ⟨2211257, by norm_num⟩
  · exact ⟨2582609, by norm_num⟩
  · exact ⟨2621369, by norm_num⟩
  · exact ⟨2778911, by norm_num⟩
  · exact ⟨3193469, by norm_num⟩
  · exact ⟨3500687, by norm_num⟩
  · exact ⟨3728861, by norm_num⟩
