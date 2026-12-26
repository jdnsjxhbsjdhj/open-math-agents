import OMAReductions.R_mo_504015_R2_H2_R1_H1_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_504015_R2_H2_R1_H1_R1.H1 := by
  have key : ∀ q p : ℕ, p.Prime → q ^ (p - 1) % p = 1 →
      (∀ r < p, r.Prime → r ∣ p - 1 → q ^ ((p - 1) / r) % p ≠ 1) →
      orderOf (q : ZMod p) = p - 1 := by
    intro q p hp h1 h2
    have hp1 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    have hp2 := hp.two_le
    have hlt : p - 1 < p := by omega
    have hm : 0 < p - 1 := by omega
    generalize p - 1 = m at h1 h2 hlt hm ⊢
    apply orderOf_eq_of_pow_and_pow_div_prime
    · exact hm
    · rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', h1, hp1]
    · intro r hr hrd
      rw [← Nat.cast_pow, ← Nat.cast_one, Ne, ZMod.natCast_eq_natCast_iff', hp1]
      exact h2 r (lt_of_le_of_lt (Nat.le_of_dvd hm hrd) hlt) hr hrd
  intro q hq hp h4
  have hall : ∀ q < 301, q.Prime → q % 4 = 1 → q ∈ ([5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,233,241,257,269,277,281,293] : List ℕ) := by decide +kernel
  have hm := hall q (by omega) hp h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by norm_num, by norm_num, key 5 7 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨19, by norm_num, by norm_num, key 13 19 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨23, by norm_num, by norm_num, key 17 23 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨41, by norm_num, by norm_num, key 29 41 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨59, by norm_num, by norm_num, key 37 59 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨47, by norm_num, by norm_num, key 41 47 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨71, by norm_num, by norm_num, key 53 71 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨67, by norm_num, by norm_num, key 61 67 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨83, by norm_num, by norm_num, key 73 83 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨101, by norm_num, by norm_num, key 89 101 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨107, by norm_num, by norm_num, key 97 107 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨103, by norm_num, by norm_num, key 101 103 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨127, by norm_num, by norm_num, key 109 127 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨137, by norm_num, by norm_num, key 113 137 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨149, by norm_num, by norm_num, key 137 149 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨163, by norm_num, by norm_num, key 149 163 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨179, by norm_num, by norm_num, key 157 179 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨191, by norm_num, by norm_num, key 173 191 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨191, by norm_num, by norm_num, key 181 191 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨227, by norm_num, by norm_num, key 193 227 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨199, by norm_num, by norm_num, key 197 199 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨251, by norm_num, by norm_num, key 229 251 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨257, by norm_num, by norm_num, key 233 257 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨263, by norm_num, by norm_num, key 241 263 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨263, by norm_num, by norm_num, key 257 263 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨271, by norm_num, by norm_num, key 269 271 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨283, by norm_num, by norm_num, key 277 283 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨293, by norm_num, by norm_num, key 281 293 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨313, by norm_num, by norm_num, key 293 313 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
