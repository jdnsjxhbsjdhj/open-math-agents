import OMAReductions.R_mo_504015_R2_H2_R1_H2_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_504015_R2_H2_R1_H2_R1.H1 := by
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
  intro q hq hp h4 hs
  have hall : ∀ q < 301, q.Prime → q % 4 = 3 → (2 * q + 1).Prime ∨ q ∈ ([7,19,31,43,47,59,67,71,79,103,107,127,139,151,163,167,199,211,223,227,263,271,283] : List ℕ) := by decide +kernel
  have hm := hall q (by omega) hp h4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with hm | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hm hs
  · exact ⟨11, by norm_num, by norm_num, key 7 11 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨23, by norm_num, by norm_num, key 19 23 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨47, by norm_num, by norm_num, key 31 47 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨47, by norm_num, by norm_num, key 43 47 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨59, by norm_num, by norm_num, key 47 59 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨61, by norm_num, by norm_num, key 59 61 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨71, by norm_num, by norm_num, key 67 71 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨83, by norm_num, by norm_num, key 71 83 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨83, by norm_num, by norm_num, key 79 83 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨107, by norm_num, by norm_num, key 103 107 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨113, by norm_num, by norm_num, key 107 113 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨131, by norm_num, by norm_num, key 127 131 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨149, by norm_num, by norm_num, key 139 149 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨157, by norm_num, by norm_num, key 151 157 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨167, by norm_num, by norm_num, key 163 167 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨179, by norm_num, by norm_num, key 167 179 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨227, by norm_num, by norm_num, key 199 227 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨227, by norm_num, by norm_num, key 211 227 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨227, by norm_num, by norm_num, key 223 227 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨233, by norm_num, by norm_num, key 227 233 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨277, by norm_num, by norm_num, key 263 277 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨277, by norm_num, by norm_num, key 271 277 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨311, by norm_num, by norm_num, key 283 311 (by norm_num) (by decide +kernel) (by decide +kernel)⟩
