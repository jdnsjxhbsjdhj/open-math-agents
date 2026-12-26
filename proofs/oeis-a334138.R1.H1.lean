import OMAReductions.R_oeis_a334138_R1
import Mathlib

namespace Disc24Rep

/-- From `u^2 + 6 v^2 = p k` with `(u, v) ≠ 0` and `u^2 + 6 v^2 < 7 p`, a representation of `p`. -/
lemma rep_of_mul {p : ℕ} {u v k : ℤ} (h : u ^ 2 + 6 * v ^ 2 = p * k) (h0 : u ≠ 0 ∨ v ≠ 0)
    (h7 : u ^ 2 + 6 * v ^ 2 < 7 * p) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 6 * b ^ 2 ∨ (p : ℤ) = 2 * a ^ 2 + 3 * b ^ 2 := by
  have : 0 < u ^ 2 + 6 * v ^ 2 := by rcases h0 with h0 | h0 <;> positivity
  have : 0 < k := by nlinarith
  have : k < 7 := by nlinarith
  interval_cases k
  · exact ⟨u, v, .inl (by omega)⟩
  · obtain ⟨w, rfl⟩ := Int.prime_two.dvd_of_dvd_pow (by omega : (2 : ℤ) ∣ u ^ 2)
    exact ⟨w, v, .inr (by linarith)⟩
  · obtain ⟨w, rfl⟩ := Int.prime_three.dvd_of_dvd_pow (by omega : (3 : ℤ) ∣ u ^ 2)
    exact ⟨v, w, .inr (by linarith)⟩
  · obtain ⟨w, rfl⟩ :=
      Int.prime_two.dvd_of_dvd_pow (by omega : (2 : ℤ) ∣ u ^ 2)
    obtain ⟨z, rfl⟩ :=
      Int.prime_two.dvd_of_dvd_pow (⟨p - w ^ 2 - v ^ 2, by linarith⟩ : (2 : ℤ) ∣ v ^ 2)
    exact ⟨w, z, .inl (by linarith)⟩
  · rcases (Int.prime_iff_natAbs_prime.2 (by norm_num)).dvd_or_dvd
      (⟨p - 2 * v ^ 2, by linarith⟩ : (5 : ℤ) ∣ (u - 2 * v) * (u + 2 * v)) with ⟨B, hB⟩ | ⟨B, hB⟩
    · obtain rfl : u = 5 * B + 2 * v := by omega
      exact ⟨B + v, B, .inr (by linarith)⟩
    · obtain rfl : u = 5 * B - 2 * v := by omega
      exact ⟨B - v, B, .inr (by linarith)⟩
  · obtain ⟨w, rfl⟩ :=
      Int.prime_three.dvd_of_dvd_pow (by omega : (3 : ℤ) ∣ u ^ 2)
    obtain ⟨z, rfl⟩ :=
      Int.prime_two.dvd_of_dvd_pow (⟨p - v ^ 2 - w ^ 2, by linarith⟩ : (2 : ℤ) ∣ w ^ 2)
    exact ⟨v, z, .inl (by linarith)⟩

end Disc24Rep

theorem OMA.solution : OMA.R_oeis_a334138_R1.H1 := by
  intro p hp h
  have := Fact.mk hp
  simp at h
  -- `-6` is a square modulo `p`: the Jacobi symbol only depends on `p % 24`.
  obtain ⟨r, hr⟩ := @ZMod.isSquare_of_jacobiSym_eq_one (-6) p _ (by
    rw [jacobiSym.mod_right _ (hp.odd_of_ne_two (by omega))]
    rcases h with h | h | h | h <;> norm_num [h])
  -- Thue: pigeonhole on `a + r b` over `0 ≤ a, b ≤ √p`.
  obtain ⟨⟨a, b⟩, hx, ⟨c, d⟩, hy, hxy, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (p.sqrt + 1) ×ˢ Finset.range (p.sqrt + 1)) (t := .univ)
    (by simpa using p.lt_succ_sqrt) (f := fun q => (q.1 : ZMod p) + r * q.2) (by simp)
  simp at hx hy hxy hf
  obtain ⟨k, hk⟩ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (((a : ℤ) - c) ^ 2 + 6 * ((b : ℤ) - d) ^ 2) p).1 (by
      push_cast
      linear_combination (a - c - r * (b - d)) * hf - (b - d : ZMod p) ^ 2 * hr)
  exact Disc24Rep.rep_of_mul hk (by omega)
    (by nlinarith [hx.1, hx.2, hy.1, hy.2,
      (Nat.sqrt_le p).lt_of_ne (hp.prime.not_isSquare ⟨_, ·.symm⟩)])
