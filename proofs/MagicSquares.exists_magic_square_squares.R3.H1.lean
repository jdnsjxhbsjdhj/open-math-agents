import OMAReductions.R_MagicSquares_exists_magic_square_squares_R3

theorem OMA.solution : OMA.R_MagicSquares_exists_magic_square_squares_R3.H1 := by
  intro c d hd
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    replace ha : c ^ 2 = a * a + d := by omega
    obtain ⟨r, hr⟩ : Even (a + b) := by
      simpa [parity_simps] using show Even (a * a + b * b) from ⟨c ^ 2, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, b = a + 2 * u := ⟨r - a, by have : a ≤ b := (by nlinarith); omega⟩
    obtain ⟨k, a, u, hk, hc, rfl, rfl⟩ :=
      Nat.exists_coprime' (Nat.gcd_pos_of_pos_left u (by nlinarith : 0 < a))
    have h1 : c ^ 2 = k ^ 2 * (u ^ 2 + (a + u) ^ 2) := by linarith
    obtain ⟨z, rfl⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨_, h1⟩
    have hz : z ^ 2 = u ^ 2 + (a + u) ^ 2 := by nlinarith [pow_pos hk 2]
    have hg : Int.gcd (a + u) u = 1 := Nat.coprime_add_self_left.2 hc
    have hp := PythagoreanTriple.even_odd_of_coprime (z := z) (by rw [PythagoreanTriple]; linarith) hg
    refine ⟨k, z, 2 * u * (a + u), a * (a + 2 * u), rfl, by linarith, ?_,
      by rw [Nat.odd_mul, Nat.odd_iff, Nat.odd_iff]; omega, by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz]; ring⟩
    rw [Nat.coprime_comm, Nat.Coprime, ← Int.gcd_natCast_natCast]
    convert (PythagoreanTriple.coprime_classification.2
      ⟨_, _, .inl ⟨rfl, rfl⟩, .inl rfl, hg, hp⟩).2 using 2 <;> push_cast <;> ring
  · rintro ⟨k, z, x, y, rfl, rfl, h, hy, e⟩
    have ht : PythagoreanTriple y x (z ^ 2) := by rw [PythagoreanTriple]; linarith
    obtain ⟨m, n, -, hx, hz, -⟩ := ht.coprime_classification' h.symm
      (Int.odd_iff.1 hy.natCast) (by nlinarith [hy.pos])
    push_cast [← Int.isSquare_natCast_iff, Nat.cast_sub hd.le]
    rw [mul_pow, hz, hx]
    exact ⟨⟨k * (m - n), by ring⟩, k * (m + n), by ring⟩
