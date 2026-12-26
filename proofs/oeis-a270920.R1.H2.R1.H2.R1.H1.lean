import OMAReductions.R_oeis_a270920_R1_H2_R1_H2_R1

-- Two different grid points have the same residue modulo m. Their difference
-- has norm strictly between 0 and 3m, so only m and 2m are possible.

private lemma smallNorm {m : ℕ} (hm : 0 < m) (hs : IsSquare (-2 : ZMod m))
    (hn : m.sqrt ^ 2 < m) :
    ∃ x y : ℕ, 0 < x^2 + 2*y^2 ∧ x^2 + 2*y^2 < 3*m ∧ m ∣ x^2 + 2*y^2 := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨r, hr⟩ := hs
  let f : Fin (m.sqrt + 1) × Fin (m.sqrt + 1) → ZMod m :=
    fun p => (p.1.val : ZMod m) + r * p.2.val
  have hc : Fintype.card (ZMod m) <
      Fintype.card (Fin (m.sqrt + 1) × Fin (m.sqrt + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt m
  obtain ⟨⟨a,b⟩, ⟨c,d⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let x : ℤ := (a.val : ℤ) - c.val
  let y : ℤ := (b.val : ℤ) - d.val
  have hx : x.natAbs ≤ m.sqrt := by dsimp [x]; omega
  have hy : y.natAbs ≤ m.sqrt := by dsimp [y]; omega
  refine ⟨x.natAbs, y.natAbs, ?_, ?_, ?_⟩
  · by_contra! h
    have hz : x.natAbs = 0 ∧ y.natAbs = 0 := by
      constructor <;> nlinarith
    apply hne
    dsimp [x, y] at hz
    have hac : a.val = c.val := by omega
    have hbd : b.val = d.val := by omega
    exact Prod.ext (Fin.ext hac) (Fin.ext hbd)
  · have hx' := Nat.pow_le_pow_left hx 2
    have hy' := Nat.pow_le_pow_left hy 2
    omega
  · have hxy : (x : ZMod m) = -r * (y : ZMod m) := by
      dsimp [f] at he
      dsimp [x, y]
      push_cast
      linear_combination he
    have hd : (m : ℤ) ∣ x^2 + 2*y^2 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hxy]
      linear_combination -(y : ZMod m)^2 * hr
    have hd' : (m : ℤ) ∣ (x.natAbs : ℤ)^2 + 2*(y.natAbs : ℤ)^2 := by
      rw [Int.natAbs_sq, Int.natAbs_sq]
      exact hd
    exact_mod_cast hd'

private lemma normOfRoot {m : ℕ} (hm : 0 < m) (hs : IsSquare (-2 : ZMod m)) :
    ∃ a b : ℕ, m = a^2 + 2*b^2 := by
  have hle : m.sqrt ^ 2 ≤ m := by simpa only [sq] using Nat.sqrt_le m
  rcases hle.eq_or_lt with h | h
  · exact ⟨m.sqrt, 0, by simpa using h.symm⟩
  obtain ⟨x, y, hp, hlt, k, hk⟩ := smallNorm hm hs h
  have hk₀ : 0 < k := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, mul_zero] at hk
    omega
  have hk₃ : k < 3 := by nlinarith
  interval_cases k
  · exact ⟨x, y, by omega⟩
  · obtain ⟨a, ha | ha⟩ := Nat.even_or_odd' x
    · exact ⟨y, a, by rw [ha] at hk; nlinarith⟩
    · rw [ha] at hk
      ring_nf at hk
      omega

theorem OMA.solution : OMA.R_oeis_a270920_R1_H2_R1_H2_R1.H1 := by
  intro m hm hs
  exact normOfRoot hm hs
