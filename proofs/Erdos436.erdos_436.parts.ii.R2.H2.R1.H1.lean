import OMAReductions.R_Erdos436_erdos_436_parts_ii_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos436_erdos_436_parts_ii_R2_H2_R1.H1 := by
  classical
  intro k p hk hp
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have logs (a : ℕ) : ∃ t : ℤ, 0 < a → a < p → ↑(g ^ t) = (a : ZMod p) := by
    by_cases h : 0 < a ∧ a < p
    · have ha : (a : ZMod p) ≠ 0 := fun e =>
        h.2.not_ge (Nat.le_of_dvd h.1 ((ZMod.natCast_eq_zero_iff a p).mp e))
      obtain ⟨t, ht⟩ := hg (Units.mk0 _ ha)
      exact ⟨t, fun _ _ => congrArg Units.val ht⟩
    · exact ⟨0, fun ha hb => (h ⟨ha, hb⟩).elim⟩
  choose L hL using logs
  let n := orderOf g
  let d := Nat.gcd k n
  obtain ⟨c, hc⟩ := (show d ∣ k from Nat.gcd_dvd_left k n)
  have hck : (k : ℤ) = (c : ℤ) * d := by exact_mod_cast hc.trans (Nat.mul_comm d c)
  have cn : (c : ℤ) ≠ 0 := by
    intro e
    rw [e, zero_mul] at hck
    omega
  -- Scaling by c embeds exponents modulo d into ZMod k.
  refine ⟨fun a => ((↑c * L a : ℤ) : ZMod k), ?_, ?_⟩
  · intro a b ha hb hab
    have hap := lt_of_le_of_lt (Nat.le_mul_of_pos_right a hb) hab
    have hbp := lt_of_le_of_lt (Nat.le_mul_of_pos_left b ha) hab
    have eq : g ^ (L a + L b) = g ^ L (a * b) := by
      apply Units.ext
      rw [zpow_add, Units.val_mul, hL a ha hap, hL b hb hbp,
        hL _ (Nat.mul_pos ha hb) hab, Nat.cast_mul]
    rw [← Int.cast_add, ← mul_add, ZMod.intCast_eq_intCast_iff_dvd_sub,
      ← mul_sub, hck, mul_dvd_mul_iff_left cn]
    have hd : (d : ℤ) ∣ (n : ℤ) := by exact_mod_cast Nat.gcd_dvd_right k n
    exact hd.trans (orderOf_dvd_sub_iff_zpow_eq_zpow.mpr eq)
  · intro a ha hap hz
    rw [CharP.intCast_eq_zero_iff (ZMod k) k, hck, mul_dvd_mul_iff_left cn] at hz
    obtain ⟨t, ht⟩ := hz
    rw [Erdos436.IsPowerResidue, ← hL a ha hap]
    refine ⟨Units.ne_zero _, ↑(g ^ (Nat.gcdA k n * t)), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    apply congrArg Units.val
    symm
    apply orderOf_dvd_sub_iff_zpow_eq_zpow.mp
    refine ⟨Nat.gcdB k n * t, ?_⟩
    rw [ht, show (d : ℤ) = _ from Nat.gcd_eq_gcd_ab k n]
    change _ = (n : ℤ) * _
    ring
