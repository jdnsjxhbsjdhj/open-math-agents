import OMAReductions.R_oeis_a321576_R2_H1_R1

-- Step oeis-a321576.R2.H1.R1.H1
-- Credit: @TurtlesMaster1

private def powModAux (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := powModAux a m fuel (e / 2)
      if e % 2 = 0 then (h * h) % m
      else (((h * h) % m) * (a % m)) % m

private lemma powModAux_lt (a m : ℕ) (hm : 0 < m) :
    ∀ fuel e, powModAux a m fuel e < m
  | 0, _ => Nat.mod_lt _ hm
  | fuel + 1, e => by
    simp only [powModAux]
    split_ifs <;> exact Nat.mod_lt _ hm

private lemma powModAux_spec (a m : ℕ) :
    ∀ fuel e, e < 2 ^ fuel → ((powModAux a m fuel e : ℕ) : ZMod m) = (a : ZMod m) ^ e
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0
    simp [powModAux, ZMod.natCast_mod]
  | fuel + 1, e, he => by
    simp only [powModAux]
    split_ifs with h0 hev
    · subst h0
      simp [ZMod.natCast_mod]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hih := powModAux_spec a m fuel (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, show e / 2 + e / 2 = e by omega]
    · have hlt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      have hih := powModAux_spec a m fuel (e / 2) hlt
      simp only [ZMod.natCast_mod, Nat.cast_mul, hih]
      rw [← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private abbrev NoWief (p : ℕ) : Prop :=
  ¬ p.Prime ∨ p = 2 ∨ powModAux 2 (p * p) 9 p ≠ 2

private lemma nw_0 : ∀ k < 50, NoWief (0 + k) := by decide +kernel
private lemma nw_1 : ∀ k < 50, NoWief (50 + k) := by decide +kernel
private lemma nw_2 : ∀ k < 50, NoWief (100 + k) := by decide +kernel
private lemma nw_3 : ∀ k < 50, NoWief (150 + k) := by decide +kernel
private lemma nw_4 : ∀ k < 50, NoWief (200 + k) := by decide +kernel
private lemma nw_5 : ∀ k < 51, NoWief (250 + k) := by decide +kernel

private lemma no_wief_le_300 (p : ℕ) (hp : p ≤ 300) : NoWief p := by
  by_cases h0 : p < 50
  · exact Eq.mp (congrArg NoWief (by omega)) (nw_0 p h0)
  · by_cases h1 : p < 100
    · exact Eq.mp (congrArg NoWief (by omega)) (nw_1 (p - 50) (by omega))
    · by_cases h2 : p < 150
      · exact Eq.mp (congrArg NoWief (by omega)) (nw_2 (p - 100) (by omega))
      · by_cases h3 : p < 200
        · exact Eq.mp (congrArg NoWief (by omega)) (nw_3 (p - 150) (by omega))
        · by_cases h4 : p < 250
          · exact Eq.mp (congrArg NoWief (by omega)) (nw_4 (p - 200) (by omega))
          · exact Eq.mp (congrArg NoWief (by omega)) (nw_5 (p - 250) (by omega))

theorem OMA.solution : OMA.R_oeis_a321576_R2_H1_R1.H1 := by
  intro p hle hp hmod
  by_cases hp2 : p = 2
  · subst hp2
    exact absurd hmod (by decide)
  · rcases no_wief_le_300 p hle with hnp | h2 | hne
    · exact absurd hp hnp
    · exact absurd h2 hp2
    · exfalso
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hpp : 2 < p * p := by nlinarith
      have hge1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
      have hz : ((2 ^ p - 1 : ℕ) : ZMod (p * p)) = (1 : ZMod (p * p)) := by
        simpa using (ZMod.natCast_eq_natCast_iff' (2 ^ p - 1) 1 (p * p)).mpr hmod
      have hz2 : ((2 ^ p : ℕ) : ZMod (p * p)) = ((2 : ℕ) : ZMod (p * p)) := by
        rw [Nat.cast_sub hge1, Nat.cast_one] at hz
        have h := congrArg (· + (1 : ZMod (p * p))) hz
        simpa [sub_add_cancel, one_add_one_eq_two] using h
      have hspec := powModAux_spec 2 (p * p) 9 p (by omega)
      rw [Nat.cast_pow, ← hspec] at hz2
      have hmeq : powModAux 2 (p * p) 9 p % (p * p) = 2 % (p * p) :=
        (ZMod.natCast_eq_natCast_iff' (powModAux 2 (p * p) 9 p) 2 (p * p)).mp hz2
      have hlt := powModAux_lt 2 (p * p) (by omega) 9 p
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hpp] at hmeq
      exact hne hmeq
