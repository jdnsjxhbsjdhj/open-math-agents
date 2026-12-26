import OMAStatements.S_oeis_a261301

-- Reduction oeis-a261301.R2 of A261301: a(n+1) = abs(a(n) - gcd(a(n), n)), a(1) = 1.
-- Credit: @Ethant35
-- Author: Ethan

namespace OMA.R_oeis_a261301_R2

open OMA.S_oeis_a261301 Finset

/- For a zero z, stop anywhere before or at the next zero. Bound the
number of non-unit gcds and the second moment of the excess over 1.
These estimates concern the path, with no condition on its final value. -/
def H1 : Prop := ∀ z t : ℕ, 79 ≤ z → a z = 0 → z < t →
    (∀ j ∈ Ico (z + 1) t, a j ≠ 0) →
    ((Ico (z + 1) t).filter (fun j => 1 < Nat.gcd (a j) j)).card ≤ z.sqrt

def H2 : Prop := ∀ z t : ℕ, 79 ≤ z → a z = 0 → z < t →
    (∀ j ∈ Ico (z + 1) t, a j ≠ 0) →
    16 * z.sqrt * (∑ j ∈ Ico (z + 1) t, (Nat.gcd (a j) j - 1) ^ 2) ≤ z ^ 2

theorem step_eq {i : ℕ} (hi : 0 < i) (hp : a i ≠ 0) :
    i + 1 + a (i + 1) + (Nat.gcd (a i) i - 1) = i + a i := by
  have hle := Nat.gcd_le_left i (Nat.pos_of_ne_zero hp)
  have hg := Nat.gcd_pos_of_pos_left i (Nat.pos_of_ne_zero hp)
  rw [a, if_neg hi.ne', Int.natAbs_natCast_sub_natCast_of_ge hle]
  omega

theorem reset_eq {z : ℕ} (hz : 0 < z) (ha : a z = 0) :
    a (z + 1) = z := by
  rw [a, if_neg hz.ne', ha]
  simp

set_option maxHeartbeats 1200000 in
theorem start_data : a 79 = 0 ∧
    ∀ n : Fin 80, 1 ≤ n.val → a n.val = 0 → Nat.Prime n.val := by
  decide +kernel

/- In a constant block of j + a j, a divisor of both i and a i
cannot have occurred one full period earlier in the same block. -/
theorem block_len {b i d : ℕ} (hb : 0 < b)
    (hpos : ∀ j ∈ Ico b i, a j ≠ 0)
    (hblock : ∀ j ∈ Icc b i, j + a j = i + a i)
    (hd : 1 < d) (hdi : d ∣ i) (hda : d ∣ a i) : i < b + d := by
  by_contra! h
  let j := i - d
  have hj : b ≤ j := by dsimp [j]; omega
  have hji : j < i := by dsimp [j]; omega
  have he := hblock j (mem_Icc.mpr ⟨hj, hji.le⟩)
  have he' := hblock (j + 1) (mem_Icc.mpr ⟨by omega, hji⟩)
  have hp := hpos j (mem_Ico.mpr ⟨hj, hji⟩)
  have hs := step_eq (by omega : 0 < j) hp
  have hdj : d ∣ j := Nat.dvd_sub hdi (dvd_refl d)
  have hds : d ∣ j + a j := he.symm ▸ dvd_add hdi hda
  have hdaj : d ∣ a j := (Nat.dvd_add_iff_right hdj).mpr hds
  have hlow := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left j (Nat.pos_of_ne_zero hp))
    (Nat.dvd_gcd hdaj hdj)
  omega

/- Charge each completed block to its last gcd g > 1. The block has
at most g steps, hence at most 2(g-1) steps. The incomplete block
starting at b is the only part not counted by this bound. -/
theorem path_bound {z i : ℕ} (hz : 0 < z) (ha : a z = 0) (hi : z + 1 ≤ i)
    (hpos : ∀ j ∈ Ico (z + 1) i, a j ≠ 0) :
    (i + a i + (∑ j ∈ Ico (z + 1) i, (Nat.gcd (a j) j - 1)) = 2 * z + 1) ∧
    ∃ b, z + 1 ≤ b ∧ b ≤ i ∧
      b ≤ z + 1 + 2 * (∑ j ∈ Ico (z + 1) i, (Nat.gcd (a j) j - 1)) ∧
      ∀ j ∈ Icc b i, j + a j = i + a i := by
  induction i, hi using Nat.le_induction with
  | base =>
    refine ⟨?_, z + 1, le_rfl, le_rfl, by omega, ?_⟩
    · rw [reset_eq hz ha, Ico_self, sum_empty]
      omega
    · intro j hj
      have h := mem_Icc.mp hj
      obtain rfl : j = z + 1 := by omega
      rfl
  | succ i hi ih =>
    have hprev : ∀ j ∈ Ico (z + 1) i, a j ≠ 0 := by
      intro j hj
      exact hpos j (mem_Ico.mpr ⟨(mem_Ico.mp hj).1, by have := (mem_Ico.mp hj).2; omega⟩)
    obtain ⟨hcost, b, hb, hbi, hcharge, hblock⟩ := ih hprev
    have hpi := hpos i (mem_Ico.mpr ⟨hi, by omega⟩)
    have hs := step_eq (by omega : 0 < i) hpi
    simp only [sum_Ico_succ_top hi]
    refine ⟨by omega, ?_⟩
    by_cases hg : 1 < Nat.gcd (a i) i
    · have hlen := block_len (by omega : 0 < b) (i := i)
          (fun j hj => hprev j (mem_Ico.mpr
            ⟨hb.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩))
          hblock hg (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      refine ⟨i + 1, by omega, le_rfl, by omega, ?_⟩
      intro j hj
      have h := mem_Icc.mp hj
      obtain rfl : j = i + 1 := by omega
      rfl
    · refine ⟨b, hb, by omega, by omega, ?_⟩
      intro j hj
      have h := mem_Icc.mp hj
      by_cases hji : j = i + 1
      · rw [hji]
      · have := hblock j (mem_Icc.mpr ⟨h.1, by omega⟩)
        omega

/- At a composite terminal index t the incomplete block has length <
minFac(t). In particular a composite terminal index forces total
excess greater than a quarter of the starting index. -/
theorem composite_cost {z t : ℕ} (hz : 79 ≤ z) (ha : a z = 0) (ht : z < t)
    (hpos : ∀ j ∈ Ico (z + 1) t, a j ≠ 0) (hat : a t = 0)
    (hc : ¬t.Prime) :
    z < 4 * (∑ j ∈ Ico (z + 1) t, (Nat.gcd (a j) j - 1)) := by
  obtain ⟨hcost, b, hb, _, hcharge, hblock⟩ :=
    path_bound (by omega : 0 < z) ha ht hpos
  have hlen := block_len (by omega : 0 < b) (i := t)
    (fun j hj => hpos j (mem_Ico.mpr
      ⟨hb.trans (mem_Ico.mp hj).1, (mem_Ico.mp hj).2⟩))
    hblock (Nat.minFac_prime (by omega : t ≠ 1)).one_lt
    (Nat.minFac_dvd t) (by rw [hat]; exact dvd_zero _)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < t) hc
  have hle : t ≤ 2 * z + 1 := by omega
  have hq : 4 * t.minFac ≤ z := by
    by_contra! hx
    nlinarith [Nat.mul_le_mul_right z hz]
  omega

theorem cost_bound (h₁ : H1) (h₂ : H2) {z t : ℕ} (hz : 79 ≤ z) (ha : a z = 0)
    (ht : z < t) (hpos : ∀ j ∈ Ico (z + 1) t, a j ≠ 0) :
    4 * (∑ j ∈ Ico (z + 1) t, (Nat.gcd (a j) j - 1)) ≤ z := by
  let s := (Ico (z + 1) t).filter (fun j => 1 < Nat.gcd (a j) j)
  let f : ℕ → ℕ := fun j => Nat.gcd (a j) j - 1
  have hc : s.card ≤ z.sqrt := h₁ z t hz ha ht hpos
  have hsum : (∑ j ∈ s, f j) = ∑ j ∈ Ico (z + 1) t, f j :=
    sum_filter_of_ne (fun j _ hj => by dsimp [f] at hj; omega)
  have hsq : (∑ j ∈ s, f j ^ 2) = ∑ j ∈ Ico (z + 1) t, f j ^ 2 :=
    sum_filter_of_ne (fun j _ hj => by
      by_contra! h
      exact hj (by simp [f, Nat.sub_eq_zero_of_le h]))
  have hcs : (∑ j ∈ s, f j) ^ 2 ≤ s.card * ∑ j ∈ s, f j ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f
  have hbound : (4 * ∑ j ∈ s, f j) ^ 2 ≤ z ^ 2 := calc
    _ = 16 * (∑ j ∈ s, f j) ^ 2 := by ring
    _ ≤ 16 * (s.card * ∑ j ∈ s, f j ^ 2) := Nat.mul_le_mul_left _ hcs
    _ ≤ 16 * z.sqrt * (∑ j ∈ s, f j ^ 2) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    _ ≤ z ^ 2 := by rw [hsq]; exact h₂ z t hz ha ht hpos
  rw [hsum] at hbound
  change 4 * (∑ j ∈ Ico (z + 1) t, f j) ≤ z
  by_contra! hx
  exact (Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)).not_ge hbound

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261301.main := by
  intro h₁ h₂ t ht hat
  by_cases hsmall : t ≤ 79
  · exact start_data.2 ⟨t, by omega⟩ ht hat
  let zeros := (Ico 79 t).filter (fun j => a j = 0)
  have hex : 79 ∈ zeros := mem_filter.mpr
    ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, start_data.1⟩
  let z := zeros.max' ⟨79, hex⟩
  obtain ⟨hm, ha⟩ := mem_filter.mp (show z ∈ zeros from max'_mem _ _)
  obtain ⟨hz, hzt⟩ := mem_Ico.mp hm
  have hpos : ∀ j ∈ Ico (z + 1) t, a j ≠ 0 := by
    intro j hj he
    obtain ⟨hjl, hjt⟩ := mem_Ico.mp hj
    have hjz : j ≤ z :=
      le_max' zeros j (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hjt⟩, he⟩)
    omega
  by_contra hc
  exact (composite_cost hz ha hzt hpos hat hc).not_ge (cost_bound h₁ h₂ hz ha hzt hpos)

end OMA.R_oeis_a261301_R2
