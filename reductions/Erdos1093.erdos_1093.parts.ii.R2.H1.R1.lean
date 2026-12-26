import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R2

/-!
At scale m, remove the common divisor from a close pair. The resulting
coprime integers have disjoint prime supports and their gap can only shrink.
The open estimate H1 concerns only these primitive pairs, with the smoothness
cutoff fixed independently of their height. H2 is proved below.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R2_H1_R1

/-- For sufficiently large m, coprime smooth pairs with small gap have
upper endpoint below the square root of 2^m. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ x y : ℕ, 0 < x → x < y → Nat.Coprime x y →
    (y - x) ^ 3 < m ^ 4 →
    (∀ p : ℕ, p.Prime → p ∣ x * y → p ^ 3 < m ^ 4) → y ^ 2 < 2 ^ m

/-- Even the crude bound m^4 for the common divisor consumes less than
half the available logarithmic height. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → m ^ 8 < 2 ^ m

theorem growth : H2 := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 8 (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨N, fun m hm => ?_⟩
  have ht : (m : ℝ) ^ 8 / 2 ^ m < 1 := hN m hm
  have hl := (div_lt_one (by positivity : (0 : ℝ) < 2 ^ m)).mp ht
  exact_mod_cast hl

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_ii_R2.H1 := by
  rintro ⟨M, hM⟩ ⟨N, hN⟩
  refine ((Set.finite_Iic (2 ^ (M + N) : ℕ)).prod (Set.finite_Iic (2 ^ (M + N) : ℕ))).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hab, hg, hp⟩
  change 0 < a at ha
  change a < b at hab
  let m := Nat.log 2 b
  change (b - a) ^ 3 < m ^ 4 at hg
  have hb : 0 < b := by omega
  suffices hm : m < M + N by
    have he := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hb.ne').mp hm
    exact ⟨(hab.trans he).le, he.le⟩
  by_contra! h
  let d := Nat.gcd a b
  let x := a / d
  let y := b / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left b ha
  have hx : x * d = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hy : y * d = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hx0 : 0 < x := Nat.pos_of_mul_pos_right (hx.symm ▸ ha : 0 < x * d)
  have hxy : x < y := lt_of_mul_lt_mul_right (by rw [hx, hy]; exact hab) (Nat.zero_le d)
  have he : (y - x) * d = b - a := by rw [Nat.sub_mul, hx, hy]
  have hs : y - x ≤ b - a := he ▸ Nat.le_mul_of_pos_right (y - x) hd
  have hdg : d ≤ b - a := he ▸ Nat.le_mul_of_pos_left d (by omega : 0 < y - x)
  have hc : Nat.Coprime x y := Nat.coprime_div_gcd_div_gcd hd
  have hy2 : y ^ 2 < 2 ^ m := by
    apply hM m (by omega) x y hx0 hxy hc ((Nat.pow_le_pow_left hs 3).trans_lt hg)
    intro p hprime hdiv
    exact hp p hprime (hdiv.trans (mul_dvd_mul (show x ∣ a from ⟨d, hx.symm⟩)
      (show y ∣ b from ⟨d, hy.symm⟩)))
  have hd4 : d ≤ m ^ 4 :=
    hdg.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) (b - a)).trans hg.le)
  have hd2 : d ^ 2 < 2 ^ m := by
    calc d ^ 2 ≤ (m ^ 4) ^ 2 := Nat.pow_le_pow_left hd4 2
      _ = m ^ 8 := by ring
      _ < 2 ^ m := hN m (by omega)
  have hlow : 2 ^ m ≤ b := Nat.pow_log_le_self 2 hb.ne'
  have hhigh : b ^ 2 < (2 ^ m) ^ 2 := by
    rw [← hy, mul_pow, pow_two (2 ^ m)]
    exact Nat.mul_lt_mul_of_lt_of_lt hy2 hd2
  exact (Nat.not_lt_of_le (Nat.pow_le_pow_left hlow 2)) hhigh

end OMA.R_Erdos1093_erdos_1093_parts_ii_R2_H1_R1
