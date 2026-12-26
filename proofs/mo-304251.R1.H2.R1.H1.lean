import OMAReductions.R_mo_304251_R1_H2_R1
import Mathlib.Data.Nat.Choose.Lucas

section

open OMA.S_mo_304251 OMA.R_mo_304251_R1

private def upper (k : ℕ) (x : ℤ) (n : ℕ) : ℤ :=
  ∏ r ∈ Finset.range n, (x + k + r + 1)

private def lower (k : ℕ) (x : ℤ) (n : ℕ) : ℤ :=
  ∏ r ∈ Finset.range n, (x - k - r - 1)

private def term (k : ℕ) (x : ℤ) (j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (k + j) * (k.choose j : ℤ) ^ 3 * upper k x j * lower k x (k - j)

private def residual (k : ℕ) (x : ℤ) : ℤ := ∑ j ∈ Finset.range (k + 1), term k x j

private theorem product_upper (k p : ℕ) (x : ℤ) :
    upper k x p = ∏ r ∈ Finset.range p, (x + k + 1 + r) :=
  Finset.prod_congr rfl fun _ _ => by ring

/-- Reflect the lower block into an increasing block (chain lemma `prod_neg_range_eq`). -/
private theorem product_lower (k p : ℕ) (x : ℤ) :
    lower k x p = ∏ r ∈ Finset.range p, (x - k + p - 2 * p + r) :=
  (Finset.prod_congr rfl fun _ _ => by ring).trans (prod_neg_range_eq p _)

/-- A multiple of `p` times a congruence modulo `p` gives a congruence modulo `p ^ 2`. -/
private theorem multiply_block {p : ℕ} {b u v : ℤ} (hb : (p : ℤ) ∣ b)
    (h : (u : ZMod p) = v) : b * u ≡ b * v [ZMOD p ^ 2] :=
  Int.modEq_iff_dvd.2 (by
    rw [← mul_sub, sq]
    exact mul_dvd_mul hb ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h))

/-- Lucas: below `p`, the binomial row `p + s` agrees with the row `s` modulo `p`. -/
private theorem choose_low {p s j : ℕ} (hp : p.Prime) (hs : s < p) (hj : j < p) :
    ((p + s).choose j : ZMod p) = s.choose j := by
  have : Fact p.Prime := ⟨hp⟩
  simpa [hp.pos, Nat.mod_eq_of_lt, Nat.div_eq_of_lt, hs, hj] using
    (ZMod.intCast_eq_intCast_iff _ _ p).2
      (Choose.choose_modEq_choose_mod_mul_choose_div (n := p + s) (k := j))

private theorem residual_modEq {p s : ℕ} (x : ℤ) (hp : p.Prime) (hs : s < p) :
    residual (p + s) x ≡
      (upper (p + s) x p - lower (p + s) x p) * residual s x [ZMOD p ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  -- low indices `j ≤ s`: the lower product contains a full block of length `p`
  have hl : ∀ j ∈ Finset.range (s + 1),
      term (p + s) x j ≡ lower (p + s) x p * -term s x j [ZMOD p ^ 2] := fun j hj => by
    have := Finset.mem_range.1 hj
    rw [show term (p + s) x j = lower (p + s) x p * ((-1) ^ (p + s + j) *
        ((p + s).choose j : ℤ) ^ 3 * upper (p + s) x j *
        ∏ r ∈ Finset.range (s - j), (x - ↑(p + s) - ↑(p + r) - 1)) by
      unfold term lower
      rw [show p + s - j = p + (s - j) by omega, Finset.prod_range_add]
      ring]
    exact multiply_block (by rw [product_lower]; exact prod_consecutive_dvd p hp _)
      (by simp [term, upper, lower, pow_add, choose_low hp hs (show j < p by omega)])
  -- high indices `p + j`: the upper product contains a full block of length `p`
  have hu : ∀ j ∈ Finset.range (s + 1),
      term (p + s) x (p + j) ≡ upper (p + s) x p * term s x j [ZMOD p ^ 2] := fun j hj => by
    have := Finset.mem_range.1 hj
    rw [show term (p + s) x (p + j) = upper (p + s) x p * ((-1) ^ (p + s + (p + j)) *
        ((p + s).choose (s - j) : ℤ) ^ 3 *
        (∏ r ∈ Finset.range j, (x + ↑(p + s) + ↑(p + r) + 1)) * lower (p + s) x (s - j)) by
      unfold term upper
      rw [show p + s - (p + j) = s - j by omega, Finset.prod_range_add,
        Nat.choose_symm_of_eq_add (show p + s = p + j + (s - j) by omega)]
      ring]
    exact multiply_block (by rw [product_upper]; exact prod_consecutive_dvd p hp _)
      (by simp [term, upper, lower, pow_add, choose_low hp hs (show s - j < p by omega),
        Nat.choose_symm (show j ≤ s by omega)])
  -- middle indices: the binomial coefficient itself is divisible by `p`
  have hm : (p : ℤ) ^ 2 ∣ ∑ j ∈ Finset.Ico (s + 1) p, term (p + s) x j :=
    Finset.dvd_sum fun j hj => by
      have := Finset.mem_Ico.1 hj
      have hc : (p : ℤ) ∣ (p + s).choose j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        (by simp [choose_low hp hs this.2, Nat.choose_eq_zero_of_lt (show s < j by omega)])
      exact ((((pow_dvd_pow _ (by norm_num)).trans (pow_dvd_pow_of_dvd hc 3)).mul_left
        _).mul_right _).mul_right _
  unfold residual
  rw [show p + s + 1 = p + (s + 1) by omega, Finset.sum_range_add,
    ← Finset.sum_range_add_sum_Ico _ (show s + 1 ≤ p by omega)]
  have := ((int_modEq_sum _ _ _ _ hl).add (Int.modEq_zero_iff_dvd.2 hm)).add
    (int_modEq_sum _ _ _ _ hu)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_neg_distrib] at this
  convert this using 1
  ring

/-- In a consecutive block, the index of the unique multiple lies in the block. -/
private theorem block_multiple (p : ℕ) (hp : p.Prime) (a : ℤ) :
    ∃ r < p, ∃ q : ℤ, a + r = q * p ∧
      (∏ t ∈ Finset.range p, (a + t)) ≡ -(q * p) [ZMOD p ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a + (-a : ZMod p).val) p).1 (by simp)
  have h : a + (-a : ZMod p).val = q * p := by linarith
  exact ⟨_, ZMod.val_lt _, q, h, prod_consecutive_modEq_sq p hp a q _ (ZMod.val_lt _) h⟩

theorem OMA.solution : OMA.R_mo_304251_R1_H2_R1.H1 := by
  intro k m p hkm hp hp7 hpk hkp hz s x
  have he : p + s = k := by dsimp [s]; omega
  have hzero : residual k x = 0 := residual_eq_zero_of_racahSum_eq_zero k m hkm hz
  have h := residual_modEq x hp (show s < p by omega)
  obtain ⟨ru, hru, qu, huq, hu⟩ := block_multiple p hp (x + k + 1)
  obtain ⟨rl, hrl, ql, hlq, hl⟩ := block_multiple p hp (x - k + p - 2 * p)
  rw [he, hzero, product_upper, product_lower] at h
  have := (h.trans ((hu.sub hl).mul_right _)).dvd
  rw [sq, sub_zero, show (-(qu * p) - -(ql * p)) * residual s x =
      p * -((qu - ql) * residual s x) by ring,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.2 hp.ne_zero), dvd_neg] at this
  exact ((Nat.prime_iff_prime_int.1 hp).dvd_or_dvd this).resolve_left fun h =>
    by nlinarith [Int.le_of_dvd (by nlinarith) h]

end
