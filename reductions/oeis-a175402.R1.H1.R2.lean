import OMAReductions.R_oeis_a175402_R1

-- Credit: @kumagi
/-!
Source: https://oeis.org/A175402 and https://oeis.org/A020665.

Use the periodicity of the last five digits and a finite computation.
On the remaining exponents consider Ramanujan sums of orders 2, 5 and 10
over the low ⌊e/4⌋ positions. The sum of the three contributions plus
the block length counts zero digits with multiplicity ten.
-/

namespace OMA.R_oeis_a175402_R1_H1_R2
open Finset

/-- One-sided parity bias. -/
def H1 : Prop := ∀ b e : ℕ, b ∈ [2, 3, 5] → 5087 ≤ e →
  (∀ j < 5, b ^ (5 + (e-5)%5000) / 10 ^ j % 10 ≠ 0) →
  let d (i : ℕ) := b ^ e / 10 ^ i % 10
  (-(↑(e/4 : ℕ) : ℤ)) < 5 * ∑ i ∈ range (e/4), (-1 : ℤ) ^ d i

/-- One-sided bias modulo 5. -/
def H2 : Prop := ∀ b e : ℕ, b ∈ [2, 3, 5] → 5087 ≤ e →
  (∀ j < 5, b ^ (5 + (e-5)%5000) / 10 ^ j % 10 ≠ 0) →
  let d (i : ℕ) := b ^ e / 10 ^ i % 10
  (-2 * (↑(e/4 : ℕ) : ℤ)) < 5 * ∑ i ∈ range (e/4), (if d i % 5 = 0 then (4 : ℤ) else -1)

/-- The mixed term, the Ramanujan sum of order 10. -/
def H3 : Prop := ∀ b e : ℕ, b ∈ [2, 3, 5] → 5087 ≤ e →
  (∀ j < 5, b ^ (5 + (e-5)%5000) / 10 ^ j % 10 ≠ 0) →
  let d (i : ℕ) := b ^ e / 10 ^ i % 10
  (-2 * (↑(e/4 : ℕ) : ℤ)) < 5 * ∑ i ∈ range (e/4),
    (-1 : ℤ) ^ d i * (if d i % 5 = 0 then (4 : ℤ) else -1)

theorem digit_witness {n j : ℕ} (h : 10 ^ (j+1) ≤ n) (hz : n / 10 ^ j % 10 = 0) :
    0 ∈ (Nat.digits 10 n).reverse.tail := by
  let l := Nat.digits 10 n
  have hl : j + 1 < l.length := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr h
  have hd : l[j] = 0 := by
    rw [← List.getD_eq_getElem l 0 (by omega)]
    exact (Nat.getD_digits n j (by decide : 2 ≤ 10)).trans hz
  let i := l.length - 2 - j
  have hi : i < l.reverse.tail.length := by
    rw [List.length_tail, List.length_reverse]
    unfold i
    omega
  have he : l.reverse.tail[i] = 0 := by
    rw [List.getElem_tail, List.getElem_reverse]
    have hji : l.length - 1 - (i + 1) = j := by unfold i; omega
    simpa only [hji] using hd
  exact he ▸ List.getElem_mem hi

theorem enough_digits {b e j : ℕ} (hb : 2 ≤ b) (hj : j < e / 4) :
    10 ^ (j+1) ≤ b ^ e := by
  calc
    10 ^ (j+1) ≤ (2 ^ 4) ^ (j+1) := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (4 * (j+1)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ b ^ e := Nat.pow_le_pow_left hb e

theorem period {b : ℕ} (hb : b ∈ [2, 3, 5]) (s k : ℕ) :
    b ^ (5 + s + 5000 * k) ≡ b ^ (5 + s) [MOD 100000] := by
  have base : b ^ (5 + 5000) ≡ b ^ 5 [MOD 100000] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [show 5 + s + 5000 * (k + 1) = 5 + 5000 + (s + 5000*k) by omega, pow_add]
    apply (base.mul_right _).trans
    rw [← pow_add, ← Nat.add_assoc]
    exact ih

theorem low_digit {b e j : ℕ} (hb : b ∈ [2, 3, 5]) (he : 87 ≤ e) (hj : j < 5) :
    b ^ e / 10 ^ j % 10 = b ^ (5 + (e-5)%5000) / 10 ^ j % 10 := by
  have h := period hb ((e-5)%5000) ((e-5)/5000)
  rw [show 5 + (e-5)%5000 + 5000*((e-5)/5000) = e by omega] at h
  have hd : 10 ^ j * 10 ∣ (100000 : ℕ) := by
    rw [← pow_succ]
    exact pow_dvd_pow 10 (show j + 1 ≤ 5 by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (b ^ (5 + (e-5)%5000))]
  exact congrArg (fun x => x / 10 ^ j) (h.of_dvd hd)

/-- A zero at any of the five tested positions persists along the progression. -/
theorem progression {b e : ℕ} (hb : b ∈ [2, 3, 5]) (he : 87 ≤ e)
    (hz : ∃ j < 5, b ^ (5 + (e-5)%5000) / 10 ^ j % 10 = 0) :
    0 ∈ (Nat.digits 10 (b ^ e)).reverse.tail := by
  obtain ⟨j, hj, hz⟩ := hz
  have hb2 : 2 ≤ b := by simp at hb; omega
  exact digit_witness (enough_digits hb2 (by omega : j < e / 4))
    ((low_digit hb he hj).trans hz)

/- Counts of the covered residue classes e = 5 + r (mod 5000).
Enumerate r = 100a + i, 0 ≤ a < 50 and 0 ≤ i < 100. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem coverage :
    [2, 3, 5].map (fun b => ((List.range 50).map (fun a =>
      ((List.range 100).filter (fun i => (List.range 5).any (fun j =>
        b ^ (5 + 100*a + i) / 10 ^ j % 10 == 0))).length)).sum) =
      [1724, 2084, 1875] := by
  decide +kernel

/- The finite computation searches for a witness within the low 100 positions.
The additional inequality prevents counting leading padding as a zero. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem prefix_check :
    ∀ b : ℕ, b ∈ [2, 3, 5] → (List.range 50).all (fun r =>
      (List.range 100).all (fun i => (List.range 100).any (fun j =>
        let n := b ^ (87 + 100*r + i)
        decide (10 ^ (j+1) ≤ n ∧ n / 10 ^ j % 10 = 0)))) = true := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> decide +kernel

theorem finite_range {b e : ℕ} (hb : b ∈ [2, 3, 5]) (he : 87 ≤ e) (hu : e < 5087) :
    0 ∈ (Nat.digits 10 (b ^ e)).reverse.tail := by
  have h := prefix_check
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨j, _, hj⟩ := h b hb ((e-87)/100) (by omega) ((e-87)%100) (by omega)
  rw [show 87 + 100*((e-87)/100) + (e-87)%100 = e by omega] at hj
  exact digit_witness hj.1 hj.2

theorem resolve_digit {d : ℕ} (hd : d < 10) :
    (1 : ℤ) + (-1 : ℤ)^d + (if d % 5 = 0 then (4 : ℤ) else -1) +
      (-1 : ℤ)^d * (if d % 5 = 0 then (4 : ℤ) else -1) =
    if d = 0 then 10 else 0 := by
  interval_cases d <;> decide

theorem count_zeros (d : ℕ → ℕ) (m : ℕ) (hd : ∀ i, d i < 10) :
    (m : ℤ) + (∑ i ∈ range m, (-1 : ℤ)^d i) +
      (∑ i ∈ range m, if d i % 5 = 0 then (4 : ℤ) else -1) +
      (∑ i ∈ range m, (-1 : ℤ)^d i * (if d i % 5 = 0 then (4 : ℤ) else -1)) =
      ((range m).filter (fun i => d i = 0)).card * (10 : ℤ) := by
  have h := Finset.sum_congr (s₁ := range m) rfl (fun i _ => resolve_digit (hd i))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  rw [h, ← sum_filter, sum_const, nsmul_eq_mul]

theorem remaining (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {b e : ℕ} (hb : b ∈ [2, 3, 5]) (he : 5087 ≤ e)
    (hs : ∀ j < 5, b ^ (5 + (e-5)%5000) / 10 ^ j % 10 ≠ 0) :
    0 ∈ (Nat.digits 10 (b ^ e)).reverse.tail := by
  let d (i : ℕ) := b ^ e / 10 ^ i % 10
  have c := count_zeros d (e/4) (fun i => Nat.mod_lt _ (by decide))
  have hpos : 0 < ((range (e/4)).filter (fun i => d i = 0)).card := by
    have a := h₁ b e hb he hs
    have f := h₂ b e hb he hs
    have g := h₃ b e hb he hs
    dsimp only at a f g
    unfold d at c ⊢
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at c
    linarith
  obtain ⟨j, hj⟩ := card_pos.mp hpos
  obtain ⟨hj, hz⟩ := mem_filter.mp hj
  have hb2 : 2 ≤ b := by simp at hb; omega
  exact digit_witness (enough_digits hb2 (mem_range.mp hj)) hz

theorem prime_bases (h₁ : H1) (h₂ : H2) (h₃ : H3)
    {b e : ℕ} (hb : b ∈ [2, 3, 5]) (he : 87 ≤ e) :
    0 ∈ (Nat.digits 10 (b ^ e)).reverse.tail := by
  by_cases hu : e < 5087
  · exact finite_range hb he hu
  by_cases hz : ∃ j < 5, b ^ (5 + (e-5)%5000) / 10 ^ j % 10 = 0
  · exact progression hb he hz
  push Not at hz
  exact remaining h₁ h₂ h₃ hb (by omega) hz

theorem main : H1 → H2 → H3 → OMA.R_oeis_a175402_R1.H1 := by
  intro h₁ h₂ h₃ b e hb hu he
  by_cases h4 : b = 4
  · rw [h4, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact prime_bases h₁ h₂ h₃ (by decide) (by omega)
  · exact prime_bases h₁ h₂ h₃ (by simp; omega) he


end OMA.R_oeis_a175402_R1_H1_R2
