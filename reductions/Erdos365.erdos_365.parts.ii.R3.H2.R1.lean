import OMAReductions.R_Erdos365_erdos_365_parts_ii_R3

namespace OMA.R_Erdos365_erdos_365_parts_ii_R3_H2_R1
open Filter Finset

/-- In the product of two consecutive powerful numbers, take one cube
for each prime of odd valuation. All remaining valuations are even. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Nat.Powerful n → Nat.Powerful (n+1) →
    ∃ d a : ℕ, Squarefree d ∧ 0 < a ∧ n*(n+1) = d^3*a^2

/-- Count discriminant parameters admitting a small positive Pell solution
whose second coordinate is divisible by the parameter. -/
def H2 : Prop := by
  classical
  let block := fun x j : ℕ => (Ico (2^j) (2^(j+1))).filter (fun d : ℕ =>
      Squarefree d ∧ ∃ u v : ℕ, u ≤ 2*x+1 ∧ 0 < v ∧ u^2 = 1 + d^3*v^2)
  exact
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ x : ℕ in atTop, ∀ j : ℕ,
    ((block x j).card : ℝ) ≤ C * Real.log x ^ k

theorem main : H1 → H2 → OMA.R_Erdos365_erdos_365_parts_ii_R3.H2 := by
  classical
  rintro dec ⟨C, hp, k, h⟩
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(3 / Real.log 2) * C, by positivity, k+1, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with x hx hx2
  intro S hs gap
  let block := fun x j : ℕ => (Ico (2^j) (2^(j+1))).filter (fun d : ℕ =>
      Squarefree d ∧ ∃ u v : ℕ, u ≤ 2*x+1 ∧ 0 < v ∧ u^2 = 1 + d^3*v^2)

  choose! d a hd using fun n hn =>
    dec n (hs n hn).1 (hs n hn).2.2.1 (hs n hn).2.2.2
  have sep (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ S) (lt : n < m)
      (eq : d n = d m) : False := by
    apply gap n hn m hm lt (d m ^ 3 * a n * a m)
    rw [mul_assoc (n*(n+1)), (hd n hn).2.2, (hd m hm).2.2, eq]
    ring
  let T := range (Nat.log 2 x + 2)
  have cover : S.image d ⊆ T.biUnion (block x) := by
    intro b hb
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hb
    obtain ⟨sf, ha, he⟩ := hd n hn
    obtain ⟨hn0, hnx, _⟩ := hs n hn
    have dp : 0 < d n := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz] at he
      simp [hn0.ne'] at he
    have db : d n ≤ x+1 := by
      have hsq : d n ^ 2 ≤ (x+1)^2 := calc
        _ ≤ d n ^ 3 * a n ^ 2 := Nat.le_trans
          (Nat.pow_le_pow_right dp (by decide : 2 ≤ 3))
          (Nat.le_mul_of_pos_right _ (by positivity))
        _ = n*(n+1) := he.symm
        _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    have hj := Nat.log_mono_right (b := 2) (show d n ≤ 2^(Nat.log 2 x + 1) by omega)
    rw [Nat.log_pow (by decide : 1 < 2)] at hj
    refine mem_biUnion.mpr ⟨Nat.log 2 (d n), mem_range.mpr (by omega), ?_⟩
    unfold block
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 dp.ne',
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) _⟩, sf,
      2*n+1, 2*a n, by omega, by omega, ?_⟩
    calc
      _ = 1 + 4*(n*(n+1)) := by ring
      _ = _ := by rw [he]; ring
  have inj : Set.InjOn d ↑S := by
    intro n hn m hm eq
    rcases lt_trichotomy n m with lt | e | gt
    · exact (sep n hn m hm lt eq).elim
    · exact e
    · exact (sep m hm n hn gt eq.symm).elim
  have hxlog : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by exact_mod_cast hx2)
  have ht : (T.card : ℝ) ≤ (3 / Real.log 2) * Real.log x := by
    have hlog := Real.natLog_le_logb x 2
    simp only [Real.logb, Nat.cast_ofNat] at hlog
    simp only [T, card_range, Nat.cast_add, Nat.cast_ofNat]
    have hh := (le_div_iff₀ hl).mp hlog
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    linarith
  have hc := (card_le_card cover).trans (card_biUnion_le)
  rw [card_image_of_injOn inj] at hc
  calc
    _ ≤ ∑ j ∈ T, ((block x j).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ _j ∈ T, C * Real.log x ^ k := sum_le_sum fun j _ => hx j
    _ = (T.card : ℝ) * (C * Real.log x ^ k) := by simp
    _ ≤ ((3 / Real.log 2) * Real.log x) * (C * Real.log x ^ k) :=
      mul_le_mul_of_nonneg_right ht (mul_nonneg hp.le (pow_nonneg (hl.le.trans hxlog) _))
    _ = _ := by rw [pow_succ]; ring

end OMA.R_Erdos365_erdos_365_parts_ii_R3_H2_R1
