import OMAReductions.R_Erdos396_erdos_396_R7_H2_R4_H2_R1

/-! Counting cofactors by excluding the largest digit in each position. -/

open Finset Filter

private def freeDigits (p q : ℕ) : Prop :=
  ∀ a : ℕ, 1 ≤ a → q % p ^ a + q % p ^ a < p ^ a

private lemma freeDiv {p q : ℕ} (h : freeDigits p q) :
    freeDigits p (q / p) := by
  intro a ha
  have hh := h (a + 1) (by omega)
  rw [pow_succ'] at hh
  rw [← Nat.mod_mul_right_div_self]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
  rw [Nat.mul_add]
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_div_le _ _)) hh

private lemma coverFree (p B : ℕ) (hp : 1 < p) (r : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (p - 1) ^ r * B ∧
      ∀ q < p ^ r * B, freeDigits p q → q ∈ S := by
  induction r with
  | zero => exact ⟨range B, by simp, fun q h _ => mem_range.mpr (by simpa using h)⟩
  | succ r ih =>
    obtain ⟨S, hs, hc⟩ := ih
    refine ⟨(range (p - 1) ×ˢ S).image (fun x => x.1 + p * x.2),
      card_image_le.trans ?_, ?_⟩
    · rw [card_product, card_range, pow_succ', mul_assoc]
      exact Nat.mul_le_mul_left _ hs
    intro q hq hf
    have hd := hf 1 le_rfl
    rw [pow_one] at hd
    refine mem_image.mpr ⟨(q % p, q / p), mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega), hc _ ?_ (freeDiv hf)⟩, Nat.mod_add_div q p⟩
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
    rw [pow_succ] at hq
    exact hq.trans_eq (by ring)

private lemma smallPower (p C : ℕ) (hp : 1 < p) :
    ∃ r : ℕ, C * (p - 1) ^ r ≤ p ^ r := by
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℚ) < 1 / (C + 1 : ℚ) by positivity)
    (show ((↑(p - 1 : ℕ) : ℚ) / p) < 1 by
      exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (show p - 1 < p by omega)))
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hr
  have h : (p - 1) ^ r * (C + 1) < p ^ r := by exact_mod_cast hr
  refine ⟨r, ?_⟩
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.le_succ C)).trans h.le

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R7_H2_R4_H2_R1.H1 := by
  intro k M p L hm hp
  obtain ⟨r, hr⟩ := smallPower p (2 * L * (k + 2) * M) hp.one_lt
  filter_upwards [eventually_ge_atTop (p ^ r)] with T ht
  let b := T / p ^ r + 1
  obtain ⟨S, hs, hc⟩ := coverFree p (M * b) hp.one_lt r
  refine ⟨(range (k + 2) ×ˢ S).image (fun x => (p * x.2 + x.1) / M - 1), ?_, ?_⟩
  · apply le_trans (Nat.mul_le_mul_left L card_image_le)
    rw [card_product, card_range]
    apply le_trans (Nat.mul_le_mul_left L (Nat.mul_le_mul_left (k + 2) hs))
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    calc
      _ = (2 * L * (k + 2) * M * (p - 1) ^ r) * b := by ring
      _ ≤ p ^ r * b := Nat.mul_le_mul_right _ hr
      _ ≤ 2 * T := by
        unfold b
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.mul_div_le T (p ^ r)
        omega
  intro t ht' hn i hi hd
  dsimp only
  by_contra h
  apply hn
  let n := M * (t + 1) - 1 - i
  have hf : freeDigits p (n / p) := fun a ha =>
    lt_of_not_ge fun he => h ⟨a, ha, he⟩
  have hb : T < p ^ r * b := by
    unfold b
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div T (p ^ r)
    have := Nat.mod_lt T (pow_pos hp.pos r)
    omega
  have hq : n / p < p ^ r * (M * b) := by
    calc
      _ ≤ n := Nat.div_le_self _ _
      _ ≤ M * (t + 1) := by unfold n; omega
      _ ≤ M * T := Nat.mul_le_mul_left _ (mem_range.mp ht')
      _ < M * (p ^ r * b) := Nat.mul_lt_mul_of_pos_left hb hm
      _ = _ := by ring
  refine mem_image.mpr ⟨(M * (t + 1) - n, n / p),
    mem_product.mpr ⟨mem_range.mpr (by dsimp [n]; omega), hc _ hq hf⟩, ?_⟩
  change (p * (n / p) + (M * (t + 1) - n)) / M - 1 = t
  have he : p * (n / p) = n := Nat.mul_div_cancel' hd
  rw [he, Nat.add_sub_of_le (show n ≤ M * (t + 1) by unfold n; omega),
    Nat.mul_div_cancel_left _ hm]
  omega
