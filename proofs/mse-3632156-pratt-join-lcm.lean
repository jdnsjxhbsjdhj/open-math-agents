import OMAStatements.S_mse_3632156_pratt_join_lcm
import Mathlib

open OMA.S_mse_3632156_pratt_join_lcm

namespace PrattJoin

private lemma sub_div {p w : ℕ} (hp : p.Prime) : p * w - p * w / p = (p - 1) * w := by
  rw [Nat.mul_div_cancel_left w hp.pos, Nat.sub_mul, one_mul]

private lemma below_le {x y : ℕ+} (h : Below x y) : (x : ℕ) ≤ y := by
  induction h with
  | refl => exact le_rfl
  | tail _ hc ih =>
    obtain ⟨p, -, -, he⟩ := hc
    exact ih.trans (he.le.trans (Nat.sub_le _ _))

/-- A path from `y` down to a number not divisible by `p ^ k` can use its `p`-move first. -/
private lemma move_first {p k : ℕ} (hp : p.Prime) {x y : ℕ+} (h : Below x y) :
    p ^ k ∣ (y : ℕ) → ¬ p ^ k ∣ (x : ℕ) →
      ∀ y' : ℕ+, (y' : ℕ) = (y : ℕ) - (y : ℕ) / p → Below x y' := by
  induction h with
  | refl => exact fun h1 h2 => absurd h1 h2
  | @tail z y hxz hc ih =>
    intro hy hx y' hy'
    obtain ⟨q, hq, ⟨w, hw⟩, hz⟩ := hc
    have hk : k ≠ 0 := by
      rintro rfl
      simp at hx
    rw [hw, sub_div hq] at hz
    by_cases hqp : q = p
    · subst hqp
      have : y' = z := PNat.coe_injective (by rw [hy', hz, hw, sub_div hq])
      exact this ▸ hxz
    · have hco : Nat.Coprime (p ^ k) q :=
        Nat.Coprime.pow_left k ((Nat.coprime_primes hp hq).2 (Ne.symm hqp))
      have hpw : p ^ k ∣ w := hco.dvd_of_dvd_mul_left (hw ▸ hy)
      obtain ⟨v, hv⟩ := (dvd_pow_self p hk).trans hpw
      have hzv : (z : ℕ) = p * ((q - 1) * v) := by rw [hz, hv]; ring
      have hyv : (y : ℕ) = p * (q * v) := by rw [hw, hv]; ring
      have hpos : 0 < (p - 1) * ((q - 1) * v) := by
        have h0 := z.pos
        rw [hzv] at h0
        exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (Nat.pos_of_mul_pos_left h0)
      have hy2 : (y' : ℕ) = q * ((p - 1) * v) := by
        rw [hy', hyv, sub_div hp]; ring
      refine (ih (hz ▸ Dvd.dvd.mul_left hpw _) hx ⟨_, hpos⟩ ?_).tail
        ⟨q, hq, ⟨_, hy2⟩, ?_⟩
      · rw [hzv, sub_div hp]; rfl
      · rw [hy2, sub_div hq]
        change (p - 1) * ((q - 1) * v) = _
        ring

theorem solved : ∀ a b j : ℕ+, IsJoin a b j → (j : ℕ) ∣ Nat.lcm (a : ℕ) (b : ℕ) := by
  rintro a b j ⟨ha, hb, hj⟩
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p k hp hpk => ?_
  by_contra hn
  have hna : ¬ p ^ k ∣ (a : ℕ) := fun h => hn (h.trans (Nat.dvd_lcm_left _ _))
  have hnb : ¬ p ^ k ∣ (b : ℕ) := fun h => hn (h.trans (Nat.dvd_lcm_right _ _))
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hna
  obtain ⟨w, hw⟩ := (dvd_pow_self p hk).trans hpk
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ j.pos)
  have hpos : 0 < (j : ℕ) - (j : ℕ) / p := by
    rw [hw, sub_div hp]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) hw0
  have h := below_le (hj ⟨_, hpos⟩ (move_first hp ha hpk hna _ rfl)
    (move_first hp hb hpk hnb _ rfl))
  have hlt : (j : ℕ) / p ≠ 0 := by
    rw [hw, Nat.mul_div_cancel_left w hp.pos]
    exact hw0.ne'
  exact absurd h (not_le.2 (Nat.sub_lt j.pos (Nat.pos_of_ne_zero hlt)))

end PrattJoin

theorem OMA.solution : type_of% @OMA.S_mse_3632156_pratt_join_lcm.main :=
  PrattJoin.solved
