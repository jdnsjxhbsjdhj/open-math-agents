import OMAReductions.R_Erdos942_erdos_942_R3

namespace OMA.R_Erdos942_erdos_942_R3_H1_R1
open Filter Erdos942

/-- Split each positive prime exponent into an even part and either zero or three. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → Nat.Powerful x →
    ∃ b a : ℕ, 0 < b ∧ Squarefree b ∧ 0 < a ∧ x = a^2 * b^3

/-- Count distinct squarefree denominators on just one scale.
Equivalently, [n / b^(3/2), (n+1) / b^(3/2)) must contain an integer. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, 0 < B → ∀ s : Finset ℕ,
    (∀ b ∈ s, B ≤ b ∧ b < 2*B ∧ Squarefree b ∧
      ∃ a : ℕ, n^2 ≤ a^2 * b^3 ∧ a^2 * b^3 < (n+1)^2) →
    (s.card : ℝ) ≤ Real.log n ^ C

lemma separation (n a c d : ℕ) (hd : 1 ≤ d) (ha : n^2 ≤ a^2*d)
    (hc : c^2*d < (n+1)^2) : c ≤ a := by
  have h : n ≤ a*d := by
    have hh : n^2 ≤ (a*d)^2 := by
      rw [mul_pow]
      exact ha.trans (Nat.mul_le_mul_left _ (by nlinarith))
    exact le_of_not_gt fun hgt => (Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)).not_ge hh
  by_contra! he
  have hh := Nat.mul_le_mul_right d (show (a+1)^2 ≤ c^2 by nlinarith)
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos942_erdos_942_R3.H1 := by
  classical
  intro rep count
  obtain ⟨C, hC⟩ := count
  refine ⟨2 + C, ?_⟩
  have hlog : ∀ᶠ n : ℕ in atTop, 3 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 3)
  filter_upwards [hC, hlog, eventually_gt_atTop 0] with n hn hl hn0
  let s := (Finset.Ico (n^2) ((n+1)^2)).filter Nat.Powerful
  have data' : ∀ x ∈ s, ∃ b a : ℕ, 0 < b ∧ Squarefree b ∧ 0 < a ∧
      x = a^2*b^3 ∧ n^2 ≤ a^2*b^3 ∧ a^2*b^3 < (n+1)^2 := by
    intro x hx
    obtain ⟨hi, hp⟩ := Finset.mem_filter.mp hx
    obtain ⟨lo, up⟩ := Finset.mem_Ico.mp hi
    obtain ⟨b,a,hb,hf,ha,rfl⟩ := rep x (lt_of_lt_of_le (by positivity) lo) hp
    exact ⟨b,a,hb,hf,ha,rfl,lo,up⟩
  choose! b a hb hf ha he lo up using data'
  have inj : Set.InjOn b s := by
    intro x hx y hy eq
    have uy := up y hy
    have ly := lo y hy
    rw [← eq] at uy ly
    have hd : 1 ≤ b x ^ 3 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (hb x hx).ne')
    have e := le_antisymm (separation n _ _ _ hd ly (up x hx))
      (separation n _ _ _ hd (lo x hx) uy)
    rw [he x hx, he y hy, e, eq]
  let t := Finset.range (Nat.log 2 n + 1)
  have maps : (s : Set ℕ).MapsTo (fun x => Nat.log 2 (b x)) t := by
    intro x hx
    have h₁ := hb x hx
    have h₂ := ha x hx
    have h₃ : b x ^ 2 ≤ a x ^ 2 * b x ^ 3 := by
      calc
        _ ≤ b x ^ 3 := Nat.pow_le_pow_right h₁ (by decide)
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
    have le : b x ≤ n := by nlinarith [up x hx]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right le))
  have size : (t.card : ℝ) ≤ Real.log n ^ (2 : ℝ) := by
    simp only [t, Finset.card_range, Nat.cast_add, Nat.cast_one, Real.rpow_two]
    have h := Real.natLog_le_logb n 2
    rw [Real.logb, Nat.cast_ofNat] at h
    have h' : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
      apply (div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)).mpr
      nlinarith [Real.log_two_gt_d9]
    nlinarith
  change (s.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise maps, Nat.cast_sum, Real.rpow_add (by linarith : 0 < Real.log n)]
  refine le_trans (Finset.sum_le_sum (g := fun _ => Real.log n ^ C) ?_) ?_
  · intro i _
    let u := s.filter fun x => Nat.log 2 (b x) = i
    change (u.card : ℝ) ≤ _
    rw [← Finset.card_image_of_injOn (inj.mono (Finset.filter_subset _ s))]
    apply hn (2^i) (by positivity)
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs,hi⟩ := Finset.mem_filter.mp hx
    rw [← hi, mul_comm 2, ← pow_succ]
    exact ⟨Nat.pow_log_le_self _ (hb x hs).ne', Nat.lt_pow_succ_log_self (by decide) _,
      hf x hs, a x, lo x hs, up x hs⟩
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right size (Real.rpow_nonneg (by linarith) _)

end OMA.R_Erdos942_erdos_942_R3_H1_R1
