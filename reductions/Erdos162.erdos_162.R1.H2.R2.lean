import OMAReductions.R_Erdos162_erdos_162_R1

namespace OMA.R_Erdos162_erdos_162_R1_H2_R2

open Filter Topology Erdos162

-- Restrict a witnessing colouring to a smaller vertex set.
def H1 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 → Monotone (fun n : ℕ => F n α)

-- Power amplification. Allow a small loss per factor and a fixed setup cost
-- depending on the base. No comparison of unrelated sizes is required.
def H2 : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∃ C : ℝ, ∀ k : ℕ,
      (F (m ^ k) α : ℝ) ≤ k * ((F m α : ℝ) + ε * Real.log m) + C


lemma transfer {α : ℝ} (hm : Monotone (fun n : ℕ => F n α))
    {m : ℕ} (hm1 : 1 < m) {ε C b : ℝ} (he : 0 < ε)
    (hp : ∀ k : ℕ, (F (m ^ k) α : ℝ) ≤ k * ((F m α : ℝ) + ε * Real.log m) + C)
    (hb : ((F m α : ℝ) / Real.log m) + ε < b) :
    ∀ᶠ n : ℕ in atTop, ((F n α : ℝ) / Real.log n) < b := by
  have hl := Real.log_pos (show (1 : ℝ) < m by exact_mod_cast hm1)
  let a := ((F m α : ℝ) / Real.log m) + ε
  have ha : 0 ≤ a := add_nonneg (div_nonneg (by positivity) hl.le) he.le
  have hid : (F m α : ℝ) + ε * Real.log m = a * Real.log m := by
    unfold a
    rw [add_mul, div_mul_cancel₀ _ hl.ne']
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually
    (eventually_gt_atTop ((a * Real.log m + C) / (b - a)))] with n hn hlarge
  have hcost := (div_lt_iff₀ (show 0 < b - a from sub_pos.mpr hb)).mp hlarge
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (show 1 ≤ n by omega) hm1
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (m : ℝ) ^ k)
    (show (m : ℝ) ^ k ≤ n by exact_mod_cast hk)
  rw [Real.log_pow] at hlog
  apply (div_lt_iff₀ (Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega)))).2
  have hmono : (F n α : ℝ) ≤ F (m ^ (k + 1)) α := by exact_mod_cast hm hk'.le
  refine lt_of_le_of_lt (hmono.trans (hp (k + 1))) ?_
  rw [hid, Nat.cast_add, Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left hlog ha, hcost]

theorem main : H1 → H2 → OMA.R_Erdos162_erdos_162_R1.H2 := by
  intro h1 h2 α h0 hα
  have hm := h1 α h0 hα
  have amp := h2 α h0 hα
  obtain ⟨m, hm1, C, hp⟩ := ((eventually_gt_atTop (1 : ℕ)).and (amp 1 one_pos)).exists
  have hub := transfer hm hm1 one_pos hp (lt_add_one (((F m α : ℝ) / Real.log m) + 1))
  have hc : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ => (F n α : ℝ) / Real.log n) :=
    isCoboundedUnder_ge_of_eventually_le _ (hub.mono fun _ h => h.le)
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => (F n α : ℝ) / Real.log n) := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ ((F n α : ℝ) / Real.log n)
    filter_upwards [OMA.R_Erdos162_erdos_162_R1.log_pos_eventually] with n hn
    exact div_nonneg (by positivity) hn.le
  refine ⟨liminf (fun n : ℕ => (F n α : ℝ) / Real.log n) atTop, tendsto_order.2 ⟨fun _ h => eventually_lt_of_lt_liminf h hl, ?_⟩⟩
  intro b hb
  obtain ⟨d, hd, hdb⟩ := exists_between hb
  obtain ⟨r, hr, hr1, D, hpow⟩ := ((frequently_lt_of_liminf_lt hc hd).and_eventually
    ((eventually_gt_atTop (1 : ℕ)).and (amp (b - d) (sub_pos.mpr hdb)))).exists
  exact transfer hm hr1 (sub_pos.mpr hdb) hpow (by linarith only [hr])

end OMA.R_Erdos162_erdos_162_R1_H2_R2
