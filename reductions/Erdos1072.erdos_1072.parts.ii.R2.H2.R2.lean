import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R2

namespace OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R2

open Filter Set

/-- At each fixed scale, bound the missing proportion by the scale itself.
No uniformity in the starting point is required. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ x : ℕ in atTop,
    1 - 1 / ((k : ℝ) + 1) ≤ {p : ℕ | p ∣ (∏ n ∈ Finset.range (p / (k + 1) + 1), (Nat.factorial n + 1))}.partialDensity {q : ℕ | q.Prime} x

/-- Finite arithmetic step: extract an early factorial witness from a prime divisor. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → p ∣ (∏ n ∈ Finset.range (p / (k + 1) + 1), (Nat.factorial n + 1)) → (k + 1) * Erdos1072.f p ≤ p

lemma extract_witness : H2 := by
  intro p k hp hd
  obtain ⟨n, hn, hdvd⟩ := hp.prime.exists_mem_finset_dvd hd
  have hf : Erdos1072.f p ≤ n := by
    apply Nat.sInf_le
    exact Nat.modEq_zero_iff_dvd.mpr hdvd
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp
    (hf.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_ii_R2.H2 := by
  intro h1 h2
  choose N hN using fun k => eventually_atTop.1 (h1 k)
  let P : Set ℕ := {p | p.Prime ∧ ∀ j : ℕ, j ≤ p → N j ≤ p → j * Erdos1072.f p ≤ p}
  refine ⟨P, fun p hp => hp.1, ?_, ?_⟩
  · change Tendsto (fun x => P.partialDensity {q : ℕ | q.Prime} x) atTop (nhds 1)
    refine tendsto_order.2 ⟨?_, fun b hb => Eventually.of_forall fun x =>
      lt_of_le_of_lt (partialDensity_le_one P {q : ℕ | q.Prime} x) hb⟩
    intro a ha
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (N m)] with x hmx hNx
    -- Use the largest scale whose estimate has started by x. Every earlier
    -- prime below x has only been asked to meet scales at most this large.
    let S := (Finset.range (x + 1)).filter fun j => N j ≤ x
    have mem : ∀ j : ℕ, j ≤ x → N j ≤ x → j ∈ S :=
      fun j hj hn => Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
    have hs : S.Nonempty := ⟨m, mem m hmx hNx⟩
    let k := S.max' hs
    have hk : N k ≤ x := (Finset.mem_filter.mp (S.max'_mem hs)).2
    have hmk : m ≤ k := Finset.le_max' S m (mem m hmx hNx)
    have he : 1 / ((k : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmk 1)
    refine lt_of_lt_of_le (show a < 1 - 1 / ((k : ℝ) + 1) by linarith)
      (le_trans (hN k x hk) ?_)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard
    · rintro p ⟨⟨hd, hp⟩, hpx⟩
      refine ⟨⟨⟨hp, ?_⟩, hp⟩, hpx⟩
      intro j hj hn
      have hx : p ≤ x := le_of_lt hpx
      have hjk : j ≤ k := Finset.le_max' S j (mem j (hj.trans hx) (hn.trans hx))
      exact (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hjk)).trans (h2 p k hp hd)
    · exact (Set.finite_Iio x).subset Set.inter_subset_right
  · intro M
    filter_upwards [eventually_ge_atTop M |>.filter_mono inf_le_left,
      eventually_ge_atTop (N M) |>.filter_mono inf_le_left,
      show ∀ᶠ p in atTop ⊓ principal P, p ∈ P from
        (eventually_principal.mpr fun _ h => h).filter_mono inf_le_right] with p hm hn hp
    exact hp.2 M hm hn

end OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R2
