import OMAReductions.R_Erdos1165_erdos_1165_R1_H2_R1

/-! Split the race for the next favourite at a deterministic excursion length.
The first time k sites have reached level m, the current site itself has
local time m if the peak has not exceeded m. A long race therefore requires
an excursion from that site. Only the short race needs a spatial estimate. -/

namespace OMA.R_Erdos1165_erdos_1165_R1_H2_R1_H2_R1

open Erdos1165 MeasureTheory Finset
open scoped ENNReal

private lemma steps_count_ne_zero :
    (Measure.count : Measure (ℤ × ℤ)) steps ≠ 0 := by
  intro h0
  have hmem : ((1 : ℤ), (0 : ℤ)) ∈ steps := by simp [steps]
  have hle : (Measure.count : Measure (ℤ × ℤ)) {((1 : ℤ), (0 : ℤ))} ≤
      (Measure.count : Measure (ℤ × ℤ)) steps :=
    measure_mono (Set.singleton_subset_iff.2 hmem)
  rw [h0, Measure.count_singleton] at hle
  exact one_ne_zero (le_zero_iff.1 hle)

private lemma steps_count_ne_top :
    (Measure.count : Measure (ℤ × ℤ)) steps ≠ ∞ := by
  have hfin : steps.Finite := by
    change ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Set (ℤ × ℤ)).Finite
    exact (((Set.finite_singleton _).insert _).insert _).insert _
  exact ne_of_lt (by simp [Measure.count_apply_finite _ hfin])

private lemma isProb_stepCond :
    IsProbabilityMeasure (ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps) := by
  refine ⟨?_⟩
  rw [ProbabilityTheory.cond_apply (MeasurableSet.of_discrete (s := steps)), Set.inter_univ]
  exact ENNReal.inv_mul_cancel steps_count_ne_zero steps_count_ne_top

private lemma isProb_srw :
    IsProbabilityMeasure (Measure.infinitePi
      (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)) := by
  have : ∀ _ : ℕ, IsProbabilityMeasure
      (ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps) :=
    fun _ => isProb_stepCond
  infer_instance

private lemma localTime_mono (w : ℕ → ℤ × ℤ) (x : ℤ × ℤ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    localTime (fun i v => v i) n₁ w x ≤ localTime (fun i v => v i) n₂ w x := by
  unfold localTime
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ h)))

/-- Stopped no-return estimate. The future increments after first attainment
are fresh and the planar no-return tail is of order inverse log time. -/
def H1 : Prop :=
  let Walk : Type := ℕ → ℤ × ℤ
  let inc (i : ℕ) (w : Walk) := w i
  let law := Measure.infinitePi
    (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)

  let high (m t : ℕ) (w : Walk) := {x | m ≤ localTime inc t w x}
  let cap (m t : ℕ) (w : Walk) := ∀ x, localTime inc t w x ≤ m
  let reached (m k t : ℕ) (w : Walk) := (k : ℕ∞) ≤ (high m t w).encard
  let first (m k t : ℕ) (w : Walk) :=
    t < 2 ^ (m ^ 3) ∧ cap m t w ∧ reached m k t w ∧ ∀ s < t, ¬ reached m k s w
  let race (m k : ℕ) : Set Walk :=
    {w | ∃ t < 2 ^ (m ^ 3), cap m t w ∧ reached m k t w}

  let window (m : ℕ) : ℕ := 2 ^ ⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊
  let q (m : ℕ) := ENNReal.ofReal (1 / (m : ℝ) ^ (2 / 5 : ℝ))

  let escape (m k : ℕ) : Set Walk :=
    {w | ∃ t, first m k t w ∧
      localTime inc (t + window m) w (position inc t w) = localTime inc t w (position inc t w)}
  ∃ A : ℝ, 0 < A ∧ ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → k ≤ 3 →
    law (escape m k) ≤ ENNReal.ofReal A * q m * law (race m k)

/-- Short excursion estimate for a new site to join the leaders before
any leader exceeds m. This estimate is unconditional on the past. -/
def H2 : Prop :=
  let Walk : Type := ℕ → ℤ × ℤ
  let inc (i : ℕ) (w : Walk) := w i
  let law := Measure.infinitePi
    (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)

  let high (m t : ℕ) (w : Walk) := {x | m ≤ localTime inc t w x}
  let cap (m t : ℕ) (w : Walk) := ∀ x, localTime inc t w x ≤ m
  let reached (m k t : ℕ) (w : Walk) := (k : ℕ∞) ≤ (high m t w).encard
  let first (m k t : ℕ) (w : Walk) :=
    t < 2 ^ (m ^ 3) ∧ cap m t w ∧ reached m k t w ∧ ∀ s < t, ¬ reached m k s w
  let window (m : ℕ) : ℕ := 2 ^ ⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊
  let q (m : ℕ) := ENNReal.ofReal (1 / (m : ℝ) ^ (2 / 5 : ℝ))

  let quick (m k : ℕ) : Set Walk :=
    {w | ∃ t, first m k t w ∧ ∃ s ≤ t + window m, cap m s w ∧
      ∃ x, x ∉ high m t w ∧ x ∈ high m s w}
  ∃ B : ℝ, 0 < B ∧ ∀ m k : ℕ, 1 ≤ m → 1 ≤ k → k ≤ 3 →
    law (quick m k) ≤ ENNReal.ofReal B * q m ^ k

theorem main : H1 → H2 → OMA.R_Erdos1165_erdos_1165_R1_H2_R1.H2 := by
  intro h₁ h₂
  let Walk : Type := ℕ → ℤ × ℤ
  let inc (i : ℕ) (w : Walk) := w i
  let law := Measure.infinitePi
    (fun _ : ℕ => ProbabilityTheory.cond (Measure.count : Measure (ℤ × ℤ)) steps)

  let high (m t : ℕ) (w : Walk) := {x | m ≤ localTime inc t w x}
  let cap (m t : ℕ) (w : Walk) := ∀ x, localTime inc t w x ≤ m
  let reached (m k t : ℕ) (w : Walk) := (k : ℕ∞) ≤ (high m t w).encard
  let first (m k t : ℕ) (w : Walk) :=
    t < 2 ^ (m ^ 3) ∧ cap m t w ∧ reached m k t w ∧ ∀ s < t, ¬ reached m k s w
  let race (m k : ℕ) : Set Walk :=
    {w | ∃ t < 2 ^ (m ^ 3), cap m t w ∧ reached m k t w}

  let window (m : ℕ) : ℕ := 2 ^ ⌊(m : ℝ) ^ (2 / 5 : ℝ)⌋₊
  let q (m : ℕ) := ENNReal.ofReal (1 / (m : ℝ) ^ (2 / 5 : ℝ))

  let escape (m k : ℕ) : Set Walk :=
    {w | ∃ t, first m k t w ∧
      localTime inc (t + window m) w (position inc t w) = localTime inc t w (position inc t w)}
  let quick (m k : ℕ) : Set Walk :=
    {w | ∃ t, first m k t w ∧ ∃ s ≤ t + window m, cap m s w ∧
      ∃ x, x ∉ high m t w ∧ x ∈ high m s w}
  have arrival (m j t : ℕ) (w : Walk) (hm : 1 ≤ m)
      (h : first m (j+1) t w) :
      (high m t w).encard ≤ ((j+1 : ℕ) : ℕ∞) ∧ position inc t w ∈ high m t w := by
    let old : Set (ℤ × ℤ) := {x | (((range t).filter fun i => position inc i w = x).card) ≥ m}
    have ho : old.encard ≤ (j : ℕ∞) := by
      cases t with
      | zero =>
        have he : old = ∅ := by ext x; simp [old, Nat.not_le.mpr hm]
        simp [he]
      | succ u =>
        have hp := h.2.2.2 u (Nat.lt_succ_self u)
        unfold reached at hp
        rw [Nat.cast_succ] at hp
        exact (ENat.lt_add_one_iff (ENat.natCast_ne_top j)).mp (lt_of_not_ge hp)
    have sub : high m t w ⊆ insert (position inc t w) old := by
      intro x hx
      by_cases e : position inc t w = x
      · exact Set.mem_insert_iff.mpr (.inl e.symm)
      · right
        simpa [high, localTime, range_add_one, filter_insert, e, old] using hx
    constructor
    · rw [Nat.cast_succ]
      exact (Set.encard_mono sub).trans ((Set.encard_insert_le _ _).trans (add_le_add_left ho _))
    · by_contra hn
      have ss : high m t w ⊆ old := fun x hx =>
        (Set.mem_insert_iff.mp (sub hx)).resolve_left (fun e => hn (e ▸ hx))
      have bad := h.2.2.1.trans ((Set.encard_mono ss).trans ho)
      exact (Nat.not_succ_le_self j) (by exact_mod_cast bad)

  have splitRace (m j : ℕ) (hm : 1 ≤ m) :
      race m (j+2) ⊆ escape m (j+1) ∪ quick m (j+1) := by
    classical
    rintro w ⟨n, hn, hc, hr⟩
    have ex : ∃ t, reached m (j+1) t w :=
      ⟨n, le_trans (by exact_mod_cast Nat.le_succ (j+1)) (show ((j+2 : ℕ) : ℕ∞) ≤ _ from hr)⟩
    let t := Nat.find ex
    have ht : t ≤ n := Nat.find_min' ex
      (le_trans (by exact_mod_cast Nat.le_succ (j+1)) (show ((j+2 : ℕ) : ℕ∞) ≤ _ from hr))
    have hf : first m (j+1) t w :=
      ⟨ht.trans_lt hn, fun x => (localTime_mono w x ht).trans (hc x),
        Nat.find_spec ex, fun _ hs => Nat.find_min ex hs⟩
    obtain ⟨hb, hx⟩ := arrival m j t w hm hf
    by_cases hs : n ≤ t + window m
    · right
      refine ⟨t, hf, n, hs, hc, ?_⟩
      by_contra! h
      have sub : high m n w ⊆ high m t w := fun x he => by
        by_contra hh
        exact h x hh he
      have bad := hr.trans ((Set.encard_mono sub).trans hb)
      exact (Nat.not_succ_le_self (j+1)) (by exact_mod_cast bad)
    · left
      exact ⟨t, hf, le_antisymm
        (((localTime_mono w _ (le_of_not_ge hs)).trans (hc _)).trans hx)
        (localTime_mono w _ (Nat.le_add_right _ _))⟩
  obtain ⟨A, ha, hA⟩ := h₁
  obtain ⟨B, hb, hB⟩ := h₂
  refine ⟨A * (A * (A + B) + B) + B, 1/5, by positivity, by norm_num, ?_⟩
  intro m hm
  haveI : IsProbabilityMeasure law := isProb_srw
  have step (j : ℕ) (hj : j ≤ 2) (D : ℝ) (hd : 0 < D)
      (prev : law (race m (j+1)) ≤ ENNReal.ofReal D * q m ^ j) :
      law (race m (j+2)) ≤ ENNReal.ofReal (A * D + B) * q m ^ (j+1) := by
    refine (measure_mono (splitRace m j hm)).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add ((hA m (j+1) hm (by omega) (by omega)).trans
      (mul_le_mul_right prev _)) (hB m (j+1) hm (by omega) (by omega))).trans ?_
    rw [ENNReal.ofReal_add (by positivity) hb.le, ENNReal.ofReal_mul ha.le, pow_succ]
    exact le_of_eq (by ring)
  have base : law (race m 1) ≤ ENNReal.ofReal 1 * q m ^ 0 := by
    rw [ENNReal.ofReal_one, pow_zero, mul_one]
    exact prob_le_one
  have two := step 0 (by decide) 1 one_pos base
  rw [mul_one] at two
  have three := step 1 (by decide) _ (by positivity) two
  have four := step 2 (by decide) _ (by positivity) three
  refine le_trans (measure_mono ?_) (four.trans ?_)
  · rintro w ⟨n, hn, he, hf⟩
    change (range (n+1)).sup (fun i => localTime inc n w (position inc i w)) = m at he
    refine ⟨n, hn, ?_, ?_⟩
    · intro x
      by_cases hx : 0 < localTime inc n w x
      · obtain ⟨i, hi⟩ := card_pos.mp hx
        obtain ⟨hiRange, rfl⟩ := mem_filter.mp hi
        exact (le_sup (f := fun i => localTime inc n w (position inc i w)) hiRange).trans he.le
      · omega
    · refine le_trans hf (Set.encard_mono ?_)
      intro x hx
      change m ≤ localTime inc n w x
      rw [← he]
      exact Finset.sup_le fun i _ => hx _
  · change ENNReal.ofReal _ * (ENNReal.ofReal (1 / (m : ℝ) ^ (2/5 : ℝ))) ^ 3 ≤ _
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      div_pow, one_pow, ← Real.rpow_mul_natCast (by positivity)]
    rw [show (2/5 : ℝ) * ↑(3 : ℕ) = 1 + 1/5 by norm_num, mul_one_div]

end OMA.R_Erdos1165_erdos_1165_R1_H2_R1_H2_R1

