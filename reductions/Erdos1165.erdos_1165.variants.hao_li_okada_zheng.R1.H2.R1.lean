import OMAReductions.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1

/-!
Following Hao, Li, Okada and Zheng (arXiv:2409.00995, Section 4.4),
we isolate the cost of gaining one more favourite before the maximum increases.
For each of six domino tilings we consider only sites in distinct dominoes.
Counting the visits at time zero and using that a step changes only one local
time, we show that the walk passes through every intermediate count. Three
successive gains give a summable bound when the single gain exponent exceeds 1/3.
-/

namespace OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1_H2_R1

open MeasureTheory Erdos1165
open scoped ENNReal

private abbrev Walk := ℕ → ℤ × ℤ

private abbrev visits (s : Walk) (n : ℕ) :=
  localTime (fun k (w : Walk) => w k) n s

private def level (s : Walk) (n m : ℕ) : Set (ℤ × ℤ) := {x | visits s n x = m}

/-- Four checkerboard tilings and two horizontal tilings. -/
private def mate (i : Fin 6) (x : ℤ × ℤ) : ℤ × ℤ :=
  let d : ℤ := if (x.1 + x.2) % 2 = 0 then 1 else -1
  match i with
  | 0 => (x.1 + d, x.2)
  | 1 => (x.1 - d, x.2)
  | 2 => (x.1, x.2 + d)
  | 3 => (x.1, x.2 - d)
  | 4 => (x.1 + (if x.1 % 2 = 0 then 1 else -1), x.2)
  | _ => (x.1 - (if x.1 % 2 = 0 then 1 else -1), x.2)

private def separated (i : Fin 6) (S : Set (ℤ × ℤ)) : Prop :=
  ∀ x ∈ S, mate i x ∉ S

private noncomputable def law : Measure Walk :=
  Measure.infinitePi (fun _ : ℕ => ProbabilityTheory.cond Measure.count Erdos1165.steps)

private lemma law_le_one (A : Set Walk) : law A ≤ 1 := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond Measure.count Erdos1165.steps) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (Measure.count_ne_zero_iff.mpr ⟨(1, 0), Or.inl rfl⟩)
      (Measure.count_apply_lt_top.mpr (by unfold Erdos1165.steps; exact Set.toFinite _)).ne
  unfold law
  exact prob_le_one

private def stage (i : Fin 6) (m k n : ℕ) (s : Walk) : Prop :=
  (∀ x, visits s n x ≤ m) ∧ (level s n m).encard = ↑k ∧ separated i (level s n m)

private def screened (i : Fin 6) (m k : ℕ) : Set Walk :=
  {s | ∃ n : ℕ, stage i m k n s}

private def gain (i : Fin 6) (m k : ℕ) : Set Walk :=
  {s | ∃ a b : ℕ, a < b ∧ stage i m k a s ∧ stage i m (k + 1) b s}

private lemma visits_mono (s : Walk) (a b : ℕ) (h : a ≤ b) (x : ℤ × ℤ) :
    visits s a x ≤ visits s b x :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.succ_le_succ h)))

/-- Under the cap, all positive counts up to the final one are attained. -/
private lemma hit (s : Walk) (m j n : ℕ) (hb : ∀ x, visits s n x ≤ m)
    (hc : ↑j + 1 ≤ (level s n m).encard) :
    ∃ k ≤ n, (∀ x, visits s k x ≤ m) ∧ (level s k m).encard = ↑j + 1 := by
  induction n with
  | zero =>
    have hm := hb 0
    simp [visits, localTime, Finset.filter_singleton, position_zero] at hm
    have sub : level s 0 m ⊆ {(0 : ℤ × ℤ)} := by
      intro x hx
      change visits s 0 x = m at hx
      by_contra h
      have hn : (0 : ℤ × ℤ) ≠ x := Ne.symm (show x ≠ 0 from h)
      simp [visits, localTime, Finset.filter_singleton, position_zero, hn] at hx
      omega
    refine ⟨0, le_rfl, hb, le_antisymm ?_ hc⟩
    refine (Set.encard_le_encard sub).trans ?_
    rw [Set.encard_singleton]
    exact le_add_self
  | succ n ih =>
    have prev : ∀ x, visits s n x ≤ m :=
      fun x => (visits_mono s n (n + 1) (Nat.le_succ n) x).trans (hb x)
    by_cases h : ↑j + 1 ≤ (level s n m).encard
    · obtain ⟨k, hk, hcap, he⟩ := ih prev h
      exact ⟨k, Nat.le_succ_of_le hk, hcap, he⟩
    let z := position (fun k (w : Walk) => w k) (n + 1) s
    have sub : level s (n + 1) m ⊆ insert z (level s n m) := by
      intro x hx
      by_cases he : z = x
      · exact Or.inl he.symm
      · apply Set.mem_insert_of_mem
        change visits s n x = m
        change visits s (n + 1) x = m at hx
        unfold z at he
        unfold visits localTime at hx
        rw [Finset.range_add_one, Finset.filter_insert, if_neg he] at hx
        exact hx
    have hj : (level s n m).encard ≤ ↑j :=
      (ENat.lt_add_one_iff (by simp : (j : ℕ∞) ≠ ⊤)).mp (lt_of_not_ge h)
    refine ⟨n + 1, le_rfl, hb, le_antisymm ?_ hc⟩
    refine (Set.encard_le_encard sub).trans ((Set.encard_insert_le _ _).trans ?_)
    exact add_le_add_left hj 1

/-- A separated set stays separated when passing back to an earlier stage. -/
private lemma gain_of_screened (i : Fin 6) (m j : ℕ) :
    screened i m (j + 2) ⊆ gain i m (j + 1) := by
  rintro s ⟨b, hb, he, hs⟩
  have hc : ↑j + 1 ≤ (level s b m).encard := by
    rw [he, ← Nat.cast_succ]
    exact Nat.cast_le.mpr (by omega)
  obtain ⟨a, hab, ha, hcard⟩ := hit s m j b hb hc
  rw [← Nat.cast_succ] at hcard
  have hne : a ≠ b := by
    rintro rfl
    exact Nat.succ_ne_self (j + 1) (Nat.cast_injective (he.symm.trans hcard))
  refine ⟨a, b, lt_of_le_of_ne hab hne, ⟨ha, hcard, ?_⟩, hb, he, hs⟩
  have sub : level s a m ⊆ level s b m := by
    intro x hx
    change visits s a x = m at hx
    exact le_antisymm (hb x) (hx ▸ visits_mono s a b hab x)
  exact fun x hx hmate => hs x (sub hx) (sub hmate)

/-- Finite lattice geometry lemma from the proof of the upper bound. -/
def H1 : Prop :=
  ∀ S : Set (ℤ × ℤ), S.encard = 4 → ∃ i : Fin 6, separated i S

private noncomputable def rate (C p : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (1 / ((↑(m + 1) : ℝ) ^ p)))

/-- A single extra site in an unoccupied domino costs a factor O((m+1)^(-p)).
The additive term permits exceptional paths, as in the split into typical and
atypical transitions in the proof of Proposition 4.7, equations (4.36)–(4.37).
This formulation does not require dividing by the probability of a stage. -/
def H2 : Prop :=
  ∃ C p : ℝ, 0 ≤ C ∧ 1 < p * 3 ∧ ∀ (i : Fin 6) (m k : ℕ), 1 ≤ k → k ≤ 3 →
    law (gain i m k) ≤ rate C p m * law (screened i m k) + rate C p m ^ 3

private lemma iterate_gain (i : Fin 6) (m : ℕ) (r : ℝ≥0∞)
    (est : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      law (gain i m k) ≤ r * law (screened i m k) + r ^ 3) :
    law (screened i m 4) ≤ 4 * r ^ 3 := by
  rcases le_total r 1 with hr | hr
  · have aux (j : ℕ) (hj : j ≤ 3) :
        law (screened i m (j + 1)) ≤ (↑j + 1) * r ^ j := by
      induction j with
      | zero => simpa using law_le_one (screened i m 1)
      | succ j ih =>
        calc
          _ ≤ law (gain i m (j + 1)) := measure_mono (gain_of_screened i m j)
          _ ≤ r * law (screened i m (j + 1)) + r ^ 3 := est _ (by omega) hj
          _ ≤ r * ((↑j + 1) * r ^ j) + r ^ (j + 1) :=
            add_le_add (mul_le_mul_right (ih (by omega)) r)
              (pow_le_pow_of_le_one (by simp) hr hj)
          _ = _ := by rw [Nat.cast_succ, pow_succ]; ring
    convert aux 3 le_rfl using 1 <;> norm_num
  · exact (law_le_one _).trans (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hr))

private lemma sum_cubes (C p : ℝ) (hC : 0 ≤ C) (hp : 1 < p * 3) :
    (∑' m, rate C p m ^ 3) ≠ ∞ := by
  let f : ℕ → ℝ := fun m => C ^ 3 * (1 / ((↑(m + 1) : ℝ) ^ (p * 3)))
  have hs : Summable f :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hp)).mul_left (C ^ 3)
  have he (m : ℕ) : rate C p m ^ 3 = ENNReal.ofReal (f m) := by
    unfold rate f
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, div_pow, one_pow,
      ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by unfold f; positivity) hs]
  exact ENNReal.ofReal_ne_top

theorem main : H1 → H2 → OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1.H2 := by
  intro geo bound
  obtain ⟨C, p, hC, hp, est⟩ := bound
  unfold OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1.H2
  apply ne_top_of_le_ne_top (b := ∑' m, (6 : ℝ≥0∞) * (4 * rate C p m ^ 3))
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (sum_cubes C p hC hp))
  apply ENNReal.tsum_le_tsum
  intro m
  refine le_trans (measure_mono (t := ⋃ i : Fin 6, screened i m 4) ?_) ?_
  · rintro s ⟨n, hb, ⟨y, hy⟩, hc⟩
    have sub : favouriteSites (fun k (w : Walk) => w k) n s ⊆ level s n m := by
      intro x hx
      exact le_antisymm (hb x) (hy ▸ hx y)
    obtain ⟨k, _, hk, he⟩ := hit s m 3 n hb (hc.trans (Set.encard_le_encard sub))
    obtain ⟨i, hi⟩ := geo _ he
    exact Set.mem_iUnion.mpr ⟨i, k, hk, he, hi⟩
  · refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum
      (fun i => iterate_gain i m (rate C p m) (est i m))).trans ?_)
    simp [tsum_fintype]

end OMA.R_Erdos1165_erdos_1165_variants_hao_li_okada_zheng_R1_H2_R1
