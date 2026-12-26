import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Extraction of a uniform subfamily that is power-sparse at one scale.
Greedy removal of rich coarse tubes at each scale, then a dyadic pigeonhole on nested grid labels
from the finest scale to the coarsest scale.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

theorem greedy {X : Type*} [DecidableEq X] (A : X → X → Prop) (t : ℝ) (ht : 0 < t) :
    ∀ (n : ℕ) (T : Finset X), T.card ≤ n → ∃ (Q B : Finset X), B ⊆ T ∧
      (Q.card : ℝ) * t ≤ (T.card : ℝ) ∧ (∀ p ∈ T, p ∉ B → ∃ q ∈ Q, A p q) ∧
      ∀ q, ({p | p ∈ B ∧ A p q}.ncard : ℝ) ≤ t := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hT
    have h0 : T = ∅ := Finset.card_eq_zero.1 (by omega)
    subst h0
    exact ⟨∅, ∅, by simp, by simp, by simp, by intro q; simpa using ht.le⟩
  | succ n ih =>
    intro T hT
    by_cases h : ∀ q, ({p | p ∈ T ∧ A p q}.ncard : ℝ) ≤ t
    · exact ⟨∅, T, subset_rfl, by simp, fun p h1 h2 => absurd h1 h2, h⟩
    · push Not at h
      obtain ⟨q, hq⟩ := h
      have he : {p | p ∈ T ∧ A p q} = ((T.filter fun p => A p q : Finset X) : Set X) := by
        ext p; simp
      rw [he, Set.ncard_coe_finset] at hq
      have hadd : (T.filter fun p => A p q).card + (T.filter fun p => ¬ A p q).card = T.card :=
        Finset.card_filter_add_card_filter_not _
      have hpos : 0 < (T.filter fun p => A p q).card := by
        have : (0 : ℝ) < ((T.filter fun p => A p q).card : ℝ) := ht.trans hq
        exact_mod_cast this
      obtain ⟨Q, B, hB, hc, hcov, hsp⟩ := ih (T.filter fun p => ¬ A p q) (by omega)
      refine ⟨insert q Q, B, hB.trans (Finset.filter_subset _ _), ?_, ?_, hsp⟩
      · have h1 : ((insert q Q).card : ℝ) ≤ Q.card + 1 := by
          exact_mod_cast Finset.card_insert_le _ _
        have h2 : ((T.filter fun p => A p q).card : ℝ) + (T.filter fun p => ¬ A p q).card
            = T.card := by exact_mod_cast hadd
        nlinarith
      · intro p hp hpB
        by_cases hA : A p q
        · exact ⟨q, Finset.mem_insert_self _ _, hA⟩
        · obtain ⟨q', hq', h'⟩ := hcov p (Finset.mem_filter.2 ⟨hp, hA⟩) hpB
          exact ⟨q', Finset.mem_insert_of_mem hq', h'⟩

theorem pig {X ι : Type*} [DecidableEq X] [DecidableEq ι] (f : X → ι) (B : Finset X)
    (L : ℕ) (hL : Nat.log 2 B.card ≤ L) (hB : B.Nonempty) :
    ∃ B' ⊆ B, B.card ≤ (L + 1) * B'.card ∧ (∀ p ∈ B', ∀ q ∈ B, f q = f p → q ∈ B') ∧
      ∃ N : ℕ, 0 < N ∧ ∀ p ∈ B', N ≤ (B'.filter fun q => f q = f p).card ∧
        (B'.filter fun q => f q = f p).card ≤ 2 * N := by
  let e : X → ℕ := fun p => Nat.log 2 (B.filter fun q => f q = f p).card
  have hmap : ∀ p ∈ B, e p ∈ Finset.range (L + 1) := by
    intro p _
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.log_mono_right ?_).trans hL))
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.range (L + 1))
    (fun i => (B.filter fun p => e p = i).card) ⟨0, by simp⟩
  have hfull : ∀ p ∈ B, ∀ q ∈ B, f q = f p → e q = e p := by
    intro p _ q _ h
    simp only [e, h]
  have hcl : ∀ p ∈ B.filter (fun p => e p = i),
      ((B.filter fun p => e p = i).filter fun q => f q = f p) = B.filter fun q => f q = f p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, (hfull p hp1 q h1 h3).trans hp2⟩, h3⟩
  refine ⟨B.filter fun p => e p = i, Finset.filter_subset _ _, ?_, ?_, 2 ^ i, by positivity, ?_⟩
  · calc B.card = ∑ b ∈ Finset.range (L + 1), (B.filter fun p => e p = b).card := hsum
      _ ≤ ∑ _b ∈ Finset.range (L + 1), (B.filter fun p => e p = i).card :=
          Finset.sum_le_sum hmax
      _ = _ := by simp
  · intro p hp q hq h
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨hq, (hfull p hp1 q hq h).trans hp2⟩
  · intro p hp
    rw [hcl p hp]
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
    have hne : (B.filter fun q => f q = f p).card ≠ 0 :=
      Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨hp1, rfl⟩)
    have hp3 : Nat.log 2 (B.filter fun q => f q = f p).card = i := hp2
    constructor
    · rw [← hp3]; exact Nat.pow_log_le_self 2 hne
    · have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num)
        (B.filter fun q => f q = f p).card
      rw [hp3, pow_succ] at this
      omega

theorem iter {X ι : Type*} [DecidableEq X] [DecidableEq ι] (lab : ℕ → X → ι)
    (hn : ∀ i j p q, i ≤ j → lab j p = lab j q → lab i p = lab i q) (M L : ℕ)
    (B : Finset X) (hL : Nat.log 2 B.card ≤ L) (hB : B.Nonempty) :
    ∀ n : ℕ, ∃ B' ⊆ B, B.card ≤ (L + 1) ^ n * B'.card ∧
      ∀ j, j < M → M ≤ j + n → ∃ N : ℕ, 0 < N ∧ ∀ p ∈ B',
        N ≤ (B'.filter fun q => lab j q = lab j p).card ∧
        (B'.filter fun q => lab j q = lab j p).card ≤ 2 * N := by
  intro n
  induction n with
  | zero => exact ⟨B, subset_rfl, by simp, fun j h1 h2 => by omega⟩
  | succ n ih =>
    obtain ⟨B₁, hs, hc, hu⟩ := ih
    have hne : B₁.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl
      have := Finset.card_pos.2 hB
      rw [Finset.card_empty, Nat.mul_zero] at hc
      omega
    obtain ⟨B₂, hs₂, hc₂, hcl, N, hN, hb⟩ := pig (lab (M - (n + 1))) B₁ L
      ((Nat.log_mono_right (Finset.card_le_card hs)).trans hL) hne
    refine ⟨B₂, hs₂.trans hs, ?_, ?_⟩
    · calc B.card ≤ (L + 1) ^ n * B₁.card := hc
        _ ≤ (L + 1) ^ n * ((L + 1) * B₂.card) := Nat.mul_le_mul_left _ hc₂
        _ = _ := by ring
    · intro j hj hj2
      by_cases h : M ≤ j + n
      · obtain ⟨N', hN', h'⟩ := hu j hj h
        refine ⟨N', hN', fun p hp => ?_⟩
        have he : (B₂.filter fun q => lab j q = lab j p) =
            B₁.filter fun q => lab j q = lab j p := by
          ext q
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨h1, h3⟩; exact ⟨hs₂ h1, h3⟩
          · rintro ⟨h1, h3⟩
            exact ⟨hcl p hp q h1 (hn _ j q p (by omega) h3), h3⟩
        rw [he]
        exact h' p (hs₂ hp)
      · have : j = M - (n + 1) := by omega
        subst this
        exact ⟨N, hN, hb⟩

theorem floor_near {x y r : ℝ} (hr : 0 < r) (h : |x - y| ≤ r) :
    ⌊4 * x / r⌋ ∈ Finset.Icc (⌊4 * y / r⌋ - 5) (⌊4 * y / r⌋ + 5) := by
  have h1 := abs_le.1 h
  have e1 : 4 * x / r ≤ 4 * y / r + 4 := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]; linarith [h1.2]
  have e2 : 4 * y / r ≤ 4 * x / r + 4 := by
    rw [div_add' _ _ _ hr.ne', div_le_div_iff_of_pos_right hr]; linarith [h1.1]
  have a1 := Int.floor_le (4 * x / r)
  have a2 := Int.lt_floor_add_one (4 * x / r)
  have a3 := Int.floor_le (4 * y / r)
  have a4 := Int.lt_floor_add_one (4 * y / r)
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊4 * y / r⌋ : ℤ) : ℝ) < ((⌊4 * x / r⌋ + 5 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this; omega
  · have : ((⌊4 * x / r⌋ : ℤ) : ℝ) < ((⌊4 * y / r⌋ + 5 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this; omega

theorem floor_same {x y r : ℝ} (hr : 0 < r) (h : ⌊4 * x / r⌋ = ⌊4 * y / r⌋) :
    |x - y| ≤ r / 4 := by
  have := Int.abs_sub_lt_one_of_floor_eq_floor h
  rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr, ← mul_sub, abs_mul] at this
  norm_num at this
  linarith

theorem dist3 {x y : Space 3} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, |x i - y i| ≤ a) :
    dist x y ≤ 2 * a := by
  rw [EuclideanSpace.dist_eq]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  have h2 : ∀ i, dist (x i) (y i) ^ 2 ≤ a ^ 2 := fun i => by
    rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin 3, a ^ 2 := Finset.sum_le_sum fun i _ => h2 i
    _ = 3 * a ^ 2 := by simp
    _ ≤ _ := by nlinarith [sq_nonneg a]

theorem coord3 (x y : Space 3) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  have h := PiLp.norm_apply_le (x - y) i
  rw [dist_eq_norm]
  simpa using h

/-- Grid cell of a tube parameter at the scale `r`. -/
noncomputable def cell (r : ℝ) (p : Direction 3 × Space 3) : Fin 3 ⊕ Fin 3 → ℤ :=
  Sum.elim (fun i => ⌊4 * (p.1 : Space 3) i / r⌋) (fun i => ⌊4 * p.2 i / r⌋)

theorem cell_same {r : ℝ} (hr : 0 < r) {p q : Direction 3 × Space 3}
    (h : cell r p = cell r q) : dist p q ≤ r := by
  have h1 : dist (p.1 : Space 3) (q.1 : Space 3) ≤ 2 * (r / 4) :=
    dist3 (by linarith) fun i => floor_same hr (by simpa [cell] using congrFun h (Sum.inl i))
  have h2 : dist p.2 q.2 ≤ 2 * (r / 4) :=
    dist3 (by linarith) fun i => floor_same hr (by simpa [cell] using congrFun h (Sum.inr i))
  rw [Prod.dist_eq, Subtype.dist_eq]
  exact max_le (by linarith) (by linarith)

theorem cell_near {r R : ℝ} (hr : 0 < R) (hrR : r ≤ R) {p q : Direction 3 × Space 3}
    (h : dist q p ≤ r) :
    cell R q ∈ Fintype.piFinset fun i => Finset.Icc (cell R p i - 5) (cell R p i + 5) := by
  rw [Prod.dist_eq, Subtype.dist_eq] at h
  have h1 := (le_max_left _ _).trans (h.trans hrR)
  have h2 := (le_max_right _ _).trans (h.trans hrR)
  rw [Fintype.mem_piFinset]
  rintro (i | i)
  · simpa only [cell, Sum.elim_inl] using floor_near hr ((coord3 _ _ i).trans h1)
  · simpa only [cell, Sum.elim_inr] using floor_near hr ((coord3 _ _ i).trans h2)

theorem window (c : Fin 3 ⊕ Fin 3 → ℤ) :
    (Fintype.piFinset fun i => Finset.Icc (c i - 5) (c i + 5)).card = 11 ^ 6 := by
  rw [Fintype.card_piFinset]
  have : ∀ i, (Finset.Icc (c i - 5) (c i + 5)).card = 11 := fun i => by
    rw [Int.card_Icc]; omega
  simp [this]

/-- Nested label: the cells at the scales `r 0, ..., r j` (among the first `M`). -/
noncomputable def lab (M : ℕ) (r : ℕ → ℝ) (j : ℕ) (p : Direction 3 × Space 3) :
    Fin M → Fin 3 ⊕ Fin 3 → ℤ :=
  fun i => if (i : ℕ) ≤ j then cell (r i) p else 0

theorem lab_nested (M : ℕ) (r : ℕ → ℝ) (i j : ℕ) (p q : Direction 3 × Space 3) (hij : i ≤ j)
    (h : lab M r j p = lab M r j q) : lab M r i p = lab M r i q := by
  funext a
  have ha := congrFun h a
  simp only [lab] at ha ⊢
  by_cases h1 : (a : ℕ) ≤ i
  · rw [if_pos (h1.trans hij), if_pos (h1.trans hij)] at ha
    rw [if_pos h1, if_pos h1, ha]
  · rw [if_neg h1, if_neg h1]

theorem lab_cell (M : ℕ) (r : ℕ → ℝ) (j : ℕ) (hj : j < M) (p q : Direction 3 × Space 3)
    (h : lab M r j p = lab M r j q) : cell (r j) p = cell (r j) q := by
  have := congrFun h ⟨j, hj⟩
  simpa [lab] using this

theorem ball_count (M : ℕ) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i) (hmono : ∀ i j, i ≤ j → r j ≤ r i)
    (j : ℕ) (B : Finset (Direction 3 × Space 3)) (N : ℕ)
    (hN : ∀ p ∈ B, (B.filter fun q => lab M r j q = lab M r j p).card ≤ 2 * N)
    (p : Direction 3 × Space 3) :
    ({q | q ∈ B ∧ dist q p ≤ r j}.ncard) ≤ (11 ^ 6) ^ M * (2 * N) := by
  classical
  let W : Finset (Fin M → Fin 3 ⊕ Fin 3 → ℤ) := Fintype.piFinset fun i =>
    if (i : ℕ) ≤ j then
      (Fintype.piFinset fun a => Finset.Icc (cell (r i) p a - 5) (cell (r i) p a + 5)) else {0}
  have hW : W.card ≤ (11 ^ 6) ^ M := by
    rw [Fintype.card_piFinset]
    calc _ ≤ ∏ _i : Fin M, 11 ^ 6 := Finset.prod_le_prod' fun i _ => by
          split_ifs
          · exact (window _).le
          · simp
      _ = _ := by simp
  have he : {q | q ∈ B ∧ dist q p ≤ r j} =
      ((B.filter fun q => dist q p ≤ r j : Finset (Direction 3 × Space 3)) : Set _) := by
    ext q; simp
  rw [he, Set.ncard_coe_finset]
  have hmap : ∀ q ∈ B.filter (fun q => dist q p ≤ r j), lab M r j q ∈ W := by
    intro q hq
    rw [Fintype.mem_piFinset]
    intro i
    simp only [lab]
    by_cases h : (i : ℕ) ≤ j
    · rw [if_pos h, if_pos h]
      exact cell_near (hr _) (hmono _ _ h) (Finset.mem_filter.1 hq).2
    · rw [if_neg h, if_neg h]; simp
  refine (Finset.card_le_mul_card_image_of_maps_to hmap (2 * N) ?_).trans ?_
  · intro b _
    by_cases hb : ((B.filter fun q => dist q p ≤ r j).filter fun q => lab M r j q = b).Nonempty
    · obtain ⟨q, hq⟩ := hb
      obtain ⟨hq1, rfl⟩ := Finset.mem_filter.1 hq
      refine le_trans (Finset.card_le_card ?_) (hN q (Finset.mem_filter.1 hq1).1)
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx1).1, hx2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.1 hb]; simp
  · rw [mul_comm]; exact Nat.mul_le_mul_right _ hW

theorem small (D a : ℝ) (hD : 0 < D) (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → D ≤ δ ^ (-a) := by
  refine ⟨min ((1 / D) ^ (1 / a)) 1, lt_min (by positivity) one_pos, min_le_right _ _, ?_⟩
  intro δ hδ hle
  have h1 : δ ^ a ≤ 1 / D := by
    calc δ ^ a ≤ ((1 / D) ^ (1 / a)) ^ a :=
          Real.rpow_le_rpow hδ.le (hle.trans (min_le_left _ _)) ha.le
      _ = 1 / D := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one]
  rw [Real.rpow_neg hδ.le]
  have hp : 0 < δ ^ a := Real.rpow_pos_of_pos hδ _
  have := inv_anti₀ hp h1
  simpa using this

theorem logs (M : ℕ) (D κ : ℝ) (hD : 0 < D) (hκ : 0 < κ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → ∀ n : ℕ, 0 < n →
      (n : ℝ) ≤ δ ^ (-3 : ℝ) → D * ((Nat.log 2 n : ℝ) + 1) ^ M ≤ δ ^ (-κ) := by
  obtain ⟨a, ha, hae⟩ : ∃ a : ℝ, 0 < a ∧ 3 * a * M ≤ κ / 2 := by
    refine ⟨κ / (6 * (M + 1)), by positivity, ?_⟩
    have hM : (0 : ℝ) < M + 1 := by positivity
    have : 3 * (κ / (6 * (M + 1))) * M = (κ / 2) * (M / (M + 1)) := by field_simp; ring
    rw [this]
    have h2 : (M : ℝ) / (M + 1) ≤ 1 := by rw [div_le_one hM]; linarith
    nlinarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d, hd, hd1, h⟩ := small (D * (1 / (a * Real.log 2) + 1) ^ M) (κ / 2)
    (by positivity) (by linarith)
  refine ⟨d, hd, hd1, fun δ hδ hle n hn hnδ => ?_⟩
  have hδ1 : δ ≤ 1 := hle.trans hd1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (Nat.log 2 n : ℝ) + 1 ≤ (1 / (a * Real.log 2) + 1) * (n : ℝ) ^ a := by
    have e1 : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb n 2
    have e2 : Real.log n ≤ (n : ℝ) ^ a / a := Real.log_le_rpow_div (by positivity) ha
    have e3 : (1 : ℝ) ≤ (n : ℝ) ^ a := Real.one_le_rpow hn1 ha.le
    have e4 : Real.logb 2 n ≤ 1 / (a * Real.log 2) * (n : ℝ) ^ a := by
      rw [Real.logb]
      calc Real.log n / Real.log 2 ≤ ((n : ℝ) ^ a / a) / Real.log 2 := by gcongr
        _ = _ := by field_simp
    linarith
  have h2 : ((n : ℝ) ^ a) ^ M ≤ δ ^ (-(κ / 2)) := by
    calc ((n : ℝ) ^ a) ^ M ≤ ((δ ^ (-3 : ℝ)) ^ a) ^ M := by gcongr
      _ = δ ^ (-(3 * a * M)) := by
          rw [← Real.rpow_mul hδ.le, ← Real.rpow_natCast, ← Real.rpow_mul hδ.le]
          congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  calc D * ((Nat.log 2 n : ℝ) + 1) ^ M
      ≤ D * ((1 / (a * Real.log 2) + 1) * (n : ℝ) ^ a) ^ M := by gcongr
    _ = (D * (1 / (a * Real.log 2) + 1) ^ M) * ((n : ℝ) ^ a) ^ M := by rw [mul_pow]; ring
    _ ≤ δ ^ (-(κ / 2)) * δ ^ (-(κ / 2)) :=
        mul_le_mul (h δ hδ hle) h2 (by positivity) (Real.rpow_nonneg hδ.le _)
    _ = δ ^ (-κ) := by rw [← Real.rpow_add hδ]; congr 1; ring

theorem main_step (Tube : ℝ → Direction 3 × Space 3 → Set (Space 3))
    (m : ℕ) (M : ℕ → ℕ) (σ κ : ℝ) (hm : 2 ≤ m) (hσ : 0 < σ) (hκ : 0 < κ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ T : Finset (Direction 3 × Space 3),
      T.Nonempty → (T.card : ℝ) ≤ δ ^ (-3 : ℝ) →
      ¬ (∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m,
          ∃ Q : Finset (Direction 3 × Space 3),
          (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / (m : ℝ))) ^ 2 ∧
            ∀ p ∈ T₀, ∃ q ∈ Q, Tube δ p ⊆ Tube (δ ^ ((k : ℝ) / (m : ℝ))) q) →
      ∃ k ∈ Finset.Ioo 0 m, ∃ T₁ ⊆ T, T₁.Nonempty ∧ δ ^ κ * (T.card : ℝ) ≤ (T₁.card : ℝ) ∧
        (∀ q, ({p | p ∈ T₁ ∧ Tube δ p ⊆ Tube (δ ^ ((k : ℝ) / (m : ℝ))) q}.ncard : ℝ) ≤
          δ ^ (σ - κ) * (δ ^ ((k : ℝ) / (m : ℝ))) ^ 2 * (T₁.card : ℝ)) ∧
        ∀ j ∈ Finset.Ioo 0 (M k), ∃ N : ℝ, 0 < N ∧ ∀ p ∈ T₁,
          N ≤ ({q | q ∈ T₁ ∧ dist q p ≤ δ ^ ((j : ℝ) / (M k : ℝ))}.ncard : ℝ) ∧
          ({q | q ∈ T₁ ∧ dist q p ≤ δ ^ ((j : ℝ) / (M k : ℝ))}.ncard : ℝ) ≤ δ ^ (-κ) * N := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ k ∈ Finset.Ioo 0 m, M k ≤ K :=
    ⟨(Finset.Ioo 0 m).sup M, fun k hk => Finset.le_sup hk⟩
  obtain ⟨d₁, hd₁, hd₁1, h₁⟩ := logs K (2 * m) κ (by positivity) hκ
  obtain ⟨d₂, hd₂, hd₂1, h₂⟩ := small (((11 ^ 6) ^ K * 2 : ℕ) : ℝ) κ (by positivity) hκ
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro δ hδ hle T hne hcard hns
  have hle1 := hle.trans (min_le_left _ _)
  have hle2 := hle.trans (min_le_right _ _)
  have hδ1 : δ ≤ 1 := hle1.trans hd₁1
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
  have ht : ∀ k : ℕ, 0 < δ ^ σ * (δ ^ ((k : ℝ) / (m : ℝ))) ^ 2 * (T.card : ℝ) := fun k => by
    have := Real.rpow_pos_of_pos hδ σ
    have := Real.rpow_pos_of_pos hδ ((k : ℝ) / (m : ℝ))
    positivity
  have hg := fun k : ℕ => greedy (fun p q => Tube δ p ⊆ Tube (δ ^ ((k : ℝ) / (m : ℝ))) q)
    _ (ht k) T.card T le_rfl
  choose Q B hBT hQ hcov hsp using hg
  obtain ⟨k, hk, hbig⟩ : ∃ k ∈ Finset.Ioo 0 m, (T.card : ℝ) < 2 * m * (B k).card := by
    by_contra hcon
    push Not at hcon
    apply hns
    refine ⟨T \ (Finset.Ioo 0 m).biUnion B, Finset.sdiff_subset, ?_, ?_⟩
    · have hU : (((Finset.Ioo 0 m).biUnion B).card : ℝ) ≤ T.card / 2 := by
        have e1 : (((Finset.Ioo 0 m).biUnion B).card : ℝ) ≤
            ∑ k ∈ Finset.Ioo 0 m, ((B k).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
        have e2 : ∑ k ∈ Finset.Ioo 0 m, ((B k).card : ℝ) ≤
            ∑ _k ∈ Finset.Ioo 0 m, (T.card : ℝ) / (2 * m) :=
          Finset.sum_le_sum fun k hk => by
            rw [le_div_iff₀ (by positivity)]
            linarith [hcon k hk]
        have e3 : ∑ _k ∈ Finset.Ioo 0 m, (T.card : ℝ) / (2 * m) ≤ T.card / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioo]
          have : ((m - 0 - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (by omega : m - 0 - 1 ≤ m)
          calc ((m - 0 - 1 : ℕ) : ℝ) * ((T.card : ℝ) / (2 * m)) ≤ m * ((T.card : ℝ) / (2 * m)) := by
                gcongr
            _ = _ := by field_simp
        exact e1.trans (e2.trans e3)
      have h4 := Finset.le_card_sdiff ((Finset.Ioo 0 m).biUnion B) T
      have h5 : (T.card : ℝ) ≤
          (T \ (Finset.Ioo 0 m).biUnion B).card + ((Finset.Ioo 0 m).biUnion B).card := by
        exact_mod_cast (by omega : T.card ≤ _)
      linarith
    · intro k hk
      refine ⟨Q k, ?_, ?_⟩
      · have hr := Real.rpow_pos_of_pos hδ ((k : ℝ) / (m : ℝ))
        have hs := Real.rpow_pos_of_pos hδ σ
        have h6 : ((Q k).card : ℝ) * (δ ^ σ * (δ ^ ((k : ℝ) / (m : ℝ))) ^ 2) ≤ 1 := by
          have := hQ k
          rw [← mul_assoc] at this
          exact le_of_mul_le_mul_right (by linarith) hTpos
        rw [Real.rpow_neg hδ.le, inv_eq_one_div, div_div, le_div_iff₀ (by positivity)]
        exact h6
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_sdiff.1 hp
        exact hcov k p hp1 fun h => hp2 (Finset.mem_biUnion.2 ⟨k, hk, h⟩)
  have hBne : (B k).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hbig
    simp at hbig
    linarith
  let r : ℕ → ℝ := fun j => δ ^ ((j : ℝ) / (M k : ℝ))
  have hr : ∀ i, 0 < r i := fun i => Real.rpow_pos_of_pos hδ _
  have hrm : ∀ i j, i ≤ j → r j ≤ r i := fun i j hij =>
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1
      (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg _))
  obtain ⟨T₁, hT₁, hc, hu⟩ := iter (lab (M k) r) (lab_nested (M k) r) (M k)
    (Nat.log 2 T.card) (B k) (Nat.log_mono_right (Finset.card_le_card (hBT k))) hBne (M k)
  have hκp := Real.rpow_pos_of_pos hδ κ
  have hloss : (T.card : ℝ) ≤ δ ^ (-κ) * T₁.card := by
    have e1 := h₁ δ hδ hle1 T.card hne.card_pos hcard
    have e2 : ((B k).card : ℝ) ≤ ((Nat.log 2 T.card : ℝ) + 1) ^ (M k) * T₁.card := by
      exact_mod_cast hc
    have e3 : ((Nat.log 2 T.card : ℝ) + 1) ^ (M k) ≤ ((Nat.log 2 T.card : ℝ) + 1) ^ K :=
      pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (Nat.log 2 T.card) : (0 : ℝ) ≤ _)]) (hK k hk)
    calc (T.card : ℝ) ≤ 2 * m * (B k).card := hbig.le
      _ ≤ 2 * m * (((Nat.log 2 T.card : ℝ) + 1) ^ K * T₁.card) := by
          refine mul_le_mul_of_nonneg_left (e2.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right e3 (Nat.cast_nonneg _)
      _ = (2 * m * ((Nat.log 2 T.card : ℝ) + 1) ^ K) * T₁.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e1 (Nat.cast_nonneg _)
  have hcan : δ ^ κ * δ ^ (-κ) = 1 := by rw [← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero]
  refine ⟨k, hk, T₁, hT₁.trans (hBT k), ?_, ?_, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp at hloss
    exact hne.ne_empty hloss
  · calc δ ^ κ * (T.card : ℝ) ≤ δ ^ κ * (δ ^ (-κ) * T₁.card) :=
          mul_le_mul_of_nonneg_left hloss hκp.le
      _ = T₁.card := by rw [← mul_assoc, hcan, one_mul]
  · intro q
    have hsub : {p | p ∈ T₁ ∧ Tube δ p ⊆ Tube (δ ^ ((k : ℝ) / (m : ℝ))) q} ⊆
        {p | p ∈ B k ∧ Tube δ p ⊆ Tube (δ ^ ((k : ℝ) / (m : ℝ))) q} :=
      fun p hp => ⟨hT₁ hp.1, hp.2⟩
    have hfin : {p | p ∈ B k ∧ Tube δ p ⊆ Tube (δ ^ ((k : ℝ) / (m : ℝ))) q}.Finite :=
      (B k).finite_toSet.subset fun p hp => hp.1
    have h7 : ({p | p ∈ T₁ ∧ Tube δ p ⊆ Tube (δ ^ ((k : ℝ) / (m : ℝ))) q}.ncard : ℝ) ≤
        ({p | p ∈ B k ∧ Tube δ p ⊆ Tube (δ ^ ((k : ℝ) / (m : ℝ))) q}.ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    refine h7.trans ((hsp k q).trans ?_)
    have hs := Real.rpow_pos_of_pos hδ σ
    calc δ ^ σ * (δ ^ ((k : ℝ) / (m : ℝ))) ^ 2 * (T.card : ℝ)
        ≤ δ ^ σ * (δ ^ ((k : ℝ) / (m : ℝ))) ^ 2 * (δ ^ (-κ) * T₁.card) :=
          mul_le_mul_of_nonneg_left hloss (by positivity)
      _ = (δ ^ σ * δ ^ (-κ)) * (δ ^ ((k : ℝ) / (m : ℝ))) ^ 2 * T₁.card := by ring
      _ = _ := by rw [← Real.rpow_add hδ, ← sub_eq_add_neg]
  · intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ioo.1 hj
    obtain ⟨N, hN, hb⟩ := hu j hj2 (by omega)
    refine ⟨N, by exact_mod_cast hN, fun p hp => ⟨?_, ?_⟩⟩
    · have hfin : {q | q ∈ T₁ ∧ dist q p ≤ δ ^ ((j : ℝ) / (M k : ℝ))}.Finite :=
        T₁.finite_toSet.subset fun q hq => hq.1
      have hs : ((T₁.filter fun q => lab (M k) r j q = lab (M k) r j p :
          Finset (Direction 3 × Space 3)) : Set (Direction 3 × Space 3)) ⊆
          {q | q ∈ T₁ ∧ dist q p ≤ δ ^ ((j : ℝ) / (M k : ℝ))} := by
        intro q hq
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
        exact ⟨h1, cell_same (hr j) (lab_cell (M k) r j hj2 q p h3)⟩
      have h8 := Set.ncard_le_ncard hs hfin
      rw [Set.ncard_coe_finset] at h8
      exact_mod_cast (hb p hp).1.trans h8
    · have h9 := ball_count (M k) r hr hrm j T₁ N (fun p hp => (hb p hp).2) p
      have h10 : (11 ^ 6) ^ (M k) * (2 * N) ≤ ((11 ^ 6) ^ K * 2) * N := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) (hK k hk)))
      have h11 : ({q | q ∈ T₁ ∧ dist q p ≤ r j}.ncard : ℝ) ≤
          (((11 ^ 6) ^ K * 2 : ℕ) : ℝ) * N := by exact_mod_cast h9.trans h10
      exact h11.trans (mul_le_mul_of_nonneg_right (h₂ δ hδ hle2) (Nat.cast_nonneg _))

end OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro m M σ κ hm hσ hκ
  exact OMA.P_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1.main_step
    (fun r p => {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : OMA.S_mo_379489.Space 3)) ≤ r})
    m M σ κ hm hσ hκ
