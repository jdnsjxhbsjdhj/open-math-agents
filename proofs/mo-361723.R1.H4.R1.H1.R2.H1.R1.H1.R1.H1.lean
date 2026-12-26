import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Construction of the collar-subdivided tower: every cell is a collar on its boundary plus a cone,
-- and the piecewise linear boundary bijections come from radial coordinates and a greedy staircase.

open Finset Sum Function

namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H1

open Classical

/-! Part A: weights, evaluation and the staircase splitting -/

/-- Weights supported on a simplex of `S`. -/
def W {U : Type} [Fintype U] (S : Finset (Finset U)) : Set (U → ℝ) :=
  {x | x ∈ stdSimplex ℝ U ∧ ∃ s ∈ S, ∀ u, 0 < x u → u ∈ s}

def ev {U V : Type} [Fintype U] (pos : U → V → ℝ) (w : U → ℝ) : V → ℝ :=
  fun a => ∑ u, w u * pos u a

def Dl {V : Type} [Fintype V] (σ : Finset V) : Set (V → ℝ) :=
  {y | y ∈ stdSimplex ℝ V ∧ ∀ a, a ∉ σ → y a = 0}

def Bd {V : Type} [Fintype V] (σ : Finset V) : Set (V → ℝ) :=
  {y | y ∈ Dl σ ∧ ∃ a ∈ σ, y a = 0}

noncomputable def bary {V : Type} (σ : Finset V) : V → ℝ :=
  fun a => if a ∈ σ then (σ.card : ℝ)⁻¹ else 0

lemma bary_sum {V : Type} [Fintype V] {σ : Finset V} (hσ : σ.Nonempty) : ∑ a, bary σ a = 1 := by
  have hc : (σ.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hσ).ne'
  simp [bary, Finset.sum_ite_mem, hc]

lemma ev_smul {U V : Type} [Fintype U] (pos : U → V → ℝ) (v : U → ℝ) (c : ℝ) (a : V) :
    ev pos (fun u => c * v u) a = c * ev pos v a := by
  simp only [ev, Finset.mul_sum, mul_assoc]

/-- Rescaling a nonzero supported weight gives an element of `W S`. -/
lemma norm_mem {U : Type} [Fintype U] {S : Finset (Finset U)} {v : U → ℝ}
    (hv : ∀ u, 0 ≤ v u) (hs : ∃ s ∈ S, ∀ u, 0 < v u → u ∈ s) (hpos : 0 < ∑ u, v u) :
    (fun u => (∑ u, v u)⁻¹ * v u) ∈ W S := by
  obtain ⟨s, hsS, hs⟩ := hs
  refine ⟨⟨fun u => mul_nonneg (inv_nonneg.mpr hpos.le) (hv u), ?_⟩, s, hsS, fun u hu => hs u ?_⟩
  · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hpos.ne'
  · exact (pos_iff_pos_of_mul_pos hu).mp (inv_pos.mpr hpos)

lemma sum_eq_zero_all {U : Type} [Fintype U] {v : U → ℝ} (hv : ∀ u, 0 ≤ v u)
    (h : ∑ u, v u = 0) : ∀ u, v u = 0 := fun u =>
  (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hv u)).mp h u (Finset.mem_univ u)

lemma ev_nonneg {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} {pos : U → V → ℝ}
    {σ : Finset V} (h : Set.BijOn (ev pos) (W S) (Bd σ)) {v : U → ℝ}
    (hv : ∀ u, 0 ≤ v u) (hs : ∃ s ∈ S, ∀ u, 0 < v u → u ∈ s) (a : V) : 0 ≤ ev pos v a := by
  rcases (Finset.sum_nonneg fun u _ => hv u : 0 ≤ ∑ u, v u).eq_or_lt with h0 | hpos
  · have hz := sum_eq_zero_all hv h0.symm
    simp [ev, hz]
  · have h1 := (h.mapsTo (norm_mem hv hs hpos)).1.1.1 a
    rw [ev_smul] at h1
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hpos)).mp h1

lemma radial_le {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} {pos : U → V → ℝ}
    {σ : Finset V} (h : Set.BijOn (ev pos) (W S) (Bd σ)) {v1 v2 : U → ℝ}
    (hv1 : ∀ u, 0 ≤ v1 u) (hs1 : ∃ s ∈ S, ∀ u, 0 < v1 u → u ∈ s)
    (hv2 : ∀ u, 0 ≤ v2 u) (hs2 : ∃ s ∈ S, ∀ u, 0 < v2 u → u ∈ s)
    (heq : ∀ a, ev pos v1 a + (1 - ∑ u, v1 u) * bary σ a = ev pos v2 a + (1 - ∑ u, v2 u) * bary σ a) :
    ∑ u, v1 u ≤ ∑ u, v2 u := by
  by_contra hlt
  push Not at hlt
  have h20 : 0 ≤ ∑ u, v2 u := Finset.sum_nonneg fun u _ => hv2 u
  have hpos : 0 < ∑ u, v1 u := lt_of_le_of_lt h20 hlt
  obtain ⟨a, haσ, ha0⟩ := (h.mapsTo (norm_mem hv1 hs1 hpos)).2
  rw [ev_smul] at ha0
  have hz : ev pos v1 a = 0 := (mul_eq_zero.mp ha0).resolve_left (inv_pos.mpr hpos).ne'
  have h2 := ev_nonneg h hv2 hs2 a
  have hb : 0 < bary σ a := by
    simp only [bary, haσ, if_true]
    exact inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr ⟨a, haσ⟩)
  have h3 := heq a
  rw [hz] at h3
  nlinarith

lemma radial_inj {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} {pos : U → V → ℝ}
    {σ : Finset V} (h : Set.BijOn (ev pos) (W S) (Bd σ)) {v1 v2 : U → ℝ}
    (hv1 : ∀ u, 0 ≤ v1 u) (hs1 : ∃ s ∈ S, ∀ u, 0 < v1 u → u ∈ s)
    (hv2 : ∀ u, 0 ≤ v2 u) (hs2 : ∃ s ∈ S, ∀ u, 0 < v2 u → u ∈ s)
    (heq : ∀ a, ev pos v1 a + (1 - ∑ u, v1 u) * bary σ a = ev pos v2 a + (1 - ∑ u, v2 u) * bary σ a) :
    v1 = v2 := by
  have hsum : ∑ u, v1 u = ∑ u, v2 u :=
    le_antisymm (radial_le h hv1 hs1 hv2 hs2 heq) (radial_le h hv2 hs2 hv1 hs1 fun a => (heq a).symm)
  rcases (Finset.sum_nonneg fun u _ => hv1 u : 0 ≤ ∑ u, v1 u).eq_or_lt with h0 | hpos
  · funext u
    rw [sum_eq_zero_all hv1 h0.symm u, sum_eq_zero_all hv2 (hsum ▸ h0.symm) u]
  · have hpos2 : 0 < ∑ u, v2 u := hsum ▸ hpos
    have h1 := h.injOn (norm_mem hv1 hs1 hpos) (norm_mem hv2 hs2 hpos2) (by
      funext a
      rw [ev_smul, ev_smul, hsum]
      have := heq a
      rw [hsum] at this
      rw [add_right_cancel this])
    funext u
    have h2 := congrFun h1 u
    rw [hsum] at h2
    exact mul_left_cancel₀ (inv_pos.mpr hpos2).ne' h2

lemma radial_surj {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} {pos : U → V → ℝ}
    {σ : Finset V} (hσ : σ.Nonempty) (hS : S.Nonempty)
    (h : Set.BijOn (ev pos) (W S) (Bd σ)) {y : V → ℝ} (hy : y ∈ Dl σ) :
    ∃ v : U → ℝ, (∀ u, 0 ≤ v u) ∧ (∃ s ∈ S, ∀ u, 0 < v u → u ∈ s) ∧ ∑ u, v u ≤ 1 ∧
      ∀ a, ev pos v a + (1 - ∑ u, v u) * bary σ a = y a := by
  obtain ⟨a0, ha0, hmin⟩ := Finset.exists_min_image σ y hσ
  have hn : (0 : ℝ) < σ.card := by exact_mod_cast Finset.card_pos.mpr hσ
  have hsumσ : ∑ a ∈ σ, y a = 1 := by
    rw [← hy.1.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy.2 a ha
  let l : ℝ := σ.card * y a0
  have hl0 : 0 ≤ l := mul_nonneg hn.le (hy.1.1 a0)
  have hl1 : l ≤ 1 := by
    have := Finset.card_nsmul_le_sum σ y (y a0) hmin
    rw [nsmul_eq_mul, hsumσ] at this; exact this
  have hlb : ∀ a ∈ σ, l * bary σ a = y a0 := by
    intro a ha
    simp only [l, bary, ha, if_true]; field_simp
  have hge : ∀ a, 0 ≤ y a - l * bary σ a := by
    intro a
    by_cases ha : a ∈ σ
    · rw [hlb a ha]; linarith [hmin a ha]
    · simp [bary, ha, hy.2 a ha]
  have hsumd : ∑ a, (y a - l * bary σ a) = 1 - l := by
    rw [Finset.sum_sub_distrib, hy.1.2, ← Finset.mul_sum, bary_sum hσ, mul_one]
  rcases hl1.eq_or_lt with h1 | hlt
  · refine ⟨fun _ => 0, fun _ => le_rfl, ?_, by simp, fun a => ?_⟩
    · obtain ⟨s, hs⟩ := hS; exact ⟨s, hs, fun u hu => absurd hu (lt_irrefl _)⟩
    · have hz := sum_eq_zero_all hge (by rw [hsumd, h1, sub_self]) a
      rw [h1] at hz
      simp only [ev, zero_mul, Finset.sum_const_zero, zero_add, sub_zero]
      linarith
  · have hl : 0 < 1 - l := by linarith
    have hz : (fun a => (1 - l)⁻¹ * (y a - l * bary σ a)) ∈ Bd σ := by
      refine ⟨⟨⟨fun a => mul_nonneg (inv_nonneg.mpr hl.le) (hge a), ?_⟩, ?_⟩, a0, ha0, ?_⟩
      · rw [← Finset.mul_sum, hsumd]; exact inv_mul_cancel₀ hl.ne'
      · intro a ha; simp [bary, ha, hy.2 a ha]
      · dsimp only; rw [hlb a0 ha0, sub_self, mul_zero]
    obtain ⟨w, ⟨hw, s, hsS, hs⟩, hwz⟩ := h.surjOn hz
    have hsumv : ∑ u, (1 - l) * w u = 1 - l := by rw [← Finset.mul_sum, hw.2, mul_one]
    refine ⟨fun u => (1 - l) * w u, fun u => mul_nonneg hl.le (hw.1 u), ⟨s, hsS, fun u hu => hs u ?_⟩, ?_, ?_⟩
    · exact (pos_iff_pos_of_mul_pos hu).mp hl
    · rw [hsumv]; linarith
    · intro a
      rw [hsumv, ev_smul, hwz]
      field_simp
      ring

/-- Greedy staircase. -/
lemma staircase {U : Type} [Fintype U] [LinearOrder U] {v : U → ℝ} (hv : ∀ u, 0 ≤ v u) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l < ∑ u, v u) :
    ∃ (t : U) (b : U → ℝ), (∀ u, 0 ≤ b u) ∧ (∀ u, b u ≤ v u) ∧ ∑ u, b u = l ∧
      (∀ u, 0 < b u → u ≤ t) ∧ (∀ u, 0 < v u - b u → t ≤ u) := by
  let T : Finset U := univ.filter fun u => l ≤ ∑ u' ∈ univ.filter (· ≤ u), v u'
  have hUne : (univ : Finset U).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty] at hl; linarith
  have hT : T.Nonempty := by
    refine ⟨univ.max' hUne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have : (univ.filter (· ≤ univ.max' hUne)) = (univ : Finset U) :=
      Finset.filter_true_of_mem fun u hu => Finset.le_max' _ u hu
    rw [this]; exact hl.le
  let t := T.min' hT
  have htT : l ≤ ∑ u' ∈ univ.filter (· ≤ t), v u' := (Finset.mem_filter.mp (T.min'_mem hT)).2
  have hsplit : ∑ u' ∈ univ.filter (· ≤ t), v u' = ∑ u' ∈ univ.filter (· < t), v u' + v t := by
    have : univ.filter (· ≤ t) = insert t (univ.filter (· < t)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; exact le_iff_eq_or_lt
    rw [this, Finset.sum_insert (by simp)]; ring
  have hlow : ∑ u' ∈ univ.filter (· < t), v u' ≤ l := by
    by_cases hne : (univ.filter (· < t)).Nonempty
    · let p := (univ.filter (· < t)).max' hne
      have hpt : p < t := (Finset.mem_filter.mp ((univ.filter (· < t)).max'_mem hne)).2
      have heq : univ.filter (· < t) = univ.filter (· ≤ p) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hu => Finset.le_max' _ u (by simp [hu]), fun hu => lt_of_le_of_lt hu hpt⟩
      have hpT : p ∉ T := fun hp => absurd (T.min'_le p hp) (not_le.mpr hpt)
      have : ¬ l ≤ ∑ u' ∈ univ.filter (· ≤ p), v u' := fun hh => hpT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
      rw [heq]; exact (not_le.mp this).le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hl0
  let e : ℝ := l - ∑ u' ∈ univ.filter (· < t), v u'
  refine ⟨t, fun u => if u < t then v u else if u = t then e else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; dsimp only; split_ifs
    · exact hv u
    · simp only [e]; linarith
    · exact le_rfl
  · intro u; dsimp only; split_ifs with h1 h2
    · exact le_rfl
    · subst h2; simp only [e]; linarith
    · exact hv u
  · have : ∀ u, (if u < t then v u else if u = t then e else 0) =
        (if u < t then v u else 0) + (if u = t then e else 0) := by
      intro u; by_cases h1 : u < t
      · simp [h1, h1.ne]
      · simp [h1]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ← Finset.sum_filter]
    simp only [e]; ring
  · intro u; dsimp only; split_ifs with h1 h2
    · exact fun _ => h1.le
    · exact fun _ => h2.le
    · exact fun h => absurd h (lt_irrefl _)
  · intro u; dsimp only; split_ifs with h1 h2
    · intro h; simp at h
    · exact fun _ => h2.ge
    · exact fun _ => not_lt.mp h1

/-- Type of a weight on the subdivided cell: cone part or prism part. -/
def Ty {U : Type} [LinearOrder U] (S : Finset (Finset U)) (a c : U → ℝ) (d : ℝ) : Prop :=
  ((∀ u, c u = 0) ∧ ∃ s ∈ S, ∀ u, 0 < a u → u ∈ s) ∨
  (d = 0 ∧ ∃ s ∈ S, ∃ t, (∀ u, 0 < a u → u ∈ s ∧ u ≤ t) ∧ ∀ u, 0 < c u → u ∈ s ∧ t ≤ u)

lemma stair_le {U : Type} [Fintype U] [LinearOrder U] {a1 c1 a2 c2 : U → ℝ}
    (ha1 : ∀ u, 0 ≤ a1 u) (hc1 : ∀ u, 0 ≤ c1 u) (ha2 : ∀ u, 0 ≤ a2 u) (hc2 : ∀ u, 0 ≤ c2 u)
    (hv : ∀ u, a1 u / 2 + c1 u = a2 u / 2 + c2 u) (hs : ∑ u, a1 u = ∑ u, a2 u) {t1 t2 : U}
    (h1a : ∀ u, 0 < a1 u → u ≤ t1) (h2c : ∀ u, 0 < c2 u → t2 ≤ u)
    (h2a : ∀ u, 0 < a2 u → u ≤ t2) (h1c : ∀ u, 0 < c1 u → t1 ≤ u) (ht : t1 ≤ t2) : a1 = a2 := by
  have hoff : ∀ u, u ≠ t2 → a1 u ≤ a2 u := by
    intro u hu
    rcases lt_or_gt_of_ne hu with h | h
    · have : c2 u = 0 := le_antisymm (not_lt.mp fun hh => absurd (h2c u hh) (not_le.mpr h)) (hc2 u)
      have := hv u; have := hc1 u; linarith
    · have : a1 u = 0 := le_antisymm (not_lt.mp fun hh => absurd (h1a u hh) (not_le.mpr (lt_of_le_of_lt ht h))) (ha1 u)
      rw [this]; exact ha2 u
  by_cases hle : a1 t2 ≤ a2 t2
  · have hall : ∀ u ∈ univ, a1 u ≤ a2 u := fun u _ => by
      by_cases hu : u = t2
      · subst hu; exact hle
      · exact hoff u hu
    funext u; exact (Finset.sum_eq_sum_iff_of_le hall).mp hs u (Finset.mem_univ u)
  · push Not at hle
    have h12 : t1 = t2 := le_antisymm ht (h1a t2 (lt_of_le_of_lt (ha2 t2) hle))
    subst h12
    have hge : ∀ u ∈ univ, a2 u ≤ a1 u := fun u _ => by
      by_cases hu : u = t1
      · subst hu; exact hle.le
      · rcases lt_or_gt_of_ne hu with h | h
        · have : c1 u = 0 := le_antisymm (not_lt.mp fun hh => absurd (h1c u hh) (not_le.mpr h)) (hc1 u)
          have := hv u; have := hc2 u; linarith
        · have : a2 u = 0 := le_antisymm (not_lt.mp fun hh => absurd (h2a u hh) (not_le.mpr h)) (ha2 u)
          rw [this]; exact ha1 u
    funext u; exact ((Finset.sum_eq_sum_iff_of_le hge).mp hs.symm u (Finset.mem_univ u)).symm

lemma split_inj {U : Type} [Fintype U] [LinearOrder U] {S : Finset (Finset U)} {a1 c1 a2 c2 : U → ℝ} {d1 d2 : ℝ}
    (ha1 : ∀ u, 0 ≤ a1 u) (hc1 : ∀ u, 0 ≤ c1 u) (ha2 : ∀ u, 0 ≤ a2 u) (hc2 : ∀ u, 0 ≤ c2 u)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (h1 : ∑ u, c1 u + d1 + ∑ u, a1 u = 1) (h2 : ∑ u, c2 u + d2 + ∑ u, a2 u = 1)
    (hT1 : Ty S a1 c1 d1) (hT2 : Ty S a2 c2 d2)
    (hv : ∀ u, a1 u / 2 + c1 u = a2 u / 2 + c2 u) : a1 = a2 ∧ c1 = c2 ∧ d1 = d2 := by
  have hvs : (∑ u, a1 u) / 2 + ∑ u, c1 u = (∑ u, a2 u) / 2 + ∑ u, c2 u := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => hv u
  have hA1 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset U)) => hc1 u
  have hA2 := Finset.sum_nonneg fun u (_ : u ∈ (univ : Finset U)) => hc2 u
  have fin : a1 = a2 → a1 = a2 ∧ c1 = c2 ∧ d1 = d2 := by
    intro h
    subst h
    have hc : c1 = c2 := by funext u; linarith [hv u]
    subst hc
    exact ⟨rfl, rfl, by linarith⟩
  have czero : (∀ u, c1 u = 0) → (∀ u, c2 u = 0) → a1 = a2 := by
    intro h h'; funext u; have := hv u; rw [h u, h' u] at this; linarith
  apply fin
  rcases hT1 with ⟨hz1, _⟩ | ⟨hz1, s1, _, t1, h1a, h1c⟩
  · have e1 : ∑ u, c1 u = 0 := Finset.sum_eq_zero fun u _ => hz1 u
    rcases hT2 with ⟨hz2, _⟩ | ⟨hz2, _⟩
    · exact czero hz1 hz2
    · exact czero hz1 (sum_eq_zero_all hc2 (by linarith))
  · rcases hT2 with ⟨hz2, _⟩ | ⟨hz2, s2, _, t2, h2a, h2c⟩
    · have e2 : ∑ u, c2 u = 0 := Finset.sum_eq_zero fun u _ => hz2 u
      exact czero (sum_eq_zero_all hc1 (by linarith)) hz2
    · have hs : ∑ u, a1 u = ∑ u, a2 u := by linarith
      rcases le_total t1 t2 with ht | ht
      · exact stair_le ha1 hc1 ha2 hc2 hv hs (fun u h => (h1a u h).2) (fun u h => (h2c u h).2)
          (fun u h => (h2a u h).2) (fun u h => (h1c u h).2) ht
      · exact (stair_le ha2 hc2 ha1 hc1 (fun u => (hv u).symm) hs.symm (fun u h => (h2a u h).2)
          (fun u h => (h1c u h).2) (fun u h => (h1a u h).2) (fun u h => (h2c u h).2) ht).symm

lemma split_surj {U : Type} [Fintype U] [LinearOrder U] {S : Finset (Finset U)} {v : U → ℝ}
    (hv : ∀ u, 0 ≤ v u) (hs : ∃ s ∈ S, ∀ u, 0 < v u → u ∈ s) (h1 : ∑ u, v u ≤ 1) :
    ∃ (a c : U → ℝ) (d : ℝ), (∀ u, 0 ≤ a u) ∧ (∀ u, 0 ≤ c u) ∧ 0 ≤ d ∧
      ∑ u, c u + d + ∑ u, a u = 1 ∧ Ty S a c d ∧ ∀ u, a u / 2 + c u = v u := by
  obtain ⟨s, hsS, hs⟩ := hs
  by_cases hhalf : ∑ u, v u ≤ 1 / 2
  · refine ⟨fun u => 2 * v u, fun _ => 0, 1 - 2 * ∑ u, v u, fun u => by have := hv u; positivity, fun _ => le_rfl,
      by linarith, ?_, Or.inl ⟨fun _ => rfl, s, hsS, fun u hu => hs u (by linarith)⟩, fun u => by ring⟩
    rw [← Finset.mul_sum]; simp
  · push Not at hhalf
    obtain ⟨t, b, hb0, hbv, hbs, hbt, hct⟩ := staircase hv (l := 1 - ∑ u, v u) (by linarith) (by linarith)
    refine ⟨fun u => 2 * b u, fun u => v u - b u, 0, fun u => by have := hb0 u; positivity,
      fun u => by linarith [hbv u], le_rfl, ?_, Or.inr ⟨rfl, s, hsS, t, ?_, ?_⟩, fun u => by ring⟩
    · rw [← Finset.mul_sum, Finset.sum_sub_distrib, hbs]; ring
    · intro u hu
      have hu' : 0 < b u := by linarith
      exact ⟨hs u (lt_of_lt_of_le hu' (hbv u)), hbt u hu'⟩
    · intro u hu
      exact ⟨hs u (by linarith [hb0 u]), hct u hu⟩

/-! Part B: the subdivided cell -/

/-- Collar and cone over `S` for the cell with index `i`. -/
noncomputable def cc {m r : ℕ} (S : Finset (Finset (Fin m))) (i : Fin r) :
    Finset (Finset (Fin m ⊕ Fin r × Option (Fin m))) :=
  univ.filter fun s => s.Nonempty ∧
    (s ∈ S.image (image inl) ∨ ∃ σ ∈ S,
      s ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) ∨
      ∃ t, s ⊆ (σ.filter (· ≤ t)).image (fun u => inr (i, some u)) ∪ (σ.filter (t ≤ ·)).image inl)

lemma mem_cc {m r : ℕ} {S : Finset (Finset (Fin m))} {i : Fin r}
    {s : Finset (Fin m ⊕ Fin r × Option (Fin m))} :
    s ∈ cc S i ↔ s.Nonempty ∧
    (s ∈ S.image (image inl) ∨ ∃ σ ∈ S,
      s ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) ∨
      ∃ t, s ⊆ (σ.filter (· ≤ t)).image (fun u => inr (i, some u)) ∪ (σ.filter (t ≤ ·)).image inl) := by
  unfold cc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma sum_cell {m r : ℕ} (i : Fin r) (g : Fin m ⊕ Fin r × Option (Fin m) → ℝ)
    (h : ∀ i' o, i' ≠ i → g (inr (i', o)) = 0) :
    ∑ p, g p = ∑ u, g (inl u) + g (inr (i, none)) + ∑ u, g (inr (i, some u)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i, Fintype.sum_option, add_assoc]
  · intro i' _ hi'; exact Finset.sum_eq_zero fun o _ => h i' o hi'
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma mem_W_cc {m r : ℕ} {S : Finset (Finset (Fin m))} (hS : ∀ s ∈ S, s.Nonempty) {i : Fin r}
    {x : Fin m ⊕ Fin r × Option (Fin m) → ℝ} :
    x ∈ W (cc S i) ↔ (∀ p, 0 ≤ x p) ∧ (∀ i' o, i' ≠ i → x (inr (i', o)) = 0) ∧
      ∑ u, x (inl u) + x (inr (i, none)) + ∑ u, x (inr (i, some u)) = 1 ∧
      Ty S (fun u => x (inr (i, some u))) (fun u => x (inl u)) (x (inr (i, none))) := by
  have z : ∀ {p}, (∀ p, 0 ≤ x p) → ¬ 0 < x p → x p = 0 := fun h0 h => le_antisymm (not_lt.mp h) (h0 _)
  constructor
  · rintro ⟨⟨h0, hsum⟩, s, hs, hsupp⟩
    have hs' := (mem_cc.mp hs).2
    have hoff : ∀ i' o, i' ≠ i → x (inr (i', o)) = 0 := by
      intro i' o hi'
      refine z h0 fun hp => hi' ?_
      have hm := hsupp _ hp
      rcases hs' with hB | ⟨σ, _, hc | ⟨t, hc⟩⟩
      · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hB; simp at hm
      · have := hc hm; simp at this; tauto
      · have := hc hm; simp at this; tauto
    refine ⟨h0, hoff, by rw [← sum_cell i x hoff]; exact hsum, ?_⟩
    rcases hs' with hB | ⟨σ, hσ, hc | ⟨t, hc⟩⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hB
      right
      refine ⟨z h0 fun hp => by simpa using hsupp _ hp, w, hw, w.min' (hS w hw), ?_, ?_⟩
      · intro u hu; exact absurd (hsupp _ hu) (by simp)
      · intro u hu
        have hm : u ∈ w := by simpa using hsupp _ hu
        exact ⟨hm, Finset.min'_le w u hm⟩
    · left
      refine ⟨fun u => z h0 fun hp => by simpa using hc (hsupp _ hp), σ, hσ, fun u hu => ?_⟩
      simpa using hc (hsupp _ hu)
    · right
      refine ⟨z h0 fun hp => by simpa using hc (hsupp _ hp), σ, hσ, t, fun u hu => ?_, fun u hu => ?_⟩
      · simpa using hc (hsupp _ hu)
      · simpa using hc (hsupp _ hu)
  · rintro ⟨h0, hoff, hsum, hT⟩
    have hsum' : ∑ p, x p = 1 := by rw [sum_cell i x hoff]; exact hsum
    refine ⟨⟨h0, hsum'⟩, ?_⟩
    let s : Finset (Fin m ⊕ Fin r × Option (Fin m)) := univ.filter fun p => 0 < x p
    have hsne : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ∑ p, x p = 0 := Finset.sum_eq_zero fun p _ => z h0 fun hp => by
        have : p ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        rw [hne] at this; simp at this
      linarith
    refine ⟨s, mem_cc.mpr ⟨hsne, Or.inr ?_⟩, fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
    rcases hT with ⟨hc, σ, hσ, ha⟩ | ⟨hd, σ, hσ, t, ha, hc⟩
    · refine ⟨σ, hσ, Or.inl ?_⟩
      intro p hp
      have hp' : 0 < x p := (Finset.mem_filter.mp hp).2
      rcases p with u | ⟨i', _ | u⟩
      · have hcu : x (inl u) = 0 := hc u
        rw [hcu] at hp'; exact absurd hp' (lt_irrefl _)
      · by_cases hi : i' = i
        · subst hi; simp
        · rw [hoff i' _ hi] at hp'; exact absurd hp' (lt_irrefl _)
      · by_cases hi : i' = i
        · subst hi; simpa using ha u hp'
        · rw [hoff i' _ hi] at hp'; exact absurd hp' (lt_irrefl _)
    · refine ⟨σ, hσ, Or.inr ⟨t, ?_⟩⟩
      intro p hp
      have hp' : 0 < x p := (Finset.mem_filter.mp hp).2
      rcases p with u | ⟨i', _ | u⟩
      · simpa using hc u hp'
      · by_cases hi : i' = i
        · subst hi; rw [hd] at hp'; exact absurd hp' (lt_irrefl _)
        · rw [hoff i' _ hi] at hp'; exact absurd hp' (lt_irrefl _)
      · by_cases hi : i' = i
        · subst hi; simpa using ha u hp'
        · rw [hoff i' _ hi] at hp'; exact absurd hp' (lt_irrefl _)

/-- Positions of the vertices of the subdivided cells. -/
noncomputable def posC {m r : ℕ} {V : Type} (pos : Fin m → V → ℝ) (σ : Fin r → Finset V) :
    Fin m ⊕ Fin r × Option (Fin m) → V → ℝ
  | inl u => pos u
  | inr (i, none) => bary (σ i)
  | inr (i, some u) => fun a => (pos u a + bary (σ i) a) / 2

lemma ev_posC {m r : ℕ} {V : Type} (pos : Fin m → V → ℝ) (σ : Fin r → Finset V) (i : Fin r)
    {x : Fin m ⊕ Fin r × Option (Fin m) → ℝ} (hoff : ∀ i' o, i' ≠ i → x (inr (i', o)) = 0)
    (hsum : ∑ u, x (inl u) + x (inr (i, none)) + ∑ u, x (inr (i, some u)) = 1) (a : V) :
    ev (posC pos σ) x a = ev pos (fun u => x (inr (i, some u)) / 2 + x (inl u)) a +
      (1 - ∑ u, (x (inr (i, some u)) / 2 + x (inl u))) * bary (σ i) a := by
  have h1 := sum_cell i (fun p => x p * posC pos σ p a) (fun i' o hi' => by simp [hoff i' o hi'])
  have h2 : ∑ u, x (inr (i, some u)) * ((pos u a + bary (σ i) a) / 2) =
      ∑ u, x (inr (i, some u)) / 2 * pos u a + (∑ u, x (inr (i, some u))) / 2 * bary (σ i) a := by
    rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have h3 : ev pos (fun u => x (inr (i, some u)) / 2 + x (inl u)) a =
      ∑ u, x (inr (i, some u)) / 2 * pos u a + ∑ u, x (inl u) * pos u a := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have h4 : ∑ u, (x (inr (i, some u)) / 2 + x (inl u)) = (∑ u, x (inr (i, some u))) / 2 + ∑ u, x (inl u) := by
    rw [Finset.sum_add_distrib, Finset.sum_div]
  have h5 : x (inr (i, none)) = 1 - ∑ u, x (inl u) - ∑ u, x (inr (i, some u)) := by linarith
  rw [h3, h4]
  unfold ev
  rw [h1]
  simp only [posC]
  rw [h2, h5]
  ring

lemma ty_supp {m : ℕ} {S : Finset (Finset (Fin m))} {a c : Fin m → ℝ} {d : ℝ}
    (ha : ∀ u, 0 ≤ a u) (hT : Ty S a c d) : ∃ s ∈ S, ∀ u, 0 < a u / 2 + c u → u ∈ s := by
  rcases hT with ⟨hc, s, hs, h⟩ | ⟨_, s, hs, t, h1, h2⟩
  · exact ⟨s, hs, fun u hu => h u (by rw [hc u] at hu; linarith)⟩
  · refine ⟨s, hs, fun u hu => ?_⟩
    by_cases h' : 0 < a u
    · exact (h1 u h').1
    · exact (h2 u (by linarith)).1

theorem cell_bij {m r : ℕ} {V : Type} [Fintype V] {S : Finset (Finset (Fin m))}
    (hS : ∀ s ∈ S, s.Nonempty) (hSne : S.Nonempty) {pos : Fin m → V → ℝ} {σ : Fin r → Finset V} {i : Fin r}
    (hσ : (σ i).Nonempty) (h : Set.BijOn (ev pos) (W S) (Bd (σ i))) :
    Set.BijOn (ev (posC pos σ)) (W (cc S i)) (Dl (σ i)) := by
  have hvn : ∀ {x : Fin m ⊕ Fin r × Option (Fin m) → ℝ}, (∀ p, 0 ≤ x p) →
      ∀ u, 0 ≤ x (inr (i, some u)) / 2 + x (inl u) := fun h0 u => by
    have := h0 (inr (i, some u)); have := h0 (inl u); linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h0, hoff, hsum, hT⟩ := (mem_W_cc hS).mp hx
    have hev := ev_posC pos σ i hoff hsum
    have hsupp := ty_supp (fun u => h0 (inr (i, some u))) hT
    have hv1 : ∑ u, (x (inr (i, some u)) / 2 + x (inl u)) ≤ 1 := by
      have e1 : ∑ u, (x (inr (i, some u)) / 2 + x (inl u)) = (∑ u, x (inr (i, some u))) / 2 + ∑ u, x (inl u) := by
        rw [Finset.sum_add_distrib, Finset.sum_div]
      have e2 : 0 ≤ ∑ u, x (inr (i, some u)) := Finset.sum_nonneg fun u _ => h0 _
      have e3 := h0 (inr (i, none))
      rw [e1]; linarith
    have hb0 : ∀ a, 0 ≤ bary (σ i) a := fun a => by unfold bary; split_ifs <;> positivity
    rcases (Finset.sum_nonneg fun u _ => hvn h0 u : 0 ≤ ∑ u, (x (inr (i, some u)) / 2 + x (inl u))).eq_or_lt with hz | hpos
    · have hall := sum_eq_zero_all (hvn h0) hz.symm
      have he : ev (posC pos σ) x = bary (σ i) := by
        funext a; rw [hev a, ← hz]; simp [ev, hall]
      rw [he]
      exact ⟨⟨hb0, bary_sum hσ⟩, fun a ha => by simp [bary, ha]⟩
    · have hB := (h.mapsTo (norm_mem (hvn h0) hsupp hpos)).1
      have hz : ∀ a, ev pos (fun u => x (inr (i, some u)) / 2 + x (inl u)) a =
          (∑ u, (x (inr (i, some u)) / 2 + x (inl u))) *
            ev pos (fun u => (∑ u, (x (inr (i, some u)) / 2 + x (inl u)))⁻¹ * (x (inr (i, some u)) / 2 + x (inl u))) a := by
        intro a; rw [ev_smul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      refine ⟨⟨fun a => ?_, ?_⟩, fun a ha => ?_⟩
      · rw [hev a, hz a]
        exact add_nonneg (mul_nonneg hpos.le (hB.1.1 a)) (mul_nonneg (by linarith) (hb0 a))
      · rw [Finset.sum_congr rfl fun a _ => hev a, Finset.sum_add_distrib, ← Finset.mul_sum, bary_sum hσ,
          Finset.sum_congr rfl fun a _ => hz a, ← Finset.mul_sum, hB.1.2]; ring
      · rw [hev a, hz a, hB.2 a ha]; simp [bary, ha]
  · intro x hx y hy hxy
    obtain ⟨h0, hoff, hsum, hT⟩ := (mem_W_cc hS).mp hx
    obtain ⟨h0', hoff', hsum', hT'⟩ := (mem_W_cc hS).mp hy
    have hv := radial_inj h (hvn h0) (ty_supp (fun u => h0 (inr (i, some u))) hT)
      (hvn h0') (ty_supp (fun u => h0' (inr (i, some u))) hT') (fun a => by
        rw [← ev_posC pos σ i hoff hsum a, ← ev_posC pos σ i hoff' hsum' a, hxy])
    obtain ⟨e1, e2, e3⟩ := split_inj (fun u => h0 (inr (i, some u))) (fun u => h0 (inl u))
      (fun u => h0' (inr (i, some u))) (fun u => h0' (inl u)) (h0 _) (h0' _) hsum hsum' hT hT' (fun u => congrFun hv u)
    funext p
    rcases p with u | ⟨i', o⟩
    · exact congrFun e2 u
    · by_cases hi : i' = i
      · subst hi
        rcases o with _ | u
        · exact e3
        · exact congrFun e1 u
      · rw [hoff i' o hi, hoff' i' o hi]
  · intro y hy
    obtain ⟨v, hv0, hvs, hv1, hvy⟩ := radial_surj hσ hSne h hy
    obtain ⟨a, c, d, ha, hc, hd, hsum, hT, hacv⟩ := split_surj hv0 hvs hv1
    let x : Fin m ⊕ Fin r × Option (Fin m) → ℝ := fun
      | inl u => c u
      | inr (i', none) => if i' = i then d else 0
      | inr (i', some u) => if i' = i then a u else 0
    have hx1 : ∀ u, x (inr (i, some u)) = a u := fun u => by simp [x]
    have hx2 : ∀ u, x (inl u) = c u := fun u => rfl
    have hx3 : x (inr (i, none)) = d := by simp [x]
    have hoff : ∀ i' o, i' ≠ i → x (inr (i', o)) = 0 := by
      intro i' o hi; rcases o with _ | u <;> simp [x, hi]
    have hsum' : ∑ u, x (inl u) + x (inr (i, none)) + ∑ u, x (inr (i, some u)) = 1 := by
      simp only [hx1, hx2, hx3]; exact hsum
    refine ⟨x, (mem_W_cc hS).mpr ⟨?_, hoff, hsum', by simp only [hx1, hx2, hx3]; exact hT⟩, ?_⟩
    · rintro (u | ⟨i', _ | u⟩)
      · exact hc u
      · simp only [x]; split_ifs; exacts [hd, le_rfl]
      · simp only [x]; split_ifs; exacts [ha u, le_rfl]
    · funext b
      rw [ev_posC pos σ i hoff hsum' b]
      simp only [hx1, hx2, hacv]
      exact hvy b

/-! Part C: relabelling and gluing along the boundary -/

theorem relabel_bij {U B V : Type} [Fintype U] [Fintype B] [DecidableEq B] {S : Finset (Finset U)} {f : U → B}
    (hf : Function.Injective f) {pos : U → V → ℝ} {posB : B → V → ℝ} (hpos : ∀ u, posB (f u) = pos u)
    {Y : Set (V → ℝ)} (h : Set.BijOn (ev pos) (W S) Y) :
    Set.BijOn (ev posB) (W (S.image (Finset.image f))) Y := by
  have hsum : ∀ {x : B → ℝ}, (∀ b, b ∉ Set.range f → x b = 0) → ∀ a, ev posB x a = ev pos (x ∘ f) a := by
    intro x hx a
    symm
    refine Fintype.sum_of_injective f hf _ _ (fun b hb => by simp [hx b hb]) (fun u => by simp [hpos])
  have hrange : ∀ {x : B → ℝ}, x ∈ W (S.image (Finset.image f)) → ∀ b, b ∉ Set.range f → x b = 0 := by
    rintro x ⟨hx, s, hs, hsupp⟩ b hb
    obtain ⟨s0, _, rfl⟩ := Finset.mem_image.mp hs
    refine le_antisymm (not_lt.mp fun hp => hb ?_) (hx.1 b)
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hsupp b hp); exact ⟨u, hu⟩
  have hpull : ∀ {x : B → ℝ}, x ∈ W (S.image (Finset.image f)) → x ∘ f ∈ W S := by
    intro x hx
    have hr := hrange hx
    obtain ⟨hx, s, hs, hsupp⟩ := hx
    obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨⟨fun u => hx.1 _, ?_⟩, s0, hs0, fun u hu => ?_⟩
    · rw [← hx.2]
      exact Fintype.sum_of_injective f hf _ _ (fun b hb => hr b hb) (fun u => rfl)
    · obtain ⟨u', hu', he⟩ := Finset.mem_image.mp (hsupp _ hu); exact hf he ▸ hu'
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [show ev posB x = ev pos (x ∘ f) from funext (hsum (hrange hx))]
    exact h.mapsTo (hpull hx)
  · intro x hx y hy hxy
    have := h.injOn (hpull hx) (hpull hy) (by
      rw [← show ev posB x = ev pos (x ∘ f) from funext (hsum (hrange hx)),
        ← show ev posB y = ev pos (y ∘ f) from funext (hsum (hrange hy))]; exact hxy)
    funext b
    by_cases hb : b ∈ Set.range f
    · obtain ⟨u, rfl⟩ := hb; exact congrFun this u
    · rw [hrange hx b hb, hrange hy b hb]
  · intro y hy
    obtain ⟨w, hw, rfl⟩ := h.surjOn hy
    let x : B → ℝ := Function.extend f w 0
    have hxf : x ∘ f = w := funext fun u => hf.extend_apply w 0 u
    have hx0 : ∀ b, b ∉ Set.range f → x b = 0 := fun b hb => Function.extend_apply' w (0 : B → ℝ) b (by simpa using hb)
    obtain ⟨hw1, s, hs, hsupp⟩ := hw
    refine ⟨x, ⟨⟨fun b => ?_, ?_⟩, s.image f, Finset.mem_image_of_mem _ hs, fun b hb => ?_⟩, ?_⟩
    · by_cases hb : b ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hb; rw [show x (f u) = w u from congrFun hxf u]; exact hw1.1 u
      · rw [hx0 b hb]
    · rw [← hw1.2]; symm
      exact Fintype.sum_of_injective f hf _ _ hx0 (fun u => (congrFun hxf u).symm)
    · by_cases hb' : b ∈ Set.range f
      · obtain ⟨u, rfl⟩ := hb'
        rw [show x (f u) = w u from congrFun hxf u] at hb
        exact Finset.mem_image_of_mem _ (hsupp u hb)
      · rw [hx0 b hb'] at hb; exact absurd hb (lt_irrefl _)
    · rw [show ev posB x = ev pos (x ∘ f) from funext (hsum hx0), hxf]

lemma W_mono {U : Type} [Fintype U] {S T : Finset (Finset U)} (h : S ⊆ T) : W S ⊆ W T := by
  rintro x ⟨hx, s, hs, hsupp⟩; exact ⟨hx, s, h hs, hsupp⟩

theorem glue_bij {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] {pos : U → V → ℝ} (C : Finset V → Finset (Finset U))
    {j : ℕ} {σ : Finset V} (hσ : σ.card = j + 2)
    (hmono : ∀ τ ρ, τ ⊆ ρ → ρ ⊆ σ → ρ.card ≤ j + 1 → τ.Nonempty → C τ ⊆ C ρ)
    (hb : ∀ τ, τ ⊆ σ → τ.Nonempty → τ.card ≤ j + 1 → Set.BijOn (ev pos) (W (C τ)) (Dl τ)) :
    Set.BijOn (ev pos) (W ((σ.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion C)) (Bd σ) := by
  have hget : ∀ {w : U → ℝ}, w ∈ W ((σ.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion C) →
      ∃ τ, τ ⊆ σ ∧ τ.Nonempty ∧ τ.card ≤ j + 1 ∧ w ∈ W (C τ) := by
    rintro w ⟨hw, s, hs, hsupp⟩
    obtain ⟨τ, hτ, hsτ⟩ := Finset.mem_biUnion.mp hs
    have hτ' := Finset.mem_filter.mp hτ
    exact ⟨τ, Finset.mem_powerset.mp hτ'.1, hτ'.2.1, hτ'.2.2, hw, s, hsτ, hsupp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨τ, hτσ, hτne, hτc, hwτ⟩ := hget hw
    have hy := (hb τ hτσ hτne hτc).mapsTo hwτ
    refine ⟨⟨hy.1, fun a ha => hy.2 a fun h => ha (hτσ h)⟩, ?_⟩
    obtain ⟨a, haσ, haτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := τ) (t := σ) (by omega)
    exact ⟨a, haσ, hy.2 a haτ⟩
  · intro w1 hw1 w2 hw2 heq
    obtain ⟨τ1, h1σ, h1ne, h1c, hw1'⟩ := hget hw1
    obtain ⟨τ2, h2σ, h2ne, h2c, hw2'⟩ := hget hw2
    have hy1 := (hb τ1 h1σ h1ne h1c).mapsTo hw1'
    have hy2 := (hb τ2 h2σ h2ne h2c).mapsTo hw2'
    rw [← heq] at hy2
    have hy : ev pos w1 ∈ Dl (τ1 ∩ τ2) := by
      refine ⟨hy1.1, fun a ha => ?_⟩
      by_cases h : a ∈ τ1
      · exact hy2.2 a fun h' => ha (Finset.mem_inter.mpr ⟨h, h'⟩)
      · exact hy1.2 a h
    have hne : (τ1 ∩ τ2).Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : ∑ a, ev pos w1 a = 0 := Finset.sum_eq_zero fun a _ => hy.2 a (by simp [hne])
      rw [hy1.1.2] at this; exact one_ne_zero this
    have hsub1 : τ1 ∩ τ2 ⊆ τ1 := Finset.inter_subset_left
    have hsub2 : τ1 ∩ τ2 ⊆ τ2 := Finset.inter_subset_right
    obtain ⟨w, hw, hwy⟩ := (hb _ (hsub1.trans h1σ) hne ((Finset.card_le_card hsub1).trans h1c)).surjOn hy
    have e1 : w = w1 := (hb τ1 h1σ h1ne h1c).injOn (W_mono (hmono _ _ hsub1 h1σ h1c hne) hw) hw1' hwy
    have e2 : w = w2 := (hb τ2 h2σ h2ne h2c).injOn (W_mono (hmono _ _ hsub2 h2σ h2c hne) hw) hw2' (hwy.trans heq)
    rw [← e1, e2]
  · rintro y ⟨hy, a, haσ, ha0⟩
    have hc : (σ.erase a).card = j + 1 := by rw [Finset.card_erase_of_mem haσ, hσ]; rfl
    have hne : (σ.erase a).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, hw, hwy⟩ := (hb (σ.erase a) (Finset.erase_subset _ _) hne hc.le).surjOn (a := y) ⟨hy.1, fun b hb => by
      by_cases h : b = a
      · subst h; exact ha0
      · exact hy.2 b fun h' => hb (Finset.mem_erase.mpr ⟨h, h'⟩)⟩
    exact ⟨w, W_mono (Finset.subset_biUnion_of_mem C (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _), hne, hc.le⟩)) hw, hwy⟩

/-! Part D: the inductive step -/

def Cx {U : Type} (S : Finset (Finset U)) : Prop :=
  ∀ s ∈ S, s.Nonempty ∧ ∀ t ⊆ s, t.Nonempty → t ∈ S

lemma cx_image {U B : Type} [DecidableEq B] {S : Finset (Finset U)} (hS : Cx S) (f : U → B) :
    Cx (S.image (Finset.image f)) := by
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
  refine ⟨(hS s0 hs0).1.image _, fun t hts ht => ?_⟩
  obtain ⟨t0, ht0, rfl⟩ := Finset.subset_image_iff.mp hts
  exact Finset.mem_image_of_mem _ ((hS s0 hs0).2 t0 ht0 (Finset.image_nonempty.mp ht))

lemma cx_cc {m r : ℕ} {S : Finset (Finset (Fin m))} (hS : Cx S) (i : Fin r) : Cx (cc S i) := by
  intro s hs
  obtain ⟨hne, h⟩ := mem_cc.mp hs
  refine ⟨hne, fun t hts ht => mem_cc.mpr ⟨ht, ?_⟩⟩
  rcases h with hB | ⟨σ, hσ, hc | ⟨k, hc⟩⟩
  · exact Or.inl (cx_image hS inl s hB |>.2 t hts ht)
  · exact Or.inr ⟨σ, hσ, Or.inl (hts.trans hc)⟩
  · exact Or.inr ⟨σ, hσ, Or.inr ⟨k, hts.trans hc⟩⟩

lemma cx_biUnion {U V : Type} [DecidableEq U] {T : Finset V} {C : V → Finset (Finset U)} (h : ∀ τ ∈ T, Cx (C τ)) :
    Cx (T.biUnion C) := by
  intro s hs
  obtain ⟨τ, hτ, hsτ⟩ := Finset.mem_biUnion.mp hs
  exact ⟨(h τ hτ s hsτ).1, fun t hts ht => Finset.mem_biUnion.mpr ⟨τ, hτ, (h τ hτ s hsτ).2 t hts ht⟩⟩

/-- Invariant for the cells of cardinality at most `k`. -/
def Inv {N m : ℕ} (F : Finset (Finset (Fin N))) (k : ℕ) (C : Finset (Fin N) → Finset (Finset (Fin m)))
    (pos : Fin m → Fin N → ℝ) : Prop :=
  (∀ σ ∈ F, σ.card ≤ k → Cx (C σ) ∧ Set.BijOn (ev pos) (W (C σ)) (Dl σ)) ∧
  ∀ ρ ∈ F, ρ.card ≤ k → ∀ τ ⊆ ρ, τ.Nonempty → C τ ⊆ C ρ

/-- The proper faces of the cell `σ`. -/
noncomputable def bdS {N m : ℕ} (C : Finset (Fin N) → Finset (Finset (Fin m))) (j : ℕ) (σ : Finset (Fin N)) :
    Finset (Finset (Fin m)) :=
  (σ.powerset.filter fun τ => τ.Nonempty ∧ τ.card ≤ j + 1).biUnion C

lemma pos_zero {U V : Type} [Fintype U] [Fintype V] {S : Finset (Finset U)} (hS : Cx S)
    {pos : U → V → ℝ} {τ : Finset V} (h : Set.BijOn (ev pos) (W S) (Dl τ)) {s : Finset U} (hs : s ∈ S)
    {u : U} (hu : u ∈ s) {a : V} (ha : a ∉ τ) : pos u a = 0 := by
  have hu1 : ({u} : Finset U) ∈ S := (hS s hs).2 {u} (Finset.singleton_subset_iff.mpr hu) (Finset.singleton_nonempty u)
  have hw : (Pi.single u (1 : ℝ) : U → ℝ) ∈ W S := by
    refine ⟨single_mem_stdSimplex ℝ u, {u}, hu1, fun v hv => ?_⟩
    by_contra hne
    rw [Pi.single_eq_of_ne (by simpa using hne)] at hv; exact lt_irrefl _ hv
  have := (h.mapsTo hw).2 a ha
  simpa [ev, Pi.single_apply] using this

/-- The step relation: exactly the shape of the target statement. -/
def Rel {N : ℕ} (F : Finset (Finset (Fin N))) (j m m' : ℕ) (C : Finset (Fin N) → Finset (Finset (Fin m)))
    (C' : Finset (Fin N) → Finset (Finset (Fin m'))) : Prop :=
  ∃ (r' : ℕ) (eC : Fin r' ≃ F.filter (·.card = j + 2)) (eS : (Fin m ⊕ Fin r' × Option (Fin m)) ≃ Fin m'),
  (∀ u, (eS (inl u)).1 = u.1) ∧ (∀ i, ∀ σ ∈ bdS C j (eC i).1, σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ ∈ bdS C j (eC i).1) ∧
  (∀ σ ∈ F, σ.card ≤ j + 1 → C' σ = (C σ).image (image (eS ∘ inl))) ∧
  (∀ i, C' (eC i).1 = (cc (bdS C j (eC i).1) i).image (image eS)) ∧
  ∃ (ψ : Fin r' → Fin m → Option (Fin (j + 1)) → ℝ)
    (hΨ : ∀ i, C(↥(W (bdS C j (eC i).1)), ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
    (∀ i, ∀ σ ∈ bdS C j (eC i).1, ∃ a, ∀ u ∈ σ, ψ i u a = 0) ∧
    (∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) ∧ ∀ i, Bijective (hΨ i)

lemma psi_exists {N m j : ℕ} {S : Finset (Finset (Fin m))} {pos : Fin m → Fin N → ℝ} {σ : Finset (Fin N)}
    (hσ : σ.card = j + 2) (h : Set.BijOn (ev pos) (W S) (Bd σ))
    (hz : ∀ s ∈ S, ∃ a ∈ σ, ∀ u ∈ s, pos u a = 0) :
    ∃ (ψ : Fin m → Option (Fin (j + 1)) → ℝ)
      (hΨ : C(↥(W S), ↥{x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0})),
      (∀ s ∈ S, ∃ a, ∀ u ∈ s, ψ u a = 0) ∧ (∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a) ∧ Bijective hΨ := by
  have hcard : Fintype.card (Option (Fin (j + 1))) = Fintype.card σ := by simp [hσ]
  let g : Option (Fin (j + 1)) ≃ σ := Fintype.equivOfCardEq hcard
  have hmem : ∀ y ∈ Bd σ, (fun o => y (g o).1) ∈ {x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0} := by
    rintro y ⟨⟨hy, hy0⟩, a, ha, hya⟩
    refine ⟨⟨fun o => hy.1 _, ?_⟩, g.symm ⟨a, ha⟩, by dsimp only; rw [g.apply_symm_apply]; exact hya⟩
    rw [Equiv.sum_comp g (fun x : σ => y x.1), Finset.sum_coe_sort σ y, ← hy.2]
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy0 a ha
  refine ⟨fun u o => pos u (g o).1,
    ⟨fun x => ⟨fun o => ev pos x.1 (g o).1, hmem _ (h.mapsTo x.2)⟩, ?_⟩, ?_, fun x a => rfl, ?_, ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun o => ?_) _
    exact continuous_finset_sum _ fun u _ => ((continuous_apply u).comp continuous_subtype_val).mul continuous_const
  · intro s hs
    obtain ⟨a, ha, hu⟩ := hz s hs
    exact ⟨g.symm ⟨a, ha⟩, fun u hus => by
      change pos u (g (g.symm ⟨a, ha⟩)).1 = 0
      rw [g.apply_symm_apply]; exact hu u hus⟩
  · intro x y hxy
    apply Subtype.ext
    refine h.injOn x.2 y.2 (funext fun a => ?_)
    by_cases ha : a ∈ σ
    · have := congrFun (congrArg Subtype.val hxy) (g.symm ⟨a, ha⟩)
      change ev pos x.1 (g (g.symm ⟨a, ha⟩)).1 = ev pos y.1 (g (g.symm ⟨a, ha⟩)).1 at this
      rwa [g.apply_symm_apply] at this
    · rw [(h.mapsTo x.2).1.2 a ha, (h.mapsTo y.2).1.2 a ha]
  · rintro ⟨z, hz, o, ho⟩
    let y : Fin N → ℝ := fun a => if ha : a ∈ σ then z (g.symm ⟨a, ha⟩) else 0
    have hyg : ∀ o, y (g o).1 = z o := fun o => by simp [y]
    have hy0 : ∀ a, a ∉ σ → y a = 0 := fun a ha => by simp [y, ha]
    have hy : y ∈ Bd σ := by
      refine ⟨⟨⟨fun a => ?_, ?_⟩, hy0⟩, (g o).1, (g o).2, by rw [hyg]; exact ho⟩
      · simp only [y]; split_ifs
        · exact hz.1 _
        · exact le_rfl
      · rw [← hz.2, ← Finset.sum_congr rfl fun o _ => hyg o, Equiv.sum_comp g (fun x : σ => y x.1),
          Finset.sum_coe_sort σ y]
        exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy0 a ha).symm
    obtain ⟨w, hw, hwy⟩ := h.surjOn hy
    refine ⟨⟨w, hw⟩, Subtype.ext (funext fun o' => ?_)⟩
    change ev pos w (g o').1 = z o'
    rw [hwy, hyg]

set_option maxHeartbeats 1000000 in
theorem step {N : ℕ} {F : Finset (Finset (Fin N))} (hF : Cx F) (j m : ℕ)
    (C : Finset (Fin N) → Finset (Finset (Fin m))) (pos : Fin m → Fin N → ℝ) (hI : Inv F (j + 1) C pos) :
    ∃ (m' : ℕ) (C' : Finset (Fin N) → Finset (Finset (Fin m'))) (pos' : Fin m' → Fin N → ℝ),
      Inv F (j + 2) C' pos' ∧ Rel F j m m' C C' := by
  obtain ⟨hI1, hI2⟩ := hI
  let r' := Fintype.card (F.filter (·.card = j + 2))
  let eC : Fin r' ≃ F.filter (·.card = j + 2) := (Fintype.equivFin _).symm
  let eS : (Fin m ⊕ Fin r' × Option (Fin m)) ≃ Fin (m + Fintype.card (Fin r' × Option (Fin m))) :=
    (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv
  have heS : ∀ u, (eS (inl u)).1 = u.1 := fun u => by simp [eS]
  have heCF : ∀ i, (eC i).1 ∈ F := fun i => (Finset.mem_filter.mp (eC i).2).1
  have heCc : ∀ i, (eC i).1.card = j + 2 := fun i => (Finset.mem_filter.mp (eC i).2).2
  have hface : ∀ {σ}, σ ∈ F → ∀ {τ}, τ ∈ σ.powerset.filter (fun τ => τ.Nonempty ∧ τ.card ≤ j + 1) →
      τ ∈ F ∧ τ ⊆ σ ∧ τ.Nonempty ∧ τ.card ≤ j + 1 := by
    intro σ hσ τ hτ
    have h := Finset.mem_filter.mp hτ
    exact ⟨(hF σ hσ).2 τ (Finset.mem_powerset.mp h.1) h.2.1, Finset.mem_powerset.mp h.1, h.2⟩
  have hbdcx : ∀ i, Cx (bdS C j (eC i).1) := fun i =>
    cx_biUnion fun τ hτ => (hI1 τ (hface (heCF i) hτ).1 (hface (heCF i) hτ).2.2.2).1
  have hbd : ∀ i, Set.BijOn (ev pos) (W (bdS C j (eC i).1)) (Bd (eC i).1) := fun i =>
    glue_bij C (heCc i) (fun τ ρ hτρ hρ hρc hτ => hI2 ρ ((hF _ (heCF i)).2 ρ hρ (hτ.mono hτρ)) hρc τ hτρ hτ)
      (fun τ hτ hne hc => (hI1 τ ((hF _ (heCF i)).2 τ hτ hne) hc).2)
  have hne : ∀ i, (eC i).1.Nonempty := fun i => (hF _ (heCF i)).1
  have hbdne : ∀ i, (bdS C j (eC i).1).Nonempty := by
    intro i
    obtain ⟨a, ha⟩ := hne i
    have h1 : ({a} : Finset (Fin N)) ⊆ (eC i).1 := Finset.singleton_subset_iff.mpr ha
    have hbij := (hI1 {a} ((hF _ (heCF i)).2 _ h1 (Finset.singleton_nonempty a)) (by simp)).2
    obtain ⟨w, ⟨_, s, hs, _⟩, _⟩ := hbij.surjOn (a := Pi.single a 1) ⟨single_mem_stdSimplex ℝ a, fun b hb =>
      Pi.single_eq_of_ne (by simpa using hb) _⟩
    exact ⟨s, Finset.mem_biUnion.mpr ⟨{a}, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr h1, Finset.singleton_nonempty a, by simp⟩, hs⟩⟩
  let C' : Finset (Fin N) → Finset (Finset (Fin (m + Fintype.card (Fin r' × Option (Fin m))))) := fun σ =>
    if h : σ ∈ F.filter (·.card = j + 2) then (cc (bdS C j σ) (eC.symm ⟨σ, h⟩)).image (image eS)
    else (C σ).image (image (eS ∘ inl))
  have hCold : ∀ σ, σ.card ≤ j + 1 → C' σ = (C σ).image (image (eS ∘ inl)) := by
    intro σ hc
    have : σ ∉ F.filter (·.card = j + 2) := fun h => by have := (Finset.mem_filter.mp h).2; omega
    simp only [C', dif_neg this]
  have hCnew : ∀ i, C' (eC i).1 = (cc (bdS C j (eC i).1) i).image (image eS) := by
    intro i
    simp only [C', dif_pos (eC i).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  have hinj : Function.Injective (eS ∘ (inl : Fin m → Fin m ⊕ Fin r' × Option (Fin m))) :=
    eS.injective.comp Sum.inl_injective
  let posA := posC pos (fun i => (eC i).1)
  have hidx : ∀ σ ∈ F, σ.card = j + 2 → ∃ i, (eC i).1 = σ := fun σ hσ hc =>
    ⟨eC.symm ⟨σ, Finset.mem_filter.mpr ⟨hσ, hc⟩⟩, by rw [Equiv.apply_symm_apply]⟩
  refine ⟨_, C', posA ∘ eS.symm, ⟨?_, ?_⟩, r', eC, eS, heS, hbdcx, fun σ _ hc => hCold σ hc, hCnew, ?_⟩
  · intro σ hσ hc
    rcases Nat.lt_or_ge σ.card (j + 2) with hlt | hge
    · rw [hCold σ (by omega)]
      obtain ⟨h1, h2⟩ := hI1 σ hσ (by omega)
      exact ⟨cx_image h1 _, relabel_bij hinj (fun u => by simp [posA, posC]) h2⟩
    · obtain ⟨i, rfl⟩ := hidx σ hσ (by omega)
      rw [hCnew i]
      exact ⟨cx_image (cx_cc (hbdcx i) i) _, relabel_bij eS.injective (fun u => by simp [posA])
        (cell_bij (σ := fun i => (eC i).1) (fun s hs => (hbdcx i s hs).1) (hbdne i) (hne i) (hbd i))⟩
  · intro ρ hρ hc τ hτρ hτ
    rcases Nat.lt_or_ge ρ.card (j + 2) with hlt | hge
    · rw [hCold ρ (by omega), hCold τ (by have := Finset.card_le_card hτρ; omega)]
      exact Finset.image_subset_image (hI2 ρ hρ (by omega) τ hτρ hτ)
    · by_cases heq : τ = ρ
      · rw [heq]
      · have hlt : τ.card < ρ.card := Finset.card_lt_card (lt_of_le_of_ne hτρ heq)
        obtain ⟨i, rfl⟩ := hidx ρ hρ (by omega)
        rw [hCnew i, hCold τ (by omega)]
        intro s hs
        obtain ⟨s0, hs0, rfl⟩ := Finset.mem_image.mp hs
        have hs0b : s0 ∈ bdS C j (eC i).1 := Finset.mem_biUnion.mpr ⟨τ, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hτρ, hτ, by omega⟩, hs0⟩
        refine Finset.mem_image.mpr ⟨s0.image inl, mem_cc.mpr ⟨(hbdcx i s0 hs0b).1.image _,
          Or.inl (Finset.mem_image_of_mem _ hs0b)⟩, ?_⟩
        rw [Finset.image_image]
  · have hz : ∀ i, ∀ s ∈ bdS C j (eC i).1, ∃ a ∈ (eC i).1, ∀ u ∈ s, pos u a = 0 := by
      intro i s hs
      obtain ⟨τ, hτ, hsτ⟩ := Finset.mem_biUnion.mp hs
      obtain ⟨hτF, _, _, hτc⟩ := hface (heCF i) hτ
      obtain ⟨a, ha, haτ⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := τ) (t := (eC i).1) (by rw [heCc i]; omega)
      obtain ⟨h1, h2⟩ := hI1 τ hτF hτc
      exact ⟨a, ha, fun u hu => pos_zero h1 h2 hsτ hu haτ⟩
    choose ψ hΨ h1 h2 h3 using fun i => psi_exists (heCc i) (hbd i) (hz i)
    exact ⟨ψ, hΨ, h1, h2, h3⟩

/-! Part E: the base level -/

/-- Three-edge subdivision of an edge, on four abstract vertices. -/
def S4 : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}, {0, 1}, {1, 2}, {2, 3}}

lemma mem_W_S4 {w : Fin 4 → ℝ} : w ∈ W S4 ↔ (∀ u, 0 ≤ w u) ∧ w 0 + w 1 + w 2 + w 3 = 1 ∧
    ((w 2 = 0 ∧ w 3 = 0) ∨ (w 0 = 0 ∧ w 3 = 0) ∨ (w 0 = 0 ∧ w 1 = 0)) := by
  constructor
  · rintro ⟨⟨h0, h1⟩, s, hs, hsupp⟩
    have hz : ∀ u, u ∉ s → w u = 0 := fun u hu => le_antisymm (not_lt.mp fun hp => hu (hsupp u hp)) (h0 u)
    refine ⟨h0, by rw [← h1, Fin.sum_univ_four], ?_⟩
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hz 2 (by decide), hz 3 (by decide)⟩
    · exact Or.inl ⟨hz 2 (by decide), hz 3 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hz 0 (by decide), hz 3 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hz 0 (by decide), hz 1 (by decide)⟩)
    · exact Or.inl ⟨hz 2 (by decide), hz 3 (by decide)⟩
    · exact Or.inr (Or.inl ⟨hz 0 (by decide), hz 3 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨hz 0 (by decide), hz 1 (by decide)⟩)
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨h0, by rw [Fin.sum_univ_four]; exact h1⟩, ?_⟩
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨{0, 1}, by simp [S4], fun u hu => ?_⟩
      fin_cases u
      · simp
      · simp
      · exact absurd hu (by simp [ha])
      · exact absurd hu (by simp [hb])
    · refine ⟨{1, 2}, by simp [S4], fun u hu => ?_⟩
      fin_cases u
      · exact absurd hu (by simp [ha])
      · simp
      · simp
      · exact absurd hu (by simp [hb])
    · refine ⟨{2, 3}, by simp [S4], fun u hu => ?_⟩
      fin_cases u
      · exact absurd hu (by simp [ha])
      · exact absurd hu (by simp [hb])
      · simp
      · simp

noncomputable def pos4 {V : Type} (p q : V) : Fin 4 → V → ℝ := fun u a =>
  (![1, 2/3, 1/3, 0] : Fin 4 → ℝ) u * (if a = p then 1 else 0) + (![0, 1/3, 2/3, 1] : Fin 4 → ℝ) u * (if a = q then 1 else 0)

lemma edge_bij {V : Type} [Fintype V] [DecidableEq V] {p q : V} (hpq : p ≠ q) :
    Set.BijOn (ev (pos4 p q)) (W S4) (Dl {p, q}) := by
  have hev : ∀ w : Fin 4 → ℝ, ∀ a, ev (pos4 p q) w a =
      (w 0 + 2/3 * w 1 + 1/3 * w 2) * (if a = p then 1 else 0) + (1/3 * w 1 + 2/3 * w 2 + w 3) * (if a = q then 1 else 0) := by
    intro w a
    simp only [ev, pos4, Fin.sum_univ_four]
    simp
    split_ifs <;> ring
  have hp : ∀ w : Fin 4 → ℝ, ev (pos4 p q) w p = w 0 + 2/3 * w 1 + 1/3 * w 2 := fun w => by rw [hev]; simp [hpq]
  have hq : ∀ w : Fin 4 → ℝ, ev (pos4 p q) w q = 1/3 * w 1 + 2/3 * w 2 + w 3 := fun w => by rw [hev]; simp [hpq.symm]
  have hsumD : ∀ y : V → ℝ, (∀ a, a ∉ ({p, q} : Finset V) → y a = 0) → ∑ a, y a = y p + y q := by
    intro y hy
    rw [← Finset.sum_pair hpq]
    exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy a ha).symm
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨h0, h1, _⟩ := mem_W_S4.mp hw
    have hz : ∀ a, a ∉ ({p, q} : Finset V) → ev (pos4 p q) w a = 0 := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [hev]; simp [ha.1, ha.2]
    refine ⟨⟨fun a => ?_, ?_⟩, hz⟩
    · have := h0 0; have := h0 1; have := h0 2; have := h0 3
      rw [hev]; split_ifs <;> linarith
    · rw [hsumD _ hz, hp, hq]; linarith
  · intro w hw w' hw' heq
    obtain ⟨h0, h1, h⟩ := mem_W_S4.mp hw
    obtain ⟨h0', h1', h'⟩ := mem_W_S4.mp hw'
    have e : 1/3 * w 1 + 2/3 * w 2 + w 3 = 1/3 * w' 1 + 2/3 * w' 2 + w' 3 := by rw [← hq, ← hq, heq]
    have a0 := h0 0; have a1 := h0 1; have a2 := h0 2; have a3 := h0 3
    have b0 := h0' 0; have b1 := h0' 1; have b2 := h0' 2; have b3 := h0' 3
    have : w 0 = w' 0 ∧ w 1 = w' 1 ∧ w 2 = w' 2 ∧ w 3 = w' 3 := by
      rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    funext u
    fin_cases u
    exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
  · rintro y ⟨hy, hy0⟩
    have hs : y p + y q = 1 := by rw [← hsumD y hy0]; exact hy.2
    have hyp := hy.1 p; have hyq := hy.1 q
    have key : ∃ w ∈ W S4, 1/3 * w 1 + 2/3 * w 2 + w 3 = y q := by
      by_cases h1 : y q ≤ 1/3
      · refine ⟨![1 - 3 * y q, 3 * y q, 0, 0], mem_W_S4.mpr ⟨fun u => ?_, by simp, Or.inl ⟨by simp, by simp⟩⟩, by simp⟩
        fin_cases u <;> simp <;> linarith
      · push Not at h1
        by_cases h2 : y q ≤ 2/3
        · refine ⟨![0, 2 - 3 * y q, 3 * y q - 1, 0], mem_W_S4.mpr ⟨fun u => ?_, by simp; ring, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩, by simp; ring⟩
          fin_cases u <;> simp <;> linarith
        · push Not at h2
          refine ⟨![0, 0, 3 - 3 * y q, 3 * y q - 2], mem_W_S4.mpr ⟨fun u => ?_, by simp; ring, Or.inr (Or.inr ⟨by simp, by simp⟩)⟩, by simp; ring⟩
          fin_cases u <;> simp <;> linarith
    obtain ⟨w, hw, hwq⟩ := key
    obtain ⟨_, h1, _⟩ := mem_W_S4.mp hw
    refine ⟨w, hw, funext fun a => ?_⟩
    by_cases hap : a = p
    · subst hap; rw [hp]; linarith
    · by_cases haq : a = q
      · subst haq; rw [hq, hwq]
      · rw [hev, hy0 a (by simp [hap, haq])]; simp [hap, haq]

lemma vertex_bij {V : Type} [Fintype V] (p : V) :
    Set.BijOn (ev (fun (_ : Fin 1) a => if a = p then (1 : ℝ) else 0)) (W {{0}}) (Dl {p}) := by
  have hW : ∀ w : Fin 1 → ℝ, w ∈ W {{0}} → w = fun _ => 1 := by
    rintro w ⟨⟨_, h1⟩, _⟩
    funext u; fin_cases u; simpa using h1
  have hD : ∀ y : V → ℝ, y ∈ Dl {p} → y = fun a => if a = p then 1 else 0 := by
    rintro y ⟨hy, hy0⟩
    have h1 : y p = 1 := by
      rw [← hy.2, ← Finset.sum_singleton y p]
      exact Finset.sum_subset (Finset.subset_univ _) fun a _ ha => hy0 a ha
    funext a
    by_cases ha : a = p
    · subst ha; simp [h1]
    · simp [ha, hy0 a (by simpa using ha)]
  have h1W : (fun _ => 1 : Fin 1 → ℝ) ∈ W {{0}} :=
    ⟨⟨fun _ => zero_le_one, by simp⟩, {0}, by simp, fun u _ => by fin_cases u; simp⟩
  have he : ev (fun (_ : Fin 1) a => if a = p then (1 : ℝ) else 0) (fun _ => 1) = fun a => if a = p then 1 else 0 := by
    funext a; simp [ev]
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    rw [hW w hw, he]
    refine ⟨⟨fun a => by dsimp only; split_ifs <;> norm_num, by simp⟩, fun a ha => ?_⟩
    have : a ≠ p := by simpa using ha
    simp [this]
  · intro w hw w' hw' _; rw [hW w hw, hW w' hw']
  · intro y hy; exact ⟨_, h1W, by rw [he, hD y hy]⟩

def dom {N : ℕ} (F : Finset (Finset (Fin N))) : Fin N ⊕ Finset (Fin N) × Fin 2 → Prop
  | inl v => ({v} : Finset _) ∈ F
  | inr (e, _) => e ∈ F ∧ e.card = 2

noncomputable def c1 {N m1 : ℕ} (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1) (σ : Finset (Fin N)) :
    Finset (Finset (Fin m1)) :=
  if h1 : σ.Nonempty ∧ σ.card = 1 then {{φ (inl (σ.min' h1.1))}}
  else if h2 : σ.Nonempty ∧ σ.card = 2 then
    let a := φ (inl (σ.min' h2.1)); let b := φ (inr (σ, 0)); let c := φ (inr (σ, 1)); let d := φ (inl (σ.max' h2.1))
    {{a}, {b}, {c}, {d}, {a, b}, {b, c}, {c, d}} else ∅

noncomputable def posφ {N : ℕ} : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin N → ℝ
  | inl v => fun a => if a = v then 1 else 0
  | inr (e, b) => if h : e.Nonempty then pos4 (e.min' h) (e.max' h) (if b = 0 then 1 else 2) else 0

noncomputable def pos1 {N m1 : ℕ} (F : Finset (Finset (Fin N))) (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1) :
    Fin m1 → Fin N → ℝ := fun x => if h : ∃ z, dom F z ∧ φ z = x then posφ (Classical.choose h) else 0

lemma pos1_eq {N m1 : ℕ} {F : Finset (Finset (Fin N))} {φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1}
    (hφ : ∀ x y, dom F x → dom F y → φ x = φ y → x = y) {z} (hz : dom F z) : pos1 F φ (φ z) = posφ z := by
  have h : ∃ z', dom F z' ∧ φ z' = φ z := ⟨z, hz, rfl⟩
  have h2 := Classical.choose_spec h
  simp only [pos1, dif_pos h]
  rw [hφ _ _ h2.1 hz h2.2]

lemma c1_one {N m1 : ℕ} (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1) (v : Fin N) : c1 φ {v} = {{φ (inl v)}} := by
  simp [c1]

lemma c1_two {N m1 : ℕ} (φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1) {σ : Finset (Fin N)} (h : σ.Nonempty)
    (h2 : σ.card = 2) : c1 φ σ = S4.image (Finset.image
      (![φ (inl (σ.min' h)), φ (inr (σ, 0)), φ (inr (σ, 1)), φ (inl (σ.max' h))] : Fin 4 → Fin m1)) := by
  simp [c1, h, h2, S4, Finset.image_insert]

lemma cx_S4 : Cx S4 := by unfold Cx S4; decide

set_option maxHeartbeats 1000000 in
theorem base_inv {N m1 : ℕ} {F : Finset (Finset (Fin N))} (hF : Cx F)
    {φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1}
    (hφ : ∀ x y, dom F x → dom F y → φ x = φ y → x = y) : Inv F 2 (c1 φ) (pos1 F φ) := by
  constructor
  · intro σ hσ hc
    have hne := (hF σ hσ).1
    have hpos := Finset.card_pos.mpr hne
    rcases (by omega : σ.card = 1 ∨ σ.card = 2) with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      have hdv : dom F (inl v) := hσ
      have he : c1 φ {v} = ({{0}} : Finset (Finset (Fin 1))).image (Finset.image fun _ => φ (inl v)) := by
        rw [c1_one]; simp
      rw [he]
      refine ⟨cx_image (fun s hs => ?_) _, relabel_bij (fun a b _ => Subsingleton.elim a b) (fun u => ?_) (vertex_bij v)⟩
      · rw [Finset.mem_singleton] at hs; subst hs
        exact ⟨Finset.singleton_nonempty _, fun t ht hne => Finset.mem_singleton.mpr
          ((Finset.subset_singleton_iff.mp ht).resolve_left hne.ne_empty)⟩
      · rw [pos1_eq hφ hdv]
        funext a; by_cases h : a = v <;> simp [posφ, h]
    · rw [c1_two φ hne h2]
      have hpq : σ.min' hne ≠ σ.max' hne := (Finset.min'_lt_max'_of_card σ (by omega)).ne
      have hσpq : σ = {σ.min' hne, σ.max' hne} := by
        symm; refine Finset.eq_of_subset_of_card_le ?_ (by rw [h2, Finset.card_pair hpq])
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact σ.min'_mem hne
        · rw [Finset.mem_singleton.mp hx]; exact σ.max'_mem hne
      have dv : ∀ v ∈ σ, dom F (inl v) := fun v hv =>
        (hF σ hσ).2 {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      have da := dv _ (σ.min'_mem hne)
      have dd := dv _ (σ.max'_mem hne)
      have db : ∀ b : Fin 2, dom F (inr (σ, b)) := fun b => ⟨hσ, h2⟩
      let z : Fin 4 → Fin N ⊕ Finset (Fin N) × Fin 2 :=
        ![inl (σ.min' hne), inr (σ, 0), inr (σ, 1), inl (σ.max' hne)]
      have hz : ∀ u, dom F (z u) := by
        intro u; fin_cases u
        exacts [da, db 0, db 1, dd]
      have hfz : (![φ (inl (σ.min' hne)), φ (inr (σ, 0)), φ (inr (σ, 1)), φ (inl (σ.max' hne))] : Fin 4 → Fin m1) = φ ∘ z := by
        funext u; fin_cases u <;> rfl
      have hzinj : Function.Injective z := by
        intro u v huv
        fin_cases u <;> fin_cases v <;>
          first
          | rfl
          | exact absurd (Sum.inl.inj huv) hpq
          | exact absurd (Sum.inl.inj huv) hpq.symm
          | (exfalso; simp [z] at huv)
      rw [hfz]
      refine ⟨cx_image cx_S4 _, ?_⟩
      have hb := edge_bij hpq
      rw [← hσpq] at hb
      refine relabel_bij (fun u v huv => hzinj (hφ _ _ (hz u) (hz v) huv)) (fun u => ?_) hb
      change pos1 F φ (φ (z u)) = _
      rw [pos1_eq hφ (hz u)]
      fin_cases u
      · funext a; simp [z, posφ, pos4]
      · simp [z, posφ, hne]
      · simp [z, posφ, hne]
      · funext a; simp [z, posφ, pos4]
  · intro ρ hρ hc τ hτρ hτ
    by_cases heq : τ = ρ
    · rw [heq]
    · have hlt : τ.card < ρ.card := Finset.card_lt_card (lt_of_le_of_ne hτρ heq)
      have hτ1 := Finset.card_pos.mpr hτ
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (by omega : τ.card = 1)
      have hρ2 : ρ.card = 2 := by omega
      have hne := (hF ρ hρ).1
      have hpq : ρ.min' hne ≠ ρ.max' hne := (Finset.min'_lt_max'_of_card ρ (by omega)).ne
      have hvρ : v ∈ ρ := Finset.singleton_subset_iff.mp hτρ
      have hv : v = ρ.min' hne ∨ v = ρ.max' hne := by
        have hsub : ({ρ.min' hne, ρ.max' hne} : Finset (Fin N)) = ρ := by
          refine Finset.eq_of_subset_of_card_le ?_ (by rw [hρ2, Finset.card_pair hpq])
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ρ.min'_mem hne
          · rw [Finset.mem_singleton.mp hx]; exact ρ.max'_mem hne
        rw [← hsub] at hvρ
        simpa using hvρ
      rw [c1_one]
      have h1 : ¬ (ρ.Nonempty ∧ ρ.card = 1) := by omega
      simp only [c1, dif_neg h1, dif_pos (show ρ.Nonempty ∧ ρ.card = 2 from ⟨hne, hρ2⟩)]
      rw [Finset.singleton_subset_iff]
      rcases hv with hv | hv <;> rw [hv] <;> simp

/-! Part F: the tower -/

structure Lev (N : ℕ) where
  m : ℕ
  C : Finset (Fin N) → Finset (Finset (Fin m))
  pos : Fin m → Fin N → ℝ

theorem tower {N m1 : ℕ} {F : Finset (Finset (Fin N))} (hF : Cx F)
    {φ : Fin N ⊕ Finset (Fin N) × Fin 2 → Fin m1}
    (hφ : ∀ x y, dom F x → dom F y → φ x = φ y → x = y) :
    ∃ L : ℕ → Lev N, L 0 = ⟨m1, c1 φ, pos1 F φ⟩ ∧
      ∀ n, Rel F (n + 1) (L n).m (L (n + 1)).m (L n).C (L (n + 1)).C := by
  have hstep : ∀ (n : ℕ) (L : {L : Lev N // Inv F (n + 2) L.C L.pos}),
      ∃ L' : {L : Lev N // Inv F (n + 1 + 2) L.C L.pos}, Rel F (n + 1) L.1.m L'.1.m L.1.C L'.1.C := by
    intro n L
    obtain ⟨m', C', pos', h1, h2⟩ := step hF (n + 1) L.1.m L.1.C L.1.pos L.2
    exact ⟨⟨⟨m', C', pos'⟩, h1⟩, h2⟩
  let seq : ∀ n, {L : Lev N // Inv F (n + 2) L.C L.pos} := fun n =>
    Nat.rec (motive := fun n => {L : Lev N // Inv F (n + 2) L.C L.pos})
      ⟨⟨m1, c1 φ, pos1 F φ⟩, base_inv hF hφ⟩ (fun n L => Classical.choose (hstep n L)) n
  exact ⟨fun n => (seq n).1, rfl, fun n => Classical.choose_spec (hstep n (seq n))⟩

end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H1

open OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1.H1 := by
  unfold OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H1_R1.H1
  intro N F hF m1 φ dom' hφ c1'
  have hφ' : ∀ x y, dom F x → dom F y → φ x = φ y → x = y := by
    intro x y hx hy
    refine hφ x y ?_ ?_
    · rcases x with v | ⟨e, b⟩ <;> exact hx
    · rcases y with v | ⟨e, b⟩ <;> exact hy
  obtain ⟨L, hL0, hL⟩ := tower (F := F) hF hφ'
  refine ⟨fun j => (L (j - 1)).m, fun j => (L (j - 1)).C, ?_, ?_⟩
  · change ∃ e1 : Fin (L 0).m ≃ Fin m1, (∀ x, (e1 x).1 = x.1) ∧ ∀ σ s, s ∈ (L 0).C σ ↔ s.image e1 ∈ c1' σ
    rw [hL0]
    refine ⟨Equiv.refl _, fun x => rfl, fun σ s => ?_⟩
    have : s.image (Equiv.refl (Fin m1)) = s := by ext; simp
    rw [this]; rfl
  · intro j hj1 _
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact hL n
