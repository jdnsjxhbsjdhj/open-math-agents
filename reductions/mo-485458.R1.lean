import OMAStatements.S_mo_485458
import Mathlib

/-!
Reduction R1 for MathOverflow 485458 (sharp threshold for generic universal
rigidity of binomial random graphs).

We decompose the existence of a sharp multiplicative threshold into three
modular components:
- H1: Basic regularity of the rigidity probability (monotonicity and
  isomorphism-invariance of generic universal rigidity, continuity,
  monotonicity in p, and boundary values 0 at p = 0 and 1 at p = 1 for n >= 2).
- H2: Friedgut's Sharp Threshold Theorem (1999, Theorem 1.1) for monotone
  symmetric graph properties.
- H3: Non-locality of generic universal rigidity in G(n, p) at non-trivial
  probability levels.
-/

-- Credit: @bigdegenenergy

open Filter MeasureTheory
open scoped ENNReal Topology

namespace OMA.R_mo_485458_R1
open OMA.S_mo_485458

private lemma rigidityProbability_le_one (n d : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    rigidityProbability n d p ≤ 1 := by
  simpa [rigidityProbability] using
    (MeasureTheory.prob_le_one (μ := SimpleGraph.binomialRandom (Fin n) p)
      (s := {G : SimpleGraph (Fin n) | GenericallyUniversallyRigid G d}))

private lemma rigidityProbability_toReal_le_one (n d : ℕ) (p : Set.Icc (0 : ℝ) 1) :
    (rigidityProbability n d p).toReal ≤ 1 := by
  have h := rigidityProbability_le_one n d p
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

private lemma exists_median {n d : ℕ}
    (hc : Continuous (fun p : Set.Icc (0 : ℝ) 1 => (rigidityProbability n d p).toReal))
    (h0 : (rigidityProbability n d ⟨0, by norm_num, by norm_num⟩).toReal = 0)
    (h1 : (rigidityProbability n d ⟨1, by norm_num, by norm_num⟩).toReal = 1) :
    ∃ p : Set.Icc (0 : ℝ) 1,
      (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (rigidityProbability n d p).toReal = 1 / 2 := by
  let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun t =>
    ⟨max 0 (min 1 t), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp : Continuous clamp :=
    Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _
  let g : ℝ → ℝ := fun t => (rigidityProbability n d (clamp t)).toReal
  have hg : Continuous g := hc.comp hclamp
  have hg0 : g 0 = 0 := by
    have : clamp 0 = ⟨0, by norm_num, by norm_num⟩ := by ext; simp [clamp]
    simpa [g, this] using h0
  have hg1 : g 1 = 1 := by
    have : clamp 1 = ⟨1, by norm_num, by norm_num⟩ := by ext; simp [clamp]
    simpa [g, this] using h1
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (g 0) (g 1) := by
    rw [hg0, hg1]; constructor <;> norm_num
  obtain ⟨x, hxIcc, hgx⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg.continuousOn hmem
  have hcx : clamp x = ⟨x, hxIcc⟩ := by
    ext
    simp [clamp, min_eq_right hxIcc.2, max_eq_right hxIcc.1]
  have hfx : (rigidityProbability n d ⟨x, hxIcc⟩).toReal = 1 / 2 := by
    simpa [g, hcx] using hgx
  refine ⟨⟨x, hxIcc⟩, ?_, hfx⟩
  refine ⟨lt_of_le_of_ne hxIcc.1 ?_, lt_of_le_of_ne hxIcc.2 ?_⟩
  · intro hx0
    have : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num, by norm_num⟩ := by
      ext; exact hx0.symm
    rw [this, h0] at hfx
    norm_num at hfx
  · intro hx1
    have : (⟨x, hxIcc⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num, by norm_num⟩ := by
      ext; exact hx1
    rw [this, h1] at hfx
    norm_num at hfx

private lemma tendsto_ennreal_of_toReal {f : ℕ → ℝ≥0∞} {c : ℝ}
    (hle : ∀ n, f n ≤ 1)
    (ht : Tendsto (fun n => (f n).toReal) atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 (ENNReal.ofReal c)) := by
  have hcomp : Tendsto (fun n => ENNReal.ofReal (f n).toReal) atTop (𝓝 (ENNReal.ofReal c)) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto).comp ht
  refine hcomp.congr fun n => ?_
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hle n))

/-- H1: Monotonicity, symmetry, continuity, and boundary values of rigidityProbability. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d →
    (∀ n : ℕ,
      (∀ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, G₁ ≤ G₂ →
        GenericallyUniversallyRigid G₁ d → GenericallyUniversallyRigid G₂ d) ∧
      (∀ (e : Fin n ≃ Fin n) (G : SimpleGraph (Fin n)),
        GenericallyUniversallyRigid G d → GenericallyUniversallyRigid (G.comap e) d)) ∧
    (∀ n : ℕ, 2 ≤ n →
      Continuous (fun p : Set.Icc (0 : ℝ) 1 => (rigidityProbability n d p).toReal) ∧
      Monotone (fun p : Set.Icc (0 : ℝ) 1 => (rigidityProbability n d p).toReal) ∧
      (rigidityProbability n d ⟨0, by norm_num, by norm_num⟩).toReal = 0 ∧
      (rigidityProbability n d ⟨1, by norm_num, by norm_num⟩).toReal = 1)

/-- H2: Friedgut's Sharp Threshold Theorem (1999, Theorem 1.1) for monotone
symmetric graph properties on Fin n. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
  ∀ ε : ℝ, 0 < ε →
  ∀ η : ℝ, 0 < η →
    ∃ K N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ A : Set (SimpleGraph (Fin n)),
        (∀ ⦃G₁ G₂ : SimpleGraph (Fin n)⦄, G₁ ≤ G₂ → G₁ ∈ A → G₂ ∈ A) →
        (∀ (e : Fin n ≃ Fin n) (G : SimpleGraph (Fin n)), G ∈ A → G.comap e ∈ A) →
        ∀ p₁ p₂ : Set.Icc (0 : ℝ) 1,
          0 < (p₁ : ℝ) → (p₂ : ℝ) < 1 →
          (1 + ε) * (p₁ : ℝ) ≤ (p₂ : ℝ) →
          δ ≤ (SimpleGraph.binomialRandom (Fin n) p₁ A).toReal →
          (SimpleGraph.binomialRandom (Fin n) p₂ A).toReal ≤ 1 - δ →
          ∃ q : Set.Icc (0 : ℝ) 1,
            δ ≤ (SimpleGraph.binomialRandom (Fin n) q A).toReal ∧
            (SimpleGraph.binomialRandom (Fin n) q A).toReal ≤ 1 - δ ∧
            ∃ ℱ : Set (Σ k : Fin (K + 1), SimpleGraph (Fin k.val)),
              let B : Set (SimpleGraph (Fin n)) :=
                {G | ∃ h ∈ ℱ, ∃ f : Fin h.1.val ↪ Fin n, ∀ u v, h.2.Adj u v → G.Adj (f u) (f v)}
              (SimpleGraph.binomialRandom (Fin n) q ((A \ B) ∪ (B \ A))).toReal ≤ η

/-- H3: Generic universal rigidity cannot be approximated arbitrarily closely
in G(n, p) by a bounded-vertex local property at a non-trivial probability level. -/
def H3 : Prop :=
  ∀ d : ℕ, 0 < d →
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∃ η : ℝ, 0 < η ∧
        ∀ K : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          ∀ p : Set.Icc (0 : ℝ) 1,
            δ ≤ (rigidityProbability n d p).toReal →
            (rigidityProbability n d p).toReal ≤ 1 - δ →
            ∀ ℱ : Set (Σ k : Fin (K + 1), SimpleGraph (Fin k.val)),
              let A : Set (SimpleGraph (Fin n)) := {G | GenericallyUniversallyRigid G d}
              let B : Set (SimpleGraph (Fin n)) :=
                {G | ∃ h ∈ ℱ, ∃ f : Fin h.1.val ↪ Fin n, ∀ u v, h.2.Adj u v → G.Adj (f u) (f v)}
              η < (SimpleGraph.binomialRandom (Fin n) p ((A \ B) ∪ (B \ A))).toReal

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_485458.main := by
  intro h1 h2 h3 d hd
  obtain ⟨hMS, hReg⟩ := h1 d hd
  have hex : ∀ n : ℕ, ∃ p : Set.Icc (0 : ℝ) 1,
      (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (2 ≤ n → (rigidityProbability n d p).toReal = 1 / 2) := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨hc, _, h0, h1v⟩ := hReg n hn
      obtain ⟨p, hpIoo, hpm⟩ := exists_median hc h0 h1v
      exact ⟨p, hpIoo, fun _ => hpm⟩
    · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, fun h => ?_⟩
      exact absurd h hn
  choose pcSub hpcIoo hpcMid using hex
  refine ⟨fun n => (pcSub n : ℝ), hpcIoo, ?_⟩
  intro ε hε p
  constructor
  · intro hEv
    have htoReal : Tendsto (fun n => (rigidityProbability n d (p n)).toReal) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      set δ : ℝ := min (r / 2) (1 / 4)
      have hδpos : 0 < δ := lt_min (half_pos hr) (by norm_num)
      have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      obtain ⟨η, hηpos, hH3⟩ := h3 d hd δ hδpos hδhalf
      obtain ⟨K, N₀, hH2⟩ := h2 δ hδpos hδhalf ε hε η hηpos
      obtain ⟨N₁, hH3K⟩ := hH3 K
      rw [Filter.eventually_atTop] at hEv
      obtain ⟨N₂, hN₂⟩ := hEv
      refine ⟨max (max 2 N₀) (max N₁ N₂), fun n hn => ?_⟩
      have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hn2' : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
      have hle1 : (rigidityProbability n d (p n)).toReal ≤ 1 :=
        rigidityProbability_toReal_le_one n d (p n)
      have hge : 1 - δ ≤ (rigidityProbability n d (p n)).toReal := by
        by_contra hlt
        push Not at hlt
        have hp2lt1 : (p n : ℝ) < 1 := by
          refine lt_of_le_of_ne (p n).2.2 ?_
          intro hp1
          have hpeq : p n = ⟨1, by norm_num, by norm_num⟩ := Subtype.ext hp1
          have h1v := (hReg n hn2).2.2.2
          rw [hpeq, h1v] at hlt
          linarith
        obtain ⟨hMono, hSym⟩ := hMS n
        have hmid : (rigidityProbability n d (pcSub n)).toReal = 1 / 2 := hpcMid n hn2
        obtain ⟨q, hqlo, hqhi, ℱ, hℱ⟩ := hH2 n hn0 {G | GenericallyUniversallyRigid G d}
          hMono hSym (pcSub n) (p n) (hpcIoo n).1 hp2lt1 (hN₂ n hn2')
          (by rw [show SimpleGraph.binomialRandom (Fin n) (pcSub n)
              {G | GenericallyUniversallyRigid G d} =
              rigidityProbability n d (pcSub n) from rfl, hmid]; linarith)
          (by exact le_of_lt hlt)
        have hcontra := hH3K n hn1 q hqlo hqhi ℱ
        linarith
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    simpa using tendsto_ennreal_of_toReal (fun n => rigidityProbability_le_one n d (p n)) htoReal
  · intro hEv
    have htoReal : Tendsto (fun n => (rigidityProbability n d (p n)).toReal) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      by_cases hε1 : 1 ≤ ε
      · rw [Filter.eventually_atTop] at hEv
        obtain ⟨N₂, hN₂⟩ := hEv
        refine ⟨max 2 N₂, fun n hn => ?_⟩
        have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
        have hn2' : N₂ ≤ n := le_trans (le_max_right _ _) hn
        have hle0 : (p n : ℝ) ≤ 0 := by
          have h1e : 1 - ε ≤ 0 := by linarith
          have hpcpos : 0 < (pcSub n : ℝ) := (hpcIoo n).1
          exact le_trans (hN₂ n hn2') (mul_nonpos_of_nonpos_of_nonneg h1e (le_of_lt hpcpos))
        have hp0 : p n = ⟨0, by norm_num, by norm_num⟩ :=
          Subtype.ext (le_antisymm hle0 (p n).2.1)
        have h0v := (hReg n hn2).2.2.1
        rw [hp0, h0v, dist_self]
        exact hr
      · push Not at hε1
        set δ : ℝ := min (r / 2) (1 / 4)
        have hδpos : 0 < δ := lt_min (half_pos hr) (by norm_num)
        have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hδr : δ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
        set ε' : ℝ := ε / (1 - ε)
        have h1mε : 0 < 1 - ε := by linarith
        have hε'pos : 0 < ε' := div_pos hε h1mε
        obtain ⟨η, hηpos, hH3⟩ := h3 d hd δ hδpos hδhalf
        obtain ⟨K, N₀, hH2⟩ := h2 δ hδpos hδhalf ε' hε'pos η hηpos
        obtain ⟨N₁, hH3K⟩ := hH3 K
        rw [Filter.eventually_atTop] at hEv
        obtain ⟨N₂, hN₂⟩ := hEv
        refine ⟨max (max 2 N₀) (max N₁ N₂), fun n hn => ?_⟩
        have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
        have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
        have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
        have hn2' : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
        have hnonneg : 0 ≤ (rigidityProbability n d (p n)).toReal := ENNReal.toReal_nonneg
        have hleδ : (rigidityProbability n d (p n)).toReal ≤ δ := by
          by_contra hgt
          push Not at hgt
          have hp1pos : 0 < (p n : ℝ) := by
            refine lt_of_le_of_ne (p n).2.1 ?_
            intro hp0
            have hpeq : p n = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext hp0.symm
            have h0v := (hReg n hn2).2.2.1
            rw [hpeq, h0v] at hgt
            linarith
          have hmul : (1 + ε') * (p n : ℝ) ≤ (pcSub n : ℝ) := by
            have h1p : 1 + ε' = 1 / (1 - ε) := by
              dsimp only [ε']
              field_simp [ne_of_gt h1mε]
              ring
            rw [h1p, one_div_mul_eq_div, div_le_iff₀ h1mε]
            linarith [hN₂ n hn2']
          obtain ⟨hMono, hSym⟩ := hMS n
          have hmid : (rigidityProbability n d (pcSub n)).toReal = 1 / 2 := hpcMid n hn2
          obtain ⟨q, hqlo, hqhi, ℱ, hℱ⟩ := hH2 n hn0 {G | GenericallyUniversallyRigid G d}
            hMono hSym (p n) (pcSub n) hp1pos (hpcIoo n).2 hmul
            (le_of_lt hgt)
            (by rw [show SimpleGraph.binomialRandom (Fin n) (pcSub n)
                {G | GenericallyUniversallyRigid G d} =
                rigidityProbability n d (pcSub n) from rfl, hmid]; linarith)
          have hcontra := hH3K n hn1 q hqlo hqhi ℱ
          linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
        exact lt_of_le_of_lt hleδ hδr
    simpa using tendsto_ennreal_of_toReal (fun n => rigidityProbability_le_one n d (p n)) htoReal

end OMA.R_mo_485458_R1
