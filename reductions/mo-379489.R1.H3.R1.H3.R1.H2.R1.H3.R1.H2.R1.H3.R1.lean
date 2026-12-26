import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Reduction of mo-379489.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2.R1.H3 (plany multi-scale
sticky self-improvement on (0, 1]) to:
- H1: non-plany normalized Convex Wolff volume lower bound for any angle exponent
  alpha in (0, eps / 4) (used to handle the sticky subfamily T0 when T0 itself is
  non-plany);
- H2: two-scale sticky upgrade from alpha-planiness (alpha = 1 / N0) at scale delta
  to strict planiness (angle <= rho ^ (1 - eta)) at scale rho = delta ^ (1 / N0);
- H3: strictly plany 100%-multi-scale sticky self-improvement on (0, 1]
  (Wang-Zahl 2022 core).

Given a multi-scale sticky family T, we extract the 100%-sticky subfamily T0 of
cardinality at least |T| / 2, verify that T0 satisfies normalized Convex Wolff at
exponent 2 * eta, and partition V into the plany and non-plany subsets for T0 at
angle delta ^ (1 / N0). The non-plany branch closes by H1 and the plany branch
closes by H2 applied to H3.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1

open OMA.S_mo_379489 OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

/-- Non-plany normalized Convex Wolff volume self-improvement on (0, 1] at any
angle exponent alpha in (0, eps / 4). -/
def H1 : Prop :=
  open Classical in
  let P := Direction 3 × Space 3
  let tb (r : ℝ) (p : P) := {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let NC (δ η : ℝ) (T : Finset P) (V : Set (Space 3)) :=
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tb δ p ∩ V))
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ α : ℝ, 0 < α → α < ε / 4 →
    ∃ ε'' > 0, ε'' < ε ∧ ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ T V, NC δ η T V →
      ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
        ∫⁻ x in V \ {x ∈ V | ∃ n : Direction 3, (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card},
          ∑ p ∈ T, (tb δ p).indicator (1 : Space 3 → ℝ≥0∞) x →
      ENNReal.ofReal (C * δ ^ ε'') ≤ volume V

/-- Two-scale sticky upgrade from alpha-planiness (alpha = 1 / N0) to strict
planiness at scale rho = delta ^ (1 / N0). -/
def H2 : Prop :=
  open Classical in
  let S := Space 3; let D := Direction 3; let P := D × S; let e := ENNReal.ofReal
  let tb (r : ℝ) (p : P) := {x : S | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : S)) ≤ r}
  let NC (δ η : ℝ) (T : Finset P) (V : Set S) := MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : S) (q.1 : S) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧ (∀ (U : S ≃ₗᵢ[ℝ] S) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
    (∀ p ∈ T, e (δ ^ η * δ ^ 2) ≤ volume (tb δ p ∩ V))
  let FS (m : ℕ) (σ δ : ℝ) (T : Finset P) := ∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset P,
    (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧ ∀ p ∈ T, ∃ q ∈ Q, tb δ p ⊆ tb (δ ^ ((k : ℝ) / m)) q
  let SP (δ η : ℝ) (T : Finset P) (V : Set S) := ∃ n : S → D, Measurable n ∧
    e ((T.card : ℝ) * (δ ^ η * δ ^ 2)) ≤ ∫⁻ x in V, ∑ p ∈ T,
      if |⟪(p.1 : S), (n x : S)⟫| ≤ δ ^ (1 - η) then (tb δ p).indicator 1 x else 0
  ∀ ε > 0, ε ≤ 1 → (∀ ε' > ε, ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ δ > 0, δ ≤ δ₀ → ∀ T V,
    NC δ η T V → (∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ T₀.card ∧ FS m σ δ T₀) → e (C * δ ^ ε') ≤ volume V) →
    (∃ ε₂ > 0, ε₂ < ε ∧ ∃ m₂ ≥ 2, ∃ σ₂ > 0, ∃ η₂ > 0, ∃ δ₂ > 0, ∃ C₂ > 0, ∀ ρ > 0, ρ ≤ δ₂ →
      ∀ Q W, NC ρ η₂ Q W → FS m₂ σ₂ ρ Q → SP ρ η₂ Q W → e (C₂ * ρ ^ ε₂) ≤ volume W) →
    ∀ (N₀ : ℕ), 5 ≤ N₀ → (1 : ℝ) / N₀ < ε / 4 → ∃ ε'' > 0, ε'' < ε ∧ ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0,
      ∀ δ > 0, δ ≤ δ₀ → ∀ T V, NC δ η T V → FS m σ δ T → e ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
        ∫⁻ x in {x ∈ V | ∃ n : D, (T.filter fun p => x ∈ tb δ p).card ≤
          8 * (T.filter fun p => x ∈ tb δ p ∧ |⟪(p.1 : S), (n : S)⟫| ≤ δ ^ ((1 : ℝ) / N₀)).card},
          ∑ p ∈ T, (tb δ p).indicator 1 x → e (C * δ ^ ε'') ≤ volume V

/-- Strictly plany 100%-multi-scale sticky self-improvement on (0, 1]
(Wang-Zahl 2022 core). -/
def H3 : Prop :=
  open Classical in
  let P := Direction 3 × Space 3
  let tb (r : ℝ) (p : P) := {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let NC (δ η : ℝ) (T : Finset P) (V : Set (Space 3)) :=
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tb δ p ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * T.card) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tb δ p ∩ V))
  let FS (m : ℕ) (σ δ : ℝ) (T : Finset P) := ∀ k ∈ Finset.Ioo 0 m, ∃ Q : Finset P,
    (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧ ∀ p ∈ T, ∃ q ∈ Q, tb δ p ⊆ tb (δ ^ ((k : ℝ) / m)) q
  let SP (δ η : ℝ) (T : Finset P) (V : Set (Space 3)) := ∃ n : Space 3 → Direction 3, Measurable n ∧
    ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2)) ≤ ∫⁻ x in V, ∑ p ∈ T,
      if |⟪(p.1 : Space 3), (n x : Space 3)⟫| ≤ δ ^ (1 - η) then (tb δ p).indicator (1 : Space 3 → ℝ≥0∞) x else 0
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (∀ ε' > ε, ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ T V,
      NC δ η T V → (∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ T₀.card ∧ FS m σ δ T₀) → ENNReal.ofReal (C * δ ^ ε') ≤ volume V) →
    ∃ ε'' > 0, ε'' < ε ∧ ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, NC δ η T V → FS m σ δ T → SP δ η T V → ENNReal.ofReal (C * δ ^ ε'') ≤ volume V

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 ε hεpos hεle1 habove
  classical
  let N₀ : ℕ := Nat.ceil (8 / ε)
  have h8ε : (8 : ℝ) ≤ 8 / ε := by
    rw [le_div_iff₀ hεpos]
    linarith
  have hN₀_ge8 : (8 : ℝ) ≤ (N₀ : ℝ) := h8ε.trans (Nat.le_ceil _)
  have hN₀_ge5 : 5 ≤ N₀ := by
    have h5 : (5 : ℝ) ≤ (N₀ : ℝ) := by linarith
    exact_mod_cast h5
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by linarith
  let α : ℝ := (1 : ℝ) / (N₀ : ℝ)
  have hαpos : 0 < α := one_div_pos.mpr hN₀_pos
  have hαlt : α < ε / 4 := by
    have h8le : 8 / ε ≤ (N₀ : ℝ) := Nat.le_ceil _
    have hle8 : α ≤ ε / 8 := by
      dsimp [α]
      rw [div_le_div_iff₀ hN₀_pos (by norm_num : (0 : ℝ) < 8)]
      have hmul := mul_le_mul_of_nonneg_right h8le hεpos.le
      have hcancel : 8 / ε * ε = 8 := div_mul_cancel₀ 8 hεpos.ne'
      linarith
    linarith
  have hstrict := h3 ε hεpos hεle1 habove
  obtain ⟨ε₂, hε₂pos, hε₂lt, m, hm, σ, hσ, η₂, hη₂, δ₂, hδ₂, C₂, hC₂, hplany⟩ :=
    h2 ε hεpos hεle1 habove hstrict N₀ hN₀_ge5 hαlt
  obtain ⟨ε₁, hε₁pos, hε₁lt, η₁, hη₁, δ₁, hδ₁, C₁, hC₁, hnonplany⟩ :=
    h1 ε hεpos hεle1 α hαpos hαlt
  let εf : ℝ := max ε₁ ε₂
  have hεfpos : 0 < εf := lt_of_lt_of_le hε₁pos (le_max_left _ _)
  have hεflt : εf < ε := max_lt hε₁lt hε₂lt
  let η : ℝ := min (η₁ / 2) (η₂ / 2)
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have h2η_le1 : 2 * η ≤ η₁ := by
    have h := min_le_left (η₁ / 2) (η₂ / 2)
    dsimp [η]; linarith
  have h2η_le2 : 2 * η ≤ η₂ := by
    have h := min_le_right (η₁ / 2) (η₂ / 2)
    dsimp [η]; linarith
  let δcap : ℝ := (1 / 2 : ℝ) ^ (1 / η)
  have hδcap : 0 < δcap := Real.rpow_pos_of_pos (by norm_num) _
  let δ₀ : ℝ := min (min δ₁ δ₂) (min δcap 1)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) (lt_min hδcap one_pos)
  let C : ℝ := min C₁ C₂
  have hC : 0 < C := lt_min hC₁ hC₂
  refine ⟨α, hαpos, hαlt, εf, hεfpos, hεflt, m, hm, σ, hσ, η, hη, δ₀, hδ₀, C, hC, ?_⟩
  intro δ hδpos hδle T V hcwa hst _hpl_T
  have hδle₁ : δ ≤ δ₁ := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδle₂ : δ ≤ δ₂ := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδle_cap : δ ≤ δcap := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδle1 : δ ≤ 1 := (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  rcases hcwa with ⟨hVmeas, hTne, hTbd, hTsep, hTcard, hTwolff, hTshade⟩
  rcases hst with ⟨T₀, hT₀sub, hT₀card, hT₀st⟩
  have hT₀ne : T₀.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero] at hT₀card
    have hpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hTne.card_pos
    linarith
  have h2_le_pow : (2 : ℝ) ≤ δ ^ (-η) := by
    have hpow : δ ^ η ≤ (1 / 2 : ℝ) := by
      calc δ ^ η
          ≤ δcap ^ η := Real.rpow_le_rpow hδpos.le hδle_cap hη.le
        _ = ((1 / 2 : ℝ) ^ (1 / η)) ^ η := rfl
        _ = (1 / 2 : ℝ) ^ ((1 / η) * η) := (Real.rpow_mul (by norm_num) _ _).symm
        _ = (1 / 2 : ℝ) ^ (1 : ℝ) := by congr 1; field_simp [hη.ne']
        _ = 1 / 2 := Real.rpow_one _
    rw [Real.rpow_neg hδpos.le]
    have hpos : 0 < δ ^ η := Real.rpow_pos_of_pos hδpos η
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 2) hpos]
    simpa [one_div] using hpow
  let tube : Direction 3 × Space 3 → Set (Space 3) := fun p =>
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let f₀ : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ T₀, (tube p).indicator (1 : Space 3 → ℝ≥0∞) x
  let Vp₀ : Set (Space 3) := {x ∈ V | ∃ n : Direction 3,
    (T₀.filter fun p => x ∈ tube p).card ≤
      8 * (T₀.filter fun p => x ∈ tube p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card}
  have hVp₀_meas : MeasurableSet Vp₀ := measurableSet_planySet δ (δ ^ α) T₀ V hVmeas
  have hVp₀_sub : Vp₀ ⊆ V := fun _ hx => hx.1
  have htotal : ENNReal.ofReal ((T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2)) ≤ ∫⁻ x in V, f₀ x := by
    have hsum : ∫⁻ x in V, f₀ x = ∑ p ∈ T₀, volume (tube p ∩ V) := by
      dsimp [f₀]
      rw [lintegral_finsetSum T₀ (f := fun p x => (tube p).indicator (1 : Space 3 → ℝ≥0∞) x)
        (fun p _ => measurable_const.indicator (measurableSet_tube δ p))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [lintegral_indicator_one (measurableSet_tube δ p),
        Measure.restrict_apply (measurableSet_tube δ p)]
    rw [hsum]
    have hcard_mul : ENNReal.ofReal ((T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2)) =
        ∑ _p ∈ T₀, ENNReal.ofReal (δ ^ (2 * η) * δ ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    rw [hcard_mul]
    have hpow : δ ^ (2 * η) ≤ δ ^ η :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
    refine Finset.sum_le_sum fun p hp => ?_
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg δ))).trans
      (hTshade p (hT₀sub hp))
  have hsplit : ∫⁻ x in V, f₀ x = (∫⁻ x in Vp₀, f₀ x) + (∫⁻ x in V \ Vp₀, f₀ x) := by
    calc ∫⁻ x in V, f₀ x
        = ∫⁻ x in Vp₀ ∪ (V \ Vp₀), f₀ x := by rw [Set.union_sdiff_cancel hVp₀_sub]
      _ = (∫⁻ x in Vp₀, f₀ x) + (∫⁻ x in V \ Vp₀, f₀ x) :=
          lintegral_union (hVmeas.diff hVp₀_meas) disjoint_sdiff_self_right
  have hhalf_or : ENNReal.ofReal ((T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) / 2) ≤ (∫⁻ x in Vp₀, f₀ x) ∨
      ENNReal.ofReal ((T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) / 2) ≤ (∫⁻ x in V \ Vp₀, f₀ x) := by
    by_contra hboth
    push Not at hboth
    have hadd : (∫⁻ x in Vp₀, f₀ x) + (∫⁻ x in V \ Vp₀, f₀ x) <
        ENNReal.ofReal ((T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) / 2) +
        ENNReal.ofReal ((T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) / 2) :=
      ENNReal.add_lt_add hboth.1 hboth.2
    rw [← hsplit, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hadd
    have hring : (T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) / 2 +
        (T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) / 2 =
        (T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) := by ring
    rw [hring] at hadd
    exact not_lt_of_ge htotal hadd
  have hT₀bd : ∀ p ∈ T₀, ‖p.2‖ ≤ 2 := fun p hp => hTbd p (hT₀sub hp)
  have hT₀sep : ∀ p ∈ T₀, ∀ q ∈ T₀, p ≠ q →
      δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2 :=
    fun p hp q hq hne => hTsep p (hT₀sub hp) q (hT₀sub hq) hne
  have hT₀card_le : (T₀.card : ℝ) ≤ (T.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hT₀sub
  have h2η_prod : (2 : ℝ) * δ ^ (-η) ≤ δ ^ (-(2 * η)) := by
    have hsplit_neg : δ ^ (-(2 * η)) = δ ^ (-η) * δ ^ (-η) := by
      rw [← Real.rpow_add hδpos]; congr 1; ring
    rw [hsplit_neg]
    exact mul_le_mul_of_nonneg_right h2_le_pow (Real.rpow_nonneg hδpos.le _)
  have hT₀wolff_2η : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c,
      0 < a → 0 < b → 0 < c → ∀ T' ⊆ T₀, (∀ p ∈ T', tube p ⊆
        (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
        (T'.card : ℝ) ≤ δ ^ (-(2 * η)) * (a * b * c) * (T₀.card : ℝ) := by
    intro U x₀ a b c ha hb hc T' hT'sub hT'in
    have h1' := hTwolff U x₀ a b c ha hb hc T' (hT'sub.trans hT₀sub) hT'in
    have hTle : (T.card : ℝ) ≤ 2 * (T₀.card : ℝ) := by linarith
    have hnn1 : 0 ≤ δ ^ (-η) * (a * b * c) := by positivity
    have hnn2 : 0 ≤ (a * b * c) * (T₀.card : ℝ) := by positivity
    calc (T'.card : ℝ)
        ≤ δ ^ (-η) * (a * b * c) * (T.card : ℝ) := h1'
      _ ≤ δ ^ (-η) * (a * b * c) * (2 * (T₀.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hTle hnn1
      _ = (2 * δ ^ (-η)) * ((a * b * c) * (T₀.card : ℝ)) := by ring
      _ ≤ δ ^ (-(2 * η)) * ((a * b * c) * (T₀.card : ℝ)) :=
          mul_le_mul_of_nonneg_right h2η_prod hnn2
      _ = δ ^ (-(2 * η)) * (a * b * c) * (T₀.card : ℝ) := by ring
  rcases hhalf_or with hpl | hnpl
  · have hneg : δ ^ (-(2 * η)) ≤ δ ^ (-η₂) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
    have hneg1 : δ ^ (-η) ≤ δ ^ (-η₂) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
    have hpos : δ ^ η₂ ≤ δ ^ (2 * η) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 h2η_le2
    have hpos1 : δ ^ η₂ ≤ δ ^ η :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
    have hcard₂ : (T₀.card : ℝ) ≤ δ ^ (-η₂) / δ ^ 2 :=
      hT₀card_le.trans (hTcard.trans (div_le_div_of_nonneg_right hneg1 (sq_nonneg δ)))
    have hwolff₂ : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c,
        0 < a → 0 < b → 0 < c → ∀ T' ⊆ T₀, (∀ p ∈ T', tube p ⊆
          (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
          (T'.card : ℝ) ≤ δ ^ (-η₂) * (a * b * c) * (T₀.card : ℝ) := by
      intro U x₀ a b c ha hb hc T' hT'sub hT'in
      refine (hT₀wolff_2η U x₀ a b c ha hb hc T' hT'sub hT'in).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hneg (by positivity)) (Nat.cast_nonneg _)
    have hshade₂ : ∀ p ∈ T₀, ENNReal.ofReal (δ ^ η₂ * δ ^ 2) ≤ volume (tube p ∩ V) := by
      intro p hp
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpos1 (sq_nonneg δ))).trans
        (hTshade p (hT₀sub hp))
    have hpl₂ : ENNReal.ofReal ((T₀.card : ℝ) * (δ ^ η₂ * δ ^ 2) / 2) ≤ ∫⁻ x in Vp₀, f₀ x := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpl
      have hmul : (T₀.card : ℝ) * (δ ^ η₂ * δ ^ 2) ≤ (T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpos (sq_nonneg δ))
          (Nat.cast_nonneg _)
      linarith
    have hvol : ENNReal.ofReal (C₂ * δ ^ ε₂) ≤ volume V :=
      hplany δ hδpos hδle₂ T₀ V ⟨hVmeas, hT₀ne, hT₀bd, hT₀sep, hcard₂, hwolff₂, hshade₂⟩
        hT₀st hpl₂
    have hpow : δ ^ εf ≤ δ ^ ε₂ :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (le_max_right _ _)
    have hmul : C * δ ^ εf ≤ C₂ * δ ^ ε₂ :=
      mul_le_mul (min_le_right _ _) hpow (Real.rpow_nonneg hδpos.le _) hC₂.le
    exact (ENNReal.ofReal_le_ofReal hmul).trans hvol
  · have hneg : δ ^ (-(2 * η)) ≤ δ ^ (-η₁) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
    have hneg1 : δ ^ (-η) ≤ δ ^ (-η₁) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
    have hpos : δ ^ η₁ ≤ δ ^ (2 * η) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 h2η_le1
    have hpos1 : δ ^ η₁ ≤ δ ^ η :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
    have hcard₁ : (T₀.card : ℝ) ≤ δ ^ (-η₁) / δ ^ 2 :=
      hT₀card_le.trans (hTcard.trans (div_le_div_of_nonneg_right hneg1 (sq_nonneg δ)))
    have hwolff₁ : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c,
        0 < a → 0 < b → 0 < c → ∀ T' ⊆ T₀, (∀ p ∈ T', tube p ⊆
          (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
          (T'.card : ℝ) ≤ δ ^ (-η₁) * (a * b * c) * (T₀.card : ℝ) := by
      intro U x₀ a b c ha hb hc T' hT'sub hT'in
      refine (hT₀wolff_2η U x₀ a b c ha hb hc T' hT'sub hT'in).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hneg (by positivity)) (Nat.cast_nonneg _)
    have hshade₁ : ∀ p ∈ T₀, ENNReal.ofReal (δ ^ η₁ * δ ^ 2) ≤ volume (tube p ∩ V) := by
      intro p hp
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpos1 (sq_nonneg δ))).trans
        (hTshade p (hT₀sub hp))
    have hnpl₁ : ENNReal.ofReal ((T₀.card : ℝ) * (δ ^ η₁ * δ ^ 2) / 2) ≤
        ∫⁻ x in V \ Vp₀, f₀ x := by
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hnpl
      have hmul : (T₀.card : ℝ) * (δ ^ η₁ * δ ^ 2) ≤ (T₀.card : ℝ) * (δ ^ (2 * η) * δ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpos (sq_nonneg δ))
          (Nat.cast_nonneg _)
      linarith
    have hvol : ENNReal.ofReal (C₁ * δ ^ ε₁) ≤ volume V :=
      hnonplany δ hδpos hδle₁ T₀ V ⟨hVmeas, hT₀ne, hT₀bd, hT₀sep, hcard₁, hwolff₁, hshade₁⟩ hnpl₁
    have hpow : δ ^ εf ≤ δ ^ ε₁ :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (le_max_left _ _)
    have hmul : C * δ ^ εf ≤ C₁ * δ ^ ε₁ :=
      mul_le_mul (min_le_left _ _) hpow (Real.rpow_nonneg hδpos.le _) hC₁.le
    exact (ENNReal.ofReal_le_ofReal hmul).trans hvol

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
