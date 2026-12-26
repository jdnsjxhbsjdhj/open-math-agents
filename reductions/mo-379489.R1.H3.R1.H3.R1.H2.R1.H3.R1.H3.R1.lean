import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduction of the non-sticky leaf mo-379489.R1.H3.R1.H3.R1.H2.R1.H3.R1.H3 to a normal form.

- H1 (finite combinatorics): a family that is not multi-scale sticky contains a large subfamily
  that is power-sparse in every tube of ONE fixed coarse scale, and that is uniform (the number
  of members in a parameter ball is constant up to a small power) at all scales `δ ^ (j / M)`.
- H2 (analytic core): the exponent gain for uniform families that are power-sparse at one
  scale `δ ^ s`. The number `M` of uniform scales is selected by the prover of H2.

The negation of stickiness over all large subfamilies is replaced by a positive condition at one
scale, which passes to subfamilies.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal

/-- Extraction of a uniform subfamily that is power-sparse at one scale. -/
def H1 : Prop :=
  let tube : ℝ → Direction 3 × Space 3 → Set (Space 3) := fun r p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let Sticky : ℕ → ℝ → ℝ → Finset (Direction 3 × Space 3) → Prop := fun m σ δ T =>
    ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m,
      let ρ := δ ^ ((k : ℝ) / (m : ℝ))
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q, tube δ p ⊆ tube ρ q
  let Sparse : ℝ → ℝ → ℝ → Finset (Direction 3 × Space 3) → Prop := fun s σ δ T =>
    ∀ q, ({p | p ∈ T ∧ tube δ p ⊆ tube (δ ^ s) q}.ncard : ℝ) ≤ δ ^ σ * (δ ^ s) ^ 2 * (T.card : ℝ)
  let Uniform : ℕ → ℝ → ℝ → Finset (Direction 3 × Space 3) → Prop := fun M η δ T =>
    ∀ j ∈ Finset.Ioo 0 M, ∃ N : ℝ, 0 < N ∧ ∀ p ∈ T,
      N ≤ ({q | q ∈ T ∧ dist q p ≤ δ ^ ((j : ℝ) / (M : ℝ))}.ncard : ℝ) ∧
      ({q | q ∈ T ∧ dist q p ≤ δ ^ ((j : ℝ) / (M : ℝ))}.ncard : ℝ) ≤ δ ^ (-η) * N
  ∀ (m : ℕ) (M : ℕ → ℕ) (σ κ : ℝ), 2 ≤ m → 0 < σ → 0 < κ → ∃ δ₀ : ℝ, 0 < δ₀ ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ T : Finset (Direction 3 × Space 3),
      T.Nonempty → (T.card : ℝ) ≤ δ ^ (-3 : ℝ) → ¬ Sticky m σ δ T →
      ∃ k ∈ Finset.Ioo 0 m, ∃ T₁ ⊆ T, T₁.Nonempty ∧ δ ^ κ * (T.card : ℝ) ≤ (T₁.card : ℝ) ∧
        Sparse ((k : ℝ) / (m : ℝ)) (σ - κ) δ T₁ ∧ Uniform (M k) κ δ T₁

/-- Exponent gain for uniform families that are power-sparse at one scale (Wang-Zahl 2025). -/
def H2 : Prop :=
  let X := Direction 3 × Space 3
  let tube : ℝ → X → Set (Space 3) := fun r p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let NormCWA : ℝ → ℝ → Finset X → Set (Space 3) → Prop := fun δ η T V =>
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q →
      δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆
        (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (∀ ε' > ε, ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, NormCWA δ η T V → ENNReal.ofReal (C * δ ^ ε') ≤ volume V) →
    ∀ s σ : ℝ, 0 < s → s < 1 → 0 < σ → ∃ M : ℕ, ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧
      ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ T V, NormCWA δ η T V →
          (∀ q, ({p | p ∈ T ∧ tube δ p ⊆ tube (δ ^ s) q}.ncard : ℝ) ≤
            δ ^ σ * (δ ^ s) ^ 2 * (T.card : ℝ)) →
          (∀ j ∈ Finset.Ioo 0 M, ∃ N : ℝ, 0 < N ∧ ∀ p ∈ T,
            N ≤ ({q | q ∈ T ∧ dist q p ≤ δ ^ ((j : ℝ) / (M : ℝ))}.ncard : ℝ) ∧
            ({q | q ∈ T ∧ dist q p ≤ δ ^ ((j : ℝ) / (M : ℝ))}.ncard : ℝ) ≤ δ ^ (-η) * N) →
          ENNReal.ofReal (C * δ ^ ε'') ≤ volume V

theorem low (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ k ∈ s, 0 < f k) :
    ∃ a : ℝ, 0 < a ∧ ∀ k ∈ s, a ≤ f k := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert b s hb ih =>
    obtain ⟨a, ha, h⟩ := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    refine ⟨min a (f b), lt_min ha (hf b (Finset.mem_insert_self _ _)), ?_⟩
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h k hk)

theorem main : H1 → H2 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 ε hε hle habove m hm σ hσ
  have hkey := fun k : ℕ => fun hk : k ∈ Finset.Ioo 0 m =>
    h2 ε hε hle habove ((k : ℝ) / (m : ℝ)) (σ / 2)
      (by
        have h := Finset.mem_Ioo.1 hk
        have h0 : (0 : ℝ) < k := by exact_mod_cast h.1
        have h3 : (0 : ℝ) < m := by exact_mod_cast (h.1.trans h.2)
        positivity)
      (by
        have h := Finset.mem_Ioo.1 hk
        have h3 : (0 : ℝ) < m := by exact_mod_cast (h.1.trans h.2)
        rw [div_lt_one h3]
        exact_mod_cast h.2)
      (by linarith)
  choose! M e he0 heε η hη d hd C hC hcore using hkey
  obtain ⟨g, hg, hgk⟩ := low (Finset.Ioo 0 m) (fun k => ε - e k)
    (fun k hk => by linarith [heε k hk])
  obtain ⟨η₀, hη₀, hηk⟩ := low (Finset.Ioo 0 m) η hη
  obtain ⟨d₀, hd₀, hdk⟩ := low (Finset.Ioo 0 m) d hd
  obtain ⟨C₀, hC₀, hCk⟩ := low (Finset.Ioo 0 m) C hC
  obtain ⟨κ, hκ, hκ1, hκ2, hκ3⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ σ / 2 ∧ 2 * κ ≤ η₀ ∧ κ ≤ 1 :=
    ⟨min (min (σ / 2) (η₀ / 2)) 1, by positivity,
      (min_le_left _ _).trans (min_le_left _ _),
      by linarith [(min_le_left (min (σ / 2) (η₀ / 2)) 1).trans (min_le_right _ _)],
      min_le_right _ _⟩
  obtain ⟨d₁, hd₁, hext⟩ := h1 m M σ κ hm hσ hκ
  refine ⟨max (ε - g) (ε / 2), lt_max_of_lt_right (by linarith),
    max_lt (by linarith) (by linarith), κ, hκ, min (min d₀ d₁) 1, by positivity, C₀, hC₀, ?_⟩
  intro δ hδ hδle T V hT hns
  have hδ0 : δ ≤ d₀ := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ1 : δ ≤ d₁ := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ2 : δ ≤ 1 := hδle.trans (min_le_right _ _)
  obtain ⟨hV, hne, hbd, hsep, hcard, hwolff, hshade⟩ := hT
  have mono : ∀ {a b : ℝ}, b ≤ a → δ ^ a ≤ δ ^ b := fun h =>
    Real.rpow_le_rpow_of_exponent_ge hδ hδ2 h
  have hcard3 : (T.card : ℝ) ≤ δ ^ (-3 : ℝ) := by
    refine hcard.trans ?_
    have : δ ^ (-κ) / δ ^ 2 = δ ^ (-κ - 2) := by
      rw [Real.rpow_sub hδ]; norm_num
    rw [this]
    exact mono (by linarith)
  obtain ⟨k, hk, T₁, hsub, hne₁, hbig, hsp, huni⟩ := hext δ hδ hδ1 T hne hcard3 hns
  have hη2 : 2 * κ ≤ η k := hκ2.trans (hηk k hk)
  have hTT : (T.card : ℝ) ≤ δ ^ (-κ) * (T₁.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hbig (Real.rpow_nonneg hδ.le (-κ))
    rwa [← mul_assoc, ← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, one_mul] at h
  have hmain := hcore k hk δ hδ (hδ0.trans (hdk k hk)) T₁ V
    ⟨hV, hne₁, fun p hp => hbd p (hsub hp),
      fun p hp q hq => hsep p (hsub hp) q (hsub hq),
      (by
        have h3 : (T₁.card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card hsub
        refine h3.trans (hcard.trans ?_)
        exact div_le_div_of_nonneg_right (mono (by linarith)) (sq_nonneg δ)),
      (by
        intro U x₀ a₀ a₁ a₂ h₀ h₁ h₂ T' hT' hin
        refine (hwolff U x₀ a₀ a₁ a₂ h₀ h₁ h₂ T' (hT'.trans hsub) hin).trans ?_
        have hp : 0 ≤ δ ^ (-κ) * (a₀ * a₁ * a₂) := by
          have := Real.rpow_nonneg hδ.le (-κ); positivity
        refine (mul_le_mul_of_nonneg_left hTT hp).trans ?_
        have hq : δ ^ (-κ) * δ ^ (-κ) ≤ δ ^ (-(η k)) := by
          rw [← Real.rpow_add hδ]; exact mono (by linarith)
        have hr : 0 ≤ (a₀ * a₁ * a₂) * (T₁.card : ℝ) := by positivity
        calc δ ^ (-κ) * (a₀ * a₁ * a₂) * (δ ^ (-κ) * (T₁.card : ℝ))
            = (δ ^ (-κ) * δ ^ (-κ)) * ((a₀ * a₁ * a₂) * (T₁.card : ℝ)) := by ring
          _ ≤ δ ^ (-(η k)) * ((a₀ * a₁ * a₂) * (T₁.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hq hr
          _ = _ := by ring),
      (by
        intro p hp
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hshade p (hsub hp))
        exact mul_le_mul_of_nonneg_right (mono (by linarith)) (sq_nonneg δ))⟩
    (by
      intro q
      refine (hsp q).trans ?_
      have : δ ^ (σ - κ) ≤ δ ^ (σ / 2) := mono (by linarith)
      gcongr)
    (by
      intro j hj
      obtain ⟨N, hN, h⟩ := huni j hj
      refine ⟨N, hN, fun p hp => ⟨(h p hp).1, (h p hp).2.trans ?_⟩⟩
      exact mul_le_mul_of_nonneg_right (mono (by linarith)) hN.le)
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmain
  have h5 : δ ^ (max (ε - g) (ε / 2)) ≤ δ ^ (e k) :=
    mono (le_trans (by linarith [hgk k hk]) (le_max_left _ _))
  exact mul_le_mul (hCk k hk) h5 (Real.rpow_nonneg hδ.le _) (hC k hk).le

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
