import OMAReductions.R_mo_379489_R1_H3_R1
import Mathlib

/-!
# Reduction of mo-379489.R1.H3.R1.H3 to the Wang-Zahl Convex Wolff Axiom volume estimate

We split the bounded 3D direction-separated shaded Kakeya `δ`-tube volume estimate
(`mo-379489.R1.H3.R1.H3`) into:
- `H1`: every `δ`-separated family of unit `δ`-tubes in `ℝ³` satisfies the rectangular prism
  Convex Wolff Axiom (`|Ω_R| ≤ 4096 * vol(R) / δ²` for every isometric `a₀ × a₁ × a₂` prism `R`);
- `H2`: the Wang-Zahl (2025, Theorem 1.2) 3D shaded `δ`-tube volume estimate under the
  rectangular prism Convex Wolff Axiom.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1

open OMA.S_mo_379489 OMA.R_mo_379489_R1 OMA.R_mo_379489_R1_H3_R1 MeasureTheory Set Metric
open scoped ENNReal

/-- Direction-separated `δ`-tubes in `ℝ³` satisfy the rectangular prism Convex Wolff Axiom
with explicit constant `4096`. -/
def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ ≤ 1 / 2 →
    ∀ (Ω : Finset (Direction 3)) (c : Direction 3 → Space 3),
      (∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, ω₁ ≠ ω₂ → δ ≤ dist (ω₁ : Space 3) (ω₂ : Space 3)) →
      ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ (Ω_R : Finset (Direction 3)), Ω_R ⊆ Ω →
          (∀ ω ∈ Ω_R,
            {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ} ⊆
            (fun z : Space 3 => U z + x₀) ''
              {z : Space 3 | z 0 ∈ Set.Icc 0 a₀ ∧ z 1 ∈ Set.Icc 0 a₁ ∧ z 2 ∈ Set.Icc 0 a₂}) →
          (Ω_R.card : ℝ) ≤ 4096 * (a₀ * a₁ * a₂) / δ ^ 2

/-- Three-dimensional shaded `δ`-tube volume estimate under the rectangular prism
Convex Wolff Axiom (Wang-Zahl 2025, Theorem 1.2). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          MeasurableSet V →
          T.Nonempty →
          (∀ p ∈ T, ‖p.2‖ ≤ 2) →
          (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
            0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
              (∀ p ∈ T',
                {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
                (fun z : Space 3 => U z + x₀) ''
                  {z : Space 3 | z 0 ∈ Set.Icc 0 a₀ ∧ z 1 ∈ Set.Icc 0 a₁ ∧ z 2 ∈ Set.Icc 0 a₂}) →
              (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) →
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
            volume ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V)) →
          ENNReal.ofReal (C * δ ^ ε) ≤ volume V

theorem main : H1 → H2 → OMA.R_mo_379489_R1_H3_R1.H3 := by
  intro h1 h2 ε hε
  obtain ⟨η, hη, δ₀, hδ₀, C, hC, hWZ⟩ := h2 ε hε
  let η' : ℝ := η / 2
  have hη' : 0 < η' := by dsimp [η']; linarith
  let δ₁ : ℝ := min δ₀ (min (1 / 2 : ℝ) ((1 / 4096 : ℝ) ^ (2 / η)))
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]
    refine lt_min hδ₀ (lt_min (by norm_num) ?_)
    exact Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨η', hη', δ₁, hδ₁, C, hC, ?_⟩
  intro δ hδpos hδle Ω c V hVmeas hcbound hsep hcard htube
  classical
  have hδ_δ₀ : δ ≤ δ₀ := hδle.trans (min_le_left _ _)
  have hδ_half : δ ≤ 1 / 2 := (hδle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hδ_4096 : δ ≤ (1 / 4096 : ℝ) ^ (2 / η) :=
    (hδle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hδ_le1 : δ ≤ 1 := hδ_half.trans (by norm_num)
  let T : Finset (Direction 3 × Space 3) := Ω.image (fun ω => (ω, c ω))
  have hT_card : T.card = Ω.card := by
    refine Finset.card_image_of_injective Ω ?_
    intro ω₁ ω₂ h
    exact (Prod.mk.inj h).1
  have hΩ_ne : Ω.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero] at hcard
    have hpos : 0 < δ ^ η' := Real.rpow_pos_of_pos hδpos η'
    linarith
  have hT_ne : T.Nonempty := hΩ_ne.image _
  have hT_bound : ∀ p ∈ T, ‖p.2‖ ≤ 2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨ω, hω, rfl⟩
    exact hcbound ω hω
  have hδ_pow_le : δ ^ η' ≤ 1 / 4096 := by
    calc δ ^ η'
        ≤ ((1 / 4096 : ℝ) ^ (2 / η)) ^ η' := Real.rpow_le_rpow hδpos.le hδ_4096 hη'.le
      _ = (1 / 4096 : ℝ) ^ ((2 / η) * η') := (Real.rpow_mul (by norm_num) _ _).symm
      _ = (1 / 4096 : ℝ) ^ (1 : ℝ) := by
          congr 1; dsimp [η']; field_simp [hη.ne']
      _ = 1 / 4096 := Real.rpow_one _
  have hT_wolff :
      ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ T' : Finset (Direction 3 × Space 3), T' ⊆ T →
          (∀ p ∈ T',
            {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
            (fun z : Space 3 => U z + x₀) ''
              {z : Space 3 | z 0 ∈ Set.Icc 0 a₀ ∧ z 1 ∈ Set.Icc 0 a₁ ∧ z 2 ∈ Set.Icc 0 a₂}) →
          (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
    intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
    let Ω_R : Finset (Direction 3) := T'.image Prod.fst
    have hΩ_R_sub : Ω_R ⊆ Ω := by
      intro ω hω
      rcases Finset.mem_image.mp hω with ⟨p, hpT', rfl⟩
      rcases Finset.mem_image.mp (hT'sub hpT') with ⟨ω', hω', hp_eq⟩
      simpa [← hp_eq] using hω'
    have hΩ_R_card : Ω_R.card = T'.card := by
      refine Finset.card_image_of_injOn ?_
      intro p₁ hp₁ p₂ hp₂ hfst
      rcases Finset.mem_image.mp (hT'sub hp₁) with ⟨ω₁, _, rfl⟩
      rcases Finset.mem_image.mp (hT'sub hp₂) with ⟨ω₂, _, rfl⟩
      dsimp at hfst
      subst hfst
      rfl
    have hΩ_R_in : ∀ ω ∈ Ω_R,
        {x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (c ω + t • (ω : Space 3)) ≤ δ} ⊆
        (fun z : Space 3 => U z + x₀) ''
          {z : Space 3 | z 0 ∈ Set.Icc 0 a₀ ∧ z 1 ∈ Set.Icc 0 a₁ ∧ z 2 ∈ Set.Icc 0 a₂} := by
      intro ω hω
      rcases Finset.mem_image.mp hω with ⟨p, hpT', rfl⟩
      rcases Finset.mem_image.mp (hT'sub hpT') with ⟨ω', _, hp_eq⟩
      have hsub_p := hT'in p hpT'
      rw [← hp_eq] at hsub_p ⊢
      exact hsub_p
    have hprism := h1 δ hδpos hδ_half Ω c hsep U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ Ω_R hΩ_R_sub hΩ_R_in
    rw [hΩ_R_card] at hprism
    have h4096_le : (4096 : ℝ) ≤ δ ^ (-η') := by
      rw [Real.rpow_neg hδpos.le]
      have hpos : 0 < δ ^ η' := Real.rpow_pos_of_pos hδpos η'
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4096) hpos]
      simpa [one_div] using hδ_pow_le
    have hinv_d2 : (1 : ℝ) / δ ^ 2 ≤ δ ^ (-η') * (Ω.card : ℝ) := by
      rw [Real.rpow_neg hδpos.le]
      have hpos : 0 < δ ^ η' := Real.rpow_pos_of_pos hδpos η'
      have hd2 : 0 < δ ^ 2 := sq_pos_of_pos hδpos
      rw [div_le_iff₀ hd2, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hpos]
      linarith
    have hprod_exp : δ ^ (-η') * δ ^ (-η') = δ ^ (-η) := by
      rw [← Real.rpow_add hδpos]
      congr 1; dsimp [η']; ring
    have hvol_nonneg : 0 ≤ a₀ * a₁ * a₂ := by positivity
    calc (T'.card : ℝ)
        ≤ 4096 * (a₀ * a₁ * a₂) / δ ^ 2 := hprism
      _ = (a₀ * a₁ * a₂) * (4096 * (1 / δ ^ 2)) := by ring
      _ ≤ (a₀ * a₁ * a₂) * (δ ^ (-η') * (δ ^ (-η') * (Ω.card : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hvol_nonneg
          exact mul_le_mul h4096_le hinv_d2 (by positivity) (by positivity)
      _ = δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
          rw [hT_card]
          calc (a₀ * a₁ * a₂) * (δ ^ (-η') * (δ ^ (-η') * (Ω.card : ℝ)))
              = (δ ^ (-η') * δ ^ (-η')) * (a₀ * a₁ * a₂) * (Ω.card : ℝ) := by ring
            _ = δ ^ (-η) * (a₀ * a₁ * a₂) * (Ω.card : ℝ) := by rw [hprod_exp]
  have hT_tube : ∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤
      volume ({x : Space 3 | ∃ t ∈ Set.Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨ω, hω, rfl⟩
    have hpow : δ ^ η ≤ δ ^ η' :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (by dsimp [η']; linarith)
    have hle : ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ ENNReal.ofReal (δ ^ η' * δ ^ 2) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg δ))
    exact hle.trans (htube ω hω)
  exact hWZ δ hδpos hδ_δ₀ T V hVmeas hT_ne hT_bound hT_wolff hT_tube

end OMA.R_mo_379489_R1_H3_R1_H3_R1
