import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
# Broad-narrow Wolff hairbrush and rescaling reduction of mo-379489.R1.H3.R1.H3.R1.H2.R1.H2

We reduce `OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1.H2` into three independent lemmas:
- `H1`: broad-angle Wolff hairbrush volume bound at angle threshold `θ = δ^α`;
- `H2`: lossy prism Convex Wolff Axiom boosting via finite-grid random translations;
- `H3`: narrow-angle prism cover and anisotropic rescaling extraction at scale `δ / (50 * δ^α)`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

/-- Broad-angle Wolff hairbrush volume bound under the rectangular prism Convex Wolff Axiom. -/
def H1 : Prop :=
  open Classical in
  let tube : ℝ → Direction 3 × Space 3 → Set (Space 3) := fun d p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}
  let prism : (Space 3 ≃ₗᵢ[ℝ] Space 3) → Space 3 → ℝ → ℝ → ℝ → Set (Space 3) :=
    fun U x₀ a₀ a₁ a₂ => (fun z : Space 3 => U z + x₀) ''
      {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  let sPerp : Direction 3 → Direction 3 → ℝ := fun ω₁ ω₂ =>
    ‖(ω₂ : Space 3) - ⟪(ω₂ : Space 3), (ω₁ : Space 3)⟫ • (ω₁ : Space 3)‖
  ∀ α : ℝ, 0 < α → α < 1 → ∀ γ : ℝ, 0 < γ →
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          MeasurableSet V → T.Nonempty → (∀ p ∈ T, ‖p.2‖ ≤ 2) →
          (∀ U x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
              (T'.card : ℝ) ≤ δ ^ (-η) * (a₀ * a₁ * a₂) * (T.card : ℝ)) →
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V)) →
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
            ∫⁻ x in {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
              2 * (T.filter fun p => x ∈ tube δ p ∧ sPerp p₀.1 p.1 ≤ δ ^ α).card ≤
                (T.filter fun p => x ∈ tube δ p).card},
              ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x →
          ENNReal.ofReal (C * δ ^ (1 / 2 + α / 2 + γ)) ≤ volume V

/-- Lossy prism Convex Wolff Axiom boosting via finite-grid random translations. -/
def H2 : Prop :=
  let tube : ℝ → Direction 3 × Space 3 → Set (Space 3) := fun d p =>
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}
  let prism : (Space 3 ≃ₗᵢ[ℝ] Space 3) → Space 3 → ℝ → ℝ → ℝ → Set (Space 3) :=
    fun U x₀ a₀ a₁ a₂ => (fun z : Space 3 => U z + x₀) ''
      {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}
  ∀ η' : ℝ, 0 < η' →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ K : ℝ, 1 ≤ K →
        ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
          MeasurableSet V → T.Nonempty → (∀ p ∈ T, ‖p.2‖ ≤ 1) →
          (∀ U x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
            ∀ T' ⊆ T, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
              (T'.card : ℝ) ≤ K * (a₀ * a₁ * a₂) * (T.card : ℝ)) →
          (∀ p ∈ T, ENNReal.ofReal (δ ^ η' * δ ^ 2) ≤ volume (tube δ p ∩ V)) →
          ∃ (Tb : Finset (Direction 3 × Space 3)) (Vb : Set (Space 3)),
            MeasurableSet Vb ∧ Tb.Nonempty ∧ (∀ p ∈ Tb, ‖p.2‖ ≤ 2) ∧
            (∀ U x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
              ∀ T' ⊆ Tb, (∀ p ∈ T', tube δ p ⊆ prism U x₀ a₀ a₁ a₂) →
                (T'.card : ℝ) ≤ δ ^ (-η') * (a₀ * a₁ * a₂) * (Tb.card : ℝ)) ∧
            (∀ p ∈ Tb, ENNReal.ofReal (δ ^ η' * δ ^ 2) ≤ volume (tube δ p ∩ Vb)) ∧
            volume Vb ≤ ENNReal.ofReal (2 * K) * volume V

/-- Narrow-angle prism cover and anisotropic rescaling extraction. -/
def H3 : Prop :=
  open Classical in
  let tube (d : ℝ) (p : Direction 3 × Space 3) : Set (Space 3) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ d}
  let cwa (d K : ℝ) (T : Finset (Direction 3 × Space 3)) : Prop :=
    ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂, 0 < a₀ → 0 < a₁ → 0 < a₂ →
      ∀ T' ⊆ T, (∀ p ∈ T', tube d p ⊆ (fun z : Space 3 => U z + x₀) ''
          {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
        (T'.card : ℝ) ≤ K * (a₀ * a₁ * a₂) * (T.card : ℝ)
  ∀ α : ℝ, 0 < α → α < 1 → ∀ η' : ℝ, 0 < η' → ∀ ηₘ : ℝ, 0 < ηₘ →
    ∃ η : ℝ, 0 < η ∧ η ≤ ηₘ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ Cr : ℝ, 0 < Cr ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)),
        MeasurableSet V → T.Nonempty → (∀ p ∈ T, ‖p.2‖ ≤ 2) → cwa δ (δ ^ (-η)) T →
        (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V)) →
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
          ∫⁻ x in V \ {x ∈ V | ∀ p₀ ∈ T, x ∈ tube δ p₀ →
            2 * (T.filter fun p => x ∈ tube δ p ∧
              ‖(p.1 : Space 3) - ⟪(p.1 : Space 3), (p₀.1 : Space 3)⟫ • (p₀.1 : Space 3)‖ ≤ δ ^ α).card ≤
              (T.filter fun p => x ∈ tube δ p).card},
            ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x →
        let δt := δ / (50 * δ ^ α)
        ∃ (m : ℕ) (Ts : Fin m → Finset (Direction 3 × Space 3))
          (Vs : Fin m → Set (Space 3)) (Ks : Fin m → ℝ),
          (∀ j, MeasurableSet (Vs j) ∧ (Ts j).Nonempty ∧ 1 ≤ Ks j ∧
            (∀ p ∈ Ts j, ‖p.2‖ ≤ 1) ∧ cwa δt (Ks j) (Ts j) ∧
            (∀ p ∈ Ts j, ENNReal.ofReal (δt ^ η' * δt ^ 2) ≤ volume (tube δt p ∩ Vs j))) ∧
          ∑ j : Fin m, ENNReal.ofReal ((50 * δ ^ α) ^ 2) * volume (Vs j) ≤ volume V ∧
          Cr * δ ^ (2 * η) ≤ ∑ j : Fin m, (50 * δ ^ α) ^ 2 / Ks j

lemma measurableSet_tube (δ : ℝ) (p : Direction 3 × Space 3) :
    MeasurableSet {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} := by
  have heq : {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} =
      (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) ''
        (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) := by
    ext x
    constructor
    · rintro ⟨t, ht, hdist⟩
      refine ⟨(t, x - (p.2 + t • (p.1 : Space 3))), ⟨ht, ?_⟩, add_sub_cancel _ _⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hdist
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      refine ⟨t, ht, ?_⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  rw [heq]
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space 3) δ) :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Space 3) δ)
  have hcont : Continuous (fun q : ℝ × Space 3 => p.2 + q.1 • (p.1 : Space 3) + q.2) := by
    fun_prop
  exact (hcomp.image hcont).isClosed.measurableSet

lemma measurableSet_broadSet (δ θ : ℝ) (T : Finset (Direction 3 × Space 3))
    {V : Set (Space 3)} (hV : MeasurableSet V) :
    MeasurableSet (open Classical in
      {x ∈ V | ∀ p₀ ∈ T, x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p₀.2 + t • (p₀.1 : Space 3)) ≤ δ} →
        2 * (T.filter fun p => x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∧
          ‖(p.1 : Space 3) - ⟪(p.1 : Space 3), (p₀.1 : Space 3)⟫ • (p₀.1 : Space 3)‖ ≤ θ).card ≤
        (T.filter fun p => x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).card}) := by
  classical
  let tube : Direction 3 × Space 3 → Set (Space 3) := fun p =>
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let sPerp : Direction 3 → Direction 3 → ℝ := fun ω₁ ω₂ =>
    ‖(ω₂ : Space 3) - ⟪(ω₂ : Space 3), (ω₁ : Space 3)⟫ • (ω₁ : Space 3)‖
  let good : Finset (Finset (Direction 3 × Space 3)) :=
    T.powerset.filter fun A =>
      ∀ p₀ ∈ A, 2 * (A.filter (fun p => sPerp p₀.1 p.1 ≤ θ)).card ≤ A.card
  let cell : Finset (Direction 3 × Space 3) → Set (Space 3) := fun A =>
    (⋂ p ∈ A, tube p) ∩ (⋂ p ∈ T \ A, (tube p)ᶜ)
  have heq : {x ∈ V | ∀ p₀ ∈ T, x ∈ tube p₀ →
      2 * (T.filter fun p => x ∈ tube p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
        (T.filter fun p => x ∈ tube p).card} = V ∩ ⋃ A ∈ good, cell A := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hxV, hbroad⟩
      refine ⟨hxV, T.filter (fun p => x ∈ tube p), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, fun p₀ hp₀ => ?_⟩
        obtain ⟨hp₀T, hp₀x⟩ := Finset.mem_filter.mp hp₀
        have hfilt : (T.filter (fun p => x ∈ tube p)).filter (fun p => sPerp p₀.1 p.1 ≤ θ) =
            T.filter (fun p => x ∈ tube p ∧ sPerp p₀.1 p.1 ≤ θ) := by
          ext p; simp [and_assoc]
        rw [hfilt]
        exact hbroad p₀ hp₀T hp₀x
      · refine ⟨?_, ?_⟩
        · simp only [mem_iInter]
          intro p hp
          exact (Finset.mem_filter.mp hp).2
        · simp only [mem_iInter, mem_compl_iff]
          intro p hp hxp
          have hmem := Finset.mem_sdiff.mp hp
          exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hxp⟩)
    · rintro ⟨hxV, A, hAgood, hxA, hxNA⟩
      have hAeq : A = T.filter (fun p => x ∈ tube p) := by
        have hAsub : A ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hAgood).1
        ext p
        simp only [Finset.mem_filter]
        constructor
        · intro hpA
          exact ⟨hAsub hpA, (mem_iInter₂.mp hxA) p hpA⟩
        · rintro ⟨hpT, hpx⟩
          by_contra hpNA
          have hps : p ∈ T \ A := Finset.mem_sdiff.mpr ⟨hpT, hpNA⟩
          exact (mem_iInter₂.mp hxNA) p hps hpx
      refine ⟨hxV, fun p₀ hp₀T hp₀x => ?_⟩
      have hprop := (Finset.mem_filter.mp hAgood).2
      rw [hAeq] at hprop
      have hp₀A : p₀ ∈ T.filter (fun p => x ∈ tube p) := Finset.mem_filter.mpr ⟨hp₀T, hp₀x⟩
      have hfilt : (T.filter (fun p => x ∈ tube p)).filter (fun p => sPerp p₀.1 p.1 ≤ θ) =
          T.filter (fun p => x ∈ tube p ∧ sPerp p₀.1 p.1 ≤ θ) := by
        ext p; simp [and_assoc]
      rw [← hfilt]
      exact hprop p₀ hp₀A
  change MeasurableSet {x ∈ V | ∀ p₀ ∈ T, x ∈ tube p₀ →
      2 * (T.filter fun p => x ∈ tube p ∧ sPerp p₀.1 p.1 ≤ θ).card ≤
        (T.filter fun p => x ∈ tube p).card}
  rw [heq]
  refine hV.inter (Finset.measurableSet_biUnion good fun A _ => ?_)
  refine (Finset.measurableSet_biInter A fun p _ => measurableSet_tube δ p).inter ?_
  exact Finset.measurableSet_biInter (T \ A) fun p _ => (measurableSet_tube δ p).compl

lemma ennreal_half_or {A B : ℝ≥0∞} {X : ℝ} (hX : 0 ≤ X)
    (h : ENNReal.ofReal X ≤ A + B) :
    ENNReal.ofReal (X / 2) ≤ A ∨ ENNReal.ofReal (X / 2) ≤ B := by
  by_contra hnot
  push Not at hnot
  have hsum : A + B < ENNReal.ofReal (X / 2) + ENNReal.ofReal (X / 2) :=
    ENNReal.add_lt_add hnot.1 hnot.2
  have heq : ENNReal.ofReal (X / 2) + ENNReal.ofReal (X / 2) = ENNReal.ofReal X := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  rw [heq] at hsum
  exact not_lt_of_ge h hsum

lemma exists_rpow_le_pos {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, 0 < δ → δ ≤ d → δ ^ r ≤ c := by
  let d : ℝ := min 1 (c ^ (1 / r))
  have hd : 0 < d := lt_min one_pos (Real.rpow_pos_of_pos hc _)
  refine ⟨d, hd, fun δ hδ0 hδd => ?_⟩
  have hle : δ ≤ c ^ (1 / r) := hδd.trans (min_le_right _ _)
  calc δ ^ r
      ≤ (c ^ (1 / r)) ^ r := Real.rpow_le_rpow hδ0.le hle hr.le
    _ = c ^ ((1 / r) * r) := (Real.rpow_mul hc.le _ _).symm
    _ = c ^ (1 : ℝ) := by congr 1; field_simp [hr.ne']
    _ = c := Real.rpow_one c

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 ε hε_lo hε_hi h_ind
  let fε : ℝ := 2 * ε / (2 * ε + 1)
  have hden_pos : 0 < 2 * ε + 1 := by linarith
  have hgap_pos : 0 < ε - fε := by
    dsimp [fε]
    rw [sub_pos, div_lt_iff₀ hden_pos]
    nlinarith
  let gap : ℝ := ε - fε
  let ε' : ℝ := ε + gap / 2
  have hε'_gt : ε < ε' := by dsimp [ε', gap]; linarith
  let ε'' : ℝ := ε - gap / 2
  have hfε_pos : 0 < fε := by dsimp [fε]; positivity
  have hε''_pos : 0 < ε'' := by dsimp [ε'', gap]; linarith
  have hε''_lt : ε'' < ε := by dsimp [ε'', gap]; linarith
  let fε' : ℝ := 2 * ε' / (2 * ε' + 1)
  have hden'_pos : 0 < 2 * ε' + 1 := by linarith
  have hfε'_lt : fε' < ε'' := by
    have hdiff : fε' - fε = 2 * (ε' - ε) / ((2 * ε' + 1) * (2 * ε + 1)) := by
      dsimp [fε', fε]
      field_simp [hden_pos.ne', hden'_pos.ne']
      ring
    have hprod_ge : (4 : ℝ) < (2 * ε' + 1) * (2 * ε + 1) := by nlinarith
    have hstep : fε' - fε < (ε' - ε) / 2 := by
      rw [hdiff, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hpos_sub : 0 < ε' - ε := by linarith
      nlinarith
    have hε'_sub : ε' - ε = gap / 2 := by dsimp [ε']; ring
    have hε''_eq : ε'' = fε + gap / 2 := by dsimp [ε'', gap]; ring
    linarith
  let α : ℝ := (ε' - 1 / 2) / (ε' + 1 / 2)
  have hα_pos : 0 < α := by
    dsimp [α]
    exact div_pos (by linarith) (by linarith)
  have hα_lt1 : α < 1 := by
    dsimp [α]
    rw [div_lt_one (by linarith)]
    linarith
  have h_broad_exp : 1 / 2 + α / 2 = fε' := by
    dsimp [α, fε']
    have hne1 : ε' + 1 / 2 ≠ 0 := by linarith
    have hne2 : 2 * ε' + 1 ≠ 0 := by linarith
    field_simp [hne1, hne2]
    ring
  have h_narrow_exp : (1 - α) * ε' = fε' := by
    dsimp [α, fε']
    have hne1 : ε' + 1 / 2 ≠ 0 := by linarith
    have hne2 : 2 * ε' + 1 ≠ 0 := by linarith
    have h1 : (1 - (ε' - 1 / 2) / (ε' + 1 / 2)) * (ε' + 1 / 2) = 1 := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hne1]; ring
    have h2 : (1 - (ε' - 1 / 2) / (ε' + 1 / 2)) * ε' * (2 * ε' + 1) = 2 * ε' := by
      have : 2 * ε' + 1 = 2 * (ε' + 1 / 2) := by ring
      rw [this]; linear_combination 2 * ε' * h1
    exact (eq_div_iff hne2).mpr h2
  let γ : ℝ := (ε'' - fε') / 2
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  obtain ⟨η', hη', δ₀', hδ₀', C', hC', hCWA'⟩ := h_ind ε' hε'_gt
  obtain ⟨η₁, hη₁, δ₀₁, hδ₀₁, C₁, hC₁, hBroad⟩ := h1 α hα_pos hα_lt1 γ hγ_pos
  obtain ⟨δ₀₂, hδ₀₂, hBoost⟩ := h2 η' hη'
  obtain ⟨η₃, hη₃_pos, hη₃_le, δ₀₃, hδ₀₃, C₃, hC₃, hNarrow⟩ :=
    h3 α hα_pos hα_lt1 η' hη' (γ / 4) (by positivity)
  have h1ma_pos : 0 < 1 - α := by linarith
  obtain ⟨d_tilde, hd_tilde, h_d_tilde⟩ :=
    exists_rpow_le_pos h1ma_pos (show 0 < 50 * min δ₀' δ₀₂ by positivity)
  obtain ⟨d_b, hd_b, h_d_b⟩ := exists_rpow_le_pos hγ_pos hC₁
  let K_n : ℝ := C' * C₃ / (2 * (50 : ℝ) ^ ε')
  have hKn_pos : 0 < K_n := by dsimp [K_n]; positivity
  obtain ⟨d_n, hd_n, h_d_n⟩ := exists_rpow_le_pos (show 0 < 3 * γ / 2 by positivity) hKn_pos
  let η : ℝ := min η₁ η₃
  have hη_pos : 0 < η := lt_min hη₁ hη₃_pos
  let δ₀ : ℝ := min 1 (min δ₀₁ (min δ₀₃ (min d_tilde (min d_b d_n))))
  have hδ₀_pos : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min one_pos (lt_min hδ₀₁ (lt_min hδ₀₃ (lt_min hd_tilde (lt_min hd_b hd_n))))
  refine ⟨ε'', hε''_pos, hε''_lt, η, hη_pos, δ₀, hδ₀_pos, 1, one_pos, ?_⟩
  intro δ hδpos hδle T V hVmeas hTne hTbd hWolff hShade
  have hδ_le1 : δ ≤ 1 := hδle.trans (min_le_left _ _)
  have hδ_r1 := hδle.trans (min_le_right _ _)
  have hδ_le1' : δ ≤ δ₀₁ := hδ_r1.trans (min_le_left _ _)
  have hδ_r2 := hδ_r1.trans (min_le_right _ _)
  have hδ_le3 : δ ≤ δ₀₃ := hδ_r2.trans (min_le_left _ _)
  have hδ_r3 := hδ_r2.trans (min_le_right _ _)
  have hδ_dt : δ ≤ d_tilde := hδ_r3.trans (min_le_left _ _)
  have hδ_r4 := hδ_r3.trans (min_le_right _ _)
  have hδ_db : δ ≤ d_b := hδ_r4.trans (min_le_left _ _)
  have hδ_dn : δ ≤ d_n := hδ_r4.trans (min_le_right _ _)
  let mult : Space 3 → ℝ≥0∞ := fun x =>
    ∑ p ∈ T, ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
      dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).indicator (1 : Space 3 → ℝ≥0∞) x
  have hInt_eq : ∫⁻ x in V, mult x =
      ∑ p ∈ T, volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
        dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
    dsimp [mult]
    rw [lintegral_finsetSum T (f := fun p x => ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
      dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).indicator (1 : Space 3 → ℝ≥0∞) x)
      (fun p _ => measurable_const.indicator (measurableSet_tube δ p))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [lintegral_indicator_one (measurableSet_tube δ p),
      Measure.restrict_apply (measurableSet_tube δ p)]
  have hInt_lb : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2)) ≤ ∫⁻ x in V, mult x := by
    rw [hInt_eq]
    calc ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2))
        = (T.card : ℝ≥0∞) * ENNReal.ofReal (δ ^ η * δ ^ 2) := by
          rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ∑ _p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ T, volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) :=
          Finset.sum_le_sum fun p hp => hShade p hp
  let Bset : Set (Space 3) := open Classical in
    {x ∈ V | ∀ p₀ ∈ T, x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
        dist x (p₀.2 + t • (p₀.1 : Space 3)) ≤ δ} →
      2 * (T.filter fun p => x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∧
        ‖(p.1 : Space 3) - ⟪(p.1 : Space 3), (p₀.1 : Space 3)⟫ • (p₀.1 : Space 3)‖ ≤ δ ^ α).card ≤
      (T.filter fun p => x ∈ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}).card}
  have hBmeas : MeasurableSet Bset := measurableSet_broadSet δ (δ ^ α) T hVmeas
  have hBsub : Bset ⊆ V := fun _ hx => hx.1
  have hsplit_int : ∫⁻ x in V, mult x =
      (∫⁻ x in Bset, mult x) + ∫⁻ x in V \ Bset, mult x := by
    have hunion : V = Bset ∪ (V \ Bset) := (Set.union_sdiff_cancel hBsub).symm
    have hdisj : Disjoint Bset (V \ Bset) := disjoint_sdiff_self_right
    conv_lhs => rw [hunion]
    exact lintegral_union (hVmeas.diff hBmeas) hdisj
  rw [hsplit_int] at hInt_lb
  rcases ennreal_half_or (by positivity) hInt_lb with hB_big | hN_big
  · have hη_le1 : η ≤ η₁ := min_le_left _ _
    have hW1 : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ T' ⊆ T, (∀ p ∈ T', {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
          (T'.card : ℝ) ≤ δ ^ (-η₁) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
      intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
      have hpow : δ ^ (-η) ≤ δ ^ (-η₁) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (neg_le_neg hη_le1)
      exact (hWolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (by positivity))
          (Nat.cast_nonneg _))
    have hS1 : ∀ p ∈ T, ENNReal.ofReal (δ ^ η₁ * δ ^ 2) ≤
        volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
      intro p hp
      have hpow : δ ^ η₁ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hη_le1
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg δ))).trans
        (hShade p hp)
    have hB_big1 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η₁ * δ ^ 2) / 2) ≤
        ∫⁻ x in Bset, mult x := by
      refine le_trans ?_ hB_big
      apply ENNReal.ofReal_le_ofReal
      have hpow : δ ^ η₁ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hη_le1
      have hmul : (T.card : ℝ) * (δ ^ η₁ * δ ^ 2) ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) := by
        gcongr
      linarith
    have hV_lb := hBroad δ hδpos hδ_le1' T V hVmeas hTne hTbd hW1 hS1 hB_big1
    refine le_trans ?_ hV_lb
    apply ENNReal.ofReal_le_ofReal
    rw [one_mul, h_broad_exp]
    have hδγ : δ ^ γ ≤ C₁ := h_d_b δ hδpos hδ_db
    have hε''_eq : ε'' = (fε' + γ) + γ := by dsimp [γ]; ring
    calc δ ^ ε''
        = δ ^ ((fε' + γ) + γ) := by rw [hε''_eq]
      _ = δ ^ (fε' + γ) * δ ^ γ := Real.rpow_add hδpos (fε' + γ) γ
      _ ≤ δ ^ (fε' + γ) * C₁ :=
          mul_le_mul_of_nonneg_left hδγ (Real.rpow_nonneg hδpos.le _)
      _ = C₁ * δ ^ (fε' + γ) := by ring
  · have hη_le3 : η ≤ η₃ := min_le_right _ _
    have hW3 : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) (x₀ : Space 3) (a₀ a₁ a₂ : ℝ),
        0 < a₀ → 0 < a₁ → 0 < a₂ →
        ∀ T' ⊆ T, (∀ p ∈ T', {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
            dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
          (fun z : Space 3 => U z + x₀) ''
            {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
          (T'.card : ℝ) ≤ δ ^ (-η₃) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
      intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
      have hpow : δ ^ (-η) ≤ δ ^ (-η₃) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 (neg_le_neg hη_le3)
      exact (hWolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (by positivity))
          (Nat.cast_nonneg _))
    have hS3 : ∀ p ∈ T, ENNReal.ofReal (δ ^ η₃ * δ ^ 2) ≤
        volume ({x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
          dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ∩ V) := by
      intro p hp
      have hpow : δ ^ η₃ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hη_le3
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow (sq_nonneg δ))).trans
        (hShade p hp)
    have hN_big3 : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η₃ * δ ^ 2) / 2) ≤
        ∫⁻ x in V \ Bset, mult x := by
      refine le_trans ?_ hN_big
      apply ENNReal.ofReal_le_ofReal
      have hpow : δ ^ η₃ ≤ δ ^ η := Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hη_le3
      have hmul : (T.card : ℝ) * (δ ^ η₃ * δ ^ 2) ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) := by
        gcongr
      linarith
    obtain ⟨m, Ts, Vs, Ks, hAll, hVs_sum, hKs_sum⟩ :=
      hNarrow δ hδpos hδ_le3 T V hVmeas hTne hTbd hW3 hS3 hN_big3
    let δ_tilde : ℝ := δ / (50 * δ ^ α)
    have hδt_pos : 0 < δ_tilde := by dsimp [δ_tilde]; positivity
    have hδt_eq : δ_tilde = δ ^ (1 - α) / 50 := by
      dsimp [δ_tilde]
      rw [Real.rpow_sub hδpos, Real.rpow_one]
      have hne : δ ^ α ≠ 0 := (Real.rpow_pos_of_pos hδpos α).ne'
      field_simp [hne]
    have hδt_le_min : δ_tilde ≤ min δ₀' δ₀₂ := by
      rw [hδt_eq, div_le_iff₀ (by norm_num : (0 : ℝ) < 50)]
      have h1 := h_d_tilde δ hδpos hδ_dt
      linarith
    have hδt_le' : δ_tilde ≤ δ₀' := hδt_le_min.trans (min_le_left _ _)
    have hδt_le2 : δ_tilde ≤ δ₀₂ := hδt_le_min.trans (min_le_right _ _)
    have hterm : ∀ j : Fin m,
        ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * ((50 * δ ^ α) ^ 2 / Ks j)) ≤
          ENNReal.ofReal ((50 * δ ^ α) ^ 2) * volume (Vs j) := by
      intro j
      obtain ⟨hVjm, hTjne, hKj1, hTjbd, hTjcwa, hTjshd⟩ := hAll j
      obtain ⟨Tb, Vb, hVbm, hTbne, hTbbd, hTbcwa, hTbshd, hVbvol⟩ :=
        hBoost δ_tilde hδt_pos hδt_le2 (Ks j) hKj1 (Ts j) (Vs j)
          hVjm hTjne hTjbd hTjcwa hTjshd
      have hCWA_big : ENNReal.ofReal (C' * δ_tilde ^ ε') ≤ volume Vb :=
        hCWA' δ_tilde hδt_pos hδt_le' Tb Vb hVbm hTbne hTbbd hTbcwa hTbshd
      have hstep1 : ENNReal.ofReal (C' * δ_tilde ^ ε') ≤
          ENNReal.ofReal (2 * Ks j) * volume (Vs j) := hCWA_big.trans hVbvol
      have hKj_pos : 0 < Ks j := lt_of_lt_of_le one_pos hKj1
      let fac : ℝ := (50 * δ ^ α) ^ 2 / (2 * Ks j)
      have hfac_nonneg : 0 ≤ fac := by dsimp [fac]; positivity
      have hstep2 : ENNReal.ofReal fac * ENNReal.ofReal (C' * δ_tilde ^ ε') ≤
          ENNReal.ofReal fac * (ENNReal.ofReal (2 * Ks j) * volume (Vs j)) := by
        gcongr
      have hlhs : ENNReal.ofReal fac * ENNReal.ofReal (C' * δ_tilde ^ ε') =
          ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * ((50 * δ ^ α) ^ 2 / Ks j)) := by
        rw [← ENNReal.ofReal_mul hfac_nonneg]
        congr 1; dsimp [fac]; field_simp [hKj_pos.ne']
      have hrhs : ENNReal.ofReal fac * (ENNReal.ofReal (2 * Ks j) * volume (Vs j)) =
          ENNReal.ofReal ((50 * δ ^ α) ^ 2) * volume (Vs j) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hfac_nonneg]
        congr 2; dsimp [fac]; field_simp [hKj_pos.ne']
      rwa [hlhs, hrhs] at hstep2
    have hsum_lb :
        ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * (C₃ * δ ^ (2 * η₃))) ≤ volume V := by
      calc ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * (C₃ * δ ^ (2 * η₃)))
          ≤ ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' *
              (∑ j : Fin m, (50 * δ ^ α) ^ 2 / Ks j)) := by
            apply ENNReal.ofReal_le_ofReal
            exact mul_le_mul_of_nonneg_left hKs_sum (by positivity)
        _ = ENNReal.ofReal (∑ j : Fin m,
              (C' / 2) * δ_tilde ^ ε' * ((50 * δ ^ α) ^ 2 / Ks j)) := by
            rw [Finset.mul_sum]
        _ = ∑ j : Fin m,
              ENNReal.ofReal ((C' / 2) * δ_tilde ^ ε' * ((50 * δ ^ α) ^ 2 / Ks j)) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro j _
            have hKj_pos : 0 < Ks j := lt_of_lt_of_le one_pos (hAll j).2.2.1
            positivity
        _ ≤ ∑ j : Fin m, ENNReal.ofReal ((50 * δ ^ α) ^ 2) * volume (Vs j) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ ≤ volume V := hVs_sum
    refine le_trans ?_ hsum_lb
    apply ENNReal.ofReal_le_ofReal
    rw [one_mul]
    have hδt_pow : δ_tilde ^ ε' = δ ^ fε' / (50 : ℝ) ^ ε' := by
      rw [hδt_eq, Real.div_rpow (Real.rpow_nonneg hδpos.le _) (by norm_num),
        ← Real.rpow_mul hδpos.le, h_narrow_exp]
    have hprod_eq : (C' / 2) * δ_tilde ^ ε' * (C₃ * δ ^ (2 * η₃)) =
        K_n * δ ^ (fε' + 2 * η₃) := by
      rw [hδt_pow, Real.rpow_add hδpos fε' (2 * η₃)]
      dsimp [K_n]
      ring
    rw [hprod_eq]
    have hδ3g : δ ^ (3 * γ / 2) ≤ K_n := h_d_n δ hδpos hδ_dn
    have hexp_le : fε' + 2 * η₃ + 3 * γ / 2 ≤ ε'' := by
      have hγ_def : γ = (ε'' - fε') / 2 := rfl
      linarith [hη₃_le, hγ_def]
    have hpow_le : δ ^ ε'' ≤ δ ^ (fε' + 2 * η₃ + 3 * γ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge hδpos hδ_le1 hexp_le
    calc δ ^ ε''
        ≤ δ ^ (fε' + 2 * η₃ + 3 * γ / 2) := hpow_le
      _ = δ ^ (fε' + 2 * η₃) * δ ^ (3 * γ / 2) := Real.rpow_add hδpos _ _
      _ ≤ δ ^ (fε' + 2 * η₃) * K_n :=
          mul_le_mul_of_nonneg_left hδ3g (Real.rpow_nonneg hδpos.le _)
      _ = K_n * δ ^ (fε' + 2 * η₃) := by ring

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H2_R1
