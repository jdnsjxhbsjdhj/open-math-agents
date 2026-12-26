import OMAReductions.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
Reduction of mo-379489.R1.H3.R1.H3.R1.H2.R1.H3.R1.H2 to the base L^2 bound and the
Wang-Zahl (2022) plany vs. non-plany multi-scale sticky dichotomy.

We split the multi-scale sticky Convex Wolff Axiom volume estimate into:
- H1: base L^2 (Cordoba-CWA) range gamma > 1;
- H2: non-plany multi-scale sticky self-improvement on (0, 1] at any planiness angle
  exponent alpha in (0, eps / 4);
- H3: plany multi-scale sticky self-improvement on (0, 1] (Wang-Zahl 2022 core).

Taking the infimum eps0 of valid positive exponents gives 0 <= eps0 <= 1 from H1, and
combining H2 and H3 via the measurable plany incidence partition rules out 0 < eps0 <= 1,
yielding eps0 = 0 and hence the estimate for every gamma > 0.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

open OMA.S_mo_379489 MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

/-- Base L^2 (Cordoba-CWA) range: the multi-scale sticky normalized Convex Wolff volume
estimate holds for every exponent gamma > 1. -/
def H1 : Prop :=
  let tube (r : ℝ) (p : Direction 3 × Space 3) :=
    {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let NC (δ η : ℝ) (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)) :=
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tube δ p ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * (T.card : ℝ)) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
  let St (m : ℕ) (σ δ : ℝ) (T : Finset (Direction 3 × Space 3)) :=
    ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m,
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / (m : ℝ))) ^ 2 ∧
        ∀ p ∈ T₀, ∃ q ∈ Q, tube δ p ⊆ tube (δ ^ ((k : ℝ) / (m : ℝ))) q
  ∀ γ : ℝ, 1 < γ →
    ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, NC δ η T V → St m σ δ T → ENNReal.ofReal (C * δ ^ γ) ≤ volume V

/-- Non-plany multi-scale sticky self-improvement on (0, 1] for any angle exponent
alpha in (0, eps / 4). -/
def H2 : Prop :=
  open Classical in
  let tube (r : ℝ) (p : Direction 3 × Space 3) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let NC (δ η : ℝ) (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)) :=
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tube δ p ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * (T.card : ℝ)) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
  let St (m : ℕ) (σ δ : ℝ) (T : Finset (Direction 3 × Space 3)) :=
    ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ T₀.card ∧ ∀ k ∈ Finset.Ioo 0 m,
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧
        ∀ p ∈ T₀, ∃ q ∈ Q, tube δ p ⊆ tube (δ ^ ((k : ℝ) / m)) q
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (∀ ε' > ε, ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, NC δ η T V → St m σ δ T → ENNReal.ofReal (C * δ ^ ε') ≤ volume V) →
    ∀ α : ℝ, 0 < α → α < ε / 4 →
      ∃ ε'' > 0, ε'' < ε ∧ ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0,
        ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ T V, NC δ η T V → St m σ δ T →
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
            ∫⁻ x in V \ {x ∈ V | ∃ n : Direction 3, (T.filter fun p => x ∈ tube δ p).card ≤
              8 * (T.filter fun p => x ∈ tube δ p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card},
              ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x →
          ENNReal.ofReal (C * δ ^ ε'') ≤ volume V

/-- Plany multi-scale sticky self-improvement on (0, 1] (Wang-Zahl 2022 core). -/
def H3 : Prop :=
  open Classical in
  let tube (r : ℝ) (p : Direction 3 × Space 3) :=
    {x | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ r}
  let NC (δ η : ℝ) (T : Finset (Direction 3 × Space 3)) (V : Set (Space 3)) :=
    MeasurableSet V ∧ T.Nonempty ∧ (∀ p ∈ T, ‖p.2‖ ≤ 2) ∧
    (∀ p ∈ T, ∀ q ∈ T, p ≠ q → δ ≤ dist (p.1 : Space 3) (q.1 : Space 3) ∨ δ ≤ dist p.2 q.2) ∧
    (T.card : ℝ) ≤ δ ^ (-η) / δ ^ 2 ∧
    (∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a b c, 0 < a → 0 < b → 0 < c → ∀ T' ⊆ T,
      (∀ p ∈ T', tube δ p ⊆ (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a ∧ z 1 ∈ Icc 0 b ∧ z 2 ∈ Icc 0 c}) →
      (T'.card : ℝ) ≤ δ ^ (-η) * (a * b * c) * (T.card : ℝ)) ∧
    (∀ p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) ≤ volume (tube δ p ∩ V))
  let St (m : ℕ) (σ δ : ℝ) (T : Finset (Direction 3 × Space 3)) :=
    ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ T₀.card ∧ ∀ k ∈ Finset.Ioo 0 m,
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ) / (δ ^ ((k : ℝ) / m)) ^ 2 ∧
        ∀ p ∈ T₀, ∃ q ∈ Q, tube δ p ⊆ tube (δ ^ ((k : ℝ) / m)) q
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (∀ ε' > ε, ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ T V, NC δ η T V → St m σ δ T → ENNReal.ofReal (C * δ ^ ε') ≤ volume V) →
    ∃ α > 0, α < ε / 4 ∧ ∃ ε'' > 0, ε'' < ε ∧
      ∃ m ≥ 2, ∃ σ > 0, ∃ η > 0, ∃ δ₀ > 0, ∃ C > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
        ∀ T V, NC δ η T V → St m σ δ T →
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤
            ∫⁻ x in {x ∈ V | ∃ n : Direction 3, (T.filter fun p => x ∈ tube δ p).card ≤
              8 * (T.filter fun p => x ∈ tube δ p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card},
              ∑ p ∈ T, (tube δ p).indicator (1 : Space 3 → ℝ≥0∞) x →
          ENNReal.ofReal (C * δ ^ ε'') ≤ volume V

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

open Classical in
lemma measurableSet_planySet (δ θ : ℝ) (T : Finset (Direction 3 × Space 3))
    (V : Set (Space 3)) (hV : MeasurableSet V) :
    MeasurableSet {x ∈ V | ∃ n : Direction 3,
      (T.filter fun p => x ∈ {y : Space 3 |
        ∃ t ∈ Icc (0 : ℝ) 1, dist y (p.2 + t • (p.1 : Space 3)) ≤ δ}).card ≤
      8 * (T.filter fun p => x ∈ {y : Space 3 |
        ∃ t ∈ Icc (0 : ℝ) 1, dist y (p.2 + t • (p.1 : Space 3)) ≤ δ} ∧
        |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ θ).card} := by
  classical
  let tube : Direction 3 × Space 3 → Set (Space 3) := fun p =>
    {y : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist y (p.2 + t • (p.1 : Space 3)) ≤ δ}
  let good : Finset (Direction 3 × Space 3) → Prop := fun S =>
    ∃ n : Direction 3, S.card ≤ 8 * (S.filter fun p => |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ θ).card
  let fiber : Finset (Direction 3 × Space 3) → Set (Space 3) := fun S =>
    (⋂ p ∈ S, tube p) ∩ (⋂ p ∈ T \ S, (tube p)ᶜ)
  have heq : {x ∈ V | ∃ n : Direction 3,
      (T.filter fun p => x ∈ tube p).card ≤
        8 * (T.filter fun p => x ∈ tube p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ θ).card} =
      V ∩ ⋃ S ∈ T.powerset.filter good, fiber S := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hxV, n, hcard⟩
      refine ⟨hxV, T.filter (fun p => x ∈ tube p), ⟨Finset.filter_subset _ _, ?_⟩, ?_⟩
      · refine ⟨n, ?_⟩
        simpa [Finset.filter_filter] using hcard
      · constructor
        · simp only [Set.mem_iInter, Finset.mem_filter]
          intro p ⟨_, hp⟩
          exact hp
        · simp only [Set.mem_iInter, Finset.mem_sdiff, Finset.mem_filter, Set.mem_compl_iff]
          intro p ⟨hpT, hnot⟩
          exact fun hmem => hnot ⟨hpT, hmem⟩
    · rintro ⟨hxV, S, ⟨hST, n, hcard⟩, hxS, hxNotS⟩
      have hfilt : T.filter (fun p => x ∈ tube p) = S := by
        ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hpT, hmem⟩
          by_contra hpS
          have hmem' : p ∈ T \ S := Finset.mem_sdiff.mpr ⟨hpT, hpS⟩
          have hc : x ∈ (tube p)ᶜ := by
            simp only [Set.mem_iInter] at hxNotS
            exact hxNotS p hmem'
          exact hc hmem
        · intro hpS
          refine ⟨hST hpS, ?_⟩
          simp only [Set.mem_iInter] at hxS
          exact hxS p hpS
      refine ⟨hxV, n, ?_⟩
      rw [hfilt]
      have hfilt2 : (T.filter fun p => x ∈ tube p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ θ) =
          S.filter (fun p => |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ θ) := by
        rw [← hfilt, Finset.filter_filter]
      rw [hfilt2]
      exact hcard
  rw [heq]
  refine hV.inter (Finset.measurableSet_biUnion _ fun S _ => ?_)
  exact (Finset.measurableSet_biInter S fun p _ => measurableSet_tube δ p).inter
    (Finset.measurableSet_biInter (T \ S) fun p _ => (measurableSet_tube δ p).compl)

lemma inf_elim (P : ℝ → Prop)
    (hmono : ∀ {a b : ℝ}, a ≤ b → P a → P b)
    (h1 : ∀ γ : ℝ, 1 < γ → P γ)
    (hstep : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → (∀ ε' > ε, P ε') →
      ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < ε ∧ P ε'') :
    ∀ γ : ℝ, 0 < γ → P γ := by
  let S : Set ℝ := {γ : ℝ | 0 < γ ∧ P γ}
  have hSne : S.Nonempty := ⟨2, by norm_num, h1 2 (by norm_num)⟩
  have hSbdd : BddBelow S := ⟨0, fun _ hx => hx.1.le⟩
  let ε₀ : ℝ := sInf S
  have hε₀_nonneg : 0 ≤ ε₀ := le_csInf hSne (fun _ hx => hx.1.le)
  have hε₀_le1 : ε₀ ≤ 1 := by
    refine le_of_forall_pos_le_add fun r hr => ?_
    exact csInf_le hSbdd ⟨by linarith, h1 (1 + r) (by linarith)⟩
  have hup : ∀ ε' : ℝ, ε₀ < ε' → P ε' := by
    intro ε' hlt
    obtain ⟨ε₁, hε₁S, hε₁lt⟩ := (csInf_lt_iff hSbdd hSne).mp hlt
    exact hmono hε₁lt.le hε₁S.2
  have hε₀_zero : ε₀ = 0 := by
    by_contra hne
    have hε₀_pos : 0 < ε₀ := lt_of_le_of_ne hε₀_nonneg (Ne.symm hne)
    obtain ⟨ε'', hε''pos, hε''lt, hP⟩ := hstep ε₀ hε₀_pos hε₀_le1 hup
    exact not_lt_of_ge (csInf_le hSbdd ⟨hε''pos, hP⟩) hε''lt
  intro γ hγ
  exact hup γ (by rw [hε₀_zero]; exact hγ)

lemma sticky_of_mul_right {m₁ m₂ : ℕ} {σ₁ σ₂ δ : ℝ}
    {T : Finset (Direction 3 × Space 3)}
    (hm₂ : 0 < m₂) (hδpos : 0 < δ) (hδle1 : δ ≤ 1) (hσ : σ₁ ≤ σ₂)
    (hst : ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 (m₁ * m₂),
      let ρ := δ ^ ((k : ℝ) / ((m₁ * m₂ : ℕ) : ℝ))
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ₁) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q,
          {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
          {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ ρ}) :
    ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m₁,
      let ρ := δ ^ ((k : ℝ) / (m₁ : ℝ))
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ₂) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q,
          {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
          {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ ρ} := by
  rcases hst with ⟨T₀, hT₀sub, hT₀card, hscales⟩
  refine ⟨T₀, hT₀sub, hT₀card, ?_⟩
  intro k hk
  rw [Finset.mem_Ioo] at hk
  have hj : k * m₂ ∈ Finset.Ioo 0 (m₁ * m₂) := by
    rw [Finset.mem_Ioo]
    exact ⟨Nat.mul_pos hk.1 hm₂, Nat.mul_lt_mul_of_pos_right hk.2 hm₂⟩
  obtain ⟨Q, hQcard, hQcov⟩ := hscales (k * m₂) hj
  have hdiv : ((k * m₂ : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) = (k : ℝ) / (m₁ : ℝ) := by
    push_cast
    have hm₂ne : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
    exact mul_div_mul_right (k : ℝ) (m₁ : ℝ) hm₂ne
  rw [hdiv] at hQcard hQcov
  refine ⟨Q, hQcard.trans ?_, hQcov⟩
  have hpow : δ ^ (-σ₁) ≤ δ ^ (-σ₂) :=
    Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
  exact div_le_div_of_nonneg_right hpow (sq_nonneg _)

lemma sticky_of_mul_left {m₁ m₂ : ℕ} {σ₁ σ₂ δ : ℝ}
    {T : Finset (Direction 3 × Space 3)}
    (hm₁ : 0 < m₁) (hδpos : 0 < δ) (hδle1 : δ ≤ 1) (hσ : σ₁ ≤ σ₂)
    (hst : ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 (m₁ * m₂),
      let ρ := δ ^ ((k : ℝ) / ((m₁ * m₂ : ℕ) : ℝ))
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ₁) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q,
          {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
          {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ ρ}) :
    ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m₂,
      let ρ := δ ^ ((k : ℝ) / (m₂ : ℝ))
      ∃ Q : Finset (Direction 3 × Space 3),
        (Q.card : ℝ) ≤ δ ^ (-σ₂) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q,
          {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ} ⊆
          {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (q.2 + t • (q.1 : Space 3)) ≤ ρ} := by
  rcases hst with ⟨T₀, hT₀sub, hT₀card, hscales⟩
  refine ⟨T₀, hT₀sub, hT₀card, ?_⟩
  intro k hk
  rw [Finset.mem_Ioo] at hk
  have hj : m₁ * k ∈ Finset.Ioo 0 (m₁ * m₂) := by
    rw [Finset.mem_Ioo]
    exact ⟨Nat.mul_pos hm₁ hk.1, Nat.mul_lt_mul_of_pos_left hk.2 hm₁⟩
  obtain ⟨Q, hQcard, hQcov⟩ := hscales (m₁ * k) hj
  have hdiv : ((m₁ * k : ℕ) : ℝ) / ((m₁ * m₂ : ℕ) : ℝ) = (k : ℝ) / (m₂ : ℝ) := by
    push_cast
    have hm₁ne : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
    exact mul_div_mul_left (k : ℝ) (m₂ : ℝ) hm₁ne
  rw [hdiv] at hQcard hQcov
  refine ⟨Q, hQcard.trans ?_, hQcov⟩
  have hpow : δ ^ (-σ₁) ≤ δ ^ (-σ₂) :=
    Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by linarith)
  exact div_le_div_of_nonneg_right hpow (sq_nonneg _)

theorem main : H1 → H2 → H3 → OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3
  refine inf_elim _ ?_ h1 ?_
  · intro a b hab ⟨m, hm, σ, hσ, η, hη, δ₀, hδ₀, C, hC, hbound⟩
    refine ⟨m, hm, σ, hσ, η, hη, min δ₀ 1, lt_min hδ₀ one_pos, C, hC, ?_⟩
    intro δ hδpos hδle T V hcwa hst
    have hδle₀ : δ ≤ δ₀ := hδle.trans (min_le_left _ _)
    have hδle₁ : δ ≤ 1 := hδle.trans (min_le_right _ _)
    have hpow : δ ^ b ≤ δ ^ a := Real.rpow_le_rpow_of_exponent_ge hδpos hδle₁ hab
    have hmul : C * δ ^ b ≤ C * δ ^ a := mul_le_mul_of_nonneg_left hpow hC.le
    exact (ENNReal.ofReal_le_ofReal hmul).trans (hbound δ hδpos hδle₀ T V hcwa hst)
  · intro ε hεpos hεle1 habove
    classical
    obtain ⟨α, hαpos, hαlt, ε₃, hε₃pos, hε₃lt, m₃, hm₃, σ₃, hσ₃, η₃, hη₃, δ₃, hδ₃, C₃, hC₃,
      hplany⟩ := h3 ε hεpos hεle1 habove
    obtain ⟨ε₂, hε₂pos, hε₂lt, m₂, hm₂, σ₂, hσ₂, η₂, hη₂, δ₂, hδ₂, C₂, hC₂,
      hnonplany⟩ := h2 ε hεpos hεle1 habove α hαpos hαlt
    let εf : ℝ := max ε₂ ε₃
    have hεfpos : 0 < εf := lt_of_lt_of_le hε₂pos (le_max_left _ _)
    have hεflt : εf < ε := max_lt hε₂lt hε₃lt
    let m : ℕ := m₂ * m₃
    have hm : 2 ≤ m := by
      dsimp [m]
      nlinarith
    let σ : ℝ := min σ₂ σ₃
    have hσ : 0 < σ := lt_min hσ₂ hσ₃
    let η : ℝ := min η₂ η₃
    have hη : 0 < η := lt_min hη₂ hη₃
    let δ₀ : ℝ := min (min δ₂ δ₃) 1
    have hδ₀ : 0 < δ₀ := lt_min (lt_min hδ₂ hδ₃) one_pos
    let C : ℝ := min C₂ C₃
    have hC : 0 < C := lt_min hC₂ hC₃
    refine ⟨εf, hεfpos, hεflt, m, hm, σ, hσ, η, hη, δ₀, hδ₀, C, hC, ?_⟩
    intro δ hδpos hδle T V hcwa hst
    have hδle₂ : δ ≤ δ₂ := (hδle.trans (min_le_left _ _)).trans (min_le_left _ _)
    have hδle₃ : δ ≤ δ₃ := (hδle.trans (min_le_left _ _)).trans (min_le_right _ _)
    have hδle1 : δ ≤ 1 := hδle.trans (min_le_right _ _)
    rcases hcwa with ⟨hVmeas, hTne, hTbd, hTsep, hTcard, hTwolff, hTshade⟩
    let tube : Direction 3 × Space 3 → Set (Space 3) := fun p =>
      {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1, dist x (p.2 + t • (p.1 : Space 3)) ≤ δ}
    let f : Space 3 → ℝ≥0∞ := fun x => ∑ p ∈ T, (tube p).indicator (1 : Space 3 → ℝ≥0∞) x
    let Vp : Set (Space 3) := {x ∈ V | ∃ n : Direction 3,
      (T.filter fun p => x ∈ tube p).card ≤
        8 * (T.filter fun p => x ∈ tube p ∧ |⟪(p.1 : Space 3), (n : Space 3)⟫| ≤ δ ^ α).card}
    have hVp_meas : MeasurableSet Vp := measurableSet_planySet δ (δ ^ α) T V hVmeas
    have hVp_sub : Vp ⊆ V := fun _ hx => hx.1
    have htotal : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2)) ≤ ∫⁻ x in V, f x := by
      have hsum : ∫⁻ x in V, f x = ∑ p ∈ T, volume (tube p ∩ V) := by
        dsimp [f]
        rw [lintegral_finsetSum T (f := fun p x => (tube p).indicator (1 : Space 3 → ℝ≥0∞) x)
          (fun p _ => measurable_const.indicator (measurableSet_tube δ p))]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [lintegral_indicator_one (measurableSet_tube δ p),
          Measure.restrict_apply (measurableSet_tube δ p)]
      rw [hsum]
      have hcard_mul : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2)) =
          ∑ _p ∈ T, ENNReal.ofReal (δ ^ η * δ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      rw [hcard_mul]
      exact Finset.sum_le_sum fun p hp => hTshade p hp
    have hsplit : ∫⁻ x in V, f x = (∫⁻ x in Vp, f x) + (∫⁻ x in V \ Vp, f x) := by
      calc ∫⁻ x in V, f x
          = ∫⁻ x in Vp ∪ (V \ Vp), f x := by rw [Set.union_sdiff_cancel hVp_sub]
        _ = (∫⁻ x in Vp, f x) + (∫⁻ x in V \ Vp, f x) :=
            lintegral_union (hVmeas.diff hVp_meas) disjoint_sdiff_self_right
    have hhalf_or : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤ (∫⁻ x in Vp, f x) ∨
        ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) ≤ (∫⁻ x in V \ Vp, f x) := by
      by_contra hboth
      push Not at hboth
      have hadd : (∫⁻ x in Vp, f x) + (∫⁻ x in V \ Vp, f x) <
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) +
          ENNReal.ofReal ((T.card : ℝ) * (δ ^ η * δ ^ 2) / 2) :=
        ENNReal.add_lt_add hboth.1 hboth.2
      rw [← hsplit, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hadd
      have hring : (T.card : ℝ) * (δ ^ η * δ ^ 2) / 2 +
          (T.card : ℝ) * (δ ^ η * δ ^ 2) / 2 = (T.card : ℝ) * (δ ^ η * δ ^ 2) := by ring
      rw [hring] at hadd
      exact not_lt_of_ge htotal hadd
    rcases hhalf_or with hpl | hnpl
    · have hneg : δ ^ (-η) ≤ δ ^ (-η₃) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by dsimp [η]; linarith [min_le_right η₂ η₃])
      have hpos : δ ^ η₃ ≤ δ ^ η :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (min_le_right _ _)
      have hcard₃ : (T.card : ℝ) ≤ δ ^ (-η₃) / δ ^ 2 :=
        hTcard.trans (div_le_div_of_nonneg_right hneg (sq_nonneg δ))
      have hwolff₃ : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂,
          0 < a₀ → 0 < a₁ → 0 < a₂ → ∀ T' ⊆ T, (∀ p ∈ T', tube p ⊆
            (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
            (T'.card : ℝ) ≤ δ ^ (-η₃) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
        intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
        refine (hTwolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hneg (by positivity)) (Nat.cast_nonneg _)
      have hshade₃ : ∀ p ∈ T, ENNReal.ofReal (δ ^ η₃ * δ ^ 2) ≤ volume (tube p ∩ V) := by
        intro p hp
        exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpos (sq_nonneg δ))).trans
          (hTshade p hp)
      have hst₃ : ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m₃,
          let ρ := δ ^ ((k : ℝ) / (m₃ : ℝ))
          ∃ Q : Finset (Direction 3 × Space 3),
            (Q.card : ℝ) ≤ δ ^ (-σ₃) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q,
              tube p ⊆ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
                dist x (q.2 + t • (q.1 : Space 3)) ≤ ρ} :=
        sticky_of_mul_left (by omega : 0 < m₂) hδpos hδle1 (min_le_right σ₂ σ₃) hst
      have hpl₃ : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η₃ * δ ^ 2) / 2) ≤ ∫⁻ x in Vp, f x := by
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) hpl
        have hnn : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
        have hmul : (T.card : ℝ) * (δ ^ η₃ * δ ^ 2) ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpos (sq_nonneg δ)) hnn
        linarith
      have hvol : ENNReal.ofReal (C₃ * δ ^ ε₃) ≤ volume V :=
        hplany δ hδpos hδle₃ T V ⟨hVmeas, hTne, hTbd, hTsep, hcard₃, hwolff₃, hshade₃⟩ hst₃ hpl₃
      have hpow : δ ^ εf ≤ δ ^ ε₃ :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (le_max_right _ _)
      have hmul : C * δ ^ εf ≤ C₃ * δ ^ ε₃ :=
        mul_le_mul (min_le_right _ _) hpow (Real.rpow_nonneg hδpos.le _) hC₃.le
      exact (ENNReal.ofReal_le_ofReal hmul).trans hvol
    · have hneg : δ ^ (-η) ≤ δ ^ (-η₂) :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (by dsimp [η]; linarith [min_le_left η₂ η₃])
      have hpos : δ ^ η₂ ≤ δ ^ η :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (min_le_left _ _)
      have hcard₂ : (T.card : ℝ) ≤ δ ^ (-η₂) / δ ^ 2 :=
        hTcard.trans (div_le_div_of_nonneg_right hneg (sq_nonneg δ))
      have hwolff₂ : ∀ (U : Space 3 ≃ₗᵢ[ℝ] Space 3) x₀ a₀ a₁ a₂,
          0 < a₀ → 0 < a₁ → 0 < a₂ → ∀ T' ⊆ T, (∀ p ∈ T', tube p ⊆
            (fun z => U z + x₀) '' {z | z 0 ∈ Icc 0 a₀ ∧ z 1 ∈ Icc 0 a₁ ∧ z 2 ∈ Icc 0 a₂}) →
            (T'.card : ℝ) ≤ δ ^ (-η₂) * (a₀ * a₁ * a₂) * (T.card : ℝ) := by
        intro U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in
        refine (hTwolff U x₀ a₀ a₁ a₂ ha₀ ha₁ ha₂ T' hT'sub hT'in).trans ?_
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hneg (by positivity)) (Nat.cast_nonneg _)
      have hshade₂ : ∀ p ∈ T, ENNReal.ofReal (δ ^ η₂ * δ ^ 2) ≤ volume (tube p ∩ V) := by
        intro p hp
        exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpos (sq_nonneg δ))).trans
          (hTshade p hp)
      have hst₂ : ∃ T₀ ⊆ T, (T.card : ℝ) / 2 ≤ (T₀.card : ℝ) ∧ ∀ k ∈ Finset.Ioo 0 m₂,
          let ρ := δ ^ ((k : ℝ) / (m₂ : ℝ))
          ∃ Q : Finset (Direction 3 × Space 3),
            (Q.card : ℝ) ≤ δ ^ (-σ₂) / ρ ^ 2 ∧ ∀ p ∈ T₀, ∃ q ∈ Q,
              tube p ⊆ {x : Space 3 | ∃ t ∈ Icc (0 : ℝ) 1,
                dist x (q.2 + t • (q.1 : Space 3)) ≤ ρ} :=
        sticky_of_mul_right (by omega : 0 < m₃) hδpos hδle1 (min_le_left σ₂ σ₃) hst
      have hnpl₂ : ENNReal.ofReal ((T.card : ℝ) * (δ ^ η₂ * δ ^ 2) / 2) ≤
          ∫⁻ x in V \ Vp, f x := by
        refine le_trans (ENNReal.ofReal_le_ofReal ?_) hnpl
        have hnn : 0 ≤ (T.card : ℝ) := Nat.cast_nonneg _
        have hmul : (T.card : ℝ) * (δ ^ η₂ * δ ^ 2) ≤ (T.card : ℝ) * (δ ^ η * δ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpos (sq_nonneg δ)) hnn
        linarith
      have hvol : ENNReal.ofReal (C₂ * δ ^ ε₂) ≤ volume V :=
        hnonplany δ hδpos hδle₂ T V ⟨hVmeas, hTne, hTbd, hTsep, hcard₂, hwolff₂, hshade₂⟩ hst₂
          hnpl₂
      have hpow : δ ^ εf ≤ δ ^ ε₂ :=
        Real.rpow_le_rpow_of_exponent_ge hδpos hδle1 (le_max_left _ _)
      have hmul : C * δ ^ εf ≤ C₂ * δ ^ ε₂ :=
        mul_le_mul (min_le_left _ _) hpow (Real.rpow_nonneg hδpos.le _) hC₂.le
      exact (ENNReal.ofReal_le_ofReal hmul).trans hvol

end OMA.R_mo_379489_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
