import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Almost sure existence and uniqueness of the hard-disk flow

Credit: @bigdegenenergy

1. A one-step billiard map with a bad set of volume of order delta squared (`OneStep`).
2. Iteration gives a jointly measurable flow, Lebesgue almost everywhere (`FlowGlue`).
3. A radial Fubini argument transfers null sets to the velocity sphere (`RadialSplit`).
4. Two nonsingular trajectories with the same start agree, so the flow value is unique.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped InnerProductSpace ENNReal

private def OneStep : Prop :=
  ∀ (n : ℕ) (R : Fin 2 → ℝ) (ε M : ℝ),
    0 < n → (∀ d, 2 * ε < R d) → 0 < ε → 0 < M →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ (G : Set (Config n × Config n))
          (Ψ : Config n × Config n → Config n × Config n)
          (γ : ℝ × (Config n × Config n) → Config n),
          MeasurableSet G ∧ Measurable Ψ ∧ Measurable γ ∧
          (∀ z ∈ G,
            ((∀ i d, |(Ψ z).1 (i, d)| < R d - ε) ∧
              (∀ i j, i ≠ j → ε ^ 2 < separationSq (Ψ z).1 i j) ∧
              ‖(Ψ z).2‖ < M) ∧
            (∃ (m : ℕ) (t : Fin (m + 2) → ℝ) (q : Fin (m + 2) → Config n)
              (w : Fin (m + 1) → Config n),
              StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (m + 1)) = δ ∧
              q 0 = z.1 ∧ q (Fin.last (m + 1)) = (Ψ z).1 ∧
              w 0 = z.2 ∧ w (Fin.last m) = (Ψ z).2 ∧
              (∀ k : Fin (m + 1),
                q k.succ = q k.castSucc + (t k.succ - t k.castSucc) • w k ∧
                  ∀ s ∈ Icc (t k.castSucc) (t k.succ),
                    Admissible R ε (q k.castSucc + (s - t k.castSucc) • w k)) ∧
              ∀ k : Fin m, ∃ u : Config n,
                IsContactNormal R ε (q k.castSucc.succ) u ∧
                ⟪w k.castSucc, u⟫_ℝ ≠ 0 ∧
                (∀ u', IsContactNormal R ε (q k.castSucc.succ) u' →
                  ∃ c : ℝ, u' = c • u) ∧
                w k.succ = w k.castSucc - (2 * ⟪w k.castSucc, u⟫_ℝ / ‖u‖ ^ 2) • u) ∧
            (∀ s ∈ Ioc 0 δ, Reaches R ε s z.1 z.2 (γ (s, z)))) ∧
          (∀ E : Set (Config n × Config n), MeasurableSet E →
            volume (G ∩ Ψ ⁻¹' E) ≤ volume E) ∧
          volume ({z : Config n × Config n |
            ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
              (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧ ‖z.2‖ < M} \ G) ≤
            ENNReal.ofReal (C * δ ^ 2)

private def ThinBoundary : Prop :=
  ∀ (n : ℕ) (R : Fin 2 → ℝ) (ε : ℝ),
    volume {x : Config n | Admissible R ε x ∧
      ¬ ((∀ i d, |x (i, d)| < R d - ε) ∧
        ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j)} = 0

section

namespace StepSplit

open OMA.S_mo_463063
open Set MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

/-- Hypothesis 1: 4D relative-coordinate pair-collision Liouville theorem and time-reversal involution. -/
def H1 : Prop :=
  ∀ (ε δ : ℝ), 0 < ε → 0 < δ →
    ∀ (r2 w2 rwDot disc tau : (Fin 4 → ℝ) → ℝ)
      (U : Set (Fin 4 → ℝ)) (psi J : (Fin 4 → ℝ) → (Fin 4 → ℝ)),
      (∀ p, r2 p = p 0 ^ 2 + p 1 ^ 2) →
      (∀ p, w2 p = p 2 ^ 2 + p 3 ^ 2) →
      (∀ p, rwDot p = p 0 * p 2 + p 1 * p 3) →
      (∀ p, disc p = (rwDot p) ^ 2 - w2 p * (r2 p - ε ^ 2)) →
      (∀ p, tau p = (-rwDot p - Real.sqrt (disc p)) / w2 p) →
      U = {p | ε ^ 2 < r2 p ∧ rwDot p < 0 ∧ 0 < disc p ∧ tau p < δ} →
      (∀ p, psi p =
        let τ := tau p
        let rtx := p 0 + τ * p 2
        let rty := p 1 + τ * p 3
        let dwt := p 2 * rtx + p 3 * rty
        let wpx := p 2 - (2 * dwt / ε ^ 2) * rtx
        let wpy := p 3 - (2 * dwt / ε ^ 2) * rty
        ![rtx + (δ - τ) * wpx, rty + (δ - τ) * wpy, wpx, wpy]) →
      (∀ p, J p = ![p 0, p 1, -p 2, -p 3]) →
      (∀ p ∈ U, J (psi p) ∈ U ∧ J (psi (J (psi p))) = p) ∧
      (∀ A : Set (Fin 4 → ℝ), MeasurableSet A → A ⊆ U →
        MeasurableSet (psi '' A) ∧ volume (psi '' A) = volume A)

/-- Hypothesis 2: `O(delta^2)` Lebesgue measure bound on the two-constraint neighborhood. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Fin 2 → ℝ) (ε M : ℝ),
    0 < n → (∀ d, 2 * ε < R d) → 0 < ε → 0 < M →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        let near : ((Fin n × Fin 2 × Bool) ⊕ {p : Fin n × Fin n // p.1 < p.2}) → Set (Config n) :=
          fun c => match c with
            | Sum.inl (i, d, b) => {x | R d - ε - 2 * δ * M ≤ (if b then (1 : ℝ) else -1) * x (i, d)}
            | Sum.inr ⟨(i, j), _⟩ => {x | separationSq x i j ≤ (ε + 4 * δ * M) ^ 2}
        let TwoNear : Set (Config n) :=
          ⋃ c₁, ⋃ c₂, ⋃ (_ : c₁ ≠ c₂), near c₁ ∩ near c₂
        volume {z : Config n × Config n |
          ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
            (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧
          ‖z.2‖ < M ∧ z.1 ∈ TwoNear} ≤ ENNReal.ofReal (C * δ ^ 2)

/-- Hypothesis 3: One-step single-collision piecewise flow, trajectory validity, injectivity, and null boundaries. -/
def H3 : Prop :=
  ∀ (n : ℕ) (R : Fin 2 → ℝ) (ε M δ : ℝ), 0 < n → (∀ d, 2 * ε < R d) → 0 < ε → 0 < M → 0 < δ →
  let I := (Fin n × Fin 2 × Bool) ⊕ {p : Fin n × Fin n // p.1 < p.2}
  let near : I → Set (Config n) := fun
    | .inl (i, d, b) => {x | R d - ε - 2 * δ * M ≤ (if b then 1 else -1) * x (i, d)}
    | .inr ⟨(i, j), _⟩ => {x | separationSq x i j ≤ (ε + 4 * δ * M) ^ 2}
  let Op := {z : Config n × Config n | ((∀ i d, |z.1 (i, d)| < R d - ε) ∧ ∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j) ∧ ‖z.2‖ < M}
  ∃ (G0 : Set (Config n × Config n)) (Gc : I → Set (Config n × Config n))
    (Ψ : Config n × Config n → Config n × Config n) (γ : ℝ × (Config n × Config n) → Config n),
    MeasurableSet G0 ∧ (∀ c, MeasurableSet (Gc c)) ∧ Measurable Ψ ∧ Measurable γ ∧
    (∀ c, Disjoint G0 (Gc c)) ∧ Pairwise (fun a b => Disjoint (Gc a) (Gc b)) ∧ InjOn Ψ (G0 ∪ ⋃ c, Gc c) ∧
    (∀ z ∈ G0, Ψ z = (z.1 + δ • z.2, z.2) ∧ Ψ z ∈ Op ∧ (∀ s ∈ Icc 0 δ, Admissible R ε (z.1 + s • z.2)) ∧
      ∀ s ∈ Ioc 0 δ, Reaches R ε s z.1 z.2 (γ (s, z))) ∧
    (∀ c, ∀ z ∈ Gc c, z ∈ Op ∧ Ψ z ∈ Op ∧ (∀ s ∈ Ioc 0 δ, Reaches R ε s z.1 z.2 (γ (s, z))) ∧
      ∃ τ ∈ Ioo 0 δ, ∃ u : Config n,
        let q := z.1 + τ • z.2; let w := z.2 - (2 * ⟪z.2, u⟫_ℝ / ‖u‖ ^ 2) • u
        Ψ z = (q + (δ - τ) • w, w) ∧ IsContactNormal R ε q u ∧ ⟪z.2, u⟫_ℝ ≠ 0 ∧
        (∀ u', IsContactNormal R ε q u' → ∃ a : ℝ, u' = a • u) ∧
        (∀ s ∈ Icc 0 τ, Admissible R ε (z.1 + s • z.2)) ∧ (∀ s ∈ Icc τ δ, Admissible R ε (q + (s - τ) • w)) ∧
        match c with
        | .inl (i, d, b) => (if b then 1 else -1) * q (i, d) = R d - ε ∧ ∀ p, u p = if p = (i, d) then 1 else 0
        | .inr p => separationSq q p.1.1 p.1.2 = ε ^ 2 ∧ ⟪z.2, u⟫_ℝ < 0 ∧
            ∀ k, u k = if k.1 = p.1.1 then q (p.1.1, k.2) - q (p.1.2, k.2) else if k.1 = p.1.2 then q (p.1.2, k.2) - q (p.1.1, k.2) else 0) ∧
    volume ((Op \ (G0 ∪ ⋃ c, Gc c)) \ ((⋃ c₁, ⋃ c₂, ⋃ (_ : c₁ ≠ c₂), near c₁ ∩ near c₂) ×ˢ univ)) = 0

section Helpers

private abbrev Constraint (n : ℕ) := (Fin n × Fin 2 × Bool) ⊕ {p : Fin n × Fin n // p.1 < p.2}

private noncomputable def r2 (p : Fin 4 → ℝ) : ℝ := p 0 ^ 2 + p 1 ^ 2
private noncomputable def w2 (p : Fin 4 → ℝ) : ℝ := p 2 ^ 2 + p 3 ^ 2
private noncomputable def rwDot (p : Fin 4 → ℝ) : ℝ := p 0 * p 2 + p 1 * p 3
private noncomputable def disc4D (ε : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (rwDot p) ^ 2 - w2 p * (r2 p - ε ^ 2)
private noncomputable def tau4D (ε : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (-rwDot p - Real.sqrt (disc4D ε p)) / w2 p

private def U4D (ε δ : ℝ) : Set (Fin 4 → ℝ) :=
  {p | ε ^ 2 < r2 p ∧ rwDot p < 0 ∧ 0 < disc4D ε p ∧ tau4D ε p < δ}

private noncomputable def psi4D (ε δ : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let τ := tau4D ε p
  let rtx := p 0 + τ * p 2
  let rty := p 1 + τ * p 3
  let dwt := p 2 * rtx + p 3 * rty
  let wpx := p 2 - (2 * dwt / ε ^ 2) * rtx
  let wpy := p 3 - (2 * dwt / ε ^ 2) * rty
  ![rtx + (δ - τ) * wpx, rty + (δ - τ) * wpy, wpx, wpy]

private def J4D (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![p 0, p 1, -p 2, -p 3]

private lemma measurable_r2 : Measurable r2 :=
  ((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)

private lemma measurable_w2 : Measurable w2 :=
  ((measurable_pi_apply 2).pow_const 2).add ((measurable_pi_apply 3).pow_const 2)

private lemma measurable_rwDot : Measurable rwDot :=
  ((measurable_pi_apply 0).mul (measurable_pi_apply 2)).add
    ((measurable_pi_apply 1).mul (measurable_pi_apply 3))

private lemma measurable_disc4D (ε : ℝ) : Measurable (disc4D ε) :=
  (measurable_rwDot.pow_const 2).sub (measurable_w2.mul (measurable_r2.sub measurable_const))

private lemma measurable_tau4D (ε : ℝ) : Measurable (tau4D ε) :=
  (measurable_rwDot.neg.sub ((measurable_disc4D ε).sqrt)).div measurable_w2

private lemma measurable_psi4D (ε δ : ℝ) : Measurable (psi4D ε δ) := by
  have hτ := measurable_tau4D ε
  have hrtx : Measurable (fun p : Fin 4 → ℝ => p 0 + tau4D ε p * p 2) :=
    (measurable_pi_apply 0).add (hτ.mul (measurable_pi_apply 2))
  have hrty : Measurable (fun p : Fin 4 → ℝ => p 1 + tau4D ε p * p 3) :=
    (measurable_pi_apply 1).add (hτ.mul (measurable_pi_apply 3))
  have hdwt : Measurable (fun p : Fin 4 → ℝ => p 2 * (p 0 + tau4D ε p * p 2) + p 3 * (p 1 + tau4D ε p * p 3)) :=
    ((measurable_pi_apply 2).mul hrtx).add ((measurable_pi_apply 3).mul hrty)
  have hwpx : Measurable (fun p : Fin 4 → ℝ =>
      p 2 - (2 * (p 2 * (p 0 + tau4D ε p * p 2) + p 3 * (p 1 + tau4D ε p * p 3)) / ε ^ 2) * (p 0 + tau4D ε p * p 2)) :=
    (measurable_pi_apply 2).sub (((measurable_const.mul hdwt).div measurable_const).mul hrtx)
  have hwpy : Measurable (fun p : Fin 4 → ℝ =>
      p 3 - (2 * (p 2 * (p 0 + tau4D ε p * p 2) + p 3 * (p 1 + tau4D ε p * p 3)) / ε ^ 2) * (p 1 + tau4D ε p * p 3)) :=
    (measurable_pi_apply 3).sub (((measurable_const.mul hdwt).div measurable_const).mul hrty)
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i
  · exact hrtx.add ((measurable_const.sub hτ).mul hwpx)
  · exact hrty.add ((measurable_const.sub hτ).mul hwpy)
  · exact hwpx
  · exact hwpy

private lemma measurableSet_U4D (ε δ : ℝ) : MeasurableSet (U4D ε δ) :=
  (measurableSet_lt measurable_const measurable_r2).inter
    ((measurableSet_lt measurable_rwDot measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_disc4D ε)).inter
        (measurableSet_lt (measurable_tau4D ε) measurable_const)))

private lemma measurable_J4D : Measurable J4D := by
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i
  · exact measurable_pi_apply 0
  · exact measurable_pi_apply 1
  · exact (measurable_pi_apply 2).neg
  · exact (measurable_pi_apply 3).neg

private lemma volume_conj_cle
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    (L : E ≃L[ℝ] F) {f : F → F} {A : Set E}
    (hvol : volume (f '' (L '' A)) = volume (L '' A))
    (hmeas_A : MeasurableSet A) (hmeas_img : MeasurableSet (f '' (L '' A))) :
    MeasurableSet ((L.symm ∘ f ∘ L) '' A) ∧ volume ((L.symm ∘ f ∘ L) '' A) = volume A := by
  have hhaar : (volume.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  have hsmul := Measure.isAddLeftInvariant_eq_smul (volume.map L) (volume : Measure F)
  set c : ℝ≥0 := Measure.addHaarScalarFactor (volume.map L) (volume : Measure F)
  have hvol_eq : ∀ S : Set E, MeasurableSet S →
      volume S = (c : ℝ≥0∞) * volume (L '' S) := by
    intro S hS
    have hLS : MeasurableSet (L '' S) := L.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
    have h1 : (volume.map L) (L '' S) = volume S := by
      rw [Measure.map_apply L.continuous.measurable hLS, Set.preimage_image_eq S L.injective]
    calc volume S = (volume.map L) (L '' S) := h1.symm
      _ = (c • (volume : Measure F)) (L '' S) := by rw [hsmul]
      _ = (c : ℝ≥0∞) * volume (L '' S) := rfl
  have himg_eq : (L.symm ∘ f ∘ L) '' A = L.symm '' (f '' (L '' A)) := by
    ext x; simp [Set.mem_image]
  have hmeas_res : MeasurableSet ((L.symm ∘ f ∘ L) '' A) := by
    rw [himg_eq]
    exact L.symm.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hmeas_img
  refine ⟨hmeas_res, ?_⟩
  rw [hvol_eq _ hmeas_res, hvol_eq A hmeas_A, himg_eq]
  have hLL : L '' (L.symm '' (f '' (L '' A))) = f '' (L '' A) := by
    ext y; simp
  rw [hLL, hvol]

private lemma volume_conj_cle_prod
    {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [MeasureSpace E₁] [BorelSpace E₁] [(volume : Measure E₁).IsAddHaarMeasure]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    [MeasureSpace E₂] [BorelSpace E₂] [(volume : Measure E₂).IsAddHaarMeasure]
    (L : E ≃L[ℝ] (E₁ × E₂)) {f : E₁ × E₂ → E₁ × E₂} {A : Set E}
    (hvol : volume (f '' (L '' A)) = volume (L '' A))
    (hmeas_A : MeasurableSet A) (hmeas_img : MeasurableSet (f '' (L '' A))) :
    MeasurableSet ((L.symm ∘ f ∘ L) '' A) ∧ volume ((L.symm ∘ f ∘ L) '' A) = volume A := by
  haveI : BorelSpace (E₁ × E₂) := Prod.borelSpace
  haveI : (volume : Measure (E₁ × E₂)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  exact volume_conj_cle L hvol hmeas_A hmeas_img

private noncomputable def freeFlightEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (δ : ℝ) : (E × E) ≃ᵐ (E × E) where
  toFun z := (z.1 + δ • z.2, z.2)
  invFun z := (z.1 - δ • z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := (measurable_fst.add (measurable_const.smul measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (measurable_const.smul measurable_snd)).prodMk measurable_snd

private lemma measurePreserving_freeFlightEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (δ : ℝ) :
    MeasurePreserving (freeFlightEquiv (E := E) δ) volume volume := by
  have hmeas : Measurable (freeFlightEquiv (E := E) δ) := (freeFlightEquiv δ).measurable
  refine ⟨hmeas, ?_⟩
  refine Measure.ext fun S hS => ?_
  rw [Measure.map_apply hmeas hS]
  change (volume.prod volume) ((freeFlightEquiv (E := E) δ) ⁻¹' S) = (volume.prod volume) S
  rw [Measure.prod_apply_symm (hS.preimage hmeas), Measure.prod_apply_symm hS]
  refine lintegral_congr fun v => ?_
  have hpre : (fun x : E => (x, v)) ⁻¹' ((freeFlightEquiv (E := E) δ) ⁻¹' S) =
      (fun x : E => x + δ • v) ⁻¹' ((fun x : E => (x, v)) ⁻¹' S) := by ext x; rfl
  rw [hpre]
  exact (measurePreserving_add_right volume (δ • v)).measure_preimage
    (hS.preimage measurable_prodMk_right).nullMeasurableSet

private lemma volume_prod_map_psi
    {E₁ E₂ : Type*} [MeasureSpace E₁] [MeasureSpace E₂]
    [SigmaFinite (volume : Measure E₁)] [SigmaFinite (volume : Measure E₂)]
    {U : Set E₁} {ψ ψ_inv : E₁ → E₁} {F₂ : E₂ ≃ᵐ E₂}
    (hU_meas : MeasurableSet U) (hψi_meas : Measurable ψ_inv)
    (hψ_vol : ∀ A, MeasurableSet A → A ⊆ U → MeasurableSet (ψ '' A) ∧ volume (ψ '' A) = volume A)
    (hψ_left : ∀ x ∈ U, ψ_inv (ψ x) = x)
    (hψ_img_U : ∀ y, y ∈ ψ '' U → ψ_inv y ∈ U ∧ ψ (ψ_inv y) = y)
    (hF₂_mp : MeasurePreserving F₂ volume volume)
    {S : Set (E₁ × E₂)} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ U ×ˢ (univ : Set E₂)) :
    MeasurableSet (Prod.map ψ F₂ '' S) ∧ volume (Prod.map ψ F₂ '' S) = volume S := by
  have hVU_meas : MeasurableSet (ψ '' U) := (hψ_vol U hU_meas Subset.rfl).1
  have himg_eq : Prod.map ψ F₂ '' S =
      ((ψ '' U) ×ˢ (univ : Set E₂)) ∩ (Prod.map ψ_inv F₂.symm) ⁻¹' S := by
    ext ⟨y₁, y₂⟩
    constructor
    · rintro ⟨⟨x₁, x₂⟩, hxS, hxy⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at hxy
      obtain ⟨rfl, rfl⟩ := hxy
      have hxU : x₁ ∈ U := (hS_sub hxS).1
      refine ⟨⟨⟨x₁, hxU, rfl⟩, trivial⟩, ?_⟩
      simpa [mem_preimage, Prod.map_apply, hψ_left x₁ hxU] using hxS
    · rintro ⟨⟨hy₁, _⟩, hyS⟩
      obtain ⟨_, hψy⟩ := hψ_img_U y₁ hy₁
      exact ⟨(ψ_inv y₁, F₂.symm y₂), hyS, by simp [Prod.map_apply, hψy]⟩
  have hmeas_img : MeasurableSet (Prod.map ψ F₂ '' S) := by
    rw [himg_eq]
    exact (hVU_meas.prod MeasurableSet.univ).inter
      (hS_meas.preimage (hψi_meas.prodMap F₂.symm.measurable))
  refine ⟨hmeas_img, ?_⟩
  change (volume.prod volume) (Prod.map ψ F₂ '' S) = (volume.prod volume) S
  rw [Measure.prod_apply_symm hmeas_img, Measure.prod_apply_symm hS_meas]
  have hslice : ∀ y₂ : E₂,
      volume ((fun y₁ => (y₁, y₂)) ⁻¹' (Prod.map ψ F₂ '' S)) =
      volume ((fun x₁ => (x₁, F₂.symm y₂)) ⁻¹' S) := by
    intro y₂
    have hA_meas : MeasurableSet ((fun x₁ => (x₁, F₂.symm y₂)) ⁻¹' S) :=
      hS_meas.preimage measurable_prodMk_right
    have hA_sub : (fun x₁ => (x₁, F₂.symm y₂)) ⁻¹' S ⊆ U := fun x₁ hx => (hS_sub hx).1
    have hseq : (fun y₁ => (y₁, y₂)) ⁻¹' (Prod.map ψ F₂ '' S) =
        ψ '' ((fun x₁ => (x₁, F₂.symm y₂)) ⁻¹' S) := by
      ext y₁
      constructor
      · rintro ⟨⟨x₁, x₂⟩, hxS, hxy⟩
        simp only [Prod.map_apply, Prod.mk.injEq] at hxy
        obtain ⟨rfl, rfl⟩ := hxy
        exact ⟨x₁, by simpa using hxS, rfl⟩
      · rintro ⟨x₁, hxS, rfl⟩
        exact ⟨(x₁, F₂.symm y₂), hxS, by simp [Prod.map_apply]⟩
    rw [hseq, (hψ_vol _ hA_meas hA_sub).2]
  simp_rw [hslice]
  have hsymm_mp : MeasurePreserving F₂.symm volume volume := hF₂_mp.symm F₂
  exact hsymm_mp.lintegral_comp_emb F₂.symm.measurableEmbedding
    (fun x₂ => volume ((fun x₁ => (x₁, x₂)) ⁻¹' S))

private noncomputable def flipCoord {n : ℕ} (i : Fin n) (d : Fin 2) : Config n ≃ₗᵢ[ℝ] Config n where
  toFun x := WithLp.toLp 2 (fun p => if p = (i, d) then -x p else x p)
  invFun x := WithLp.toLp 2 (fun p => if p = (i, d) then -x p else x p)
  left_inv x := by ext p; by_cases h : p = (i, d) <;> simp [h]
  right_inv x := by ext p; by_cases h : p = (i, d) <;> simp [h]
  map_add' x y := by ext p; by_cases h : p = (i, d) <;> simp [h]; ring
  map_smul' c x := by ext p; by_cases h : p = (i, d) <;> simp [h]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p = (i, d) <;> simp [h]

private noncomputable def wallNormal {n : ℕ} (i : Fin n) (d : Fin 2) : Config n :=
  WithLp.toLp 2 (fun p : Fin n × Fin 2 => if p = (i, d) then (1 : ℝ) else 0)

private noncomputable def Phi0 {n : ℕ} (δ : ℝ) (z : Config n × Config n) : Config n × Config n :=
  (z.1 + δ • z.2, z.2)

private noncomputable def PhiWall {n : ℕ} (R : Fin 2 → ℝ) (ε δ : ℝ) (i : Fin n) (d : Fin 2) (b : Bool)
    (z : Config n × Config n) : Config n × Config n :=
  let a := (if b then (1 : ℝ) else -1) * (R d - ε)
  let v' := flipCoord i d z.2
  (flipCoord i d z.1 + δ • v' + (2 * a) • wallNormal i d, v')

private def relVec {n : ℕ} (i j : Fin n) (z : Config n × Config n) : Fin 4 → ℝ :=
  ![z.1 (i, 0) - z.1 (j, 0), z.1 (i, 1) - z.1 (j, 1),
    z.2 (i, 0) - z.2 (j, 0), z.2 (i, 1) - z.2 (j, 1)]

private noncomputable def pairNormal {n : ℕ} (x : Config n) (i j : Fin n) : Config n :=
  WithLp.toLp 2 (fun p : Fin n × Fin 2 =>
    if p.1 = i then x (i, p.2) - x (j, p.2)
    else if p.1 = j then x (j, p.2) - x (i, p.2) else 0)

private noncomputable def PhiPair {n : ℕ} (ε δ : ℝ) (i j : Fin n) (z : Config n × Config n) :
    Config n × Config n :=
  let τ := tau4D ε (relVec i j z)
  let qτ := z.1 + τ • z.2
  let u := pairNormal qτ i j
  let w₁ := z.2 - (2 * ⟪z.2, u⟫_ℝ / (2 * ε ^ 2)) • u
  (qτ + (δ - τ) • w₁, w₁)

private lemma inner_wallNormal {n : ℕ} (v : Config n) (i : Fin n) (d : Fin 2) :
    ⟪v, wallNormal i d⟫_ℝ = v (i, d) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, wallNormal, Finset.sum_ite_eq']

private lemma norm_sq_wallNormal {n : ℕ} (i : Fin n) (d : Fin 2) :
    ‖wallNormal i d‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [wallNormal]

private lemma inner_pairNormal {n : ℕ} (x v : Config n) {i j : Fin n} (hij : i ≠ j) :
    ⟪v, pairNormal x i j⟫_ℝ = ∑ d : Fin 2, (v (i, d) - v (j, d)) * (x (i, d) - x (j, d)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, pairNormal]
  rw [Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [hij.symm, ↓reduceIte]
  have hz : ∑ k ∈ (Finset.univ.erase i).erase j,
      ∑ d : Fin 2, (if k = i then x (i, d) - x (j, d)
        else if k = j then x (j, d) - x (i, d) else 0) * v (k, d) = 0 := by
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun d _ => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [hki, hkj]
  rw [hz, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by ring

private lemma norm_sq_pairNormal {n : ℕ} (x : Config n) {i j : Fin n} (hij : i ≠ j) :
    ‖pairNormal x i j‖ ^ 2 = 2 * separationSq x i j := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hz : ∑ k ∈ (Finset.univ.erase i).erase j,
      ∑ d : Fin 2, ‖pairNormal x i j (k, d)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun d _ => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [pairNormal, hki, hkj]
  rw [hz, add_zero, separationSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [pairNormal, Real.norm_eq_abs, sq_abs, hij.symm, ↓reduceIte]
  ring

private lemma separationSq_add_smul {n : ℕ} (x v : Config n) (i j : Fin n) (s : ℝ) :
    separationSq (x + s • v) i j =
      r2 (relVec i j (x, v)) + 2 * s * rwDot (relVec i j (x, v)) + s ^ 2 * w2 (relVec i j (x, v)) := by
  simp only [separationSq, Fin.sum_univ_two, r2, rwDot, w2, relVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue]
  ring

private lemma pair_collision_eq_PhiPair {n : ℕ} {ε δ τ : ℝ} {i j : Fin n} (hij : i ≠ j)
    {z : Config n × Config n} (hr2 : ε ^ 2 < separationSq z.1 i j)
    (hτ : τ ∈ Ioo 0 δ)
    (hsep : separationSq (z.1 + τ • z.2) i j = ε ^ 2)
    (hneg : ⟪z.2, pairNormal (z.1 + τ • z.2) i j⟫_ℝ < 0) :
    relVec i j z ∈ U4D ε δ ∧ τ = tau4D ε (relVec i j z) := by
  set rv := relVec i j z
  have hr2' : ε ^ 2 < r2 rv := by
    simpa [separationSq, Fin.sum_univ_two, r2, rv, relVec] using hr2
  have hquad : r2 rv + 2 * τ * rwDot rv + τ ^ 2 * w2 rv = ε ^ 2 := by
    rw [← separationSq_add_smul]; exact hsep
  have hlin : rwDot rv + τ * w2 rv < 0 := by
    have h1 := inner_pairNormal (z.1 + τ • z.2) z.2 hij
    have h2 : ∑ d : Fin 2, (z.2 (i, d) - z.2 (j, d)) * ((z.1 + τ • z.2) (i, d) - (z.1 + τ • z.2) (j, d)) =
        rwDot rv + τ * w2 rv := by
      simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rwDot, w2, rv, relVec, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      ring
    linarith
  have hw2_nn : 0 ≤ w2 rv := by unfold w2; positivity
  have hrw_neg : rwDot rv < 0 := by nlinarith [hτ.1]
  have hw2_pos : 0 < w2 rv := by
    by_contra h; push_neg at h
    have hw0 : w2 rv = 0 := le_antisymm h hw2_nn
    have h2 : rv 2 = 0 := by unfold w2 at hw0; nlinarith [sq_nonneg (rv 2), sq_nonneg (rv 3)]
    have h3 : rv 3 = 0 := by unfold w2 at hw0; nlinarith [sq_nonneg (rv 2), sq_nonneg (rv 3)]
    unfold rwDot at hrw_neg; rw [h2, h3] at hrw_neg; linarith
  have hdisc_eq : disc4D ε rv = (rwDot rv + τ * w2 rv) ^ 2 := by
    have hid : (rwDot rv + τ * w2 rv) ^ 2 - disc4D ε rv =
        w2 rv * (r2 rv + 2 * τ * rwDot rv + τ ^ 2 * w2 rv - ε ^ 2) := by
      unfold disc4D; ring
    rw [hquad, sub_self, mul_zero] at hid
    linarith
  have hdisc_pos : 0 < disc4D ε rv := by rw [hdisc_eq]; nlinarith
  have htau_eq : tau4D ε rv = τ := by
    unfold tau4D
    rw [hdisc_eq, show (rwDot rv + τ * w2 rv) ^ 2 = (-(rwDot rv + τ * w2 rv)) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    field_simp [hw2_pos.ne']
    ring
  exact ⟨⟨hr2', hrw_neg, hdisc_pos, htau_eq.symm ▸ hτ.2⟩, htau_eq.symm⟩

private lemma volume_Phi0_image {n : ℕ} (δ : ℝ) {A : Set (Config n × Config n)} (hA : MeasurableSet A) :
    MeasurableSet (Phi0 δ '' A) ∧ volume (Phi0 δ '' A) = volume A := by
  let e := freeFlightEquiv (E := Config n) δ
  have he_eq : (e : Config n × Config n → Config n × Config n) = Phi0 δ := rfl
  have hmp : MeasurePreserving e volume volume := measurePreserving_freeFlightEquiv δ
  rw [← he_eq]
  have himg : e '' A = e.symm ⁻¹' A := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy => ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  refine ⟨e.measurableSet_image.mpr hA, ?_⟩
  rw [himg, (hmp.symm e).measure_preimage_emb e.symm.measurableEmbedding]

private lemma volume_PhiWall_image {n : ℕ} (R : Fin 2 → ℝ) (ε δ : ℝ) (i : Fin n) (d : Fin 2) (b : Bool)
    {A : Set (Config n × Config n)} (hA : MeasurableSet A) :
    MeasurableSet (PhiWall R ε δ i d b '' A) ∧ volume (PhiWall R ε δ i d b '' A) = volume A := by
  set a := (if b then (1 : ℝ) else -1) * (R d - ε)
  set c := (2 * a) • wallNormal i d
  let f1 : (Config n × Config n) ≃ᵐ (Config n × Config n) :=
    (flipCoord i d).toMeasurableEquiv.prodCongr (flipCoord i d).toMeasurableEquiv
  let f2 : (Config n × Config n) ≃ᵐ (Config n × Config n) := freeFlightEquiv δ
  let f3 : (Config n × Config n) ≃ᵐ (Config n × Config n) :=
    (MeasurableEquiv.addRight c).prodCongr (MeasurableEquiv.refl (Config n))
  have hmp1 : MeasurePreserving f1 volume volume :=
    (flipCoord i d).measurePreserving.prod (flipCoord i d).measurePreserving
  have hmp2 : MeasurePreserving f2 volume volume := measurePreserving_freeFlightEquiv δ
  have hmp3 : MeasurePreserving f3 volume volume :=
    (measurePreserving_add_right volume c).prod (MeasurePreserving.id volume)
  have hstep : ∀ (g : (Config n × Config n) ≃ᵐ (Config n × Config n)) (S : Set (Config n × Config n)),
      MeasurePreserving g volume volume → MeasurableSet S →
      MeasurableSet (g '' S) ∧ volume (g '' S) = volume S := by
    intro g S hmp hS
    refine ⟨g.measurableSet_image.mpr hS, ?_⟩
    have himg : g '' S = g.symm ⁻¹' S := by
      ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy => ⟨g.symm y, hy, g.apply_symm_apply y⟩⟩
    rw [himg, (hmp.symm g).measure_preimage_emb g.symm.measurableEmbedding]
  have hff : ∀ z : Config n × Config n, f3 (f2 (f1 z)) = PhiWall R ε δ i d b z := fun _ => rfl
  have hcomp : PhiWall R ε δ i d b '' A = f3 '' (f2 '' (f1 '' A)) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨f2 (f1 z), ⟨f1 z, ⟨z, hz, rfl⟩, rfl⟩, hff z⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨z, hz, (hff z).symm⟩
  rw [hcomp]
  obtain ⟨hm1, hv1⟩ := hstep f1 A hmp1 hA
  obtain ⟨hm2, hv2⟩ := hstep f2 (f1 '' A) hmp2 hm1
  obtain ⟨hm3, hv3⟩ := hstep f3 (f2 '' (f1 '' A)) hmp3 hm2
  exact ⟨hm3, hv3.trans (hv2.trans hv1)⟩

private abbrev PairRestIdx (n : ℕ) (i j : Fin n) :=
  Fin 2 ⊕ ({k : Fin n // k ≠ i ∧ k ≠ j} × Fin 2)

private abbrev PairRest (n : ℕ) (i j : Fin n) :=
  (PairRestIdx n i j → ℝ) × (PairRestIdx n i j → ℝ)

private noncomputable def pairCoordEquiv {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    (Config n × Config n) ≃L[ℝ] ((Fin 4 → ℝ) × PairRest n i j) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z =>
        (relVec i j z,
          (fun idx => match idx with
            | Sum.inl d => z.1 (i, d) + z.1 (j, d)
            | Sum.inr p => z.1 (p.1.val, p.2),
           fun idx => match idx with
            | Sum.inl d => z.2 (i, d) + z.2 (j, d)
            | Sum.inr p => z.2 (p.1.val, p.2)))
      invFun := fun ⟨rw_, ⟨sx, sv⟩⟩ =>
        (WithLp.toLp 2 (fun p : Fin n × Fin 2 =>
            if h1 : p.1 = i then (sx (Sum.inl p.2) + rw_ (Fin.castLE (by decide) p.2)) / 2
            else if h2 : p.1 = j then (sx (Sum.inl p.2) - rw_ (Fin.castLE (by decide) p.2)) / 2
            else sx (Sum.inr (⟨p.1, h1, h2⟩, p.2))),
         WithLp.toLp 2 (fun p : Fin n × Fin 2 =>
            if h1 : p.1 = i then (sv (Sum.inl p.2) + rw_ (p.2.natAdd 2)) / 2
            else if h2 : p.1 = j then (sv (Sum.inl p.2) - rw_ (p.2.natAdd 2)) / 2
            else sv (Sum.inr (⟨p.1, h1, h2⟩, p.2))))
      map_add' := fun z₁ z₂ => by
        ext k
        · fin_cases k <;> simp [relVec] <;> ring
        · rcases k with d | p <;> simp <;> ring
        · rcases k with d | p <;> simp <;> ring
      map_smul' := fun c z => by
        ext k
        · fin_cases k <;> simp [relVec] <;> ring
        · rcases k with d | p <;> simp <;> ring
        · rcases k with d | p <;> simp <;> ring
      left_inv := fun z => by
        ext ⟨k, d⟩
        · by_cases h1 : k = i
          · subst h1; fin_cases d <;> simp [relVec]
          · by_cases h2 : k = j
            · subst h2; fin_cases d <;> simp [relVec, h1]
            · simp [h1, h2]
        · by_cases h1 : k = i
          · subst h1; fin_cases d <;> simp [relVec]
          · by_cases h2 : k = j
            · subst h2; fin_cases d <;> simp [relVec, h1]
            · simp [h1, h2]
      right_inv := fun ⟨rw_, ⟨sx, sv⟩⟩ => by
        ext k
        · fin_cases k <;> simp [relVec, hij.symm] <;> ring
        · rcases k with d | p
          · simp [hij.symm]; ring
          · simp [p.1.2.1, p.1.2.2]
        · rcases k with d | p
          · simp [hij.symm]; ring
          · simp [p.1.2.1, p.1.2.2] }

private noncomputable def freeFlightPairRest {n : ℕ} (i j : Fin n) (δ : ℝ) :
    PairRest n i j ≃ᵐ PairRest n i j :=
  freeFlightEquiv (E := PairRestIdx n i j → ℝ) δ

private lemma measurePreserving_freeFlightPairRest {n : ℕ} (i j : Fin n) (δ : ℝ) :
    MeasurePreserving (freeFlightPairRest i j δ) volume volume :=
  measurePreserving_freeFlightEquiv δ

private lemma PhiPair_eq_conj {n : ℕ} {ε δ : ℝ} (i j : Fin n) (hij : i ≠ j)
    (z : Config n × Config n) :
    PhiPair ε δ i j z =
      (pairCoordEquiv i j hij).symm
        (Prod.map (psi4D ε δ) (freeFlightPairRest i j δ) (pairCoordEquiv i j hij z)) := by
  have hrhs_i : ∀ d : Fin 2,
      ((pairCoordEquiv i j hij).symm
        (Prod.map (psi4D ε δ) (freeFlightPairRest i j δ) (pairCoordEquiv i j hij z))).1 (i, d) =
      ((z.1 (i, d) + z.1 (j, d) + δ * (z.2 (i, d) + z.2 (j, d))) +
        psi4D ε δ (relVec i j z) (Fin.castLE (by decide) d)) / 2 ∧
      ((pairCoordEquiv i j hij).symm
        (Prod.map (psi4D ε δ) (freeFlightPairRest i j δ) (pairCoordEquiv i j hij z))).2 (i, d) =
      ((z.2 (i, d) + z.2 (j, d)) + psi4D ε δ (relVec i j z) (d.natAdd 2)) / 2 := by
    intro d; constructor <;> simp [pairCoordEquiv, freeFlightPairRest, freeFlightEquiv]
  have hrhs_j : ∀ d : Fin 2,
      ((pairCoordEquiv i j hij).symm
        (Prod.map (psi4D ε δ) (freeFlightPairRest i j δ) (pairCoordEquiv i j hij z))).1 (j, d) =
      ((z.1 (i, d) + z.1 (j, d) + δ * (z.2 (i, d) + z.2 (j, d))) -
        psi4D ε δ (relVec i j z) (Fin.castLE (by decide) d)) / 2 ∧
      ((pairCoordEquiv i j hij).symm
        (Prod.map (psi4D ε δ) (freeFlightPairRest i j δ) (pairCoordEquiv i j hij z))).2 (j, d) =
      ((z.2 (i, d) + z.2 (j, d)) - psi4D ε δ (relVec i j z) (d.natAdd 2)) / 2 := by
    intro d; constructor <;> simp [pairCoordEquiv, freeFlightPairRest, freeFlightEquiv, hij.symm]
  have hrhs_o : ∀ (k : Fin n) (d : Fin 2), k ≠ i → k ≠ j →
      ((pairCoordEquiv i j hij).symm
        (Prod.map (psi4D ε δ) (freeFlightPairRest i j δ) (pairCoordEquiv i j hij z))).1 (k, d) =
      z.1 (k, d) + δ * z.2 (k, d) ∧
      ((pairCoordEquiv i j hij).symm
        (Prod.map (psi4D ε δ) (freeFlightPairRest i j δ) (pairCoordEquiv i j hij z))).2 (k, d) =
      z.2 (k, d) := by
    intro k d h1 h2; constructor <;> simp [pairCoordEquiv, freeFlightPairRest, freeFlightEquiv, h1, h2]
  set τ := tau4D ε (relVec i j z)
  set qτ := z.1 + τ • z.2
  set u := pairNormal qτ i j
  set rx0 := z.1 (i, 0) - z.1 (j, 0)
  set rx1 := z.1 (i, 1) - z.1 (j, 1)
  set vx0 := z.2 (i, 0) - z.2 (j, 0)
  set vx1 := z.2 (i, 1) - z.2 (j, 1)
  set rtx := rx0 + τ * vx0
  set rty := rx1 + τ * vx1
  set dwt := vx0 * rtx + vx1 * rty
  have hq0 : qτ (i, 0) - qτ (j, 0) = rtx := by
    simp only [qτ, rtx, rx0, vx0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hq1 : qτ (i, 1) - qτ (j, 1) = rty := by
    simp only [qτ, rty, rx1, vx1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hinner : ⟪z.2, u⟫_ℝ = dwt := by
    rw [inner_pairNormal qτ z.2 hij, Fin.sum_univ_two, hq0, hq1]
  have hε2 : (2 : ℝ) * ⟪z.2, u⟫_ℝ / (2 * ε ^ 2) = dwt / ε ^ 2 := by
    rw [hinner]; ring
  have hpsi0 : psi4D ε δ (relVec i j z) 0 = rtx + (δ - τ) * (vx0 - (2 * dwt / ε ^ 2) * rtx) := rfl
  have hpsi1 : psi4D ε δ (relVec i j z) 1 = rty + (δ - τ) * (vx1 - (2 * dwt / ε ^ 2) * rty) := rfl
  have hpsi2 : psi4D ε δ (relVec i j z) 2 = vx0 - (2 * dwt / ε ^ 2) * rtx := rfl
  have hpsi3 : psi4D ε δ (relVec i j z) 3 = vx1 - (2 * dwt / ε ^ 2) * rty := rfl
  have hPhi1 : ∀ p : Fin n × Fin 2,
      (PhiPair ε δ i j z).1 p = qτ p + (δ - τ) * (z.2 p - (dwt / ε ^ 2) * u p) := by
    intro p
    change qτ p + (δ - τ) * (z.2 p - (2 * ⟪z.2, u⟫_ℝ / (2 * ε ^ 2)) * u p) = _
    rw [hε2]
  have hPhi2 : ∀ p : Fin n × Fin 2,
      (PhiPair ε δ i j z).2 p = z.2 p - (dwt / ε ^ 2) * u p := by
    intro p
    change z.2 p - (2 * ⟪z.2, u⟫_ℝ / (2 * ε ^ 2)) * u p = _
    rw [hε2]
  have hui0 : u (i, 0) = rtx := by simp [u, pairNormal, hq0]
  have hui1 : u (i, 1) = rty := by simp [u, pairNormal, hq1]
  have huj0 : u (j, 0) = -rtx := by simp [u, pairNormal, hij.symm]; linarith [hq0]
  have huj1 : u (j, 1) = -rty := by simp [u, pairNormal, hij.symm]; linarith [hq1]
  have hc0 : Fin.castLE (by decide) (0 : Fin 2) = (0 : Fin 4) := rfl
  have hc1 : Fin.castLE (by decide) (1 : Fin 2) = (1 : Fin 4) := rfl
  have hn0 : Fin.natAdd 2 (0 : Fin 2) = (2 : Fin 4) := rfl
  have hn1 : Fin.natAdd 2 (1 : Fin 2) = (3 : Fin 4) := rfl
  ext ⟨k, d⟩
  · rw [hPhi1]
    by_cases h1 : k = i
    · rw [h1, (hrhs_i d).1]
      match d with
      | 0 => rw [hc0, hpsi0, hui0]; simp only [qτ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rtx, rx0, vx0]; ring
      | 1 => rw [hc1, hpsi1, hui1]; simp only [qτ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rty, rx1, vx1]; ring
    · by_cases h2 : k = j
      · rw [h2, (hrhs_j d).1]
        match d with
        | 0 => rw [hc0, hpsi0, huj0]; simp only [qτ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rtx, rx0, vx0]; ring
        | 1 => rw [hc1, hpsi1, huj1]; simp only [qτ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, rty, rx1, vx1]; ring
      · rw [(hrhs_o k d h1 h2).1]
        have huk : u (k, d) = 0 := by simp [u, pairNormal, h1, h2]
        rw [huk]; simp only [qτ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  · rw [hPhi2]
    by_cases h1 : k = i
    · rw [h1, (hrhs_i d).2]
      match d with
      | 0 => rw [hn0, hpsi2, hui0]; dsimp only [vx0]; ring
      | 1 => rw [hn1, hpsi3, hui1]; dsimp only [vx1]; ring
    · by_cases h2 : k = j
      · rw [h2, (hrhs_j d).2]
        match d with
        | 0 => rw [hn0, hpsi2, huj0]; dsimp only [vx0]; ring
        | 1 => rw [hn1, hpsi3, huj1]; dsimp only [vx1]; ring
      · rw [(hrhs_o k d h1 h2).2]
        have huk : u (k, d) = 0 := by simp [u, pairNormal, h1, h2]
        rw [huk]; ring

private lemma volume_PhiPair_image_of_H1_aux {n : ℕ} {ε δ : ℝ} (i j : Fin n) (hij : i ≠ j)
    (hinv : ∀ p ∈ U4D ε δ, J4D (psi4D ε δ p) ∈ U4D ε δ ∧ J4D (psi4D ε δ (J4D (psi4D ε δ p))) = p)
    (hvol : ∀ B : Set (Fin 4 → ℝ), MeasurableSet B → B ⊆ U4D ε δ →
      MeasurableSet (psi4D ε δ '' B) ∧ volume (psi4D ε δ '' B) = volume B)
    (L : (Config n × Config n) ≃L[ℝ] ((Fin 4 → ℝ) × PairRest n i j))
    (hL_eq : L = pairCoordEquiv i j hij)
    {A : Set (Config n × Config n)} (hA : MeasurableSet A)
    (hA_sub : A ⊆ relVec i j ⁻¹' U4D ε δ) :
    MeasurableSet (PhiPair ε δ i j '' A) ∧ volume (PhiPair ε δ i j '' A) = volume A := by
  haveI : BorelSpace (PairRest n i j) := Prod.borelSpace
  haveI : (volume : Measure (PairRest n i j)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  haveI : (volume : Measure (Config n × Config n)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hPhi_img : PhiPair ε δ i j '' A = (L.symm ∘ Prod.map (psi4D ε δ) (freeFlightPairRest i j δ) ∘ L) '' A := by
    subst hL_eq; congr 1; funext z; exact PhiPair_eq_conj i j hij z
  rw [hPhi_img]
  have hLA_meas : MeasurableSet (L '' A) := L.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hA
  have hLA_sub : L '' A ⊆ U4D ε δ ×ˢ (univ : Set (PairRest n i j)) := by
    rintro _ ⟨z, hz, rfl⟩
    subst hL_eq
    exact ⟨hA_sub hz, trivial⟩
  have hprod := volume_prod_map_psi (U := U4D ε δ)
    (ψ := psi4D ε δ) (ψ_inv := fun p => J4D (psi4D ε δ (J4D p)))
    (F₂ := freeFlightPairRest i j δ)
    (measurableSet_U4D ε δ)
    (measurable_J4D.comp ((measurable_psi4D ε δ).comp measurable_J4D))
    hvol
    (fun x hx => (hinv x hx).2)
    (fun y hy => by
      rcases hy with ⟨x, hx, rfl⟩
      obtain ⟨h1', h2'⟩ := hinv x hx
      exact ⟨by rwa [h2'], by rw [h2']⟩)
    (measurePreserving_freeFlightPairRest i j δ)
    hLA_meas hLA_sub
  exact volume_conj_cle_prod L hprod.2 hA hprod.1

private lemma volume_PhiPair_image_of_H1 (h1 : H1) {n : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (i j : Fin n) (hij : i ≠ j)
    {A : Set (Config n × Config n)} (hA : MeasurableSet A)
    (hA_sub : A ⊆ relVec i j ⁻¹' U4D ε δ) :
    MeasurableSet (PhiPair ε δ i j '' A) ∧ volume (PhiPair ε δ i j '' A) = volume A := by
  obtain ⟨hinv, hvol⟩ := h1 ε δ hε hδ r2 w2 rwDot (disc4D ε) (tau4D ε) (U4D ε δ) (psi4D ε δ) J4D
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    rfl (fun _ => rfl) (fun _ => rfl)
  exact volume_PhiPair_image_of_H1_aux i j hij hinv hvol (pairCoordEquiv i j hij) rfl hA hA_sub

private lemma reachesWithVel_zero {n : ℕ} {R : Fin 2 → ℝ} {ε δ : ℝ} (hδ : 0 < δ)
    {x v : Config n} (hadm : ∀ s ∈ Icc 0 δ, Admissible R ε (x + s • v)) :
    ∃ (m : ℕ) (t : Fin (m + 2) → ℝ) (q : Fin (m + 2) → Config n) (w : Fin (m + 1) → Config n),
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (m + 1)) = δ ∧
      q 0 = x ∧ q (Fin.last (m + 1)) = x + δ • v ∧ w 0 = v ∧ w (Fin.last m) = v ∧
      (∀ k : Fin (m + 1),
        q k.succ = q k.castSucc + (t k.succ - t k.castSucc) • w k ∧
          ∀ s ∈ Icc (t k.castSucc) (t k.succ),
            Admissible R ε (q k.castSucc + (s - t k.castSucc) • w k)) ∧
      ∀ k : Fin m, ∃ u : Config n,
        IsContactNormal R ε (q k.castSucc.succ) u ∧
        ⟪w k.castSucc, u⟫_ℝ ≠ 0 ∧
        (∀ u', IsContactNormal R ε (q k.castSucc.succ) u' → ∃ c : ℝ, u' = c • u) ∧
        w k.succ = w k.castSucc - (2 * ⟪w k.castSucc, u⟫_ℝ / ‖u‖ ^ 2) • u := by
  refine ⟨0, ![0, δ], ![x, x + δ • v], ![v], ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun k => Fin.elim0 k⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro k; fin_cases k
    refine ⟨by change x + δ • v = x + (δ - 0) • v; rw [sub_zero], fun s hs => ?_⟩
    change Admissible R ε (x + (s - 0) • v)
    rw [sub_zero]; exact hadm s hs

private lemma reachesWithVel_one {n : ℕ} {R : Fin 2 → ℝ} {ε δ τ : ℝ} (hτ : τ ∈ Ioo 0 δ)
    {x v u : Config n}
    (hu_c : IsContactNormal R ε (x + τ • v) u)
    (hu_ne : ⟪v, u⟫_ℝ ≠ 0)
    (hu_uniq : ∀ u', IsContactNormal R ε (x + τ • v) u' → ∃ c : ℝ, u' = c • u)
    (hadm1 : ∀ s ∈ Icc 0 τ, Admissible R ε (x + s • v))
    (hadm2 : ∀ s ∈ Icc τ δ, Admissible R ε ((x + τ • v) + (s - τ) • (v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u))) :
    let qτ := x + τ • v
    let w := v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u
    ∃ (m : ℕ) (t : Fin (m + 2) → ℝ) (q : Fin (m + 2) → Config n) (ws : Fin (m + 1) → Config n),
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (m + 1)) = δ ∧
      q 0 = x ∧ q (Fin.last (m + 1)) = qτ + (δ - τ) • w ∧ ws 0 = v ∧ ws (Fin.last m) = w ∧
      (∀ k : Fin (m + 1),
        q k.succ = q k.castSucc + (t k.succ - t k.castSucc) • ws k ∧
          ∀ s ∈ Icc (t k.castSucc) (t k.succ),
            Admissible R ε (q k.castSucc + (s - t k.castSucc) • ws k)) ∧
      ∀ k : Fin m, ∃ u' : Config n,
        IsContactNormal R ε (q k.castSucc.succ) u' ∧
        ⟪ws k.castSucc, u'⟫_ℝ ≠ 0 ∧
        (∀ u'', IsContactNormal R ε (q k.castSucc.succ) u'' → ∃ c : ℝ, u'' = c • u') ∧
        ws k.succ = ws k.castSucc - (2 * ⟪ws k.castSucc, u'⟫_ℝ / ‖u'‖ ^ 2) • u' := by
  dsimp only
  set qτ := x + τ • v
  set w := v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u
  refine ⟨1, ![0, τ, δ], ![x, qτ, qτ + (δ - τ) • w], ![v, w],
    ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hτ.1, hτ.2, hτ.1.trans hτ.2]
  · intro k; fin_cases k
    · refine ⟨by change qτ = x + (τ - 0) • v; rw [sub_zero], fun s hs => ?_⟩
      change Admissible R ε (x + (s - 0) • v)
      rw [sub_zero]; exact hadm1 s hs
    · refine ⟨rfl, fun s hs => hadm2 s hs⟩
  · intro k; fin_cases k
    exact ⟨u, hu_c, hu_ne, hu_uniq, rfl⟩

end Helpers

theorem main : H1 → H2 → H3 → OneStep := by
  intro h1 h2 h3 n R ε M hn hR hε hM
  obtain ⟨C, hC, δ₀, hδ₀, hTwo⟩ := h2 n R ε M hn hR hε hM
  refine ⟨C, hC, δ₀, hδ₀, fun δ hδ hδ_le => ?_⟩
  obtain ⟨G0, Gc, Ψ, γ, hG0_m, hGc_m, hΨ_m, hγ_m, hdisj0, hdisjc, hinj,
    hG0_prop, hGc_prop, hnull⟩ := h3 n R ε M δ hn hR hε hM hδ
  refine ⟨G0 ∪ ⋃ c, Gc c, Ψ, γ,
    hG0_m.union (MeasurableSet.iUnion hGc_m), hΨ_m, hγ_m, ?_, ?_, ?_⟩
  · intro z hz
    rcases hz with hz0 | hzc
    · obtain ⟨hΨeq, hOp, hadm, hreach⟩ := hG0_prop z hz0
      refine ⟨⟨hOp.1.1, hOp.1.2, hOp.2⟩, ?_, hreach⟩
      rw [hΨeq]
      exact reachesWithVel_zero hδ hadm
    · obtain ⟨c, hzc'⟩ := mem_iUnion.mp hzc
      obtain ⟨_, hOp, hreach, τ, hτ, u, hΨeq, hu_c, hu_ne, hu_uniq, hadm1, hadm2, _⟩ := hGc_prop c z hzc'
      refine ⟨⟨hOp.1.1, hOp.1.2, hOp.2⟩, ?_, hreach⟩
      rw [hΨeq]
      exact reachesWithVel_one hτ hu_c hu_ne hu_uniq hadm1 hadm2
  · intro E hE
    set S0 := G0 ∩ Ψ ⁻¹' E
    set Sc : Constraint n → Set (Config n × Config n) := fun c => Gc c ∩ Ψ ⁻¹' E
    have hS0_m : MeasurableSet S0 := hG0_m.inter (hE.preimage hΨ_m)
    have hSc_m : ∀ c, MeasurableSet (Sc c) := fun c => (hGc_m c).inter (hE.preimage hΨ_m)
    have hunion : (G0 ∪ ⋃ c, Gc c) ∩ Ψ ⁻¹' E = S0 ∪ ⋃ c, Sc c := by
      ext z; simp [S0, Sc, or_and_right, exists_and_right]
    have himg0 : Ψ '' S0 = Phi0 δ '' S0 := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hG0_prop z hz.1).1.symm⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hG0_prop z hz.1).1⟩
    have hvol0 : MeasurableSet (Ψ '' S0) ∧ volume (Ψ '' S0) = volume S0 := by
      rw [himg0]; exact volume_Phi0_image δ hS0_m
    have hvolc : ∀ c : Constraint n, MeasurableSet (Ψ '' Sc c) ∧ volume (Ψ '' Sc c) = volume (Sc c) := by
      intro c
      rcases c with ⟨i, d, b⟩ | p
      · have heq_on : ∀ z ∈ Sc (Sum.inl (i, d, b)), Ψ z = PhiWall R ε δ i d b z := by
          intro z hz
          obtain ⟨_, _, _, τ, _, u, hΨeq, _, _, _, _, _, hwall, hu_eq⟩ := hGc_prop (Sum.inl (i, d, b)) z hz.1
          have hu_w : u = wallNormal i d := by ext q; exact hu_eq q
          subst hu_w
          rw [hΨeq, inner_wallNormal, norm_sq_wallNormal, div_one]
          have hqt : z.1 (i, d) + τ * z.2 (i, d) = (if b then (1 : ℝ) else -1) * (R d - ε) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hwall
            cases b <;> simp only [↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at hwall ⊢ <;> linarith
          ext q
          · by_cases hq : q = (i, d)
            · subst hq
              have hfl1 : (flipCoord i d z.1) (i, d) = -z.1 (i, d) := by simp [flipCoord]
              have hfl2 : (flipCoord i d z.2) (i, d) = -z.2 (i, d) := by simp [flipCoord]
              have hwn : (wallNormal i d) (i, d) = 1 := by simp [wallNormal]
              change (z.1 (i, d) + τ * z.2 (i, d)) +
                  (δ - τ) * (z.2 (i, d) - (2 * z.2 (i, d)) * (wallNormal i d) (i, d)) =
                (flipCoord i d z.1) (i, d) + δ * (flipCoord i d z.2) (i, d) +
                  (2 * ((if b then (1 : ℝ) else -1) * (R d - ε))) * (wallNormal i d) (i, d)
              rw [hfl1, hfl2, hwn]
              linear_combination 2 * hqt
            · cases b <;> simp [PhiWall, flipCoord, wallNormal, hq] <;> ring
          · by_cases hq : q = (i, d)
            · subst hq; simp [PhiWall, flipCoord, wallNormal]; ring
            · simp [PhiWall, flipCoord, wallNormal, hq]
        have himgw : Ψ '' Sc (Sum.inl (i, d, b)) = PhiWall R ε δ i d b '' Sc (Sum.inl (i, d, b)) := by
          ext y; constructor
          · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (heq_on z hz).symm⟩
          · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, heq_on z hz⟩
        rw [himgw]; exact volume_PhiWall_image R ε δ i d b (hSc_m _)
      · have hpair_on : ∀ z ∈ Sc (Sum.inr p), relVec p.1.1 p.1.2 z ∈ U4D ε δ ∧ Ψ z = PhiPair ε δ p.1.1 p.1.2 z := by
          intro z hz
          obtain ⟨hzOp, _, _, τ, hτ, u, hΨeq, _, _, _, _, _, hsep, hneg, hu_eq⟩ := hGc_prop (Sum.inr p) z hz.1
          have hu_p : u = pairNormal (z.1 + τ • z.2) p.1.1 p.1.2 := by ext q; exact hu_eq q
          subst hu_p
          obtain ⟨hU, hτ_eq⟩ := pair_collision_eq_PhiPair p.2.ne (hzOp.1.2 p.1.1 p.1.2 p.2.ne) hτ hsep hneg
          refine ⟨hU, ?_⟩
          rw [hΨeq, norm_sq_pairNormal _ p.2.ne, hsep, hτ_eq]
          rfl
        have himgp : Ψ '' Sc (Sum.inr p) = PhiPair ε δ p.1.1 p.1.2 '' Sc (Sum.inr p) := by
          ext y; constructor
          · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hpair_on z hz).2.symm⟩
          · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, (hpair_on z hz).2⟩
        rw [himgp]
        exact volume_PhiPair_image_of_H1 h1 hε hδ p.1.1 p.1.2 p.2.ne (hSc_m _)
          (fun z hz => (hpair_on z hz).1)
    have hdisj_img0 : Disjoint (Ψ '' S0) (⋃ c, Ψ '' Sc c) := by
      rw [Set.disjoint_left]
      rintro y ⟨z₁, hz₁, rfl⟩ hy
      obtain ⟨c, ⟨z₂, hz₂, heq⟩⟩ := mem_iUnion.mp hy
      have hz_eq := hinj (Or.inl hz₁.1) (Or.inr (mem_iUnion.mpr ⟨c, hz₂.1⟩)) heq.symm
      subst hz_eq
      exact Set.disjoint_left.mp (hdisj0 c) hz₁.1 hz₂.1
    have hdisj_imgc : Pairwise fun c₁ c₂ : Constraint n => Disjoint (Ψ '' Sc c₁) (Ψ '' Sc c₂) := by
      intro c₁ c₂ hne
      rw [Set.disjoint_left]
      rintro y ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      have hz_eq := hinj (Or.inr (mem_iUnion.mpr ⟨c₁, hz₁.1⟩))
        (Or.inr (mem_iUnion.mpr ⟨c₂, hz₂.1⟩)) heq.symm
      subst hz_eq
      exact Set.disjoint_left.mp (hdisjc hne) hz₁.1 hz₂.1
    have hsubE : (Ψ '' S0) ∪ (⋃ c, Ψ '' Sc c) ⊆ E := by
      rintro y (⟨z, hz, rfl⟩ | hy)
      · exact hz.2
      · obtain ⟨c, ⟨z, hz, rfl⟩⟩ := mem_iUnion.mp hy
        exact hz.2
    calc volume ((G0 ∪ ⋃ c, Gc c) ∩ Ψ ⁻¹' E)
        = volume (S0 ∪ ⋃ c, Sc c) := by rw [hunion]
      _ ≤ volume S0 + volume (⋃ c, Sc c) := measure_union_le _ _
      _ ≤ volume S0 + ∑' c, volume (Sc c) := add_le_add le_rfl (measure_iUnion_le _)
      _ = volume (Ψ '' S0) + ∑' c, volume (Ψ '' Sc c) := by
          rw [hvol0.2]; simp_rw [fun c => (hvolc c).2]
      _ = volume (Ψ '' S0) + volume (⋃ c, Ψ '' Sc c) := by
          rw [measure_iUnion hdisj_imgc (fun c => (hvolc c).1)]
      _ = volume ((Ψ '' S0) ∪ (⋃ c, Ψ '' Sc c)) := by
          rw [measure_union hdisj_img0 (MeasurableSet.iUnion fun c => (hvolc c).1)]
      _ ≤ volume E := measure_mono hsubE
  · set Op : Set (Config n × Config n) :=
      {z | ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
        (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧ ‖z.2‖ < M}
    let near : Constraint n → Set (Config n) := fun c => match c with
      | Sum.inl (i, d, b) => {x | R d - ε - 2 * δ * M ≤ (if b then (1 : ℝ) else -1) * x (i, d)}
      | Sum.inr ⟨(i, j), _⟩ => {x | separationSq x i j ≤ (ε + 4 * δ * M) ^ 2}
    let TwoNear : Set (Config n) := ⋃ c₁, ⋃ c₂, ⋃ (_ : c₁ ≠ c₂), near c₁ ∩ near c₂
    have hnull' : volume ((Op \ (G0 ∪ ⋃ c, Gc c)) \ (TwoNear ×ˢ (univ : Set (Config n)))) = 0 := hnull
    have hsub : Op \ (G0 ∪ ⋃ c, Gc c) ⊆
        {z : Config n × Config n |
          ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
            (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧
          ‖z.2‖ < M ∧ z.1 ∈ TwoNear} ∪
        ((Op \ (G0 ∪ ⋃ c, Gc c)) \ (TwoNear ×ˢ (univ : Set (Config n)))) := by
      intro z ⟨hzOp, hznG⟩
      by_cases hT : z.1 ∈ TwoNear
      · exact Or.inl ⟨hzOp.1, hzOp.2, hT⟩
      · exact Or.inr ⟨⟨hzOp, hznG⟩, fun h => hT h.1⟩
    calc volume (Op \ (G0 ∪ ⋃ c, Gc c))
        ≤ volume ({z : Config n × Config n |
            ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
              (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧
            ‖z.2‖ < M ∧ z.1 ∈ TwoNear} ∪
          ((Op \ (G0 ∪ ⋃ c, Gc c)) \ (TwoNear ×ˢ (univ : Set (Config n))))) := measure_mono hsub
      _ ≤ volume {z : Config n × Config n |
            ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
              (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧
            ‖z.2‖ < M ∧ z.1 ∈ TwoNear} +
          volume ((Op \ (G0 ∪ ⋃ c, Gc c)) \ (TwoNear ×ˢ (univ : Set (Config n)))) :=
          measure_union_le _ _
      _ = volume {z : Config n × Config n |
            ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
              (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧
            ‖z.2‖ < M ∧ z.1 ∈ TwoNear} := by rw [hnull', add_zero]
      _ ≤ ENNReal.ofReal (C * δ ^ 2) := hTwo δ hδ hδ_le

end StepSplit

end
section

namespace PairLiouville

open Set MeasureTheory
open scoped ENNReal

private noncomputable def r2 (p : Fin 4 → ℝ) : ℝ := p 0 ^ 2 + p 1 ^ 2
private noncomputable def w2 (p : Fin 4 → ℝ) : ℝ := p 2 ^ 2 + p 3 ^ 2
private noncomputable def rwDot (p : Fin 4 → ℝ) : ℝ := p 0 * p 2 + p 1 * p 3
private noncomputable def disc4D (ε : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (rwDot p) ^ 2 - w2 p * (r2 p - ε ^ 2)
private noncomputable def tau4D (ε : ℝ) (p : Fin 4 → ℝ) : ℝ :=
  (-rwDot p - Real.sqrt (disc4D ε p)) / w2 p

private def U4D (ε δ : ℝ) : Set (Fin 4 → ℝ) :=
  {p | ε ^ 2 < r2 p ∧ rwDot p < 0 ∧ 0 < disc4D ε p ∧ tau4D ε p < δ}

private noncomputable def psi4D (ε δ : ℝ) (p : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let τ := tau4D ε p
  let rtx := p 0 + τ * p 2
  let rty := p 1 + τ * p 3
  let dwt := p 2 * rtx + p 3 * rty
  let wpx := p 2 - (2 * dwt / ε ^ 2) * rtx
  let wpy := p 3 - (2 * dwt / ε ^ 2) * rty
  ![rtx + (δ - τ) * wpx, rty + (δ - τ) * wpy, wpx, wpy]

private def S4D (δ : ℝ) : Set (Fin 4 → ℝ) :=
  {q | 0 < q 0 ∧ q 0 < δ ∧ -Real.pi < q 1 ∧ q 1 ≤ Real.pi ∧ 0 < q 2}

private noncomputable def phiIn (ε : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![ε * Real.cos (q 1) - q 0 * (-q 2 * Real.cos (q 1) - q 3 * Real.sin (q 1)),
    ε * Real.sin (q 1) - q 0 * (-q 2 * Real.sin (q 1) + q 3 * Real.cos (q 1)),
    -q 2 * Real.cos (q 1) - q 3 * Real.sin (q 1),
    -q 2 * Real.sin (q 1) + q 3 * Real.cos (q 1)]

private noncomputable def jacIn (ε : ℝ) (q : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let c := Real.cos (q 1)
  let s := Real.sin (q 1)
  !![q 2 * c + q 3 * s, -ε * s - q 0 * (q 2 * s - q 3 * c), q 0 * c, q 0 * s;
     q 2 * s - q 3 * c,  ε * c - q 0 * (-q 2 * c - q 3 * s), q 0 * s, -q 0 * c;
     0,                  q 2 * s - q 3 * c,                  -c,      -s;
     0,                 -q 2 * c - q 3 * s,                  -s,       c]

private def J4D (p : Fin 4 → ℝ) : Fin 4 → ℝ := ![p 0, p 1, -p 2, -p 3]
private def Tparam (δ : ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ := ![δ - q 0, q 1, q 2, -q 3]

private lemma J4D_invol (p : Fin 4 → ℝ) : J4D (J4D p) = p := by
  funext i; fin_cases i <;> simp [J4D]

private lemma Tparam_invol (δ : ℝ) (q : Fin 4 → ℝ) : Tparam δ (Tparam δ q) = q := by
  funext i; fin_cases i <;> simp [Tparam]

private lemma det_fin4 (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 1 0 * (M 0 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 0 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 0 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) +
      M 2 0 * (M 0 1 * (M 1 2 * M 3 3 - M 1 3 * M 3 2) -
               M 0 2 * (M 1 1 * M 3 3 - M 1 3 * M 3 1) +
               M 0 3 * (M 1 1 * M 3 2 - M 1 2 * M 3 1)) -
      M 3 0 * (M 0 1 * (M 1 2 * M 2 3 - M 1 3 * M 2 2) -
               M 0 2 * (M 1 1 * M 2 3 - M 1 3 * M 2 1) +
               M 0 3 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)) := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove, Fin.isValue]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hc2 : Fin.castSucc (2 : Fin 3) = (2 : Fin 4) := rfl
  norm_num [Fin.lt_def, hs2, hc2]
  ring

private lemma det_jacIn (ε : ℝ) (q : Fin 4 → ℝ) :
    (jacIn ε q).det = -ε * q 2 := by
  rw [det_fin4]
  simp only [jacIn, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  have hcs := Real.sin_sq_add_cos_sq (q 1)
  linear_combination
    (-ε * q 2 * (Real.sin (q 1) ^ 2 + Real.cos (q 1) ^ 2 + 1)) * hcs

private lemma hasFDerivAt_phiIn (ε : ℝ) (q : Fin 4 → ℝ) :
    HasFDerivAt (phiIn ε) (Matrix.toLin' (jacIn ε q)).toContinuousLinearMap q := by
  have hp : ∀ k : Fin 4, HasFDerivAt (fun x : Fin 4 → ℝ => x k) (ContinuousLinearMap.proj (R := ℝ) k) q :=
    fun k => hasFDerivAt_apply k q
  have hcos := (Real.hasDerivAt_cos (q 1)).comp_hasFDerivAt q (hp 1)
  have hsin := (Real.hasDerivAt_sin (q 1)).comp_hasFDerivAt q (hp 1)
  have hwx := (((hp 2).neg.mul hcos).sub ((hp 3).mul hsin))
  have hwy := (((hp 2).neg.mul hsin).add ((hp 3).mul hcos))
  have hrx := ((hcos.const_mul ε).sub ((hp 0).mul hwx))
  have hry := ((hsin.const_mul ε).sub ((hp 0).mul hwy))
  have hpi : HasFDerivAt (phiIn ε)
      (ContinuousLinearMap.pi fun i : Fin 4 =>
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (Matrix.toLin' (jacIn ε q)).toContinuousLinearMap)) q := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · convert hrx using 1
      · ext x; change ε * Real.cos (x 1) - x 0 * (-x 2 * Real.cos (x 1) - x 3 * Real.sin (x 1)) = _; simp
      · ext v
        simp [jacIn, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
        ring
    · convert hry using 1
      · ext x; change ε * Real.sin (x 1) - x 0 * (-x 2 * Real.sin (x 1) + x 3 * Real.cos (x 1)) = _; simp
      · ext v
        simp [jacIn, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
        ring
    · convert hwx using 1
      · ext x; change -x 2 * Real.cos (x 1) - x 3 * Real.sin (x 1) = _; simp
      · ext v
        simp [jacIn, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
        ring
    · convert hwy using 1
      · ext x; change -x 2 * Real.sin (x 1) + x 3 * Real.cos (x 1) = _; simp
      · ext v
        simp [jacIn, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
        ring
  have hpi_eq : (Matrix.toLin' (jacIn ε q)).toContinuousLinearMap =
      ContinuousLinearMap.pi fun i : Fin 4 =>
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (Matrix.toLin' (jacIn ε q)).toContinuousLinearMap) := by
    ext v i
    simp
  exact hpi_eq ▸ hpi

private lemma tau4D_phiIn {ε : ℝ} (hε : 0 < ε) {q : Fin 4 → ℝ} (hq2 : 0 < q 2) :
    tau4D ε (phiIn ε q) = q 0 := by
  have hcs := Real.sin_sq_add_cos_sq (q 1)
  have hw2 : w2 (phiIn ε q) = q 2 ^ 2 + q 3 ^ 2 := by
    simp only [w2, phiIn, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    linear_combination (q 2 ^ 2 + q 3 ^ 2) * hcs
  have hrw : rwDot (phiIn ε q) = -ε * q 2 - q 0 * (q 2 ^ 2 + q 3 ^ 2) := by
    simp only [rwDot, phiIn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    linear_combination (-ε * q 2 - q 0 * (q 2 ^ 2 + q 3 ^ 2)) * hcs
  have hr2 : r2 (phiIn ε q) - ε ^ 2 = 2 * ε * q 0 * q 2 + q 0 ^ 2 * (q 2 ^ 2 + q 3 ^ 2) := by
    simp only [r2, phiIn, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    linear_combination (ε ^ 2 + 2 * ε * q 0 * q 2 + q 0 ^ 2 * (q 2 ^ 2 + q 3 ^ 2)) * hcs
  have hdisc : disc4D ε (phiIn ε q) = (ε * q 2) ^ 2 := by
    unfold disc4D; rw [hrw, hw2, hr2]; ring
  unfold tau4D
  rw [hdisc, Real.sqrt_sq (by positivity), hrw, hw2]
  have hne : q 2 ^ 2 + q 3 ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

private lemma phiIn_mem_U4D {ε δ : ℝ} (hε : 0 < ε) {q : Fin 4 → ℝ} (hq : q ∈ S4D δ) :
    phiIn ε q ∈ U4D ε δ := by
  have hcs := Real.sin_sq_add_cos_sq (q 1)
  have hq0 : 0 < q 0 := hq.1
  have hq0lt : q 0 < δ := hq.2.1
  have hq2 : 0 < q 2 := hq.2.2.2.2
  have hw2 : w2 (phiIn ε q) = q 2 ^ 2 + q 3 ^ 2 := by
    simp only [w2, phiIn, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    linear_combination (q 2 ^ 2 + q 3 ^ 2) * hcs
  have hrw : rwDot (phiIn ε q) = -ε * q 2 - q 0 * (q 2 ^ 2 + q 3 ^ 2) := by
    simp only [rwDot, phiIn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    linear_combination (-ε * q 2 - q 0 * (q 2 ^ 2 + q 3 ^ 2)) * hcs
  have hr2 : r2 (phiIn ε q) - ε ^ 2 = 2 * ε * q 0 * q 2 + q 0 ^ 2 * (q 2 ^ 2 + q 3 ^ 2) := by
    simp only [r2, phiIn, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    linear_combination (ε ^ 2 + 2 * ε * q 0 * q 2 + q 0 ^ 2 * (q 2 ^ 2 + q 3 ^ 2)) * hcs
  have hdisc : disc4D ε (phiIn ε q) = (ε * q 2) ^ 2 := by
    unfold disc4D; rw [hrw, hw2, hr2]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 0 < 2 * ε * q 0 * q 2 := by positivity
    have h2 : 0 ≤ q 0 ^ 2 * (q 2 ^ 2 + q 3 ^ 2) := by positivity
    linarith
  · have h1 : 0 < ε * q 2 := by positivity
    have h2 : 0 ≤ q 0 * (q 2 ^ 2 + q 3 ^ 2) := by positivity
    linarith
  · rw [hdisc]; positivity
  · rwa [tau4D_phiIn hε hq2]

private lemma psi4D_phiIn {ε δ : ℝ} (hε : 0 < ε) {q : Fin 4 → ℝ} (hq2 : 0 < q 2) :
    psi4D ε δ (phiIn ε q) = J4D (phiIn ε (Tparam δ q)) := by
  have htau := tau4D_phiIn hε hq2
  have hcs := Real.sin_sq_add_cos_sq (q 1)
  have hεne : ε ≠ 0 := hε.ne'
  set p := phiIn ε q
  have hp0 : p 0 = ε * Real.cos (q 1) - q 0 * (-q 2 * Real.cos (q 1) - q 3 * Real.sin (q 1)) := rfl
  have hp1 : p 1 = ε * Real.sin (q 1) - q 0 * (-q 2 * Real.sin (q 1) + q 3 * Real.cos (q 1)) := rfl
  have hp2 : p 2 = -q 2 * Real.cos (q 1) - q 3 * Real.sin (q 1) := rfl
  have hp3 : p 3 = -q 2 * Real.sin (q 1) + q 3 * Real.cos (q 1) := rfl
  have hrtx : p 0 + q 0 * p 2 = ε * Real.cos (q 1) := by rw [hp0, hp2]; ring
  have hrty : p 1 + q 0 * p 3 = ε * Real.sin (q 1) := by rw [hp1, hp3]; ring
  have hdwt : p 2 * (ε * Real.cos (q 1)) + p 3 * (ε * Real.sin (q 1)) = -ε * q 2 := by
    rw [hp2, hp3]; linear_combination (-ε * q 2) * hcs
  have hwpx : p 2 - (2 * (-ε * q 2) / ε ^ 2) * (ε * Real.cos (q 1)) =
      q 2 * Real.cos (q 1) - q 3 * Real.sin (q 1) := by
    rw [hp2]; field_simp [hεne]; ring
  have hwpy : p 3 - (2 * (-ε * q 2) / ε ^ 2) * (ε * Real.sin (q 1)) =
      q 2 * Real.sin (q 1) + q 3 * Real.cos (q 1) := by
    rw [hp3]; field_simp [hεne]; ring
  dsimp only [psi4D]
  rw [htau, hrtx, hrty, hdwt, hwpx, hwpy]
  funext i
  fin_cases i
  · change (ε * Real.cos (q 1) + (δ - q 0) * (q 2 * Real.cos (q 1) - q 3 * Real.sin (q 1))) =
      ε * Real.cos (q 1) - (δ - q 0) * (-q 2 * Real.cos (q 1) - (-q 3) * Real.sin (q 1))
    ring
  · change (ε * Real.sin (q 1) + (δ - q 0) * (q 2 * Real.sin (q 1) + q 3 * Real.cos (q 1))) =
      ε * Real.sin (q 1) - (δ - q 0) * (-q 2 * Real.sin (q 1) + (-q 3) * Real.cos (q 1))
    ring
  · change q 2 * Real.cos (q 1) - q 3 * Real.sin (q 1) =
      -(-q 2 * Real.cos (q 1) - (-q 3) * Real.sin (q 1))
    ring
  · change q 2 * Real.sin (q 1) + q 3 * Real.cos (q 1) =
      -(-q 2 * Real.sin (q 1) + (-q 3) * Real.cos (q 1))
    ring

private lemma phiIn_injOn {ε δ : ℝ} (hε : 0 < ε) :
    InjOn (phiIn ε) (S4D δ) := by
  intro q₁ hq₁ q₂ hq₂ heq
  have h0 : q₁ 0 = q₂ 0 := by
    rw [← tau4D_phiIn hε hq₁.2.2.2.2, ← tau4D_phiIn hε hq₂.2.2.2.2, heq]
  have hcos : Real.cos (q₁ 1) = Real.cos (q₂ 1) := by
    have hr := congrFun heq 0
    have hw := congrFun heq 2
    simp only [phiIn, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue] at hr hw
    have : ε * Real.cos (q₁ 1) = ε * Real.cos (q₂ 1) := by
      rw [← h0] at hr; linarith [congrArg (q₁ 0 * ·) hw]
    exact mul_left_cancel₀ hε.ne' this
  have hsin : Real.sin (q₁ 1) = Real.sin (q₂ 1) := by
    have hr := congrFun heq 1
    have hw := congrFun heq 3
    change ε * Real.sin (q₁ 1) - q₁ 0 * (-q₁ 2 * Real.sin (q₁ 1) + q₁ 3 * Real.cos (q₁ 1)) =
      ε * Real.sin (q₂ 1) - q₂ 0 * (-q₂ 2 * Real.sin (q₂ 1) + q₂ 3 * Real.cos (q₂ 1)) at hr
    change -q₁ 2 * Real.sin (q₁ 1) + q₁ 3 * Real.cos (q₁ 1) =
      -q₂ 2 * Real.sin (q₂ 1) + q₂ 3 * Real.cos (q₂ 1) at hw
    have : ε * Real.sin (q₁ 1) = ε * Real.sin (q₂ 1) := by
      rw [← h0] at hr; linarith [congrArg (q₁ 0 * ·) hw]
    exact mul_left_cancel₀ hε.ne' this
  have h1 : q₁ 1 = q₂ 1 := by
    have harg₁ : Complex.arg ((Real.cos (q₁ 1) : ℂ) + (Real.sin (q₁ 1) : ℂ) * Complex.I) = q₁ 1 := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.arg_cos_add_sin_mul_I ⟨hq₁.2.2.1, hq₁.2.2.2.1⟩
    have harg₂ : Complex.arg ((Real.cos (q₂ 1) : ℂ) + (Real.sin (q₂ 1) : ℂ) * Complex.I) = q₂ 1 := by
      simpa [Complex.ofReal_cos, Complex.ofReal_sin] using
        Complex.arg_cos_add_sin_mul_I ⟨hq₂.2.2.1, hq₂.2.2.2.1⟩
    rw [← harg₁, ← harg₂, hcos, hsin]
  have h2 : q₁ 2 = q₂ 2 := by
    have hwx := congrFun heq 2
    have hwy := congrFun heq 3
    simp only [phiIn, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, h1] at hwx hwy
    have hcs := Real.sin_sq_add_cos_sq (q₂ 1)
    linear_combination -Real.cos (q₂ 1) * hwx - Real.sin (q₂ 1) * hwy + (q₂ 2 - q₁ 2) * hcs
  have h3 : q₁ 3 = q₂ 3 := by
    have hwx := congrFun heq 2
    have hwy := congrFun heq 3
    simp only [phiIn, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, h1] at hwx hwy
    have hcs := Real.sin_sq_add_cos_sq (q₂ 1)
    linear_combination -Real.sin (q₂ 1) * hwx + Real.cos (q₂ 1) * hwy + (q₂ 3 - q₁ 3) * hcs
  funext i
  fin_cases i <;> assumption

private lemma w2_pos_of_mem_U4D {ε δ : ℝ} {p : Fin 4 → ℝ} (hp : p ∈ U4D ε δ) :
    0 < w2 p := by
  by_contra h
  push Not at h
  have hw2_0 : w2 p = 0 := le_antisymm h (by unfold w2; positivity)
  have hp2 : p 2 = 0 := by unfold w2 at hw2_0; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
  have hp3 : p 3 = 0 := by unfold w2 at hw2_0; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
  have hrw := hp.2.1
  unfold rwDot at hrw; rw [hp2, hp3] at hrw; linarith

private lemma tau4D_pos_of_mem_U4D {ε δ : ℝ} {p : Fin 4 → ℝ} (hp : p ∈ U4D ε δ) :
    0 < tau4D ε p := by
  have hw2_pos := w2_pos_of_mem_U4D hp
  unfold tau4D
  apply div_pos _ hw2_pos
  have hsq : Real.sqrt (disc4D ε p) < -rwDot p := by
    rw [Real.sqrt_lt' (by linarith [hp.2.1])]
    unfold disc4D
    nlinarith [hp.1]
  linarith

private lemma phiIn_surj_U4D {ε δ : ℝ} (hε : 0 < ε) :
    U4D ε δ ⊆ phiIn ε '' S4D δ := by
  intro p hp
  obtain ⟨hr2, hrw, hdisc, htau_lt⟩ := hp
  have hw2_pos := w2_pos_of_mem_U4D ⟨hr2, hrw, hdisc, htau_lt⟩
  have htau_pos := tau4D_pos_of_mem_U4D ⟨hr2, hrw, hdisc, htau_lt⟩
  set τ := tau4D ε p
  set rtx := p 0 + τ * p 2
  set rty := p 1 + τ * p 3
  have hrt2 : rtx ^ 2 + rty ^ 2 = ε ^ 2 := by
    have hsq : rtx ^ 2 + rty ^ 2 - ε ^ 2 = w2 p * τ ^ 2 + 2 * rwDot p * τ + (r2 p - ε ^ 2) := by
      simp only [rtx, rty, w2, rwDot, r2]; ring
    have hquad : w2 p * τ ^ 2 + 2 * rwDot p * τ + (r2 p - ε ^ 2) = 0 := by
      dsimp only [τ, tau4D]
      have hne := hw2_pos.ne'
      have hsqrt2 : Real.sqrt (disc4D ε p) ^ 2 = disc4D ε p := Real.sq_sqrt hdisc.le
      field_simp [hne]
      have hd : disc4D ε p = (rwDot p) ^ 2 - w2 p * (r2 p - ε ^ 2) := rfl
      linear_combination hsqrt2 + hd
    linarith
  set z : ℂ := ⟨rtx, rty⟩
  have hz_norm : ‖z‖ = ε := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (rtx * rtx + rty * rty) = ε
    rw [show rtx * rtx + rty * rty = ε ^ 2 by nlinarith [hrt2], Real.sqrt_sq hε.le]
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz_norm; linarith
  set θ := z.arg
  have hcos : ε * Real.cos θ = rtx := by
    have h := Complex.cos_arg hz_ne
    change Real.cos θ = rtx / ‖z‖ at h
    rw [h, hz_norm, mul_div_cancel₀ _ hε.ne']
  have hsin : ε * Real.sin θ = rty := by
    have h := Complex.sin_arg z
    change Real.sin θ = rty / ‖z‖ at h
    rw [h, hz_norm, mul_div_cancel₀ _ hε.ne']
  set vn := -(p 2 * Real.cos θ + p 3 * Real.sin θ)
  set vt := -p 2 * Real.sin θ + p 3 * Real.cos θ
  have hvn_pos : 0 < vn := by
    have hdot : p 2 * rtx + p 3 * rty = -Real.sqrt (disc4D ε p) := by
      have hne := hw2_pos.ne'
      dsimp only [rtx, rty, τ, tau4D]
      have : p 2 * (p 0 + (-rwDot p - Real.sqrt (disc4D ε p)) / w2 p * p 2) +
          p 3 * (p 1 + (-rwDot p - Real.sqrt (disc4D ε p)) / w2 p * p 3) =
          rwDot p + (-rwDot p - Real.sqrt (disc4D ε p)) / w2 p * w2 p := by
        simp only [rwDot, w2]; ring
      rw [this, div_mul_cancel₀ _ hne]; ring
    have heq : ε * vn = Real.sqrt (disc4D ε p) := by
      dsimp only [vn]
      linear_combination -p 2 * hcos - p 3 * hsin - hdot
    have hsq_pos : 0 < Real.sqrt (disc4D ε p) := Real.sqrt_pos.mpr hdisc
    nlinarith
  refine ⟨![τ, θ, vn, vt], ⟨htau_pos, htau_lt, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, hvn_pos⟩, ?_⟩
  have hcs := Real.sin_sq_add_cos_sq θ
  have hwx : -vn * Real.cos θ - vt * Real.sin θ = p 2 := by
    dsimp only [vn, vt]; linear_combination p 2 * hcs
  have hwy : -vn * Real.sin θ + vt * Real.cos θ = p 3 := by
    dsimp only [vn, vt]; linear_combination p 3 * hcs
  funext i
  fin_cases i
  · change ε * Real.cos θ - τ * (-vn * Real.cos θ - vt * Real.sin θ) = p 0
    rw [hcos, hwx]; dsimp only [rtx]; ring
  · change ε * Real.sin θ - τ * (-vn * Real.sin θ + vt * Real.cos θ) = p 1
    rw [hsin, hwy]; dsimp only [rty]; ring
  · change -vn * Real.cos θ - vt * Real.sin θ = p 2
    exact hwx
  · change -vn * Real.sin θ + vt * Real.cos θ = p 3
    exact hwy

private lemma measurePreserving_J4D : MeasurePreserving J4D volume volume := by
  have heq : J4D = fun (p : Fin 4 → ℝ) (i : Fin 4) =>
      (match i with | 0 => id | 1 => id | 2 => (fun x : ℝ => -x) | 3 => (fun x : ℝ => -x)) (p i) := by
    funext p i; fin_cases i <;> rfl
  rw [heq]
  refine MeasureTheory.measurePreserving_pi _ _ fun i => ?_
  fin_cases i
  · exact MeasurePreserving.id _
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_neg volume
  · exact Measure.measurePreserving_neg volume

private lemma measurePreserving_Tparam (δ : ℝ) : MeasurePreserving (Tparam δ) volume volume := by
  have heq : Tparam δ = fun (p : Fin 4 → ℝ) (i : Fin 4) =>
      (match i with | 0 => (fun x : ℝ => δ - x) | 1 => id | 2 => id | 3 => (fun x : ℝ => -x)) (p i) := by
    funext p i; fin_cases i <;> rfl
  rw [heq]
  refine MeasureTheory.measurePreserving_pi _ _ fun i => ?_
  fin_cases i
  · exact Measure.measurePreserving_sub_left volume δ
  · exact MeasurePreserving.id _
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_neg volume

private lemma measurable_r2 : Measurable r2 :=
  ((measurable_pi_apply 0).pow_const 2).add ((measurable_pi_apply 1).pow_const 2)

private lemma measurable_w2 : Measurable w2 :=
  ((measurable_pi_apply 2).pow_const 2).add ((measurable_pi_apply 3).pow_const 2)

private lemma measurable_rwDot : Measurable rwDot :=
  ((measurable_pi_apply 0).mul (measurable_pi_apply 2)).add
    ((measurable_pi_apply 1).mul (measurable_pi_apply 3))

private lemma measurable_disc4D (ε : ℝ) : Measurable (disc4D ε) :=
  (measurable_rwDot.pow_const 2).sub (measurable_w2.mul (measurable_r2.sub measurable_const))

private lemma measurable_tau4D (ε : ℝ) : Measurable (tau4D ε) :=
  (measurable_rwDot.neg.sub ((measurable_disc4D ε).sqrt)).div measurable_w2

private lemma measurable_psi4D (ε δ : ℝ) : Measurable (psi4D ε δ) := by
  have hτ := measurable_tau4D ε
  have hrtx : Measurable (fun p : Fin 4 → ℝ => p 0 + tau4D ε p * p 2) :=
    (measurable_pi_apply 0).add (hτ.mul (measurable_pi_apply 2))
  have hrty : Measurable (fun p : Fin 4 → ℝ => p 1 + tau4D ε p * p 3) :=
    (measurable_pi_apply 1).add (hτ.mul (measurable_pi_apply 3))
  have hdwt : Measurable (fun p : Fin 4 → ℝ => p 2 * (p 0 + tau4D ε p * p 2) + p 3 * (p 1 + tau4D ε p * p 3)) :=
    ((measurable_pi_apply 2).mul hrtx).add ((measurable_pi_apply 3).mul hrty)
  have hwpx : Measurable (fun p : Fin 4 → ℝ =>
      p 2 - (2 * (p 2 * (p 0 + tau4D ε p * p 2) + p 3 * (p 1 + tau4D ε p * p 3)) / ε ^ 2) * (p 0 + tau4D ε p * p 2)) :=
    (measurable_pi_apply 2).sub (((measurable_const.mul hdwt).div measurable_const).mul hrtx)
  have hwpy : Measurable (fun p : Fin 4 → ℝ =>
      p 3 - (2 * (p 2 * (p 0 + tau4D ε p * p 2) + p 3 * (p 1 + tau4D ε p * p 3)) / ε ^ 2) * (p 1 + tau4D ε p * p 3)) :=
    (measurable_pi_apply 3).sub (((measurable_const.mul hdwt).div measurable_const).mul hrty)
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i
  · exact hrtx.add ((measurable_const.sub hτ).mul hwpx)
  · exact hrty.add ((measurable_const.sub hτ).mul hwpy)
  · exact hwpx
  · exact hwpy

private lemma measurableSet_U4D (ε δ : ℝ) : MeasurableSet (U4D ε δ) :=
  (measurableSet_lt measurable_const measurable_r2).inter
    ((measurableSet_lt measurable_rwDot measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_disc4D ε)).inter
        (measurableSet_lt (measurable_tau4D ε) measurable_const)))

private lemma measurableSet_S4D (δ : ℝ) : MeasurableSet (S4D δ) :=
  (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    ((measurableSet_lt (measurable_pi_apply 0) measurable_const).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
        ((measurableSet_le (measurable_pi_apply 1) measurable_const).inter
          (measurableSet_lt measurable_const (measurable_pi_apply 2)))))

private lemma measurable_phiIn (ε : ℝ) : Measurable (phiIn ε) := by
  have hc : Measurable (fun q : Fin 4 → ℝ => Real.cos (q 1)) := Real.continuous_cos.measurable.comp (measurable_pi_apply 1)
  have hs : Measurable (fun q : Fin 4 → ℝ => Real.sin (q 1)) := Real.continuous_sin.measurable.comp (measurable_pi_apply 1)
  have hwx : Measurable (fun q : Fin 4 → ℝ => -q 2 * Real.cos (q 1) - q 3 * Real.sin (q 1)) :=
    ((measurable_pi_apply 2).neg.mul hc).sub ((measurable_pi_apply 3).mul hs)
  have hwy : Measurable (fun q : Fin 4 → ℝ => -q 2 * Real.sin (q 1) + q 3 * Real.cos (q 1)) :=
    ((measurable_pi_apply 2).neg.mul hs).add ((measurable_pi_apply 3).mul hc)
  refine measurable_pi_lambda _ fun i => ?_
  fin_cases i
  · exact (measurable_const.mul hc).sub ((measurable_pi_apply 0).mul hwx)
  · exact (measurable_const.mul hs).sub ((measurable_pi_apply 0).mul hwy)
  · exact hwx
  · exact hwy

private lemma psi4D_inv_on_U4D {ε δ : ℝ} (hε : 0 < ε) {p : Fin 4 → ℝ} (hp : p ∈ U4D ε δ) :
    J4D (psi4D ε δ p) ∈ U4D ε δ ∧ J4D (psi4D ε δ (J4D (psi4D ε δ p))) = p := by
  obtain ⟨q, hq, rfl⟩ := phiIn_surj_U4D hε hp
  have hTmem : Tparam δ q ∈ S4D δ := by
    refine ⟨?_, ?_, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩
    · simp only [Tparam, Matrix.cons_val_zero]; linarith [hq.2.1]
    · simp only [Tparam, Matrix.cons_val_zero]; linarith [hq.1]
  have h1 : J4D (psi4D ε δ (phiIn ε q)) = phiIn ε (Tparam δ q) := by
    rw [psi4D_phiIn hε hq.2.2.2.2, J4D_invol]
  rw [h1]
  refine ⟨phiIn_mem_U4D hε hTmem, ?_⟩
  rw [psi4D_phiIn hε hTmem.2.2.2.2, J4D_invol, Tparam_invol]

private lemma volume_psi4D_image {ε δ : ℝ} (hε : 0 < ε)
    {A : Set (Fin 4 → ℝ)} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ U4D ε δ) :
    MeasurableSet (psi4D ε δ '' A) ∧ volume (psi4D ε δ '' A) = volume A := by
  have himg_eq : psi4D ε δ '' A = (J4D ⁻¹' U4D ε δ) ∩ (fun p => J4D (psi4D ε δ (J4D p))) ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := psi4D_inv_on_U4D hε (hA_sub hx)
      exact ⟨h1, by simpa [mem_preimage, h2] using hx⟩
    · rintro ⟨hyU, hyA⟩
      obtain ⟨_, h2⟩ := psi4D_inv_on_U4D hε hyU
      refine ⟨J4D (psi4D ε δ (J4D y)), hyA, ?_⟩
      have h3 := congrArg J4D h2
      simpa [J4D_invol] using h3
  have hmeas_img : MeasurableSet (psi4D ε δ '' A) := by
    rw [himg_eq]
    have hJ : Measurable J4D := measurePreserving_J4D.measurable
    exact (measurableSet_U4D ε δ |>.preimage hJ).inter
      (hA_meas.preimage (hJ.comp ((measurable_psi4D ε δ).comp hJ)))
  refine ⟨hmeas_img, ?_⟩
  set B : Set (Fin 4 → ℝ) := S4D δ ∩ phiIn ε ⁻¹' A
  have hB_meas : MeasurableSet B := (measurableSet_S4D δ).inter (hA_meas.preimage (measurable_phiIn ε))
  have hB_img : phiIn ε '' B = A := by
    ext p
    constructor
    · rintro ⟨q, ⟨_, hqA⟩, rfl⟩; exact hqA
    · intro hp
      obtain ⟨q, hqS, rfl⟩ := phiIn_surj_U4D hε (hA_sub hp)
      exact ⟨q, ⟨hqS, hp⟩, rfl⟩
  have hTB_sub : Tparam δ '' B ⊆ S4D δ := by
    rintro _ ⟨q, ⟨hqS, _⟩, rfl⟩
    refine ⟨?_, ?_, hqS.2.2.1, hqS.2.2.2.1, hqS.2.2.2.2⟩
    · simp only [Tparam, Matrix.cons_val_zero]; linarith [hqS.2.1]
    · simp only [Tparam, Matrix.cons_val_zero]; linarith [hqS.1]
  have hTB_eq : Tparam δ '' B = Tparam δ ⁻¹' B := by
    ext q
    constructor
    · rintro ⟨q', hq', rfl⟩; simpa [mem_preimage, Tparam_invol] using hq'
    · intro hq; exact ⟨Tparam δ q, hq, Tparam_invol δ q⟩
  have hTB_meas : MeasurableSet (Tparam δ '' B) := by
    rw [hTB_eq]; exact hB_meas.preimage (measurePreserving_Tparam δ).measurable
  have hpsi_img : psi4D ε δ '' A = J4D '' (phiIn ε '' (Tparam δ '' B)) := by
    rw [← hB_img]
    ext y
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      rw [psi4D_phiIn hε hq.1.2.2.2.2]
      exact ⟨phiIn ε (Tparam δ q), ⟨Tparam δ q, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
      exact ⟨phiIn ε q, ⟨q, hq, rfl⟩, psi4D_phiIn hε hq.1.2.2.2.2⟩
  have hvol_phiIn : ∀ S : Set (Fin 4 → ℝ), MeasurableSet S → S ⊆ S4D δ →
      volume (phiIn ε '' S) = ∫⁻ q in S, ENNReal.ofReal (ε * q 2) ∂volume := by
    intro S hS hSsub
    have h := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image (μ := volume)
      hS (fun q _ => (hasFDerivAt_phiIn ε q).hasFDerivWithinAt) ((phiIn_injOn hε).mono hSsub)
    rw [← h]
    refine setLIntegral_congr_fun hS fun q hq => ?_
    rw [LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin', det_jacIn]
    have hq2 : 0 < q 2 := (hSsub hq).2.2.2.2
    rw [abs_of_neg (by nlinarith : -ε * q 2 < 0)]
    ring_nf
  have hJ_vol : ∀ S : Set (Fin 4 → ℝ), volume (J4D '' S) = volume S := by
    intro S
    have hEq : J4D '' S = J4D ⁻¹' S := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simpa [mem_preimage, J4D_invol] using hx
      · intro hy; exact ⟨J4D y, hy, J4D_invol y⟩
    rw [hEq, measurePreserving_J4D.measure_preimage_emb
      (MeasurableEquiv.mk (Equiv.mk J4D J4D J4D_invol J4D_invol)
        measurePreserving_J4D.measurable measurePreserving_J4D.measurable).measurableEmbedding]
  rw [hpsi_img, hJ_vol, hvol_phiIn _ hTB_meas hTB_sub, ← hB_img, hvol_phiIn B hB_meas inter_subset_left]
  rw [hTB_eq]
  have hTemb : MeasurableEmbedding (Tparam δ) :=
    (MeasurableEquiv.mk (Equiv.mk (Tparam δ) (Tparam δ) (Tparam_invol δ) (Tparam_invol δ))
      (measurePreserving_Tparam δ).measurable (measurePreserving_Tparam δ).measurable).measurableEmbedding
  have hcomp := (measurePreserving_Tparam δ).setLIntegral_comp_preimage_emb hTemb
    (fun q : Fin 4 → ℝ => ENNReal.ofReal (ε * q 2)) B
  rw [← hcomp]
  refine setLIntegral_congr_fun (hB_meas.preimage (measurePreserving_Tparam δ).measurable) fun q _ => ?_
  simp [Tparam]

end PairLiouville

theorem PairLiouville.solution : StepSplit.H1 := by
  open PairLiouville in
  intro ε δ hε _hδ r2' w2' rwDot' disc' tau' U' psi' J' hr2 hw2 hrw hdisc htau hU hpsi hJ
  have hr2_eq : r2' = r2 := funext hr2
  have hw2_eq : w2' = w2 := funext hw2
  have hrw_eq : rwDot' = rwDot := funext hrw
  subst hr2_eq hw2_eq hrw_eq
  have hdisc_eq : disc' = disc4D ε := funext hdisc
  subst hdisc_eq
  have htau_eq : tau' = tau4D ε := funext htau
  subst htau_eq
  have hU_eq : U' = U4D ε δ := hU
  have hpsi_eq : psi' = psi4D ε δ := funext hpsi
  have hJ_eq : J' = J4D := funext hJ
  subst hU_eq hpsi_eq hJ_eq
  exact ⟨fun p hp => psi4D_inv_on_U4D hε hp, fun A hA hAsub => volume_psi4D_image hε hA hAsub⟩

end
section

namespace TwoNearBound

open OMA.S_mo_463063
open Set MeasureTheory
open scoped ENNReal

private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def curryEquiv (n : ℕ) : (Fin n × Fin 2 → ℝ) ≃ᵐ (Fin n → Fin 2 → ℝ) where
  toEquiv := Equiv.curry (Fin n) (Fin 2) ℝ
  measurable_toFun := measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun d => measurable_pi_apply (i, d)
  measurable_invFun := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

private lemma volume_preserving_curryEquiv (n : ℕ) :
    MeasurePreserving (curryEquiv n) volume volume := by
  have hsymm : MeasurePreserving (curryEquiv n).symm volume volume := by
    refine ⟨(curryEquiv n).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [(curryEquiv n).symm.map_apply]
    have hpre : (curryEquiv n).symm ⁻¹' Set.pi Set.univ s =
        Set.pi Set.univ (fun i : Fin n => Set.pi Set.univ (fun d : Fin 2 => s (i, d))) := by
      ext f
      simp [curryEquiv, Equiv.curry]
    rw [hpre, MeasureTheory.volume_pi_pi]
    simp_rw [MeasureTheory.volume_pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin n × Fin 2 => volume (s p))).symm
  exact hsymm.symm

private noncomputable def configEquiv (n : ℕ) : Config n ≃ᵐ (Fin n → Vec2) :=
  ((MeasurableEquiv.toLp 2 (Fin n × Fin 2 → ℝ)).symm.trans (curryEquiv n)).trans
    (MeasurableEquiv.piCongrRight (fun _ : Fin n => MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private lemma configEquiv_apply {n : ℕ} (x : Config n) (i : Fin n) (d : Fin 2) :
    configEquiv n x i d = x (i, d) := rfl

private lemma volume_preserving_configEquiv (n : ℕ) :
    MeasurePreserving (configEquiv n) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin n × Fin 2 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n × Fin 2)
  have h2 : MeasurePreserving (curryEquiv n) volume volume :=
    volume_preserving_curryEquiv n
  have h3 : MeasurePreserving
      (MeasurableEquiv.piCongrRight (fun _ : Fin n => MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      volume volume := by
    have h := MeasureTheory.measurePreserving_pi
      (fun _ : Fin n => (volume : Measure (Fin 2 → ℝ)))
      (fun _ : Fin n => (volume : Measure Vec2))
      (fun _ : Fin n => PiLp.volume_preserving_toLp (ι := Fin 2))
    have heq : ⇑(MeasurableEquiv.piCongrRight (fun _ : Fin n => MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) =
        (fun (a : Fin n → Fin 2 → ℝ) (i : Fin n) => WithLp.toLp 2 (a i)) := by
      funext a i; rfl
    rw [heq]
    simpa only [MeasureTheory.volume_pi] using h
  exact h3.comp (h2.comp h1)

private lemma separationSq_eq_dist_sq {n : ℕ} (x : Config n) (i j : Fin n) :
    separationSq x i j = dist (configEquiv n x i) (configEquiv n x j) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  unfold separationSq
  refine Finset.sum_congr rfl fun d _ => ?_
  change (x (i, d) - x (j, d)) ^ 2 = ‖(configEquiv n x i - configEquiv n x j) d‖ ^ 2
  rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, configEquiv_apply, configEquiv_apply]

private def Box (R : Fin 2 → ℝ) (ε : ℝ) : Set Vec2 :=
  {v | ∀ d : Fin 2, |v d| ≤ R d - ε}

private def Slab (R : Fin 2 → ℝ) (ε δ M : ℝ) (d : Fin 2) (b : Bool) : Set Vec2 :=
  {v | (∀ d' : Fin 2, |v d'| ≤ R d' - ε) ∧
    R d - ε - 2 * δ * M ≤ (if b then (1 : ℝ) else -1) * v d}

private def Annulus (c : Vec2) (ε h : ℝ) : Set Vec2 :=
  Metric.closedBall c (ε + h) \ Metric.closedBall c ε

private lemma measurableSet_box (R : Fin 2 → ℝ) (ε : ℝ) : MeasurableSet (Box R ε) := by
  have heq : Box R ε = ⋂ d : Fin 2, {v : Vec2 | |v d| ≤ R d - ε} := by
    ext v; simp [Box]
  rw [heq]
  exact MeasurableSet.iInter fun d =>
    (isClosed_le (continuous_abs.comp (EuclideanSpace.proj d).continuous) continuous_const).measurableSet

private lemma measurableSet_slab (R : Fin 2 → ℝ) (ε δ M : ℝ) (d : Fin 2) (b : Bool) :
    MeasurableSet (Slab R ε δ M d b) := by
  refine (measurableSet_box R ε).inter ?_
  exact (isClosed_le continuous_const
    (continuous_const.mul (EuclideanSpace.proj d).continuous)).measurableSet

private lemma volume_box_le (R : Fin 2 → ℝ) (ε : ℝ) (hε : 0 < ε) (hR : ∀ d, 2 * ε < R d) :
    volume (Box R ε) ≤ ENNReal.ofReal (4 * (max (R 0) (R 1)) ^ 2) := by
  set B : ℝ := max (R 0) (R 1)
  have hB : 0 ≤ B := le_trans (by linarith [hR 0]) (le_max_left (R 0) (R 1))
  have hRle : ∀ d : Fin 2, R d - ε ≤ B := by
    intro d
    fin_cases d
    · change R 0 - ε ≤ B; linarith [le_max_left (R 0) (R 1)]
    · change R 1 - ε ≤ B; linarith [le_max_right (R 0) (R 1)]
  set e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hsub : Box R ε ⊆ e ⁻¹' Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-B) B) := by
    intro v hv d _
    change v d ∈ Set.Icc (-B) B
    have h1 := abs_le.mp (hv d)
    have h2 := hRle d
    exact ⟨by linarith, by linarith⟩
  have hmeas : MeasurableSet (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-B) B)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  calc volume (Box R ε)
      ≤ volume (e ⁻¹' Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-B) B)) := measure_mono hsub
    _ = volume (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-B) B)) :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage
          hmeas.nullMeasurableSet
    _ = ∏ _ : Fin 2, volume (Set.Icc (-B) B) := MeasureTheory.volume_pi_pi _
    _ = ENNReal.ofReal (2 * B) * ENNReal.ofReal (2 * B) := by
        rw [Fin.prod_univ_two, Real.volume_Icc, show B - -B = 2 * B by ring]
    _ = ENNReal.ofReal (4 * B ^ 2) := by
        rw [← ENNReal.ofReal_mul (by linarith)]
        congr 1; ring

private def slabIcc (R : Fin 2 → ℝ) (ε δ M : ℝ) (d : Fin 2) (b : Bool) : Set ℝ :=
  if b then Set.Icc (R d - ε - 2 * δ * M) (R d - ε)
  else Set.Icc (-(R d - ε)) (-(R d - ε) + 2 * δ * M)

private lemma volume_slabIcc (R : Fin 2 → ℝ) (ε δ M : ℝ) (d : Fin 2) (b : Bool) :
    volume (slabIcc R ε δ M d b) = ENNReal.ofReal (2 * δ * M) := by
  cases b <;> simp only [slabIcc, Bool.false_eq_true, ↓reduceIte, Real.volume_Icc] <;>
    congr 1 <;> ring

private lemma mem_slabIcc_of_mem_slab {R : Fin 2 → ℝ} {ε δ M : ℝ} {d : Fin 2} {b : Bool}
    {v : Vec2} (hv : v ∈ Slab R ε δ M d b) : v d ∈ slabIcc R ε δ M d b := by
  have h1 := abs_le.mp (hv.1 d)
  have h2 := hv.2
  cases b <;> simp only [slabIcc, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
    Set.mem_Icc] at h2 ⊢ <;> constructor <;> linarith

private lemma volume_slab_le (R : Fin 2 → ℝ) (ε δ M : ℝ) (hε : 0 < ε)
    (hR : ∀ d, 2 * ε < R d) (hδ : 0 < δ) (hM : 0 < M) (d : Fin 2) (b : Bool) :
    volume (Slab R ε δ M d b) ≤ ENNReal.ofReal (4 * max (R 0) (R 1) * M * δ) := by
  set B : ℝ := max (R 0) (R 1)
  have hB : 0 ≤ B := le_trans (by linarith [hR 0]) (le_max_left (R 0) (R 1))
  have hRle : ∀ d' : Fin 2, R d' - ε ≤ B := by
    intro d'
    fin_cases d'
    · change R 0 - ε ≤ B; linarith [le_max_left (R 0) (R 1)]
    · change R 1 - ε ≤ B; linarith [le_max_right (R 0) (R 1)]
  set e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  set S_box : Fin 2 → Set ℝ := fun d' => if d' = d then slabIcc R ε δ M d b else Set.Icc (-B) B
  have hsub : Slab R ε δ M d b ⊆ e ⁻¹' Set.pi Set.univ S_box := by
    intro v hv d' _
    change v d' ∈ S_box d'
    by_cases hd' : d' = d
    · subst hd'
      simp only [S_box, ↓reduceIte]
      exact mem_slabIcc_of_mem_slab hv
    · simp only [S_box, hd', ↓reduceIte, Set.mem_Icc]
      have h1 := abs_le.mp (hv.1 d')
      have h2 := hRle d'
      exact ⟨by linarith, by linarith⟩
  have hmeas : MeasurableSet (Set.pi Set.univ S_box) := by
    refine MeasurableSet.univ_pi fun d' => ?_
    by_cases hd' : d' = d
    · subst hd'; cases b <;> simp [S_box, slabIcc, measurableSet_Icc]
    · simp [S_box, hd', measurableSet_Icc]
  calc volume (Slab R ε δ M d b)
      ≤ volume (e ⁻¹' Set.pi Set.univ S_box) := measure_mono hsub
    _ = volume (Set.pi Set.univ S_box) :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage
          hmeas.nullMeasurableSet
    _ = ∏ d' : Fin 2, volume (S_box d') := MeasureTheory.volume_pi_pi _
    _ = ENNReal.ofReal (2 * δ * M) * ENNReal.ofReal (2 * B) := by
        rw [Fin.prod_univ_two]
        fin_cases d
        · dsimp only [S_box]
          rw [if_pos (by decide), if_neg (by decide), volume_slabIcc, Real.volume_Icc,
            show B - -B = 2 * B by ring]
        · dsimp only [S_box]
          rw [if_neg (by decide), if_pos (by decide), volume_slabIcc, Real.volume_Icc,
            show B - -B = 2 * B by ring, mul_comm]
    _ = ENNReal.ofReal (4 * B * M * δ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma volume_slab_inter_slab_ne_le (R : Fin 2 → ℝ) (ε δ M : ℝ)
    (hδ : 0 < δ) (hM : 0 < M) {d₁ d₂ : Fin 2} (hne : d₁ ≠ d₂) (b₁ b₂ : Bool) :
    volume (Slab R ε δ M d₁ b₁ ∩ Slab R ε δ M d₂ b₂) ≤ ENNReal.ofReal ((2 * M) ^ 2 * δ ^ 2) := by
  set e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  set S_box : Fin 2 → Set ℝ := fun d' => if d' = d₁ then slabIcc R ε δ M d₁ b₁ else slabIcc R ε δ M d₂ b₂
  have hsub : Slab R ε δ M d₁ b₁ ∩ Slab R ε δ M d₂ b₂ ⊆ e ⁻¹' Set.pi Set.univ S_box := by
    intro v ⟨hv1, hv2⟩ d' _
    change v d' ∈ S_box d'
    by_cases hd' : d' = d₁
    · subst hd'
      simp only [S_box, ↓reduceIte]
      exact mem_slabIcc_of_mem_slab hv1
    · have hd'2 : d' = d₂ := by
        fin_cases d₁ <;> fin_cases d₂ <;> fin_cases d' <;> simp_all
      subst hd'2
      simp only [S_box, hd', ↓reduceIte]
      exact mem_slabIcc_of_mem_slab hv2
  have hmeas : MeasurableSet (Set.pi Set.univ S_box) := by
    refine MeasurableSet.univ_pi fun d' => ?_
    by_cases hd' : d' = d₁
    · subst hd'; cases b₁ <;> simp [S_box, slabIcc, measurableSet_Icc]
    · cases b₂ <;> simp [S_box, hd', slabIcc, measurableSet_Icc]
  calc volume (Slab R ε δ M d₁ b₁ ∩ Slab R ε δ M d₂ b₂)
      ≤ volume (e ⁻¹' Set.pi Set.univ S_box) := measure_mono hsub
    _ = volume (Set.pi Set.univ S_box) :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2)).measure_preimage
          hmeas.nullMeasurableSet
    _ = ∏ d' : Fin 2, volume (S_box d') := MeasureTheory.volume_pi_pi _
    _ = ENNReal.ofReal (2 * δ * M) * ENNReal.ofReal (2 * δ * M) := by
        rw [Fin.prod_univ_two]
        fin_cases d₁ <;> fin_cases d₂
        · exact absurd rfl hne
        · simp [S_box, volume_slabIcc]
        · simp [S_box, volume_slabIcc]
        · exact absurd rfl hne
    _ = ENNReal.ofReal ((2 * M) ^ 2 * δ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma volume_annulus_le (c : Vec2) (ε h : ℝ) (hε : 0 < ε) (hh : 0 < h) (hhε : h ≤ ε) :
    volume (Annulus c ε h) ≤
      ENNReal.ofReal (3 * ε * (volume (Metric.ball (0 : Vec2) 1)).toReal * h) := by
  set V1 : ℝ := (volume (Metric.ball (0 : Vec2) 1)).toReal
  have hV1_fin : volume (Metric.ball (0 : Vec2) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hV1_eq : volume (Metric.ball (0 : Vec2) 1) = ENNReal.ofReal V1 :=
    (ENNReal.ofReal_toReal hV1_fin).symm
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hfinrank : Module.finrank ℝ Vec2 = 2 := by
    simp [Vec2]
  have hsub : Metric.closedBall c ε ⊆ Metric.closedBall c (ε + h) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hdiff : volume (Annulus c ε h) =
      volume (Metric.closedBall c (ε + h)) - volume (Metric.closedBall c ε) :=
    measure_sdiff hsub Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
      measure_closedBall_lt_top.ne
  rw [hdiff, Measure.addHaar_closedBall volume c (by linarith : 0 ≤ ε + h),
    Measure.addHaar_closedBall volume c hε.le, hfinrank, hV1_eq,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg _) hV1_nn)]
  apply ENNReal.ofReal_le_ofReal
  have hquad : (ε + h) ^ 2 - ε ^ 2 ≤ 3 * ε * h := by nlinarith
  calc (ε + h) ^ 2 * V1 - ε ^ 2 * V1
      = ((ε + h) ^ 2 - ε ^ 2) * V1 := by ring
    _ ≤ (3 * ε * h) * V1 := mul_le_mul_of_nonneg_right hquad hV1_nn
    _ = 3 * ε * V1 * h := by ring

private noncomputable def peelEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι) :
    (ι → Vec2) ≃ᵐ Vec2 × ({k : ι // k ≠ q} → Vec2) where
  toEquiv :=
    { toFun := fun x => (x q, fun k => x k.1)
      invFun := fun p k => if h : k = q then p.1 else p.2 ⟨k, h⟩
      left_inv := fun x => by
        funext k
        by_cases h : k = q <;> simp [h]
      right_inv := fun ⟨v, y⟩ => by
        apply Prod.ext
        · simp
        · funext ⟨k, hk⟩
          simp [hk] }
  measurable_toFun :=
    (measurable_pi_apply q).prodMk (measurable_pi_iff.mpr fun k => measurable_pi_apply k.1)
  measurable_invFun := measurable_pi_iff.mpr fun k => by
    change Measurable (fun p : Vec2 × ({k : ι // k ≠ q} → Vec2) =>
      if hk : k = q then p.1 else p.2 ⟨k, hk⟩)
    by_cases h : k = q
    · have : (fun p : Vec2 × ({k : ι // k ≠ q} → Vec2) =>
          if hk : k = q then p.1 else p.2 ⟨k, hk⟩) = Prod.fst := by
        funext p; simp [h]
      rw [this]; exact measurable_fst
    · have : (fun p : Vec2 × ({k : ι // k ≠ q} → Vec2) =>
          if hk : k = q then p.1 else p.2 ⟨k, hk⟩) = (fun y => y ⟨k, h⟩) ∘ Prod.snd := by
        funext p; simp [h]
      rw [this]; exact (measurable_pi_apply (⟨k, h⟩ : {u : ι // u ≠ q})).comp measurable_snd

private lemma peelEquiv_symm_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι)
    (v : Vec2) (y : {k : ι // k ≠ q} → Vec2) :
    (peelEquiv q).symm (v, y) q = v := by
  change (if h : q = q then v else y ⟨q, h⟩) = v
  simp

private lemma peelEquiv_symm_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι)
    (v : Vec2) (y : {k : ι // k ≠ q} → Vec2) {k : ι} (hk : k ≠ q) :
    (peelEquiv q).symm (v, y) k = y ⟨k, hk⟩ := by
  change (if h : k = q then v else y ⟨k, h⟩) = y ⟨k, hk⟩
  simp [hk]

private lemma volume_preserving_peelEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι) :
    MeasurePreserving (peelEquiv q) volume volume := by
  have hsymm : MeasurePreserving (peelEquiv q).symm volume volume := by
    refine ⟨(peelEquiv q).symm.measurable, (Measure.pi_eq fun s _ => ?_).symm⟩
    rw [(peelEquiv q).symm.map_apply]
    have hpre : (peelEquiv q).symm ⁻¹' Set.pi Set.univ s =
        s q ×ˢ Set.pi Set.univ (fun k : {k : ι // k ≠ q} => s k.1) := by
      ext ⟨v, y⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
      constructor
      · intro h
        refine ⟨?_, fun k => ?_⟩
        · simpa [peelEquiv_symm_eq] using h q
        · simpa [peelEquiv_symm_ne q v y k.2] using h k.1
      · rintro ⟨hq, hy⟩ k
        by_cases hk : k = q
        · subst hk; simpa [peelEquiv_symm_eq] using hq
        · simpa [peelEquiv_symm_ne q v y hk] using hy ⟨k, hk⟩
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi_pi]
    rw [← Finset.mul_prod_erase Finset.univ (fun k : ι => volume (s k)) (Finset.mem_univ q)]
    congr 1
    exact (Finset.prod_subtype (Finset.univ.erase q)
      (fun k => by simp [Finset.mem_erase]) (fun k : ι => volume (s k))).symm
  exact hsymm.symm

private lemma volume_peel_le {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι)
    {S : Set (ι → Vec2)} {T : Set ({k : ι // k ≠ q} → Vec2)} {a : ℝ≥0∞}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hmem : ∀ x ∈ S, (fun k : {k : ι // k ≠ q} => x k.1) ∈ T)
    (hslice : ∀ y ∈ T, volume {v : Vec2 | (peelEquiv q).symm (v, y) ∈ S} ≤ a) :
    volume S ≤ a * volume T := by
  have hmp := volume_preserving_peelEquiv q
  rw [← hmp.symm.measure_preimage hS.nullMeasurableSet]
  have hpre_m : MeasurableSet ((peelEquiv q).symm ⁻¹' S) :=
    hS.preimage (peelEquiv q).symm.measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hpre_m]
  calc ∫⁻ y, volume ((fun v => (v, y)) ⁻¹' ((peelEquiv q).symm ⁻¹' S)) ∂volume
      ≤ ∫⁻ y, T.indicator (fun _ => a) y ∂volume := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ T
        · rw [Set.indicator_of_mem hy]
          exact hslice y hy
        · rw [Set.indicator_of_notMem hy]
          have hemp : (fun v => (v, y)) ⁻¹' ((peelEquiv q).symm ⁻¹' S) = ∅ := by
            ext v
            simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hv
            have hsub := hmem _ hv
            have hy_eq : (fun k : {k : ι // k ≠ q} => (peelEquiv q).symm (v, y) k.1) = y := by
              funext k; exact peelEquiv_symm_ne q v y k.2
            rw [hy_eq] at hsub
            exact hy hsub
          simp [hemp]
    _ = a * volume T := by rw [lintegral_indicator hT, setLIntegral_const]

private lemma volume_pi_box_le {ι : Type*} [Fintype ι] (R : Fin 2 → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hR : ∀ d, 2 * ε < R d) {n : ℕ} (hcard : Fintype.card ι ≤ n) :
    volume (Set.pi Set.univ (fun _ : ι => Box R ε)) ≤
      ENNReal.ofReal ((max 1 (4 * (max (R 0) (R 1)) ^ 2)) ^ n) := by
  set A : ℝ := max 1 (4 * (max (R 0) (R 1)) ^ 2)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := by linarith
  have hbox : volume (Box R ε) ≤ ENNReal.ofReal A :=
    (volume_box_le R ε hε hR).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [MeasureTheory.volume_pi_pi]
  calc ∏ _ : ι, volume (Box R ε)
      ≤ ∏ _ : ι, ENNReal.ofReal A := Finset.prod_le_prod' fun _ _ => hbox
    _ = (ENNReal.ofReal A) ^ Fintype.card ι := by simp
    _ = ENNReal.ofReal (A ^ Fintype.card ι) := (ENNReal.ofReal_pow hA0 _).symm
    _ ≤ ENNReal.ofReal (A ^ n) := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hA1 hcard)

private lemma volume_pi_one_special_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Fin 2 → ℝ) (ε : ℝ) (hε : 0 < ε) (hR : ∀ d, 2 * ε < R d)
    {n : ℕ} (hcard : Fintype.card ι ≤ n) (i0 : ι) {S0 : Set Vec2} {c0 : ℝ}
    (hc0 : 0 ≤ c0) (hS0 : volume S0 ≤ ENNReal.ofReal c0) :
    volume (Set.pi Set.univ (fun k : ι => if k = i0 then S0 else Box R ε)) ≤
      ENNReal.ofReal (c0 * (max 1 (4 * (max (R 0) (R 1)) ^ 2)) ^ n) := by
  set A : ℝ := max 1 (4 * (max (R 0) (R 1)) ^ 2)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := by linarith
  have hbox : volume (Box R ε) ≤ ENNReal.ofReal A :=
    (volume_box_le R ε hε hR).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [MeasureTheory.volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  simp only [↓reduceIte]
  have hrest : ∏ k ∈ Finset.univ.erase i0, volume (if k = i0 then S0 else Box R ε) ≤
      ENNReal.ofReal (A ^ n) := by
    calc ∏ k ∈ Finset.univ.erase i0, volume (if k = i0 then S0 else Box R ε)
        = ∏ _k ∈ Finset.univ.erase i0, volume (Box R ε) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          rw [if_neg (Finset.ne_of_mem_erase hk)]
      _ ≤ ∏ _k ∈ Finset.univ.erase i0, ENNReal.ofReal A := Finset.prod_le_prod' fun _ _ => hbox
      _ = (ENNReal.ofReal A) ^ (Finset.univ.erase i0).card := by simp
      _ = ENNReal.ofReal (A ^ (Finset.univ.erase i0).card) := (ENNReal.ofReal_pow hA0 _).symm
      _ ≤ ENNReal.ofReal (A ^ n) := ENNReal.ofReal_le_ofReal <|
          pow_le_pow_right₀ hA1 ((Finset.card_erase_le).trans (by simpa using hcard))
  calc volume S0 * ∏ k ∈ Finset.univ.erase i0, volume (if k = i0 then S0 else Box R ε)
      ≤ ENNReal.ofReal c0 * ENNReal.ofReal (A ^ n) := mul_le_mul' hS0 hrest
    _ = ENNReal.ofReal (c0 * A ^ n) := (ENNReal.ofReal_mul hc0).symm

private lemma volume_pi_two_special_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Fin 2 → ℝ) (ε : ℝ) (hε : 0 < ε) (hR : ∀ d, 2 * ε < R d)
    {n : ℕ} (hcard : Fintype.card ι ≤ n) {i1 i2 : ι} (hne : i1 ≠ i2)
    {S1 S2 : Set Vec2} {c1 c2 : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hS1 : volume S1 ≤ ENNReal.ofReal c1) (hS2 : volume S2 ≤ ENNReal.ofReal c2) :
    volume (Set.pi Set.univ (fun k : ι => if k = i1 then S1 else if k = i2 then S2 else Box R ε)) ≤
      ENNReal.ofReal (c1 * c2 * (max 1 (4 * (max (R 0) (R 1)) ^ 2)) ^ n) := by
  set A : ℝ := max 1 (4 * (max (R 0) (R 1)) ^ 2)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hA0 : 0 ≤ A := by linarith
  have hbox : volume (Box R ε) ≤ ENNReal.ofReal A :=
    (volume_box_le R ε hε hR).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  rw [MeasureTheory.volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i1)]
  simp only [↓reduceIte]
  have hi2_mem : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i2⟩
  rw [← Finset.mul_prod_erase (Finset.univ.erase i1) _ hi2_mem]
  simp only [hne.symm, ↓reduceIte]
  set rest := (Finset.univ.erase i1).erase i2
  have hrest_card : rest.card ≤ n :=
    (Finset.card_erase_le.trans Finset.card_erase_le).trans (by simpa using hcard)
  have hrest : ∏ k ∈ rest, volume (if k = i1 then S1 else if k = i2 then S2 else Box R ε) ≤
      ENNReal.ofReal (A ^ n) := by
    calc ∏ k ∈ rest, volume (if k = i1 then S1 else if k = i2 then S2 else Box R ε)
        = ∏ _k ∈ rest, volume (Box R ε) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hk2 : k ≠ i2 := Finset.ne_of_mem_erase hk
          have hk1 : k ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          rw [if_neg hk1, if_neg hk2]
      _ ≤ ∏ _k ∈ rest, ENNReal.ofReal A := Finset.prod_le_prod' fun _ _ => hbox
      _ = (ENNReal.ofReal A) ^ rest.card := by simp
      _ = ENNReal.ofReal (A ^ rest.card) := (ENNReal.ofReal_pow hA0 _).symm
      _ ≤ ENNReal.ofReal (A ^ n) := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hA1 hrest_card)
  calc volume S1 * (volume S2 * ∏ k ∈ rest, volume (if k = i1 then S1 else if k = i2 then S2 else Box R ε))
      ≤ ENNReal.ofReal c1 * (ENNReal.ofReal c2 * ENNReal.ofReal (A ^ n)) :=
        mul_le_mul' hS1 (mul_le_mul' hS2 hrest)
    _ = ENNReal.ofReal (c1 * c2 * A ^ n) := by
        rw [← ENNReal.ofReal_mul hc2, ← ENNReal.ofReal_mul hc1]
        congr 1; ring

private lemma measurableSet_pair_annulus {ι : Type*} [Fintype ι] (a b : ι) (ε h : ℝ) :
    MeasurableSet {x : ι → Vec2 | x a ∈ Annulus (x b) ε h} := by
  have hcont : Continuous (fun x : ι → Vec2 => dist (x a) (x b)) :=
    (continuous_apply a).dist (continuous_apply b)
  have heq : {x : ι → Vec2 | x a ∈ Annulus (x b) ε h} =
      {x : ι → Vec2 | dist (x a) (x b) ≤ ε + h} ∩ {x : ι → Vec2 | ε < dist (x a) (x b)} := by
    ext x
    simp [Annulus, Metric.mem_closedBall, not_le]
  rw [heq]
  exact (isClosed_le hcont continuous_const).measurableSet.inter
    (isOpen_lt continuous_const hcont).measurableSet

private lemma volume_wall_pair_le {n : ℕ} (R : Fin 2 → ℝ) (ε δ M : ℝ)
    (hε : 0 < ε) (hR : ∀ d, 2 * ε < R d) (hδ : 0 < δ) (hM : 0 < M) (h4 : 4 * δ * M ≤ ε)
    (i : Fin n) (d : Fin 2) (b : Bool) {j k : Fin n} (hjk : j ≠ k) :
    volume {x : Fin n → Vec2 | (∀ u, x u ∈ Box R ε) ∧
      x i ∈ Slab R ε δ M d b ∧ x j ∈ Annulus (x k) ε (4 * δ * M)} ≤
      ENNReal.ofReal ((12 * ε * (volume (Metric.ball (0 : Vec2) 1)).toReal * M) *
        (4 * max (R 0) (R 1) * M) * (max 1 (4 * (max (R 0) (R 1)) ^ 2)) ^ n * δ ^ 2) := by
  set V1 : ℝ := (volume (Metric.ball (0 : Vec2) 1)).toReal
  set B : ℝ := max (R 0) (R 1)
  set A : ℝ := max 1 (4 * B ^ 2)
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := le_trans (by linarith [hR 0]) (le_max_left (R 0) (R 1))
  set S : Set (Fin n → Vec2) :=
    {x | (∀ u, x u ∈ Box R ε) ∧ x i ∈ Slab R ε δ M d b ∧ x j ∈ Annulus (x k) ε (4 * δ * M)}
  have hS_m : MeasurableSet S := by
    have h1 : MeasurableSet {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} := by
      have : {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} = Set.pi Set.univ (fun _ => Box R ε) := by
        ext x; simp
      rw [this]
      exact MeasurableSet.univ_pi fun _ => measurableSet_box R ε
    have h2 : MeasurableSet {x : Fin n → Vec2 | x i ∈ Slab R ε δ M d b} :=
      (measurableSet_slab R ε δ M d b).preimage (measurable_pi_apply i)
    exact h1.inter (h2.inter (measurableSet_pair_annulus j k ε (4 * δ * M)))
  -- Pick q in {j, k} with q != i, and r the other endpoint.
  have hex : ∃ q r : Fin n, q ≠ i ∧ q ≠ r ∧
      (∀ x : Fin n → Vec2, x j ∈ Annulus (x k) ε (4 * δ * M) → x q ∈ Annulus (x r) ε (4 * δ * M)) := by
    by_cases hji : j = i
    · refine ⟨k, j, by rw [← hji]; exact hjk.symm, hjk.symm, fun x hx => ?_⟩
      simpa only [Annulus, Set.mem_sdiff, Metric.mem_closedBall, dist_comm] using hx
    · exact ⟨j, k, hji, hjk, fun _ hx => hx⟩
  rcases hex with ⟨q, r, hqi, hqr, hann⟩
  set T : Set ({u : Fin n // u ≠ q} → Vec2) :=
    Set.pi Set.univ (fun u => if u = ⟨i, hqi.symm⟩ then Slab R ε δ M d b else Box R ε)
  have hT_m : MeasurableSet T := by
    refine MeasurableSet.univ_pi fun u => ?_
    by_cases hu : u = ⟨i, hqi.symm⟩
    · rw [if_pos hu]; exact measurableSet_slab R ε δ M d b
    · rw [if_neg hu]; exact measurableSet_box R ε
  have hcard : Fintype.card {u : Fin n // u ≠ q} ≤ n :=
    (Fintype.card_subtype_le _).trans (by simp)
  have hT_vol : volume T ≤ ENNReal.ofReal ((4 * B * M * δ) * A ^ n) :=
    volume_pi_one_special_le R ε hε hR hcard ⟨i, hqi.symm⟩ (by positivity)
      (volume_slab_le R ε δ M hε hR hδ hM d b)
  have hpeel : volume S ≤ ENNReal.ofReal (3 * ε * V1 * (4 * δ * M)) * volume T := by
    refine volume_peel_le q hS_m hT_m ?_ ?_
    · intro x hx u _
      dsimp only
      by_cases hu : u = ⟨i, hqi.symm⟩
      · rw [if_pos hu, hu]; exact hx.2.1
      · rw [if_neg hu]; exact hx.1 u.1
    · intro y _
      have hsub : {v : Vec2 | (peelEquiv q).symm (v, y) ∈ S} ⊆
          Annulus (y ⟨r, hqr.symm⟩) ε (4 * δ * M) := by
        intro v hv
        have h1 := hann _ hv.2.2
        rwa [peelEquiv_symm_eq, peelEquiv_symm_ne q v y hqr.symm] at h1
      exact (measure_mono hsub).trans (volume_annulus_le _ ε (4 * δ * M) hε (by positivity) h4)
  calc volume S
      ≤ ENNReal.ofReal (3 * ε * V1 * (4 * δ * M)) * ENNReal.ofReal ((4 * B * M * δ) * A ^ n) :=
        hpeel.trans (mul_le_mul' le_rfl hT_vol)
    _ = ENNReal.ofReal ((12 * ε * V1 * M) * (4 * B * M) * A ^ n * δ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

private lemma volume_pair_pair_le {n : ℕ} (R : Fin 2 → ℝ) (ε δ M : ℝ)
    (hε : 0 < ε) (hR : ∀ d, 2 * ε < R d) (hδ : 0 < δ) (hM : 0 < M) (h4 : 4 * δ * M ≤ ε)
    {i1 j1 i2 j2 : Fin n} (h1 : i1 < j1) (h2 : i2 < j2) (hne : (i1, j1) ≠ (i2, j2)) :
    volume {x : Fin n → Vec2 | (∀ u, x u ∈ Box R ε) ∧
      x i1 ∈ Annulus (x j1) ε (4 * δ * M) ∧ x i2 ∈ Annulus (x j2) ε (4 * δ * M)} ≤
      ENNReal.ofReal ((12 * ε * (volume (Metric.ball (0 : Vec2) 1)).toReal * M) ^ 2 *
        (max 1 (4 * (max (R 0) (R 1)) ^ 2)) ^ n * δ ^ 2) := by
  set V1 : ℝ := (volume (Metric.ball (0 : Vec2) 1)).toReal
  set B : ℝ := max (R 0) (R 1)
  set A : ℝ := max 1 (4 * B ^ 2)
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  set S : Set (Fin n → Vec2) :=
    {x | (∀ u, x u ∈ Box R ε) ∧
      x i1 ∈ Annulus (x j1) ε (4 * δ * M) ∧ x i2 ∈ Annulus (x j2) ε (4 * δ * M)}
  have hS_m : MeasurableSet S := by
    have hbox_m : MeasurableSet {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} := by
      have : {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} = Set.pi Set.univ (fun _ => Box R ε) := by
        ext x; simp
      rw [this]
      exact MeasurableSet.univ_pi fun _ => measurableSet_box R ε
    exact hbox_m.inter ((measurableSet_pair_annulus i1 j1 ε (4 * δ * M)).inter
      (measurableSet_pair_annulus i2 j2 ε (4 * δ * M)))
  -- Pick q1 in {i1, j1} outside {i2, j2}, and r1 the other element of {i1, j1}.
  have hex : ∃ q1 r1 : Fin n, q1 ≠ r1 ∧ q1 ≠ i2 ∧ q1 ≠ j2 ∧
      (∀ x : Fin n → Vec2, x i1 ∈ Annulus (x j1) ε (4 * δ * M) → x q1 ∈ Annulus (x r1) ε (4 * δ * M)) := by
    by_cases hi1 : i1 ≠ i2 ∧ i1 ≠ j2
    · exact ⟨i1, j1, h1.ne, hi1.1, hi1.2, fun _ hx => hx⟩
    · have hj1 : j1 ≠ i2 ∧ j1 ≠ j2 := by
        constructor <;> intro heq
        · rcases not_and_or.mp hi1 with hi1_eq | hi1_eq
          · rw [not_ne_iff] at hi1_eq; omega
          · rw [not_ne_iff] at hi1_eq; omega
        · rcases not_and_or.mp hi1 with hi1_eq | hi1_eq
          · rw [not_ne_iff] at hi1_eq; exact hne (Prod.ext hi1_eq heq)
          · rw [not_ne_iff] at hi1_eq; omega
      refine ⟨j1, i1, h1.ne', hj1.1, hj1.2, fun x hx => ?_⟩
      simpa only [Annulus, Set.mem_sdiff, Metric.mem_closedBall, dist_comm] using hx
  rcases hex with ⟨q1, r1, hqr1, hq1i2, hq1j2, hann1⟩
  set i2' : {u : Fin n // u ≠ q1} := ⟨i2, hq1i2.symm⟩
  set j2' : {u : Fin n // u ≠ q1} := ⟨j2, hq1j2.symm⟩
  have hij2' : i2' ≠ j2' := fun h => h2.ne (congrArg Subtype.val h)
  set T1 : Set ({u : Fin n // u ≠ q1} → Vec2) :=
    {y | (∀ u, y u ∈ Box R ε) ∧ y i2' ∈ Annulus (y j2') ε (4 * δ * M)}
  have hT1_m : MeasurableSet T1 := by
    have hbox_m : MeasurableSet {y : {u : Fin n // u ≠ q1} → Vec2 | ∀ u, y u ∈ Box R ε} := by
      have : {y : {u : Fin n // u ≠ q1} → Vec2 | ∀ u, y u ∈ Box R ε} =
          Set.pi Set.univ (fun _ => Box R ε) := by ext y; simp
      rw [this]
      exact MeasurableSet.univ_pi fun _ => measurableSet_box R ε
    exact hbox_m.inter (measurableSet_pair_annulus i2' j2' ε (4 * δ * M))
  have hpeel1 : volume S ≤ ENNReal.ofReal (3 * ε * V1 * (4 * δ * M)) * volume T1 := by
    refine volume_peel_le q1 hS_m hT1_m ?_ ?_
    · intro x hx
      exact ⟨fun u => hx.1 u.1, hx.2.2⟩
    · intro y _
      have hsub : {v : Vec2 | (peelEquiv q1).symm (v, y) ∈ S} ⊆
          Annulus (y ⟨r1, hqr1.symm⟩) ε (4 * δ * M) := by
        intro v hv
        have h1' := hann1 _ hv.2.1
        rwa [peelEquiv_symm_eq, peelEquiv_symm_ne q1 v y hqr1.symm] at h1'
      exact (measure_mono hsub).trans (volume_annulus_le _ ε (4 * δ * M) hε (by positivity) h4)
  set T2 : Set ({u : {u : Fin n // u ≠ q1} // u ≠ i2'} → Vec2) :=
    Set.pi Set.univ (fun _ => Box R ε)
  have hT2_m : MeasurableSet T2 := MeasurableSet.univ_pi fun _ => measurableSet_box R ε
  have hcard2 : Fintype.card {u : {u : Fin n // u ≠ q1} // u ≠ i2'} ≤ n :=
    (Fintype.card_subtype_le _).trans ((Fintype.card_subtype_le _).trans (by simp))
  have hT2_vol : volume T2 ≤ ENNReal.ofReal (A ^ n) :=
    volume_pi_box_le R ε hε hR hcard2
  have hpeel2 : volume T1 ≤ ENNReal.ofReal (3 * ε * V1 * (4 * δ * M)) * volume T2 := by
    refine volume_peel_le i2' hT1_m hT2_m ?_ ?_
    · intro y hy u _
      exact hy.1 u.1
    · intro z _
      have hsub : {v : Vec2 | (peelEquiv i2').symm (v, z) ∈ T1} ⊆
          Annulus (z ⟨j2', hij2'.symm⟩) ε (4 * δ * M) := by
        intro v hv
        have h2' := hv.2
        rwa [peelEquiv_symm_eq, peelEquiv_symm_ne i2' v z hij2'.symm] at h2'
      exact (measure_mono hsub).trans (volume_annulus_le _ ε (4 * δ * M) hε (by positivity) h4)
  calc volume S
      ≤ ENNReal.ofReal (3 * ε * V1 * (4 * δ * M)) *
          (ENNReal.ofReal (3 * ε * V1 * (4 * δ * M)) * ENNReal.ofReal (A ^ n)) :=
        hpeel1.trans (mul_le_mul' le_rfl (hpeel2.trans (mul_le_mul' le_rfl hT2_vol)))
    _ = ENNReal.ofReal ((12 * ε * V1 * M) ^ 2 * A ^ n * δ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end TwoNearBound

open OMA.S_mo_463063 TwoNearBound Set MeasureTheory in
open scoped ENNReal in
theorem TwoNearBound.solution : StepSplit.H2 := by
  intro n R ε M hn hR hε hM
  set V1 : ℝ := (volume (Metric.ball (0 : Vec2) 1)).toReal
  set B : ℝ := max (R 0) (R 1)
  set A : ℝ := max 1 (4 * B ^ 2)
  set L : ℝ := max (max (2 * M) (4 * B * M)) (12 * ε * V1 * M)
  set N_I : ℕ := Fintype.card ((Fin n × Fin 2 × Bool) ⊕ {p : Fin n × Fin n // p.1 < p.2})
  set V_vel : ℝ := (volume (Metric.ball (0 : Config n) M)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  have hB_nn : 0 ≤ B := le_trans (by linarith [hR 0]) (le_max_left (R 0) (R 1))
  have hA_nn : 0 ≤ A := le_trans zero_le_one (le_max_left _ _)
  have hL_nn : 0 ≤ L := le_trans (by positivity) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hVvel_nn : 0 ≤ V_vel := ENNReal.toReal_nonneg
  set K : ℝ := L ^ 2 * A ^ n
  have hK_nn : 0 ≤ K := by positivity
  set C : ℝ := V_vel * ((N_I : ℝ) ^ 2 * K)
  refine ⟨C, by positivity, ε / (4 * M), by positivity, ?_⟩
  intro δ hδ hδ_le
  have h4 : 4 * δ * M ≤ ε := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp hδ_le
    linarith
  let I := (Fin n × Fin 2 × Bool) ⊕ {p : Fin n × Fin n // p.1 < p.2}
  let near : I → Set (Config n) := fun c => match c with
    | Sum.inl (i, d, b) => {x | R d - ε - 2 * δ * M ≤ (if b then (1 : ℝ) else -1) * x (i, d)}
    | Sum.inr ⟨(i, j), _⟩ => {x | separationSq x i j ≤ (ε + 4 * δ * M) ^ 2}
  let TwoNear : Set (Config n) := ⋃ c₁, ⋃ c₂, ⋃ (_ : c₁ ≠ c₂), near c₁ ∩ near c₂
  let Adm : Set (Config n) :=
    {x | (∀ i d, |x (i, d)| < R d - ε) ∧ ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j}
  have hset_eq : {z : Config n × Config n |
      ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
        (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧
      ‖z.2‖ < M ∧ z.1 ∈ TwoNear} =
      (Adm ∩ TwoNear) ×ˢ Metric.ball (0 : Config n) M := by
    ext ⟨x, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff, Metric.mem_ball,
      dist_zero_right, Adm]
    tauto
  change volume {z : Config n × Config n |
      ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
        (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧
      ‖z.2‖ < M ∧ z.1 ∈ TwoNear} ≤ ENNReal.ofReal (C * δ ^ 2)
  rw [hset_eq, Measure.volume_eq_prod, Measure.prod_prod]
  have hvel_eq : volume (Metric.ball (0 : Config n) M) = ENNReal.ofReal V_vel :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hpair_bound : ∀ c₁ c₂ : I, c₁ ≠ c₂ →
      volume (Adm ∩ (near c₁ ∩ near c₂)) ≤ ENNReal.ofReal (K * δ ^ 2) := by
    intro c₁ c₂ hne
    have hmp := volume_preserving_configEquiv n
    have hpre : ∀ S : Set (Fin n → Vec2), MeasurableSet S →
        (∀ x ∈ Adm ∩ (near c₁ ∩ near c₂), configEquiv n x ∈ S) →
        volume (Adm ∩ (near c₁ ∩ near c₂)) ≤ volume S := by
      intro S hSm hsub
      calc volume (Adm ∩ (near c₁ ∩ near c₂))
          ≤ volume (configEquiv n ⁻¹' S) := measure_mono hsub
        _ = volume S := hmp.measure_preimage hSm.nullMeasurableSet
    have hmem_box : ∀ x ∈ Adm, ∀ u : Fin n, configEquiv n x u ∈ Box R ε := by
      intro x hx u d
      rw [configEquiv_apply]
      exact (hx.1 u d).le
    have hmem_slab : ∀ x ∈ Adm, ∀ i d b, x ∈ near (Sum.inl (i, d, b)) →
        configEquiv n x i ∈ Slab R ε δ M d b := by
      intro x hx i d b hxn
      refine ⟨hmem_box x hx i, ?_⟩
      rw [configEquiv_apply]
      exact hxn
    have hmem_ann : ∀ x ∈ Adm, ∀ p : {p : Fin n × Fin n // p.1 < p.2},
        x ∈ near (Sum.inr p) →
        configEquiv n x p.1.1 ∈ Annulus (configEquiv n x p.1.2) ε (4 * δ * M) := by
      intro x hx ⟨⟨i, j⟩, hij⟩ hxn
      have hsep_lt : ε ^ 2 < dist (configEquiv n x i) (configEquiv n x j) ^ 2 := by
        rw [← separationSq_eq_dist_sq]; exact hx.2 i j hij.ne
      have hsep_le : dist (configEquiv n x i) (configEquiv n x j) ^ 2 ≤ (ε + 4 * δ * M) ^ 2 := by
        rw [← separationSq_eq_dist_sq]; exact hxn
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [Metric.mem_closedBall]
        by_contra hlt
        have hlt' : ε + 4 * δ * M < dist (configEquiv n x i) (configEquiv n x j) :=
          lt_of_not_ge hlt
        have hpos : 0 ≤ ε + 4 * δ * M := by positivity
        have hsq : (ε + 4 * δ * M) ^ 2 < dist (configEquiv n x i) (configEquiv n x j) ^ 2 := by
          nlinarith
        linarith
      · dsimp only
        rw [Metric.mem_closedBall, not_le]
        nlinarith [dist_nonneg (x := configEquiv n x i) (y := configEquiv n x j)]
    have hL1 : 2 * M ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
    have hL2 : 4 * B * M ≤ L := le_trans (le_max_right _ _) (le_max_left _ _)
    have hL3 : 12 * ε * V1 * M ≤ L := le_max_right _ _
    rcases c₁ with ⟨i₁, d₁, b₁⟩ | ⟨⟨i₁, j₁⟩, h₁⟩ <;> rcases c₂ with ⟨i₂, d₂, b₂⟩ | ⟨⟨i₂, j₂⟩, h₂⟩
    · -- Wall vs Wall
      by_cases hi : i₁ = i₂
      · subst hi
        by_cases hd : d₁ = d₂
        · subst hd
          have hb : b₁ ≠ b₂ := fun h => hne (by subst h; rfl)
          have hemp : Adm ∩ (near (Sum.inl (i₁, d₁, b₁)) ∩ near (Sum.inl (i₁, d₁, b₂))) = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro _ hx1 hx2
            have hR1 := hR d₁
            cases b₁ <;> cases b₂
            · exact hb rfl
            · simp only [near, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
                Set.mem_ofPred_eq] at hx1 hx2
              linarith
            · simp only [near, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
                Set.mem_ofPred_eq] at hx1 hx2
              linarith
            · exact hb rfl
          rw [hemp, measure_empty]
          exact bot_le
        · set S : Set (Fin n → Vec2) := Set.pi Set.univ
            (fun u => if u = i₁ then Slab R ε δ M d₁ b₁ ∩ Slab R ε δ M d₂ b₂ else Box R ε)
          have hSm : MeasurableSet S := by
            refine MeasurableSet.univ_pi fun u => ?_
            by_cases hu : u = i₁
            · rw [if_pos hu]
              exact (measurableSet_slab R ε δ M d₁ b₁).inter (measurableSet_slab R ε δ M d₂ b₂)
            · rw [if_neg hu]; exact measurableSet_box R ε
          have hvol := volume_pi_one_special_le R ε hε hR (by simp : Fintype.card (Fin n) ≤ n) i₁
            (by positivity) (volume_slab_inter_slab_ne_le R ε δ M hδ hM hd b₁ b₂)
          refine (hpre S hSm ?_).trans (hvol.trans (ENNReal.ofReal_le_ofReal ?_))
          · intro x ⟨hxA, hx1, hx2⟩ u _
            dsimp only
            by_cases hu : u = i₁
            · rw [if_pos hu, hu]
              exact ⟨hmem_slab x hxA i₁ d₁ b₁ hx1, hmem_slab x hxA i₁ d₂ b₂ hx2⟩
            · rw [if_neg hu]; exact hmem_box x hxA u
          · have hsq : (2 * M) ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith) hL1
            have hA_pow : 0 ≤ A ^ n := pow_nonneg hA_nn n
            have hrew : (2 * M) ^ 2 * δ ^ 2 * A ^ n = (2 * M) ^ 2 * (A ^ n * δ ^ 2) := by ring
            have hrew2 : K * δ ^ 2 = L ^ 2 * (A ^ n * δ ^ 2) := by ring
            rw [hrew, hrew2]
            exact mul_le_mul_of_nonneg_right hsq (mul_nonneg hA_pow (sq_nonneg δ))
      · set S : Set (Fin n → Vec2) := Set.pi Set.univ
          (fun u => if u = i₁ then Slab R ε δ M d₁ b₁ else
            if u = i₂ then Slab R ε δ M d₂ b₂ else Box R ε)
        have hSm : MeasurableSet S := by
          refine MeasurableSet.univ_pi fun u => ?_
          by_cases hu1 : u = i₁
          · rw [if_pos hu1]; exact measurableSet_slab R ε δ M d₁ b₁
          · by_cases hu2 : u = i₂
            · rw [if_neg hu1, if_pos hu2]; exact measurableSet_slab R ε δ M d₂ b₂
            · rw [if_neg hu1, if_neg hu2]; exact measurableSet_box R ε
        have hvol := volume_pi_two_special_le R ε hε hR (by simp : Fintype.card (Fin n) ≤ n) hi
          (by positivity) (by positivity)
          (volume_slab_le R ε δ M hε hR hδ hM d₁ b₁)
          (volume_slab_le R ε δ M hε hR hδ hM d₂ b₂)
        refine (hpre S hSm ?_).trans (hvol.trans (ENNReal.ofReal_le_ofReal ?_))
        · intro x ⟨hxA, hx1, hx2⟩ u _
          dsimp only
          by_cases hu1 : u = i₁
          · rw [if_pos hu1, hu1]; exact hmem_slab x hxA i₁ d₁ b₁ hx1
          · by_cases hu2 : u = i₂
            · rw [if_neg hu1, if_pos hu2, hu2]; exact hmem_slab x hxA i₂ d₂ b₂ hx2
            · rw [if_neg hu1, if_neg hu2]; exact hmem_box x hxA u
        · have hsq : (4 * B * M) ^ 2 ≤ L ^ 2 :=
            sq_le_sq' (by linarith [show 0 ≤ 4 * B * M by positivity]) hL2
          have hA_pow : 0 ≤ A ^ n := pow_nonneg hA_nn n
          have hrew : (4 * B * M * δ) * (4 * B * M * δ) * A ^ n =
              (4 * B * M) ^ 2 * (A ^ n * δ ^ 2) := by ring
          rw [hrew]
          have hrew2 : K * δ ^ 2 = L ^ 2 * (A ^ n * δ ^ 2) := by ring
          rw [hrew2]
          exact mul_le_mul_of_nonneg_right hsq (mul_nonneg hA_pow (sq_nonneg δ))
    · -- Wall vs Pair
      set S : Set (Fin n → Vec2) := {x | (∀ u, x u ∈ Box R ε) ∧
        x i₁ ∈ Slab R ε δ M d₁ b₁ ∧ x i₂ ∈ Annulus (x j₂) ε (4 * δ * M)}
      have hSm : MeasurableSet S := by
        have h1 : MeasurableSet {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} := by
          have : {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} = Set.pi Set.univ (fun _ => Box R ε) := by
            ext x; simp
          rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_box R ε
        exact h1.inter (((measurableSet_slab R ε δ M d₁ b₁).preimage (measurable_pi_apply i₁)).inter
          (measurableSet_pair_annulus i₂ j₂ ε (4 * δ * M)))
      have hvol := volume_wall_pair_le R ε δ M hε hR hδ hM h4 i₁ d₁ b₁ h₂.ne
      refine (hpre S hSm ?_).trans (hvol.trans (ENNReal.ofReal_le_ofReal ?_))
      · intro x ⟨hxA, hx1, hx2⟩
        exact ⟨hmem_box x hxA, hmem_slab x hxA i₁ d₁ b₁ hx1, hmem_ann x hxA ⟨⟨i₂, j₂⟩, h₂⟩ hx2⟩
      · have hprod : (12 * ε * V1 * M) * (4 * B * M) ≤ L ^ 2 := by
          rw [sq]
          exact mul_le_mul hL3 hL2 (by positivity) hL_nn
        have hA_pow : 0 ≤ A ^ n := pow_nonneg hA_nn n
        have hrew : (12 * ε * V1 * M) * (4 * B * M) * A ^ n * δ ^ 2 =
            ((12 * ε * V1 * M) * (4 * B * M)) * (A ^ n * δ ^ 2) := by ring
        have hrew2 : K * δ ^ 2 = L ^ 2 * (A ^ n * δ ^ 2) := by ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_right hprod (mul_nonneg hA_pow (sq_nonneg δ))
    · -- Pair vs Wall
      set S : Set (Fin n → Vec2) := {x | (∀ u, x u ∈ Box R ε) ∧
        x i₂ ∈ Slab R ε δ M d₂ b₂ ∧ x i₁ ∈ Annulus (x j₁) ε (4 * δ * M)}
      have hSm : MeasurableSet S := by
        have h1 : MeasurableSet {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} := by
          have : {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} = Set.pi Set.univ (fun _ => Box R ε) := by
            ext x; simp
          rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_box R ε
        exact h1.inter (((measurableSet_slab R ε δ M d₂ b₂).preimage (measurable_pi_apply i₂)).inter
          (measurableSet_pair_annulus i₁ j₁ ε (4 * δ * M)))
      have hvol := volume_wall_pair_le R ε δ M hε hR hδ hM h4 i₂ d₂ b₂ h₁.ne
      refine (hpre S hSm ?_).trans (hvol.trans (ENNReal.ofReal_le_ofReal ?_))
      · intro x ⟨hxA, hx1, hx2⟩
        exact ⟨hmem_box x hxA, hmem_slab x hxA i₂ d₂ b₂ hx2, hmem_ann x hxA ⟨⟨i₁, j₁⟩, h₁⟩ hx1⟩
      · have hprod : (12 * ε * V1 * M) * (4 * B * M) ≤ L ^ 2 := by
          rw [sq]
          exact mul_le_mul hL3 hL2 (by positivity) hL_nn
        have hA_pow : 0 ≤ A ^ n := pow_nonneg hA_nn n
        have hrew : (12 * ε * V1 * M) * (4 * B * M) * A ^ n * δ ^ 2 =
            ((12 * ε * V1 * M) * (4 * B * M)) * (A ^ n * δ ^ 2) := by ring
        have hrew2 : K * δ ^ 2 = L ^ 2 * (A ^ n * δ ^ 2) := by ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_right hprod (mul_nonneg hA_pow (sq_nonneg δ))
    · -- Pair vs Pair
      have hpne : (i₁, j₁) ≠ (i₂, j₂) := by
        intro h; apply hne
        congr 1; exact Subtype.ext h
      set S : Set (Fin n → Vec2) := {x | (∀ u, x u ∈ Box R ε) ∧
        x i₁ ∈ Annulus (x j₁) ε (4 * δ * M) ∧ x i₂ ∈ Annulus (x j₂) ε (4 * δ * M)}
      have hSm : MeasurableSet S := by
        have h1 : MeasurableSet {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} := by
          have : {x : Fin n → Vec2 | ∀ u, x u ∈ Box R ε} = Set.pi Set.univ (fun _ => Box R ε) := by
            ext x; simp
          rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_box R ε
        exact h1.inter ((measurableSet_pair_annulus i₁ j₁ ε (4 * δ * M)).inter
          (measurableSet_pair_annulus i₂ j₂ ε (4 * δ * M)))
      have hvol := volume_pair_pair_le R ε δ M hε hR hδ hM h4 h₁ h₂ hpne
      refine (hpre S hSm ?_).trans (hvol.trans (ENNReal.ofReal_le_ofReal ?_))
      · intro x ⟨hxA, hx1, hx2⟩
        exact ⟨hmem_box x hxA, hmem_ann x hxA ⟨⟨i₁, j₁⟩, h₁⟩ hx1, hmem_ann x hxA ⟨⟨i₂, j₂⟩, h₂⟩ hx2⟩
      · have hsq : (12 * ε * V1 * M) ^ 2 ≤ L ^ 2 := sq_le_sq' (by linarith [show 0 ≤ 12 * ε * V1 * M by positivity]) hL3
        have hA_pow : 0 ≤ A ^ n := pow_nonneg hA_nn n
        have hrew : (12 * ε * V1 * M) ^ 2 * A ^ n * δ ^ 2 =
            (12 * ε * V1 * M) ^ 2 * (A ^ n * δ ^ 2) := by ring
        have hrew2 : K * δ ^ 2 = L ^ 2 * (A ^ n * δ ^ 2) := by ring
        rw [hrew, hrew2]
        exact mul_le_mul_of_nonneg_right hsq (mul_nonneg hA_pow (sq_nonneg δ))
  have hpos_bound : volume (Adm ∩ TwoNear) ≤ ENNReal.ofReal ((N_I : ℝ) ^ 2 * K * δ ^ 2) := by
    have hsub : Adm ∩ TwoNear ⊆ ⋃ c₁ : I, ⋃ c₂ : I,
        if c₁ ≠ c₂ then Adm ∩ (near c₁ ∩ near c₂) else ∅ := by
      intro x ⟨hxA, hxT⟩
      simp only [TwoNear, Set.mem_iUnion] at hxT
      rcases hxT with ⟨c₁, c₂, hne, hx12⟩
      exact Set.mem_iUnion.mpr ⟨c₁, Set.mem_iUnion.mpr ⟨c₂, by rw [if_pos hne]; exact ⟨hxA, hx12⟩⟩⟩
    calc volume (Adm ∩ TwoNear)
        ≤ volume (⋃ c₁ : I, ⋃ c₂ : I, if c₁ ≠ c₂ then Adm ∩ (near c₁ ∩ near c₂) else ∅) :=
          measure_mono hsub
      _ ≤ ∑' c₁ : I, volume (⋃ c₂ : I, if c₁ ≠ c₂ then Adm ∩ (near c₁ ∩ near c₂) else ∅) :=
          measure_iUnion_le _
      _ ≤ ∑' c₁ : I, ∑' c₂ : I, volume (if c₁ ≠ c₂ then Adm ∩ (near c₁ ∩ near c₂) else ∅) :=
          ENNReal.tsum_le_tsum fun c₁ => measure_iUnion_le _
      _ = ∑ c₁ : I, ∑ c₂ : I, volume (if c₁ ≠ c₂ then Adm ∩ (near c₁ ∩ near c₂) else ∅) := by
          simp_rw [tsum_fintype]
      _ ≤ ∑ _c₁ : I, ∑ _c₂ : I, ENNReal.ofReal (K * δ ^ 2) := by
          refine Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => ?_
          by_cases hne : c₁ ≠ c₂
          · rw [if_pos hne]; exact hpair_bound c₁ c₂ hne
          · rw [if_neg hne, measure_empty]; exact bot_le
      _ = ((N_I : ℝ≥0∞) * (N_I : ℝ≥0∞)) * ENNReal.ofReal (K * δ ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N_I]
          ring
      _ = ENNReal.ofReal ((N_I : ℝ) ^ 2 * K * δ ^ 2) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  calc volume (Adm ∩ TwoNear) * volume (Metric.ball (0 : Config n) M)
      ≤ ENNReal.ofReal ((N_I : ℝ) ^ 2 * K * δ ^ 2) * ENNReal.ofReal V_vel := by
        rw [hvel_eq]; exact mul_le_mul' hpos_bound le_rfl
    _ = ENNReal.ofReal (C * δ ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [C]; ring

end
section

namespace StepFlow

open OMA.S_mo_463063
open Set MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

private abbrev Constraint (n : ℕ) :=
  (Fin n × Fin 2 × Bool) ⊕ {p : Fin n × Fin n // p.1 < p.2}

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> norm_num [sgn]

private def nearSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) : Constraint n → Set (Config n)
  | .inl (i, d, b) => {x | R d - ε - 2 * δ * M ≤ (if b then (1 : ℝ) else -1) * x (i, d)}
  | .inr ⟨(i, j), _⟩ => {x | separationSq x i j ≤ (ε + 4 * δ * M) ^ 2}

private def TwoNearSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) : Set (Config n) :=
  ⋃ c₁ : Constraint n, ⋃ c₂ : Constraint n, ⋃ (_ : c₁ ≠ c₂),
    nearSet R ε M δ c₁ ∩ nearSet R ε M δ c₂

private def StrictAdm {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x : Config n) : Prop :=
  (∀ i d, |x (i, d)| < R d - ε) ∧ ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j

private def OpSet {n : ℕ} (R : Fin 2 → ℝ) (ε M : ℝ) : Set (Config n × Config n) :=
  {z | StrictAdm R ε z.1 ∧ ‖z.2‖ < M}

private def SafeSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) : Set (Config n × Config n) :=
  OpSet R ε M \ (TwoNearSet R ε M δ ×ˢ univ)

private noncomputable def w2 {n : ℕ} (v : Config n) (i j : Fin n) : ℝ :=
  ∑ d : Fin 2, (v (i, d) - v (j, d)) ^ 2

private noncomputable def rwDot {n : ℕ} (z : Config n × Config n) (i j : Fin n) : ℝ :=
  ∑ d : Fin 2, (z.1 (i, d) - z.1 (j, d)) * (z.2 (i, d) - z.2 (j, d))

private noncomputable def discPair {n : ℕ} (ε : ℝ) (z : Config n × Config n) (i j : Fin n) : ℝ :=
  (rwDot z i j) ^ 2 - w2 z.2 i j * (separationSq z.1 i j - ε ^ 2)

private noncomputable def tauPair {n : ℕ} (ε : ℝ) (z : Config n × Config n) (i j : Fin n) : ℝ :=
  (-rwDot z i j - Real.sqrt (discPair ε z i j)) / w2 z.2 i j

private noncomputable def tauWall {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ)
    (i : Fin n) (d : Fin 2) (b : Bool) (z : Config n × Config n) : ℝ :=
  (R d - ε - sgn b * z.1 (i, d)) / (sgn b * z.2 (i, d))

private noncomputable def tauC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) :
    Constraint n → Config n × Config n → ℝ
  | .inl (i, d, b) => tauWall R ε i d b
  | .inr p => fun z => tauPair ε z p.1.1 p.1.2

private noncomputable def wallNormal {n : ℕ} (i : Fin n) (d : Fin 2) : Config n :=
  WithLp.toLp 2 (fun p : Fin n × Fin 2 => if p = (i, d) then (1 : ℝ) else 0)

private noncomputable def pairNormal {n : ℕ} (q : Config n) (i j : Fin n) : Config n :=
  WithLp.toLp 2 (fun p : Fin n × Fin 2 =>
    if p.1 = i then q (i, p.2) - q (j, p.2)
    else if p.1 = j then q (j, p.2) - q (i, p.2) else 0)

private noncomputable def normalC {n : ℕ} : Constraint n → Config n → Config n
  | .inl (i, d, _) => fun _ => wallNormal i d
  | .inr p => fun q => pairNormal q p.1.1 p.1.2

private noncomputable def reflectVel {n : ℕ} (v u : Config n) : Config n :=
  v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u

private noncomputable def qC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ)
    (c : Constraint n) (z : Config n × Config n) : Config n :=
  z.1 + tauC R ε c z • z.2

private noncomputable def uC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ)
    (c : Constraint n) (z : Config n × Config n) : Config n :=
  normalC c (qC R ε c z)

private noncomputable def wC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ)
    (c : Constraint n) (z : Config n × Config n) : Config n :=
  reflectVel z.2 (uC R ε c z)

private noncomputable def PhiC {n : ℕ} (R : Fin 2 → ℝ) (ε δ : ℝ)
    (c : Constraint n) (z : Config n × Config n) : Config n × Config n :=
  (qC R ε c z + (δ - tauC R ε c z) • wC R ε c z, wC R ε c z)

private noncomputable def gammaC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ)
    (c : Constraint n) (p : ℝ × (Config n × Config n)) : Config n :=
  if p.1 ≤ tauC R ε c p.2 then p.2.1 + p.1 • p.2.2
  else qC R ε c p.2 + (p.1 - tauC R ε c p.2) • wC R ε c p.2

private def GcSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    Constraint n → Set (Config n × Config n)
  | .inl (i, d, b) =>
    {z | z ∈ SafeSet R ε M δ ∧ z.1 ∈ nearSet R ε M δ (.inl (i, d, b)) ∧
      R d - ε < sgn b * (z.1 (i, d) + δ * z.2 (i, d))}
  | .inr p =>
    {z | z ∈ SafeSet R ε M δ ∧ z.1 ∈ nearSet R ε M δ (.inr p) ∧
      rwDot z p.1.1 p.1.2 < 0 ∧ 0 < discPair ε z p.1.1 p.1.2 ∧
      tauPair ε z p.1.1 p.1.2 < δ}

private def G0NearSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    Constraint n → Set (Config n × Config n)
  | .inl (i, d, b) =>
    {z | z ∈ SafeSet R ε M δ ∧ z.1 ∈ nearSet R ε M δ (.inl (i, d, b)) ∧
      sgn b * (z.1 (i, d) + δ * z.2 (i, d)) < R d - ε}
  | .inr p =>
    {z | z ∈ SafeSet R ε M δ ∧ z.1 ∈ nearSet R ε M δ (.inr p) ∧
      (0 ≤ rwDot z p.1.1 p.1.2 ∨ discPair ε z p.1.1 p.1.2 < 0 ∨
        (rwDot z p.1.1 p.1.2 < 0 ∧ 0 < discPair ε z p.1.1 p.1.2 ∧
          δ < tauPair ε z p.1.1 p.1.2))}

private def G0FarSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) : Set (Config n × Config n) :=
  SafeSet R ε M δ \ ⋃ c : Constraint n, (nearSet R ε M δ c ×ˢ univ)

private def G0Set {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) : Set (Config n × Config n) :=
  G0FarSet R ε M δ ∪ ⋃ c : Constraint n, G0NearSet R ε M δ c

private noncomputable def PsiFun {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ)
    (z : Config n × Config n) : Config n × Config n :=
  (G0Set R ε M δ).indicator (fun z => (z.1 + δ • z.2, z.2)) z +
    ∑ c : Constraint n, (GcSet R ε M δ c).indicator (PhiC R ε δ c) z

private noncomputable def gammaFun {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ)
    (p : ℝ × (Config n × Config n)) : Config n :=
  ((univ : Set ℝ) ×ˢ G0Set R ε M δ).indicator (fun p => p.2.1 + p.1 • p.2.2) p +
    ∑ c : Constraint n, ((univ : Set ℝ) ×ˢ GcSet R ε M δ c).indicator (gammaC R ε c) p

-- Basic algebraic identities for separationSq, normals, and reflections

private lemma separationSq_symm {n : ℕ} (x : Config n) (i j : Fin n) :
    separationSq x i j = separationSq x j i := by
  unfold separationSq
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

private lemma separationSq_add_smul {n : ℕ} (x v : Config n) (i j : Fin n) (s : ℝ) :
    separationSq (x + s • v) i j =
      separationSq x i j + 2 * s * rwDot (x, v) i j + s ^ 2 * w2 v i j := by
  simp only [separationSq, rwDot, w2, Fin.sum_univ_two,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma inner_wallNormal {n : ℕ} (v : Config n) (i : Fin n) (d : Fin 2) :
    ⟪v, wallNormal i d⟫_ℝ = v (i, d) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, wallNormal, Finset.sum_ite_eq']

private lemma norm_sq_wallNormal {n : ℕ} (i : Fin n) (d : Fin 2) :
    ‖wallNormal i d‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [wallNormal]

private lemma inner_pairNormal {n : ℕ} (x v : Config n) {i j : Fin n} (hij : i ≠ j) :
    ⟪v, pairNormal x i j⟫_ℝ =
      ∑ d : Fin 2, (v (i, d) - v (j, d)) * (x (i, d) - x (j, d)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, pairNormal]
  rw [Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  simp only [hij.symm, ↓reduceIte]
  have hz : ∑ k ∈ (Finset.univ.erase i).erase j,
      ∑ d : Fin 2, (if k = i then x (i, d) - x (j, d)
        else if k = j then x (j, d) - x (i, d) else 0) * v (k, d) = 0 := by
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun d _ => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [hki, hkj]
  rw [hz, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by ring

private lemma norm_sq_pairNormal {n : ℕ} (x : Config n) {i j : Fin n} (hij : i ≠ j) :
    ‖pairNormal x i j‖ ^ 2 = 2 * separationSq x i j := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hz : ∑ k ∈ (Finset.univ.erase i).erase j,
      ∑ d : Fin 2, ‖pairNormal x i j (k, d)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun k hk => Finset.sum_eq_zero fun d _ => ?_
    have hkj : k ≠ j := Finset.ne_of_mem_erase hk
    have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    simp [pairNormal, hki, hkj]
  rw [hz, add_zero, separationSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [pairNormal, Real.norm_eq_abs, sq_abs, hij.symm, ↓reduceIte]
  ring

private lemma inner_reflectVel {n : ℕ} (v u : Config n) (hu : u ≠ 0) :
    ⟪reflectVel v u, u⟫_ℝ = -⟪v, u⟫_ℝ := by
  unfold reflectVel
  have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  rw [inner_sub_left, inner_smul_left]
  simp only [conj_trivial, real_inner_self_eq_norm_sq]
  field_simp [hnorm]
  ring

private lemma norm_reflectVel {n : ℕ} (v u : Config n) (hu : u ≠ 0) :
    ‖reflectVel v u‖ = ‖v‖ := by
  have hsq : ‖reflectVel v u‖ ^ 2 = ‖v‖ ^ 2 := by
    unfold reflectVel
    have hnorm : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hnorm]
    ring
  nlinarith [norm_nonneg (reflectVel v u), norm_nonneg v]

private lemma reflectVel_invol {n : ℕ} (v u : Config n) (hu : u ≠ 0) :
    reflectVel (reflectVel v u) u = v := by
  unfold reflectVel
  have hinner : ⟪v - (2 * ⟪v, u⟫_ℝ / ‖u‖ ^ 2) • u, u⟫_ℝ = -⟪v, u⟫_ℝ :=
    inner_reflectVel v u hu
  rw [hinner]
  simp only [mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma reflectVel_smul {n : ℕ} (v u : Config n) {a : ℝ} (ha : a ≠ 0) :
    reflectVel v (a • u) = reflectVel v u := by
  unfold reflectVel
  rw [inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
  congr 2
  field_simp [ha]

-- Measurability of all sets and maps

private lemma continuous_separationSq {n : ℕ} (i j : Fin n) :
    Continuous (fun x : Config n => separationSq x i j) := by
  unfold separationSq
  exact continuous_finsetSum _ fun d _ =>
    ((EuclideanSpace.proj (i, d)).continuous.sub
      (EuclideanSpace.proj (j, d)).continuous).pow 2

private lemma continuous_w2 {n : ℕ} (i j : Fin n) :
    Continuous (fun v : Config n => w2 v i j) := by
  unfold w2
  exact continuous_finsetSum _ fun d _ =>
    ((EuclideanSpace.proj (i, d)).continuous.sub
      (EuclideanSpace.proj (j, d)).continuous).pow 2

private lemma continuous_rwDot {n : ℕ} (i j : Fin n) :
    Continuous (fun z : Config n × Config n => rwDot z i j) := by
  unfold rwDot
  exact continuous_finsetSum _ fun d _ =>
    (((EuclideanSpace.proj (i, d)).continuous.comp continuous_fst).sub
      ((EuclideanSpace.proj (j, d)).continuous.comp continuous_fst)).mul
    (((EuclideanSpace.proj (i, d)).continuous.comp continuous_snd).sub
      ((EuclideanSpace.proj (j, d)).continuous.comp continuous_snd))

private lemma continuous_discPair {n : ℕ} (ε : ℝ) (i j : Fin n) :
    Continuous (fun z : Config n × Config n => discPair ε z i j) := by
  unfold discPair
  exact ((continuous_rwDot i j).pow 2).sub
    (((continuous_w2 i j).comp continuous_snd).mul
      (((continuous_separationSq i j).comp continuous_fst).sub continuous_const))

private lemma measurable_tauPair {n : ℕ} (ε : ℝ) (i j : Fin n) :
    Measurable (fun z : Config n × Config n => tauPair ε z i j) := by
  unfold tauPair
  exact (((continuous_rwDot i j).measurable.neg).sub
      ((continuous_discPair ε i j).measurable.sqrt)).div
    ((continuous_w2 i j).measurable.comp measurable_snd)

private lemma measurable_tauWall {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ)
    (i : Fin n) (d : Fin 2) (b : Bool) :
    Measurable (tauWall R ε i d b) := by
  unfold tauWall
  exact (measurable_const.sub
      (measurable_const.mul ((EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_fst))).div
    (measurable_const.mul ((EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_snd))

private lemma measurable_tauC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (c : Constraint n) :
    Measurable (tauC R ε c) := by
  rcases c with ⟨i, d, b⟩ | p
  · exact measurable_tauWall R ε i d b
  · exact measurable_tauPair ε p.1.1 p.1.2

private lemma continuous_pairNormal {n : ℕ} (i j : Fin n) :
    Continuous (fun q : Config n => pairNormal q i j) := by
  unfold pairNormal
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin 2 => ℝ)).comp (continuous_pi fun p => ?_)
  by_cases h1 : p.1 = i
  · simp only [if_pos h1]
    exact (EuclideanSpace.proj (i, p.2)).continuous.sub (EuclideanSpace.proj (j, p.2)).continuous
  · by_cases h2 : p.1 = j
    · simp only [if_neg h1, if_pos h2]
      exact (EuclideanSpace.proj (j, p.2)).continuous.sub (EuclideanSpace.proj (i, p.2)).continuous
    · simp only [if_neg h1, if_neg h2]
      exact (continuous_const : Continuous fun _ : Config n => (0 : ℝ))

private lemma measurable_normalC {n : ℕ} (c : Constraint n) :
    Measurable (normalC c) := by
  rcases c with ⟨i, d, _⟩ | p
  · exact measurable_const
  · exact (continuous_pairNormal p.1.1 p.1.2).measurable

private lemma measurable_reflectVel {n : ℕ} :
    Measurable (fun p : Config n × Config n => reflectVel p.1 p.2) := by
  unfold reflectVel
  have hinner : Measurable (fun p : Config n × Config n => ⟪p.1, p.2⟫_ℝ) :=
    (continuous_fst.inner continuous_snd).measurable
  have hnorm : Measurable (fun p : Config n × Config n => ‖p.2‖ ^ 2) :=
    ((continuous_norm.comp continuous_snd).pow 2).measurable
  exact measurable_fst.sub (((measurable_const.mul hinner).div hnorm).smul measurable_snd)

private lemma measurable_qC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (c : Constraint n) :
    Measurable (qC R ε c) :=
  measurable_fst.add ((measurable_tauC R ε c).smul measurable_snd)

private lemma measurable_uC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (c : Constraint n) :
    Measurable (uC R ε c) :=
  (measurable_normalC c).comp (measurable_qC R ε c)

private lemma measurable_wC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (c : Constraint n) :
    Measurable (wC R ε c) :=
  measurable_reflectVel.comp (measurable_snd.prodMk (measurable_uC R ε c))

private lemma measurable_PhiC {n : ℕ} (R : Fin 2 → ℝ) (ε δ : ℝ) (c : Constraint n) :
    Measurable (PhiC R ε δ c) :=
  ((measurable_qC R ε c).add ((measurable_const.sub (measurable_tauC R ε c)).smul
    (measurable_wC R ε c))).prodMk (measurable_wC R ε c)

private lemma measurable_gammaC {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (c : Constraint n) :
    Measurable (gammaC R ε c) := by
  unfold gammaC
  have hcond : MeasurableSet {p : ℝ × (Config n × Config n) | p.1 ≤ tauC R ε c p.2} :=
    measurableSet_le measurable_fst ((measurable_tauC R ε c).comp measurable_snd)
  have hf1 : Measurable (fun p : ℝ × (Config n × Config n) => p.2.1 + p.1 • p.2.2) :=
    (measurable_fst.comp measurable_snd).add (measurable_fst.smul (measurable_snd.comp measurable_snd))
  have hf2 : Measurable (fun p : ℝ × (Config n × Config n) =>
      qC R ε c p.2 + (p.1 - tauC R ε c p.2) • wC R ε c p.2) :=
    ((measurable_qC R ε c).comp measurable_snd).add
      ((measurable_fst.sub ((measurable_tauC R ε c).comp measurable_snd)).smul
        ((measurable_wC R ε c).comp measurable_snd))
  exact Measurable.ite hcond hf1 hf2

private lemma isClosed_nearSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) (c : Constraint n) :
    IsClosed (nearSet R ε M δ c) := by
  rcases c with ⟨i, d, b⟩ | ⟨⟨i, j⟩, _⟩
  · exact isClosed_le continuous_const
      (continuous_const.mul (EuclideanSpace.proj (i, d)).continuous)
  · exact isClosed_le (continuous_separationSq i j) continuous_const

private lemma measurableSet_nearSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) (c : Constraint n) :
    MeasurableSet (nearSet R ε M δ c) :=
  (isClosed_nearSet R ε M δ c).measurableSet

private lemma measurableSet_TwoNearSet (n : ℕ) (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    MeasurableSet (TwoNearSet (n := n) R ε M δ) :=
  MeasurableSet.iUnion fun c₁ => MeasurableSet.iUnion fun c₂ =>
    MeasurableSet.iUnion fun _ =>
      (measurableSet_nearSet R ε M δ c₁).inter (measurableSet_nearSet R ε M δ c₂)

private lemma isOpen_OpSet (n : ℕ) (R : Fin 2 → ℝ) (ε M : ℝ) :
    IsOpen (OpSet (n := n) R ε M) := by
  have h1 : IsOpen {x : Config n | ∀ i d, |x (i, d)| < R d - ε} := by
    have heq : {x : Config n | ∀ i d, |x (i, d)| < R d - ε} =
        ⋂ p : Fin n × Fin 2, {x : Config n | |x p| < R p.2 - ε} := by
      ext x; simp [Prod.forall]
    rw [heq]
    exact isOpen_iInter_of_finite fun p =>
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj p).continuous) continuous_const
  have h2 : IsOpen {x : Config n | ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j} := by
    have heq : {x : Config n | ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j} =
        ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2},
          {x : Config n | ε ^ 2 < separationSq x p.1.1 p.1.2} := by
      ext x; simp [Subtype.forall]
    rw [heq]
    exact isOpen_iInter_of_finite fun p =>
      isOpen_lt continuous_const (continuous_separationSq p.1.1 p.1.2)
  exact ((h1.inter h2).preimage continuous_fst).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

private lemma measurableSet_SafeSet (n : ℕ) (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    MeasurableSet (SafeSet (n := n) R ε M δ) :=
  (isOpen_OpSet n R ε M).measurableSet.diff
    ((measurableSet_TwoNearSet n R ε M δ).prod MeasurableSet.univ)

private lemma measurableSet_GcSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) (c : Constraint n) :
    MeasurableSet (GcSet R ε M δ c) := by
  rcases c with ⟨i, d, b⟩ | p
  · refine (measurableSet_SafeSet n R ε M δ).inter
      (((measurableSet_nearSet R ε M δ (.inl (i, d, b))).preimage measurable_fst).inter ?_)
    have hm : Measurable (fun z : Config n × Config n =>
        sgn b * (z.1 (i, d) + δ * z.2 (i, d))) :=
      measurable_const.mul
        (((EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_fst).add
          (measurable_const.mul ((EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_snd)))
    exact measurableSet_lt measurable_const hm
  · refine (measurableSet_SafeSet n R ε M δ).inter
      (((measurableSet_nearSet R ε M δ (.inr p)).preimage measurable_fst).inter ?_)
    exact (measurableSet_lt (continuous_rwDot p.1.1 p.1.2).measurable measurable_const).inter
      ((measurableSet_lt measurable_const (continuous_discPair ε p.1.1 p.1.2).measurable).inter
        (measurableSet_lt (measurable_tauPair ε p.1.1 p.1.2) measurable_const))

private lemma measurableSet_G0NearSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) (c : Constraint n) :
    MeasurableSet (G0NearSet R ε M δ c) := by
  rcases c with ⟨i, d, b⟩ | p
  · refine (measurableSet_SafeSet n R ε M δ).inter
      (((measurableSet_nearSet R ε M δ (.inl (i, d, b))).preimage measurable_fst).inter ?_)
    have hm : Measurable (fun z : Config n × Config n =>
        sgn b * (z.1 (i, d) + δ * z.2 (i, d))) :=
      measurable_const.mul
        (((EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_fst).add
          (measurable_const.mul ((EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_snd)))
    exact measurableSet_lt hm measurable_const
  · refine (measurableSet_SafeSet n R ε M δ).inter
      (((measurableSet_nearSet R ε M δ (.inr p)).preimage measurable_fst).inter ?_)
    exact (measurableSet_le measurable_const (continuous_rwDot p.1.1 p.1.2).measurable).union
      ((measurableSet_lt (continuous_discPair ε p.1.1 p.1.2).measurable measurable_const).union
        ((measurableSet_lt (continuous_rwDot p.1.1 p.1.2).measurable measurable_const).inter
          ((measurableSet_lt measurable_const (continuous_discPair ε p.1.1 p.1.2).measurable).inter
            (measurableSet_lt measurable_const (measurable_tauPair ε p.1.1 p.1.2)))))

private lemma measurableSet_G0Set (n : ℕ) (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    MeasurableSet (G0Set (n := n) R ε M δ) :=
  ((measurableSet_SafeSet n R ε M δ).diff
    (MeasurableSet.iUnion fun c => (measurableSet_nearSet R ε M δ c).prod MeasurableSet.univ)).union
    (MeasurableSet.iUnion fun c => measurableSet_G0NearSet R ε M δ c)

private lemma measurable_PsiFun (n : ℕ) (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    Measurable (PsiFun (n := n) R ε M δ) := by
  unfold PsiFun
  have h1 : Measurable (fun z : Config n × Config n =>
      (G0Set R ε M δ).indicator (fun z => (z.1 + δ • z.2, z.2)) z) :=
    ((measurable_fst.add (measurable_snd.const_smul δ)).prodMk measurable_snd).indicator
      (measurableSet_G0Set n R ε M δ)
  have h2 : Measurable (fun z : Config n × Config n =>
      ∑ c : Constraint n, (GcSet R ε M δ c).indicator (PhiC R ε δ c) z) :=
    Finset.measurable_sum Finset.univ fun c _ =>
      (measurable_PhiC R ε δ c).indicator (measurableSet_GcSet R ε M δ c)
  exact h1.add h2

private lemma measurable_gammaFun (n : ℕ) (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    Measurable (gammaFun (n := n) R ε M δ) := by
  unfold gammaFun
  have h1 : Measurable (fun p : ℝ × (Config n × Config n) =>
      ((univ : Set ℝ) ×ˢ G0Set R ε M δ).indicator (fun p => p.2.1 + p.1 • p.2.2) p) :=
    ((measurable_fst.comp measurable_snd).add
      (measurable_fst.smul (measurable_snd.comp measurable_snd))).indicator
      (MeasurableSet.univ.prod (measurableSet_G0Set n R ε M δ))
  have h2 : Measurable (fun p : ℝ × (Config n × Config n) =>
      ∑ c : Constraint n, ((univ : Set ℝ) ×ˢ GcSet R ε M δ c).indicator (gammaC R ε c) p) :=
    Finset.measurable_sum Finset.univ fun c _ =>
      (measurable_gammaC R ε c).indicator
        (MeasurableSet.univ.prod (measurableSet_GcSet R ε M δ c))
  exact h1.add h2

-- Disjointness of G0Set and GcSet

private lemma safe_unique_near {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    {z : Config n × Config n} (hz : z ∈ SafeSet R ε M δ)
    {c₁ c₂ : Constraint n} (h1 : z.1 ∈ nearSet R ε M δ c₁) (h2 : z.1 ∈ nearSet R ε M δ c₂) :
    c₁ = c₂ := by
  by_contra hne
  exact hz.2 ⟨mem_iUnion.mpr ⟨c₁, mem_iUnion.mpr ⟨c₂, mem_iUnion.mpr ⟨hne, h1, h2⟩⟩⟩, trivial⟩

private lemma disjoint_GcSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    Pairwise (fun a b : Constraint n => Disjoint (GcSet R ε M δ a) (GcSet R ε M δ b)) := by
  intro a b hab
  rw [Set.disjoint_left]
  intro z hza hzb
  have hsafe : z ∈ SafeSet R ε M δ := by
    rcases a with ⟨i, d, bo⟩ | p <;> exact hza.1
  have ha : z.1 ∈ nearSet R ε M δ a := by
    rcases a with ⟨i, d, bo⟩ | p <;> exact hza.2.1
  have hb : z.1 ∈ nearSet R ε M δ b := by
    rcases b with ⟨i, d, bo⟩ | p <;> exact hzb.2.1
  exact hab (safe_unique_near hsafe ha hb)

private lemma disjoint_G0Set_GcSet {n : ℕ} (R : Fin 2 → ℝ) (ε M δ : ℝ) (c : Constraint n) :
    Disjoint (G0Set R ε M δ) (GcSet R ε M δ c) := by
  rw [Set.disjoint_left]
  intro z hz0 hzc
  have hsafe : z ∈ SafeSet R ε M δ := by
    rcases c with ⟨i, d, bo⟩ | p <;> exact hzc.1
  have hnc : z.1 ∈ nearSet R ε M δ c := by
    rcases c with ⟨i, d, bo⟩ | p <;> exact hzc.2.1
  rcases hz0 with hzfar | hznear
  · exact hzfar.2 (mem_iUnion.mpr ⟨c, hnc, trivial⟩)
  · obtain ⟨c', hzc'⟩ := mem_iUnion.mp hznear
    have hnc' : z.1 ∈ nearSet R ε M δ c' := by
      rcases c' with ⟨i, d, bo⟩ | p <;> exact hzc'.2.1
    have heq : c' = c := safe_unique_near hsafe hnc' hnc
    subst heq
    rcases c' with ⟨i, d, bo⟩ | p
    · exact lt_asymm hzc'.2.2 hzc.2.2
    · rcases hzc'.2.2 with h1 | h2 | ⟨_, _, h3⟩
      · exact not_lt_of_ge h1 hzc.2.2.1
      · exact lt_asymm h2 hzc.2.2.2.1
      · exact lt_asymm h3 hzc.2.2.2.2

private lemma PsiFun_on_G0 {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    {z : Config n × Config n} (hz : z ∈ G0Set R ε M δ) :
    PsiFun R ε M δ z = (z.1 + δ • z.2, z.2) := by
  unfold PsiFun
  rw [Set.indicator_of_mem hz]
  have hsum : ∑ c : Constraint n, (GcSet R ε M δ c).indicator (PhiC R ε δ c) z = 0 :=
    Finset.sum_eq_zero fun c _ => Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (disjoint_G0Set_GcSet R ε M δ c) hz h) _
  rw [hsum, add_zero]

private lemma PsiFun_on_Gc {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    {c : Constraint n} {z : Config n × Config n} (hz : z ∈ GcSet R ε M δ c) :
    PsiFun R ε M δ z = PhiC R ε δ c z := by
  unfold PsiFun
  rw [Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (disjoint_G0Set_GcSet R ε M δ c) h hz),
    zero_add, Finset.sum_eq_single c]
  · exact Set.indicator_of_mem hz _
  · intro c' _ hne
    exact Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (disjoint_GcSet R ε M δ hne) h hz) _
  · intro h; exact (h (Finset.mem_univ c)).elim

private lemma gammaFun_on_G0 {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    {z : Config n × Config n} (hz : z ∈ G0Set R ε M δ) (s : ℝ) :
    gammaFun R ε M δ (s, z) = z.1 + s • z.2 := by
  unfold gammaFun
  rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ s, hz⟩)]
  have hsum : ∑ c : Constraint n,
      ((univ : Set ℝ) ×ˢ GcSet R ε M δ c).indicator (gammaC R ε c) (s, z) = 0 :=
    Finset.sum_eq_zero fun c _ => Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (disjoint_G0Set_GcSet R ε M δ c) hz h.2) _
  rw [hsum, add_zero]

private lemma gammaFun_on_Gc {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    {c : Constraint n} {z : Config n × Config n} (hz : z ∈ GcSet R ε M δ c) (s : ℝ) :
    gammaFun R ε M δ (s, z) = gammaC R ε c (s, z) := by
  unfold gammaFun
  rw [Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (disjoint_G0Set_GcSet R ε M δ c) h.2 hz),
    zero_add, Finset.sum_eq_single c]
  · exact Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ s, hz⟩) _
  · intro c' _ hne
    exact Set.indicator_of_notMem
      (fun h => Set.disjoint_left.mp (disjoint_GcSet R ε M δ hne) h.2 hz) _
  · intro h; exact (h (Finset.mem_univ c)).elim

-- Geometry: non-near constraints stay strictly satisfied along 0- or 1-collision segments

private lemma coord_displacement_lt {n : ℕ} {M δ : ℝ} (hδ : 0 < δ)
    {x v w : Config n} (hv : ‖v‖ < M) (hw : ‖w‖ < M)
    {τ s : ℝ} (hτ0 : 0 ≤ τ) (hτδ : τ ≤ δ)
    {p : Config n}
    (hp : (s ∈ Icc 0 τ ∧ p = x + s • v) ∨ (s ∈ Icc τ δ ∧ p = (x + τ • v) + (s - τ) • w))
    (i : Fin n) (d : Fin 2) :
    |p (i, d) - x (i, d)| < δ * M := by
  have hv_le : |v (i, d)| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (i, d)
  have hw_le : |w (i, d)| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (i, d)
  rcases hp with ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · have hdiff : (x + s • v) (i, d) - x (i, d) = s * v (i, d) := by
      simp [PiLp.add_apply, PiLp.smul_apply]
    rw [hdiff, abs_mul, abs_of_nonneg hs.1]
    have h1 : s * |v (i, d)| ≤ δ * ‖v‖ := by
      calc s * |v (i, d)| ≤ δ * |v (i, d)| := mul_le_mul_of_nonneg_right (hs.2.trans hτδ) (abs_nonneg _)
        _ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_left hv_le hδ.le
    exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left hv hδ)
  · have hdiff : ((x + τ • v) + (s - τ) • w) (i, d) - x (i, d) =
        τ * v (i, d) + (s - τ) * w (i, d) := by
      simp [PiLp.add_apply, PiLp.smul_apply]; ring
    rw [hdiff]
    have hst : 0 ≤ s - τ := sub_nonneg.mpr hs.1
    calc |τ * v (i, d) + (s - τ) * w (i, d)|
        ≤ |τ * v (i, d)| + |(s - τ) * w (i, d)| := abs_add_le _ _
      _ = τ * |v (i, d)| + (s - τ) * |w (i, d)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_nonneg hst]
      _ ≤ τ * ‖v‖ + (s - τ) * ‖w‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hv_le hτ0) (mul_le_mul_of_nonneg_left hw_le hst)
      _ ≤ τ * max ‖v‖ ‖w‖ + (s - τ) * max ‖v‖ ‖w‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hτ0)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hst)
      _ = s * max ‖v‖ ‖w‖ := by ring
      _ ≤ δ * max ‖v‖ ‖w‖ := mul_le_mul_of_nonneg_right hs.2 (le_max_of_le_left (norm_nonneg v))
      _ < δ * M := mul_lt_mul_of_pos_left (max_lt hv hw) hδ

private lemma non_near_wall_strict {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    (hM : 0 < M) (hδ : 0 < δ)
    {x p : Config n} (hdisp : ∀ i d, |p (i, d) - x (i, d)| < δ * M)
    {i : Fin n} {d : Fin 2} {b : Bool} (hnot : x ∉ nearSet R ε M δ (.inl (i, d, b))) :
    sgn b * p (i, d) < R d - ε := by
  have hx : sgn b * x (i, d) < R d - ε - 2 * δ * M := by
    have h1 : ¬ R d - ε - 2 * δ * M ≤ sgn b * x (i, d) := hnot
    exact not_le.mp h1
  have h1 := hdisp i d
  have h2 : |sgn b * (p (i, d) - x (i, d))| < δ * M := by
    rw [abs_mul, abs_sgn, one_mul]; exact h1
  have h3 : sgn b * (p (i, d) - x (i, d)) < δ * M := (le_abs_self _).trans_lt h2
  nlinarith

private lemma two_dim_triangle (a0 a1 b0 b1 : ℝ) :
    Real.sqrt ((a0 + b0) ^ 2 + (a1 + b1) ^ 2) ≤
      Real.sqrt (a0 ^ 2 + a1 ^ 2) + Real.sqrt (b0 ^ 2 + b1 ^ 2) := by
  have hcs : a0 * b0 + a1 * b1 ≤ Real.sqrt ((a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2)) := by
    have hsq : (a0 * b0 + a1 * b1) ^ 2 ≤ (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) := by
      nlinarith [sq_nonneg (a0 * b1 - a1 * b0)]
    exact le_trans (le_abs_self _) (by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq)
  have hmul : Real.sqrt (a0 ^ 2 + a1 ^ 2) * Real.sqrt (b0 ^ 2 + b1 ^ 2) =
      Real.sqrt ((a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2)) :=
    (Real.sqrt_mul (by positivity) _).symm
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have ha : Real.sqrt (a0 ^ 2 + a1 ^ 2) ^ 2 = a0 ^ 2 + a1 ^ 2 := Real.sq_sqrt (by positivity)
  have hb : Real.sqrt (b0 ^ 2 + b1 ^ 2) ^ 2 = b0 ^ 2 + b1 ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith

private lemma non_near_pair_strict {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ)
    {x p : Config n} (hdisp : ∀ i d, |p (i, d) - x (i, d)| < δ * M)
    {i j : Fin n} (hij : i < j) (hnot : x ∉ nearSet R ε M δ (.inr ⟨(i, j), hij⟩)) :
    ε ^ 2 < separationSq p i j := by
  have hx : (ε + 4 * δ * M) ^ 2 < separationSq x i j := by
    have h1 : ¬ separationSq x i j ≤ (ε + 4 * δ * M) ^ 2 := hnot
    exact not_le.mp h1
  set a0 := p (i, 0) - p (j, 0)
  set a1 := p (i, 1) - p (j, 1)
  set b0 := (x (i, 0) - x (j, 0)) - a0
  set b1 := (x (i, 1) - x (j, 1)) - a1
  have hsepx : separationSq x i j = (a0 + b0) ^ 2 + (a1 + b1) ^ 2 := by
    simp only [separationSq, Fin.sum_univ_two, a0, a1, b0, b1]; ring
  have hsepp : separationSq p i j = a0 ^ 2 + a1 ^ 2 := by
    simp only [separationSq, Fin.sum_univ_two, a0, a1]
  have hb0 : |b0| < 2 * δ * M := by
    have heq : b0 = (x (i, 0) - p (i, 0)) - (x (j, 0) - p (j, 0)) := by
      dsimp only [b0, a0]; ring
    rw [heq]
    have h1 := hdisp i 0
    have h2 := hdisp j 0
    rw [abs_sub_comm] at h1 h2
    calc |(x (i, 0) - p (i, 0)) - (x (j, 0) - p (j, 0))|
        ≤ |x (i, 0) - p (i, 0)| + |x (j, 0) - p (j, 0)| := abs_sub _ _
      _ < δ * M + δ * M := add_lt_add h1 h2
      _ = 2 * δ * M := by ring
  have hb1 : |b1| < 2 * δ * M := by
    have heq : b1 = (x (i, 1) - p (i, 1)) - (x (j, 1) - p (j, 1)) := by
      dsimp only [b1, a1]; ring
    rw [heq]
    have h1 := hdisp i 1
    have h2 := hdisp j 1
    rw [abs_sub_comm] at h1 h2
    calc |(x (i, 1) - p (i, 1)) - (x (j, 1) - p (j, 1))|
        ≤ |x (i, 1) - p (i, 1)| + |x (j, 1) - p (j, 1)| := abs_sub _ _
      _ < δ * M + δ * M := add_lt_add h1 h2
      _ = 2 * δ * M := by ring
  have hb_sq : b0 ^ 2 + b1 ^ 2 < (4 * δ * M) ^ 2 := by
    have h0 : b0 ^ 2 < (2 * δ * M) ^ 2 := by
      rw [← sq_abs b0]; exact sq_lt_sq' (by linarith [abs_nonneg b0]) hb0
    have h1 : b1 ^ 2 < (2 * δ * M) ^ 2 := by
      rw [← sq_abs b1]; exact sq_lt_sq' (by linarith [abs_nonneg b1]) hb1
    nlinarith [mul_pos hδ hM]
  have hsb : Real.sqrt (b0 ^ 2 + b1 ^ 2) < 4 * δ * M := by
    rw [Real.sqrt_lt' (by positivity)]; exact hb_sq
  have hsx : ε + 4 * δ * M < Real.sqrt ((a0 + b0) ^ 2 + (a1 + b1) ^ 2) := by
    rw [← hsepx, Real.lt_sqrt (by positivity)]; exact hx
  have htri := two_dim_triangle a0 a1 b0 b1
  have hsa : ε < Real.sqrt (a0 ^ 2 + a1 ^ 2) := by linarith
  rw [hsepp]
  have hsq := mul_self_lt_mul_self hε.le hsa
  rw [Real.mul_self_sqrt (by positivity)] at hsq
  simpa [sq] using hsq

-- Reaches constructors (0 and 1 collision)

private lemma reaches_zero {n : ℕ} {R : Fin 2 → ℝ} {ε s : ℝ} (hs : 0 < s)
    {x v : Config n} (hadm : ∀ t ∈ Icc 0 s, Admissible R ε (x + t • v)) :
    Reaches R ε s x v (x + s • v) := by
  refine ⟨0, ![0, s], ![x, x + s • v], ![v], ?_, rfl, rfl, rfl, rfl, rfl, ?_, fun k => Fin.elim0 k⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro k; fin_cases k
    refine ⟨by change x + s • v = x + (s - 0) • v; rw [sub_zero], fun t ht => ?_⟩
    change Admissible R ε (x + (t - 0) • v)
    rw [sub_zero]; exact hadm t ht

private lemma reaches_one {n : ℕ} {R : Fin 2 → ℝ} {ε s τ : ℝ} (hτ : τ ∈ Ioo 0 s)
    {x v u : Config n}
    (hu_c : IsContactNormal R ε (x + τ • v) u)
    (hu_ne : ⟪v, u⟫_ℝ ≠ 0)
    (hu_uniq : ∀ u', IsContactNormal R ε (x + τ • v) u' → ∃ a : ℝ, u' = a • u)
    (hadm1 : ∀ t ∈ Icc 0 τ, Admissible R ε (x + t • v))
    (hadm2 : ∀ t ∈ Icc τ s, Admissible R ε ((x + τ • v) + (t - τ) • reflectVel v u)) :
    Reaches R ε s x v ((x + τ • v) + (s - τ) • reflectVel v u) := by
  set qτ := x + τ • v
  set w := reflectVel v u
  refine ⟨1, ![0, τ, s], ![x, qτ, qτ + (s - τ) • w], ![v, w],
    ?_, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hτ.1, hτ.2, hτ.1.trans hτ.2]
  · intro k; fin_cases k
    · refine ⟨by change qτ = x + (τ - 0) • v; rw [sub_zero], fun t ht => ?_⟩
      change Admissible R ε (x + (t - 0) • v)
      rw [sub_zero]; exact hadm1 t ht
    · exact ⟨rfl, fun t ht => hadm2 t ht⟩
  · intro k; fin_cases k
    exact ⟨u, hu_c, hu_ne, hu_uniq, rfl⟩

-- No interior contact lemma (for injectivity of Psi)

private lemma no_interior_contact {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    {x w u : Config n} {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hu : IsContactNormal R ε x u) (hne : ⟪w, u⟫_ℝ ≠ 0)
    (hadm : ∀ h ∈ Icc (-h₀) h₀, Admissible R ε (x + h • w)) : False := by
  rcases hu with ⟨i, d, hwall, hu_eq⟩ | ⟨i, j, hij, hsep, hu_eq⟩
  · have huw : u = wallNormal i d := by ext p; exact hu_eq p
    subst huw
    rw [inner_wallNormal] at hne
    have hpos := (hadm h₀ ⟨by linarith, le_rfl⟩).1 i d
    have hneg := (hadm (-h₀) ⟨le_rfl, by linarith⟩).1 i d
    change |x (i, d) + h₀ * w (i, d)| ≤ R d - ε at hpos
    change |x (i, d) + -h₀ * w (i, d)| ≤ R d - ε at hneg
    rw [abs_le] at hpos hneg
    rcases (abs_eq (by linarith [abs_nonneg (x (i, d))] : 0 ≤ R d - ε)).mp hwall with h1 | h1
    · exact hne (by nlinarith)
    · exact hne (by nlinarith)
  · have hup : u = pairNormal x i j := by ext p; exact hu_eq p
    subst hup
    set a : ℝ := ⟪w, pairNormal x i j⟫_ℝ
    set b : ℝ := w2 w i j
    have ha_eq : a = rwDot (x, w) i j := by
      dsimp only [a]
      rw [inner_pairNormal x w hij]
      unfold rwDot
      refine Finset.sum_congr rfl fun d _ => by ring
    have hb_nn : 0 ≤ b := by
      unfold b w2; exact Finset.sum_nonneg fun d _ => sq_nonneg _
    have hquad : ∀ h ∈ Icc (-h₀) h₀, 0 ≤ 2 * h * a + h ^ 2 * b := by
      intro h hh
      have hle := (hadm h hh).2 i j hij
      rw [separationSq_add_smul, hsep, ← ha_eq] at hle
      linarith
    set t : ℝ := min h₀ (|a| / (b + 1))
    have ht_pos : 0 < t := lt_min hh₀ (div_pos (abs_pos.mpr hne) (by linarith))
    have ht_le1 : t ≤ h₀ := min_le_left _ _
    have ht_le2 : t * (b + 1) ≤ |a| := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
    by_cases ha_pos : 0 < a
    · have h1 := hquad (-t) ⟨by linarith, by linarith⟩
      rw [abs_of_pos ha_pos] at ht_le2
      nlinarith
    · have ha_neg : a < 0 := lt_of_le_of_ne (not_lt.mp ha_pos) hne
      have h1 := hquad t ⟨by linarith, ht_le1⟩
      rw [abs_of_neg ha_neg] at ht_le2
      nlinarith

-- Trajectory validity for G0Set

private lemma strictAdm_of_G0 {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ)
    {z : Config n × Config n} (hz : z ∈ G0Set R ε M δ) :
    z ∈ SafeSet R ε M δ ∧
    ∀ s ∈ Icc 0 δ, StrictAdm R ε (z.1 + s • z.2) := by
  have hsafe : z ∈ SafeSet R ε M δ := by
    rcases hz with hzfar | hznear
    · exact hzfar.1
    · obtain ⟨c, hzc⟩ := mem_iUnion.mp hznear
      rcases c with ⟨i, d, b⟩ | p <;> exact hzc.1
  refine ⟨hsafe, fun s hs => ?_⟩
  have hdisp : ∀ i d, |(z.1 + s • z.2) (i, d) - z.1 (i, d)| < δ * M :=
    fun i d => coord_displacement_lt hδ hsafe.1.2 hsafe.1.2 le_rfl hδ.le
      (Or.inr ⟨hs, by simp⟩) i d
  have hwall_all : ∀ i d b, sgn b * (z.1 + s • z.2) (i, d) < R d - ε := by
    intro i d b
    by_cases hnear : z.1 ∈ nearSet R ε M δ (.inl (i, d, b))
    · rcases hz with hzfar | hznear
      · exact (hzfar.2 (mem_iUnion.mpr ⟨.inl (i, d, b), hnear, trivial⟩)).elim
      · obtain ⟨c', hzc'⟩ := mem_iUnion.mp hznear
        have hnc' : z.1 ∈ nearSet R ε M δ c' := by
          rcases c' with ⟨i', d', b'⟩ | p <;> exact hzc'.2.1
        have heq : c' = .inl (i, d, b) := safe_unique_near hsafe hnc' hnear
        subst heq
        have hend : sgn b * (z.1 (i, d) + δ * z.2 (i, d)) < R d - ε := hzc'.2.2
        have hstart : sgn b * z.1 (i, d) < R d - ε := by
          have h0 := hsafe.1.1.1 i d
          cases b <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
            linarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2]
        by_cases hs0 : s = 0
        · subst hs0; simpa using hstart
        · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
          have ht_pos : 0 < s / δ := div_pos hs_pos hδ
          have ht1 : 0 ≤ 1 - s / δ := sub_nonneg.mpr ((div_le_one hδ).mpr hs.2)
          have hlin : sgn b * (z.1 + s • z.2) (i, d) =
              (1 - s / δ) * (sgn b * z.1 (i, d)) + (s / δ) * (sgn b * (z.1 (i, d) + δ * z.2 (i, d))) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp [hδ.ne']; ring
          rw [hlin]
          have h1 : (1 - s / δ) * (sgn b * z.1 (i, d)) ≤ (1 - s / δ) * (R d - ε) :=
            mul_le_mul_of_nonneg_left hstart.le ht1
          have h2 : (s / δ) * (sgn b * (z.1 (i, d) + δ * z.2 (i, d))) < (s / δ) * (R d - ε) :=
            mul_lt_mul_of_pos_left hend ht_pos
          linarith
    · exact non_near_wall_strict hM hδ hdisp hnear
  have hpair_lt : ∀ i j : Fin n, i < j → ε ^ 2 < separationSq (z.1 + s • z.2) i j := by
    intro i j hij
    by_cases hnear : z.1 ∈ nearSet R ε M δ (.inr ⟨(i, j), hij⟩)
    · rcases hz with hzfar | hznear
      · exact (hzfar.2 (mem_iUnion.mpr ⟨.inr ⟨(i, j), hij⟩, hnear, trivial⟩)).elim
      · obtain ⟨c', hzc'⟩ := mem_iUnion.mp hznear
        have hnc' : z.1 ∈ nearSet R ε M δ c' := by
          rcases c' with ⟨i', d', b'⟩ | p <;> exact hzc'.2.1
        have heq : c' = .inr ⟨(i, j), hij⟩ := safe_unique_near hsafe hnc' hnear
        subst heq
        have hr0 : ε ^ 2 < separationSq z.1 i j := hsafe.1.1.2 i j hij.ne
        have hw_nn : 0 ≤ w2 z.2 i j := by
          unfold w2; exact Finset.sum_nonneg fun d _ => sq_nonneg _
        rw [separationSq_add_smul]
        rcases hzc'.2.2 with hrw_nn | hdisc_neg | ⟨hrw_neg, hdisc_pos, htau_gt⟩
        · nlinarith [hs.1, mul_nonneg (sq_nonneg s) hw_nn]
        · have hid : w2 z.2 i j * (separationSq z.1 i j + 2 * s * rwDot z i j + s ^ 2 * w2 z.2 i j - ε ^ 2) =
              (rwDot z i j + s * w2 z.2 i j) ^ 2 - discPair ε z i j := by
            unfold discPair; ring
          have hpos_prod : 0 < w2 z.2 i j * (separationSq z.1 i j + 2 * s * rwDot z i j + s ^ 2 * w2 z.2 i j - ε ^ 2) := by
            nlinarith [sq_nonneg (rwDot z i j + s * w2 z.2 i j)]
          nlinarith
        · have hw_pos : 0 < w2 z.2 i j := by
            by_contra h
            have hw0 : w2 z.2 i j = 0 := le_antisymm (not_lt.mp h) hw_nn
            have h0 : z.2 (i, 0) - z.2 (j, 0) = 0 := by
              simp only [w2, Fin.sum_univ_two] at hw0
              nlinarith [sq_nonneg (z.2 (i, 0) - z.2 (j, 0)), sq_nonneg (z.2 (i, 1) - z.2 (j, 1))]
            have h1 : z.2 (i, 1) - z.2 (j, 1) = 0 := by
              simp only [w2, Fin.sum_univ_two] at hw0
              nlinarith [sq_nonneg (z.2 (i, 0) - z.2 (j, 0)), sq_nonneg (z.2 (i, 1) - z.2 (j, 1))]
            simp only [rwDot, Fin.sum_univ_two, h0, h1, mul_zero, add_zero] at hrw_neg
            linarith
          have hs_lt : s < tauPair ε z i j := lt_of_le_of_lt hs.2 htau_gt
          have hlin : rwDot z i j + s * w2 z.2 i j < -Real.sqrt (discPair ε z i j) := by
            unfold tauPair at hs_lt
            have := (lt_div_iff₀ hw_pos).mp hs_lt
            linarith
          have hsq : discPair ε z i j < (rwDot z i j + s * w2 z.2 i j) ^ 2 := by
            have hsqrt_pos : 0 < Real.sqrt (discPair ε z i j) := Real.sqrt_pos.mpr hdisc_pos
            have h1 : Real.sqrt (discPair ε z i j) < -(rwDot z i j + s * w2 z.2 i j) := by linarith
            have h2 := mul_self_lt_mul_self hsqrt_pos.le h1
            rw [Real.mul_self_sqrt hdisc_pos.le] at h2
            nlinarith
          have hid : w2 z.2 i j * (separationSq z.1 i j + 2 * s * rwDot z i j + s ^ 2 * w2 z.2 i j - ε ^ 2) =
              (rwDot z i j + s * w2 z.2 i j) ^ 2 - discPair ε z i j := by
            unfold discPair; ring
          nlinarith
    · exact non_near_pair_strict hε hM hδ hdisp hij hnear
  refine ⟨fun i d => abs_lt.mpr ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · have h := hwall_all i d false
    simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h; linarith
  · have h := hwall_all i d true
    simp only [sgn, ↓reduceIte, one_mul] at h; exact h
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hpair_lt i j hlt
    · rw [separationSq_symm]; exact hpair_lt j i hgt

private lemma strictAdm_imp_admissible {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ} {x : Config n}
    (h : StrictAdm R ε x) : Admissible R ε x :=
  ⟨fun i d => (h.1 i d).le, fun i j hij => (h.2 i j hij).le⟩

-- Trajectory validity for GcSet (wall and pair cases)

private lemma GcSet_wall_props {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    (hR : ∀ d, 2 * ε < R d) (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ)
    (i : Fin n) (d : Fin 2) (b : Bool)
    {z : Config n × Config n} (hz : z ∈ GcSet R ε M δ (.inl (i, d, b))) :
    let τ := tauWall R ε i d b z
    let q := z.1 + τ • z.2
    let u := wallNormal i d
    let w := reflectVel z.2 u
    z ∈ OpSet R ε M ∧
    τ ∈ Ioo 0 δ ∧
    (q + (δ - τ) • w, w) ∈ OpSet R ε M ∧
    IsContactNormal R ε q u ∧
    ⟪z.2, u⟫_ℝ ≠ 0 ∧
    (∀ u', IsContactNormal R ε q u' → ∃ a : ℝ, u' = a • u) ∧
    (∀ s ∈ Icc 0 τ, Admissible R ε (z.1 + s • z.2)) ∧
    (∀ s ∈ Icc τ δ, Admissible R ε (q + (s - τ) • w)) ∧
    sgn b * q (i, d) = R d - ε := by
  obtain ⟨hsafe, hnear, hend⟩ := hz
  set τ := tauWall R ε i d b z
  set q := z.1 + τ • z.2
  set u := wallNormal i d
  set w := reflectVel z.2 u
  have hstart : sgn b * z.1 (i, d) < R d - ε := by
    have h0 := hsafe.1.1.1 i d
    cases b <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
      linarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2]
  have hvel_pos : 0 < sgn b * z.2 (i, d) := by
    have : sgn b * z.1 (i, d) + δ * (sgn b * z.2 (i, d)) =
        sgn b * (z.1 (i, d) + δ * z.2 (i, d)) := by ring
    nlinarith
  have hτ_pos : 0 < τ := div_pos (sub_pos.mpr hstart) hvel_pos
  have hτ_lt : τ < δ := by
    rw [show τ = (R d - ε - sgn b * z.1 (i, d)) / (sgn b * z.2 (i, d)) from rfl,
      div_lt_iff₀ hvel_pos]
    have : sgn b * z.1 (i, d) + δ * (sgn b * z.2 (i, d)) =
        sgn b * (z.1 (i, d) + δ * z.2 (i, d)) := by ring
    linarith
  have hτ_mem : τ ∈ Ioo 0 δ := ⟨hτ_pos, hτ_lt⟩
  have hq_wall : sgn b * q (i, d) = R d - ε := by
    simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have : sgn b * (z.1 (i, d) + τ * z.2 (i, d)) =
        sgn b * z.1 (i, d) + τ * (sgn b * z.2 (i, d)) := by ring
    rw [this]
    dsimp only [τ, tauWall]
    rw [div_mul_cancel₀ _ hvel_pos.ne']
    ring
  have hu_ne0 : u ≠ 0 := by
    intro h0
    have h1 := congr_fun (congr_arg WithLp.ofLp h0) (i, d)
    simp [u, wallNormal] at h1
  have hw_norm : ‖w‖ = ‖z.2‖ := norm_reflectVel z.2 u hu_ne0
  have hw_lt : ‖w‖ < M := hw_norm ▸ hsafe.1.2
  have hinner_eq : ⟪z.2, u⟫_ℝ = z.2 (i, d) := inner_wallNormal z.2 i d
  have hinner_ne : ⟪z.2, u⟫_ℝ ≠ 0 := by
    rw [hinner_eq]
    intro h0; rw [h0, mul_zero] at hvel_pos; exact lt_irrefl _ hvel_pos
  have hw_id : w (i, d) = -z.2 (i, d) := by
    change z.2 (i, d) - (2 * ⟪z.2, u⟫_ℝ / ‖u‖ ^ 2) * u (i, d) = -z.2 (i, d)
    rw [hinner_eq, norm_sq_wallNormal, div_one]
    simp only [u, wallNormal, ↓reduceIte, mul_one]; ring
  have hother_wall : ∀ {s : ℝ} {p : Config n},
      ((s ∈ Icc 0 τ ∧ p = z.1 + s • z.2) ∨ (s ∈ Icc τ δ ∧ p = q + (s - τ) • w)) →
      ∀ (i' : Fin n) (d' : Fin 2) (b' : Bool),
        (i', d', b') ≠ (i, d, b) → sgn b' * p (i', d') < R d' - ε := by
    intro s p hp i' d' b' hne
    have hdisp : ∀ i0 d0, |p (i0, d0) - z.1 (i0, d0)| < δ * M :=
      fun i0 d0 => coord_displacement_lt hδ hsafe.1.2 hw_lt hτ_pos.le hτ_lt.le hp i0 d0
    have hnot : z.1 ∉ nearSet R ε M δ (.inl (i', d', b')) := fun hnc' =>
      hne (Sum.inl.inj (safe_unique_near hsafe hnc' hnear))
    exact non_near_wall_strict hM hδ hdisp hnot
  have hother_pair : ∀ {s : ℝ} {p : Config n},
      ((s ∈ Icc 0 τ ∧ p = z.1 + s • z.2) ∨ (s ∈ Icc τ δ ∧ p = q + (s - τ) • w)) →
      ∀ (i' j' : Fin n), i' < j' → ε ^ 2 < separationSq p i' j' := by
    intro s p hp i' j' hij'
    have hdisp : ∀ i0 d0, |p (i0, d0) - z.1 (i0, d0)| < δ * M :=
      fun i0 d0 => coord_displacement_lt hδ hsafe.1.2 hw_lt hτ_pos.le hτ_lt.le hp i0 d0
    have hnot : z.1 ∉ nearSet R ε M δ (.inr ⟨(i', j'), hij'⟩) := fun hnc' =>
      Sum.inr_ne_inl (safe_unique_near hsafe hnc' hnear)
    exact non_near_pair_strict hε hM hδ hdisp hij' hnot
  have hL_pos : 0 < R d - ε := by linarith [hR d]
  have hq_abs : |q (i, d)| = R d - ε := by
    have : |sgn b * q (i, d)| = |R d - ε| := congr_arg abs hq_wall
    rw [abs_mul, abs_sgn, one_mul, abs_of_pos hL_pos] at this
    exact this
  have hcontact : IsContactNormal R ε q u :=
    Or.inl ⟨i, d, hq_abs, fun _ => rfl⟩
  have huniq : ∀ u', IsContactNormal R ε q u' → ∃ a : ℝ, u' = a • u := by
    intro u' hu'
    rcases hu' with ⟨i', d', hwall', hu'_eq⟩ | ⟨i', j', hij', hsep', _⟩
    · by_cases hid : (i', d') = (i, d)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hid
        refine ⟨1, ?_⟩; ext p; simp [u, wallNormal, hu'_eq]
      · have hne1 : (i', d', true) ≠ (i, d, b) := fun h =>
          hid (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        have hne2 : (i', d', false) ≠ (i, d, b) := fun h =>
          hid (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
        have h1 := hother_wall (Or.inl ⟨⟨hτ_pos.le, le_rfl⟩, rfl⟩) i' d' true hne1
        have h2 := hother_wall (Or.inl ⟨⟨hτ_pos.le, le_rfl⟩, rfl⟩) i' d' false hne2
        simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at h1 h2
        have habs : |q (i', d')| < R d' - ε := abs_lt.mpr ⟨by linarith, h1⟩
        linarith
    · rcases lt_or_gt_of_ne hij' with hlt | hgt
      · have h1 := hother_pair (Or.inl ⟨⟨hτ_pos.le, le_rfl⟩, rfl⟩) i' j' hlt
        linarith
      · have h1 := hother_pair (Or.inl ⟨⟨hτ_pos.le, le_rfl⟩, rfl⟩) j' i' hgt
        rw [separationSq_symm] at h1; linarith
  have hseg_adm : ∀ {s : ℝ} {p : Config n},
      ((s ∈ Icc 0 τ ∧ p = z.1 + s • z.2) ∨ (s ∈ Icc τ δ ∧ p = q + (s - τ) • w)) →
      sgn b * p (i, d) ≤ R d - ε → Admissible R ε p := by
    intro s p hp hmain
    refine ⟨fun i' d' => abs_le.mpr ⟨?_, ?_⟩, fun i' j' hij' => ?_⟩
    · by_cases hc : (i', d', false) = (i, d, b)
      · have hi' : i' = i := (Prod.mk.inj hc).1
        have hd' : d' = d := (Prod.mk.inj (Prod.mk.inj hc).2).1
        have hb' : false = b := (Prod.mk.inj (Prod.mk.inj hc).2).2
        subst hi'; subst hd'; subst hb'
        simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hmain; linarith
      · have h := hother_wall hp i' d' false hc
        simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h; linarith
    · by_cases hc : (i', d', true) = (i, d, b)
      · have hi' : i' = i := (Prod.mk.inj hc).1
        have hd' : d' = d := (Prod.mk.inj (Prod.mk.inj hc).2).1
        have hb' : true = b := (Prod.mk.inj (Prod.mk.inj hc).2).2
        subst hi'; subst hd'; subst hb'
        simp only [sgn, ↓reduceIte, one_mul] at hmain; exact hmain
      · have h := hother_wall hp i' d' true hc
        simp only [sgn, ↓reduceIte, one_mul] at h; exact h.le
    · rcases lt_or_gt_of_ne hij' with hlt | hgt
      · exact (hother_pair hp i' j' hlt).le
      · rw [separationSq_symm]; exact (hother_pair hp j' i' hgt).le
  have hadm1 : ∀ s ∈ Icc 0 τ, Admissible R ε (z.1 + s • z.2) := by
    intro s hs
    refine hseg_adm (Or.inl ⟨hs, rfl⟩) ?_
    have : sgn b * (z.1 + s • z.2) (i, d) =
        sgn b * q (i, d) - (τ - s) * (sgn b * z.2 (i, d)) := by
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, hq_wall]
    nlinarith [hs.2, hvel_pos]
  have hadm2 : ∀ s ∈ Icc τ δ, Admissible R ε (q + (s - τ) • w) := by
    intro s hs
    refine hseg_adm (Or.inr ⟨hs, rfl⟩) ?_
    have : sgn b * (q + (s - τ) • w) (i, d) =
        sgn b * q (i, d) - (s - τ) * (sgn b * z.2 (i, d)) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw_id]; ring
    rw [this, hq_wall]
    nlinarith [hs.1, hvel_pos]
  have hend_op : (q + (δ - τ) • w, w) ∈ OpSet R ε M := by
    refine ⟨⟨fun i' d' => abs_lt.mpr ⟨?_, ?_⟩, fun i' j' hij' => ?_⟩, hw_lt⟩
    · by_cases hc : (i', d', false) = (i, d, b)
      · have hi' : i' = i := (Prod.mk.inj hc).1
        have hd' : d' = d := (Prod.mk.inj (Prod.mk.inj hc).2).1
        have hb' : false = b := (Prod.mk.inj (Prod.mk.inj hc).2).2
        subst i'; subst d'; subst b
        have hstrict : sgn false * (q + (δ - τ) • w) (i, d) < R d - ε := by
          have : sgn false * (q + (δ - τ) • w) (i, d) =
              sgn false * q (i, d) - (δ - τ) * (sgn false * z.2 (i, d)) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw_id]; ring
          rw [this, hq_wall]; nlinarith [hτ_lt, hvel_pos]
        simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hstrict; linarith
      · have h := hother_wall (Or.inr ⟨⟨hτ_lt.le, le_rfl⟩, rfl⟩) i' d' false hc
        simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h; linarith
    · by_cases hc : (i', d', true) = (i, d, b)
      · have hi' : i' = i := (Prod.mk.inj hc).1
        have hd' : d' = d := (Prod.mk.inj (Prod.mk.inj hc).2).1
        have hb' : true = b := (Prod.mk.inj (Prod.mk.inj hc).2).2
        subst i'; subst d'; subst b
        have hstrict : sgn true * (q + (δ - τ) • w) (i, d) < R d - ε := by
          have : sgn true * (q + (δ - τ) • w) (i, d) =
              sgn true * q (i, d) - (δ - τ) * (sgn true * z.2 (i, d)) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hw_id]; ring
          rw [this, hq_wall]; nlinarith [hτ_lt, hvel_pos]
        simp only [sgn, ↓reduceIte, one_mul] at hstrict; exact hstrict
      · have h := hother_wall (Or.inr ⟨⟨hτ_lt.le, le_rfl⟩, rfl⟩) i' d' true hc
        simp only [sgn, ↓reduceIte, one_mul] at h; exact h
    · rcases lt_or_gt_of_ne hij' with hlt | hgt
      · exact hother_pair (Or.inr ⟨⟨hτ_lt.le, le_rfl⟩, rfl⟩) i' j' hlt
      · rw [separationSq_symm]
        exact hother_pair (Or.inr ⟨⟨hτ_lt.le, le_rfl⟩, rfl⟩) j' i' hgt
  exact ⟨hsafe.1, hτ_mem, hend_op, hcontact, hinner_ne, huniq, hadm1, hadm2, hq_wall⟩

private lemma GcSet_pair_props {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ)
    (p : {p : Fin n × Fin n // p.1 < p.2})
    {z : Config n × Config n} (hz : z ∈ GcSet R ε M δ (.inr p)) :
    let i := p.1.1
    let j := p.1.2
    let τ := tauPair ε z i j
    let q := z.1 + τ • z.2
    let u := pairNormal q i j
    let w := reflectVel z.2 u
    z ∈ OpSet R ε M ∧
    τ ∈ Ioo 0 δ ∧
    (q + (δ - τ) • w, w) ∈ OpSet R ε M ∧
    IsContactNormal R ε q u ∧
    ⟪z.2, u⟫_ℝ < 0 ∧
    (∀ u', IsContactNormal R ε q u' → ∃ a : ℝ, u' = a • u) ∧
    (∀ s ∈ Icc 0 τ, Admissible R ε (z.1 + s • z.2)) ∧
    (∀ s ∈ Icc τ δ, Admissible R ε (q + (s - τ) • w)) ∧
    separationSq q i j = ε ^ 2 := by
  obtain ⟨hsafe, hnear, hrw_neg, hdisc_pos, hτ_lt⟩ := hz
  set i := p.1.1
  set j := p.1.2
  have hij : i ≠ j := p.2.ne
  set τ := tauPair ε z i j
  set q := z.1 + τ • z.2
  set u := pairNormal q i j
  set w := reflectVel z.2 u
  have hr0 : ε ^ 2 < separationSq z.1 i j := hsafe.1.1.2 i j hij
  have hw_nn : 0 ≤ w2 z.2 i j := by
    unfold w2; exact Finset.sum_nonneg fun d _ => sq_nonneg _
  have hw_pos : 0 < w2 z.2 i j := by
    by_contra h
    have hw0 : w2 z.2 i j = 0 := le_antisymm (not_lt.mp h) hw_nn
    have h0 : z.2 (i, 0) - z.2 (j, 0) = 0 := by
      simp only [w2, Fin.sum_univ_two] at hw0
      nlinarith [sq_nonneg (z.2 (i, 0) - z.2 (j, 0)), sq_nonneg (z.2 (i, 1) - z.2 (j, 1))]
    have h1 : z.2 (i, 1) - z.2 (j, 1) = 0 := by
      simp only [w2, Fin.sum_univ_two] at hw0
      nlinarith [sq_nonneg (z.2 (i, 0) - z.2 (j, 0)), sq_nonneg (z.2 (i, 1) - z.2 (j, 1))]
    simp only [rwDot, Fin.sum_univ_two, h0, h1, mul_zero, add_zero] at hrw_neg
    linarith
  have hsqrt_pos : 0 < Real.sqrt (discPair ε z i j) := Real.sqrt_pos.mpr hdisc_pos
  have hdisc_lt : discPair ε z i j < (-rwDot z i j) ^ 2 := by
    unfold discPair; nlinarith
  have hsqrt_lt : Real.sqrt (discPair ε z i j) < -rwDot z i j := by
    rw [Real.sqrt_lt' (by linarith)]; exact hdisc_lt
  have hτ_pos : 0 < τ := div_pos (by linarith) hw_pos
  have hτ_mem : τ ∈ Ioo 0 δ := ⟨hτ_pos, hτ_lt⟩
  have hlin_τ : rwDot z i j + τ * w2 z.2 i j = -Real.sqrt (discPair ε z i j) := by
    dsimp only [τ, tauPair]
    rw [div_mul_cancel₀ _ hw_pos.ne']
    ring
  have hq_sep : separationSq q i j = ε ^ 2 := by
    have hid : w2 z.2 i j * (separationSq q i j - ε ^ 2) =
        (rwDot z i j + τ * w2 z.2 i j) ^ 2 - discPair ε z i j := by
      rw [show q = z.1 + τ • z.2 from rfl, separationSq_add_smul]
      unfold discPair; ring
    rw [hlin_τ, neg_sq, Real.sq_sqrt hdisc_pos.le, sub_self] at hid
    nlinarith
  have hu_norm_sq : ‖u‖ ^ 2 = 2 * ε ^ 2 := by
    rw [norm_sq_pairNormal q hij, hq_sep]
  have hu_ne0 : u ≠ 0 := by
    intro h0; rw [h0, norm_zero, zero_pow (by norm_num)] at hu_norm_sq
    nlinarith [sq_pos_of_pos hε]
  have hw_norm : ‖w‖ = ‖z.2‖ := norm_reflectVel z.2 u hu_ne0
  have hw_lt : ‖w‖ < M := hw_norm ▸ hsafe.1.2
  have hinner_eq : ⟪z.2, u⟫_ℝ = -Real.sqrt (discPair ε z i j) := by
    rw [inner_pairNormal q z.2 hij]
    have hsum : ∑ d : Fin 2, (z.2 (i, d) - z.2 (j, d)) * (q (i, d) - q (j, d)) =
        rwDot z i j + τ * w2 z.2 i j := by
      simp only [q, rwDot, w2, Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsum, hlin_τ]
  have hinner_neg : ⟪z.2, u⟫_ℝ < 0 := by linarith
  have hw_inner : ⟪w, u⟫_ℝ = Real.sqrt (discPair ε z i j) := by
    rw [inner_reflectVel z.2 u hu_ne0, hinner_eq, neg_neg]
  have hother_wall : ∀ {s : ℝ} {pt : Config n},
      ((s ∈ Icc 0 τ ∧ pt = z.1 + s • z.2) ∨ (s ∈ Icc τ δ ∧ pt = q + (s - τ) • w)) →
      ∀ (i' : Fin n) (d' : Fin 2) (b' : Bool), sgn b' * pt (i', d') < R d' - ε := by
    intro s pt hp i' d' b'
    have hdisp : ∀ i0 d0, |pt (i0, d0) - z.1 (i0, d0)| < δ * M :=
      fun i0 d0 => coord_displacement_lt hδ hsafe.1.2 hw_lt hτ_pos.le hτ_lt.le hp i0 d0
    have hnot : z.1 ∉ nearSet R ε M δ (.inl (i', d', b')) := fun hnc' =>
      Sum.inl_ne_inr (safe_unique_near hsafe hnc' hnear)
    exact non_near_wall_strict hM hδ hdisp hnot
  have hother_pair : ∀ {s : ℝ} {pt : Config n},
      ((s ∈ Icc 0 τ ∧ pt = z.1 + s • z.2) ∨ (s ∈ Icc τ δ ∧ pt = q + (s - τ) • w)) →
      ∀ (r : {r : Fin n × Fin n // r.1 < r.2}), r ≠ p → ε ^ 2 < separationSq pt r.1.1 r.1.2 := by
    intro s pt hp r hne
    have hdisp : ∀ i0 d0, |pt (i0, d0) - z.1 (i0, d0)| < δ * M :=
      fun i0 d0 => coord_displacement_lt hδ hsafe.1.2 hw_lt hτ_pos.le hτ_lt.le hp i0 d0
    have hnot : z.1 ∉ nearSet R ε M δ (.inr r) := fun hnc' =>
      hne (Sum.inr.inj (safe_unique_near hsafe hnc' hnear))
    exact non_near_pair_strict hε hM hδ hdisp r.2 hnot
  have hcontact : IsContactNormal R ε q u :=
    Or.inr ⟨i, j, hij, hq_sep, fun _ => rfl⟩
  have huniq : ∀ u', IsContactNormal R ε q u' → ∃ a : ℝ, u' = a • u := by
    intro u' hu'
    rcases hu' with ⟨i', d', hwall', _⟩ | ⟨i', j', hij', hsep', hu'_eq⟩
    · have h1 := hother_wall (Or.inl ⟨⟨hτ_pos.le, le_rfl⟩, rfl⟩) i' d' true
      have h2 := hother_wall (Or.inl ⟨⟨hτ_pos.le, le_rfl⟩, rfl⟩) i' d' false
      simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] at h1 h2
      have habs : |q (i', d')| < R d' - ε := abs_lt.mpr ⟨by linarith, h1⟩
      linarith
    · rcases lt_or_gt_of_ne hij' with hlt | hgt
      · by_cases heq : (⟨(i', j'), hlt⟩ : {r : Fin n × Fin n // r.1 < r.2}) = p
        · have hi' : i' = i := congr_arg (fun r => r.1.1) heq
          have hj' : j' = j := congr_arg (fun r => r.1.2) heq
          subst hi'; subst hj'
          refine ⟨1, ?_⟩; ext k; simp [u, pairNormal, hu'_eq]
        · have h1 := hother_pair (Or.inl ⟨⟨hτ_pos.le, le_rfl⟩, rfl⟩) ⟨(i', j'), hlt⟩ heq
          linarith
      · by_cases heq : (⟨(j', i'), hgt⟩ : {r : Fin n × Fin n // r.1 < r.2}) = p
        · have hj' : j' = i := congr_arg (fun r => r.1.1) heq
          have hi' : i' = j := congr_arg (fun r => r.1.2) heq
          subst hi'; subst hj'
          refine ⟨1, ?_⟩; ext k
          simp only [one_smul, hu'_eq, u, pairNormal]
          by_cases h1 : k.1 = i
          · simp [h1, hij]
          · by_cases h2 : k.1 = j
            · simp [h2, hij.symm]
            · simp [h1, h2]
        · have h1 := hother_pair (Or.inl ⟨⟨hτ_pos.le, le_rfl⟩, rfl⟩) ⟨(j', i'), hgt⟩ heq
          rw [separationSq_symm] at h1; linarith
  have hseg_adm : ∀ {s : ℝ} {pt : Config n},
      ((s ∈ Icc 0 τ ∧ pt = z.1 + s • z.2) ∨ (s ∈ Icc τ δ ∧ pt = q + (s - τ) • w)) →
      ε ^ 2 ≤ separationSq pt i j → Admissible R ε pt := by
    intro s pt hp hmain
    refine ⟨fun i' d' => abs_le.mpr ⟨?_, ?_⟩, fun i' j' hij' => ?_⟩
    · have h := hother_wall hp i' d' false
      simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h; linarith
    · have h := hother_wall hp i' d' true
      simp only [sgn, ↓reduceIte, one_mul] at h; exact h.le
    · rcases lt_or_gt_of_ne hij' with hlt | hgt
      · by_cases heq : (⟨(i', j'), hlt⟩ : {r : Fin n × Fin n // r.1 < r.2}) = p
        · have hi' : i' = i := congr_arg (fun r => r.1.1) heq
          have hj' : j' = j := congr_arg (fun r => r.1.2) heq
          subst hi'; subst hj'; exact hmain
        · exact (hother_pair hp ⟨(i', j'), hlt⟩ heq).le
      · by_cases heq : (⟨(j', i'), hgt⟩ : {r : Fin n × Fin n // r.1 < r.2}) = p
        · have hj' : j' = i := congr_arg (fun r => r.1.1) heq
          have hi' : i' = j := congr_arg (fun r => r.1.2) heq
          subst hi'; subst hj'; rw [separationSq_symm]; exact hmain
        · rw [separationSq_symm]
          exact (hother_pair hp ⟨(j', i'), hgt⟩ heq).le
  have hadm1 : ∀ s ∈ Icc 0 τ, Admissible R ε (z.1 + s • z.2) := by
    intro s hs
    refine hseg_adm (Or.inl ⟨hs, rfl⟩) ?_
    have hid : w2 z.2 i j * (separationSq (z.1 + s • z.2) i j - ε ^ 2) =
        (rwDot z i j + s * w2 z.2 i j) ^ 2 - discPair ε z i j := by
      rw [separationSq_add_smul]; unfold discPair; ring
    have hle : rwDot z i j + s * w2 z.2 i j ≤ -Real.sqrt (discPair ε z i j) := by
      nlinarith [hs.2, hw_pos, hlin_τ]
    have hsq : discPair ε z i j ≤ (rwDot z i j + s * w2 z.2 i j) ^ 2 := by
      have h1 : Real.sqrt (discPair ε z i j) ≤ -(rwDot z i j + s * w2 z.2 i j) := by linarith
      have h2 := mul_self_le_mul_self hsqrt_pos.le h1
      rw [Real.mul_self_sqrt hdisc_pos.le] at h2
      nlinarith
    nlinarith
  have hsep_after : ∀ s : ℝ,
      separationSq (q + (s - τ) • w) i j =
        ε ^ 2 + 2 * (s - τ) * Real.sqrt (discPair ε z i j) + (s - τ) ^ 2 * w2 w i j := by
    intro s
    rw [separationSq_add_smul, hq_sep]
    have hrw : rwDot (q, w) i j = ⟪w, u⟫_ℝ := by
      rw [inner_pairNormal q w hij]
      unfold rwDot
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrw, hw_inner]
  have hw2_w_nn : 0 ≤ w2 w i j := by
    unfold w2; exact Finset.sum_nonneg fun d _ => sq_nonneg _
  have hadm2 : ∀ s ∈ Icc τ δ, Admissible R ε (q + (s - τ) • w) := by
    intro s hs
    refine hseg_adm (Or.inr ⟨hs, rfl⟩) ?_
    rw [hsep_after s]
    nlinarith [hs.1, hsqrt_pos, sq_nonneg (s - τ), hw2_w_nn]
  have hend_op : (q + (δ - τ) • w, w) ∈ OpSet R ε M := by
    refine ⟨⟨fun i' d' => abs_lt.mpr ⟨?_, ?_⟩, fun i' j' hij' => ?_⟩, hw_lt⟩
    · have h := hother_wall (Or.inr ⟨⟨hτ_lt.le, le_rfl⟩, rfl⟩) i' d' false
      simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at h; linarith
    · have h := hother_wall (Or.inr ⟨⟨hτ_lt.le, le_rfl⟩, rfl⟩) i' d' true
      simp only [sgn, ↓reduceIte, one_mul] at h; exact h
    · have hmain_strict : ε ^ 2 < separationSq (q + (δ - τ) • w) i j := by
        rw [hsep_after δ]
        nlinarith [hτ_lt, hsqrt_pos, sq_nonneg (δ - τ), hw2_w_nn]
      rcases lt_or_gt_of_ne hij' with hlt | hgt
      · by_cases heq : (⟨(i', j'), hlt⟩ : {r : Fin n × Fin n // r.1 < r.2}) = p
        · have hi' : i' = i := congr_arg (fun r => r.1.1) heq
          have hj' : j' = j := congr_arg (fun r => r.1.2) heq
          subst hi'; subst hj'; exact hmain_strict
        · exact hother_pair (Or.inr ⟨⟨hτ_lt.le, le_rfl⟩, rfl⟩) ⟨(i', j'), hlt⟩ heq
      · by_cases heq : (⟨(j', i'), hgt⟩ : {r : Fin n × Fin n // r.1 < r.2}) = p
        · have hj' : j' = i := congr_arg (fun r => r.1.1) heq
          have hi' : i' = j := congr_arg (fun r => r.1.2) heq
          subst hi'; subst hj'; rw [separationSq_symm]; exact hmain_strict
        · rw [separationSq_symm]
          exact hother_pair (Or.inr ⟨⟨hτ_lt.le, le_rfl⟩, rfl⟩) ⟨(j', i'), hgt⟩ heq
  exact ⟨hsafe.1, hτ_mem, hend_op, hcontact, hinner_neg, huniq, hadm1, hadm2, hq_sep⟩

-- Combined G0 and Gc properties and injectivity of PsiFun

private lemma G0_valid {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ)
    {z : Config n × Config n} (hz : z ∈ G0Set R ε M δ) :
    PsiFun R ε M δ z = (z.1 + δ • z.2, z.2) ∧
    PsiFun R ε M δ z ∈ OpSet R ε M ∧
    (∀ s ∈ Icc 0 δ, Admissible R ε (z.1 + s • z.2)) ∧
    ∀ s ∈ Ioc 0 δ, Reaches R ε s z.1 z.2 (gammaFun R ε M δ (s, z)) := by
  obtain ⟨hsafe, hstrict⟩ := strictAdm_of_G0 hε hM hδ hz
  have hΨeq := PsiFun_on_G0 hz
  have hadm : ∀ s ∈ Icc 0 δ, Admissible R ε (z.1 + s • z.2) :=
    fun s hs => strictAdm_imp_admissible (hstrict s hs)
  refine ⟨hΨeq, ?_, hadm, fun s hs => ?_⟩
  · rw [hΨeq]; exact ⟨hstrict δ ⟨hδ.le, le_rfl⟩, hsafe.1.2⟩
  · rw [gammaFun_on_G0 hz s]
    exact reaches_zero hs.1 (fun t ht => hadm t ⟨ht.1, ht.2.trans hs.2⟩)

private lemma Gc_valid {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    (hR : ∀ d, 2 * ε < R d) (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ)
    (c : Constraint n) : ∀ z ∈ GcSet R ε M δ c,
    z ∈ OpSet R ε M ∧
    PsiFun R ε M δ z ∈ OpSet R ε M ∧
    (∀ s ∈ Ioc 0 δ, Reaches R ε s z.1 z.2 (gammaFun R ε M δ (s, z))) ∧
    ∃ τ ∈ Ioo 0 δ, ∃ u : Config n,
      let q := z.1 + τ • z.2
      let w := z.2 - (2 * ⟪z.2, u⟫_ℝ / ‖u‖ ^ 2) • u
      PsiFun R ε M δ z = (q + (δ - τ) • w, w) ∧
      IsContactNormal R ε q u ∧
      ⟪z.2, u⟫_ℝ ≠ 0 ∧
      (∀ u', IsContactNormal R ε q u' → ∃ a : ℝ, u' = a • u) ∧
      (∀ s ∈ Icc 0 τ, Admissible R ε (z.1 + s • z.2)) ∧
      (∀ s ∈ Icc τ δ, Admissible R ε (q + (s - τ) • w)) ∧
      match c with
      | .inl (i, d, b) =>
        (if b then (1 : ℝ) else -1) * q (i, d) = R d - ε ∧
        ∀ p, u p = if p = (i, d) then 1 else 0
      | .inr p =>
        separationSq q p.1.1 p.1.2 = ε ^ 2 ∧ ⟪z.2, u⟫_ℝ < 0 ∧
        ∀ k, u k = if k.1 = p.1.1 then q (p.1.1, k.2) - q (p.1.2, k.2)
          else if k.1 = p.1.2 then q (p.1.2, k.2) - q (p.1.1, k.2) else 0 := by
  intro z hz
  have hΨeq := PsiFun_on_Gc hz
  rcases c with ⟨i, d, b⟩ | p
  · obtain ⟨hzOp, hτ, hendOp, hcont, hne, huniq, hadm1, hadm2, hwall⟩ :=
      GcSet_wall_props hR hε hM hδ i d b hz
    refine ⟨hzOp, hΨeq.symm ▸ hendOp, fun s hs => ?_,
      tauWall R ε i d b z, hτ, wallNormal i d, hΨeq, hcont, hne, huniq, hadm1, hadm2,
      hwall, fun _ => rfl⟩
    rw [gammaFun_on_Gc hz s]
    unfold gammaC
    change Reaches R ε s z.1 z.2
      (if s ≤ tauWall R ε i d b z then z.1 + s • z.2
       else (z.1 + tauWall R ε i d b z • z.2) +
         (s - tauWall R ε i d b z) • reflectVel z.2 (wallNormal i d))
    split_ifs with hle
    · exact reaches_zero hs.1 (fun t ht => hadm1 t ⟨ht.1, ht.2.trans hle⟩)
    · exact reaches_one ⟨hτ.1, lt_of_not_ge hle⟩ hcont hne huniq hadm1
        (fun t ht => hadm2 t ⟨ht.1, ht.2.trans hs.2⟩)
  · obtain ⟨hzOp, hτ, hendOp, hcont, hneg, huniq, hadm1, hadm2, hsep⟩ :=
      GcSet_pair_props hε hM hδ p hz
    refine ⟨hzOp, hΨeq.symm ▸ hendOp, fun s hs => ?_,
      tauPair ε z p.1.1 p.1.2, hτ, pairNormal (z.1 + tauPair ε z p.1.1 p.1.2 • z.2) p.1.1 p.1.2,
      hΨeq, hcont, hneg.ne, huniq, hadm1, hadm2, hsep, hneg, fun _ => rfl⟩
    rw [gammaFun_on_Gc hz s]
    unfold gammaC
    change Reaches R ε s z.1 z.2
      (if s ≤ tauPair ε z p.1.1 p.1.2 then z.1 + s • z.2
       else (z.1 + tauPair ε z p.1.1 p.1.2 • z.2) +
         (s - tauPair ε z p.1.1 p.1.2) •
           reflectVel z.2 (pairNormal (z.1 + tauPair ε z p.1.1 p.1.2 • z.2) p.1.1 p.1.2))
    split_ifs with hle
    · exact reaches_zero hs.1 (fun t ht => hadm1 t ⟨ht.1, ht.2.trans hle⟩)
    · exact reaches_one ⟨hτ.1, lt_of_not_ge hle⟩ hcont hneg.ne huniq hadm1
        (fun t ht => hadm2 t ⟨ht.1, ht.2.trans hs.2⟩)

private lemma injOn_PsiFun {n : ℕ} {R : Fin 2 → ℝ} {ε M δ : ℝ}
    (hR : ∀ d, 2 * ε < R d) (hε : 0 < ε) (hM : 0 < M) (hδ : 0 < δ) :
    InjOn (PsiFun (n := n) R ε M δ) (G0Set R ε M δ ∪ ⋃ c, GcSet R ε M δ c) := by
  intro z₁ hz₁ z₂ hz₂ hΨeq
  have hno_mix : ∀ {za zb : Config n × Config n} {c : Constraint n},
      za ∈ G0Set R ε M δ → zb ∈ GcSet R ε M δ c → PsiFun R ε M δ za = PsiFun R ε M δ zb → False := by
    intro za zb c hza hzb heq
    obtain ⟨hΨa, _, hadma, _⟩ := G0_valid hε hM hδ hza
    obtain ⟨_, _, _, τ, hτ, u, hΨb, hcont, hne, _, _, _, _⟩ := Gc_valid hR hε hM hδ c zb hzb
    have hpair : (za.1 + δ • za.2, za.2) =
        ((zb.1 + τ • zb.2) + (δ - τ) • reflectVel zb.2 u, reflectVel zb.2 u) := by
      rw [← hΨa, heq, hΨb]; rfl
    obtain ⟨hy, hw⟩ := Prod.mk.inj hpair
    have hu_ne0 : u ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hne; exact hne rfl
    have hwu_ne : ⟪za.2, u⟫_ℝ ≠ 0 := by
      rw [hw, inner_reflectVel zb.2 u hu_ne0]; exact neg_ne_zero.mpr hne
    set h₀ := min τ (δ - τ)
    have hh₀ : 0 < h₀ := lt_min hτ.1 (sub_pos.mpr hτ.2)
    refine no_interior_contact hh₀ hcont hwu_ne fun h hh => ?_
    have hpt : (zb.1 + τ • zb.2) + h • za.2 = za.1 + (τ + h) • za.2 := by
      have h1 : zb.1 + τ • zb.2 = (za.1 + δ • za.2) - (δ - τ) • za.2 := by
        rw [hy, ← hw, add_sub_cancel_right]
      rw [h1]
      ext p; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
    rw [hpt]
    exact hadma (τ + h) ⟨by linarith [hh.1, min_le_left τ (δ - τ)],
      by linarith [hh.2, min_le_right τ (δ - τ)]⟩
  rcases hz₁ with hz₁0 | hz₁c <;> rcases hz₂ with hz₂0 | hz₂c
  · obtain ⟨hΨ1, _, _, _⟩ := G0_valid hε hM hδ hz₁0
    obtain ⟨hΨ2, _, _, _⟩ := G0_valid hε hM hδ hz₂0
    have hpair : (z₁.1 + δ • z₁.2, z₁.2) = (z₂.1 + δ • z₂.2, z₂.2) := by
      rw [← hΨ1, hΨeq, hΨ2]
    obtain ⟨hx, hv⟩ := Prod.mk.inj hpair
    rw [hv] at hx
    exact Prod.ext (add_right_cancel hx) hv
  · obtain ⟨c₂, hz₂c'⟩ := mem_iUnion.mp hz₂c
    exact (hno_mix hz₁0 hz₂c' hΨeq).elim
  · obtain ⟨c₁, hz₁c'⟩ := mem_iUnion.mp hz₁c
    exact (hno_mix hz₂0 hz₁c' hΨeq.symm).elim
  · obtain ⟨c₁, hz₁c'⟩ := mem_iUnion.mp hz₁c
    obtain ⟨c₂, hz₂c'⟩ := mem_iUnion.mp hz₂c
    obtain ⟨_, _, _, τ₁, hτ₁, u₁, hΨ₁, hcont₁, hne₁, huniq₁, _, hadm₂₁, _⟩ :=
      Gc_valid hR hε hM hδ c₁ z₁ hz₁c'
    obtain ⟨_, _, _, τ₂, hτ₂, u₂, hΨ₂, hcont₂, hne₂, _, _, hadm₂₂, _⟩ :=
      Gc_valid hR hε hM hδ c₂ z₂ hz₂c'
    have hpair : ((z₁.1 + τ₁ • z₁.2) + (δ - τ₁) • reflectVel z₁.2 u₁, reflectVel z₁.2 u₁) =
        ((z₂.1 + τ₂ • z₂.2) + (δ - τ₂) • reflectVel z₂.2 u₂, reflectVel z₂.2 u₂) := by
      change PsiFun R ε M δ z₁ = ((z₁.1 + τ₁ • z₁.2) + (δ - τ₁) • reflectVel z₁.2 u₁, reflectVel z₁.2 u₁) at hΨ₁
      change PsiFun R ε M δ z₂ = ((z₂.1 + τ₂ • z₂.2) + (δ - τ₂) • reflectVel z₂.2 u₂, reflectVel z₂.2 u₂) at hΨ₂
      rw [← hΨ₁, hΨeq, hΨ₂]
    obtain ⟨hy, hw⟩ := Prod.mk.inj hpair
    have hu₁_ne0 : u₁ ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hne₁; exact hne₁ rfl
    have hu₂_ne0 : u₂ ≠ 0 := by intro h0; rw [h0, inner_zero_right] at hne₂; exact hne₂ rfl
    have hlt_absurd : ∀ {za zb : Config n × Config n} {τa τb : ℝ} {ua ub : Config n},
        τa ∈ Ioo 0 δ → τb ∈ Ioo 0 δ → τa < τb →
        IsContactNormal R ε (zb.1 + τb • zb.2) ub →
        ⟪zb.2, ub⟫_ℝ ≠ 0 → ub ≠ 0 →
        reflectVel za.2 ua = reflectVel zb.2 ub →
        (za.1 + τa • za.2) + (δ - τa) • reflectVel za.2 ua =
          (zb.1 + τb • zb.2) + (δ - τb) • reflectVel zb.2 ub →
        (∀ s ∈ Icc τa δ, Admissible R ε ((za.1 + τa • za.2) + (s - τa) • reflectVel za.2 ua)) →
        False := by
      intro za zb τa τb ua ub _ hτb hlt hcontb hneb hub_ne0 hweq hyeq hadma
      set w0 := reflectVel za.2 ua
      have hwu : ⟪w0, ub⟫_ℝ ≠ 0 := by
        rw [show w0 = reflectVel zb.2 ub from hweq, inner_reflectVel zb.2 ub hub_ne0]
        exact neg_ne_zero.mpr hneb
      set h₀ := min (τb - τa) (δ - τb)
      have hh₀ : 0 < h₀ := lt_min (sub_pos.mpr hlt) (sub_pos.mpr hτb.2)
      refine no_interior_contact hh₀ hcontb hwu fun h hh => ?_
      have hpt : (zb.1 + τb • zb.2) + h • w0 =
          (za.1 + τa • za.2) + ((τb + h) - τa) • w0 := by
        have h1 : zb.1 + τb • zb.2 =
            ((za.1 + τa • za.2) + (δ - τa) • w0) - (δ - τb) • w0 := by
          rw [hyeq, ← hweq, add_sub_cancel_right]
        rw [h1]
        ext p; simp [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; ring
      rw [hpt]
      exact hadma (τb + h) ⟨by linarith [hh.1, min_le_left (τb - τa) (δ - τb)],
        by linarith [hh.2, min_le_right (τb - τa) (δ - τb)]⟩
    have hτ_eq : τ₁ = τ₂ := by
      rcases lt_trichotomy τ₁ τ₂ with hlt | heq | hgt
      · exact (hlt_absurd hτ₁ hτ₂ hlt hcont₂ hne₂ hu₂_ne0 hw hy hadm₂₁).elim
      · exact heq
      · exact (hlt_absurd hτ₂ hτ₁ hgt hcont₁ hne₁ hu₁_ne0 hw.symm hy.symm hadm₂₂).elim
    subst hτ_eq
    have hq_eq : z₁.1 + τ₁ • z₁.2 = z₂.1 + τ₁ • z₂.2 := by
      rw [← hw] at hy; exact add_right_cancel hy
    rw [← hq_eq] at hcont₂
    obtain ⟨a, ha⟩ := huniq₁ u₂ hcont₂
    have ha_ne0 : a ≠ 0 := by
      intro h0; rw [h0, zero_smul] at ha; exact hu₂_ne0 ha
    have hv_eq : z₁.2 = z₂.2 := by
      calc z₁.2 = reflectVel (reflectVel z₁.2 u₁) u₁ := (reflectVel_invol z₁.2 u₁ hu₁_ne0).symm
        _ = reflectVel (reflectVel z₂.2 u₂) u₁ := by rw [hw]
        _ = reflectVel (reflectVel z₂.2 u₂) (a • u₁) := (reflectVel_smul _ u₁ ha_ne0).symm
        _ = reflectVel (reflectVel z₂.2 u₂) u₂ := by rw [← ha]
        _ = z₂.2 := reflectVel_invol z₂.2 u₂ hu₂_ne0
    rw [hv_eq] at hq_eq
    exact Prod.ext (add_right_cancel hq_eq) hv_eq

-- Measure-zero lemmas for null boundary sets

private lemma volume_linear_eq_zero {n : ℕ} (L : Config n →ₗ[ℝ] ℝ)
    (hL : ∃ v₀ : Config n, L v₀ ≠ 0) (c : ℝ) :
    volume {x : Config n | L x = c} = 0 := by
  obtain ⟨v₀, hv₀⟩ := hL
  have hker_ne : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have : v₀ ∈ LinearMap.ker L := by rw [htop]; trivial
    exact hv₀ this
  have hker_zero : volume (LinearMap.ker L : Set (Config n)) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne
  set x₀ : Config n := (c / L v₀) • v₀
  have hx₀ : L x₀ = c := by
    simp only [x₀, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀]
  have hpre : {x : Config n | L x = c} =
      (fun x => x + (-x₀)) ⁻¹' (LinearMap.ker L : Set (Config n)) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      map_add, map_neg, hx₀]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hpre, measure_preimage_add_right volume (-x₀) _, hker_zero]

private lemma volume_prod_zero_of_slices {n : ℕ} {S : Set (Config n × Config n)}
    (hS : MeasurableSet S)
    (hslice : ∀ v : Config n, volume ((fun x : Config n => (x, v)) ⁻¹' S) = 0) :
    volume S = 0 := by
  change (volume.prod volume) S = 0
  rw [Measure.prod_apply_symm hS]
  simp [hslice]

private lemma volume_badWall_zero {n : ℕ} (R : Fin 2 → ℝ) (ε δ : ℝ)
    (i : Fin n) (d : Fin 2) (b : Bool) :
    volume {z : Config n × Config n | sgn b * (z.1 (i, d) + δ * z.2 (i, d)) = R d - ε} = 0 := by
  have hm : MeasurableSet {z : Config n × Config n |
      sgn b * (z.1 (i, d) + δ * z.2 (i, d)) = R d - ε} := by
    have hf : Measurable (fun z : Config n × Config n =>
        sgn b * (z.1 (i, d) + δ * z.2 (i, d))) :=
      measurable_const.mul
        (((EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_fst).add
          (measurable_const.mul ((EuclideanSpace.proj (i, d)).continuous.measurable.comp measurable_snd)))
    exact (MeasurableSet.singleton (R d - ε)).preimage hf
  refine volume_prod_zero_of_slices hm fun v => ?_
  let L : Config n →ₗ[ℝ] ℝ :=
    { toFun := fun x => x (i, d)
      map_add' := fun x y => by simp [PiLp.add_apply]
      map_smul' := fun c x => by simp [PiLp.smul_apply] }
  have hL : ∃ v₀ : Config n, L v₀ ≠ 0 :=
    ⟨wallNormal i d, by change (wallNormal i d) (i, d) ≠ 0; simp [wallNormal]⟩
  have hset : (fun x : Config n => (x, v)) ⁻¹'
      {z : Config n × Config n | sgn b * (z.1 (i, d) + δ * z.2 (i, d)) = R d - ε} =
      {x : Config n | L x = sgn b * (R d - ε) - δ * v (i, d)} := by
    ext x
    change sgn b * (x (i, d) + δ * v (i, d)) = R d - ε ↔
      x (i, d) = sgn b * (R d - ε) - δ * v (i, d)
    cases b <;> simp only [sgn, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul] <;>
      constructor <;> intro h <;> linarith
  rw [hset]
  exact volume_linear_eq_zero L hL _

private lemma volume_badPairTang_zero {n : ℕ} (ε : ℝ) {i j : Fin n} (hij : i ≠ j) :
    volume {z : Config n × Config n | discPair ε z i j = 0 ∧ 0 < w2 z.2 i j} = 0 := by
  have hm : MeasurableSet {z : Config n × Config n | discPair ε z i j = 0 ∧ 0 < w2 z.2 i j} :=
    ((MeasurableSet.singleton (0 : ℝ)).preimage (continuous_discPair ε i j).measurable).inter
      (measurableSet_lt measurable_const ((continuous_w2 i j).measurable.comp measurable_snd))
  refine volume_prod_zero_of_slices hm fun v => ?_
  by_cases hw : 0 < w2 v i j
  · set wx := v (i, 0) - v (j, 0)
    set wy := v (i, 1) - v (j, 1)
    let L : Config n →ₗ[ℝ] ℝ :=
      { toFun := fun x => wy * (x (i, 0) - x (j, 0)) - wx * (x (i, 1) - x (j, 1))
        map_add' := fun x y => by simp only [PiLp.add_apply]; ring
        map_smul' := fun c x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL : ∃ v₀ : Config n, L v₀ ≠ 0 := by
      by_cases hwy : wy ≠ 0
      · refine ⟨wallNormal i 0, ?_⟩
        change wy * ((wallNormal i 0) (i, 0) - (wallNormal i 0) (j, 0)) -
          wx * ((wallNormal i 0) (i, 1) - (wallNormal i 0) (j, 1)) ≠ 0
        have h1 : (wallNormal i 0) (i, 0) = 1 := by simp [wallNormal]
        have h2 : (wallNormal i 0) (j, 0) = 0 := by simp [wallNormal, hij.symm]
        have h3 : (wallNormal i 0) (i, 1) = 0 := by simp [wallNormal]
        have h4 : (wallNormal i 0) (j, 1) = 0 := by simp [wallNormal]
        rw [h1, h2, h3, h4]; simpa using hwy
      · have hwy0 : wy = 0 := not_ne_iff.mp hwy
        have hwx : wx ≠ 0 := by
          intro h0
          simp only [w2, Fin.sum_univ_two] at hw
          change wx ^ 2 + wy ^ 2 > 0 at hw
          rw [h0, hwy0] at hw; norm_num at hw
        refine ⟨wallNormal i 1, ?_⟩
        change wy * ((wallNormal i 1) (i, 0) - (wallNormal i 1) (j, 0)) -
          wx * ((wallNormal i 1) (i, 1) - (wallNormal i 1) (j, 1)) ≠ 0
        have h1 : (wallNormal i 1) (i, 0) = 0 := by simp [wallNormal]
        have h2 : (wallNormal i 1) (j, 0) = 0 := by simp [wallNormal]
        have h3 : (wallNormal i 1) (i, 1) = 1 := by simp [wallNormal]
        have h4 : (wallNormal i 1) (j, 1) = 0 := by simp [wallNormal, hij.symm]
        rw [h1, h2, h3, h4]; simpa using neg_ne_zero.mpr hwx
    set r := ε * Real.sqrt (w2 v i j)
    have hsub : (fun x : Config n => (x, v)) ⁻¹'
        {z : Config n × Config n | discPair ε z i j = 0 ∧ 0 < w2 z.2 i j} ⊆
        {x : Config n | L x = r} ∪ {x : Config n | L x = -r} := by
      intro x hx
      have hd0 : discPair ε (x, v) i j = 0 := hx.1
      have hlag : (L x) ^ 2 = ε ^ 2 * w2 v i j := by
        have hid : discPair ε (x, v) i j = ε ^ 2 * w2 v i j - (L x) ^ 2 := by
          simp only [discPair, rwDot, w2, separationSq, Fin.sum_univ_two, L,
            LinearMap.coe_mk, AddHom.coe_mk, wx, wy]
          ring
        linarith
      have hr2 : r ^ 2 = ε ^ 2 * w2 v i j := by
        dsimp only [r]; rw [mul_pow, Real.sq_sqrt hw.le]
      have hsq : (L x) ^ 2 = r ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · exact Or.inl h1
      · exact Or.inr h2
    exact measure_mono_null hsub (measure_union_null
      (volume_linear_eq_zero L hL r) (volume_linear_eq_zero L hL (-r)))
  · have hemp : (fun x : Config n => (x, v)) ⁻¹'
        {z : Config n × Config n | discPair ε z i j = 0 ∧ 0 < w2 z.2 i j} = ∅ := by
      ext x; simp [hw]
    rw [hemp, measure_empty]

private noncomputable def splitCoordEquiv {n : ℕ} (p₀ : Fin n × Fin 2) :
    Config n ≃L[ℝ] (ℝ × ({p : Fin n × Fin 2 // p ≠ p₀} → ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x p₀, fun p => x p.1)
      invFun := fun ⟨t, r⟩ => WithLp.toLp 2 (fun p => if h : p = p₀ then t else r ⟨p, h⟩)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp
      left_inv := fun x => by
        ext p; by_cases h : p = p₀ <;> simp [h]
      right_inv := fun ⟨t, r⟩ => by
        ext
        · simp
        · rename_i p; simp [p.2] }

private lemma volume_sepSq_eq_zero {n : ℕ} (ε : ℝ) {i j : Fin n} (hij : i ≠ j) :
    volume {x : Config n | separationSq x i j = ε ^ 2} = 0 := by
  set S : Set (Config n) := {x | separationSq x i j = ε ^ 2}
  have hS : MeasurableSet S :=
    (MeasurableSet.singleton (ε ^ 2)).preimage (continuous_separationSq i j).measurable
  let L := splitCoordEquiv (n := n) (i, 0)
  have : BorelSpace (ℝ × ({p : Fin n × Fin 2 // p ≠ (i, 0)} → ℝ)) := Prod.borelSpace
  have : (volume : Measure (ℝ × ({p : Fin n × Fin 2 // p ≠ (i, 0)} → ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hhaar : (volume.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map volume
  have hsmul := Measure.isAddLeftInvariant_eq_smul (volume.map L)
    (volume : Measure (ℝ × ({p : Fin n × Fin 2 // p ≠ (i, 0)} → ℝ)))
  set c : ℝ≥0 := Measure.addHaarScalarFactor (volume.map L) volume
  have hLS_meas : MeasurableSet (L '' S) :=
    L.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hS
  have hvol_eq : volume S = (c : ℝ≥0∞) * volume (L '' S) := by
    have h1 : (volume.map L) (L '' S) = volume S := by
      rw [Measure.map_apply L.continuous.measurable hLS_meas, Set.preimage_image_eq S L.injective]
    calc volume S = (volume.map L) (L '' S) := h1.symm
      _ = (c • (volume : Measure (ℝ × ({p : Fin n × Fin 2 // p ≠ (i, 0)} → ℝ)))) (L '' S) := by
          rw [hsmul]
      _ = (c : ℝ≥0∞) * volume (L '' S) := rfl
  rw [hvol_eq]
  have hLS_zero : volume (L '' S) = 0 := by
    change (volume.prod volume) (L '' S) = 0
    rw [Measure.prod_apply_symm hLS_meas]
    have hslice : ∀ r : {p : Fin n × Fin 2 // p ≠ (i, 0)} → ℝ,
        volume ((fun t : ℝ => (t, r)) ⁻¹' (L '' S)) = 0 := by
      intro r
      have hne_j0 : (j, (0 : Fin 2)) ≠ (i, 0) := fun h => hij (Prod.mk.inj h).1.symm
      have hne_i1 : (i, (1 : Fin 2)) ≠ (i, 0) := fun h =>
        absurd (Prod.mk.inj h).2 (by decide)
      have hne_j1 : (j, (1 : Fin 2)) ≠ (i, 0) := fun h =>
        absurd (Prod.mk.inj h).2 (by decide)
      set a := r ⟨(j, 0), hne_j0⟩
      set b := r ⟨(i, 1), hne_i1⟩ - r ⟨(j, 1), hne_j1⟩
      set rad := Real.sqrt (ε ^ 2 - b ^ 2)
      have hsub : (fun t : ℝ => (t, r)) ⁻¹' (L '' S) ⊆ ({a + rad, a - rad} : Set ℝ) := by
        intro t ht
        have hmem : L.symm (t, r) ∈ S := by
          rcases ht with ⟨x, hx, hLx⟩
          have hEq : x = L.symm (t, r) := by
            have := congr_arg L.symm hLx
            rwa [L.symm_apply_apply] at this
          rw [← hEq]; exact hx
        have hsep : (t - a) ^ 2 + b ^ 2 = ε ^ 2 := by
          have h0 : L.symm (t, r) (i, 0) = t := by simp [L, splitCoordEquiv]
          have h1 : L.symm (t, r) (j, 0) = a := by simp [L, splitCoordEquiv, hne_j0, a]
          have h2 : L.symm (t, r) (i, 1) = r ⟨(i, 1), hne_i1⟩ := by
            simp [L, splitCoordEquiv, hne_i1]
          have h3 : L.symm (t, r) (j, 1) = r ⟨(j, 1), hne_j1⟩ := by
            simp [L, splitCoordEquiv, hne_j1]
          have hsep' : separationSq (L.symm (t, r)) i j = ε ^ 2 := hmem
          simp only [separationSq, Fin.sum_univ_two, h0, h1, h2, h3] at hsep'
          exact hsep'
        have hnn : 0 ≤ ε ^ 2 - b ^ 2 := by nlinarith [sq_nonneg (t - a)]
        have hsq : (t - a) ^ 2 = rad ^ 2 := by
          dsimp only [rad]; rw [Real.sq_sqrt hnn]; linarith
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      exact measure_mono_null hsub ((Set.toFinite _).countable.measure_zero volume)
    simp [hslice]
  rw [hLS_zero, mul_zero]

private lemma volume_badPairEnd_zero {n : ℕ} (ε δ : ℝ) {i j : Fin n} (hij : i ≠ j) :
    volume {z : Config n × Config n | separationSq (z.1 + δ • z.2) i j = ε ^ 2} = 0 := by
  have hm : MeasurableSet {z : Config n × Config n | separationSq (z.1 + δ • z.2) i j = ε ^ 2} :=
    (MeasurableSet.singleton (ε ^ 2)).preimage
      ((continuous_separationSq i j).measurable.comp
        (measurable_fst.add (measurable_snd.const_smul δ)))
  refine volume_prod_zero_of_slices hm fun v => ?_
  have hpre : (fun x : Config n => (x, v)) ⁻¹'
      {z : Config n × Config n | separationSq (z.1 + δ • z.2) i j = ε ^ 2} =
      (fun x : Config n => x + δ • v) ⁻¹' {y : Config n | separationSq y i j = ε ^ 2} := rfl
  rw [hpre, measure_preimage_add_right volume (δ • v) _]
  exact volume_sepSq_eq_zero ε hij

private lemma volume_outside_TwoNear_zero (n : ℕ) (R : Fin 2 → ℝ) (ε M δ : ℝ) :
    volume ((OpSet (n := n) R ε M \ (G0Set R ε M δ ∪ ⋃ c, GcSet R ε M δ c)) \
      (TwoNearSet R ε M δ ×ˢ univ)) = 0 := by
  let BadWall : Fin n × Fin 2 × Bool → Set (Config n × Config n) :=
    fun ⟨i, d, b⟩ => {z | sgn b * (z.1 (i, d) + δ * z.2 (i, d)) = R d - ε}
  let BadPairTang : {p : Fin n × Fin n // p.1 < p.2} → Set (Config n × Config n) :=
    fun p => {z | discPair ε z p.1.1 p.1.2 = 0 ∧ 0 < w2 z.2 p.1.1 p.1.2}
  let BadPairEnd : {p : Fin n × Fin n // p.1 < p.2} → Set (Config n × Config n) :=
    fun p => {z | separationSq (z.1 + δ • z.2) p.1.1 p.1.2 = ε ^ 2}
  have hsub : (OpSet R ε M \ (G0Set R ε M δ ∪ ⋃ c, GcSet R ε M δ c)) \
      (TwoNearSet R ε M δ ×ˢ univ) ⊆
      (⋃ w : Fin n × Fin 2 × Bool, BadWall w) ∪
      ((⋃ p : {p : Fin n × Fin n // p.1 < p.2}, BadPairTang p) ∪
        ⋃ p : {p : Fin n × Fin n // p.1 < p.2}, BadPairEnd p) := by
    intro z ⟨⟨hzOp, hznG⟩, hznT⟩
    have hsafe : z ∈ SafeSet R ε M δ := ⟨hzOp, hznT⟩
    have hzn0 : z ∉ G0Set R ε M δ := fun h => hznG (Or.inl h)
    have hznFar : z ∉ G0FarSet R ε M δ := fun h => hzn0 (Or.inl h)
    have hexNear : ∃ c : Constraint n, z.1 ∈ nearSet R ε M δ c := by
      by_contra hall
      exact hznFar ⟨hsafe, fun h => by
        obtain ⟨c, hc, _⟩ := mem_iUnion.mp h; exact hall ⟨c, hc⟩⟩
    obtain ⟨c, hnear⟩ := hexNear
    have hzn0c : z ∉ G0NearSet R ε M δ c := fun h =>
      hzn0 (Or.inr (mem_iUnion.mpr ⟨c, h⟩))
    have hznc : z ∉ GcSet R ε M δ c := fun h =>
      hznG (Or.inr (mem_iUnion.mpr ⟨c, h⟩))
    rcases c with ⟨i, d, b⟩ | p
    · refine Or.inl (mem_iUnion.mpr ⟨(i, d, b), ?_⟩)
      have h1 : ¬ sgn b * (z.1 (i, d) + δ * z.2 (i, d)) < R d - ε :=
        fun h => hzn0c ⟨hsafe, hnear, h⟩
      have h2 : ¬ R d - ε < sgn b * (z.1 (i, d) + δ * z.2 (i, d)) :=
        fun h => hznc ⟨hsafe, hnear, h⟩
      exact le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    · set i := p.1.1
      set j := p.1.2
      have hrw_neg : rwDot z i j < 0 := by
        by_contra h; exact hzn0c ⟨hsafe, hnear, Or.inl (not_lt.mp h)⟩
      have hdisc_nn : 0 ≤ discPair ε z i j := by
        by_contra h; exact hzn0c ⟨hsafe, hnear, Or.inr (Or.inl (not_le.mp h))⟩
      have hw_nn : 0 ≤ w2 z.2 i j := by
        unfold w2; exact Finset.sum_nonneg fun d _ => sq_nonneg _
      have hw_pos : 0 < w2 z.2 i j := by
        by_contra h
        have hw0 : w2 z.2 i j = 0 := le_antisymm (not_lt.mp h) hw_nn
        have h0 : z.2 (i, 0) - z.2 (j, 0) = 0 := by
          simp only [w2, Fin.sum_univ_two] at hw0
          nlinarith [sq_nonneg (z.2 (i, 0) - z.2 (j, 0)), sq_nonneg (z.2 (i, 1) - z.2 (j, 1))]
        have h1 : z.2 (i, 1) - z.2 (j, 1) = 0 := by
          simp only [w2, Fin.sum_univ_two] at hw0
          nlinarith [sq_nonneg (z.2 (i, 0) - z.2 (j, 0)), sq_nonneg (z.2 (i, 1) - z.2 (j, 1))]
        simp only [rwDot, Fin.sum_univ_two, h0, h1, mul_zero, add_zero] at hrw_neg
        linarith
      rcases eq_or_lt_of_le hdisc_nn with hdisc0 | hdisc_pos
      · exact Or.inr (Or.inl (mem_iUnion.mpr ⟨p, hdisc0.symm, hw_pos⟩))
      · refine Or.inr (Or.inr (mem_iUnion.mpr ⟨p, ?_⟩))
        have h1 : ¬ tauPair ε z i j < δ := fun h => hznc ⟨hsafe, hnear, hrw_neg, hdisc_pos, h⟩
        have h2 : ¬ δ < tauPair ε z i j := fun h =>
          hzn0c ⟨hsafe, hnear, Or.inr (Or.inr ⟨hrw_neg, hdisc_pos, h⟩)⟩
        have htau_eq : tauPair ε z i j = δ := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        have hlin : rwDot z i j + δ * w2 z.2 i j = -Real.sqrt (discPair ε z i j) := by
          rw [← htau_eq]; unfold tauPair
          rw [div_mul_cancel₀ _ hw_pos.ne']; ring
        have hid : w2 z.2 i j * (separationSq (z.1 + δ • z.2) i j - ε ^ 2) =
            (rwDot z i j + δ * w2 z.2 i j) ^ 2 - discPair ε z i j := by
          rw [separationSq_add_smul]; unfold discPair; ring
        rw [hlin, neg_sq, Real.sq_sqrt hdisc_pos.le, sub_self] at hid
        change separationSq (z.1 + δ • z.2) i j = ε ^ 2
        nlinarith
  refine measure_mono_null hsub (measure_union_null ?_ (measure_union_null ?_ ?_))
  · exact measure_iUnion_null fun ⟨i, d, b⟩ => volume_badWall_zero R ε δ i d b
  · exact measure_iUnion_null fun p => volume_badPairTang_zero ε p.2.ne
  · exact measure_iUnion_null fun p => volume_badPairEnd_zero ε δ p.2.ne

-- Main theorem proving StepSplit.H3

private theorem H3_proof : StepSplit.H3 := by
  intro n R ε M δ _ hR hε hM hδ
  refine ⟨G0Set R ε M δ, GcSet R ε M δ, PsiFun R ε M δ, gammaFun R ε M δ,
    measurableSet_G0Set n R ε M δ,
    measurableSet_GcSet R ε M δ,
    measurable_PsiFun n R ε M δ,
    measurable_gammaFun n R ε M δ,
    disjoint_G0Set_GcSet R ε M δ,
    disjoint_GcSet R ε M δ,
    injOn_PsiFun hR hε hM hδ,
    fun z hz => G0_valid hε hM hδ hz,
    fun c z hz => Gc_valid hR hε hM hδ c z hz,
    volume_outside_TwoNear_zero n R ε M δ⟩

end StepFlow

theorem StepFlow.solution : StepSplit.H3 :=
  StepFlow.H3_proof

end
section

open OMA.S_mo_463063
open Set MeasureTheory

namespace NullBoundary

private noncomputable def coordEquiv {n d : ℕ} (eFin : Fin n × Fin 2 ≃ Fin (d + 1)) :
    Config n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm fun j => x (eFin.symm j)
  invFun y := (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p => y (eFin p)
  left_inv x := by ext p; simp
  right_inv y := by ext j; simp
  map_add' x y := by ext j; rfl
  map_smul' c x := by ext j; rfl
  norm_map' x := by
    simp only [EuclideanSpace.norm_eq]; congr 1
    exact Fintype.sum_equiv eFin.symm _ _ fun j => rfl

private lemma volume_coord_eq_const_zero {n : ℕ} (p : Fin n × Fin 2) (c : ℝ) :
    volume {x : Config n | x p = c} = 0 := by
  have hcard_pos : 0 < Fintype.card (Fin n × Fin 2) := Fintype.card_pos_iff.mpr ⟨p⟩
  set d : ℕ := Fintype.card (Fin n × Fin 2) - 1
  have hcard : Fintype.card (Fin n × Fin 2) = d + 1 := by omega
  let eFin : Fin n × Fin 2 ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcard
  let eIso : Config n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := coordEquiv eFin
  let e1 : Config n ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) := eIso.toHomeomorph.toMeasurableEquiv
  let e2 : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  let e3 : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (eFin p)
  let e : Config n ≃ᵐ ℝ × (Fin d → ℝ) := e1.trans (e2.trans e3)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (eFin p)).comp
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).comp
        eIso.measurePreserving)
  have hpre : {x : Config n | x p = c} = e ⁻¹' ({c} ×ˢ univ) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff, mem_univ, and_true]
    change x p = c ↔ x (eFin.symm (eFin p)) = c
    rw [eFin.symm_apply_apply]
  rw [hpre, hmp.measure_preimage
    ((MeasurableSet.singleton c).prod MeasurableSet.univ).nullMeasurableSet]
  change (volume.prod volume) ({c} ×ˢ univ) = 0
  rw [Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma volume_separationSq_eq_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) (ε : ℝ) :
    volume {x : Config n | separationSq x i j = ε ^ 2} = 0 := by
  set p : Fin n × Fin 2 := (i, 0)
  have hcard_pos : 0 < Fintype.card (Fin n × Fin 2) := Fintype.card_pos_iff.mpr ⟨p⟩
  set d : ℕ := Fintype.card (Fin n × Fin 2) - 1
  have hcard : Fintype.card (Fin n × Fin 2) = d + 1 := by omega
  let eFin : Fin n × Fin 2 ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcard
  let eIso : Config n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := coordEquiv eFin
  let e1 : Config n ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) := eIso.toHomeomorph.toMeasurableEquiv
  let e2 : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm
  let e3 : (Fin (d + 1) → ℝ) ≃ᵐ ℝ × (Fin d → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (eFin p)
  let e : Config n ≃ᵐ ℝ × (Fin d → ℝ) := e1.trans (e2.trans e3)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (eFin p)).comp
      ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).comp
        eIso.measurePreserving)
  set S : Set (ℝ × (Fin d → ℝ)) := e.symm ⁻¹' {x : Config n | separationSq x i j = ε ^ 2}
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun x : Config n => separationSq x i j) := by
      unfold separationSq
      exact continuous_finsetSum _ fun k _ =>
        ((EuclideanSpace.proj (i, k)).continuous.sub
          (EuclideanSpace.proj (j, k)).continuous).pow 2
    exact (isClosed_eq hcont continuous_const).measurableSet.preimage e.symm.measurable
  have hpre : {x : Config n | separationSq x i j = ε ^ 2} = e ⁻¹' S := by ext x; simp [S]
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
  change (volume.prod volume) S = 0
  rw [Measure.prod_apply_symm hS_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mpr ?_
  refine ae_of_all _ fun y => ?_
  have hj0_ne : eFin (j, 0) ≠ eFin p := fun h => hij (Prod.mk.inj (eFin.injective h)).1.symm
  have hi1_ne : eFin (i, 1) ≠ eFin p := fun h => absurd (Prod.mk.inj (eFin.injective h)).2 (by decide)
  have hj1_ne : eFin (j, 1) ≠ eFin p := fun h => hij (Prod.mk.inj (eFin.injective h)).1.symm
  have hcoord : ∀ (t : ℝ) (q : Fin n × Fin 2),
      e.symm (t, y) q = (eFin p).insertNth (α := fun _ => ℝ) t y (eFin q) := by
    intro t q
    rfl
  obtain ⟨k_j0, hk_j0⟩ := Fin.exists_succAbove_eq hj0_ne
  obtain ⟨k_i1, hk_i1⟩ := Fin.exists_succAbove_eq hi1_ne
  obtain ⟨k_j1, hk_j1⟩ := Fin.exists_succAbove_eq hj1_ne
  set a : ℝ := y k_j0
  set b : ℝ := y k_i1 - y k_j1
  have hsub : (fun t : ℝ => (t, y)) ⁻¹' S ⊆
      {a + Real.sqrt (ε ^ 2 - b ^ 2)} ∪ {a - Real.sqrt (ε ^ 2 - b ^ 2)} := by
    intro t ht
    have hsep : separationSq (e.symm (t, y)) i j = ε ^ 2 := ht
    have hci0 : e.symm (t, y) (i, 0) = t := by
      rw [hcoord]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) (eFin p) t y
    have hcj0 : e.symm (t, y) (j, 0) = y k_j0 := by
      rw [hcoord, ← hk_j0]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (eFin p) t y k_j0
    have hci1 : e.symm (t, y) (i, 1) = y k_i1 := by
      rw [hcoord, ← hk_i1]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (eFin p) t y k_i1
    have hcj1 : e.symm (t, y) (j, 1) = y k_j1 := by
      rw [hcoord, ← hk_j1]; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (eFin p) t y k_j1
    simp only [separationSq, Fin.sum_univ_two, hci0, hcj0, hci1, hcj1] at hsep
    have hsq : (t - a) ^ 2 = ε ^ 2 - b ^ 2 := by dsimp only [a, b]; linarith
    have habs : |t - a| = Real.sqrt (ε ^ 2 - b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs, hsq]
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | h1
    · left; exact mem_singleton_iff.mpr (by linarith)
    · right; exact mem_singleton_iff.mpr (by linarith)
  exact measure_mono_null hsub (measure_union_null Real.volume_singleton Real.volume_singleton)

end NullBoundary

theorem NullBoundary.solution : ThinBoundary := by
  intro n R ε
  have hsub : {x : Config n | Admissible R ε x ∧
      ¬ ((∀ i d, |x (i, d)| < R d - ε) ∧
        ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j)} ⊆
      (⋃ p : Fin n × Fin 2, {x : Config n | x p = R p.2 - ε} ∪ {x : Config n | x p = -(R p.2 - ε)}) ∪
      ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {x : Config n | separationSq x p.1.1 p.1.2 = ε ^ 2} := by
    intro x ⟨⟨h1, h2⟩, hns⟩
    by_cases hw : ∀ i d, |x (i, d)| < R d - ε
    · right
      have hnp : ¬ ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j := fun hp => hns ⟨hw, hp⟩
      push Not at hnp
      rcases hnp with ⟨i, j, hij, hle⟩
      rw [mem_iUnion]
      exact ⟨⟨(i, j), hij⟩, le_antisymm hle (h2 i j hij)⟩
    · left
      push Not at hw
      rcases hw with ⟨i, d, hge⟩
      have heq : |x (i, d)| = R d - ε := le_antisymm (h1 i d) hge
      rw [mem_iUnion]
      refine ⟨(i, d), ?_⟩
      rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
      · exact Or.inl hpos
      · exact Or.inr hneg
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · refine measure_iUnion_null fun p => measure_union_null ?_ ?_
    · exact NullBoundary.volume_coord_eq_const_zero p (R p.2 - ε)
    · exact NullBoundary.volume_coord_eq_const_zero p (-(R p.2 - ε))
  · exact measure_iUnion_null fun p =>
      NullBoundary.volume_separationSq_eq_zero p.2 ε

end
section

namespace RadialSplit

open OMA.S_mo_463063
open Set MeasureTheory
open scoped InnerProductSpace ENNReal

/-- Hypothesis 1: Radial Fubini null-set principle from Lebesgue measure to sphere Hausdorff measure. -/
def H1 : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 0 < n → 0 < ρ →
    ∀ (E : Set (Config n)), MeasurableSet E →
      volume E = 0 →
      ∀ᵐ v ∂((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict (Metric.sphere (0 : Config n) ρ)),
        ∀ᵐ lam ∂(volume.restrict (Set.Ioo (1 : ℝ) 2)), lam • v ∉ E

/-- Hypothesis 2: Lebesgue-a.e. global existence of a jointly measurable billiard flow on bounded phase space. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Fin 2 → ℝ) (ε T M : ℝ),
    0 < n → (∀ d, 2 * ε < R d) → 0 < ε → 0 < T → 0 < M →
    ∃ (G : Set (Config n × Config n)) (Φ : ℝ × (Config n × Config n) → Config n),
      MeasurableSet G ∧ Measurable Φ ∧
      (∀ z ∈ G, ∀ t ∈ Set.Ioc 0 T, Reaches R ε t z.1 z.2 (Φ (t, z))) ∧
      volume ({z : Config n × Config n | Admissible R ε z.1 ∧ ‖z.2‖ < M} \ G) = 0

section Helpers

private lemma reaches_scale_vel {n : ℕ} {R : Fin 2 → ℝ} {ε T lam : ℝ} (hlam : 0 < lam)
    {x v y : Config n} (h : Reaches R ε (T / lam) x (lam • v) y) :
    Reaches R ε T x v y := by
  rcases h with ⟨m, t, q, w, hmono, ht0, htT, hq0, hqy, hw0, hseg, hcol⟩
  refine ⟨m, fun k => lam * t k, q, fun k => lam⁻¹ • w k,
    ?_, ?_, ?_, hq0, hqy, ?_, ?_, ?_⟩
  · intro a b hab; exact mul_lt_mul_of_pos_left (hmono hab) hlam
  · simp [ht0]
  · dsimp only; rw [htT]; exact mul_div_cancel₀ T hlam.ne'
  · simp [hw0, inv_smul_smul₀ hlam.ne']
  · intro k
    obtain ⟨hstep, hadm⟩ := hseg k
    refine ⟨?_, ?_⟩
    · dsimp only
      rw [hstep, smul_smul]
      congr 2; field_simp [hlam.ne']
    · intro s hs
      dsimp only
      have hs' : s / lam ∈ Icc (t k.castSucc) (t k.succ) := by
        constructor
        · rw [le_div_iff₀ hlam]; linarith [hs.1]
        · rw [div_le_iff₀ hlam]; linarith [hs.2]
      have hpt : q k.castSucc + (s - lam * t k.castSucc) • (lam⁻¹ • w k) =
          q k.castSucc + (s / lam - t k.castSucc) • w k := by
        rw [smul_smul]; congr 2; field_simp [hlam.ne']
      rw [hpt]; exact hadm (s / lam) hs'
  · intro k
    obtain ⟨u, hu, hne, huniq, hrefl⟩ := hcol k
    refine ⟨u, hu, ?_, huniq, ?_⟩
    · dsimp only
      rw [inner_smul_left]; simp only [conj_trivial]
      exact mul_ne_zero (inv_ne_zero hlam.ne') hne
    · dsimp only
      rw [hrefl, smul_sub, inner_smul_left, smul_smul]
      simp only [conj_trivial]
      congr 1; congr 1; ring

private lemma no_interior_contact' {n : ℕ} {R : Fin 2 → ℝ} {ε : ℝ}
    {x w u : Config n} {δ : ℝ} (hδ : 0 < δ)
    (hu : IsContactNormal R ε x u) (hne : ⟪w, u⟫_ℝ ≠ 0)
    (hadm : ∀ h ∈ Icc (-δ) δ, Admissible R ε (x + h • w)) : False := by
  rcases hu with ⟨i, d, hwall, hu_eq⟩ | ⟨i, j, hij, hsep, hu_eq⟩
  · have hinner : ⟪w, u⟫_ℝ = w (i, d) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, hu_eq, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpos := (hadm δ ⟨by linarith, le_rfl⟩).1 i d
    have hneg := (hadm (-δ) ⟨le_rfl, by linarith⟩).1 i d
    change |x (i, d) + δ * w (i, d)| ≤ R d - ε at hpos
    change |x (i, d) + -δ * w (i, d)| ≤ R d - ε at hneg
    rw [abs_le] at hpos hneg
    rcases abs_eq (by linarith [abs_nonneg (x (i, d))] : 0 ≤ R d - ε) |>.mp hwall with h1 | h1
    · exact hne (hinner.trans (by nlinarith))
    · exact hne (hinner.trans (by nlinarith))
  · have hinner : ⟪w, u⟫_ℝ =
        ∑ d : Fin 2, (w (i, d) - w (j, d)) * (x (i, d) - x (j, d)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ k : Fin n,
          ∑ d : Fin 2, u (k, d) * w (k, d) =
            if k = i then ∑ d : Fin 2, (x (i, d) - x (j, d)) * w (i, d)
            else if k = j then ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d)
            else 0 := by
        intro k
        by_cases hki : k = i
        · subst hki; simp [hu_eq]
        · by_cases hkj : k = j
          · subst hkj; simp [hu_eq, Ne.symm hij]
          · simp [hu_eq, hki, hkj]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
      have hrest : ∑ k ∈ Finset.univ.erase i,
          (if k = i then ∑ d : Fin 2, (x (i, d) - x (j, d)) * w (i, d)
           else if k = j then ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d) else 0) =
          ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d) := by
        calc ∑ k ∈ Finset.univ.erase i, _
            = ∑ k ∈ Finset.univ.erase i,
                if k = j then ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d) else 0 :=
              Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]
          _ = ∑ d : Fin 2, (x (j, d) - x (i, d)) * w (j, d) := by
              rw [Finset.sum_ite_eq', if_pos (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      rw [hrest, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    set b : ℝ := ⟪w, u⟫_ℝ
    set a : ℝ := separationSq w i j
    have ha : 0 ≤ a := Finset.sum_nonneg fun d _ => sq_nonneg _
    have hquad : ∀ h : ℝ, separationSq (x + h • w) i j = ε ^ 2 + h * (2 * b + h * a) := by
      intro h; rw [← hsep]; simp only [separationSq, a, b, hinner, Fin.sum_univ_two]
      change ((x (i, 0) + h * w (i, 0)) - (x (j, 0) + h * w (j, 0))) ^ 2 +
          ((x (i, 1) + h * w (i, 1)) - (x (j, 1) + h * w (j, 1))) ^ 2 = _; ring
    set r : ℝ := min δ (|b| / (a + 1))
    have hr_pos : 0 < r := lt_min hδ (div_pos (abs_pos.mpr hne) (by linarith))
    have hr_le : r ≤ δ := min_le_left _ _
    have hra : r * a < |b| := by
      have h2 : r * (a + 1) ≤ |b| := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
      linarith
    set h : ℝ := if 0 < b then -r else r
    have hh_mem : h ∈ Icc (-δ) δ := by
      dsimp only [h]; split_ifs <;> constructor <;> linarith
    have hbad : h * (2 * b + h * a) < 0 := by
      dsimp only [h]; split_ifs with hb
      · rw [abs_of_pos hb] at hra; nlinarith
      · have hb' : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hne
        rw [abs_of_neg hb'] at hra; nlinarith
    have hadm_h := (hadm h hh_mem).2 i j hij
    rw [hquad h] at hadm_h; linarith

private lemma reflect_smul_normal' {n : ℕ} (w u : Config n) {a : ℝ} (ha : a ≠ 0) :
    w - (2 * ⟪w, a • u⟫_ℝ / ‖a • u‖ ^ 2) • (a • u) =
      w - (2 * ⟪w, u⟫_ℝ / ‖u‖ ^ 2) • u := by
  congr 1
  rw [smul_smul, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1; field_simp [ha]

private lemma reaches_unique' {n : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ} {x v y₁ y₂ : Config n}
    (h₁ : Reaches R ε T x v y₁) (h₂ : Reaches R ε T x v y₂) : y₁ = y₂ := by
  rcases h₁ with ⟨m₁, t₁, q₁, w₁, hmono₁, ht0₁, htT₁, hq0₁, hqy₁, hw0₁, hseg₁, hcol₁⟩
  rcases h₂ with ⟨m₂, t₂, q₂, w₂, hmono₂, ht0₂, htT₂, hq0₂, hqy₂, hw0₂, hseg₂, hcol₂⟩
  have hstep : ∀ k : ℕ, ∀ (hk₁ : k ≤ m₁ + 1) (hk₂ : k ≤ m₂ + 1),
      t₁ ⟨k, by omega⟩ = t₂ ⟨k, by omega⟩ ∧
      q₁ ⟨k, by omega⟩ = q₂ ⟨k, by omega⟩ ∧
      (∀ (hw₁ : k ≤ m₁) (hw₂ : k ≤ m₂), w₁ ⟨k, by omega⟩ = w₂ ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      exact ⟨ht0₁.trans ht0₂.symm, hq0₁.trans hq0₂.symm, fun _ _ => hw0₁.trans hw0₂.symm⟩
    | succ k ih =>
      intro hk₁ hk₂
      obtain ⟨htk, hqk, hwk_all⟩ := ih (by omega) (by omega)
      have hwk : w₁ ⟨k, by omega⟩ = w₂ ⟨k, by omega⟩ := hwk_all (by omega) (by omega)
      have ht_eq : t₁ ⟨k + 1, by omega⟩ = t₂ ⟨k + 1, by omega⟩ := by
        by_contra hne_t
        rcases lt_or_gt_of_ne hne_t with hlt | hgt
        · have hkm₁ : k < m₁ := by
            by_contra hge
            have heq_last : (⟨k + 1, by omega⟩ : Fin (m₁ + 2)) = Fin.last (m₁ + 1) := by
              ext; simp; omega
            have hT_le : t₂ ⟨k + 1, by omega⟩ ≤ T := by
              rw [← htT₂]; exact hmono₂.monotone (Fin.le_last _)
            rw [heq_last, htT₁] at hlt; linarith
          obtain ⟨u, hu, hne_u, _, _⟩ := hcol₁ ⟨k, hkm₁⟩
          have htk_lt : t₁ ⟨k, by omega⟩ < t₁ ⟨k + 1, by omega⟩ :=
            hmono₁ (show (⟨k, by omega⟩ : Fin (m₁ + 2)) < ⟨k + 1, by omega⟩ by simp)
          set δ : ℝ := min (t₁ ⟨k + 1, by omega⟩ - t₁ ⟨k, by omega⟩)
            (t₂ ⟨k + 1, by omega⟩ - t₁ ⟨k + 1, by omega⟩)
          have hδ : 0 < δ := lt_min (by linarith) (by linarith)
          have hq1_eq : q₁ ⟨k + 1, by omega⟩ =
              q₁ ⟨k, by omega⟩ + (t₁ ⟨k + 1, by omega⟩ - t₁ ⟨k, by omega⟩) • w₁ ⟨k, by omega⟩ :=
            (hseg₁ ⟨k, by omega⟩).1
          refine no_interior_contact' hδ hu hne_u fun h hh => ?_
          have hs_mem : t₁ ⟨k + 1, by omega⟩ + h ∈ Icc (t₂ ⟨k, by omega⟩) (t₂ ⟨k + 1, by omega⟩) := by
            have hδ1 : δ ≤ t₁ ⟨k + 1, by omega⟩ - t₁ ⟨k, by omega⟩ := min_le_left _ _
            have hδ2 : δ ≤ t₂ ⟨k + 1, by omega⟩ - t₁ ⟨k + 1, by omega⟩ := min_le_right _ _
            constructor <;> linarith [hh.1, hh.2]
          have hseg2_adm := (hseg₂ ⟨k, by omega⟩).2 (t₁ ⟨k + 1, by omega⟩ + h) hs_mem
          simp only [Fin.castSucc_mk] at hseg2_adm
          have hpt : q₂ ⟨k, by omega⟩ +
              (t₁ ⟨k + 1, by omega⟩ + h - t₂ ⟨k, by omega⟩) • w₂ ⟨k, by omega⟩ =
              q₁ ⟨k + 1, by omega⟩ + h • w₁ ⟨k, by omega⟩ := by
            rw [hq1_eq, ← hqk, ← htk, ← hwk, add_assoc, ← add_smul]; congr 2; ring
          rwa [hpt] at hseg2_adm
        · have hkm₂ : k < m₂ := by
            by_contra hge
            have heq_last : (⟨k + 1, by omega⟩ : Fin (m₂ + 2)) = Fin.last (m₂ + 1) := by
              ext; simp; omega
            have hT_le : t₁ ⟨k + 1, by omega⟩ ≤ T := by
              rw [← htT₁]; exact hmono₁.monotone (Fin.le_last _)
            rw [heq_last, htT₂] at hgt; linarith
          obtain ⟨u, hu, hne_u, _, _⟩ := hcol₂ ⟨k, hkm₂⟩
          have htk_lt : t₂ ⟨k, by omega⟩ < t₂ ⟨k + 1, by omega⟩ :=
            hmono₂ (show (⟨k, by omega⟩ : Fin (m₂ + 2)) < ⟨k + 1, by omega⟩ by simp)
          set δ : ℝ := min (t₂ ⟨k + 1, by omega⟩ - t₂ ⟨k, by omega⟩)
            (t₁ ⟨k + 1, by omega⟩ - t₂ ⟨k + 1, by omega⟩)
          have hδ : 0 < δ := lt_min (by linarith) (by linarith)
          have hq2_eq : q₂ ⟨k + 1, by omega⟩ =
              q₂ ⟨k, by omega⟩ + (t₂ ⟨k + 1, by omega⟩ - t₂ ⟨k, by omega⟩) • w₂ ⟨k, by omega⟩ :=
            (hseg₂ ⟨k, by omega⟩).1
          refine no_interior_contact' hδ hu hne_u fun h hh => ?_
          have hs_mem : t₂ ⟨k + 1, by omega⟩ + h ∈ Icc (t₁ ⟨k, by omega⟩) (t₁ ⟨k + 1, by omega⟩) := by
            have hδ1 : δ ≤ t₂ ⟨k + 1, by omega⟩ - t₂ ⟨k, by omega⟩ := min_le_left _ _
            have hδ2 : δ ≤ t₁ ⟨k + 1, by omega⟩ - t₂ ⟨k + 1, by omega⟩ := min_le_right _ _
            constructor <;> linarith [hh.1, hh.2]
          have hseg1_adm := (hseg₁ ⟨k, by omega⟩).2 (t₂ ⟨k + 1, by omega⟩ + h) hs_mem
          simp only [Fin.castSucc_mk] at hseg1_adm
          have hpt : q₁ ⟨k, by omega⟩ +
              (t₂ ⟨k + 1, by omega⟩ + h - t₁ ⟨k, by omega⟩) • w₁ ⟨k, by omega⟩ =
              q₂ ⟨k + 1, by omega⟩ + h • w₂ ⟨k, by omega⟩ := by
            rw [hq2_eq, hqk, htk, hwk, add_assoc, ← add_smul]; congr 2; ring
          rwa [hpt] at hseg1_adm
      have hq_eq : q₁ ⟨k + 1, by omega⟩ = q₂ ⟨k + 1, by omega⟩ := by
        have h1 := (hseg₁ ⟨k, by omega⟩).1
        have h2 := (hseg₂ ⟨k, by omega⟩).1
        simp only [Fin.castSucc_mk, Fin.succ_mk] at h1 h2
        rw [h1, h2, hqk, ht_eq, htk, hwk]
      refine ⟨ht_eq, hq_eq, fun hw₁ hw₂ => ?_⟩
      obtain ⟨u₁, hu₁, hne₁, huniq₁, hrefl₁⟩ := hcol₁ ⟨k, by omega⟩
      obtain ⟨u₂, hu₂, hne₂, _, hrefl₂⟩ := hcol₂ ⟨k, by omega⟩
      have hu₂' : IsContactNormal R ε (q₁ ⟨k + 1, by omega⟩) u₂ := by simpa [hq_eq] using hu₂
      obtain ⟨c, hc⟩ := huniq₁ u₂ hu₂'
      have hc0 : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hc; rw [hc, inner_zero_right] at hne₂; exact hne₂ rfl
      simp only [Fin.castSucc_mk, Fin.succ_mk] at hrefl₁ hrefl₂
      rw [hrefl₁, hrefl₂, ← hwk, hc, reflect_smul_normal' _ _ hc0]
  have hm_eq : m₁ = m₂ := by
    by_contra hne_m
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · have ht := (hstep (m₁ + 1) le_rfl (by omega)).1
      have h1 : (⟨m₁ + 1, by omega⟩ : Fin (m₁ + 2)) = Fin.last (m₁ + 1) := rfl
      rw [h1, htT₁] at ht
      have hlt2 : t₂ ⟨m₁ + 1, by omega⟩ < t₂ (Fin.last (m₂ + 1)) :=
        hmono₂ (Fin.lt_def.mpr (by simp; omega))
      rw [htT₂] at hlt2; linarith
    · have ht := (hstep (m₂ + 1) (by omega) le_rfl).1
      have h2 : (⟨m₂ + 1, by omega⟩ : Fin (m₂ + 2)) = Fin.last (m₂ + 1) := rfl
      rw [h2, htT₂] at ht
      have hlt1 : t₁ ⟨m₂ + 1, by omega⟩ < t₁ (Fin.last (m₁ + 1)) :=
        hmono₁ (Fin.lt_def.mpr (by simp; omega))
      rw [htT₁] at hlt1; linarith
  subst hm_eq
  rw [← hqy₁, ← hqy₂]
  exact (hstep (m₁ + 1) le_rfl le_rfl).2.1

private lemma isClosed_admissible {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) :
    IsClosed {x : Config n | Admissible R ε x} := by
  have ha : IsClosed {x : Config n | ∀ i d, |x (i, d)| ≤ R d - ε} := by
    have heq : {x : Config n | ∀ i d, |x (i, d)| ≤ R d - ε} =
        ⋂ p : Fin n × Fin 2, {x : Config n | |x p| ≤ R p.2 - ε} := by
      ext x; simp [Prod.forall]
    rw [heq]
    exact isClosed_iInter fun p =>
      isClosed_le (continuous_abs.comp (EuclideanSpace.proj p).continuous) continuous_const
  have hb : IsClosed {x : Config n | ∀ i j, i ≠ j → ε ^ 2 ≤ separationSq x i j} := by
    have heq : {x : Config n | ∀ i j, i ≠ j → ε ^ 2 ≤ separationSq x i j} =
        ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {x : Config n | ε ^ 2 ≤ separationSq x p.1.1 p.1.2} := by
      ext x; simp [Subtype.forall]
    rw [heq]
    refine isClosed_iInter fun p => isClosed_le continuous_const ?_
    unfold separationSq
    exact continuous_finsetSum _ fun d _ =>
      ((EuclideanSpace.proj (p.1.1, d)).continuous.sub
        (EuclideanSpace.proj (p.1.2, d)).continuous).pow 2
  exact ha.inter hb

end Helpers

theorem main : H1 → H2 → OMA.R_mo_463063_R1.H2 := by
  intro h1 h2 r cMin cMax hr hcMin hc
  have hcMax : 0 < cMax := lt_of_lt_of_le hcMin hc
  set N : ℕ := max (Nat.ceil (2 * cMax) + 1) (Nat.ceil (2 * cMax / r) + 1)
  refine ⟨N, fun n ε T hnN hn0 hc1 hc2 hT => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hε : 0 < ε := by
    by_contra hle; push Not at hle
    have : (n : ℝ) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hn_pos.le hle
    linarith
  set R' : Fin 2 → ℝ := fun d => if d = 0 then 1 else r
  have hR' : ∀ d : Fin 2, 2 * ε < R' d := by
    intro d
    fin_cases d
    · change 2 * ε < if (0 : Fin 2) = 0 then 1 else r
      rw [if_pos rfl]
      have h1' : (Nat.ceil (2 * cMax) + 1 : ℕ) ≤ n := le_trans (le_max_left _ _) hnN
      have h2' : 2 * cMax < (n : ℝ) := by
        have ha : 2 * cMax ≤ (Nat.ceil (2 * cMax) : ℝ) := Nat.le_ceil _
        have hb : ((Nat.ceil (2 * cMax) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1'
        push_cast at hb; linarith
      have h3' : (n : ℝ) * (2 * ε) < (n : ℝ) * 1 := by linarith
      exact lt_of_mul_lt_mul_left h3' hn_pos.le
    · change 2 * ε < if (1 : Fin 2) = 0 then 1 else r
      rw [if_neg (by decide)]
      have h1' : (Nat.ceil (2 * cMax / r) + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hnN
      have h2' : 2 * cMax / r < (n : ℝ) := by
        have ha : 2 * cMax / r ≤ (Nat.ceil (2 * cMax / r) : ℝ) := Nat.le_ceil _
        have hb : ((Nat.ceil (2 * cMax / r) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1'
        push_cast at hb; linarith
      have h2'' : 2 * cMax < (n : ℝ) * r := (div_lt_iff₀ hr).mp h2'
      have h3' : (n : ℝ) * (2 * ε) < (n : ℝ) * r := by linarith
      exact lt_of_mul_lt_mul_left h3' hn_pos.le
  set ρ : ℝ := Real.sqrt (2 * 1 * (n : ℝ))
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  set M : ℝ := 2 * ρ + 1
  have hM : 0 < M := by positivity
  obtain ⟨G, Φ0, hG_meas, hΦ0_meas, hΦ0_valid, hG_null⟩ :=
    h2 n R' ε (2 * T) M hn0 hR' hε (by linarith) hM
  let integrand : (Config n × Config n) → ℝ → Config n := fun z lam =>
    Set.indicator G (fun w => Φ0 (T / lam, w)) (z.1, lam • z.2)
  have hintegrand_meas : StronglyMeasurable (Function.uncurry integrand) := by
    have hmap : Measurable (fun p : (Config n × Config n) × ℝ => (p.1.1, p.2 • p.1.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.smul (measurable_snd.comp measurable_fst))
    have harg : Measurable (fun p : (Config n × Config n) × ℝ => (T / p.2, (p.1.1, p.2 • p.1.2))) :=
      (measurable_const.div measurable_snd).prodMk hmap
    have hind : Measurable (Function.uncurry integrand) := by
      have heq : Function.uncurry integrand =
          Set.indicator ((fun p : (Config n × Config n) × ℝ => (p.1.1, p.2 • p.1.2)) ⁻¹' G)
            (fun p => Φ0 (T / p.2, (p.1.1, p.2 • p.1.2))) := by
        funext ⟨z, lam⟩
        by_cases h : (z.1, lam • z.2) ∈ G <;>
          simp [Function.uncurry, integrand, Set.indicator, mem_preimage, h]
      rw [heq]
      exact (hΦ0_meas.comp harg).indicator (hG_meas.preimage hmap)
    exact hind.stronglyMeasurable
  let Φ : Config n × Config n → Config n := fun z =>
    ∫ lam in Ioo (1 : ℝ) 2, integrand z lam
  have hΦ_meas : Measurable Φ :=
    (hintegrand_meas.integral_prod_right (ν := volume.restrict (Ioo (1 : ℝ) 2))).measurable
  refine ⟨Φ, hΦ_meas, ?_⟩
  let GoodAvg : Set (Config n × Config n) :=
    {z | volume (Ioo (1 : ℝ) 2 ∩ {lam | (z.1, lam • z.2) ∉ G}) = 0}
  have hGoodAvg_meas : MeasurableSet GoodAvg := by
    set S : Set ((Config n × Config n) × ℝ) :=
      {p | p.2 ∈ Ioo (1 : ℝ) 2 ∧ (p.1.1, p.2 • p.1.2) ∉ G}
    have hS_meas : MeasurableSet S := by
      have hmap : Measurable (fun p : (Config n × Config n) × ℝ => (p.1.1, p.2 • p.1.2)) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.smul (measurable_snd.comp measurable_fst))
      exact (measurableSet_Ioo.preimage measurable_snd).inter (hG_meas.compl.preimage hmap)
    have hfun : Measurable (fun z : Config n × Config n => volume (Prod.mk z ⁻¹' S)) :=
      measurable_measure_prodMk_left hS_meas
    exact (MeasurableSet.singleton (0 : ℝ≥0∞)).preimage hfun
  have hGoodAvg_valid : ∀ z ∈ GoodAvg, Reaches R' ε T z.1 z.2 (Φ z) := by
    intro z hz
    have hae : ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)), (z.1, lam • z.2) ∈ G := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
      simpa [GoodAvg, inter_comm] using hz
    have hne_zero : volume.restrict (Ioo (1 : ℝ) 2) (univ : Set ℝ) ≠ 0 := by
      rw [Measure.restrict_apply_univ, Real.volume_Ioo]
      norm_num
    have : NeZero (volume.restrict (Ioo (1 : ℝ) 2)) := ⟨fun h => hne_zero (by simp [h])⟩
    have hae_both : ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)),
        lam ∈ Ioo (1 : ℝ) 2 ∧ (z.1, lam • z.2) ∈ G :=
      (ae_restrict_mem measurableSet_Ioo).and hae
    obtain ⟨lam0, hlam0_I, hlam0_G⟩ := hae_both.exists
    set y0 : Config n := Φ0 (T / lam0, (z.1, lam0 • z.2))
    have hlam0_t : T / lam0 ∈ Ioc 0 (2 * T) := by
      refine ⟨div_pos hT (by linarith [hlam0_I.1]), ?_⟩
      rw [div_le_iff₀ (by linarith [hlam0_I.1])]
      nlinarith [hlam0_I.1]
    have hy0_reach : Reaches R' ε T z.1 z.2 y0 :=
      reaches_scale_vel (by linarith [hlam0_I.1]) (hΦ0_valid _ hlam0_G _ hlam0_t)
    have hconst : ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)), integrand z lam = y0 := by
      filter_upwards [hae_both] with lam ⟨hlam_I, hlam_G⟩
      dsimp only [integrand]
      rw [Set.indicator_of_mem hlam_G]
      have hlam_t : T / lam ∈ Ioc 0 (2 * T) := by
        refine ⟨div_pos hT (by linarith [hlam_I.1]), ?_⟩
        rw [div_le_iff₀ (by linarith [hlam_I.1])]
        nlinarith [hlam_I.1]
      have hreach_lam : Reaches R' ε T z.1 z.2 (Φ0 (T / lam, (z.1, lam • z.2))) :=
        reaches_scale_vel (by linarith [hlam_I.1]) (hΦ0_valid _ hlam_G _ hlam_t)
      exact reaches_unique' hreach_lam hy0_reach
    have hΦ_eq : Φ z = y0 := by
      dsimp only [Φ]
      rw [integral_congr_ae hconst, setIntegral_const]
      simp only [Real.volume_real_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      norm_num
    rwa [hΦ_eq]
  have hcompl_null : initialLaw n R' ε 1 GoodAvgᶜ = 0 := by
    unfold initialLaw
    dsimp only
    set P_init := {x : Config n | Admissible R' ε x ∧ ∀ i, x (i, 0) ≤ -ε}
    set V_init := Metric.sphere (0 : Config n) ρ
    set μV := normalize ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init)
    have : IsFiniteMeasure μV := by
      refine ⟨?_⟩
      change (((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init) univ)⁻¹ *
          ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init) univ < ⊤
      rcases eq_or_ne (((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init) univ) 0 with h0 | h0
      · simp [h0]
      · rcases eq_or_ne (((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init) univ) ⊤ with ht | ht
        · simp [ht]
        · rw [ENNReal.inv_mul_cancel h0 ht]; exact ENNReal.one_lt_top
    refine Measure.measure_prod_null_of_ae_null hGoodAvg_meas.compl ?_
    set Dom : Set (Config n × Config n) := {z | Admissible R' ε z.1 ∧ ‖z.2‖ < M}
    have hDom_meas : MeasurableSet Dom :=
      ((isClosed_admissible R' ε).measurableSet.preimage measurable_fst).inter
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).measurableSet)
    have hPG_meas : MeasurableSet (Dom \ G) := hDom_meas.diff hG_meas
    have hPG_ae : ∀ᵐ x ∂(volume : Measure (Config n)),
        volume (Prod.mk x ⁻¹' (Dom \ G)) = 0 := by
      have h0 : (volume.prod volume) (Dom \ G) = 0 := hG_null
      exact (Measure.measure_prod_null hPG_meas).mp h0
    have hPinit_meas : MeasurableSet P_init := by
      have h2_c : IsClosed {x : Config n | ∀ i, x (i, 0) ≤ -ε} := by
        have heq : {x : Config n | ∀ i, x (i, 0) ≤ -ε} =
            ⋂ i : Fin n, {x : Config n | x (i, 0) ≤ -ε} := by ext x; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_le (EuclideanSpace.proj (i, 0)).continuous continuous_const
      exact ((isClosed_admissible R' ε).inter h2_c).measurableSet
    have hae_pos : ∀ᵐ x ∂(volume.restrict P_init),
        μV (Prod.mk x ⁻¹' GoodAvgᶜ) = 0 := by
      have hboth : ∀ᵐ x ∂(volume.restrict P_init),
          x ∈ P_init ∧ volume (Prod.mk x ⁻¹' (Dom \ G)) = 0 :=
        (ae_restrict_mem hPinit_meas).and (ae_restrict_of_ae hPG_ae)
      filter_upwards [hboth] with x ⟨hxP, hxPG⟩
      set E_x : Set (Config n) := Prod.mk x ⁻¹' (Dom \ G)
      have hEx_meas : MeasurableSet E_x := hPG_meas.preimage measurable_prodMk_left
      have hH1 := h1 n ρ hn0 hρ E_x hEx_meas hxPG
      have hzero_H : ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init)
          (Prod.mk x ⁻¹' GoodAvgᶜ) = 0 := by
        have hae_v : ∀ᵐ v ∂((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init),
            v ∉ Prod.mk x ⁻¹' GoodAvgᶜ := by
          filter_upwards [ae_restrict_mem (Metric.isClosed_sphere.measurableSet), hH1] with v hvS hv_lam
          simp only [mem_preimage, mem_compl_iff, not_not, GoodAvg, mem_ofPred_eq]
          have hsub : Ioo (1 : ℝ) 2 ∩ {lam | (x, lam • v) ∉ G} ⊆
              Ioo (1 : ℝ) 2 ∩ {lam | lam • v ∈ E_x} := by
            intro lam ⟨hlam_I, hlam_nG⟩
            refine ⟨hlam_I, ⟨hxP.1, ?_⟩, hlam_nG⟩
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hlam_I.1])]
            rw [Metric.mem_sphere, dist_zero_right] at hvS
            rw [hvS]
            dsimp only [M]; nlinarith [hlam_I.2]
          refine measure_mono_null hsub ?_
          have h0 : volume.restrict (Ioo (1 : ℝ) 2) {lam | lam • v ∈ E_x} = 0 := by
            rw [ae_iff] at hv_lam; simpa using hv_lam
          rw [Measure.restrict_apply' measurableSet_Ioo] at h0
          rwa [inter_comm]
        rw [ae_iff] at hae_v
        have hset : Prod.mk x ⁻¹' GoodAvgᶜ = {v | ¬ v ∉ Prod.mk x ⁻¹' GoodAvgᶜ} := by
          ext v; simp
        rw [hset]
        exact hae_v
      change (((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init) univ)⁻¹ *
          ((Measure.hausdorffMeasure (2 * (n : ℝ) - 1)).restrict V_init)
            (Prod.mk x ⁻¹' GoodAvgᶜ) = 0
      rw [hzero_H, mul_zero]
    rw [ae_iff] at hae_pos
    change ∀ᵐ x ∂(OMA.S_mo_463063.normalize (volume.restrict P_init)),
      μV (Prod.mk x ⁻¹' GoodAvgᶜ) = 0
    rw [ae_iff]
    change ((volume.restrict P_init) univ)⁻¹ *
        (volume.restrict P_init) {a | ¬ μV (Prod.mk a ⁻¹' GoodAvgᶜ) = 0} = 0
    rw [hae_pos, mul_zero]
  rw [ae_iff]
  exact measure_mono_null (fun z hz => fun hG => hz (hGoodAvg_valid z hG)) hcompl_null

end RadialSplit

end
section

open OMA.S_mo_463063 RadialSplit
open Set MeasureTheory
open scoped ENNReal

namespace RadialNull

private lemma hausdorffMeasure_eq_zero_of_volume_eq_zero (d : ℕ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : volume S = 0) :
    Measure.hausdorffMeasure (d : ℝ) S = 0 := by
  have heq : (Measure.euclideanHausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin d))) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume d
  have hdef : (Measure.euclideanHausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin d))) =
      Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (Measure.hausdorffMeasure (d : ℝ)) •
        Measure.hausdorffMeasure (d : ℝ) :=
    Measure.euclideanHausdorffMeasure_def d
  have hne : Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Measure.hausdorffMeasure (d : ℝ)) ≠ 0 :=
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero d
  have hmul : ((Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Measure.hausdorffMeasure (d : ℝ)) : NNReal) : ℝ≥0∞) *
      Measure.hausdorffMeasure (d : ℝ) S = 0 := by
    have h1 : (Measure.euclideanHausdorffMeasure d : Measure (EuclideanSpace ℝ (Fin d))) S = 0 := by
      rw [heq]; exact hS
    rw [hdef, Measure.smul_apply] at h1
    exact h1
  exact (mul_eq_zero.mp hmul).resolve_left (ENNReal.coe_ne_zero.mpr hne)

private lemma radial_fubini_fin (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    {E : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hE_meas : MeasurableSet E)
    (hE0 : volume E = 0) :
    ∀ᵐ v ∂((Measure.hausdorffMeasure (d : ℝ)).restrict
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ)),
      ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)), lam • v ∉ E := by
  set M : ℝ := ρ ^ 2 / ((d : ℝ) + 1)
  have hM_pos : 0 < M := by positivity
  have hRM_nonneg : 0 ≤ ρ ^ 2 - M := by
    dsimp only [M]
    have h1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have h2 : ρ ^ 2 / ((d : ℝ) + 1) ≤ ρ ^ 2 := div_le_self (sq_nonneg ρ) h1
    linarith
  set R' : ℝ := Real.sqrt (ρ ^ 2 - M)
  set B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R'
  let lift (k : Fin (d + 1)) (s : Bool) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := fun y =>
    (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm
      (k.insertNth (α := fun _ => ℝ)
        ((if s then (1 : ℝ) else -1) * Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2))
        (fun i : Fin d => y i))
  have hcov : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ ⊆
      ⋃ (k : Fin (d + 1)) (s : Bool), lift k s '' B := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    have hsum : ∑ k : Fin (d + 1), (x k) ^ 2 = ρ ^ 2 := by
      have h1 : ‖x‖ ^ 2 = ρ ^ 2 := by rw [hx]
      rwa [EuclideanSpace.real_norm_sq_eq] at h1
    have hex : ∃ k : Fin (d + 1), M ≤ (x k) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ k : Fin (d + 1), (x k) ^ 2 < ∑ _k : Fin (d + 1), M :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hall k)
      have hcard : ∑ _k : Fin (d + 1), M = ρ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, M]
        field_simp
      linarith
    rcases hex with ⟨k, hk⟩
    rw [mem_iUnion]; refine ⟨k, ?_⟩
    rw [mem_iUnion]; refine ⟨decide (0 ≤ x k), ?_⟩
    let y : EuclideanSpace ℝ (Fin d) :=
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => x (k.succAbove i)
    have hy_norm_sq : ‖y‖ ^ 2 = ρ ^ 2 - (x k) ^ 2 := by
      have hsplit := Fin.sum_univ_succAbove (fun j : Fin (d + 1) => (x j) ^ 2) k
      rw [hsum] at hsplit
      rw [EuclideanSpace.real_norm_sq_eq]
      have h1 : ∑ i : Fin d, (y i) ^ 2 = ∑ i : Fin d, (x (k.succAbove i)) ^ 2 := rfl
      rw [h1]; linarith
    refine ⟨y, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le (by linarith)
    · ext j
      change k.insertNth (α := fun _ => ℝ)
        ((if decide (0 ≤ x k) then (1 : ℝ) else -1) *
          Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) (fun i => x (k.succAbove i)) j = x j
      refine Fin.succAboveCases k ?_ ?_ j
      · rw [Fin.insertNth_apply_same, hy_norm_sq, sub_sub_cancel, Real.sqrt_sq_eq_abs]
        by_cases hxk : 0 ≤ x k
        · simp [hxk, abs_of_nonneg hxk]
        · simp [hxk, abs_of_neg (lt_of_not_ge hxk)]
      · intro i; rw [Fin.insertNth_apply_succAbove]
  -- Lipschitz bound on each cap
  set C : NNReal := Real.toNNReal (Real.sqrt ((d : ℝ) + 2))
  have hC_sq : ((C : ℝ)) ^ 2 = (d : ℝ) + 2 := by
    dsimp only [C]
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hlip_cap : ∀ (k : Fin (d + 1)) (s : Bool), LipschitzOnWith C (lift k s) B := by
    intro k s
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ => ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hy1_sq : ‖y₁‖ ^ 2 ≤ ρ ^ 2 - M := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy₁
      have h1 : ‖y₁‖ ^ 2 ≤ R' ^ 2 := by nlinarith [norm_nonneg y₁, Real.sqrt_nonneg (ρ ^ 2 - M)]
      rwa [Real.sq_sqrt hRM_nonneg] at h1
    have hy2_sq : ‖y₂‖ ^ 2 ≤ ρ ^ 2 - M := by
      rw [Metric.mem_closedBall, dist_zero_right] at hy₂
      have h1 : ‖y₂‖ ^ 2 ≤ R' ^ 2 := by nlinarith [norm_nonneg y₂, Real.sqrt_nonneg (ρ ^ 2 - M)]
      rwa [Real.sq_sqrt hRM_nonneg] at h1
    have hy1_le_R : ‖y₁‖ ≤ ρ := by nlinarith [norm_nonneg y₁]
    have hy2_le_R : ‖y₂‖ ≤ ρ := by nlinarith [norm_nonneg y₂]
    set a₁ : ℝ := Real.sqrt (ρ ^ 2 - ‖y₁‖ ^ 2)
    set a₂ : ℝ := Real.sqrt (ρ ^ 2 - ‖y₂‖ ^ 2)
    have ha1 : Real.sqrt M ≤ a₁ := Real.sqrt_le_sqrt (by linarith)
    have ha2 : Real.sqrt M ≤ a₂ := Real.sqrt_le_sqrt (by linarith)
    have ha_sum : 2 * Real.sqrt M ≤ a₁ + a₂ := by linarith
    have ha_pos : 0 < a₁ + a₂ := lt_of_lt_of_le (by positivity) ha_sum
    have ha_diff : |a₁ - a₂| ≤ Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖ := by
      have hmul : (a₁ - a₂) * (a₁ + a₂) = ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 := by
        have h1 : a₁ ^ 2 = ρ ^ 2 - ‖y₁‖ ^ 2 := Real.sq_sqrt (by linarith)
        have h2 : a₂ ^ 2 = ρ ^ 2 - ‖y₂‖ ^ 2 := Real.sq_sqrt (by linarith)
        nlinarith
      have habs : |a₁ - a₂| * (a₁ + a₂) = |‖y₂‖ - ‖y₁‖| * (‖y₂‖ + ‖y₁‖) := by
        have h1 : |(a₁ - a₂) * (a₁ + a₂)| = |‖y₂‖ ^ 2 - ‖y₁‖ ^ 2| := congrArg abs hmul
        rw [abs_mul, abs_of_pos ha_pos] at h1
        have h2 : ‖y₂‖ ^ 2 - ‖y₁‖ ^ 2 = (‖y₂‖ - ‖y₁‖) * (‖y₂‖ + ‖y₁‖) := by ring
        have hpos_norm : |‖y₂‖ + ‖y₁‖| = ‖y₂‖ + ‖y₁‖ :=
          abs_of_nonneg (by linarith [norm_nonneg y₁, norm_nonneg y₂])
        rw [h2, abs_mul, hpos_norm] at h1; exact h1
      have hnorm_diff : |‖y₂‖ - ‖y₁‖| ≤ ‖y₁ - y₂‖ := by
        rw [abs_sub_comm]; exact abs_norm_sub_norm_le y₁ y₂
      have hle1 : |a₁ - a₂| * (2 * Real.sqrt M) ≤ ‖y₁ - y₂‖ * (2 * ρ) := by
        calc |a₁ - a₂| * (2 * Real.sqrt M)
            ≤ |a₁ - a₂| * (a₁ + a₂) := mul_le_mul_of_nonneg_left ha_sum (abs_nonneg _)
          _ = |‖y₂‖ - ‖y₁‖| * (‖y₂‖ + ‖y₁‖) := habs
          _ ≤ ‖y₁ - y₂‖ * (2 * ρ) := by
              nlinarith [abs_nonneg (‖y₂‖ - ‖y₁‖), norm_nonneg (y₁ - y₂)]
      have hR_eq : ρ = Real.sqrt ((d : ℝ) + 1) * Real.sqrt M := by
        dsimp only [M]
        rw [Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ.le]
        have hpos : Real.sqrt ((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hpos]
      rw [hR_eq] at hle1
      exact le_of_mul_le_mul_right (by linarith : |a₁ - a₂| * (2 * Real.sqrt M) ≤
        (Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖) * (2 * Real.sqrt M)) (by positivity)
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ k]
    have hk_term : ((lift k s y₁ - lift k s y₂) k) ^ 2 = (a₁ - a₂) ^ 2 := by
      change (k.insertNth (α := fun _ => ℝ) ((if s then (1 : ℝ) else -1) * a₁) (fun i => y₁ i) k -
        k.insertNth (α := fun _ => ℝ) ((if s then (1 : ℝ) else -1) * a₂) (fun i => y₂ i) k) ^ 2 = _
      rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
      cases s <;> simp <;> ring
    have hrest : ∑ i : Fin d, ((lift k s y₁ - lift k s y₂) (k.succAbove i)) ^ 2 =
        ‖y₁ - y₂‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (k.insertNth (α := fun _ => ℝ) _ (fun i => y₁ i) (k.succAbove i) -
        k.insertNth (α := fun _ => ℝ) _ (fun i => y₂ i) (k.succAbove i)) ^ 2 = _
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]; rfl
    rw [hk_term, hrest, mul_pow, hC_sq]
    have ha_sq : (a₁ - a₂) ^ 2 ≤ ((d : ℝ) + 1) * ‖y₁ - y₂‖ ^ 2 := by
      have h1 : |a₁ - a₂| ^ 2 ≤ (Real.sqrt ((d : ℝ) + 1) * ‖y₁ - y₂‖) ^ 2 := by
        nlinarith [abs_nonneg (a₁ - a₂), Real.sqrt_nonneg ((d : ℝ) + 1), norm_nonneg (y₁ - y₂)]
      rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1; exact h1
    linarith
  have hlift_norm : ∀ (k : Fin (d + 1)) (s : Bool) (y : EuclideanSpace ℝ (Fin d)),
      y ∈ B → ‖lift k s y‖ = ρ := by
    intro k s y hy
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    have hy_sq : ‖y‖ ^ 2 ≤ ρ ^ 2 - M := by
      have h1 : ‖y‖ ^ 2 ≤ R' ^ 2 := by nlinarith [norm_nonneg y, Real.sqrt_nonneg (ρ ^ 2 - M)]
      rwa [Real.sq_sqrt hRM_nonneg] at h1
    have hsq : ‖lift k s y‖ ^ 2 = ρ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ k]
      have hk_term : (lift k s y k) ^ 2 = ρ ^ 2 - ‖y‖ ^ 2 := by
        change (k.insertNth (α := fun _ => ℝ)
          ((if s then (1 : ℝ) else -1) * Real.sqrt (ρ ^ 2 - ‖y‖ ^ 2)) (fun i => y i) k) ^ 2 = _
        rw [Fin.insertNth_apply_same, mul_pow]
        have hs1 : (if s then (1 : ℝ) else -1) ^ 2 = 1 := by cases s <;> norm_num
        rw [hs1, one_mul, Real.sq_sqrt (by linarith)]
      have hrest : ∑ i : Fin d, (lift k s y (k.succAbove i)) ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (k.insertNth (α := fun _ => ℝ) _ (fun i => y i) (k.succAbove i)) ^ 2 = _
        rw [Fin.insertNth_apply_succAbove]
      rw [hk_term, hrest]; ring
    nlinarith [norm_nonneg (lift k s y)]
  -- For each cap (k, s), show the exceptional subset of B has volume 0
  have hcap_null : ∀ (k : Fin (d + 1)) (s : Bool),
      Measure.hausdorffMeasure (d : ℝ)
        (lift k s '' {y ∈ B | ¬ ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)),
          lam • lift k s y ∉ E}) = 0 := by
    intro k s
    set N : Set (EuclideanSpace ℝ (Fin d)) :=
      {y ∈ B | ¬ ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)), lam • lift k s y ∉ E}
    -- Build volume-preserving equivalence (EuclideanSpace R (Fin d) x R) -> EuclideanSpace R (Fin (d+1))
    let eFinProd : EuclideanSpace ℝ (Fin d) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun p => (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm
            (k.insertNth (α := fun _ => ℝ) p.2 (fun i => p.1 i))
          map_add' := fun p q => by
            ext j; refine Fin.succAboveCases k ?_ ?_ j
            · simp [Fin.insertNth_apply_same]
            · intro i; simp [Fin.insertNth_apply_succAbove]
          map_smul' := fun c p => by
            ext j; refine Fin.succAboveCases k ?_ ?_ j
            · simp [Fin.insertNth_apply_same]
            · intro i; simp [Fin.insertNth_apply_succAbove] }
    let eMeas : (EuclideanSpace ℝ (Fin d) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
      (((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr (MeasurableEquiv.refl ℝ)).trans
        (MeasurableEquiv.prodComm)).trans
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k).symm.trans
          (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)))
    have heMeas_apply : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, eMeas p = eFinProd p := by
      intro p; ext j
      change k.insertNth (α := fun _ => ℝ) p.2 (fun i => p.1 i) j =
        k.insertNth (α := fun _ => ℝ) p.2 (fun i => p.1 i) j
      rfl
    have heMeas_mp : MeasurePreserving eMeas volume volume := by
      have h1 : MeasurePreserving ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.prodCongr
          (MeasurableEquiv.refl ℝ)) volume volume :=
        MeasurePreserving.prod (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
          (MeasurePreserving.id _)
      have h2 : MeasurePreserving (MeasurableEquiv.prodComm (α := Fin d → ℝ) (β := ℝ))
          volume volume :=
        Measure.measurePreserving_swap
      have h3 : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k).symm volume volume :=
        (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) k).symm
      have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)) volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm
      exact h4.comp (h3.comp (h2.comp h1))
    let proj_k : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun w => (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => w (k.succAbove i)
          map_add' := fun _ _ => by ext i; rfl
          map_smul' := fun _ _ => by ext i; rfl }
    let H : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) × ℝ :=
      fun w => (proj_k ((ρ / ‖w‖) • w), ‖w‖ / ρ)
    let H' : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (d + 1)) :=
      fun w => eFinProd (H w)
    have hH'_diff : DifferentiableOn ℝ H' {w | w ≠ 0} := by
      intro w hw
      have hnorm : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖) w :=
        (differentiableAt_id (𝕜 := ℝ) (x := w)).norm ℝ hw
      have hnorm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hdiv : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ρ / ‖x‖) w := by
        simpa [div_eq_mul_inv] using (hnorm.inv hnorm_ne).const_mul ρ
      have h1 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin (d + 1)) =>
          proj_k ((ρ / ‖x‖) • x)) w :=
        proj_k.differentiableAt.comp w (hdiv.smul differentiableAt_id)
      have h2 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖ / ρ) w := by
        simpa [div_eq_mul_inv] using hnorm.mul_const ρ⁻¹
      exact (eFinProd.differentiableAt.comp w (h1.prodMk h2)).differentiableWithinAt
    set Ann : Set (EuclideanSpace ℝ (Fin (d + 1))) := {w | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ρ}
    have hEAnn_sub : E ∩ Ann ⊆ {w | w ≠ 0} := by
      intro w ⟨_, hw1, _⟩ h0
      rw [h0, norm_zero] at hw1; linarith
    have hH'_img_zero : volume (H' '' (E ∩ Ann)) = 0 :=
      MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
        (μ := volume) (hH'_diff.mono hEAnn_sub) (measure_mono_null inter_subset_left hE0)
    have hH_img_zero : volume (H '' (E ∩ Ann)) = 0 := by
      have himg : eMeas '' (H '' (E ∩ Ann)) = H' '' (E ∩ Ann) := by
        ext z; simp only [mem_image, heMeas_apply, H']
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨w, hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨H w, ⟨w, hw, rfl⟩, rfl⟩
      have hpre : H '' (E ∩ Ann) = eMeas ⁻¹' (H' '' (E ∩ Ann)) := by
        ext p; rw [mem_preimage, ← himg, eMeas.injective.mem_set_image]
      rw [hpre, heMeas_mp.measure_preimage (NullMeasurableSet.of_null hH'_img_zero)]
      exact hH'_img_zero
    set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
      {p | p.1 ∈ B ∧ p.2 ∈ Ioo (1 : ℝ) 2 ∧ p.2 • lift k s p.1 ∈ E}
    have hS_meas : MeasurableSet S := by
      have hlift_cont : Continuous (lift k s) := by
        refine (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp ?_
        rw [continuous_pi_iff]; intro j
        refine Fin.succAboveCases k ?_ ?_ j
        · simp only [Fin.insertNth_apply_same]
          exact continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_norm.pow 2)))
        · intro i
          simp only [Fin.insertNth_apply_succAbove]
          exact (EuclideanSpace.proj i).continuous
      have hmap : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ => p.2 • lift k s p.1) :=
        measurable_snd.smul (hlift_cont.measurable.comp measurable_fst)
      exact (Metric.isClosed_closedBall.measurableSet.preimage measurable_fst).inter
        ((measurableSet_Ioo.preimage measurable_snd).inter (hE_meas.preimage hmap))
    have hS_sub : S ⊆ H '' (E ∩ Ann) := by
      rintro ⟨y, lam⟩ ⟨hyB, hlamI, hE_mem⟩
      refine ⟨lam • lift k s y, ⟨hE_mem, ?_, ?_⟩, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hlamI.1]), hlift_norm k s y hyB]
        nlinarith [hlamI.1]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hlamI.1]), hlift_norm k s y hyB]
        nlinarith [hlamI.2]
      · dsimp only [H]
        have hnorm_w : ‖lam • lift k s y‖ = lam * ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [hlamI.1]), hlift_norm k s y hyB]
        rw [hnorm_w, smul_smul]
        have hc1 : ρ / (lam * ρ) * lam = 1 := by field_simp [hρ.ne', (by linarith [hlamI.1] : lam ≠ 0)]
        have hc2 : lam * ρ / ρ = lam := mul_div_cancel_right₀ lam hρ.ne'
        rw [hc1, one_smul, hc2]
        refine Prod.ext ?_ rfl
        ext i
        change k.insertNth (α := fun _ => ℝ) _ (fun i => y i) (k.succAbove i) = y i
        rw [Fin.insertNth_apply_succAbove]
    have hS_zero : volume S = 0 := measure_mono_null hS_sub hH_img_zero
    have hae_y : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        volume (Prod.mk y ⁻¹' S) = 0 :=
      (Measure.measure_prod_null hS_meas).mp hS_zero
    have hN_vol : volume N = 0 := by
      have hsubN : N ⊆ {y | volume (Prod.mk y ⁻¹' S) ≠ 0} := by
        intro y ⟨hyB, hnotae⟩ h0
        apply hnotae
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
        have hpre : {lam | ¬ lam • lift k s y ∉ E} ∩ Ioo (1 : ℝ) 2 = Prod.mk y ⁻¹' S := by
          ext lam; simp only [S, mem_inter_iff, mem_ofPred_eq, mem_preimage, not_not, hyB, true_and]
          tauto
        rw [hpre]; exact h0
      refine measure_mono_null hsubN ?_
      rw [ae_iff] at hae_y; simpa using hae_y
    have hN_H : Measure.hausdorffMeasure (d : ℝ) N = 0 :=
      hausdorffMeasure_eq_zero_of_volume_eq_zero d hN_vol
    have hlip_N : LipschitzOnWith C (lift k s) N :=
      (hlip_cap k s).mono (fun _ h => h.1)
    have himg_le := hlip_N.hausdorffMeasure_image_le (Nat.cast_nonneg d)
    rw [hN_H, mul_zero] at himg_le
    exact nonpos_iff_eq_zero.mp himg_le
  rw [ae_iff, Measure.restrict_apply' Metric.isClosed_sphere.measurableSet]
  have hsub : {v | ¬ ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)), lam • v ∉ E} ∩
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ ⊆
      ⋃ (k : Fin (d + 1)) (s : Bool),
        lift k s '' {y ∈ B | ¬ ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)),
          lam • lift k s y ∉ E} := by
    intro v ⟨hvnot, hvS⟩
    have hmem := hcov hvS
    rw [mem_iUnion] at hmem; rcases hmem with ⟨k, hk⟩
    rw [mem_iUnion] at hk; rcases hk with ⟨s, y, hyB, rfl⟩
    rw [mem_iUnion]; refine ⟨k, ?_⟩
    rw [mem_iUnion]; refine ⟨s, y, ⟨hyB, hvnot⟩, rfl⟩
  refine measure_mono_null hsub ?_
  exact measure_iUnion_null fun k => measure_iUnion_null fun s => hcap_null k s

end RadialNull

theorem RadialNull.solution : RadialSplit.H1 := by
  intro n ρ hn hρ E hE_meas hE0
  set d : ℕ := 2 * n - 1
  have hd_cast : (d : ℝ) = 2 * (n : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * n := by omega
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcard : Fintype.card (Fin n × Fin 2) = d + 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  let eFin : Fin n × Fin 2 ≃ Fin (d + 1) := Fintype.equivFinOfCardEq hcard
  let e : Config n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun x => (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm fun j => x (eFin.symm j)
      invFun := fun y => (WithLp.equiv 2 (Fin n × Fin 2 → ℝ)).symm fun p => y (eFin p)
      left_inv := fun x => by ext p; simp
      right_inv := fun y => by ext j; simp
      map_add' := fun x y => by ext j; rfl
      map_smul' := fun c x => by ext j; rfl
      norm_map' := fun x => by
        simp only [EuclideanSpace.norm_eq]; congr 1
        exact Fintype.sum_equiv eFin.symm _ _ fun j => rfl }
  set E' : Set (EuclideanSpace ℝ (Fin (d + 1))) := e.symm ⁻¹' E
  have hE'_meas : MeasurableSet E' := hE_meas.preimage e.symm.continuous.measurable
  have hE'0 : volume E' = 0 := by
    rw [e.symm.measurePreserving.measure_preimage hE_meas.nullMeasurableSet]
    exact hE0
  have hfin := RadialNull.radial_fubini_fin d hρ hE'_meas hE'0
  rw [← hd_cast, ae_iff, Measure.restrict_apply' Metric.isClosed_sphere.measurableSet]
  rw [ae_iff, Measure.restrict_apply' Metric.isClosed_sphere.measurableSet] at hfin
  have himg : e '' ({v : Config n | ¬ ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)), lam • v ∉ E} ∩
      Metric.sphere (0 : Config n) ρ) =
      {v : EuclideanSpace ℝ (Fin (d + 1)) |
        ¬ ∀ᵐ lam ∂(volume.restrict (Ioo (1 : ℝ) 2)), lam • v ∉ E'} ∩
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) ρ := by
    ext w
    simp only [mem_image, mem_inter_iff, mem_ofPred_eq, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨v, ⟨hvnot, hvn⟩, rfl⟩
      refine ⟨?_, by rwa [e.norm_map]⟩
      intro hgood
      apply hvnot
      filter_upwards [hgood] with lam hlam
      intro hmem; apply hlam
      change e.symm (lam • e v) ∈ E
      rwa [map_smul, e.symm_apply_apply]
    · rintro ⟨hwnot, hwn⟩
      refine ⟨e.symm w, ⟨?_, by rwa [e.symm.norm_map]⟩, e.apply_symm_apply w⟩
      intro hgood
      apply hwnot
      filter_upwards [hgood] with lam hlam
      intro hmem; apply hlam
      change e.symm (lam • w) ∈ E at hmem
      rwa [map_smul] at hmem
  rw [← e.toIsometryEquiv.hausdorffMeasure_image (d : ℝ)]
  change Measure.hausdorffMeasure (d : ℝ) (e '' _) = 0
  rw [himg]
  exact hfin

end
section

namespace FlowGlue

open OMA.S_mo_463063
open Set MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology

/-- Hypothesis 1: One-step Alexander billiard map with measure non-expansion and `O(delta^2)` bad set. -/
def H1 : Prop :=
  ∀ (n : ℕ) (R : Fin 2 → ℝ) (ε M : ℝ),
    0 < n → (∀ d, 2 * ε < R d) → 0 < ε → 0 < M →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        ∃ (G : Set (Config n × Config n))
          (Ψ : Config n × Config n → Config n × Config n)
          (γ : ℝ × (Config n × Config n) → Config n),
          MeasurableSet G ∧ Measurable Ψ ∧ Measurable γ ∧
          (∀ z ∈ G,
            ((∀ i d, |(Ψ z).1 (i, d)| < R d - ε) ∧
              (∀ i j, i ≠ j → ε ^ 2 < separationSq (Ψ z).1 i j) ∧
              ‖(Ψ z).2‖ < M) ∧
            (∃ (m : ℕ) (t : Fin (m + 2) → ℝ) (q : Fin (m + 2) → Config n)
              (w : Fin (m + 1) → Config n),
              StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (m + 1)) = δ ∧
              q 0 = z.1 ∧ q (Fin.last (m + 1)) = (Ψ z).1 ∧
              w 0 = z.2 ∧ w (Fin.last m) = (Ψ z).2 ∧
              (∀ k : Fin (m + 1),
                q k.succ = q k.castSucc + (t k.succ - t k.castSucc) • w k ∧
                  ∀ s ∈ Icc (t k.castSucc) (t k.succ),
                    Admissible R ε (q k.castSucc + (s - t k.castSucc) • w k)) ∧
              ∀ k : Fin m, ∃ u : Config n,
                IsContactNormal R ε (q k.castSucc.succ) u ∧
                ⟪w k.castSucc, u⟫_ℝ ≠ 0 ∧
                (∀ u', IsContactNormal R ε (q k.castSucc.succ) u' →
                  ∃ c : ℝ, u' = c • u) ∧
                w k.succ = w k.castSucc - (2 * ⟪w k.castSucc, u⟫_ℝ / ‖u‖ ^ 2) • u) ∧
            (∀ s ∈ Ioc 0 δ, Reaches R ε s z.1 z.2 (γ (s, z)))) ∧
          (∀ E : Set (Config n × Config n), MeasurableSet E →
            volume (G ∩ Ψ ⁻¹' E) ≤ volume E) ∧
          volume ({z : Config n × Config n |
            ((∀ i d, |z.1 (i, d)| < R d - ε) ∧
              (∀ i j, i ≠ j → ε ^ 2 < separationSq z.1 i j)) ∧ ‖z.2‖ < M} \ G) ≤
            ENNReal.ofReal (C * δ ^ 2)

/-- Hypothesis 2: The boundary of `Admissible` has Lebesgue measure zero in `Config n`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (R : Fin 2 → ℝ) (ε : ℝ),
    volume {x : Config n | Admissible R ε x ∧
      ¬ ((∀ i d, |x (i, d)| < R d - ε) ∧
        ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j)} = 0

section Helpers

private def StrictAdm {n : ℕ} (R : Fin 2 → ℝ) (ε : ℝ) (x : Config n) : Prop :=
  (∀ i d, |x (i, d)| < R d - ε) ∧ ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j

private def OpenPhase {n : ℕ} (R : Fin 2 → ℝ) (ε M : ℝ) : Set (Config n × Config n) :=
  {z | StrictAdm R ε z.1 ∧ ‖z.2‖ < M}

private lemma isOpen_openPhase {n : ℕ} (R : Fin 2 → ℝ) (ε M : ℝ) :
    IsOpen (OpenPhase (n := n) R ε M) := by
  have h1 : IsOpen {x : Config n | ∀ i d, |x (i, d)| < R d - ε} := by
    have heq : {x : Config n | ∀ i d, |x (i, d)| < R d - ε} =
        ⋂ (p : Fin n × Fin 2), {x : Config n | |x p| < R p.2 - ε} := by
      ext x; simp [Prod.forall]
    rw [heq]
    refine isOpen_iInter_of_finite fun p => isOpen_lt ?_ continuous_const
    exact continuous_abs.comp (EuclideanSpace.proj p).continuous
  have h2 : IsOpen {x : Config n | ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j} := by
    have heq : {x : Config n | ∀ i j, i ≠ j → ε ^ 2 < separationSq x i j} =
        ⋂ (p : {p : Fin n × Fin n // p.1 ≠ p.2}),
          {x : Config n | ε ^ 2 < separationSq x p.1.1 p.1.2} := by
      ext x; simp [Subtype.forall]
    rw [heq]
    refine isOpen_iInter_of_finite fun p => isOpen_lt continuous_const ?_
    unfold separationSq
    exact continuous_finsetSum _ fun d _ =>
      ((EuclideanSpace.proj (p.1.1, d)).continuous.sub
        (EuclideanSpace.proj (p.1.2, d)).continuous).pow 2
  exact ((h1.inter h2).preimage continuous_fst).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

private def ReachesWithVel {n : ℕ} (R : Fin 2 → ℝ) (ε T : ℝ) (x v y w_out : Config n) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 2) → ℝ) (q : Fin (m + 2) → Config n)
    (w : Fin (m + 1) → Config n),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last (m + 1)) = T ∧
    q 0 = x ∧ q (Fin.last (m + 1)) = y ∧ w 0 = v ∧ w (Fin.last m) = w_out ∧
    (∀ k : Fin (m + 1),
      q k.succ = q k.castSucc + (t k.succ - t k.castSucc) • w k ∧
        ∀ s ∈ Icc (t k.castSucc) (t k.succ),
          Admissible R ε (q k.castSucc + (s - t k.castSucc) • w k)) ∧
    ∀ k : Fin m, ∃ u : Config n,
      IsContactNormal R ε (q k.castSucc.succ) u ∧
      ⟪w k.castSucc, u⟫_ℝ ≠ 0 ∧
      (∀ u', IsContactNormal R ε (q k.castSucc.succ) u' →
        ∃ c : ℝ, u' = c • u) ∧
      w k.succ = w k.castSucc - (2 * ⟪w k.castSucc, u⟫_ℝ / ‖u‖ ^ 2) • u

private lemma reachesWithVel_to_reaches {n : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ} {x v y w : Config n}
    (h : ReachesWithVel R ε T x v y w) : Reaches R ε T x v y := by
  rcases h with ⟨m, t, q, wv, h1, h2, h3, h4, h5, h6, _, h8, h9⟩
  exact ⟨m, t, q, wv, h1, h2, h3, h4, h5, h6, h8, h9⟩

private lemma reachesWithVel_trans {n : ℕ} {R : Fin 2 → ℝ} {ε T₁ T₂ : ℝ}
    {x v y₁ w₁ y₂ w₂ : Config n}
    (h₁ : ReachesWithVel R ε T₁ x v y₁ w₁)
    (h₂ : ReachesWithVel R ε T₂ y₁ w₁ y₂ w₂) :
    ReachesWithVel R ε (T₁ + T₂) x v y₂ w₂ := by
  rcases h₁ with ⟨m₁, t₁, q₁, wv₁, hmono₁, ht0₁, htT₁, hq0₁, hqy₁, hw0₁, hwlast₁, hseg₁, hcol₁⟩
  rcases h₂ with ⟨m₂, t₂, q₂, wv₂, hmono₂, ht0₂, htT₂, hq0₂, hqy₂, hw0₂, hwlast₂, hseg₂, hcol₂⟩
  let t : Fin (m₁ + m₂ + 2) → ℝ := fun k =>
    if h : k.val ≤ m₁ then t₁ ⟨k.val, by omega⟩
    else T₁ + t₂ ⟨k.val - m₁, by omega⟩
  let q : Fin (m₁ + m₂ + 2) → Config n := fun k =>
    if h : k.val ≤ m₁ then q₁ ⟨k.val, by omega⟩
    else q₂ ⟨k.val - m₁, by omega⟩
  let wv : Fin (m₁ + m₂ + 1) → Config n := fun k =>
    if h : k.val ≤ m₁ then wv₁ ⟨k.val, by omega⟩
    else wv₂ ⟨k.val - m₁, by omega⟩
  have hT₁_gt : ∀ j : ℕ, ∀ (hj : j ≤ m₁), t₁ ⟨j, by omega⟩ < T₁ := by
    intro j hj
    rw [← htT₁]
    exact hmono₁ (Fin.lt_def.mpr (by simp; omega))
  have ht₂_pos : ∀ j : ℕ, ∀ (hj : 1 ≤ j) (hj2 : j ≤ m₂ + 1), 0 < t₂ ⟨j, by omega⟩ := by
    intro j hj hj2
    rw [← ht0₂]
    exact hmono₂ (Fin.lt_def.mpr (by simp; omega))
  refine ⟨m₁ + m₂, t, q, wv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    have hab_val : a.val < b.val := hab
    dsimp only [t]
    split_ifs with ha hb hb
    · exact hmono₁ (Fin.lt_def.mpr hab_val)
    · have h1 := hT₁_gt a.val ha
      have h2 := ht₂_pos (b.val - m₁) (by omega) (by omega)
      linarith
    · omega
    · have hlt : (⟨a.val - m₁, by omega⟩ : Fin (m₂ + 2)) < ⟨b.val - m₁, by omega⟩ :=
        Fin.lt_def.mpr (by simp; omega)
      linarith [hmono₂ hlt]
  · dsimp only [t]; simp [ht0₁]
  · dsimp only [t]
    have hnot : ¬ (m₁ + m₂ + 1 ≤ m₁) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
    have hidx : (⟨m₁ + m₂ + 1 - m₁, by omega⟩ : Fin (m₂ + 2)) = Fin.last (m₂ + 1) := by
      ext; simp; omega
    rw [hidx, htT₂]
  · dsimp only [q]; simp [hq0₁]
  · dsimp only [q]
    have hnot : ¬ (m₁ + m₂ + 1 ≤ m₁) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
    have hidx : (⟨m₁ + m₂ + 1 - m₁, by omega⟩ : Fin (m₂ + 2)) = Fin.last (m₂ + 1) := by
      ext; simp; omega
    rw [hidx, hqy₂]
  · dsimp only [wv]; simp [hw0₁]
  · dsimp only [wv]
    by_cases hm₂ : m₂ = 0
    · subst hm₂
      have hle : m₁ + 0 ≤ m₁ := by omega
      simp only [Fin.val_last, hle, ↓reduceDIte]
      have h1 : (⟨m₁ + 0, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := by ext; simp
      have h2 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h1, hwlast₁, ← hw0₂, h2, hwlast₂]
    · have hnot : ¬ (m₁ + m₂ ≤ m₁) := by omega
      simp only [Fin.val_last, hnot, ↓reduceDIte]
      have hidx : (⟨m₁ + m₂ - m₁, by omega⟩ : Fin (m₂ + 1)) = Fin.last m₂ := by
        ext; simp
      rw [hidx, hwlast₂]
  · intro k
    by_cases hk : k.val < m₁
    · have h1 : k.val ≤ m₁ := by omega
      have h2 : k.val + 1 ≤ m₁ := by omega
      have hs := hseg₁ ⟨k.val, by omega⟩
      dsimp only [t, q, wv]
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte]
      simpa [Fin.castSucc_mk, Fin.succ_mk] using hs
    · by_cases hkeq : k.val = m₁
      · have h1 : k.val ≤ m₁ := by omega
        have h2 : ¬ (k.val + 1 ≤ m₁) := by omega
        dsimp only [t, q, wv]
        simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte]
        have hs1 := hseg₁ (Fin.last m₁)
        have hs2 := hseg₂ 0
        have hk_last : (⟨k.val, by omega⟩ : Fin (m₁ + 2)) = (Fin.last m₁).castSucc := by
          ext; simp [hkeq]
        have hk_last' : (⟨k.val, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := by
          ext; simp [hkeq]
        have hk_one : (⟨k.val + 1 - m₁, by omega⟩ : Fin (m₂ + 2)) = (0 : Fin (m₂ + 1)).succ := by
          ext; simp [hkeq]
        rw [hk_last, hk_last', hk_one]
        have hstep1 : y₁ = q₁ (Fin.last m₁).castSucc + (T₁ - t₁ (Fin.last m₁).castSucc) • w₁ := by
          have := hs1.1
          rw [Fin.succ_last, hqy₁, htT₁, hwlast₁] at this
          exact this
        have hstep2 : q₂ (0 : Fin (m₂ + 1)).succ = y₁ + t₂ (0 : Fin (m₂ + 1)).succ • w₁ := by
          have := hs2.1
          simp only [Fin.castSucc_zero, hq0₂, ht0₂, sub_zero, hw0₂] at this
          exact this
        refine ⟨?_, ?_⟩
        · rw [hwlast₁, hstep2, hstep1, add_assoc, ← add_smul]
          congr 2; ring
        · intro s hs
          rw [hwlast₁]
          by_cases hsT : s ≤ T₁
          · have hmem : s ∈ Icc (t₁ (Fin.last m₁).castSucc) (t₁ (Fin.last m₁).succ) := by
              rw [Fin.succ_last, htT₁]; exact ⟨hs.1, hsT⟩
            have ha := hs1.2 s hmem
            rwa [hwlast₁] at ha
          · have hmem : s - T₁ ∈ Icc (t₂ (0 : Fin (m₂ + 1)).castSucc) (t₂ (0 : Fin (m₂ + 1)).succ) := by
              simp only [Fin.castSucc_zero, ht0₂]
              exact ⟨by linarith, by linarith [hs.2]⟩
            have ha := hs2.2 (s - T₁) hmem
            simp only [Fin.castSucc_zero, hq0₂, ht0₂, sub_zero, hw0₂] at ha
            have hpt : q₁ (Fin.last m₁).castSucc + (s - t₁ (Fin.last m₁).castSucc) • w₁ =
                y₁ + (s - T₁) • w₁ := by
              rw [hstep1, add_assoc, ← add_smul]; congr 2; ring
            rwa [hpt]
      · have h1 : ¬ (k.val ≤ m₁) := by omega
        have h2 : ¬ (k.val + 1 ≤ m₁) := by omega
        dsimp only [t, q, wv]
        simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte]
        have hs := hseg₂ ⟨k.val - m₁, by omega⟩
        have hidx0 : (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 2)) =
            (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).castSucc := rfl
        have hidx1 : (⟨k.val + 1 - m₁, by omega⟩ : Fin (m₂ + 2)) =
            (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).succ := by
          ext; simp; omega
        rw [hidx0, hidx1]
        refine ⟨?_, ?_⟩
        · have heq_t : T₁ + t₂ (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).succ -
              (T₁ + t₂ (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).castSucc) =
              t₂ (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).succ -
              t₂ (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).castSucc := by ring
          rw [heq_t]; exact hs.1
        · intro s hsmem
          have hsmem' : s - T₁ ∈ Icc (t₂ (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).castSucc)
              (t₂ (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).succ) :=
            ⟨by linarith [hsmem.1], by linarith [hsmem.2]⟩
          have heq_s : s - (T₁ + t₂ (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).castSucc) =
              (s - T₁) - t₂ (⟨k.val - m₁, by omega⟩ : Fin (m₂ + 1)).castSucc := by ring
          rw [heq_s]
          exact hs.2 (s - T₁) hsmem'
  · intro k
    by_cases hk : k.val < m₁
    · have h1 : k.val ≤ m₁ := by omega
      have h2 : k.val + 1 ≤ m₁ := by omega
      dsimp only [q, wv]
      simp only [Fin.val_succ, Fin.val_castSucc, h1, h2, ↓reduceDIte]
      simpa [Fin.castSucc_mk, Fin.succ_mk] using hcol₁ ⟨k.val, hk⟩
    · have hnot2 : ¬ (k.val + 1 ≤ m₁) := by omega
      by_cases hkeq : k.val = m₁
      · have h1 : k.val ≤ m₁ := by omega
        dsimp only [q, wv]
        simp only [Fin.val_succ, Fin.val_castSucc, h1, hnot2, ↓reduceDIte]
        have hc := hcol₂ ⟨0, by omega⟩
        have hk_last : (⟨k.val, by omega⟩ : Fin (m₁ + 1)) = Fin.last m₁ := by ext; simp [hkeq]
        have hk_one : (⟨k.val + 1 - m₁, by omega⟩ : Fin (m₂ + 2)) =
            (⟨0, by omega⟩ : Fin m₂).castSucc.succ := by ext; simp [hkeq]
        have hk_one' : (⟨k.val + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
            (⟨0, by omega⟩ : Fin m₂).succ := by ext; simp [hkeq]
        rw [hk_last, hk_one, hk_one', hwlast₁, ← hw0₂]
        simpa [Fin.castSucc_mk] using hc
      · have hnot1 : ¬ (k.val ≤ m₁) := by omega
        dsimp only [q, wv]
        simp only [Fin.val_succ, Fin.val_castSucc, hnot1, hnot2, ↓reduceDIte]
        have hc := hcol₂ ⟨k.val - m₁, by omega⟩
        have hidx1 : (⟨k.val + 1 - m₁, by omega⟩ : Fin (m₂ + 2)) =
            (⟨k.val - m₁, by omega⟩ : Fin m₂).castSucc.succ := by ext; simp; omega
        have hidx2 : (⟨k.val + 1 - m₁, by omega⟩ : Fin (m₂ + 1)) =
            (⟨k.val - m₁, by omega⟩ : Fin m₂).succ := by ext; simp; omega
        rw [hidx1, hidx2]
        simpa [Fin.castSucc_mk] using hc

private lemma reachesWithVel_trans_reaches {n : ℕ} {R : Fin 2 → ℝ} {ε T₁ T₂ : ℝ}
    {x v y₁ w₁ y₂ : Config n}
    (h₁ : ReachesWithVel R ε T₁ x v y₁ w₁)
    (h₂ : Reaches R ε T₂ y₁ w₁ y₂) :
    Reaches R ε (T₁ + T₂) x v y₂ := by
  rcases h₂ with ⟨m₂, t₂, q₂, wv₂, hmono₂, ht0₂, htT₂, hq0₂, hqy₂, hw0₂, hseg₂, hcol₂⟩
  have h₂' : ReachesWithVel R ε T₂ y₁ w₁ y₂ (wv₂ (Fin.last m₂)) :=
    ⟨m₂, t₂, q₂, wv₂, hmono₂, ht0₂, htT₂, hq0₂, hqy₂, hw0₂, rfl, hseg₂, hcol₂⟩
  exact reachesWithVel_to_reaches (reachesWithVel_trans h₁ h₂')

private lemma iterate_bad_measure_le {n : ℕ}
    {P G : Set (Config n × Config n)} (hP_meas : MeasurableSet P) (hG_meas : MeasurableSet G)
    {f : Config n × Config n → Config n × Config n} (hf_meas : Measurable f)
    (hmaps : ∀ z ∈ G, f z ∈ P)
    (hnonexp : ∀ E : Set (Config n × Config n), MeasurableSet E →
      volume (G ∩ f ⁻¹' E) ≤ volume E)
    (K : ℕ) :
    volume (P \ {z | ∀ j < K, f^[j] z ∈ G}) ≤ (K : ℝ≥0∞) * volume (P \ G) := by
  have hstep_le : ∀ j : ℕ, ∀ E : Set (Config n × Config n), MeasurableSet E →
      volume {z | (∀ i < j, f^[i] z ∈ G) ∧ f^[j] z ∈ E} ≤ volume E := by
    intro j
    induction j with
    | zero =>
      intro E _
      have heq : {z | (∀ i < 0, f^[i] z ∈ G) ∧ f^[0] z ∈ E} = E := by ext z; simp
      rw [heq]
    | succ j ih =>
      intro E hE
      set S := {z | (∀ i < j, f^[i] z ∈ G) ∧ f^[j] z ∈ E}
      have hS_meas : MeasurableSet S := by
        have heq : S = (⋂ i : Fin j, (f^[i.val]) ⁻¹' G) ∩ (f^[j]) ⁻¹' E := by
          ext z; simp only [S, mem_inter_iff, mem_iInter, mem_preimage, mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun i => h1 i.val i.isLt, h2⟩,
                 fun ⟨h1, h2⟩ => ⟨fun i hi => h1 ⟨i, hi⟩, h2⟩⟩
        rw [heq]
        exact (MeasurableSet.iInter fun (i : Fin j) => hG_meas.preimage (hf_meas.iterate i.val)).inter
          (hE.preimage (hf_meas.iterate j))
      have hsub : {z | (∀ i < j + 1, f^[i] z ∈ G) ∧ f^[j + 1] z ∈ E} ⊆ G ∩ f ⁻¹' S := by
        intro z ⟨h1, h2⟩
        refine ⟨by simpa using h1 0 (Nat.zero_lt_succ j), ?_, ?_⟩
        · intro i hi
          have := h1 (i + 1) (Nat.succ_lt_succ hi)
          rwa [Function.iterate_succ_apply] at this
        · rwa [Function.iterate_succ_apply] at h2
      exact (measure_mono hsub).trans ((hnonexp S hS_meas).trans (ih E hE))
  have hcov : P \ {z | ∀ j < K, f^[j] z ∈ G} ⊆
      ⋃ j : Fin K, {z | (∀ i < j.val, f^[i] z ∈ G) ∧ f^[j.val] z ∈ P \ G} := by
    intro z ⟨hzP, hnot⟩
    simp only [mem_ofPred_eq, not_forall] at hnot
    classical
    have hex : ∃ j : ℕ, j < K ∧ f^[j] z ∉ G := by
      rcases hnot with ⟨j, hj, hnj⟩; exact ⟨j, hj, hnj⟩
    set j0 := Nat.find hex
    have hj0_spec := Nat.find_spec hex
    rw [mem_iUnion]
    refine ⟨⟨j0, hj0_spec.1⟩, fun i hi => ?_, ?_, hj0_spec.2⟩
    · by_contra hni
      exact Nat.find_min hex hi ⟨lt_trans hi hj0_spec.1, hni⟩
    · change f^[j0] z ∈ P
      cases h : j0 with
      | zero => exact hzP
      | succ m =>
        have hm_in : f^[m] z ∈ G := by
          by_contra hnm
          have hlt : m < Nat.find hex := by omega
          exact Nat.find_min hex hlt ⟨lt_trans hlt hj0_spec.1, hnm⟩
        rw [Function.iterate_succ_apply']
        exact hmaps _ hm_in
  calc volume (P \ {z | ∀ j < K, f^[j] z ∈ G})
      ≤ volume (⋃ j : Fin K, {z | (∀ i < j.val, f^[i] z ∈ G) ∧ f^[j.val] z ∈ P \ G}) :=
        measure_mono hcov
    _ ≤ ∑ j : Fin K, volume {z | (∀ i < j.val, f^[i] z ∈ G) ∧ f^[j.val] z ∈ P \ G} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _j : Fin K, volume (P \ G) :=
        Finset.sum_le_sum fun j _ => hstep_le j.val (P \ G) (hP_meas.diff hG_meas)
    _ = (K : ℝ≥0∞) * volume (P \ G) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end Helpers

theorem main : H1 → H2 → RadialSplit.H2 := by
  intro h1 h2 n R ε T M hn hR hε hT hM
  obtain ⟨C, hC_nn, δ₀, hδ₀_pos, hone⟩ := h1 n R ε M hn hR hε hM
  set K₀ : ℕ := Nat.ceil (T / δ₀) + 1
  have hstep_pos : ∀ K : ℕ, 0 < T / ((K + K₀ : ℕ) : ℝ) := fun K =>
    div_pos hT (by positivity)
  have hstep_le : ∀ K : ℕ, T / ((K + K₀ : ℕ) : ℝ) ≤ δ₀ := by
    intro K
    rw [div_le_iff₀ (by positivity)]
    have hc : T / δ₀ ≤ (Nat.ceil (T / δ₀) : ℝ) := Nat.le_ceil _
    have hc' : T ≤ (Nat.ceil (T / δ₀) : ℝ) * δ₀ := (div_le_iff₀ hδ₀_pos).mp hc
    have hle : (Nat.ceil (T / δ₀) : ℝ) ≤ ((K + K₀ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (T / δ₀) ≤ K + K₀)
    nlinarith
  choose Gk Ψk γk hGk_meas hΨk_meas hγk_meas hGk_valid hGk_nonexp hGk_bad using
    fun K : ℕ => hone (T / ((K + K₀ : ℕ) : ℝ)) (hstep_pos K) (hstep_le K)
  let GoodK : ℕ → Set (Config n × Config n) := fun K =>
    {z | ∀ j < K + K₀, (Ψk K)^[j] z ∈ Gk K}
  have hGoodK_meas : ∀ K : ℕ, MeasurableSet (GoodK K) := by
    intro K
    have heq : GoodK K = ⋂ j : Fin (K + K₀), ((Ψk K)^[j.val]) ⁻¹' Gk K := by
      ext z; simp only [GoodK, mem_iInter, mem_preimage, mem_ofPred_eq]
      exact ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun j => (hGk_meas K).preimage ((hΨk_meas K).iterate j.val)
  let iterPos : ℕ → ℝ × (Config n × Config n) → Config n := fun K p =>
    let δ := T / ((K + K₀ : ℕ) : ℝ)
    ∑ j : Fin (K + K₀),
      Set.indicator (Ioc ((j.val : ℝ) * δ) (((j.val : ℕ) + 1 : ℝ) * δ) ×ˢ
          (univ : Set (Config n × Config n)))
        (fun q => γk K (q.1 - (j.val : ℝ) * δ, (Ψk K)^[j.val] q.2)) p
  have hiterPos_meas : ∀ K : ℕ, Measurable (iterPos K) := by
    intro K
    refine Finset.measurable_sum Finset.univ fun j _ => ?_
    refine Measurable.indicator ?_ (measurableSet_Ioc.prod MeasurableSet.univ)
    have hcomp : Measurable (fun q : ℝ × (Config n × Config n) =>
        (q.1 - (j.val : ℝ) * (T / ((K + K₀ : ℕ) : ℝ)), (Ψk K)^[j.val] q.2)) :=
      (measurable_fst.sub measurable_const).prodMk
        (((hΨk_meas K).iterate j.val).comp measurable_snd)
    exact (hγk_meas K).comp hcomp
  have hiterPos_valid : ∀ (K : ℕ) (z : Config n × Config n), z ∈ GoodK K →
      ∀ t ∈ Ioc 0 T, Reaches R ε t z.1 z.2 (iterPos K (t, z)) := by
    intro K z hz t ht
    set δ := T / ((K + K₀ : ℕ) : ℝ)
    have hδ : 0 < δ := hstep_pos K
    have hreach_iter : ∀ j : ℕ, j ≤ K + K₀ → 0 < j →
        ReachesWithVel R ε ((j : ℝ) * δ) z.1 z.2
          ((Ψk K)^[j] z).1 ((Ψk K)^[j] z).2 := by
      intro j hj hj0
      induction j with
      | zero => omega
      | succ m ih =>
        have hm_good : (Ψk K)^[m] z ∈ Gk K := hz m (by omega)
        have hstep : ReachesWithVel R ε δ ((Ψk K)^[m] z).1 ((Ψk K)^[m] z).2
            (Ψk K ((Ψk K)^[m] z)).1 (Ψk K ((Ψk K)^[m] z)).2 :=
          (hGk_valid K _ hm_good).2.1
        rw [Function.iterate_succ_apply']
        cases m with
        | zero => simpa using hstep
        | succ m' =>
          have hprev := ih (by omega) (Nat.succ_pos m')
          have htime : (((m' + 1 + 1 : ℕ) : ℝ)) * δ = (((m' + 1 : ℕ) : ℝ)) * δ + δ := by
            push_cast; ring
          rw [htime]
          exact reachesWithVel_trans hprev hstep
    have hex_j : ∃ j : Fin (K + K₀),
        t ∈ Ioc ((j.val : ℝ) * δ) (((j.val : ℕ) + 1 : ℝ) * δ) := by
      have hKδ : ((K + K₀ : ℕ) : ℝ) * δ = T := by
        dsimp only [δ]; exact mul_div_cancel₀ T (by positivity)
      have hdiv_pos : 0 < t / δ := div_pos ht.1 hδ
      have hdiv_le : t / δ ≤ ((K + K₀ : ℕ) : ℝ) := (div_le_iff₀ hδ).mpr (by linarith [ht.2])
      set m : ℕ := Nat.ceil (t / δ) - 1
      have hceil_pos : 1 ≤ Nat.ceil (t / δ) := Nat.one_le_iff_ne_zero.mpr (by
        intro h0; have : t / δ ≤ 0 := by exact_mod_cast (Nat.ceil_eq_zero.mp h0)
        linarith)
      have hceil_le : Nat.ceil (t / δ) ≤ K + K₀ := Nat.ceil_le.mpr hdiv_le
      refine ⟨⟨m, by omega⟩, ?_, ?_⟩
      · have hlt_ceil : (m : ℝ) < t / δ := Nat.lt_ceil.mp (by omega)
        exact (lt_div_iff₀ hδ).mp hlt_ceil
      · have hle_ceil : t / δ ≤ ((m + 1 : ℕ) : ℝ) := by
          have h1 : Nat.ceil (t / δ) = m + 1 := by omega
          rw [← h1]; exact Nat.le_ceil _
        have := (div_le_iff₀ hδ).mp hle_ceil
        simpa [Nat.cast_add, Nat.cast_one] using this
    rcases hex_j with ⟨j0, hj0⟩
    have hval_eq : iterPos K (t, z) =
        γk K (t - (j0.val : ℝ) * δ, (Ψk K)^[j0.val] z) := by
      unfold iterPos
      rw [Finset.sum_eq_single j0]
      · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hj0, Set.mem_univ _⟩)]
      · intro j _ hne
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨hj, _⟩
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hle : ((j.val : ℕ) + 1 : ℝ) ≤ (j0.val : ℝ) := by exact_mod_cast hlt
          have := mul_le_mul_of_nonneg_right hle hδ.le
          linarith [hj.2, hj0.1]
        · have hle : ((j0.val : ℕ) + 1 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hgt
          have := mul_le_mul_of_nonneg_right hle hδ.le
          linarith [hj.1, hj0.2]
      · intro h; exact (h (Finset.mem_univ j0)).elim
    rw [hval_eq]
    have hs_mem : t - (j0.val : ℝ) * δ ∈ Ioc 0 δ :=
      ⟨sub_pos.mpr hj0.1, by linarith [hj0.2]⟩
    have hstep_pos' := (hGk_valid K _ (hz j0.val j0.isLt)).2.2 (t - (j0.val : ℝ) * δ) hs_mem
    cases h : j0.val with
    | zero =>
      simp only [h, Nat.cast_zero, zero_mul, sub_zero, Function.iterate_zero, id_eq] at hstep_pos' ⊢
      exact hstep_pos'
    | succ m =>
      simp only [h] at hstep_pos' ⊢
      have hprev := hreach_iter (m + 1) (by omega) (Nat.succ_pos m)
      have htsum : ((m + 1 : ℕ) : ℝ) * δ + (t - ((m + 1 : ℕ) : ℝ) * δ) = t := by ring
      have hres := reachesWithVel_trans_reaches hprev hstep_pos'
      rwa [htsum] at hres
  let G : Set (Config n × Config n) := ⋃ K : ℕ, GoodK K
  have hG_meas : MeasurableSet G := MeasurableSet.iUnion hGoodK_meas
  let DisjK : ℕ → Set (Config n × Config n) := fun K => GoodK K \ ⋃ j < K, GoodK j
  have hDisjK_meas : ∀ K, MeasurableSet (DisjK K) := fun K =>
    (hGoodK_meas K).diff (MeasurableSet.biUnion (to_countable _) fun j _ => hGoodK_meas j)
  have hDisjK_pair : ∀ a b, a ≠ b → Disjoint (DisjK a) (DisjK b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro z hza hzb
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hzb.2 (mem_iUnion₂.mpr ⟨a, hlt, hza.1⟩)
    · exact hza.2 (mem_iUnion₂.mpr ⟨b, hgt, hzb.1⟩)
  have hDisjK_cover : ∀ z ∈ G, ∃ K, z ∈ DisjK K := by
    intro z hz
    classical
    have hex : ∃ K, z ∈ GoodK K := mem_iUnion.mp hz
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rw [mem_iUnion₂]; rintro ⟨j, hj, hzj⟩
    exact Nat.find_min hex hj hzj
  let partialSum : ℕ → ℝ × (Config n × Config n) → Config n := fun N p =>
    ∑ K ∈ Finset.range N, Set.indicator ((univ : Set ℝ) ×ˢ DisjK K) (iterPos K) p
  have hpartial_meas : ∀ N, Measurable (partialSum N) := fun N =>
    Finset.measurable_sum _ fun K _ =>
      (hiterPos_meas K).indicator (MeasurableSet.univ.prod (hDisjK_meas K))
  let Φ : ℝ × (Config n × Config n) → Config n := fun p =>
    limUnder atTop (fun N => partialSum N p)
  have htend : ∀ p : ℝ × (Config n × Config n),
      Tendsto (fun N => partialSum N p) atTop (𝓝 (Φ p)) := by
    intro p
    by_cases hp : p.2 ∈ G
    · obtain ⟨K0, hK0⟩ := hDisjK_cover p.2 hp
      have hev : ∀ N, K0 < N → partialSum N p = iterPos K0 p := by
        intro N hN
        unfold partialSum
        rw [Finset.sum_eq_single K0]
        · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ _, hK0⟩)]
        · intro K _ hne
          exact Set.indicator_of_notMem
            (fun h => Set.disjoint_left.mp (hDisjK_pair K K0 hne) h.2 hK0) _
        · intro h; exact (h (Finset.mem_range.mpr hN)).elim
      have hlim : Tendsto (fun N => partialSum N p) atTop (𝓝 (iterPos K0 p)) :=
        tendsto_atTop_of_eventually_const (i₀ := K0 + 1) (fun N hN => hev N (by omega))
      simpa [Φ, hlim.limUnder_eq] using hlim
    · have hev : ∀ N, partialSum N p = 0 := by
        intro N
        refine Finset.sum_eq_zero fun K _ => Set.indicator_of_notMem ?_ _
        intro h; exact hp (mem_iUnion.mpr ⟨K, h.2.1⟩)
      have hlim : Tendsto (fun N => partialSum N p) atTop (𝓝 0) := by
        simp_rw [hev]; exact tendsto_const_nhds
      simpa [Φ, hlim.limUnder_eq] using hlim
  have hΦ_meas : Measurable Φ :=
    measurable_of_tendsto_metrizable hpartial_meas (tendsto_pi_nhds.mpr htend)
  have hΦ_valid : ∀ z ∈ G, ∀ t ∈ Ioc 0 T, Reaches R ε t z.1 z.2 (Φ (t, z)) := by
    intro z hz t ht
    obtain ⟨K0, hK0⟩ := hDisjK_cover z hz
    have hev : ∀ N, K0 < N → partialSum N (t, z) = iterPos K0 (t, z) := by
      intro N hN
      unfold partialSum
      rw [Finset.sum_eq_single K0]
      · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨Set.mem_univ _, hK0⟩)]
      · intro K _ hne
        exact Set.indicator_of_notMem
          (fun h => Set.disjoint_left.mp (hDisjK_pair K K0 hne) h.2 hK0) _
      · intro h; exact (h (Finset.mem_range.mpr hN)).elim
    have hlim : Tendsto (fun N => partialSum N (t, z)) atTop (𝓝 (iterPos K0 (t, z))) :=
      tendsto_atTop_of_eventually_const (i₀ := K0 + 1) (fun N hN => hev N (by omega))
    rw [show Φ (t, z) = iterPos K0 (t, z) from hlim.limUnder_eq]
    exact hiterPos_valid K0 z hK0.1 t ht
  have hphase_null : volume (OpenPhase R ε M \ G) = 0 := by
    have hle_all : ∀ K : ℕ,
        volume (OpenPhase R ε M \ G) ≤ ENNReal.ofReal (C * T ^ 2 / ((K + K₀ : ℕ) : ℝ)) := by
      intro K
      have hsub : OpenPhase R ε M \ G ⊆ OpenPhase R ε M \ GoodK K :=
        sdiff_subset_sdiff_right (subset_iUnion GoodK K)
      have hmaps : ∀ z ∈ Gk K, Ψk K z ∈ OpenPhase R ε M := by
        intro z hz
        obtain ⟨⟨h1', h2', h3'⟩, _, _⟩ := hGk_valid K z hz
        exact ⟨⟨h1', h2'⟩, h3'⟩
      have h1' := (measure_mono hsub).trans
        (iterate_bad_measure_le (isOpen_openPhase R ε M).measurableSet (hGk_meas K)
          (hΨk_meas K) hmaps (hGk_nonexp K) (K + K₀))
      have h2' : volume (OpenPhase R ε M \ Gk K) ≤
          ENNReal.ofReal (C * (T / ((K + K₀ : ℕ) : ℝ)) ^ 2) := hGk_bad K
      calc volume (OpenPhase R ε M \ G)
          ≤ ((K + K₀ : ℕ) : ℝ≥0∞) * volume (OpenPhase R ε M \ Gk K) := h1'
        _ ≤ ((K + K₀ : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C * (T / ((K + K₀ : ℕ) : ℝ)) ^ 2) :=
            mul_le_mul' le_rfl h2'
        _ = ENNReal.ofReal (((K + K₀ : ℕ) : ℝ) * (C * (T / ((K + K₀ : ℕ) : ℝ)) ^ 2)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (C * T ^ 2 / ((K + K₀ : ℕ) : ℝ)) := by
            congr 1; field_simp [show ((K + K₀ : ℕ) : ℝ) ≠ 0 by positivity]
    by_contra hne0
    have hfin : volume (OpenPhase R ε M \ G) < ⊤ :=
      lt_of_le_of_lt (hle_all 0) ENNReal.ofReal_lt_top
    set v : ℝ := (volume (OpenPhase R ε M \ G)).toReal
    have hv_pos : 0 < v := ENNReal.toReal_pos hne0 hfin.ne
    set K2 : ℕ := Nat.ceil (2 * C * T ^ 2 / v) + 1
    have hle := hle_all K2
    have hle_real : v ≤ C * T ^ 2 / ((K2 + K₀ : ℕ) : ℝ) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hK2_big : 2 * C * T ^ 2 / v ≤ (K2 : ℝ) := by
      have hc : 2 * C * T ^ 2 / v ≤ (Nat.ceil (2 * C * T ^ 2 / v) : ℝ) := Nat.le_ceil _
      have hle' : (Nat.ceil (2 * C * T ^ 2 / v) : ℝ) ≤ (K2 : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hK2_lt : C * T ^ 2 / ((K2 + K₀ : ℕ) : ℝ) < v := by
      rw [div_lt_iff₀ (by positivity)]
      have h1' : 2 * C * T ^ 2 ≤ (K2 : ℝ) * v := (div_le_iff₀ hv_pos).mp hK2_big
      have h2' : (K2 : ℝ) + (K₀ : ℝ) = ((K2 + K₀ : ℕ) : ℝ) := by push_cast; ring
      have hK0_pos : (0 : ℝ) < (K₀ : ℝ) := by positivity
      nlinarith
    linarith
  have hbdry_null : volume ({z : Config n × Config n | Admissible R ε z.1 ∧ ‖z.2‖ < M} \ G) = 0 := by
    have hsub : {z : Config n × Config n | Admissible R ε z.1 ∧ ‖z.2‖ < M} \ G ⊆
        (OpenPhase R ε M \ G) ∪
          ({x : Config n | Admissible R ε x ∧ ¬ StrictAdm R ε x} ×ˢ (univ : Set (Config n))) := by
      intro z ⟨⟨hadm, hnorm⟩, hng⟩
      by_cases hs : StrictAdm R ε z.1
      · exact Or.inl ⟨⟨hs, hnorm⟩, hng⟩
      · exact Or.inr ⟨⟨hadm, hs⟩, trivial⟩
    refine measure_mono_null hsub (measure_union_null hphase_null ?_)
    change (volume.prod volume)
      ({x : Config n | Admissible R ε x ∧ ¬ StrictAdm R ε x} ×ˢ (univ : Set (Config n))) = 0
    rw [Measure.prod_prod,
      show volume {x : Config n | Admissible R ε x ∧ ¬ StrictAdm R ε x} = 0 from h2 n R ε,
      zero_mul]
  exact ⟨G, Φ, hG_meas, hΦ_meas, hΦ_valid, hbdry_null⟩

end FlowGlue

end

private theorem flow : OMA.R_mo_463063_R1.H2 :=
  RadialSplit.main RadialNull.solution
    (FlowGlue.main
      (StepSplit.main PairLiouville.solution TwoNearBound.solution StepFlow.solution)
      NullBoundary.solution)

private theorem flow_unique : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro r cMin cMax hr hc hcc
  obtain ⟨N, hN⟩ := flow r cMin cMax hr hc hcc
  refine ⟨N, fun n ε T hn hlo hhi hT => ?_⟩
  obtain ⟨Φ, hΦ, hR⟩ := hN (n + 2) ε T (hn.trans (Nat.le_add_right n 2)) (Nat.succ_pos _) hlo hhi hT
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [hR] with z hz y
  exact ⟨fun hy => RadialSplit.reaches_unique' hy hz, fun hy => hy ▸ hz⟩

end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H1.flow_unique
