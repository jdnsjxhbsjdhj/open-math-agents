import OMAReductions.R_arxiv_2411_07234_R1_H2_R1_H2_R1

-- Credit: @bigdegenenergy
-- Adapted from OpenAI, openai/math revision 3344da59991ed94f9ba711217b29c1d760badfa6.
-- Distributed under Apache-2.0. License: https://www.apache.org/licenses/LICENSE-2.0.

namespace OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1

noncomputable section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped Topology BigOperators ComplexConjugate

private def wordEntropy {X B : Type*} [MeasurableSpace X] [Fintype B]
    (μ : Measure X) (F : ℕ → X → B) (n : ℕ) : ℝ :=
  ∑ w : Fin n → B, let p := μ.real {x | (fun j : Fin n => F j.val x) = w};
                    -p * Real.log p


private abbrev ArrayAt (I X : Type) (n : ℕ) := (Fin n → I) → X

private def ArrayLaw {I X : Type} [Fintype I] [MeasurableSpace X]
    (T : X ≃ᵐ X) (μ : Measure X) (L : ∀ n, ProbabilityMeasure (ArrayAt I X n)) : Prop :=
  ((L 0 : Measure (ArrayAt I X 0)).map (fun y => y Fin.elim0) = μ) ∧
  (∀ n, MeasurePreserving (fun (y : ArrayAt I X n) w => T (y w)) (L n : Measure _) (L n : Measure _)) ∧
  (∀ n (a : Fin (n + 1)) i,
    (L (n + 1) : Measure _).map (fun (y : ArrayAt I X (n + 1)) (w : Fin n → I) => y (a.insertNth i w)) = (L n : Measure (ArrayAt I X n))) ∧
  (∀ n (J : Finset I), J ≠ Finset.univ →
    (L (n + 1) : Measure _).map (fun (y : ArrayAt I X (n + 1)) (j : J) (w : Fin n → I) =>
      y ((Fin.last n).insertNth j.val w)) = Measure.pi (fun _ : J => (L n : Measure (ArrayAt I X n))))

/-- The weak array laws preserve uniform correlation lower bounds. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (X : Type)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : X ≃ₜ X) (d : ℕ → I → ℕ) (μ : ProbabilityMeasure X),
    MeasurePreserving T μ μ →
    (∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X, (∀ j, MeasurableSet (s j)) →
      Tendsto (fun r => (μ : Measure X) (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j)))) →
    ∀ (f : I → C(X, ℝ)) (δ : ℝ),
    (∀ r, δ ≤ ∫ x, ∏ j, f j ((T^[d r j]) x) ∂(μ : Measure X)) →
    ∃ L : ∀ n, ProbabilityMeasure (ArrayAt I X n),
      ArrayLaw T.toMeasurableEquiv μ L ∧
      δ ≤ ∫ y : ArrayAt I X 1, ∏ j, f j (y (fun _ => j)) ∂(L 1 : Measure (ArrayAt I X 1))


private def ProjectiveFamily {Y L : Type} [MeasurableSpace Y] [AddCommGroup L]
    (η : Measure Y) (χ : L → Y → ℂ) : Prop :=
  (∀ l, AEStronglyMeasurable (χ l) η) ∧
  (∀ l, ∀ᵐ y ∂η, ‖χ l y‖ = 1) ∧
  (χ 0 =ᵐ[η] fun _ => 1) ∧
  (∀ l l', ∃ c : ℂ, ‖c‖ = 1 ∧
    (fun y => χ l y * χ l' y) =ᵐ[η] (fun y => c * χ (l + l') y)) ∧
  (∀ l, l ≠ 0 → ∫ y, χ l y ∂η = 0)

/-- A single fibre with a nonvanishing mean absolute orbit coefficient. -/
private def OrbitWitness {X B : Type} [MeasurableSpace X] (μ : Measure X)
    (T : X ≃ᵐ X) (b : X → B) (v : B → ℝ) : Prop :=
  ∃ (Y : Type) (mY : MeasurableSpace Y),
    letI := mY
    ∃ (η : Measure Y) (x : Y → X), IsProbabilityMeasure η ∧ MeasurePreserving x η μ ∧
    ∃ (L : Type) (gL : AddCommGroup L),
      letI := gL
      ∃ (χ : L → Y → ℂ) (G : L ≃ₗ[ℤ] L) (l : L),
        ProjectiveFamily η χ ∧
        ¬ Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N,
          ‖∫ y, (v (b ((T^[n]) (x y))) : ℂ) * conj (χ ((G ^ n) l) y) ∂η‖)
          atTop (𝓝 0)

/-- A nonzero correlation in the initial array laws gives an orbit witness. -/
def H2 : Prop :=
  ∀ (I X : Type) [Fintype I] [DecidableEq I] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (T : X ≃ᵐ X)
    (L : ∀ n, ProbabilityMeasure (ArrayAt I X n))
    (μ : Measure X) [IsProbabilityMeasure μ],
    ArrayLaw T μ L →
    MeasurePreserving T μ μ →
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) →
    3 ≤ Fintype.card I →
    ∀ (B : Type) [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
      (b : X → B), Measurable b → ∀ v : B → ℝ,

    ∀ (i : I) (f : I → X → ℝ),
    (∀ j, Measurable (f j)) → (∀ j x, |f j x| ≤ 1) →
    (∀ x, f i x = v (b x)) →
    (∫ y : ArrayAt I X 1, ∏ j, f j (y (fun _ => j)) ∂(L 1 : Measure (ArrayAt I X 1))) ≠ 0 →
    OrbitWitness μ T b v

/-- Mixing and zero entropy rule out an orbit witness for a centered symbol. -/
def H3 : Prop :=
  ∀ (X B : Type) [MeasurableSpace X] [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X ≃ᵐ X), MeasurePreserving T μ μ →
    (∀ s t : Set X, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s * μ t))) →
    ∀ (b : X → B), Measurable b → ∀ v : B → ℝ,
    (∫ x, v (b x) ∂μ) = 0 →
    Tendsto (fun n : ℕ => wordEntropy μ (fun m x => b ((T^[m]) x)) n / n) atTop (𝓝 0) →
    ¬ OrbitWitness μ T b v


section
variable {Ω : Type*} [MeasurableSpace Ω]
private def timeMap (T : Ω ≃ᵐ Ω) (n : ℤ) : Ω → Ω :=
  ⇑((T.toEquiv : Equiv.Perm Ω) ^ n)
lemma timeMap_zero (T : Ω ≃ᵐ Ω) : timeMap T 0 = id := by
  simp [timeMap]
lemma timeMap_add (T : Ω ≃ᵐ Ω) (m n : ℤ) : timeMap T (m+n) = timeMap T m ∘ timeMap T n := by
  simp only [timeMap,zpow_add,Equiv.Perm.coe_mul]
lemma timeMap_nat (T : Ω ≃ᵐ Ω) (n : ℕ) : timeMap T n = (T : Ω → Ω)^[n] := by
  simp only [timeMap,zpow_natCast,Equiv.Perm.coe_pow,MeasurableEquiv.coe_toEquiv]
lemma timeMap_neg_nat (T : Ω ≃ᵐ Ω) (n : ℕ) : timeMap T (-(n:ℤ)) = (T.symm : Ω → Ω)^[n] := by
  simp only [timeMap,zpow_neg,zpow_natCast,←inv_pow,Equiv.Perm.coe_pow]
  rfl
lemma timeMap_measurable (T : Ω ≃ᵐ Ω) (n : ℤ) : Measurable (timeMap T n) := by
  induction n using Int.negInduction with
  | nat n => rw [timeMap_nat]; exact T.measurable.iterate n
  | neg _ n => rw [timeMap_neg_nat]; exact T.symm.measurable.iterate n
end

section
variable {Ω B : Type*} [MeasurableSpace Ω] [Fintype B]
    [MeasurableSpace B] [MeasurableSingletonClass B]
private def randomEntropy (μ : Measure Ω) (F : Ω → B) : ℝ :=
  ∑ w : B, let p := μ.real (F ⁻¹' {w}); -p * Real.log p

lemma randomEntropy_measurePreserving (μ : Measure Ω) {Υ : Type*} [MeasurableSpace Υ]
    (ν : Measure Υ) {T : Ω → Υ} (hT : MeasurePreserving T μ ν)
    (F : Υ → B) (hF : Measurable F) :
    randomEntropy μ (F ∘ T) = randomEntropy ν F := by
  unfold randomEntropy
  congr 1
  funext w
  change (let p := μ.real (T ⁻¹' F ⁻¹' {w}); -p * Real.log p) =
    (let p := ν.real (F ⁻¹' {w}); -p * Real.log p)
  rw [hT.measureReal_preimage (hF (measurableSet_singleton w)).nullMeasurableSet]
end
section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [TopologicalSpace A] [BorelSpace A]

private def fullShift : (ℤ → A) ≃ₜ (ℤ → A) where
  toFun x q := x (q+1)
  invFun x q := x (q-1)
  left_inv x := by funext q; simp
  right_inv x := by funext q; simp
  continuous_toFun := continuous_pi fun _ => continuous_apply _
  continuous_invFun := continuous_pi fun _ => continuous_apply _

omit [MeasurableSpace A] [BorelSpace A] in
lemma fullShift_iterate (n : ℕ) (x : ℤ → A) (q : ℤ) :
    (fullShift^[n]) x q = x (q+n) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change (fullShift^[n]) x (q+1) = _
    rw [ih]
    congr 1
    push_cast
    ring

private def symbolicCode (T : Ω ≃ᵐ Ω) (a : Ω → A) : Ω → (ℤ → A) :=
  fun x q => a (timeMap T q x)

omit [TopologicalSpace A] [BorelSpace A] in
lemma symbolicCode_measurable (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a) :
    Measurable (symbolicCode T a) := measurable_pi_lambda _ fun q => ha.comp (timeMap_measurable T q)

omit [MeasurableSpace A] [BorelSpace A] in
lemma symbolicCode_time (T : Ω ≃ᵐ Ω) (a : Ω → A) (n : ℕ) (x : Ω) :
    symbolicCode T a (timeMap T n x) = (fullShift^[n]) (symbolicCode T a x) := by
  funext q
  rw [fullShift_iterate]
  exact congrArg a (congrFun (timeMap_add T q n).symm x)

variable [SecondCountableTopology A]
lemma symbolicShift_preserving (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (a : Ω → A) (ha : Measurable a) :
    MeasurePreserving fullShift (μ.map (symbolicCode T a)) (μ.map (symbolicCode T a)) := by
  refine ⟨fullShift.continuous.measurable,?_⟩
  rw [Measure.map_map fullShift.continuous.measurable (symbolicCode_measurable T a ha)]
  have he : fullShift ∘ symbolicCode T a = symbolicCode T a ∘ T := by
    funext x
    simpa only [Function.comp_apply,timeMap_nat,Function.iterate_one] using (symbolicCode_time T a 1 x).symm
  rw [he,←Measure.map_map (symbolicCode_measurable T a ha) T.measurable,hT.map_eq]

omit [SecondCountableTopology A] [TopologicalSpace A] [BorelSpace A] in
lemma symbolicCode_preserving (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a) :
    MeasurePreserving (symbolicCode T a) μ (μ.map (symbolicCode T a)) :=
  ⟨symbolicCode_measurable T a ha,rfl⟩

lemma symbolicShift_mixing (μ : Measure Ω) (T : Ω ≃ᵐ Ω)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (a : Ω → A) (ha : Measurable a) :
    ∀ s t : Set (ℤ → A), MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ.map (symbolicCode T a) (s ∩ (fullShift^[n]) ⁻¹' t)) atTop
        (𝓝 (μ.map (symbolicCode T a) s * μ.map (symbolicCode T a) t)) := by
  intro s t hs ht
  have hc := symbolicCode_measurable T a ha
  have h := hmix (symbolicCode T a ⁻¹' s) (symbolicCode T a ⁻¹' t) (hc hs) (hc ht)
  rw [Measure.map_apply hc hs,Measure.map_apply hc ht]
  convert h using 1
  funext n
  rw [Measure.map_apply hc (hs.inter ((fullShift.continuous.iterate n).measurable ht))]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_inter_iff]
  rw [←symbolicCode_time,timeMap_nat]

lemma symbolicCode_rectangles {I : Type*} [Fintype I]
    (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a)
    (d : I → ℕ) (s : I → Set (ℤ → A)) (hs : ∀ i, MeasurableSet (s i)) :
    μ.map (symbolicCode T a) (⋂ i, (fullShift^[d i]) ⁻¹' s i) =
      μ (⋂ i, (T^[d i]) ⁻¹' (symbolicCode T a ⁻¹' s i)) := by
  rw [Measure.map_apply (symbolicCode_measurable T a ha)
    (MeasurableSet.iInter fun i => (fullShift.continuous.iterate (d i)).measurable (hs i))]
  congr 1
  ext x
  simp only [Set.mem_preimage,Set.mem_iInter]
  simp_rw [←symbolicCode_time,timeMap_nat]

omit [SecondCountableTopology A] [TopologicalSpace A] [BorelSpace A] in
lemma symbolicCode_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a)
    (f : (ℤ → A) → E) (hf : AEStronglyMeasurable f (μ.map (symbolicCode T a))) :
    (∫ x, f x ∂μ.map (symbolicCode T a)) = ∫ x, f (symbolicCode T a x) ∂μ :=
  integral_map (symbolicCode_measurable T a ha).aemeasurable hf

variable [Fintype A] [MeasurableSingletonClass A]
lemma symbolicCode_entropy {B : Type*} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω ≃ᵐ Ω) (a : Ω → A) (ha : Measurable a)
    (b : A → B) (n : ℕ) :
    randomEntropy (μ.map (symbolicCode T a)) (fun x : ℤ → A => fun i : Fin n => b ((fullShift^[i.val]) x 0)) =
      randomEntropy μ (fun x => fun i : Fin n => b (a (timeMap T i.val x))) := by
  let : IsProbabilityMeasure (μ.map (symbolicCode T a)) := (fun mapMeasurable => (Measure.isProbabilityMeasure_map_iff mapMeasurable).mpr inferInstance) (symbolicCode_measurable T a ha).aemeasurable
  have hb : Measurable (fun x : ℤ → A => fun i : Fin n => b ((fullShift^[i.val]) x 0)) :=
    measurable_pi_lambda _ fun i => (measurable_of_finite b).comp
      ((measurable_pi_apply 0).comp (fullShift.continuous.iterate i.val).measurable)
  have h := randomEntropy_measurePreserving μ (μ.map (symbolicCode T a))
    (symbolicCode_preserving μ T a ha) _ hb
  simpa [Function.comp_def,fullShift_iterate,symbolicCode] using h.symm
end

section
open MeasureTheory Filter TopologicalSpace
open scoped Topology BigOperators
variable {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]

theorem finite_alphabet_no_witness (hbuild : H1) (hwitness : H2) (hcancel : H3) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    {A B : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (a : Ω → A) (ha : Measurable a) (b : A → B)
    (v : B → ℝ) (hcenter : ∫ x, v (b (a x)) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => randomEntropy μ
        (fun x => fun i : Fin n => b (a ((T^[i.val]) x))) / n) atTop (𝓝 0))
    (i : I) (f : I → A → ℝ) (hb : ∀ j z, |f j z| ≤ 1)
    (hi : ∀ z, f i z = v (b z)) (δ : ℝ) (hδ : 0 < δ)
    (hc : ∀ r, δ ≤ ∫ x, ∏ j, f j (a ((T^[d r j]) x)) ∂μ) : False := by
  let X := ℤ → A
  let C : Ω → X := symbolicCode T a
  have hC : Measurable C := symbolicCode_measurable T a ha
  let : IsProbabilityMeasure (μ.map C) := (fun mapMeasurable => (Measure.isProbabilityMeasure_map_iff mapMeasurable).mpr inferInstance) hC.aemeasurable
  let ν : ProbabilityMeasure X := ⟨μ.map C,inferInstance⟩
  let S : X ≃ₜ X := fullShift
  let F : I → C(X,ℝ) := fun j => ⟨fun x => f j (x 0),
    (continuous_of_discreteTopology (f := f j)).comp (continuous_apply 0)⟩
  have hp : MeasurePreserving S ν ν := symbolicShift_preserving μ T hT a ha
  have hr : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => (ν : Measure X) (⋂ j : J, (S^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (ν : Measure X) (s j))) := by
    intro J hJ s hs
    have hh := hrect J hJ (fun j => C ⁻¹' s j) (fun j => hC (hs j))
    convert hh using 1
    · funext r
      exact symbolicCode_rectangles μ T a ha _ s hs
    · congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact Measure.map_apply hC (hs j)
  have hctr : ∫ x : X, v (b (x 0)) ∂(ν : Measure X) = 0 := by
    change (∫ x : ℤ → A, v (b (x 0)) ∂μ.map C) = 0
    have hm : AEStronglyMeasurable (fun x : ℤ → A => v (b (x 0))) (μ.map C) :=
      (((measurable_of_finite v).comp ((measurable_of_finite b).comp (measurable_pi_apply 0))).aestronglyMeasurable)
    rw [integral_map hC.aemeasurable hm]
    change (∫ x, v (b (a (timeMap T 0 x))) ∂μ) = 0
    simpa only [timeMap_zero,id_eq] using hcenter
  have hent : Tendsto (fun n : ℕ => wordEntropy (ν : Measure X)
      (fun m x => b ((S^[m]) x 0)) n / n) atTop (𝓝 0) := by
    convert hH using 1
    funext n
    congr 1
    change randomEntropy (μ.map C) (fun x => fun j : Fin n => b ((S^[j.val]) x 0)) = _
    simpa only [timeMap_nat] using symbolicCode_entropy μ T a ha b n
  have hcor : ∀ r, δ ≤ ∫ x, ∏ j, F j ((S^[d r j]) x) ∂(ν : Measure X) := by
    intro r
    change δ ≤ ∫ x : X, ∏ j, f j ((S^[d r j]) x 0) ∂μ.map C
    have hm : AEStronglyMeasurable (fun x : X => ∏ j, f j ((S^[d r j]) x 0)) (μ.map C) := by
      apply Continuous.aestronglyMeasurable
      exact continuous_finsetProd Finset.univ fun j _ =>
        (continuous_of_discreteTopology (f := f j)).comp
          ((continuous_apply 0).comp (S.continuous.iterate (d r j)))
    rw [integral_map hC.aemeasurable hm]
    convert hc r using 1
    apply integral_congr_ae
    filter_upwards with x
    apply Finset.prod_congr rfl
    intro j _
    change f j ((fullShift^[d r j]) (symbolicCode T a x) 0) = _
    rw [fullShift_iterate,zero_add]
    change f j (a (timeMap T (d r j) x)) = _
    rw [timeMap_nat]
  obtain ⟨base, hbase, hpos⟩ := hbuild I X S d ν hp hr F δ hcor

  have hb' : Measurable (fun x : X => b (x 0)) :=
    (measurable_of_finite b).comp (measurable_pi_apply 0)
  have hm := symbolicShift_mixing μ T hmix a ha
  have hbad : (∫ y : ArrayAt I X 1, ∏ j, F j (y (fun _ => j)) ∂(base 1 : Measure _)) ≠ 0 :=
    ne_of_gt (hδ.trans_le hpos)
  exact hcancel X B (ν : Measure X) S.toMeasurableEquiv hp hm _ hb' v hctr hent
    (hwitness I X S.toMeasurableEquiv base (ν : Measure X) hbase hp hm hk B _ hb' v i
      (fun j x => F j x) (fun j => (F j).continuous.measurable)
      (fun j x => hb j (x 0)) (fun x => hi (x 0)) hbad)

end

section
open Filter
open scoped Topology
lemma exists_signed_subsequence {x : ℕ → ℝ} (hx : ¬Tendsto x atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ σ : ℝ, |σ| = 1 ∧ ∃ u : ℕ → ℕ,
      StrictMono u ∧ ∀ n, ε ≤ σ*x (u n) := by
  have hh : ¬∀ ε > (0:ℝ), ∀ᶠ n in atTop, |x n| < ε := by
    intro h
    apply hx
    exact Metric.tendsto_nhds.mpr (by simpa only [Real.dist_eq,sub_zero] using h)
  push Not at hh
  obtain ⟨ε,hε,he⟩ := hh
  have hf : ∃ᶠ n in atTop, ε ≤ x n ∨ x n ≤ -ε := by
    simpa only [not_lt,le_abs,le_neg] using he
  rcases frequently_or_distrib.mp hf with hp | hn
  · obtain ⟨u,hu,hp⟩ := extraction_of_frequently_atTop hp
    exact ⟨ε,hε,1,by norm_num,u,hu,fun n => by simpa using hp n⟩
  · obtain ⟨u,hu,hn⟩ := extraction_of_frequently_atTop hn
    exact ⟨ε,hε,-1,by norm_num,u,hu,fun n => by have := hn n; linarith⟩
end

section
open MeasureTheory Filter
open scoped Topology BigOperators
variable {Ω : Type*} {I : Type} [MeasurableSpace Ω] [Fintype I] [DecidableEq I]

lemma prod_sign_one (i : I) (σ : ℝ) (z : I → ℝ) :
    (∏ j, (if j=i then σ else 1)*z j) = σ*∏ j, z j := by
  rw [Finset.prod_mul_distrib]
  simp

theorem finite_alphabet_correlation_zero (hbuild : H1) (hwitness : H2) (hcancel : H3) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
    (hmix : ∀ s t : Set Ω, MeasurableSet s → MeasurableSet t →
      Tendsto (fun n : ℕ => μ (s ∩ (T^[n]) ⁻¹' t)) atTop (𝓝 (μ s*μ t)))
    (hk : 3 ≤ Fintype.card I) (d : ℕ → I → ℕ)
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set Ω,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun r => μ (⋂ j : J, (T^[d r j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, μ (s j))))
    {A B : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (a : Ω → A) (ha : Measurable a) (b : A → B)
    (v : B → ℝ) (hcenter : ∫ x, v (b (a x)) ∂μ = 0)
    (hH : Tendsto (fun n : ℕ => randomEntropy μ
        (fun x => fun i : Fin n => b (a ((T^[i.val]) x))) / n) atTop (𝓝 0))
    (i : I) (f : I → A → ℝ) (hb : ∀ j z, |f j z| ≤ 1) (hi : ∀ z, f i z = v (b z)) :
    Tendsto (fun r => ∫ x, ∏ j, f j (a ((T^[d r j]) x)) ∂μ) atTop (𝓝 0) := by
  by_contra hn
  obtain ⟨δ,hδ,σ,hσ,u,hu,hpos⟩ := exists_signed_subsequence hn
  let F : I → A → ℝ := fun j z => (if j=i then σ else 1)*f j z
  apply finite_alphabet_no_witness hbuild hwitness hcancel μ T hT hmix hk (fun r => d (u r))
    (fun J hJ s hs => (hrect J hJ s hs).comp hu.tendsto_atTop) a ha b
    (fun z => σ*v z) ?_ hH i F ?_ ?_ δ hδ ?_
  · rw [integral_const_mul,hcenter,mul_zero]
  · intro j z
    dsimp [F]
    rw [abs_mul]
    split_ifs <;> simpa only [hσ,abs_one,one_mul] using hb j z
  · intro z
    simp [F,hi]
  · intro r
    change δ ≤ ∫ x, ∏ j, (if j=i then σ else 1)*f j (a ((T^[d (u r) j]) x)) ∂μ
    simp_rw [prod_sign_one]
    rw [integral_const_mul]
    exact hpos r
end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1.H2 := by
  intro hbuild hwitness hcancel Ω I _ _ _ μ _ T hT hmix hk d hrect A B _ _ _ _ _ _ _ _ _ _ a ha b v hc hH i f hf hi
  exact finite_alphabet_correlation_zero hbuild hwitness hcancel μ T hT hmix hk d hrect a ha b v hc hH i f hf hi

end
end OMA.R_arxiv_2411_07234_R1_H2_R1_H2_R1_H2_R1
