import OMAReductions.R_mo_452181_R1_H1_R1_H3_R1_H1_R1
/- Adapted from the public wp-rokhlin-s.R1.H2.R1.H3.R1.H1.R1.H1 result and the OpenAI Rokhlin formalization
   at commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. -/
/- Adapted from OpenAI, openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
Apache-2.0. The construction is weakInitialLaws in OAI.Dynamics.MultipleMixing.WeakLimits. -/
namespace RecoveryRokhlin
noncomputable section
open MeasureTheory Filter TopologicalSpace
open scoped Topology

abbrev Arr (I X : Type*) (n : ℕ) := (Fin n → I) → X

def amap {I X : Type*} (f : X → X) (n : ℕ) : Arr I X n → Arr I X n := fun y v => f (y v)

def plane {I X : Type*} (n : ℕ) (a : Fin (n + 1)) (i : I) : Arr I X (n + 1) → Arr I X n :=
  fun y v => y (a.insertNth i v)

def planes {I X : Type*} (n : ℕ) (J : Finset I) : Arr I X (n + 1) → J → Arr I X n :=
  fun y j => plane n (Fin.last n) j y

def U : Ultrafilter ℕ := Ultrafilter.of atTop

variable {I X : Type*} [TopologicalSpace X]

def firstDuplicate (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) : Arr I X n → Arr I X (n+1) :=
  fun y v => (T^[d (v 0)]) (y (fun j => v j.succ))

lemma continuous_firstDuplicate (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) :
    Continuous (firstDuplicate T d n) :=
  continuous_pi fun _ => (T.continuous.iterate _).comp (continuous_apply _)

lemma continuous_array_amap {f : X → X} (hf : Continuous f) (n : ℕ) :
    Continuous (amap (I := I) f n) :=
  continuous_pi fun _ => hf.comp (continuous_apply _)

lemma continuous_array_plane (n : ℕ) (a : Fin (n+1)) (i : I) :
    Continuous (plane (X := X) n a i) := continuous_pi fun _ => continuous_apply _

lemma continuous_array_planes (n : ℕ) (J : Finset I) :
    Continuous (planes (X := X) n J) := continuous_pi fun _ => continuous_array_plane _ _ _

lemma plane_firstDuplicate_zero (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) (i : I) :
    plane n 0 i ∘ firstDuplicate T d n = amap (T^[d i]) n := by
  funext y v
  simp [plane,firstDuplicate,amap,Fin.insertNth_zero']

lemma plane_firstDuplicate_succ (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ)
    (a : Fin (n+1)) (i : I) :
    plane (n+1) a.succ i ∘ firstDuplicate T d (n+1) =
      firstDuplicate T d n ∘ plane n a i := by
  funext y v
  conv_lhs => simp only [Function.comp_apply,plane,firstDuplicate]
  rw [← Fin.cons_self_tail v,Fin.insertNth_succ_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

lemma planes_firstDuplicate_succ (T : X ≃ₜ X) (d : I → ℕ) (n : ℕ) (J : Finset I) :
    planes (n+1) J ∘ firstDuplicate T d (n+1) =
      (fun z j => firstDuplicate T d n (z j)) ∘ planes n J := by
  funext y j
  exact congrFun (plane_firstDuplicate_succ T d n (Fin.last n) j) y

lemma firstDuplicate_amap (T : X ≃ₜ X) (k : I → ℕ) (m n : ℕ) :
    amap (T^[m]) (n+1) ∘ firstDuplicate T k n = firstDuplicate T k n ∘ amap (T^[m]) n := by
  funext y v
  exact Function.Commute.iterate_iterate_self _ _ _ _

section ContinuousPush
variable {A B C : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]

def continuousPush (f : A → B) (hf : Continuous f) (μ : ProbabilityMeasure A) : ProbabilityMeasure B :=
  μ.map hf.measurable.aemeasurable

lemma continuousPush_comp (f : A → B) (hf : Continuous f) (g : B → C) (hg : Continuous g)
    (μ : ProbabilityMeasure A) :
    continuousPush g hg (continuousPush f hf μ) = continuousPush (g ∘ f) (hg.comp hf) μ :=
  Subtype.ext (Measure.map_map hg.measurable hf.measurable)

lemma probability_pi_tendsto_of_rectangles {J : Type*} [Fintype J] [SecondCountableTopology A]
    (ρ : ℕ → ProbabilityMeasure (J → A)) (μ : J → ProbabilityMeasure A)
    (h : ∀ s : J → Set A, (∀ i, MeasurableSet (s i)) →
      Tendsto (fun n => (ρ n : Measure (J → A)) (Set.pi Set.univ s)) atTop
        (𝓝 (∏ i, (μ i : Measure A) (s i)))) :
    Tendsto ρ atTop (𝓝 (ProbabilityMeasure.pi μ)) := by
  apply isPiSystem_pi.tendsto_probabilityMeasure_of_tendsto_of_mem
  · rintro _ ⟨s,hs,rfl⟩
    exact MeasurableSet.univ_pi fun i => hs i trivial
  · intro u hu x hx
    obtain ⟨s,hs,hsub⟩ := isOpen_pi_iff'.mp hu x hx
    refine ⟨Set.pi Set.univ s,⟨s,fun i _ => (hs i).1.measurableSet,rfl⟩,?_,hsub⟩
    exact set_pi_mem_nhds Set.finite_univ fun i _ => (hs i).1.mem_nhds (hs i).2
  · rintro _ ⟨s,hs,rfl⟩
    have hh := h s (fun i => hs i trivial)
    rw [← Measure.pi_pi] at hh
    exact (ENNReal.tendsto_toNNReal (measure_ne_top _ _)).comp hh
end ContinuousPush

variable [Fintype I] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
variable (T : X ≃ₜ X) (d : ℕ → I → ℕ) (μ : ProbabilityMeasure X)

lemma mc : Measurable fun x : X => fun _ : Fin 0 → I => x := measurable_pi_lambda _ fun _ => measurable_id

def weakArrayLaw : (n : ℕ) → ProbabilityMeasure (Arr I X n)
  | 0 => continuousPush (fun x _ => x) (continuous_pi fun _ => continuous_id) μ
  | n+1 => (U.map (fun b => continuousPush (firstDuplicate T (d b) n)
      (continuous_firstDuplicate T (d b) n) (weakArrayLaw n))).lim

lemma weakArrayLaw_tendsto (n : ℕ) :
    Tendsto (fun b => continuousPush (firstDuplicate T (d b) n)
      (continuous_firstDuplicate T (d b) n) (weakArrayLaw T d μ n)) U
      (𝓝 (weakArrayLaw T d μ (n+1))) :=
  (U.map _).le_nhds_lim

lemma lim_eq {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [T2Space (ProbabilityMeasure Z)] {n : ℕ} {g : Arr I X (n+1) → Z} (hg : Continuous g)
    {F : ℕ → ProbabilityMeasure Z} {ν : ProbabilityMeasure Z} (hF : Tendsto F U (𝓝 ν))
    (he : ∀ b, continuousPush g hg (continuousPush (firstDuplicate T (d b) n)
      (continuous_firstDuplicate T (d b) n) (weakArrayLaw T d μ n)) = F b) :
    continuousPush g hg (weakArrayLaw T d μ (n+1)) = ν :=
  tendsto_nhds_unique (((ProbabilityMeasure.continuous_map hg).tendsto _).comp
    (weakArrayLaw_tendsto T d μ n)) (hF.congr fun b => (he b).symm)

lemma weakArrayLaw_invariant (hμ : MeasurePreserving T μ μ) (m n : ℕ) :
    continuousPush (amap (T^[m]) n) (continuous_array_amap (T.continuous.iterate m) n)
      (weakArrayLaw T d μ n) = weakArrayLaw T d μ n := by
  induction n with
  | zero =>
    exact Subtype.ext ((Measure.map_map (continuous_array_amap (T.continuous.iterate m) 0).measurable
      mc).trans (MeasurePreserving.comp ⟨mc, rfl⟩ (hμ.iterate m)).map_eq)
  | succ n ih =>
    refine lim_eq T d μ _ (weakArrayLaw_tendsto T d μ n) fun b => ?_
    simp only [continuousPush_comp, firstDuplicate_amap]
    rw [←continuousPush_comp (amap (T^[m]) n) (continuous_array_amap (T.continuous.iterate m) n)
      (firstDuplicate T (d b) n) (continuous_firstDuplicate T (d b) n),ih]

lemma weakArrayLaw_consistent (hμ : MeasurePreserving T μ μ) (n : ℕ)
    (a : Fin (n+1)) (i : I) :
    continuousPush (plane n a i) (continuous_array_plane n a i) (weakArrayLaw T d μ (n+1)) =
      weakArrayLaw T d μ n := by
  have h0 (n : ℕ) : continuousPush (plane n 0 i) (continuous_array_plane n 0 i)
      (weakArrayLaw T d μ (n+1)) = weakArrayLaw T d μ n :=
    lim_eq T d μ _ tendsto_const_nhds fun b => by
      simpa only [continuousPush_comp,plane_firstDuplicate_zero] using
        weakArrayLaw_invariant T d μ hμ (d b i) n
  induction n with
  | zero => exact Fin.cases (h0 0) (fun a => a.elim0) a
  | succ n ih =>
    refine Fin.cases (h0 _) (fun a => lim_eq T d μ _ (weakArrayLaw_tendsto T d μ n) fun b => ?_) a
    simp only [continuousPush_comp,plane_firstDuplicate_succ]
    rw [←continuousPush_comp (plane n a i) (continuous_array_plane n a i)
      (firstDuplicate T (d b) n) (continuous_firstDuplicate T (d b) n),ih a]

lemma weakArrayLaw_proper
    (hrect : ∀ J : Finset I, J ≠ Finset.univ → ∀ s : J → Set X,
      (∀ j, MeasurableSet (s j)) → Tendsto
        (fun b => (μ : Measure X) (⋂ j : J, (T^[d b j]) ⁻¹' s j)) atTop
        (𝓝 (∏ j : J, (μ : Measure X) (s j))))
    (n : ℕ) (J : Finset I) (hJ : J ≠ Finset.univ) :
    continuousPush (planes n J) (continuous_array_planes n J) (weakArrayLaw T d μ (n+1)) =
      ProbabilityMeasure.pi (fun _ : J => weakArrayLaw T d μ n) := by
  induction n with
  | zero =>
    refine lim_eq T d μ _ ((probability_pi_tendsto_of_rectangles _ _ fun s hs => ?_).mono_left
      (Ultrafilter.of_le atTop)) fun b => rfl
    convert hrect J hJ (fun j => (fun x _ => x) ⁻¹' s j) (fun j => mc (hs j)) using 1
    · ext b
      simp only [weakArrayLaw, continuousPush_comp]
      exact (ProbabilityMeasure.map_apply' _ _ (MeasurableSet.univ_pi hs)).trans (congrArg _ (by
        ext x
        exact ⟨fun h => Set.mem_iInter.2 fun j => h j trivial, fun h j _ => Set.mem_iInter.1 h j⟩))
    · exact congrArg _ (Finset.prod_congr rfl fun j _ => Measure.map_apply mc (hs j))
  | succ n ih =>
    refine lim_eq T d μ _ (((ProbabilityMeasure.continuous_pi (α := fun _ : J => Arr I X (n+1))).tendsto _).comp
      (tendsto_pi_nhds.mpr fun _ : J => weakArrayLaw_tendsto T d μ n)) fun b => ?_
    simp only [continuousPush_comp,planes_firstDuplicate_succ]
    rw [←continuousPush_comp (planes n J) (continuous_array_planes n J)
      (fun z j => firstDuplicate T (d b) n (z j))
      (continuous_pi fun j => (continuous_firstDuplicate T (d b) n).comp (continuous_apply j)),ih]
    exact Subtype.ext (Measure.pi_map_pi fun _ => (continuous_firstDuplicate T (d b) n).measurable.aemeasurable)

end
end RecoveryRokhlin

section
open RecoveryRokhlin MeasureTheory Filter
open scoped Topology

theorem OMA.solution : OMA.R_mo_452181_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro X I _ _ _ _ _ _ _ _ μ _ S hp d hr f δ hc
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let ν : ProbabilityMeasure X := ⟨μ,inferInstance⟩
  refine ⟨weakArrayLaw S d ν, (Measure.map_map (measurable_pi_apply _) mc).trans Measure.map_id,
    fun n => ⟨(continuous_array_amap (I := I) S.continuous n).measurable,
      congrArg Subtype.val (weakArrayLaw_invariant S d ν hp 1 n)⟩,
    fun n a i => congrArg Subtype.val (weakArrayLaw_consistent S d ν hp n a i),
    fun n J hJ => congrArg Subtype.val (weakArrayLaw_proper S d ν hr n J hJ), ?_⟩
  let F : C(Arr I X 1,ℝ) := ⟨fun y => ∏ i, f i (y fun _ => i),
    continuous_finsetProd _ (fun i _ => (f i).continuous.comp (continuous_apply _))⟩
  refine ge_of_tendsto ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _ |>.comp
    (weakArrayLaw_tendsto S d ν 0)) (Eventually.of_forall fun b => ?_)
  change δ ≤ ∫ y, F y ∂(((ν : Measure X).map (fun x _ => x)).map (firstDuplicate S (d b) 0))
  rw [Measure.map_map (continuous_firstDuplicate S (d b) 0).measurable mc,
    integral_map ((continuous_firstDuplicate S (d b) 0).measurable.comp mc).aemeasurable
      F.continuous.measurable.aestronglyMeasurable]
  exact hc b

end
