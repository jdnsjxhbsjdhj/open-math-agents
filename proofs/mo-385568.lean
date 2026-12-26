import OMAStatements.S_mo_385568
import Mathlib

namespace OMA.P_mo_385568
open MeasureTheory Filter Topology OMA.S_mo_385568

instance fact1 : Fact ((0:ℝ) < 1) := ⟨one_pos⟩

noncomputable def β : Measure Bool := (2:ENNReal)⁻¹ • (Measure.dirac true + Measure.dirac false)

lemma β_singleton (b : Bool) : β {b} = 2⁻¹ := by
  cases b <;> simp [β]

instance βprob : IsProbabilityMeasure β := ⟨by
  simp [β, ENNReal.inv_two_add_inv_two]⟩

abbrev X := (ℝ → Bool) × AddCircle (1:ℝ)

noncomputable def P : Measure (ℝ → Bool) := Measure.infinitePi (fun _ : ℝ => β)

instance Pprob : IsProbabilityMeasure P := by unfold P; infer_instance

noncomputable def μ : Measure X := P.prod volume

def T (t : ℝ) (x : X) : X := (fun r => x.1 (r + t), x.2 + (t : AddCircle (1:ℝ)))

lemma volprob : IsProbabilityMeasure (volume : Measure (AddCircle (1:ℝ))) :=
  ⟨by simp [AddCircle.measure_univ]⟩

instance μprob : IsProbabilityMeasure μ := by
  have := volprob
  unfold μ P; infer_instance

lemma shift_mp (t : ℝ) : MeasurePreserving (fun ω : ℝ → Bool => fun r => ω (r + t)) P P := by
  refine ⟨measurable_pi_lambda _ (fun r => measurable_pi_apply _), ?_⟩
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℝ => β) ((Equiv.addRight t).symm)
  unfold P
  convert h using 2
  funext ω r
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  simp

lemma T_mp (t : ℝ) : MeasurePreserving (T t) μ μ := by
  have := volprob
  exact (shift_mp t).prod (measurePreserving_add_right volume (t : AddCircle (1:ℝ)))

lemma T_add (s t : ℝ) : T (s + t) = T s ∘ T t := by
  funext x
  refine Prod.ext ?_ ?_
  · funext r; simp only [T, Function.comp]; ring_nf
  · simp only [T, Function.comp, AddCircle.coe_add]; abel

lemma T_iter (k : ℕ) (x : X) : (T 1)^[k] x = T k x := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Function.comp_apply (f := T 1), ← T_add]
    congr 1; push_cast; ring

lemma cyl (n : ℕ) (w : Fin n → Bool) :
    μ.real {x | ∀ i : Fin n, (fun x : X => x.1 0) ((T 1)^[(i : ℕ)] x) = w i} = (2⁻¹ : ℝ) ^ n := by
  classical
  have := volprob
  let I : Finset ℝ := Finset.univ.image (fun i : Fin n => ((i : ℕ) : ℝ))
  let t : ℝ → Set Bool := fun r => {b | ∀ i : Fin n, ((i : ℕ) : ℝ) = r → b = w i}
  have hset : {x | ∀ i : Fin n, (fun x : X => x.1 0) ((T 1)^[(i : ℕ)] x) = w i}
      = (Set.pi (I : Set ℝ) t) ×ˢ Set.univ := by
    ext x
    simp only [T_iter, T, zero_add, Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Set.mem_univ,
      and_true, I, t, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    constructor
    · rintro h r ⟨i, rfl⟩ j hj
      have : j = i := Fin.ext (by exact_mod_cast hj)
      subst this; exact h j
    · intro h i; exact h _ ⟨i, rfl⟩ i rfl
  have ht : ∀ i : Fin n, t ((i : ℕ) : ℝ) = {w i} := by
    intro i; ext b
    simp only [t, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · intro h; exact h i rfl
    · rintro rfl j hj
      have : j = i := Fin.ext (by exact_mod_cast hj)
      subst this; rfl
  rw [hset, measureReal_def, μ, Measure.prod_prod, measure_univ, mul_one, P,
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete), Finset.prod_image]
  · simp only [ht, β_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp
  · intro i _ j _ hij
    exact Fin.ext (by simpa using hij)

lemma entropy (n : ℕ) : joinEntropy μ (T 1) (fun x : X => x.1 0) n = n * Real.log 2 := by
  unfold joinEntropy
  simp only [cyl, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  unfold Real.negMulLog
  rw [inv_pow, Real.log_inv, Real.log_pow]
  push_cast
  field_simp

def U : Set (AddCircle (1:ℝ)) := {θ | ((AddCircle.equivIco 1 0 θ : ℝ)) < 1/2}

lemma U_meas : MeasurableSet U := by
  have : Measurable fun θ : AddCircle (1:ℝ) => ((AddCircle.equivIco 1 0 θ : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  exact measurableSet_lt this measurable_const

lemma U_shift (θ : AddCircle (1:ℝ)) : θ + ((1/2 : ℝ) : AddCircle (1:ℝ)) ∈ U ↔ θ ∉ U := by
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    show ((x + 1/2 : ℝ) : AddCircle (1:ℝ)) ∈ U ↔ ((x : ℝ) : AddCircle (1:ℝ)) ∉ U
    simp only [U, Set.mem_setOf_eq]
    erw [AddCircle.coe_equivIco_mk_apply, AddCircle.coe_equivIco_mk_apply]
    simp only [div_one, mul_one]
    have h0 := Int.fract_nonneg x
    have h1 := Int.fract_lt_one x
    by_cases hx : Int.fract x < 1/2
    · have : Int.fract (x + 1/2) = Int.fract x + 1/2 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
        rw [← Int.self_sub_floor]; ring
      rw [this]; constructor
      · intro h; linarith
      · intro h; exact absurd hx h
    · have : Int.fract (x + 1/2) = Int.fract x - 1/2 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊x⌋ + 1, ?_⟩
        rw [← Int.self_sub_floor]; push_cast; ring
      rw [this]; constructor
      · intro _; exact hx
      · intro _; linarith

lemma not_mixing (ν : Measure X) [IsProbabilityMeasure ν]
    (hν : ∀ t, MeasurePreserving (T t) ν ν) : ¬ IsMixing ν T := by
  intro hmix
  let A : Set X := Prod.snd ⁻¹' U
  have hA : MeasurableSet A := measurable_snd U_meas
  have hn : ∀ n : ℕ, T n ⁻¹' A = A := by
    intro n; ext x
    have : ((n : ℝ) : AddCircle (1:ℝ)) = 0 :=
      by
        rw [show ((n:ℝ)) = n • (1:ℝ) by simp, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
    simp [A, T, this]
  have h1 := (hmix A A hA hA).comp tendsto_natCast_atTop_atTop
  have h2 : (fun t => ν.real (A ∩ T t ⁻¹' A)) ∘ (fun n : ℕ => (n : ℝ)) = fun _ => ν.real A := by
    funext n; simp [hn n]
  rw [h2] at h1
  have e1 := tendsto_nhds_unique tendsto_const_nhds h1
  have hh : T (1/2) ⁻¹' A = Aᶜ := by
    ext x; simp only [A, T, Set.mem_preimage, Set.mem_compl_iff]; exact U_shift x.2
  have e2 : ν.real (T (1/2) ⁻¹' A) = ν.real A := by
    rw [measureReal_def, measureReal_def, (hν (1/2)).measure_preimage hA.nullMeasurableSet]
  rw [hh, measureReal_compl hA, probReal_univ] at e2
  have ha : ν.real A = 1/2 := by linarith
  rw [ha] at e1; norm_num at e1

end OMA.P_mo_385568

open OMA.P_mo_385568 MeasureTheory Filter Topology in
/-- Product of the fair-coin shift on `ℝ → Bool` (flow by translation) with the rotation of the
unit circle: the time-one map has entropy rate `log 2`, and the circle coordinate (fixed by
integer times, flipped half/half by time `1/2`) prevents mixing for every invariant measure. -/
theorem OMA.solution : type_of% @OMA.S_mo_385568.main := by
  refine ⟨X, inferInstance, μ, T, μprob, ⟨?_, T_add, T_mp⟩, ⟨fun x => x.1 0, ?_, ?_⟩, ?_, ?_⟩
  · funext x; simp [T]
  · exact (measurable_pi_apply 0).comp measurable_fst
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [entropy]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  · intro ν hν hmp
    exact not_mixing ν hmp
  · intro S hS hinv hS0
    have hfin : μ S ≠ ⊤ := measure_ne_top μ S
    have : IsProbabilityMeasure ((μ S)⁻¹ • μ.restrict S) :=
      ⟨by simp [Measure.restrict_apply MeasurableSet.univ, ENNReal.inv_mul_cancel hS0 hfin]⟩
    refine not_mixing _ (fun t => ⟨(T_mp t).measurable, ?_⟩)
    have h := (T_mp t).restrict_preimage hS
    rw [hinv t] at h
    rw [Measure.map_smul, h.map_eq]
