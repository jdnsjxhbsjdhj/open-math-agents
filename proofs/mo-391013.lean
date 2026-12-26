import OMAStatements.S_mo_391013

open OMA.S_mo_391013
open MeasureTheory Set Function
open scoped ENNReal

namespace OMA.P_mo_391013

noncomputable section

section Balance

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
  (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]

def trivial (H : Subgroup G) : H →* (ℂ →ₗ[ℂ] ℂ) := 1

lemma integrated_trivial (φ : Hecke H) (w : ℂ) :
    integrated ν (trivial H) φ w = (∫ h : H, φ h ∂ν) * w := by
  classical
  unfold integrated
  rw [finsum_eq_single _ w]
  · simp [trivial, smul_eq_mul]
  · intro v hv
    simp [trivial, Ne.symm hv]

lemma integral_rightAction (φ : Hecke H) (f r : Hecke G)
    (hr : ∀ g, r g = rightAction ν φ f g) :
    (∫ g : G, r g ∂μ) = (∫ h : H, φ h ∂ν) * (∫ g : G, f g ∂μ) := by
  let F : H → G → ℂ := fun h g => φ h * f ((h : G) * g)
  have hc : Continuous F.uncurry :=
    (φ.property.1.continuous.comp continuous_fst).mul
      (f.property.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_snd))
  let invChange : H × G → H × G := fun p => (p.1, (p.1 : G)⁻¹ * p.2)
  have hcont : Continuous invChange :=
    continuous_fst.prodMk (((continuous_subtype_val.comp continuous_fst).inv).mul continuous_snd)
  have hcs : HasCompactSupport F.uncurry := by
    refine HasCompactSupport.intro ((φ.property.2.prod f.property.2).image hcont) ?_
    intro p hp
    by_contra hz
    apply hp
    have hn : φ p.1 * f ((p.1 : G) * p.2) ≠ 0 := hz
    refine ⟨(p.1, (p.1 : G) * p.2), ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩, ?_⟩
    · exact left_ne_zero_of_mul hn
    · exact right_ne_zero_of_mul hn
    · simp [invChange]
  calc
    (∫ g : G, r g ∂μ) = ∫ g : G, (∫ h : H, F h g ∂ν) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall hr)
    _ = ∫ h : H, (∫ g : G, F h g ∂μ) ∂ν :=
      (integral_integral_swap_of_hasCompactSupport hc hcs).symm
    _ = _ := by
      simp only [F, integral_const_mul, integral_mul_left_eq_self, integral_mul_const]

def integrate : Hecke G →ₗ[ℂ] ℂ where
  toFun f := ∫ g : G, f g ∂μ
  map_add' f r :=
    integral_add (f.property.1.continuous.integrable_of_hasCompactSupport f.property.2)
      (r.property.1.continuous.integrable_of_hasCompactSupport r.property.2)
  map_smul' c f := integral_const_mul c (fun g => f g)

def balancedIntegral : Hecke G →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ :=
  (LinearMap.mul ℂ ℂ).comp (integrate μ)

lemma integral_balanced : IsBalanced ν (trivial H) (balancedIntegral μ) := by
  intro φ f r w hr
  change (∫ g : G, r g ∂μ) * w = (∫ g : G, f g ∂μ) * integrated ν (trivial H) φ w
  rw [integral_rightAction μ ν φ f r hr, integrated_trivial]
  ring

lemma obstruction {ν : Measure (⊤ : Subgroup G)} [ν.IsHaarMeasure]
    (C : Comparison ν (trivial (⊤ : Subgroup G))) (t : G) (f r : Hecke G)
    (hr : ∀ g, r g = f (g * t)) :
    (∫ g : G, r g ∂μ) = ∫ g : G, f g ∂μ := by
  have hin : CompactInduced (⊤ : Subgroup G) (trivial (⊤ : Subgroup G))
      (C.generate f (1 : ℂ)) := by
    have hmem : C.generate f (1 : ℂ) ∈ (pureSpan C.generate : Set (G → ℂ)) :=
      (generator C.generate f (1 : ℂ)).property
    rw [C.range_eq] at hmem
    exact hmem
  have hconst (g : G) : C.generate f (1 : ℂ) (g * t) = C.generate f (1 : ℂ) g := by
    simpa [trivial, mul_assoc] using hin.1 ⟨g * t * g⁻¹, Subgroup.mem_top _⟩ g
  have hEq : generator C.generate r (1 : ℂ) = generator C.generate f (1 : ℂ) :=
    Subtype.ext (funext fun g => (C.equivariant t f r (1 : ℂ) hr g).trans (hconst g))
  obtain ⟨L, hL, _⟩ := C.universal ℂ (balancedIntegral μ) (integral_balanced μ ν)
  simpa [hL, balancedIntegral, integrate] using congrArg L hEq

end Balance

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Q := ℚ_[2]
abbrev N := Multiplicative Q
abbrev Z := Multiplicative ℤ

lemma two_ne : (2 : Q) ≠ 0 := by norm_num

def scale (n : Z) : MulAut N where
  toFun x := Multiplicative.ofAdd ((2 : Q) ^ n.toAdd * x.toAdd)
  invFun x := Multiplicative.ofAdd ((2 : Q) ^ (-n.toAdd) * x.toAdd)
  left_inv x := by
    change (2 : Q) ^ (-n.toAdd) * ((2 : Q) ^ n.toAdd * x.toAdd) = x.toAdd
    rw [← mul_assoc, ← zpow_add₀ two_ne, neg_add_cancel, zpow_zero, one_mul]
  right_inv x := by
    change (2 : Q) ^ n.toAdd * ((2 : Q) ^ (-n.toAdd) * x.toAdd) = x.toAdd
    rw [← mul_assoc, ← zpow_add₀ two_ne, add_neg_cancel, zpow_zero, one_mul]
  map_mul' x y := by
    change (2 : Q) ^ n.toAdd * (x.toAdd + y.toAdd) =
      (2 : Q) ^ n.toAdd * x.toAdd + (2 : Q) ^ n.toAdd * y.toAdd
    rw [mul_add]

def scaling : Z →* MulAut N where
  toFun := scale
  map_one' := by
    ext x
    change (2 : Q) ^ (0 : ℤ) * x.toAdd = x.toAdd
    rw [zpow_zero, one_mul]
  map_mul' n m := by
    ext x
    change (2 : Q) ^ (n.toAdd + m.toAdd) * x.toAdd =
      (2 : Q) ^ n.toAdd * ((2 : Q) ^ m.toAdd * x.toAdd)
    rw [zpow_add₀ two_ne, mul_assoc]

def Aff := SemidirectProduct N Z scaling

instance : Group Aff := inferInstanceAs (Group (SemidirectProduct N Z scaling))

def coords : Aff ≃ Q × ℤ where
  toFun x := (x.left.toAdd, x.right.toAdd)
  invFun p := ⟨Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance : TopologicalSpace Aff := TopologicalSpace.induced coords inferInstance

def chart : Aff ≃ₜ Q × ℤ :=
  { coords with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr (by
      change Continuous (coords ∘ coords.symm)
      simpa using (continuous_id : Continuous (id : Q × ℤ → Q × ℤ))) }

instance : T2Space Aff := chart.symm.t2Space
instance : LocallyCompactSpace Aff := chart.locallyCompactSpace_iff.mpr inferInstance
instance : TotallyDisconnectedSpace Aff := chart.symm.totallyDisconnectedSpace

lemma continuous_coord₁ : Continuous (fun x : Aff => x.left.toAdd) :=
  continuous_fst.comp chart.continuous

lemma continuous_coord₂ : Continuous (fun x : Aff => x.right.toAdd) :=
  continuous_snd.comp chart.continuous

lemma continuous_pow_two : Continuous (fun n : ℤ => (2 : Q) ^ n) :=
  continuous_of_discreteTopology

instance : IsTopologicalGroup Aff where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p : Aff × Aff =>
      (p.1.left.toAdd + (2 : Q) ^ p.1.right.toAdd * p.2.left.toAdd,
        p.1.right.toAdd + p.2.right.toAdd))
    exact ((continuous_coord₁.comp continuous_fst).add
      ((continuous_pow_two.comp (continuous_coord₂.comp continuous_fst)).mul
        (continuous_coord₁.comp continuous_snd))).prodMk
      ((continuous_coord₂.comp continuous_fst).add (continuous_coord₂.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : Aff =>
      ((2 : Q) ^ (-x.right.toAdd) * (-x.left.toAdd), -x.right.toAdd))
    exact ((continuous_pow_two.comp continuous_coord₂.neg).mul continuous_coord₁.neg).prodMk
      continuous_coord₂.neg

instance : MeasurableSpace Aff := borel Aff
instance : BorelSpace Aff := ⟨rfl⟩

def ballSlice (c : ℝ) : Set Aff :=
  chart ⁻¹' (Metric.closedBall (0 : Q) c ×ˢ ({0} : Set ℤ))

lemma mem_slice (c : ℝ) (x : Aff) :
    x ∈ ballSlice c ↔ ‖x.left.toAdd‖ ≤ c ∧ x.right.toAdd = 0 := by
  change (x.left.toAdd, x.right.toAdd) ∈ Metric.closedBall (0 : Q) c ×ˢ ({0} : Set ℤ) ↔ _
  simp [dist_zero_right]

lemma clopen_slice {c : ℝ} (hc : 0 < c) : IsClopen (ballSlice c) :=
  ⟨(Metric.isClosed_closedBall.prod isClosed_singleton).preimage chart.continuous,
    ((IsUltrametricDist.isOpen_closedBall _ hc.ne').prod (isOpen_discrete _)).preimage
      chart.continuous⟩

lemma compact_slice (c : ℝ) : IsCompact (ballSlice c) :=
  chart.isCompact_preimage.mpr ((isCompact_closedBall _ _).prod isCompact_singleton)

def K : OpenSubgroup Aff where
  carrier := ballSlice 1
  isOpen' := (clopen_slice zero_lt_one).2
  one_mem' := by
    rw [mem_slice]
    change ‖(0 : Q)‖ ≤ 1 ∧ (0 : ℤ) = 0
    simp
  mul_mem' {a b} ha hb := by
    rcases (mem_slice 1 a).mp ha with ⟨ha₁, ha₂⟩
    rcases (mem_slice 1 b).mp hb with ⟨hb₁, hb₂⟩
    refine (mem_slice 1 (a * b)).mpr ⟨?_, ?_⟩
    · change ‖a.left.toAdd + (2 : Q) ^ a.right.toAdd * b.left.toAdd‖ ≤ 1
      rw [ha₂, zpow_zero, one_mul]
      exact (Padic.nonarchimedean _ _).trans (max_le ha₁ hb₁)
    · change a.right.toAdd + b.right.toAdd = 0
      simp [ha₂, hb₂]
  inv_mem' {a} ha := by
    rcases (mem_slice 1 a).mp ha with ⟨ha₁, ha₂⟩
    refine (mem_slice 1 a⁻¹).mpr ⟨?_, ?_⟩
    · change ‖(2 : Q) ^ (-a.right.toAdd) * (-a.left.toAdd)‖ ≤ 1
      simpa [ha₂] using ha₁
    · change -a.right.toAdd = 0
      simp [ha₂]

def topChart : (⊤ : Subgroup Aff) ≃ₜ Aff :=
  { toFun := Subtype.val
    invFun := fun x => ⟨x, Subgroup.mem_top x⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }

instance : LocallyCompactSpace (⊤ : Subgroup Aff) :=
  topChart.locallyCompactSpace_iff.mpr inferInstance

lemma trivial_smooth : Smooth (⊤ : Subgroup Aff) (trivial (⊤ : Subgroup Aff)) := by
  intro w
  refine ⟨K.comap (⊤ : Subgroup Aff).subtype continuous_subtype_val, ?_, ?_⟩
  · exact topChart.isCompact_preimage.mpr (compact_slice 1)
  · intro h
    rfl

def t : Aff := ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩

lemma norm_two_inv : ‖(2 : Q)⁻¹‖ = 2 := by
  have h : ‖(2 : Q)‖ = (2 : ℝ)⁻¹ := Padic.norm_p (p := 2)
  rw [norm_inv, h, inv_inv]

lemma mul_coord₁ (a b : Aff) :
    (a * b).left.toAdd = a.left.toAdd + (2 : Q) ^ a.right.toAdd * b.left.toAdd := rfl

lemma mul_coord₂ (a b : Aff) :
    (a * b).right.toAdd = a.right.toAdd + b.right.toAdd := rfl

lemma inv_coord₁ (a : Aff) :
    a⁻¹.left.toAdd = (2 : Q) ^ (-a.right.toAdd) * (-a.left.toAdd) := rfl

lemma inv_coord₂ (a : Aff) : a⁻¹.right.toAdd = -a.right.toAdd := rfl

lemma t_coord₁ : t.left.toAdd = 0 := rfl

lemma t_coord₂ : t.right.toAdd = 1 := rfl

lemma conjugate_mem (x : Aff) :
    t⁻¹ * x * t ∈ ballSlice 1 ↔ x ∈ ballSlice (1 / 2) := by
  simp only [mem_slice, mul_coord₁, mul_coord₂, inv_coord₁, inv_coord₂, t_coord₁, t_coord₂,
    neg_zero, mul_zero, zero_add, add_zero, zpow_neg, zpow_one, norm_mul, norm_two_inv]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by omega⟩

def testFunction : Hecke Aff := by
  classical
  have hc := clopen_slice (c := 1) zero_lt_one
  refine ⟨Set.indicator (ballSlice 1) (fun _ => 1), ?_, ?_⟩
  · exact (LocallyConstant.charFn ℂ hc).isLocallyConstant
  · refine HasCompactSupport.intro (compact_slice 1) ?_
    intro x hx
    exact Set.indicator_of_notMem hx _

def translate (f : Hecke Aff) (g : Aff) : Hecke Aff :=
  ⟨fun x => f (x * g), f.property.1.comp_continuous (continuous_mul_const g),
    f.property.2.comp_homeomorph (Homeomorph.mulRight g)⟩

lemma integral_indicator_eq (μ : Measure Aff) {s : Set Aff} (hs : MeasurableSet s) :
    (∫ x : Aff, s.indicator (fun _ => (1 : ℂ)) x ∂μ) = (μ.real s : ℂ) := by
  simp [integral_indicator_const (1 : ℂ) hs]

lemma integral_test_ne (μ : Measure Aff) [μ.IsHaarMeasure] :
    (∫ x : Aff, translate testFunction t x ∂μ) ≠ ∫ x : Aff, testFunction x ∂μ := by
  classical
  let S := ballSlice (1 / 2)
  let U := ballSlice 1
  have hs : IsClopen S := clopen_slice (by norm_num)
  have hu : IsClopen U := clopen_slice zero_lt_one
  have hsub : S ⊆ U := fun x hx => by
    rw [show U = ballSlice 1 from rfl, mem_slice]
    rcases (mem_slice _ x).mp hx with ⟨hx₁, hx₂⟩
    exact ⟨by linarith, hx₂⟩
  have hne : (U \ S).Nonempty := by
    refine ⟨⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd 0⟩, ?_, ?_⟩
    · exact (mem_slice _ _).mpr (by simp)
    · intro hx
      have hh := ((mem_slice _ _).mp hx).1
      change ‖(1 : Q)‖ ≤ (1 / 2 : ℝ) at hh
      norm_num at hh
  have hpos : 0 < μ (U \ S) := (hu.2.sdiff hs.1).measure_pos μ hne
  have hU : μ U < ∞ := (compact_slice 1).measure_lt_top
  have hS : μ S < ∞ := (measure_mono hsub).trans_lt hU
  have hlt : μ S < μ U := by
    by_contra! h
    simpa [measure_sdiff hsub hs.1.measurableSet.nullMeasurableSet hS.ne, tsub_eq_zero_of_le h]
      using hpos
  have hreal : μ.real S < μ.real U := (ENNReal.toReal_lt_toReal hS.ne hU.ne).mpr hlt
  have hcalc :
      (∫ x : Aff, translate testFunction t x ∂μ) = (μ.real S : ℂ) := by
    rw [← integral_mul_left_eq_self (fun x : Aff => translate testFunction t x) t⁻¹]
    rw [← integral_indicator_eq μ hs.1.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    change U.indicator (fun _ => (1 : ℂ)) (t⁻¹ * x * t) = S.indicator (fun _ => 1) x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem ((conjugate_mem x).mpr hx), indicator_of_mem hx]
    · rw [indicator_of_notMem (fun h => hx ((conjugate_mem x).mp h)), indicator_of_notMem hx]
  rw [hcalc]
  change (μ.real S : ℂ) ≠ ∫ x : Aff, U.indicator (fun _ => (1 : ℂ)) x ∂μ
  rw [integral_indicator_eq μ hu.1.measurableSet]
  exact fun h => hreal.ne (by exact_mod_cast h)

end

end OMA.P_mo_391013

open OMA.P_mo_391013 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391013.main) := by
  intro h
  let μ : Measure Aff := Measure.haar
  let ν : Measure (⊤ : Subgroup Aff) := Measure.haar
  obtain ⟨C, _⟩ := h Aff (⊤ : Subgroup Aff) isClosed_univ μ ν
  exact integral_test_ne μ
    (obstruction μ (C ℂ (trivial (⊤ : Subgroup Aff)) trivial_smooth) t
      testFunction (translate testFunction t) (fun _ => rfl))
