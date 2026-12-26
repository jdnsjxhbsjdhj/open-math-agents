import OMAStatements.S_mo_416961

/-!
# Arc spaces are homotopy equivalent to path spaces, and jet projections are not proper

Source: https://mathoverflow.net/questions/416961
Credit: @Kay0k1
-/

namespace OMA.S_mo_416961

open PowerSeries MvPolynomial
open scoped PowerSeries.WithPiTopology

noncomputable section

variable {N : ℕ} {S : Set (MvPolynomial (Fin (N + 1)) ℂ)}

def evArc : C(Arcs S, Points S) where
  toFun := Quot.lift
    (fun γ => Quot.mk _ ⟨fun i => PowerSeries.constantCoeff (γ.1 i), γ.2.1, fun f hf => by
      let φ : PowerSeries ℂ →ₐ[ℂ] ℂ :=
        { (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ) with
          commutes' := fun r => by
            simp [PowerSeries.algebraMap_apply] }
      have h := comp_aeval_apply γ.1 φ f
      rw [γ.2.2 f hf, map_zero] at h
      exact h.symm⟩)
    (fun γ δ h => by
      obtain ⟨u, hu⟩ := h
      refine Quot.sound ⟨Units.map (PowerSeries.constantCoeff : PowerSeries ℂ →+* ℂ) u, fun i => ?_⟩
      simp [hu i])
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (PowerSeries.WithPiTopology.continuous_constantCoeff ℂ).comp
      ((continuous_apply i).comp continuous_subtype_val)

def constCone (v : Cone S) : ArcCone S :=
  ⟨fun i => PowerSeries.C (v.1 i), by simpa using v.2.1, fun f hf => by
    have h := comp_aeval_apply v.1 (Algebra.ofId ℂ (PowerSeries ℂ)) f
    rw [v.2.2 f hf, map_zero] at h
    exact h.symm⟩

def constArc : C(Points S, Arcs S) where
  toFun := Quot.lift (fun v => Quot.mk _ (constCone v))
    (fun v w h => by
      obtain ⟨c, hc⟩ := h
      refine Quot.sound ⟨Units.map (PowerSeries.C : ℂ →+* PowerSeries ℂ) c, fun i => ?_⟩
      simp [constCone, hc i])
  continuous_toFun := by
    refine continuous_quot_lift _ (continuous_quot_mk.comp ?_)
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (PowerSeries.WithPiTopology.continuous_C (R := ℂ)).comp
      ((continuous_apply i).comp continuous_subtype_val)

def scaleCone (s : ℂ) (γ : ArcCone S) : ArcCone S :=
  ⟨fun i => rescale s (γ.1 i), by
    have h : (fun i => PowerSeries.constantCoeff (rescale s (γ.1 i)))
        = fun i => PowerSeries.constantCoeff (γ.1 i) := by
      funext i
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
      simp
    rw [h]; exact γ.2.1,
   fun f hf => by
    let φ : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ :=
      { rescale s with
        commutes' := fun r => by
          show rescale s (algebraMap ℂ (PowerSeries ℂ) r) = algebraMap ℂ (PowerSeries ℂ) r
          ext n
          rw [coeff_rescale, PowerSeries.algebraMap_apply, PowerSeries.coeff_C]
          split_ifs with h <;> simp [h] }
    have h := comp_aeval_apply γ.1 φ f
    rw [γ.2.2 f hf, map_zero] at h
    exact h.symm⟩

def scaleArc (s : ℂ) : Arcs S → Arcs S :=
  Quot.lift (fun γ => Quot.mk _ (scaleCone s γ))
    (fun γ δ h => by
      obtain ⟨u, hu⟩ := h
      refine Quot.sound ⟨Units.map (rescale s) u, fun i => ?_⟩
      simp [scaleCone, hu i])

theorem continuous_scale :
    Continuous (fun p : unitInterval × Arcs S => scaleArc ((p.1 : ℝ) : ℂ) p.2) := by
  have hq : Topology.IsQuotientMap (Quot.mk (ArcRel S)) := isQuotientMap_quot_mk
  have h : Continuous (fun p : ArcCone S × unitInterval =>
      scaleArc ((p.2 : ℝ) : ℂ) (Quot.mk _ p.1)) := by
    show Continuous (fun p : ArcCone S × unitInterval =>
      Quot.mk (ArcRel S) (scaleCone ((p.2 : ℝ) : ℂ) p.1))
    refine continuous_quot_mk.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    rw [continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro n
    simp only [coeff_rescale]
    refine Continuous.tendsto ?_ p
    have h1 : Continuous (fun p : ArcCone S × unitInterval => ((p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
    have h2 : Continuous (fun p : ArcCone S × unitInterval => PowerSeries.coeff n (p.1.1 i)) :=
      (PowerSeries.WithPiTopology.continuous_coeff ℂ n).comp
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
    exact (h1.pow n).mul h2
  have h' := hq.continuous_lift_prod_left
    (g := fun p : Arcs S × unitInterval => scaleArc ((p.2 : ℝ) : ℂ) p.1) h
  exact h'.comp continuous_swap

theorem scale_zero (x : Arcs S) : scaleArc (((0 : unitInterval) : ℝ) : ℂ) x = constArc (evArc x) := by
  induction x using Quot.ind with
  | _ γ =>
    refine congrArg (Quot.mk _) (Subtype.ext (funext fun i => ?_))
    show rescale (((0 : unitInterval) : ℝ) : ℂ) (γ.1 i) = PowerSeries.C (PowerSeries.constantCoeff (γ.1 i))
    simp [rescale_zero]

theorem scale_one (x : Arcs S) : scaleArc (((1 : unitInterval) : ℝ) : ℂ) x = x := by
  induction x using Quot.ind with
  | _ γ =>
    refine congrArg (Quot.mk _) (Subtype.ext (funext fun i => ?_))
    show rescale (((1 : unitInterval) : ℝ) : ℂ) (γ.1 i) = γ.1 i
    simp [rescale_one]

def arcEquiv : ContinuousMap.HomotopyEquiv (Arcs S) (Points S) where
  toFun := evArc
  invFun := constArc
  left_inv :=
    ⟨{ toFun := fun p => scaleArc ((p.1 : ℝ) : ℂ) p.2
       continuous_toFun := continuous_scale
       map_zero_left := scale_zero
       map_one_left := scale_one }⟩
  right_inv := by
    have h : (evArc (S := S)).comp constArc = ContinuousMap.id _ := by
      ext x
      induction x using Quot.ind with
      | _ v =>
        refine congrArg (Quot.mk _) (Subtype.ext (funext fun i => ?_))
        show PowerSeries.constantCoeff (PowerSeries.C (v.1 i)) = v.1 i
        simp
    rw [h]

def pathEquiv (Y : Type) [TopologicalSpace Y] :
    ContinuousMap.HomotopyEquiv C(unitInterval, Y) Y where
  toFun := ⟨fun γ => γ 0, continuous_eval_const _⟩
  invFun := ⟨fun y => ContinuousMap.const _ y, ContinuousMap.continuous_const'⟩
  left_inv := by
    let m : unitInterval → C(unitInterval, unitInterval) := fun s =>
      ⟨fun x => s * x, by fun_prop⟩
    have hc : Continuous (fun p : unitInterval × C(unitInterval, Y) => p.2.comp (m p.1)) := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      show Continuous (fun q : (unitInterval × C(unitInterval, Y)) × unitInterval =>
        q.1.2 (q.1.1 * q.2))
      fun_prop
    refine ⟨{ toFun := fun p => p.2.comp (m p.1), continuous_toFun := hc,
              map_zero_left := fun γ => ?_, map_one_left := fun γ => ?_ }⟩
    · ext x
      show γ (0 * x) = γ 0
      rw [zero_mul]
    · ext x
      show γ (1 * x) = γ x
      rw [one_mul]
  right_inv := by
    have h : (⟨fun γ : C(unitInterval, Y) => γ 0, continuous_eval_const _⟩ :
        C(C(unitInterval, Y), Y)).comp
        ⟨fun y => ContinuousMap.const _ y, ContinuousMap.continuous_const'⟩
          = ContinuousMap.id _ := by
      ext y; rfl
    rw [h]

/-! jets -/

theorem taylor {n m : ℕ} (hm : 1 ≤ m) (p a : Fin n → ℂ) (f : MvPolynomial (Fin n) ℂ) :
    (PowerSeries.X : PowerSeries ℂ) ^ (m + 1) ∣
      aeval (fun i => PowerSeries.C (p i) + PowerSeries.C (a i) * PowerSeries.X ^ m) f
        - PowerSeries.C (aeval p f)
        - PowerSeries.C (∑ i, aeval p (pderiv i f) * a i) * PowerSeries.X ^ m := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    simp [PowerSeries.algebraMap_apply]
  | add f g hf hg =>
    have := dvd_add hf hg
    convert this using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X f j hf =>
    obtain ⟨d, hd⟩ := hf
    set D : ℂ := ∑ i, aeval p (pderiv i f) * a i with hD
    have hsum : ∑ i, aeval p (pderiv i (f * MvPolynomial.X j)) * a i
        = D * p j + aeval p f * a j := by
      have : ∀ i, aeval p (pderiv i (f * MvPolynomial.X j)) * a i
          = (aeval p (pderiv i f) * a i) * p j
            + (if i = j then aeval p f * a j else 0) := by
        intro i
        rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X, pderiv_X]
        by_cases h : i = j
        · subst h; simp; ring
        · simp [h, Ne.symm h]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, ← hD]
    have hsplit : (PowerSeries.X : PowerSeries ℂ) ^ m * PowerSeries.X ^ m
        = PowerSeries.X ^ (m + 1) * PowerSeries.X ^ (m - 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    refine ⟨d * (PowerSeries.C (p j) + PowerSeries.C (a j) * PowerSeries.X ^ m)
      + PowerSeries.C (D * a j) * PowerSeries.X ^ (m - 1), ?_⟩
    have hf' : aeval (fun i => PowerSeries.C (p i) + PowerSeries.C (a i) * PowerSeries.X ^ m) f
        = PowerSeries.C (aeval p f) + PowerSeries.C D * PowerSeries.X ^ m
          + PowerSeries.X ^ (m + 1) * d := by
      rw [← hd]; ring
    rw [hsum, map_mul, map_mul, aeval_X, aeval_X, hf']
    simp only [map_add, map_mul]
    linear_combination (PowerSeries.C D * PowerSeries.C (a j)) * hsplit

variable {n m : ℕ} {T : Set (MvPolynomial (Fin n) ℂ)}

def jetTable (m : ℕ) (p a : Fin n → ℂ) : Fin n → Fin (m + 1) → ℂ :=
  fun i j => (if j = 0 then p i else 0) + (if j = Fin.last m then a i else 0)

theorem jet_series (p a : Fin n → ℂ) (i : Fin n) :
    (∑ j : Fin (m + 1), PowerSeries.C (jetTable m p a i j) * PowerSeries.X ^ (j : ℕ))
      = PowerSeries.C (p i) + PowerSeries.C (a i) * PowerSeries.X ^ m := by
  simp only [jetTable, map_add, add_mul, Finset.sum_add_distrib, apply_ite (PowerSeries.C : ℂ →+* _),
    map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.val_zero,
    pow_zero, mul_one, Fin.val_last]

theorem jet_mem (hm : 1 ≤ m) (p w : Fin n → ℂ) (s : ℂ) (hp : ∀ f ∈ T, aeval p f = 0)
    (hw : ∀ f ∈ T, ∑ i, aeval p (pderiv i f) * w i = 0) :
    ∀ f ∈ T, ∀ l ≤ m, PowerSeries.coeff l (aeval (fun i => ∑ j : Fin (m + 1),
      PowerSeries.C (jetTable m p (s • w) i j) * PowerSeries.X ^ (j : ℕ)) f) = 0 := by
  intro f hf l hl
  simp only [jet_series]
  have h := taylor hm p (s • w) f
  have h0 : ∑ i, aeval p (pderiv i f) * (s • w) i = 0 := by
    have : ∑ i, aeval p (pderiv i f) * (s • w) i = s * ∑ i, aeval p (pderiv i f) * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp; ring
    rw [this, hw f hf, mul_zero]
  rw [hp f hf, h0, map_zero, zero_mul, sub_zero, sub_zero] at h
  exact PowerSeries.X_pow_dvd_iff.mp h l (by omega)

theorem fibre_noncompact (hm : 1 ≤ m) (p w : Fin n → ℂ) (hp : ∀ f ∈ T, aeval p f = 0)
    (hw : ∀ f ∈ T, ∑ i, aeval p (pderiv i f) * w i = 0) (hw0 : w ≠ 0) :
    ¬ IsCompact {c : Jets T m | ∀ i, c.1 i 0 = p i} := by
  intro hK
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
  have hi' : w i ≠ 0 := by simpa using hi
  have hc : Continuous (fun c : Jets T m => ‖c.1 i (Fin.last m)‖) :=
    continuous_norm.comp ((continuous_apply _).comp
      ((continuous_apply i).comp continuous_subtype_val))
  obtain ⟨B, hB⟩ := (hK.image hc).bddAbove
  have hlast : (Fin.last m : Fin (m + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  set s : ℂ := (((|B| + 1) / ‖w i‖ : ℝ) : ℂ) with hs
  have hmem : (⟨jetTable m p (s • w), jet_mem hm p w s hp hw⟩ : Jets T m) ∈
      {c : Jets T m | ∀ i, c.1 i 0 = p i} := by
    intro j
    simp [jetTable, hlast.symm]
  have := hB ⟨_, hmem, rfl⟩
  have e : ‖jetTable m p (s • w) i (Fin.last m)‖ = |B| + 1 := by
    have h1 : jetTable m p (s • w) i (Fin.last m) = s * w i := by simp [jetTable, hlast]
    rw [h1, norm_mul, hs, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hi')]
  simp only at this
  rw [e] at this
  have := le_abs_self B
  linarith

end

end OMA.S_mo_416961

open scoped PowerSeries.WithPiTopology


theorem OMA.solution : type_of% @OMA.S_mo_416961.main := by
  refine ⟨fun N S => ?_, fun n m S p w hm hp hw hw0 => ?_⟩
  · refine ⟨⟨OMA.S_mo_416961.arcEquiv, ?_, ?_⟩,
      ⟨OMA.S_mo_416961.pathEquiv _⟩,
      ⟨OMA.S_mo_416961.arcEquiv.trans (OMA.S_mo_416961.pathEquiv _).symm⟩⟩
    · intro γ v hv
      exact congrArg (Quot.mk _) (Subtype.ext (funext fun i => (hv i).symm))
    · intro v γ hγ
      exact congrArg (Quot.mk _) (Subtype.ext (funext fun i => (hγ i).symm))
  · have h1 := OMA.S_mo_416961.fibre_noncompact hm p w hp hw hw0
    have hclosed : IsClosed {c : OMA.S_mo_416961.Jets S m | ∀ i, c.1 i 0 = p i} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq
        ((continuous_apply 0).comp ((continuous_apply i).comp continuous_subtype_val))
        continuous_const
    refine ⟨h1, fun hc => h1 hclosed.isCompact, fun π hπ hproper => h1 ?_⟩
    have h2 := hproper.isCompact_preimage (isCompact_singleton (x := ⟨p, hp⟩))
    have e : π ⁻¹' {⟨p, hp⟩} = {c : OMA.S_mo_416961.Jets S m | ∀ i, c.1 i 0 = p i} := by
      ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, Subtype.ext_iff,
        funext_iff, hπ]
    rwa [e] at h2
