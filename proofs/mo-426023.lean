import OMAStatements.S_mo_426023
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_426023 unitInterval Topology MeasureTheory

lemma pd_eq {F : E → E} (hF : ContDiff ℝ 1 F) (j k : Fin 3) (p : E) :
    HasDerivAt (fun s : ℝ => F (p + s • Pi.single j 1) k) (fderiv ℝ F p (Pi.single j 1) k) 0 := by
  have h1 : HasFDerivAt F (fderiv ℝ F p) (p + (0:ℝ) • (Pi.single j 1 : E)) := by
    have := (hF.differentiable (by norm_num) p).hasFDerivAt
    simpa using this
  have h2 : HasDerivAt (fun s : ℝ => p + s • (Pi.single j 1 : E)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single j 1 : E)).const_add p
  exact (hasDerivAt_pi.1 (h1.comp_hasDerivAt (0:ℝ) h2)) k

lemma form_comb {u v : Pairs} (hu : IsForm u) (hv : IsForm v) (a b : ℝ) :
    IsForm (a • u + b • v) := by
  have e : lift (a • u + b • v).1 = fun p => a • lift u.1 p + b • lift v.1 p := rfl
  have hpd : ∀ j k p, pd (lift (a • u + b • v).1) j k p
      = a * pd (lift u.1) j k p + b * pd (lift v.1) j k p := by
    intro j k p
    have h1 := pd_eq hu.1 j k p
    have h2 := pd_eq hv.1 j k p
    unfold pd
    rw [h1.deriv, h2.deriv]
    exact ((h1.const_mul a).add (h2.const_mul b)).deriv
  refine ⟨?_, fun p => ?_⟩
  · rw [e]
    exact (hu.1.const_smul a).add (hv.1.const_smul b)
  · have e2 : lift (a • u + b • v).2 p = a • lift u.2 p + b • lift v.2 p := rfl
    rw [e2, hu.2, hv.2]
    unfold curl
    simp only [hpd]
    ext i
    fin_cases i <;> simp <;> ring

lemma form_add {u v : Pairs} (hu : IsForm u) (hv : IsForm v) (b : ℝ) : IsForm (u + b • v) := by
  simpa using form_comb hu hv 1 b

lemma wedge_exp (u v : Pairs) (r : ℝ) (m : T3) : wedge (u + r • v) (u + r • v) m
    = wedge u u m + r * ((wedge u v m + wedge v u m) + r * wedge v v m) := by
  simp [wedge]; ring

lemma wedge_cont {X : Type*} [TopologicalSpace X] {f g : X → Pairs} {h : X → T3}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => wedge (f x) (g x) (h x) := by
  have h1 : ∀ i, Continuous fun x => (f x).1 (h x) i := fun i =>
    (continuous_apply i).comp ((continuous_fst.comp hf).eval hh)
  have h2 : ∀ i, Continuous fun x => (g x).2 (h x) i := fun i =>
    (continuous_apply i).comp ((continuous_snd.comp hg).eval hh)
  unfold wedge
  exact (((h1 0).mul (h2 0)).add ((h1 1).mul (h2 1))).add ((h1 2).mul (h2 2))

lemma unif (u g : C(I, Pairs)) (h : ∀ s, IsLin (u s) (g s)) : ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ r : ℝ, |r| < t₀ → ∀ s m, 0 < (wedge (u s) (g s) m + wedge (g s) (u s) m)
      + r * wedge (g s) (g s) m := by
  have key : ∀ᶠ r : ℝ in 𝓝 0, ∀ x ∈ (Set.univ : Set (I × T3)),
      0 < (wedge (u x.1) (g x.1) x.2 + wedge (g x.1) (u x.1) x.2)
      + r * wedge (g x.1) (g x.1) x.2 := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hu : Continuous fun z : ℝ × (I × T3) => u z.2.1 := by fun_prop
    have hg : Continuous fun z : ℝ × (I × T3) => g z.2.1 := by fun_prop
    have hm : Continuous fun z : ℝ × (I × T3) => z.2.2 := by fun_prop
    have hc := ((wedge_cont hu hg hm).add (wedge_cont hg hu hm)).add
      (continuous_fst.mul (wedge_cont hg hg hm))
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simpa using (h x.1).2 x.2
  obtain ⟨e, he, H⟩ := Metric.eventually_nhds_iff.1 key
  exact ⟨e, he, fun r hr s m => H (by simpa using hr) (s, m) trivial⟩

lemma pos_of {u v : Pairs} (hu : IsFoliation u) (hv : IsLin u v) {r : ℝ} (hr : 0 < r)
    (h : ∀ m, 0 < (wedge u v m + wedge v u m) + r * wedge v v m) : IsPos (u + r • v) :=
  ⟨form_add hu.1 hv.1 r, fun m => by
    rw [wedge_exp, hu.2.2 m, zero_add]; exact mul_pos hr (h m)⟩

lemma neg_of {u v : Pairs} (hu : IsFoliation u) (hv : IsLin u v) {r : ℝ} (hr : 0 < r)
    (h : ∀ m, 0 < (wedge u v m + wedge v u m) + (-r) * wedge v v m) : IsNeg (u - r • v) := by
  have e : u - r • v = u + (-r) • v := by rw [neg_smul, sub_eq_add_neg]
  rw [e]
  exact ⟨form_add hu.1 hv.1 (-r), fun m => by
    rw [wedge_exp, hu.2.2 m, zero_add]; exact mul_neg_of_neg_of_pos (by linarith) (h m)⟩

lemma part1 (u v : Pairs) (hu : IsFoliation u) (hv : IsLin u v) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ → IsPos (u + t • v) ∧ IsNeg (u - t • v) := by
  obtain ⟨t₀, h0, H⟩ := unif (ContinuousMap.const _ u) (ContinuousMap.const _ v) (fun _ => hv)
  exact ⟨t₀, h0, fun t ht ht' => ⟨pos_of hu hv ht (H t (by rwa [abs_of_pos ht]) 0),
    neg_of hu hv ht (H (-t) (by rwa [abs_neg, abs_of_pos ht]) 0)⟩⟩

lemma lin_convex (u : Pairs) : Convex ℝ {v | IsLin u v} := by
  intro v hv w hw a b ha hb hab
  refine ⟨form_comb hv.1 hw.1 a b, fun m => ?_⟩
  have e : wedge u (a • v + b • w) m + wedge (a • v + b • w) u m
      = a * (wedge u v m + wedge v u m) + b * (wedge u w m + wedge w u m) := by
    simp [wedge]; ring
  rw [e]
  have h1 := hv.2 m
  have h2 := hw.2 m
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    subst this; simpa using h2
  · have := mul_pos ha h1
    have := mul_nonneg hb h2.le
    linarith

lemma lin_open (u : C(I, Pairs)) (s : I) (v : Pairs) (h : IsLin (u s) v) :
    ∀ᶠ y in 𝓝 s, IsLin (u y) v := by
  have key : ∀ᶠ y in 𝓝 s, ∀ m ∈ (Set.univ : Set T3), 0 < wedge (u y) v m + wedge v (u y) m := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun m _ => ?_
    have hu : Continuous fun z : I × T3 => u z.1 := by fun_prop
    have hc := (wedge_cont hu (continuous_const (y := v)) continuous_snd).add
      (wedge_cont (continuous_const (y := v)) hu continuous_snd)
    exact hc.continuousAt.eventually (lt_mem_nhds (h.2 m))
  exact key.mono fun y hy => ⟨h.1, fun m => hy m trivial⟩

lemma part2 (u : C(I, Pairs)) (hu : ∀ s, IsFoliation (u s)) (hl : ∀ s, ∃ v, IsLin (u s) v)
    (v₀ v₁ : Pairs) (h0 : IsLin (u 0) v₀) (h1 : IsLin (u 1) v₁) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t t' : ℝ, 0 < t → t < t₀ → 0 < t' → t' < t₀ →
        JoinedIn {w | IsPos w} (u 0 + t • v₀) (u 1 + t' • v₁) ∧
        JoinedIn {w | IsNeg w} (u 0 - t • v₀) (u 1 - t' • v₁) := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun s : I => {v | IsLin (u s) v} ∩ ({v | s = 0 → v = v₀} ∩ {v | s = 1 → v = v₁}))
    (fun s => by
      refine (lin_convex _).inter (Convex.inter ?_ ?_)
      · intro v hv w hw a b _ _ hab hs
        rw [hv hs, hw hs, ← add_smul, hab, one_smul]
      · intro v hv w hw a b _ _ hab hs
        rw [hv hs, hw hs, ← add_smul, hab, one_smul])
    (fun s => by
      by_cases hs0 : s = 0
      · subst hs0
        refine ⟨v₀, ?_⟩
        filter_upwards [lin_open u 0 v₀ h0, isOpen_ne.mem_nhds (zero_ne_one (α := I))] with y h h'
        exact ⟨h, fun _ => rfl, fun h2 => absurd h2 h'⟩
      by_cases hs1 : s = 1
      · subst hs1
        refine ⟨v₁, ?_⟩
        filter_upwards [lin_open u 1 v₁ h1, isOpen_ne.mem_nhds hs0] with y h h'
        exact ⟨h, fun h2 => absurd h2 h', fun _ => rfl⟩
      obtain ⟨v, hv⟩ := hl s
      refine ⟨v, ?_⟩
      filter_upwards [lin_open u s v hv, isOpen_ne.mem_nhds hs0, isOpen_ne.mem_nhds hs1]
        with y h h2 h3
      exact ⟨h, fun h' => absurd h' h2, fun h' => absurd h' h3⟩)
  have g0 : g 0 = v₀ := (hg 0).2.1 rfl
  have g1 : g 1 = v₁ := (hg 1).2.2 rfl
  obtain ⟨t₀, ht₀, H⟩ := unif u g fun s => (hg s).1
  refine ⟨t₀, ht₀, fun t t' ht htt ht' htt' => ?_⟩
  have hτ : ∀ s : I, 0 < (1 - (s:ℝ)) * t + s * t' ∧ (1 - (s:ℝ)) * t + s * t' < t₀ := by
    intro s
    have a1 := s.2.1
    have a2 := s.2.2
    constructor
    · rcases a1.eq_or_lt with h | h
      · rw [← h]; simpa using ht
      · have := mul_pos h ht'
        have := mul_nonneg (sub_nonneg.2 a2) ht.le
        linarith
    · rcases a1.eq_or_lt with h | h
      · rw [← h]; simpa using htt
      · have := mul_lt_mul_of_pos_left htt' h
        have := mul_le_mul_of_nonneg_left htt.le (sub_nonneg.2 a2)
        linarith
  refine ⟨⟨⟨⟨fun s => u s + ((1 - (s:ℝ)) * t + s * t') • g s, by fun_prop⟩, ?_, ?_⟩, ?_⟩,
    ⟨⟨⟨fun s => u s - ((1 - (s:ℝ)) * t + s * t') • g s, by fun_prop⟩, ?_, ?_⟩, ?_⟩⟩
  · simp [g0]
  · simp [g1]
  · intro s
    exact pos_of (hu s) (hg s).1 (hτ s).1 (H _ (by rw [abs_of_pos (hτ s).1]; exact (hτ s).2) s)
  · simp [g0]
  · simp [g1]
  · intro s
    exact neg_of (hu s) (hg s).1 (hτ s).1
      (H _ (by rw [abs_neg, abs_of_pos (hτ s).1]; exact (hτ s).2) s)

noncomputable def cosT (z : AddCircle (1:ℝ)) : ℝ := (AddCircle.toCircle z : ℂ).re
noncomputable def sinT (z : AddCircle (1:ℝ)) : ℝ := (AddCircle.toCircle z : ℂ).im

lemma cosC : Continuous fun m : T3 => cosT (m 2) :=
  (Complex.continuous_re.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)).comp
    (continuous_apply 2)
lemma sinC : Continuous fun m : T3 => sinT (m 2) :=
  (Complex.continuous_im.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)).comp
    (continuous_apply 2)

lemma cosT_mk (x : ℝ) : cosT (x : AddCircle (1:ℝ)) = Real.cos (2 * Real.pi * x) := by
  simp only [cosT, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Complex.exp_ofReal_mul_I_re]
lemma sinT_mk (x : ℝ) : sinT (x : AddCircle (1:ℝ)) = Real.sin (2 * Real.pi * x) := by
  simp only [sinT, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one, Complex.exp_ofReal_mul_I_im]

lemma sc (z : AddCircle (1:ℝ)) : sinT z ^ 2 + cosT z ^ 2 = 1 := by
  induction z using QuotientAddGroup.induction_on with
  | H x => exact (congrArg₂ (fun a b => a ^ 2 + b ^ 2) (sinT_mk x) (cosT_mk x)).trans
            (Real.sin_sq_add_cos_sq _)

lemma vec_cont {f g h : T3 → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun m => (![f m, g m, h m] : E) :=
  continuous_pi fun i => by fin_cases i <;> simpa

noncomputable def A3 : Pairs := (⟨fun _ => ![0, 0, 1], continuous_const⟩, 0)
noncomputable def B3 : Pairs :=
  (⟨fun m => ![cosT (m 2), 0, 0], vec_cont cosC continuous_const continuous_const⟩,
   ⟨fun m => ![0, -(2 * Real.pi * sinT (m 2)), 0],
      vec_cont continuous_const (continuous_const.mul sinC).neg continuous_const⟩)
noncomputable def V3 : Pairs :=
  (⟨fun m => ![0, -sinT (m 2), 0], vec_cont continuous_const sinC.neg continuous_const⟩,
   ⟨fun m => ![2 * Real.pi * cosT (m 2), 0, 0],
      vec_cont (continuous_const.mul cosC) continuous_const continuous_const⟩)

lemma form_z (w : Pairs) (f g f' g' : ℝ → ℝ) (c : ℝ) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hf' : ∀ x, HasDerivAt f (f' x) x) (hg' : ∀ x, HasDerivAt g (g' x) x)
    (h1 : ∀ p, lift w.1 p = ![f (p 2), g (p 2), c])
    (h2 : ∀ p, lift w.2 p = ![-g' (p 2), f' (p 2), 0]) : IsForm w := by
  have e : lift w.1 = fun p => ![f (p 2), g (p 2), c] := funext h1
  refine ⟨?_, fun p => ?_⟩
  · rw [e, contDiff_pi]
    intro i
    fin_cases i
    · exact hf.comp (contDiff_apply ℝ ℝ (2 : Fin 3))
    · exact hg.comp (contDiff_apply ℝ ℝ (2 : Fin 3))
    · exact contDiff_const
  · rw [h2, e]
    have d1 : deriv (fun s => f (p 2 + s)) 0 = f' (p 2) := by
      rw [deriv_comp_const_add, add_zero, (hf' _).deriv]
    have d2 : deriv (fun s => g (p 2 + s)) 0 = g' (p 2) := by
      rw [deriv_comp_const_add, add_zero, (hg' _).deriv]
    ext i
    fin_cases i <;> simp [curl, pd, d1, d2]

lemma dsin (x : ℝ) : HasDerivAt (fun x => Real.sin (2 * Real.pi * x))
    (2 * Real.pi * Real.cos (2 * Real.pi * x)) x := by
  have := ((hasDerivAt_id x).const_mul (2 * Real.pi)).sin
  simpa [mul_comm] using this
lemma dcos (x : ℝ) : HasDerivAt (fun x => Real.cos (2 * Real.pi * x))
    (-(2 * Real.pi * Real.sin (2 * Real.pi * x))) x := by
  have := ((hasDerivAt_id x).const_mul (2 * Real.pi)).cos
  simpa [mul_comm] using this

lemma formA : IsForm A3 :=
  form_z A3 (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 1 contDiff_const contDiff_const
    (fun x => hasDerivAt_const x _) (fun x => hasDerivAt_const x _) (fun _ => rfl)
    (fun p => by ext i; fin_cases i <;> simp [lift, A3])
lemma formB : IsForm B3 :=
  form_z B3 _ (fun _ => 0) _ (fun _ => 0) 0 (by fun_prop) contDiff_const
    dcos (fun x => hasDerivAt_const x _) (fun p => by simp [lift, B3, cosT_mk])
    (fun p => by simp [lift, B3, sinT_mk])
lemma formV : IsForm V3 :=
  form_z V3 (fun _ => 0) (fun x => -Real.sin (2 * Real.pi * x)) (fun _ => 0) _ 0
    contDiff_const (by fun_prop)
    (fun x => hasDerivAt_const x _) (fun x => (dsin x).neg) (fun p => by simp [lift, V3, sinT_mk])
    (fun p => by simp [lift, V3, cosT_mk])

lemma part3 : ∃ u : C(I, Pairs), (∀ s, IsFoliation (u s)) ∧ (∀ s, ∃ v, IsLin (u s) v) ∧
      ∀ (s : I) (p : E), lift (u s).1 p = ![(1 + s) * Real.cos (2 * Real.pi * p 2), 0, 1] := by
  refine ⟨⟨fun s => A3 + (1 + (s:ℝ)) • B3, by fun_prop⟩, fun s => ⟨form_add formA formB _, ?_, ?_⟩,
    fun s => ⟨V3, formV, ?_⟩, ?_⟩
  · intro m h
    have := congrFun h 2
    simp [A3, B3] at this
  · intro m
    simp [wedge, A3, B3]
  · intro m
    have e : wedge (A3 + (1 + (s:ℝ)) • B3) V3 m + wedge V3 (A3 + (1 + (s:ℝ)) • B3) m
      = (1 + (s:ℝ)) * (2 * Real.pi) * (sinT (m 2) ^ 2 + cosT (m 2) ^ 2) := by
      simp [wedge, A3, B3, V3]; ring
    have h := s.2.1
    have := Real.pi_pos
    change 0 < wedge (A3 + (1 + (s:ℝ)) • B3) V3 m + wedge V3 (A3 + (1 + (s:ℝ)) • B3) m
    rw [e, sc]
    positivity
  · intro s p
    ext i
    fin_cases i <;> simp [lift, A3, B3, cosT_mk]

lemma part4 (u v : Pairs) (hu : IsForm u) (hc : ∃ c, ∀ m, u.1 m = c) : ¬ IsLin u v := by
  rintro ⟨hv, hpos⟩
  obtain ⟨c, hc⟩ := hc
  let q : E → T3 := fun p i => (p i : AddCircle (1:ℝ))
  have hq : Continuous q := continuous_pi fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).comp (continuous_apply i)
  have hu2 : ∀ p, u.2 (q p) = 0 := by
    intro p
    have h := hu.2 p
    have e : lift u.1 = fun _ => c := funext fun p => hc _
    rw [e] at h
    refine h.trans ?_
    ext i
    fin_cases i <;> simp [curl, pd]
  let D := fun x => fderiv ℝ (lift v.1) x
  have hD : ∀ x k, HasFDerivAt (fun y => lift v.1 y k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp (D x)) x := fun x k =>
    hasFDerivAt_pi'.1 (hv.1.differentiable (by norm_num) x).hasFDerivAt k
  let P := fun x (k : Fin 3) =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).comp (D x)
  let f : Fin 3 → E → ℝ := fun i x =>
    c (i + 2) * lift v.1 x (i + 1) - c (i + 1) * lift v.1 x (i + 2)
  let f' : Fin 3 → E → E →L[ℝ] ℝ := fun i x => c (i + 2) • P x (i + 1) - c (i + 1) • P x (i + 2)
  have hf : ∀ i x, HasFDerivAt (f i) (f' i x) x := fun i x =>
    ((hD x (i + 1)).const_mul (c (i + 2))).sub ((hD x (i + 2)).const_mul (c (i + 1)))
  have hdiv : (fun x => ∑ i, f' i x (Pi.single i 1)) = fun x => wedge u v (q x) := by
    funext x
    have h2 : v.2 (q x) = curl (lift v.1) x := hv.2 x
    have hp : ∀ j k, pd (lift v.1) j k x = D x (Pi.single j 1) k := fun j k =>
      (pd_eq hv.1 j k x).deriv
    simp only [wedge, h2, hc, curl, hp, Fin.sum_univ_three]
    simp [f', P]
    ring_nf
  have hcont : Continuous fun x => wedge u v (q x) :=
    wedge_cont continuous_const continuous_const hq
  have hp : ∀ x, 0 < wedge u v (q x) := by
    intro x
    have h := hpos (q x)
    have : wedge v u (q x) = 0 := by simp [wedge, hu2]
    linarith
  have hI : IntegrableOn (fun x => wedge u v (q x)) (Set.Icc (0:E) 1) :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have main := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) (0 : E) 1 zero_le_one f f'
    ∅ Set.countable_empty
    (fun i => (continuous_iff_continuousAt.2 fun x => (hf i x).continuousAt).continuousOn)
    (fun x _ i => hf i x) (by rw [hdiv]; exact hI)
  rw [hdiv] at main
  have hper : ∀ (i : Fin 3) (x : Fin 2 → ℝ),
      f i (Fin.insertNth i ((1:E) i) x) = f i (Fin.insertNth i ((0:E) i) x) := by
    intro i x
    have : q (Fin.insertNth i ((1:E) i) x) = q (Fin.insertNth i ((0:E) i) x) := by
      funext j
      refine Fin.succAboveCases i ?_ (fun j => ?_) j
      · simp only [q, Fin.insertNth_apply_same, Pi.one_apply, Pi.zero_apply]
        rw [AddCircle.coe_period]; rfl
      · simp only [q, Fin.insertNth_apply_succAbove]
    have h2 : lift v.1 (Fin.insertNth i ((1:E) i) x) = lift v.1 (Fin.insertNth i ((0:E) i) x) :=
      congrArg v.1 this
    simp only [f, h2]
  simp only [hper, sub_self, Finset.sum_const_zero] at main
  have : 0 < ∫ x in Set.Icc (0:E) 1, wedge u v (q x) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun x => (hp x).le) hI]
    have : Function.support (fun x => wedge u v (q x)) = Set.univ :=
      Set.eq_univ_of_forall fun x => (hp x).ne'
    rw [this, Set.univ_inter, Real.volume_Icc_pi]
    simp
  exact this.ne' main

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_426023.main := by
  exact ⟨OMA_Helpers.part1, OMA_Helpers.part2, OMA_Helpers.part3, OMA_Helpers.part4⟩
