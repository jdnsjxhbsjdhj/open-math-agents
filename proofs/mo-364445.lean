import OMAStatements.S_mo_364445
import Mathlib

open Topology Filter OMA.S_mo_364445

namespace Aux364445

section line

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

lemma graph_mk (v : V) (hv : v ≠ 0) (c : ℂ) (hw : ((v, c) : V × ℂ) ≠ 0)
    (psi : (Projectivization.mk ℂ v hv).submodule →ₗ[ℂ] ℂ)
    (h : psi ⟨v, Submodule.mem_span_singleton_self v⟩ = c) :
    IsGraph (Projectivization.mk ℂ (v, c) hw) (Projectivization.mk ℂ v hv) psi := by
  intro x y
  rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    have h1 : a • v = x := congrArg Prod.fst ha
    have h2 : a • c = y := congrArg Prod.snd ha
    subst h1
    refine ⟨Submodule.smul_mem _ a (Submodule.mem_span_singleton_self v), ?_⟩
    rw [← h2, ← h, ← map_smul]
    rfl
  · rintro ⟨hx, hy⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
    subst ha
    refine ⟨a, Prod.ext rfl ?_⟩
    change a • c = y
    rw [← hy, ← h, ← map_smul]
    rfl

lemma graph_unique {q : Projectivization ℂ (V × ℂ)} {p : Projectivization ℂ V} {psi psi' : p.submodule →ₗ[ℂ] ℂ}
    (h : IsGraph q p psi) (h' : IsGraph q p psi') : psi = psi' := by
  ext ⟨x, hx⟩
  obtain ⟨_, h2⟩ := (h' x (psi ⟨x, hx⟩)).1 ((h x _).2 ⟨hx, rfl⟩)
  exact h2.symm

lemma graph_unique' {q q' : Projectivization ℂ (V × ℂ)} {p : Projectivization ℂ V} {psi : p.submodule →ₗ[ℂ] ℂ}
    (h : IsGraph q p psi) (h' : IsGraph q' p psi) : q = q' := by
  apply Projectivization.submodule_injective
  ext ⟨x, y⟩
  rw [h x y, h' x y]

/-- The linear form on the line of v with value c at v. -/
lemma exists_form (v : V) (hv : v ≠ 0) (c : ℂ) :
    ∃ psi : (Projectivization.mk ℂ v hv).submodule →ₗ[ℂ] ℂ,
      psi ⟨v, Submodule.mem_span_singleton_self v⟩ = c := by
  let e : ℂ ≃ₗ[ℂ] (ℂ ∙ v) := LinearEquiv.toSpanNonzeroSingleton ℂ V v hv
  refine ⟨(LinearMap.mulRight ℂ c).comp e.symm.toLinearMap, ?_⟩
  have : e.symm ⟨v, Submodule.mem_span_singleton_self v⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (one_smul ℂ v).symm
  change e.symm ⟨v, Submodule.mem_span_singleton_self v⟩ * c = c
  rw [this, one_mul]

open Classical in
/-- The projection from the origin. -/
noncomputable def proj [Nontrivial V] (q : Projectivization ℂ (V × ℂ)) : Projectivization ℂ V :=
  if h : q.rep.1 ≠ 0 then Projectivization.mk ℂ q.rep.1 h else Classical.arbitrary _

lemma proj_mk [Nontrivial V] (w : V × ℂ) (hw : w ≠ 0) (h : w.1 ≠ 0) :
    proj (Projectivization.mk ℂ w hw) = Projectivization.mk ℂ w.1 h := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  have h1 : (Projectivization.mk ℂ w hw).rep.1 = a • w.1 := by rw [← ha]; rfl
  have h2 : (Projectivization.mk ℂ w hw).rep.1 ≠ 0 := by
    rw [h1]; exact smul_ne_zero a.ne_zero h
  unfold proj
  rw [dif_pos h2, Projectivization.mk_eq_mk_iff]
  exact ⟨a, h1.symm⟩

end line

section conic

/-- The quotient of two homogeneous coordinates of r. -/
noncomputable def G (r : Projectivization ℂ (Fin 3 → ℂ) → Projectivization ℂ (Fin 2 → ℂ)) (i j : Fin 2)
    (w : Fin 3 → ℂ) : ℂ :=
  open Classical in
  if h : w ≠ 0 then (r (Projectivization.mk ℂ w h)).rep i / (r (Projectivization.mk ℂ w h)).rep j else 0

variable {U : Set (Projectivization ℂ (Fin 3 → ℂ))}
  {r : Projectivization ℂ (Fin 3 → ℂ) → Projectivization ℂ (Fin 2 → ℂ)}

lemma rep_div (v : Fin 2 → ℂ) (hv : v ≠ 0) (i j : Fin 2) :
    (Projectivization.mk ℂ v hv).rep i / (Projectivization.mk ℂ v hv).rep j = v i / v j := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha]
  change ((a : ℂ) * v i) / ((a : ℂ) * v j) = _
  exact mul_div_mul_left _ _ a.ne_zero

lemma G_inv (i j : Fin 2) (w : Fin 3 → ℂ) : G r i j w = (G r j i w)⁻¹ := by
  unfold G
  split_ifs
  · rw [inv_div]
  · simp

lemma G_smul (i j : Fin 2) (w : Fin 3 → ℂ) (a : ℂ) (ha : a ≠ 0) : G r i j (a • w) = G r i j w := by
  unfold G
  by_cases h : w ≠ 0
  · have h' : a • w ≠ 0 := smul_ne_zero ha h
    have : Projectivization.mk ℂ (a • w) h' = Projectivization.mk ℂ w h :=
      (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨a, rfl⟩
    rw [dif_pos h, dif_pos h', this]
  · have h' : ¬ (a • w ≠ 0) := by
      push Not at h ⊢; rw [h, smul_zero]
    rw [dif_neg h, dif_neg h']

lemma G_val (H : IsHolRetraction conic U r) (v : Fin 2 → ℂ) (hv : v ≠ 0) (i j : Fin 2) :
    G r i j (conic v) = v i / v j := by
  obtain ⟨h1, _, h2⟩ := H.2.2 v hv
  unfold G
  rw [dif_pos h1, h2, rep_div]

lemma G_an (H : IsHolRetraction conic U r) (v : Fin 2 → ℂ) (i j : Fin 2) (hj : v j ≠ 0) :
    AnalyticAt ℂ (G r i j) (conic v) := by
  have hv : v ≠ 0 := fun h => hj (by rw [h]; rfl)
  obtain ⟨h1, h2, h3⟩ := H.2.2 v hv
  obtain ⟨F, hF, hev⟩ := H.2.1 (conic v) h1 h2
  have hFj : F (conic v) j ≠ 0 := by
    obtain ⟨_, h5, h6⟩ := hev.self_of_nhds
    rw [h3] at h6
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h6
    intro h0
    apply hj
    rw [← ha]
    change (a : ℂ) * F (conic v) j = 0
    rw [h0, mul_zero]
  have hFi : ∀ i, AnalyticAt ℂ (fun w => F w i) (conic v) := fun i =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt _).comp hF
  refine ((hFi i).div (hFi j) hFj).congr ?_
  filter_upwards [hev] with w hw
  obtain ⟨h7, h8, h9⟩ := hw
  change F w i / F w j = G r i j w
  unfold G
  rw [dif_pos h7, h9, rep_div]

/-- The affine parametrization of the conic. -/
noncomputable def pt (t : ℂ) : Fin 3 → ℂ := ![1, t, t ^ 2]

lemma pt_eq (t : ℂ) : pt t = conic ![1, t] := by
  unfold pt conic
  simp

/-- The partial derivatives of the affine coordinate of r along the conic. -/
noncomputable def D (r : Projectivization ℂ (Fin 3 → ℂ) → Projectivization ℂ (Fin 2 → ℂ)) (t : ℂ) (i : Fin 3) : ℂ :=
  fderiv ℂ (G r 1 0) (pt t) (Pi.single i 1)

lemma G_an1 (H : IsHolRetraction conic U r) (t : ℂ) : AnalyticAt ℂ (G r 1 0) (pt t) := by
  rw [pt_eq]
  exact G_an H _ 1 0 (by simp)

lemma fd_apply (r : Projectivization ℂ (Fin 3 → ℂ) → Projectivization ℂ (Fin 2 → ℂ)) (t : ℂ) (x : Fin 3 → ℂ) :
    fderiv ℂ (G r 1 0) (pt t) x = x 0 * D r t 0 + x 1 * D r t 1 + x 2 * D r t 2 := by
  have : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • (Pi.single 2 1 : Fin 3 → ℂ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  rfl

lemma euler (H : IsHolRetraction conic U r) (t : ℂ) : D r t 0 + t * D r t 1 + t ^ 2 * D r t 2 = 0 := by
  have h1 : HasDerivAt (fun s : ℂ => pt t + s • pt t) (pt t) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (pt t)).const_add (pt t)
  have h2 : HasFDerivAt (G r 1 0) (fderiv ℂ (G r 1 0) (pt t)) (pt t + (0 : ℂ) • pt t) := by
    rw [zero_smul, add_zero]; exact (G_an1 H t).differentiableAt.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℂ) h1
  have h4 : (G r 1 0 ∘ fun s : ℂ => pt t + s • pt t) =ᶠ[𝓝 0] fun _ => G r 1 0 (pt t) := by
    have : ∀ᶠ s : ℂ in 𝓝 0, 1 + s ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
    filter_upwards [this] with s hs
    change G r 1 0 (pt t + s • pt t) = _
    rw [show pt t + s • pt t = (1 + s) • pt t by rw [add_smul, one_smul], G_smul _ _ _ _ hs]
  have h5 := h3.unique ((hasDerivAt_const (0 : ℂ) (G r 1 0 (pt t))).congr_of_eventuallyEq h4)
  rw [fd_apply] at h5
  simpa [pt] using h5

lemma tangent (H : IsHolRetraction conic U r) (t : ℂ) : D r t 1 + 2 * t * D r t 2 = 1 := by
  have h1 : HasDerivAt pt ![0, 1, 2 * t] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [pt] using hasDerivAt_const t (1 : ℂ)
    · exact hasDerivAt_id' t
    · simpa [pt] using hasDerivAt_pow 2 t
  have h3 := (G_an1 H t).differentiableAt.hasFDerivAt.comp_hasDerivAt t h1
  have h4 : (G r 1 0 ∘ pt) = id := by
    funext s
    change G r 1 0 (pt s) = s
    rw [pt_eq, G_val H _ (by intro h; simpa using congrFun h 0)]
    simp
  rw [h4] at h3
  have h5 := h3.unique (hasDerivAt_id t)
  rw [fd_apply] at h5
  simpa using h5

/-- The derivative of the coordinate at infinity of r, transversally to the conic. -/
lemma infinity (H : IsHolRetraction conic U r) (t : ℂ) (ht : t ≠ 0) :
    fderiv ℂ (G r 0 1) (conic ![t⁻¹, 1]) (Pi.single 0 1) = - D r t 0 := by
  have a1 := (G_an H ![t⁻¹, 1] 0 1 (by simp)).differentiableAt.hasFDerivAt
  have h1 : HasDerivAt (fun s : ℂ => conic ![t⁻¹, 1] + s • (Pi.single 0 1 : Fin 3 → ℂ)) (Pi.single 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single 0 1 : Fin 3 → ℂ)).const_add (conic ![t⁻¹, 1])
  have h2 : HasFDerivAt (G r 0 1) (fderiv ℂ (G r 0 1) (conic ![t⁻¹, 1]))
      (conic ![t⁻¹, 1] + (0 : ℂ) • (Pi.single 0 1 : Fin 3 → ℂ)) := by
    rw [zero_smul, add_zero]; exact a1
  have h3 := h2.comp_hasDerivAt (0 : ℂ) h1
  have k1 : HasDerivAt (fun s : ℂ => pt t + s • (t ^ 2 • (Pi.single 0 1 : Fin 3 → ℂ)))
      (t ^ 2 • (Pi.single 0 1 : Fin 3 → ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (t ^ 2 • (Pi.single 0 1 : Fin 3 → ℂ))).const_add (pt t)
  have k2 : HasFDerivAt (G r 1 0) (fderiv ℂ (G r 1 0) (pt t))
      (pt t + (0 : ℂ) • (t ^ 2 • (Pi.single 0 1 : Fin 3 → ℂ))) := by
    rw [zero_smul, add_zero]; exact (G_an1 H t).differentiableAt.hasFDerivAt
  have k3 := k2.comp_hasDerivAt (0 : ℂ) k1
  have val : G r 1 0 (pt t) = t := by
    rw [pt_eq, G_val H _ (by intro h; simpa using congrFun h 0)]
    simp
  have k0 : (G r 1 0 ∘ fun s : ℂ => pt t + s • (t ^ 2 • (Pi.single 0 1 : Fin 3 → ℂ))) 0 = t := by
    simp [val]
  have k4 := k3.inv (by rw [k0]; exact ht)
  have k5 : (G r 0 1 ∘ fun s : ℂ => conic ![t⁻¹, 1] + s • (Pi.single 0 1 : Fin 3 → ℂ)) =
      (G r 1 0 ∘ fun s : ℂ => pt t + s • (t ^ 2 • (Pi.single 0 1 : Fin 3 → ℂ)))⁻¹ := by
    funext s
    rw [Pi.inv_apply]
    change G r 0 1 _ = (G r 1 0 _)⁻¹
    have hscale : conic ![t⁻¹, 1] + s • (Pi.single 0 1 : Fin 3 → ℂ) =
        ((t⁻¹) ^ 2) • (pt t + s • (t ^ 2 • (Pi.single 0 1 : Fin 3 → ℂ))) := by
      have e1 : t⁻¹ ^ 2 * t ^ 2 = 1 := by field_simp
      have e2 : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
      ext i
      fin_cases i
      · change (t⁻¹) ^ 2 + s * 1 = t⁻¹ ^ 2 * (1 + s * (t ^ 2 * 1))
        linear_combination -s * e1
      · change t⁻¹ * 1 + s * 0 = t⁻¹ ^ 2 * (t + s * (t ^ 2 * 0))
        linear_combination -t⁻¹ * e2
      · change (1 : ℂ) ^ 2 + s * 0 = t⁻¹ ^ 2 * (t ^ 2 + s * (t ^ 2 * 0))
        linear_combination -e1
    rw [← G_inv]
    change G r 0 1 (conic ![t⁻¹, 1] + s • (Pi.single 0 1 : Fin 3 → ℂ)) = _
    rw [hscale, G_smul 0 1 _ _ (pow_ne_zero 2 (inv_ne_zero ht))]
  rw [k5] at h3
  have h6 := h3.unique k4
  rw [h6, k0, map_smul]
  change -(t ^ 2 * D r t 0) / t ^ 2 = _
  field_simp

lemma no_retraction (H : IsHolRetraction conic U r) : False := by
  have hdiff : Differentiable ℂ fun t => D r t 2 := by
    intro t
    have h1 : AnalyticAt ℂ pt t := by
      apply AnalyticAt.pi
      intro i
      fin_cases i
      · exact analyticAt_const
      · exact analyticAt_id
      · exact analyticAt_id.pow 2
    have h2 : AnalyticAt ℂ (fun s => fderiv ℂ (G r 1 0) (pt s)) t := (G_an1 H t).fderiv.comp h1
    exact (h2.differentiableAt).clm_apply (differentiableAt_const _)
  set B : ℂ → ℂ := fun x => fderiv ℂ (G r 0 1) (conic ![x, 1]) (Pi.single 0 1) with hB
  have hBc : ContinuousAt B 0 := by
    have h1 : AnalyticAt ℂ (fun x : ℂ => conic ![x, 1]) 0 := by
      apply AnalyticAt.pi
      intro i
      fin_cases i
      · exact analyticAt_id.pow 2
      · exact analyticAt_id.mul analyticAt_const
      · exact analyticAt_const.pow 2
    have h2 : AnalyticAt ℂ (fun s : ℂ => fderiv ℂ (G r 0 1) (conic ![s, 1])) 0 :=
      AnalyticAt.comp (g := fderiv ℂ (G r 0 1)) (f := fun s : ℂ => conic ![s, 1])
        (G_an H ![0, 1] 0 1 (by simp)).fderiv h1
    exact ((h2.differentiableAt).clm_apply (differentiableAt_const _)).continuousAt
  have hinv : Tendsto (fun t : ℂ => t⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_inv₀_cobounded
  have hne : ∀ᶠ t : ℂ in cocompact ℂ, t ≠ 0 := by
    have := (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact
    filter_upwards [this] with t ht using ht
  have hBt : Tendsto (fun t => B t⁻¹) (cocompact ℂ) (𝓝 (B 0)) := hBc.tendsto.comp hinv
  have key : ∀ t : ℂ, t ≠ 0 → B t⁻¹ = t - t ^ 2 * D r t 2 := by
    intro t ht
    have e1 := infinity H t ht
    have e2 := euler H t
    have e3 := tangent H t
    rw [hB]
    linear_combination e1 - e2 + t * e3
  have h0 : Tendsto (fun t => D r t 2) (cocompact ℂ) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℂ => t⁻¹ - B t⁻¹ * (t⁻¹ * t⁻¹)) (cocompact ℂ) (𝓝 (0 - B 0 * (0 * 0))) :=
      hinv.sub (hBt.mul (hinv.mul hinv))
    rw [show (0 : ℂ) - B 0 * (0 * 0) = 0 by ring] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with t ht
    rw [key t ht]
    field_simp
    ring
  have hz : ∀ t, D r t 2 = 0 := fun t => hdiff.apply_eq_of_tendsto_cocompact t h0
  have h1 : Tendsto (fun t : ℂ => t) (cocompact ℂ) (𝓝 (B 0)) := by
    refine hBt.congr' ?_
    filter_upwards [hne] with t ht
    rw [key t ht, hz]; ring
  exact not_tendsto_atTop_of_tendsto_nhds h1.norm (tendsto_norm_cocompact_atTop (E := ℂ))

end conic

end Aux364445

open Aux364445 in
theorem OMA.solution : type_of% @OMA.S_mo_364445.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ _
    let U : Set (Projectivization ℂ (V × ℂ)) := {q | q.rep.1 ≠ 0}
    have hU : ∀ (w : V × ℂ) (h : w ≠ 0), Projectivization.mk ℂ w h ∈ U ↔ w.1 ≠ 0 := by
      intro w hw
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
      change (Projectivization.mk ℂ w hw).rep.1 ≠ 0 ↔ _
      rw [← ha]
      change (a : ℂ) • w.1 ≠ 0 ↔ _
      rw [smul_ne_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨a.ne_zero, h⟩⟩
    have ne1 : ∀ w : V × ℂ, w.1 ≠ 0 → w ≠ 0 := fun w h h0 => h (by rw [h0]; rfl)
    have hop : IsOpen {w : V × ℂ | w.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
    refine ⟨U, proj, hU, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · unfold IsOpenProj
      have hset : {w : V × ℂ | ∃ h : w ≠ 0, Projectivization.mk ℂ w h ∈ U} = {w | w.1 ≠ 0} := by
        ext w
        exact ⟨fun ⟨h, h'⟩ => (hU w h).1 h', fun h => ⟨ne1 w h, (hU w _).2 h⟩⟩
      rw [hset]
      exact hop
    · intro v hv hvU
      refine ⟨Prod.fst, (ContinuousLinearMap.fst ℂ V ℂ).analyticAt v, ?_⟩
      filter_upwards [hop.mem_nhds ((hU v hv).1 hvU)] with w hw
      exact ⟨ne1 w hw, hw, proj_mk w _ hw⟩
    · intro w hw
      exact ⟨ne1 (w, 0) hw, (hU _ _).2 hw, proj_mk (w, 0) _ hw⟩
    · intro q hq
      induction q using Projectivization.ind with
      | h w hw =>
        obtain ⟨v, c⟩ := w
        have hv : v ≠ 0 := (hU _ hw).1 hq
        rw [proj_mk (v, c) hw hv]
        obtain ⟨psi, hpsi⟩ := exists_form v hv c
        exact ⟨psi, graph_mk v hv c hw psi hpsi, fun psi' h' => graph_unique h' (graph_mk v hv c hw psi hpsi)⟩
    · intro p psi
      induction p using Projectivization.ind with
      | h v hv =>
        have hw : ((v, psi ⟨v, Submodule.mem_span_singleton_self v⟩) : V × ℂ) ≠ 0 := ne1 _ hv
        have hg := graph_mk v hv _ hw psi rfl
        exact ⟨_, ⟨(hU _ hw).2 hv, proj_mk _ hw hv, hg⟩, fun q' h' => graph_unique' h'.2.2 hg⟩
  · rintro ⟨U, r, H⟩
    exact no_retraction H
