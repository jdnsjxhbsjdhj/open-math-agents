import OMAReductions.R_mo_106971_R1_H1_R1_H3_R1

/-!
# Proof of `mo-106971.R1.H1.R1.H3.R1.H2`

Cone null-homotopy lifting for single-cell based cube loops in the singular geometric realization
of `TOP`.
-/

-- Credit: @GusEllerm

noncomputable section

open OMA.S_mo_106971
open scoped Topology unitInterval

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

private lemma stdSimplex_map_apply_eq {m k : ℕ} (f : Fin (m + 1) →o Fin (k + 1))
    (s : Delta m) (j : Fin (k + 1)) :
    (stdSimplex.map f s).val j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), s.val i :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ f s.val j

private lemma stdSimplex_map_apply_of_inj {m k : ℕ} (f : Fin (m + 1) →o Fin (k + 1))
    (hf : Function.Injective f) (s : Delta m) (i : Fin (m + 1)) :
    (stdSimplex.map f s).val (f i) = s.val i := by
  rw [stdSimplex_map_apply_eq, Finset.sum_filter]
  simp [hf.eq_iff]

private lemma stdSimplex_map_apply_zero {m k : ℕ} (f : Fin (m + 1) →o Fin (k + 1))
    (s : Delta m) (j : Fin (k + 1)) (hj : ∀ i, f i ≠ j) :
    (stdSimplex.map f s).val j = 0 := by
  rw [stdSimplex_map_apply_eq]
  simp [hj]

private def conePoint {n : ℕ} (τ : I) (s : Delta n) : Delta (n + 1) :=
  ⟨Fin.snoc (fun i : Fin (n + 1) => (1 - (τ : ℝ)) * s.val i) (τ : ℝ), fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa only [Fin.snoc_last] using τ.2.1
    · simpa only [Fin.snoc_castSucc] using mul_nonneg (sub_nonneg.2 τ.2.2) (s.2.1 i), by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, s.2.2]
    ring⟩

private lemma continuous_conePoint {n : ℕ} :
    Continuous (fun p : I × Delta n => conePoint p.1 p.2) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
  · fun_prop
  · exact Continuous.mul (by fun_prop)
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

private lemma conePoint_zero {n : ℕ} (s : Delta n) :
    conePoint 0 s = stdSimplex.map Fin.castSuccOrderEmb.toOrderHom s := by
  refine Subtype.ext (funext fun j => Fin.lastCases ?_ (fun i => ?_) j)
  · rw [stdSimplex_map_apply_zero]
    · simp [conePoint]
    · exact fun i => Fin.castSucc_ne_last i
  · simpa [conePoint] using (stdSimplex_map_apply_of_inj Fin.castSuccOrderEmb.toOrderHom
      (Fin.castSucc_injective (n + 1)) s i).symm

private lemma mem_face {n : ℕ} (w : Delta (n + 1)) (j : Fin (n + 1))
    (hj : w.val j.castSucc = 0) :
    ∃ s, w = stdSimplex.map (Fin.succAboveOrderEmb j.castSucc).toOrderHom s := by
  let s : Delta n := ⟨fun i => w.val (j.castSucc.succAbove i), fun i => w.2.1 _, by
    rw [← w.2.2, Fin.sum_univ_succAbove _ j.castSucc, hj, zero_add]⟩
  refine ⟨s, Subtype.ext (funext fun k => ?_)⟩
  by_cases hk : k = j.castSucc
  · subst hk
    rw [stdSimplex_map_apply_zero]
    · exact hj
    · exact Fin.succAbove_ne j.castSucc
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    exact (stdSimplex_map_apply_of_inj (Fin.succAboveOrderEmb j.castSucc).toOrderHom
      Fin.succAbove_right_injective s i).symm

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_mo_106971_R1_H1_R1_H3_R1.H2
  intro r T y0 n _ u ψ hbd hu ⟨F⟩
  have key : ∀ {m k : ℕ} (f : Fin (m + 1) →o Fin (k + 1)) (V : Family k) (v : Family m) t,
      (∀ s, v s = V (stdSimplex.map f s)) →
        Quot.mk r ⟨m, v, t⟩ = Quot.mk r ⟨k, V, stdSimplex.map f t⟩ := by
    intro m k f V v t h
    obtain rfl : v = ⟨_, V.continuous.comp (stdSimplex.continuous_map f)⟩ := ContinuousMap.ext h
    exact Quot.sound ⟨_, _, f, V, t, rfl, rfl⟩
  let K : C(I × Delta n, TOP) := ⟨fun p => F (p.1, ψ.symm p.2), by fun_prop⟩
  have hK0 : ∀ s, K (0, s) = u s := fun s => by simp [K]
  have hK1 : ∀ s, K (1, s) = Homeomorph.refl E := fun s => by simp [K]
  have hKbd : ∀ τ (s : Delta n), (∃ j, s.val j = 0) → K (τ, s) = Homeomorph.refl E :=
    fun τ s hs => by
      simpa [K, hu s hs] using F.eq_fst τ ((hbd (ψ.symm s)).2 (by simpa using hs))
  let toUnit (w : Delta (n + 1)) : I := ⟨w.val (Fin.last _), mem_Icc_of_mem_stdSimplex w.2 _⟩
  let proj (w : Delta (n + 1)) (hw : w.val (Fin.last (n + 1)) ≠ 1) : Delta n :=
    have h : 0 < 1 - w.val (Fin.last (n + 1)) :=
      sub_pos.2 (lt_of_le_of_ne (stdSimplex.le_one w _) hw)
    ⟨fun i => w.val i.castSucc / (1 - w.val (Fin.last (n + 1))),
      fun i => div_nonneg (w.2.1 _) h.le, by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, mul_inv_eq_one₀ h.ne']
        linarith [w.2.2, Fin.sum_univ_castSucc w.val]⟩
  let Ufun : Delta (n + 1) → TOP := fun w =>
    if hw : w.val (Fin.last (n + 1)) = 1 then Homeomorph.refl E else K (toUnit w, proj w hw)
  have hU_cont : Continuous Ufun := by
    have hc : ∀ i, Continuous fun w : Delta (n + 1) => w.val i :=
      fun i => (continuous_apply i).comp continuous_subtype_val
    have htu : Continuous toUnit := Continuous.subtype_mk (hc _) _
    refine continuous_iff_continuousAt.2 fun w₀ => ?_
    by_cases hw₀ : w₀.val (Fin.last (n + 1)) = 1
    · have h0 : toUnit w₀ = 1 := Subtype.ext hw₀
      rw [ContinuousAt, show Ufun w₀ = _ from dif_pos hw₀]
      refine Filter.tendsto_iff_forall_eventually_mem.2 fun V hV =>
        ((htu.tendsto w₀).eventually (isCompact_univ.eventually_forall_of_forall_eventually
          (P := fun τ s => K (τ, s) ∈ V) fun s _ =>
            K.continuous.continuousAt.eventually_mem (by rwa [h0, hK1]))).mono fun w hw => ?_
      dsimp only [Ufun]
      split
      exacts [mem_of_mem_nhds hV, hw _ trivial]
    · have hopen : IsOpen {w : Delta (n + 1) | w.val (Fin.last (n + 1)) ≠ 1} :=
        isOpen_ne.preimage (hc _)
      refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hw₀)
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr (f := fun w : {w : Delta (n + 1) | w.val (Fin.last (n + 1)) ≠ 1} =>
        K (toUnit w, proj w w.2)) ?_ fun w => by simp only [Set.domRestrict_apply, Ufun, dif_neg w.2]
      refine K.continuous.comp ((htu.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk (continuous_pi fun i => ?_) _))
      exact Continuous.div₀ ((hc _).comp continuous_subtype_val)
        (continuous_const.sub ((hc _).comp continuous_subtype_val)) fun w => sub_ne_zero.2 (Ne.symm w.2)
  let U : Family (n + 1) := ⟨Ufun, hU_cont⟩
  have hU0 : ∀ s, U (conePoint 0 s) = u s := fun s => by
    have h1 : (conePoint 0 s).val (Fin.last (n + 1)) ≠ 1 := by simp [conePoint]
    rw [← hK0]
    change Ufun (conePoint 0 s) = K (0, s)
    simp only [Ufun, dif_neg h1]
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (funext fun i => ?_)) <;>
      simp [toUnit, proj, conePoint]
  have hUf : ∀ (j : Fin (n + 1)) s,
      U (stdSimplex.map (Fin.succAboveOrderEmb j.castSucc).toOrderHom s) = Homeomorph.refl E :=
    fun j s => by
      change dite _ _ _ = _
      split
      · rfl
      · exact hKbd _ _ ⟨j, div_eq_zero_iff.2 (.inl (by
          rw [stdSimplex_map_apply_zero]; exact Fin.succAbove_ne j.castSucc))⟩
  have hface : ∀ (w : Delta (n + 1)) j, w.val (Fin.castSucc j) = 0 →
      Quot.mk r ⟨n + 1, U, w⟩ = y0 := by
    intro w j hj
    obtain ⟨s, rfl⟩ := mem_face w j hj
    rw [← key _ U (.const _ (.refl E)) s fun s => (hUf j s).symm]
    exact Quot.sound ⟨n, 0, OrderHom.const _ 0, .const _ (.refl E), s, rfl, by congr!; exact @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ _⟩
  let G : C(I × (I^Fin n), T) :=
    ⟨fun p => Quot.mk r ⟨n + 1, U, conePoint p.1 (ψ p.2)⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp ((continuous_sigmaMk (i := U)).comp
        (continuous_conePoint.comp (continuous_fst.prodMk (ψ.continuous.comp continuous_snd)))))⟩
  have hG0 : ∀ t, G (0, t) = Quot.mk r ⟨n, u, ψ t⟩ := fun t => by
    show Quot.mk r ⟨n + 1, U, conePoint 0 (ψ t)⟩ = _
    rw [conePoint_zero]
    exact (key _ U u _ fun s => by rw [← conePoint_zero, hU0]).symm
  have hGbd : ∀ τ t, t ∈ Cube.boundary (Fin n) → G (τ, t) = y0 := fun τ t ht => by
    obtain ⟨j, hj⟩ := (hbd t).1 ht
    exact hface _ j (by simp [conePoint, hj])
  exact ⟨{
    toHomotopy := ⟨G, hG0, fun t => hface _ 0 (by simp only [conePoint, Fin.snoc_castSucc]; simp)⟩
    prop' := fun τ t ht => (hGbd τ t ht).trans ((hGbd 0 t ht).symm.trans (hG0 t)) }⟩

end
