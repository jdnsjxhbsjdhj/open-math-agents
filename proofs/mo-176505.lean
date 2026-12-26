import OMAStatements.S_mo_176505
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_176505 MvPolynomial

lemma exists_polys {N : ℕ} (K : Finset (Finset (Fin N))) :
    ∃ S : Finset (MvPolynomial (Fin N) ℂ), ∀ z, z ∈ variety S ↔
      ∑ i, z i = 1 ∧ ∃ s ∈ K, ∀ i, i ∉ s → z i = 0 := by
  classical
  refine ⟨insert (∑ i, X i - 1) ((Finset.univ.filter
    (fun c : K → Fin N => ∀ s, c s ∉ s.1)).image (fun c => ∏ s, X (c s))), fun z => ?_⟩
  simp only [variety, Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, map_sub, map_sum, eval_X, map_one, sub_eq_zero, map_prod]
  refine and_congr_right fun _ => ⟨fun h => ?_, ?_⟩
  · by_contra hc
    push Not at hc
    choose c hc1 hc2 using hc
    have := h (fun s => c s.1 s.2) (fun s => hc1 s.1 s.2)
    rw [Finset.prod_eq_zero_iff] at this
    obtain ⟨s, _, hs⟩ := this
    exact hc2 s.1 s.2 hs
  · rintro ⟨s, hs, h⟩ c hc
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨s, hs⟩) (h _ (hc ⟨s, hs⟩))

lemma one_le_pos {N : ℕ} (z : Fin N → ℂ) (h : ∑ i, z i = 1) :
    1 ≤ ∑ i, max (z i).re 0 := by
  have h1 : ∑ i, (z i).re = 1 := by
    rw [← Complex.re_sum, h, Complex.one_re]
  rw [← h1]
  exact Finset.sum_le_sum fun i _ => le_max_left _ _

lemma equiv {N : ℕ} (K : Finset (Finset (Fin N))) (V : Set (Fin N → ℂ))
    (hV : ∀ z, z ∈ V ↔ ∑ i, z i = 1 ∧ ∃ s ∈ K, ∀ i, i ∉ s → z i = 0) :
    Nonempty (ContinuousMap.HomotopyEquiv (realization K) V) := by
  have hf : ∀ x ∈ realization K, (fun i => ((x i : ℝ) : ℂ)) ∈ V := by
    rintro x ⟨h0, h1, s, hs, h⟩
    refine (hV _).2 ⟨?_, s, hs, fun i hi => ?_⟩
    · exact_mod_cast h1
    · simp [h i hi]
  have hfc : Continuous fun x : realization K => (fun i => ((x.1 i : ℝ) : ℂ)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp
      ((continuous_apply i).comp continuous_subtype_val)
  let f : C(realization K, V) := ⟨fun x => ⟨fun i => ((x.1 i : ℝ) : ℂ), hf x.1 x.2⟩,
    hfc.subtype_mk _⟩
  let r : (Fin N → ℂ) → (Fin N → ℝ) := fun z i => max (z i).re 0 / ∑ j, max (z j).re 0
  have hr : ∀ z ∈ V, r z ∈ realization K := by
    intro z hz
    obtain ⟨h1, s, hs, h⟩ := (hV z).1 hz
    have hp := one_le_pos z h1
    refine ⟨fun i => by positivity, ?_, s, hs, fun i hi => ?_⟩
    · simp only [r]
      rw [← Finset.sum_div]
      exact div_self (by linarith)
    · simp [r, h i hi]
  have hmc : ∀ i, Continuous fun z : V => max (z.1 i).re 0 := fun i =>
    (Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val)).max
      continuous_const
  have hrc : Continuous fun z : V => r z.1 := by
    refine continuous_pi fun i => Continuous.div (hmc i)
      (continuous_finset_sum _ fun j _ => hmc j) fun z => ?_
    have hp := one_le_pos z.1 ((hV _).1 z.2).1
    linarith
  let g : C(V, realization K) := ⟨fun z => ⟨r z.1, hr _ z.2⟩, hrc.subtype_mk _⟩
  have hgf : g.comp f = ContinuousMap.id _ := by
    ext x i
    obtain ⟨x, h0, h1, h⟩ := x
    simp [f, g, r, h0, h1]
  let H : unitInterval × V → (Fin N → ℂ) := fun p i =>
    (1 - ((p.1 : ℝ) : ℂ)) * ((r p.2.1 i : ℝ) : ℂ) + ((p.1 : ℝ) : ℂ) * p.2.1 i
  have hH : ∀ p, H p ∈ V := by
    rintro ⟨t, z, hz⟩
    obtain ⟨h1, s, hs, h⟩ := (hV z).1 hz
    refine (hV _).2 ⟨?_, s, hs, fun i hi => ?_⟩
    · have h2 : ∑ i, ((r z i : ℝ) : ℂ) = 1 := by exact_mod_cast (hr z hz).2.1
      simp only [H, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      ring
    · simp [H, r, h i hi]
  have hHc : Continuous H := by
    refine continuous_pi fun i => ?_
    have h3 : Continuous fun p : unitInterval × V => ((r p.2.1 i : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((continuous_apply i).comp (hrc.comp continuous_snd))
    have h4 : Continuous fun p : unitInterval × V => p.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have h5 : Continuous fun p : unitInterval × V => ((p.1 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
    exact ((continuous_const.sub h5).mul h3).add (h5.mul h4)
  have hfg : (f.comp g).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun p => ⟨H p, hH p⟩
       continuous_toFun := hHc.subtype_mk _
       map_zero_left := fun z => Subtype.ext (funext fun i => by simp [H, f, g])
       map_one_left := fun z => Subtype.ext (funext fun i => by simp [H]) }⟩
  exact ⟨⟨f, g, hgf ▸ ContinuousMap.Homotopic.refl _, hfg⟩⟩

lemma cone_bound {n : ℕ} (G : Set (Fin n → ℝ)) (hG : G.Finite) (C : PointedCone ℝ (Fin n → ℝ))
    (hC : C = Submodule.span _ G) (hs : ∀ v ∈ C, -v ∈ C → v = 0) :
    ∃ m : (Fin n → ℝ) →L[ℝ] ℝ, ∃ c > 0, ∀ v ∈ C, c * ‖v‖ ≤ m v := by
  have smem : ∀ (a : ℝ), 0 ≤ a → ∀ v ∈ C, a • v ∈ C := fun a ha v hv =>
    C.smul_mem ha hv
  have hconv : Convex ℝ {v | v ∈ C ∧ v ≠ 0} := by
    rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩ a b ha hb hab
    refine ⟨C.add_mem (smem a ha x hx) (smem b hb y hy), fun h => ?_⟩
    have h1 : a • x = 0 := hs _ (smem a ha x hx) (by
      rw [neg_eq_of_add_eq_zero_right h]; exact smem b hb y hy)
    have h2 : b • y = 0 := by simpa [h1] using h
    have ha0 : a = 0 := (smul_eq_zero.1 h1).resolve_right hx0
    have hb0 : b = 0 := (smul_eq_zero.1 h2).resolve_right hy0
    linarith
  have hfin : (G \ {0}).Finite := hG.subset Set.diff_subset
  have h0 : (0 : Fin n → ℝ) ∉ convexHull ℝ (G \ {0}) := fun h =>
    (convexHull_min (t := {v | v ∈ C ∧ v ≠ 0})
      (fun g hg => ⟨hC ▸ Submodule.subset_span hg.1, hg.2⟩) hconv h).2 rfl
  obtain ⟨m, u, hu, hm⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ (G \ {0}))
    (hfin.isCompact_convexHull ℝ).isClosed h0
  rw [map_zero] at hu
  obtain ⟨M, hM0, hM⟩ := hG.isBounded.exists_pos_norm_le
  refine ⟨m, u / M, by positivity, fun v hv => ?_⟩
  rw [hC] at hv
  induction hv using Submodule.span_induction with
  | mem g hg =>
    by_cases hg0 : g = 0
    · simp [hg0]
    · have h1 := hm g (subset_convexHull ℝ _ ⟨hg, hg0⟩)
      have h2 : u / M * ‖g‖ ≤ u / M * M := by gcongr; exact hM g hg
      rw [div_mul_cancel₀ _ hM0.ne'] at h2
      linarith
  | zero => simp
  | add x y _ _ hx hy =>
    have h2 : u / M * ‖x + y‖ ≤ u / M * (‖x‖ + ‖y‖) := by gcongr; exact norm_add_le _ _
    rw [map_add]
    linarith
  | smul a x _ hx =>
    obtain ⟨a, ha⟩ := a
    change u / M * ‖a • x‖ ≤ m (a • x)
    rw [norm_smul, map_smul, Real.norm_of_nonneg ha, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx ha]

lemma toric_lower {n : ℕ} (F : Finset (PointedCone ℝ (Fin n → ℝ))) (hF : IsCompleteFan F) :
    (n : ℤ) + 1 ≤ toricEuler F := by
  classical
  let d : PointedCone ℝ (Fin n → ℝ) → Submodule ℝ (Fin n → ℝ) :=
    fun s => Submodule.span ℝ (s : Set (Fin n → ℝ))
  have hE : toricEuler F = ((F.filter fun s => d s = ⊤).card : ℤ) := by
    rw [toricEuler, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hle : Module.finrank ℝ (d s) ≤ n := by simpa using Submodule.finrank_le (d s)
    by_cases h : d s = ⊤
    · have h' : Module.finrank ℝ (d s) = n := by rw [h]; simp
      change (0 : ℤ) ^ (n - Module.finrank ℝ (d s)) = _
      rw [h', Nat.sub_self]
      simp [h]
    · have h' : Module.finrank ℝ (d s) ≠ n := fun h2 =>
        h (Submodule.eq_top_of_finrank_eq (by simpa using h2))
      change (0 : ℤ) ^ (n - Module.finrank ℝ (d s)) = _
      rw [zero_pow (by omega)]
      simp [h]
  rw [hE]
  by_contra hlt
  have hcard : (F.filter fun s => d s = ⊤).card ≤ n := by omega
  have hb : ∀ s : (F.filter fun s => d s = ⊤), ∃ m : (Fin n → ℝ) →L[ℝ] ℝ, ∃ c > 0,
      ∀ v ∈ s.1, c * ‖v‖ ≤ m v := by
    rintro ⟨s, hs⟩
    have hsF := (Finset.mem_filter.1 hs).1
    obtain ⟨S, hS⟩ := hF.rational s hsF
    exact cone_bound _ (S.finite_toSet.image _) s hS (hF.salient s hsF)
  choose m c hc hm using hb
  -- a point outside all the closed cones
  have hv : ∃ v : Fin n → ℝ, ∀ s, m s v < c s * ‖v‖ := by
    let L : (Fin n → ℝ) →ₗ[ℝ] ((F.filter fun s => d s = ⊤) → ℝ) :=
      LinearMap.pi fun s => (m s).toLinearMap
    by_cases hL : Function.Injective L
    · have h1 := LinearMap.finrank_le_finrank_of_injective hL
      have h2 : Function.Surjective L :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
            Fintype.card_coe] at h1 ⊢
          omega)).1 hL
      obtain ⟨v, hv⟩ := h2 (fun _ => -1)
      refine ⟨v, fun s => ?_⟩
      have h3 : m s v = -1 := congrFun hv s
      have := mul_nonneg (hc s).le (norm_nonneg v)
      linarith
    · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hL
      push Not at hL
      obtain ⟨v, hv, hv0⟩ := hL
      refine ⟨v, fun s => ?_⟩
      have h3 : m s v = 0 := congrFun hv s
      rw [h3]
      exact mul_pos (hc s) (norm_pos_iff.2 hv0)
  let U : Set (Fin n → ℝ) := {v | ∀ s, m s v < c s * ‖v‖}
  have hU : IsOpen U := by
    simp only [U, Set.setOf_forall]
    exact isOpen_iInter_of_finite fun s => isOpen_lt (by fun_prop) (by fun_prop)
  have hpos := hU.measure_pos MeasureTheory.volume hv
  have hsub : U ⊆ ⋃ s ∈ F.filter (fun s => d s ≠ ⊤), (d s : Set (Fin n → ℝ)) := by
    intro v hvU
    obtain ⟨s, hs, hvs⟩ := hF.complete v
    have hne : d s ≠ ⊤ := fun h => by
      have h1 := hvU ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩
      have h2 := hm ⟨s, Finset.mem_filter.2 ⟨hs, h⟩⟩ v hvs
      linarith
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hs, hne⟩))
      (Submodule.subset_span hvs)
  have hz : MeasureTheory.volume
      (⋃ s ∈ F.filter (fun s => d s ≠ ⊤), (d s : Set (Fin n → ℝ))) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff (Finset.countable_toSet _)).2 fun s hs =>
      MeasureTheory.Measure.addHaar_submodule _ _ (Finset.mem_filter.1 hs).2
  exact hpos.ne' (MeasureTheory.measure_mono_null hsub hz)

lemma sphere (k : ℕ) : simplicialEuler (evenSphere k) = 2 := by
  classical
  have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty
    (Finset.univ_nonempty (α := Fin (2 * k + 2)))
  rw [Finset.powerset_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2
      ⟨(Finset.univ_nonempty (α := Fin (2 * k + 2))).ne_empty.symm, Finset.mem_univ ∅⟩)] at h
  have h2 : (Finset.univ.erase (Finset.univ : Finset (Fin (2 * k + 2)))).filter
      (fun s => s.Nonempty) = (Finset.univ.erase Finset.univ).erase ∅ := by
    ext s
    simp [Finset.nonempty_iff_ne_empty, and_comm]
  unfold simplicialEuler evenSphere
  rw [h2]
  simp only [pow_succ, mul_neg, mul_one, Finset.sum_neg_distrib]
  have h3 : (-1 : ℤ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
  simp only [Finset.card_univ, Fintype.card_fin, h3, Finset.card_empty, pow_zero] at h
  linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_176505.main := by
  refine ⟨fun N K => ?_, fun n F hF => ?_⟩
  · obtain ⟨S, hS⟩ := OMA_Helpers.exists_polys K
    exact ⟨S, OMA_Helpers.equiv K _ hS⟩
  · have h := OMA_Helpers.toric_lower F hF
    refine ⟨h, fun hn k => ⟨OMA_Helpers.sphere k, ?_⟩⟩
    rw [OMA_Helpers.sphere k]
    omega
