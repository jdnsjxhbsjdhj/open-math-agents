import OMAStatements.S_mo_181158
import Mathlib

open OMA.S_mo_181158

namespace OMA.P_mo_181158
section
open Topology Set Filter Metric

def shearH (i j : Fin 3) (hij : i ≠ j) (H : C(ℝ, ℝ)) : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) where
  toFun x := Function.update x j (x j + H (x i))
  invFun x := Function.update x j (x j - H (x i))
  left_inv x := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [Function.update_of_ne hij]
    · simp [Function.update_of_ne hk]
  right_inv x := by
    ext k
    by_cases hk : k = j
    · subst hk; simp [Function.update_of_ne hij]
    · simp [Function.update_of_ne hk]
  continuous_toFun := by
    refine Continuous.update continuous_id j ?_
    exact (continuous_apply j).add (H.continuous.comp (continuous_apply i))
  continuous_invFun := by
    refine Continuous.update continuous_id j ?_
    exact (continuous_apply j).sub (H.continuous.comp (continuous_apply i))

theorem shearH_apply (i j : Fin 3) (hij : i ≠ j) (H : C(ℝ, ℝ)) (x : Fin 3 → ℝ) :
    shearH i j hij H x = Function.update x j (x j + H (x i)) := rfl

theorem good_slope {K : Type*} [Countable K] (φ : K → Fin 3 → ℝ) (hφ : Function.Injective φ) :
    ∃ a : ℝ, Function.Injective fun k => φ k 0 + a * φ k 1 + a ^ 2 * φ k 2 := by
  have hbad : (⋃ q : K × K, {a : ℝ | q.1 ≠ q.2 ∧
      φ q.1 0 + a * φ q.1 1 + a ^ 2 * φ q.1 2 = φ q.2 0 + a * φ q.2 1 + a ^ 2 * φ q.2 2}).Countable := by
    refine countable_iUnion fun q => Set.Finite.countable ?_
    by_cases hq : q.1 = q.2
    · simp [hq]
    let P : Polynomial ℝ := Polynomial.C (φ q.1 0 - φ q.2 0) +
      Polynomial.C (φ q.1 1 - φ q.2 1) * Polynomial.X +
      Polynomial.C (φ q.1 2 - φ q.2 2) * Polynomial.X ^ 2
    have hP : P ≠ 0 := by
      intro h0
      apply hq
      apply hφ
      have c0 := congrArg (fun r => Polynomial.coeff r 0) h0
      have c1 := congrArg (fun r => Polynomial.coeff r 1) h0
      have c2 := congrArg (fun r => Polynomial.coeff r 2) h0
      simp [P, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_X_pow, -map_sub] at c0 c1 c2
      ext i
      fin_cases i
      · simpa using by linarith
      · simpa using by linarith
      · simpa using by linarith
    refine (P.roots.toFinset.finite_toSet).subset ?_
    rintro a ⟨-, ha⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP, Polynomial.IsRoot.def]
    simp [P]
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a ∉ (⋃ q : K × K, {a : ℝ | q.1 ≠ q.2 ∧
      φ q.1 0 + a * φ q.1 1 + a ^ 2 * φ q.1 2 = φ q.2 0 + a * φ q.2 1 + a ^ 2 * φ q.2 2}) := by
    by_contra hall
    push Not at hall
    have : (Set.univ : Set ℝ).Countable := hbad.mono fun x _ => hall x
    exact not_countable (Set.countable_univ_iff.mp this)
  refine ⟨a, fun k k' h => ?_⟩
  by_contra hne
  exact ha (mem_iUnion.2 ⟨(k, k'), hne, h⟩)

theorem straighten {K : Type*} [TopologicalSpace K] [CompactSpace K] [Countable K]
    (φ : K → Fin 3 → ℝ) (hφ : IsEmbedding φ) :
    ∃ (T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)) (u : K → ℝ), IsClosedEmbedding u ∧
      ∀ k, T (φ k) = ![u k, 0, 0] := by
  obtain ⟨a, ha⟩ := good_slope φ hφ.injective
  have hc : ∀ i, Continuous fun k => φ k i := fun i => (continuous_apply i).comp hφ.continuous
  have hu : Continuous fun k => φ k 0 + a * φ k 1 + a ^ 2 * φ k 2 :=
    ((hc 0).add (continuous_const.mul (hc 1))).add (continuous_const.mul (hc 2))
  have hue := hu.isClosedEmbedding ha
  obtain ⟨g1, hg1⟩ := ContinuousMap.exists_extension' hue ⟨_, hc 1⟩
  obtain ⟨g2, hg2⟩ := ContinuousMap.exists_extension' hue ⟨_, hc 2⟩
  refine ⟨(((shearH 1 0 (by decide) ⟨fun t => a * t, by fun_prop⟩).trans
    (shearH 2 0 (by decide) ⟨fun t => a ^ 2 * t, by fun_prop⟩)).trans
    (shearH 0 1 (by decide) (-g1))).trans (shearH 0 2 (by decide) (-g2)), _, hue, fun k => ?_⟩
  have e1 := congrFun hg1 k
  have e2 := congrFun hg2 k
  simp only [Function.comp, ContinuousMap.coe_mk] at e1 e2
  ext i
  fin_cases i <;>
    simp [Homeomorph.trans_apply, shearH_apply, Function.update, e1, e2]

theorem line_equiv {K : Type*} [TopologicalSpace K] (u v : K → ℝ) (hu : IsClosedEmbedding u)
    (hv : IsClosedEmbedding v) :
    ∃ T : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), ∀ k, T ![u k, 0, 0] = ![v k, 0, 0] := by
  obtain ⟨H, hH⟩ := ContinuousMap.exists_extension' hu ⟨v, hv.continuous⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' hv ⟨u, hu.continuous⟩
  refine ⟨(((shearH 0 1 (by decide) H).trans (shearH 1 0 (by decide) (-G))).trans
    (shearH 1 0 (by decide) ⟨fun t => t, by fun_prop⟩)).trans
    (shearH 0 1 (by decide) ⟨fun t => -t, by fun_prop⟩), fun k => ?_⟩
  have e1 := congrFun hH k
  have e2 := congrFun hG k
  simp only [Function.comp, ContinuousMap.coe_mk] at e1 e2
  ext i
  fin_cases i <;>
    simp [Homeomorph.trans_apply, shearH_apply, Function.update, e1, e2]

theorem countable_equiv {K : Type*} [TopologicalSpace K] [CompactSpace K] [Countable K]
    (φ ψ : K → Fin 3 → ℝ) (hφ : IsEmbedding φ) (hψ : IsEmbedding ψ) :
    ∃ h : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), h '' range φ = range ψ := by
  obtain ⟨T1, u, hu, h1⟩ := straighten φ hφ
  obtain ⟨T2, v, hv, h2⟩ := straighten ψ hψ
  obtain ⟨T, hT⟩ := line_equiv u v hu hv
  refine ⟨(T1.trans T).trans T2.symm, ?_⟩
  rw [← range_comp]
  congr 1
  ext1 k
  simp only [Function.comp, Homeomorph.trans_apply]
  rw [h1, hT, ← h2, Homeomorph.symm_apply_apply]

def j5 (x : Fin 3 → ℝ) : Fin 5 → ℝ := ![x 0, x 1, x 2, 0, 0]

theorem j5_cont : Continuous j5 := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [j5] <;> fun_prop

theorem j5_emb : IsClosedEmbedding j5 := by
  refine Function.LeftInverse.isClosedEmbedding (f := fun y : Fin 5 → ℝ => ![y 0, y 1, y 2]) ?_ ?_
    j5_cont
  · intro x
    ext i
    fin_cases i <;> simp [j5]
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop

theorem norm_le_j5 (x : Fin 3 → ℝ) : ‖x‖ ≤ ‖j5 x‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  fin_cases i
  · exact norm_le_pi_norm (j5 x) 0
  · exact norm_le_pi_norm (j5 x) 1
  · exact norm_le_pi_norm (j5 x) 2

theorem arctan_emb : IsEmbedding Real.arctan := by
  have h := IsEmbedding.subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isEmbedding
  exact h

theorem unbounded_emb (K : Set (Fin 3 → ℝ)) (hK : ¬ IsCompact K) :
    ∃ f : K → Fin 3 → ℝ, IsEmbedding f ∧ ∀ R : ℝ, ∃ k, R < ‖f k‖ := by
  by_cases hb : Bornology.IsBounded K
  · have hcl : ¬ IsClosed K := fun h => hK (isCompact_of_isClosed_isBounded h hb)
    obtain ⟨p, hp, hpK⟩ : ∃ p, p ∈ closure K ∧ p ∉ K := by
      by_contra hcon
      push Not at hcon
      exact hcl (isClosed_of_closure_subset hcon)
    have hne : ∀ x : K, ‖(x : Fin 3 → ℝ) - p‖ ≠ 0 := by
      intro x hx
      rw [norm_eq_zero, sub_eq_zero] at hx
      exact hpK (hx ▸ x.2)
    let F : K → {y : Fin 3 → ℝ // y ≠ 0} := fun x =>
      ⟨((‖(x : Fin 3 → ℝ) - p‖ ^ 2)⁻¹) • ((x : Fin 3 → ℝ) - p), by
        refine smul_ne_zero (inv_ne_zero (pow_ne_zero _ (hne x))) (norm_ne_zero_iff.1 (hne x))⟩
    let G : {y : Fin 3 → ℝ // y ≠ 0} → Fin 3 → ℝ := fun y => ((‖(y : Fin 3 → ℝ)‖ ^ 2)⁻¹) • (y : Fin 3 → ℝ)
    have hFc : Continuous F := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun x => pow_ne_zero _ (hne x)) (by fun_prop)
    have hGc : Continuous G := by
      refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun y => pow_ne_zero _ (norm_ne_zero_iff.2 y.2)) (by fun_prop)
    have hnorm : ∀ x : K, ‖((F x : {y : Fin 3 → ℝ // y ≠ 0}) : Fin 3 → ℝ)‖ = ‖(x : Fin 3 → ℝ) - p‖⁻¹ := by
      intro x
      have := hne x
      simp only [F, norm_smul, norm_inv, norm_pow, norm_norm]
      field_simp
    have hGF : G ∘ F = fun x : K => (x : Fin 3 → ℝ) - p := by
      ext1 x
      have h1 := hne x
      simp only [Function.comp, G, hnorm]
      simp only [F, smul_smul]
      rw [show ((‖(x : Fin 3 → ℝ) - p‖⁻¹ ^ 2)⁻¹ * (‖(x : Fin 3 → ℝ) - p‖ ^ 2)⁻¹) = 1 by field_simp, one_smul]
    have hGFe : IsEmbedding (G ∘ F) := by
      rw [hGF]
      exact (Homeomorph.subRight p).isEmbedding.comp IsEmbedding.subtypeVal
    refine ⟨fun x => (F x : Fin 3 → ℝ), IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hFc hGc hGFe), fun R => ?_⟩
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 hp (|R| + 1)⁻¹ (by positivity)
    refine ⟨⟨x, hx⟩, ?_⟩
    simp only
    rw [hnorm]
    have h0 : 0 < ‖x - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hne ⟨x, hx⟩))
    rw [dist_comm, dist_eq_norm] at hd
    have := (lt_inv_comm₀ h0 (by positivity)).1 hd
    calc R ≤ |R| := le_abs_self R
      _ < |R| + 1 := by linarith
      _ < _ := this
  · refine ⟨Subtype.val, IsEmbedding.subtypeVal, fun R => ?_⟩
    by_contra hcon
    push Not at hcon
    exact hb (isBounded_iff_forall_norm_le.2 ⟨R, fun x hx => hcon ⟨x, hx⟩⟩)

theorem noncompact_fails (K : Set (Fin 3 → ℝ)) (hK : ¬ IsCompact K)
    (h : ∀ (f₁ f₂ : K → (Fin 3 → ℝ)), IsEmbedding f₁ → IsEmbedding f₂ →
      ∀ (g₁ g₂ : (Fin 3 → ℝ) → (Fin 5 → ℝ)), IsEmbedding g₁ → IsEmbedding g₂ →
      ∃ h : (Fin 5 → ℝ) ≃ₜ (Fin 5 → ℝ), h '' Set.range (g₁ ∘ f₁) = Set.range (g₂ ∘ f₂)) : False := by
  obtain ⟨f2, hf2, hunb⟩ := unbounded_emb K hK
  have hf1 : IsEmbedding fun x : K => (fun i => Real.arctan ((x : Fin 3 → ℝ) i) : Fin 3 → ℝ) :=
    (IsEmbedding.piMap fun _ : Fin 3 => arctan_emb).comp IsEmbedding.subtypeVal
  obtain ⟨θ, hθ⟩ := h _ f2 hf1 hf2 j5 j5 j5_emb.isEmbedding j5_emb.isEmbedding
  have hQ : IsCompact (θ '' closedBall (0 : Fin 5 → ℝ) 2) := (isCompact_closedBall _ _).image θ.continuous
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hQ.isBounded
  obtain ⟨k, hk⟩ := hunb R
  have hmem : j5 (f2 k) ∈ θ '' range (j5 ∘ fun x : K => (fun i => Real.arctan ((x : Fin 3 → ℝ) i) : Fin 3 → ℝ)) := by
    rw [hθ]; exact ⟨k, rfl⟩
  have hsub : j5 (f2 k) ∈ θ '' closedBall (0 : Fin 5 → ℝ) 2 := by
    refine image_mono ?_ hmem
    rintro _ ⟨x, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
    have hat : ∀ t : ℝ, |Real.arctan t| ≤ 2 := fun t => by
      rw [abs_le]
      have h1 := Real.neg_pi_div_two_lt_arctan t
      have h2 := Real.arctan_lt_pi_div_two t
      have h3 := Real.pi_lt_four
      constructor <;> linarith
    fin_cases i <;> simp [j5, hat]
  have := hR _ hsub
  linarith [norm_le_j5 (f2 k)]

end
end OMA.P_mo_181158

namespace OMA.P_mo_181158
section
open Topology Set Filter Metric

section homog
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem move_in_ball (c y : E) (r : ℝ) (hy : y ∈ ball c r) :
    ∃ ψ : E ≃ₜ E, ψ c = y ∧ ∀ u, u ∉ ball c r → ψ u = u := by
  have hr : 0 < r := pos_of_mem_ball hy
  rw [mem_ball, dist_eq_norm] at hy
  let f : E → E := fun u => u + (max 0 (1 - ‖u - c‖ / r)) • (y - c)
  let k : NNReal := ⟨‖y - c‖ / r, by positivity⟩
  have hk : k < 1 := by
    rw [← NNReal.coe_lt_coe]
    exact (div_lt_one hr).2 hy
  have hf : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ k := by
    intro u _ v _
    have e : f u - f v - ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) (u - v) =
        (max 0 (1 - ‖u - c‖ / r) - max 0 (1 - ‖v - c‖ / r)) • (y - c) := by
      simp only [f, sub_smul, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_refl', id]
      abel
    rw [e, norm_smul]
    have h1 : ‖max 0 (1 - ‖u - c‖ / r) - max 0 (1 - ‖v - c‖ / r)‖ ≤ ‖u - v‖ / r := by
      rw [Real.norm_eq_abs]
      refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero]
      refine max_le (by positivity) ?_
      rw [show (1 - ‖u - c‖ / r) - (1 - ‖v - c‖ / r) = (‖v - c‖ - ‖u - c‖) / r by ring, abs_div, abs_of_pos hr]
      refine div_le_div_of_nonneg_right ?_ hr.le
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [show v - c - (u - c) = -(u - v) by abel, norm_neg]
    calc _ ≤ ‖u - v‖ / r * ‖y - c‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = ‖y - c‖ / r * ‖u - v‖ := by ring
  have hc : Subsingleton E ∨ k < ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E).symm : E →L[ℝ] E)‖₊ = 1 := by
        have h := ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E)
        exact NNReal.eq h
      rw [this, inv_one]
      exact hk
  refine ⟨hf.toHomeomorph f hc, ?_, fun u hu => ?_⟩
  · change f c = y
    simp [f]
  · change f u = u
    rw [mem_ball, dist_eq_norm, not_lt] at hu
    have : 1 - ‖u - c‖ / r ≤ 0 := by
      rw [sub_nonpos, one_le_div hr]; exact hu
    simp [f, max_eq_left this]

theorem homog {S O : Set E} (hS : IsPreconnected S) (hO : IsOpen O) (hSO : S ⊆ O) {x y : E}
    (hx : x ∈ S) (hy : y ∈ S) : ∃ ψ : E ≃ₜ E, ψ x = y ∧ ∀ u, u ∉ O → ψ u = u := by
  refine hS.induction₂ (fun x y => ∃ ψ : E ≃ₜ E, ψ x = y ∧ ∀ u, u ∉ O → ψ u = u) ?_ ?_ ?_ hx hy
  · intro z hz
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO z (hSO hz)
    refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [ball_mem_nhds z hr] with w hw
    obtain ⟨ψ, h1, h2⟩ := move_in_ball z w r hw
    exact ⟨ψ, h1, fun u hu => h2 u fun h => hu (hrO h)⟩
  · rintro a b c - - - ⟨ψ, h1, h2⟩ ⟨ψ', h1', h2'⟩
    refine ⟨ψ.trans ψ', by simp [h1, h1'], fun u hu => by simp [h2 u hu, h2' u hu]⟩
  · rintro a b - - ⟨ψ, h1, h2⟩
    refine ⟨ψ.symm, by rw [← h1, Homeomorph.symm_apply_apply], fun u hu => ?_⟩
    rw [Homeomorph.symm_apply_eq, h2 u hu]
end homog

theorem preconn_diff {X : Type*} [TopologicalSpace X] {V L : Set X} (hV : IsPreconnected V)
    (B : X → Set X) (h1 : ∀ x ∈ V, B x ∈ 𝓝 x) (h2 : ∀ x ∈ V, B x ⊆ V)
    (h3 : ∀ x ∈ V, IsPreconnected (B x \ L))
    (h4 : ∀ x ∈ V, ∀ y ∈ V, y ∈ B x → ((B x ∩ B y) \ L).Nonempty) : IsPreconnected (V \ L) := by
  have key : ∀ x ∈ V, ∀ y ∈ V, ∃ t ⊆ V \ L, IsPreconnected t ∧ B x \ L ⊆ t ∧ B y \ L ⊆ t := by
    intro x hx y hy
    refine hV.induction₂ (fun x y => ∃ t ⊆ V \ L, IsPreconnected t ∧ B x \ L ⊆ t ∧ B y \ L ⊆ t)
      ?_ ?_ ?_ hx hy
    · intro z hz
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (h1 z hz)] with w hw hwz
      obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := h4 z hz w hw hwz
      exact ⟨B z \ L ∪ B w \ L, union_subset (sdiff_subset_sdiff_left (h2 z hz))
        (sdiff_subset_sdiff_left (h2 w hw)),
        IsPreconnected.union p ⟨hp1, hp3⟩ ⟨hp2, hp3⟩ (h3 z hz) (h3 w hw), subset_union_left, subset_union_right⟩
    · rintro a b c ha hb hc ⟨t, ht, htp, ha', hb'⟩ ⟨t', ht', htp', hb'', hc'⟩
      obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := h4 b hb b hb (mem_of_mem_nhds (h1 b hb))
      exact ⟨t ∪ t', union_subset ht ht', IsPreconnected.union p (hb' ⟨hp1, hp3⟩) (hb'' ⟨hp1, hp3⟩) htp htp',
        ha'.trans subset_union_left, hc'.trans subset_union_right⟩
    · rintro a b - - ⟨t, ht, htp, ha', hb'⟩
      exact ⟨t, ht, htp, hb', ha'⟩
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨t, ht, htp, hxt, hyt⟩ := key x hx.1 y hy.1
  exact ⟨t, ht, hxt ⟨mem_of_mem_nhds (h1 x hx.1), hx.2⟩, hyt ⟨mem_of_mem_nhds (h1 y hy.1), hy.2⟩, htp⟩

theorem rm_core {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W O K : Set E}
    (hWo : IsOpen W) (hW : IsPreconnected W) (hO : IsOpen O) (hOW : O ⊆ W) (hK : IsClosed K)
    (hKO : K ⊆ O) (hOK : IsPreconnected (O \ K)) (hne : (O \ K).Nonempty) :
    IsPreconnected (W \ K) := by
  classical
  have hr : ∀ x, ∃ r : ℝ, x ∈ W \ K → 0 < r ∧ ball x r ⊆ W \ K := by
    intro x
    by_cases hx : x ∈ W \ K
    · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (hWo.sdiff hK) x hx
      exact ⟨r, fun _ => ⟨hr, h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose r hr using hr
  have hB : ∀ x ∈ W, x ∉ O → x ∈ W \ K := fun x hx hxO => ⟨hx, fun h => hxO (hKO h)⟩
  refine preconn_diff hW (fun x => if x ∈ O then O else ball x (r x)) ?_ ?_ ?_ ?_
  · intro x hx
    by_cases hxO : x ∈ O
    · simpa [hxO] using hO.mem_nhds hxO
    · simpa [hxO] using ball_mem_nhds x (hr x (hB x hx hxO)).1
  · intro x hx
    by_cases hxO : x ∈ O
    · simpa [hxO] using hOW
    · simpa [hxO] using (hr x (hB x hx hxO)).2.trans sdiff_subset
  · intro x hx
    by_cases hxO : x ∈ O
    · simpa [hxO] using hOK
    · have h := (hr x (hB x hx hxO)).2
      have : ball x (r x) \ K = ball x (r x) := by
        ext u; exact ⟨fun h => h.1, fun hu => ⟨hu, (h hu).2⟩⟩
      simp only [hxO, if_false, this]
      exact isPreconnected_ball
  · intro x hx y hy hyx
    by_cases hxO : x ∈ O <;> by_cases hyO : y ∈ O <;> simp only [hxO, hyO, if_true, if_false] at hyx ⊢
    · simpa using hne
    · exact ⟨y, ⟨hyx, hyO⟩, ((hr x (hB x hx hxO)).2 hyx).2⟩
    · exact ⟨y, ⟨hyx, mem_ball_self (hr y (hB y hy hyO)).1⟩, ((hr x (hB x hx hxO)).2 hyx).2⟩

def L2 : Set (Fin 5 → ℝ) := {x | x 3 = 0 ∧ x 4 = 0}

theorem L2_closed : IsClosed L2 :=
  (isClosed_eq (continuous_apply 3) continuous_const).inter
    (isClosed_eq (continuous_apply 4) continuous_const)

theorem L2_dense : Dense (L2ᶜ) := by
  have h : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
  have h2 : Dense ((fun x : Fin 5 → ℝ => x 3) ⁻¹' ({0}ᶜ : Set ℝ)) :=
    h.preimage (isOpenMap_eval (X := fun _ : Fin 5 => ℝ) 3)
  refine h2.mono ?_
  intro x hx h
  exact hx h.1

theorem box_punct (w : ℝ × ℝ) (r : ℝ) (hr : 0 < r) (p : ℝ × ℝ) : IsPreconnected (ball w r \ {p}) := by
  let m : ℝ × ℝ → ℝ × ℝ := fun q => (w.1 + r * (2 / Real.pi) * Real.arctan q.1, w.2 + r * (2 / Real.pi) * Real.arctan q.2)
  have hpi := Real.pi_pos
  have hc : r * (2 / Real.pi) ≠ 0 := by positivity
  have hmc : Continuous m := by
    have := Real.continuous_arctan
    fun_prop
  have hinj : Function.Injective m := by
    intro a b hab
    simp only [m, Prod.mk.injEq, add_right_inj, mul_right_inj' hc] at hab
    exact Prod.ext (Real.arctan_injective hab.1) (Real.arctan_injective hab.2)
  have hrange : ∀ u ∈ ball w r, ∃ q, m q = u := by
    have aux : ∀ a b : ℝ, |a - b| < r → ∃ t, b + r * (2 / Real.pi) * Real.arctan t = a := by
      intro a b hab
      have : (a - b) / (r * (2 / Real.pi)) ∈ range Real.arctan := by
        rw [Real.range_arctan]
        rw [abs_lt] at hab
        have hp : 0 < r * (2 / Real.pi) := by positivity
        constructor
        · rw [lt_div_iff₀ hp]
          have : -(Real.pi / 2) * (r * (2 / Real.pi)) = -r := by field_simp
          linarith
        · rw [div_lt_iff₀ hp]
          have : (Real.pi / 2) * (r * (2 / Real.pi)) = r := by field_simp
          linarith
      obtain ⟨t, ht⟩ := this
      refine ⟨t, ?_⟩
      rw [ht]; field_simp; ring
    intro u hu
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hu
    obtain ⟨s, hs⟩ := aux _ _ hu.1
    obtain ⟨t, ht⟩ := aux _ _ hu.2
    exact ⟨(s, t), Prod.ext hs ht⟩
  have hmem : ∀ q, m q ∈ ball w r := by
    have aux : ∀ t b : ℝ, |b + r * (2 / Real.pi) * Real.arctan t - b| < r := by
      intro t b
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < r * (2 / Real.pi))]
      have : |Real.arctan t| < Real.pi / 2 := abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan t], Real.arctan_lt_pi_div_two t⟩
      calc r * (2 / Real.pi) * |Real.arctan t| < r * (2 / Real.pi) * (Real.pi / 2) := by gcongr
        _ = r := by field_simp
    intro q
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨aux _ _, aux _ _⟩
  have e : ball w r \ {p} = m '' (m ⁻¹' {p})ᶜ := by
    ext u
    constructor
    · rintro ⟨hu, hup⟩
      obtain ⟨q, rfl⟩ := hrange u hu
      exact ⟨q, hup, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hmem q, hq⟩
  rw [e]
  have hct : (m ⁻¹' {p}).Countable := (countable_singleton p).preimage hinj
  refine IsPreconnected.image ?_ m hmc.continuousOn
  refine (hct.isPathConnected_compl_of_one_lt_rank ?_).isConnected.isPreconnected
  exact Module.one_lt_rank_of_one_lt_finrank (by simp)

theorem codim2 {V : Set (Fin 5 → ℝ)} (hVo : IsOpen V) (hV : IsPreconnected V) :
    IsPreconnected (V \ L2) := by
  have hr : ∀ x, ∃ r : ℝ, x ∈ V → 0 < r ∧ ball x r ⊆ V := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hVo x hx
      exact ⟨r, fun _ => ⟨hr, h⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose r hr using hr
  refine preconn_diff hV (fun x => ball x (r x)) (fun x hx => ball_mem_nhds x (hr x hx).1)
    (fun x hx => (hr x hx).2) ?_ ?_
  · intro x hx
    have hrx := (hr x hx).1
    let m : (Fin 5 → ℝ) × (ℝ × ℝ) → (Fin 5 → ℝ) := fun q => ![q.1 0, q.1 1, q.1 2, q.2.1, q.2.2]
    have hm : Continuous m := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [m] <;> fun_prop
    have e : ball x (r x) \ L2 = m '' (ball x (r x) ×ˢ (ball (x 3, x 4) (r x) \ {(0, 0)})) := by
      ext u
      constructor
      · rintro ⟨hu, huL⟩
        refine ⟨(u, (u 3, u 4)), ⟨hu, ?_, ?_⟩, ?_⟩
        · rw [mem_ball, Prod.dist_eq, max_lt_iff]
          exact ⟨(dist_le_pi_dist u x 3).trans_lt hu, (dist_le_pi_dist u x 4).trans_lt hu⟩
        · intro h
          simp only [mem_singleton_iff, Prod.mk.injEq] at h
          exact huL h
        · ext i; fin_cases i <;> rfl
      · rintro ⟨⟨u, v⟩, ⟨hu, hv, hv0⟩, rfl⟩
        rw [mem_ball, Prod.dist_eq, max_lt_iff] at hv
        refine ⟨?_, fun h => hv0 (Prod.ext h.1 h.2)⟩
        rw [mem_ball, dist_pi_lt_iff hrx]
        intro i
        have hu' := (dist_pi_lt_iff hrx).1 hu
        fin_cases i
        · exact hu' 0
        · exact hu' 1
        · exact hu' 2
        · exact hv.1
        · exact hv.2
    rw [e]
    exact (isPreconnected_ball.prod (box_punct _ _ hrx _)).image m hm.continuousOn
  · intro x hx y hy hyx
    have : (ball x (r x) ∩ ball y (r y) ∩ L2ᶜ).Nonempty :=
      L2_dense.inter_open_nonempty _ (isOpen_ball.inter isOpen_ball) ⟨y, hyx, mem_ball_self (hr y hy).1⟩
    exact this

end
end OMA.P_mo_181158

namespace OMA.P_mo_181158
section
open Topology Set Filter Metric

section coc
variable {G : Type} [Group G]

def LC {X : Type*} [TopologicalSpace X] (ρ : X → X → G) (x : X) : Prop :=
  ∃ s : X → G, ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ρ y z = (s y)⁻¹ * s z

def TrivOn {X : Type*} [TopologicalSpace X] (ρ : X → X → G) (s : X → G) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ S, ∀ z ∈ U ∩ S, ρ y z = (s y)⁻¹ * s z

theorem LC.pull {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {ρ : X → X → G} {f : Z → X}
    {z : Z} (hf : ContinuousAt f z) (h : LC ρ (f z)) : LC (fun a b => ρ (f a) (f b)) z := by
  obtain ⟨s, U, hU, h⟩ := h
  exact ⟨s ∘ f, f ⁻¹' U, hf hU, fun y hy z hz => h _ hy _ hz⟩

theorem LC.congr {X : Type*} [TopologicalSpace X] {ρ ρ' : X → X → G} {x : X} (h : LC ρ x)
    (hU : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ρ' y z = ρ y z) : LC ρ' x := by
  obtain ⟨s, U, hU', h⟩ := h
  obtain ⟨V, hV, h'⟩ := hU
  exact ⟨s, U ∩ V, inter_mem hU' hV, fun y hy z hz => (h' y hy.2 z hz.2).trans (h y hy.1 z hz.1)⟩

theorem TrivOn.mono {X : Type*} [TopologicalSpace X] {ρ : X → X → G} {s : X → G} {S T : Set X}
    (h : TrivOn ρ s S) (hT : T ⊆ S) : TrivOn ρ s T := by
  intro x hx
  obtain ⟨U, hU, h⟩ := h x (hT hx)
  exact ⟨U, hU, fun y hy z hz => h y ⟨hy.1, hT hy.2⟩ z ⟨hz.1, hT hz.2⟩⟩

theorem TrivOn.pull {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {ρ : X → X → G}
    {s : X → G} {S : Set X} (h : TrivOn ρ s S) {f : Z → X} (hf : Continuous f) {T : Set Z}
    (hT : MapsTo f T S) : TrivOn (fun a b => ρ (f a) (f b)) (s ∘ f) T := by
  intro z hz
  obtain ⟨U, hU, h⟩ := h (f z) (hT hz)
  exact ⟨f ⁻¹' U, hf.continuousAt hU, fun y hy z hz => h _ ⟨hy.1, hT hy.2⟩ _ ⟨hz.1, hT hz.2⟩⟩

theorem const_of_loc {X α : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) (f : X → α)
    (h : ∀ x ∈ S, ∃ U ∈ 𝓝 x, ∀ y ∈ U ∩ S, f y = f x) : ∀ x ∈ S, ∀ y ∈ S, f x = f y := by
  intro x hx y hy
  refine hS.induction₂ (fun x y => f x = f y) ?_ (fun a b c _ _ _ h1 h2 => h1.trans h2)
    (fun a b _ _ h => h.symm) hx hy
  intro z hz
  obtain ⟨U, hU, h⟩ := h z hz
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hU] with w hw hwU
  exact (h w ⟨hwU, hw⟩).symm

theorem TrivOn.ratio {X : Type*} [TopologicalSpace X] {ρ : X → X → G} {s s' : X → G} {S : Set X}
    (hS : IsPreconnected S) (h : TrivOn ρ s S) (h' : TrivOn ρ s' S) :
    ∀ x ∈ S, ∀ y ∈ S, s x * (s' x)⁻¹ = s y * (s' y)⁻¹ := by
  refine const_of_loc hS (fun x => s x * (s' x)⁻¹) fun x hx => ?_
  obtain ⟨U, hU, h1⟩ := h x hx
  obtain ⟨V, hV, h2⟩ := h' x hx
  refine ⟨U ∩ V, inter_mem hU hV, fun y hy => ?_⟩
  have e1 := h1 x ⟨mem_of_mem_nhds hU, hx⟩ y ⟨hy.1.1, hy.2⟩
  have e2 := h2 x ⟨mem_of_mem_nhds hV, hx⟩ y ⟨hy.1.2, hy.2⟩
  rw [e1, inv_mul_eq_iff_eq_mul] at e2
  change s y * (s' y)⁻¹ = s x * (s' x)⁻¹
  rw [e2]; group

theorem glue {X : Type*} [TopologicalSpace X] {ρ : X → X → G} {A B : Set X} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) (hne : (A ∩ B).Nonempty)
    (hLC : ∀ x ∈ A ∩ B, LC ρ x) {sA sB : X → G} (hsA : TrivOn ρ sA A) (hsB : TrivOn ρ sB B) :
    ∃ s, TrivOn ρ s (A ∪ B) := by
  classical
  obtain ⟨p, hp⟩ := hne
  let c := sA p * (sB p)⁻¹
  have hr := TrivOn.ratio hAB (hsA.mono inter_subset_left) (hsB.mono inter_subset_right)
  let s : X → G := fun y => if y ∈ A then sA y else c * sB y
  have s1 : ∀ y ∈ A, s y = sA y := fun y hy => by simp [s, hy]
  have s2 : ∀ y ∈ B, s y = c * sB y := fun y hy => by
    by_cases hyA : y ∈ A
    · rw [s1 y hyA]
      have := hr p hp y ⟨hyA, hy⟩
      simp only [c]
      rw [this]; group
    · simp [s, hyA]
  refine ⟨s, fun x hx => ?_⟩
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
  · obtain ⟨s0, U0, hU0, h0⟩ := hLC x ⟨hxA, hxB⟩
    obtain ⟨UA, hUA, hA'⟩ := hsA x hxA
    obtain ⟨UB, hUB, hB'⟩ := hsB x hxB
    have key : ∀ y ∈ (U0 ∩ (UA ∩ UB)) ∩ (A ∪ B), s y = s x * (s0 x)⁻¹ * s0 y := by
      rintro y ⟨⟨hy0, hyA, hyB⟩, hy | hy⟩
      · have e1 := hA' x ⟨mem_of_mem_nhds hUA, hxA⟩ y ⟨hyA, hy⟩
        have e2 := h0 x (mem_of_mem_nhds hU0) y hy0
        rw [e2, eq_inv_mul_iff_mul_eq] at e1
        rw [s1 y hy, s1 x hxA, ← e1]; group
      · have e1 := hB' x ⟨mem_of_mem_nhds hUB, hxB⟩ y ⟨hyB, hy⟩
        have e2 := h0 x (mem_of_mem_nhds hU0) y hy0
        rw [e2, eq_inv_mul_iff_mul_eq] at e1
        rw [s2 y hy, s2 x hxB, ← e1]; group
    refine ⟨U0 ∩ (UA ∩ UB), inter_mem hU0 (inter_mem hUA hUB), fun y hy z hz => ?_⟩
    rw [key y hy, key z hz, h0 y hy.1.1 z hz.1.1]; group
  · obtain ⟨UA, hUA, hA'⟩ := hsA x hxA
    refine ⟨UA ∩ Bᶜ, inter_mem hUA (hB.isOpen_compl.mem_nhds hxB), fun y hy z hz => ?_⟩
    have hyA : y ∈ A := hy.2.resolve_right hy.1.2
    have hzA : z ∈ A := hz.2.resolve_right hz.1.2
    rw [s1 y hyA, s1 z hzA]
    exact hA' y ⟨hy.1.1, hyA⟩ z ⟨hz.1.1, hzA⟩
  · obtain ⟨UA, hUA, hA'⟩ := hsB x hxB
    refine ⟨UA ∩ Aᶜ, inter_mem hUA (hA.isOpen_compl.mem_nhds hxA), fun y hy z hz => ?_⟩
    have hyA : y ∈ B := hy.2.resolve_left hy.1.2
    have hzA : z ∈ B := hz.2.resolve_left hz.1.2
    rw [s2 y hyA, s2 z hzA, hA' y ⟨hy.1.1, hyA⟩ z ⟨hz.1.1, hzA⟩]; group
  · exact absurd hx (by simp [hxA, hxB])

def Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

theorem Q_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc

theorem square_triv (ρ : ℝ × ℝ → ℝ × ℝ → G) (h : ∀ x ∈ Q, LC ρ x) : ∃ s, TrivOn ρ s Q := by
  choose! s U hU hs using h
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun x : Q => interior (U x)) Q_compact
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.2 (hU x hx)⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  let I : ℕ → Set ℝ := fun i => Icc (i / N) ((i + 1 : ℕ) / N)
  have hle : ∀ i j : ℕ, i ≤ j → (i : ℝ) / N ≤ j / N := fun i j hij => by gcongr
  have hNN : ((n + 1 : ℕ) : ℝ) / N = 1 := by rw [hN]; push_cast; field_simp
  have hcell : ∀ i j : ℕ, i < n + 1 → j < n + 1 → ∃ s, TrivOn ρ s (I i ×ˢ I j) := by
    intro i j hi hj
    have hmem : ((i : ℝ) / N, (j : ℝ) / N) ∈ Q := by
      refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
      · rw [← hNN]; exact hle i (n + 1) hi.le
      · rw [← hNN]; exact hle j (n + 1) hj.le
    obtain ⟨x, hx⟩ := hball _ hmem
    refine ⟨s x, fun y hy => ⟨univ, univ_mem, fun y hy z hz => ?_⟩⟩
    have hsub : I i ×ˢ I j ⊆ U x := by
      refine Subset.trans ?_ (hx.trans interior_subset)
      have aux : ∀ (k : ℕ) (t : ℝ), t ∈ I k → dist t (k / N) < δ := by
        intro k t ht
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
        have h2 := ht.2
        push_cast at h2
        rw [add_div] at h2
        linarith
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨aux i a ha, aux j b hb⟩
    exact hs x x.2 y (hsub hy.2) z (hsub hz.2)
  have hsubQ : ∀ m j : ℕ, m ≤ n + 1 → j < n + 1 → Icc (0 : ℝ) (m / N) ×ˢ I j ⊆ Q := by
    intro m j hm hj
    refine prod_mono (Icc_subset_Icc le_rfl ?_) (Icc_subset_Icc (by positivity) ?_)
    · rw [← hNN]; exact hle _ _ hm
    · rw [← hNN]; exact hle _ _ hj
  have hrow : ∀ j : ℕ, j < n + 1 → ∀ m : ℕ, m ≤ n + 1 → ∃ s, TrivOn ρ s (Icc (0 : ℝ) (m / N) ×ˢ I j) := by
    intro j hj m
    induction m with
    | zero =>
      intro _
      obtain ⟨s, hs⟩ := hcell 0 j (Nat.succ_pos n) hj
      exact ⟨s, hs.mono (prod_mono (Icc_subset_Icc (by simp) (hle 0 1 (by simp))) Subset.rfl)⟩
    | succ m ih =>
      intro hm
      obtain ⟨s1, hs1⟩ := ih (by omega)
      obtain ⟨s2, hs2⟩ := hcell m j (by omega) hj
      have e : Icc (0 : ℝ) ((m + 1 : ℕ) / N) ×ˢ I j = Icc (0 : ℝ) (m / N) ×ˢ I j ∪ I m ×ˢ I j := by
        rw [← union_prod, Icc_union_Icc_eq_Icc (by positivity) (hle _ _ (Nat.le_succ m))]
      rw [e]
      refine glue (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc) ?_ ?_ ?_ hs1 hs2
      · exact (((convex_Icc _ _).prod (convex_Icc _ _)).inter ((convex_Icc _ _).prod (convex_Icc _ _))).isPreconnected
      · exact ⟨((m : ℝ) / N, (j : ℝ) / N), ⟨⟨by positivity, le_rfl⟩, ⟨le_rfl, hle _ _ (Nat.le_succ j)⟩⟩,
          ⟨⟨le_rfl, hle _ _ (Nat.le_succ m)⟩, ⟨le_rfl, hle _ _ (Nat.le_succ j)⟩⟩⟩
      · intro x hx
        have hxQ := hsubQ m j (by omega) hj hx.1
        exact ⟨s x, U x, hU x hxQ, hs x hxQ⟩
  have hcol : ∀ m : ℕ, m ≤ n + 1 → ∃ s, TrivOn ρ s (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (m / N)) := by
    intro m
    induction m with
    | zero =>
      intro _
      obtain ⟨s, hs⟩ := hrow 0 (Nat.succ_pos n) (n + 1) le_rfl
      rw [hNN] at hs
      exact ⟨s, hs.mono (prod_mono Subset.rfl (Icc_subset_Icc (by simp) (hle 0 1 (by simp))))⟩
    | succ m ih =>
      intro hm
      obtain ⟨s1, hs1⟩ := ih (by omega)
      obtain ⟨s2, hs2⟩ := hrow m (by omega) (n + 1) le_rfl
      rw [hNN] at hs2
      have e : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) ((m + 1 : ℕ) / N) =
          Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (m / N) ∪ Icc (0 : ℝ) 1 ×ˢ I m := by
        rw [← prod_union, Icc_union_Icc_eq_Icc (by positivity) (hle _ _ (Nat.le_succ m))]
      rw [e]
      refine glue (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc) ?_ ?_ ?_ hs1 hs2
      · exact (((convex_Icc _ _).prod (convex_Icc _ _)).inter ((convex_Icc _ _).prod (convex_Icc _ _))).isPreconnected
      · exact ⟨((0 : ℝ), (m : ℝ) / N), ⟨⟨le_rfl, zero_le_one⟩, ⟨by positivity, le_rfl⟩⟩,
          ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hle _ _ (Nat.le_succ m)⟩⟩⟩
      · intro x hx
        have hxQ : x ∈ Q := by
          have := hsubQ (n + 1) m le_rfl (by omega)
          rw [hNN] at this
          exact this hx.2
        exact ⟨s x, U x, hU x hxQ, hs x hxQ⟩
  obtain ⟨s, hs⟩ := hcol (n + 1) le_rfl
  rw [hNN] at hs
  exact ⟨s, hs⟩

def TrivLoop {X : Type*} (ρ : X → X → G) (α : ℝ → X) : Prop :=
  ∃ s : ℝ → G, TrivOn (fun t t' => ρ (α t) (α t')) s (Icc 0 1) ∧ s 0 = s 1

theorem transfer {X : Type*} [TopologicalSpace X] (ρ : X → X → G) (F : ℝ × ℝ → X) (hF : Continuous F)
    (hLC : ∀ x ∈ Q, LC ρ (F x)) (hs : ∀ τ ∈ Icc (0 : ℝ) 1, F (0, τ) = F (1, τ))
    (h1 : TrivLoop ρ fun t => F (t, 1)) : TrivLoop ρ fun t => F (t, 0) := by
  obtain ⟨s, hsQ⟩ := square_triv (fun a b => ρ (F a) (F b)) fun x hx => (hLC x hx).pull hF.continuousAt
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have pre : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
  have b0 := hsQ.pull (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop) (T := Icc 0 1) fun t ht => ⟨ht, m0⟩
  have b1 := hsQ.pull (f := fun t : ℝ => (t, (1 : ℝ))) (by fun_prop) (T := Icc 0 1) fun t ht => ⟨ht, m1⟩
  have c0 := hsQ.pull (f := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) (T := Icc 0 1) fun t ht => ⟨m0, ht⟩
  have c1 := hsQ.pull (f := fun t : ℝ => ((1 : ℝ), t)) (by fun_prop) (T := Icc 0 1) fun t ht => ⟨m1, ht⟩
  have c0' : TrivOn (fun a b => ρ (F (1, a)) (F (1, b))) (s ∘ fun t : ℝ => ((0 : ℝ), t)) (Icc 0 1) := by
    intro x hx
    obtain ⟨U, hU, h⟩ := c0 x hx
    refine ⟨U, hU, fun y hy z hz => ?_⟩
    have := h y hy z hz
    simp only at this ⊢
    rwa [hs y hy.2, hs z hz.2] at this
  obtain ⟨s', hs', hs01⟩ := h1
  have e1 := TrivOn.ratio pre b1 hs' 0 m0 1 m1
  have e2 := TrivOn.ratio pre c1 c0' 0 m0 1 m1
  rw [hs01] at e1
  have e3 := mul_right_cancel e1
  simp only [Function.comp] at e2 e3
  rw [e3, mul_inv_cancel, mul_inv_eq_one] at e2
  exact ⟨_, b0, e2.symm⟩

theorem trivLoop_const {X : Type*} [TopologicalSpace X] (ρ : X → X → G) (p : X) (h : LC ρ p) :
    TrivLoop ρ fun _ => p := by
  obtain ⟨s, U, hU, h⟩ := h
  refine ⟨fun _ => 1, fun x _ => ⟨univ, univ_mem, fun y _ z _ => ?_⟩, rfl⟩
  change ρ p p = _
  rw [h p (mem_of_mem_nhds hU) p (mem_of_mem_nhds hU)]; simp

theorem approx1 (c : ℝ → ℝ) (hc : Continuous c) (h01 : c 0 = c 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ q : ℝ → ℝ, ContDiff ℝ 1 q ∧ q 0 = q 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, |q t - c t| < ε := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 c hc.continuousOn (ε / 4) (by positivity)
  refine ⟨fun t => p.eval t - t * (p.eval 1 - p.eval 0), ?_, by ring, fun t ht => ?_⟩
  · have : ContDiff ℝ 1 fun t => p.eval t := by simpa using p.contDiff_aeval (𝕜 := ℝ) (n := 1)
    fun_prop
  · have h0 := hp 0 ⟨le_rfl, zero_le_one⟩
    have h1 := hp 1 ⟨zero_le_one, le_rfl⟩
    have h2 := hp t ht
    rw [abs_lt] at *
    obtain ⟨t0, t1⟩ := ht
    have hd : |p.eval 1 - p.eval 0| ≤ ε / 2 := by rw [abs_le]; constructor <;> linarith
    have hm : |t * (p.eval 1 - p.eval 0)| ≤ ε / 2 := by
      rw [abs_mul, abs_of_nonneg t0]
      calc t * |p.eval 1 - p.eval 0| ≤ 1 * |p.eval 1 - p.eval 0| := by gcongr
        _ ≤ ε / 2 := by linarith
    rw [abs_le] at hm
    constructor <;> linarith

abbrev E5 := Fin 5 → ℝ

theorem line_step (K : Set E5) (α β : ℝ → E5) (hα : Continuous α) (hβ : Continuous β)
    (ha : α 0 = α 1) (hb : β 0 = β 1)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • α t + τ • β t ∉ K) :
    ∃ Z : Set E5, IsCompact Z ∧ Disjoint Z K ∧
      ∀ ρ : E5 → E5 → G, (∀ x ∈ Z, LC ρ x) → TrivLoop ρ β → TrivLoop ρ α := by
  let F : ℝ × ℝ → E5 := fun q => (1 - q.2) • α q.1 + q.2 • β q.1
  have hF : Continuous F := by fun_prop
  refine ⟨F '' Q, Q_compact.image hF, ?_, fun ρ hρ h => ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨⟨t, τ⟩, ⟨ht, hτ⟩, rfl⟩
    exact hK t ht τ hτ
  · have := transfer ρ F hF (fun x hx => hρ _ (mem_image_of_mem F hx)) (fun τ _ => by simp [F, ha, hb])
      (by simpa [F] using h)
    simpa [F] using this

theorem contract5 (K : Set E5) (hKc : IsCompact K) (hKL : K ⊆ L2) (α : ℝ → E5) (hα : Continuous α)
    (h01 : α 0 = α 1) (hαK : ∀ t ∈ Icc (0 : ℝ) 1, α t ∉ K) :
    ∃ Z : Set E5, IsCompact Z ∧ Disjoint Z K ∧
      ∀ ρ : E5 → E5 → G, (∀ x ∈ Z, LC ρ x) → TrivLoop ρ α := by
  have hc : ∀ i, Continuous fun t => α t i := fun i => (continuous_apply i).comp hα
  have hIc : IsCompact (α '' Icc 0 1) := isCompact_Icc.image hα
  obtain ⟨δ, hδ, hth⟩ := hIc.exists_thickening_subset_open hKc.isClosed.isOpen_compl
    (by rintro _ ⟨t, ht, rfl⟩; exact hαK t ht)
  obtain ⟨q3, hq3, hq3', hq3''⟩ := approx1 _ (hc 3) (congrFun h01 3) (δ / 2) (by positivity)
  obtain ⟨q4, hq4, hq4', hq4''⟩ := approx1 _ (hc 4) (congrFun h01 4) (δ / 2) (by positivity)
  have hdense := (hq3.prodMk hq4).dense_compl_range_of_finrank_lt_finrank (by simp)
  obtain ⟨w, hw, hwr⟩ := hdense.exists_mem_open (isOpen_ball (x := ((0 : ℝ), (0 : ℝ))) (ε := δ / 2))
    ⟨_, mem_ball_self (by positivity)⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hwr
  simp only [sub_zero] at hwr
  let β1 : ℝ → E5 := fun t => ![α t 0, α t 1, α t 2, q3 t - w.1, q4 t - w.2]
  have hβ1 : Continuous β1 := by
    have h3 := hq3.continuous
    have h4 := hq4.continuous
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [β1] <;> fun_prop
  have hβ1' : β1 0 = β1 1 := by simp only [β1, h01, hq3', hq4']
  have hβL : ∀ t, ¬ (β1 t 3 = 0 ∧ β1 t 4 = 0) := by
    rintro t ⟨h3, h4⟩
    refine hw ⟨t, Prod.ext ?_ ?_⟩
    · exact sub_eq_zero.1 h3
    · exact sub_eq_zero.1 h4
  have hclose : ∀ t ∈ Icc (0 : ℝ) 1, ‖β1 t - α t‖ < δ := by
    intro t ht
    have h3 := hq3'' t ht
    have h4 := hq4'' t ht
    rw [pi_norm_lt_iff hδ]
    intro i
    obtain ⟨w1, w2⟩ := hwr
    rw [abs_lt] at h3 h4 w1 w2
    fin_cases i
    · simpa [β1] using hδ
    · simpa [β1] using hδ
    · simpa [β1] using hδ
    · simp only [β1, Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      change -δ < q3 t - w.1 - α t 3 ∧ q3 t - w.1 - α t 3 < δ
      constructor <;> linarith
    · simp only [β1, Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      change -δ < q4 t - w.2 - α t 4 ∧ q4 t - w.2 - α t 4 < δ
      constructor <;> linarith
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hKc.isBounded
  obtain ⟨R', hR'⟩ := isBounded_iff_forall_norm_le.1 (isCompact_Icc.image hβ1 : IsCompact (β1 '' Icc 0 1)).isBounded
  let M := |R| + |R'| + 1
  let v : E5 := ![M, 0, 0, 0, 0]
  let β2 : ℝ → E5 := fun t => β1 t + v
  have hβ2 : Continuous β2 := by fun_prop
  let p : E5 := ![|R| + 1, 0, 0, 0, 0]
  have hbig : ∀ x : E5, |R| + 1 ≤ x 0 → x ∉ K := by
    intro x hx hxK
    have h1 := (norm_le_pi_norm x 0).trans (hR x hxK)
    rw [Real.norm_eq_abs] at h1
    linarith [le_abs_self (x 0), le_abs_self R]
  obtain ⟨Z1, hZ1, hZ1', T1⟩ := line_step (G := G) K α β1 hα hβ1 h01 hβ1' (by
    intro t ht τ hτ
    refine hth (mem_thickening_iff.2 ⟨α t, mem_image_of_mem _ ht, ?_⟩)
    rw [dist_eq_norm, show (1 - τ) • α t + τ • β1 t - α t = τ • (β1 t - α t) by module, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hτ.1]
    calc τ * ‖β1 t - α t‖ ≤ 1 * ‖β1 t - α t‖ := by gcongr; exact hτ.2
      _ < δ := by rw [one_mul]; exact hclose t ht)
  obtain ⟨Z2, hZ2, hZ2', T2⟩ := line_step (G := G) K β1 β2 hβ1 hβ2 hβ1' (by simp only [β2, hβ1']) (by
    intro t ht τ hτ hmem
    have e : (1 - τ) • β1 t + τ • β2 t = β1 t + τ • v := by simp only [β2]; module
    rw [e] at hmem
    have h := hKL hmem
    refine hβL t ⟨?_, ?_⟩
    · have := h.1; simpa [v] using this
    · have := h.2; simpa [v] using this)
  obtain ⟨Z3, hZ3, hZ3', T3⟩ := line_step (G := G) K β2 (fun _ => p) hβ2 continuous_const
    (by simp only [β2, hβ1']) rfl (by
    intro t ht τ hτ
    apply hbig
    have h1 := (norm_le_pi_norm (β1 t) 0).trans (hR' _ (mem_image_of_mem _ ht))
    rw [Real.norm_eq_abs, abs_le] at h1
    have h2 : |R| + 1 ≤ β2 t 0 := by
      have : β2 t 0 = β1 t 0 + M := rfl
      rw [this]
      linarith [le_abs_self R', h1.1]
    have h3 : ((1 - τ) • β2 t + τ • p) 0 = (1 - τ) * β2 t 0 + τ * (|R| + 1) := by simp [p]
    rw [h3]
    nlinarith [hτ.1, hτ.2])
  have hpK : p ∉ K := hbig p (by simp [p])
  refine ⟨Z1 ∪ (Z2 ∪ (Z3 ∪ {p})), hZ1.union (hZ2.union (hZ3.union isCompact_singleton)), ?_, fun ρ hρ => ?_⟩
  · simp only [disjoint_union_left, disjoint_singleton_left]
    exact ⟨hZ1', hZ2', hZ3', hpK⟩
  · refine T1 ρ (fun x hx => hρ x (Or.inl hx)) (T2 ρ (fun x hx => hρ x (Or.inr (Or.inl hx)))
      (T3 ρ (fun x hx => hρ x (Or.inr (Or.inr (Or.inl hx)))) (trivLoop_const ρ p (hρ p ?_))))
    exact Or.inr (Or.inr (Or.inr rfl))

end coc
end
end OMA.P_mo_181158

namespace OMA.P_mo_181158
section
open Topology Set Filter Metric

abbrev A := AddCircle (1 : ℝ)
abbrev W := A × (ℝ × ℝ)

theorem A_rep (s : A) : ∃ r : ℝ, s = (r : A) ∧ |r| ≤ 1 / 2 ∧ ‖s‖ = |r| := by
  induction s using QuotientAddGroup.induction_on with
  | H t =>
    have h1 : |t - round t| ≤ 1 / 2 := abs_sub_round t
    have h2 : ((t - round t : ℝ) : A) = (t : A) := by
      rw [AddCircle.coe_sub, sub_eq_self]
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round t, by simp⟩
    refine ⟨t - round t, h2.symm, h1, ?_⟩
    change ‖(t : A)‖ = _
    rw [← h2]
    exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using h1)

theorem A_norm {r : ℝ} (h : |r| ≤ 1 / 2) : ‖(r : A)‖ = |r| :=
  (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using h)

theorem A_one : ((1 : ℝ) : A) = 0 := AddCircle.coe_period 1

theorem A_norm_le (r : ℝ) : ‖(r : A)‖ ≤ |r| := by
  rw [AddCircle.norm_eq]
  simpa using round_le r 0

theorem A_eq {r r' : ℝ} (h : (r : A) = (r' : A)) : ∃ n : ℤ, r - r' = n := by
  have : ((r - r' : ℝ) : A) = 0 := by rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 this
  exact ⟨n, by simpa using hn.symm⟩

noncomputable def hf : A := ((1 / 2 : ℝ) : A)

theorem hf_add : hf + hf = 0 := by
  rw [hf, ← AddCircle.coe_add]; norm_num

theorem half_sum (s : A) : ‖s‖ + ‖s + hf‖ = 1 / 2 := by
  obtain ⟨r, rfl, hr, hn⟩ := A_rep s
  rw [hn]
  rw [abs_le] at hr
  rcases le_or_gt 0 r with h | h
  · have e : (r : A) + hf = ((r - 1 / 2 : ℝ) : A) := by
      rw [AddCircle.coe_sub, hf, eq_sub_iff_add_eq, add_assoc]
      have := hf_add; rw [hf] at this; rw [this, add_zero]
    rw [e, A_norm (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg h, abs_of_nonpos (by linarith)]
    ring
  · have e : (r : A) + hf = ((r + 1 / 2 : ℝ) : A) := by rw [AddCircle.coe_add, hf]
    rw [e, A_norm (by rw [abs_le]; constructor <;> linarith), abs_of_neg h, abs_of_nonneg (by linarith)]
    ring

def GA (w : W) : Prop := ‖w.1‖ ^ 2 + w.2.1 ^ 2 < 1 / 9
noncomputable def tw (w : W) : W := (w.1 + hf, (w.2.2, w.2.1))

theorem tw_tw (w : W) : tw (tw w) = w := by
  simp only [tw, add_assoc, hf_add, add_zero]

theorem tw_cont : Continuous tw := by unfold tw; fun_prop

section model
variable {G : Type} [Group G]
open Classical in
noncomputable def sg (a : G) (y : ℝ) : G := if 0 ≤ y then a else 1
open Classical in
noncomputable def J (a : G) (w w' : W) : G := if GA w then 1 else (sg a w.2.2)⁻¹ * sg a w'.2.2
noncomputable def rloc (a b : G) (w w' : W) : G := J a w w' * J b (tw w) (tw w')
open Classical in
noncomputable def kap (a b : G) (w : W) : G :=
  if ‖w.2‖ < 1 / 2 then 1 else
  if 0 ≤ w.2.2 then (if 0 ≤ w.2.1 then b⁻¹ * a⁻¹ else a⁻¹) else (if 0 ≤ w.2.1 then b⁻¹ else 1)
noncomputable def rg (a b : G) (w w' : W) : G := (kap a b w)⁻¹ * rloc a b w w' * kap a b w'
open Classical in
noncomputable def std (g : G) (z z' : ℝ × ℝ) : G := if z.1 < 0 then 1 else (sg g z.2)⁻¹ * sg g z'.2

theorem sg_congr {a : G} {y y' : ℝ} (h : 0 ≤ y ↔ 0 ≤ y') : sg a y = sg a y' := by simp [sg, h]

theorem J_one {a : G} {w w' : W} (h : 0 ≤ w.2.2 ↔ 0 ≤ w'.2.2) : J a w w' = 1 := by
  simp [J, sg_congr h]

theorem J_cob {a : G} {w w' : W} (h : (0 ≤ w.2.2 ↔ 0 ≤ w'.2.2) ∨ ¬ GA w) :
    J a w w' = (sg a w.2.2)⁻¹ * sg a w'.2.2 := by
  rcases h with h | h
  · rw [J_one h, sg_congr h]; simp
  · simp [J, h]

theorem GA_open : IsOpen {w : W | GA w} := by unfold GA; exact isOpen_lt (by fun_prop) (by fun_prop)

theorem sign_near {f : W → ℝ} (hf : Continuous f) {w : W} (h : f w ≠ 0) :
    ∃ U ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U, (0 ≤ f y ↔ 0 ≤ f z) := by
  rcases lt_or_gt_of_ne h with h | h
  · refine ⟨{y | f y < 0}, (isOpen_lt hf continuous_const).mem_nhds h, fun y hy z hz => ?_⟩
    exact ⟨fun h => absurd h (not_le.2 hy), fun h => absurd h (not_le.2 hz)⟩
  · refine ⟨{y | 0 < f y}, (isOpen_lt continuous_const hf).mem_nhds h, fun y hy z hz => ?_⟩
    exact ⟨fun _ => le_of_lt hz, fun _ => le_of_lt hy⟩

theorem J_near (a : G) {w : W} (h : ¬ (w.2.2 = 0 ∧ ‖w.1‖ ^ 2 + w.2.1 ^ 2 = 1 / 9)) :
    (∃ U ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U, J a y z = 1) ∨
    (w.2.2 = 0 ∧ 1 / 9 < ‖w.1‖ ^ 2 + w.2.1 ^ 2 ∧
      ∃ U ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U, J a y z = (sg a y.2.2)⁻¹ * sg a z.2.2) := by
  by_cases h0 : w.2.2 = 0
  · rcases lt_or_gt_of_ne (fun e => h ⟨h0, e⟩) with h1 | h1
    · exact Or.inl ⟨{w | GA w}, GA_open.mem_nhds h1, fun y hy z _ => if_pos hy⟩
    · refine Or.inr ⟨h0, h1, {w | 1 / 9 < ‖w.1‖ ^ 2 + w.2.1 ^ 2},
        (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h1, fun y hy z _ => ?_⟩
      exact if_neg (not_lt.2 (le_of_lt hy))
  · obtain ⟨U, hU, h⟩ := sign_near (f := fun w : W => w.2.2) (by fun_prop) h0
    exact Or.inl ⟨U, hU, fun y hy z hz => J_one (h y hy z hz)⟩

theorem rloc_LC (a b : G) {w : W} (h1 : ¬ (w.2.2 = 0 ∧ ‖w.1‖ ^ 2 + w.2.1 ^ 2 = 1 / 9))
    (h2 : ¬ ((tw w).2.2 = 0 ∧ ‖(tw w).1‖ ^ 2 + (tw w).2.1 ^ 2 = 1 / 9)) : LC (rloc a b) w := by
  rcases J_near a h1 with ⟨U, hU, hA⟩ | ⟨a1, a2, U, hU, hA⟩ <;>
  rcases J_near b h2 with ⟨V, hV, hB⟩ | ⟨b1, b2, V, hV, hB⟩
  · refine ⟨fun _ => 1, U ∩ tw ⁻¹' V, inter_mem hU (tw_cont.continuousAt hV), fun y hy z hz => ?_⟩
    simp [rloc, hA y hy.1 z hz.1, hB _ hy.2 _ hz.2]
  · refine ⟨fun y => sg b (tw y).2.2, U ∩ tw ⁻¹' V, inter_mem hU (tw_cont.continuousAt hV), fun y hy z hz => ?_⟩
    simp [rloc, hA y hy.1 z hz.1, hB _ hy.2 _ hz.2]
  · refine ⟨fun y => sg a y.2.2, U ∩ tw ⁻¹' V, inter_mem hU (tw_cont.continuousAt hV), fun y hy z hz => ?_⟩
    simp [rloc, hA y hy.1 z hz.1, hB _ hy.2 _ hz.2]
  · exfalso
    simp only [tw] at b1 b2
    rw [b1] at a2
    rw [a1] at b2
    have hs := half_sum w.1
    have n1 := norm_nonneg w.1
    have n2 := norm_nonneg (w.1 + hf)
    have h3 : 1 / 3 < ‖w.1‖ := by nlinarith
    have h4 : 1 / 3 < ‖w.1 + hf‖ := by nlinarith
    linarith

theorem rg_LC (a b : G) {w : W} (h1 : ¬ (w.2.2 = 0 ∧ ‖w.1‖ ^ 2 + w.2.1 ^ 2 = 1 / 9))
    (h2 : ¬ ((tw w).2.2 = 0 ∧ ‖(tw w).1‖ ^ 2 + (tw w).2.1 ^ 2 = 1 / 9)) : LC (rg a b) w := by
  obtain ⟨s, U, hU, h⟩ := rloc_LC a b h1 h2
  refine ⟨fun y => s y * kap a b y, U, hU, fun y hy z hz => ?_⟩
  rw [rg, h y hy z hz]; group

theorem rg_outer (a b : G) {w : W} (h : 1 < ‖w.2‖) :
    ∃ U ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U, rg a b y z = std (b * a * b⁻¹ * a⁻¹) y.2 z.2 := by
  have halg : ∀ y z : W, 1 < ‖y.2‖ → 1 < ‖z.2‖ →
      J a y z = (sg a y.2.2)⁻¹ * sg a z.2.2 →
      J b (tw y) (tw z) = (sg b y.2.1)⁻¹ * sg b z.2.1 →
      ((0 ≤ y.2.1 ↔ 0 ≤ z.2.1) ∨ (0 ≤ y.2.2 ↔ 0 ≤ z.2.2)) →
      rg a b y z = std (b * a * b⁻¹ * a⁻¹) y.2 z.2 := by
    intro y z hy hz h1 h2 h3
    have ky : ¬ ‖y.2‖ < 1 / 2 := by linarith
    have kz : ¬ ‖z.2‖ < 1 / 2 := by linarith
    rw [rg, rloc, h1, h2]
    simp only [kap, std, ky, kz, if_false, sg, ← not_le]
    by_cases c1 : 0 ≤ y.2.1 <;> by_cases c2 : 0 ≤ z.2.1 <;> by_cases c3 : 0 ≤ y.2.2 <;>
      by_cases c4 : 0 ≤ z.2.2 <;> simp only [c1, c2, c3, c4, iff_true, iff_false, not_true, not_false_iff, or_self, if_true, if_false] at h3 ⊢ <;>
      first
        | (exfalso; simp at h3; done)
        | group
  have hN : {y : W | 1 < ‖y.2‖} ∈ 𝓝 w := (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h
  have hor : 1 < |w.2.1| ∨ 1 < |w.2.2| := by
    rw [Prod.norm_def, lt_max_iff] at h; exact h
  rcases hor with hx | hy
  · have hx0 : w.2.1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hx; linarith
    obtain ⟨U, hU, hs⟩ := sign_near (f := fun w : W => w.2.1) (by fun_prop) hx0
    have hN2 : {y : W | 1 < |y.2.1|} ∈ 𝓝 w :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hx
    refine ⟨{y : W | 1 < ‖y.2‖} ∩ (U ∩ {y : W | 1 < |y.2.1|}), inter_mem hN (inter_mem hU hN2), fun y hy z hz => ?_⟩
    refine halg y z hy.1 hz.1 (J_cob (Or.inr ?_)) (J_cob (Or.inl (hs y hy.2.1 z hz.2.1))) (Or.inl (hs y hy.2.1 z hz.2.1))
    have h1 : 1 < |y.2.1| := hy.2.2
    have h2 : 1 < y.2.1 ^ 2 := by rw [← sq_abs]; nlinarith
    unfold GA
    nlinarith [sq_nonneg ‖y.1‖]
  · have hx0 : w.2.2 ≠ 0 := by intro h0; rw [h0, abs_zero] at hy; linarith
    obtain ⟨U, hU, hs⟩ := sign_near (f := fun w : W => w.2.2) (by fun_prop) hx0
    have hN2 : {y : W | 1 < |y.2.2|} ∈ 𝓝 w :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy
    refine ⟨{y : W | 1 < ‖y.2‖} ∩ (U ∩ {y : W | 1 < |y.2.2|}), inter_mem hN (inter_mem hU hN2), fun y hy z hz => ?_⟩
    refine halg y z hy.1 hz.1 (J_cob (Or.inl (hs y hy.2.1 z hz.2.1))) (J_cob (Or.inr ?_)) (Or.inr (hs y hy.2.1 z hz.2.1))
    have h1 : 1 < |y.2.2| := hy.2.2
    have h2 : 1 < y.2.2 ^ 2 := by rw [← sq_abs]; nlinarith
    unfold GA tw
    simp only
    nlinarith [sq_nonneg ‖y.1 + hf‖]
end model

/-! polar coordinates -/
noncomputable def polH : Circle × ℝ ≃ₜ {c : ℂ // c ≠ 0} where
  toFun q := ⟨(Real.exp q.2 : ℂ) * q.1, mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') q.1.coe_ne_zero⟩
  invFun c := (⟨(c : ℂ) / ‖(c : ℂ)‖, by
    have : ‖(c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 c.2
    simp [Submonoid.unitSphere, this]⟩, Real.log ‖(c : ℂ)‖)
  left_inv q := by
    have h : ‖(Real.exp q.2 : ℂ) * (q.1 : ℂ)‖ = Real.exp q.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Prod.ext (Circle.ext ?_) ?_
    · change (Real.exp q.2 : ℂ) * (q.1 : ℂ) / (‖(Real.exp q.2 : ℂ) * (q.1 : ℂ)‖ : ℂ) = _
      rw [h]
      have : (Real.exp q.2 : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
      field_simp
    · change Real.log ‖(Real.exp q.2 : ℂ) * (q.1 : ℂ)‖ = _
      rw [h, Real.log_exp]
  right_inv c := by
    have h : ‖(c : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 c.2
    apply Subtype.ext
    change (Real.exp (Real.log ‖(c : ℂ)‖) : ℂ) * ((c : ℂ) / ‖(c : ℂ)‖) = c
    rw [Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
    have : (‖(c : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast h
    field_simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · refine Continuous.div (by fun_prop) (by fun_prop) fun c => ?_
      exact_mod_cast norm_ne_zero_iff.2 c.2
    · exact Continuous.log (by fun_prop) fun c => norm_ne_zero_iff.2 c.2

noncomputable def pol (q : Circle × ℝ) : ℂ := (Real.exp q.2 : ℂ) * q.1

theorem pol_emb : IsOpenEmbedding pol := by
  have h : IsOpen {c : ℂ | c ≠ 0} := isOpen_ne
  exact h.isOpenEmbedding_subtypeVal.comp polH.isOpenEmbedding

theorem pol_norm (q : Circle × ℝ) : ‖pol q‖ = Real.exp q.2 := by
  rw [pol, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

theorem arctan_oemb : IsOpenEmbedding Real.arctan := by
  have h : IsOpen (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := isOpen_Ioo
  exact h.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding

noncomputable def sq (p : ℝ) : ℝ := Real.arctan p * (20 : ℝ)⁻¹

theorem sq_emb : IsOpenEmbedding sq :=
  (Homeomorph.mulRight₀ (20 : ℝ)⁻¹ (by norm_num)).isOpenEmbedding.comp arctan_oemb

theorem sq_abs_lt (p : ℝ) : |sq p| < 1 / 10 := by
  have h1 := Real.neg_pi_div_two_lt_arctan p
  have h2 := Real.arctan_lt_pi_div_two p
  have h3 := Real.pi_lt_four
  rw [sq, abs_lt]; constructor <;> linarith

theorem sq_zero : sq 0 = 0 := by simp [sq]
theorem sq_mono : StrictMono sq := fun a b h => by
  have := Real.arctan_strictMono h
  unfold sq; linarith
theorem sq_nonneg_iff (p : ℝ) : 0 ≤ sq p ↔ 0 ≤ p := by
  have h := sq_mono.le_iff_le (a := 0) (b := p)
  rwa [sq_zero] at h
theorem sq_neg_iff (p : ℝ) : sq p < 0 ↔ p < 0 := by
  have h := sq_mono.lt_iff_lt (a := p) (b := 0)
  rwa [sq_zero] at h

noncomputable def zt : A ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero

noncomputable def cx (w : W) : ℂ := pol (zt w.1, sq w.2.1)
/-- real lift of the basic link -/
noncomputable def La (w : W) : ℝ × (ℝ × ℝ) := ((cx w).re / 3, ((cx w).im / 3, sq w.2.2))

noncomputable def reim : ℂ × ℝ ≃ₜ ℝ × (ℝ × ℝ) where
  toFun q := (q.1.re / 3, (q.1.im / 3, q.2))
  invFun q := (⟨q.1 * 3, q.2.1 * 3⟩, q.2.2)
  left_inv q := by ext <;> simp
  right_inv q := by simp
  continuous_toFun := by
    have h1 := Complex.continuous_re
    have h2 := Complex.continuous_im
    fun_prop
  continuous_invFun := by
    have : (fun q : ℝ × (ℝ × ℝ) => (⟨q.1 * 3, q.2.1 * 3⟩ : ℂ)) =
      fun q => Complex.equivRealProdCLM.symm (q.1 * 3, q.2.1 * 3) := by
        rfl
    refine Continuous.prodMk ?_ (by fun_prop)
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)

theorem La_emb : IsOpenEmbedding La := by
  have h1 : IsOpenEmbedding fun w : W => (((zt w.1, sq w.2.1), sq w.2.2) : (Circle × ℝ) × ℝ) := by
    have h := (zt.isOpenEmbedding.prodMap sq_emb).prodMap sq_emb
    exact h.comp (Homeomorph.prodAssoc A ℝ ℝ).symm.isOpenEmbedding
  have h2 := reim.isOpenEmbedding.comp ((pol_emb.prodMap IsOpenEmbedding.id).comp h1)
  exact h2

theorem La_sq (w : W) : (La w).1 ^ 2 + (La w).2.1 ^ 2 = Real.exp (2 * sq w.2.1) / 9 := by
  have h : (cx w).re ^ 2 + (cx w).im ^ 2 = Real.exp (2 * sq w.2.1) := by
    have h1 := Complex.sq_norm (cx w)
    have n : ‖cx w‖ = Real.exp (sq w.2.1) := pol_norm _
    rw [Complex.normSq_apply, n, ← Real.exp_nat_mul] at h1
    have e : Real.exp (2 * sq w.2.1) = Real.exp ((2 : ℕ) * sq w.2.1) := by norm_num
    rw [e, h1]; ring
  simp only [La]
  rw [← h]; ring

theorem exp_bd (w : W) : 4 / 5 ≤ Real.exp (2 * sq w.2.1) ∧ Real.exp (2 * sq w.2.1) ≤ 5 / 4 := by
  have h := abs_lt.1 (sq_abs_lt w.2.1)
  constructor
  · linarith [Real.add_one_le_exp (2 * sq w.2.1), h.1]
  · have h1 := Real.add_one_le_exp (-(2 * sq w.2.1))
    rw [Real.exp_neg] at h1
    have h2 := Real.exp_pos (2 * sq w.2.1)
    have h3 : 4 / 5 ≤ (Real.exp (2 * sq w.2.1))⁻¹ := by linarith [h.2]
    rw [le_inv_comm₀ (by norm_num) h2] at h3
    linarith

theorem La_bd (w : W) : |(La w).1| < 2 / 5 ∧ |(La w).2.1| < 2 / 5 ∧ |(La w).2.2| < 1 / 10 := by
  have h1 := La_sq w
  have h2 := (exp_bd w).2
  refine ⟨?_, ?_, sq_abs_lt _⟩
  · exact abs_lt_of_sq_lt_sq (by nlinarith [_root_.sq_nonneg (La w).2.1]) (by norm_num)
  · exact abs_lt_of_sq_lt_sq (by nlinarith [_root_.sq_nonneg (La w).1]) (by norm_num)

def cq (l : ℝ × (ℝ × ℝ)) : W := ((l.1 : A), l.2)
theorem cq_cont : Continuous cq := by
  have : Continuous fun r : ℝ => (r : A) := AddCircle.continuous_mk' 1
  unfold cq; fun_prop
theorem cq_open : IsOpenMap cq := by
  have : IsOpenMap fun r : ℝ => (r : A) := QuotientAddGroup.isOpenMap_coe
  exact this.prodMap IsOpenMap.id

noncomputable def ca (w : W) : W := cq (La w)

theorem ca_norm (w : W) : ‖(ca w).1‖ = |(La w).1| := A_norm (by have := (La_bd w).1; linarith)

theorem ca_sq (w : W) : ‖(ca w).1‖ ^ 2 + (ca w).2.1 ^ 2 = Real.exp (2 * sq w.2.1) / 9 := by
  rw [ca_norm, _root_.sq_abs]; exact La_sq w

theorem ca_inj : Function.Injective ca := by
  intro w w' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  obtain ⟨n, hn⟩ := A_eq h1
  have b1 := abs_lt.1 (La_bd w).1
  have b2 := abs_lt.1 (La_bd w').1
  have : n = 0 := by
    have h3 : (n : ℝ) < 1 := by rw [← hn]; linarith
    have h4 : (-1 : ℝ) < n := by rw [← hn]; linarith
    have h5 : n < 1 := by exact_mod_cast h3
    have h6 : -1 < n := by exact_mod_cast h4
    omega
  rw [this] at hn
  exact La_emb.injective (Prod.ext (by simpa [sub_eq_zero] using hn) h2)

theorem ca_cont : Continuous ca := cq_cont.comp La_emb.continuous

theorem ca_tw_ne (w w' : W) : ca w ≠ tw (ca w') := by
  intro h
  have e1 := ca_sq w
  have e2 := ca_sq w'
  have b1 := (exp_bd w).1
  have b2 := (exp_bd w').1
  have y1 : |(ca w).2.2| < 1 / 10 := (La_bd w).2.2
  have y2 : |(ca w').2.2| < 1 / 10 := (La_bd w').2.2
  have h' : ca w' = tw (ca w) := by rw [h, tw_tw]
  have x1 : (ca w).2.1 = (ca w').2.2 := by rw [h]; rfl
  have x2 : (ca w').2.1 = (ca w).2.2 := by rw [h']; rfl
  have s1 : (ca w').1 = (ca w).1 + hf := by rw [h']; rfl
  rw [x1] at e1
  rw [x2, s1] at e2
  have hs := half_sum (ca w).1
  have q1 : (ca w).2.2 ^ 2 < 1 / 100 := by rw [← _root_.sq_abs]; nlinarith [abs_nonneg (ca w).2.2]
  have q2 : (ca w').2.2 ^ 2 < 1 / 100 := by rw [← _root_.sq_abs]; nlinarith [abs_nonneg (ca w').2.2]
  have n1 := norm_nonneg (ca w).1
  have n2 := norm_nonneg ((ca w).1 + hf)
  have r1 : 1 / 4 < ‖(ca w).1‖ := by nlinarith
  have r2 : 1 / 4 < ‖(ca w).1 + hf‖ := by nlinarith
  linarith

theorem GA_ca (w : W) : GA (ca w) ↔ w.2.1 < 0 := by
  unfold GA
  rw [ca_sq, ← sq_neg_iff]
  constructor
  · intro h
    have : Real.exp (2 * sq w.2.1) < Real.exp 0 := by rw [Real.exp_zero]; linarith
    have := Real.exp_lt_exp.1 this
    linarith
  · intro h
    have : Real.exp (2 * sq w.2.1) < Real.exp 0 := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_zero] at this
    linarith

section model2
variable {G : Type} [Group G]

theorem J_ca (a : G) (w w' : W) : J a (ca w) (ca w') = std a w.2 w'.2 := by
  have h1 : ∀ w : W, sg a (ca w).2.2 = sg a w.2.2 := fun w => sg_congr (sq_nonneg_iff _)
  unfold J std
  simp only [GA_ca, h1]

theorem J_tw_ca (b : G) (w : W) : ∃ U ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U, J b (tw (ca y)) (tw (ca z)) = 1 := by
  by_cases h0 : (ca w).2.1 = 0
  · have hG : GA (tw (ca w)) := by
      have e1 := ca_sq w
      rw [h0] at e1
      have b1 := (exp_bd w).1
      have y1 : |(ca w).2.2| < 1 / 10 := (La_bd w).2.2
      have q1 : (ca w).2.2 ^ 2 < 1 / 100 := by rw [← _root_.sq_abs]; nlinarith [abs_nonneg (ca w).2.2]
      have hs := half_sum (ca w).1
      have n1 := norm_nonneg (ca w).1
      have n2 := norm_nonneg ((ca w).1 + hf)
      have r1 : 1 / 4 < ‖(ca w).1‖ := by nlinarith
      unfold GA tw
      simp only
      nlinarith
    refine ⟨(fun y => tw (ca y)) ⁻¹' {w | GA w}, (GA_open.preimage (tw_cont.comp ca_cont)).mem_nhds hG, ?_⟩
    exact fun y hy z _ => if_pos hy
  · obtain ⟨U, hU, h⟩ := sign_near (f := fun y : W => (ca y).2.1)
      ca_cont.snd.fst h0
    exact ⟨U, hU, fun y hy z hz => J_one (h y hy z hz)⟩

noncomputable def c1 (col : Bool) (w : W) : W := if col then tw (ca w) else ca w

theorem c1_small (col : Bool) (w : W) : ‖(c1 col w).2‖ < 1 / 2 := by
  obtain ⟨-, h1, h2⟩ := La_bd w
  have e1 : |(ca w).2.1| < 1 / 2 := lt_trans h1 (by norm_num)
  have e2 : |(ca w).2.2| < 1 / 2 := lt_trans h2 (by norm_num)
  cases col
  · exact max_lt e1 e2
  · exact max_lt e2 e1

theorem rg_c1 (a b : G) (col : Bool) (w : W) : ∃ U ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U,
    rg a b (c1 col y) (c1 col z) = std (if col then b else a) y.2 z.2 := by
  have hk : ∀ y, kap a b (c1 col y) = 1 := fun y => if_pos (c1_small col y)
  cases col
  · obtain ⟨U, hU, h⟩ := J_tw_ca b w
    refine ⟨U, hU, fun y hy z hz => ?_⟩
    rw [rg, hk, hk, rloc]
    simp only [c1, Bool.false_eq_true, if_false]
    rw [h y hy z hz, J_ca]; simp
  · obtain ⟨U, hU, h⟩ := J_tw_ca a w
    refine ⟨U, hU, fun y hy z hz => ?_⟩
    rw [rg, hk, hk, rloc]
    simp only [c1, if_true, tw_tw]
    rw [h y hy z hz, J_ca]; simp

theorem c1_inj {col col' : Bool} {w w' : W} (h : c1 col w = c1 col' w') : col = col' ∧ w = w' := by
  cases col <;> cases col' <;> simp only [c1, Bool.false_eq_true, if_false, if_true] at h
  · exact ⟨rfl, ca_inj h⟩
  · exact absurd h (ca_tw_ne _ _)
  · exact absurd h.symm (ca_tw_ne _ _)
  · refine ⟨rfl, ca_inj ?_⟩
    rw [← tw_tw (ca w), h, tw_tw]

theorem N_ca {w : W} (h : w.2.2 = 0 ∧ ‖w.1‖ ^ 2 + w.2.1 ^ 2 = 1 / 9) : ∃ φ : A, w = ca (φ, (0, 0)) := by
  obtain ⟨r, hr, -, hn⟩ := A_rep w.1
  rw [hn, _root_.sq_abs] at h
  let c : ℂ := ⟨3 * r, 3 * w.2.1⟩
  have hc : ‖c‖ = 1 := by
    have : ‖c‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change 3 * r * (3 * r) + 3 * w.2.1 * (3 * w.2.1) = 1
      nlinarith [h.2]
    nlinarith [norm_nonneg c]
  let ζ : Circle := ⟨c, by simp [Submonoid.unitSphere, hc]⟩
  refine ⟨zt.symm ζ, ?_⟩
  have e : cx (zt.symm ζ, ((0 : ℝ), (0 : ℝ))) = c := by
    simp only [cx, Homeomorph.apply_symm_apply, sq_zero, pol]
    simp [ζ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hr]
    change (r : A) = (((cx (zt.symm ζ, ((0 : ℝ), (0 : ℝ)))).re / 3 : ℝ) : A)
    rw [e]
    congr 1
    change r = 3 * r / 3
    ring
  · change w.2.1 = (cx (zt.symm ζ, ((0 : ℝ), (0 : ℝ)))).im / 3
    rw [e]
    change w.2.1 = 3 * w.2.1 / 3
    ring
  · change w.2.2 = sq 0
    rw [sq_zero, h.1]

/-- lifted link, before scaling -/
noncomputable def Lc (col : Bool) (w : W) : ℝ × (ℝ × ℝ) :=
  if col then ((La w).1 + 1 / 2, ((La w).2.2, (La w).2.1)) else La w

theorem cq_Lc (col : Bool) (w : W) : cq (Lc col w) = c1 col w := by
  cases col
  · rfl
  · simp only [Lc, c1, if_true, cq, tw, ca, AddCircle.coe_add, hf]

theorem Lc_emb (col : Bool) : IsOpenEmbedding (Lc col) := by
  cases col
  · exact La_emb
  · exact ((Homeomorph.addRight (1 / 2 : ℝ)).prodCongr (Homeomorph.prodComm ℝ ℝ)).isOpenEmbedding.comp La_emb

noncomputable def ck (k : ℕ) (i : Fin k × Bool) (w : W) : W :=
  ((((Lc i.2 w).1 + (i.1 : ℕ)) / k : ℝ), ((Lc i.2 w).2.1 / k, (Lc i.2 w).2.2 / k))

def mk (k : ℕ) (w : W) : W := (k • w.1, (k * w.2.1, k * w.2.2))
theorem mk_cont (k : ℕ) : Continuous (mk k) := by unfold mk; fun_prop

theorem mk_coe (k : ℕ) (hk : 0 < k) (r : ℝ) (i : ℕ) : k • (((r + i) / k : ℝ) : A) = (r : A) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hk', AddCircle.coe_add, add_eq_left]
  exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨i, by simp⟩

theorem mk_ck (k : ℕ) (hk : 0 < k) (i : Fin k × Bool) (w : W) : mk k (ck k i w) = c1 i.2 w := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  rw [← cq_Lc]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact mk_coe k hk _ _
  · exact mul_div_cancel₀ _ hk'
  · exact mul_div_cancel₀ _ hk'

theorem ck_inj (k : ℕ) (hk : 0 < k) {i j : Fin k × Bool} {w w' : W} (h : ck k i w = ck k j w') :
    i = j ∧ w = w' := by
  have h1 := congrArg (mk k) h
  rw [mk_ck k hk, mk_ck k hk] at h1
  obtain ⟨hcol, rfl⟩ := c1_inj h1
  refine ⟨Prod.ext ?_ hcol, rfl⟩
  have h2 := congrArg Prod.fst h
  obtain ⟨n, hn⟩ := A_eq h2
  rw [hcol] at hn
  have hk' : (0 : ℝ) < k := by positivity
  have h3 : ((i.1 : ℕ) : ℝ) - ((j.1 : ℕ) : ℝ) = n * k := by
    field_simp at hn
    linarith
  have h4 : ((i.1 : ℕ) : ℤ) - ((j.1 : ℕ) : ℤ) = n * k := by exact_mod_cast h3
  have b1 := i.1.2
  have b2 := j.1.2
  apply Fin.ext
  have hn0 : n = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : n * (k : ℤ) ≤ -1 * k := by gcongr; omega
      omega
    · have : 1 * (k : ℤ) ≤ n * k := by gcongr; omega
      omega
  rw [hn0] at h4
  omega

theorem ck_emb (k : ℕ) (hk : 0 < k) (i : Fin k × Bool) : IsOpenEmbedding (ck k i) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  let H : ℝ × (ℝ × ℝ) ≃ₜ ℝ × (ℝ × ℝ) :=
    ((Homeomorph.addRight ((i.1 : ℕ) : ℝ)).trans (Homeomorph.mulRight₀ (k : ℝ)⁻¹ (inv_ne_zero hk'))).prodCongr
      ((Homeomorph.mulRight₀ (k : ℝ)⁻¹ (inv_ne_zero hk')).prodCongr (Homeomorph.mulRight₀ (k : ℝ)⁻¹ (inv_ne_zero hk')))
  have e : ck k i = cq ∘ (H ∘ Lc i.2) := by
    funext w; simp [ck, H, cq, div_eq_mul_inv]; rfl
  have h1 := H.isOpenEmbedding.comp (Lc_emb i.2)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ (fun w w' h => (ck_inj k hk h).2) ?_
  · rw [e]; exact cq_cont.comp h1.continuous
  · rw [e]; exact cq_open.comp h1.isOpenMap

theorem lift_ck (k : ℕ) (hk : 0 < k) (col : Bool) (w v : W) (h : mk k w = c1 col v) :
    ∃ i : Fin k, w = ck k (i, col) v := by
  have hk' : (0 : ℝ) < k := by positivity
  rw [← cq_Lc] at h
  obtain ⟨r, hr, -, -⟩ := A_rep w.1
  have h1 : ((k * r : ℝ) : A) = (((Lc col v).1 : ℝ) : A) := by
    have := congrArg Prod.fst h
    simp only [mk, cq, hr] at this
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul] at this
    exact this
  obtain ⟨n, hn⟩ := A_eq h1
  have hkz : (0 : ℤ) < k := by exact_mod_cast hk
  have m0 := Int.emod_nonneg n hkz.ne'
  have m1 := Int.emod_lt_of_pos n hkz
  refine ⟨⟨(n % k).toNat, by omega⟩, ?_⟩
  have h2 := congrArg (fun q : W => q.2.1) h
  have h3 := congrArg (fun q : W => q.2.2) h
  simp only [mk, cq] at h2 h3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [hr]
    simp only [ck]
    have e : (((n % k).toNat : ℕ) : ℝ) = ((n % k : ℤ) : ℝ) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg m0)
    rw [e]
    have hdiv : ((n % k : ℤ) : ℝ) = n - k * ((n / k : ℤ) : ℝ) := by
      have := Int.emod_def n k
      rw [this]; push_cast; ring
    have e2 : ((Lc col v).1 + ((n % k : ℤ) : ℝ)) / k = r - ((n / k : ℤ) : ℝ) := by
      rw [hdiv]; field_simp; linarith
    rw [e2, AddCircle.coe_sub, eq_comm, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n / k, by simp⟩
  · simp only [ck]; rw [← h2]; field_simp
  · simp only [ck]; rw [← h3]; field_simp

theorem mk_std (k : ℕ) (hk : 0 < k) (g : G) (w w' : W) : std g (mk k w).2 (mk k w').2 = std g w.2 w'.2 := by
  have hk' : (0 : ℝ) < k := by positivity
  have h1 : ∀ w : W, sg g (mk k w).2.2 = sg g w.2.2 := fun w => sg_congr (by simp [mk, hk'])
  have h2 : (mk k w).2.1 < 0 ↔ w.2.1 < 0 := by simp [mk, mul_neg_iff, hk', hk'.le, not_lt]
  unfold std
  simp only [h1, h2]

theorem local_model (a b : G) (k : ℕ) (hk : 0 < k) :
    ∃ (c : Fin k × Bool → W → W) (ρ : W → W → G),
      (∀ i, IsOpenEmbedding (c i)) ∧ (∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j))) ∧
      (∀ i w, ‖(c i w).2‖ < 1 / 2 / k) ∧ (∀ i w w', dist (c i w).1 (c i w').1 ≤ 1 / k) ∧
      (∀ w, (∀ i v, ‖v.2‖ ≤ 1 → w ≠ c i v) → LC ρ w) ∧
      (∀ w, 1 < ‖w.2‖ → ∃ U ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U, ρ y z = std (b * a * b⁻¹ * a⁻¹) y.2 z.2) ∧
      (∀ i w, ∃ U ∈ 𝓝 w, ∀ y ∈ U, ∀ z ∈ U, ρ (c i y) (c i z) = std (if i.2 then b else a) y.2 z.2) := by
  have hk' : (0 : ℝ) < k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hnorm : ∀ w : W, ‖(mk k w).2‖ = k * ‖w.2‖ := by
    intro w
    simp only [mk, Prod.norm_def, norm_mul, Real.norm_natCast]
    rw [mul_max_of_nonneg _ _ hk'.le]
  refine ⟨ck k, fun w w' => rg a b (mk k w) (mk k w'), ck_emb k hk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨w', h⟩
    exact hij (ck_inj k hk h).1.symm
  · intro i w
    have h := hnorm (ck k i w)
    rw [mk_ck k hk] at h
    have h2 := c1_small i.2 w
    rw [lt_div_iff₀ hk', mul_comm, ← h]
    exact h2
  · intro i w w'
    simp only [ck]
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    refine (A_norm_le _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hk']
    refine div_le_div_of_nonneg_right ?_ hk'.le
    have b1 := abs_lt.1 (La_bd w).1
    have b2 := abs_lt.1 (La_bd w').1
    rcases i with ⟨i, col⟩
    cases col <;> simp only [Lc, Bool.false_eq_true, if_false, if_true] <;> rw [abs_le] <;>
      constructor <;> linarith
  · intro w hw
    refine LC.pull (mk_cont k).continuousAt (rg_LC a b ?_ ?_)
    · intro h
      obtain ⟨φ, hφ⟩ := N_ca h
      obtain ⟨i, hi⟩ := lift_ck k hk false w _ hφ
      exact hw _ _ (by simp) hi
    · intro h
      obtain ⟨φ, hφ⟩ := N_ca h
      obtain ⟨i, hi⟩ := lift_ck k hk true w (φ, (0, 0)) (by simp only [c1, if_true]; rw [← hφ, tw_tw])
      exact hw _ _ (by simp) hi
  · intro w hw
    obtain ⟨U, hU, h⟩ := rg_outer a b (w := mk k w) (by rw [hnorm]; nlinarith)
    refine ⟨mk k ⁻¹' U, (mk_cont k).continuousAt hU, fun y hy z hz => ?_⟩
    exact (h _ hy _ hz).trans (mk_std k hk _ _ _)
  · intro i w
    obtain ⟨U, hU, h⟩ := rg_c1 a b i.2 w
    refine ⟨U, hU, fun y hy z hz => ?_⟩
    simp only [mk_ck k hk]
    exact h y hy z hz

end model2
end
end OMA.P_mo_181158

namespace OMA.P_mo_181158
section
open Topology Set Filter Metric

abbrev Y := A × (A × (A × (ℝ × ℝ)))
def zc (y : Y) : ℝ × ℝ := y.2.2.2
theorem zc_cont : Continuous zc := by unfold zc; fun_prop
def core (r : ℝ) : Set Y := {y | ‖zc y‖ ≤ r}

theorem core_compact (r : ℝ) : IsCompact (core r) := by
  have : core r = univ ×ˢ (univ ×ˢ (univ ×ˢ closedBall (0 : ℝ × ℝ) r)) := by
    ext y; simp [core, zc]
  rw [this]
  exact isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _)))

def RI : Y ≃ₜ W × (A × A) where
  toFun y := ((y.2.2.1, y.2.2.2), (y.1, y.2.1))
  invFun q := (q.2.1, (q.2.2, (q.1.1, q.1.2)))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def RO : W × (A × A) ≃ₜ Y where
  toFun q := (q.1.1, (q.2.1, (q.2.2, q.1.2)))
  invFun y := ((y.1, y.2.2.2), (y.2.1, y.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def Cm (c : W → W) (y : Y) : Y :=
  ((c (y.2.2.1, y.2.2.2)).1, (y.1, (y.2.1, (c (y.2.2.1, y.2.2.2)).2)))

theorem Cm_emb {c : W → W} (hc : IsOpenEmbedding c) : IsOpenEmbedding (Cm c) :=
  RO.isOpenEmbedding.comp ((hc.prodMap IsOpenEmbedding.id).comp RI.isOpenEmbedding)

def p1 (y : Y) : W := (y.1, y.2.2.2)
theorem p1_cont : Continuous p1 := by unfold p1; fun_prop
def p3 (y : Y) : W := (y.2.2.1, y.2.2.2)
theorem p3_cont : Continuous p3 := by unfold p3; fun_prop
theorem p1_Cm (c : W → W) (y : Y) : p1 (Cm c y) = c (p3 y) := rfl

section chain
variable {G : Type} [Group G]

theorem LC.push {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {ρ : X → X → G} {f : Z → X}
    (hf : IsOpenEmbedding f) {z : Z} (h : LC (fun a b => ρ (f a) (f b)) z) : LC ρ (f z) := by
  obtain ⟨s, U, hU, h⟩ := h
  refine ⟨Function.extend f s 1, f '' U, hf.isOpenMap.image_mem_nhds hU, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [hf.injective.extend_apply, hf.injective.extend_apply]
  exact h a ha b hb

structure CS (G : Type) [Group G] where
  ι : Type
  fin : Finite ι
  e : ι → Y → E5
  emb : ∀ i, IsOpenEmbedding (e i)
  disj : ∀ i j, i ≠ j → Disjoint (range (e i)) (range (e j))
  g : ι → G
  hg : ∀ i, g i ≠ 1
  ρ : E5 → E5 → G
  R1 : ∀ x, (∀ i, ∀ y ∈ core 1, x ≠ e i y) → LC ρ x
  R2 : ∀ i y, 1 < ‖zc y‖ → ∃ U ∈ 𝓝 y, ∀ y' ∈ U, ∀ y'' ∈ U, ρ (e i y') (e i y'') = std (g i) (zc y') (zc y'')

theorem CS.eq (D : CS G) {i j : D.ι} {y y' : Y} (h : D.e i y = D.e j y') : i = j ∧ y = y' := by
  have hij : i = j := by
    by_contra hne
    exact Set.disjoint_left.1 (D.disj i j hne) ⟨y, rfl⟩ ⟨y', h.symm⟩
  subst hij
  exact ⟨rfl, (D.emb i).injective h⟩

theorem step1 (hG : ∀ g : G, g ≠ 1 → ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ g = b * a * b⁻¹ * a⁻¹) (D : CS G) (k : ℕ)
    (hk : 0 < k) : ∃ (D' : CS G) (par : D'.ι → D.ι) (c : D'.ι → W → W),
      (∀ t y, D'.e t y = D.e (par t) (Cm (c t) y)) ∧ (∀ t w, ‖(c t w).2‖ < 1 / 2 / k) ∧
      (∀ t w w', dist (c t w).1 (c t w').1 ≤ 1 / k) ∧
      (∀ x x', (∀ i y, ‖zc y‖ < 3 / 2 → x ≠ D.e i y) → D'.ρ x x' = D.ρ x x') := by
  classical
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsm : (1 : ℝ) / 2 / k ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  choose a b ha hb hab using fun i => hG (D.g i) (D.hg i)
  choose c r hc hcd hcn hcs hr1 hr2 hr3 using fun i => local_model (a i) (b i) k hk
  let ex : E5 → E5 → Prop := fun x x' => ∃ (i : D.ι) (y y' : Y), ‖zc y‖ < 3 / 2 ∧ ‖zc y'‖ < 3 / 2 ∧
    x = D.e i y ∧ x' = D.e i y'
  let ρ' : E5 → E5 → G := fun x x' => if h : ex x x' then
    r h.choose (p1 h.choose_spec.choose) (p1 h.choose_spec.choose_spec.choose) else D.ρ x x'
  have hpos : ∀ i y y', ‖zc y‖ < 3 / 2 → ‖zc y'‖ < 3 / 2 → ρ' (D.e i y) (D.e i y') = r i (p1 y) (p1 y') := by
    intro i y y' hy hy'
    have h : ex (D.e i y) (D.e i y') := ⟨i, y, y', hy, hy', rfl, rfl⟩
    have e : ρ' (D.e i y) (D.e i y') =
      r h.choose (p1 h.choose_spec.choose) (p1 h.choose_spec.choose_spec.choose) := dif_pos h
    rw [e]
    obtain ⟨-, -, h3, h4⟩ := h.choose_spec.choose_spec.choose_spec
    obtain ⟨i1, y1⟩ := D.eq h3
    obtain ⟨-, y2⟩ := D.eq h4
    have gen : ∀ i0 y0 y0', i = i0 → y = y0 → y' = y0' → r i0 (p1 y0) (p1 y0') = r i (p1 y) (p1 y') := by
      rintro _ _ _ rfl rfl rfl; rfl
    exact gen _ _ _ i1 y1 y2
  have hneg : ∀ x x', ¬ ex x x' → ρ' x x' = D.ρ x x' := fun x x' h => dif_neg h
  have hCn : ∀ i j y, ‖zc (Cm (c i j) y)‖ < 1 / 2 := fun i j y => (hcn i j _).trans_le hsm
  let D' : CS G :=
    { ι := D.ι × (Fin k × Bool)
      fin := by have := D.fin; infer_instance
      e := fun t => D.e t.1 ∘ Cm (c t.1 t.2)
      emb := fun t => (D.emb t.1).comp (Cm_emb (hc t.1 t.2))
      disj := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ hne
        rw [Set.disjoint_left]
        rintro _ ⟨y, rfl⟩ ⟨y', h⟩
        obtain ⟨h1, h2⟩ := D.eq h
        simp only at h1 h2
        subst h1
        have h3 := congrArg p1 h2
        rw [p1_Cm, p1_Cm] at h3
        by_cases hj : j = j'
        · exact hne (by rw [hj])
        · exact Set.disjoint_left.1 (hcd i' j j' hj) ⟨p3 y, rfl⟩ ⟨p3 y', h3⟩
      g := fun t => if t.2.2 then b t.1 else a t.1
      hg := by
        intro t
        split_ifs
        · exact hb _
        · exact ha _
      ρ := ρ'
      R1 := by
        intro x hx
        by_cases hA : ∃ i y, x = D.e i y
        · obtain ⟨i, y, rfl⟩ := hA
          refine LC.push (D.emb i) ?_
          by_cases hy : ‖zc y‖ < 3 / 2
          · have h1 : LC (r i) (p1 y) := by
              refine hr1 i _ fun j v hv hj => ?_
              refine hx (i, j) (y.2.1, (y.2.2.1, v)) hv ?_
              change D.e i y = D.e i (Cm (c i j) (y.2.1, (y.2.2.1, v)))
              congr 1
              exact congrArg (fun w : W => (w.1, (y.2.1, (y.2.2.1, w.2)))) hj
            refine (h1.pull p1_cont.continuousAt).congr ⟨{y | ‖zc y‖ < 3 / 2},
              (isOpen_lt zc_cont.norm continuous_const).mem_nhds hy, fun u hu v hv => hpos i u v hu hv⟩
          · have h1 : LC D.ρ (D.e i y) := by
              refine D.R1 _ fun i' y' hy' h => ?_
              obtain ⟨-, rfl⟩ := D.eq h
              have : ‖zc y‖ ≤ 1 := hy'
              linarith
            have hy1 : 1 < ‖zc y‖ := by linarith
            obtain ⟨U, hU, hU'⟩ := D.R2 i y hy1
            obtain ⟨V, hV, hV'⟩ := hr2 i (p1 y) hy1
            refine (h1.pull (D.emb i).continuous.continuousAt).congr
              ⟨U ∩ p1 ⁻¹' V, inter_mem hU (p1_cont.continuousAt hV), fun u hu v hv => ?_⟩
            by_cases huv : ‖zc u‖ < 3 / 2 ∧ ‖zc v‖ < 3 / 2
            · rw [hpos i u v huv.1 huv.2, hU' u hu.1 v hv.1, hV' _ hu.2 _ hv.2, ← hab i]
              rfl
            · apply hneg
              rintro ⟨i', y1, y2, h1, h2, h3, h4⟩
              obtain ⟨-, rfl⟩ := D.eq h3
              obtain ⟨-, rfl⟩ := D.eq h4
              exact huv ⟨h1, h2⟩
        · push Not at hA
          have h1 : LC D.ρ x := D.R1 x fun i y _ => hA i y
          have hfin := D.fin
          have hcl : IsClosed (⋃ i, D.e i '' core (3 / 2)) :=
            isClosed_iUnion_of_finite fun i => ((core_compact _).image (D.emb i).continuous).isClosed
          refine h1.congr ⟨(⋃ i, D.e i '' core (3 / 2))ᶜ, hcl.isOpen_compl.mem_nhds ?_, fun u hu v _ => ?_⟩
          · simp only [mem_compl_iff, mem_iUnion, not_exists]
            rintro i ⟨y, -, h⟩
            exact hA i y h.symm
          · apply hneg
            rintro ⟨i, y1, y2, h1, -, h3, -⟩
            exact hu (mem_iUnion.2 ⟨i, y1, h1.le, h3.symm⟩)
      R2 := by
        rintro ⟨i, j⟩ y -
        obtain ⟨U, hU, h⟩ := hr3 i j (p3 y)
        refine ⟨p3 ⁻¹' U, p3_cont.continuousAt hU, fun y' hy' y'' hy'' => ?_⟩
        have e := hpos i (Cm (c i j) y') (Cm (c i j) y'') (by linarith [hCn i j y']) (by linarith [hCn i j y''])
        exact e.trans (h _ hy' _ hy'') }
  refine ⟨D', fun t => t.1, fun t => c t.1 t.2, fun t y => rfl, fun t w => hcn _ _ _, fun t w w' => hcs _ _ _ _, ?_⟩
  intro x x' hx
  apply hneg
  rintro ⟨i, y1, y2, h1, -, h3, -⟩
  exact hx i y1 h1 h3

theorem superstep (hG : ∀ g : G, g ≠ 1 → ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ g = b * a * b⁻¹ * a⁻¹) (D : CS G) (ε : ℝ)
    (hε : 0 < ε) : ∃ (D' : CS G) (par : D'.ι → D.ι),
      (∀ t y, ∃ y0, ‖zc y0‖ < 1 / 2 ∧ D'.e t y = D.e (par t) y0) ∧
      (∀ t y y', dist (D'.e t y) (D'.e t y') ≤ ε) ∧
      (∀ x x', (∀ i y, ‖zc y‖ < 3 / 2 → x ≠ D.e i y) → D'.ρ x x' = D.ρ x x') := by
  have hfin := D.fin
  have hδ : ∃ δ > 0, ∀ i, ∀ y ∈ core 1, ∀ y' ∈ core 1, dist y y' < δ → dist (D.e i y) (D.e i y') < ε := by
    have h1 : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ core 1, ∀ y' ∈ core 1, dist y y' < δ →
        dist (D.e i y) (D.e i y') < ε := by
      intro i
      have hu := (core_compact 1).uniformContinuousOn_of_continuous (D.emb i).continuous.continuousOn
      obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
      filter_upwards [Ioo_mem_nhdsGT hδ] with d hd y hy y' hy' hdd
      exact h y hy y' hy' (hdd.trans hd.2)
    obtain ⟨δ, h, hδ⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h⟩
  obtain ⟨δ, hδ, hD⟩ := hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hk : 0 < n + 1 := Nat.succ_pos n
  set k := n + 1 with hkdef
  have hkδ : (1 : ℝ) / k < δ := by rw [hkdef]; push_cast; exact hn
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsm : (1 : ℝ) / 2 / k ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨D1, q1, c1, a1, b1, d1, e1⟩ := step1 hG D k hk
  obtain ⟨D2, q2, c2, a2, b2, d2, e2⟩ := step1 hG D1 k hk
  obtain ⟨D3, q3, c3, a3, b3, d3, e3⟩ := step1 hG D2 k hk
  refine ⟨D3, fun t => q1 (q2 (q3 t)), ?_, ?_, ?_⟩
  · intro t y
    exact ⟨Cm (c1 _) (Cm (c2 _) (Cm (c3 t) y)), (b1 _ _).trans_le hsm, by rw [a3, a2, a1]⟩
  · intro t y y'
    rw [a3, a2, a1, a3, a2, a1]
    refine (hD _ _ ?_ _ ?_ ?_).le
    · exact ((b1 _ _).trans_le (hsm.trans (by norm_num))).le
    · exact ((b1 _ _).trans_le (hsm.trans (by norm_num))).le
    · refine lt_of_le_of_lt ?_ hkδ
      refine max_le (d1 _ _ _) (max_le (d2 _ _ _) (max_le (d3 _ _ _) ?_))
      rw [dist_eq_norm]
      refine (norm_sub_le _ _).trans ?_
      have h1 := b1 (q2 (q3 t)) ((Cm (c2 (q3 t)) (Cm (c3 t) y)).2.2.1, (Cm (c2 (q3 t)) (Cm (c3 t) y)).2.2.2)
      have h2 := b1 (q2 (q3 t)) ((Cm (c2 (q3 t)) (Cm (c3 t) y')).2.2.1, (Cm (c2 (q3 t)) (Cm (c3 t) y')).2.2.2)
      have h3 : (1 : ℝ) / 2 / k + 1 / 2 / k = 1 / k := by ring
      rw [← h3]
      exact add_le_add h1.le h2.le
  · intro x x' hx
    have h1 : ∀ i y, x ≠ D1.e i y := by
      intro i y h
      rw [a1] at h
      exact hx _ _ (by have := b1 i (y.2.2.1, y.2.2.2); change ‖(c1 i (y.2.2.1, y.2.2.2)).2‖ < _; linarith) h
    have h2 : ∀ i y, x ≠ D2.e i y := by
      intro i y h
      rw [a2] at h
      exact h1 _ _ h
    rw [e3 x x' fun i y _ => h2 i y, e2 x x' fun i y _ => h1 i y, e1 x x' hx]

end chain

/-! root piece -/
theorem mkc_cont : Continuous fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous

noncomputable def HA : Circle × (Circle × ℂ) ≃ₜ Circle × ((Circle × ℝ) × ℝ) where
  toFun q := (q.1, ((q.2.1, q.2.2.re), q.2.2.im))
  invFun q := (q.1, (q.2.1.1, ⟨q.2.1.2, q.2.2⟩))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h1 := Complex.continuous_re
    have h2 := Complex.continuous_im
    fun_prop
  continuous_invFun := by
    refine continuous_fst.prodMk (Continuous.prodMk (by fun_prop) ?_)
    exact mkc_cont.comp (f := fun q : Circle × ((Circle × ℝ) × ℝ) => (q.2.1.2, q.2.2)) (by fun_prop)

noncomputable def HB : Circle × (ℂ × ℝ) ≃ₜ (Circle × ℝ) × (ℝ × ℝ) where
  toFun q := ((q.1, q.2.1.re), (q.2.1.im, q.2.2))
  invFun q := (q.1.1, (⟨q.1.2, q.2.1⟩, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have h1 := Complex.continuous_re
    have h2 := Complex.continuous_im
    fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk ?_ (by fun_prop))
    exact mkc_cont.comp (f := fun q : (Circle × ℝ) × (ℝ × ℝ) => (q.1.2, q.2.1)) (by fun_prop)

noncomputable def HF : (ℂ × (ℝ × ℝ)) × ℝ ≃ₜ E5 where
  toFun q := ![q.1.1.re, q.1.1.im, q.1.2.1, q.1.2.2, q.2]
  invFun x := ((⟨x 0, x 1⟩, (x 2, x 3)), x 4)
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  continuous_toFun := by
    have h1 := Complex.continuous_re
    have h2 := Complex.continuous_im
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.prodMk ?_ (by fun_prop)) (by fun_prop)
    exact mkc_cont.comp (f := fun x : E5 => (x 0, x 1)) (by fun_prop)

noncomputable def Ps (q : Circle × (Circle × ℂ)) : ℂ × (ℝ × ℝ) :=
  (pol (q.1, (pol (q.2.1, q.2.2.re)).re), ((pol (q.2.1, q.2.2.re)).im, q.2.2.im))

theorem Ps_emb : IsOpenEmbedding Ps := by
  have h1 := (IsOpenEmbedding.id (X := Circle)).prodMap (pol_emb.prodMap (IsOpenEmbedding.id (X := ℝ)))
  have h2 := pol_emb.prodMap (IsOpenEmbedding.id (X := ℝ × ℝ))
  exact h2.comp (HB.isOpenEmbedding.comp (h1.comp HA.isOpenEmbedding))

noncomputable def Ph (q : (Circle × (Circle × ℂ)) × ℝ) : E5 := HF (Ps q.1, q.2)
theorem Ph_emb : IsOpenEmbedding Ph :=
  HF.isOpenEmbedding.comp (Ps_emb.prodMap IsOpenEmbedding.id)
theorem Ph_4 (q : (Circle × (Circle × ℂ)) × ℝ) : Ph q 4 = q.2 := rfl
theorem Ph_3 (q : (Circle × (Circle × ℂ)) × ℝ) : Ph q 3 = q.1.2.2.im := rfl

noncomputable def eR (y : Y) : E5 := Ph ((zt y.1, (zt y.2.1, pol (zt y.2.2.1, -y.2.2.2.1))), y.2.2.2.2)

theorem eR_emb : IsOpenEmbedding eR := by
  let H1 : Y ≃ₜ (A × (A × (A × ℝ))) × ℝ :=
    { toFun := fun y => ((y.1, (y.2.1, (y.2.2.1, y.2.2.2.1))), y.2.2.2.2)
      invFun := fun q => (q.1.1, (q.1.2.1, (q.1.2.2.1, (q.1.2.2.2, q.2))))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 := (zt.isOpenEmbedding.prodMap (zt.isOpenEmbedding.prodMap
    (pol_emb.comp (zt.isOpenEmbedding.prodMap (Homeomorph.neg ℝ).isOpenEmbedding)))).prodMap (IsOpenEmbedding.id (X := ℝ))
  exact Ph_emb.comp (h1.comp H1.isOpenEmbedding)

def Wd : Set E5 := Ph '' {q | ‖q.1.2.2‖ ≤ 1}

theorem Wd_closed : IsClosed Wd := by
  have hc : IsCompact (Ps '' (univ ×ˢ (univ ×ˢ closedBall (0 : ℂ) 1))) :=
    (isCompact_univ.prod (isCompact_univ.prod (isCompact_closedBall _ _))).image Ps_emb.continuous
  have e : Wd = HF '' ((Ps '' (univ ×ˢ (univ ×ˢ closedBall (0 : ℂ) 1))) ×ˢ univ) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(Ps q.1, q.2), ⟨⟨q.1, ⟨mem_univ _, mem_univ _, by simpa using hq⟩, rfl⟩, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨u, t⟩, ⟨⟨q, ⟨-, -, hq⟩, rfl⟩, -⟩, rfl⟩
      exact ⟨(q, t), by simpa using hq, rfl⟩
  rw [e]
  exact HF.isClosedMap _ (hc.isClosed.prod isClosed_univ)

theorem eR_Wd (y : Y) : eR y ∈ Wd ↔ ¬ (zc y).1 < 0 := by
  have hn : ‖pol (zt y.2.2.1, -y.2.2.2.1)‖ ≤ 1 ↔ ¬ (zc y).1 < 0 := by
    rw [pol_norm, Real.exp_le_one_iff, not_lt]
    exact neg_nonpos
  rw [← hn]
  constructor
  · rintro ⟨q, hq, h⟩
    have := Ph_emb.injective h
    rw [this] at hq
    exact hq
  · intro h
    exact ⟨_, h, rfl⟩

section root
variable {G : Type} [Group G]
open Classical in
noncomputable def rR (g : G) (x x' : E5) : G := if x ∈ Wd then (sg g (x 4))⁻¹ * sg g (x' 4) else 1

theorem rR_eR (g : G) (y y' : Y) : rR g (eR y) (eR y') = std g (zc y) (zc y') := by
  have h4 : ∀ y, eR y 4 = (zc y).2 := fun y => rfl
  unfold rR std
  simp only [eR_Wd, h4, ite_not]

noncomputable def rootCS (g : G) (hg : g ≠ 1) : CS G where
  ι := Unit
  fin := inferInstance
  e _ := eR
  emb _ := eR_emb
  disj i j h := absurd (Subsingleton.elim i j) h
  g _ := g
  hg _ := hg
  ρ := rR g
  R1 := by
    intro x hx
    by_cases h4 : x 4 = 0
    · by_cases hW : x ∈ Wd
      · obtain ⟨q, hq, rfl⟩ := hW
        have hq1 : ‖q.1.2.2‖ < 1 := by
          refine lt_of_le_of_ne hq fun h1 => ?_
          let ζ : Circle := ⟨q.1.2.2, by simp [Submonoid.unitSphere, h1]⟩
          refine hx () (zt.symm q.1.1, (zt.symm q.1.2.1, (zt.symm ζ, (0, 0)))) (by simp [core, zc]) ?_
          have e : pol (ζ, -(0 : ℝ)) = q.1.2.2 := by simp [pol, ζ]
          simp only [eR, Homeomorph.apply_symm_apply, e]
          congr 1
          exact Prod.ext rfl (by rw [← Ph_4, h4])
        refine ⟨fun x => sg g (x 4), Ph '' {q | ‖q.1.2.2‖ < 1},
          Ph_emb.isOpenMap.image_mem_nhds ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hq1), ?_⟩
        rintro _ ⟨u, hu, rfl⟩ z _
        have : Ph u ∈ Wd := ⟨u, (show ‖u.1.2.2‖ ≤ 1 from le_of_lt hu), rfl⟩
        exact if_pos this
      · refine ⟨fun _ => 1, Wdᶜ, Wd_closed.isOpen_compl.mem_nhds hW, fun y hy z _ => ?_⟩
        rw [rR, if_neg hy]; simp
    · have : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, (0 ≤ y 4 ↔ 0 ≤ z 4) := by
        have hc : Continuous fun y : E5 => y 4 := continuous_apply 4
        rcases lt_or_gt_of_ne h4 with h | h
        · refine ⟨{y | y 4 < 0}, (isOpen_lt hc continuous_const).mem_nhds h, fun y hy z hz => ?_⟩
          exact ⟨fun h => absurd h (not_le.2 hy), fun h => absurd h (not_le.2 hz)⟩
        · refine ⟨{y | 0 < y 4}, (isOpen_lt continuous_const hc).mem_nhds h, fun y hy z hz => ?_⟩
          exact ⟨fun _ => le_of_lt hz, fun _ => le_of_lt hy⟩
      obtain ⟨U, hU, h⟩ := this
      refine ⟨fun _ => 1, U, hU, fun y hy z hz => ?_⟩
      rw [rR, sg_congr (h y hy z hz)]; simp
  R2 _ y _ := ⟨univ, univ_mem, fun y' _ y'' _ => rR_eR g y' y''⟩

noncomputable def pt (t : ℝ) : ℝ := 6 - 24 * |t - 1 / 2|
noncomputable def qt (t : ℝ) : ℝ := max (-24 * t) (min (24 * (t - 1 / 2)) (24 * (1 - t)))
def cI : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
noncomputable def gam (t : ℝ) : E5 := eR (0, (0, (zt.symm cI, (pt t, qt t))))

theorem gam_cont : Continuous gam := by
  refine eR_emb.continuous.comp ?_
  unfold pt qt
  fun_prop

theorem gam_01 : gam 0 = gam 1 := by
  have h1 : pt 0 = pt 1 := by unfold pt; norm_num [abs_of_pos, abs_of_neg]
  have h2 : qt 0 = qt 1 := by unfold qt; norm_num
  simp only [gam, h1, h2]

theorem gam_3 (t : ℝ) : gam t 3 ≠ 0 := by
  have : gam t 3 = (pol (zt (zt.symm cI), -(pt t))).im := rfl
  rw [this, Homeomorph.apply_symm_apply, pol]
  have : (Real.exp (-(pt t)) : ℂ) * (cI : ℂ) = (Real.exp (-(pt t)) : ℂ) * Complex.I := rfl
  simp only [this]
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  exact Real.exp_ne_zero _

theorem gam_norm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 3 / 2 ≤ ‖(pt t, qt t)‖ := by
  obtain ⟨h0, h1⟩ := ht
  rw [Prod.norm_def, le_max_iff, Real.norm_eq_abs, Real.norm_eq_abs, le_abs, le_abs]
  unfold pt qt
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hcon
  rcases abs_cases (t - 1 / 2) with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e] at a1 a2
  · have : 3 / 2 ≤ min (24 * (t - 1 / 2)) (24 * (1 - t)) := le_min (by linarith) (by linarith)
    linarith [le_max_right (-24 * t) (min (24 * (t - 1 / 2)) (24 * (1 - t)))]
  · have : max (-24 * t) (min (24 * (t - 1 / 2)) (24 * (1 - t))) ≤ -(3 / 2) :=
      max_le (by linarith) ((min_le_left _ _).trans (by linarith))
    linarith

theorem gam_nontriv (g : G) (hg : g ≠ 1) (ρ : E5 → E5 → G)
    (hρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', ρ (gam t) (gam t') = rR g (gam t) (gam t')) : ¬ TrivLoop ρ gam := by
  classical
  rintro ⟨s, hs, h01⟩
  let u : ℝ → G := fun t => if t < 1 / 2 then 1 else g
  have hsg1 : ∀ t : ℝ, 0 < t → t < 1 / 2 → sg g (qt t) = 1 := by
    intro t h0 h1
    refine if_neg (not_le.2 ?_)
    exact max_lt (by linarith) ((min_le_left _ _).trans_lt (by linarith))
  have hsg2 : ∀ t : ℝ, 1 / 2 ≤ t → t ≤ 1 → sg g (qt t) = g := by
    intro t h0 h1
    refine if_pos ?_
    exact (le_min (by linarith) (by linarith)).trans (le_max_right _ _)
  have hu : TrivOn (fun t t' => ρ (gam t) (gam t')) u (Icc 0 1) := by
    have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', ρ (gam t) (gam t') = std g (pt t, qt t) (pt t', qt t') :=
      fun t ht t' => (hρ t ht t').trans (rR_eR g _ _)
    have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
        ((t < 1 / 4 ∧ t' < 1 / 4) ∨ (0 < t ∧ t < 1 / 2 ∧ 0 < t' ∧ t' < 1 / 2) ∨
        (1 / 2 ≤ t ∧ 1 / 2 ≤ t') ∨ (1 / 4 < t ∧ t < 3 / 4 ∧ 0 < t')) →
        std g (pt t, qt t) (pt t', qt t') = (u t)⁻¹ * u t' := by
      intro t ht t' ht' h
      rcases h with h | h | h | h
      · have hp : pt t < 0 := by
          unfold pt; rw [abs_of_neg (by linarith)]; linarith
        simp only [std, hp, if_true, u]
        rw [if_pos (by linarith), if_pos (by linarith)]; simp
      · simp only [std, hsg1 t h.1 h.2.1, hsg1 t' h.2.2.1 h.2.2.2, u, h.2.1, h.2.2.2, if_true]; simp
      · simp only [std, hsg2 t h.1 ht.2, hsg2 t' h.2 ht'.2, u, not_lt.2 h.1, not_lt.2 h.2, if_false]; simp
      · have hp : ¬ pt t < 0 := by
          unfold pt
          have : |t - 1 / 2| < 1 / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
          linarith
        have hz : ∀ t, 0 < t → t ≤ 1 → sg g (qt t) = u t := by
          intro t h0 h1
          by_cases hh : t < 1 / 2
          · rw [hsg1 t h0 hh]; simp only [u, hh, if_true]
          · rw [hsg2 t (not_lt.1 hh) h1]; simp only [u, hh, if_false]
        simp only [std, hp, if_false]
        rw [hz t (by linarith) ht.2, hz t' h.2.2 ht'.2]
    intro t ht
    have fin : ∀ U ∈ 𝓝 t, (∀ y ∈ U, ∀ z ∈ U, ((y < 1 / 4 ∧ z < 1 / 4) ∨ (0 < y ∧ y < 1 / 2 ∧ 0 < z ∧ z < 1 / 2) ∨
        (1 / 2 ≤ y ∧ 1 / 2 ≤ z) ∨ (1 / 4 < y ∧ y < 3 / 4 ∧ 0 < z))) →
        ∃ U ∈ 𝓝 t, ∀ y ∈ U ∩ Icc 0 1, ∀ z ∈ U ∩ Icc 0 1,
          (fun t t' => ρ (gam t) (gam t')) y z = (u y)⁻¹ * u z := fun U hU h =>
      ⟨U, hU, fun y hy z hz => (hval y hy.2 z).trans (key y hy.2 z hz.2 (h y hy.1 z hz.1))⟩
    by_cases c1 : t < 1 / 4
    · exact fin (Iio (1 / 4)) (Iio_mem_nhds c1) fun y hy z hz => Or.inl ⟨hy, hz⟩
    · by_cases c2 : t < 3 / 8
      · exact fin (Ioo 0 (1 / 2)) (Ioo_mem_nhds (by linarith) (by linarith)) fun y hy z hz =>
          Or.inr (Or.inl ⟨hy.1, hy.2, hz.1, hz.2⟩)
      · by_cases c3 : t < 5 / 8
        · exact fin (Ioo (1 / 4) (3 / 4)) (Ioo_mem_nhds (by linarith) (by linarith)) fun y hy z hz =>
            Or.inr (Or.inr (Or.inr ⟨hy.1, hy.2, by linarith [hz.1]⟩))
        · exact fin (Ioi (1 / 2)) (Ioi_mem_nhds (by linarith)) fun y hy z hz =>
            Or.inr (Or.inr (Or.inl ⟨le_of_lt hy, le_of_lt hz⟩))
  have hr := TrivOn.ratio isPreconnected_Icc hs hu 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩
  rw [h01] at hr
  have := inv_injective (mul_left_cancel hr)
  simp only [u] at this
  norm_num at this
  exact hg this.symm

end root
end
end OMA.P_mo_181158

namespace OMA.P_mo_181158
section
open Topology Set Filter Metric

theorem compl_ball_conn (r : ℝ) (hr : 0 ≤ r) : IsPreconnected ((closedBall (0 : ℝ × ℝ) r)ᶜ) := by
  have h0 : IsPreconnected ({0}ᶜ : Set (ℝ × ℝ)) :=
    (isConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0).isPreconnected
  let f : ℝ × ℝ → ℝ × ℝ := fun x => (r / ‖x‖ + 1) • x
  have hf : ContinuousOn f {0}ᶜ := by
    intro x hx
    have : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuousAt_const.div continuous_norm.continuousAt this).add continuousAt_const).smul continuousAt_id
  have e : (closedBall (0 : ℝ × ℝ) r)ᶜ = f '' {0}ᶜ := by
    ext y
    constructor
    · intro hy
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
      have hy0 : 0 < ‖y‖ := hr.trans_lt hy
      have hp : 0 < (‖y‖ - r) / ‖y‖ := div_pos (by linarith) hy0
      refine ⟨((‖y‖ - r) / ‖y‖) • y, smul_ne_zero hp.ne' (norm_pos_iff.1 hy0), ?_⟩
      have hn : ‖((‖y‖ - r) / ‖y‖) • y‖ = ‖y‖ - r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp]; field_simp
      simp only [f, hn, smul_smul]
      have h1 : ‖y‖ - r ≠ 0 := by linarith
      rw [show (r / (‖y‖ - r) + 1) * ((‖y‖ - r) / ‖y‖) = 1 by field_simp; ring, one_smul]
    · rintro ⟨x, hx, rfl⟩
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      simp only [f, norm_smul, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity), add_mul, div_mul_cancel₀ _ hx0.ne']
      linarith
  rw [e]
  exact h0.image f hf

theorem outer_conn (r : ℝ) (hr : 0 ≤ r) : IsPreconnected ((core r)ᶜ : Set Y) := by
  have : (core r)ᶜ = (univ ×ˢ (univ ×ˢ (univ ×ˢ (closedBall (0 : ℝ × ℝ) r)ᶜ)) : Set Y) := by
    ext y; simp [core, zc]
  rw [this]
  exact isPreconnected_univ.prod (isPreconnected_univ.prod (isPreconnected_univ.prod (compl_ball_conn r hr)))

def inn (r : ℝ) : Set Y := {y | ‖zc y‖ < r}
theorem inn_open (r : ℝ) : IsOpen (inn r) := isOpen_lt zc_cont.norm continuous_const
theorem inn_conn (r : ℝ) : IsPreconnected (inn r) := by
  have : inn r = (univ ×ˢ (univ ×ˢ (univ ×ˢ (ball (0 : ℝ × ℝ) r))) : Set Y) := by
    ext y; simp [inn, zc]
  rw [this]
  exact isPreconnected_univ.prod (isPreconnected_univ.prod (isPreconnected_univ.prod isPreconnected_ball))

theorem rm_cores {ι' : Type} (e : ι' → Y → E5) (he : ∀ t, IsOpenEmbedding (e t))
    (hd : ∀ t t', t ≠ t' → Disjoint (range (e t)) (range (e t'))) (r : ι' → ℝ) (hr : ∀ t, 0 ≤ r t)
    (V : Set E5) (hVo : IsOpen V) (hV : IsPreconnected V)
    (hin : ∀ t, range (e t) ⊆ V ∨ Disjoint (range (e t)) V) (T : Finset ι') :
    IsPreconnected (V \ ⋃ t ∈ T, e t '' core (r t)) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hV
  | insert t T ht ih =>
    have hcl : ∀ t, IsClosed (e t '' core (r t)) := fun t =>
      ((core_compact _).image (he t).continuous).isClosed
    have e1 : V \ ⋃ t' ∈ insert t T, e t' '' core (r t') = (V \ ⋃ t' ∈ T, e t' '' core (r t')) \ e t '' core (r t) := by
      ext x; simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left, Set.mem_sdiff, mem_union, not_or]; tauto
    rw [e1]
    rcases hin t with h | h
    · refine rm_core (O := range (e t)) (hVo.sdiff (isClosed_biUnion_finset fun t _ => hcl t)) ih
        (he t).isOpen_range ?_ (hcl t) (image_subset_range _ _) ?_ ?_
      · rintro _ ⟨y, rfl⟩
        refine ⟨h ⟨y, rfl⟩, ?_⟩
        simp only [mem_iUnion, not_exists]
        rintro t' ht' ⟨y', -, h'⟩
        have hne : t ≠ t' := fun h => ht (h ▸ ht')
        exact Set.disjoint_left.1 (hd t t' hne) ⟨y, rfl⟩ ⟨y', h'⟩
      · have : range (e t) \ e t '' core (r t) = e t '' (core (r t))ᶜ := by
          rw [← image_univ, ← image_sdiff (he t).injective, ← compl_eq_univ_sdiff]
        rw [this]
        exact (outer_conn _ (hr t)).image _ (he t).continuous.continuousOn
      · refine ⟨e t (0, (0, (0, (r t + 1, 0)))), ⟨_, rfl⟩, ?_⟩
        rintro ⟨y, hy, h'⟩
        rw [(he t).injective h'] at hy
        have h1 : ‖(r t + 1, (0 : ℝ))‖ ≤ r t := hy
        have h2 := (norm_fst_le (r t + 1, (0 : ℝ))).trans h1
        rw [Real.norm_eq_abs] at h2
        linarith [le_abs_self (r t + 1)]
    · have : (V \ ⋃ t' ∈ T, e t' '' core (r t')) \ e t '' core (r t) = V \ ⋃ t' ∈ T, e t' '' core (r t') := by
        ext x
        constructor
        · exact fun h => h.1
        · intro hx
          refine ⟨hx, ?_⟩
          rintro ⟨y, -, rfl⟩
          exact Set.disjoint_left.1 h ⟨y, rfl⟩ hx.1
      rw [this]; exact ih

theorem inj_choose {ι' α : Type} [Finite ι'] (S : ι' → Set α) (h : ∀ t, (S t).Infinite) :
    ∃ f : ι' → α, Function.Injective f ∧ ∀ t, f t ∈ S t := by
  classical
  have := Fintype.ofFinite ι'
  choose T hT hc using fun t => (h t).exists_subset_card_eq (Fintype.card ι')
  obtain ⟨f, hf, hf'⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective T).1 (by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
    · simp
    · calc s.card ≤ Fintype.card ι' := Finset.card_le_univ s
        _ = (T t).card := (hc t).symm
        _ ≤ _ := Finset.card_le_card (Finset.subset_biUnion_of_mem T ht))
  exact ⟨f, hf, fun t => hT t (hf' t)⟩

section fing
variable {G : Type} [Group G]

structure FS (G : Type) [Group G] (Dp : Set E5) extends CS G where
  H : E5 ≃ₜ E5
  p : ι → E5
  r : ι → ℝ
  f0 : ∀ i, 0 < r i
  fp : ∀ i, p i ∈ Dp
  f1 : ∀ i j, i ≠ j → Disjoint (closedBall (p i) (r i)) (closedBall (p j) (r j))
  f2 : ∀ i, ∀ x ∈ L2, ∀ y ∈ core 1, H x = e i y → x ∈ ball (p i) (r i)
  f3 : ∀ i, ∃ y ∈ inn 1, H (p i) = e i y
  f4 : ∀ i, ∀ x ∈ L2, ∀ y ∈ core (1 / 2), H x ≠ e i y

/-- one finger move after another -/
theorem fingers {Dp : Set E5} (hDp : Dp ⊆ L2) (S : FS G Dp) (D' : CS G) (par : D'.ι → S.ι)
    (h1 : ∀ t y, ∃ y0 ∈ inn (1 / 2), D'.e t y = S.e (par t) y0)
    (p' : D'.ι → E5) (r' : D'.ι → ℝ) (hr' : ∀ t, 0 < r' t) (hp' : ∀ t, p' t ∈ Dp)
    (hd' : ∀ t t', t ≠ t' → Disjoint (closedBall (p' t) (r' t)) (closedBall (p' t') (r' t')))
    (hin : ∀ t, ∃ y ∈ inn 1, S.H (p' t) = S.e (par t) y) (J : Finset D'.ι) :
    ∃ θ : E5 ≃ₜ E5,
      (∀ u, θ u ≠ u → ∃ i, u ∈ S.e i '' inn 1 ∧ θ u ∈ S.e i '' inn 1) ∧
      (∀ x ∈ L2, (∀ t ∈ J, x ∉ ball (p' t) (r' t)) → θ (S.H x) = S.H x) ∧
      (∀ t ∈ J, θ (S.H (p' t)) ∈ D'.e t '' inn 1) ∧
      (∀ t, ∀ x ∈ L2, θ (S.H x) ∉ D'.e t '' core (1 / 2)) ∧
      (∀ t, ∀ x ∈ L2, θ (S.H x) ∈ D'.e t '' core 1 → t ∈ J ∧ x ∈ ball (p' t) (r' t)) := by
  classical
  have hsub : ∀ {t : D'.ι} {s : Set Y}, D'.e t '' s ⊆ S.e (par t) '' inn (1 / 2) := by
    rintro t s _ ⟨y, -, rfl⟩
    obtain ⟨y0, hy0, h⟩ := h1 t y
    exact ⟨y0, hy0, h.symm⟩
  have hhc : inn (1 / 2) ⊆ core (1 / 2) := fun y hy => (show ‖zc y‖ ≤ 1 / 2 from le_of_lt hy)
  have hci : core (1 / 2) ⊆ inn 1 := fun y hy => by
    have : ‖zc y‖ ≤ 1 / 2 := hy
    change ‖zc y‖ < 1; linarith
  have hcc : core (1 / 2) ⊆ core 1 := fun y hy => (show ‖zc y‖ ≤ 1 from le_of_lt (hci hy))
  have hic : inn 1 ⊆ core 1 := fun y hy => (show ‖zc y‖ ≤ 1 from le_of_lt hy)
  have hSe : ∀ {i j : S.ι} {u : E5} {s s' : Set Y}, u ∈ S.e i '' s → u ∈ S.e j '' s' → i = j := by
    rintro i j _ s s' ⟨y, -, rfl⟩ ⟨y', -, h⟩
    exact (S.toCS.eq h).1.symm
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl _, fun u hu => absurd rfl hu, fun _ _ _ => rfl, by simp, ?_, ?_⟩
    · intro t x hx h
      obtain ⟨y, hy, h⟩ := hsub h
      exact S.f4 _ x hx y (hhc hy) h.symm
    · intro t x hx h
      obtain ⟨y, hy, h⟩ := hsub h
      exact absurd h.symm (S.f4 _ x hx y (hhc hy))
  | insert t0 J ht0 ih =>
    obtain ⟨θ, q1, q2, q3, q4, q5⟩ := ih
    let R : D'.ι → ℝ := fun t => if t = t0 then 1 / 2 else 1
    have hR0 : ∀ t, 0 ≤ R t := by intro t; simp only [R]; split_ifs <;> norm_num
    have hR1 : ∀ t, core (1 / 2) ⊆ core (R t) := by
      intro t; simp only [R]; split_ifs
      · exact Subset.rfl
      · exact hcc
    have hR2 : ∀ t, t ≠ t0 → R t = 1 := fun t h => if_neg h
    have hR3 : R t0 = 1 / 2 := if_pos rfl
    have hfin := D'.fin
    have := Fintype.ofFinite D'.ι
    let V : Set E5 := S.e (par t0) '' inn 1 \ ⋃ t ∈ (Finset.univ : Finset D'.ι), D'.e t '' core (R t)
    have hVo : IsOpen V := ((S.emb _).isOpenMap _ (inn_open 1)).sdiff
      (isClosed_biUnion_finset fun t _ => ((core_compact _).image (D'.emb t).continuous).isClosed)
    have hVc : IsPreconnected V := by
      refine rm_cores D'.e D'.emb D'.disj R hR0 _ ((S.emb _).isOpenMap _ (inn_open 1))
        ((inn_conn 1).image _ (S.emb _).continuous.continuousOn) ?_ _
      intro t
      by_cases h : par t = par t0
      · left
        rw [← image_univ, ← h]
        exact hsub.trans (image_mono (hhc.trans hci))
      · right
        rw [Set.disjoint_left, ← image_univ]
        intro u hu hu'
        exact h (hSe (hsub hu) hu')
    have hVcore : ∀ t, ∀ u ∈ D'.e t '' core (R t), u ∉ V := fun t u hu huV =>
      huV.2 (mem_iUnion₂.2 ⟨t, Finset.mem_univ t, hu⟩)
    let M : E5 ≃ₜ E5 := S.H.trans θ
    have hML : IsPreconnected (V \ M '' L2) := by
      have h := codim2 (hVo.preimage M.continuous) (by
        have : M ⁻¹' V = M.symm '' V := (M.symm.image_eq_preimage_symm V).symm
        rw [this]; exact hVc.image _ M.symm.continuous.continuousOn)
      have h2 := h.image M M.continuous.continuousOn
      rw [image_sdiff M.injective, image_preimage_eq V M.surjective] at h2
      exact h2
    have hMd : Dense ((M '' L2)ᶜ) := by
      rw [← image_compl_eq M.bijective]
      exact M.surjective.denseRange.dense_image M.continuous L2_dense
    let O : Set E5 := V \ M '' (L2 \ ball (p' t0) (r' t0))
    have hOo : IsOpen O := hVo.sdiff (M.isClosedMap _ (L2_closed.sdiff isOpen_ball))
    have hpt : p' t0 ∈ L2 := hDp (hp' t0)
    have hMp : M (p' t0) = S.H (p' t0) := by
      refine q2 _ hpt fun t ht h => ?_
      have hne : t0 ≠ t := fun h => ht0 (h ▸ ht)
      exact Set.disjoint_left.1 (hd' t0 t hne) (mem_closedBall_self (hr' t0).le) (ball_subset_closedBall h)
    have hqV : M (p' t0) ∈ V := by
      refine ⟨?_, ?_⟩
      · rw [hMp]
        obtain ⟨y, hy, h⟩ := hin t0
        exact ⟨y, hy, h.symm⟩
      · simp only [mem_iUnion, not_exists]
        intro t _ h
        by_cases hne : t = t0
        · subst hne
          rw [hR3] at h
          exact q4 _ _ hpt h
        · rw [hR2 t hne] at h
          have h2 := (q5 t _ hpt h).2
          exact Set.disjoint_left.1 (hd' t0 t (Ne.symm hne)) (mem_closedBall_self (hr' t0).le) (ball_subset_closedBall h2)
    have hqO : M (p' t0) ∈ O := by
      refine ⟨hqV, ?_⟩
      rintro ⟨x, hx, h⟩
      rw [M.injective h] at hx
      exact hx.2 (mem_ball_self (hr' t0))
    -- target point
    obtain ⟨y1, hy1, hy1'⟩ : ∃ u, u ∈ D'.e t0 '' (inn 1 \ core (1 / 2)) ∧ u ∉ M '' L2 := by
      have hop : IsOpen (D'.e t0 '' (inn 1 \ core (1 / 2))) :=
        (D'.emb t0).isOpenMap _ ((inn_open 1).sdiff (isClosed_le zc_cont.norm continuous_const))
      have hne : (D'.e t0 '' (inn 1 \ core (1 / 2))).Nonempty := by
        refine ⟨_, (0, (0, (0, (3 / 4, 0)))), ⟨?_, ?_⟩, rfl⟩
        · simp only [inn, zc, mem_ofPred_eq, Prod.norm_def]; norm_num
        · simp only [core, zc, mem_ofPred_eq, Prod.norm_def]; norm_num
      obtain ⟨u, hu, hu'⟩ := hMd.inter_open_nonempty _ hop hne
      exact ⟨u, hu, hu'⟩
    have hy1V : y1 ∈ V := by
      refine ⟨image_mono (hhc.trans hci) (hsub hy1), ?_⟩
      simp only [mem_iUnion, not_exists]
      intro t _ h
      obtain ⟨a, ha, rfl⟩ := hy1
      obtain ⟨b, hb, hab⟩ := h
      obtain ⟨rfl, rfl⟩ := D'.eq hab
      rw [hR3] at hb
      exact ha.2 hb
    have hconn : IsPreconnected (insert (M (p' t0)) (V \ M '' L2)) := by
      refine hML.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
      have : V \ M '' L2 = V ∩ (M '' L2)ᶜ := rfl
      rw [this]
      exact hMd.open_subset_closure_inter hVo hqV
    have hsubO : insert (M (p' t0)) (V \ M '' L2) ⊆ O := by
      refine insert_subset hqO fun u hu => ⟨hu.1, fun h => hu.2 (image_mono sdiff_subset h)⟩
    obtain ⟨ψ, hψ, hψO⟩ := homog hconn hOo hsubO (mem_insert _ _) (mem_insert_of_mem _ ⟨hy1V, hy1'⟩)
    have hψO' : ∀ u ∈ O, ψ u ∈ O := by
      intro u hu
      by_contra h
      have h2 := hψO _ h
      rw [ψ.injective h2] at h
      exact h hu
    have hback : ∀ u, ψ u ∉ O → ψ u = u := by
      intro u hu
      by_cases h : u ∈ O
      · exact absurd (hψO' u h) hu
      · exact hψO u h
    refine ⟨θ.trans ψ, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      change ψ (θ u) ≠ u at hu
      change ∃ i, u ∈ S.e i '' inn 1 ∧ ψ (θ u) ∈ S.e i '' inn 1
      by_cases h : θ u ∈ O
      · refine ⟨par t0, ?_, (hψO' _ h).1.1⟩
        by_cases h2 : θ u = u
        · rw [← h2]; exact h.1.1
        · obtain ⟨i, hi1, hi2⟩ := q1 u h2
          rw [hSe h.1.1 hi2]; exact hi1
      · rw [hψO _ h] at hu ⊢
        exact q1 u hu
    · intro x hx hxJ
      have h1 : θ (S.H x) = S.H x := q2 x hx fun t ht => hxJ t (Finset.mem_insert_of_mem ht)
      change ψ (θ (S.H x)) = _
      rw [hψO, h1]
      intro h
      exact h.2 ⟨x, ⟨hx, hxJ t0 (Finset.mem_insert_self _ _)⟩, rfl⟩
    · intro t ht
      change ψ (θ (S.H (p' t))) ∈ _
      rcases Finset.mem_insert.1 ht with rfl | ht
      · have : ψ (θ (S.H (p' t))) = y1 := hψ
        rw [this]
        exact image_mono sdiff_subset hy1
      · have hne : t ≠ t0 := fun h => ht0 (h ▸ ht)
        have h := q3 t ht
        rw [hψO]
        · exact h
        · intro hO
          refine hVcore t _ ?_ hO.1
          rw [hR2 t hne]; exact image_mono hic h
    · intro t x hx h
      change ψ (θ (S.H x)) ∈ _ at h
      have h2 : ψ (θ (S.H x)) ∉ O := fun hO => hVcore t _ (image_mono (hR1 t) h) hO.1
      rw [hback _ h2] at h
      exact q4 t x hx h
    · intro t x hx h
      change ψ (θ (S.H x)) ∈ _ at h
      by_cases hne : t = t0
      · subst hne
        refine ⟨Finset.mem_insert_self _ _, ?_⟩
        by_cases hO : θ (S.H x) ∈ O
        · by_contra hxb
          exact hO.2 ⟨x, ⟨hx, hxb⟩, rfl⟩
        · rw [hψO _ hO] at h
          exact absurd (q5 t x hx h).1 ht0
      · have h2 : ψ (θ (S.H x)) ∉ O := fun hO => hVcore t _ (by rw [hR2 t hne]; exact h) hO.1
        rw [hback _ h2] at h
        exact ⟨Finset.mem_insert_of_mem (q5 t x hx h).1, (q5 t x hx h).2⟩

structure Rel {Dp : Set E5} (S S' : FS G Dp) (ε : ℝ) (par : S'.ι → S.ι) : Prop where
  s1 : ∀ t y, ∃ y0 ∈ inn (1 / 2), S'.e t y = S.e (par t) y0
  s2 : ∀ t y y', dist (S'.e t y) (S'.e t y') ≤ ε
  s3 : ∀ t, S'.r t ≤ ε
  s3' : ∀ t, closedBall (S'.p t) (S'.r t) ⊆ ball (S.p (par t)) (S.r (par t))
  s4 : ∀ x, S'.H x ≠ S.H x → ∃ i, S.H x ∈ S.e i '' inn 1 ∧ S'.H x ∈ S.e i '' inn 1
  s5 : ∀ x ∈ L2, (∀ t, x ∉ ball (S'.p t) (S'.r t)) → S'.H x = S.H x
  s6 : ∀ t, ∀ x ∈ closedBall (S'.p t) (S'.r t), S'.H x ∈ S.e (par t) '' inn 1
  s7 : ∀ x x', (∀ i y, ‖zc y‖ < 3 / 2 → x ≠ S.e i y) → S'.ρ x x' = S.ρ x x'

theorem fstep (hG : ∀ g : G, g ≠ 1 → ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ g = b * a * b⁻¹ * a⁻¹)
    {Dp : Set E5} (hDp : Dp ⊆ L2) (hacc : ∀ x ∈ Dp, ∀ U ∈ 𝓝 x, (U ∩ Dp).Infinite) (S : FS G Dp)
    (ε : ℝ) (hε : 0 < ε) : ∃ (S' : FS G Dp) (par : S'.ι → S.ι), Rel S S' ε par := by
  classical
  obtain ⟨D', par, a1, a2, a3⟩ := superstep hG S.toCS ε hε
  have a1' : ∀ t y, ∃ y0 ∈ inn (1 / 2), D'.e t y = S.e (par t) y0 := by
    intro t y
    obtain ⟨y0, h, h'⟩ := a1 t y
    exact ⟨y0, h, h'⟩
  have hfin := D'.fin
  let N : D'.ι → Set E5 := fun t => ball (S.p (par t)) (S.r (par t)) ∩ S.H ⁻¹' (S.e (par t) '' inn 1)
  have hNo : ∀ t, IsOpen (N t) := fun t =>
    isOpen_ball.inter (((S.emb _).isOpenMap _ (inn_open 1)).preimage S.H.continuous)
  have hNp : ∀ t, S.p (par t) ∈ N t := by
    intro t
    refine ⟨mem_ball_self (S.f0 _), ?_⟩
    obtain ⟨y, hy, h⟩ := S.f3 (par t)
    exact ⟨y, hy, h.symm⟩
  obtain ⟨p', hinj, hp'⟩ := inj_choose (fun t => N t ∩ Dp) fun t =>
    hacc _ (S.fp _) _ ((hNo t).mem_nhds (hNp t))
  obtain ⟨r, hr0, hrε, hrN, hrd⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ ε ∧ (∀ t, closedBall (p' t) r ⊆ N t) ∧
      ∀ t t', t ≠ t' → Disjoint (closedBall (p' t) r) (closedBall (p' t') r) := by
    have e1 : ∀ t, ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall (p' t) r ⊆ N t := by
      intro t
      obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (hNo t) _ (hp' t).1
      filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
      exact (closedBall_subset_ball hr.2).trans h
    have e2 : ∀ t t', ∀ᶠ r in 𝓝[>] (0 : ℝ), t ≠ t' → Disjoint (closedBall (p' t) r) (closedBall (p' t') r) := by
      intro t t'
      by_cases h : t = t'
      · exact Eventually.of_forall fun r h' => absurd h h'
      · have hd : 0 < dist (p' t) (p' t') / 2 := by
          have := dist_pos.2 (hinj.ne h); linarith
        filter_upwards [Ioo_mem_nhdsGT hd] with r hr _
        exact closedBall_disjoint_closedBall (by linarith [hr.2])
    obtain ⟨r, ⟨h1, h2⟩, h3⟩ := (((eventually_all.2 e1).and (eventually_all.2 fun t => eventually_all.2 (e2 t))).and
      (Ioo_mem_nhdsGT hε)).exists
    exact ⟨r, h3.1, h3.2.le, h1, h2⟩
  have := Fintype.ofFinite D'.ι
  obtain ⟨θ, q1, q2, q3, q4, q5⟩ := fingers hDp S D' par a1' p' (fun _ => r) (fun _ => hr0) (fun t => (hp' t).2) hrd
    (fun t => by obtain ⟨y, hy, h⟩ := (hp' t).1.2; exact ⟨y, hy, h.symm⟩) Finset.univ
  let S' : FS G Dp :=
    { toCS := D'
      H := S.H.trans θ
      p := p'
      r := fun _ => r
      f0 := fun _ => hr0
      fp := fun t => (hp' t).2
      f1 := hrd
      f2 := fun t x hx y hy h => (q5 t x hx ⟨y, hy, h.symm⟩).2
      f3 := fun t => by
        obtain ⟨y, hy, h⟩ := q3 t (Finset.mem_univ t)
        exact ⟨y, hy, h.symm⟩
      f4 := fun t x hx y hy h => q4 t x hx ⟨y, hy, h.symm⟩ }
  refine ⟨S', par, a1', a2, fun _ => hrε, fun t => (hrN t).trans inter_subset_left, fun x hx => q1 _ hx,
    fun x hx h => q2 x hx fun t _ => h t, fun t x hx => ?_, a3⟩
  have h1 : S.H x ∈ S.e (par t) '' inn 1 := (hrN t hx).2
  change θ (S.H x) ∈ _
  by_cases h : θ (S.H x) = S.H x
  · rw [h]; exact h1
  · obtain ⟨i, ⟨y, -, hy⟩, hi2⟩ := q1 _ h
    obtain ⟨y', -, hy'⟩ := h1
    rw [← hy'] at hy
    rw [(S.toCS.eq hy).1] at hi2
    exact hi2

end fing
end
end OMA.P_mo_181158

namespace OMA.P_mo_181158
section
open Topology Set Filter Metric

section lim
variable {G : Type} [Group G]

def AA {Dp : Set E5} (S : FS G Dp) : Set E5 := ⋃ i, S.e i '' core 1

theorem AA_compact {Dp : Set E5} (S : FS G Dp) : IsCompact (AA S) := by
  have := S.fin
  exact isCompact_iUnion fun i => (core_compact 1).image (S.emb i).continuous

theorem inn_core1 : inn 1 ⊆ core 1 := fun y hy => (show ‖zc y‖ ≤ 1 from le_of_lt hy)
theorem innh_inn1 : inn (1 / 2) ⊆ inn 1 := fun y hy => by
  have : ‖zc y‖ < 1 / 2 := hy
  change ‖zc y‖ < 1; linarith

theorem limit (hG : ∀ g : G, g ≠ 1 → ∃ a b : G, a ≠ 1 ∧ b ≠ 1 ∧ g = b * a * b⁻¹ * a⁻¹)
    {Dp : Set E5} (hDp : Dp ⊆ L2) (hacc : ∀ x ∈ Dp, ∀ U ∈ 𝓝 x, (U ∩ Dp).Infinite) (S0 : FS G Dp) :
    ∃ g : E5 → E5, Continuous g ∧ InjOn g L2 ∧
      (∀ x, g x = S0.H x ∨ (g x ∈ AA S0 ∧ S0.H x ∈ AA S0)) ∧
      ∀ K : Set E5, IsCompact K → Dp ⊆ K → ∀ Z : Set E5, IsCompact Z → Disjoint Z (g '' K) →
        ∃ ρ : E5 → E5 → G, (∀ x ∈ Z, LC ρ x) ∧
          ∀ x x', (∀ i y, ‖zc y‖ < 3 / 2 → x ≠ S0.e i y) → ρ x x' = S0.ρ x x' := by
  classical
  have hεp : ∀ n : ℕ, (0 : ℝ) < 1 / 2 / 2 ^ n := fun n => by positivity
  choose nx pr hrel using fun (n : ℕ) (S : FS G Dp) => fstep hG hDp hacc S (1 / 2 / 2 ^ n) (hεp n)
  let S : ℕ → FS G Dp := fun n => Nat.rec S0 (fun n S => nx n S) n
  let par : ∀ n, (S (n + 1)).ι → (S n).ι := fun n => pr n (S n)
  have R : ∀ n, Rel (S n) (S (n + 1)) (1 / 2 / 2 ^ n) (par n) := fun n => hrel n (S n)
  have hS0 : S 0 = S0 := rfl
  have hSe : ∀ {n} {i j : (S n).ι} {u : E5} {s s' : Set Y}, u ∈ (S n).e i '' s → u ∈ (S n).e j '' s' → i = j := by
    rintro n i j _ s s' ⟨y, -, rfl⟩ ⟨y', -, h⟩
    exact ((S n).toCS.eq h).1.symm
  -- nesting of pieces
  have nest : ∀ n m, n ≤ m → ∀ j : (S m).ι, ∃ i : (S n).ι, (S m).e j '' core 1 ⊆ (S n).e i '' core 1 ∧
      (S m).e j '' inn 1 ⊆ (S n).e i '' inn 1 := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun j => ⟨j, Subset.rfl, Subset.rfl⟩
    | succ m hm ih =>
      intro j
      obtain ⟨i, h1, h2⟩ := ih (par m j)
      refine ⟨i, Subset.trans ?_ h1, Subset.trans ?_ h2⟩
      · rintro _ ⟨y, -, rfl⟩
        obtain ⟨y0, hy0, h⟩ := (R m).s1 j y
        exact ⟨y0, inn_core1 (innh_inn1 hy0), h.symm⟩
      · rintro _ ⟨y, -, rfl⟩
        obtain ⟨y0, hy0, h⟩ := (R m).s1 j y
        exact ⟨y0, innh_inn1 hy0, h.symm⟩
  have hAmono : ∀ n m, n ≤ m → AA (S m) ⊆ AA (S n) := by
    intro n m hnm x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨i, h, -⟩ := nest n m hnm j
    exact mem_iUnion.2 ⟨i, h hj⟩
  -- convergence
  have hstep : ∀ x n, dist ((S (n + 1)).H x) ((S (n + 1 + 1)).H x) ≤ 1 / 2 / 2 ^ n := by
    intro x n
    by_cases h : (S (n + 1 + 1)).H x = (S (n + 1)).H x
    · rw [h, dist_self]; exact (hεp n).le
    · obtain ⟨i, ⟨y, -, h1⟩, ⟨y', -, h2⟩⟩ := (R (n + 1)).s4 x h
      rw [← h1, ← h2]
      exact (R n).s2 i y y'
  have hlim : ∀ x, ∃ l, Tendsto (fun n => (S (n + 1)).H x) atTop (𝓝 l) := fun x =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (C := 1) (hstep x))
  choose g hg using hlim
  have hdist : ∀ x n, dist ((S (n + 1)).H x) (g x) ≤ 1 / 2 ^ n := fun x n =>
    dist_le_of_le_geometric_two_of_tendsto (C := 1) (hstep x) (hg x) n
  have hpow : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, (1 : ℝ) / 2 ^ n < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn => ?_⟩
    calc (1 : ℝ) / 2 ^ n = (1 / 2) ^ n := by rw [one_div_pow]
      _ ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      _ < ε := hN
  have hgc : Continuous g := by
    have hu : TendstoUniformly (fun n x => (S (n + 1)).H x) g atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hpow ε hε
      filter_upwards [eventually_ge_atTop N] with n hn x
      rw [dist_comm]
      exact (hdist x n).trans_lt (hN n hn)
    exact hu.continuous (Frequently.of_forall fun n => (S (n + 1)).H.continuous)
  -- balls are nested
  have hballs : ∀ x n, (∀ t, x ∉ ball ((S (n + 1)).p t) ((S (n + 1)).r t)) → ∀ m, n ≤ m →
      ∀ t, x ∉ ball ((S (m + 1)).p t) ((S (m + 1)).r t) := by
    intro x n hx m hm
    induction m, hm using Nat.le_induction with
    | base => exact hx
    | succ m hm ih =>
      intro t ht
      exact ih _ ((R (m + 1)).s3' t (ball_subset_closedBall ht))
  have hstab : ∀ x ∈ L2, ∀ n, (∀ t, x ∉ ball ((S (n + 1)).p t) ((S (n + 1)).r t)) → ∀ m, n ≤ m →
      (S m).H x = (S n).H x := by
    intro x hxL n hx m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [(R m).s5 x hxL (hballs x n hx m hm), ih]
  have hgstab : ∀ x ∈ L2, ∀ n, (∀ t, x ∉ ball ((S (n + 1)).p t) ((S (n + 1)).r t)) → g x = (S n).H x := by
    intro x hxL n hx
    refine tendsto_nhds_unique (hg x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hstab x hxL n hx (m + 1) (by omega)).symm
  have hgout : ∀ x ∈ L2, ∀ n, (∀ t, x ∉ ball ((S (n + 1)).p t) ((S (n + 1)).r t)) → g x ∉ AA (S (n + 1)) := by
    intro x hxL n hx h
    rw [hgstab x hxL n hx, ← hstab x hxL n hx (n + 1) (Nat.le_succ n)] at h
    obtain ⟨i, y, hy, h⟩ := mem_iUnion.1 h
    exact hx i ((S (n + 1)).f2 i x hxL y hy h.symm)
  have hgin : ∀ x n (t : (S (n + 1)).ι), x ∈ ball ((S (n + 1)).p t) ((S (n + 1)).r t) →
      g x ∈ (S n).e (par n t) '' core 1 := by
    intro x n t hx
    have hall : ∀ m, n + 1 ≤ m → (S m).H x ∈ (S n).e (par n t) '' inn 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact (R n).s6 t x (ball_subset_closedBall hx)
      | succ m hm ih =>
        by_cases h : (S (m + 1)).H x = (S m).H x
        · rw [h]; exact ih
        · obtain ⟨j, h1, h2⟩ := (R m).s4 x h
          obtain ⟨i, -, hi⟩ := nest n m (by omega) j
          rw [hSe ih (hi h1)]
          exact hi h2
    have hcl : IsClosed ((S n).e (par n t) '' core 1) :=
      ((core_compact 1).image ((S n).emb _).continuous).isClosed
    refine hcl.mem_of_tendsto (hg x) ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact image_mono inn_core1 (hall (m + 1) (by omega))
  refine ⟨g, hgc, ?_, ?_, ?_⟩
  · -- injectivity
    have half : ∀ x ∈ L2, ∀ x' ∈ L2, ∀ n, (∀ t, x ∉ ball ((S (n + 1)).p t) ((S (n + 1)).r t)) →
        (∀ m, ∃ t, x' ∈ ball ((S (m + 1)).p t) ((S (m + 1)).r t)) → g x ≠ g x' := by
      intro x hx x' _ n h h' e
      obtain ⟨t, ht⟩ := h' (n + 1)
      have h1 := hgin x' (n + 1) t ht
      rw [← e] at h1
      exact hgout x hx n h (mem_iUnion.2 ⟨_, h1⟩)
    intro x hx x' hx' e
    by_cases h : ∃ n, ∀ t, x ∉ ball ((S (n + 1)).p t) ((S (n + 1)).r t) <;>
    by_cases h' : ∃ n, ∀ t, x' ∉ ball ((S (n + 1)).p t) ((S (n + 1)).r t)
    · obtain ⟨n, hn⟩ := h
      obtain ⟨n', hn'⟩ := h'
      have e1 := hgstab x hx _ (hballs x n hn (max n n') (le_max_left _ _))
      have e2 := hgstab x' hx' _ (hballs x' n' hn' (max n n') (le_max_right _ _))
      rw [e1, e2] at e
      exact (S _).H.injective e
    · obtain ⟨n, hn⟩ := h
      push Not at h'
      exact absurd e (half x hx x' hx' n hn h')
    · obtain ⟨n, hn⟩ := h'
      push Not at h
      exact absurd e.symm (half x' hx' x hx n hn h)
    · push Not at h h'
      by_contra hne
      obtain ⟨N, hN⟩ := hpow (dist x x') (dist_pos.2 hne)
      obtain ⟨t2, ht2⟩ := h (N + 1)
      obtain ⟨t2', ht2'⟩ := h' (N + 1)
      have g1 := hgin x (N + 1) t2 ht2
      have g2 := hgin x' (N + 1) t2' ht2'
      rw [← e] at g2
      have hpar := hSe (n := N + 1) g1 g2
      have b1 := (R (N + 1)).s3' t2 (ball_subset_closedBall ht2)
      have b2 := (R (N + 1)).s3' t2' (ball_subset_closedBall ht2')
      rw [← hpar] at b2
      have hr := (R N).s3 (par (N + 1) t2)
      rw [mem_ball] at b1 b2
      have h3 := dist_triangle_right x x' ((S (N + 1)).p (par (N + 1) t2))
      have h4 := hN N le_rfl
      have h5 : (1 : ℝ) / 2 / 2 ^ N + 1 / 2 / 2 ^ N = 1 / 2 ^ N := by ring
      linarith
  · intro x
    have hdich : ∀ n, (S n).H x = S0.H x ∨ ((S n).H x ∈ AA S0 ∧ S0.H x ∈ AA S0) := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        by_cases h : (S (n + 1)).H x = (S n).H x
        · rw [h]; exact ih
        · obtain ⟨i, h1, h2⟩ := (R n).s4 x h
          have m1 : (S n).H x ∈ AA S0 := hAmono 0 n (Nat.zero_le n) (mem_iUnion.2 ⟨i, image_mono inn_core1 h1⟩)
          have m2 : (S (n + 1)).H x ∈ AA S0 := hAmono 0 n (Nat.zero_le n) (mem_iUnion.2 ⟨i, image_mono inn_core1 h2⟩)
          rcases ih with h3 | h3
          · exact Or.inr ⟨m2, h3 ▸ m1⟩
          · exact Or.inr ⟨m2, h3.2⟩
    by_cases hx : S0.H x ∈ AA S0
    · refine Or.inr ⟨(AA_compact S0).isClosed.mem_of_tendsto (hg x) (Eventually.of_forall fun n => ?_), hx⟩
      rcases hdich (n + 1) with h | h
      · rw [h]; exact hx
      · exact h.1
    · refine Or.inl (tendsto_nhds_unique (hg x) (tendsto_const_nhds.congr fun n => ?_))
      rcases hdich (n + 1) with h | h
      · exact h.symm
      · exact absurd h.2 hx
  · intro K hK hDK Z hZ hZK
    have hex : ∃ n, Disjoint Z (AA (S (n + 1))) := by
      by_contra hcon
      push Not at hcon
      have hne : ∀ n, (Z ∩ AA (S (n + 1))).Nonempty := fun n => not_disjoint_iff_nonempty_inter.1 (hcon n)
      obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => Z ∩ AA (S (n + 1)))
        (fun n => inter_subset_inter_right _ (hAmono _ _ (Nat.le_succ _))) hne
        (hZ.inter (AA_compact _)) (fun n => (hZ.inter (AA_compact _)).isClosed)
      rw [mem_iInter] at hc
      refine Set.disjoint_left.1 hZK (hc 0).1 ?_
      rw [← (hK.image hgc).isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hpow (ε / 2) (by positivity)
      obtain ⟨i, y, hy, h⟩ := mem_iUnion.1 (hc N).2
      refine ⟨g ((S (N + 1)).p i), mem_image_of_mem g (hDK ((S (N + 1)).fp i)), ?_⟩
      obtain ⟨y', -, h'⟩ := (S (N + 1)).f3 i
      have d1 := (R N).s2 i y y'
      have d2 := hdist ((S (N + 1)).p i) N
      rw [h] at d1
      rw [h'] at d2
      have h4 := hN N le_rfl
      have h5 : (1 : ℝ) / 2 / 2 ^ N + 1 / 2 / 2 ^ N = 1 / 2 ^ N := by ring
      have h6 := hεp N
      calc dist c (g ((S (N + 1)).p i)) ≤ _ := dist_triangle _ _ _
        _ ≤ 1 / 2 / 2 ^ N + 1 / 2 ^ N := add_le_add d1 d2
        _ < ε := by linarith
    obtain ⟨n, hn⟩ := hex
    refine ⟨(S (n + 1)).ρ, fun x hx => (S (n + 1)).R1 x fun i y hy h =>
      Set.disjoint_left.1 hn hx (mem_iUnion.2 ⟨i, y, hy, h.symm⟩), fun x x' hx => ?_⟩
    have hrho : ∀ m, (S m).ρ x x' = S0.ρ x x' ∧ ∀ i y, ‖zc y‖ < 3 / 2 → x ≠ (S m).e i y := by
      intro m
      induction m with
      | zero => exact ⟨rfl, hx⟩
      | succ m ih =>
        refine ⟨((R m).s7 x x' ih.2).trans ih.1, fun i y _ h => ?_⟩
        obtain ⟨y0, hy0, h0⟩ := (R m).s1 i y
        refine ih.2 _ y0 ?_ (h.trans h0)
        have : ‖zc y0‖ < 1 / 2 := hy0
        linarith
    exact (hrho (n + 1)).1

end lim

theorem hG5 : ∀ g : alternatingGroup (Fin 5), g ≠ 1 →
    ∃ a b : alternatingGroup (Fin 5), a ≠ 1 ∧ b ≠ 1 ∧ g = b * a * b⁻¹ * a⁻¹ := by
  decide +kernel

theorem j5_L2 (x : Fin 3 → ℝ) : j5 x ∈ L2 := ⟨rfl, rfl⟩

theorem uncountable_fails (K : Set (Fin 3 → ℝ)) (hKc : IsCompact K) (hKu : ¬ K.Countable)
    (h : ∀ (f₁ f₂ : K → (Fin 3 → ℝ)), IsEmbedding f₁ → IsEmbedding f₂ →
      ∀ (g₁ g₂ : (Fin 3 → ℝ) → (Fin 5 → ℝ)), IsEmbedding g₁ → IsEmbedding g₂ →
      ∃ h : (Fin 5 → ℝ) ≃ₜ (Fin 5 → ℝ), h '' Set.range (g₁ ∘ f₁) = Set.range (g₂ ∘ f₂)) : False := by
  classical
  obtain ⟨D, hD, ⟨d0, hd0⟩, hDK⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable hKc.isClosed hKu
  obtain ⟨g0, hg0⟩ := exists_ne (1 : alternatingGroup (Fin 5))
  let Dp : Set E5 := j5 '' D
  have hDp : Dp ⊆ L2 := by rintro _ ⟨x, -, rfl⟩; exact j5_L2 x
  have hacc : ∀ x ∈ Dp, ∀ U ∈ 𝓝 x, (U ∩ Dp).Infinite := by
    rintro _ ⟨x, hx, rfl⟩ U hU
    have h1 := (hD.acc x hx).nhds_inter (j5_cont.continuousAt hU)
    have h2 := (Set.Infinite.of_accPt h1).image (f := j5) j5_emb.injective.injOn
    refine h2.mono ?_
    rintro _ ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨hy1, y, hy2, rfl⟩
  let y0 : Y := (0, (0, (0, (0, 9 / 10))))
  let v : E5 := eR y0 - j5 d0
  have hv3 : v 3 = 0 := by
    have e1 : eR y0 3 = (pol (zt 0, -(0 : ℝ))).im := rfl
    have e2 : j5 d0 3 = 0 := rfl
    have e3 : zt 0 = 1 := by simp [zt, AddCircle.homeomorphCircle_apply]
    simp only [v, Pi.sub_apply, e1, e2, e3, pol]
    simp
  have hv4 : v 4 = 9 / 10 := by
    have e1 : eR y0 4 = 9 / 10 := rfl
    have e2 : j5 d0 4 = 0 := rfl
    simp only [v, Pi.sub_apply, e1, e2, sub_zero]
  let H0 : E5 ≃ₜ E5 := Homeomorph.addRight v
  have hH0 : ∀ x, H0 x = x + v := fun x => rfl
  have hP0 : IsCompact (eR '' core 1) := (core_compact 1).image eR_emb.continuous
  obtain ⟨r0, hr0, hr0'⟩ := (hP0.image H0.symm.continuous).isBounded.subset_ball_lt 0 (j5 d0)
  let S0 : FS (alternatingGroup (Fin 5)) Dp :=
    { toCS := rootCS g0 hg0
      H := H0
      p := fun _ => j5 d0
      r := fun _ => r0
      f0 := fun _ => hr0
      fp := fun _ => ⟨d0, hd0, rfl⟩
      f1 := fun i j hij => absurd (Subsingleton.elim (α := Unit) i j) hij
      f2 := fun _ x _ y hy hx => hr0' ⟨eR y, ⟨y, hy, rfl⟩, by
        have : H0 x = eR y := hx
        rw [← this, Homeomorph.symm_apply_apply]⟩
      f3 := fun _ => ⟨y0, by simp only [inn, zc, y0, mem_ofPred_eq, Prod.norm_def]; norm_num [abs_of_pos], by
        change H0 (j5 d0) = eR y0
        rw [hH0]; simp [v]⟩
      f4 := fun _ x hx y hy hxy => by
        have e1 : H0 x 4 = (zc y).2 := by
          have : H0 x = eR y := hxy
          rw [this]; rfl
        rw [hH0, Pi.add_apply, hx.2, hv4] at e1
        have h1 : ‖zc y‖ ≤ 1 / 2 := hy
        have h2 := (norm_snd_le (zc y)).trans h1
        rw [Real.norm_eq_abs, ← e1] at h2
        norm_num [abs_of_pos] at h2 }
  have hAA : AA S0 = eR '' core 1 := by
    change (⋃ _ : Unit, eR '' core 1) = _
    exact iUnion_const _
  obtain ⟨g, hgc, hginj, hgd, hglim⟩ := limit hG5 hDp hacc S0
  rw [hAA] at hgd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hP0.isBounded
  have hg2 : IsEmbedding (g ∘ j5) := by
    have hc : Continuous (g ∘ j5) := hgc.comp j5_cont
    have hinj : Function.Injective (g ∘ j5) := fun x y hxy =>
      j5_emb.injective (hginj (j5_L2 x) (j5_L2 y) hxy)
    have hbd : ∀ x : Fin 3 → ℝ, ‖x‖ - (‖v‖ + |R|) ≤ ‖g (j5 x)‖ := by
      intro x
      have h1 := norm_le_j5 x
      have h2 : ‖j5 x‖ ≤ ‖H0 (j5 x)‖ + ‖v‖ := by
        have := norm_sub_le (j5 x + v) v
        rw [add_sub_cancel_right] at this
        rw [hH0]; exact this
      rcases hgd (j5 x) with h3 | ⟨-, h3⟩
      · have h4 : g (j5 x) = H0 (j5 x) := h3
        rw [h4]; linarith [abs_nonneg R]
      · have h4 : ‖H0 (j5 x)‖ ≤ R := hR _ h3
        linarith [le_abs_self R, norm_nonneg (g (j5 x))]
    have hprop : IsProperMap (g ∘ j5) := by
      rw [isProperMap_iff_tendsto_cocompact]
      refine ⟨hc, ?_⟩
      rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono hbd ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
    exact (IsClosedEmbedding.of_continuous_injective_isClosedMap hc hinj hprop.isClosedMap).isEmbedding
  obtain ⟨θ, hθ⟩ := h Subtype.val Subtype.val IsEmbedding.subtypeVal IsEmbedding.subtypeVal j5 (g ∘ j5)
    j5_emb.isEmbedding hg2
  let K5 : Set E5 := j5 '' K
  have hK5c : IsCompact K5 := hKc.image j5_cont
  have hK5L : K5 ⊆ L2 := by rintro _ ⟨x, -, rfl⟩; exact j5_L2 x
  have hθK : θ '' K5 = g '' K5 := by
    have e1 : range (j5 ∘ (Subtype.val : K → Fin 3 → ℝ)) = K5 := by rw [range_comp, Subtype.range_coe]
    have e2 : range ((g ∘ j5) ∘ (Subtype.val : K → Fin 3 → ℝ)) = g '' K5 := by
      rw [range_comp, Subtype.range_coe, image_comp]
    rw [e1, e2] at hθ; exact hθ
  have hgam : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Y, ‖zc y‖ < 3 / 2 → gam t ≠ eR y := by
    intro t ht y hy he
    have h1 := eR_emb.injective he
    have h2 := gam_norm t ht
    rw [← h1] at hy
    have h3 : ‖(pt t, qt t)‖ < 3 / 2 := hy
    linarith
  have hgamK : ∀ t ∈ Icc (0 : ℝ) 1, gam t ∉ g '' K5 := by
    rintro t ht ⟨x, hx, hxt⟩
    rcases hgd x with h1 | ⟨⟨y, hy, h1⟩, -⟩
    · have h2 : g x = x + v := h1
      apply gam_3 t
      rw [← hxt, h2, Pi.add_apply, (hK5L hx).1, hv3, add_zero]
    · refine hgam t ht y ?_ (by rw [h1, hxt])
      have : ‖zc y‖ ≤ 1 := hy
      linarith
  obtain ⟨Z, hZc, hZK, hZ⟩ := contract5 (G := alternatingGroup (Fin 5)) K5 hK5c hK5L (θ.symm ∘ gam)
    (θ.symm.continuous.comp gam_cont) (by simp only [Function.comp, gam_01]) (by
      intro t ht hmem
      refine hgamK t ht ?_
      rw [← hθK]
      exact ⟨_, hmem, by simp⟩)
  obtain ⟨ρ, hρ1, hρ2⟩ := hglim K5 hK5c (image_mono hDK) (θ '' Z) (hZc.image θ.continuous) (by
    rw [← hθK]; exact (disjoint_image_iff θ.injective).2 hZK)
  have hT := hZ (fun x y => ρ (θ x) (θ y)) fun x hx =>
    (hρ1 _ (mem_image_of_mem θ hx)).pull θ.continuous.continuousAt
  have hT' : TrivLoop ρ gam := by
    simpa only [TrivLoop, Function.comp, Homeomorph.apply_symm_apply] using hT
  exact gam_nontriv g0 hg0 ρ (fun t ht t' => hρ2 _ _ fun _ y hy => hgam t ht y hy) hT'

end
end OMA.P_mo_181158

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181158.main) := by
  intro hmain
  obtain ⟨K, ⟨-, h5⟩, hmin⟩ := hmain
  by_cases hc : IsCompact K
  · by_cases hu : K.Countable
    · have h3 : (3 : ℕ) ∈ {m : ℕ | 3 ≤ m ∧ ambientEquivalence K m} := by
        refine ⟨le_rfl, fun f₁ f₂ hf₁ hf₂ g₁ g₂ hg₁ hg₂ => ?_⟩
        have i1 : CompactSpace K := isCompact_iff_compactSpace.1 hc
        have i2 : Countable K := hu.to_subtype
        exact OMA.P_mo_181158.countable_equiv _ _ (hg₁.comp hf₁) (hg₂.comp hf₂)
      have := hmin h3
      omega
    · exact OMA.P_mo_181158.uncountable_fails K hc hu h5
  · exact OMA.P_mo_181158.noncompact_fails K hc h5
