import OMAStatements.S_arxiv_1910_07390

namespace OMA.P_arxiv_1910_07390

open OMA.S_arxiv_1910_07390
open scoped ComplexConjugate InnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Lax-Milgram on a closed subspace, with a bounded solution operator. -/
lemma solve (T : V →L[ℂ] V) {α : ℝ} (hα : 0 < α) (hT : ∀ v, α * ‖v‖ ^ 2 ≤ ‖⟪T v, v⟫_ℂ‖) (K : Submodule ℂ V)
    (hK : IsClosed (K : Set V)) : ∃ R : V →L[ℂ] V, ∀ g, R g ∈ K ∧ ∀ w ∈ K, ⟪T w, R g⟫_ℂ = ⟪w, g⟫_ℂ := by
  have : CompleteSpace K := hK.completeSpace_coe
  let S : K →L[ℂ] K := K.orthogonalProjection ∘L (ContinuousLinearMap.adjoint T) ∘L K.subtypeL
  have hS : ∀ w x : K, ⟪w, S x⟫_ℂ = ⟪T w, (x : V)⟫_ℂ := by
    intro w x
    have : ⟪w, S x⟫_ℂ = ⟪(w : V), ContinuousLinearMap.adjoint T x⟫_ℂ := by
      change ⟪w, K.orthogonalProjection (ContinuousLinearMap.adjoint T x)⟫_ℂ = _
      rw [Submodule.inner_orthogonalProjection_eq_of_mem_left]
    rw [this, ContinuousLinearMap.adjoint_inner_right]
  have hu : IsUnit S := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map S (c := ⟨α, hα.le⟩) hα fun x => ?_
    rw [norm_inner_symm, hS]
    have := hT x
    rw [mul_comm]
    exact this
  obtain ⟨U, hU⟩ := hu
  refine ⟨K.subtypeL ∘L (↑U⁻¹ : K →L[ℂ] K) ∘L K.orthogonalProjection, fun g => ⟨Subtype.coe_prop _, fun w hw => ?_⟩⟩
  have h1 := hS ⟨w, hw⟩ ((↑U⁻¹ : K →L[ℂ] K) (K.orthogonalProjection g))
  have h2 : S ((↑U⁻¹ : K →L[ℂ] K) (K.orthogonalProjection g)) = K.orthogonalProjection g := by
    have := congrArg (fun A : K →L[ℂ] K => A (K.orthogonalProjection g)) U.mul_inv
    rw [← hU]
    exact this
  rw [h2, Submodule.inner_orthogonalProjection_eq_of_mem_left] at h1
  exact h1.symm

/-- The operator of a form. -/
lemma exists_op (B : V →L⋆[ℂ] V →L[ℂ] ℂ) : ∃ T : V →L[ℂ] V, ∀ v u, B v u = ⟪T v, u⟫_ℂ :=
  ⟨InnerProductSpace.continuousLinearMapOfBilin B, fun v u => (InnerProductSpace.continuousLinearMapOfBilin_apply B v u).symm⟩

/-- Riesz representation of an antilinear functional. -/
lemma exists_riesz (f : V →L⋆[ℂ] ℂ) : ∃ g : V, ∀ v, f v = ⟪v, g⟫_ℂ := by
  let l : V →L[ℂ] ℂ := ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ) : ℂ →L⋆[ℂ] ℂ).comp f
  refine ⟨(InnerProductSpace.toDual ℂ V).symm l, fun v => ?_⟩
  rw [← inner_conj_symm, InnerProductSpace.toDual_symm_apply]
  change f v = conj (conj (f v))
  rw [Complex.conj_conj]

variable {B : V →L⋆[ℂ] V →L[ℂ] ℂ} {α : ℝ} {P : V →L[ℂ] V}

lemma eq_zero_of (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) {d : V} (h : B d d = 0) : d = 0 := by
  have h1 := hB d
  rw [h, norm_zero] at h1
  have h2 : ‖d‖ ^ 2 ≤ 0 := by
    by_contra h3
    push Not at h3
    have := mul_pos hα h3
    linarith
  have h3 : ‖d‖ ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
  simpa using h3

/-- Galerkin problems on closed subspaces are well-posed. -/
lemma galerkin (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) (f : V →L⋆[ℂ] ℂ) (K : Submodule ℂ V)
    (hK : IsClosed (K : Set V)) : ∃! x, x ∈ K ∧ ∀ v ∈ K, B v x = f v := by
  obtain ⟨T, hT⟩ := exists_op B
  obtain ⟨g, hg⟩ := exists_riesz f
  obtain ⟨R, hR⟩ := solve T hα (fun v => by rw [← hT]; exact hB v) K hK
  refine ⟨R g, ⟨(hR g).1, fun v hv => by rw [hT, hg, (hR g).2 v hv]⟩, ?_⟩
  rintro y ⟨hy, hy2⟩
  have hd : y - R g ∈ K := K.sub_mem hy (hR g).1
  refine sub_eq_zero.1 (eq_zero_of hα hB ?_)
  rw [map_sub (B _), hy2 _ hd, hT _ (R g), (hR g).2 _ hd, hg, sub_self]

lemma corrector (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) : ∃! G, IsCorrector B P G := by
  obtain ⟨T, hT⟩ := exists_op B
  obtain ⟨R, hR⟩ := solve T hα (fun v => by rw [← hT]; exact hB v) P.ker P.isClosed_ker
  refine ⟨R ∘L ContinuousLinearMap.adjoint T, fun v => ⟨(hR _).1, fun w hw => ?_⟩, fun G hG => ?_⟩
  · rw [hT, hT]
    change ⟪T w, R (ContinuousLinearMap.adjoint T v)⟫_ℂ = _
    rw [(hR _).2 w hw, ContinuousLinearMap.adjoint_inner_right]
  · ext v
    change G v = R (ContinuousLinearMap.adjoint T v)
    have h1 : P (G v - R (ContinuousLinearMap.adjoint T v)) = 0 := by
      rw [map_sub, (hG v).1, (show P (R (ContinuousLinearMap.adjoint T v)) = 0 from (hR _).1), sub_zero]
    refine sub_eq_zero.1 (eq_zero_of hα hB ?_)
    rw [map_sub (B _), (hG v).2 _ h1, hT _ v, hT _ (R _), (hR _).2 _ h1, ContinuousLinearMap.adjoint_inner_right, sub_self]

lemma adjointCorrector (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) : ∃! G, IsAdjointCorrector B P G := by
  obtain ⟨T, hT⟩ := exists_op B
  have hT' : ∀ v, α * ‖v‖ ^ 2 ≤ ‖⟪ContinuousLinearMap.adjoint T v, v⟫_ℂ‖ := fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left, norm_inner_symm, ← hT]; exact hB v
  obtain ⟨R, hR⟩ := solve _ hα hT' P.ker P.isClosed_ker
  have key : ∀ v w, P w = 0 → ⟪T (R (T v)), w⟫_ℂ = ⟪T v, w⟫_ℂ := by
    intro v w hw
    rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, (hR (T v)).2 w hw, inner_conj_symm]
  refine ⟨R ∘L T, fun v => ⟨(hR _).1, fun w hw => ?_⟩, fun G hG => ?_⟩
  · rw [hT, hT]
    exact key v w hw
  · ext v
    change G v = R (T v)
    have h1 : P (G v - R (T v)) = 0 := by
      rw [map_sub, (hG v).1, (show P (R (T v)) = 0 from (hR _).1), sub_zero]
    refine sub_eq_zero.1 (eq_zero_of hα hB ?_)
    rw [map_sub B, ContinuousLinearMap.sub_apply, (hG v).2 _ h1, hT v, hT (R _), key _ _ h1, sub_self]

lemma le_div_of_sq (hα : 0 < α) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h : α * a ^ 2 ≤ r * a) : a ≤ r / α := by
  rw [le_div_iff₀ hα]
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hr
  · have : (a * α) * a ≤ r * a := by nlinarith
    exact le_of_mul_le_mul_right this ha

lemma mem_space {G : V →L[ℂ] V} (hP : ∀ v, P (P v) = P v) (hG : ∀ v, P (G v) = 0) (x : V) :
    x ∈ MultiscaleSpace P G ↔ x = P x - G (P x) := by
  constructor
  · rintro ⟨v, hv⟩
    have : P x = P v := by rw [hv, map_sub, hP, hG, sub_zero]
    rw [this]; exact hv
  · intro h; exact ⟨x, h⟩

/-- The multiscale space as a closed subspace. -/
lemma space_closed {G : V →L[ℂ] V} (hP : ∀ v, P (P v) = P v) (hG : ∀ v, P (G v) = 0) :
    ∃ K : Submodule ℂ V, IsClosed (K : Set V) ∧ (K : Set V) = MultiscaleSpace P G := by
  let A : V →L[ℂ] V := ContinuousLinearMap.id ℂ V - (P - G ∘L P)
  refine ⟨A.ker, A.isClosed_ker, ?_⟩
  ext x
  rw [mem_space hP hG]
  change x - (P x - G (P x)) = 0 ↔ _
  exact sub_eq_zero

section
variable {f : V →L⋆[ℂ] ℂ} {u : V} {G G' : V →L[ℂ] V} {r : ℝ}

/-- The basic error estimate for the corrected coarse part of u. -/
lemma fine_error (hα : 0 < α) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ ‖B v v‖) (hP : ∀ v, P (P v) = P v) (hu : IsSolution B f u)
    (hG : IsCorrector B P G) (hr : FineScaleBound P f r) (h0 : 0 ≤ r) : ‖u - (P u - G (P u))‖ ≤ r / α := by
  set e := u - (P u - G (P u)) with he
  have h1 : P e = 0 := by rw [he, map_sub, map_sub, hP, (hG _).1, sub_zero, sub_self]
  have h2 : B e e = f e := by
    nth_rewrite 2 [he]
    rw [map_sub (B e), map_sub (B e), hu, (hG _).2 e h1, sub_self, sub_zero]
  refine le_div_of_sq hα (norm_nonneg _) h0 ?_
  exact (hB e).trans (by rw [h2]; exact hr e h1)

end

end

end OMA.P_arxiv_1910_07390

open OMA.S_arxiv_1910_07390 OMA.P_arxiv_1910_07390 in
open scoped ComplexConjugate InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_07390.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ _ B α P hα hB hP
    refine ⟨fun f => ?_, corrector hα hB, adjointCorrector hα hB, ?_⟩
    · obtain ⟨x, ⟨-, hx⟩, hx2⟩ := galerkin hα hB f ⊤ isClosed_univ
      exact ⟨x, fun v => hx v trivial, fun y hy => hx2 y ⟨trivial, fun v _ => hy v⟩⟩
    intro f u G G' r hu hG hG' h0 hr
    have hfine := fine_error hα hB hP hu hG hr h0
    have hw : P (u - (P u - G (P u))) = 0 := by rw [map_sub, map_sub, hP, (hG _).1, sub_zero, sub_self]
    have hx0 : IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') (P u - G (P u)) := by
      refine ⟨⟨u, rfl⟩, ?_⟩
      rintro _ ⟨v, rfl⟩
      have h1 : B (P v - G' (P v)) (u - (P u - G (P u))) = 0 := by
        rw [map_sub B, ContinuousLinearMap.sub_apply, (hG' _).2 _ hw, sub_self]
      rw [map_sub (B _), sub_eq_zero] at h1
      rw [← h1, hu]
    have hun : ∀ x, IsDiscreteSolution B f (MultiscaleSpace P G) (MultiscaleSpace P G') x → x = P u - G (P u) := by
      rintro x ⟨⟨a, ha⟩, hx⟩
      refine sub_eq_zero.1 (eq_zero_of hα hB ?_)
      set d := x - (P u - G (P u)) with hd
      have hd2 : d = P (a - u) - G (P (a - u)) := by rw [hd, ha]; simp only [map_sub]; abel
      have h1 : ∀ w, P w = 0 → B w d = 0 := by
        intro w hw'
        rw [hd2, map_sub (B w), (hG _).2 w hw', sub_self]
      have h2 : B (P d - G' (P d)) d = 0 := by
        rw [hd, map_sub (B _), hx _ ⟨_, rfl⟩, hx0.2 _ ⟨_, rfl⟩, sub_self]
      have h3 : ∀ y, P (y - (P y - G' (P y))) = 0 := fun y => by rw [map_sub, map_sub, hP, (hG' _).1, sub_zero, sub_self]
      have h4 := h1 _ (h3 d)
      rw [map_sub B, ContinuousLinearMap.sub_apply, h2, sub_zero] at h4
      exact h4
    refine ⟨⟨_, hx0, hun⟩, fun x hx => ?_, fun Gm ε hGm hε => ?_⟩
    · rw [hun x hx]
      exact ⟨by rw [map_sub, hP, (hG _).1, sub_zero], hfine⟩
    · obtain ⟨K, hK, hKs⟩ := space_closed (P := P) (G := Gm) hP hGm
      constructor
      · obtain ⟨x, ⟨hx, hx1⟩, hx2⟩ := galerkin hα hB f K hK
        refine ⟨x, ⟨by rw [← hKs]; exact hx, fun v hv => hx1 v (by rw [← hKs] at hv; exact hv)⟩, ?_⟩
        rintro y ⟨hy, hy1⟩
        refine hx2 y ⟨by rw [← hKs] at hy; exact hy, fun v hv => hy1 v (by rw [← hKs]; exact hv)⟩
      · rintro x ⟨hx, hx1⟩
        set y := P u - Gm (P u) with hy
        have hyK : y ∈ MultiscaleSpace P Gm := ⟨u, rfl⟩
        have h1 : ‖u - y‖ ≤ r / α + ε * ‖P u‖ := by
          have : u - y = (u - (P u - G (P u))) + (Gm (P u) - G (P u)) := by rw [hy]; abel
          rw [this]
          exact (norm_add_le _ _).trans (add_le_add hfine (hε u))
        have h2 : y - x ∈ MultiscaleSpace P Gm := by
          rw [← hKs] at hx hyK ⊢
          exact K.sub_mem hyK hx
        have h3 : B (u - x) (u - x) = B (u - y) (u - x) := by
          have h4 : B (y - x) (u - x) = 0 := by rw [map_sub (B _), hu, hx1 _ h2, sub_self]
          have h5 : u - x = (u - y) + (y - x) := by abel
          nth_rewrite 1 [h5]
          rw [map_add B, ContinuousLinearMap.add_apply, h4, add_zero]
        have h4 : ‖u - x‖ ≤ ‖B‖ * ‖u - y‖ / α := by
          refine le_div_of_sq hα (norm_nonneg _) (by positivity) ?_
          refine (hB _).trans ?_
          rw [h3]
          exact B.le_opNorm₂ _ _
        refine h4.trans ?_
        rw [mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · intro V L Q T _ _ _ _ _ _ _ _ P f ι F dF nF C H hC hH hf hW w hw
    obtain ⟨z, g, θ, t, h1, h2, h3, h4, h5⟩ := hW w hw
    have h6 : f w = ⟪z, F⟫_ℂ + (- ⟪θ, dF⟫_ℂ + ⟪t, nF⟫_ℂ) := by rw [hf, h1, inner_add_left, h2]
    have h7 : ‖f w‖ ≤ ‖z‖ * ‖F‖ + (‖θ‖ * ‖dF‖ + ‖t‖ * ‖nF‖) := by
      rw [h6]
      refine (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) ((norm_add_le _ _).trans (add_le_add ?_ (norm_inner_le_norm _ _))))
      rw [norm_neg]; exact norm_inner_le_norm _ _
    refine h7.trans ?_
    have h8 := mul_le_mul_of_nonneg_right h3 (norm_nonneg F)
    have h9 := mul_le_mul_of_nonneg_right h4 (norm_nonneg dF)
    have h10 := mul_le_mul_of_nonneg_right h5 (norm_nonneg nF)
    linarith
