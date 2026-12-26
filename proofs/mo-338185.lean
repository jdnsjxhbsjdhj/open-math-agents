import OMAStatements.S_mo_338185
import Mathlib

/-!
# Disproof of MathOverflow 338185: On standard form of corners

We construct the group von Neumann algebra `M = L(G)` of the ICC group `G` of finitely supported
permutations of `ℕ` acting in standard `L²(M, τ)` form on `H = ℓ²(G)` (proving `M` is a type
`II₁` factor and proving all Haagerup standard-form axioms including self-duality of the natural
positive cone), and prove that for the trace-`1/2` self-adjoint projection
`P = (1/2)(1 + L_{(0 1)(2 3)}) ∈ M`, the corner von Neumann algebra `N = P M P` acting on
`P(H)` admits no Haagerup standard-form structure (in fact no antiunitary involution `J₀` on
`P(H)` satisfies `J₀ N J₀ = N'`).
-/

namespace Disproof_mo_338185

open OMA.S_mo_338185 Filter Topology
open scoped ComplexConjugate ENNReal

noncomputable section

private lemma conj_iso_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : E ≃ₗᵢ⋆[ℂ] E) (u v : E) : inner ℂ (J u) (J v) = inner ℂ v u := by
  rw [inner_eq_sum_norm_sq_div_four (J u) (J v), inner_eq_sum_norm_sq_div_four v u]
  have n1 : ‖J u + J v‖ = ‖v + u‖ := by rw [← map_add, J.norm_map, add_comm]
  have n2 : ‖J u - J v‖ = ‖v - u‖ := by rw [← map_sub, J.norm_map, norm_sub_rev]
  have hI1 : Complex.I * Complex.I = (-1 : ℂ) := by rw [← sq, Complex.I_sq]
  have hI2 : (-Complex.I) * Complex.I = (1 : ℂ) := by rw [neg_mul, hI1, neg_neg]
  have n3 : ‖J u - Complex.I • J v‖ = ‖v - Complex.I • u‖ := by
    have e1 : J u - Complex.I • J v = J (u + Complex.I • v) := by
      rw [map_add, J.map_smulₛₗ, Complex.conj_I, neg_smul, sub_eq_add_neg]
    have e2 : u + Complex.I • v = Complex.I • (v - Complex.I • u) := by
      rw [smul_sub, smul_smul, hI1, neg_smul, one_smul, sub_neg_eq_add, add_comm]
    rw [e1, J.norm_map, e2, norm_smul, Complex.norm_I, one_mul]
  have n4 : ‖J u + Complex.I • J v‖ = ‖v + Complex.I • u‖ := by
    have e1 : J u + Complex.I • J v = J (u - Complex.I • v) := by
      rw [map_sub, J.map_smulₛₗ, Complex.conj_I, neg_smul, sub_neg_eq_add]
    have e2 : u - Complex.I • v = (-Complex.I) • (v + Complex.I • u) := by
      rw [smul_add, smul_smul, hI2, one_smul, neg_smul, add_comm, sub_eq_add_neg]
    rw [e1, J.norm_map, e2, norm_smul, norm_neg, Complex.norm_I, one_mul]
  simp only [RCLike.I_to_complex]; rw [n1, n2, n3, n4]

private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

private lemma isStarProj_starProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (K : Submodule ℂ E) [K.HasOrthogonalProjection] :
    IsStarProjection K.starProjection :=
  ⟨K.isIdempotentElem_starProjection,
   ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr K.starProjection_isSymmetric⟩

private lemma clm_mul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E →L[ℂ] E) (x : E) : (a * b) x = a (b x) := rfl

private lemma clm_one_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (1 : E →L[ℂ] E) x = x := rfl

private lemma clm_zero_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : E) : (0 : E →L[ℂ] E) x = 0 := rfl

private lemma clm_add_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E →L[ℂ] E) (x : E) : (a + b) x = a x + b x := rfl

private lemma clm_sub_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a b : E →L[ℂ] E) (x : E) : (a - b) x = a x - b x := rfl

private lemma clm_smul_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (z : ℂ) (a : E →L[ℂ] E) (x : E) : (z • a) x = z • a x := rfl

private lemma clm_sum_apply {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (f : ι → E →L[ℂ] E) (x : E) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, clm_add_apply, ih]

private lemma vn_isClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : VonNeumannAlgebra E) : IsClosed (M : Set (E →L[ℂ] E)) := by
  have heq : (M : Set (E →L[ℂ] E)) = ⋂ y : M.commutant,
      {a : E →L[ℂ] E | (y : E →L[ℂ] E) * a = a * (y : E →L[ℂ] E)} := by
    ext a
    rw [Set.mem_iInter]
    change a ∈ M ↔ ∀ y : M.commutant, (y : E →L[ℂ] E) * a = a * (y : E →L[ℂ] E)
    conv_lhs => rw [← M.commutant_commutant]
    rw [VonNeumannAlgebra.mem_commutant_iff]
    exact ⟨fun h y => h y.1 y.2, fun h y hy => h ⟨y, hy⟩⟩
  rw [heq]
  exact isClosed_iInter fun y =>
    isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)

private lemma cfc_real_mem_vn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : VonNeumannAlgebra E) (f : ℝ → ℝ) {a : E →L[ℂ] E} (ha : a ∈ M) :
    cfc f a ∈ M := by
  let MR : StarSubalgebra ℝ (E →L[ℂ] E) :=
    { M.toSubalgebra.restrictScalars ℝ with
      star_mem' := fun {x} (hx : x ∈ M) => star_mem hx }
  have hsub : StarAlgebra.elemental ℝ a ≤ MR :=
    StarSubalgebra.topologicalClosure_minimal (t := MR)
      (StarAlgebra.adjoin_le (by intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ha))
      (vn_isClosed M)
  exact hsub (cfc_mem_elemental f a)

private lemma sqrt_mem_vn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : VonNeumannAlgebra E) {D : E →L[ℂ] E}
    (hDM : D ∈ M) (hDnn : (0 : E →L[ℂ] E) ≤ D) :
    ∃ B ∈ M, star B * B = D := by
  have hDSA : IsSelfAdjoint D :=
    ((ContinuousLinearMap.nonneg_iff_isPositive D).mp hDnn).isSelfAdjoint
  refine ⟨cfc Real.sqrt D, cfc_real_mem_vn M Real.sqrt hDM, ?_⟩
  have hBSA : IsSelfAdjoint (cfc Real.sqrt D) := cfc_predicate Real.sqrt D
  have hmul : cfc (fun t : ℝ => Real.sqrt t * Real.sqrt t) D = cfc Real.sqrt D * cfc Real.sqrt D :=
    cfc_mul Real.sqrt Real.sqrt D (hf := Real.continuous_sqrt.continuousOn) (hg := Real.continuous_sqrt.continuousOn)
  rw [hBSA.star_eq, ← hmul]
  calc cfc (fun t : ℝ => Real.sqrt t * Real.sqrt t) D
      = cfc (fun t : ℝ => t) D :=
        cfc_congr fun t ht => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hDnn ht)
    _ = D := cfc_id' ℝ D

private lemma corner_sa_scalar_of_minimal {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (M : VonNeumannAlgebra E)
    {p : E →L[ℂ] E} (hp : IsMinimalProjection M p)
    {s : E →L[ℂ] E} (hsM : s ∈ M) (hsSA : IsSelfAdjoint s) (hsp : p * s * p = s) :
    ∃ r : ℝ, s = (r : ℂ) • p := by
  obtain ⟨hpM, hpProj, hpNe, hpMin⟩ := hp
  set S : Set ℝ := {r : ℝ | ∃ ξ : E, p ξ = ξ ∧ ‖ξ‖ = 1 ∧ r = (inner ℂ ξ (s ξ)).re}
  have hp_exists : ∃ ξ₀ : E, p ξ₀ = ξ₀ ∧ ‖ξ₀‖ = 1 := by
    have hex : ∃ η : E, p η ≠ 0 := by
      by_contra hall; push Not at hall
      exact hpNe (ContinuousLinearMap.ext hall)
    obtain ⟨η, hη⟩ := hex
    refine ⟨(‖p η‖⁻¹ : ℂ) • p η, ?_, ?_⟩
    · rw [map_smul, ← clm_mul_apply, hpProj.isIdempotentElem.eq]
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hη)]
  obtain ⟨ξ₀, hξ₀p, hξ₀n⟩ := hp_exists
  have hS_ne : S.Nonempty := ⟨_, ξ₀, hξ₀p, hξ₀n, rfl⟩
  have hnorm_bd : ∀ ξ : E, ‖ξ‖ = 1 → ‖inner ℂ ξ (s ξ)‖ ≤ ‖s‖ := fun ξ hξn =>
    calc ‖inner ℂ ξ (s ξ)‖ ≤ ‖ξ‖ * ‖s ξ‖ := norm_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖s‖ * ‖ξ‖) := by gcongr; exact s.le_opNorm ξ
      _ = ‖s‖ := by rw [hξn]; ring
  have hS_bddAbove : BddAbove S := ⟨‖s‖, by
    rintro _ ⟨ξ, _, hξn, rfl⟩
    exact (Complex.re_le_norm _).trans (hnorm_bd ξ hξn)⟩
  have hS_bddBelow : BddBelow S := ⟨-‖s‖, by
    rintro _ ⟨ξ, _, hξn, rfl⟩
    have h1 := hnorm_bd ξ hξn
    have h2 := neg_abs_le (inner ℂ ξ (s ξ)).re
    have h3 : |(inner ℂ ξ (s ξ)).re| ≤ ‖inner ℂ ξ (s ξ)‖ := Complex.abs_re_le_norm _
    linarith⟩
  set rMin : ℝ := sInf S
  set rMax : ℝ := sSup S
  by_cases heq : rMin = rMax
  · refine ⟨rMax, ?_⟩
    have hquad : ∀ ξ : E, inner ℂ ξ ((s - (rMax : ℂ) • p) ξ) = 0 := by
      intro ξ
      have hs1 : inner ℂ ξ (s ξ) = inner ℂ (p ξ) (s (p ξ)) := by
        conv_lhs => rw [← hsp]
        change inner ℂ ξ (p (s (p ξ))) = _
        rw [← ContinuousLinearMap.adjoint_inner_left p,
          ← ContinuousLinearMap.star_eq_adjoint, hpProj.isSelfAdjoint.star_eq]
      have hp1 : inner ℂ ξ (p ξ) = inner ℂ (p ξ) (p ξ) := by
        conv_lhs => rw [← hpProj.isIdempotentElem.eq, clm_mul_apply,
          ← ContinuousLinearMap.adjoint_inner_left p,
          ← ContinuousLinearMap.star_eq_adjoint, hpProj.isSelfAdjoint.star_eq]
      rw [clm_sub_apply, clm_smul_apply, inner_sub_right, inner_smul_right, hs1, hp1]
      by_cases hp0 : p ξ = 0
      · simp [hp0]
      · set u : E := (‖p ξ‖⁻¹ : ℂ) • p ξ
        have hup : p u = u := by
          simp only [u, map_smul, ← clm_mul_apply, hpProj.isIdempotentElem.eq]
        have hun : ‖u‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
        have huS : (inner ℂ u (s u)).re ∈ S := ⟨u, hup, hun, rfl⟩
        have hre_eq : (inner ℂ u (s u)).re = rMax :=
          le_antisymm (le_csSup hS_bddAbove huS) (heq ▸ csInf_le hS_bddBelow huS)
        have him_zero : (inner ℂ u (s u)).im = 0 :=
          Complex.conj_eq_iff_im.mp (by
            rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, hsSA.star_eq])
        have hu_val : inner ℂ u (s u) = (rMax : ℂ) :=
          Complex.ext hre_eq (by simp [him_zero])
        have hscale : p ξ = (‖p ξ‖ : ℂ) • u := by
          simp only [u, smul_smul]
          rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
            mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp0), Complex.ofReal_one, one_smul]
        have h1 : inner ℂ (p ξ) (s (p ξ)) = ((‖p ξ‖ : ℂ) ^ 2) * (rMax : ℂ) := by
          conv_lhs => rw [hscale, map_smul, inner_smul_left, inner_smul_right, hu_val]
          simp [Complex.conj_ofReal, sq, mul_assoc]
        have h2 : inner ℂ (p ξ) (p ξ) = ((‖p ξ‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K _
        rw [h1, h2]; ring
    refine sub_eq_zero.mp ?_
    set T : E →L[ℂ] E := s - (rMax : ℂ) • p
    ext ξ
    refine (@inner_self_eq_zero ℂ _ _ _ _ _).mp ?_
    have hpol : ∀ η : E, inner ℂ η (T ξ) = 0 := fun η => by
      have h1 := hquad (ξ + η)
      have h2 := hquad (ξ - η)
      have h3 := hquad (ξ + Complex.I • η)
      have h4 := hquad (ξ - Complex.I • η)
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        Complex.conj_I] at h1 h2 h3 h4
      have hI2 : Complex.I * Complex.I = -(1 : ℂ) := by rw [← sq, Complex.I_sq]
      have h0 : (4 : ℂ) * inner ℂ η (T ξ) = 0 := by
        linear_combination h1 - h2 + Complex.I * h3 - Complex.I * h4 +
          (2 * inner ℂ η (T ξ) - 2 * inner ℂ ξ (T η)) * hI2
      exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
    exact hpol (T ξ)
  · exfalso
    have hlt : rMin < rMax := lt_of_le_of_ne (csInf_le_csSup hS_ne hS_bddBelow hS_bddAbove) heq
    set mid : ℝ := (rMin + rMax) / 2
    set d : E →L[ℂ] E := s - (mid : ℂ) • p
    have hdSA : IsSelfAdjoint d := hsSA.sub (by
      rw [IsSelfAdjoint, star_smul, hpProj.isSelfAdjoint.star_eq, Complex.star_def,
        Complex.conj_ofReal])
    have hdM : d ∈ M := sub_mem hsM (M.toStarSubalgebra.smul_mem hpM (mid : ℂ))
    have hps : p * s = s := by
      calc p * s = p * (p * s * p) := by rw [hsp]
        _ = (p * p) * s * p := by simp only [mul_assoc]
        _ = s := by rw [hpProj.isIdempotentElem.eq, hsp]
    have hsp' : s * p = s := by rw [← hsp, mul_assoc, hpProj.isIdempotentElem.eq]
    have hdp1 : p * d = d := by
      simp only [d, mul_sub, mul_smul_comm, hps, hpProj.isIdempotentElem.eq]
    have hdp2 : d * p = d := by
      simp only [d, sub_mul, smul_mul_assoc, hsp', hpProj.isIdempotentElem.eq]
    let fPos : ℝ → ℝ := fun t => max t 0
    let fNeg : ℝ → ℝ := fun t => max (-t) 0
    have hfPos_cont : Continuous fPos := continuous_id.max continuous_const
    have hfNeg_cont : Continuous fNeg := continuous_neg.max continuous_const
    set dPos : E →L[ℂ] E := cfc fPos d
    set dNeg : E →L[ℂ] E := cfc fNeg d
    have hdPos_M : dPos ∈ M := cfc_real_mem_vn M fPos hdM
    have hd_decomp : d = dPos - dNeg := by
      have hsub : cfc (fun t : ℝ => fPos t - fNeg t) d = dPos - dNeg :=
        cfc_sub fPos fNeg d (hf := hfPos_cont.continuousOn) (hg := hfNeg_cont.continuousOn)
      have hcongr : cfc (fun t : ℝ => fPos t - fNeg t) d = cfc (fun t : ℝ => t) d :=
        cfc_congr fun t _ => by simp only [fPos, fNeg, max_def]; split_ifs <;> linarith
      rw [← hsub, hcongr, cfc_id' ℝ d]
    have hdPos_mul_dNeg : dPos * dNeg = 0 := by
      have hmul : cfc (fun t : ℝ => fPos t * fNeg t) d = dPos * dNeg :=
        cfc_mul fPos fNeg d (hf := hfPos_cont.continuousOn) (hg := hfNeg_cont.continuousOn)
      rw [← hmul]
      have h0 : (fun t : ℝ => fPos t * fNeg t) = fun _ => 0 := by
        ext t; simp only [fPos, fNeg, max_def]; split_ifs <;> nlinarith
      rw [h0]; exact cfc_zero ℝ d
    have hdPos_SA : IsSelfAdjoint dPos := cfc_predicate fPos d
    have hdPos_p : p * dPos = dPos ∧ dPos * p = dPos := by
      let cornerSub : NonUnitalStarSubalgebra ℝ (E →L[ℂ] E) :=
        { carrier := {T : E →L[ℂ] E | p * T = T ∧ T * p = T}
          add_mem' := fun {a b} ha hb =>
            ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
          zero_mem' := ⟨mul_zero p, zero_mul p⟩
          mul_mem' := fun {a b} ha hb =>
            ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩
          smul_mem' := fun r {a} ha =>
            ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩
          star_mem' := fun {a} ha =>
            ⟨by simpa [hpProj.isSelfAdjoint.star_eq] using congr_arg star ha.2,
             by simpa [hpProj.isSelfAdjoint.star_eq] using congr_arg star ha.1⟩ }
      have hcl : IsClosed (cornerSub : Set (E →L[ℂ] E)) :=
        (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
          (isClosed_eq (continuous_id.mul continuous_const) continuous_id)
      have hsub : NonUnitalStarAlgebra.elemental ℝ d ≤ cornerSub :=
        NonUnitalStarSubalgebra.topologicalClosure_minimal (t := cornerSub)
          (s := NonUnitalStarAlgebra.adjoin ℝ ({d} : Set (E →L[ℂ] E)))
          (NonUnitalStarAlgebra.adjoin_le (by
            intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨hdp1, hdp2⟩)) hcl
      have heq_n : dPos = cfcₙ fPos d :=
        (cfcₙ_eq_cfc (R := ℝ) (a := d) (f := fPos) (hf0 := by simp [fPos])).symm
      have hmem : dPos ∈ cornerSub := heq_n ▸ hsub (cfcₙ_mem_elemental fPos d)
      exact hmem
    set Kpos : Submodule ℂ E := (LinearMap.range dPos.toLinearMap).topologicalClosure
    set q : E →L[ℂ] E := Kpos.starProjection
    have hqProj : IsStarProjection q :=
      ⟨Kpos.isIdempotentElem_starProjection,
       ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr Kpos.starProjection_isSymmetric⟩
    have hqM : q ∈ M := by
      rw [VonNeumannAlgebra.IsStarProjection.mem_iff hqProj]
      intro y hy ξ hξ
      have hrange : q.range = Kpos := Kpos.range_starProjection
      rw [hrange] at hξ ⊢
      have hy_comm : y * dPos = dPos * y :=
        (VonNeumannAlgebra.mem_commutant_iff.mp hy dPos hdPos_M).symm
      have hmap : Set.MapsTo y (LinearMap.range dPos.toLinearMap)
          (LinearMap.range dPos.toLinearMap) := by
        rintro _ ⟨u, rfl⟩
        exact ⟨y u, (congr_fun (congr_arg DFunLike.coe hy_comm) u).symm⟩
      exact (hmap.closure y.continuous) hξ
    have hqp : q * p = q := by
      have hp_closed : IsClosed (p.range : Set E) := by
        have heq_r : (p.range : Set E) = {u : E | p u = u} := by
          ext u; constructor
          · rintro ⟨w, rfl⟩
            exact congr_fun (congr_arg DFunLike.coe hpProj.isIdempotentElem.eq) w
          · intro hu; exact ⟨u, hu⟩
        rw [heq_r]; exact isClosed_eq p.continuous continuous_id
      have hsub : Kpos ≤ p.range := closure_minimal
        (by rintro _ ⟨u, rfl⟩; exact ⟨dPos u, congr_fun (congr_arg DFunLike.coe hdPos_p.1) u⟩)
        hp_closed
      have hpq : p * q = q := by
        ext u
        obtain ⟨w, hw⟩ := hsub (Kpos.starProjection_apply_mem u)
        change p (q u) = q u
        rw [← hw]
        exact congr_fun (congr_arg DFunLike.coe hpProj.isIdempotentElem.eq) w
      simpa [hqProj.isSelfAdjoint.star_eq, hpProj.isSelfAdjoint.star_eq] using congr_arg star hpq
    have hdPos_ne : dPos ≠ 0 := by
      intro h0
      obtain ⟨r₁, ⟨ξ₁, hξ₁p, hξ₁n, rfl⟩, hr₁⟩ := exists_lt_of_lt_csSup hS_ne
        (show mid < rMax by dsimp [mid]; linarith)
      have hd_neg : d = -dNeg := by rw [hd_decomp, h0, zero_sub]
      have hnn : (0 : E →L[ℂ] E) ≤ dNeg := cfc_nonneg (fun t _ => le_max_right (-t) 0)
      have hge0 : 0 ≤ (inner ℂ ξ₁ (dNeg ξ₁)).re :=
        ((ContinuousLinearMap.nonneg_iff_isPositive dNeg).mp hnn).re_inner_nonneg_right ξ₁
      have hval : (inner ℂ ξ₁ (d ξ₁)).re = (inner ℂ ξ₁ (s ξ₁)).re - mid := by
        rw [show d ξ₁ = s ξ₁ - (mid : ℂ) • p ξ₁ from rfl, hξ₁p, inner_sub_right,
          inner_smul_right, inner_self_eq_norm_sq_to_K, hξ₁n]
        simp
      have hval2 : (inner ℂ ξ₁ (d ξ₁)).re = -(inner ℂ ξ₁ (dNeg ξ₁)).re := by
        rw [hd_neg]; simp
      linarith
    have hq_ne_zero : q ≠ 0 := by
      intro hq0; apply hdPos_ne; ext u
      have h1 : q (dPos u) = dPos u :=
        Submodule.starProjection_eq_self_iff.mpr (subset_closure ⟨u, rfl⟩)
      rw [hq0, clm_zero_apply] at h1
      exact h1.symm
    have hdNeg_ne : dNeg ≠ 0 := by
      intro h0
      obtain ⟨r₂, ⟨ξ₂, hξ₂p, hξ₂n, rfl⟩, hr₂⟩ := exists_lt_of_csInf_lt hS_ne
        (show rMin < mid by dsimp [mid]; linarith)
      have hd_pos : d = dPos := by rw [hd_decomp, h0, sub_zero]
      have hnn : (0 : E →L[ℂ] E) ≤ dPos := cfc_nonneg (fun t _ => le_max_right t 0)
      have hge0 : 0 ≤ (inner ℂ ξ₂ (dPos ξ₂)).re :=
        ((ContinuousLinearMap.nonneg_iff_isPositive dPos).mp hnn).re_inner_nonneg_right ξ₂
      have hval : (inner ℂ ξ₂ (d ξ₂)).re = (inner ℂ ξ₂ (s ξ₂)).re - mid := by
        rw [show d ξ₂ = s ξ₂ - (mid : ℂ) • p ξ₂ from rfl, hξ₂p, inner_sub_right,
          inner_smul_right, inner_self_eq_norm_sq_to_K, hξ₂n]
        simp
      rw [hd_pos] at hval; linarith
    have hq_ne_p : q ≠ p := by
      intro hqp_eq; apply hdNeg_ne; ext u
      have horth : dNeg u ∈ Kposᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        refine closure_minimal ?_
          (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
            continuous_const) hv
        rintro _ ⟨z, rfl⟩
        change inner ℂ (dPos z) (dNeg u) = 0
        rw [← hdPos_SA.star_eq, ContinuousLinearMap.star_eq_adjoint dPos,
          ContinuousLinearMap.adjoint_inner_left, ← clm_mul_apply, hdPos_mul_dNeg,
          clm_zero_apply, inner_zero_right]
      have hq_zero : q (dNeg u) = 0 := (Kpos.starProjection_apply_eq_zero_iff).mpr horth
      have hp_fix : p (dNeg u) = dNeg u := by
        have hd_eq : dNeg = dPos - d := by rw [hd_decomp]; abel
        rw [hd_eq]; change ((p * (dPos - d)) u) = (dPos - d) u
        rw [mul_sub, hdPos_p.1, hdp1]
      rw [hqp_eq, hp_fix] at hq_zero
      exact hq_zero
    exact (hpMin q hqM hqProj hqp).elim hq_ne_zero hq_ne_p

private lemma corner_scalar_of_minimal {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (M : VonNeumannAlgebra E)
    {p : E →L[ℂ] E} (hp : IsMinimalProjection M p) {a : E →L[ℂ] E} (ha : a ∈ M) :
    ∃ z : ℂ, p * a * p = z • p := by
  have hpM := hp.1
  have hpProj := hp.2.1
  set a₁ : E →L[ℂ] E := (1 / 2 : ℂ) • (p * (a + star a) * p)
  set a₂ : E →L[ℂ] E := (-(Complex.I / 2) : ℂ) • (p * (a - star a) * p)
  have ha₁M : a₁ ∈ M :=
    M.toStarSubalgebra.smul_mem (mul_mem (mul_mem hpM (add_mem ha (star_mem ha))) hpM) _
  have ha₂M : a₂ ∈ M :=
    M.toStarSubalgebra.smul_mem (mul_mem (mul_mem hpM (sub_mem ha (star_mem ha))) hpM) _
  have ha₁SA : IsSelfAdjoint a₁ := by
    simp [IsSelfAdjoint, a₁, star_smul, mul_assoc, hpProj.isSelfAdjoint.star_eq, add_comm]
  have ha₂SA : IsSelfAdjoint a₂ := by
    rw [IsSelfAdjoint]
    have hc : star (-(Complex.I / 2) : ℂ) = Complex.I / 2 := by
      simp only [star_neg, star_div₀, Complex.star_def, Complex.conj_I, map_ofNat]; ring
    have hsub : p * (star a - a) * p = -(p * (a - star a) * p) := by
      rw [show star a - a = -(a - star a) by abel, mul_neg, neg_mul]
    simp only [a₂, star_smul, hc, star_mul, star_sub, star_star, hpProj.isSelfAdjoint.star_eq]
    rw [← mul_assoc, hsub, smul_neg, ← neg_smul]
  have ha₁p : p * a₁ * p = a₁ := by
    simp only [a₁, mul_smul_comm, smul_mul_assoc]
    congr 1
    calc p * (p * (a + star a) * p) * p
        = (p * p) * (a + star a) * (p * p) := by simp only [mul_assoc]
      _ = p * (a + star a) * p := by rw [hpProj.isIdempotentElem.eq]
  have ha₂p : p * a₂ * p = a₂ := by
    simp only [a₂, mul_smul_comm, smul_mul_assoc]
    congr 1
    calc p * (p * (a - star a) * p) * p
        = (p * p) * (a - star a) * (p * p) := by simp only [mul_assoc]
      _ = p * (a - star a) * p := by rw [hpProj.isIdempotentElem.eq]
  obtain ⟨r₁, hr₁⟩ := corner_sa_scalar_of_minimal M hp ha₁M ha₁SA ha₁p
  obtain ⟨r₂, hr₂⟩ := corner_sa_scalar_of_minimal M hp ha₂M ha₂SA ha₂p
  refine ⟨(r₁ : ℂ) + Complex.I * (r₂ : ℂ), ?_⟩
  have hsum : p * a * p = a₁ + Complex.I • a₂ := by
    simp only [a₁, a₂, smul_smul]
    have hc : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
      calc Complex.I * -(Complex.I / 2) = -(Complex.I ^ 2) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_sq]; norm_num
    rw [hc, ← smul_add]
    have hmid : p * (a + star a) * p + p * (a - star a) * p = (2 : ℂ) • (p * a * p) := by
      rw [← add_mul, ← mul_add, show (a + star a) + (a - star a) = (2 : ℂ) • a by
        rw [two_smul]; abel, mul_smul_comm, smul_mul_assoc]
    rw [hmid, smul_smul]; norm_num
  rw [hsum, hr₁, hr₂, smul_smul, add_smul]

/-! ### 1. The ICC group `G` of finitely supported permutations of `ℕ` -/

private def finPermSubgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | {k : ℕ | σ k ≠ k}.Finite}
  one_mem' := by simp
  mul_mem' {σ τ} hσ hτ := (hσ.union hτ).subset fun k hk => by
    by_contra h
    rw [Set.mem_union, not_or] at h
    have h1 : σ k = k := Classical.not_not.mp h.1
    have h2 : τ k = k := Classical.not_not.mp h.2
    exact hk (by simp [Equiv.Perm.mul_apply, h1, h2])
  inv_mem' {σ} hσ := hσ.subset fun k (hk : σ⁻¹ k ≠ k) (hfix : σ k = k) =>
    hk (Equiv.Perm.inv_eq_iff_eq.mpr hfix.symm)

private abbrev G := ↥finPermSubgroup

private def gSwap (i j : ℕ) : G :=
  ⟨Equiv.swap i j, (({i, j} : Finset ℕ).finite_toSet).subset fun k hk => by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra h
    push Not at h
    exact hk (Equiv.swap_apply_of_ne_of_ne h.1 h.2)⟩

private lemma gSwap_self_mul (i j : ℕ) : gSwap i j * gSwap i j = 1 :=
  Subtype.ext (Equiv.swap_mul_self i j)

private lemma gSwap_comm {a b c d : ℕ} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    gSwap a b * gSwap c d = gSwap c d * gSwap a b := by
  apply Subtype.ext; ext x
  simp only [Subgroup.coe_mul, gSwap, Equiv.Perm.mul_apply]
  by_cases hxa : x = a
  · subst hxa; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbc hbd,
      Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_left]
  · by_cases hxb : x = b
    · subst hxb; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac had,
        Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_right]
    · by_cases hxc : x = c
      · subst hxc; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm had) (Ne.symm hbd),
          Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_left]
      · by_cases hxd : x = d
        · subst hxd; rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (Ne.symm hac) (Ne.symm hbc),
            Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_right]
        · simp [Equiv.swap_apply_of_ne_of_ne, hxa, hxb, hxc, hxd]

/-- `G` has infinite conjugacy classes: every `g ≠ 1` has an infinite sequence of distinct
conjugates `h n * g * (h n)⁻¹`. -/
private lemma icc_seq {g : G} (hg : g ≠ 1) :
    ∃ h : ℕ → G, Function.Injective (fun n => h n * g * (h n)⁻¹) := by
  have hne : ∃ k : ℕ, g.1 k ≠ k := by
    by_contra hall; push Not at hall
    exact hg (Subtype.ext (Equiv.ext hall))
  obtain ⟨k, hk⟩ := hne
  set B : ℕ := k + g.1 k + 1
  refine ⟨fun n => gSwap (g.1 k) (B + n), fun n₁ n₂ heq => ?_⟩
  have eval_at : ∀ n : ℕ, ((gSwap (g.1 k) (B + n) * g * (gSwap (g.1 k) (B + n))⁻¹).1) k = B + n := by
    intro n
    have hinv : (gSwap (g.1 k) (B + n))⁻¹ = gSwap (g.1 k) (B + n) :=
      inv_eq_of_mul_eq_one_right (gSwap_self_mul _ _)
    rw [hinv]
    simp only [Subgroup.coe_mul, gSwap, Equiv.Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hk.symm (by omega), Equiv.swap_apply_left]
  have h1 := congr_arg (fun u : G => u.1 k) heq
  rw [eval_at n₁, eval_at n₂] at h1
  omega

/-- Elementary abelian 2-subgroups of `G` supported on `[B, B + 2m)`. -/
private def abelProd (m B : ℕ) (v : Fin m → Bool) : G :=
  (List.finRange m).foldr
    (fun j acc => (if v j then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) 1

private lemma abelProd_mul (m B : ℕ) (v w : Fin m → Bool) :
    abelProd m B v * abelProd m B w = abelProd m B (fun j => xor (v j) (w j)) := by
  have factor_comm : ∀ (i j : Fin m) (b₁ b₂ : Bool), i ≠ j →
      (if b₁ then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1) *
      (if b₂ then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) =
      (if b₂ then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) *
      (if b₁ then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1) := by
    intro i j b₁ b₂ hij
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    cases b₁ <;> cases b₂
    · simp
    · simp
    · simp
    · simpa using gSwap_comm (by omega) (by omega) (by omega) (by omega)
  have factor_same : ∀ (i : Fin m) (b₁ b₂ : Bool),
      (if b₁ then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1) *
      (if b₂ then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1) =
      (if xor b₁ b₂ then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1) := by
    intro i b₁ b₂
    cases b₁ <;> cases b₂ <;> simp [gSwap_self_mul]
  have aux : ∀ (L : List (Fin m)), L.Nodup →
      L.foldr (fun j acc => (if v j then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) 1 *
      L.foldr (fun j acc => (if w j then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) 1 =
      L.foldr (fun j acc =>
        (if xor (v j) (w j) then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) 1 := by
    intro L hnd
    induction L with
    | nil => simp
    | cons i t ih =>
      obtain ⟨hnot, hndt⟩ := List.nodup_cons.mp hnd
      have hcomm_t : ∀ (s : List (Fin m)), i ∉ s →
          s.foldr (fun j acc => (if v j then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) 1 *
            (if w i then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1) =
          (if w i then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1) *
            s.foldr (fun j acc => (if v j then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) 1 := by
        intro s hs
        induction s with
        | nil => simp
        | cons j r ihr =>
          have hji : j ≠ i := fun h => hs (h ▸ List.mem_cons_self)
          have hnot' : i ∉ r := fun h => hs (List.mem_cons_of_mem j h)
          simp only [List.foldr_cons, mul_assoc, ihr hnot']
          rw [← mul_assoc, factor_comm j i (v j) (w i) hji, mul_assoc]
      set fv : G := if v i then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1
      set fw : G := if w i then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1
      set tv : G := t.foldr
        (fun j acc => (if v j then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) 1
      set tw : G := t.foldr
        (fun j acc => (if w j then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) 1
      change (fv * tv) * (fw * tw) =
        (if xor (v i) (w i) then gSwap (B + 2 * i.1) (B + 2 * i.1 + 1) else 1) * _
      rw [← ih hndt]
      calc (fv * tv) * (fw * tw) = fv * ((tv * fw) * tw) := by simp only [mul_assoc]
        _ = fv * ((fw * tv) * tw) := by rw [hcomm_t t hnot]
        _ = (fv * fw) * (tv * tw) := by simp only [mul_assoc]
        _ = _ := by rw [factor_same i (v i) (w i)]
  exact aux (List.finRange m) (List.nodup_finRange m)

private lemma abelProd_zero (m B : ℕ) : abelProd m B (fun _ => false) = 1 := by
  unfold abelProd
  induction (List.finRange m) with
  | nil => rfl
  | cons j t ih => rw [List.foldr_cons, if_neg Bool.false_ne_true, one_mul, ih]

private lemma abelProd_self_inv (m B : ℕ) (v : Fin m → Bool) :
    (abelProd m B v)⁻¹ = abelProd m B v := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [abelProd_mul]
  have : (fun j => xor (v j) (v j)) = fun _ => false := funext fun j => Bool.xor_self (v j)
  rw [this, abelProd_zero]

private lemma abelProd_apply_slot (m B : ℕ) (v : Fin m → Bool) (k : Fin m) :
    (abelProd m B v).1 (B + 2 * k.1) = if v k then B + 2 * k.1 + 1 else B + 2 * k.1 := by
  have aux : ∀ (L : List (Fin m)), L.Nodup →
      (L.foldr (fun j acc =>
        (if v j then gSwap (B + 2 * j.1) (B + 2 * j.1 + 1) else 1) * acc) (1 : G)).1
        (B + 2 * k.1) =
      if k ∈ L ∧ v k = true then B + 2 * k.1 + 1 else B + 2 * k.1 := by
    intro L hnd
    induction L with
    | nil => simp
    | cons j t ih =>
      obtain ⟨hnot, hndt⟩ := List.nodup_cons.mp hnd
      simp only [List.foldr_cons, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih hndt, List.mem_cons]
      by_cases hkj : k = j
      · subst hkj
        simp only [true_or, true_and, hnot, false_and, ↓reduceIte]
        cases v k <;> simp [gSwap]
      · have hne : k.1 ≠ j.1 := Fin.val_ne_of_ne hkj
        simp only [hkj, false_or]
        cases hvj : v j
        · simp
        · simp only [↓reduceIte, gSwap]
          by_cases hkt : k ∈ t ∧ v k = true
          · rw [if_pos hkt]
            exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
          · rw [if_neg hkt]
            exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simpa [abelProd, List.mem_finRange] using aux (List.finRange m) (List.nodup_finRange m)

private lemma abelProd_ne_one {m B : ℕ} {v : Fin m → Bool} (hv : v ≠ fun _ => false) :
    ∃ k : Fin m, (abelProd m B v).1 (B + 2 * k.1) ≠ B + 2 * k.1 := by
  have hex : ∃ k : Fin m, v k = true := by
    by_contra hall; push Not at hall
    exact hv (funext fun k => Bool.eq_false_iff.mpr (hall k))
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, by rw [abelProd_apply_slot, hk]; simp⟩

/-! ### 2. The Hilbert space `H = ℓ²(G)`, regular representations, and `M = L(G)` -/

private abbrev H := lp (fun _ : G => ℂ) 2

private instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
private instance : DecidableEq G := Classical.decEq G

private lemma lp_mem_iff_summable (f : G → ℂ) :
    Memℓp f 2 ↔ Summable (fun x : G => ‖f x‖ ^ (2 : ℝ)) := by
  simpa using (memℓp_gen_iff (f := f) (p := (2 : ℝ≥0∞)) (by norm_num))

private lemma lp_summable_rpow (ξ : H) : Summable (fun x : G => ‖ξ x‖ ^ (2 : ℝ)) :=
  (lp_mem_iff_summable ξ).mp (lp.memℓp ξ)

private lemma lp_summable_sq (ξ : H) : Summable (fun x : G => ‖ξ x‖ ^ 2) := by
  refine (lp_summable_rpow ξ).congr fun x => ?_
  exact Real.rpow_natCast ‖ξ x‖ 2

private def delta (g : G) : H := lp.single 2 g (1 : ℂ)

private lemma inner_delta_left (g : G) (ξ : H) : inner ℂ (delta g) ξ = ξ g := by
  rw [lp.inner_eq_tsum, tsum_eq_single g]
  · simp [delta]
  · intro x hx; simp [delta, lp.single_apply, hx]

private lemma inner_delta_right (ξ : H) (g : G) : inner ℂ ξ (delta g) = conj (ξ g) := by
  rw [← inner_conj_symm, inner_delta_left]

private lemma norm_delta (g : G) : ‖delta g‖ = 1 := by
  simp [delta, lp.norm_single]

private lemma ext_by_delta {ξ η : H} (h : ∀ g : G, inner ℂ (delta g) ξ = inner ℂ (delta g) η) :
    ξ = η :=
  lp.ext (funext fun g => by simpa only [inner_delta_left] using h g)

private lemma op_ext_delta {a b : H →L[ℂ] H}
    (h : ∀ u w : G, inner ℂ (delta u) (a (delta w)) = inner ℂ (delta u) (b (delta w))) :
    a = b := by
  have hspan : ∀ ξ ∈ Submodule.span ℂ (Set.range delta), a ξ = b ξ := by
    intro ξ hξ
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by simp [hu, hv])
      (fun z u _ hu => by simp [hu]) hξ
    rintro _ ⟨w, rfl⟩
    exact ext_by_delta fun u => h u w
  have hdense : Dense (Submodule.span ℂ (Set.range delta) : Set H) := by
    intro ξ
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hsum : HasSum (fun g : G => lp.single 2 g (ξ g)) ξ := lp.hasSum_single (by norm_num) ξ
    obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
      ((tendsto_nhds.mp hsum) (Metric.ball ξ ε) Metric.isOpen_ball (Metric.mem_ball_self hε))
    refine ⟨∑ g ∈ F, ξ g • delta g,
      Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩), ?_⟩
    have heq : ∑ g ∈ F, ξ g • delta g = ∑ g ∈ F, lp.single 2 g (ξ g) :=
      Finset.sum_congr rfl fun g _ => lp.ext (funext fun x => by
        by_cases hx : x = g
        · subst hx; simp [delta, lp.single_apply]
        · simp [delta, lp.single_apply, hx])
    have hball : dist (∑ g ∈ F, lp.single 2 g (ξ g)) ξ < ε := Metric.mem_ball.mp (hF F le_rfl)
    rw [← heq] at hball
    exact Metric.mem_ball.mpr (by rwa [dist_comm])
  refine ContinuousLinearMap.ext fun ξ => ?_
  have hclosed : IsClosed {u : H | a u = b u} := isClosed_eq a.continuous b.continuous
  exact hclosed.closure_subset_iff.mpr hspan (hdense ξ)

/-- Permutation isometry on `H = ℓ²(G)` induced by a bijection `e : G ≃ G`. -/
private def permOp (e : G ≃ G) : H →L[ℂ] H :=
  (LinearIsometry.toContinuousLinearMap
    { toFun := fun ξ => ⟨fun x => ξ (e.symm x), by
        change Memℓp (fun x : G => ξ (e.symm x)) 2
        rw [lp_mem_iff_summable]
        exact e.symm.summable_iff.mpr (lp_summable_rpow ξ)⟩
      map_add' := fun _ _ => lp.ext rfl
      map_smul' := fun _ _ => lp.ext rfl
      norm_map' := fun ξ => by
        rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
        congr 1
        exact e.symm.tsum_eq (fun x => ‖ξ x‖ ^ (2 : ℝ)) })

private lemma permOp_apply (e : G ≃ G) (ξ : H) (x : G) : (permOp e ξ) x = ξ (e.symm x) := rfl

private lemma permOp_delta (e : G ≃ G) (g : G) : permOp e (delta g) = delta (e g) := by
  refine lp.ext (funext fun x => ?_)
  by_cases h : x = e g
  · subst h; simp [permOp_apply, delta, lp.single_apply]
  · have h' : e.symm x ≠ g := fun he => h (by rw [← he, Equiv.apply_symm_apply])
    simp [permOp_apply, delta, lp.single_apply, h, h']

private lemma star_permOp (e : G ≃ G) : star (permOp e) = permOp e.symm := by
  refine ContinuousLinearMap.ext fun ξ => ext_by_delta fun x => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    permOp_delta, inner_delta_left, inner_delta_left, permOp_apply, Equiv.symm_symm]

/-- Left and right regular unitary representations of `G` on `H = ℓ²(G)`. -/
private def leftReg (g : G) : H →L[ℂ] H := permOp (Equiv.mulLeft g)
private def rightReg (g : G) : H →L[ℂ] H := permOp (Equiv.mulRight g⁻¹)

private lemma leftReg_apply (g : G) (ξ : H) (x : G) : (leftReg g ξ) x = ξ (g⁻¹ * x) := rfl
private lemma rightReg_apply (g : G) (ξ : H) (x : G) : (rightReg g ξ) x = ξ (x * g) := by
  simp [rightReg, permOp_apply]

private lemma leftReg_delta (g h : G) : leftReg g (delta h) = delta (g * h) :=
  permOp_delta (Equiv.mulLeft g) h

private lemma rightReg_delta (g h : G) : rightReg g (delta h) = delta (h * g⁻¹) :=
  permOp_delta (Equiv.mulRight g⁻¹) h

private lemma leftReg_one : leftReg 1 = 1 := by
  ext ξ : 1; exact lp.ext (funext fun x => by simp [leftReg_apply])

private lemma leftReg_mul (g h : G) : leftReg (g * h) = leftReg g * leftReg h := by
  ext ξ : 1; exact lp.ext (funext fun x => by simp [leftReg_apply, mul_assoc])

private lemma rightReg_mul (g h : G) : rightReg (g * h) = rightReg g * rightReg h := by
  ext ξ : 1; exact lp.ext (funext fun x => by simp [rightReg_apply, mul_assoc])

private lemma star_leftReg (g : G) : star (leftReg g) = leftReg g⁻¹ := by
  rw [leftReg, star_permOp]; rfl

private lemma star_rightReg (g : G) : star (rightReg g) = rightReg g⁻¹ := by
  rw [rightReg, star_permOp]; ext ξ : 1
  exact lp.ext (funext fun x => by simp [rightReg, permOp_apply])

private lemma leftReg_comm_rightReg (g h : G) : leftReg g * rightReg h = rightReg h * leftReg g := by
  ext ξ : 1; exact lp.ext (funext fun x => by simp [leftReg_apply, rightReg_apply, mul_assoc])

/-- Modular conjugation `J : H ≃ₗᵢ⋆[ℂ] H`, `(J ξ)(x) = conj (ξ x⁻¹)`. -/
private def modJFun (ξ : H) : H :=
  ⟨fun x => conj (ξ x⁻¹), by
    change Memℓp (fun x : G => conj (ξ x⁻¹)) 2
    rw [lp_mem_iff_summable]
    have heq : (fun x : G => ‖conj (ξ x⁻¹)‖ ^ (2 : ℝ)) = fun x : G => ‖ξ x⁻¹‖ ^ (2 : ℝ) := by
      ext x; simp
    rw [heq]
    exact (Equiv.inv G).summable_iff.mpr (lp_summable_rpow ξ)⟩

private lemma modJFun_apply (ξ : H) (x : G) : (modJFun ξ) x = conj (ξ x⁻¹) := rfl

private lemma modJFun_invol (ξ : H) : modJFun (modJFun ξ) = ξ :=
  lp.ext (funext fun x => by simp [modJFun_apply])

private def modJ : H ≃ₗᵢ⋆[ℂ] H where
  toFun := modJFun
  invFun := modJFun
  left_inv := modJFun_invol
  right_inv := modJFun_invol
  map_add' _ _ := lp.ext (funext fun x => by simp [modJFun_apply])
  map_smul' _ _ := lp.ext (funext fun x => by simp [modJFun_apply])
  norm_map' ξ := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1
    change (∑' x : G, ‖(modJFun ξ) x‖ ^ (2 : ℝ)) = ∑' x : G, ‖ξ x‖ ^ (2 : ℝ)
    simp_rw [modJFun_apply, RCLike.norm_conj]
    exact (Equiv.inv G).tsum_eq (fun x => ‖ξ x‖ ^ (2 : ℝ))

private lemma modJ_apply (ξ : H) (x : G) : (modJ ξ) x = conj (ξ x⁻¹) := rfl
private lemma modJ_invol (ξ : H) : modJ (modJ ξ) = ξ := modJFun_invol ξ

private lemma inner_modJ (ξ η : H) : inner ℂ (modJ ξ) (modJ η) = inner ℂ η ξ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  have heq : (fun x : G => inner ℂ ((modJ ξ) x) ((modJ η) x)) =
      fun x : G => inner ℂ (η x⁻¹) (ξ x⁻¹) := by
    ext x; simp [modJ_apply, mul_comm]
  rw [heq]
  exact (Equiv.inv G).tsum_eq (fun x => inner ℂ (η x) (ξ x))

private lemma modJ_delta (g : G) : modJ (delta g) = delta g⁻¹ := by
  refine lp.ext (funext fun x => ?_)
  by_cases h : x = g⁻¹
  · subst h; simp [modJ_apply, delta, lp.single_apply]
  · have h' : x⁻¹ ≠ g := fun he => h (inv_eq_iff_eq_inv.mp he)
    simp [modJ_apply, delta, lp.single_apply, h, h']

/-- Operator conjugation `conjJ a = J ∘ a ∘ J : H →L[ℂ] H`. -/
private def conjJ (a : H →L[ℂ] H) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun ξ => modJ (a (modJ ξ))
      map_add' := fun u v => by simp
      map_smul' := fun z u => by simp [LinearIsometryEquiv.map_smulₛₗ] }
    ‖a‖
    (fun ξ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearIsometryEquiv.norm_map]
      simpa only [LinearIsometryEquiv.norm_map] using a.le_opNorm (modJ ξ))

private lemma conjJ_apply (a : H →L[ℂ] H) (ξ : H) : conjJ a ξ = modJ (a (modJ ξ)) := rfl

private lemma conjJ_invol (a : H →L[ℂ] H) : conjJ (conjJ a) = a := by
  ext ξ; simp [conjJ_apply, modJ_invol]

private lemma conjJ_mul (a b : H →L[ℂ] H) : conjJ (a * b) = conjJ a * conjJ b := by
  ext ξ; simp [conjJ_apply, modJ_invol]

private lemma conjJ_one : conjJ (1 : H →L[ℂ] H) = 1 := by
  ext ξ; simp [conjJ_apply, modJ_invol]

private lemma conjJ_smul (z : ℂ) (a : H →L[ℂ] H) : conjJ (z • a) = conj z • conjJ a := by
  ext ξ; simp [conjJ_apply, LinearIsometryEquiv.map_smulₛₗ]

private lemma conjJ_star (a : H →L[ℂ] H) : conjJ (star a) = star (conjJ a) := by
  refine ContinuousLinearMap.ext fun ξ => ext_by_delta fun x => ?_
  rw [conjJ_apply, ContinuousLinearMap.star_eq_adjoint (conjJ a),
    ContinuousLinearMap.adjoint_inner_right, conjJ_apply]
  calc inner ℂ (delta x) (modJ ((star a) (modJ ξ)))
      = inner ℂ ((star a) (modJ ξ)) (modJ (delta x)) := by
          conv_lhs => rw [← modJ_invol (delta x), inner_modJ]
    _ = inner ℂ (modJ ξ) (a (modJ (delta x))) := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ (modJ (a (modJ (delta x)))) ξ := by
          conv_rhs => rw [← modJ_invol ξ, inner_modJ]

private lemma conjJ_leftReg (g : G) : conjJ (leftReg g) = rightReg g := by
  ext ξ : 1; exact lp.ext (funext fun x => by simp [conjJ_apply, modJ_apply, leftReg_apply, rightReg_apply])

private lemma conjJ_rightReg (g : G) : conjJ (rightReg g) = leftReg g := by
  rw [← conjJ_leftReg, conjJ_invol]

/-- The group von Neumann algebra `M = L(G) = R(G)'` on `H = ℓ²(G)`. -/
private def groupVN : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Set.range rightReg)
  centralizer_centralizer' := by
    simp [Set.centralizer_centralizer_centralizer]

private lemma mem_groupVN_iff {a : H →L[ℂ] H} :
    a ∈ groupVN ↔ ∀ g : G, a * rightReg g = rightReg g * a := by
  change a ∈ (StarSubalgebra.centralizer ℂ (Set.range rightReg) : Set (H →L[ℂ] H)) ↔ _
  rw [StarSubalgebra.coe_centralizer, Set.mem_centralizer_iff]
  constructor
  · intro h g; exact (h (rightReg g) (Or.inl ⟨g, rfl⟩)).symm
  · rintro h y (⟨g, rfl⟩ | hy)
    · exact (h g).symm
    · obtain ⟨g, hg⟩ : ∃ g : G, rightReg g = star y := hy
      have hy' : y = rightReg g⁻¹ := by rw [← star_star y, ← hg, star_rightReg]
      rw [hy']; exact (h g⁻¹).symm

private lemma leftReg_mem (g : G) : leftReg g ∈ groupVN :=
  mem_groupVN_iff.mpr fun h => leftReg_comm_rightReg g h

private lemma rightReg_mem_commutant (g : G) : rightReg g ∈ groupVN.commutant := by
  rw [VonNeumannAlgebra.mem_commutant_iff]
  intro a ha
  exact mem_groupVN_iff.mp ha g

private lemma apply_delta_eq {a : H →L[ℂ] H} (ha : a ∈ groupVN) (g : G) :
    a (delta g) = rightReg g⁻¹ (a (delta 1)) := by
  have hg : delta g = rightReg g⁻¹ (delta 1) := by simp [rightReg_delta]
  rw [hg]
  exact congr_fun (congr_arg DFunLike.coe (mem_groupVN_iff.mp ha g⁻¹)) (delta 1)

private lemma star_apply_delta_one {a : H →L[ℂ] H} (ha : a ∈ groupVN) :
    star a (delta 1) = modJ (a (delta 1)) := by
  refine ext_by_delta fun x => ?_
  have hdx : delta x⁻¹ = rightReg x (delta 1) := by rw [rightReg_delta, one_mul]
  have hst : rightReg x = star (rightReg x⁻¹) := by rw [star_rightReg, inv_inv]
  calc inner ℂ (delta x) (star a (delta 1))
      = inner ℂ (a (delta x)) (delta 1) := by
          rw [ContinuousLinearMap.star_eq_adjoint a, ContinuousLinearMap.adjoint_inner_right]
    _ = inner ℂ (a (delta 1)) (delta x⁻¹) := by
          rw [apply_delta_eq ha x, hdx, hst,
            ContinuousLinearMap.star_eq_adjoint (rightReg x⁻¹),
            ContinuousLinearMap.adjoint_inner_right]
    _ = conj ((a (delta 1)) x⁻¹) := inner_delta_right _ _
    _ = inner ℂ (delta x) (modJ (a (delta 1))) := by rw [inner_delta_left, modJ_apply]

/-- Exact Tomita commutation theorem for `L(G)`: `M' = J M J`. -/
private lemma groupVN_comm_conjJ {a b : H →L[ℂ] H} (ha : a ∈ groupVN) (hb : b ∈ groupVN) :
    a * conjJ b = conjJ b * a := by
  refine op_ext_delta fun u w => ?_
  have hst_a : star a ∈ groupVN := star_mem ha
  have hst_b : star b ∈ groupVN := star_mem hb
  have hlhs : inner ℂ (delta u) ((a * conjJ b) (delta w)) =
      ∑' x : G, conj ((b (delta 1)) (x * w)) * (a (delta 1)) (u * x) := by
    change inner ℂ (delta u) (a (conjJ b (delta w))) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      apply_delta_eq hst_a u, star_apply_delta_one ha, conjJ_apply, modJ_delta,
      apply_delta_eq hb w⁻¹, inv_inv]
    conv_lhs => rw [← modJ_invol (rightReg u⁻¹ (modJ (a (delta 1)))), inner_modJ]
    have hmod : modJ (rightReg u⁻¹ (modJ (a (delta 1)))) = leftReg u⁻¹ (a (delta 1)) := by
      rw [← conjJ_apply, conjJ_rightReg]
    rw [hmod, lp.inner_eq_tsum]
    refine tsum_congr fun x => ?_
    simp [rightReg_apply, leftReg_apply, mul_comm]
  have hrhs : inner ℂ (delta u) ((conjJ b * a) (delta w)) =
      ∑' y : G, conj ((b (delta 1)) (u⁻¹ * y)) * (a (delta 1)) (y * w⁻¹) := by
    change inner ℂ (delta u) (conjJ b (a (delta w))) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      ← conjJ_star, apply_delta_eq ha w, conjJ_apply, modJ_delta,
      apply_delta_eq hst_b u⁻¹, inv_inv, star_apply_delta_one hb]
    have hmod : modJ (rightReg u (modJ (b (delta 1)))) = leftReg u (b (delta 1)) := by
      rw [← conjJ_apply, conjJ_rightReg]
    rw [hmod, lp.inner_eq_tsum]
    refine tsum_congr fun y => ?_
    simp [leftReg_apply, rightReg_apply, mul_comm]
  rw [hlhs, hrhs]
  let e : G ≃ G := (Equiv.mulLeft u).trans (Equiv.mulRight w)
  symm; rw [← e.tsum_eq]
  refine tsum_congr fun x => ?_
  have h1 : u⁻¹ * e x = x * w := by simp [e, mul_assoc]
  have h2 : e x * w⁻¹ = u * x := by simp [e, mul_assoc]
  rw [h1, h2]

private lemma mem_commutant_groupVN_iff {a : H →L[ℂ] H} :
    a ∈ groupVN.commutant ↔ ∃ b ∈ groupVN, a = conjJ b := by
  constructor
  · intro ha
    refine ⟨conjJ a, mem_groupVN_iff.mpr fun g => ?_, (conjJ_invol a).symm⟩
    have hcomm := (VonNeumannAlgebra.mem_commutant_iff.mp ha) (leftReg g) (leftReg_mem g)
    have h1 := congr_arg conjJ hcomm
    simpa only [conjJ_mul, conjJ_leftReg, eq_comm] using h1
  · rintro ⟨b, hb, rfl⟩
    exact VonNeumannAlgebra.mem_commutant_iff.mpr fun c hc => groupVN_comm_conjJ hc hb

private lemma conjJ_apply_delta_one {a : H →L[ℂ] H} (ha : a ∈ groupVN) :
    conjJ a (delta 1) = star a (delta 1) := by
  rw [conjJ_apply, modJ_delta, inv_one, star_apply_delta_one ha]

private lemma separating_delta_one {a : H →L[ℂ] H} (ha : a ∈ groupVN) (h0 : a (delta 1) = 0) :
    a = 0 := by
  refine op_ext_delta fun u w => ?_
  rw [apply_delta_eq ha w, h0, map_zero, clm_zero_apply]

/-! ### 3. `groupVN` with `τ(a) = ⟪δ₁, a δ₁⟫` is a type `II₁` factor -/

private def tau (a : groupVN) : ℂ := inner ℂ (delta 1) ((a : H →L[ℂ] H) (delta 1))

private lemma tau_tracial (a b : H →L[ℂ] H) (ha : a ∈ groupVN) (hb : b ∈ groupVN) :
    inner ℂ (delta 1) ((a * b) (delta 1)) = inner ℂ (delta 1) ((b * a) (delta 1)) := by
  calc inner ℂ (delta 1) (a (b (delta 1)))
      = inner ℂ (star a (delta 1)) (b (delta 1)) := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ (modJ (a (delta 1))) (modJ (star b (delta 1))) := by
          rw [star_apply_delta_one ha, star_apply_delta_one hb, modJ_invol]
    _ = inner ℂ (star b (delta 1)) (a (delta 1)) := inner_modJ _ _
    _ = inner ℂ (delta 1) (b (a (delta 1))) := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private lemma groupVN_isFactor : IsFactor groupVN := by
  intro c hc hc'
  set ξ : H := c (delta 1)
  have hconj_inv : ∀ g h : G, ξ (h * g * h⁻¹) = ξ g := by
    intro g h
    have h1 : c (leftReg h (delta g⁻¹)) = leftReg h (c (delta g⁻¹)) :=
      congr_fun (congr_arg DFunLike.coe
        ((VonNeumannAlgebra.mem_commutant_iff.mp hc') (leftReg h) (leftReg_mem h)).symm) (delta g⁻¹)
    rw [leftReg_delta, apply_delta_eq hc (h * g⁻¹), apply_delta_eq hc g⁻¹] at h1
    have h2 := congr_arg (fun u : H => u h) h1
    simpa [ξ, rightReg_apply, leftReg_apply, mul_assoc] using h2
  have hzero_off : ∀ g : G, g ≠ 1 → ξ g = 0 := by
    intro g hg
    by_contra hne
    obtain ⟨h, hinj⟩ := icc_seq hg
    have hsum : Summable (fun x : G => ‖ξ x‖ ^ (2 : ℝ)) := lp_summable_rpow ξ
    have hcomp : Summable (fun n : ℕ => ‖ξ (h n * g * (h n)⁻¹)‖ ^ (2 : ℝ)) :=
      hsum.comp_injective hinj
    have hconst : (fun n : ℕ => ‖ξ (h n * g * (h n)⁻¹)‖ ^ (2 : ℝ)) = fun _ : ℕ => ‖ξ g‖ ^ (2 : ℝ) :=
      funext fun n => by rw [hconj_inv g (h n)]
    rw [hconst] at hcomp
    have h0 := hcomp.tendsto_atTop_zero
    have hpos : (0 : ℝ) < ‖ξ g‖ ^ (2 : ℝ) := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) 2
    exact hpos.ne' (tendsto_nhds_unique tendsto_const_nhds h0)
  refine ⟨ξ 1, ?_⟩
  have hdiff_mem : c - ξ 1 • (1 : H →L[ℂ] H) ∈ groupVN :=
    sub_mem hc (groupVN.toStarSubalgebra.smul_mem groupVN.one_mem' (ξ 1))
  refine sub_eq_zero.mp (separating_delta_one hdiff_mem ?_)
  refine lp.ext (funext fun g => ?_)
  rw [clm_sub_apply, clm_smul_apply, clm_one_apply]
  change ξ g - ξ 1 * (delta 1) g = 0
  by_cases hg : g = 1
  · subst hg; simp [delta]
  · simp [hzero_off g hg, delta, lp.single_apply, hg]

private lemma groupVN_no_minimal_proj : ¬ ∃ p : H →L[ℂ] H, IsMinimalProjection groupVN p := by
  rintro ⟨p, hp⟩
  have hp_corner_scalar : ∀ a ∈ groupVN, ∃ z : ℂ, p * a * p = z • p :=
    fun a ha => corner_scalar_of_minimal groupVN hp ha
  obtain ⟨hpM, hpProj, hpNe, hpMin⟩ := hp
  set ξ : H := p (delta 1)
  have hξ_ne : ξ ≠ 0 := fun h0 => hpNe (separating_delta_one hpM h0)
  set tp : ℝ := ‖ξ‖ ^ 2
  have htp_pos : 0 < tp := sq_pos_of_pos (norm_pos_iff.mpr hξ_ne)
  have htau_p : inner ℂ (delta 1) (p (delta 1)) = (tp : ℂ) := by
    conv_lhs => rw [← hpProj.isIdempotentElem.eq, clm_mul_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      hpProj.isSelfAdjoint.star_eq, inner_self_eq_norm_sq_to_K]
    simp [tp, ξ]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < tp :=
    exists_pow_lt_of_lt_one htp_pos (by norm_num)
  set ε : ℝ := tp / (2 : ℝ) ^ (m + 1)
  have hε_pos : 0 < ε := by positivity
  have hfin_large : {g : G | ε ≤ ‖ξ g‖}.Finite := by
    have hfin' : {g : G | ¬ ‖ξ g‖ ^ 2 < ε ^ 2}.Finite :=
      (lp_summable_sq ξ).tendsto_cofinite_zero.eventually (gt_mem_nhds (sq_pos_of_pos hε_pos))
    exact hfin'.subset fun g (hg : ε ≤ ‖ξ g‖) (hlt : ‖ξ g‖ ^ 2 < ε ^ 2) => by nlinarith
  -- Pick `B` above every moved point of every `g ∈ {g | ε ≤ ‖ξ g‖}`.
  have hfin_supp : (⋃ g ∈ hfin_large.toFinset, {k : ℕ | g.1 k ≠ k}).Finite :=
    hfin_large.toFinset.finite_toSet.biUnion fun g _ => g.2
  set B : ℕ := hfin_supp.toFinset.sup id + 1
  have hsmall : ∀ v : Fin m → Bool, v ≠ (fun _ => false) → ‖ξ (abelProd m B v)‖ < ε := by
    intro v hv
    by_contra hge; push Not at hge
    obtain ⟨k, hk⟩ := abelProd_ne_one (B := B) hv
    have hmem : B + 2 * k.1 ∈ hfin_supp.toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_iUnion₂]
      exact ⟨abelProd m B v, hfin_large.mem_toFinset.mpr hge, hk⟩
    have hle : B + 2 * k.1 ≤ hfin_supp.toFinset.sup id := Finset.le_sup (f := id) hmem
    omega
  -- Define the projection `E := 2⁻ᵐ ∑_{v : Fin m → Bool} leftReg (abelProd m B v) ∈ groupVN`.
  set invN : ℂ := (((1 / 2 : ℝ) ^ m : ℝ) : ℂ)
  set E : H →L[ℂ] H := invN • ∑ v : Fin m → Bool, leftReg (abelProd m B v)
  have hEM : E ∈ groupVN :=
    groupVN.toStarSubalgebra.smul_mem
      (sum_mem fun v _ => leftReg_mem (abelProd m B v)) invN
  have hcard : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by simp
  have hE_idem : E * E = E := by
    simp only [E, smul_mul_smul, Finset.sum_mul, Finset.mul_sum, ← leftReg_mul, abelProd_mul]
    have hreindex : ∀ v : Fin m → Bool,
        ∑ w : Fin m → Bool, leftReg (abelProd m B (fun j => xor (v j) (w j))) =
        ∑ u : Fin m → Bool, leftReg (abelProd m B u) := fun v =>
      Fintype.sum_equiv
        { toFun := fun w j => xor (v j) (w j)
          invFun := fun u j => xor (v j) (u j)
          left_inv := fun w => funext fun j => by
            rcases Bool.eq_false_or_eq_true (v j) with h1 | h1 <;>
              rcases Bool.eq_false_or_eq_true (w j) with h2 | h2 <;> simp [h1, h2]
          right_inv := fun u => funext fun j => by
            rcases Bool.eq_false_or_eq_true (v j) with h1 | h1 <;>
              rcases Bool.eq_false_or_eq_true (u j) with h2 | h2 <;> simp [h1, h2] }
        _ _ (fun _ => rfl)
    set Ssum : H →L[ℂ] H := ∑ u : Fin m → Bool, leftReg (abelProd m B u)
    have hss : ∑ v : Fin m → Bool,
        ∑ w : Fin m → Bool, leftReg (abelProd m B (fun j => xor (v j) (w j))) =
        ((Fintype.card (Fin m → Bool) : ℕ) : ℂ) • Ssum := by
      simp_rw [hreindex]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    change (invN * invN) • _ = invN • Ssum
    rw [Finset.sum_comm, hss, smul_smul]
    have hcoeff : invN * invN * ((Fintype.card (Fin m → Bool) : ℕ) : ℂ) = invN := by
      have hr : ((1 / 2 : ℝ) ^ m) * ((1 / 2 : ℝ) ^ m) * (Fintype.card (Fin m → Bool) : ℝ) =
          (1 / 2 : ℝ) ^ m := by
        rw [hcard, one_div, inv_pow, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      dsimp only [invN]
      exact_mod_cast hr
    rw [hcoeff]
  have hE_SA : IsSelfAdjoint E := by
    rw [IsSelfAdjoint]
    have hinv_conj : star invN = invN := by simp [invN]
    have hsum_star : star (∑ v : Fin m → Bool, leftReg (abelProd m B v)) =
        ∑ v : Fin m → Bool, leftReg (abelProd m B v) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [star_leftReg, abelProd_self_inv]
    dsimp only [E]; rw [star_smul, hinv_conj, hsum_star]
  have htau_E : (inner ℂ (delta 1) (E (delta 1))).re = (1 / 2 : ℝ) ^ m := by
    dsimp only [E]
    rw [clm_smul_apply, clm_sum_apply, inner_smul_right, inner_sum]
    have hsum1 : ∑ v : Fin m → Bool, inner ℂ (delta 1) (leftReg (abelProd m B v) (delta 1)) = 1 := by
      rw [Finset.sum_eq_single (fun _ : Fin m => false)]
      · rw [abelProd_zero, leftReg_one, clm_one_apply, inner_self_eq_norm_sq_to_K, norm_delta]; simp
      · intro v _ hv
        obtain ⟨k, hk⟩ := abelProd_ne_one (B := B) hv
        have hne : (1 : G) ≠ abelProd m B v := fun h1 => hk (by rw [← h1]; rfl)
        rw [leftReg_delta, mul_one, inner_delta_left, delta]
        simp [lp.single_apply, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum1, mul_one]
    change ((((1 / 2 : ℝ) ^ m : ℝ) : ℂ)).re = (1 / 2 : ℝ) ^ m
    exact Complex.ofReal_re _
  -- Write `p * E * p = μ • p`; show `μ` is a positive real!
  obtain ⟨z, hz⟩ := hp_corner_scalar E hEM
  have htau_pEp : inner ℂ (delta 1) ((p * E * p) (delta 1)) = z * (tp : ℂ) := by
    rw [hz, clm_smul_apply, inner_smul_right, htau_p]
  have hmu_real : z.im = 0 := by
    have hpEp_SA : IsSelfAdjoint (p * E * p) := by
      rw [IsSelfAdjoint]; simp [mul_assoc, hE_SA.star_eq, hpProj.isSelfAdjoint.star_eq]
    have him0 : (inner ℂ (delta 1) ((p * E * p) (delta 1))).im = 0 := by
      refine Complex.conj_eq_iff_im.mp ?_
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hpEp_SA.star_eq]
    rw [htau_pEp] at him0
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him0
    exact (mul_eq_zero.mp him0).resolve_right htp_pos.ne'
  set μ : ℝ := z.re
  have hz_eq : z = (μ : ℂ) := Complex.ext rfl (by rw [hmu_real, Complex.ofReal_im])
  have hmu_pos : 0 < μ := by
    -- `μ * tp = Re ⟪δ₁, p E p δ₁⟫ = Re ⟪δ₁, E p δ₁⟫ = 2⁻ᵐ (tp + ∑_{v ≠ 0} Re (ξ (abelProd m B v)))`
    have htr : inner ℂ (delta 1) ((p * E * p) (delta 1)) = inner ℂ (delta 1) ((E * p) (delta 1)) := by
      calc inner ℂ (delta 1) ((p * (E * p)) (delta 1))
          = inner ℂ (delta 1) (((E * p) * p) (delta 1)) :=
              tau_tracial p (E * p) hpM (mul_mem hEM hpM)
        _ = inner ℂ (delta 1) ((E * p) (delta 1)) := by
              rw [mul_assoc, hpProj.isIdempotentElem.eq]
    have hexpand : inner ℂ (delta 1) ((E * p) (delta 1)) =
        invN * ((tp : ℂ) + ∑ v ∈ Finset.univ.erase (fun _ : Fin m => false),
          ξ (abelProd m B v)) := by
      dsimp only [E]
      rw [clm_mul_apply, clm_smul_apply, clm_sum_apply, inner_smul_right, inner_sum]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ : Fin m => false))]
      congr 1
      · rw [abelProd_zero, leftReg_one, clm_one_apply, htau_p]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [inner_delta_left, leftReg_apply, mul_one, abelProd_self_inv]
    have htail : |(∑ v ∈ Finset.univ.erase (fun _ : Fin m => false),
        ξ (abelProd m B v)).re| ≤ tp / 2 := by
      calc |(∑ v ∈ Finset.univ.erase (fun _ : Fin m => false),
              ξ (abelProd m B v)).re|
          ≤ ‖∑ v ∈ Finset.univ.erase (fun _ : Fin m => false),
              ξ (abelProd m B v)‖ := Complex.abs_re_le_norm _
        _ ≤ ∑ v ∈ Finset.univ.erase (fun _ : Fin m => false),
              ‖ξ (abelProd m B v)‖ := norm_sum_le _ _
        _ ≤ ∑ _v ∈ Finset.univ.erase (fun _ : Fin m => false), ε :=
              Finset.sum_le_sum fun v hv => (hsmall v (Finset.ne_of_mem_erase hv)).le
        _ ≤ (2 : ℝ) ^ m * ε := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              have hle : ((Finset.univ.erase (fun _ : Fin m => false)).card : ℝ) ≤
                  (Fintype.card (Fin m → Bool) : ℝ) :=
                Nat.cast_le.mpr (Finset.card_le_univ _)
              rw [hcard] at hle
              exact mul_le_mul_of_nonneg_right hle hε_pos.le
        _ = tp / 2 := by dsimp [ε]; rw [pow_succ]; field_simp
    have hre_eq : μ * tp = (1 / 2 : ℝ) ^ m *
        (tp + (∑ v ∈ Finset.univ.erase (fun _ : Fin m => false),
          ξ (abelProd m B v)).re) := by
      have h1 := congr_arg Complex.re (htau_pEp.symm.trans (htr.trans hexpand))
      rw [hz_eq] at h1
      change ((μ : ℂ) * (tp : ℂ)).re = ((((1 / 2 : ℝ) ^ m : ℝ) : ℂ) * _).re at h1
      rw [← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul,
        Complex.add_re, Complex.ofReal_re] at h1
      exact h1
    have hlow : tp + (∑ v ∈ Finset.univ.erase (fun _ : Fin m => false),
        ξ (abelProd m B v)).re ≥ tp / 2 := by linarith [(abs_le.mp htail).1]
    have hprod_pos : 0 < μ * tp := by
      rw [hre_eq]; exact mul_pos (by positivity) (by linarith)
    nlinarith
  -- Construct subprojection `f := μ⁻¹ • (E * p * E) ≤ E` with `τ(f) = tp > 2⁻ᵐ = τ(E)`!
  set f : H →L[ℂ] H := ((μ⁻¹ : ℝ) : ℂ) • (E * p * E)
  have hEf : E * f = f := by
    simp only [f, mul_smul_comm, ← mul_assoc, hE_idem]
  have hf_SA : IsSelfAdjoint f := by
    rw [IsSelfAdjoint]
    simp [f, star_smul, mul_assoc, hE_SA.star_eq, hpProj.isSelfAdjoint.star_eq]
  have hf_idem : f * f = f := by
    simp only [f, smul_mul_smul]
    have hmid : (E * p * E) * (E * p * E) = (μ : ℂ) • (E * p * E) := by
      calc E * p * E * (E * p * E)
          = E * (p * (E * E) * p) * E := by simp only [mul_assoc]
        _ = E * ((μ : ℂ) • p) * E := by rw [hE_idem, hz, hz_eq]
        _ = (μ : ℂ) • (E * p * E) := by simp [mul_smul_comm, smul_mul_assoc]
    rw [hmid, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have : μ⁻¹ * μ⁻¹ * μ = μ⁻¹ := by field_simp
    rw [this]
  have htau_f : (inner ℂ (delta 1) (f (delta 1))).re = tp := by
    have htr : inner ℂ (delta 1) ((E * p * E) (delta 1)) =
        inner ℂ (delta 1) ((p * E * p) (delta 1)) := by
      calc inner ℂ (delta 1) (((E * p) * E) (delta 1))
          = inner ℂ (delta 1) ((E * (E * p)) (delta 1)) :=
              tau_tracial (E * p) E (mul_mem hEM hpM) hEM
        _ = inner ℂ (delta 1) ((E * p) (delta 1)) := by rw [← mul_assoc, hE_idem]
        _ = inner ℂ (delta 1) ((p * E) (delta 1)) := tau_tracial E p hEM hpM
        _ = inner ℂ (delta 1) (((p * p) * E) (delta 1)) := by rw [hpProj.isIdempotentElem.eq]
        _ = inner ℂ (delta 1) ((p * E * p) (delta 1)) := by
              simpa only [mul_assoc] using tau_tracial p (p * E) hpM (mul_mem hpM hEM)
    have hf_val : inner ℂ (delta 1) (f (delta 1)) = (tp : ℂ) := by
      dsimp only [f]
      rw [clm_smul_apply, inner_smul_right, htr, htau_pEp, hz_eq]
      have hr : μ⁻¹ * (μ * tp) = tp := by field_simp
      exact_mod_cast hr
    rw [hf_val, Complex.ofReal_re]
  have hdiff_nonneg : 0 ≤ (inner ℂ (delta 1) ((E - f) (delta 1))).re := by
    have hsq : star (E - f) * (E - f) = E - f := by
      have hfE : f * E = f := by
        have := congr_arg star hEf
        simpa [hE_SA.star_eq, hf_SA.star_eq] using this
      rw [star_sub, hE_SA.star_eq, hf_SA.star_eq, sub_mul, mul_sub, mul_sub,
        hE_idem, hEf, hfE, hf_idem]
      abel
    rw [← hsq, clm_mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_ofReal_norm_sq,
      Complex.ofReal_re]
    exact sq_nonneg _
  rw [clm_sub_apply, inner_sub_right, Complex.sub_re, htau_E, htau_f] at hdiff_nonneg
  linarith

private lemma groupVN_isTypeII1Factor : IsTypeII1Factor groupVN tau := by
  refine ⟨⟨delta 1, 0, fun h => by simpa [norm_delta] using congr_arg norm h⟩,
    groupVN_isFactor, groupVN_no_minimal_proj, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b; change inner ℂ (delta 1) ((a.1 + b.1) (delta 1)) = _; rw [clm_add_apply, inner_add_right]; rfl
  · intro z a _; change inner ℂ (delta 1) ((z • a.1) (delta 1)) = _; rw [clm_smul_apply, inner_smul_right]; rfl
  · simp [tau, inner_self_eq_norm_sq_to_K, norm_delta]
  · intro a
    have heq : tau (star a * a) = ((‖(a : H →L[ℂ] H) (delta 1)‖ ^ 2 : ℝ) : ℂ) := by
      change inner ℂ (delta 1) ((star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) (delta 1)) = _
      rw [clm_mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_norm_sq_to_K]
      norm_cast
    rw [heq]
    exact ⟨sq_nonneg _, Complex.ofReal_im _⟩
  · intro a h0
    have hnorm : ‖(a : H →L[ℂ] H) (delta 1)‖ ^ 2 = 0 := by
      have heq : tau (star a * a) = ((‖(a : H →L[ℂ] H) (delta 1)‖ ^ 2 : ℝ) : ℂ) := by
        change inner ℂ (delta 1) ((star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) (delta 1)) = _
        rw [clm_mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [h0] at heq
      have hre := congr_arg Complex.re heq; simp only [Complex.zero_re, Complex.ofReal_re] at hre; exact hre.symm
    exact Subtype.ext (separating_delta_one a.2 (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))
  · intro a b; exact tau_tracial a.1 b.1 a.2 b.2
  · refine ⟨fun n => if n = 0 then delta 1 else 0, fun n => if n = 0 then delta 1 else 0,
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn]),
      summable_of_ne_finset_zero (s := {0}) (fun n hn => by simp at hn; simp [hn]),
      fun a => ?_⟩
    rw [tsum_eq_single 0 (fun n hn => by simp [hn])]
    simp [tau]

/-! ### 4. Standard `L²` representation and Haagerup self-dual cone for `groupVN` -/

private def isNNRealC (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

private def stdCone : Set H :=
  {η : H | ∀ a ∈ groupVN, isNNRealC (inner ℂ ((star a * a) (delta 1)) η)}

private lemma modJ_fix_of_mem_stdCone {η : H} (hη : η ∈ stdCone) : modJ η = η := by
  have hreal : ∀ a ∈ groupVN, conj (inner ℂ ((star a * a) (delta 1)) η) =
      inner ℂ ((star a * a) (delta 1)) η := fun a ha =>
    Complex.conj_eq_iff_im.mpr (hη a ha).2
  -- Polarization: `4 * star a * b = ∑_{k=0}^3 ...` gives `inner ℂ (star c δ₁) η = conj (inner ℂ (c δ₁) η)`
  have hstar_inner : ∀ c ∈ groupVN,
      inner ℂ (star c (delta 1)) η = conj (inner ℂ (c (delta 1)) η) := by
    intro c hc
    have h1 := hreal (1 + c) (add_mem groupVN.one_mem' hc)
    have h2 := hreal (1 - c) (sub_mem groupVN.one_mem' hc)
    have h3 := hreal (1 + Complex.I • c)
      (add_mem groupVN.one_mem' (groupVN.toStarSubalgebra.smul_mem hc Complex.I))
    have h4 := hreal (1 - Complex.I • c)
      (sub_mem groupVN.one_mem' (groupVN.toStarSubalgebra.smul_mem hc Complex.I))
    set u1 := inner ℂ (delta 1) η
    set uc := inner ℂ (c (delta 1)) η
    set us := inner ℂ (star c (delta 1)) η
    set ucc := inner ℂ ((star c * c) (delta 1)) η
    have e1 : inner ℂ ((star (1 + c) * (1 + c)) (delta 1)) η = u1 + uc + us + ucc := by
      simp only [star_add, star_one, add_mul, mul_add, one_mul, mul_one,
        clm_add_apply, clm_one_apply, inner_add_left,
        u1, uc, us, ucc]; ring
    have e2 : inner ℂ ((star (1 - c) * (1 - c)) (delta 1)) η = u1 - uc - us + ucc := by
      simp only [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one,
        clm_sub_apply, clm_one_apply, inner_sub_left,
        u1, uc, us, ucc]; ring
    have hexpand3 : star (1 + Complex.I • c) * (1 + Complex.I • c) =
        1 + Complex.I • c - Complex.I • star c + star c * c := by
      have hI : (-Complex.I) * Complex.I = (1 : ℂ) := by
        calc (-Complex.I) * Complex.I = -(Complex.I ^ 2) := by ring
          _ = 1 := by rw [Complex.I_sq]; norm_num
      rw [star_add, star_one, star_smul, Complex.star_def, Complex.conj_I,
        add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, hI, one_smul, neg_smul]
      abel
    have e3 : inner ℂ ((star (1 + Complex.I • c) * (1 + Complex.I • c)) (delta 1)) η =
        u1 - Complex.I * uc + Complex.I * us + ucc := by
      simp only [hexpand3, clm_add_apply, clm_sub_apply, clm_one_apply, clm_smul_apply,
        inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_I, u1, uc, us, ucc]
      ring
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
    simp only [map_add, map_sub, map_mul, Complex.conj_I] at h1 h2 h3
    have hdiff1 : uc + us = conj uc + conj us := by
      linear_combination (-(1 : ℂ) / 2) * h1 + (1 / 2 : ℂ) * h2
    have hsum1 : conj u1 + conj ucc = u1 + ucc := by
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
    have hdiff2 : Complex.I * (us - uc) = Complex.I * (conj uc - conj us) := by
      linear_combination -h3 + hsum1
    have hdiff3 : us - uc = conj uc - conj us :=
      mul_left_cancel₀ Complex.I_ne_zero hdiff2
    linear_combination (1 / 2 : ℂ) * hdiff1 + (1 / 2 : ℂ) * hdiff3
  refine ext_by_delta fun g => ?_
  have h1 := hstar_inner (leftReg g) (leftReg_mem g)
  rw [star_leftReg, leftReg_delta, leftReg_delta, mul_one, mul_one] at h1
  calc inner ℂ (delta g) (modJ η)
      = inner ℂ η (modJ (delta g)) := by conv_lhs => rw [← modJ_invol (delta g), inner_modJ]
    _ = conj (inner ℂ (delta g⁻¹) η) := by rw [modJ_delta, inner_conj_symm]
    _ = inner ℂ (delta g) η := by rw [h1, RingHomCompTriple.comp_apply, RingHom.id_apply]

private lemma pos_vec_mem_stdCone {a : H →L[ℂ] H} (ha : a ∈ groupVN) :
    (star a * a) (delta 1) ∈ stdCone := by
  intro b hb
  have heq : inner ℂ ((star b * b) (delta 1)) ((star a * a) (delta 1)) =
      ((‖(a * star b) (delta 1)‖ : ℂ) ^ 2) := by
    calc inner ℂ ((star b * b) (delta 1)) ((star a * a) (delta 1))
        = inner ℂ (delta 1) (((star b * b) * (star a * a)) (delta 1)) := by
            have hsb : star (star b * b) = star b * b := by simp
            conv_lhs => rw [← hsb, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_left]
            rfl
      _ = inner ℂ (delta 1) ((b * (star a * a) * star b) (delta 1)) := by
            simpa [mul_assoc] using
              tau_tracial (star b) (b * (star a * a)) (star_mem hb)
                (mul_mem hb (mul_mem (star_mem ha) ha))
      _ = inner ℂ ((a * star b) (delta 1)) ((a * star b) (delta 1)) := by
            have : b * (star a * a) * star b = star (a * star b) * (a * star b) := by
              simp [mul_assoc]
            rw [this, clm_mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, star_star]
      _ = ((‖(a * star b) (delta 1)‖ : ℂ) ^ 2) := inner_self_eq_norm_sq_to_K _
  rw [heq, ← Complex.ofReal_pow]
  exact ⟨sq_nonneg _, Complex.ofReal_im _⟩

private structure RYVec where
  op : H →L[ℂ] H
  mem : op ∈ groupVN

private lemma ryvec_ext {a b : RYVec} (h : a.op = b.op) : a = b := by
  cases a; cases b; cases h; rfl

private instance : AddCommGroup RYVec where
  add a b := ⟨a.op + b.op, add_mem a.mem b.mem⟩
  zero := ⟨0, zero_mem groupVN⟩
  neg a := ⟨-a.op, neg_mem a.mem⟩
  sub a b := ⟨a.op - b.op, sub_mem a.mem b.mem⟩
  nsmul k a := ⟨k • a.op, nsmul_mem a.mem k⟩
  zsmul k a := ⟨k • a.op, zsmul_mem a.mem k⟩
  add_assoc a b c := ryvec_ext (add_assoc a.op b.op c.op)
  zero_add a := ryvec_ext (zero_add a.op)
  add_zero a := ryvec_ext (add_zero a.op)
  neg_add_cancel a := ryvec_ext (neg_add_cancel a.op)
  add_comm a b := ryvec_ext (add_comm a.op b.op)
  sub_eq_add_neg a b := ryvec_ext (sub_eq_add_neg a.op b.op)
  nsmul_zero a := ryvec_ext (zero_nsmul a.op)
  nsmul_succ k a := ryvec_ext (succ_nsmul a.op k)
  zsmul_zero' a := ryvec_ext (zero_zsmul a.op)
  zsmul_succ' k a := ryvec_ext (SubNegMonoid.zsmul_succ' k a.op)
  zsmul_neg' k a := ryvec_ext (SubNegMonoid.zsmul_neg' k a.op)

private instance : Module ℂ RYVec where
  smul z a := ⟨z • a.op, groupVN.toStarSubalgebra.smul_mem a.mem z⟩
  one_smul a := ryvec_ext (one_smul ℂ a.op)
  mul_smul z w a := ryvec_ext (mul_smul z w a.op)
  smul_zero z := ryvec_ext (smul_zero z)
  smul_add z a b := ryvec_ext (smul_add z a.op b.op)
  add_smul z w a := ryvec_ext (add_smul z w a.op)
  zero_smul a := ryvec_ext (zero_smul ℂ a.op)

private lemma left_inv_op_comm {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (j : K →L[ℂ] H)
    (hexists : ∀ g : G, ∃ ug : K →L[ℂ] K,
      (∀ z w : K, inner ℂ (ug z) (ug w) = inner ℂ z w) ∧
      Function.Surjective ug ∧
      j.comp ug = (leftReg g).comp j) :
    (j.comp (ContinuousLinearMap.adjoint j)) ∈ groupVN.commutant := by
  set A : H →L[ℂ] H := j.comp (ContinuousLinearMap.adjoint j)
  have hcomm_L : ∀ g : G, A * leftReg g = leftReg g * A := fun g => by
    obtain ⟨ug, hug_iso, hug_surj, hjug⟩ := hexists g
    have hug_adj : ug.comp (ContinuousLinearMap.adjoint ug) = ContinuousLinearMap.id ℂ K := by
      refine ContinuousLinearMap.ext fun z => ?_
      obtain ⟨w, rfl⟩ := hug_surj z
      have hw : ContinuousLinearMap.adjoint ug (ug w) = w := ext_inner_left ℂ fun v => by
        rw [ContinuousLinearMap.adjoint_inner_right, hug_iso]
      change ug (ContinuousLinearMap.adjoint ug (ug w)) = ug w
      rw [hw]
    have h1 : leftReg g * A * star (leftReg g) = A := by
      calc leftReg g * A * star (leftReg g)
          = ((leftReg g).comp j).comp (ContinuousLinearMap.adjoint ((leftReg g).comp j)) := by
              refine ContinuousLinearMap.ext fun u => ?_
              simp only [A, clm_mul_apply, ContinuousLinearMap.comp_apply,
                ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp]
        _ = (j.comp ug).comp (ContinuousLinearMap.adjoint (j.comp ug)) := by rw [hjug]
        _ = j.comp ((ug.comp (ContinuousLinearMap.adjoint ug)).comp (ContinuousLinearMap.adjoint j)) := by
              refine ContinuousLinearMap.ext fun u => ?_
              simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_comp]
        _ = A := by rw [hug_adj]; rfl
    calc A * leftReg g = (leftReg g * A * star (leftReg g)) * leftReg g := by rw [h1]
      _ = leftReg g * A * (leftReg g⁻¹ * leftReg g) := by rw [star_leftReg, mul_assoc]
      _ = leftReg g * A := by rw [← leftReg_mul, inv_mul_cancel, leftReg_one, mul_one]
  rw [mem_commutant_groupVN_iff]
  refine ⟨conjJ A, mem_groupVN_iff.mpr fun g => ?_, (conjJ_invol A).symm⟩
  have hcg := congr_arg conjJ (hcomm_L g)
  rwa [conjJ_mul, conjJ_mul, conjJ_leftReg] at hcg

private lemma left_inv_op_comm_dense {E0 : Type} [NormedAddCommGroup E0] [InnerProductSpace ℂ E0]
    (j0 : E0 →L[ℂ] H) (u0 : G → E0 →ₗ[ℂ] E0)
    (hiso : ∀ (g : G) (a b : E0), inner ℂ (u0 g a) (u0 g b) = inner ℂ a b)
    (hinv : ∀ (g : G) (a : E0), u0 g (u0 g⁻¹ a) = a)
    (hinter : ∀ (g : G) (a : E0), j0 (u0 g a) = leftReg g (j0 a)) :
    let toK : E0 →L[ℂ] UniformSpace.Completion E0 := UniformSpace.Completion.toComplL
    let j : UniformSpace.Completion E0 →L[ℂ] H := j0.extend toK
    (j.comp (ContinuousLinearMap.adjoint j)) ∈ groupVN.commutant := by
  intro toK j
  let Kn := UniformSpace.Completion E0
  have hdense : DenseRange toK := UniformSpace.Completion.denseRange_coe
  have hind : IsUniformInducing toK := UniformSpace.Completion.isUniformInducing_coe E0
  have hj_coe : ∀ a : E0, j (a : Kn) = j0 a := fun a => j0.extend_eq hdense hind a
  have hbound : ∀ (h : G) (a : E0), ‖((u0 h a : E0) : Kn)‖ ≤ 1 * ‖a‖ := fun h a => by
    rw [one_mul, UniformSpace.Completion.norm_coe]
    refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hiso h a a]
  let mkU (h : G) : E0 →L[ℂ] Kn := LinearMap.mkContinuous
    { toFun := fun a => ((u0 h a : E0) : Kn)
      map_add' := fun a b => by
        change toK (u0 h (a + b)) = toK (u0 h a) + toK (u0 h b)
        rw [map_add, map_add]
      map_smul' := fun z a => by
        change toK (u0 h (z • a)) = z • toK (u0 h a)
        rw [map_smul, map_smul] }
    1 (hbound h)
  let ugFn (h : G) : Kn →L[ℂ] Kn := (mkU h).extend toK
  have hug_coe : ∀ (h : G) (a : E0), ugFn h (a : Kn) = ((u0 h a : E0) : Kn) :=
    fun h a => (mkU h).extend_eq hdense hind a
  refine left_inv_op_comm j fun g => ⟨ugFn g, ?_, ?_, ?_⟩
  · intro z w
    refine UniformSpace.Completion.induction_on₂ z w
      (isClosed_eq
        (continuous_inner.comp (((ugFn g).continuous.comp continuous_fst).prodMk
          ((ugFn g).continuous.comp continuous_snd)))
        continuous_inner)
      (fun a b => ?_)
    rw [hug_coe, hug_coe, UniformSpace.Completion.inner_coe, UniformSpace.Completion.inner_coe]
    exact hiso g a b
  · intro z
    refine ⟨ugFn g⁻¹ z, UniformSpace.Completion.induction_on z
      (isClosed_eq ((ugFn g).comp (ugFn g⁻¹)).continuous continuous_id) (fun a => ?_)⟩
    change ugFn g (ugFn g⁻¹ (a : Kn)) = (a : Kn)
    rw [hug_coe, hug_coe, hinv g a]
  · refine ContinuousLinearMap.ext fun z =>
      UniformSpace.Completion.induction_on z
        (isClosed_eq (j.comp (ugFn g)).continuous ((leftReg g).comp j).continuous)
        (fun a => ?_)
    change j (ugFn g (a : Kn)) = leftReg g (j (a : Kn))
    rw [hug_coe, hj_coe, hj_coe, hinter g a]

private lemma ry_rate_bound {E0 : Type} [NormedAddCommGroup E0] [InnerProductSpace ℂ E0]
    (j0 : E0 →L[ℂ] H) (n : ℕ) (hn_pos : (0 : ℝ) < n)
    (hj_norm : ∀ z : UniformSpace.Completion E0,
      ‖(j0.extend (UniformSpace.Completion.toComplL : E0 →L[ℂ] UniformSpace.Completion E0)) z‖ ≤
        (Real.sqrt n)⁻¹ * ‖z‖)
    (aE : E0) (r : ℝ) (haE_sq : ‖aE‖ ^ 2 = (n : ℝ) * ‖j0 aE‖ ^ 2 + r) :
    let j := j0.extend (UniformSpace.Completion.toComplL : E0 →L[ℂ] UniformSpace.Completion E0)
    let A : H →L[ℂ] H := j.comp (ContinuousLinearMap.adjoint j)
    ‖j0 aE - (n : ℂ) • A (j0 aE)‖ ^ 2 ≤ r / (n : ℝ) := by
  intro j A
  let Kn := UniformSpace.Completion E0
  let toK : E0 →L[ℂ] Kn := UniformSpace.Completion.toComplL
  have hj_coe : ∀ b : E0, j (b : Kn) = j0 b := fun b =>
    j0.extend_eq UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe E0) b
  set u : H := j0 aE
  set phi : Kn := ContinuousLinearMap.adjoint j u
  set z : Kn := (aE : Kn) - (n : ℂ) • phi
  have hjz : j z = u - (n : ℂ) • A u := by
    change j ((aE : Kn) - (n : ℂ) • phi) = u - (n : ℂ) • j phi
    rw [map_sub, map_smul, hj_coe]
  have hphi_norm : ‖phi‖ ≤ (Real.sqrt n)⁻¹ * ‖u‖ := by
    by_cases h0 : phi = 0
    · rw [h0, norm_zero]; positivity
    · have hpos : 0 < ‖phi‖ := norm_pos_iff.mpr h0
      have h1 : ‖phi‖ ^ 2 ≤ ((Real.sqrt n)⁻¹ * ‖u‖) * ‖phi‖ := by
        have hid : ‖phi‖ ^ 2 = (inner ℂ (j phi) u).re := by
          have := ContinuousLinearMap.adjoint_inner_right j phi u
          rw [inner_self_eq_ofReal_norm_sq] at this
          simpa only [Complex.ofReal_re] using congr_arg Complex.re this
        rw [hid]
        calc (inner ℂ (j phi) u).re ≤ ‖j phi‖ * ‖u‖ :=
              (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
          _ ≤ ((Real.sqrt n)⁻¹ * ‖phi‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (hj_norm phi) (norm_nonneg u)
          _ = ((Real.sqrt n)⁻¹ * ‖u‖) * ‖phi‖ := by ring
      exact le_of_mul_le_mul_right (by rwa [← sq]) hpos
  have hphi_upper : (n : ℝ) * ‖phi‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hphi_norm 2
    rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le] at hsq
    have hmul := mul_le_mul_of_nonneg_left hsq hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  have hcross : RCLike.re (inner ℂ (aE : Kn) ((n : ℂ) • phi)) = (n : ℝ) * ‖u‖ ^ 2 := by
    rw [inner_smul_right, ContinuousLinearMap.adjoint_inner_right j (aE : Kn) u, hj_coe,
      inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  have hz_sq : ‖z‖ ^ 2 ≤ r := by
    rw [norm_sub_sq (𝕜 := ℂ), UniformSpace.Completion.norm_coe, norm_smul, Complex.norm_natCast,
      haE_sq, hcross, mul_pow]
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) * ‖phi‖ ^ 2) := by positivity
    have hmul : (n : ℝ) ^ 2 * ‖phi‖ ^ 2 ≤ (n : ℝ) * ‖u‖ ^ 2 := by
      calc (n : ℝ) ^ 2 * ‖phi‖ ^ 2 = (n : ℝ) * ((n : ℝ) * ‖phi‖ ^ 2) := by ring
        _ ≤ (n : ℝ) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hphi_upper hn_pos.le
    linarith
  rw [← hjz, le_div_iff₀ hn_pos]
  have hjn := pow_le_pow_left₀ (norm_nonneg _) (hj_norm z) 2
  rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le] at hjn
  have hmul := mul_le_mul_of_nonneg_left hjn hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  exact (mul_comm (n : ℝ) (‖j z‖ ^ 2) ▸ hmul).trans hz_sq

private lemma ry_yosida_id {E0 : Type} [NormedAddCommGroup E0] [InnerProductSpace ℂ E0]
    (j0 : E0 →L[ℂ] H) (bOf : G → E0) (ξ : H) (hJξ : modJ ξ = ξ) (n : ℕ)
    (hbj : ∀ g : G, j0 (bOf g) = delta g)
    (hsesq : ∀ (g : G) (c : E0),
      inner ℂ (bOf g) c =
        (n : ℂ) * inner ℂ (delta g) (j0 c) + inner ℂ (leftReg g ξ) (j0 c))
    (hA_comm : (let j := j0.extend (UniformSpace.Completion.toComplL :
        E0 →L[ℂ] UniformSpace.Completion E0); j.comp (ContinuousLinearMap.adjoint j)) ∈
      groupVN.commutant)
    (hA_SA : IsSelfAdjoint (let j := j0.extend (UniformSpace.Completion.toComplL :
        E0 →L[ℂ] UniformSpace.Completion E0); j.comp (ContinuousLinearMap.adjoint j))) :
    let j := j0.extend (UniformSpace.Completion.toComplL : E0 →L[ℂ] UniformSpace.Completion E0)
    let A : H →L[ℂ] H := j.comp (ContinuousLinearMap.adjoint j)
    ((n : ℂ) • ((1 : H →L[ℂ] H) - (n : ℂ) • conjJ A)) (delta 1) = (n : ℂ) • (conjJ A ξ) := by
  intro j A
  let Kn := UniformSpace.Completion E0
  let toK : E0 →L[ℂ] Kn := UniformSpace.Completion.toComplL
  have hdense : DenseRange toK := UniformSpace.Completion.denseRange_coe
  have hind : IsUniformInducing toK := UniformSpace.Completion.isUniformInducing_coe E0
  have hj_coe : ∀ c : E0, j (c : Kn) = j0 c := fun c => j0.extend_eq hdense hind c
  set z1 : Kn := ContinuousLinearMap.adjoint j (delta 1)
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp (hdense z1)
  have h1 : delta 1 - (n : ℂ) • A (delta 1) = conjJ A ξ := ext_by_delta fun g => by
    have hstep : ∀ k : ℕ, inner ℂ ((bOf g : E0) : Kn) (seq k) =
        (n : ℂ) * inner ℂ (delta g) (j (seq k)) + inner ℂ (leftReg g ξ) (j (seq k)) := fun k => by
      obtain ⟨c, hck⟩ := hseq_mem k
      rw [← hck]
      change inner ℂ ((bOf g : E0) : Kn) (c : Kn) =
        (n : ℂ) * inner ℂ (delta g) (j (c : Kn)) + inner ℂ (leftReg g ξ) (j (c : Kn))
      rw [UniformSpace.Completion.inner_coe, hj_coe, hsesq g c]
    have hj_lim : Tendsto (fun k => j (seq k)) atTop (𝓝 (A (delta 1))) :=
      j.continuous.continuousAt.tendsto.comp hseq_lim
    have hlhs : Tendsto (fun k => inner ℂ ((bOf g : E0) : Kn) (seq k)) atTop
        (𝓝 (inner ℂ ((bOf g : E0) : Kn) z1)) :=
      (continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
        hseq_lim
    have hrhs : Tendsto
        (fun k => (n : ℂ) * inner ℂ (delta g) (j (seq k)) + inner ℂ (leftReg g ξ) (j (seq k)))
        atTop (𝓝 ((n : ℂ) * inner ℂ (delta g) (A (delta 1)) +
          inner ℂ (leftReg g ξ) (A (delta 1)))) :=
      (((continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
        hj_lim).const_mul (n : ℂ)).add
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp
          hj_lim)
    have hid := tendsto_nhds_unique hlhs (hrhs.congr fun k => (hstep k).symm)
    rw [ContinuousLinearMap.adjoint_inner_right j ((bOf g : E0) : Kn) (delta 1),
      hj_coe, hbj g] at hid
    have hcomm : A (leftReg g ξ) = leftReg g (A ξ) :=
      congr_fun (congr_arg DFunLike.coe
        (VonNeumannAlgebra.mem_commutant_iff.mp hA_comm (leftReg g) (leftReg_mem g)).symm) ξ
    have hAsa : star A = A := hA_SA.star_eq
    have hterm : inner ℂ (leftReg g ξ) (A (delta 1)) = inner ℂ (delta g) (conjJ A ξ) := by
      have h1' : inner ℂ (leftReg g ξ) (A (delta 1)) = inner ℂ (A (leftReg g ξ)) (delta 1) := by
        conv_lhs => rw [← hAsa, ContinuousLinearMap.star_eq_adjoint A]
        exact ContinuousLinearMap.adjoint_inner_right A (leftReg g ξ) (delta 1)
      rw [h1', hcomm,
        ← ContinuousLinearMap.adjoint_inner_right (leftReg g),
        ← ContinuousLinearMap.star_eq_adjoint, star_leftReg, leftReg_delta, mul_one,
        ← inner_modJ, modJ_delta, inv_inv]
      change inner ℂ (delta g) (modJ (A ξ)) = inner ℂ (delta g) (modJ (A (modJ ξ)))
      rw [hJξ]
    rw [hterm] at hid
    rw [inner_sub_right, inner_smul_right, hid, add_sub_cancel_left]
  have hAd1 : conjJ A (delta 1) = A (delta 1) := by
    obtain ⟨c, hcM, hAc⟩ := mem_commutant_groupVN_iff.mp hA_comm
    have hAc' : A = conjJ c := hAc
    have hcSA : star c = c := by
      have h : star (conjJ c) = conjJ c := hAc' ▸ hA_SA.star_eq
      have h' := congr_arg conjJ h
      rwa [← conjJ_star, conjJ_invol, conjJ_invol] at h'
    rw [hAc', conjJ_invol, conjJ_apply_delta_one hcM, hcSA]
  simp only [clm_smul_apply, clm_sub_apply, clm_one_apply, hAd1, h1]

private lemma ry_operator {ξ : H} (hξ : ξ ∈ stdCone) (n : ℕ) (hn : 1 ≤ n) :
      ∃ A : H →L[ℂ] H,
        A ∈ groupVN.commutant ∧
        IsSelfAdjoint A ∧
        (∀ w : H, 0 ≤ (inner ℂ w (A w)).re) ∧
        (∀ w : H, (n : ℝ) * (inner ℂ w (A w)).re ≤ ‖w‖ ^ 2) ∧
        (∀ w : H, ‖(n : ℂ) • A w‖ ≤ ‖w‖) ∧
        (∀ a ∈ groupVN,
          ‖a (delta 1) - (n : ℂ) • A (a (delta 1))‖ ^ 2 ≤
            (inner ℂ ((star a * a) (delta 1)) ξ).re / (n : ℝ)) ∧
        ((n : ℂ) • (1 - (n : ℂ) • conjJ A)) (delta 1) = (n : ℂ) • conjJ A ξ := by
    have hJξ : modJ ξ = ξ := modJ_fix_of_mem_stdCone hξ
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let sesq (a b : groupVN) : ℂ :=
      (n : ℂ) * inner ℂ ((a : H →L[ℂ] H) (delta 1)) ((b : H →L[ℂ] H) (delta 1)) +
        inner ℂ ξ ((star (a : H →L[ℂ] H) * (b : H →L[ℂ] H)) (delta 1))
    have hsesq_conj : ∀ a b : groupVN, conj (sesq a b) = sesq b a := by
      intro a b
      simp only [sesq, map_add, map_mul, Complex.conj_natCast, inner_conj_symm]
      congr 1
      set c : H →L[ℂ] H := star (a : H →L[ℂ] H) * (b : H →L[ℂ] H)
      have hc : c ∈ groupVN := mul_mem (star_mem a.2) b.2
      have hsc : star c = star (b : H →L[ℂ] H) * (a : H →L[ℂ] H) := by simp [c]
      rw [← hsc, star_apply_delta_one hc]
      calc inner ℂ (c (delta 1)) ξ
          = inner ℂ (modJ ξ) (modJ (c (delta 1))) := (inner_modJ _ _).symm
        _ = inner ℂ ξ (modJ (c (delta 1))) := by rw [hJξ]
    have hsesq_self : ∀ a : groupVN,
        (sesq a a).re = (n : ℝ) * ‖(a : H →L[ℂ] H) (delta 1)‖ ^ 2 +
          (inner ℂ ((star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) (delta 1)) ξ).re ∧
        (sesq a a).im = 0 := by
      intro a
      have hnn := hξ a.1 a.2
      have h2 : inner ℂ ξ ((star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) (delta 1)) =
          inner ℂ ((star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) (delta 1)) ξ := by
        rw [← inner_conj_symm, Complex.conj_eq_iff_im.mpr hnn.2]
      have h1 : (n : ℂ) * inner ℂ ((a : H →L[ℂ] H) (delta 1)) ((a : H →L[ℂ] H) (delta 1)) =
          (((n : ℝ) * ‖(a : H →L[ℂ] H) (delta 1)‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      have h3 : sesq a a = (((n : ℝ) * ‖(a : H →L[ℂ] H) (delta 1)‖ ^ 2 : ℝ) : ℂ) +
          inner ℂ ((star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) (delta 1)) ξ := by
        dsimp only [sesq]; rw [h1, h2]
      rw [h3]
      exact ⟨by rw [Complex.add_re, Complex.ofReal_re],
             by rw [Complex.add_im, Complex.ofReal_im, zero_add, hnn.2]⟩
    have hsesq_ge : ∀ a : groupVN,
        (n : ℝ) * ‖(a : H →L[ℂ] H) (delta 1)‖ ^ 2 ≤ (sesq a a).re := fun a => by
      rw [(hsesq_self a).1]
      linarith [(hξ a.1 a.2).1]
    let pIPS : PreInnerProductSpace.Core ℂ RYVec :=
      { inner := fun a b => sesq ⟨a.op, a.mem⟩ ⟨b.op, b.mem⟩
        conj_inner_symm := fun a b => hsesq_conj ⟨b.op, b.mem⟩ ⟨a.op, a.mem⟩
        re_inner_nonneg := fun a =>
          le_trans (mul_nonneg hn_pos.le (sq_nonneg _)) (hsesq_ge ⟨a.op, a.mem⟩)
        add_left := fun a b c => by
          change (n : ℂ) * inner ℂ ((a.op + b.op) (delta 1)) (c.op (delta 1)) +
            inner ℂ ξ ((star (a.op + b.op) * c.op) (delta 1)) = _
          simp only [sesq, clm_add_apply, inner_add_left, star_add, add_mul, inner_add_right]
          ring
        smul_left := fun a b z => by
          change (n : ℂ) * inner ℂ ((z • a.op) (delta 1)) (b.op (delta 1)) +
            inner ℂ ξ ((star (z • a.op) * b.op) (delta 1)) = _
          simp only [sesq, clm_smul_apply, inner_smul_left, star_smul, smul_mul_assoc,
            inner_smul_right, Complex.star_def]
          ring }
    let coreIPS : InnerProductSpace.Core ℂ RYVec :=
      { toCore := pIPS
        definite := fun a ha => by
          have hre0 : (sesq ⟨a.op, a.mem⟩ ⟨a.op, a.mem⟩).re = 0 := by
            have h0 := congr_arg Complex.re ha; exact h0
          have h0 : (n : ℝ) * ‖a.op (delta 1)‖ ^ 2 ≤ 0 := hre0 ▸ hsesq_ge ⟨a.op, a.mem⟩
          have hn0 : ‖a.op (delta 1)‖ = 0 :=
            sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hn_pos) (sq_nonneg _))
          have hop0 : a.op = 0 := separating_delta_one a.mem (norm_eq_zero.mp hn0)
          cases a; subst hop0; rfl }
    let instNACG : NormedAddCommGroup RYVec := coreIPS.toNormedAddCommGroup
    let instIPS : @InnerProductSpace ℂ RYVec _ instNACG.toSeminormedAddCommGroup :=
      InnerProductSpace.ofCore pIPS
    let E0 := RYVec
    let Kn := @UniformSpace.Completion E0 instNACG.toUniformSpace
    have hj0_bound : ∀ a : E0, ‖a.op (delta 1)‖ ≤ (Real.sqrt n)⁻¹ * ‖a‖ := by
      intro a
      have hnn_rhs : 0 ≤ (Real.sqrt n)⁻¹ * ‖a‖ :=
        mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n)) (norm_nonneg a)
      have hsq : ‖a.op (delta 1)‖ ^ 2 ≤ ((Real.sqrt n)⁻¹ * ‖a‖) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
        have hna : ‖a‖ ^ 2 = (sesq ⟨a.op, a.mem⟩ ⟨a.op, a.mem⟩).re :=
          @norm_sq_eq_re_inner ℂ E0 _ instNACG.toSeminormedAddCommGroup instIPS a
        rw [hna, inv_mul_eq_div, le_div_iff₀ hn_pos, mul_comm]
        exact hsesq_ge ⟨a.op, a.mem⟩
      nlinarith [norm_nonneg (a.op (delta 1))]
    let j0 : E0 →L[ℂ] H := LinearMap.mkContinuous
      { toFun := fun a => a.op (delta 1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (Real.sqrt n)⁻¹ hj0_bound
    let toK : E0 →L[ℂ] Kn := UniformSpace.Completion.toComplL
    have hdense_toK : DenseRange (toK : E0 → Kn) := UniformSpace.Completion.denseRange_coe
    have hind_toK : IsUniformInducing (toK : E0 → Kn) :=
      UniformSpace.Completion.isUniformInducing_coe E0
    let j : Kn →L[ℂ] H := j0.extend toK
    have hj_coe : ∀ a : E0, j (a : Kn) = a.op (delta 1) := fun a =>
      j0.extend_eq hdense_toK hind_toK a
    have hj_norm : ∀ z : Kn, ‖j z‖ ≤ (Real.sqrt n)⁻¹ * ‖z‖ := by
      intro z
      refine UniformSpace.Completion.induction_on z
        (isClosed_le (continuous_norm.comp j.continuous)
          (continuous_const.mul continuous_norm))
        (fun a => by rw [hj_coe, UniformSpace.Completion.norm_coe]; exact hj0_bound a)
    set A : H →L[ℂ] H := j.comp (ContinuousLinearMap.adjoint j)
    have hA_inner : ∀ u w : H,
        inner ℂ u (A w) = inner ℂ (ContinuousLinearMap.adjoint j u)
          (ContinuousLinearMap.adjoint j w) := fun u w => by
      change inner ℂ u (j (ContinuousLinearMap.adjoint j w)) = _
      rw [ContinuousLinearMap.adjoint_inner_left]
    have hA_SA : IsSelfAdjoint A := by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      simp [A, ContinuousLinearMap.adjoint_comp]
    have hA_nonneg : ∀ w : H, 0 ≤ (inner ℂ w (A w)).re := fun w => by
      rw [hA_inner, inner_self_eq_ofReal_norm_sq (ContinuousLinearMap.adjoint j w),
        Complex.ofReal_re]
      exact sq_nonneg _
    have hadj_norm : ∀ w : H, ‖ContinuousLinearMap.adjoint j w‖ ≤ (Real.sqrt n)⁻¹ * ‖w‖ := by
      intro w
      by_cases h0 : ContinuousLinearMap.adjoint j w = 0
      · rw [h0, norm_zero]; positivity
      · have hpos : 0 < ‖ContinuousLinearMap.adjoint j w‖ := norm_pos_iff.mpr h0
        have h1 : ‖ContinuousLinearMap.adjoint j w‖ ^ 2 ≤
            (Real.sqrt n)⁻¹ * ‖w‖ * ‖ContinuousLinearMap.adjoint j w‖ := by
          calc ‖ContinuousLinearMap.adjoint j w‖ ^ 2
              = ‖inner ℂ (ContinuousLinearMap.adjoint j w) (ContinuousLinearMap.adjoint j w)‖ := by
                  rw [inner_self_eq_ofReal_norm_sq (ContinuousLinearMap.adjoint j w),
                    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
            _ = ‖inner ℂ (j (ContinuousLinearMap.adjoint j w)) w‖ := by
                  rw [ContinuousLinearMap.adjoint_inner_right]
            _ ≤ ‖j (ContinuousLinearMap.adjoint j w)‖ * ‖w‖ := norm_inner_le_norm _ _
            _ ≤ (Real.sqrt n)⁻¹ * ‖ContinuousLinearMap.adjoint j w‖ * ‖w‖ :=
                  mul_le_mul_of_nonneg_right (hj_norm _) (norm_nonneg _)
            _ = ((Real.sqrt n)⁻¹ * ‖w‖) * ‖ContinuousLinearMap.adjoint j w‖ := by ring
        exact le_of_mul_le_mul_right (by rwa [← sq]) hpos
    have hA_upper : ∀ w : H, (n : ℝ) * (inner ℂ w (A w)).re ≤ ‖w‖ ^ 2 := fun w => by
      rw [hA_inner, inner_self_eq_ofReal_norm_sq (ContinuousLinearMap.adjoint j w), Complex.ofReal_re]
      have hsq : ‖ContinuousLinearMap.adjoint j w‖ ^ 2 ≤ ((Real.sqrt n)⁻¹ * ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hadj_norm w) 2
      rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq hn_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    have hnA_norm : ∀ w : H, ‖(n : ℂ) • A w‖ ≤ ‖w‖ := fun w => by
      rw [norm_smul, Complex.norm_natCast]
      calc (n : ℝ) * ‖j (ContinuousLinearMap.adjoint j w)‖
          ≤ (n : ℝ) * ((Real.sqrt n)⁻¹ * ‖ContinuousLinearMap.adjoint j w‖) :=
              mul_le_mul_of_nonneg_left (hj_norm _) hn_pos.le
        _ ≤ (n : ℝ) * ((Real.sqrt n)⁻¹ * ((Real.sqrt n)⁻¹ * ‖w‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hadj_norm w) (by positivity)) hn_pos.le
        _ = (n : ℝ) * ((Real.sqrt n) ^ 2)⁻¹ * ‖w‖ := by ring
        _ = ‖w‖ := by rw [Real.sq_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne', one_mul]
    -- Left-invariance under `leftReg g` gives `A ∈ groupVN.commutant`.
    have hsesq_L : ∀ (h : G) (a b : E0),
        sesq ⟨leftReg h * a.op, mul_mem (leftReg_mem h) a.mem⟩
             ⟨leftReg h * b.op, mul_mem (leftReg_mem h) b.mem⟩ =
        sesq ⟨a.op, a.mem⟩ ⟨b.op, b.mem⟩ := fun h a b => by
      have hlh : star (leftReg h) * leftReg h = 1 := by
        rw [star_leftReg, ← leftReg_mul, inv_mul_cancel, leftReg_one]
      have h1 : inner ℂ ((leftReg h * a.op) (delta 1)) ((leftReg h * b.op) (delta 1)) =
          inner ℂ (a.op (delta 1)) (b.op (delta 1)) := by
        change inner ℂ (leftReg h (a.op (delta 1))) (leftReg h (b.op (delta 1))) = _
        rw [← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, ← clm_mul_apply, hlh, clm_one_apply]
      have h2 : star (leftReg h * a.op) * (leftReg h * b.op) = star a.op * b.op := by
        rw [star_mul, mul_assoc (star a.op), ← mul_assoc (star (leftReg h)), hlh, one_mul]
      dsimp only [sesq]; rw [h1, h2]
    let u0 (h : G) : E0 →ₗ[ℂ] E0 :=
      { toFun := fun a => ⟨leftReg h * a.op, mul_mem (leftReg_mem h) a.mem⟩
        map_add' := fun a b => ryvec_ext (mul_add _ a.op b.op)
        map_smul' := fun z a => ryvec_ext (mul_smul_comm z (leftReg h) a.op) }
    have hA_comm : A ∈ groupVN.commutant :=
      @left_inv_op_comm_dense E0 instNACG instIPS j0 u0 hsesq_L
        (fun g a => ryvec_ext (by
          change leftReg g * (leftReg g⁻¹ * a.op) = a.op
          rw [← mul_assoc, ← leftReg_mul, mul_inv_cancel, leftReg_one, one_mul]))
        (fun _ _ => rfl)
    -- Rate estimate for `a ∈ groupVN`: `‖a δ₁ - n A (a δ₁)‖² ≤ ⟪(a* a) δ₁, ξ⟫ / n`.
    have hA_rate : ∀ a ∈ groupVN,
        ‖a (delta 1) - (n : ℂ) • A (a (delta 1))‖ ^ 2 ≤
          (inner ℂ ((star a * a) (delta 1)) ξ).re / (n : ℝ) := fun a ha =>
      @ry_rate_bound E0 instNACG instIPS j0 n hn_pos hj_norm ⟨a, ha⟩
        (inner ℂ ((star a * a) (delta 1)) ξ).re
        (by rw [@norm_sq_eq_re_inner ℂ E0 _ _ instIPS]; exact (hsesq_self ⟨a, ha⟩).1)
    have hyosida : ((n : ℂ) • ((1 : H →L[ℂ] H) - (n : ℂ) • conjJ A)) (delta 1) =
        (n : ℂ) • (conjJ A ξ) :=
      @ry_yosida_id E0 instNACG instIPS j0 (fun g => ⟨leftReg g, leftReg_mem g⟩) ξ hJξ n
        (fun g => by change leftReg g (delta 1) = delta g; rw [leftReg_delta, mul_one])
        (fun g c => by
          change sesq ⟨leftReg g, leftReg_mem g⟩ ⟨c.op, c.mem⟩ =
            (n : ℂ) * inner ℂ (delta g) (c.op (delta 1)) + inner ℂ (leftReg g ξ) (c.op (delta 1))
          dsimp only [sesq]
          rw [leftReg_delta, mul_one, clm_mul_apply, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right])
        hA_comm hA_SA
    exact ⟨A, hA_comm, hA_SA, hA_nonneg, hA_upper, hnA_norm, hA_rate, hyosida⟩
  -- Assemble the approximating sequence `u k = D_{k+1} (delta 1) = (star B_k * B_k) (delta 1)`.
/-- Direct Riesz-Yosida sequence showing `ξ ∈ closure {(star B * B) δ₁ | B ∈ groupVN}`. -/
private lemma exists_pos_approx_of_mem_stdCone {ξ : H} (hξ : ξ ∈ stdCone) :
    ∃ u : ℕ → H, (∀ k : ℕ, ∃ B ∈ groupVN, u k = (star B * B) (delta 1)) ∧
      Tendsto u atTop (𝓝 ξ) := by
  have hJξ : modJ ξ = ξ := modJ_fix_of_mem_stdCone hξ
  choose A hA_comm hA_SA hA_nn hA_up hnA_norm hA_rate hyosida using
    fun k : ℕ => ry_operator hξ (k + 1) (Nat.succ_pos k)
  refine ⟨fun k => (((k + 1 : ℕ) : ℂ) • (1 - ((k + 1 : ℕ) : ℂ) • conjJ (A k))) (delta 1),
    fun k => ?_, ?_⟩
  · set n : ℕ := k + 1
    set C : H →L[ℂ] H := conjJ (A k)
    have hCM : C ∈ groupVN := by
      obtain ⟨b, hb, hbA⟩ := mem_commutant_groupVN_iff.mp (hA_comm k)
      dsimp only [C]; rwa [hbA, conjJ_invol]
    set D : H →L[ℂ] H := (n : ℂ) • (1 - (n : ℂ) • C)
    have hDM : D ∈ groupVN :=
      groupVN.toStarSubalgebra.smul_mem
        (sub_mem groupVN.one_mem' (groupVN.toStarSubalgebra.smul_mem hCM (n : ℂ))) (n : ℂ)
    have hD_nn : 0 ≤ D := by
      have hCSA : IsSelfAdjoint C := by rw [IsSelfAdjoint, ← conjJ_star, (hA_SA k).star_eq]
      have hDSA : IsSelfAdjoint D := by
        rw [IsSelfAdjoint]; dsimp only [D]
        rw [star_smul, star_sub, star_one, star_smul, Complex.star_def, Complex.conj_natCast,
          hCSA.star_eq]
      have hD_re : ∀ w : H, 0 ≤ (inner ℂ (D w) w).re := fun w => by
        have hC_in : inner ℂ w (C w) = inner ℂ (modJ w) (A k (modJ w)) := by
          dsimp only [C]; rw [conjJ_apply]
          calc inner ℂ w (modJ (A k (modJ w)))
              = inner ℂ (modJ (modJ w)) (modJ (A k (modJ w))) := by rw [modJ_invol]
            _ = inner ℂ (A k (modJ w)) (modJ w) := inner_modJ _ _
            _ = inner ℂ (modJ w) (A k (modJ w)) := by
                  rw [← ContinuousLinearMap.adjoint_inner_right,
                    ← ContinuousLinearMap.star_eq_adjoint, (hA_SA k).star_eq]
        have hsym : (inner ℂ (D w) w).re = (inner ℂ w (D w)).re := by
          rw [← inner_conj_symm, Complex.conj_re]
        have hval : (inner ℂ (D w) w).re =
            (n : ℝ) * (‖w‖ ^ 2 - (n : ℝ) * (inner ℂ (modJ w) (A k (modJ w))).re) := by
          rw [hsym]
          change (inner ℂ w (((n : ℂ) • ((1 : H →L[ℂ] H) - (n : ℂ) • C)) w)).re = _
          rw [clm_smul_apply, clm_sub_apply, clm_one_apply, clm_smul_apply,
            inner_smul_right, inner_sub_right, inner_smul_right, inner_self_eq_ofReal_norm_sq, hC_in,
            ← Complex.ofReal_natCast, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re,
            Complex.re_ofReal_mul]
        have hup := hA_up k (modJ w)
        rw [LinearIsometryEquiv.norm_map] at hup
        rw [hval]
        exact mul_nonneg (Nat.cast_nonneg n) (by linarith)
      exact (ContinuousLinearMap.nonneg_iff_isPositive D).mpr
        ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hDSA), fun w => by
          rw [ContinuousLinearMap.reApplyInnerSelf_apply]; exact hD_re w⟩
    obtain ⟨B, hBM, hB_sq⟩ := sqrt_mem_vn groupVN hDM hD_nn
    exact ⟨B, hBM, by rw [hB_sq]⟩
  · -- Prove `((k+1) • conjJ (A k)) ξ → ξ` in norm!
    simp_rw [hyosida]
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Approximate `ξ` within `ε / 3` by `a (delta 1)` with `a ∈ groupVN` (finite combination of `leftReg g`)!
    have hdense_M : ∃ a ∈ groupVN, ‖ξ - a (delta 1)‖ < ε / 3 := by
      have hsum : HasSum (fun g : G => lp.single 2 g (ξ g)) ξ := lp.hasSum_single (by norm_num) ξ
      have hev := (tendsto_nhds.mp hsum) (Metric.ball ξ (ε / 3)) Metric.isOpen_ball
        (Metric.mem_ball_self (by linarith))
      obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp hev
      refine ⟨∑ g ∈ F, ξ g • leftReg g,
        sum_mem fun g _ => groupVN.toStarSubalgebra.smul_mem (leftReg_mem g) (ξ g), ?_⟩
      have heq : (∑ g ∈ F, ξ g • leftReg g) (delta 1) = ∑ g ∈ F, lp.single 2 g (ξ g) := by
        simp only [clm_sum_apply, clm_smul_apply,
          leftReg_delta, mul_one]
        refine Finset.sum_congr rfl fun g _ => lp.ext (funext fun x => ?_)
        by_cases hx : x = g
        · subst hx; simp [delta, lp.single_apply]
        · simp [delta, lp.single_apply, hx]
      rw [heq, ← dist_eq_norm, dist_comm]
      exact Metric.mem_ball.mp (hF F le_rfl)
    obtain ⟨a, haM, ha_close⟩ := hdense_M
    set K0 : ℝ := (inner ℂ ((star (star a) * star a) (delta 1)) ξ).re
    have hK0_nn : 0 ≤ K0 := (hξ (star a) (star_mem haM)).1
    obtain ⟨N, hN⟩ := exists_nat_gt (K0 / (ε / 3) ^ 2)
    refine ⟨N, fun k hk => ?_⟩
    rw [dist_eq_norm]
    have hrewrite : ((k + 1 : ℕ) : ℂ) • conjJ (A k) ξ - ξ =
        modJ (((k + 1 : ℕ) : ℂ) • A k (ξ - star a (delta 1))) +
        modJ (((k + 1 : ℕ) : ℂ) • A k (star a (delta 1)) - star a (delta 1)) +
        (a (delta 1) - ξ) := by
      have hmod_a : modJ (star a (delta 1)) = a (delta 1) := by
        rw [star_apply_delta_one haM, modJ_invol]
      have h1 : ((k + 1 : ℕ) : ℂ) • conjJ (A k) ξ =
          modJ (((k + 1 : ℕ) : ℂ) • A k ξ) := by
        rw [conjJ_apply, hJξ, LinearIsometryEquiv.map_smulₛₗ, Complex.conj_natCast]
      rw [h1, map_sub (A k), smul_sub, map_sub modJ, map_sub modJ, hmod_a]
      abel
    rw [hrewrite]
    have ht1 : ‖modJ (((k + 1 : ℕ) : ℂ) • A k (ξ - star a (delta 1)))‖ < ε / 3 := by
      rw [LinearIsometryEquiv.norm_map]
      have heq_n : ‖ξ - star a (delta 1)‖ = ‖ξ - a (delta 1)‖ := by
        rw [star_apply_delta_one haM]
        conv_lhs => rw [← hJξ, ← map_sub modJ, LinearIsometryEquiv.norm_map]
      exact (hnA_norm k _).trans_lt (heq_n.symm ▸ ha_close)
    have ht2 : ‖modJ (((k + 1 : ℕ) : ℂ) • A k (star a (delta 1)) - star a (delta 1))‖ < ε / 3 := by
      rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
      set v2 : H := star a (delta 1) - ((k + 1 : ℕ) : ℂ) • A k (star a (delta 1))
      have hr : ‖v2‖ ^ 2 ≤ K0 / ((k + 1 : ℕ) : ℝ) := hA_rate k (star a) (star_mem haM)
      have hlt_sq : K0 / ((k + 1 : ℕ) : ℝ) < (ε / 3) ^ 2 := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k))]
        have hNk : K0 / (ε / 3) ^ 2 < ((k + 1 : ℕ) : ℝ) :=
          hN.trans (Nat.cast_lt.mpr (by omega))
        rw [div_lt_iff₀ (by positivity)] at hNk
        linarith
      have hsq : ‖v2‖ ^ 2 < (ε / 3) ^ 2 := lt_of_le_of_lt hr hlt_sq
      nlinarith [norm_nonneg v2]
    have ht3 : ‖a (delta 1) - ξ‖ < ε / 3 := by rwa [norm_sub_rev]
    set w1 : H := modJ (((k + 1 : ℕ) : ℂ) • A k (ξ - star a (delta 1)))
    set w2 : H := modJ (((k + 1 : ℕ) : ℂ) • A k (star a (delta 1)) - star a (delta 1))
    set w3 : H := a (delta 1) - ξ
    have htri : ‖w1 + w2 + w3‖ ≤ ‖w1‖ + ‖w2‖ + ‖w3‖ :=
      (norm_add_le (w1 + w2) w3).trans (by linarith [norm_add_le w1 w2])
    linarith

private lemma stdCone_self_dual :
    stdCone = {η : H | ∀ ξ ∈ stdCone, 0 ≤ (inner ℂ ξ η).re ∧ (inner ℂ ξ η).im = 0} := by
  ext η; constructor
  · intro hη ξ hξ
    obtain ⟨u, hu_pos, hu_lim⟩ := exists_pos_approx_of_mem_stdCone hξ
    have hlim : Tendsto (fun k => inner ℂ (u k) η) atTop (𝓝 (inner ℂ ξ η)) :=
      Filter.Tendsto.inner hu_lim tendsto_const_nhds
    have hre : ∀ k, 0 ≤ (inner ℂ (u k) η).re := fun k => by
      obtain ⟨B, hBM, hB⟩ := hu_pos k; rw [hB]; exact (hη B hBM).1
    have him : ∀ k, (inner ℂ (u k) η).im = 0 := fun k => by
      obtain ⟨B, hBM, hB⟩ := hu_pos k; rw [hB]; exact (hη B hBM).2
    exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall hre),
      tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hlim)
        (tendsto_const_nhds.congr fun k => (him k).symm)⟩
  · intro h a ha
    exact h ((star a * a) (delta 1)) (pos_vec_mem_stdCone ha)

private lemma groupVN_isStandardL2 : IsStandardL2Representation groupVN tau := by
  refine ⟨⟨modJ, stdCone, modJ_invol, stdCone_self_dual, ?_, ?_,
    fun ξ hξ => modJ_fix_of_mem_stdCone hξ, ?_⟩, delta 1, fun _ => rfl, ?_⟩
  · intro a
    rw [mem_commutant_groupVN_iff]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, fun ξ => by rw [h]; rfl⟩,
      fun ⟨b, hb, h⟩ => ⟨b, hb, ContinuousLinearMap.ext h⟩⟩
  · intro c hc hc' ξ
    obtain ⟨z, rfl⟩ := groupVN_isFactor c hc hc'
    rw [clm_smul_apply, clm_one_apply, LinearIsometryEquiv.map_smulₛₗ, modJ_invol,
      star_smul, star_one, clm_smul_apply, clm_one_apply]; rfl
  · intro a ha ξ hξ b hb
    have hJξ : modJ ξ = ξ := modJ_fix_of_mem_stdCone hξ
    have heq : inner ℂ ((star b * b) (delta 1)) (a (modJ (a (modJ ξ)))) =
        inner ℂ ((star (b * a) * (b * a)) (delta 1)) ξ := by
      change inner ℂ ((star b * b) (delta 1)) ((a * conjJ a) ξ) = _
      have hstep : (star (a * conjJ a)) ((star b * b) (delta 1)) =
          (star (b * a) * (b * a)) (delta 1) := by
        have h1 : (conjJ (star a) * (star b * b)) (delta 1) = ((star b * b) * a) (delta 1) := by
          rw [← groupVN_comm_conjJ (mul_mem (star_mem hb) hb) (star_mem ha),
            clm_mul_apply, conjJ_apply_delta_one (star_mem ha), star_star, ← clm_mul_apply]
        calc (star (a * conjJ a)) ((star b * b) (delta 1))
            = (star a * (conjJ (star a) * (star b * b))) (delta 1) := by
                rw [star_mul, ← conjJ_star, ← groupVN_comm_conjJ (star_mem ha) (star_mem ha),
                  ← clm_mul_apply, mul_assoc]
          _ = (star a * ((star b * b) * a)) (delta 1) := by
                rw [clm_mul_apply, h1, ← clm_mul_apply]
          _ = (star (b * a) * (b * a)) (delta 1) := by
                simp only [star_mul, mul_assoc]
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hstep]
    rw [heq]
    exact hξ (b * a) (mul_mem hb ha)
  · intro ξ
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hsum : HasSum (fun g : G => lp.single 2 g (ξ g)) ξ := lp.hasSum_single (by norm_num) ξ
    have hev := (tendsto_nhds.mp hsum) (Metric.ball ξ ε) Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp hev
    refine ⟨_, ⟨⟨∑ g ∈ F, ξ g • leftReg g,
      sum_mem fun g _ => groupVN.toStarSubalgebra.smul_mem (leftReg_mem g) (ξ g)⟩, rfl⟩, ?_⟩
    have heq : (∑ g ∈ F, ξ g • leftReg g) (delta 1) = ∑ g ∈ F, lp.single 2 g (ξ g) := by
      simp only [clm_sum_apply, clm_smul_apply,
        leftReg_delta, mul_one]
      refine Finset.sum_congr rfl fun g _ => lp.ext (funext fun x => ?_)
      by_cases hx : x = g
      · subst hx; simp [delta, lp.single_apply]
      · simp [delta, lp.single_apply, hx]
    have hball : dist (∑ g ∈ F, lp.single 2 g (ξ g)) ξ < ε := Metric.mem_ball.mp (hF F le_rfl)
    rw [← heq, dist_comm] at hball
    exact hball

/-! ### 5. The corner `P M P` on `P L²(M, τ)` is NOT in standard form -/

private def s1 : G := gSwap 0 1 * gSwap 2 3
private def s2 : G := gSwap 0 2 * gSwap 1 3
private def s3 : G := gSwap 0 3 * gSwap 1 2
private def u12 : G := gSwap 1 2
private def u13 : G := gSwap 1 3

private lemma perm4_eq {g h : G}
    (h0 : g.1 0 = h.1 0) (h1 : g.1 1 = h.1 1) (h2 : g.1 2 = h.1 2) (h3 : g.1 3 = h.1 3)
    (hge : ∀ k : ℕ, 4 ≤ k → g.1 k = k ∧ h.1 k = k) : g = h := by
  refine Subtype.ext (Equiv.ext fun k => ?_)
  rcases lt_or_ge k 4 with hlt | hk
  · interval_cases k <;> assumption
  · rw [(hge k hk).1, (hge k hk).2]

private lemma klein_rels :
    s1 * s1 = 1 ∧ s2 * s2 = 1 ∧ s3 * s3 = 1 ∧
    s1 * s2 = s3 ∧ s2 * s1 = s3 ∧ s1 * s3 = s2 ∧ s3 * s1 = s2 ∧ s2 * s3 = s1 ∧ s3 * s2 = s1 ∧
    u12 * u12 = 1 ∧ u13 * u13 = 1 ∧
    u12 * s1 * u12 = s2 ∧ u12 * s2 * u12 = s1 ∧ u12 * s3 * u12 = s3 ∧
    u13 * s1 * u13 = s3 ∧ u13 * s3 * u13 = s1 ∧ u13 * s2 * u13 = s2 ∧
    s1 ≠ 1 := by
  have fix4 : ∀ k : ℕ, 4 ≤ k →
      s1.1 k = k ∧ s2.1 k = k ∧ s3.1 k = k ∧ u12.1 k = k ∧ u13.1 k = k := fun k hk => by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s1, s2, s3, u12, u13, gSwap, Equiv.swap_apply_of_ne_of_ne,
        show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega, show k ≠ 3 by omega]
  have mk_eq : ∀ a b : G,
      (∀ k, 4 ≤ k → a.1 k = k ∧ b.1 k = k) →
      a.1 0 = b.1 0 → a.1 1 = b.1 1 → a.1 2 = b.1 2 → a.1 3 = b.1 3 → a = b :=
    fun a b hg h0 h1 h2 h3 => perm4_eq h0 h1 h2 h3 hg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try (refine mk_eq _ _ (fun k hk => by
           rcases fix4 k hk with ⟨f1, f2, f3, fu2, fu3⟩
           simp [f1, f2, f3, fu2, fu3]) ?_ ?_ ?_ ?_ <;>
         norm_num [s1, s2, s3, u12, u13, gSwap, Equiv.swap_apply_def])
  · intro h
    have := congr_arg (fun g : G => g.1 0) h
    norm_num [s1, gSwap, Equiv.swap_apply_def] at this

private def projP : H →L[ℂ] H := (1 / 2 : ℂ) • (1 + leftReg s1)

private lemma projP_mem : projP ∈ groupVN :=
  groupVN.toStarSubalgebra.smul_mem (add_mem groupVN.one_mem' (leftReg_mem s1)) _

private lemma projP_isStarProj : IsStarProjection projP := by
  have hs1_sq : leftReg s1 * leftReg s1 = 1 := by
    rw [← leftReg_mul, klein_rels.1, leftReg_one]
  have hs1_st : star (leftReg s1) = leftReg s1 := by
    rw [star_leftReg, inv_eq_of_mul_eq_one_right klein_rels.1]
  refine ⟨?_, ?_⟩
  · change projP * projP = projP
    simp only [projP, smul_mul_smul, add_mul, mul_add, one_mul, mul_one, hs1_sq, smul_add]
    module
  · rw [IsSelfAdjoint]; simp [projP, star_smul, hs1_st]

private lemma tau_projP : inner ℂ (delta 1) (projP (delta 1)) = (1 / 2 : ℂ) := by
  have hs1_0 : inner ℂ (delta 1) (leftReg s1 (delta 1)) = 0 := by
    rw [leftReg_delta, mul_one, inner_delta_left, delta, lp.single_apply,
      Pi.single_eq_of_ne klein_rels.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm]
  dsimp only [projP]; rw [clm_smul_apply, clm_add_apply, clm_one_apply, inner_smul_right, inner_add_right, hs1_0, inner_self_eq_ofReal_norm_sq, norm_delta]; norm_num

private lemma projP_ne_zero : projP ≠ 0 := fun h => by
  have := tau_projP; rw [h] at this; norm_num at this

private abbrev KP := projSubspace projP

private lemma mem_KP_iff (ξ : H) : ξ ∈ KP ↔ projP ξ = ξ := by
  constructor
  · rintro ⟨η, rfl⟩
    exact congr_fun (congr_arg DFunLike.coe projP_isStarProj.isIdempotentElem.eq) η
  · intro h; exact ⟨ξ, h⟩

private instance instCompleteKP : CompleteSpace KP := by
  have hcl : IsClosed (KP : Set H) := by
    have heq : (KP : Set H) = {ξ : H | projP ξ = ξ} := Set.ext mem_KP_iff
    rw [heq]; exact isClosed_eq projP.continuous continuous_id
  exact hcl.completeSpace_coe

/-- Projection `piP : H →L[ℂ] KP` and inclusion `iotaP : KP →L[ℂ] H`. -/
private def piP : H →L[ℂ] KP :=
  projP.codRestrict KP fun ξ => ⟨ξ, rfl⟩

private def iotaP : KP →L[ℂ] H := KP.subtypeL

private lemma iotaP_piP : iotaP.comp piP = projP := rfl
private lemma piP_iotaP : piP.comp iotaP = ContinuousLinearMap.id ℂ KP := by
  refine ContinuousLinearMap.ext fun ξ => Subtype.ext ((mem_KP_iff ξ.1).mp ξ.2)

private lemma star_iotaP_piP (b : KP →L[ℂ] KP) :
    star (iotaP.comp (b.comp piP)) = iotaP.comp ((star b).comp piP) := by
  refine ContinuousLinearMap.ext fun ξ => ext_by_delta fun x => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  simp only [ContinuousLinearMap.comp_apply, iotaP, Submodule.subtypeL_apply]
  have h1 : inner ℂ (b (piP (delta x))) (piP ξ) = inner ℂ (b (piP (delta x))).1 ξ := by
    change inner ℂ (b (piP (delta x))).1 (projP ξ) = _
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      projP_isStarProj.isSelfAdjoint.star_eq, (mem_KP_iff _).mp (b (piP (delta x))).2]
  have h2 : inner ℂ (piP (delta x)) ((star b) (piP ξ)) =
      inner ℂ (delta x) ((star b) (piP ξ)).1 := by
    change inner ℂ (projP (delta x)) ((star b) (piP ξ)).1 = _
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      projP_isStarProj.isSelfAdjoint.star_eq, (mem_KP_iff _).mp ((star b) (piP ξ)).2]
  rw [← h1, ← h2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private def compressP (a : H →L[ℂ] H) : KP →L[ℂ] KP :=
  piP.comp (a.comp iotaP)

private def liftP (b : KP →L[ℂ] KP) : H →L[ℂ] H :=
  iotaP.comp (b.comp piP)

private lemma compressP_restricts {a : H →L[ℂ] H} (ha : projP * a = a) :
    RestrictsTo projP a (compressP a) := fun ξ => by
  change projP (a ξ.1) = a ξ.1
  exact congr_fun (congr_arg DFunLike.coe ha) ξ.1

/-- Right action `rhoP y = compressP (conjJ y)` of `groupVN` on `KP = P(H)`. -/
private def rhoP (y : H →L[ℂ] H) : KP →L[ℂ] KP := compressP (conjJ y)

private lemma rhoP_val {y : H →L[ℂ] H} (hy : y ∈ groupVN) (ξ : KP) :
    (rhoP y ξ : H) = conjJ y ξ.1 := by
  change projP (conjJ y ξ.1) = conjJ y ξ.1
  rw [← clm_mul_apply, groupVN_comm_conjJ projP_mem hy,
    clm_mul_apply, (mem_KP_iff ξ.1).mp ξ.2]

private lemma rhoP_mul {y₁ y₂ : H →L[ℂ] H} (h₁ : y₁ ∈ groupVN) (h₂ : y₂ ∈ groupVN) :
    rhoP (y₁ * y₂) = rhoP y₁ * rhoP y₂ := by
  refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
  change (rhoP (y₁ * y₂) ξ : H) = (rhoP y₁ (rhoP y₂ ξ) : H)
  rw [rhoP_val (mul_mem h₁ h₂), rhoP_val h₁, rhoP_val h₂, conjJ_mul]; rfl

private lemma rhoP_star {y : H →L[ℂ] H} (hy : y ∈ groupVN) :
    rhoP (star y) = star (rhoP y) := by
  refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
  refine ext_inner_left ℂ fun η => ?_
  have h1 : inner ℂ η ((star (rhoP y) ξ : KP) : H) =
      inner ℂ (piP η) (star (rhoP y) ξ) := by
    change inner ℂ η ((star (rhoP y) ξ : KP) : H) =
      inner ℂ (projP η) ((star (rhoP y) ξ : KP) : H)
    conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, projP_isStarProj.isSelfAdjoint.star_eq,
      (mem_KP_iff _).mp (star (rhoP y) ξ).2]
  rw [h1, ContinuousLinearMap.star_eq_adjoint (rhoP y), ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ η (rhoP (star y) ξ : H) = inner ℂ (rhoP y (piP η) : H) ξ.1
  rw [rhoP_val (star_mem hy), rhoP_val hy, conjJ_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (conjJ y η) ξ.1 = inner ℂ (conjJ y (projP η)) ξ.1
  have hcomm : conjJ y (projP η) = projP (conjJ y η) :=
    (congr_fun (congr_arg DFunLike.coe (groupVN_comm_conjJ projP_mem hy)) η).symm
  rw [hcomm, ← projP_isStarProj.isSelfAdjoint.star_eq,
    ContinuousLinearMap.star_eq_adjoint projP, ContinuousLinearMap.adjoint_inner_left,
    (mem_KP_iff ξ.1).mp ξ.2]

/-- The corner von Neumann algebra `cornerN = P M P` on `KP = P(H)` and its commutant `rhoP '' M`. -/
private lemma klein_partial_isometries :
    ∃ w : Fin 3 → H →L[ℂ] H,
      (∀ i, w i ∈ groupVN) ∧
      (∀ i, w i * projP = w i) ∧
      (∑ i : Fin 3, w i * star (w i) = 1) ∧
      (w 0 = projP ∧ star (w 0) * projP = projP ∧ star (w 1) * projP = 0 ∧ star (w 2) * projP = 0) := by
  -- Klein-four partial isometries `w1 = projP`, `w2 = leftReg u12 * e1`, `w3 = leftReg u13 * e1`
  rcases klein_rels with
    ⟨hs11, hs22, hs33, hs12, hs21, hs13, hs31, hs23, hs32, hu22, hu33,
     hu2s1, hu2s2, hu2s3, hu3s1, hu3s3, hu3s2, _⟩
  let L1 := leftReg s1; let L2 := leftReg s2; let L3 := leftReg s3
  let U2 := leftReg u12; let U3 := leftReg u13
  have hL1_st : star L1 = L1 := by rw [star_leftReg, inv_eq_of_mul_eq_one_right hs11]
  have hL2_st : star L2 = L2 := by rw [star_leftReg, inv_eq_of_mul_eq_one_right hs22]
  have hL3_st : star L3 = L3 := by rw [star_leftReg, inv_eq_of_mul_eq_one_right hs33]
  have hU2_st : star U2 = U2 := by rw [star_leftReg, inv_eq_of_mul_eq_one_right hu22]
  have hU3_st : star U3 = U3 := by rw [star_leftReg, inv_eq_of_mul_eq_one_right hu33]
  let e1 : H →L[ℂ] H := (1 / 4 : ℂ) • (1 + L1 - L2 - L3)
  let e2 : H →L[ℂ] H := (1 / 4 : ℂ) • (1 - L1 + L2 - L3)
  let e3 : H →L[ℂ] H := (1 / 4 : ℂ) • (1 - L1 - L2 + L3)
  have he1M : e1 ∈ groupVN := groupVN.toStarSubalgebra.smul_mem
    (sub_mem (sub_mem (add_mem groupVN.one_mem' (leftReg_mem s1)) (leftReg_mem s2))
      (leftReg_mem s3)) _
  have he1_SA : star e1 = e1 := by simp [e1, star_smul, hL1_st, hL2_st, hL3_st]
  have he1_idem : e1 * e1 = e1 := by
    simp only [e1, smul_mul_smul, sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one,
      L1, L2, L3, ← leftReg_mul, hs11, hs22, hs33, hs12, hs21, hs13, hs31, hs23, hs32, leftReg_one]
    module
  have hPe1 : projP * e1 = e1 := by
    simp only [projP, e1, smul_mul_smul, add_mul, one_mul, mul_sub, mul_add, mul_one,
      L1, L2, L3, ← leftReg_mul, hs11, hs12, hs13, leftReg_one]
    module
  have he1P : e1 * projP = e1 := by
    have := congr_arg star hPe1
    simpa [he1_SA, projP_isStarProj.isSelfAdjoint.star_eq] using this
  have hU2_conj : U2 * e1 * U2 = e2 := by
    have c1 : U2 * L1 * U2 = L2 := by simp only [U2, L1, L2, ← leftReg_mul, hu2s1]
    have c2 : U2 * L2 * U2 = L1 := by simp only [U2, L1, L2, ← leftReg_mul, hu2s2]
    have c3 : U2 * L3 * U2 = L3 := by simp only [U2, L3, ← leftReg_mul, hu2s3]
    have c0 : U2 * U2 = 1 := by simp only [U2, ← leftReg_mul, hu22, leftReg_one]
    simp only [e1, e2, mul_smul_comm, smul_mul_assoc, mul_sub, mul_add, sub_mul, add_mul,
      mul_one, c0, c1, c2, c3]
    module
  have hU3_conj : U3 * e1 * U3 = e3 := by
    have c1 : U3 * L1 * U3 = L3 := by simp only [U3, L1, L3, ← leftReg_mul, hu3s1]
    have c2 : U3 * L2 * U3 = L2 := by simp only [U3, L2, ← leftReg_mul, hu3s2]
    have c3 : U3 * L3 * U3 = L1 := by simp only [U3, L1, L3, ← leftReg_mul, hu3s3]
    have c0 : U3 * U3 = 1 := by simp only [U3, ← leftReg_mul, hu33, leftReg_one]
    simp only [e1, e3, mul_smul_comm, smul_mul_assoc, mul_sub, mul_add, sub_mul, add_mul,
      mul_one, c0, c1, c2, c3]
    module
  have hpart : projP + e2 + e3 = 1 := by
    simp only [projP, e2, e3]; module
  have he2P : e2 * projP = 0 := by
    simp only [e2, projP, smul_mul_smul, mul_add, mul_one, sub_mul, add_mul, one_mul,
      L1, L2, L3, ← leftReg_mul, hs11, hs21, hs31, leftReg_one]
    module
  have he3P : e3 * projP = 0 := by
    simp only [e3, projP, smul_mul_smul, mul_add, mul_one, sub_mul, add_mul, one_mul,
      L1, L2, L3, ← leftReg_mul, hs11, hs21, hs31, leftReg_one]
    module
  let w : Fin 3 → H →L[ℂ] H := ![projP, U2 * e1, U3 * e1]
  have hwM : ∀ i : Fin 3, w i ∈ groupVN := fun i => by
    fin_cases i
    · exact projP_mem
    · exact mul_mem (leftReg_mem u12) he1M
    · exact mul_mem (leftReg_mem u13) he1M
  have hwP : ∀ i : Fin 3, w i * projP = w i := fun i => by
    fin_cases i
    · exact projP_isStarProj.isIdempotentElem.eq
    · simp [w, mul_assoc, he1P]
    · simp [w, mul_assoc, he1P]
  have hPsw : ∀ i : Fin 3, projP * star (w i) = star (w i) := fun i => by
    have := congr_arg star (hwP i)
    simpa [projP_isStarProj.isSelfAdjoint.star_eq] using this
  have hw_sum : ∑ i : Fin 3, w i * star (w i) = 1 := by
    rw [Fin.sum_univ_three]
    have h0 : w 0 * star (w 0) = projP := by
      simp [w, projP_isStarProj.isSelfAdjoint.star_eq, projP_isStarProj.isIdempotentElem.eq]
    have h1 : w 1 * star (w 1) = e2 := by
      change U2 * e1 * star (U2 * e1) = e2
      rw [star_mul, he1_SA, hU2_st]
      calc U2 * e1 * (e1 * U2) = U2 * (e1 * e1) * U2 := by simp only [mul_assoc]
        _ = e2 := by rw [he1_idem, hU2_conj]
    have h2 : w 2 * star (w 2) = e3 := by
      change U3 * e1 * star (U3 * e1) = e3
      rw [star_mul, he1_SA, hU3_st]
      calc U3 * e1 * (e1 * U3) = U3 * (e1 * e1) * U3 := by simp only [mul_assoc]
        _ = e3 := by rw [he1_idem, hU3_conj]
    rw [h0, h1, h2, hpart]
  have hsw_P : w 0 = projP ∧ star (w 0) * projP = projP ∧ star (w 1) * projP = 0 ∧ star (w 2) * projP = 0 := by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · simp [w, projP_isStarProj.isSelfAdjoint.star_eq, projP_isStarProj.isIdempotentElem.eq]
    · change star (U2 * e1) * projP = 0
      rw [star_mul, he1_SA, hU2_st]
      have hU22 : U2 * U2 = 1 := by simp only [U2, ← leftReg_mul, hu22, leftReg_one]
      calc e1 * U2 * projP = U2 * (U2 * e1 * U2) * projP := by simp [← mul_assoc, hU22]
        _ = U2 * (e2 * projP) := by rw [hU2_conj, mul_assoc]
        _ = 0 := by rw [he2P, mul_zero]
    · change star (U3 * e1) * projP = 0
      rw [star_mul, he1_SA, hU3_st]
      have hU33 : U3 * U3 = 1 := by simp only [U3, ← leftReg_mul, hu33, leftReg_one]
      calc e1 * U3 * projP = U3 * (U3 * e1 * U3) * projP := by simp [← mul_assoc, hU33]
        _ = U3 * (e3 * projP) := by rw [hU3_conj, mul_assoc]
        _ = 0 := by rw [he3P, mul_zero]
  exact ⟨w, hwM, hwP, hw_sum, hsw_P⟩

private lemma corner_exists_and_commutant :
    ∃ N : VonNeumannAlgebra KP,
      IsCornerVN groupVN projP N ∧
      (∀ t : KP →L[ℂ] KP, t ∈ N.commutant ↔ ∃ y ∈ groupVN, t = rhoP y) ∧
      Function.Injective (fun y : groupVN => rhoP y.1) := by
  obtain ⟨w, hwM, hwP, hw_sum, hsw_P⟩ := klein_partial_isometries
  have hPsw : ∀ i : Fin 3, projP * star (w i) = star (w i) := fun i => by
    simpa [projP_isStarProj.isSelfAdjoint.star_eq] using congr_arg star (hwP i)
  have hp2 : ∀ u : H, projP (projP u) = projP u := fun u =>
    congr_fun (congr_arg DFunLike.coe projP_isStarProj.isIdempotentElem.eq) u
  -- Define `N := (StarSubalgebra.centralizer ℂ (Set.range (fun y : groupVN => rhoP y.1)))`!
  let S_comm : Set (KP →L[ℂ] KP) := {t | ∃ y ∈ groupVN, t = rhoP y}
  let N : VonNeumannAlgebra KP :=
    { toStarSubalgebra :=
        { carrier := {b | ∃ a ∈ groupVN, b = compressP (projP * a * projP)}
          mul_mem' := by
            rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
            refine ⟨projP * a₁ * projP * a₂,
              mul_mem (mul_mem (mul_mem projP_mem ha₁) projP_mem) ha₂, ?_⟩
            refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
            have hmul1 : ∀ b : H →L[ℂ] H, ∀ u : KP, (compressP (projP * b * projP) u : H) =
                projP (b (projP u.1)) := fun b u => by
              change projP ((projP * b * projP) u.1) = _
              simp only [clm_mul_apply]; rw [hp2]
            rw [clm_mul_apply, hmul1, hmul1, hmul1]
            simp only [clm_mul_apply]; rw [hp2, hp2]
          one_mem' := ⟨1, groupVN.one_mem', by
            refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
            exact ((mem_KP_iff ξ.1).mp ξ.2).symm.trans (by
              change projP ξ.1 = projP ((projP * 1 * projP) ξ.1)
              rw [mul_one, projP_isStarProj.isIdempotentElem.eq, hp2])⟩
          add_mem' := by
            rintro _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
            refine ⟨a₁ + a₂, add_mem ha₁ ha₂, ?_⟩
            refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
            simp [compressP, piP, iotaP, mul_add, add_mul]
          zero_mem' := ⟨0, groupVN.zero_mem', by refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_; simp [compressP, piP]⟩
          algebraMap_mem' := fun z => ⟨z • 1,
            groupVN.toStarSubalgebra.smul_mem groupVN.one_mem' z, by
              refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
              symm
              change projP ((projP * (z • 1) * projP) ξ.1) = z • ξ.1
              simp only [mul_smul_comm, smul_mul_assoc, mul_one,
                projP_isStarProj.isIdempotentElem.eq, clm_smul_apply, map_smul]
              rw [hp2, (mem_KP_iff ξ.1).mp ξ.2]⟩
          star_mem' := by
            rintro _ ⟨a, ha, rfl⟩
            refine ⟨star a, star_mem ha, ?_⟩
            have hlift : liftP (compressP (projP * a * projP)) = projP * a * projP := by
              refine ContinuousLinearMap.ext fun η => ?_
              change projP (projP (a (projP (projP η)))) = projP (a (projP η))
              have hp2 : ∀ u : H, projP (projP u) = projP u := fun u =>
                congr_fun (congr_arg DFunLike.coe projP_isStarProj.isIdempotentElem.eq) u
              rw [hp2, hp2]
            have hst := congr_arg star hlift
            dsimp only [liftP] at hst
            rw [star_iotaP_piP] at hst
            refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
            have h1 : projP ((star (compressP (projP * a * projP)) ξ : KP) : H) =
                projP (star a (projP ξ.1)) := by
              have h0 := congr_fun (congr_arg DFunLike.coe hst) ξ.1
              have hr : star (projP * a * projP) = projP * star a * projP := by
                simp [star_mul, mul_assoc, projP_isStarProj.isSelfAdjoint.star_eq]
              rw [hr] at h0
              have h0' : ((star (compressP (projP * a * projP)) (piP ξ.1) : KP) : H) =
                  projP (star a (projP ξ.1)) := h0
              have hpi_self : piP ξ.1 = ξ := Subtype.ext ((mem_KP_iff ξ.1).mp ξ.2)
              rw [hpi_self] at h0'
              rw [(mem_KP_iff _).mp (star (compressP (projP * a * projP)) ξ).2, h0']
            rw [(mem_KP_iff _).mp (star (compressP (projP * a * projP)) ξ).2] at h1
            exact (h1.trans (hp2 _).symm).trans (by
              change projP (projP (star a (projP ξ.1))) =
                (compressP (projP * star a * projP) ξ : H)
              rfl) }
      centralizer_centralizer' := by
        -- First show `centralizer N = S_comm`, then `centralizer S_comm ⊆ N`!
        have hcent1 : ∀ t : KP →L[ℂ] KP,
            (∀ a ∈ groupVN, compressP (projP * a * projP) * t =
              t * compressP (projP * a * projP)) ↔ t ∈ S_comm := by
          intro t; constructor
          · intro ht
            set T : H →L[ℂ] H := ∑ i : Fin 3, w i * liftP t * star (w i)
            have hT_comm : ∀ a ∈ groupVN, a * liftP t * projP = a * liftP t ∧
                ∀ i j : Fin 3, liftP t * (star (w i) * a * w j) =
                  (star (w i) * a * w j) * liftP t := by
              intro a ha
              refine ⟨ContinuousLinearMap.ext fun η => ?_, fun i j => ?_⟩
              · have hpi : piP (projP η) = piP η := Subtype.ext (hp2 η)
                dsimp only [liftP, clm_mul_apply, ContinuousLinearMap.comp_apply]
                rw [hpi]
              set c := star (w i) * a * w j
              have hcM : c ∈ groupVN := mul_mem (mul_mem (star_mem (hwM i)) ha) (hwM j)
              have hcP : projP * c * projP = c := by
                simp only [c, ← mul_assoc, hPsw i]
                simp only [mul_assoc, hwP j]
              have hcomm := (ht c hcM).symm
              refine ContinuousLinearMap.ext fun η => ?_
              have hval := congr_arg Subtype.val
                (congr_fun (congr_arg DFunLike.coe hcomm) (piP η))
              have hl : (liftP t * c) η = (t (compressP (projP * c * projP) (piP η))).1 := by
                rw [hcP]
                have hpc : projP * c = c := by
                  have h1 : projP * (projP * c * projP) = projP * c * projP := by
                    rw [← mul_assoc, ← mul_assoc, projP_isStarProj.isIdempotentElem.eq]
                  rwa [hcP] at h1
                change (t (piP (c η))).1 = (t (piP (c (projP η)))).1
                have hcp : c * projP = c := by rw [← hcP, mul_assoc, projP_isStarProj.isIdempotentElem.eq]
                rw [← clm_mul_apply c projP, hcp]
              have hr : (c * liftP t) η = (compressP (projP * c * projP) (t (piP η))).1 := by
                rw [hcP]
                have hpc : projP * c = c := by
                  have h1 : projP * (projP * c * projP) = projP * c * projP := by
                    rw [← mul_assoc, ← mul_assoc, projP_isStarProj.isIdempotentElem.eq]
                  rwa [hcP] at h1
                change c (t (piP η)).1 = projP (c (t (piP η)).1)
                rw [← clm_mul_apply, hpc]
              exact hl.trans (hval.trans hr.symm)
            have hTM' : T ∈ groupVN.commutant := by
              rw [VonNeumannAlgebra.mem_commutant_iff]
              intro a ha
              calc a * T = (∑ i : Fin 3, w i * star (w i)) * a *
                      (∑ j : Fin 3, w j * liftP t * star (w j)) := by rw [hw_sum, one_mul]
                _ = ∑ i : Fin 3, ∑ j : Fin 3,
                      w i * ((star (w i) * a * w j) * liftP t) * star (w j) := by
                      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                      exact Finset.sum_comm
                _ = ∑ i : Fin 3, ∑ j : Fin 3,
                      w i * (liftP t * (star (w i) * a * w j)) * star (w j) := by
                      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                      rw [(hT_comm a ha).2 i j]
                _ = (∑ i : Fin 3, w i * liftP t * star (w i)) * a *
                      (∑ j : Fin 3, w j * star (w j)) := by
                      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                      exact Finset.sum_comm
                _ = T * a := by rw [hw_sum, mul_one]
            obtain ⟨y, hyM, hTy⟩ := mem_commutant_groupVN_iff.mp hTM'
            have hT_eq : T = conjJ y := hTy
            refine ⟨y, hyM, ?_⟩
            refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
            rw [rhoP_val hyM, ← hT_eq]
            have hξP : projP ξ.1 = ξ.1 := (mem_KP_iff ξ.1).mp ξ.2
            symm; dsimp only [T]
            rw [← hξP, Fin.sum_univ_three]
            simp only [clm_add_apply]
            have s0 : (w 0 * liftP t * star (w 0)) (projP ξ.1) = (t ξ).1 := by
              rw [clm_mul_apply (w 0 * liftP t) (star (w 0)),
                ← clm_mul_apply (star (w 0)) projP ξ.1, hsw_P.2.1]
              change w 0 (t (piP (projP ξ.1))).1 = (t ξ).1
              have hpi : piP (projP ξ.1) = ξ := Subtype.ext (by change projP (projP ξ.1) = ξ.1; rw [hp2, hξP])
              rw [hsw_P.1, hpi, (mem_KP_iff _).mp (t ξ).2]
            have s1' : (w 1 * liftP t * star (w 1)) (projP ξ.1) = 0 := by
              rw [clm_mul_apply (w 1 * liftP t) (star (w 1)),
                ← clm_mul_apply (star (w 1)) projP ξ.1, hsw_P.2.2.1]; simp
            have s2' : (w 2 * liftP t * star (w 2)) (projP ξ.1) = 0 := by
              rw [clm_mul_apply (w 2 * liftP t) (star (w 2)),
                ← clm_mul_apply (star (w 2)) projP ξ.1, hsw_P.2.2.2]; simp
            rw [s0, s1', s2', add_zero, add_zero]
          · rintro ⟨y, hyM, rfl⟩ a ha
            refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
            have hPaP : projP * a * projP ∈ groupVN :=
              mul_mem (mul_mem projP_mem ha) projP_mem
            change projP ((projP * a * projP) (rhoP y ξ).1) =
              (rhoP y (compressP (projP * a * projP) ξ)).1
            rw [rhoP_val hyM, rhoP_val hyM]
            change projP ((projP * a * projP) (conjJ y ξ.1)) =
              conjJ y (projP ((projP * a * projP) ξ.1))
            have hidem : projP * (projP * a * projP) = projP * a * projP := by
              simp [← mul_assoc, projP_isStarProj.isIdempotentElem.eq]
            have h1 : projP ((projP * a * projP) (conjJ y ξ.1)) =
                ((projP * a * projP) * conjJ y) ξ.1 := by
              change (projP * (projP * a * projP)) (conjJ y ξ.1) = _; rw [hidem]; rfl
            have h2 : conjJ y (projP ((projP * a * projP) ξ.1)) =
                (conjJ y * (projP * a * projP)) ξ.1 := by
              change conjJ y ((projP * (projP * a * projP)) ξ.1) = _; rw [hidem]; rfl
            rw [h1, h2, groupVN_comm_conjJ hPaP hyM]
        refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
        intro b hb
        have hb' : ∀ y ∈ groupVN, rhoP y * b = b * rhoP y := fun y hy => by
          refine hb (rhoP y) ?_
          rintro _ ⟨a, ha, rfl⟩
          exact (hcent1 (rhoP y)).mpr ⟨y, hy, rfl⟩ a ha
        have hliftM : liftP b ∈ groupVN := by
          rw [← groupVN.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
          intro z hz
          obtain ⟨y, hy, rfl⟩ := mem_commutant_groupVN_iff.mp hz
          refine ContinuousLinearMap.ext fun η => ?_
          have h1 := congr_arg Subtype.val (congr_fun (congr_arg DFunLike.coe (hb' y hy)) (piP η))
          change (rhoP y (b (piP η)) : H) = (b (rhoP y (piP η)) : H) at h1
          rw [rhoP_val hy] at h1
          have hpi : piP (conjJ y η) = rhoP y (piP η) := Subtype.ext (by
            rw [rhoP_val hy]
            exact congr_fun (congr_arg DFunLike.coe (groupVN_comm_conjJ projP_mem hy)) η)
          change conjJ y (b (piP η) : H) = (b (piP (conjJ y η)) : H)
          rwa [hpi]
        refine ⟨liftP b, hliftM, ?_⟩
        refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
        have hξP : projP ξ.1 = ξ.1 := (mem_KP_iff ξ.1).mp ξ.2
        have hpi : piP ξ.1 = ξ := Subtype.ext hξP
        change (b ξ).1 = projP (projP ((b (piP (projP ξ.1))).1))
        rw [hξP, hpi, hp2, (mem_KP_iff _).mp (b ξ).2] }
  have hcorner : IsCornerVN groupVN projP N := by
    intro b; constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a, ha, compressP_restricts ?_⟩
      simp [← mul_assoc, projP_isStarProj.isIdempotentElem.eq]
    · rintro ⟨a, ha, hres⟩
      refine ⟨a, ha, ?_⟩
      refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
      rw [hres ξ]
      change projP (a (projP ξ.1)) = projP (projP (a (projP ξ.1)))
      rw [hp2]
  have hcomm : ∀ t : KP →L[ℂ] KP, t ∈ N.commutant ↔ ∃ y ∈ groupVN, t = rhoP y := by
    intro t
    rw [VonNeumannAlgebra.mem_commutant_iff]
    constructor
    · intro ht
      -- Reuse Klein-four lift
      set T : H →L[ℂ] H := ∑ i : Fin 3, w i * liftP t * star (w i)
      have hcell : ∀ a ∈ groupVN, ∀ i j : Fin 3,
          liftP t * (star (w i) * a * w j) = (star (w i) * a * w j) * liftP t := by
        intro a ha i j
        set c := star (w i) * a * w j
        have hcM : c ∈ groupVN := mul_mem (mul_mem (star_mem (hwM i)) ha) (hwM j)
        have hcP : projP * c * projP = c := by
          simp only [c, ← mul_assoc, hPsw i]; simp only [mul_assoc, hwP j]
        have hmemN : compressP (projP * c * projP) ∈ N := ⟨c, hcM, rfl⟩
        have hct := (ht _ hmemN).symm
        refine ContinuousLinearMap.ext fun η => ?_
        have hval := congr_arg Subtype.val (congr_fun (congr_arg DFunLike.coe hct) (piP η))
        have hpc : projP * c = c := by
                  have h1 : projP * (projP * c * projP) = projP * c * projP := by
                    rw [← mul_assoc, ← mul_assoc, projP_isStarProj.isIdempotentElem.eq]
                  rwa [hcP] at h1
        have hcp : c * projP = c := by rw [← hcP, mul_assoc, projP_isStarProj.isIdempotentElem.eq]
        rw [hcP] at hval
        change (t (piP (c η))).1 = c (t (piP η)).1
        have h1 : piP (c η) = compressP c (piP η) := Subtype.ext (by
          change projP (c η) = projP (c (projP η))
          rw [← clm_mul_apply c projP, hcp])
        have h2 : c (t (piP η)).1 = (compressP c (t (piP η))).1 := by
          change c (t (piP η)).1 = projP (c (t (piP η)).1)
          rw [← clm_mul_apply, hpc]
        rw [h1, h2]; exact hval
      have hTM' : T ∈ groupVN.commutant := by
        rw [VonNeumannAlgebra.mem_commutant_iff]
        intro a ha
        calc a * T = (∑ i : Fin 3, w i * star (w i)) * a *
                (∑ j : Fin 3, w j * liftP t * star (w j)) := by rw [hw_sum, one_mul]
          _ = ∑ i : Fin 3, ∑ j : Fin 3,
                w i * ((star (w i) * a * w j) * liftP t) * star (w j) := by
                simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = ∑ i : Fin 3, ∑ j : Fin 3,
                w i * (liftP t * (star (w i) * a * w j)) * star (w j) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hcell a ha i j]
          _ = (∑ i : Fin 3, w i * liftP t * star (w i)) * a *
                (∑ j : Fin 3, w j * star (w j)) := by
                simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
          _ = T * a := by rw [hw_sum, mul_one]
      obtain ⟨y, hyM, hTy⟩ := mem_commutant_groupVN_iff.mp hTM'
      refine ⟨y, hyM, ?_⟩
      refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
      rw [rhoP_val hyM, ← hTy]
      have hξP : projP ξ.1 = ξ.1 := (mem_KP_iff ξ.1).mp ξ.2
      have hpi : piP (projP ξ.1) = ξ := Subtype.ext (by change projP (projP ξ.1) = ξ.1; rw [hp2, hξP])
      symm; dsimp only [T]
      rw [← hξP, Fin.sum_univ_three, clm_add_apply, clm_add_apply]
      have s0 : (w 0 * liftP t * star (w 0)) (projP ξ.1) = (t ξ).1 := by
        rw [clm_mul_apply (w 0 * liftP t) (star (w 0)),
          ← clm_mul_apply (star (w 0)) projP ξ.1, hsw_P.2.1]
        change w 0 (t (piP (projP ξ.1))).1 = (t ξ).1
        rw [hsw_P.1, hpi, (mem_KP_iff _).mp (t ξ).2]
      have s1' : (w 1 * liftP t * star (w 1)) (projP ξ.1) = 0 := by
        rw [clm_mul_apply (w 1 * liftP t) (star (w 1)),
          ← clm_mul_apply (star (w 1)) projP ξ.1, hsw_P.2.2.1]; simp
      have s2' : (w 2 * liftP t * star (w 2)) (projP ξ.1) = 0 := by
        rw [clm_mul_apply (w 2 * liftP t) (star (w 2)),
          ← clm_mul_apply (star (w 2)) projP ξ.1, hsw_P.2.2.2]; simp
      rw [s0, s1', s2', add_zero, add_zero]
    · rintro ⟨y, hyM, rfl⟩ _ ⟨a, ha, rfl⟩
      refine ContinuousLinearMap.ext fun ξ => Subtype.ext ?_
      have hPaP : projP * a * projP ∈ groupVN := mul_mem (mul_mem projP_mem ha) projP_mem
      have hidem : projP * (projP * a * projP) = projP * a * projP := by
        simp [← mul_assoc, projP_isStarProj.isIdempotentElem.eq]
      change projP ((projP * a * projP) (rhoP y ξ).1) =
        (rhoP y (compressP (projP * a * projP) ξ)).1
      rw [rhoP_val hyM, rhoP_val hyM]
      change projP ((projP * a * projP) (conjJ y ξ.1)) =
        conjJ y (projP ((projP * a * projP) ξ.1))
      have h1 : projP ((projP * a * projP) (conjJ y ξ.1)) = ((projP * a * projP) * conjJ y) ξ.1 := by
        change (projP * (projP * a * projP)) (conjJ y ξ.1) = _; rw [hidem]; rfl
      have h2 : conjJ y (projP ((projP * a * projP) ξ.1)) = (conjJ y * (projP * a * projP)) ξ.1 := by
        change conjJ y ((projP * (projP * a * projP)) ξ.1) = _
        rw [hidem]; rfl
      rw [h1, h2, groupVN_comm_conjJ hPaP hyM]
  have hinj : Function.Injective (fun y : groupVN => rhoP y.1) := by
    intro y₁ y₂ heq
    rw [← sub_eq_zero]
    set y : H →L[ℂ] H := y₁.1 - y₂.1
    have hyM : y ∈ groupVN := sub_mem y₁.2 y₂.2
    have hzero : ∀ η : H, conjJ y (projP η) = 0 := by
      intro η
      have h1 := congr_arg Subtype.val (congr_fun (congr_arg DFunLike.coe heq) (piP η))
      rw [rhoP_val y₁.2, rhoP_val y₂.2] at h1
      change modJ (y (modJ (projP η))) = 0
      dsimp only [y]
      rw [clm_sub_apply, map_sub]
      exact sub_eq_zero.mpr h1
    have hcj0 : conjJ y = 0 := by
      refine ContinuousLinearMap.ext fun η => ?_
      calc conjJ y η = conjJ y ((∑ i : Fin 3, w i * star (w i)) η) := by rw [hw_sum]; rfl
        _ = ∑ i : Fin 3, w i (conjJ y (projP (star (w i) η))) := by
            rw [clm_sum_apply, map_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hc1 : conjJ y (w i (star (w i) η)) = w i (conjJ y (star (w i) η)) :=
              congr_fun (congr_arg DFunLike.coe (groupVN_comm_conjJ (hwM i) hyM).symm) (star (w i) η)
            have hc2 : projP (star (w i) η) = star (w i) η :=
              congr_fun (congr_arg DFunLike.coe (hPsw i)) η
            change conjJ y (w i (star (w i) η)) = _
            rw [hc1, hc2]
        _ = 0 := by simp [hzero]
    have hy0 : y = 0 := by
      rw [← conjJ_invol y, hcj0]
      exact ContinuousLinearMap.ext fun u => by simp [conjJ_apply]
    exact Subtype.ext hy0
  exact ⟨N, hcorner, hcomm, hinj⟩

/-- Resolvent trace inequality: in `(groupVN, τ)`, no `y ∈ groupVN` can satisfy both
`y * (1 - E) = 0` and `ker (star y) = ⊥` when `E ∈ groupVN` is a star projection with
`Re τ(E) < 1`. -/
private lemma vn_pos_resolvent (c : H →L[ℂ] H) (hcM : c ∈ groupVN) (k : ℕ) :
    ∃ R : H →L[ℂ] H, R ∈ groupVN ∧ IsSelfAdjoint R ∧
      (1 + (k : ℂ) • (star c * c)) * R = 1 ∧
      R * (1 + (k : ℂ) • (star c * c)) = 1 := by
    set Q : H →L[ℂ] H := 1 + (k : ℂ) • (star c * c)
    have hQM : Q ∈ groupVN := add_mem groupVN.one_mem'
      (groupVN.toStarSubalgebra.smul_mem (mul_mem (star_mem hcM) hcM) _)
    have hQSA : IsSelfAdjoint Q := by
      rw [IsSelfAdjoint]; simp [Q, star_smul]
    set M0 : ℝ := 1 + (k : ℝ) * ‖c‖ ^ 2
    have hM0_pos : 0 < M0 := by positivity
    set X : H →L[ℂ] H := 1 - ((M0⁻¹ : ℝ) : ℂ) • Q
    have hXSA : IsSelfAdjoint X := by
      rw [IsSelfAdjoint]; simp [X, star_smul, hQSA.star_eq]
    have hX_norm : ‖X‖ < 1 := by
      have hX_quad : ∀ u : H, ‖inner ℂ u (X u)‖ ≤ (1 - M0⁻¹) * ‖u‖ ^ 2 := by
        intro u
        have hre : (inner ℂ u (X u)).re =
            ‖u‖ ^ 2 - M0⁻¹ * (‖u‖ ^ 2 + (k : ℝ) * ‖c u‖ ^ 2) := by
          have hcc : (inner ℂ u ((star c * c) u)).re = ‖c u‖ ^ 2 := by
            rw [clm_mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_ofReal_norm_sq,
              Complex.ofReal_re]
          have huu : (inner ℂ u u).re = ‖u‖ ^ 2 := by
            rw [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
          have h1 : inner ℂ u (X u) = inner ℂ u u -
              ((M0⁻¹ : ℝ) : ℂ) * (inner ℂ u u + (k : ℂ) * inner ℂ u ((star c * c) u)) := by
            simp only [X, Q, clm_sub_apply, clm_one_apply, clm_smul_apply, clm_add_apply,
              inner_sub_right, inner_smul_right, inner_add_right]
          rw [h1, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, huu]
          have hk_re : ((k : ℂ) * inner ℂ u ((star c * c) u)).re = (k : ℝ) * ‖c u‖ ^ 2 := by
            rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, hcc]
          rw [hk_re]
        have him : (inner ℂ u (X u)).im = 0 := Complex.conj_eq_iff_im.mp (by
          rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, hXSA.star_eq])
        have hnn : 0 ≤ (inner ℂ u (X u)).re := by
          rw [hre]
          have hcu : ‖c u‖ ^ 2 ≤ ‖c‖ ^ 2 * ‖u‖ ^ 2 := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (c.le_opNorm u) 2
          have hle : ‖u‖ ^ 2 + (k : ℝ) * ‖c u‖ ^ 2 ≤ M0 * ‖u‖ ^ 2 := by
            dsimp [M0]; nlinarith
          have : M0⁻¹ * (‖u‖ ^ 2 + (k : ℝ) * ‖c u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
            calc M0⁻¹ * (‖u‖ ^ 2 + (k : ℝ) * ‖c u‖ ^ 2)
                ≤ M0⁻¹ * (M0 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hle (by positivity)
              _ = ‖u‖ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hM0_pos.ne', one_mul]
          linarith
        have hup : (inner ℂ u (X u)).re ≤ (1 - M0⁻¹) * ‖u‖ ^ 2 := by
          rw [hre]; ring_nf
          have : 0 ≤ M0⁻¹ * (k : ℝ) * ‖c u‖ ^ 2 := by positivity
          linarith
        have hval : inner ℂ u (X u) = ((inner ℂ u (X u)).re : ℂ) := Complex.ext rfl (by rw [him, Complex.ofReal_im])
        rw [hval, Complex.norm_real, Real.norm_of_nonneg hnn]
        exact hup
      -- For self-adjoint `X`, `‖X‖ = sup_{‖u‖=1} ‖⟪u, X u⟫‖ ≤ 1 - M0⁻¹ < 1`!
      have hle : ‖X‖ ≤ 1 - M0⁻¹ := by
        have h1m : 0 ≤ 1 - M0⁻¹ := by
          rw [sub_nonneg]; exact inv_le_one_of_one_le₀ (by dsimp [M0]; linarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ‖c‖)])
        refine ContinuousLinearMap.opNorm_le_bound X h1m fun u => ?_
        by_cases hXu : X u = 0
        · rw [hXu, norm_zero]; positivity
        · by_cases hu : u = 0
          · simp [hu]
          · set t : ℝ := (‖u‖ / ‖X u‖) ^ ((1 / 2 : ℝ))
            have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
            have hXu_pos : 0 < ‖X u‖ := norm_pos_iff.mpr hXu
            set α : ℝ := Real.sqrt (‖X u‖ / ‖u‖)
            have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hXu_pos hu_pos)
            have h1 := hX_quad ((α : ℂ) • u + ((α⁻¹ : ℝ) : ℂ) • X u)
            have h2 := hX_quad ((α : ℂ) • u - ((α⁻¹ : ℝ) : ℂ) • X u)
            -- Parallelogram law: `4 Re ⟪α u, X (α⁻¹ X u)⟫ = 4 ‖X u‖² ≤ (1 - M0⁻¹)(‖α u + α⁻¹ X u‖² + ‖α u - α⁻¹ X u‖²) = 2(1 - M0⁻¹)(α² ‖u‖² + α⁻² ‖X u‖²) = 4(1 - M0⁻¹) ‖u‖ ‖X u‖`!
            have hdiff : (4 : ℝ) * ‖X u‖ ^ 2 =
                (inner ℂ ((α : ℂ) • u + ((α⁻¹ : ℝ) : ℂ) • X u)
                  (X ((α : ℂ) • u + ((α⁻¹ : ℝ) : ℂ) • X u))).re -
                (inner ℂ ((α : ℂ) • u - ((α⁻¹ : ℝ) : ℂ) • X u)
                  (X ((α : ℂ) • u - ((α⁻¹ : ℝ) : ℂ) • X u))).re := by
              have hsym : (inner ℂ (X u) (X u)).re = ‖X u‖ ^ 2 := by
                rw [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
              have hsym2 : (inner ℂ u (X (X u))).re = ‖X u‖ ^ 2 := by
                rw [← ContinuousLinearMap.adjoint_inner_left,
                  ← ContinuousLinearMap.star_eq_adjoint, hXSA.star_eq, hsym]
              have haa : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
              have haa' : α⁻¹ * α = 1 := inv_mul_cancel₀ hα_pos.ne'
              simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
                inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
                Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              have t1 : α * (α⁻¹ * (inner ℂ u (X (X u))).re) = ‖X u‖ ^ 2 := by
                rw [← mul_assoc, haa, one_mul, hsym2]
              have t2 : α * (α⁻¹ * (inner ℂ (X u) (X u)).re) = ‖X u‖ ^ 2 := by
                rw [← mul_assoc, haa, one_mul, hsym]
              have t3 : α⁻¹ * (α * (inner ℂ u (X (X u))).re) = ‖X u‖ ^ 2 := by
                rw [← mul_assoc, haa', one_mul, hsym2]
              have t4 : α⁻¹ * (α * (inner ℂ (X u) (X u)).re) = ‖X u‖ ^ 2 := by
                rw [← mul_assoc, haa', one_mul, hsym]
              linarith
            have hpara : ‖(α : ℂ) • u + ((α⁻¹ : ℝ) : ℂ) • X u‖ ^ 2 +
                ‖(α : ℂ) • u - ((α⁻¹ : ℝ) : ℂ) • X u‖ ^ 2 = 4 * (‖u‖ * ‖X u‖) := by
              have hp := parallelogram_law_with_norm ℂ ((α : ℂ) • u) (((α⁻¹ : ℝ) : ℂ) • X u)
              have hn1 : ‖(α : ℂ) • u‖ ^ 2 = ‖X u‖ * ‖u‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le, mul_pow,
                  Real.sq_sqrt (div_nonneg hXu_pos.le hu_pos.le), div_mul_eq_mul_div,
                  show ‖X u‖ * ‖u‖ ^ 2 / ‖u‖ = ‖X u‖ * ‖u‖ by field_simp]
              have hn2 : ‖((α⁻¹ : ℝ) : ℂ) • X u‖ ^ 2 = ‖X u‖ * ‖u‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hα_pos).le,
                  mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hXu_pos.le hu_pos.le), inv_div]
                field_simp
              nlinarith
            have hb1 : (inner ℂ ((α : ℂ) • u + ((α⁻¹ : ℝ) : ℂ) • X u)
                (X ((α : ℂ) • u + ((α⁻¹ : ℝ) : ℂ) • X u))).re ≤
                (1 - M0⁻¹) * ‖(α : ℂ) • u + ((α⁻¹ : ℝ) : ℂ) • X u‖ ^ 2 :=
              (Complex.re_le_norm _).trans (h1)
            have hb2 : -(inner ℂ ((α : ℂ) • u - ((α⁻¹ : ℝ) : ℂ) • X u)
                (X ((α : ℂ) • u - ((α⁻¹ : ℝ) : ℂ) • X u))).re ≤
                (1 - M0⁻¹) * ‖(α : ℂ) • u - ((α⁻¹ : ℝ) : ℂ) • X u‖ ^ 2 :=
              ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans h2
            have h4 : 4 * ‖X u‖ ^ 2 ≤ 4 * ((1 - M0⁻¹) * ‖u‖ * ‖X u‖) := by
              calc 4 * ‖X u‖ ^ 2 ≤ (1 - M0⁻¹) *
                    (‖(α : ℂ) • u + ((α⁻¹ : ℝ) : ℂ) • X u‖ ^ 2 +
                      ‖(α : ℂ) • u - ((α⁻¹ : ℝ) : ℂ) • X u‖ ^ 2) := by linarith
                _ = 4 * ((1 - M0⁻¹) * ‖u‖ * ‖X u‖) := by rw [hpara]; ring
            nlinarith
      exact lt_of_le_of_lt hle (by linarith [inv_pos.mpr hM0_pos])
    let uX : (H →L[ℂ] H)ˣ := Units.oneSub X hX_norm
    have huX_val : (uX : H →L[ℂ] H) = ((M0⁻¹ : ℝ) : ℂ) • Q := by simp [uX, X]
    set R : H →L[ℂ] H := ((M0⁻¹ : ℝ) : ℂ) • (↑uX⁻¹ : H →L[ℂ] H)
    have hQR : Q * R = 1 := by
      rw [mul_smul_comm, ← smul_mul_assoc, ← huX_val, uX.mul_inv]
    have hRQ : R * Q = 1 := by
      rw [smul_mul_assoc, ← mul_smul_comm, ← huX_val, uX.inv_mul]
    have hRM : R ∈ groupVN := by
      rw [← groupVN.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
      intro z hz
      have hzQ : z * Q = Q * z := (VonNeumannAlgebra.mem_commutant_iff.mp hz Q hQM).symm
      calc z * R = R * (Q * z) * R := by rw [← mul_assoc, hRQ, one_mul]
        _ = R * z * (Q * R) := by rw [← hzQ]; simp only [mul_assoc]
        _ = R * z := by rw [hQR, mul_one]
    have hRSA : IsSelfAdjoint R := by
      rw [IsSelfAdjoint]
      have h1 := congr_arg star hQR
      rw [star_mul, hQSA.star_eq, star_one] at h1
      calc star R = star R * (Q * R) := by rw [hQR, mul_one]
        _ = (star R * Q) * R := by rw [mul_assoc]
        _ = R := by rw [h1, one_mul]
    exact ⟨R, hRM, hRSA, hQR, hRQ⟩
  -- Since `ker (star y) = ⊥`, `LinearMap.range y.toLinearMap` is dense in `H`!

private lemma resolvent_d1_lt_half (y Rb : H →L[ℂ] H) (z : H) (k : ℕ)
    (hz : ‖delta 1 - y z‖ < 1 / 4)
    (hk : (16 * (‖y z‖ + 1) * (‖z‖ + 1)) ^ 2 + 1 < (k : ℝ))
    (hk_pos : (0 : ℝ) < k)
    (hQbRb : (1 + (k : ℂ) • (y * star y)) * Rb = 1) :
    ‖Rb (delta 1)‖ < 1 / 2 := by
  have hRb_contr : ∀ u : H, ‖Rb u‖ ≤ ‖u‖ ∧ (k : ℝ) * ‖star y (Rb u)‖ ^ 2 ≤ ‖u‖ ^ 2 := fun u => by
    set v : H := Rb u
    have huv : u = v + (k : ℂ) • (y * star y) v := by
      change u = ((1 + (k : ℂ) • (y * star y)) * Rb) u
      rw [hQbRb, clm_one_apply]
    have hin : (inner ℂ v u).re = ‖v‖ ^ 2 + (k : ℝ) * ‖star y v‖ ^ 2 := by
      rw [huv, inner_add_right, inner_smul_right, clm_mul_apply,
        ← ContinuousLinearMap.adjoint_inner_left y, ← ContinuousLinearMap.star_eq_adjoint,
        inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
    have hcs : ‖v‖ ^ 2 + (k : ℝ) * ‖star y v‖ ^ 2 ≤ ‖v‖ * ‖u‖ :=
      hin ▸ (Complex.re_le_norm _).trans (norm_inner_le_norm v u)
    have hvn : ‖v‖ ≤ ‖u‖ := by
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ‖star y v‖), norm_nonneg v, norm_nonneg u]
    exact ⟨hvn, by nlinarith [sq_nonneg ‖v‖, norm_nonneg u]⟩
  have hRb_yz : ‖Rb (y z)‖ < 1 / 4 := by
    set v : H := Rb (y z)
    have huv : y z = v + (k : ℂ) • (y * star y) v := by
      change y z = ((1 + (k : ℂ) • (y * star y)) * Rb) (y z)
      rw [hQbRb, clm_one_apply]
    have hv_sq : ‖v‖ ^ 2 ≤ ‖star y v‖ * ‖z‖ := by
      have hin : (inner ℂ v (y z)).re = ‖v‖ ^ 2 + (k : ℝ) * ‖star y v‖ ^ 2 := by
        conv_lhs => rw [huv]
        rw [inner_add_right, inner_smul_right, clm_mul_apply,
          ← ContinuousLinearMap.adjoint_inner_left y, ← ContinuousLinearMap.star_eq_adjoint,
          inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq,
          ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
      have hcs : (inner ℂ v (y z)).re ≤ ‖star y v‖ * ‖z‖ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg ‖star y v‖)]
    have hsy_le : ‖star y v‖ ≤ (‖y z‖ + 1) / Real.sqrt k := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hk_pos)]
      have h1 := (hRb_contr (y z)).2
      have h2 : (‖star y v‖ * Real.sqrt k) ^ 2 ≤ (‖y z‖ + 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hk_pos.le]
        nlinarith [norm_nonneg (y z)]
      exact le_of_sq_le_sq h2 (by positivity)
    have hlt_sq : ‖v‖ ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      have hsqrt_gt : 16 * (‖y z‖ + 1) * (‖z‖ + 1) < Real.sqrt k :=
        Real.lt_sqrt_of_sq_lt (by linarith)
      have hfrac : (‖y z‖ + 1) * (‖z‖ + 1) / Real.sqrt k < (1 / 4 : ℝ) ^ 2 := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hk_pos)]; nlinarith
      have hstep : ‖star y v‖ * ‖z‖ ≤ (‖y z‖ + 1) * (‖z‖ + 1) / Real.sqrt k := by
        rw [mul_div_right_comm]
        exact mul_le_mul hsy_le (by linarith) (norm_nonneg _) (by positivity)
      linarith
    have hvn : 0 ≤ ‖v‖ := norm_nonneg v
    nlinarith
  have hsplit : Rb (delta 1) = Rb (delta 1 - y z) + Rb (y z) := by rw [← map_add]; simp
  rw [hsplit]
  have h1 := norm_add_le (Rb (delta 1 - y z)) (Rb (y z))
  have h2 := (hRb_contr (delta 1 - y z)).1
  linarith

private lemma not_dense_range_of_supp_le {E y : H →L[ℂ] H}
    (_ : E ∈ groupVN) (hEProj : IsStarProjection E)
    (hE_lt : (inner ℂ (delta 1) (E (delta 1))).re < 1 / 2)
    (hyM : y ∈ groupVN) (hyE : y * E = y)
    (hker : ∀ u : H, star y u = 0 → u = 0) : False := by
  have pos_inv := vn_pos_resolvent
  have hdense_y : ∃ z : H, ‖delta 1 - y z‖ < 1 / 4 := by
    have horth_bot : (LinearMap.range y.toLinearMap)ᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [Submodule.mem_orthogonal] at hu
      refine hker u (ext_inner_left ℂ fun v => ?_)
      rw [inner_zero_right, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
      exact hu (y v) ⟨v, rfl⟩
    have htop : (LinearMap.range y.toLinearMap).topologicalClosure = ⊤ := by
      rw [← Submodule.orthogonal_eq_bot_iff]
      simpa using horth_bot
    have hmem : delta 1 ∈ closure (LinearMap.range y.toLinearMap : Set H) := by
      have : delta 1 ∈ (LinearMap.range y.toLinearMap).topologicalClosure := by rw [htop]; trivial
      exact this
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := Metric.mem_closure_iff.mp hmem (1 / 4) (by norm_num)
    exact ⟨z, by rwa [dist_eq_norm] at hz⟩
  obtain ⟨z, hz⟩ := hdense_y
  -- Choose `k : ℕ` large enough that `‖y z‖ * ‖z‖ / √(k) < (1/4)²`!
  obtain ⟨k, hk⟩ := exists_nat_gt ((16 * (‖y z‖ + 1) * (‖z‖ + 1)) ^ 2 + 1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  obtain ⟨Ra, hRaM, hRaSA, hQaRa, hRaQa⟩ := pos_inv y hyM k
  obtain ⟨Rb, hRbM, hRbSA, hQbRb, hRbQb⟩ := pos_inv (star y) (star_mem hyM) k
  simp only [star_star] at hQbRb hRbQb
  set Sk : H →L[ℂ] H := (k : ℂ) • (star y * y) * Ra
  set Tk : H →L[ℂ] H := (k : ℂ) • (y * star y) * Rb
  -- Intertwining: `Rb * y = y * Ra`
  have hinter : Rb * y = y * Ra := by
    have h1 : (1 + (k : ℂ) • (y * star y)) * y = y * (1 + (k : ℂ) • (star y * y)) := by
      simp [add_mul, mul_add, mul_assoc]
    calc Rb * y = Rb * y * ((1 + (k : ℂ) • (star y * y)) * Ra) := by rw [hQaRa, mul_one]
      _ = Rb * ((1 + (k : ℂ) • (y * star y)) * y) * Ra := by
          calc Rb * y * ((1 + (k : ℂ) • (star y * y)) * Ra)
              = Rb * (y * (1 + (k : ℂ) • (star y * y))) * Ra := by simp only [mul_assoc]
            _ = Rb * ((1 + (k : ℂ) • (y * star y)) * y) * Ra := by rw [h1]
      _ = y * Ra := by rw [← mul_assoc Rb, hRbQb, one_mul]
  -- Equal traces: `τ(Tk) = τ(Sk)`
  have htau_eq : inner ℂ (delta 1) (Tk (delta 1)) = inner ℂ (delta 1) (Sk (delta 1)) := by
    have hTk_eq : Tk = (k : ℂ) • (y * Ra * star y) := by
      have hcomm : (y * star y) * Rb = Rb * (y * star y) := by
        calc (y * star y) * Rb = Rb * ((1 + (k : ℂ) • (y * star y)) * (y * star y)) * Rb := by
              rw [← mul_assoc, hRbQb, one_mul]
          _ = Rb * (y * star y) * ((1 + (k : ℂ) • (y * star y)) * Rb) := by
              simp [add_mul, mul_add, mul_assoc]
          _ = Rb * (y * star y) := by rw [hQbRb, mul_one]
      simp only [Tk, smul_mul_assoc, hcomm, ← mul_assoc, hinter]
    rw [hTk_eq]
    simp only [Sk, smul_mul_assoc, clm_smul_apply, inner_smul_right]
    congr 1
    rw [mul_assoc y Ra (star y), tau_tracial y (Ra * star y) hyM (mul_mem hRaM (star_mem hyM))]
    have hcomm : Ra * (star y * y) = (star y * y) * Ra := by
      calc Ra * (star y * y) = Ra * ((star y * y) * (1 + (k : ℂ) • (star y * y))) * Ra := by
            simp only [mul_assoc, hQaRa, mul_one]
        _ = Ra * (1 + (k : ℂ) • (star y * y)) * (star y * y) * Ra := by
            simp [add_mul, mul_add, mul_assoc]
        _ = (star y * y) * Ra := by rw [hRaQa, one_mul]
    rw [← hcomm, mul_assoc]
  -- Upper bound: `Re τ(Sk) ≤ Re τ(E) < 1 / 2`
  have htau_Sk_le : (inner ℂ (delta 1) (Sk (delta 1))).re ≤
      (inner ℂ (delta 1) (E (delta 1))).re := by
    have hESk : E * Sk = Sk := by
      have hEy : E * star y = star y := by
        have := congr_arg star hyE
        simpa [hEProj.isSelfAdjoint.star_eq] using this
      simp only [Sk, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hEy]
    have hERa : Ra * E = E * Ra := by
      have hEQ : E * (1 + (k : ℂ) • (star y * y)) = (1 + (k : ℂ) • (star y * y)) * E := by
        have hEy : E * star y = star y := by
          have := congr_arg star hyE; simpa [hEProj.isSelfAdjoint.star_eq] using this
        have h1 : E * (star y * y) = star y * y := by rw [← mul_assoc, hEy]
        have h2 : (star y * y) * E = star y * y := by rw [mul_assoc, hyE]
        rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
      calc Ra * E = Ra * (E * ((1 + (k : ℂ) • (star y * y)) * Ra)) := by rw [hQaRa, mul_one]
        _ = (Ra * (1 + (k : ℂ) • (star y * y))) * (E * Ra) := by rw [← mul_assoc E, hEQ]; simp [mul_assoc]
        _ = E * Ra := by rw [hRaQa, one_mul]
    have hSk_sub : E - Sk = E * Ra * E := by
      have h1 : 1 - Sk = Ra := by
        have : (1 + (k : ℂ) • (star y * y)) * Ra = Ra + Sk := by simp [add_mul, Sk]
        rw [hQaRa] at this; exact (eq_sub_of_add_eq this.symm).symm
      calc E - Sk = E * (1 - Sk) := by rw [mul_sub, mul_one, hESk]
        _ = E * Ra := by rw [h1]
        _ = (E * E) * Ra := by rw [hEProj.isIdempotentElem.eq]
        _ = E * (E * Ra) := mul_assoc E E Ra
        _ = E * (Ra * E) := by rw [hERa]
        _ = E * Ra * E := (mul_assoc E Ra E).symm
    suffices hnn : 0 ≤ (inner ℂ (delta 1) ((E - Sk) (delta 1))).re by
      simp only [clm_sub_apply, inner_sub_right, Complex.sub_re] at hnn
      linarith
    rw [hSk_sub]
    set u : H := E (delta 1)
    set v : H := Ra u
    have huv : u = v + (k : ℂ) • (star y * y) v := by
      change u = ((1 + (k : ℂ) • (star y * y)) * Ra) u
      rw [hQaRa, clm_one_apply]
    have hin : inner ℂ (delta 1) ((E * Ra * E) (delta 1)) = inner ℂ u v := by
      simp only [clm_mul_apply]
      rw [← ContinuousLinearMap.adjoint_inner_left E, ← ContinuousLinearMap.star_eq_adjoint,
        hEProj.isSelfAdjoint.star_eq]
    have hvy : inner ℂ ((star y * y) v) v = ((‖y v‖ ^ 2 : ℝ) : ℂ) := by
      rw [clm_mul_apply, ContinuousLinearMap.star_eq_adjoint y,
        ContinuousLinearMap.adjoint_inner_left, inner_self_eq_ofReal_norm_sq]
    rw [hin, huv, inner_add_left, inner_smul_left, Complex.conj_natCast, hvy,
      inner_self_eq_ofReal_norm_sq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (sq_nonneg _))
  -- Lower bound: `‖Rb (delta 1)‖ < 1 / 2`, so `Re τ(Tk) = 1 - Re τ(Rb) ≥ 1 / 2`!
  have hRb_d1 : ‖Rb (delta 1)‖ < 1 / 2 :=
    resolvent_d1_lt_half y Rb z k hz hk hk_pos hQbRb
  have hTk_eq : Tk = 1 - Rb := by
    have : (1 + (k : ℂ) • (y * star y)) * Rb = Rb + Tk := by simp [add_mul, Tk]
    rw [hQbRb] at this; exact eq_sub_of_add_eq' this.symm
  have htau_Tk_ge : (1 / 2 : ℝ) ≤ (inner ℂ (delta 1) (Tk (delta 1))).re := by
    have hd1 : (inner ℂ (delta 1) (delta 1)).re = 1 := by
      rw [inner_self_eq_ofReal_norm_sq, norm_delta, one_pow, Complex.ofReal_one, Complex.one_re]
    have hb : (inner ℂ (delta 1) (Rb (delta 1))).re ≤ 1 / 2 :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (by rw [norm_delta, one_mul]; exact hRb_d1.le))
    rw [hTk_eq, clm_sub_apply, clm_one_apply, inner_sub_right, Complex.sub_re, hd1]
    linarith
  have heq_re := congr_arg Complex.re htau_eq
  linarith

/-- Main refutation of the corner part: `cornerN = P M P` on `P L²(M, τ)` is NOT in standard form. -/
private lemma rightReg_inner_tendsto_zero {g : ℕ → G} (hinj : Function.Injective g) (u : H) :
    Tendsto (fun k => inner ℂ (rightReg (g k) u) u) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hu0 : u = 0
  · refine ⟨0, fun k _ => ?_⟩; simp [hu0, hε]
  · have hun_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    set δ : ℝ := ε / (3 * ‖u‖)
    have hδ_pos : 0 < δ := by positivity
    have hsum : HasSum (fun x : G => lp.single 2 x (u x)) u := lp.hasSum_single (by norm_num) u
    obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
      ((tendsto_nhds.mp hsum) (Metric.ball u δ) Metric.isOpen_ball (Metric.mem_ball_self hδ_pos))
    set v : H := ∑ x ∈ F, lp.single 2 x (u x)
    have huv : ‖u - v‖ < δ := by
      have hb : dist v u < δ := Metric.mem_ball.mp (hF F le_rfl)
      rwa [dist_comm, dist_eq_norm] at hb
    let bad : Set G := {x : G | ∃ a ∈ F, ∃ b ∈ F, x = a⁻¹ * b}
    have hbad_fin : bad.Finite :=
      (F.finite_toSet.biUnion fun a _ => F.finite_toSet.image fun b => a⁻¹ * b).subset
        (by rintro x ⟨a, ha, b, hb, rfl⟩; exact Set.mem_biUnion ha ⟨b, hb, rfl⟩)
    have hpre_fin : (g ⁻¹' bad).Finite := hbad_fin.preimage hinj.injOn
    refine ⟨hpre_fin.toFinset.sup id + 1, fun k hk => ?_⟩
    have hgk_not : g k ∉ bad := fun hmem => by
      have hle : k ≤ hpre_fin.toFinset.sup id :=
        Finset.le_sup (f := id) (hpre_fin.mem_toFinset.mpr hmem)
      omega
    have hv_orth : inner ℂ (rightReg (g k) v) v = 0 := by
      have hv_eq : v = ∑ a ∈ F, u a • delta a := Finset.sum_congr rfl fun a _ =>
        lp.ext (funext fun x => by
          by_cases hx : x = a
          · subst hx; simp [delta, lp.single_apply]
          · simp [delta, lp.single_apply, hx])
      rw [hv_eq, map_sum, sum_inner]
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [map_smul, inner_smul_left, inner_sum]
      suffices hs : ∑ b ∈ F, inner ℂ (rightReg (g k) (delta a)) (u b • delta b) = 0 by
        rw [hs, mul_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [inner_smul_right, rightReg_delta, inner_delta_left, delta, lp.single_apply]
      have hne : a * (g k)⁻¹ ≠ b := fun heq =>
        hgk_not ⟨b, hb, a, ha, by rw [← heq, mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
      rw [Pi.single_eq_of_ne hne, mul_zero]
    have hsplit : inner ℂ (rightReg (g k) u) u =
        inner ℂ (rightReg (g k) (u - v)) u + inner ℂ (rightReg (g k) v) (u - v) := by
      have e1 : inner ℂ (rightReg (g k) u) u =
          inner ℂ (rightReg (g k) (u - v)) u + inner ℂ (rightReg (g k) v) u := by
        rw [← inner_add_left, ← map_add, sub_add_cancel]
      have e2 : inner ℂ (rightReg (g k) v) u = inner ℂ (rightReg (g k) v) (u - v) := by
        conv_lhs => rw [show u = (u - v) + v from (sub_add_cancel u v).symm]
        rw [inner_add_right, hv_orth, add_zero]
      rw [e1, e2]
    have hrg_norm : ∀ w : H, ‖rightReg (g k) w‖ = ‖w‖ := fun w => by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
      have h1 : inner ℂ (rightReg (g k) w) (rightReg (g k) w) = inner ℂ w w := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          star_rightReg, ← clm_mul_apply, ← rightReg_mul, inv_mul_cancel]
        have hr1 : rightReg 1 = 1 := by
          ext z : 1; exact lp.ext (funext fun x => by simp [rightReg_apply])
        rw [hr1, clm_one_apply]
      have h2 := congr_arg Complex.re h1
      simpa only [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re] using h2
    rw [dist_zero_right, hsplit]
    have hb1 : ‖inner ℂ (rightReg (g k) (u - v)) u‖ ≤ δ * ‖u‖ :=
      (norm_inner_le_norm _ _).trans (by rw [hrg_norm]; exact mul_le_mul_of_nonneg_right huv.le hun_pos.le)
    have hb2 : ‖inner ℂ (rightReg (g k) v) (u - v)‖ ≤ ‖u‖ * δ := by
      have hrgv : ‖rightReg (g k) v‖ ≤ ‖u‖ := by
        rw [hrg_norm, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
        refine Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) ?_ (by positivity)
        refine Summable.tsum_le_tsum (fun x => ?_) (lp_summable_rpow v) (lp_summable_rpow u)
        have hvx : v x = if x ∈ F then u x else 0 := by
          have hsum_app : ∀ (S : Finset G), (∑ a ∈ S, lp.single 2 a (u a) : H) x =
              ∑ a ∈ S, (lp.single 2 a (u a) : H) x := fun S => by
            induction S using Finset.cons_induction with
            | empty => rfl
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
          change (∑ a ∈ F, lp.single 2 a (u a) : H) x = _
          rw [hsum_app F]
          by_cases hx : x ∈ F
          · rw [if_pos hx, Finset.sum_eq_single x]
            · simp [lp.single_apply]
            · intro a _ hax; simp [lp.single_apply, hax.symm]
            · intro h; exact False.elim (h hx)
          · rw [if_neg hx]
            exact Finset.sum_eq_zero fun a ha => by
              have hne : x ≠ a := fun h => hx (h ▸ ha)
              simp [lp.single_apply, hne]
        rw [hvx]
        by_cases hx : x ∈ F
        · rw [if_pos hx]
        · rw [if_neg hx, norm_zero, Real.zero_rpow (by norm_num)]; positivity
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hrgv huv.le (norm_nonneg _) hun_pos.le)
    have htri := norm_add_le (inner ℂ (rightReg (g k) (u - v)) u) (inner ℂ (rightReg (g k) v) (u - v))
    have hsum_bd : δ * ‖u‖ + ‖u‖ * δ = 2 * ε / 3 := by
      dsimp only [δ]; field_simp; ring
    linarith

private lemma corner_tracial (N : VonNeumannAlgebra KP) (hcorner : IsCornerVN groupVN projP N)
    (b₁ b₂ : KP →L[ℂ] KP) (h₁ : b₁ ∈ N) (h₂ : b₂ ∈ N) :
    inner ℂ (piP (delta 1)) ((b₁ * b₂) (piP (delta 1))) =
    inner ℂ (piP (delta 1)) ((b₂ * b₁) (piP (delta 1))) := by
  let omP : KP := piP (delta 1)
  obtain ⟨c₁, hc₁M, hc₁⟩ := (hcorner b₁).mp h₁
  obtain ⟨c₂, hc₂M, hc₂⟩ := (hcorner b₂).mp h₂
  set p₁ := projP * c₁ * projP
  set p₂ := projP * c₂ * projP
  have hp₁M : p₁ ∈ groupVN := mul_mem (mul_mem projP_mem hc₁M) projP_mem
  have hp₂M : p₂ ∈ groupVN := mul_mem (mul_mem projP_mem hc₂M) projP_mem
  have heval : ∀ (x y : KP →L[ℂ] KP) (px py : H →L[ℂ] H),
      RestrictsTo projP px x → RestrictsTo projP py y →
      projP * px = px → py * projP = py →
      inner ℂ omP ((x * y) omP) = inner ℂ (delta 1) ((px * py) (delta 1)) := by
    intro x y px py hx hy hpx hpy
    change inner ℂ (projP (delta 1)) (x (y omP)).1 = _
    rw [hx (y omP), hy omP]
    change inner ℂ (projP (delta 1)) (px (py (projP (delta 1)))) = _
    rw [← clm_mul_apply py projP, hpy,
      ← projP_isStarProj.isSelfAdjoint.star_eq, ContinuousLinearMap.star_eq_adjoint projP,
      ContinuousLinearMap.adjoint_inner_left, ← clm_mul_apply projP px, hpx, clm_mul_apply]
  have hidem : projP * projP = projP := projP_isStarProj.isIdempotentElem.eq
  rw [heval b₁ b₂ p₁ p₂ hc₁ hc₂
        (by dsimp only [p₁]; rw [← mul_assoc, ← mul_assoc, hidem])
        (by dsimp only [p₂]; rw [mul_assoc, hidem]),
      heval b₂ b₁ p₂ p₁ hc₂ hc₁
        (by dsimp only [p₂]; rw [← mul_assoc, ← mul_assoc, hidem])
        (by dsimp only [p₁]; rw [mul_assoc, hidem]),
      tau_tracial p₁ p₂ hp₁M hp₂M]

private lemma icc_s1_inner_zero (N : VonNeumannAlgebra KP) (hcorner : IsCornerVN groupVN projP N)
    (J0 : KP ≃ₗᵢ⋆[ℂ] KP) (hJ0_invol : ∀ u : KP, J0 (J0 u) = u)
    (theta_mem : ∀ y ∈ groupVN, ∃ b ∈ N, ∀ u : KP, b u = J0 (rhoP y (J0 u))) :
    inner ℂ (rhoP (leftReg s1) (J0 (piP (delta 1)))) (J0 (piP (delta 1))) = 0 := by
  have hinner_J0 : ∀ u v : KP, inner ℂ (J0 u) (J0 v) = inner ℂ v u := conj_iso_inner J0
  let omP : KP := piP (delta 1)
  let xi : KP := J0 omP
  obtain ⟨h, hinj⟩ := icc_seq klein_rels.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hconst : ∀ k : ℕ,
      inner ℂ (rhoP (leftReg (h k * s1 * (h k)⁻¹)) xi) xi =
      inner ℂ (rhoP (leftReg s1) xi) xi := fun k => by
    obtain ⟨bs, hbsN, hbs⟩ := theta_mem (leftReg s1) (leftReg_mem s1)
    obtain ⟨bh, hbhN, hbh⟩ := theta_mem (leftReg (h k)) (leftReg_mem (h k))
    obtain ⟨bhi, hbhiN, hbhi⟩ := theta_mem (leftReg (h k)⁻¹) (leftReg_mem (h k)⁻¹)
    have hbh_mul : bhi * bh = 1 := ContinuousLinearMap.ext fun u => by
      calc bhi (bh u) = J0 (rhoP (leftReg (h k)⁻¹) (rhoP (leftReg (h k)) (J0 u))) := by
            rw [hbhi, hbh, hJ0_invol]
        _ = J0 (rhoP (leftReg (h k)⁻¹ * leftReg (h k)) (J0 u)) := by
            rw [rhoP_mul (leftReg_mem _) (leftReg_mem _), clm_mul_apply]
        _ = u := by
            rw [← leftReg_mul, inv_mul_cancel, leftReg_one]
            have hr1 : rhoP 1 (J0 u) = J0 u := Subtype.ext (by
              rw [rhoP_val groupVN.one_mem', conjJ_one]; rfl)
            rw [hr1, hJ0_invol]
    have hconj_b : ∀ u : KP,
        (bh * bs * bhi) u = J0 (rhoP (leftReg (h k * s1 * (h k)⁻¹)) (J0 u)) := fun u => by
      simp only [clm_mul_apply, hbh, hbs, hbhi, hJ0_invol]
      congr 1
      simp only [leftReg_mul,
        rhoP_mul (mul_mem (leftReg_mem _) (leftReg_mem _)) (leftReg_mem _),
        rhoP_mul (leftReg_mem _) (leftReg_mem _), clm_mul_apply]
    have hlhs : inner ℂ (rhoP (leftReg (h k * s1 * (h k)⁻¹)) xi) xi =
        inner ℂ omP ((bh * bs * bhi) omP) := by
      rw [hconj_b, ← hinner_J0 (J0 omP), hJ0_invol]
    have hrhs : inner ℂ (rhoP (leftReg s1) xi) xi = inner ℂ omP (bs omP) := by
      rw [hbs, ← hinner_J0 (J0 omP), hJ0_invol]
    rw [hlhs, hrhs, corner_tracial N hcorner (bh * bs) bhi (mul_mem hbhN hbsN) hbhiN,
      ← mul_assoc, hbh_mul, one_mul]
  set g : ℕ → G := fun k => h k * s1 * (h k)⁻¹
  have hlim : Tendsto (fun k => inner ℂ (rhoP (leftReg (g k)) xi) xi) atTop (𝓝 0) := by
    have heq_fn : (fun k => inner ℂ (rhoP (leftReg (g k)) xi) xi) =
        fun k => inner ℂ (rightReg (g k) xi.1) xi.1 := funext fun k => by
      change inner ℂ (rhoP (leftReg (g k)) xi : H) xi.1 = _
      rw [rhoP_val (leftReg_mem (g k)), conjJ_leftReg]
    rw [heq_fn]
    exact rightReg_inner_tendsto_zero hinj xi.1
  exact tendsto_nhds_unique tendsto_const_nhds (hlim.congr hconst)

private lemma closed_graph_commutant {K : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (N : VonNeumannAlgebra K) (e' : K →L[ℂ] K) (he'_proj : IsStarProjection e')
    (ξ₀ ξ₁ : K)
    (hsupp : ∀ b ∈ N, b ξ₀ = e' (b ξ₀))
    (hcyc : ∀ w : K, (∀ b ∈ N, inner ℂ (b ξ₁) w = 0) → w = 0)
    (hclos : ∃ D : Set K, (∀ w : K, (∀ d ∈ D, inner ℂ w d = 0) → w = 0) ∧
      ∀ d ∈ D, ∃ C : ℝ, ∀ b ∈ N, ‖inner ℂ (b ξ₁) d‖ ≤ C * ‖b ξ₀‖) :
    ∃ B : K →L[ℂ] K, B ∈ N.commutant ∧ B * e' = B ∧ ∀ w : K, star B w = 0 → w = 0 := by
  let Prod2 := WithLp 2 (K × K)
  let eL : Prod2 ≃ₗ[ℂ] K × K := WithLp.linearEquiv 2 ℂ (K × K)
  let Γ0 : Submodule ℂ Prod2 :=
    { carrier := {p | ∃ b ∈ N, p = eL.symm (b ξ₀, b ξ₁)}
      add_mem' := by
        rintro _ _ ⟨b₁, h₁, rfl⟩ ⟨b₂, h₂, rfl⟩
        exact ⟨b₁ + b₂, add_mem h₁ h₂, by
          simp only [← map_add]; congr 1⟩
      zero_mem' := ⟨0, N.zero_mem', by
        have : ((0 : K →L[ℂ] K) ξ₀, (0 : K →L[ℂ] K) ξ₁) = (0 : K × K) := by ext <;> rfl
        rw [this, map_zero]⟩
      smul_mem' := by
        rintro z _ ⟨b, hb, rfl⟩
        exact ⟨z • b, N.toStarSubalgebra.smul_mem hb z, by
          rw [← map_smul]; rfl⟩ }
  let Γ : Submodule ℂ Prod2 := Γ0.topologicalClosure
  let projG : Prod2 →L[ℂ] Prod2 := Γ.starProjection
  let inl : K →L[ℂ] Prod2 := LinearMap.mkContinuous
    (eL.symm.toLinearMap.comp (LinearMap.inl ℂ K K)) 1 (fun u => by
      rw [one_mul]
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖u‖ ^ 2 + ‖(0 : K)‖ ^ 2 = ‖u‖ ^ 2
      simp)
  let inr : K →L[ℂ] Prod2 := LinearMap.mkContinuous
    (eL.symm.toLinearMap.comp (LinearMap.inr ℂ K K)) 1 (fun u => by
      rw [one_mul]
      refine le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_)
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖(0 : K)‖ ^ 2 + ‖u‖ ^ 2 = ‖u‖ ^ 2
      simp)
  let fstL : Prod2 →L[ℂ] K := LinearMap.mkContinuous
    ((LinearMap.fst ℂ K K).comp eL.toLinearMap) 1 (fun p => by
      rw [one_mul]
      have h : ‖p.fst‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact le_of_sq_le_sq h (norm_nonneg _))
  let sndL : Prod2 →L[ℂ] K := LinearMap.mkContinuous
    ((LinearMap.snd ℂ K K).comp eL.toLinearMap) 1 (fun p => by
      rw [one_mul]
      have h : ‖p.snd‖ ^ 2 ≤ ‖p‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact le_of_sq_le_sq h (norm_nonneg _))
  let diagOp (a : K →L[ℂ] K) : Prod2 →L[ℂ] Prod2 := LinearMap.mkContinuous
    (eL.symm.toLinearMap.comp ((a.toLinearMap.prodMap a.toLinearMap).comp eL.toLinearMap))
    ‖a‖ (fun p => by
      have h : ‖eL.symm (a p.fst, a p.snd)‖ ^ 2 ≤ (‖a‖ * ‖p‖) ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2, mul_add]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm p.fst) 2
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (a.le_opNorm p.snd) 2
        rw [mul_pow] at h1 h2
        exact add_le_add h1 h2
      exact le_of_sq_le_sq h (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hdiag_star : ∀ a : K →L[ℂ] K, star (diagOp a) = diagOp (star a) := fun a => by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ContinuousLinearMap.ext fun p => ext_inner_left ℂ fun q => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change inner ℂ (a q.fst) p.fst + inner ℂ (a q.snd) p.snd =
      inner ℂ q.fst ((star a) p.fst) + inner ℂ q.snd ((star a) p.snd)
    rw [ContinuousLinearMap.star_eq_adjoint a, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right]
  have hdiag_inv : ∀ a ∈ N, ∀ p ∈ Γ, diagOp a p ∈ Γ := fun a ha p hp => by
    have hcl : IsClosed {q : Prod2 | diagOp a q ∈ Γ} :=
      Γ0.isClosed_topologicalClosure.preimage (diagOp a).continuous
    refine closure_minimal ?_ hcl hp
    rintro _ ⟨b, hb, rfl⟩
    exact subset_closure ⟨a * b, mul_mem ha hb, rfl⟩
  have hdiag_comm : ∀ a ∈ N, projG * diagOp a = diagOp a * projG := fun a ha => by
    have hstep : ∀ c ∈ N, projG * diagOp c * projG = diagOp c * projG := fun c hc =>
      ContinuousLinearMap.ext fun p =>
        Submodule.starProjection_eq_self_iff.mpr (hdiag_inv c hc _ (Γ.starProjection_apply_mem p))
    have h1 := hstep a ha
    have h2 := congr_arg star (hstep (star a) (star_mem ha))
    have hp_sa : star projG = projG := (isStarProj_starProjection Γ).isSelfAdjoint.star_eq
    have h2' : projG * diagOp a * projG = projG * diagOp a := by
      calc projG * diagOp a * projG
          = star (projG * diagOp (star a) * projG) := by
              rw [star_mul, star_mul, hp_sa, hdiag_star, star_star, mul_assoc]
        _ = star (diagOp (star a) * projG) := h2
        _ = projG * diagOp a := by rw [star_mul, hp_sa, hdiag_star, star_star]
    exact h2'.symm.trans h1
  let B : K →L[ℂ] K := sndL.comp (projG.comp inl)
  have hB_comm : B ∈ N.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro a ha
    refine ContinuousLinearMap.ext fun u => ?_
    have h1 : a (B u) = sndL ((diagOp a * projG) (inl u)) := rfl
    have h2 : B (a u) = sndL ((projG * diagOp a) (inl u)) := by
      change sndL (projG (eL.symm (a u, 0))) = sndL (projG (eL.symm (a u, a 0)))
      rw [map_zero]
    change a (B u) = B (a u)
    rw [h1, h2, hdiag_comm a ha]
  have hBe : B * e' = B := by
    refine ContinuousLinearMap.ext fun u => ?_
    have hv_orth : inl (u - e' u) ∈ Γᗮ := by
      rw [Submodule.mem_orthogonal]
      intro p hp
      refine closure_minimal ?_
        (isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const))
          continuous_const) hp
      rintro _ ⟨b, hbN, rfl⟩
      change inner ℂ (eL.symm (b ξ₀, b ξ₁)) (inl (u - e' u)) = 0
      rw [WithLp.prod_inner_apply]
      change inner ℂ (b ξ₀) (u - e' u) + inner ℂ (b ξ₁) 0 = 0
      rw [inner_zero_right, add_zero, hsupp b hbN, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, he'_proj.isSelfAdjoint.star_eq, map_sub,
        ← clm_mul_apply, he'_proj.isIdempotentElem.eq, sub_self, inner_zero_right]
    have h0 : B (u - e' u) = 0 := by
      change sndL (projG (inl (u - e' u))) = 0
      rw [(Γ.starProjection_apply_eq_zero_iff).mpr hv_orth, map_zero]
    exact (sub_eq_zero.mp (map_sub B u (e' u) ▸ h0)).symm
  have hker : ∀ w : K, star B w = 0 → w = 0 := by
    obtain ⟨D, hD_sep, hD_bound⟩ := hclos
    intro w hw
    have hfst0 : fstL (projG (inr w)) = 0 := ext_inner_left ℂ fun u => by
      have h1 : inner ℂ u (fstL (projG (inr w))) = inner ℂ (inl u) (projG (inr w)) := by
        rw [WithLp.prod_inner_apply]
        change inner ℂ u (projG (inr w)).fst =
          inner ℂ u (projG (inr w)).fst + inner ℂ (0 : K) (projG (inr w)).snd
        rw [inner_zero_left, add_zero]
      have h2 : inner ℂ (inl u) (projG (inr w)) = inner ℂ (projG (inl u)) (inr w) := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          (isStarProj_starProjection Γ).isSelfAdjoint.star_eq]
      have h3 : inner ℂ (projG (inl u)) (inr w) = inner ℂ (B u) w := by
        rw [WithLp.prod_inner_apply]
        change inner ℂ (projG (inl u)).fst 0 + inner ℂ (projG (inl u)).snd w = inner ℂ (B u) w
        rw [inner_zero_right, zero_add]; rfl
      rw [h1, h2, h3, ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hw, inner_zero_right]
    set w' : K := sndL (projG (inr w))
    have hw'0 : w' = 0 := hD_sep w' fun d hd => by
      obtain ⟨C, hC⟩ := hD_bound d hd
      obtain ⟨seq, hseq_mem, hseq_lim⟩ :=
        mem_closure_iff_seq_limit.mp (Γ.starProjection_apply_mem (inr w))
      have hfst_lim : Tendsto (fun k => fstL (seq k)) atTop (𝓝 0) := by
        have h := fstL.continuous.continuousAt.tendsto.comp hseq_lim
        rwa [hfst0] at h
      have hsnd_lim : Tendsto (fun k => sndL (seq k)) atTop (𝓝 w') :=
        sndL.continuous.continuousAt.tendsto.comp hseq_lim
      have hbd : ∀ k : ℕ, ‖inner ℂ (sndL (seq k)) d‖ ≤ C * ‖fstL (seq k)‖ := fun k => by
        obtain ⟨b, hbN, hbk⟩ := hseq_mem k
        rw [hbk]; exact hC b hbN
      have hlim1 : Tendsto (fun k => inner ℂ (sndL (seq k)) d) atTop (𝓝 (inner ℂ w' d)) :=
        continuous_inner.continuousAt.tendsto.comp (hsnd_lim.prodMk_nhds tendsto_const_nhds)
      have hlim0 : Tendsto (fun k => inner ℂ (sndL (seq k)) d) atTop (𝓝 0) :=
        squeeze_zero_norm hbd (by
          simpa only [Function.comp_def, norm_zero, mul_zero] using
            (continuous_norm.continuousAt.tendsto.comp hfst_lim).const_mul C)
      exact tendsto_nhds_unique hlim1 hlim0
    have hprojG0 : projG (inr w) = 0 :=
      eL.injective (Prod.ext hfst0 hw'0)
    have hinr_orth : inr w ∈ Γᗮ := (Γ.starProjection_apply_eq_zero_iff).mp hprojG0
    refine hcyc w fun b hbN => ?_
    have hmem : eL.symm (b ξ₀, b ξ₁) ∈ Γ := subset_closure ⟨b, hbN, rfl⟩
    have h0 := (Submodule.mem_orthogonal Γ (inr w)).mp hinr_orth _ hmem
    rw [WithLp.prod_inner_apply] at h0
    change inner ℂ (b ξ₀) 0 + inner ℂ (b ξ₁) w = 0 at h0
    rwa [inner_zero_right, zero_add] at h0
  exact ⟨B, hB_comm, hBe, hker⟩

private lemma corner_closability (N : VonNeumannAlgebra KP) (hcorner : IsCornerVN groupVN projP N)
    (eN : KP →L[ℂ] KP) (heN_mem : eN ∈ N) (xi : KP) (heN_xi : eN xi = xi) :
    ∃ D : Set KP, (∀ w : KP, (∀ d ∈ D, inner ℂ w d = 0) → w = 0) ∧
      ∀ d ∈ D, ∃ C : ℝ, ∀ b ∈ N, ‖inner ℂ (b xi) d‖ ≤ C * ‖b (eN (piP (delta 1)))‖ := by
  let omP : KP := piP (delta 1)
  refine ⟨{d | ∃ z ∈ groupVN, d = rhoP z omP}, ?_, ?_⟩
  · intro w' hw'
    apply Subtype.ext
    refine ext_by_delta fun g => ?_
    have h0 := hw' (rhoP (leftReg g⁻¹) omP) ⟨leftReg g⁻¹, leftReg_mem g⁻¹, rfl⟩
    change inner ℂ w'.1 (rhoP (leftReg g⁻¹) omP).1 = 0 at h0
    rw [rhoP_val (leftReg_mem g⁻¹)] at h0
    have hval : conjJ (leftReg g⁻¹) (omP : H) = projP (delta g) := by
      change conjJ (leftReg g⁻¹) (projP (delta 1)) = _
      rw [← clm_mul_apply, ← groupVN_comm_conjJ projP_mem (leftReg_mem g⁻¹),
        clm_mul_apply, conjJ_leftReg, rightReg_delta, one_mul, inv_inv]
    rw [hval, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      projP_isStarProj.isSelfAdjoint.star_eq, (mem_KP_iff _).mp w'.2] at h0
    rw [Submodule.coe_zero, inner_zero_right, ← inner_conj_symm, h0, map_zero]
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨‖rhoP (star z) xi‖, fun b hbN => ?_⟩
    obtain ⟨a, haM, ha⟩ := (hcorner (b * eN)).mp (mul_mem hbN heN_mem)
    set c : H →L[ℂ] H := projP * a * projP
    have hcM : c ∈ groupVN := mul_mem (mul_mem projP_mem haM) projP_mem
    have hc_om : c (delta 1) = (b (eN omP)).1 := by
      have h1 : (b (eN omP)).1 = ((b * eN) omP).1 := rfl
      rw [h1, ha omP]
      change c (delta 1) = c (projP (delta 1))
      rw [← clm_mul_apply c projP, mul_assoc (projP * a) projP projP,
        projP_isStarProj.isIdempotentElem.eq]
    have hpair : inner ℂ (b xi) (rhoP z omP) =
        inner ℂ (rhoP (star z) xi).1 (star c (delta 1)) := by
      have hbxi : b xi = (b * eN) xi := by change b xi = b (eN xi); rw [heN_xi]
      rw [hbxi]
      change inner ℂ ((b * eN) xi).1 (rhoP z omP).1 = _
      rw [ha xi, rhoP_val hz, rhoP_val (star_mem hz)]
      have hr1 : conjJ z (omP : H) = projP (conjJ z (delta 1)) := by
        change conjJ z (projP (delta 1)) = _
        rw [← clm_mul_apply, ← groupVN_comm_conjJ projP_mem hz, clm_mul_apply]
      have hcp : star c * projP = star c := by
        dsimp only [c]
        rw [star_mul, star_mul, projP_isStarProj.isSelfAdjoint.star_eq,
          mul_assoc, mul_assoc, projP_isStarProj.isIdempotentElem.eq]
      have hcz : star c (conjJ z (delta 1)) = conjJ z (star c (delta 1)) :=
        congr_fun (congr_arg DFunLike.coe (groupVN_comm_conjJ (star_mem hcM) hz)) (delta 1)
      calc inner ℂ (c xi.1) (conjJ z omP.1)
          = inner ℂ xi.1 (star c (projP (conjJ z (delta 1)))) := by
              rw [hr1, ← ContinuousLinearMap.adjoint_inner_right c,
                ← ContinuousLinearMap.star_eq_adjoint]
        _ = inner ℂ xi.1 (conjJ z (star c (delta 1))) := by
              rw [← clm_mul_apply (star c) projP, hcp, hcz]
        _ = inner ℂ (conjJ (star z) xi.1) (star c (delta 1)) := by
              rw [conjJ_star, ContinuousLinearMap.star_eq_adjoint (conjJ z),
                ContinuousLinearMap.adjoint_inner_left]
    have hnorm_sc : ‖star c (delta 1)‖ = ‖b (eN omP)‖ := by
      rw [star_apply_delta_one hcM, LinearIsometryEquiv.norm_map, hc_om]; rfl
    rw [hpair]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hnorm_sc]; rfl)

private lemma corner_not_standard_form :
    ∃ (N : VonNeumannAlgebra KP), IsCornerVN groupVN projP N ∧ ¬ IsInStandardForm N := by
  obtain ⟨N, hcorner, hcomm, hrho_inj⟩ := corner_exists_and_commutant
  refine ⟨N, hcorner, ?_⟩
  rintro ⟨J0, _, hJ0_invol, _, hJ0_comm, _, _, _⟩
  have hinner_J0 : ∀ u v : KP, inner ℂ (J0 u) (J0 v) = inner ℂ v u := fun u v =>
    conj_iso_inner J0 u v
  let omP : KP := piP (delta 1)
  let xi : KP := J0 omP
  -- Conjugate `t ∈ N'` to `θ(t) = J0 ∘ t ∘ J0 ∈ N`.
  have theta_mem : ∀ y ∈ groupVN, ∃ b ∈ N, ∀ u : KP, b u = J0 (rhoP y (J0 u)) := by
    intro y hy
    obtain ⟨b, hbN, hb⟩ := (hJ0_comm (rhoP y)).mp ((hcomm (rhoP y)).mpr ⟨y, hy, rfl⟩)
    refine ⟨b, hbN, fun u => ?_⟩
    have := congr_arg J0 (hb (J0 u))
    simpa only [hJ0_invol] using this.symm
  -- Compute `⟪omP, θ(projP) omP⟫ = 1/4` via ICC weak convergence `R_{g_k} → 0`!
  have hs1_vanish : inner ℂ (rhoP (leftReg s1) xi) xi = 0 :=
    icc_s1_inner_zero N hcorner J0 hJ0_invol theta_mem
  -- Extract the projection `eN = θ(projP) ∈ N` and lift `E = liftP eN ∈ groupVN` with `τ(E) = 1/4`!
  obtain ⟨eN, heN_mem, heN⟩ := theta_mem projP projP_mem
  set E : H →L[ℂ] H := liftP eN
  have heN_proj : IsStarProjection eN := by
    have hrP_idem : rhoP projP * rhoP projP = rhoP projP := by
      rw [← rhoP_mul projP_mem projP_mem, projP_isStarProj.isIdempotentElem.eq]
    have hrP_sa : star (rhoP projP) = rhoP projP := by
      rw [← rhoP_star projP_mem, projP_isStarProj.isSelfAdjoint.star_eq]
    refine ⟨?_, ?_⟩
    · refine ContinuousLinearMap.ext fun u => ?_
      change eN (eN u) = eN u
      rw [heN, heN, hJ0_invol, ← clm_mul_apply, hrP_idem]
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
      refine ContinuousLinearMap.ext fun u => ext_inner_left ℂ fun v => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, heN, heN]
      symm
      calc inner ℂ v (J0 (rhoP projP (J0 u)))
          = inner ℂ (rhoP projP (J0 u)) (J0 v) := by
              simpa only [hJ0_invol v] using hinner_J0 (J0 v) (rhoP projP (J0 u))
        _ = inner ℂ (J0 u) (rhoP projP (J0 v)) := by
              have h := ContinuousLinearMap.adjoint_inner_right (rhoP projP) (J0 u) (J0 v)
              rw [← ContinuousLinearMap.star_eq_adjoint, hrP_sa] at h
              exact h.symm
        _ = inner ℂ (J0 (rhoP projP (J0 v))) u := by
              simpa only [hJ0_invol u] using (hinner_J0 (rhoP projP (J0 v)) (J0 u)).symm
  have hEProj : IsStarProjection E := by
    refine ⟨?_, ?_⟩
    · change iotaP.comp (eN.comp piP) * iotaP.comp (eN.comp piP) = iotaP.comp (eN.comp piP)
      refine ContinuousLinearMap.ext fun u => ?_
      have h1 : piP (eN (piP u)).1 = eN (piP u) :=
        Subtype.ext ((mem_KP_iff _).mp (eN (piP u)).2)
      change (eN (piP (eN (piP u)).1)).1 = (eN (piP u)).1
      rw [h1]
      exact congr_arg Subtype.val
        (congr_fun (congr_arg DFunLike.coe heN_proj.isIdempotentElem.eq) (piP u))
    · rw [IsSelfAdjoint]; dsimp [E, liftP]
      rw [star_iotaP_piP, heN_proj.isSelfAdjoint.star_eq]
  have hEM : E ∈ groupVN := by
    obtain ⟨a, haM, ha⟩ := (hcorner eN).mp heN_mem
    have heq : E = projP * a * projP := by
      refine ContinuousLinearMap.ext fun u => ?_
      change (eN (piP u)).1 = (projP * a * projP) u
      rw [ha (piP u)]
      change (projP * a * projP) (projP u) = (projP * a * projP) u
      rw [← clm_mul_apply (projP * a * projP) projP, mul_assoc (projP * a) projP projP,
        projP_isStarProj.isIdempotentElem.eq]
    rw [heq]
    exact mul_mem (mul_mem projP_mem haM) projP_mem
  have htau_E : inner ℂ (delta 1) (E (delta 1)) = (1 / 4 : ℂ) := by
    have h1 : inner ℂ (delta 1) (E (delta 1)) = inner ℂ (rhoP projP xi) xi := by
      change inner ℂ (delta 1) (eN omP).1 = _
      have h2 : inner ℂ (delta 1) (eN omP).1 = inner ℂ omP (eN omP) := by
        change inner ℂ (delta 1) (eN omP).1 = inner ℂ (projP (delta 1)) (eN omP).1
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          projP_isStarProj.isSelfAdjoint.star_eq, (mem_KP_iff _).mp (eN omP).2]
      rw [h2, heN]
      have h3 := hinner_J0 xi (rhoP projP xi)
      simpa only [xi, hJ0_invol] using h3
    have hrP_expand : rhoP projP xi =
        (1 / 2 : ℂ) • xi + (1 / 2 : ℂ) • rhoP (leftReg s1) xi := by
      apply Subtype.ext
      have hch : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        rw [one_div, map_inv₀, map_ofNat]
      have hcadd : conjJ ((1 : H →L[ℂ] H) + leftReg s1) = conjJ 1 + conjJ (leftReg s1) :=
        ContinuousLinearMap.ext fun u => by simp [conjJ_apply]
      have hcj : conjJ projP = (1 / 2 : ℂ) • ((1 : H →L[ℂ] H) + conjJ (leftReg s1)) := by
        dsimp only [projP]
        rw [conjJ_smul, hch, hcadd, conjJ_one]
      change (rhoP projP xi : H) = (1 / 2 : ℂ) • xi.1 + (1 / 2 : ℂ) • (rhoP (leftReg s1) xi : H)
      rw [rhoP_val projP_mem, rhoP_val (leftReg_mem s1), hcj, clm_smul_apply, clm_add_apply,
        clm_one_apply, smul_add]
    have hxi_sq : inner ℂ xi xi = (1 / 2 : ℂ) := by
      change inner ℂ (J0 omP) (J0 omP) = _
      rw [hinner_J0]
      change inner ℂ (projP (delta 1)) (projP (delta 1)) = _
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        projP_isStarProj.isSelfAdjoint.star_eq, ← clm_mul_apply,
        projP_isStarProj.isIdempotentElem.eq, tau_projP]
    have hch2 : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      rw [one_div, map_inv₀, map_ofNat]
    rw [h1, hrP_expand, inner_add_left, inner_smul_left, inner_smul_left, hch2,
      hs1_vanish, hxi_sq]
    norm_num
  have heN_xi : eN xi = xi := by
    rw [heN, show J0 xi = omP from hJ0_invol omP]
    have hrP_om : rhoP projP omP = omP := Subtype.ext (by
      rw [rhoP_val projP_mem]
      change conjJ projP (projP (delta 1)) = projP (delta 1)
      rw [← clm_mul_apply, ← groupVN_comm_conjJ projP_mem projP_mem,
        clm_mul_apply, conjJ_apply_delta_one projP_mem,
        projP_isStarProj.isSelfAdjoint.star_eq, ← clm_mul_apply,
        projP_isStarProj.isIdempotentElem.eq])
    rw [hrP_om]
  -- `N · xi` is dense in `KP` (since `J0 (N · xi) = N' · omP = {P y* δ₁ | y ∈ M}`, dense in `P(H)`)!
  have hxi_cyclic : ∀ w : KP, (∀ b ∈ N, inner ℂ (b xi) w = 0) → w = 0 := by
    intro w hw
    have horth' : ∀ y ∈ groupVN, inner ℂ (J0 w) (rhoP y omP) = 0 := by
      intro y hy
      obtain ⟨b, hbN, hb⟩ := theta_mem y hy
      have hbw : b xi = J0 (rhoP y omP) := by rw [hb, show J0 xi = omP from hJ0_invol omP]
      have h0 := hw b hbN
      have h1 : inner ℂ (J0 (rhoP y omP)) (J0 (J0 w)) = inner ℂ (J0 w) (rhoP y omP) :=
        hinner_J0 (rhoP y omP) (J0 w)
      rw [hJ0_invol w] at h1
      rwa [hbw, h1] at h0
    have hJw0 : (J0 w).1 = 0 := ext_by_delta fun g => by
      have h0 := horth' (leftReg g⁻¹) (leftReg_mem g⁻¹)
      have hval : (rhoP (leftReg g⁻¹) omP).1 = projP (delta g) := by
        rw [rhoP_val (leftReg_mem g⁻¹)]
        change conjJ (leftReg g⁻¹) (projP (delta 1)) = projP (delta g)
        rw [← clm_mul_apply, ← groupVN_comm_conjJ projP_mem (leftReg_mem g⁻¹),
          clm_mul_apply, conjJ_leftReg, rightReg_delta, one_mul, inv_inv]
      change inner ℂ (J0 w).1 (rhoP (leftReg g⁻¹) omP).1 = 0 at h0
      rw [hval, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        projP_isStarProj.isSelfAdjoint.star_eq, (mem_KP_iff _).mp (J0 w).2] at h0
      rw [inner_zero_right, ← inner_conj_symm, h0, map_zero]
    have : J0 w = 0 := Subtype.ext hJw0
    simpa [hJ0_invol] using congr_arg J0 this
  -- Apply `closed_graph_commutant` to `ξ₀ = eN omP`, `ξ₁ = xi`, `e' = rhoP E`!
  have hrE_proj : IsStarProjection (rhoP E) :=
    ⟨by rw [IsIdempotentElem, ← rhoP_mul hEM hEM, hEProj.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, ← rhoP_star hEM, hEProj.isSelfAdjoint.star_eq]⟩
  have hsupp_E : ∀ b ∈ N, b (eN omP) = rhoP E (b (omP)) := fun b hbN => by
    obtain ⟨a, haM, ha⟩ := (hcorner b).mp hbN
    apply Subtype.ext
    rw [ha (eN omP), rhoP_val hEM, ha omP]
    have hPaP_M : projP * a * projP ∈ groupVN := mul_mem (mul_mem projP_mem haM) projP_mem
    have hPaP_d1 : (projP * a * projP) (omP : H) = (projP * a * projP) (delta 1) := by
      change (projP * a * projP) (projP (delta 1)) = _
      rw [← clm_mul_apply (projP * a * projP) projP, mul_assoc (projP * a) projP projP,
        projP_isStarProj.isIdempotentElem.eq]
    change (projP * a * projP) (E (delta 1)) = conjJ E ((projP * a * projP) (omP : H))
    rw [hPaP_d1, ← clm_mul_apply (conjJ E), (groupVN_comm_conjJ hPaP_M hEM).symm,
      clm_mul_apply (projP * a * projP) (conjJ E), conjJ_apply_delta_one hEM,
      hEProj.isSelfAdjoint.star_eq]
  have hsupp_self : ∀ b ∈ N, b (eN omP) = rhoP E (b (eN omP)) := fun b hbN => by
    have h := hsupp_E b hbN
    rw [h, ← clm_mul_apply (rhoP E) (rhoP E), hrE_proj.isIdempotentElem.eq]
  have hclos := corner_closability N hcorner eN heN_mem xi heN_xi
  obtain ⟨B, hB_comm, hBE, hker_starB⟩ :=
    closed_graph_commutant N (rhoP E) hrE_proj (eN omP) xi hsupp_self hxi_cyclic hclos
  obtain ⟨y, hyM, hBy⟩ := (hcomm B).mp hB_comm
  have hyE : y * E = y := by
    rw [hBy, ← rhoP_mul hyM hEM] at hBE
    exact congr_arg Subtype.val (hrho_inj (a₁ := ⟨y * E, mul_mem hyM hEM⟩) (a₂ := ⟨y, hyM⟩) hBE)
  -- Deduce `ker (star y) = ⊥` via the orthogonal projection `q ∈ groupVN` onto `ker (star y)`!
  have hker_stary : ∀ u : H, star y u = 0 → u = 0 := by
    let KerY : Submodule ℂ H := LinearMap.ker (star y).toLinearMap
    have hKer_cl : IsClosed (KerY : Set H) :=
      isClosed_eq (star y).continuous continuous_const
    have : CompleteSpace KerY := hKer_cl.completeSpace_coe
    let q : H →L[ℂ] H := KerY.starProjection
    have hqProj : IsStarProjection q := (isStarProj_starProjection KerY)
    have hqM : q ∈ groupVN := by
      rw [VonNeumannAlgebra.IsStarProjection.mem_iff hqProj]
      intro z hz u hu
      rw [KerY.range_starProjection] at hu ⊢
      change (star y) (z u) = 0
      have hcomm := VonNeumannAlgebra.mem_commutant_iff.mp hz (star y) (star_mem hyM)
      rw [← clm_mul_apply, hcomm, clm_mul_apply]
      have hu0 : star y u = 0 := hu
      rw [hu0, map_zero]
    have hsy_q : star y * q = 0 := by
      refine ContinuousLinearMap.ext fun u => ?_
      exact KerY.starProjection_apply_mem u
    have hrho_q0 : rhoP q = 0 := by
      refine ContinuousLinearMap.ext fun v => ?_
      refine hker_starB (rhoP q v) ?_
      rw [hBy, ← rhoP_star hyM, ← clm_mul_apply, ← rhoP_mul (star_mem hyM) hqM,
        hsy_q]
      have hcj0 : conjJ (0 : H →L[ℂ] H) = 0 :=
        ContinuousLinearMap.ext fun u => by simp [conjJ_apply]
      apply Subtype.ext
      rw [rhoP_val groupVN.zero_mem', hcj0]; rfl
    have hq0 : q = 0 := by
      have hcj0 : conjJ (0 : H →L[ℂ] H) = 0 :=
        ContinuousLinearMap.ext fun u => by simp [conjJ_apply]
      have hr0 : rhoP (0 : H →L[ℂ] H) = 0 := by
        refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
        rw [rhoP_val groupVN.zero_mem', hcj0]; rfl
      exact congr_arg Subtype.val
        (hrho_inj (a₁ := ⟨q, hqM⟩) (a₂ := ⟨0, groupVN.zero_mem'⟩) (hrho_q0.trans hr0.symm))
    intro u hu
    have hqu : q u = u := Submodule.starProjection_eq_self_iff.mpr hu
    rw [hq0, clm_zero_apply] at hqu
    exact hqu.symm
  -- Contradiction from `τ(E) = 1/4 < 1/2`!
  refine not_dense_range_of_supp_le hEM hEProj ?_ hyM hyE hker_stary
  rw [htau_E]; norm_num

theorem disproof_main :
    ¬ (∀ (H₀ : Type) [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
      (M : VonNeumannAlgebra H₀) (τ : M → ℂ),
      IsTypeII1Factor M τ →
      IsStandardL2Representation M τ →
      (∀ (P : H₀ →L[ℂ] H₀) [CompleteSpace (projSubspace P)]
        (N : VonNeumannAlgebra (projSubspace P)),
        P ∈ M → IsStarProjection P → P ≠ 0 → IsCornerVN M P N →
        IsInStandardForm N) ∧
      (∀ (Q : H₀ →L[ℂ] H₀) [CompleteSpace (projSubspace Q)]
        (N : VonNeumannAlgebra (projSubspace Q)),
        Q ∈ M.commutant → IsStarProjection Q → Q ≠ 0 → IsReducedVN M Q N →
        IsInStandardForm N)) := by
  intro hmain
  obtain ⟨N, hcorner, hnot⟩ := corner_not_standard_form
  exact hnot ((hmain H groupVN tau groupVN_isTypeII1Factor groupVN_isStandardL2).1
    projP N projP_mem projP_isStarProj projP_ne_zero hcorner)

end

end Disproof_mo_338185

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338185.main) :=
  Disproof_mo_338185.disproof_main
