import OMAStatements.S_mo_69793
import Mathlib

noncomputable section

namespace OMA69793

abbrev H := lp (fun _ : ℕ => ℂ) 2
abbrev B := H →L[ℂ] H

instance instSep : TopologicalSpace.SeparableSpace H :=
  TopologicalSpace.isSeparable_univ_iff.1 (by
    simpa [← Submodule.topologicalClosure_coe] using
      ((Set.countable_range (default : HilbertBasis ℕ ℂ H)).isSeparable.span (R := ℂ)).closure)

lemma not_fd : ¬ FiniteDimensional ℂ H := fun _ =>
  (default : HilbertBasis ℕ ℂ H).orthonormal.linearIndependent.finite.false

abbrev U (J : Finset H) : Submodule ℂ H := Submodule.span ℂ J

def Qn (J : Finset H) : B := (U J)ᗮ.starProjection

lemma Qn_star (J : Finset H) : star (Qn J) = Qn J := isSelfAdjoint_starProjection _

lemma QK {K : B} (hK : IsCompactOperator K) {δ : ℝ} (hδ : 0 < δ) : ∃ J, ‖Qn J * K‖ ≤ δ := by
  obtain ⟨C, hC, hsub⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := (K : H →ₗ[ℂ] H)) hK 1
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (Metric.ball · δ) fun c _ => Metric.ball_mem_nhds c hδ
  refine ⟨t, ContinuousLinearMap.opNorm_le_of_unit_norm hδ.le fun x hx => ?_⟩
  obtain ⟨c, hc, hd⟩ := Set.mem_iUnion₂.1 (ht (hsub ⟨x, by simp [hx], rfl⟩))
  have := Submodule.norm_starProjection_apply_le (U t)ᗮ (K x - c)
  rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero
    (Submodule.subset_span (Finset.mem_coe.2 hc)), sub_zero] at this
  exact this.trans (mem_ball_iff_norm.1 hd).le

def I : Ideal B :=
  { compactOperator (RingHom.id ℂ) H H with
    smul_mem' := fun c _ h => IsCompactOperator.clm_comp h c }

instance instTwo : I.IsTwoSided := ⟨fun {_} b ha => IsCompactOperator.comp_clm ha b⟩

instance instClosed : IsClosed (I : Set B) := isClosed_setOfPred_isCompactOperator

lemma P_compact (T : B) (J : Finset H) : T - T * Qn J ∈ I := by
  rw [Qn, Submodule.starProjection_orthogonal', mul_sub, mul_one, sub_sub_cancel]
  exact ((isCompactOperator_of_locallyCompactSpace_dom
    (U J).orthogonalProjectionOnto).clm_comp (U J).subtypeL).clm_comp T

lemma star_compact {K : B} (hK : IsCompactOperator K) : IsCompactOperator (star K : B) :=
  isClosed_setOfPred_isCompactOperator.closure_subset (Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨J, hJ⟩ := QK hK (half_pos hε)
    refine ⟨star K - star K * Qn J, P_compact _ J, ?_⟩
    rw [dist_eq_norm, sub_sub_cancel, ← Qn_star, ← star_mul]
    exact (norm_star (Qn J * K)).trans_lt (by linarith))

abbrev Q := B ⧸ I

abbrev mk : B →+* Q := Ideal.Quotient.mk I

lemma qnorm_le (a : B) : ‖mk a‖ ≤ ‖a‖ := QuotientAddGroup.norm_mk_le_norm

lemma qnorm_lt (x : Q) {ε : ℝ} (hε : 0 < ε) : ∃ a : B, mk a = x ∧ ‖a‖ < ‖x‖ + ε :=
  QuotientAddGroup.exists_norm_mk_lt x hε

instance instNR : NormedRing Q where
  dist_eq x y := dist_eq_norm_neg_add x y
  norm_mul_le x y := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have := (h.const_add ‖x‖).mul (h.const_add ‖y‖)
    simp only [add_zero] at this
    refine ge_of_tendsto' this fun n => ?_
    have h0 : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩⟩ := qnorm_lt x h0, qnorm_lt y h0
    rw [← map_mul]
    exact (qnorm_le _).trans ((norm_mul_le a b).trans
      (mul_le_mul ha.le hb.le (norm_nonneg _) (by positivity)))

instance instNA : NormedAlgebra ℂ Q :=
  { Submodule.Quotient.normedSpace I ℂ, Ideal.Quotient.algebra ℂ with }

lemma mk_eq_mk {a b : B} : mk a = mk b ↔ a - b ∈ I := Ideal.Quotient.eq

instance instStar : Star Q := ⟨Quotient.map' star fun a b h => (Submodule.quotientRel_def I).2
  (by rw [← star_sub]; exact star_compact ((Submodule.quotientRel_def I).1 h))⟩

lemma star_mk (a : B) : star (mk a) = mk (star a) := rfl

instance instSR : StarRing Q where
  star_involutive := by rintro ⟨a⟩; exact congrArg mk (star_star a)
  star_mul := by rintro ⟨a⟩ ⟨b⟩; exact congrArg mk (star_mul a b)
  star_add := by rintro ⟨a⟩ ⟨b⟩; exact congrArg mk (star_add a b)

instance instSM : StarModule ℂ Q := ⟨fun c => by rintro ⟨a⟩; exact congrArg mk (star_smul c a)⟩

instance instCS : CStarRing Q where
  norm_mul_self_le x := by
    obtain ⟨T, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [star_mk, ← map_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨S, hS, hlt⟩ := qnorm_lt (mk (star T * T)) (half_pos hε)
    obtain ⟨J, hJ⟩ := QK (mk_eq_mk.1 hS) (half_pos hε)
    have hq := Submodule.starProjection_norm_le (U J)ᗮ
    have h1 : ‖mk T‖ ≤ ‖T * Qn J‖ := by rw [mk_eq_mk.2 (P_compact T J)]; exact qnorm_le _
    have h2 : ‖T * Qn J‖ * ‖T * Qn J‖ ≤ ‖S‖ + ε / 2 := by
      rw [← CStarRing.norm_star_mul_self, star_mul, Qn_star, ← mul_assoc]
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hq).trans ?_)
      rw [mul_assoc, ← sub_sub_cancel S (star T * T), mul_sub]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hq)) hJ)
    linarith [mul_self_le_mul_self (norm_nonneg _) h1]

instance instCA : CStarAlgebra Q where

def phi (θ : ℝ) : unitary Q :=
  ⟨Complex.exp (θ * Real.pi * Complex.I) • 1, Unitary.smul_mem_of_mem
    (Unitary.mem_iff_star_mul_self.2
      (by rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp)) (one_mem _)⟩

lemma phi_cont : Continuous phi := .subtype_mk (by fun_prop) _

lemma phi_zero : phi 0 = 1 := Subtype.ext (by simp [phi])

lemma pi_ne : phi 1 ≠ 1 := fun h => not_fd (.of_isCompactOperator_id
  (Ideal.Quotient.eq_zero_iff_mem.1 ((map_one mk).trans ((smul_eq_zero.1
    ((two_smul ℂ (1 : Q)).trans (neg_eq_iff_add_eq_zero.1
      (by simpa [phi] using congrArg Subtype.val h)))).resolve_left two_ne_zero))))

open Classical in
def tens (A _B : B) : B := if mk A = 1 then 1 else -1

open Classical in
def mu (a _b : unitary Q) : unitary Q := if (a : Q) = 1 then 1 else phi 1

def D : OMA.S_mo_69793.CalkinTensorData H H Q where
  infiniteDim := not_fd
  π := { Ideal.Quotient.mkₐ ℂ I with map_star' := fun _ => rfl }
  π_surjective := Ideal.Quotient.mk_surjective
  π_eq_zero_iff_compact _ := Ideal.Quotient.eq_zero_iff_mem
  iso := .refl ℂ H
  tensorOp := tens
  tensorOp_unitary A _ _ _ := by unfold tens; split_ifs <;> simp [Unitary.mem_iff]
  tensorOp_compact_sub_left A A' _ h := by
    unfold tens; rw [mk_eq_mk.2 h, sub_self]; exact isCompactOperator_zero
  tensorOp_compact_sub_right _ _ _ _ := by simp [tens, isCompactOperator_zero]
  μ := mu
  μ_eq_tensor a b A C (hA : mk A = a) _ _ _ := by
    change ↑(mu a b) = mk (tens A C)
    rw [mu, tens, hA]
    split_ifs <;> simp [phi]

lemma not_cont (h : Continuous fun p : unitary Q × unitary Q => D.μ p.1 p.2) : False := by
  have := isPreconnected_univ.constant_of_mapsTo (Set.toFinite {1, phi 1}).isDiscrete
    (h.comp (phi_cont.prodMk (continuous_const (y := (1 : unitary Q))))).continuousOn
    (fun θ _ => by by_cases phi θ = 1 <;> simp [D, mu, *]) (Set.mem_univ 1) (Set.mem_univ 0)
  simp [D, mu, pi_ne, phi_zero] at this

end OMA69793

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_69793.main) := by
  intro hmain
  exact OMA69793.not_cont (hmain OMA69793.D).1
