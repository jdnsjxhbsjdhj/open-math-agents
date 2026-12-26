import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

namespace SylowFour

private theorem tower (G : Type) [Group G] [Finite G] (π : G →* Equiv.Perm (Fin 4)) :
    ∃ H : Subgroup G, H.index ∣ 3 ∧ IsPGroup 2 (π.comp H.subtype).range := by
  let P : Sylow 2 π.range := default
  let H := P.toSubgroup.comap π.rangeRestrict
  refine ⟨H, ?_, ?_⟩
  · have h24 : Nat.card (Equiv.Perm (Fin 4)) = 2 ^ 3 * 3 := by
      rw [Nat.card_perm, Nat.card_fin] <;> rfl
    have hd : P.toSubgroup.index ∣ 2 ^ 3 * 3 := by
      rw [← h24]
      exact P.toSubgroup.index_dvd_card.trans π.range.card_subgroup_dvd_card
    have hc : Nat.Coprime P.toSubgroup.index (2 ^ 3) :=
      Nat.prime_two.coprime_pow_of_not_dvd P.not_dvd_index
    unfold H
    rw [Subgroup.index_comap_of_surjective _ π.rangeRestrict_surjective]
    exact hc.dvd_of_dvd_mul_left hd
  · have hm : H.map π.rangeRestrict = P.toSubgroup :=
      Subgroup.map_comap_eq_self_of_surjective π.rangeRestrict_surjective _
    have he := congrArg (Subgroup.map π.range.subtype) hm
    rw [Subgroup.map_map, MonoidHom.subtype_comp_rangeRestrict] at he
    rw [MonoidHom.range_comp, Subgroup.range_subtype, he]
    exact P.isPGroup'.map π.range.subtype

end SylowFour

namespace CenterLine

private lemma coordinates {u v : Fin 2 → ℂ} (h : LinearIndependent ℂ ![u, v])
    (w : Fin 2 → ℂ) : ∃ x y : ℂ, x • u + y • v = w := by
  have ht := h.span_eq_top_of_card_eq_finrank (Module.finrank_fintype_fun_eq_card ℂ).symm
  rw [Matrix.range_cons_cons_empty] at ht
  apply Submodule.mem_span_pair.mp
  rw [ht]
  exact Submodule.mem_top

private lemma scalar_of_pair {A : Matrix (Fin 2) (Fin 2) ℂ} {u v : Fin 2 → ℂ} {z : ℂ}
    (h : LinearIndependent ℂ ![u, v]) (hu : A.mulVec u = z • u) (hv : A.mulVec v = z • v) :
    A = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x, y, hxy⟩ := coordinates h (Pi.single i 1)
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, ← hxy, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv, smul_add, smul_comm x z, smul_comm y z]

private theorem stable (G : Type) [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hn : ¬ ∃ z : ℂ, M = z • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (hc : ∀ g, Commute M (ρ g).val) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ g, ∃ a : ℂ, (ρ g).val.mulVec v = a • v := by
  obtain ⟨r,hr⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v,hv⟩ := hr.exists_hasEigenvector
  have hz : v ≠ 0 := hv.2
  have he : M.mulVec v = r • v := hv.apply_eq_smul
  refine ⟨v,hz,?_⟩
  intro g
  have he' : M.mulVec ((ρ g).val.mulVec v) = r • (ρ g).val.mulVec v := by
    rw [Matrix.mulVec_mulVec, (hc g).eq, ← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul]
  by_contra h
  apply hn
  exact ⟨r,scalar_of_pair ((LinearIndependent.pair_iff' hz).mpr
    (fun z h' => h ⟨z,h'.symm⟩)) he he'⟩

private theorem split_trace (G : Type) [Group G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (v : Fin 2 → ℂ) (hv : v ≠ 0) (he : ∀ g, ∃ a : ℂ, (ρ g).val.mulVec v = a • v) :
    ∃ χ ψ : G →* ℂ, ∀ g : G,
      (ρ g).val.trace = χ g + ψ g ∧ (ρ g).val.det = χ g * ψ g := by
  choose r hr using he
  let χ : G →* ℂ :=
    { toFun := r
      map_one' := by
        apply smul_left_injective ℂ hv
        change r 1 • v = (1 : ℂ) • v
        rw [← hr, map_one, Units.val_one, Matrix.one_mulVec, one_smul]
      map_mul' := by
        intro g h
        apply smul_left_injective ℂ hv
        change r (g*h) • v = (r g * r h) • v
        rw [← hr, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hr h,
          Matrix.mulVec_smul, hr g, smul_smul, mul_comm] }
  let δ : G →* ℂ := Matrix.detMonoidHom.comp ((Units.coeHom _).comp ρ)
  let ψ : G →* ℂ :=
    { toFun := fun g => δ g * χ (g⁻¹)
      map_one' := by simp
      map_mul' := by
        intro g h
        rw [map_mul, mul_inv_rev, map_mul]
        ring }
  refine ⟨χ,ψ,?_⟩
  intro g
  have hne : χ g ≠ 0 := ((Group.isUnit g).map χ).ne_zero
  have hdet : (ρ g).val.det = χ g * ψ g := by
    change δ g = χ g * (δ g * χ (g⁻¹))
    rw [← mul_assoc, mul_comm (χ g), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hd : ((ρ g).val - χ g • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v,hv,?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hr]
    exact sub_self _
  refine ⟨?_,hdet⟩
  apply mul_left_cancel₀ hne
  simp only [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply] at hd hdet ⊢
  norm_num at hd
  linear_combination hdet - hd

end CenterLine

namespace CenterLine

private theorem line (G P : Type) [Group G] [Group P] [Finite P]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ) (π : G →* P)
    (hs : Function.Surjective π) (hp : IsPGroup 2 P)
    (hk : ∀ g : G, π g = 1 ↔ ∃ z : ℂ, (ρ g).val = z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    ∃ K : Subgroup G, K.index ∣ 2 ∧ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ g : K, ∃ a : ℂ, (ρ g.val).val.mulVec v = a • v := by
  rcases subsingleton_or_nontrivial P with hP | hP
  · refine ⟨⊤, by simp, fun _ => 1, ?_, ?_⟩
    · intro h
      exact one_ne_zero (congrFun h 0)
    · intro g
      obtain ⟨z, hz⟩ := (hk g.val).mp (Subsingleton.elim _ _)
      exact ⟨z, by rw [hz, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
  letI : Nontrivial P := hP
  letI : Nontrivial (Subgroup.center P) := hp.center_nontrivial
  obtain ⟨c, hc⟩ := exists_ne (1 : Subgroup.center P)
  obtain ⟨x, hx⟩ := hs c.val
  let M := (ρ x).val
  have hn : ¬ ∃ z : ℂ, M = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    intro hz
    exact hc (Subtype.ext (hx.symm.trans ((hk x).mpr hz)))
  let K := (Subgroup.centralizer {ρ x}).comap ρ
  have mem (g : G) : g ∈ K ↔ (ρ g).val * M = M * (ρ g).val := by
    change ρ g ∈ Subgroup.centralizer {ρ x} ↔ _
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact Units.ext_iff
  -- Centrality modulo scalars gives a scalar commutator, of determinant one.
  have anti (g : G) (hg : g ∉ K) : (ρ g).val * M = -(M * (ρ g).val) := by
    have hcentral : π g * π x = π x * π g := by
      rw [hx]
      exact Subgroup.mem_center_iff.mp c.property (π g)
    have hzero : π (g * x * (x * g)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, map_mul, hcentral, mul_inv_cancel]
    obtain ⟨z, hz⟩ := (hk _).mp hzero
    have hmul : (ρ g).val * M = z • (M * (ρ g).val) := by
      have he : (ρ (g * x * (x * g)⁻¹)).val * (ρ (x * g)).val = z • (ρ (x * g)).val := by
        rw [hz, Matrix.smul_mul, one_mul]
      change (ρ (g * x * (x * g)⁻¹) * ρ (x * g)).val = z • (ρ (x * g)).val at he
      rw [← map_mul, inv_mul_cancel_right, map_mul, map_mul] at he
      exact he
    have hsq : z ^ 2 = 1 := by
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
        mul_comm (ρ g).val.det M.det] at hd
      have hne : M.det * (ρ g).val.det ≠ 0 :=
        mul_ne_zero (ρ x).det_ne_zero (ρ g).det_ne_zero
      exact mul_right_cancel₀ hne (hd.symm.trans (one_mul _).symm)
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact (hg ((mem g).mpr (by simpa only [h, one_smul] using hmul))).elim
    · simpa only [h, neg_one_smul] using hmul
  have hindex : K.index ∣ 2 := by
    apply Subgroup.index_dvd_two_iff.mpr
    by_cases ht : ∀ g : G, g ∈ K
    · exact ⟨1, fun b => Or.inr (ht b)⟩
    obtain ⟨a, ha⟩ := not_forall.mp ht
    refine ⟨a, fun b => ?_⟩
    by_cases hb : b ∈ K
    · exact Or.inr hb
    left
    apply (mem _).mpr
    rw [map_mul]
    change (ρ b).val * (ρ a).val * M = M * ((ρ b).val * (ρ a).val)
    rw [mul_assoc, anti a ha, mul_neg, ← mul_assoc, anti b hb, neg_mul, neg_neg, mul_assoc]
  refine ⟨K, hindex, ?_⟩
  exact stable K (ρ.comp K.subtype) M hn fun g => ((mem g.val).mp g.property).symm

end CenterLine


set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro G _ _ ρ π hk
  obtain ⟨H,hH,hP⟩ := SylowFour.tower G π
  let τ := π.comp H.subtype
  obtain ⟨K,hK,v,hv,hline⟩ :=
    CenterLine.line H τ.range (ρ.comp H.subtype) τ.rangeRestrict τ.rangeRestrict_surjective hP
      (by
        intro h
        exact (show τ.rangeRestrict h = 1 ↔ π h.val = 1 from Subtype.ext_iff).trans
          (hk h.val))
  have hn : K.Normal := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hK with h | h
    · exact Subgroup.normal_of_index_eq_one h
    · exact Subgroup.normal_of_index_eq_two h
  exact ⟨H,hH,K,hn,hK,CenterLine.split_trace K
    ((ρ.comp H.subtype).comp K.subtype) v hv hline⟩
