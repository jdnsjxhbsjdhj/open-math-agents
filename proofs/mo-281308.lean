import OMAStatements.S_mo_281308

-- Credit: @pankajarm

open OMA.S_mo_281308 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_281308.main := by
  classical
  intro K I _ _ _ _ n w F J ρ hF hJ hg hn
  let A := graded w F
  let S := fixedSpace ρ
  let c : K := (Fintype.card I : K)⁻¹
  let P : Matrix (Fin n) (Fin n) K := c • ∑ i, ρ i
  have hc : c * (Fintype.card I : K) = 1 := by
    apply inv_mul_cancel₀
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  have hA : ∀ v ∈ S, A.mulVecLin v ∈ S := by
    intro v hv i
    change ∀ j, ρ j *ᵥ v = v at hv
    change ρ i *ᵥ (A *ᵥ v) = A *ᵥ v
    obtain ⟨j, hj⟩ := hn i
    change ρ i * A = A * ρ j at hj
    rw [mulVec_mulVec, hj, ← mulVec_mulVec, hv j]
  have hP : ∀ v, P.mulVecLin v ∈ S := by
    intro v i
    change ρ i *ᵥ (P *ᵥ v) = P *ᵥ v
    simp only [P, smul_mulVec, sum_mulVec, mulVec_smul, mulVec_sum,
      mulVec_mulVec, ← map_mul]
    rw [(Group.mulLeft_bijective i).sum_comp (fun j => ρ j *ᵥ v)]
  have hfix : ∀ v ∈ S, P *ᵥ v = v := by
    intro v hv
    change ∀ j, ρ j *ᵥ v = v at hv
    simp only [P, smul_mulVec, sum_mulVec, hv, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul K, smul_smul, hc, one_smul]
  let p := P.mulVecLin.codRestrict S hP
  let B := A.mulVecLin.restrict hA
  have hleft : S.subtype.comp (B.comp p) = (A * P).mulVecLin := by
    apply LinearMap.ext
    intro v
    change A *ᵥ (P *ᵥ v) = (A * P) *ᵥ v
    rw [mulVec_mulVec]
  have hright : (B.comp p).comp S.subtype = B := by
    apply LinearMap.ext
    intro v
    have hv : p (v : Fin n → K) = v := Subtype.ext (hfix v v.property)
    change B (p (v : Fin n → K)) = B v
    rw [hv]
  have htr : LinearMap.trace K S B = (A * P).trace := by
    rw [← hright, LinearMap.trace_comp_comm', hleft]
    exact (A * P).trace_toLin'_eq
  have hdiag : ∀ i, (F * J i).trace = (A * ρ i).trace := by
    intro i
    rw [← hg i]
    unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro a _
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro b _
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · simp [A, graded, hab.ne, (hJ i) b a hab]
    · change F a b * J i b a =
        (if w a = w b then F a b else 0) * (if w b = w a then J i b a else 0)
      rw [if_pos hab, if_pos hab.symm]
    · simp [A, graded, hab.ne, hF a b hab]
  have havg : LinearMap.trace K S B = c * ∑ i, (F * J i).trace := by
    rw [htr]
    simp only [P, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul, hdiag]
  refine ⟨hA, havg, hdiag, ?_⟩
  intro hi
  change LinearMap.trace K S B = F.trace ∧ ∀ i, (F * J i).trace = LinearMap.trace K S B
  have hsame : ∀ i, (F * J i).trace = F.trace := by
    intro i
    rw [hdiag, hi, mul_one]
    simp [A, graded, Matrix.trace]
  rw [havg]
  simp only [hsame, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hc, one_mul,
    implies_true, and_self]
