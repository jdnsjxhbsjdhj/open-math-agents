import OMAStatements.S_mo_438028

open OMA.S_mo_438028
open scoped ContDiff

namespace OMA.P_mo_438028

section lower
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 1000000 in
/-- The algebraic part: the Gauss equations of curvature -1 have no solution with one normal direction. -/
theorem no_normal [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E ≤ 4) (a : ℝ) (ha : 0 < a)
    (F : Fin 3 → E) (S : Fin 3 → Fin 3 → E) (hS : ∀ i j, S i j = S j i)
    (hF : ∀ i j, inner ℝ (F i) (F j) = if i = j then (if i = 0 then 1 else a) else 0)
    (c110 : inner ℝ (S 1 1) (F 0) = -a) (c111 : inner ℝ (S 1 1) (F 1) = 0) (c112 : inner ℝ (S 1 1) (F 2) = 0)
    (c220 : inner ℝ (S 2 2) (F 0) = -a) (c221 : inner ℝ (S 2 2) (F 1) = 0) (c222 : inner ℝ (S 2 2) (F 2) = 0)
    (c120 : inner ℝ (S 1 2) (F 0) = 0) (c121 : inner ℝ (S 1 2) (F 1) = 0) (c122 : inner ℝ (S 1 2) (F 2) = 0)
    (c010 : inner ℝ (S 0 1) (F 0) = 0) (c011 : inner ℝ (S 0 1) (F 1) = a) (c012 : inner ℝ (S 0 1) (F 2) = 0)
    (c020 : inner ℝ (S 0 2) (F 0) = 0) (c021 : inner ℝ (S 0 2) (F 1) = 0) (c022 : inner ℝ (S 0 2) (F 2) = a)
    (c000 : inner ℝ (S 0 0) (F 0) = 0) (c001 : inner ℝ (S 0 0) (F 1) = 0) (c002 : inner ℝ (S 0 0) (F 2) = 0)
    (g1 : inner ℝ (S 1 1) (S 2 2) - inner ℝ (S 1 2) (S 1 2) = 0)
    (g2 : inner ℝ (S 1 1) (S 0 0) - inner ℝ (S 0 1) (S 0 1) = -2 * a)
    (g3 : inner ℝ (S 2 2) (S 0 0) - inner ℝ (S 0 2) (S 0 2) = -2 * a)
    (g4 : inner ℝ (S 1 1) (S 0 2) - inner ℝ (S 1 2) (S 0 1) = 0)
    (g5 : inner ℝ (S 2 2) (S 0 1) - inner ℝ (S 1 2) (S 0 2) = 0)
    (g6 : inner ℝ (S 0 0) (S 1 2) - inner ℝ (S 0 1) (S 0 2) = 0) : False := by
  have f00 : inner ℝ (F 0) (F 0) = (1 : ℝ) := (hF 0 0).trans (by simp)
  have f11 : inner ℝ (F 1) (F 1) = a := (hF 1 1).trans (by simp)
  have f22 : inner ℝ (F 2) (F 2) = a := (hF 2 2).trans (by simp)
  have f01 : inner ℝ (F 0) (F 1) = (0 : ℝ) := (hF 0 1).trans (by simp)
  have f02 : inner ℝ (F 0) (F 2) = (0 : ℝ) := (hF 0 2).trans (by simp)
  have f12 : inner ℝ (F 1) (F 2) = (0 : ℝ) := (hF 1 2).trans (by simp)
  have f10 : inner ℝ (F 1) (F 0) = 0 := by rw [real_inner_comm]; exact f01
  have f20 : inner ℝ (F 2) (F 0) = 0 := by rw [real_inner_comm]; exact f02
  have f21 : inner ℝ (F 2) (F 1) = 0 := by rw [real_inner_comm]; exact f12
  let V := Submodule.span ℝ (Set.range F)
  have hli : LinearIndependent ℝ F := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ) ?_ ?_
    · intro i h0
      have := hF i i
      rw [h0, inner_zero_left, if_pos rfl] at this
      split_ifs at this <;> linarith
    · intro i j hij
      rw [hF, if_neg hij]
  have hV : Module.finrank ℝ V = 3 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hW : Module.finrank ℝ Vᗮ ≤ 1 := by
    have := V.finrank_add_finrank_orthogonal
    omega
  obtain ⟨ν, hν⟩ := finrank_le_one_iff.1 hW
  have hperp : ∀ w : E, inner ℝ w (F 0) = 0 → inner ℝ w (F 1) = 0 → inner ℝ w (F 2) = 0 →
      ∃ c : ℝ, w = c • (ν : E) := by
    intro w h0 h1 h2
    have hw : w ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction (p := fun u _ => inner ℝ w u = 0) ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_right, hx, mul_zero]
    obtain ⟨c, hc⟩ := hν ⟨w, hw⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  obtain ⟨b11, h11⟩ := hperp (S 1 1 + a • F 0) (by rw [inner_add_left, inner_smul_left, c110, f00]; simp)
    (by rw [inner_add_left, inner_smul_left, c111, f01]; simp) (by rw [inner_add_left, inner_smul_left, c112, f02]; simp)
  obtain ⟨b22, h22⟩ := hperp (S 2 2 + a • F 0) (by rw [inner_add_left, inner_smul_left, c220, f00]; simp)
    (by rw [inner_add_left, inner_smul_left, c221, f01]; simp) (by rw [inner_add_left, inner_smul_left, c222, f02]; simp)
  obtain ⟨b12, h12⟩ := hperp (S 1 2) c120 c121 c122
  obtain ⟨b01, h01⟩ := hperp (S 0 1 - F 1) (by rw [inner_sub_left, c010, f10]; simp)
    (by rw [inner_sub_left, c011, f11]; simp) (by rw [inner_sub_left, c012, f12]; simp)
  obtain ⟨b02, h02⟩ := hperp (S 0 2 - F 2) (by rw [inner_sub_left, c020, f20]; simp)
    (by rw [inner_sub_left, c021, f21]; simp) (by rw [inner_sub_left, c022, f22]; simp)
  obtain ⟨b00, h00⟩ := hperp (S 0 0) c000 c001 c002
  have n0 : inner ℝ (ν : E) (F 0) = 0 := (Submodule.mem_orthogonal' _ _).1 ν.2 _ (Submodule.subset_span ⟨0, rfl⟩)
  have n1 : inner ℝ (ν : E) (F 1) = 0 := (Submodule.mem_orthogonal' _ _).1 ν.2 _ (Submodule.subset_span ⟨1, rfl⟩)
  have n2 : inner ℝ (ν : E) (F 2) = 0 := (Submodule.mem_orthogonal' _ _).1 ν.2 _ (Submodule.subset_span ⟨2, rfl⟩)
  have n0' : inner ℝ (F 0) (ν : E) = 0 := by rw [real_inner_comm]; exact n0
  have n1' : inner ℝ (F 1) (ν : E) = 0 := by rw [real_inner_comm]; exact n1
  have n2' : inner ℝ (F 2) (ν : E) = 0 := by rw [real_inner_comm]; exact n2
  obtain ⟨N, hN⟩ : ∃ N : ℝ, inner ℝ (ν : E) (ν : E) = N := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ real_inner_self_nonneg
  rw [← eq_sub_iff_add_eq] at h11 h22
  rw [sub_eq_iff_eq_add] at h01 h02
  rw [h11, h22, h12] at g1
  rw [h11, h00, h01] at g2
  rw [h22, h00, h02] at g3
  rw [h11, h02, h12, h01] at g4
  rw [h22, h01, h12, h02] at g5
  rw [h00, h12, h01, h02] at g6
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, n0, n1, n2, n0', n1', n2', f00, f11, f22, f01, f02, f12, f10, f20, f21, hN]
    at g1 g2 g3 g4 g5 g6
  have hNp : 0 < N := by
    rcases hN0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at g1
      nlinarith [mul_pos ha ha]
  have e4 : b11 * b02 - b12 * b01 = 0 :=
    (mul_eq_zero.1 (show (b11 * b02 - b12 * b01) * N = 0 by linear_combination g4)).resolve_right hNp.ne'
  have e5 : b22 * b01 - b12 * b02 = 0 :=
    (mul_eq_zero.1 (show (b22 * b01 - b12 * b02) * N = 0 by linear_combination g5)).resolve_right hNp.ne'
  have e6 : b00 * b12 - b01 * b02 = 0 :=
    (mul_eq_zero.1 (show (b00 * b12 - b01 * b02) * N = 0 by linear_combination g6)).resolve_right hNp.ne'
  have e1 : (b11 * b22 - b12 * b12) * N = -(a * a) := by linear_combination g1
  have e2 : (b11 * b00 - b01 * b01) * N = -a := by linear_combination g2
  have e3 : (b22 * b00 - b02 * b02) * N = -a := by linear_combination g3
  have z : b01 = 0 := by
    have h : b01 * a = 0 := by linear_combination b01 * e3 - N * b00 * e5 - N * b02 * e6
    exact (mul_eq_zero.1 h).resolve_right ha.ne'
  rw [z] at e2 e4 e6
  have h1 : (a * b00 - b11) * a = 0 := by
    linear_combination b00 * e1 - b11 * e3 + N * b12 * e6 - N * b02 * e4
  have h2 : b11 = a * b00 := by
    have := (mul_eq_zero.1 h1).resolve_right ha.ne'
    linarith
  rw [h2] at e2
  have h3 : (b00 * b00 * N + 1) * a = 0 := by linear_combination e2
  have h4 := (mul_eq_zero.1 h3).resolve_right ha.ne'
  nlinarith [mul_nonneg (mul_self_nonneg b00) hN0]

/-- Mixed second derivatives agree. -/
theorem sym {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : (Fin 3 → ℝ) → G} {q : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f q) (v w : Fin 3 → ℝ) :
    fderiv ℝ (fun q => fderiv ℝ f q v) q w = fderiv ℝ (fun q => fderiv ℝ f q w) q v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) q :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : IsSymmSndFDerivAt ℝ f q := hf.isSymmSndFDerivAt (by simp)
  have h3 : ∀ v w : Fin 3 → ℝ, fderiv ℝ (fun q => fderiv ℝ f q v) q w = fderiv ℝ (fderiv ℝ f) q w v := by
    intro v w
    rw [(h1.hasFDerivAt.clm_apply (hasFDerivAt_const v q)).fderiv]
    simp
  rw [h3, h3]
  exact h2 w v

theorem cd {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : (Fin 3 → ℝ) → G} {q : Fin 3 → ℝ}
    {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f q) (h : m + 1 ≤ n) (v : Fin 3 → ℝ) :
    ContDiffAt ℝ m (fun q => fderiv ℝ f q v) q :=
  (hf.fderiv_right h).clm_apply contDiffAt_const

/-- Coordinate directions. -/
noncomputable def e (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- Derivatives of the metric coefficients, divided by exp (2 t). -/
noncomputable def gam (i j k : Fin 3) : ℝ := if i = j ∧ i ≠ 0 ∧ k = 0 then 2 else 0

/-- Christoffel symbols of the first kind, divided by exp (2 t). -/
noncomputable def chr (i j l : Fin 3) : ℝ := (gam i l j + gam j l i - gam i j l) / 2

theorem dexp (c d : ℝ) (q : Fin 3 → ℝ) (k : Fin 3) :
    fderiv ℝ (fun q : Fin 3 → ℝ => d + c * Real.exp (2 * q 0)) q (e k) =
      c * (if k = 0 then 2 else 0) * Real.exp (2 * q 0) := by
  have h1 : HasFDerivAt (fun q : Fin 3 → ℝ => q 0) (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) q :=
    hasFDerivAt_apply 0 q
  have h2 := (((h1.const_mul 2).exp).const_mul c).const_add d
  rw [h2.fderiv]
  unfold e
  by_cases hk : k = 0
  · subst hk; simp; ring
  · simp [hk, Ne.symm hk]

theorem gcoef (q : Fin 3 → ℝ) (i j : Fin 3) : met q (e i) (e j) =
    (if i = 0 ∧ j = 0 then 1 else 0) + (gam i j 0 / 2) * Real.exp (2 * q 0) := by
  unfold met e gam
  fin_cases i <;> fin_cases j <;> simp

theorem lower (n : ℕ) (U : Set (Fin 3 → ℝ)) (F : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin n))
    (hU : IsOpen U) (hne : U.Nonempty) (hF : ContDiffOn ℝ 3 F U) (hiso : IsometricOn U F) : 5 ≤ n := by
  by_contra hn
  obtain ⟨x, hx⟩ := hne
  have hCF : ∀ q ∈ U, ContDiffAt ℝ 3 F q := fun q hq => hF.contDiffAt (hU.mem_nhds hq)
  let G : Fin 3 → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin n) := fun i q => fderiv ℝ F q (e i)
  let H : Fin 3 → Fin 3 → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin n) := fun i j q => fderiv ℝ (G i) q (e j)
  have hG : ∀ i, ∀ q ∈ U, ContDiffAt ℝ 2 (G i) q := fun i q hq => cd (hCF q hq) (by norm_num) _
  have hH : ∀ i j, ∀ q ∈ U, ContDiffAt ℝ 1 (H i j) q := fun i j q hq => cd (hG i q hq) (by norm_num) _
  have hGd : ∀ i, ∀ q ∈ U, DifferentiableAt ℝ (G i) q := fun i q hq =>
    (hG i q hq).differentiableAt (by norm_num)
  have hHd : ∀ i j, ∀ q ∈ U, DifferentiableAt ℝ (H i j) q := fun i j q hq =>
    (hH i j q hq).differentiableAt (by norm_num)
  have hHs : ∀ i j, ∀ q ∈ U, H i j q = H j i q := fun i j q hq =>
    sym ((hCF q hq).of_le (by norm_num)) (e i) (e j)
  have hKs : ∀ i j k, ∀ q ∈ U, fderiv ℝ (H i j) q (e k) = fderiv ℝ (H i k) q (e j) := fun i j k q hq =>
    sym (hG i q hq) (e j) (e k)
  have A : ∀ i j, ∀ q ∈ U, inner ℝ (G i q) (G j q) =
      (if i = 0 ∧ j = 0 then 1 else 0) + (gam i j 0 / 2) * Real.exp (2 * q 0) := fun i j q hq => by
    rw [← gcoef]; exact hiso q hq _ _
  have B : ∀ i j k, ∀ q ∈ U, inner ℝ (G i q) (H j k q) + inner ℝ (H i k q) (G j q) =
      gam i j k * Real.exp (2 * q 0) := by
    intro i j k q hq
    have h1 := fderiv_inner_apply ℝ (hGd i q hq) (hGd j q hq) (e k)
    have h2 : (fun q => inner ℝ (G i q) (G j q)) =ᶠ[nhds q] fun q =>
        (if i = 0 ∧ j = 0 then 1 else 0) + (gam i j 0 / 2) * Real.exp (2 * q 0) := by
      filter_upwards [hU.mem_nhds hq] with r hr using A i j r hr
    rw [h2.fderiv_eq, dexp] at h1
    rw [← h1]
    unfold gam
    by_cases hk : k = 0
    · subst hk; split_ifs <;> simp_all
    · simp [hk]
  have B' : ∀ i j l, ∀ q ∈ U, inner ℝ (H i j q) (G l q) = chr i j l * Real.exp (2 * q 0) := by
    intro i j l q hq
    have h1 := B i l j q hq
    have h2 := B j l i q hq
    have h3 := B i j l q hq
    rw [hHs l j q hq, real_inner_comm] at h1
    rw [hHs l i q hq, real_inner_comm, hHs j i q hq] at h2
    rw [hHs j l q hq] at h3
    have h4 := hHs i l q hq
    have h5 := hHs l j q hq
    unfold chr
    rw [real_inner_comm] at h3
    rw [hHs j l q hq] at h1
    linarith
  have K : ∀ i j k l, inner ℝ (H i j x) (H l k x) - inner ℝ (H i k x) (H l j x) =
      chr i j l * (if k = 0 then 2 else 0) * Real.exp (2 * x 0) -
        chr i k l * (if j = 0 then 2 else 0) * Real.exp (2 * x 0) := by
    have h0 : ∀ i j k l, inner ℝ (H i j x) (H l k x) + inner ℝ (fderiv ℝ (H i j) x (e k)) (G l x) =
        chr i j l * (if k = 0 then 2 else 0) * Real.exp (2 * x 0) := by
      intro i j k l
      have h1 := fderiv_inner_apply ℝ (hHd i j x hx) (hGd l x hx) (e k)
      have h2 : (fun q => inner ℝ (H i j q) (G l q)) =ᶠ[nhds x] fun q =>
          0 + chr i j l * Real.exp (2 * q 0) := by
        filter_upwards [hU.mem_nhds hx] with r hr
        rw [zero_add]; exact B' i j l r hr
      rw [h2.fderiv_eq, dexp] at h1
      exact h1.symm
    intro i j k l
    have h1 := h0 i j k l
    have h2 := h0 i k j l
    rw [hKs i k j x hx] at h2
    linarith
  have a0 := Real.exp_pos (2 * x 0)
  have hs := fun i j => hHs i j x hx
  have c := fun i j l => B' i j l x hx
  refine no_normal (E := EuclideanSpace ℝ (Fin n)) (by rw [finrank_euclideanSpace_fin]; omega)
    (Real.exp (2 * x 0)) a0 (fun i => G i x) (fun i j => H i j x) hs ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [A i j x hx]
    unfold gam
    fin_cases i <;> fin_cases j <;> simp
  all_goals first
    | (rw [c]; simp [chr, gam]; done)
    | skip
  · have := K 1 1 2 2; rw [hs 2 1] at this; rw [this]; simp [chr, gam]
  · have := K 1 1 0 0; rw [hs 1 0] at this; rw [this]; simp [chr, gam]
  · have := K 2 2 0 0; rw [hs 2 0] at this; rw [this]; simp [chr, gam]
  · have := K 1 1 2 0; rw [this]; simp [chr, gam]
  · have := K 2 2 1 0; rw [hs 2 1] at this; rw [this]; simp [chr, gam]
  · have := K 0 0 1 2; rw [hs 2 1, hs 2 0] at this; rw [this]; simp [chr, gam]
end lower

section upper
open Real

/-- A smooth function which vanishes near all points s + 2 j can be divided by a step function with values
in c times the positive integers so that the quotient is smooth and small together with its derivative. -/
theorem block (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (s c : ℝ) (hc : 0 < c)
    (hz : ∀ j : ℤ, ∀ᶠ t in nhds (s + 2 * j), a t = 0) :
    ∃ h : ℝ → ℝ, (∀ t, |a t / h t| ≤ 1 / 4) ∧ (∀ t, ∃ N : ℕ, 0 < N ∧ h t = c * N) ∧
      ∀ t₀, ∃ c₀ : ℝ, 0 < c₀ ∧ |deriv a t₀ / c₀| ≤ 1 / 4 ∧
        ∀ᶠ t in nhds t₀, a t / h t = a t / c₀ ∧ (a t = 0 ∨ h t = c₀) := by
  have hda : Continuous (deriv a) := ha.continuous_deriv (by simp)
  have hN : ∀ j : ℤ, ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Set.Icc (s + 2 * j) (s + 2 * j + 2),
      |a t| ≤ c * N / 4 ∧ |deriv a t| ≤ c * N / 4 := by
    intro j
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := s + 2 * j) (b := s + 2 * j + 2)).exists_bound_of_continuousOn
      ha.continuous.continuousOn
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := s + 2 * j) (b := s + 2 * j + 2)).exists_bound_of_continuousOn
      hda.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * max (max C D) 0 / c)
    rw [div_lt_iff₀ hc] at hN
    have h0 : 0 ≤ max (max C D) 0 := le_max_right _ _
    have h1 : C ≤ max (max C D) 0 := (le_max_left _ _).trans (le_max_left _ _)
    have h2 : D ≤ max (max C D) 0 := (le_max_right _ _).trans (le_max_left _ _)
    refine ⟨N, ?_, fun t ht => ⟨?_, ?_⟩⟩
    · rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp at hN; linarith
      · exact h
    · have := hC t ht; rw [Real.norm_eq_abs] at this; linarith
    · have := hD t ht; rw [Real.norm_eq_abs] at this; linarith
  choose N hN0 hNb using hN
  have small : ∀ (x : ℝ) (j : ℤ), |x| ≤ c * N j / 4 → |x / (c * N j)| ≤ 1 / 4 := by
    intro x j hx
    have hp : 0 < c * N j := mul_pos hc (Nat.cast_pos.2 (hN0 j))
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]; linarith
  have hfl : ∀ t, t ∈ Set.Icc (s + 2 * (⌊(t - s) / 2⌋ : ℤ)) (s + 2 * (⌊(t - s) / 2⌋ : ℤ) + 2) := by
    intro t
    have h1 := Int.floor_le ((t - s) / 2)
    have h2 := Int.lt_floor_add_one ((t - s) / 2)
    constructor <;> linarith
  refine ⟨fun t => c * N ⌊(t - s) / 2⌋, fun t => small _ _ (hNb _ t (hfl t)).1,
    fun t => ⟨_, hN0 _, rfl⟩, fun t₀ => ?_⟩
  by_cases ht : ((⌊(t₀ - s) / 2⌋ : ℤ) : ℝ) = (t₀ - s) / 2
  · have h1 := hz ⌊(t₀ - s) / 2⌋
    rw [ht, show s + 2 * ((t₀ - s) / 2) = t₀ by ring] at h1
    refine ⟨1, one_pos, ?_, ?_⟩
    · have h2 : a =ᶠ[nhds t₀] fun _ => 0 := h1
      rw [h2.deriv_eq]; simp
    · filter_upwards [h1] with t h
      rw [h]; simp
  · refine ⟨c * N ⌊(t₀ - s) / 2⌋, mul_pos hc (Nat.cast_pos.2 (hN0 _)),
      small _ _ (hNb _ t₀ (hfl t₀)).2, ?_⟩
    have h1 : ∀ᶠ t in nhds t₀, ⌊(t - s) / 2⌋ = ⌊(t₀ - s) / 2⌋ := by
      have hcont : ContinuousAt (fun t => (t - s) / 2) t₀ := by fun_prop
      have h2 : ((⌊(t₀ - s) / 2⌋ : ℤ) : ℝ) < (t₀ - s) / 2 := lt_of_le_of_ne (Int.floor_le _) ht
      have h3 := Int.lt_floor_add_one ((t₀ - s) / 2)
      filter_upwards [hcont.eventually (lt_mem_nhds h2), hcont.eventually (gt_mem_nhds h3)] with t h4 h5
      exact Int.floor_eq_iff.2 ⟨h4.le, h5⟩
    filter_upwards [h1] with t h
    rw [h]
    exact ⟨rfl, Or.inr rfl⟩

/-- Bump functions with period 2, vanishing near s + 2 j. -/
noncomputable def bump (s t : ℝ) : ℝ := smoothTransition (3 / 4 - cos (π * (t - s)))

theorem bump_nonneg (s t : ℝ) : 0 ≤ bump s t := smoothTransition.nonneg _

theorem bump_smooth (s : ℝ) : ContDiff ℝ ∞ (bump s) := by
  unfold bump
  exact smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

theorem bump_zero (s : ℝ) (j : ℤ) : ∀ᶠ t in nhds (s + 2 * j), bump s t = 0 := by
  have hcont : ContinuousAt (fun t => cos (π * (t - s))) (s + 2 * j) := by fun_prop
  have h1 : cos (π * (s + 2 * j - s)) = 1 := by
    rw [show π * (s + 2 * j - s) = j * (2 * π) by ring]; exact cos_int_mul_two_pi j
  have h2 : (3 / 4 : ℝ) < cos (π * (s + 2 * j - s)) := by rw [h1]; norm_num
  filter_upwards [hcont.eventually (lt_mem_nhds h2)] with t ht
  exact smoothTransition.zero_of_nonpos (by linarith)

/-- The three shifts. -/
noncomputable def sh (i : Fin 3) : ℝ := 2 * (i : ℕ) / 3

theorem cos_add_lt (x : ℝ) : cos x + cos (x - 2 * π / 3) ≤ 1 := by
  have h1 := cos_add_cos x (x - 2 * π / 3)
  rw [show (x - (x - 2 * π / 3)) / 2 = π / 3 by ring, cos_pi_div_three] at h1
  rw [h1]
  have := cos_le_one ((x + (x - 2 * π / 3)) / 2)
  linarith

theorem bump_two (t : ℝ) (i j : Fin 3) (hij : i ≠ j) : 0 < bump (sh i) t ∨ 0 < bump (sh j) t := by
  by_contra h
  push Not at h
  have key : ∀ i, bump (sh i) t ≤ 0 → 3 / 4 ≤ cos (π * (t - sh i)) := by
    intro i hi
    by_contra hc
    exact absurd (smoothTransition.pos_of_pos (show 0 < 3 / 4 - cos (π * (t - sh i)) by linarith)) (not_lt.2 hi)
  have h1 := key i h.1
  have h2 := key j h.2
  have c01 := cos_add_lt (π * (t - sh 0))
  have c12 := cos_add_lt (π * (t - sh 1))
  have c20 := cos_add_lt (π * (t - sh 2))
  rw [show π * (t - sh 0) - 2 * π / 3 = π * (t - sh 1) by unfold sh; simp; ring] at c01
  rw [show π * (t - sh 1) - 2 * π / 3 = π * (t - sh 2) by unfold sh; simp; ring] at c12
  rw [show π * (t - sh 2) - 2 * π / 3 = π * (t - sh 0) - 2 * π by unfold sh; simp; ring, cos_sub_two_pi] at c20
  fin_cases i <;> fin_cases j <;> simp at hij h1 h2 <;> linarith

/-- The normalizing factor. -/
noncomputable def nrm (t : ℝ) : ℝ := bump (sh 0) t ^ 2 + bump (sh 1) t ^ 2 + bump (sh 2) t ^ 2

theorem nrm_pos (t : ℝ) : 0 < nrm t := by
  unfold nrm
  rcases bump_two t 0 1 (by decide) with h | h <;> positivity

/-- Three functions with sum of squares exp (2 t). -/
noncomputable def am (i : Fin 3) (t : ℝ) : ℝ := exp t * bump (sh i) t / sqrt (nrm t)

theorem am_smooth (i : Fin 3) : ContDiff ℝ ∞ (am i) := by
  have hn : ContDiff ℝ ∞ nrm := by
    unfold nrm
    exact (((bump_smooth _).pow 2).add ((bump_smooth _).pow 2)).add ((bump_smooth _).pow 2)
  unfold am
  exact (contDiff_exp.mul (bump_smooth _)).div (hn.sqrt fun t => (nrm_pos t).ne')
    fun t => (sqrt_pos.2 (nrm_pos t)).ne'

theorem am_sq (t : ℝ) : am 0 t ^ 2 + am 1 t ^ 2 + am 2 t ^ 2 = exp (2 * t) := by
  have h := nrm_pos t
  unfold am
  rw [div_pow, div_pow, div_pow, sq_sqrt h.le, mul_pow, mul_pow, mul_pow, ← add_div, ← add_div,
    ← mul_add, ← mul_add]
  change exp t ^ 2 * nrm t / nrm t = _
  rw [mul_div_cancel_right₀ _ h.ne', ← exp_nat_mul]
  norm_num

theorem am_zero (i : Fin 3) (j : ℤ) : ∀ᶠ t in nhds (sh i + 2 * j), am i t = 0 := by
  filter_upwards [bump_zero (sh i) j] with t ht
  unfold am; rw [ht]; simp

theorem am_two (t : ℝ) : ∃ i j : Fin 3, i < j ∧ am i t ≠ 0 ∧ am j t ≠ 0 := by
  have key : ∀ i, 0 < bump (sh i) t → am i t ≠ 0 := fun i hi =>
    (div_pos (mul_pos (exp_pos t) hi) (sqrt_pos.2 (nrm_pos t))).ne'
  have h01 := bump_two t 0 1 (by decide)
  have h02 := bump_two t 0 2 (by decide)
  have h12 := bump_two t 1 2 (by decide)
  by_cases h0 : 0 < bump (sh 0) t
  · rcases h12 with h | h
    · exact ⟨0, 1, by decide, key _ h0, key _ h⟩
    · exact ⟨0, 2, by decide, key _ h0, key _ h⟩
  · exact ⟨1, 2, by decide, key _ (h01.resolve_left h0), key _ (h02.resolve_left h0)⟩

/-- Frequencies of different blocks are incommensurable. -/
noncomputable def fr (i : Fin 3) : ℝ := sqrt (((i : ℕ) + 1 : ℕ) : ℝ)

theorem fr_pos (i : Fin 3) : 0 < fr i := sqrt_pos.2 (Nat.cast_pos.2 (Nat.succ_pos _))

theorem no_sq (k : ℕ) (hk : ¬ IsSquare k) (u v : ℤ) (hv : v ≠ 0) (h : (u : ℝ) ^ 2 = k * (v : ℝ) ^ 2) :
    False := by
  have h1 := irrational_sqrt_natCast_iff.2 hk
  have hv' : (v : ℝ) ≠ 0 := Int.cast_ne_zero.2 hv
  have h2 : sqrt (k : ℝ) = |(u : ℝ) / v| := by
    rw [← sqrt_sq_eq_abs, div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hv')]
  apply h1
  refine ⟨|(u : ℚ) / v|, ?_⟩
  rw [h2]; push_cast; rfl

theorem not_square (k : ℕ) (h : k = 2 ∨ k = 3 ∨ k = 6) : ¬ IsSquare k := by
  rintro ⟨r, hr⟩
  have h1 : r ≤ 2 := by
    by_contra h2
    have : 3 * 3 ≤ r * r := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases r <;> omega

theorem fr_irr (i j : Fin 3) (hij : i < j) (u v : ℤ) (hv : v ≠ 0) (h : fr i * u = fr j * v) : False := by
  have h1 : (((i : ℕ) + 1 : ℕ) : ℝ) * (u : ℝ) ^ 2 = (((j : ℕ) + 1 : ℕ) : ℝ) * (v : ℝ) ^ 2 := by
    have := congrArg (fun x => x ^ 2) h
    simp only [mul_pow] at this
    unfold fr at this
    rwa [sq_sqrt (Nat.cast_nonneg _), sq_sqrt (Nat.cast_nonneg _)] at this
  fin_cases i <;> fin_cases j <;> simp at hij h1
  · exact no_sq 2 (not_square _ (by norm_num)) u v hv (by push_cast; linarith)
  · exact no_sq 3 (not_square _ (by norm_num)) u v hv (by push_cast; linarith)
  · exact no_sq 6 (not_square _ (by norm_num)) (2 * u) v hv (by push_cast; nlinarith)

/-- Cosine and sine. -/
noncomputable def tr (b : Fin 2) (x : ℝ) : ℝ := if b = 0 then cos x else sin x
/-- Their derivatives. -/
noncomputable def tr' (b : Fin 2) (x : ℝ) : ℝ := if b = 0 then -sin x else cos x

theorem tr_deriv (b : Fin 2) (x : ℝ) : HasDerivAt (tr b) (tr' b x) x := by
  unfold tr tr'
  split_ifs
  · exact hasDerivAt_cos x
  · exact hasDerivAt_sin x

theorem tr_smooth (b : Fin 2) : ContDiff ℝ ∞ (tr b) := by
  unfold tr
  split_ifs
  · exact contDiff_cos
  · exact contDiff_sin

theorem tr_abs (b : Fin 2) (x : ℝ) : |tr b x| ≤ 1 := by
  unfold tr
  split_ifs
  · exact abs_cos_le_one x
  · exact abs_sin_le_one x

/-- One term of the map: an amplitude depending on t times a wave in the coordinate i. -/
theorem term_deriv (A : ℝ → ℝ) (A' c : ℝ) (b : Fin 2) (i : Fin 3) (p : Fin 3 → ℝ)
    (hA : HasDerivAt A A' (p 0)) (v : Fin 3 → ℝ) :
    DifferentiableAt ℝ (fun q : Fin 3 → ℝ => A (q 0) * tr b (c * q i)) p ∧
    fderiv ℝ (fun q : Fin 3 → ℝ => A (q 0) * tr b (c * q i)) p v =
      A' * tr b (c * p i) * v 0 + A (p 0) * c * tr' b (c * p i) * v i := by
  have h0 : HasFDerivAt (fun q : Fin 3 → ℝ => q 0) (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 0 p
  have hi : HasFDerivAt (fun q : Fin 3 → ℝ => q i) (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_apply i p
  have h1 := HasDerivAt.comp_hasFDerivAt (h₂ := A) (f := fun q : Fin 3 → ℝ => q 0) p hA h0
  have h2 := HasDerivAt.comp_hasFDerivAt (h₂ := tr b) (f := fun q : Fin 3 → ℝ => c * q i) p
    (tr_deriv b (c * p i)) (hi.const_mul c)
  have h3 := h1.mul h2
  refine ⟨h3.differentiableAt, ?_⟩
  change fderiv ℝ ((A ∘ fun q : Fin 3 → ℝ => q 0) * (tr b ∘ fun q : Fin 3 → ℝ => c * q i)) p v = _
  rw [h3.fderiv]
  simp
  ring

/-- The index set of the 14 coordinates. -/
abbrev Ix : Type := (Fin 3 × Fin 2 × Fin 2) ⊕ Fin 2

/-- The radius of the spiral. -/
noncomputable def rad (t : ℝ) : ℝ := 2 + arctan t / 2

theorem rad_pos (t : ℝ) : 1 < rad t := by
  unfold rad
  have := neg_pi_div_two_lt_arctan t
  have := pi_lt_four
  linarith

theorem rad_lt (t : ℝ) : rad t < 3 := by
  unfold rad
  have := arctan_lt_pi_div_two t
  have := pi_lt_four
  linarith

theorem rad_inj : Function.Injective rad := by
  intro s t h
  unfold rad at h
  exact arctan_injective (by linarith)

theorem rad_smooth : ContDiff ℝ ∞ rad := contDiff_const.add (contDiff_arctan.div_const 2)

theorem rad_deriv (t : ℝ) : HasDerivAt rad (1 / (1 + t ^ 2) / 2) t :=
  ((hasDerivAt_arctan t).div_const 2).const_add 2

theorem exists_map : ∃ F : (Fin 3 → ℝ) → EuclideanSpace ℝ Ix,
      ContDiff ℝ ∞ F ∧ Function.Injective F ∧ Bornology.IsBounded (Set.range F) ∧
        ∀ p v w : Fin 3 → ℝ, inner ℝ (fderiv ℝ F p v) (fderiv ℝ F p w) = met p v w := by
  choose h hsm hval hloc using fun i : Fin 3 => block (am i) (am_smooth i) (sh i) (fr i) (fr_pos i) (am_zero i)
  choose c hc0 hcd hcl using hloc
  let A : Fin 3 → ℝ → ℝ := fun i t => am i t / h i t
  have hAl : ∀ i t₀, A i =ᶠ[nhds t₀] fun t => am i t / c i t₀ := fun i t₀ => by
    filter_upwards [hcl i t₀] with t ht using ht.1
  have hAs : ∀ i, ContDiff ℝ ∞ (A i) := fun i => contDiff_iff_contDiffAt.2 fun t₀ =>
    ((am_smooth i).div_const (c i t₀)).contDiffAt.congr_of_eventuallyEq (hAl i t₀)
  have hAd : ∀ i t, deriv (A i) t = deriv (am i) t / c i t := fun i t => by
    rw [(hAl i t).deriv_eq, deriv_div_const]
  let ε : ℝ → ℝ := fun t => 1 - 2 * (deriv (A 0) t ^ 2 + deriv (A 1) t ^ 2 + deriv (A 2) t ^ 2) - deriv rad t ^ 2
  have hdA : ∀ i, ContDiff ℝ ∞ (deriv (A i)) := fun i => (contDiff_infty_iff_deriv.1 (hAs i)).2
  have hdr : ContDiff ℝ ∞ (deriv rad) := (contDiff_infty_iff_deriv.1 rad_smooth).2
  have hεs : ContDiff ℝ ∞ ε :=
    (contDiff_const.sub (contDiff_const.mul ((((hdA 0).pow 2).add ((hdA 1).pow 2)).add ((hdA 2).pow 2)))).sub
      (hdr.pow 2)
  have hεp : ∀ t, 0 < ε t := by
    intro t
    have h1 : ∀ i, deriv (A i) t ^ 2 ≤ 1 / 16 := by
      intro i
      rw [hAd, ← sq_abs]
      have := hcd i t
      nlinarith [abs_nonneg (deriv (am i) t / c i t)]
    have h2 : deriv rad t ^ 2 ≤ 1 / 4 := by
      rw [(rad_deriv t).deriv]
      have h3 : 1 / (1 + t ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg t]
      have h4 : 0 ≤ 1 / (1 + t ^ 2) := by positivity
      nlinarith
    have := h1 0; have := h1 1; have := h1 2
    change 0 < 1 - 2 * (deriv (A 0) t ^ 2 + deriv (A 1) t ^ 2 + deriv (A 2) t ^ 2) - deriv rad t ^ 2
    linarith
  let φ : ℝ → ℝ := fun t => sqrt (ε t) / rad t
  have hφ : ContDiff ℝ ∞ φ := (hεs.sqrt fun t => (hεp t).ne').div rad_smooth
    fun t => (lt_trans one_pos (rad_pos t)).ne'
  let θ : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, φ x
  have hθd : ∀ t, HasDerivAt θ (φ t) t := fun t => (hφ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hθs : ContDiff ℝ ∞ θ := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hθd t).differentiableAt, ?_⟩
    rw [show deriv θ = φ from funext fun t => (hθd t).deriv]
    exact hφ
  let f : Ix → (Fin 3 → ℝ) → ℝ := fun k q => match k with
    | Sum.inl (i, j, b) => A i (q 0) * tr b (h i (q 0) * q j.succ)
    | Sum.inr b => rad (q 0) * tr b (θ (q 0))
  have hfl : ∀ i j b p, f (Sum.inl (i, j, b)) =ᶠ[nhds p]
      fun q => am i (q 0) / c i (p 0) * tr b (c i (p 0) * q j.succ) := by
    intro i j b p
    have hcont : ContinuousAt (fun q : Fin 3 → ℝ => q 0) p := (continuous_apply 0).continuousAt
    filter_upwards [hcont.eventually (hcl i (p 0))] with q hq
    change am i (q 0) / h i (q 0) * tr b (h i (q 0) * q j.succ) = _
    rcases hq.2 with h0 | h0
    · rw [h0]; simp
    · rw [h0]
  have hc1 : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : Fin 3 → ℝ => q i) := fun i => contDiff_apply ℝ ℝ i
  have hfs : ∀ k, ContDiff ℝ ∞ (f k) := by
    rintro (⟨i, j, b⟩ | b)
    · refine contDiff_iff_contDiffAt.2 fun p => ContDiffAt.congr_of_eventuallyEq ?_ (hfl i j b p)
      exact ((((am_smooth i).comp (hc1 0)).div_const _).mul
        ((tr_smooth b).comp (contDiff_const.mul (hc1 j.succ)))).contDiffAt
    · exact (rad_smooth.comp (hc1 0)).mul ((tr_smooth b).comp (hθs.comp (hc1 0)))
  have hf1 : ∀ i j b p v, fderiv ℝ (f (Sum.inl (i, j, b))) p v =
      deriv (A i) (p 0) * tr b (c i (p 0) * p j.succ) * v 0 +
        am i (p 0) * tr' b (c i (p 0) * p j.succ) * v j.succ := by
    intro i j b p v
    rw [(hfl i j b p).fderiv_eq]
    have h1 : HasDerivAt (fun t => am i t / c i (p 0)) (deriv (A i) (p 0)) (p 0) := by
      rw [hAd]
      exact (((am_smooth i).differentiable (by simp)) (p 0)).hasDerivAt.div_const _
    rw [(term_deriv _ _ (c i (p 0)) b j.succ p h1 v).2, div_mul_cancel₀ _ (hc0 i (p 0)).ne']
  have hf2 : ∀ b p v, fderiv ℝ (f (Sum.inr b)) p v =
      (deriv rad (p 0) * tr b (θ (p 0)) + sqrt (ε (p 0)) * tr' b (θ (p 0))) * v 0 := by
    intro b p v
    have h0 : HasFDerivAt (fun q : Fin 3 → ℝ => q 0) (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) p :=
      hasFDerivAt_apply 0 p
    have h1 : HasDerivAt (fun t => rad t * tr b (θ t))
        (deriv rad (p 0) * tr b (θ (p 0)) + rad (p 0) * (tr' b (θ (p 0)) * φ (p 0))) (p 0) := by
      have h2 := (rad_deriv (p 0)).mul ((tr_deriv b (θ (p 0))).comp (p 0) (hθd (p 0)))
      rw [(rad_deriv (p 0)).deriv]
      exact h2
    have h3 := HasDerivAt.comp_hasFDerivAt (h₂ := fun t => rad t * tr b (θ t))
      (f := fun q : Fin 3 → ℝ => q 0) p h1 h0
    change fderiv ℝ ((fun t => rad t * tr b (θ t)) ∘ fun q : Fin 3 → ℝ => q 0) p v = _
    rw [h3.fderiv]
    have hr : rad (p 0) ≠ 0 := (lt_trans one_pos (rad_pos _)).ne'
    change (_ + rad (p 0) * (tr' b (θ (p 0)) * (sqrt (ε (p 0)) / rad (p 0)))) * v 0 = _
    field_simp
  let F : (Fin 3 → ℝ) → EuclideanSpace ℝ Ix := fun q => WithLp.toLp 2 fun k => f k q
  have hFs : ContDiff ℝ ∞ F := contDiff_euclidean.2 hfs
  have hFd : ∀ p v k, fderiv ℝ F p v k = fderiv ℝ (f k) p v := by
    intro p v k
    have h1 := (hasFDerivWithinAt_euclidean.1
      ((hFs.differentiable (by simp)) p).hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
    have h2 : fderiv ℝ (f k) p = _ := h1.fderiv
    rw [h2]; rfl
  have hfb : ∀ k q, |f k q| ≤ 3 := by
    rintro (⟨i, j, b⟩ | b) q
    · change |am i (q 0) / h i (q 0) * tr b _| ≤ 3
      rw [abs_mul]
      have h1 := hsm i (q 0)
      have h2 := tr_abs b (h i (q 0) * q j.succ)
      nlinarith [abs_nonneg (am i (q 0) / h i (q 0)), abs_nonneg (tr b (h i (q 0) * q j.succ))]
    · change |rad (q 0) * tr b _| ≤ 3
      rw [abs_mul, abs_of_pos (lt_trans one_pos (rad_pos _))]
      have h1 := rad_lt (q 0)
      have h2 := tr_abs b (θ (q 0))
      nlinarith [rad_pos (q 0), abs_nonneg (tr b (θ (q 0)))]
  refine ⟨F, hFs, ?_, ?_, ?_⟩
  · intro p q hpq
    have hk : ∀ k, f k p = f k q := fun k => congrArg (fun x : EuclideanSpace ℝ Ix => x k) hpq
    have hsq : ∀ x, cos x ^ 2 + sin x ^ 2 = 1 := cos_sq_add_sin_sq
    have ht : p 0 = q 0 := by
      have e0 : rad (p 0) * cos (θ (p 0)) = rad (q 0) * cos (θ (q 0)) := hk (Sum.inr 0)
      have e1 : rad (p 0) * sin (θ (p 0)) = rad (q 0) * sin (θ (q 0)) := hk (Sum.inr 1)
      have h1 : rad (p 0) ^ 2 = rad (q 0) ^ 2 := by
        calc rad (p 0) ^ 2 = (rad (p 0) * cos (θ (p 0))) ^ 2 + (rad (p 0) * sin (θ (p 0))) ^ 2 := by
              rw [mul_pow, mul_pow, ← mul_add, hsq, mul_one]
          _ = _ := by rw [e0, e1, mul_pow, mul_pow, ← mul_add, hsq, mul_one]
      exact rad_inj ((sq_eq_sq₀ (lt_trans one_pos (rad_pos _)).le (lt_trans one_pos (rad_pos _)).le).1 h1)
    have hwave : ∀ i, am i (p 0) ≠ 0 → ∀ j : Fin 2, ∃ m : ℤ, m * (2 * π) = h i (p 0) * (p j.succ - q j.succ) := by
      intro i hi j
      obtain ⟨N, hN0, hN⟩ := hval i (p 0)
      have hh : h i (p 0) ≠ 0 := by
        rw [hN]; exact mul_ne_zero (fr_pos i).ne' (Nat.cast_ne_zero.2 hN0.ne')
      have hA0 : am i (p 0) / h i (p 0) ≠ 0 := div_ne_zero hi hh
      have e0 : am i (p 0) / h i (p 0) * cos (h i (p 0) * p j.succ) =
          am i (q 0) / h i (q 0) * cos (h i (q 0) * q j.succ) := hk (Sum.inl (i, j, 0))
      have e1 : am i (p 0) / h i (p 0) * sin (h i (p 0) * p j.succ) =
          am i (q 0) / h i (q 0) * sin (h i (q 0) * q j.succ) := hk (Sum.inl (i, j, 1))
      rw [← ht] at e0 e1
      have e0' := mul_left_cancel₀ hA0 e0
      have e1' := mul_left_cancel₀ hA0 e1
      apply (cos_eq_one_iff _).1
      rw [mul_sub, cos_sub, e0', e1', ← sq, ← sq]; exact hsq _
    have hj : ∀ j : Fin 2, p j.succ = q j.succ := by
      intro j
      by_contra hne
      obtain ⟨i, i', hii, h1, h2⟩ := am_two (p 0)
      obtain ⟨m, hm⟩ := hwave i h1 j
      obtain ⟨m', hm'⟩ := hwave i' h2 j
      obtain ⟨N, hN0, hN⟩ := hval i (p 0)
      obtain ⟨N', hN0', hN'⟩ := hval i' (p 0)
      rw [hN] at hm
      rw [hN'] at hm'
      have hd : p j.succ - q j.succ ≠ 0 := sub_ne_zero.2 hne
      have hNr : (N' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN0'.ne'
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [Int.cast_zero, zero_mul] at hm
        exact mul_ne_zero (mul_ne_zero (fr_pos i).ne' (Nat.cast_ne_zero.2 hN0.ne')) hd hm.symm
      refine fr_irr i i' hii (N * m') (N' * m) (mul_ne_zero (by exact_mod_cast hN0'.ne') hm0) ?_
      have h3 : (fr i * (N * m') - fr i' * (N' * m)) * (2 * π) = 0 := by
        linear_combination fr i * N * hm' - fr i' * N' * hm
      have h4 := (mul_eq_zero.1 h3).resolve_right (by positivity)
      push_cast
      linarith
    ext l
    refine Fin.cases ht hj l
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨sqrt (∑ _k : Ix, (3 : ℝ) ^ 2), ?_⟩
    rintro _ ⟨q, rfl⟩
    rw [EuclideanSpace.norm_eq]
    refine sqrt_le_sqrt (Finset.sum_le_sum fun k _ => ?_)
    have := hfb k q
    change |f k q| ^ 2 ≤ _
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  · intro p v w
    rw [PiLp.inner_apply]
    simp only [hFd]
    have hin : ∀ x y : ℝ, inner ℝ x y = x * y := fun x y => by simp [mul_comm]
    simp only [hin]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, hf1, hf2]
    have s1 : ∀ (P Q x a b a' b' : ℝ), ∑ b0 : Fin 2, (P * tr b0 x * a + Q * tr' b0 x * b) *
        (P * tr b0 x * a' + Q * tr' b0 x * b') = P ^ 2 * (a * a') + Q ^ 2 * (b * b') := by
      intro P Q x a b a' b'
      rw [Fin.sum_univ_two]
      have h1 : tr 0 x = cos x := rfl
      have h2 : tr 1 x = sin x := rfl
      have h3 : tr' 0 x = -sin x := rfl
      have h4 : tr' 1 x = cos x := rfl
      rw [h1, h2, h3, h4]
      linear_combination (P ^ 2 * (a * a') + Q ^ 2 * (b * b')) * cos_sq_add_sin_sq x
    have s2 : ∀ (P Q x a a' : ℝ), ∑ b0 : Fin 2, ((P * tr b0 x + Q * tr' b0 x) * a) *
        ((P * tr b0 x + Q * tr' b0 x) * a') = (P ^ 2 + Q ^ 2) * (a * a') := by
      intro P Q x a a'
      rw [Fin.sum_univ_two]
      have h1 : tr 0 x = cos x := rfl
      have h2 : tr 1 x = sin x := rfl
      have h3 : tr' 0 x = -sin x := rfl
      have h4 : tr' 1 x = cos x := rfl
      rw [h1, h2, h3, h4]
      linear_combination ((P ^ 2 + Q ^ 2) * (a * a')) * cos_sq_add_sin_sq x
    simp only [s1, s2]
    rw [sq_sqrt (hεp _).le, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two]
    unfold met
    rw [← am_sq]
    change _ + _ * (v 0 * w 0) = _
    have hε : ε (p 0) = 1 - 2 * (deriv (A 0) (p 0) ^ 2 + deriv (A 1) (p 0) ^ 2 + deriv (A 2) (p 0) ^ 2) -
      deriv rad (p 0) ^ 2 := rfl
    rw [hε]
    have g1 : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    have g2 : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    rw [g1, g2]
    ring

theorem upper : ∃ F : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 14),
      ContDiff ℝ ∞ F ∧ Function.Injective F ∧ Bornology.IsBounded (Set.range F) ∧
        IsometricOn Set.univ F := by
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_map
  have hcard : Fintype.card Ix = 14 := by simp
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq hcard)
  refine ⟨fun q => L (F q), L.contDiff.comp h1, L.injective.comp h2, ?_, ?_⟩
  · rw [show (Set.range fun q => L (F q)) = L '' Set.range F from Set.range_comp L F]
    exact L.lipschitz.isBounded_image h3
  · intro p _ v w
    have h5 : fderiv ℝ (fun q => L (F q)) p =
        (L.toContinuousLinearEquiv : EuclideanSpace ℝ Ix →L[ℝ] EuclideanSpace ℝ (Fin 14)).comp (fderiv ℝ F p) :=
      L.toContinuousLinearEquiv.comp_fderiv
    rw [h5]
    change inner ℝ (L _) (L _) = _
    rw [L.inner_map_map]
    exact h4 p v w
end upper

end OMA.P_mo_438028

theorem OMA.solution : type_of% @OMA.S_mo_438028.main :=
  ⟨OMA.P_mo_438028.lower, OMA.P_mo_438028.upper⟩
