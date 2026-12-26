import OMAStatements.S_mo_359847

open OMA.S_mo_359847

open Matrix

namespace OMA.P359847

variable {n : ℕ}


/-- The square of the Frobenius norm. -/
noncomputable def sq (M : Matrix (Fin n) (Fin n) ℂ) : ℝ := ∑ a, ∑ b, ‖M a b‖ ^ 2

noncomputable def sqv (v : Fin n → ℂ) : ℝ := ∑ a, ‖v a‖ ^ 2

lemma tr_sq (M : (Matrix (Fin n) (Fin n) ℂ)) : trace (M * Mᴴ) = (sq M : ℂ) := by
  unfold sq
  push_cast
  simp only [trace, diag, mul_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  exact Complex.mul_conj' _

lemma tr_sqv (v : Fin n → ℂ) : trace (vecMulVec v (star v)) = (sqv v : ℂ) := by
  unfold sqv
  push_cast
  rw [trace_vecMulVec, dotProduct]
  exact Finset.sum_congr rfl fun a _ => Complex.mul_conj' _

lemma sq_nonneg' (M : (Matrix (Fin n) (Fin n) ℂ)) : 0 ≤ sq M := by unfold sq; positivity

lemma sqv_nonneg (v : Fin n → ℂ) : 0 ≤ sqv v := by unfold sqv; positivity

lemma sq_zero {M : (Matrix (Fin n) (Fin n) ℂ)} (h : sq M = 0) : M = 0 := by
  unfold sq at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)] at h
  ext a b
  have h1 := h a (Finset.mem_univ a)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)] at h1
  simpa using h1 b (Finset.mem_univ b)

lemma sqv_zero {v : Fin n → ℂ} (h : sqv v = 0) : v = 0 := by
  unfold sqv at h
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => by positivity)] at h
  ext a
  simpa using h a (Finset.mem_univ a)

lemma ext_mulVec {A B : (Matrix (Fin n) (Fin n) ℂ)} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun x => h x)

/-- The orthogonal projection to the complement of `W`. -/
lemma exists_proj (W : Submodule ℂ (Fin n → ℂ)) :
    ∃ P : (Matrix (Fin n) (Fin n) ℂ), Pᴴ = P ∧ P * P = P ∧ ∀ x, P *ᵥ x = 0 ↔ x ∈ W := by
  let e := WithLp.linearEquiv 2 ℂ (Fin n → ℂ)
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := W.comap e.toLinearMap
  let T := toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  have hs := isStarProjection_starProjection (U := Uᗮ)
  refine ⟨T.symm Uᗮ.starProjection, ?_, ?_, fun x => ?_⟩
  · exact (T.symm.map_star' _).symm.trans (congrArg _ hs.isSelfAdjoint)
  · exact (T.symm.map_mul' _ _).symm.trans (congrArg _ hs.isIdempotentElem)
  · have h1 : WithLp.toLp 2 (T.symm Uᗮ.starProjection *ᵥ x) =
        Uᗮ.starProjection (WithLp.toLp 2 x) := by
      have h2 : T (T.symm Uᗮ.starProjection) (WithLp.toLp 2 x) =
        Uᗮ.starProjection (WithLp.toLp 2 x) := by rw [StarAlgEquiv.apply_symm_apply]
      rw [← h2]; rfl
    have h3 : T.symm Uᗮ.starProjection *ᵥ x = 0 ↔ Uᗮ.starProjection (WithLp.toLp 2 x) = 0 := by
      rw [← h1]
      constructor
      · intro h; rw [h]; rfl
      · intro h; exact congrArg WithLp.ofLp h
    rw [h3, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact Iff.rfl

/-- Stability: the vector generates everything. -/
lemma cyclic {κ : Type} [Fintype κ] {ζ : ℝ} (hζ : 0 < ζ) (B : κ → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ)
    (h : ∑ k, brk (B k) (B k)ᴴ + vecMulVec v (star v) = (ζ : ℂ) • 1)
    (W : Submodule ℂ (Fin n → ℂ)) (hv : v ∈ W) (hW : ∀ k, ∀ x ∈ W, B k *ᵥ x ∈ W) : W = ⊤ := by
  obtain ⟨P, hPs, hPP, hP⟩ := exists_proj W
  have hPB : ∀ k, P * B k * P = P * B k := by
    intro k
    refine ext_mulVec fun x => ?_
    have h1 : x - P *ᵥ x ∈ W := by
      rw [← hP, mulVec_sub, mulVec_mulVec, hPP, sub_self]
    have h2 := (hP _).2 (hW k _ h1)
    rw [mulVec_sub, mulVec_sub, sub_eq_zero, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec] at h2
    rw [h2]
  have hterm : ∀ k, trace (P * brk (B k) (B k)ᴴ) = -(sq ((1 - P) * B k * P) : ℂ) := by
    intro k
    rw [← tr_sq]
    have e1 : ((1 - P) * B k * P)ᴴ = P * (B k)ᴴ * (1 - P) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hPs, mul_assoc]
    have e2 : (1 - P) * B k * P * (P * (B k)ᴴ * (1 - P)) =
        (1 - P) * (B k * P * (B k)ᴴ * (1 - P)) := by
      have : (1 - P) * B k * P * (P * (B k)ᴴ * (1 - P)) =
        (1 - P) * (B k * (P * P) * (B k)ᴴ * (1 - P)) := by simp only [mul_assoc]
      rw [this, hPP]
    have e3 : (1 - P) * (1 - P) = 1 - P := by
      rw [mul_sub, sub_mul, sub_mul, hPP]; simp
    rw [e1, e2, trace_mul_comm (1 - P), mul_assoc (B k * P * (B k)ᴴ) (1 - P) (1 - P), e3, mul_sub, mul_one, trace_sub]
    have e4 : trace (B k * P * (B k)ᴴ * P) = trace (P * B k * (B k)ᴴ) := by
      rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, hPB]
    have e5 : trace (B k * P * (B k)ᴴ) = trace (P * ((B k)ᴴ * B k)) := by
      rw [mul_assoc, trace_mul_comm, mul_assoc]
    rw [e4, e5]
    unfold brk
    rw [mul_sub, trace_sub, mul_assoc]
    ring
  have h1 := congrArg (fun M => trace (P * M)) h
  simp only [mul_add, trace_add, Finset.mul_sum, trace_sum, hterm, mul_vecMulVec, (hP v).2 hv,
    zero_vecMulVec, trace_zero, add_zero, mul_smul_comm, mul_one, trace_smul] at h1
  have h2 : trace P = (sq P : ℂ) := by rw [← tr_sq, hPs, hPP]
  rw [h2, Finset.sum_neg_distrib, smul_eq_mul] at h1
  have h3 : -∑ k, sq ((1 - P) * B k * P) = ζ * sq P := by exact_mod_cast h1
  have h4 : 0 ≤ ∑ k, sq ((1 - P) * B k * P) := Finset.sum_nonneg fun k _ => sq_nonneg' _
  have h5 : sq P = 0 := by
    have := sq_nonneg' P
    nlinarith [mul_nonneg hζ.le this]
  have h6 := sq_zero h5
  rw [eq_top_iff]
  intro x _
  rw [← hP, h6, zero_mulVec]

lemma herm_moment (v : Fin n → ℂ) : (vecMulVec v (star v))ᴴ = vecMulVec v (star v) := by
  rw [conjTranspose_vecMulVec, star_star]

lemma mulVec_moment (g : (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) :
    vecMulVec (g *ᵥ v) (star (g *ᵥ v)) = g * vecMulVec v (star v) * gᴴ := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

lemma tr_comm (A B : (Matrix (Fin n) (Fin n) ℂ)) : trace (brk A B) = 0 := by
  unfold brk; rw [trace_sub, trace_mul_comm, sub_self]

/-- An isomorphism between two solutions is unitary. -/
lemma unitary_of_iso {ζ : ℝ} (hζ : 0 < ζ) {B B' : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)} {v v' : Fin n → ℂ}
    (h : ∑ k, brk (B k) (B k)ᴴ + vecMulVec v (star v) = (ζ : ℂ) • 1)
    (h' : ∑ k, brk (B' k) (B' k)ᴴ + vecMulVec v' (star v') = (ζ : ℂ) • 1)
    {g gi : (Matrix (Fin n) (Fin n) ℂ)} (hg : g * gi = 1) (hg' : gi * g = 1) (hB : ∀ k, B' k * g = g * B k)
    (hv : v' = g *ᵥ v) : gᴴ * g = 1 := by
  obtain ⟨H, hH⟩ : ∃ H, H = gᴴ * g := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = vecMulVec v (star v) := ⟨_, rfl⟩
  rw [← hH]
  rw [← hV] at h
  have hHs : Hᴴ = H := by rw [hH, conjTranspose_mul, conjTranspose_conjTranspose]
  have hVs : Vᴴ = V := by rw [hV]; exact herm_moment v
  have hB' : ∀ k, B' k = g * B k * gi := by
    intro k; rw [← hB, mul_assoc, hg, mul_one]
  have hBs : ∀ k, gᴴ * (B' k)ᴴ = (B k)ᴴ * gᴴ := by
    intro k; rw [← conjTranspose_mul, hB, conjTranspose_mul]
  have hHgi : H * gi = gᴴ := by rw [hH, mul_assoc, hg, mul_one]
  have hgiH : giᴴ * H = g := by
    rw [hH, ← mul_assoc, ← conjTranspose_mul, hg, conjTranspose_one, one_mul]
  have hKH : gi * giᴴ * H = 1 := by rw [mul_assoc, hgiH, hg']
  have hHK : H * (gi * giᴴ) = 1 := by
    rw [← mul_assoc, hHgi, ← conjTranspose_mul, hg', conjTranspose_one]
  obtain ⟨K, hK⟩ : ∃ K, K = gi * giᴴ := ⟨_, rfl⟩
  rw [← hK] at hKH hHK
  -- the defect of `B`
  have hsq : ∀ k, (sq ((H * B k - B k * H) * gi) : ℂ) =
      trace (H * B k * K * (B k)ᴴ * H) - 2 * trace (H * B k * (B k)ᴴ) +
        trace (H * (B k)ᴴ * B k) := by
    intro k
    rw [← tr_sq]
    have e1 : ((H * B k - B k * H) * gi)ᴴ = giᴴ * ((B k)ᴴ * H - H * (B k)ᴴ) := by
      rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hHs]
    have e2 : (H * B k - B k * H) * gi * (giᴴ * ((B k)ᴴ * H - H * (B k)ᴴ)) =
        H * B k * K * (B k)ᴴ * H - H * B k * (K * H) * (B k)ᴴ -
          B k * (H * K) * (B k)ᴴ * H + B k * (H * K) * H * (B k)ᴴ := by
      rw [hK]; noncomm_ring
    rw [e1, e2, hHK, hKH, mul_one, mul_one, trace_add, trace_sub, trace_sub]
    have e3 : trace (B k * (B k)ᴴ * H) = trace (H * B k * (B k)ᴴ) := by
      rw [trace_mul_comm (B k * (B k)ᴴ) H, ← mul_assoc]
    have e4 : trace (B k * H * (B k)ᴴ) = trace (H * (B k)ᴴ * B k) := by
      rw [mul_assoc, trace_mul_comm (B k)]
    rw [e3, e4]
    ring
  -- the second moment equation in the coordinates of the first
  have E1 : ∑ k, (trace (H * B k * K * (B k)ᴴ * H) - trace (H * B k * (B k)ᴴ)) +
      trace (H * V * H) = ζ * trace H := by
    have e0 := congrArg (fun M => trace (gᴴ * M * g)) h'
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, trace_add, trace_sum] at e0
    have e1 : ∀ k, trace (gᴴ * brk (B' k) (B' k)ᴴ * g) =
        trace (H * B k * K * (B k)ᴴ * H) - trace (H * B k * (B k)ᴴ) := by
      intro k
      have a1 : gᴴ * (B' k * (B' k)ᴴ) * g = H * B k * K * (B k)ᴴ * H := by
        rw [hB', conjTranspose_mul, conjTranspose_mul, hH, hK]
        simp only [mul_assoc]
      have a2 : gᴴ * ((B' k)ᴴ * B' k) * g = (B k)ᴴ * H * B k := by
        calc gᴴ * ((B' k)ᴴ * B' k) * g = (gᴴ * (B' k)ᴴ) * (B' k * g) := by simp only [mul_assoc]
          _ = _ := by rw [hBs, hB, hH]; simp only [mul_assoc]
      unfold brk
      rw [mul_sub, sub_mul, trace_sub, a1, a2]
      congr 1
      rw [mul_assoc, trace_mul_comm]
    have e2 : gᴴ * vecMulVec v' (star v') * g = H * V * H := by
      rw [hv, mulVec_moment, hH]
      simp only [mul_assoc, hV]
    simp only [e1, e2] at e0
    rw [e0, mul_smul_comm, mul_one, smul_mul_assoc, trace_smul, smul_eq_mul, ← hH]
  have E2 : ∑ k, (trace (H * B k * (B k)ᴴ) - trace (H * (B k)ᴴ * B k)) + trace (H * V) =
      ζ * trace H := by
    have e0 := congrArg (fun M => trace (H * M)) h
    simp only [mul_add, Finset.mul_sum, trace_add, trace_sum, brk, mul_sub, trace_sub,
      ← mul_assoc] at e0
    rw [e0, mul_smul_comm, mul_one, trace_smul, smul_eq_mul]
  have E3 : trace V = ζ * n := by
    have e0 := congrArg trace h
    simp only [trace_add, trace_sum, tr_comm, Finset.sum_const_zero, zero_add] at e0
    rw [e0, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  have E4 : trace (H * V) = ζ * n := by
    have e0 := congrArg trace h'
    simp only [trace_add, trace_sum, tr_comm, Finset.sum_const_zero, zero_add] at e0
    rw [hv, mulVec_moment, mul_assoc, trace_mul_comm, mul_assoc, trace_mul_comm, ← hH, ← hV] at e0
    rw [e0, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  have E5 : (sqv ((H - 1) *ᵥ v) : ℂ) = trace (H * V * H) - 2 * trace (H * V) + trace V := by
    rw [← tr_sqv, mulVec_moment, conjTranspose_sub, conjTranspose_one, hHs, ← hV]
    have : (H - 1) * V * (H - 1) = H * V * H - H * V - V * H + V := by noncomm_ring
    rw [this, trace_add, trace_sub, trace_sub, trace_mul_comm V H]
    ring
  have hsum : ((∑ k, sq ((H * B k - B k * H) * gi) + sqv ((H - 1) *ᵥ v) : ℝ) : ℂ) = 0 := by
    push_cast
    simp only [hsq, E5]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at E1 E2 ⊢
    linear_combination E1 - E2 + E3 - E4
  have hsum' : ∑ k, sq ((H * B k - B k * H) * gi) + sqv ((H - 1) *ᵥ v) = 0 := by
    exact_mod_cast hsum
  have hn1 : 0 ≤ ∑ k, sq ((H * B k - B k * H) * gi) := Finset.sum_nonneg fun k _ => sq_nonneg' _
  have hn2 := sqv_nonneg ((H - 1) *ᵥ v)
  have hv0 : (H - 1) *ᵥ v = 0 := sqv_zero (by linarith)
  have hB0 : ∀ k, H * B k = B k * H := by
    intro k
    have h1 : ∑ k, sq ((H * B k - B k * H) * gi) = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg' _)] at h1
    have h2 := congrArg (fun M => M * g) (sq_zero (h1 k (Finset.mem_univ k)))
    simp only [mul_assoc, hg', mul_one, zero_mul] at h2
    exact sub_eq_zero.1 h2
  have htop := cyclic hζ B v (by rw [← hV]; exact h) (LinearMap.ker (Matrix.toLin' (H - 1))) hv0 (by
    intro k x hx
    rw [LinearMap.mem_ker, toLin'_apply] at hx ⊢
    have : (H - 1) * B k = B k * (H - 1) := by rw [sub_mul, mul_sub, hB0]; simp
    rw [mulVec_mulVec, this, ← mulVec_mulVec, hx, mulVec_zero])
  rw [LinearMap.ker_eq_top] at htop
  exact sub_eq_zero.1 (Matrix.toLin'.injective (by rw [htop, map_zero]))

lemma jac (A B C ψ : (Matrix (Fin n) (Fin n) ℂ)) : trace (brk A B * brk ψ C) =
    trace (ψ * C * A * B) - trace (ψ * C * B * A) - trace (ψ * A * B * C) +
      trace (ψ * B * A * C) := by
  have e : brk A B * brk ψ C = A * B * (ψ * C) - B * A * (ψ * C) - A * B * C * ψ +
      B * A * C * ψ := by unfold brk; noncomm_ring
  rw [e, trace_add, trace_sub, trace_sub, trace_mul_comm (A * B) (ψ * C),
    trace_mul_comm (B * A) (ψ * C), trace_mul_comm (A * B * C) ψ, trace_mul_comm (B * A * C) ψ]
  simp only [mul_assoc]

lemma perturbed_iff {ζ : ℝ} (hζ : 0 < ζ) (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (φ : (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) :
    IsPerturbed ζ B φ v ↔ IsInstanton ζ B v ∧ φ = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hc : ∀ i : Fin 3, (sq (brk (B i) (B (i + 1))) : ℂ) =
        -trace (brk (B i) (B (i + 1)) * brk φᴴ (B (i + 2))) := by
      intro i
      rw [← tr_sq, ← trace_neg, ← mul_neg]
      congr 2
      rw [eq_neg_of_add_eq_zero_left (h1 i)]
      unfold brk
      simp only [conjTranspose_neg, conjTranspose_sub, conjTranspose_mul,
        conjTranspose_conjTranspose]
    have hs : ((sq (brk (B 0) (B 1)) + sq (brk (B 1) (B 2)) + sq (brk (B 2) (B 0)) : ℝ) : ℂ) =
        0 := by
      have c0 := hc 0
      have c1 := hc 1
      have c2 := hc 2
      rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at c0
      rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at c1
      rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at c2
      push_cast
      rw [c0, c1, c2, jac, jac, jac]
      ring
    have hs' : sq (brk (B 0) (B 1)) + sq (brk (B 1) (B 2)) + sq (brk (B 2) (B 0)) = 0 := by
      exact_mod_cast hs
    have p0 := sq_nonneg' (brk (B 0) (B 1))
    have p1 := sq_nonneg' (brk (B 1) (B 2))
    have p2 := sq_nonneg' (brk (B 2) (B 0))
    have z : ∀ i : Fin 3, brk (B i) (B (i + 1)) = 0 := by
      intro i
      have q0 : brk (B 0) (B 1) = 0 := sq_zero (by linarith)
      have q1 : brk (B 1) (B 2) = 0 := sq_zero (by linarith)
      have q2 : brk (B 2) (B 0) = 0 := sq_zero (by linarith)
      fin_cases i
      · exact q0
      · exact q1
      · exact q2
    have hφ : ∀ i, φᴴ * B i = B i * φᴴ := by
      intro i
      have h4 := h1 (i + 1)
      rw [z, zero_add, show i + 1 + 2 = i by rw [add_assoc]; simp] at h4
      have h5 := congrArg conjTranspose h4
      unfold brk at h5
      simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_zero] at h5
      exact sub_eq_zero.1 h5
    have hm : ∑ k : Option (Fin 3), brk (k.elim φᴴ B) (k.elim φᴴ B)ᴴ + vecMulVec v (star v) =
        (ζ : ℂ) • 1 := by
      rw [Fintype.sum_option, ← h2]
      simp only [Option.elim, conjTranspose_conjTranspose]
      abel
    have htop := cyclic hζ (fun k : Option (Fin 3) => k.elim φᴴ B) v hm
      (LinearMap.ker (Matrix.toLin' φᴴ)) h3 (by
        rintro (_ | i) x hx
        · rw [LinearMap.mem_ker, toLin'_apply] at hx ⊢
          show φᴴ *ᵥ (φᴴ *ᵥ x) = 0
          rw [hx, mulVec_zero]
        · rw [LinearMap.mem_ker, toLin'_apply] at hx ⊢
          show φᴴ *ᵥ (B i *ᵥ x) = 0
          rw [mulVec_mulVec, hφ, ← mulVec_mulVec, hx, mulVec_zero])
    rw [LinearMap.ker_eq_top] at htop
    have h6 : φᴴ = 0 := Matrix.toLin'.injective (by rw [htop, map_zero])
    have h7 : φ = 0 := by rw [← conjTranspose_conjTranspose φ, h6, conjTranspose_zero]
    refine ⟨⟨?_, ?_⟩, h7⟩
    · have hsymm : ∀ A C : (Matrix (Fin n) (Fin n) ℂ), brk A C = 0 → brk C A = 0 := by
        intro A C h
        unfold brk at *
        rw [← neg_sub, h, neg_zero]
      have hself : ∀ A : (Matrix (Fin n) (Fin n) ℂ), brk A A = 0 := fun A => sub_self _
      have z0 : brk (B 0) (B 1) = 0 := z 0
      have z1 : brk (B 1) (B 2) = 0 := z 1
      have z2 : brk (B 2) (B 0) = 0 := z 2
      intro i j
      fin_cases i <;> fin_cases j
      · exact hself _
      · exact z0
      · exact hsymm _ _ z2
      · exact hsymm _ _ z0
      · exact hself _
      · exact z1
      · exact z2
      · exact hsymm _ _ z1
      · exact hself _
    · rw [← h2, h7]
      simp [brk]
  · rintro ⟨⟨h1, h2⟩, rfl⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [h1]; simp [brk]
    · rw [← h2]; simp [brk]
    · simp

lemma exists_ev (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) (h : ∀ i j, brk (B i) (B j) = 0) :
    ∃ π : Fun3 →ₗ[ℂ] (Fin n → ℂ), π 1 = v ∧
      ∀ i p, π (MvPolynomial.X i * p) = B i *ᵥ π p := by
  have hc : ∀ i j, Commute (B i) (B j) := fun i j => sub_eq_zero.1 (h i j)
  let m : (Fin 3 →₀ ℕ) → (Matrix (Fin n) (Fin n) ℂ) := fun s => B 0 ^ s 0 * B 1 ^ s 1 * B 2 ^ s 2
  let π : Fun3 →ₗ[ℂ] (Fin n → ℂ) :=
    (MvPolynomial.basisMonomials (Fin 3) ℂ).constr ℂ fun s => m s *ᵥ v
  have hπ : ∀ s, π (MvPolynomial.monomial s 1) = m s *ᵥ v := by
    intro s
    have := (MvPolynomial.basisMonomials (Fin 3) ℂ).constr_basis ℂ (fun s => m s *ᵥ v) s
    rwa [MvPolynomial.coe_basisMonomials] at this
  have hm : ∀ i s, m (Finsupp.single i 1 + s) = B i * m s := by
    intro i s
    have a1 : B 0 ^ s 0 * B 1 = B 1 * B 0 ^ s 0 := ((hc 0 1).pow_left _).eq
    have a2 : B 0 ^ s 0 * B 2 = B 2 * B 0 ^ s 0 := ((hc 0 2).pow_left _).eq
    have a3 : B 1 ^ s 1 * B 2 = B 2 * B 1 ^ s 1 := ((hc 1 2).pow_left _).eq
    show B 0 ^ (Finsupp.single i 1 + s : Fin 3 →₀ ℕ) 0 *
      B 1 ^ (Finsupp.single i 1 + s : Fin 3 →₀ ℕ) 1 *
      B 2 ^ (Finsupp.single i 1 + s : Fin 3 →₀ ℕ) 2 = B i * (B 0 ^ s 0 * B 1 ^ s 1 * B 2 ^ s 2)
    fin_cases i
    · simp [pow_add, mul_assoc]
    · simp only [Finsupp.add_apply, Finsupp.single_apply]
      simp [pow_add]
      rw [← mul_assoc (B 0 ^ s 0), a1]
      simp only [mul_assoc]
    · simp only [Finsupp.add_apply, Finsupp.single_apply]
      simp [pow_add]
      rw [← mul_assoc _ (B 2), mul_assoc (B 0 ^ s 0), a3, ← mul_assoc (B 0 ^ s 0), a2]
      simp only [mul_assoc]
  refine ⟨π, ?_, fun i p => ?_⟩
  · have := hπ 0
    rw [show (MvPolynomial.monomial (0 : Fin 3 →₀ ℕ) (1 : ℂ)) = 1 from rfl] at this
    rw [this]
    simp [m]
  · have hl : π ∘ₗ LinearMap.mulLeft ℂ (MvPolynomial.X i) = (Matrix.toLin' (B i)) ∘ₗ π := by
      refine (MvPolynomial.basisMonomials (Fin 3) ℂ).ext fun s => ?_
      rw [MvPolynomial.coe_basisMonomials]
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, toLin'_apply]
      have := MvPolynomial.monomial_single_add (R := ℂ) (n := i) (e := 1) (s := s) (a := 1)
      rw [pow_one] at this
      rw [← this, hπ, hπ, hm, mulVec_mulVec]
    exact LinearMap.congr_fun hl p

end OMA.P359847

namespace OMA.P359847

variable {n : ℕ}


/-- The sum of the squares of the norms. -/
noncomputable def Nrm (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : ℝ :=
  ∑ i, sq (B i) + sqv v

noncomputable def Y (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : ℝ :=
  Real.sqrt (1 + Nrm B v)

lemma Nrm_nonneg (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) : 0 ≤ Nrm B v :=
  add_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg' _) (sqv_nonneg v)

lemma Y_sq (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) : Y B v ^ 2 = 1 + Nrm B v :=
  Real.sq_sqrt (by linarith [Nrm_nonneg B v])

lemma one_le_Y (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) : 1 ≤ Y B v := by
  unfold Y
  rw [Real.one_le_sqrt]
  linarith [Nrm_nonneg B v]

lemma B_le_Y (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) (i a b) : ‖B i a b‖ ≤ Y B v := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖B i a b‖ ^ 2 ≤ sq (B i) := by
    unfold sq
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ b, ‖B i a b‖ ^ 2)
      (fun a _ => by positivity) (Finset.mem_univ a))
    exact Finset.single_le_sum (f := fun b => ‖B i a b‖ ^ 2) (fun a _ => by positivity)
      (Finset.mem_univ b)
  have h2 : sq (B i) ≤ ∑ i, sq (B i) :=
    Finset.single_le_sum (f := fun i => sq (B i)) (fun i _ => sq_nonneg' _) (Finset.mem_univ i)
  unfold Nrm
  linarith [sqv_nonneg v]

lemma v_le_Y (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) (a) : ‖v a‖ ≤ Y B v := by
  refine Real.le_sqrt_of_sq_le ?_
  have h1 : ‖v a‖ ^ 2 ≤ sqv v :=
    Finset.single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun a _ => by positivity) (Finset.mem_univ a)
  have h2 : 0 ≤ ∑ i, sq (B i) := Finset.sum_nonneg fun i _ => sq_nonneg' _
  unfold Nrm
  linarith

/-- The value of a fixed polynomial is polynomially bounded in the matrices and the vector. -/
lemma poly_bound (p : Fun3) : ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ)
    (π : Fun3 →ₗ[ℂ] (Fin n → ℂ)), π 1 = v → (∀ i p, π (MvPolynomial.X i * p) = B i *ᵥ π p) →
      ∀ a, ‖π p a‖ ≤ C * Y B v ^ m := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨‖c‖, norm_nonneg _, 1, fun B v π h1 _ a => ?_⟩
    rw [show (MvPolynomial.C c : Fun3) = c • 1 by rw [MvPolynomial.smul_eq_C_mul, mul_one],
      map_smul, h1, Pi.smul_apply, smul_eq_mul, norm_mul, pow_one]
    exact mul_le_mul_of_nonneg_left (v_le_Y B v a) (norm_nonneg _)
  | add p q hp hq =>
    obtain ⟨C, hC, m, hp⟩ := hp
    obtain ⟨D, hD, k, hq⟩ := hq
    refine ⟨C + D, add_nonneg hC hD, m + k, fun B v π h1 h2 a => ?_⟩
    have hY := one_le_Y B v
    rw [map_add, Pi.add_apply]
    calc ‖π p a + π q a‖ ≤ ‖π p a‖ + ‖π q a‖ := norm_add_le _ _
      _ ≤ C * Y B v ^ m + D * Y B v ^ k := add_le_add (hp B v π h1 h2 a) (hq B v π h1 h2 a)
      _ ≤ C * Y B v ^ (m + k) + D * Y B v ^ (m + k) := by
        gcongr <;> first | exact hY | omega
      _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨C, hC, m, hp⟩ := hp
    refine ⟨n * C, by positivity, m + 1, fun B v π h1 h2 a => ?_⟩
    have hY := one_le_Y B v
    rw [mul_comm p, h2]
    calc ‖(B i *ᵥ π p) a‖ ≤ ∑ b, ‖B i a b * π p b‖ := by
          show ‖∑ b, B i a b * π p b‖ ≤ _
          exact norm_sum_le _ _
      _ ≤ ∑ b : Fin n, Y B v * (C * Y B v ^ m) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul]
        exact mul_le_mul (B_le_Y B v i a b) (hp B v π h1 h2 b) (norm_nonneg _) (by linarith)
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The functional whose critical points are the solutions. -/
noncomputable def Phi (ζ : ℝ) (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (g : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Nrm (fun i => g * B i * g⁻¹) (g *ᵥ v) - 2 * ζ * Real.log ‖g.det‖

lemma inv_facts {g : (Matrix (Fin n) (Fin n) ℂ)} (hg : g.det ≠ 0) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hg),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg)⟩

lemma transform {B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)} {v : Fin n → ℂ} {π : Fun3 →ₗ[ℂ] (Fin n → ℂ)}
    (h1 : π 1 = v) (h2 : ∀ i p, π (MvPolynomial.X i * p) = B i *ᵥ π p) {g gi : (Matrix (Fin n) (Fin n) ℂ)}
    (hg : gi * g = 1) :
    (Matrix.toLin' g ∘ₗ π) 1 = g *ᵥ v ∧ ∀ i p, (Matrix.toLin' g ∘ₗ π) (MvPolynomial.X i * p) =
      (g * B i * gi) *ᵥ (Matrix.toLin' g ∘ₗ π) p := by
  constructor
  · rw [LinearMap.comp_apply, h1, toLin'_apply]
  · intro i p
    rw [LinearMap.comp_apply, h2, toLin'_apply, LinearMap.comp_apply, toLin'_apply,
      mulVec_mulVec, mulVec_mulVec, mul_assoc _ gi, hg, mul_one]

lemma coercive {ζ : ℝ} (hζ : 0 < ζ) {B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)} {v : Fin n → ℂ}
    {π : Fun3 →ₗ[ℂ] (Fin n → ℂ)} (h1 : π 1 = v)
    (h2 : ∀ i p, π (MvPolynomial.X i * p) = B i *ᵥ π p) (h3 : Function.Surjective π) (c : ℝ) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ g : (Matrix (Fin n) (Fin n) ℂ), g.det ≠ 0 → Phi ζ B v g ≤ c →
      (∀ a b, ‖g a b‖ ≤ R) ∧ δ ≤ ‖g.det‖ := by
  choose p hp using fun b : Fin n => h3 (Pi.single b 1)
  choose C hC m hb using fun b => poly_bound (n := n) (p b)
  set C' := ∑ b, C b with hC'
  set m' := ∑ b, m b with hm'
  have hC'0 : 0 ≤ C' := Finset.sum_nonneg fun b _ => hC b
  -- the entries of `g` are bounded by a power of `Y`
  have hent : ∀ g : (Matrix (Fin n) (Fin n) ℂ), g.det ≠ 0 → ∀ a b,
      ‖g a b‖ ≤ C' * Y (fun i => g * B i * g⁻¹) (g *ᵥ v) ^ m' := by
    intro g hg a b
    obtain ⟨t1, t2⟩ := transform h1 h2 (inv_facts hg).2
    have h := hb b _ _ _ t1 t2 a
    rw [LinearMap.comp_apply, hp, toLin'_apply, mulVec_single_one] at h
    refine h.trans (mul_le_mul ?_ ?_ (by have := one_le_Y (fun i => g * B i * g⁻¹) (g *ᵥ v)
                                         positivity) hC'0)
    · exact Finset.single_le_sum (f := C) (fun b _ => hC b) (Finset.mem_univ b)
    · exact pow_le_pow_right₀ (one_le_Y _ _)
        (Finset.single_le_sum (f := m) (fun b _ => Nat.zero_le _) (Finset.mem_univ b))
  -- so the logarithm of the determinant grows at most like `Y`
  set D := ((n.factorial : ℝ) * C' ^ n) + 1 with hD
  have hD0 : 1 ≤ D := by rw [hD]; have : 0 ≤ (n.factorial : ℝ) * C' ^ n := by positivity
                         linarith
  have hlog : ∀ g : (Matrix (Fin n) (Fin n) ℂ), g.det ≠ 0 → Real.log ‖g.det‖ ≤
      Real.log D + (m' * n : ℕ) * Y (fun i => g * B i * g⁻¹) (g *ᵥ v) := by
    intro g hg
    set y := Y (fun i => g * B i * g⁻¹) (g *ᵥ v) with hy
    have hy1 : 1 ≤ y := one_le_Y _ _
    have e1 := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (A := g) (hent g hg)
    have e1' : ‖g.det‖ ≤ (n.factorial : ℝ) * (C' * y ^ m') ^ n := by
      have := e1
      rw [Fintype.card_fin, nsmul_eq_mul] at this
      exact this
    have e2 : ‖g.det‖ ≤ D * y ^ (m' * n) := by
      refine e1'.trans ?_
      rw [mul_pow, ← pow_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by rw [hD]; linarith) (by positivity)
    calc Real.log ‖g.det‖ ≤ Real.log (D * y ^ (m' * n)) :=
          Real.log_le_log (norm_pos_iff.2 hg) e2
      _ = Real.log D + (m' * n : ℕ) * Real.log y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      _ ≤ _ := by
        have : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        gcongr
  set y₀ := 1 + (1 + |c| + 2 * ζ * Real.log D) + 2 * ζ * (m' * n : ℕ) with hy₀
  have hlD : 0 ≤ Real.log D := Real.log_nonneg hD0
  refine ⟨C' * y₀ ^ m', Real.exp (-|c| / (2 * ζ)), Real.exp_pos _, fun g hg hc => ?_⟩
  set y := Y (fun i => g * B i * g⁻¹) (g *ᵥ v) with hy
  have hy1 : 1 ≤ y := one_le_Y _ _
  have hyy : y ^ 2 = 1 + Nrm (fun i => g * B i * g⁻¹) (g *ᵥ v) := Y_sq _ _
  unfold Phi at hc
  have hc' := le_abs_self c
  have hyle : y ≤ y₀ := by
    by_contra hlt
    push Not at hlt
    have k1 := mul_le_mul_of_nonneg_left (hlog g hg) (by positivity : 0 ≤ 2 * ζ)
    have k2 : y ^ 2 ≤ (1 + |c| + 2 * ζ * Real.log D) + 2 * ζ * (m' * n : ℕ) * y := by
      rw [hyy]; linarith
    have k3 : 0 ≤ 1 + |c| + 2 * ζ * Real.log D := by positivity
    have k4 : y₀ * y < y * y := mul_lt_mul_of_pos_right hlt (by linarith)
    have k5 : (1 + |c| + 2 * ζ * Real.log D) ≤ (1 + |c| + 2 * ζ * Real.log D) * y :=
      le_mul_of_one_le_right k3 hy1
    have k6 : y₀ * y = y + (1 + |c| + 2 * ζ * Real.log D) * y + 2 * ζ * (m' * n : ℕ) * y := by
      rw [hy₀]; ring
    rw [pow_two] at k2
    linarith
  constructor
  · intro a b
    refine (hent g hg a b).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hyle _) hC'0
  · rw [← Real.le_log_iff_exp_le (norm_pos_iff.2 hg), div_le_iff₀ (by positivity)]
    have := Nrm_nonneg (fun i => g * B i * g⁻¹) (g *ᵥ v)
    linarith

lemma continuous_sq : Continuous (sq : (Matrix (Fin n) (Fin n) ℂ) → ℝ) := by
  unfold sq
  exact continuous_finset_sum _ fun a _ => continuous_finset_sum _ fun b _ =>
    ((continuous_id.matrix_elem a b).norm).pow 2

lemma continuous_sqv : Continuous (sqv : (Fin n → ℂ) → ℝ) := by
  unfold sqv
  exact continuous_finset_sum _ fun a _ => ((continuous_apply a).norm).pow 2

/-- The functional has a minimum on the invertible matrices. -/
lemma exists_min {ζ : ℝ} (hζ : 0 < ζ) {B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)} {v : Fin n → ℂ}
    {π : Fun3 →ₗ[ℂ] (Fin n → ℂ)} (h1 : π 1 = v)
    (h2 : ∀ i p, π (MvPolynomial.X i * p) = B i *ᵥ π p) (h3 : Function.Surjective π) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ), g.det ≠ 0 ∧ ∀ h : (Matrix (Fin n) (Fin n) ℂ), h.det ≠ 0 → Phi ζ B v g ≤ Phi ζ B v h := by
  obtain ⟨R, δ, hδ, hco⟩ := coercive hζ h1 h2 h3 (Phi ζ B v 1)
  let K : Set (Matrix (Fin n) (Fin n) ℂ) := {g | (∀ a b, ‖g a b‖ ≤ R) ∧ δ ≤ ‖g.det‖}
  have hK : IsCompact K := by
    have h4 : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
        Metric.closedBall (0 : ℂ) R) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 R
    refine IsCompact.of_isClosed_subset (s := (Set.pi Set.univ fun _ : Fin n =>
      Set.pi Set.univ fun _ : Fin n => Metric.closedBall (0 : ℂ) R : Set (Matrix (Fin n) (Fin n) ℂ))) h4 ?_ ?_
    · refine IsClosed.inter (s₁ := {g : (Matrix (Fin n) (Fin n) ℂ) | ∀ a b, ‖g a b‖ ≤ R}) (s₂ := {g : (Matrix (Fin n) (Fin n) ℂ) | δ ≤ ‖g.det‖})
        ?_ (isClosed_le continuous_const (continuous_id.matrix_det.norm))
      have : {g : (Matrix (Fin n) (Fin n) ℂ) | ∀ a b, ‖g a b‖ ≤ R} = ⋂ a, ⋂ b, {g : (Matrix (Fin n) (Fin n) ℂ) | ‖g a b‖ ≤ R} := by
        ext g; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_le (continuous_id.matrix_elem a b).norm continuous_const
    · rintro g ⟨hg, -⟩ a _ b _
      simpa using hg a b
  have hdet : ∀ g ∈ K, g.det ≠ 0 := fun g hg h => by
    have := hg.2
    rw [h, norm_zero] at this
    linarith
  have hcont : ContinuousOn (Phi ζ B v) K := by
    have hinv : ContinuousOn (fun g : (Matrix (Fin n) (Fin n) ℂ) => g⁻¹) K := by
      have : ∀ g : (Matrix (Fin n) (Fin n) ℂ), g⁻¹ = (g.det)⁻¹ • g.adjugate := fun g => by
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      simp only [this]
      exact (continuous_id.matrix_det.continuousOn.inv₀ hdet).smul
        continuous_id.matrix_adjugate.continuousOn
    unfold Phi Nrm
    refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
    · refine continuousOn_finset_sum _ fun i _ => ?_
      refine continuous_sq.comp_continuousOn ?_
      exact ((continuous_id.mul continuous_const).continuousOn).mul hinv
    · exact (continuous_sqv.comp (continuous_id.matrix_mulVec continuous_const)).continuousOn
    · refine continuousOn_const.mul (ContinuousOn.log ?_ ?_)
      · exact continuous_id.matrix_det.norm.continuousOn
      · exact fun g hg => norm_ne_zero_iff.2 (hdet g hg)
  have hone : (1 : (Matrix (Fin n) (Fin n) ℂ)) ∈ K := hco 1 (by simp) le_rfl
  obtain ⟨g, hg, hmin⟩ := hK.exists_isMinOn ⟨1, hone⟩ hcont
  refine ⟨g, hdet g hg, fun h hh => ?_⟩
  rcases le_total (Phi ζ B v h) (Phi ζ B v 1) with hle | hle
  · exact hmin (hco h hh hle)
  · exact (hmin hone).trans hle

end OMA.P359847

namespace OMA.P359847

variable {n : ℕ}


lemma det_exp_herm {E : (Matrix (Fin n) (Fin n) ℂ)} (hE : E.IsHermitian) (t : ℝ) :
    (NormedSpace.exp (t • E)).det = Complex.exp (t * trace E) := by
  set U : (Matrix (Fin n) (Fin n) ℂ) := (hE.eigenvectorUnitary : (Matrix (Fin n) (Fin n) ℂ)) with hU
  have hUU : U * star U = 1 := Unitary.coe_mul_star_self hE.eigenvectorUnitary
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv hUU
  have hunit : IsUnit U := IsUnit.of_mul_eq_one _ hUU
  have h1 : E = U * diagonal (RCLike.ofReal ∘ hE.eigenvalues) * U⁻¹ := by
    rw [hinv]
    conv_lhs => rw [hE.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have h2 : t • E = U * diagonal (fun a => ((t * hE.eigenvalues a : ℝ) : ℂ)) * U⁻¹ := by
    conv_lhs => rw [h1]
    rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
    congr 3
    ext a
    simp
  have h3 : (U.det) * (U⁻¹).det = 1 := by
    rw [← det_mul, hinv, hUU, det_one]
  rw [h2, Matrix.exp_conj _ _ hunit, det_mul, det_mul, mul_right_comm, h3, one_mul,
    Matrix.exp_diagonal, det_diagonal, hE.trace_eq_sum_eigenvalues, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  push_cast
  rfl

lemma Nrm_eq (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (v : Fin n → ℂ) :
    Nrm B v = (trace (∑ i, B i * (B i)ᴴ + vecMulVec v (star v))).re := by
  rw [trace_add, trace_sum, tr_sqv]
  simp only [tr_sq]
  unfold Nrm
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_sum]
  simp only [Complex.ofReal_re]

open scoped Matrix.Norms.Operator in
lemma deriv_curve (E : (Matrix (Fin n) (Fin n) ℂ)) (B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)) (V : (Matrix (Fin n) (Fin n) ℂ)) :
    HasDerivAt (fun t : ℝ => (trace (∑ i, NormedSpace.exp (t • E) * B i * NormedSpace.exp (t • -E) *
        (NormedSpace.exp (t • -E) * (B i)ᴴ * NormedSpace.exp (t • E)) +
        NormedSpace.exp (t • E) * V * NormedSpace.exp (t • E))).re)
      (2 * (trace (E * (∑ i, brk (B i) (B i)ᴴ + V))).re) 0 := by
  have ha : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • E)) E 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) E 0
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    exact h
  have hb : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • -E)) (-E) 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-E) 0
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    exact h
  have ha0 : NormedSpace.exp ((0 : ℝ) • E) = 1 := by simp
  have hb0 : NormedSpace.exp ((0 : ℝ) • -E) = 1 := by simp
  have hterm : ∀ i, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • E) * B i *
      NormedSpace.exp (t • -E) * (NormedSpace.exp (t • -E) * (B i)ᴴ * NormedSpace.exp (t • E)))
      ((E * B i - B i * E) * (B i)ᴴ + B i * ((B i)ᴴ * E - E * (B i)ᴴ)) 0 := by
    intro i
    refine (((ha.mul_const (B i)).mul hb).mul ((hb.mul_const (B i)ᴴ).mul ha)).congr_deriv ?_
    simp only [Pi.mul_apply, ha0, hb0]
    noncomm_ring
  have hV : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • E) * V * NormedSpace.exp (t • E))
      (E * V + V * E) 0 := by
    refine ((ha.mul_const V).mul ha).congr_deriv ?_
    simp only [Pi.mul_apply, ha0]
    noncomm_ring
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i).add hV
  let T : (Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (Complex.reLm ∘ₗ (Matrix.traceLinearMap (Fin n) ℝ ℂ))
  refine (T.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hsum).congr_deriv ?_
  show (trace (∑ i, ((E * B i - B i * E) * (B i)ᴴ + B i * ((B i)ᴴ * E - E * (B i)ᴴ)) +
    (E * V + V * E))).re = _
  have e1 : ∀ i, trace ((E * B i - B i * E) * (B i)ᴴ + B i * ((B i)ᴴ * E - E * (B i)ᴴ)) =
      2 * trace (E * brk (B i) (B i)ᴴ) := by
    intro i
    have e : (E * B i - B i * E) * (B i)ᴴ + B i * ((B i)ᴴ * E - E * (B i)ᴴ) =
      E * (B i * (B i)ᴴ) - B i * (E * (B i)ᴴ) + (B i * (B i)ᴴ) * E - B i * (E * (B i)ᴴ) := by
      noncomm_ring
    have e2 : trace (B i * (E * (B i)ᴴ)) = trace (E * ((B i)ᴴ * B i)) := by
      rw [trace_mul_comm, mul_assoc]
    unfold brk
    rw [e, trace_sub, trace_add, trace_sub, e2, trace_mul_comm (B i * (B i)ᴴ) E, mul_sub,
      trace_sub]
    ring
  rw [trace_add, trace_sum]
  simp only [e1]
  rw [trace_add, trace_mul_comm V E, mul_add, trace_add, Finset.mul_sum, trace_sum,
    ← Finset.mul_sum, ← two_mul, ← mul_add]
  simp

/-- A minimum of the functional solves the moment equation. -/
lemma moment_of_min {ζ : ℝ} {B : Fin 3 → (Matrix (Fin n) (Fin n) ℂ)} {v : Fin n → ℂ}
    (hmin : ∀ h hi : (Matrix (Fin n) (Fin n) ℂ), h * hi = 1 →
      Nrm B v ≤ Nrm (fun i => h * B i * hi) (h *ᵥ v) - 2 * ζ * Real.log ‖h.det‖) :
    ∑ k, brk (B k) (B k)ᴴ + vecMulVec v (star v) = (ζ : ℂ) • 1 := by
  set V := vecMulVec v (star v) with hV
  set E : (Matrix (Fin n) (Fin n) ℂ) := ∑ k, brk (B k) (B k)ᴴ + V - (ζ : ℂ) • 1 with hE
  have hEs : E.IsHermitian := by
    unfold IsHermitian
    rw [hE, conjTranspose_sub, conjTranspose_add, conjTranspose_sum, herm_moment,
      conjTranspose_smul, conjTranspose_one]
    congr 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      unfold brk
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    · simp
  have htr : (trace E).im = 0 := by
    have : star (trace E) = trace E := by rw [← trace_conjTranspose, hEs]
    exact Complex.conj_eq_iff_im.1 this
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • E) * NormedSpace.exp (t • -E) = 1 := by
    intro t
    rw [smul_neg, Matrix.exp_neg]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))
  have hsa : ∀ (t : ℝ), (NormedSpace.exp (t • E))ᴴ = NormedSpace.exp (t • E) := by
    intro t
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hEs]
    simp
  have hsb : ∀ (t : ℝ), (NormedSpace.exp (t • -E))ᴴ = NormedSpace.exp (t • -E) := by
    intro t
    rw [← Matrix.exp_conjTranspose, conjTranspose_smul, conjTranspose_neg, hEs]
    simp
  set F : ℝ → ℝ := fun t => (trace (∑ i, NormedSpace.exp (t • E) * B i * NormedSpace.exp (t • -E) *
        (NormedSpace.exp (t • -E) * (B i)ᴴ * NormedSpace.exp (t • E)) +
        NormedSpace.exp (t • E) * V * NormedSpace.exp (t • E))).re with hF
  have hNF : ∀ t : ℝ, Nrm (fun i => NormedSpace.exp (t • E) * B i * NormedSpace.exp (t • -E))
      (NormedSpace.exp (t • E) *ᵥ v) = F t := by
    intro t
    rw [Nrm_eq, mulVec_moment, hsa]
    simp only [conjTranspose_mul, hsa, hsb, hF, mul_assoc, hV]
  have hF0 : F 0 = Nrm B v := by
    rw [← hNF]; simp
  have hdet : ∀ t : ℝ, Real.log ‖(NormedSpace.exp (t • E)).det‖ = t * (trace E).re := by
    intro t
    rw [det_exp_herm hEs, Complex.norm_exp, Real.log_exp]
    simp
  have hd : HasDerivAt (fun t => F t - 2 * ζ * (t * (trace E).re))
      (2 * (trace (E * (∑ i, brk (B i) (B i)ᴴ + V))).re - 2 * ζ * (trace E).re) 0 := by
    refine (deriv_curve E B V).sub ?_
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (trace E).re).const_mul (2 * ζ)
  have hlm : IsLocalMin (fun t => F t - 2 * ζ * (t * (trace E).re)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have := hmin _ _ (hexp t)
    rw [hNF, hdet] at this
    simp only [zero_mul, mul_zero, sub_zero, hF0]
    exact this
  have h0 := hlm.hasDerivAt_eq_zero hd
  have hEE : ∑ i, brk (B i) (B i)ᴴ + V = E + (ζ : ℂ) • 1 := by rw [hE]; abel
  rw [hEE, mul_add, mul_smul_comm, mul_one, trace_add, trace_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul] at h0
  have h4 : trace (E * E) = (sq E : ℂ) := by rw [← tr_sq, hEs]
  rw [h4, Complex.ofReal_re] at h0
  have h5 : E = 0 := sq_zero (by linarith)
  rw [hEE, h5, zero_add]

end OMA.P359847

open OMA.P359847

theorem OMA.solution : type_of% @OMA.S_mo_359847.main := by
  intro ζ hζ n
  -- a solution corresponds to the kernel of the evaluation
  have hex : ∀ (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ), IsInstanton ζ B v →
      ∃ J, Corresponds J B v := by
    intro B v h
    obtain ⟨π, h1, h2⟩ := exists_ev B v h.flat
    have hmul : ∀ q p : Fun3, π p = 0 → π (q * p) = 0 := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        intro p hp
        rw [← MvPolynomial.smul_eq_C_mul, map_smul, hp, smul_zero]
      | add q r hq hr => intro p hp; rw [add_mul, map_add, hq p hp, hr p hp, add_zero]
      | mul_X q i hq =>
        intro p hp
        rw [mul_assoc]
        exact hq _ (by rw [h2, hp, mulVec_zero])
    refine ⟨{ carrier := {p | π p = 0}, add_mem' := ?_, zero_mem' := map_zero π, smul_mem' := ?_ },
      π, h1, h2, ?_, fun p => Iff.rfl⟩
    · intro a b ha hb
      show π (a + b) = 0
      rw [map_add, show π a = 0 from ha, show π b = 0 from hb, add_zero]
    · intro c x hx
      exact hmul c x hx
    · rw [← LinearMap.range_eq_top]
      refine cyclic hζ B v h.moment _ ⟨1, h1⟩ ?_
      rintro k _ ⟨p, rfl⟩
      exact ⟨_, h2 k p⟩
  -- the evaluation is determined by the matrices and the vector
  have huniq : ∀ (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
      (π π' : Fun3 →ₗ[ℂ] (Fin n → ℂ)), π 1 = v → π' 1 = v →
      (∀ i p, π (MvPolynomial.X i * p) = B i *ᵥ π p) →
      (∀ i p, π' (MvPolynomial.X i * p) = B i *ᵥ π' p) → ∀ p, π p = π' p := by
    intro B v π π' h1 h1' h2 h2' p
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [show (MvPolynomial.C c : Fun3) = c • 1 by rw [MvPolynomial.smul_eq_C_mul, mul_one],
        map_smul, map_smul, h1, h1']
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p i hp => rw [mul_comm, h2, h2', hp]
  refine ⟨?_, ?_, ?_, fun B φ v => perturbed_iff hζ B φ v⟩
  · intro B v h
    obtain ⟨J, hJ⟩ := hex B v h
    refine ⟨J, hJ, fun J' hJ' => ?_⟩
    obtain ⟨π, h1, h2, -, h4⟩ := hJ
    obtain ⟨π', h1', h2', -, h4'⟩ := hJ'
    ext p
    rw [h4, h4', huniq B v π π' h1 h1' h2 h2']
  · intro J
    constructor
    · rintro ⟨B, v, -, π, -, -, h3, h4⟩
      have hker : LinearMap.ker π = J.restrictScalars ℂ := by
        ext p; exact (h4 p).symm
      let e : (Fun3 ⧸ J) ≃ₗ[ℂ] (Fin n → ℂ) :=
        ((Submodule.Quotient.restrictScalarsEquiv ℂ J).symm.trans
          (Submodule.quotEquivOfEq _ _ hker.symm)).trans (π.quotKerEquivOfSurjective h3)
      exact ⟨Module.Finite.equiv e.symm, by rw [e.finrank_eq, Module.finrank_fin_fun]⟩
    · rintro ⟨hfin, hrk⟩
      let e : (Fun3 ⧸ J) ≃ₗ[ℂ] (Fin n → ℂ) :=
        LinearEquiv.ofFinrankEq _ _ (by rw [hrk, Module.finrank_fin_fun])
      let q : Fun3 →ₗ[ℂ] (Fun3 ⧸ J) := (Ideal.Quotient.mkₐ ℂ J).toLinearMap
      let π : Fun3 →ₗ[ℂ] (Fin n → ℂ) := e.toLinearMap ∘ₗ q
      let B : Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun i => LinearMap.toMatrix' (e.toLinearMap ∘ₗ
        (LinearMap.mulLeft ℂ (q (MvPolynomial.X i))) ∘ₗ e.symm.toLinearMap)
      have h1 : π 1 = π 1 := rfl
      have h2 : ∀ i p, π (MvPolynomial.X i * p) = B i *ᵥ π p := by
        intro i p
        rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
        show e (q (MvPolynomial.X i * p)) = e (q (MvPolynomial.X i) * e.symm (e (q p)))
        rw [e.symm_apply_apply]
        rfl
      have h3 : Function.Surjective π :=
        e.surjective.comp (Ideal.Quotient.mkₐ_surjective ℂ J)
      have h4 : ∀ p, p ∈ J ↔ π p = 0 := by
        intro p
        show _ ↔ e (q p) = 0
        rw [e.map_eq_zero_iff]
        exact Ideal.Quotient.eq_zero_iff_mem.symm
      obtain ⟨g, hg, hmin⟩ := exists_min hζ h1 h2 h3
      obtain ⟨g1, g2⟩ := inv_facts hg
      obtain ⟨t1, t2⟩ := transform h1 h2 g2
      have t3 : Function.Surjective (Matrix.toLin' g ∘ₗ π) := by
        refine Function.Surjective.comp (g := Matrix.toLin' g) (fun x => ⟨g⁻¹ *ᵥ x, ?_⟩) h3
        rw [Matrix.toLin'_apply, mulVec_mulVec, g1, one_mulVec]
      refine ⟨fun i => g * B i * g⁻¹, g *ᵥ π 1, ⟨?_, ?_⟩, Matrix.toLin' g ∘ₗ π, t1, t2, t3, ?_⟩
      · intro i j
        refine ext_mulVec fun x => ?_
        obtain ⟨p, rfl⟩ := t3 x
        unfold brk
        rw [sub_mulVec, ← mulVec_mulVec _ (g * B i * g⁻¹) (g * B j * g⁻¹),
          ← mulVec_mulVec _ (g * B j * g⁻¹) (g * B i * g⁻¹), ← t2, ← t2, ← t2, ← t2, mul_left_comm,
          sub_self, zero_mulVec]
      · refine moment_of_min fun h hi hh => ?_
        have hh' : hi * h = 1 := mul_eq_one_comm.1 hh
        have hhd : h.det ≠ 0 := by
          intro h0
          have := congrArg det hh
          rw [det_mul, h0, zero_mul, det_one] at this
          exact zero_ne_one this
        have hinv : (h * g)⁻¹ = g⁻¹ * hi := by
          refine Matrix.inv_eq_right_inv ?_
          calc h * g * (g⁻¹ * hi) = h * (g * g⁻¹) * hi := by simp only [mul_assoc]
            _ = 1 := by rw [g1, mul_one, hh]
        have h5 := hmin (h * g) (by rw [det_mul]; exact mul_ne_zero hhd hg)
        unfold Phi at h5
        rw [det_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hhd) (norm_ne_zero_iff.2 hg),
          hinv] at h5
        have e1 : (fun i => h * g * B i * (g⁻¹ * hi)) = fun i => h * (g * B i * g⁻¹) * hi := by
          funext i; simp only [mul_assoc]
        rw [e1, ← mulVec_mulVec] at h5
        linarith
      · intro p
        rw [h4]
        show π p = 0 ↔ g *ᵥ π p = 0
        constructor
        · intro h; rw [h, mulVec_zero]
        · intro h
          rw [← one_mulVec (π p), ← g2, ← mulVec_mulVec, h, mulVec_zero]
  · intro J B B' v v' hI hI' hJ
    obtain ⟨π, h1, h2, h3, h4⟩ := hJ
    constructor
    · rintro ⟨π', h1', h2', h3', h4'⟩
      -- the two evaluations have the same kernel, so they differ by an isomorphism
      have hkk : ∀ p, π p = 0 ↔ π' p = 0 := fun p => (h4 p).symm.trans (h4' p)
      obtain ⟨σ, hσ⟩ := h3.hasRightInverse
      obtain ⟨τ, hτ⟩ := h3'.hasRightInverse
      have hfac : ∀ (α β : Fun3 →ₗ[ℂ] (Fin n → ℂ)) (s : (Fin n → ℂ) → Fun3),
          Function.RightInverse s α → (∀ p, α p = 0 → β p = 0) →
          ∃ g : Matrix (Fin n) (Fin n) ℂ, ∀ p, g *ᵥ α p = β p := by
        intro α β s hs hab
        have key : ∀ p q, α p = α q → β p = β q := by
          intro p q h
          have := hab (p - q) (by rw [map_sub, h, sub_self])
          rwa [map_sub, sub_eq_zero] at this
        let G : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
          { toFun := fun x => β (s x)
            map_add' := fun x y => by
              rw [← map_add]; exact key _ _ (by rw [hs, map_add, hs, hs])
            map_smul' := fun c x => by
              rw [RingHom.id_apply, ← map_smul]; exact key _ _ (by rw [hs, map_smul, hs]) }
        refine ⟨LinearMap.toMatrix' G, fun p => ?_⟩
        rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
        exact key _ _ (hs _)
      obtain ⟨g, hg⟩ := hfac π π' σ hσ fun p => (hkk p).1
      obtain ⟨gi, hgi⟩ := hfac π' π τ hτ fun p => (hkk p).2
      have g1 : gi * g = 1 := by
        refine ext_mulVec fun x => ?_
        obtain ⟨p, rfl⟩ := h3 x
        rw [← mulVec_mulVec, hg, hgi, one_mulVec]
      have g2 : g * gi = 1 := mul_eq_one_comm.1 g1
      have hB : ∀ k, B' k * g = g * B k := by
        intro k
        refine ext_mulVec fun x => ?_
        obtain ⟨p, rfl⟩ := h3 x
        rw [← mulVec_mulVec, hg, ← h2', ← mulVec_mulVec, ← h2, hg]
      have hv : v' = g *ᵥ v := by rw [← h1, hg, h1']
      have hu := unitary_of_iso hζ hI.moment hI'.moment g2 g1 hB hv
      have hu' : g * gᴴ = 1 := mul_eq_one_comm.1 hu
      refine ⟨g, Matrix.mem_unitaryGroup_iff.2 hu', fun i => ?_, hv⟩
      rw [← hB, mul_assoc, hu', mul_one]
    · rintro ⟨U, hU, hB, rfl⟩
      have u1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hU
      have u2 : Uᴴ * U = 1 := mul_eq_one_comm.1 u1
      obtain ⟨t1, t2⟩ := transform h1 h2 u2
      refine ⟨Matrix.toLin' U ∘ₗ π, t1, fun i p => by rw [t2, hB], ?_, fun p => ?_⟩
      · refine Function.Surjective.comp (g := Matrix.toLin' U) (fun x => ⟨Uᴴ *ᵥ x, ?_⟩) h3
        rw [Matrix.toLin'_apply, mulVec_mulVec, u1, one_mulVec]
      · rw [h4, LinearMap.comp_apply, Matrix.toLin'_apply]
        constructor
        · intro h; rw [h, mulVec_zero]
        · intro h
          rw [← one_mulVec (π p), ← u2, ← mulVec_mulVec, h, mulVec_zero]
