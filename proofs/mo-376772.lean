import OMAStatements.S_mo_376772

/-!
Complete proof via the Cartwright-Steger A2-tilde group for q = 2:
- Finite presentation on 7 generators with triangle relations x_i * x_{i+1} * x_{i+3} = 1
- Faithful linear representation into PGL_3(F_2[X, detPoly^{-1}]) via X-adic lattice normal form
- Infiniteness and residual finiteness via finite quotients R_n = F_2[X] / (1 + X + X^{3n})
- Kazhdan Property (T) via Zuk criterion on the 14-vertex Heawood graph, yielding Property (FAb)
- Unitarization, Jordan theorem for finite-image unitary representations, and character orthogonality
-/

namespace MO376772_Proof

open scoped InnerProductSpace BigOperators


abbrev R2 := Polynomial (ZMod 2)

/-- The 7 triangle relations `x_i * x_{i+1} * x_{i+3} = 1` on `ZMod 7`. -/
def triRel : Set (FreeGroup (ZMod 7)) :=
  Set.range fun i : ZMod 7 =>
    FreeGroup.of i * FreeGroup.of (i + 1) * FreeGroup.of (i + 3)

/-- Our Cartwright–Steger `Ã₂` group for `q = 2`. -/
abbrev Gamma : Type := PresentedGroup triRel

def gen (i : ZMod 7) : Gamma := PresentedGroup.of i

lemma gen_triRel (i : ZMod 7) : gen i * gen (i + 1) * gen (i + 3) = 1 := by
  have hmem : FreeGroup.of i * FreeGroup.of (i + 1) * FreeGroup.of (i + 3) ∈ triRel := ⟨i, rfl⟩
  have h1 : PresentedGroup.mk triRel
      (FreeGroup.of i * FreeGroup.of (i + 1) * FreeGroup.of (i + 3)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simpa [gen, PresentedGroup.of, map_mul] using h1

lemma gamma_isFinitelyPresented : Group.IsFinitelyPresented Gamma := by
  have : Finite triRel := (Set.finite_range _).to_subtype
  infer_instance

lemma gamma_fg : Group.FG Gamma := by
  classical
  refine ⟨Finset.image gen Finset.univ, ?_⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective triRel g
  clear ‹_ ∈ ⊤›
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))
  | inv_of x =>
    rw [map_inv]
    exact Subgroup.inv_mem _
      (Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)))
  | mul x y hx hy =>
    rw [map_mul]
    exact Subgroup.mul_mem _ hx hy

/-! ### Finite `𝔽₂` matrix calculations -/

def mulAlpha : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![0, 0, 1;
     1, 0, 1;
     0, 1, 0]

def frobMat : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 0, 0;
     0, 0, 1;
     0, 1, 1]

def uMat (i : ZMod 7) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  mulAlpha ^ i.val * frobMat

def B0 (i : ZMod 7) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  1 + uMat i

lemma uMat_sum : ∀ i : ZMod 7, uMat i + uMat (i + 1) + uMat (i + 3) = 0 := by decide
lemma uMat_pair : ∀ i : ZMod 7,
    uMat i * uMat (i + 1) + uMat i * uMat (i + 3) + uMat (i + 1) * uMat (i + 3) = 0 := by decide
lemma uMat_prod : ∀ i : ZMod 7, uMat i * uMat (i + 1) * uMat (i + 3) = 1 := by decide
lemma uMat_det : ∀ i : ZMod 7, (uMat i).det = 1 := by decide
lemma uMat_trace : ∀ i : ZMod 7, (uMat i).trace = 0 := by decide
lemma uMat_adj_trace : ∀ i : ZMod 7, (uMat i).adjugate.trace = 0 := by decide

lemma B0_det : ∀ i : ZMod 7, (B0 i).det = 0 := by decide
lemma B0_ne_zero : ∀ i : ZMod 7, B0 i ≠ 0 := by decide
lemma B0_zero_pow4 : B0 0 ^ 4 = B0 0 := by decide
lemma B0_zero_pow_ne : ∀ k ∈ ({1, 2, 3} : Finset ℕ), B0 0 ^ k ≠ 0 := by decide

lemma B0_zero_pow_ne_zero (k : ℕ) : B0 0 ^ k ≠ 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => decide
    | 1 => exact B0_zero_pow_ne 1 (by decide)
    | 2 => exact B0_zero_pow_ne 2 (by decide)
    | 3 => exact B0_zero_pow_ne 3 (by decide)
    | k + 4 =>
      rw [pow_add, B0_zero_pow4, ← pow_succ]
      exact ih (k + 1) (by omega)

lemma B0_rank1_unique :
    ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), A ≠ 0 →
      ∀ k₁ k₂ : ZMod 7, B0 k₁ * A = 0 → B0 k₂ * A = 0 → k₁ = k₂ := by
  intro A hA k₁ k₂ h1 h2
  have ⟨j, hv⟩ : ∃ j : Fin 3, (fun i => A i j) ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    ext i j
    exact congr_fun (h j) i
  have hv1 : (B0 k₁).mulVec (fun i => A i j) = 0 := by
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun h1 i) j
  have hv2 : (B0 k₂).mulVec (fun i => A i j) = 0 := by
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun h2 i) j
  have hvec : ∀ v : Fin 3 → ZMod 2, v ≠ 0 →
      ∀ a b : ZMod 7, (B0 a).mulVec v = 0 → (B0 b).mulVec v = 0 → a = b := by decide
  exact hvec _ hv k₁ k₂ hv1 hv2

lemma B0_rank2_exists_unique :
    ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), A ≠ 0 → A.det = 0 →
      (∀ k : ZMod 7, B0 k * A ≠ 0) →
      ∃! r : ZMod 7, (B0 r).adjugate * A = 0 := by
  have hex : ∀ r : ZMod 7, ∃ i₀ : Fin 3,
      (fun j => (B0 r).adjugate i₀ j) ≠ 0 ∧
      ∀ i : Fin 3, (fun j => (B0 r).adjugate i j) = 0 ∨
        (fun j => (B0 r).adjugate i j) = (fun j => (B0 r).adjugate i₀ j) := by decide
  have hdual : ∀ r : ZMod 7, ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧
      ∀ A : Matrix (Fin 3) (Fin 3) (ZMod 2), (B0 r).adjugate * A = 0 ↔ Matrix.vecMul w A = 0 := by
    intro r
    obtain ⟨i₀, hne, hrow⟩ := hex r
    refine ⟨fun j => (B0 r).adjugate i₀ j, hne, fun A => ?_⟩
    constructor
    · intro h
      ext j
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun (congr_fun h i₀) j
    · intro h
      ext i j
      rcases hrow i with hi | hi
      · simp [Matrix.mul_apply, congr_fun hi]
      · have hj := congr_fun h j
        simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hj
        simp only [Matrix.mul_apply, Matrix.zero_apply]
        have hsum : ∑ t : Fin 3, (B0 r).adjugate i t * A t j =
            ∑ t : Fin 3, (B0 r).adjugate i₀ t * A t j :=
          Finset.sum_congr rfl fun t _ => by rw [congr_fun hi t]
        rw [hsum, hj]
  have hcover : ∀ w : Fin 3 → ZMod 2, w ≠ 0 →
      ∃ r : ZMod 7, (∀ v : Fin 3 → ZMod 2, (B0 r).adjugate.mulVec v = 0 ↔ dotProduct w v = 0) ∧
        ∀ r' : ZMod 7, (∀ v : Fin 3 → ZMod 2, (B0 r').adjugate.mulVec v = 0 ↔ dotProduct w v = 0) →
          r' = r := by
    have hdec : ∀ a b c : ZMod 2, ![a, b, c] ≠ (0 : Fin 3 → ZMod 2) →
        ∃ r : ZMod 7,
          (∀ x y z : ZMod 2, (B0 r).adjugate.mulVec ![x, y, z] = 0 ↔ dotProduct ![a, b, c] ![x, y, z] = 0) ∧
          ∀ r' : ZMod 7,
            (∀ x y z : ZMod 2, (B0 r').adjugate.mulVec ![x, y, z] = 0 ↔ dotProduct ![a, b, c] ![x, y, z] = 0) →
              r' = r := by decide
    intro w hw
    have hw_eq : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    rw [hw_eq] at hw ⊢
    obtain ⟨r, hr, huniq⟩ := hdec (w 0) (w 1) (w 2) hw
    refine ⟨r, fun v => ?_, fun r' hr' => huniq r' fun x y z => hr' ![x, y, z]⟩
    have hv_eq : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv_eq]
    exact hr (v 0) (v 1) (v 2)
  intro A hA hdet hnorank1
  have hw_ex : ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧ Matrix.vecMul w A = 0 := by
    have hdetT : A.transpose.det = 0 := by simpa using hdet
    obtain ⟨w, hw, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
    exact ⟨w, hw, by simpa [Matrix.mulVec_transpose] using hAw⟩
  obtain ⟨w, hw, hwA⟩ := hw_ex
  have hw_uniq : ∀ w' : Fin 3 → ZMod 2, w' ≠ 0 → Matrix.vecMul w' A = 0 → w' = w := by
    intro w' hw' hw'A
    by_contra hne
    have h2 : ∀ a1 b1 c1 a2 b2 c2 : ZMod 2,
        ![a1, b1, c1] ≠ (0 : Fin 3 → ZMod 2) → ![a2, b2, c2] ≠ (0 : Fin 3 → ZMod 2) →
        ![a1, b1, c1] ≠ ![a2, b2, c2] →
        ∃ k : ZMod 7, ∀ x y z : ZMod 2,
          dotProduct ![a1, b1, c1] ![x, y, z] = 0 → dotProduct ![a2, b2, c2] ![x, y, z] = 0 →
            (B0 k).mulVec ![x, y, z] = 0 := by decide
    have hw_eq : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
    have hw'_eq : w' = ![w' 0, w' 1, w' 2] := by ext i; fin_cases i <;> rfl
    obtain ⟨k, hk⟩ := h2 (w 0) (w 1) (w 2) (w' 0) (w' 1) (w' 2)
      (by rwa [← hw_eq]) (by rwa [← hw'_eq]) (by rw [← hw_eq, ← hw'_eq]; exact Ne.symm hne)
    apply hnorank1 k
    ext i j
    have h1 : dotProduct ![w 0, w 1, w 2] ![A 0 j, A 1 j, A 2 j] = 0 := by
      have hv : (fun t => A t j) = ![A 0 j, A 1 j, A 2 j] := by ext t; fin_cases t <;> rfl
      rw [← hw_eq, ← hv]
      simpa [Matrix.vecMul, dotProduct] using congr_fun hwA j
    have h2' : dotProduct ![w' 0, w' 1, w' 2] ![A 0 j, A 1 j, A 2 j] = 0 := by
      have hv : (fun t => A t j) = ![A 0 j, A 1 j, A 2 j] := by ext t; fin_cases t <;> rfl
      rw [← hw'_eq, ← hv]
      simpa [Matrix.vecMul, dotProduct] using congr_fun hw'A j
    have := congr_fun (hk (A 0 j) (A 1 j) (A 2 j) h1 h2') i
    have hv : (fun t => A t j) = ![A 0 j, A 1 j, A 2 j] := by ext t; fin_cases t <;> rfl
    rw [← hv] at this
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  obtain ⟨r, hr, hr_uniq⟩ := hcover w hw
  refine ⟨r, ?_, ?_⟩
  · ext i j
    have h1 : dotProduct w (fun t => A t j) = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congr_fun hwA j
    have := congr_fun ((hr (fun t => A t j)).mpr h1) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  · intro r' hr'
    obtain ⟨w', hw', hw'_iff⟩ := hdual r'
    have hw'A : Matrix.vecMul w' A = 0 := (hw'_iff A).mp hr'
    have hww' : w' = w := hw_uniq w' hw' hw'A
    subst hww'
    apply hr_uniq r'
    intro v
    have hmat : ∀ M : Matrix (Fin 3) (Fin 3) (ZMod 2),
        (M * Matrix.of (fun i (_ : Fin 3) => v i) = 0) ↔ M.mulVec v = 0 := by
      intro M
      constructor
      · intro h; ext i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun h i) 0
      · intro h; ext i j
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun h i
    rw [← hmat, hw'_iff]
    constructor
    · intro h
      simpa [Matrix.vecMul, dotProduct] using congr_fun h 0
    · intro h
      ext j
      simpa [Matrix.vecMul, dotProduct] using h

lemma B0_incidence (k r : ZMod 7) (A : Matrix (Fin 3) (Fin 3) (ZMod 2))
    (hne : B0 r * A ≠ 0) (hzero : B0 k * (B0 r * A) = 0) :
    r - k = 1 ∨ r - k = 2 ∨ r - k = 4 := by
  have ⟨j, hv⟩ : ∃ j : Fin 3, (fun i => (B0 r * A) i j) ≠ 0 := by
    by_contra h; push Not at h; apply hne; ext i j; exact congr_fun (h j) i
  have hv_im : (B0 r).mulVec (fun i => A i j) = (fun i => (B0 r * A) i j) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hv_ker : (B0 k).mulVec (fun i => (B0 r * A) i j) = 0 := by
    ext i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congr_fun (congr_fun hzero i) j
  have hdec : ∀ k r : ZMod 7, ∀ u : Fin 3 → ZMod 2,
      (B0 r).mulVec u ≠ 0 → (B0 k).mulVec ((B0 r).mulVec u) = 0 →
      r - k = 1 ∨ r - k = 2 ∨ r - k = 4 := by decide
  exact hdec k r (fun i => A i j) (by rwa [hv_im]) (by rwa [hv_im])

/-! ### Polynomial matrices `bMat i` over `𝔽₂[X]` -/

noncomputable def detPoly : R2 :=
  Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3

lemma detPoly_ne_zero : detPoly ≠ 0 := by
  intro hzero
  have := congr_arg (fun p : R2 => p.coeff 1) hzero
  simp [detPoly] at this

noncomputable def bMat (i : ZMod 7) : Matrix (Fin 3) (Fin 3) R2 :=
  1 + ((1 + Polynomial.X : R2)) • (uMat i).map Polynomial.C

lemma bMat_eval_zero (i : ZMod 7) :
    (bMat i).map (Polynomial.eval 0) = B0 i := by
  ext r c
  simp only [bMat, B0, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
    Polynomial.eval_C, add_zero, one_mul]
  by_cases h : r = c <;> simp [Matrix.one_apply, h]

lemma det_one_add_smul_fin3 {R : Type*} [CommRing R] (t : R) (M : Matrix (Fin 3) (Fin 3) R) :
    (1 + t • M).det = 1 + t * M.trace + t ^ 2 * M.adjugate.trace + t ^ 3 * M.det := by
  simp [Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.adjugate_fin_three, Fin.isValue]
  ring

lemma char2_add_self (p : R2) : p + p = 0 := by
  ext n
  have h : (p.coeff n + p.coeff n : ZMod 2) = 0 := CharTwo.add_self_eq_zero (p.coeff n)
  simpa using h

lemma one_add_X_cube : (1 + Polynomial.X : R2) ^ 3 = 1 + detPoly := by
  have h2 : (2 : R2) = 0 := by
    have : (2 : R2) = 1 + 1 := by norm_num
    rw [this]; exact char2_add_self 1
  have h3 : (3 : R2) = 1 := by
    have : (3 : R2) = 2 + 1 := by norm_num
    rw [this, h2, zero_add]
  have hexp : (1 + Polynomial.X : R2) ^ 3 =
      1 + 3 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by ring
  rw [hexp, h3, detPoly]
  ring

lemma bMat_det (i : ZMod 7) : (bMat i).det = detPoly := by
  rw [bMat, det_one_add_smul_fin3]
  have htr : ((uMat i).map Polynomial.C).trace = 0 := by
    simp only [Matrix.trace_fin_three, Matrix.map_apply, ← map_add]
    have h0 := uMat_trace i
    simp only [Matrix.trace_fin_three] at h0
    rw [h0, map_zero]
  have hadj : ((uMat i).map Polynomial.C).adjugate.trace = 0 := by
    have hmap : ((uMat i).map Polynomial.C).adjugate = (uMat i).adjugate.map Polynomial.C :=
      (RingHom.map_adjugate (Polynomial.C : ZMod 2 →+* R2) (uMat i)).symm
    rw [hmap]
    simp only [Matrix.trace_fin_three, Matrix.map_apply, ← map_add]
    have h0 := uMat_adj_trace i
    simp only [Matrix.trace_fin_three] at h0
    rw [h0, map_zero]
  have hdet : ((uMat i).map Polynomial.C).det = 1 := by
    have := RingHom.map_det (Polynomial.C : ZMod 2 →+* R2) (uMat i)
    simpa [RingHom.mapMatrix_apply, uMat_det i] using this.symm
  rw [htr, hadj, hdet]
  simp only [mul_zero, add_zero, mul_one, one_add_X_cube]
  have h1 : (1 : R2) + (1 + detPoly) = (1 + 1) + detPoly := by ring
  rw [h1, char2_add_self 1, zero_add]

lemma mul_one_add_smul_three {R : Type*} [CommRing R] (t : R)
    (A B C : Matrix (Fin 3) (Fin 3) R) :
    (1 + t • A) * (1 + t • B) * (1 + t • C) =
      1 + t • (A + B + C) + (t ^ 2) • (A * B + A * C + B * C) + (t ^ 3) • (A * B * C) := by
  have h2 : t ^ 2 = t * t := sq t
  have h3 : t ^ 3 = t * (t * t) := by ring
  rw [h2, h3]
  simp only [mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, Matrix.mul_assoc]
  abel

lemma bMat_triRel (i : ZMod 7) :
    bMat i * bMat (i + 1) * bMat (i + 3) = detPoly • (1 : Matrix (Fin 3) (Fin 3) R2) := by
  have h1 : (uMat i).map Polynomial.C + (uMat (i + 1)).map Polynomial.C +
      (uMat (i + 3)).map Polynomial.C = 0 := by
    have := congr_arg (Matrix.map · (Polynomial.C : ZMod 2 →+* R2)) (uMat_sum i)
    simpa [Matrix.map_add, Matrix.map_zero] using this
  have h2 : (uMat i).map Polynomial.C * (uMat (i + 1)).map Polynomial.C +
      (uMat i).map Polynomial.C * (uMat (i + 3)).map Polynomial.C +
      (uMat (i + 1)).map Polynomial.C * (uMat (i + 3)).map Polynomial.C = 0 := by
    have := congr_arg (Matrix.map · (Polynomial.C : ZMod 2 →+* R2)) (uMat_pair i)
    simpa [Matrix.map_add, Matrix.map_mul, Matrix.map_zero] using this
  have h3 : (uMat i).map Polynomial.C * (uMat (i + 1)).map Polynomial.C *
      (uMat (i + 3)).map Polynomial.C = 1 := by
    have := congr_arg (Matrix.map · (Polynomial.C : ZMod 2 →+* R2)) (uMat_prod i)
    simpa [Matrix.map_mul, Matrix.map_one] using this
  rw [bMat, bMat, bMat, mul_one_add_smul_three, h1, h2, h3, smul_zero, smul_zero, add_zero,
    add_zero, one_add_X_cube, add_smul, one_smul]
  refine Matrix.ext fun r c => ?_
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [← add_assoc, char2_add_self 1, zero_add, mul_one]
  · simp

lemma bMat_triRel_cyclic (k r : ZMod 7) (h : r - k = 1 ∨ r - k = 2 ∨ r - k = 4) :
    ∃ m : ZMod 7, gen m * gen k * gen r = 1 ∧
      bMat m * bMat k * bMat r = detPoly • (1 : Matrix (Fin 3) (Fin 3) R2) := by
  have hcyc_g : ∀ i : ZMod 7,
      gen (i + 3) * gen i * gen (i + 1) = 1 ∧ gen (i + 1) * gen (i + 3) * gen i = 1 := by
    intro i
    have h0 := gen_triRel i
    constructor
    · calc gen (i + 3) * gen i * gen (i + 1)
          = gen (i + 3) * (gen i * gen (i + 1) * gen (i + 3)) * (gen (i + 3))⁻¹ := by group
        _ = 1 := by rw [h0]; group
    · calc gen (i + 1) * gen (i + 3) * gen i
          = (gen i)⁻¹ * (gen i * gen (i + 1) * gen (i + 3)) * gen i := by group
        _ = 1 := by rw [h0]; group
  have hcyc_b : ∀ i : ZMod 7,
      bMat (i + 3) * bMat i * bMat (i + 1) = detPoly • 1 ∧
      bMat (i + 1) * bMat (i + 3) * bMat i = detPoly • 1 := by
    intro i
    have h0 := bMat_triRel i
    constructor
    · have hmul : (bMat (i + 3) * bMat i * bMat (i + 1)) * bMat (i + 3) =
          (detPoly • 1) * bMat (i + 3) := by
        calc (bMat (i + 3) * bMat i * bMat (i + 1)) * bMat (i + 3)
            = bMat (i + 3) * (bMat i * bMat (i + 1) * bMat (i + 3)) := by simp [Matrix.mul_assoc]
          _ = bMat (i + 3) * (detPoly • 1) := by rw [h0]
          _ = (detPoly • 1) * bMat (i + 3) := by simp
      have hadj := Matrix.mul_adjugate (bMat (i + 3))
      rw [bMat_det] at hadj
      have hcancel : detPoly • (bMat (i + 3) * bMat i * bMat (i + 1)) = detPoly • (detPoly • 1) := by
        calc detPoly • (bMat (i + 3) * bMat i * bMat (i + 1))
            = (bMat (i + 3) * bMat i * bMat (i + 1)) * (detPoly • 1) := by simp
          _ = (bMat (i + 3) * bMat i * bMat (i + 1)) * (bMat (i + 3) * (bMat (i + 3)).adjugate) := by rw [hadj]
          _ = ((bMat (i + 3) * bMat i * bMat (i + 1)) * bMat (i + 3)) * (bMat (i + 3)).adjugate := by simp only [Matrix.mul_assoc]
          _ = ((detPoly • 1) * bMat (i + 3)) * (bMat (i + 3)).adjugate := by rw [hmul]
          _ = (detPoly • 1) * (bMat (i + 3) * (bMat (i + 3)).adjugate) := by simp only [Matrix.mul_assoc]
          _ = detPoly • (detPoly • 1) := by rw [hadj]; simp
      refine Matrix.ext fun a b => ?_
      have := congr_fun (congr_fun hcancel a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ detPoly_ne_zero this
    · have hmul : bMat i * (bMat (i + 1) * bMat (i + 3) * bMat i) = bMat i * (detPoly • 1) := by
        calc bMat i * (bMat (i + 1) * bMat (i + 3) * bMat i)
            = (bMat i * bMat (i + 1) * bMat (i + 3)) * bMat i := by simp [Matrix.mul_assoc]
          _ = (detPoly • 1) * bMat i := by rw [h0]
          _ = bMat i * (detPoly • 1) := by simp
      have hadj := Matrix.adjugate_mul (bMat i)
      rw [bMat_det] at hadj
      have hcancel : detPoly • (bMat (i + 1) * bMat (i + 3) * bMat i) = detPoly • (detPoly • 1) := by
        calc detPoly • (bMat (i + 1) * bMat (i + 3) * bMat i)
            = (detPoly • 1) * (bMat (i + 1) * bMat (i + 3) * bMat i) := by simp
          _ = ((bMat i).adjugate * bMat i) * (bMat (i + 1) * bMat (i + 3) * bMat i) := by rw [hadj]
          _ = (bMat i).adjugate * (bMat i * (bMat (i + 1) * bMat (i + 3) * bMat i)) := by simp only [Matrix.mul_assoc]
          _ = (bMat i).adjugate * (bMat i * (detPoly • 1)) := by rw [hmul]
          _ = ((bMat i).adjugate * bMat i) * (detPoly • 1) := by simp only [Matrix.mul_assoc]
          _ = detPoly • (detPoly • 1) := by rw [hadj]; simp
      refine Matrix.ext fun a b => ?_
      have := congr_fun (congr_fun hcancel a) b
      simp only [Matrix.smul_apply, smul_eq_mul] at this
      exact mul_left_cancel₀ detPoly_ne_zero this
  have hmod7 : (∀ k : ZMod 7, (k + 6 : ZMod 7) + 1 = k) ∧
      (∀ k : ZMod 7, (k + 6 : ZMod 7) + 3 = k + 2) ∧
      (∀ k : ZMod 7, (k + 4 : ZMod 7) + 1 = k + 5) ∧
      (∀ k : ZMod 7, (k + 4 : ZMod 7) + 3 = k) := by decide
  rcases h with h1 | h2 | h4
  · have hr : r = k + 1 := eq_add_of_sub_eq' h1
    subst hr
    exact ⟨k + 3, (hcyc_g k).1, (hcyc_b k).1⟩
  · have hr : r = k + 2 := eq_add_of_sub_eq' h2
    subst hr
    refine ⟨k + 6, ?_, ?_⟩
    · have h0 := gen_triRel (k + 6); rwa [hmod7.1 k, hmod7.2.1 k] at h0
    · have h0 := bMat_triRel (k + 6); rwa [hmod7.1 k, hmod7.2.1 k] at h0
  · have hr : r = k + 4 := eq_add_of_sub_eq' h4
    subst hr
    refine ⟨k + 5, ?_, ?_⟩
    · have h0 := (hcyc_g (k + 4)).2; rwa [hmod7.2.2.1 k, hmod7.2.2.2 k] at h0
    · have h0 := (hcyc_b (k + 4)).2; rwa [hmod7.2.2.1 k, hmod7.2.2.2 k] at h0

/-! ### `X`-adic valuation and lattice normal form for injectivity -/

noncomputable def valX (p : R2) : ℕ := p.rootMultiplicity 0

lemma X_pow_dvd_valX (p : R2) : Polynomial.X ^ valX p ∣ p := by
  simpa [valX] using Polynomial.pow_rootMultiplicity_dvd p 0

lemma not_X_pow_succ_dvd_valX {p : R2} (hp : p ≠ 0) : ¬ Polynomial.X ^ (valX p + 1) ∣ p := by
  intro h
  have hle : valX p + 1 ≤ p.rootMultiplicity 0 :=
    (Polynomial.le_rootMultiplicity_iff hp).mpr (by simpa using h)
  change valX p + 1 ≤ valX p at hle
  omega

lemma valX_mul {p q : R2} (hp : p ≠ 0) (hq : q ≠ 0) : valX (p * q) = valX p + valX q := by
  simpa [valX] using Polynomial.rootMultiplicity_mul (mul_ne_zero hp hq)

lemma valX_pow {p : R2} (hp : p ≠ 0) (k : ℕ) : valX (p ^ k) = k * valX p := by
  induction k with
  | zero => simp [valX]
  | succ k ih =>
    rw [pow_succ, valX_mul (pow_ne_zero k hp) hp, ih]
    ring

lemma valX_X : valX (Polynomial.X : R2) = 1 := by
  have h1 : (Polynomial.X : R2) ^ 1 ∣ Polynomial.X := by simp
  have h2 : ¬ (Polynomial.X : R2) ^ 2 ∣ Polynomial.X := by
    rintro ⟨q, hq⟩
    have hdeg := congr_arg Polynomial.natDegree hq
    by_cases hq0 : q = 0
    · simp [hq0] at hq
    · rw [Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hq0] at hdeg
      simp at hdeg
      omega
  have hge : 1 ≤ valX Polynomial.X :=
    (Polynomial.le_rootMultiplicity_iff Polynomial.X_ne_zero).mpr (by simpa using h1)
  have hlt : valX Polynomial.X < 2 := by
    by_contra h
    push Not at h
    have hdvd : (Polynomial.X : R2) ^ 2 ∣ Polynomial.X :=
      dvd_trans (pow_dvd_pow Polynomial.X h) (X_pow_dvd_valX Polynomial.X)
    exact h2 hdvd
  omega

lemma valX_X_pow (k : ℕ) : valX ((Polynomial.X : R2) ^ k) = k := by
  rw [valX_pow Polynomial.X_ne_zero, valX_X, mul_one]

lemma zmod2_eq_one_iff : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0 := by decide

lemma valX_eq_zero_iff {p : R2} (hp : p ≠ 0) : valX p = 0 ↔ p.eval 0 = 1 := by
  rw [zmod2_eq_one_iff]
  constructor
  · intro h0 hev
    have hdvd : Polynomial.X ∣ p := by
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, hev]
    have hdvd' : (Polynomial.X - Polynomial.C 0) ^ 1 ∣ p := by
      rw [pow_one, Polynomial.C_0, sub_zero]; exact hdvd
    have hge : 1 ≤ p.rootMultiplicity 0 := (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd'
    change 1 ≤ valX p at hge
    omega
  · intro hev
    by_contra hne
    have h1 : 1 ≤ valX p := Nat.pos_of_ne_zero hne
    have hdvd : (Polynomial.X : R2) ^ 1 ∣ p :=
      dvd_trans (pow_dvd_pow (Polynomial.X : R2) h1) (X_pow_dvd_valX p)
    rw [pow_one] at hdvd
    have hr : p.eval 0 = 0 := by
      obtain ⟨q, rfl⟩ := hdvd
      simp
    exact hev hr

lemma valX_detPoly : valX detPoly = 1 := by
  have hfact : detPoly = Polynomial.X * (1 + Polynomial.X + Polynomial.X ^ 2) := by
    simp [detPoly]; ring
  have hq_eval : (1 + Polynomial.X + Polynomial.X ^ 2 : R2).eval 0 = 1 := by simp
  have hq_ne : (1 + Polynomial.X + Polynomial.X ^ 2 : R2) ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hq_eval; exact zero_ne_one hq_eval
  rw [hfact, valX_mul Polynomial.X_ne_zero hq_ne, valX_X, (valX_eq_zero_iff hq_ne).mpr hq_eval]

lemma X_pow_mul_divByMonic {p : R2} {k : ℕ} (h : Polynomial.X ^ k ∣ p) :
    Polynomial.X ^ k * (p /ₘ Polynomial.X ^ k) = p := by
  have hm : (Polynomial.X ^ k : R2).Monic := Polynomial.monic_X_pow k
  have hmod : p %ₘ Polynomial.X ^ k = 0 := (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr h
  have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X ^ k)
  rw [hmod, zero_add] at hdiv
  exact hdiv

/-- Matrices in `M₃(𝔽₂[X])` with nonzero determinant. -/
abbrev MatNZ := {M : Matrix (Fin 3) (Fin 3) R2 // M.det ≠ 0}

noncomputable def matNZ_one : MatNZ := ⟨1, by simp⟩

noncomputable def matNZ_mul (A B : MatNZ) : MatNZ :=
  ⟨A.1 * B.1, by rw [Matrix.det_mul]; exact mul_ne_zero A.2 B.2⟩

noncomputable def matNZ_b (i : ZMod 7) : MatNZ :=
  ⟨bMat i, by rw [bMat_det]; exact detPoly_ne_zero⟩

noncomputable def matNZ_adj (i : ZMod 7) : MatNZ :=
  ⟨(bMat i).adjugate, by
    rw [Matrix.det_adjugate, bMat_det]
    exact pow_ne_zero _ detPoly_ne_zero⟩

/-- Equivalence relation on `MatNZ` representing vertices `GL₃(K) / (Kˣ · GL₃(𝒪))`. -/
def LatRel (M₁ M₂ : MatNZ) : Prop :=
  ∃ (c₁ c₂ : R2) (U₁ U₂ : Matrix (Fin 3) (Fin 3) R2),
    c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ (U₁.det).eval 0 = 1 ∧ (U₂.det).eval 0 = 1 ∧
    c₁ • (M₁.1 * U₁) = c₂ • (M₂.1 * U₂)

lemma latRel_refl (M : MatNZ) : LatRel M M :=
  ⟨1, 1, 1, 1, one_ne_zero, one_ne_zero, by simp, by simp, rfl⟩

lemma latRel_symm {M₁ M₂ : MatNZ} (h : LatRel M₁ M₂) : LatRel M₂ M₁ := by
  obtain ⟨c₁, c₂, U₁, U₂, hc1, hc2, hU1, hU2, heq⟩ := h
  exact ⟨c₂, c₁, U₂, U₁, hc2, hc1, hU2, hU1, heq.symm⟩

lemma latRel_trans {M₁ M₂ M₃ : MatNZ} (h12 : LatRel M₁ M₂) (h23 : LatRel M₂ M₃) : LatRel M₁ M₃ := by
  obtain ⟨c₁, c₂, U₁, U₂, hc1, hc2, hU1, hU2, heq12⟩ := h12
  obtain ⟨c₂', c₃, U₂', U₃, hc2', hc3, hU2', hU3, heq23⟩ := h23
  refine ⟨c₁ * c₂', c₂ * U₂.det * c₃, U₁ * U₂.adjugate * U₂', U₃,
    mul_ne_zero hc1 hc2',
    mul_ne_zero (mul_ne_zero hc2 (by intro h0; rw [h0, Polynomial.eval_zero] at hU2; exact zero_ne_one hU2)) hc3,
    ?_, hU3, ?_⟩
  · simp [Matrix.det_mul, Matrix.det_adjugate, hU1, hU2, hU2']
  · calc (c₁ * c₂') • (M₁.1 * (U₁ * U₂.adjugate * U₂'))
        = c₂' • ((c₁ • (M₁.1 * U₁)) * (U₂.adjugate * U₂')) := by
          simp only [Matrix.mul_assoc, Matrix.smul_mul, smul_smul, mul_comm]
      _ = c₂' • ((c₂ • (M₂.1 * U₂)) * (U₂.adjugate * U₂')) := by rw [heq12]
      _ = (c₂ * U₂.det) • (c₂' • (M₂.1 * U₂')) := by
          have hadj : U₂ * U₂.adjugate = U₂.det • 1 := Matrix.mul_adjugate U₂
          calc c₂' • ((c₂ • (M₂.1 * U₂)) * (U₂.adjugate * U₂'))
              = (c₂' * c₂) • (M₂.1 * ((U₂ * U₂.adjugate) * U₂')) := by
                simp only [Matrix.mul_assoc, Matrix.smul_mul, smul_smul]
            _ = (c₂' * c₂) • (M₂.1 * ((U₂.det • (1 : Matrix (Fin 3) (Fin 3) R2)) * U₂')) := by rw [hadj]
            _ = (c₂ * U₂.det) • (c₂' • (M₂.1 * U₂')) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul]; ring_nf
      _ = (c₂ * U₂.det * c₃) • (M₃.1 * U₃) := by rw [heq23, smul_smul]

def LatSetoid : Setoid MatNZ where
  r := LatRel
  iseqv := ⟨latRel_refl, latRel_symm, latRel_trans⟩

abbrev Lat := Quotient LatSetoid

lemma latRel_mul_left (B : MatNZ) {M₁ M₂ : MatNZ} (h : LatRel M₁ M₂) :
    LatRel (matNZ_mul B M₁) (matNZ_mul B M₂) := by
  obtain ⟨c₁, c₂, U₁, U₂, hc1, hc2, hU1, hU2, heq⟩ := h
  refine ⟨c₁, c₂, U₁, U₂, hc1, hc2, hU1, hU2, ?_⟩
  simp only [matNZ_mul, Matrix.mul_assoc, ← Matrix.mul_smul, heq]

lemma latRel_smul_left {c : R2} (hc : c ≠ 0) (M : MatNZ) :
    LatRel ⟨c • M.1, by rw [Matrix.det_smul]; simp [Fintype.card_fin]; exact ⟨hc, M.2⟩⟩ M :=
  ⟨1, c, 1, 1, one_ne_zero, hc, by simp, by simp, by simp⟩

/-! ### Normalization and valuation `v1`, `normMat`, `N` -/

lemma matNZ_exists_ne_zero (M : MatNZ) : ∃ p : Fin 3 × Fin 3, M.1 p.1 p.2 ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : M.1 = 0 := Matrix.ext fun i j => h (i, j)
  exact M.2 (by rw [h0, Matrix.det_zero])

open Classical in
noncomputable def v1 (M : MatNZ) : ℕ :=
  (Finset.univ.filter (fun p : Fin 3 × Fin 3 => M.1 p.1 p.2 ≠ 0)).inf'
    (by
      obtain ⟨p, hp⟩ := matNZ_exists_ne_zero M
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
    (fun p => valX (M.1 p.1 p.2))

open Classical in
lemma v1_le_valX (M : MatNZ) (i j : Fin 3) (h : M.1 i j ≠ 0) : v1 M ≤ valX (M.1 i j) := by
  unfold v1
  exact Finset.inf'_le (fun p : Fin 3 × Fin 3 => valX (M.1 p.1 p.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), h⟩)

open Classical in
lemma exists_entry_valX_eq_v1 (M : MatNZ) :
    ∃ i j : Fin 3, M.1 i j ≠ 0 ∧ valX (M.1 i j) = v1 M := by
  unfold v1
  obtain ⟨⟨i, j⟩, hmem, heq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.univ.filter (fun p : Fin 3 × Fin 3 => M.1 p.1 p.2 ≠ 0))
    (by obtain ⟨p, hp⟩ := matNZ_exists_ne_zero M; exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
    (fun p : Fin 3 × Fin 3 => valX (M.1 p.1 p.2))
  exact ⟨i, j, (Finset.mem_filter.mp hmem).2, heq.symm⟩

lemma X_pow_v1_dvd (M : MatNZ) (i j : Fin 3) : Polynomial.X ^ v1 M ∣ M.1 i j := by
  by_cases h : M.1 i j = 0
  · rw [h]; exact dvd_zero _
  · exact dvd_trans (pow_dvd_pow Polynomial.X (v1_le_valX M i j h)) (X_pow_dvd_valX (M.1 i j))

lemma v1_eq_zero_iff (M : MatNZ) : v1 M = 0 ↔ M.1.map (Polynomial.eval 0) ≠ 0 := by
  constructor
  · intro hv hzero
    obtain ⟨i, j, hne, hval⟩ := exists_entry_valX_eq_v1 M
    rw [hv] at hval
    have hev1 : (M.1 i j).eval 0 = 1 := (valX_eq_zero_iff hne).mp hval
    have hev0 : (M.1 i j).eval 0 = 0 := by
      simpa [Matrix.map_apply] using congr_fun (congr_fun hzero i) j
    rw [hev0] at hev1
    exact zero_ne_one hev1
  · intro hne
    have ⟨i, j, hij⟩ : ∃ i j : Fin 3, (M.1 i j).eval 0 ≠ 0 := by
      by_contra h; push Not at h; apply hne; ext i j; simpa [Matrix.map_apply] using h i j
    have hij_ne : M.1 i j ≠ 0 := fun h0 => hij (by simp [h0])
    have hval0 : valX (M.1 i j) = 0 := (valX_eq_zero_iff hij_ne).mpr ((zmod2_eq_one_iff _).mpr hij)
    exact Nat.eq_zero_of_le_zero (hval0 ▸ v1_le_valX M i j hij_ne)

lemma le_v1_of_dvd (M : MatNZ) (k : ℕ) (h : ∀ i j, Polynomial.X ^ k ∣ M.1 i j) : k ≤ v1 M := by
  obtain ⟨i, j, hne, hval⟩ := exists_entry_valX_eq_v1 M
  rw [← hval]
  exact (Polynomial.le_rootMultiplicity_iff hne).mpr (by simpa using h i j)

noncomputable def normMat (M : MatNZ) : MatNZ :=
  ⟨Matrix.of fun i j => M.1 i j /ₘ (Polynomial.X : R2) ^ v1 M, by
    intro hzero
    have hscale : M.1 = ((Polynomial.X : R2) ^ v1 M) • Matrix.of (fun i j => M.1 i j /ₘ (Polynomial.X : R2) ^ v1 M) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
      exact (X_pow_mul_divByMonic (X_pow_v1_dvd M i j)).symm
    have hdet : M.1.det = 0 := by
      rw [hscale, Matrix.det_smul, hzero, mul_zero]
    exact M.2 hdet⟩

lemma normMat_scale (M : MatNZ) : M.1 = ((Polynomial.X : R2) ^ v1 M) • (normMat M).1 := by
  refine Matrix.ext fun i j => ?_
  simp only [normMat, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  exact (X_pow_mul_divByMonic (X_pow_v1_dvd M i j)).symm

lemma normMat_eval_zero_ne (M : MatNZ) : (normMat M).1.map (Polynomial.eval 0) ≠ 0 := by
  obtain ⟨i, j, hne, hval⟩ := exists_entry_valX_eq_v1 M
  intro hzero
  have hev0 : ((normMat M).1 i j).eval 0 = 0 := by
    simpa [Matrix.map_apply] using congr_fun (congr_fun hzero i) j
  have hdvd1 : Polynomial.X ∣ (normMat M).1 i j := by
    simpa using Polynomial.dvd_iff_isRoot.mpr hev0
  have hdvd_all : Polynomial.X ^ (v1 M + 1) ∣ M.1 i j := by
    have h1 := congr_fun (congr_fun (normMat_scale M) i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at h1
    rw [h1, pow_succ]
    exact mul_dvd_mul_left _ hdvd1
  rw [← hval] at hdvd_all
  exact not_X_pow_succ_dvd_valX hne hdvd_all

lemma v1_normMat (M : MatNZ) : v1 (normMat M) = 0 :=
  (v1_eq_zero_iff (normMat M)).mpr (normMat_eval_zero_ne M)

noncomputable def N_mat (M : MatNZ) : ℕ := valX (normMat M).1.det

lemma valX_det_eq (M : MatNZ) : valX M.1.det = 3 * v1 M + N_mat M := by
  have hscale := normMat_scale M
  have hdet : M.1.det = (Polynomial.X ^ v1 M) ^ 3 * (normMat M).1.det := by
    rw [hscale, Matrix.det_smul, Fintype.card_fin]
  rw [hdet, valX_mul (pow_ne_zero 3 (pow_ne_zero _ Polynomial.X_ne_zero)) (normMat M).2,
    ← pow_mul, mul_comm (v1 M) 3, valX_X_pow]
  rfl

lemma matrix_X_pow_smul_cancel {m₁ m₂ : ℕ} {A₁ A₂ : Matrix (Fin 3) (Fin 3) R2}
    (h1 : A₁.map (Polynomial.eval 0) ≠ 0) (h2 : A₂.map (Polynomial.eval 0) ≠ 0)
    (heq : ((Polynomial.X : R2) ^ m₁) • A₁ = ((Polynomial.X : R2) ^ m₂) • A₂) :
    m₁ = m₂ ∧ A₁ = A₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set d := m₂ - m₁
      have hpow : m₂ = m₁ + d := by omega
      rw [hpow, pow_add, mul_smul] at heq
      have hA1 : A₁ = ((Polynomial.X : R2) ^ d) • A₂ := by
        refine Matrix.ext fun i j => ?_
        have hEntry := congr_fun (congr_fun heq i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hEntry
        exact mul_left_cancel₀ (pow_ne_zero m₁ Polynomial.X_ne_zero) hEntry
      apply h1
      rw [hA1]
      refine Matrix.ext fun i j => ?_
      simp [Matrix.map_apply, zero_pow (by omega : d ≠ 0)]
    · set d := m₁ - m₂
      have hpow : m₁ = m₂ + d := by omega
      rw [hpow, pow_add, mul_smul] at heq
      have hA2 : A₂ = ((Polynomial.X : R2) ^ d) • A₁ := by
        refine Matrix.ext fun i j => ?_
        have hEntry := congr_fun (congr_fun heq i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at hEntry
        exact (mul_left_cancel₀ (pow_ne_zero m₂ Polynomial.X_ne_zero) hEntry).symm
      apply h2
      rw [hA2]
      refine Matrix.ext fun i j => ?_
      simp [Matrix.map_apply, zero_pow (by omega : d ≠ 0)]
  refine ⟨hm, ?_⟩
  rw [hm] at heq
  refine Matrix.ext fun i j => ?_
  have hEntry := congr_fun (congr_fun heq i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hEntry
  exact mul_left_cancel₀ (pow_ne_zero m₂ Polynomial.X_ne_zero) hEntry

lemma latRel_invariants {M₁ M₂ : MatNZ} (h : LatRel M₁ M₂) :
    N_mat M₁ = N_mat M₂ ∧
    ∃ (V₁ V₂ : Matrix (Fin 3) (Fin 3) (ZMod 2)),
      V₁.det = 1 ∧ V₂.det = 1 ∧
      (normMat M₁).1.map (Polynomial.eval 0) * V₁ =
      (normMat M₂).1.map (Polynomial.eval 0) * V₂ := by
  obtain ⟨c₁, c₂, U₁, U₂, hc1, hc2, hU1, hU2, heq⟩ := h
  set k₁ := valX c₁
  set k₂ := valX c₂
  set tc₁ := c₁ /ₘ Polynomial.X ^ k₁
  set tc₂ := c₂ /ₘ Polynomial.X ^ k₂
  have htc1 : c₁ = Polynomial.X ^ k₁ * tc₁ := (X_pow_mul_divByMonic (X_pow_dvd_valX c₁)).symm
  have htc2 : c₂ = Polynomial.X ^ k₂ * tc₂ := (X_pow_mul_divByMonic (X_pow_dvd_valX c₂)).symm
  have htc1_ev : tc₁.eval 0 = 1 := by
    rw [zmod2_eq_one_iff]
    intro hev
    have hd : Polynomial.X ∣ tc₁ := by simpa using Polynomial.dvd_iff_isRoot.mpr hev
    have hd' : Polynomial.X ^ (k₁ + 1) ∣ c₁ := by rw [htc1, pow_succ]; exact mul_dvd_mul_left _ hd
    exact not_X_pow_succ_dvd_valX hc1 hd'
  have htc2_ev : tc₂.eval 0 = 1 := by
    rw [zmod2_eq_one_iff]
    intro hev
    have hd : Polynomial.X ∣ tc₂ := by simpa using Polynomial.dvd_iff_isRoot.mpr hev
    have hd' : Polynomial.X ^ (k₂ + 1) ∣ c₂ := by rw [htc2, pow_succ]; exact mul_dvd_mul_left _ hd
    exact not_X_pow_succ_dvd_valX hc2 hd'
  set V₁ := U₁.map (Polynomial.eval 0)
  set V₂ := U₂.map (Polynomial.eval 0)
  have hV1 : V₁.det = 1 := by
    have := RingHom.map_det (Polynomial.evalRingHom 0) U₁
    simpa [V₁, RingHom.mapMatrix_apply, hU1] using this.symm
  have hV2 : V₂.det = 1 := by
    have := RingHom.map_det (Polynomial.evalRingHom 0) U₂
    simpa [V₂, RingHom.mapMatrix_apply, hU2] using this.symm
  -- Rewrite `heq` using `normMat_scale` and `htc1`, `htc2`
  set A₁ := tc₁ • ((normMat M₁).1 * U₁)
  set A₂ := tc₂ • ((normMat M₂).1 * U₂)
  have hA1_ev : A₁.map (Polynomial.eval 0) = (normMat M₁).1.map (Polynomial.eval 0) * V₁ := by
    ext i j
    simp [A₁, V₁, Matrix.map_apply, Matrix.mul_apply, htc1_ev, Polynomial.eval_finsetSum]
  have hA2_ev : A₂.map (Polynomial.eval 0) = (normMat M₂).1.map (Polynomial.eval 0) * V₂ := by
    ext i j
    simp [A₂, V₂, Matrix.map_apply, Matrix.mul_apply, htc2_ev, Polynomial.eval_finsetSum]
  have hA1_ne0 : A₁.map (Polynomial.eval 0) ≠ 0 := by
    rw [hA1_ev]
    intro h0
    have hinv : (normMat M₁).1.map (Polynomial.eval 0) = 0 := by
      have hadj := Matrix.mul_adjugate V₁
      rw [hV1, one_smul] at hadj
      calc (normMat M₁).1.map (Polynomial.eval 0)
          = (normMat M₁).1.map (Polynomial.eval 0) * (V₁ * V₁.adjugate) := by rw [hadj, mul_one]
        _ = ((normMat M₁).1.map (Polynomial.eval 0) * V₁) * V₁.adjugate := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    exact normMat_eval_zero_ne M₁ hinv
  have hA2_ne0 : A₂.map (Polynomial.eval 0) ≠ 0 := by
    rw [hA2_ev]
    intro h0
    have hinv : (normMat M₂).1.map (Polynomial.eval 0) = 0 := by
      have hadj := Matrix.mul_adjugate V₂
      rw [hV2, one_smul] at hadj
      calc (normMat M₂).1.map (Polynomial.eval 0)
          = (normMat M₂).1.map (Polynomial.eval 0) * (V₂ * V₂.adjugate) := by rw [hadj, mul_one]
        _ = ((normMat M₂).1.map (Polynomial.eval 0) * V₂) * V₂.adjugate := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [h0, Matrix.zero_mul]
    exact normMat_eval_zero_ne M₂ hinv
  have hscale_eq : ((Polynomial.X : R2) ^ (k₁ + v1 M₁)) • A₁ = ((Polynomial.X : R2) ^ (k₂ + v1 M₂)) • A₂ := by
    have lhs : c₁ • (M₁.1 * U₁) = ((Polynomial.X : R2) ^ (k₁ + v1 M₁)) • A₁ := by
      rw [htc1, normMat_scale M₁, Matrix.smul_mul, smul_smul, pow_add]
      change (Polynomial.X ^ k₁ * tc₁ * Polynomial.X ^ v1 M₁) • ((normMat M₁).1 * U₁) =
        (Polynomial.X ^ k₁ * Polynomial.X ^ v1 M₁) • (tc₁ • ((normMat M₁).1 * U₁))
      rw [smul_smul, mul_right_comm]
    have rhs : c₂ • (M₂.1 * U₂) = ((Polynomial.X : R2) ^ (k₂ + v1 M₂)) • A₂ := by
      rw [htc2, normMat_scale M₂, Matrix.smul_mul, smul_smul, pow_add]
      change (Polynomial.X ^ k₂ * tc₂ * Polynomial.X ^ v1 M₂) • ((normMat M₂).1 * U₂) =
        (Polynomial.X ^ k₂ * Polynomial.X ^ v1 M₂) • (tc₂ • ((normMat M₂).1 * U₂))
      rw [smul_smul, mul_right_comm]
    rw [← lhs, ← rhs, heq]
  have ⟨_, hA_eq⟩ := matrix_X_pow_smul_cancel hA1_ne0 hA2_ne0 hscale_eq
  refine ⟨?_, V₁, V₂, hV1, hV2, by rw [← hA1_ev, ← hA2_ev, hA_eq]⟩
  -- Deduce `N_mat M₁ = N_mat M₂` by taking `valX (det _)` of `A₁ = A₂`!
  have hdet_eq := congr_arg (fun M => valX M.det) hA_eq
  have htc1_ne : tc₁ ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at htc1_ev; exact zero_ne_one htc1_ev
  have htc2_ne : tc₂ ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at htc2_ev; exact zero_ne_one htc2_ev
  have hU1_ne : U₁.det ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hU1; exact zero_ne_one hU1
  have hU2_ne : U₂.det ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hU2; exact zero_ne_one hU2
  have hdet1 : valX A₁.det = N_mat M₁ := by
    simp only [A₁, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
    rw [valX_mul (pow_ne_zero 3 htc1_ne) (mul_ne_zero (normMat M₁).2 hU1_ne),
      valX_pow htc1_ne, (valX_eq_zero_iff htc1_ne).mpr htc1_ev,
      valX_mul (normMat M₁).2 hU1_ne, (valX_eq_zero_iff hU1_ne).mpr hU1]
    simp [N_mat]
  have hdet2 : valX A₂.det = N_mat M₂ := by
    simp only [A₂, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul]
    rw [valX_mul (pow_ne_zero 3 htc2_ne) (mul_ne_zero (normMat M₂).2 hU2_ne),
      valX_pow htc2_ne, (valX_eq_zero_iff htc2_ne).mpr htc2_ev,
      valX_mul (normMat M₂).2 hU2_ne, (valX_eq_zero_iff hU2_ne).mpr hU2]
    simp [N_mat]
  rw [hdet1, hdet2] at hdet_eq
  exact hdet_eq

noncomputable def N_lat : Lat → ℕ :=
  Quotient.lift N_mat fun _ _ h => (latRel_invariants h).1

noncomputable def actB (r : ZMod 7) : Lat → Lat :=
  Quotient.map (matNZ_mul (matNZ_b r)) fun _ _ h => latRel_mul_left (matNZ_b r) h

noncomputable def actAdj (r : ZMod 7) : Lat → Lat :=
  Quotient.map (matNZ_mul (matNZ_adj r)) fun _ _ h => latRel_mul_left (matNZ_adj r) h

lemma actB_actAdj (r : ZMod 7) (q : Lat) : actB r (actAdj r q) = q := by
  induction q using Quotient.inductionOn with
  | h M =>
    apply Quotient.sound
    change LatRel (matNZ_mul (matNZ_b r) (matNZ_mul (matNZ_adj r) M)) M
    have hmul : (matNZ_mul (matNZ_b r) (matNZ_mul (matNZ_adj r) M)).1 = detPoly • M.1 := by
      simp only [matNZ_mul, matNZ_b, matNZ_adj, ← Matrix.mul_assoc]
      have hadj := Matrix.mul_adjugate (bMat r)
      rw [bMat_det] at hadj
      rw [hadj, Matrix.smul_mul, one_mul]
    exact ⟨1, detPoly, 1, 1, one_ne_zero, detPoly_ne_zero, by simp, by simp, by simp [hmul]⟩

lemma actAdj_actB (r : ZMod 7) (q : Lat) : actAdj r (actB r q) = q := by
  induction q using Quotient.inductionOn with
  | h M =>
    apply Quotient.sound
    change LatRel (matNZ_mul (matNZ_adj r) (matNZ_mul (matNZ_b r) M)) M
    have hmul : (matNZ_mul (matNZ_adj r) (matNZ_mul (matNZ_b r) M)).1 = detPoly • M.1 := by
      simp only [matNZ_mul, matNZ_b, matNZ_adj, ← Matrix.mul_assoc]
      have hadj := Matrix.adjugate_mul (bMat r)
      rw [bMat_det] at hadj
      rw [hadj, Matrix.smul_mul, one_mul]
    exact ⟨1, detPoly, 1, 1, one_ne_zero, detPoly_ne_zero, by simp, by simp, by simp [hmul]⟩

lemma actB_triRel (k r m : ZMod 7)
    (h : bMat m * bMat k * bMat r = detPoly • (1 : Matrix (Fin 3) (Fin 3) R2)) (q : Lat) :
    actB m (actB k (actB r q)) = q := by
  induction q using Quotient.inductionOn with
  | h M =>
    apply Quotient.sound
    have hmul : (matNZ_mul (matNZ_b m) (matNZ_mul (matNZ_b k) (matNZ_mul (matNZ_b r) M))).1 =
        detPoly • M.1 := by
      simp only [matNZ_mul, matNZ_b, ← Matrix.mul_assoc, h, Matrix.smul_mul, one_mul]
    exact ⟨1, detPoly, 1, 1, one_ne_zero, detPoly_ne_zero, by simp, by simp, by simp [hmul]⟩

/-! ### Canonical step predicates on `Lat` -/

def IsRank1 (k : ZMod 7) : Lat → Prop :=
  Quotient.lift (fun M : MatNZ => B0 k * (normMat M).1.map (Polynomial.eval 0) = 0) fun M₁ M₂ h => by
    obtain ⟨_, V₁, V₂, hV1, hV2, heq⟩ := latRel_invariants h
    have hinv : ∀ (X V : Matrix (Fin 3) (Fin 3) (ZMod 2)), V.det = 1 → (X * V = 0 ↔ X = 0) := by
      intro X V hV
      constructor
      · intro hXV
        have hadj := Matrix.mul_adjugate V
        rw [hV, one_smul] at hadj
        calc X = X * (V * V.adjugate) := by rw [hadj, mul_one]
          _ = (X * V) * V.adjugate := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [hXV, Matrix.zero_mul]
      · intro hX; rw [hX, Matrix.zero_mul]
    apply propext
    calc (B0 k * (normMat M₁).1.map (Polynomial.eval 0) = 0)
        ↔ (B0 k * (normMat M₁).1.map (Polynomial.eval 0) * V₁ = 0) := (hinv _ V₁ hV1).symm
      _ ↔ (B0 k * ((normMat M₁).1.map (Polynomial.eval 0) * V₁) = 0) := by rw [Matrix.mul_assoc]
      _ ↔ (B0 k * ((normMat M₂).1.map (Polynomial.eval 0) * V₂) = 0) := by rw [heq]
      _ ↔ (B0 k * (normMat M₂).1.map (Polynomial.eval 0) * V₂ = 0) := by rw [Matrix.mul_assoc]
      _ ↔ (B0 k * (normMat M₂).1.map (Polynomial.eval 0) = 0) := hinv _ V₂ hV2

def IsRank2 (r : ZMod 7) : Lat → Prop :=
  Quotient.lift (fun M : MatNZ => (B0 r).adjugate * (normMat M).1.map (Polynomial.eval 0) = 0)
    fun M₁ M₂ h => by
      obtain ⟨_, V₁, V₂, hV1, hV2, heq⟩ := latRel_invariants h
      have hinv : ∀ (X V : Matrix (Fin 3) (Fin 3) (ZMod 2)), V.det = 1 → (X * V = 0 ↔ X = 0) := by
        intro X V hV
        constructor
        · intro hXV
          have hadj := Matrix.mul_adjugate V
          rw [hV, one_smul] at hadj
          calc X = X * (V * V.adjugate) := by rw [hadj, mul_one]
            _ = (X * V) * V.adjugate := by rw [Matrix.mul_assoc]
            _ = 0 := by rw [hXV, Matrix.zero_mul]
        · intro hX; rw [hX, Matrix.zero_mul]
      apply propext
      calc ((B0 r).adjugate * (normMat M₁).1.map (Polynomial.eval 0) = 0)
          ↔ ((B0 r).adjugate * (normMat M₁).1.map (Polynomial.eval 0) * V₁ = 0) := (hinv _ V₁ hV1).symm
        _ ↔ ((B0 r).adjugate * ((normMat M₁).1.map (Polynomial.eval 0) * V₁) = 0) := by rw [Matrix.mul_assoc]
        _ ↔ ((B0 r).adjugate * ((normMat M₂).1.map (Polynomial.eval 0) * V₂) = 0) := by rw [heq]
        _ ↔ ((B0 r).adjugate * (normMat M₂).1.map (Polynomial.eval 0) * V₂ = 0) := by rw [Matrix.mul_assoc]
        _ ↔ ((B0 r).adjugate * (normMat M₂).1.map (Polynomial.eval 0) = 0) := hinv _ V₂ hV2

lemma N_actB_of_isRank1 (k : ZMod 7) (q : Lat) (hk : IsRank1 k q) :
    N_lat (actB k q) + 2 = N_lat q := by
  induction q using Quotient.inductionOn with
  | h M =>
    change N_mat (matNZ_mul (matNZ_b k) M) + 2 = N_mat M
    have hlat : LatRel (matNZ_mul (matNZ_b k) M) (matNZ_mul (matNZ_b k) (normMat M)) :=
      latRel_mul_left _ ⟨1, Polynomial.X ^ v1 M, 1, 1, one_ne_zero, pow_ne_zero _ Polynomial.X_ne_zero,
        by simp, by simp, by simp [normMat_scale M]⟩
    rw [(latRel_invariants hlat).1]
    set P := matNZ_mul (matNZ_b k) (normMat M)
    have hP0 : P.1.map (Polynomial.eval 0) = 0 := by
      have hmap : P.1.map (Polynomial.eval 0) =
          (bMat k).map (Polynomial.eval 0) * (normMat M).1.map (Polynomial.eval 0) := by
        simpa [P, matNZ_mul, matNZ_b, RingHom.mapMatrix_apply] using
          RingHom.map_mul (Polynomial.evalRingHom 0).mapMatrix (bMat k) (normMat M).1
      rw [hmap, bMat_eval_zero]
      exact hk
    have hv1_ge : 1 ≤ v1 P := by
      apply le_v1_of_dvd P 1
      intro i j
      rw [pow_one]
      have hev : (P.1 i j).eval 0 = 0 := by
        simpa [Matrix.map_apply] using congr_fun (congr_fun hP0 i) j
      simpa using Polynomial.dvd_iff_isRoot.mpr hev
    have hv1_le : v1 P ≤ 1 := by
      by_contra h2
      push Not at h2
      have hdvd2 : ∀ i j, Polynomial.X ^ 2 ∣ P.1 i j := fun i j =>
        dvd_trans (pow_dvd_pow Polynomial.X h2) (X_pow_v1_dvd P i j)
      have hmul : (bMat k).adjugate * P.1 = detPoly • (normMat M).1 := by
        simp only [P, matNZ_mul, matNZ_b, ← Matrix.mul_assoc]
        have hadj := Matrix.adjugate_mul (bMat k)
        rw [bMat_det] at hadj
        rw [hadj, Matrix.smul_mul, one_mul]
      have hdiv_all : ∀ i j, Polynomial.X ^ 2 ∣ detPoly * (normMat M).1 i j := by
        intro i j
        have hij := congr_fun (congr_fun hmul i) j
        simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at hij
        rw [← hij]
        exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (hdvd2 t j) _
      apply normMat_eval_zero_ne M
      ext i j
      have hd := hdiv_all i j
      have hfact : detPoly = Polynomial.X * (1 + Polynomial.X + Polynomial.X ^ 2) := by
        simp [detPoly]; ring
      rw [hfact, pow_two, mul_assoc] at hd
      obtain ⟨q', hq'⟩ := hd
      have hcancel : (1 + Polynomial.X + Polynomial.X ^ 2) * (normMat M).1 i j = Polynomial.X * q' := by
        apply mul_left_cancel₀ Polynomial.X_ne_zero
        calc Polynomial.X * ((1 + Polynomial.X + Polynomial.X ^ 2) * (normMat M).1 i j)
            = Polynomial.X * Polynomial.X * q' := by
                have hq'' : Polynomial.X * ((1 + Polynomial.X + Polynomial.X ^ 2) * (normMat M).1 i j) =
                    Polynomial.X * Polynomial.X * q' := by simpa [pow_two] using hq'
                exact hq''
          _ = Polynomial.X * (Polynomial.X * q') := by ring
      have hev := congr_arg (Polynomial.eval 0) hcancel
      simpa [Matrix.map_apply] using hev
    have hv1_eq : v1 P = 1 := le_antisymm hv1_le hv1_ge
    have hdetP := valX_det_eq P
    rw [hv1_eq] at hdetP
    have hdetP' : valX P.1.det = 1 + N_mat M := by
      simp only [P, matNZ_mul, matNZ_b, Matrix.det_mul, bMat_det]
      rw [valX_mul detPoly_ne_zero (normMat M).2, valX_detPoly]
      rfl
    omega

lemma N_actB_of_not_isRank1 (r : ZMod 7) (q : Lat) (hr : ¬ IsRank1 r q) :
    N_lat (actB r q) = N_lat q + 1 := by
  induction q using Quotient.inductionOn with
  | h M =>
    change N_mat (matNZ_mul (matNZ_b r) M) = N_mat M + 1
    have hlat : LatRel (matNZ_mul (matNZ_b r) M) (matNZ_mul (matNZ_b r) (normMat M)) :=
      latRel_mul_left _ ⟨1, Polynomial.X ^ v1 M, 1, 1, one_ne_zero, pow_ne_zero _ Polynomial.X_ne_zero,
        by simp, by simp, by simp [normMat_scale M]⟩
    rw [(latRel_invariants hlat).1]
    set P := matNZ_mul (matNZ_b r) (normMat M)
    have hP0 : P.1.map (Polynomial.eval 0) ≠ 0 := by
      have hmap : P.1.map (Polynomial.eval 0) =
          (bMat r).map (Polynomial.eval 0) * (normMat M).1.map (Polynomial.eval 0) := by
        simpa [P, matNZ_mul, matNZ_b, RingHom.mapMatrix_apply] using
          RingHom.map_mul (Polynomial.evalRingHom 0).mapMatrix (bMat r) (normMat M).1
      rw [hmap, bMat_eval_zero]
      exact hr
    have hv1_eq : v1 P = 0 := (v1_eq_zero_iff P).mpr hP0
    have hdetP := valX_det_eq P
    rw [hv1_eq, mul_zero, zero_add] at hdetP
    have hdetP' : valX P.1.det = 1 + N_mat M := by
      simp only [P, matNZ_mul, matNZ_b, Matrix.det_mul, bMat_det]
      rw [valX_mul detPoly_ne_zero (normMat M).2, valX_detPoly]
      rfl
    omega

lemma N_actAdj_lt_of_isRank2 (r : ZMod 7) (q : Lat) (hr : IsRank2 r q) :
    N_lat (actAdj r q) < N_lat q := by
  induction q using Quotient.inductionOn with
  | h M =>
    change N_mat (matNZ_mul (matNZ_adj r) M) < N_mat M
    have hlat : LatRel (matNZ_mul (matNZ_adj r) M) (matNZ_mul (matNZ_adj r) (normMat M)) :=
      latRel_mul_left _ ⟨1, Polynomial.X ^ v1 M, 1, 1, one_ne_zero, pow_ne_zero _ Polynomial.X_ne_zero,
        by simp, by simp, by simp [normMat_scale M]⟩
    rw [(latRel_invariants hlat).1]
    set P := matNZ_mul (matNZ_adj r) (normMat M)
    have hP0 : P.1.map (Polynomial.eval 0) = 0 := by
      have hmap : P.1.map (Polynomial.eval 0) =
          (bMat r).adjugate.map (Polynomial.eval 0) * (normMat M).1.map (Polynomial.eval 0) := by
        simpa [P, matNZ_mul, matNZ_adj, RingHom.mapMatrix_apply] using
          RingHom.map_mul (Polynomial.evalRingHom 0).mapMatrix (bMat r).adjugate (normMat M).1
      have hadj_map : (bMat r).adjugate.map (Polynomial.eval 0) = (B0 r).adjugate := by
        rw [← bMat_eval_zero r]
        exact RingHom.map_adjugate (Polynomial.evalRingHom 0) (bMat r)
      rw [hmap, hadj_map]
      exact hr
    have hv1_ge : 1 ≤ v1 P := by
      apply le_v1_of_dvd P 1
      intro i j
      rw [pow_one]
      have hev : (P.1 i j).eval 0 = 0 := by
        simpa [Matrix.map_apply] using congr_fun (congr_fun hP0 i) j
      simpa using Polynomial.dvd_iff_isRoot.mpr hev
    have hdetP := valX_det_eq P
    have hdetP' : valX P.1.det = 2 + N_mat M := by
      simp only [P, matNZ_mul, matNZ_adj, Matrix.det_mul, Matrix.det_adjugate, bMat_det]
      rw [valX_mul (pow_ne_zero _ detPoly_ne_zero) (normMat M).2, valX_pow detPoly_ne_zero, valX_detPoly]
      simp [N_mat]
    omega

lemma isRank1_unique (q : Lat) {k₁ k₂ : ZMod 7} (h1 : IsRank1 k₁ q) (h2 : IsRank1 k₂ q) :
    k₁ = k₂ := by
  induction q using Quotient.inductionOn with
  | h M => exact B0_rank1_unique _ (normMat_eval_zero_ne M) k₁ k₂ h1 h2

lemma isRank2_exists_unique (q : Lat) (hN : 0 < N_lat q) (h1 : ∀ k : ZMod 7, ¬ IsRank1 k q) :
    ∃! r : ZMod 7, IsRank2 r q := by
  induction q using Quotient.inductionOn with
  | h M =>
    have hdet0 : ((normMat M).1.map (Polynomial.eval 0)).det = 0 := by
      have hmap : ((normMat M).1.map (Polynomial.eval 0)).det = (normMat M).1.det.eval 0 := by
        simpa [RingHom.mapMatrix_apply] using (RingHom.map_det (Polynomial.evalRingHom 0) (normMat M).1).symm
      rw [hmap]
      by_contra hne
      have hev1 : (normMat M).1.det.eval 0 = 1 := (zmod2_eq_one_iff _).mpr hne
      have hval0 : N_mat M = 0 := (valX_eq_zero_iff (normMat M).2).mpr hev1
      change 0 < N_mat M at hN
      omega
    exact B0_rank2_exists_unique _ (normMat_eval_zero_ne M) hdet0 h1

/-! ### Strong recursion for `psi : Lat → Gamma` and the equivariance theorem -/

open Classical in
noncomputable def psi : Lat → Gamma := fun q =>
  if hN : N_lat q = 0 then
    1
  else
    if h1 : ∃ k : ZMod 7, IsRank1 k q then
      let k := Classical.choose h1
      have _ : N_lat (actB k q) < N_lat q := by
        have := N_actB_of_isRank1 k q (Classical.choose_spec h1)
        omega
      (gen k)⁻¹ * psi (actB k q)
    else
      have h2 : ∃! r : ZMod 7, IsRank2 r q :=
        isRank2_exists_unique q (Nat.pos_of_ne_zero hN) (fun k hk => h1 ⟨k, hk⟩)
      let r := Classical.choose h2.exists
      have _ : N_lat (actAdj r q) < N_lat q :=
        N_actAdj_lt_of_isRank2 r q (Classical.choose_spec h2.exists)
      gen r * psi (actAdj r q)
termination_by q => N_lat q

lemma psi_of_N_zero {q : Lat} (hN : N_lat q = 0) : psi q = 1 := by
  rw [psi, dif_pos hN]

open Classical in
lemma psi_of_isRank1 {q : Lat} {k : ZMod 7} (hk : IsRank1 k q) :
    psi q = (gen k)⁻¹ * psi (actB k q) := by
  have hNpos : N_lat q ≠ 0 := by
    have := N_actB_of_isRank1 k q hk
    omega
  rw [psi, dif_neg hNpos]
  have h1 : ∃ k' : ZMod 7, IsRank1 k' q := ⟨k, hk⟩
  rw [dif_pos h1]
  have huniq : Classical.choose h1 = k := isRank1_unique q (Classical.choose_spec h1) hk
  dsimp only
  rw [huniq]

open Classical in
lemma psi_of_isRank2 {q : Lat} {r : ZMod 7} (hN : 0 < N_lat q)
    (hno1 : ∀ k : ZMod 7, ¬ IsRank1 k q) (hr : IsRank2 r q) :
    psi q = gen r * psi (actAdj r q) := by
  rw [psi, dif_neg (Nat.ne_of_gt hN)]
  have hnot1 : ¬ ∃ k : ZMod 7, IsRank1 k q := fun ⟨k, hk⟩ => hno1 k hk
  rw [dif_neg hnot1]
  dsimp only
  have h2 := isRank2_exists_unique q hN hno1
  have huniq : Classical.choose h2.exists = r :=
    h2.unique (Classical.choose_spec h2.exists) hr
  exact congr_arg (fun r' => gen r' * psi (actAdj r' q)) huniq

/-- Main equivariance theorem: `psi (actB r q) = gen r * psi q` for all `q : Lat` and `r : ZMod 7`. -/
theorem psi_actB : ∀ n : ℕ, ∀ q : Lat, N_lat q = n → ∀ r : ZMod 7,
    psi (actB r q) = gen r * psi q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q hNq r
    by_cases h1 : IsRank1 r q
    · -- Case A: `B0 r * M0 = 0`, so `psi q = (gen r)⁻¹ * psi (actB r q)`!
      rw [psi_of_isRank1 h1]
      group
    · -- Case B: `B0 r * M0 ≠ 0`, so `N_lat (actB r q) = N_lat q + 1 > 0`.
      have hN_br : N_lat (actB r q) = n + 1 := by
        rw [N_actB_of_not_isRank1 r q h1, hNq]
      by_cases h1' : ∃ k : ZMod 7, IsRank1 k (actB r q)
      · -- Subcase B2: `actB r q` has rank 1 with index `k`!
        obtain ⟨k, hk⟩ := h1'
        rw [psi_of_isRank1 hk]
        -- Extract `r - k ∈ {1, 2, 4}` from `B0_incidence`
        have hinc : r - k = 1 ∨ r - k = 2 ∨ r - k = 4 := by
          induction q using Quotient.inductionOn with
          | h M =>
            have hlat : LatRel (matNZ_mul (matNZ_b r) M) (matNZ_mul (matNZ_b r) (normMat M)) :=
              latRel_mul_left _ ⟨1, Polynomial.X ^ v1 M, 1, 1, one_ne_zero,
                pow_ne_zero _ Polynomial.X_ne_zero, by simp, by simp, by simp [normMat_scale M]⟩
            set P := matNZ_mul (matNZ_b r) (normMat M)
            have hP_ev : P.1.map (Polynomial.eval 0) =
                B0 r * (normMat M).1.map (Polynomial.eval 0) := by
              have hmap := RingHom.map_mul (Polynomial.evalRingHom 0).mapMatrix (bMat r) (normMat M).1
              simpa [P, matNZ_mul, matNZ_b, RingHom.mapMatrix_apply, bMat_eval_zero] using hmap
            have hP_ne : P.1.map (Polynomial.eval 0) ≠ 0 := by rw [hP_ev]; exact h1
            have hvP0 : v1 P = 0 := (v1_eq_zero_iff P).mpr hP_ne
            have hnormP : (normMat P).1 = P.1 := by
              have hs := normMat_scale P
              rw [hvP0, pow_zero, one_smul] at hs
              exact hs.symm
            have hkP : IsRank1 k ⟦P⟧ := by
              have heq : (⟦matNZ_mul (matNZ_b r) M⟧ : Lat) = ⟦P⟧ := Quotient.sound hlat
              rwa [← heq]
            have hk_eq : B0 k * (B0 r * (normMat M).1.map (Polynomial.eval 0)) = 0 := by
              change B0 k * (normMat P).1.map (Polynomial.eval 0) = 0 at hkP
              rwa [hnormP, hP_ev] at hkP
            exact B0_incidence k r _ h1 hk_eq
        obtain ⟨m, hgm, hbm⟩ := bMat_triRel_cyclic k r hinc
        set q'' := actB k (actB r q)
        have hNq'' : N_lat q'' + 2 = n + 1 := by
          have hstep := N_actB_of_isRank1 k (actB r q) hk
          change N_lat q'' + 2 = N_lat (actB r q) at hstep
          omega
        have hlt : N_lat q'' < n := by omega
        have hact_m : actB m q'' = q := actB_triRel k r m hbm q
        have hih := ih (N_lat q'') hlt q'' rfl m
        rw [hact_m] at hih
        -- `psi q = gen m * psi q''`, and `gen m * gen k * gen r = 1`!
        have hq'' : psi q'' = (gen m)⁻¹ * psi q := by
          rw [hih]; group
        rw [hq'', ← mul_assoc]
        have hgr : (gen k)⁻¹ * (gen m)⁻¹ = gen r := by
          calc (gen k)⁻¹ * (gen m)⁻¹
              = (gen k)⁻¹ * (gen m)⁻¹ * (gen m * gen k * gen r) := by rw [hgm, mul_one]
            _ = gen r := by group
        rw [hgr]
      · -- Subcase B1: `actB r q` has rank 2 with unique index `r`!
        push Not at h1'
        have hr2 : IsRank2 r (actB r q) := by
          induction q using Quotient.inductionOn with
          | h M =>
            have hlat : LatRel (matNZ_mul (matNZ_b r) M) (matNZ_mul (matNZ_b r) (normMat M)) :=
              latRel_mul_left _ ⟨1, Polynomial.X ^ v1 M, 1, 1, one_ne_zero,
                pow_ne_zero _ Polynomial.X_ne_zero, by simp, by simp, by simp [normMat_scale M]⟩
            set P := matNZ_mul (matNZ_b r) (normMat M)
            have heq : (⟦matNZ_mul (matNZ_b r) M⟧ : Lat) = ⟦P⟧ := Quotient.sound hlat
            change IsRank2 r ⟦matNZ_mul (matNZ_b r) M⟧
            rw [heq]
            change (B0 r).adjugate * (normMat P).1.map (Polynomial.eval 0) = 0
            have hP_ev : P.1.map (Polynomial.eval 0) =
                B0 r * (normMat M).1.map (Polynomial.eval 0) := by
              have hmap := RingHom.map_mul (Polynomial.evalRingHom 0).mapMatrix (bMat r) (normMat M).1
              simpa [P, matNZ_mul, matNZ_b, RingHom.mapMatrix_apply, bMat_eval_zero] using hmap
            have hP_ne : P.1.map (Polynomial.eval 0) ≠ 0 := by rw [hP_ev]; exact h1
            have hvP0 : v1 P = 0 := (v1_eq_zero_iff P).mpr hP_ne
            have hnormP : (normMat P).1 = P.1 := by
              have hs := normMat_scale P
              rw [hvP0, pow_zero, one_smul] at hs
              exact hs.symm
            rw [hnormP, hP_ev, ← Matrix.mul_assoc, Matrix.adjugate_mul, B0_det, zero_smul,
              Matrix.zero_mul]
        rw [psi_of_isRank2 (by omega) h1' hr2, actAdj_actB]

lemma psi_actB' (r : ZMod 7) (q : Lat) : psi (actB r q) = gen r * psi q :=
  psi_actB (N_lat q) q rfl r

lemma psi_actAdj (r : ZMod 7) (q : Lat) : psi (actAdj r q) = (gen r)⁻¹ * psi q := by
  have h := psi_actB' r (actAdj r q)
  rw [actB_actAdj] at h
  rw [h]; group

/-! ### `PGL3 R`, homomorphism `phi : Gamma →* PGL3 LocA`, injectivity, infiniteness, residual finiteness -/

def scalarSub (R : Type*) [CommRing R] : Subgroup (Matrix.GeneralLinearGroup (Fin 3) R) :=
  MonoidHom.range (Units.map (Matrix.scalar (Fin 3) : R →+* Matrix (Fin 3) (Fin 3) R).toMonoidHom)

instance scalarSub_normal (R : Type*) [CommRing R] : (scalarSub R).Normal := by
  constructor
  intro a ha g
  obtain ⟨u, rfl⟩ := ha
  refine ⟨u, ?_⟩
  apply Units.ext
  change Matrix.diagonal (fun _ : Fin 3 => (u : R)) =
    (g : Matrix (Fin 3) (Fin 3) R) * Matrix.diagonal (fun _ : Fin 3 => (u : R)) *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R)
  have hcomm : Matrix.diagonal (fun _ : Fin 3 => (u : R)) * (g : Matrix (Fin 3) (Fin 3) R) =
      (g : Matrix (Fin 3) (Fin 3) R) * Matrix.diagonal (fun _ : Fin 3 => (u : R)) := by
    ext r c; simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  rw [← hcomm, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

abbrev PGL3 (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin 3) R ⧸ scalarSub R

/-- Induced map `PGL3 R →* PGL3 S` from a ring homomorphism `f : R →+* S`. -/
def mapPGL3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : PGL3 R →* PGL3 S :=
  QuotientGroup.map (scalarSub R) (scalarSub S) (Matrix.GeneralLinearGroup.map f) (by
    rintro _ ⟨u, rfl⟩
    refine ⟨Units.map f.toMonoidHom u, ?_⟩
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    change Matrix.diagonal (fun _ : Fin 3 => f (u : R)) i j =
      f (Matrix.diagonal (fun _ : Fin 3 => (u : R)) i j)
    by_cases h : i = j <;> simp [Matrix.diagonal, h])

abbrev LocA := Localization.Away detPoly

noncomputable def glOfIsUnit {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (h : IsUnit M.det) : Matrix.GeneralLinearGroup (Fin 3) R :=
  Matrix.nonsingInvUnit M h

lemma glOfIsUnit_val {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    (h : IsUnit M.det) :
    ((glOfIsUnit M h : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = M := rfl

noncomputable def bGL (i : ZMod 7) : Matrix.GeneralLinearGroup (Fin 3) LocA :=
  glOfIsUnit ((bMat i).map (algebraMap R2 LocA)) (by
    have hmap := RingHom.map_det (algebraMap R2 LocA) (bMat i)
    rw [RingHom.mapMatrix_apply] at hmap
    rw [← hmap, bMat_det]
    exact IsLocalization.Away.algebraMap_isUnit detPoly)

lemma bGL_triRel :
    ∀ r ∈ triRel, FreeGroup.lift (fun i : ZMod 7 => (QuotientGroup.mk (bGL i) : PGL3 LocA)) r = 1 := by
  rintro r ⟨i, rfl⟩
  simp only [map_mul, FreeGroup.lift_apply_of, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  have hu : IsUnit (algebraMap R2 LocA detPoly) := IsLocalization.Away.algebraMap_isUnit detPoly
  refine ⟨hu.unit, ?_⟩
  apply Units.ext
  refine Matrix.ext fun a b => ?_
  have hmul : ((bGL i * bGL (i + 1) * bGL (i + 3) : Matrix.GeneralLinearGroup (Fin 3) LocA) :
      Matrix (Fin 3) (Fin 3) LocA) =
      (bMat i * bMat (i + 1) * bMat (i + 3)).map (algebraMap R2 LocA) := by
    simp only [Units.val_mul, bGL, glOfIsUnit_val, Matrix.map_mul]
  change Matrix.diagonal (fun _ : Fin 3 => (hu.unit : LocA)) a b =
    ((bGL i * bGL (i + 1) * bGL (i + 3) : Matrix.GeneralLinearGroup (Fin 3) LocA) :
      Matrix (Fin 3) (Fin 3) LocA) a b
  rw [hmul, bMat_triRel]
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, IsUnit.unit_spec]
  by_cases h : a = b <;> simp [Matrix.diagonal, Matrix.one_apply, h]

noncomputable def phi : Gamma →* PGL3 LocA :=
  PresentedGroup.toGroup bGL_triRel

lemma phi_gen (i : ZMod 7) : phi (gen i) = QuotientGroup.mk (bGL i) :=
  PresentedGroup.toGroup.of bGL_triRel

lemma N_mat_one : N_mat matNZ_one = 0 := by
  have hv0 : v1 matNZ_one = 0 := (v1_eq_zero_iff matNZ_one).mpr (by
    intro h0
    have := congr_fun (congr_fun h0 0) 0
    simp [matNZ_one, Matrix.map_apply] at this)
  have hd := valX_det_eq matNZ_one
  rw [hv0, mul_zero, zero_add] at hd
  have h1 : valX (1 : R2) = 0 := (valX_eq_zero_iff one_ne_zero).mpr Polynomial.eval_one
  simpa [matNZ_one, h1] using hd.symm

lemma psi_one : psi ⟦matNZ_one⟧ = 1 :=
  psi_of_N_zero N_mat_one

/-- Every `g : Gamma` is represented simultaneously in `Lat` (equivariantly!) and in `PGL3 LocA`
by some `M : MatNZ` whose determinant is a power of `detPoly`. -/
lemma exists_rep_mat (g : Gamma) :
    ∃ (M : MatNZ) (e : ℕ), M.1.det = detPoly ^ e ∧
      (∀ N : MatNZ, psi ⟦matNZ_mul M N⟧ = g * psi ⟦N⟧) ∧
      ∃ h : IsUnit (M.1.map (algebraMap R2 LocA)).det,
        phi g = QuotientGroup.mk (glOfIsUnit (M.1.map (algebraMap R2 LocA)) h) := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective triRel g
  induction w using FreeGroup.induction_on with
  | C1 =>
    refine ⟨matNZ_one, 0, by simp [matNZ_one], fun N => ?_, by simp [matNZ_one], ?_⟩
    · have hmul : matNZ_mul matNZ_one N = N := by apply Subtype.ext; simp [matNZ_mul, matNZ_one]
      rw [hmul, map_one, one_mul]
    · rw [map_one, map_one]
      symm
      rw [QuotientGroup.eq_one_iff]
      refine ⟨1, ?_⟩
      apply Units.ext
      refine Matrix.ext fun a b => ?_
      change Matrix.diagonal (fun _ : Fin 3 => (1 : LocA)) a b =
        algebraMap R2 LocA ((1 : Matrix (Fin 3) (Fin 3) R2) a b)
      by_cases h : a = b <;> simp [Matrix.diagonal, Matrix.one_apply, h]
  | of i =>
    have hbu : IsUnit ((matNZ_b i).1.map (algebraMap R2 LocA)).det := by
      have hmap := RingHom.map_det (algebraMap R2 LocA) (bMat i)
      rw [RingHom.mapMatrix_apply] at hmap
      rw [matNZ_b, ← hmap, bMat_det]
      exact IsLocalization.Away.algebraMap_isUnit detPoly
    refine ⟨matNZ_b i, 1, by simp [matNZ_b, bMat_det], fun N => ?_, hbu, ?_⟩
    · exact psi_actB' i ⟦N⟧
    · exact phi_gen i
  | inv_of i =>
    have hadj_u : IsUnit ((matNZ_adj i).1.map (algebraMap R2 LocA)).det := by
      have hmap := RingHom.map_det (algebraMap R2 LocA) (bMat i).adjugate
      rw [RingHom.mapMatrix_apply] at hmap
      rw [matNZ_adj, ← hmap, Matrix.det_adjugate, bMat_det, map_pow]
      exact (IsLocalization.Away.algebraMap_isUnit detPoly).pow _
    refine ⟨matNZ_adj i, 2, by simp [matNZ_adj, Matrix.det_adjugate, bMat_det], fun N => ?_,
      hadj_u, ?_⟩
    · rw [map_inv]
      exact psi_actAdj i ⟦N⟧
    · rw [map_inv, map_inv]
      have hof : phi (PresentedGroup.mk triRel (FreeGroup.of i)) = QuotientGroup.mk (bGL i) :=
        phi_gen i
      rw [hof, ← QuotientGroup.mk_inv, QuotientGroup.eq]
      have hu : IsUnit (algebraMap R2 LocA detPoly) := IsLocalization.Away.algebraMap_isUnit detPoly
      refine ⟨hu.unit, ?_⟩
      apply Units.ext
      refine Matrix.ext fun a b => ?_
      rw [inv_inv]
      have hmul : ((bGL i * glOfIsUnit ((matNZ_adj i).1.map (algebraMap R2 LocA)) hadj_u :
          Matrix.GeneralLinearGroup (Fin 3) LocA) : Matrix (Fin 3) (Fin 3) LocA) =
          (bMat i * (bMat i).adjugate).map (algebraMap R2 LocA) := by
        simp only [Units.val_mul, bGL, glOfIsUnit_val, matNZ_adj, Matrix.map_mul]
      change Matrix.diagonal (fun _ : Fin 3 => (hu.unit : LocA)) a b =
        ((bGL i * glOfIsUnit ((matNZ_adj i).1.map (algebraMap R2 LocA)) hadj_u :
          Matrix.GeneralLinearGroup (Fin 3) LocA) : Matrix (Fin 3) (Fin 3) LocA) a b
      rw [hmul, Matrix.mul_adjugate, bMat_det]
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, IsUnit.unit_spec]
      by_cases h : a = b <;> simp [Matrix.diagonal, Matrix.one_apply, h]
  | mul x y ihx ihy =>
    obtain ⟨Mx, ex, hdetx, hpsix, hux, hphix⟩ := ihx
    obtain ⟨My, ey, hdety, hpsiy, huy, hphiy⟩ := ihy
    have hmul_u : IsUnit ((matNZ_mul Mx My).1.map (algebraMap R2 LocA)).det := by
      rw [matNZ_mul, Matrix.map_mul, Matrix.det_mul]
      exact hux.mul huy
    refine ⟨matNZ_mul Mx My, ex + ey, ?_, fun N => ?_, hmul_u, ?_⟩
    · simp [matNZ_mul, Matrix.det_mul, hdetx, hdety, pow_add]
    · have hassoc : matNZ_mul (matNZ_mul Mx My) N = matNZ_mul Mx (matNZ_mul My N) := by
        apply Subtype.ext; simp [matNZ_mul, Matrix.mul_assoc]
      rw [hassoc, hpsix, hpsiy, map_mul, mul_assoc]
    · rw [map_mul, map_mul, hphix, hphiy, ← QuotientGroup.mk_mul]
      congr 1
      apply Units.ext
      change Mx.1.map (algebraMap R2 LocA) * My.1.map (algebraMap R2 LocA) =
        (Mx.1 * My.1).map (algebraMap R2 LocA)
      exact (RingHom.map_mul (algebraMap R2 LocA).mapMatrix Mx.1 My.1).symm

/-- Helper: `algebraMap R2 LocA` is injective because `detPoly` is not a zero-divisor. -/
lemma algebraMap_locA_injective : Function.Injective (algebraMap R2 LocA) :=
  @IsLocalization.injective R2 _ (Submonoid.powers detPoly) LocA _ _ _ (by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero k detPoly_ne_zero))

lemma locA_nontrivial : Nontrivial LocA :=
  algebraMap_locA_injective.nontrivial

/-- The homomorphism `phi : Gamma →* PGL3 LocA` is injective! -/
theorem phi_injective : Function.Injective phi := by
  haveI : Nontrivial LocA := locA_nontrivial
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨M, e, _, hpsi, hu, hphi⟩ := exists_rep_mat g
  rw [hphi, QuotientGroup.eq_one_iff] at hg
  obtain ⟨u, hu_eq⟩ := hg
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha_eq⟩ := IsLocalization.surj (Submonoid.powers detPoly) (u : LocA)
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha_eq
    have hdu : IsUnit (algebraMap R2 LocA (detPoly ^ m)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit detPoly).pow m
    have ha_eq' : (u : LocA) * algebraMap R2 LocA (detPoly ^ m) = 0 := ha_eq
    exact u.ne_zero (hdu.mul_left_eq_zero.mp ha_eq')
  have hentry : ∀ i j : Fin 3,
      algebraMap R2 LocA (detPoly ^ m * M.1 i j) =
      algebraMap R2 LocA (a * (1 : Matrix (Fin 3) (Fin 3) R2) i j) := by
    intro i j
    have hval := congr_arg (fun x : Matrix.GeneralLinearGroup (Fin 3) LocA =>
      (x : Matrix (Fin 3) (Fin 3) LocA)) hu_eq
    have hij := congr_fun (congr_fun hval i) j
    change Matrix.diagonal (fun _ : Fin 3 => (u : LocA)) i j = algebraMap R2 LocA (M.1 i j) at hij
    rw [map_mul, map_mul, ← hij]
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, mul_one]
      rw [mul_comm]; exact ha_eq
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hM_eq : (detPoly ^ m) • M.1 = a • (1 : Matrix (Fin 3) (Fin 3) R2) :=
    Matrix.ext fun i j => algebraMap_locA_injective (by
      simpa [Matrix.smul_apply, smul_eq_mul] using hentry i j)
  have hlat : LatRel M matNZ_one :=
    ⟨detPoly ^ m, a, 1, 1, pow_ne_zero m detPoly_ne_zero, ha_ne, by simp, by simp, by
      simpa [matNZ_one] using hM_eq⟩
  have hq : (⟦M⟧ : Lat) = ⟦matNZ_one⟧ := Quotient.sound hlat
  have hM1 : matNZ_mul M matNZ_one = M := by apply Subtype.ext; simp [matNZ_mul, matNZ_one]
  have h1 := hpsi matNZ_one
  rw [hM1, hq, psi_one, mul_one] at h1
  exact h1.symm

/-- `Gamma` is infinite: `N_lat` separates all powers `gen 0 ^ k` (`k : ℕ`). -/
theorem gamma_infinite : Infinite Gamma := by
  haveI : Nontrivial LocA := locA_nontrivial
  have hN_pow : ∀ k : ℕ, N_mat ⟨bMat 0 ^ k, by
      rw [Matrix.det_pow, bMat_det]; exact pow_ne_zero k detPoly_ne_zero⟩ = k := by
    intro k
    set M : MatNZ := ⟨bMat 0 ^ k, by rw [Matrix.det_pow, bMat_det]; exact pow_ne_zero k detPoly_ne_zero⟩
    have hmap : M.1.map (Polynomial.eval 0) = B0 0 ^ k := by
      have := RingHom.map_pow (Polynomial.evalRingHom 0).mapMatrix (bMat 0) k
      simpa [M, RingHom.mapMatrix_apply, bMat_eval_zero] using this
    have hv0 : v1 M = 0 := (v1_eq_zero_iff M).mpr (by rw [hmap]; exact B0_zero_pow_ne_zero k)
    have hd := valX_det_eq M
    rw [hv0, mul_zero, zero_add] at hd
    have hdet : valX M.1.det = k := by
      simp only [M, Matrix.det_pow, bMat_det]
      rw [valX_pow detPoly_ne_zero, valX_detPoly, mul_one]
    omega
  apply Infinite.of_injective (fun k : ℕ => gen 0 ^ k)
  intro k₁ k₂ heq
  dsimp only at heq
  wlog hle : k₂ ≤ k₁ generalizing k₁ k₂
  · exact (this heq.symm (le_of_not_ge hle)).symm
  have h1 : gen 0 ^ (k₁ - k₂) = 1 := by
    have hmul : gen 0 ^ (k₁ - k₂) * gen 0 ^ k₂ = 1 * gen 0 ^ k₂ := by
      rw [← pow_add, Nat.sub_add_cancel hle, one_mul, heq]
    exact mul_right_cancel hmul
  set d := k₁ - k₂
  have hphi_pow : ∀ m : ℕ, phi (gen 0 ^ m) = QuotientGroup.mk (bGL 0 ^ m) := by
    intro m
    rw [map_pow, phi_gen 0, ← QuotientGroup.mk_pow]
  have hphi1 : QuotientGroup.mk (bGL 0 ^ d) = (1 : PGL3 LocA) := by
    rw [← hphi_pow d, h1, map_one]
  rw [QuotientGroup.eq_one_iff] at hphi1
  obtain ⟨u, hu⟩ := hphi1
  set Md : MatNZ := ⟨bMat 0 ^ d, by rw [Matrix.det_pow, bMat_det]; exact pow_ne_zero d detPoly_ne_zero⟩
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, ha_eq⟩ := IsLocalization.surj (Submonoid.powers detPoly) (u : LocA)
  have ha_ne : a ≠ 0 := by
    intro h0; rw [h0, map_zero] at ha_eq
    have hdu : IsUnit (algebraMap R2 LocA (detPoly ^ m)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit detPoly).pow m
    have ha_eq' : (u : LocA) * algebraMap R2 LocA (detPoly ^ m) = 0 := ha_eq
    exact u.ne_zero (hdu.mul_left_eq_zero.mp ha_eq')
  have hpow_map : ((bGL 0 ^ d : Matrix.GeneralLinearGroup (Fin 3) LocA) : Matrix (Fin 3) (Fin 3) LocA) =
      (bMat 0 ^ d).map (algebraMap R2 LocA) := by
    have h1' := RingHom.map_pow (algebraMap R2 LocA).mapMatrix (bMat 0) d
    have h2' : ((bGL 0 ^ d : Matrix.GeneralLinearGroup (Fin 3) LocA) : Matrix (Fin 3) (Fin 3) LocA) =
        ((bGL 0 : Matrix (Fin 3) (Fin 3) LocA)) ^ d := Units.val_pow_eq_pow_val (bGL 0) d
    rw [h2']
    simpa [bGL, glOfIsUnit, Matrix.nonsingInvUnit, RingHom.mapMatrix_apply] using h1'.symm
  have hMd_eq : (detPoly ^ m) • Md.1 = a • (1 : Matrix (Fin 3) (Fin 3) R2) := by
    refine Matrix.ext fun i j => algebraMap_locA_injective ?_
    have hval := congr_arg (fun x : Matrix.GeneralLinearGroup (Fin 3) LocA =>
      (x : Matrix (Fin 3) (Fin 3) LocA)) hu
    have hij := congr_fun (congr_fun hval i) j
    rw [hpow_map] at hij
    change Matrix.diagonal (fun _ : Fin 3 => (u : LocA)) i j = algebraMap R2 LocA (Md.1 i j) at hij
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, ← hij]
    by_cases h : i = j
    · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, mul_one]; rw [mul_comm]; exact ha_eq
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hlat : LatRel Md matNZ_one :=
    ⟨detPoly ^ m, a, 1, 1, pow_ne_zero m detPoly_ne_zero, ha_ne, by simp, by simp, by
      simpa [matNZ_one] using hMd_eq⟩
  have hNd := (latRel_invariants hlat).1
  have hNd_eq : N_mat Md = d := hN_pow d
  have hN0 := N_mat_one
  omega

/-! ### Residual finiteness of `Gamma` via `R2 ⧸ (1 + X + X^(3*n))` -/

noncomputable def modPoly (n : ℕ) : R2 :=
  1 + Polynomial.X + Polynomial.X ^ (3 * n)

lemma modPoly_monic (n : ℕ) (hn : 1 ≤ n) : (modPoly n).Monic := by
  have hlt : (1 + Polynomial.X : R2).degree < (Polynomial.X ^ (3 * n) : R2).degree := by
    have h1 : (1 + Polynomial.X : R2).degree ≤ 1 := by
      calc (1 + Polynomial.X : R2).degree ≤ max (1 : R2).degree (Polynomial.X : R2).degree :=
            Polynomial.degree_add_le _ _
        _ ≤ 1 := by simp
    rw [Polynomial.degree_X_pow]
    have : (1 : WithBot ℕ) < ((3 * n : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 1 < 3 * n)
    exact lt_of_le_of_lt h1 this
  rw [modPoly, add_comm]
  exact (Polynomial.monic_X_pow (3 * n)).add_of_left hlt

lemma modPoly_natDegree (n : ℕ) (hn : 1 ≤ n) : (modPoly n).natDegree = 3 * n := by
  have hlt : (1 + Polynomial.X : R2).natDegree < (Polynomial.X ^ (3 * n) : R2).natDegree := by
    have h1 : (1 + Polynomial.X : R2).natDegree ≤ 1 := by
      calc (1 + Polynomial.X : R2).natDegree ≤ max (1 : R2).natDegree (Polynomial.X : R2).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by simp
    rw [Polynomial.natDegree_X_pow]
    omega
  rw [modPoly, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
    Polynomial.natDegree_X_pow]

lemma finite_quotient_modPoly (n : ℕ) (hn : 1 ≤ n) :
    Finite (R2 ⧸ Ideal.span ({modPoly n} : Set R2)) := by
  let I := Ideal.span ({modPoly n} : Set R2)
  let f : (Fin (3 * n) → ZMod 2) → (R2 ⧸ I) := fun c =>
    Ideal.Quotient.mk I (∑ k : Fin (3 * n), Polynomial.C (c k) * Polynomial.X ^ k.1)
  apply Finite.of_surjective f
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  set r := p %ₘ modPoly n
  have hm := modPoly_monic n hn
  have hr_deg : r.natDegree < 3 * n := by
    by_cases hr0 : r = 0
    · rw [hr0, Polynomial.natDegree_zero]; omega
    · have hlt := Polynomial.degree_modByMonic_lt p hm
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hm.ne_zero,
        modPoly_natDegree n hn] at hlt
      exact_mod_cast hlt
  refine ⟨fun k => r.coeff k.1, ?_⟩
  have hr_eq : ∑ k : Fin (3 * n), Polynomial.C (r.coeff k.1) * Polynomial.X ^ k.1 = r := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Polynomial.C (r.coeff k) * Polynomial.X ^ k)]
    have hsum := Polynomial.as_sum_range' r (3 * n) hr_deg
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using hsum.symm
  have hf_eq : f (fun k => r.coeff k.1) = Ideal.Quotient.mk I r := by
    dsimp only [f]; rw [hr_eq]
  rw [hf_eq, Ideal.Quotient.eq]
  have hdiv := Polynomial.modByMonic_add_div p (modPoly n)
  have hsub : r - p = modPoly n * (p /ₘ modPoly n) := by
    -- In char 2, `r - p = r + p`!
    have hsum : r + p = modPoly n * (p /ₘ modPoly n) := by
      have : r + (r + modPoly n * (p /ₘ modPoly n)) = r + p := by rw [hdiv]
      rw [← add_assoc, char2_add_self r, zero_add] at this
      exact this.symm
    have hneg : r - p = r + p := by
      rw [sub_eq_add_neg]
      have : -p = p := by
        have := char2_add_self p
        exact neg_eq_of_add_eq_zero_right this
      rw [this]
    rw [hneg, hsum]
  rw [hsub, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

lemma detPoly_isUnit_modPoly (n : ℕ) (hn : 1 ≤ n) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({modPoly n} : Set R2)) detPoly) := by
  let I := Ideal.span ({modPoly n} : Set R2)
  let mk := Ideal.Quotient.mk I
  have hP : mk (modPoly n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  -- First, `mk X` is a unit with inverse `mk (1 + X^(3*n - 1))`
  have hX_inv : mk Polynomial.X * mk (1 + Polynomial.X ^ (3 * n - 1)) = 1 := by
    rw [← map_mul]
    have hmul : (Polynomial.X : R2) * (1 + Polynomial.X ^ (3 * n - 1)) = 1 + modPoly n := by
      have hpow : (Polynomial.X : R2) * Polynomial.X ^ (3 * n - 1) = Polynomial.X ^ (3 * n) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 3 * n)]
      rw [mul_add, mul_one, hpow, modPoly]
      have : (1 : R2) + (1 + Polynomial.X + Polynomial.X ^ (3 * n)) =
          (1 + 1) + (Polynomial.X + Polynomial.X ^ (3 * n)) := by ring
      rw [this, char2_add_self 1, zero_add]
    rw [hmul, map_add, map_one, hP, add_zero]
  -- Second, `(1 + X + X^2) * (1 + X) * ∑_{k < n} X^(3k) = 1 + X^(3n) ≡ X mod P_n`!
  let S : R2 := ∑ k ∈ Finset.range n, Polynomial.X ^ (3 * k)
  have hgeom : (1 + (Polynomial.X : R2) ^ 3) * S = 1 + Polynomial.X ^ (3 * n) := by
    have htel : ∀ m : ℕ, (1 + (Polynomial.X : R2) ^ 3) * (∑ k ∈ Finset.range m, Polynomial.X ^ (3 * k)) =
        1 + Polynomial.X ^ (3 * m) := by
      intro m
      have h1 : (1 + (Polynomial.X : R2) ^ 3) * (∑ k ∈ Finset.range m, Polynomial.X ^ (3 * k)) =
          ∑ k ∈ Finset.range m, ((Polynomial.X : R2) ^ (3 * k) + (Polynomial.X : R2) ^ (3 * (k + 1))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [add_mul, one_mul, ← pow_add]
        ring_nf
      rw [h1]
      clear h1
      induction m with
      | zero => simp [char2_add_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have : (1 : R2) + Polynomial.X ^ (3 * m) + (Polynomial.X ^ (3 * m) + Polynomial.X ^ (3 * (m + 1))) =
            1 + (Polynomial.X ^ (3 * m) + Polynomial.X ^ (3 * m)) + Polynomial.X ^ (3 * (m + 1)) := by ring
        rw [this, char2_add_self, add_zero]
    exact htel n
  have h12 : (1 + Polynomial.X + Polynomial.X ^ 2 : R2) * (1 + Polynomial.X) = 1 + Polynomial.X ^ 3 := by
    have h2 : (2 : R2) = 0 := by
      have : (2 : R2) = 1 + 1 := by norm_num
      rw [this]; exact char2_add_self 1
    have hexp : (1 + Polynomial.X + Polynomial.X ^ 2 : R2) * (1 + Polynomial.X) =
        1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by ring
    rw [hexp, h2]; ring
  have h12_eq : mk (1 + Polynomial.X + Polynomial.X ^ 2) * mk ((1 + Polynomial.X) * S) = mk Polynomial.X := by
    rw [← map_mul, ← mul_assoc, h12, hgeom]
    have hrel : (1 + Polynomial.X ^ (3 * n) : R2) = Polynomial.X + modPoly n := by
      rw [modPoly]
      have : (Polynomial.X : R2) + (1 + Polynomial.X + Polynomial.X ^ (3 * n)) =
          1 + (Polynomial.X + Polynomial.X) + Polynomial.X ^ (3 * n) := by ring
      rw [this, char2_add_self, add_zero]
    rw [hrel, map_add, hP, add_zero]
  -- Combine to get an explicit inverse for `mk detPoly = mk X * mk (1 + X + X^2)`!
  have hdet_fact : detPoly = Polynomial.X * (1 + Polynomial.X + Polynomial.X ^ 2) := by
    simp [detPoly]; ring
  have hinv : mk detPoly * (mk (1 + Polynomial.X ^ (3 * n - 1)) ^ 2 * mk ((1 + Polynomial.X) * S)) = 1 := by
    rw [hdet_fact, map_mul]
    calc mk Polynomial.X * mk (1 + Polynomial.X + Polynomial.X ^ 2) *
          (mk (1 + Polynomial.X ^ (3 * n - 1)) ^ 2 * mk ((1 + Polynomial.X) * S))
        = (mk Polynomial.X * mk (1 + Polynomial.X ^ (3 * n - 1))) *
          ((mk (1 + Polynomial.X + Polynomial.X ^ 2) * mk ((1 + Polynomial.X) * S)) *
            mk (1 + Polynomial.X ^ (3 * n - 1))) := by ring
      _ = 1 * (mk Polynomial.X * mk (1 + Polynomial.X ^ (3 * n - 1))) := by rw [h12_eq, hX_inv]
      _ = 1 := by rw [one_mul, hX_inv]
  exact isUnit_iff_exists_inv.mpr ⟨_, hinv⟩

/-- `Gamma` is residually finite! -/
theorem gamma_residuallyFinite : Group.ResiduallyFinite Gamma := by
  rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
  intro g hg
  have hphi_ne : phi g ≠ 1 := fun h => hg (phi_injective (by rw [h, map_one]))
  obtain ⟨M, e, _, _, hu, hphi⟩ := exists_rep_mat g
  have hnot_scalar : ¬ (∃ c : R2, M.1 = c • 1) := by
    rintro ⟨c, hc⟩
    have hc_u : IsUnit (algebraMap R2 LocA c) := by
      have hdet : (M.1.map (algebraMap R2 LocA)).det = (algebraMap R2 LocA c) ^ 3 := by
        rw [hc]
        have hmap : (c • (1 : Matrix (Fin 3) (Fin 3) R2)).map (algebraMap R2 LocA) =
            (algebraMap R2 LocA c) • (1 : Matrix (Fin 3) (Fin 3) LocA) := by
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
          by_cases h : i = j <;> simp [Matrix.one_apply, h]
        rw [hmap, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      rw [hdet] at hu
      exact (isUnit_pow_iff (by decide : 3 ≠ 0)).mp hu
    apply hphi_ne
    rw [hphi, QuotientGroup.eq_one_iff]
    refine ⟨hc_u.unit, ?_⟩
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    change Matrix.diagonal (fun _ : Fin 3 => (hc_u.unit : LocA)) i j =
      algebraMap R2 LocA (M.1 i j)
    rw [hc, Matrix.smul_apply, smul_eq_mul, map_mul, IsUnit.unit_spec]
    by_cases h : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, h]
  let maxDeg : ℕ := Finset.univ.sup fun p : Fin 3 × Fin 3 => (M.1 p.1 p.2).natDegree
  let n : ℕ := maxDeg + 1
  have hn : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have hdeg_lt : ∀ i j : Fin 3, (M.1 i j).natDegree < 3 * n := by
    intro i j
    have hle : (M.1 i j).natDegree ≤ maxDeg :=
      Finset.le_sup (f := fun p : Fin 3 × Fin 3 => (M.1 p.1 p.2).natDegree) (Finset.mem_univ (i, j))
    omega
  let I := Ideal.span ({modPoly n} : Set R2)
  let Rn := R2 ⧸ I
  have : Finite Rn := finite_quotient_modPoly n hn
  have : Finite (PGL3 Rn) := inferInstance
  let fLoc : LocA →+* Rn :=
    IsLocalization.Away.lift detPoly (g := Ideal.Quotient.mk I) (detPoly_isUnit_modPoly n hn)
  have hfLoc_comp : ∀ p : R2, fLoc (algebraMap R2 LocA p) = Ideal.Quotient.mk I p := fun p =>
    IsLocalization.Away.lift_eq detPoly (g := Ideal.Quotient.mk I) (detPoly_isUnit_modPoly n hn) p
  let ψ : Gamma →* PGL3 Rn := (mapPGL3 fLoc).comp phi
  have hψ_ne : ψ g ≠ 1 := by
    intro h1
    simp only [ψ, MonoidHom.comp_apply, hphi, mapPGL3, QuotientGroup.map_mk,
      QuotientGroup.eq_one_iff] at h1
    obtain ⟨u, hu_eq⟩ := h1
    have hmod_zero : ∀ p : R2, p.natDegree < 3 * n → Ideal.Quotient.mk I p = 0 → p = 0 := by
      intro p hp hmk
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hmk
      obtain ⟨q, hq⟩ := hmk
      by_cases hq0 : q = 0
      · simp [hq0] at hq; exact hq
      · exfalso
        have hm := modPoly_monic n hn
        have hdeg := congr_arg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul hm.ne_zero hq0, modPoly_natDegree n hn] at hdeg
        omega
    have hMk : ∀ i j : Fin 3,
        Ideal.Quotient.mk I (M.1 i j) =
          if i = j then (u : Rn) else 0 := by
      intro i j
      have hval := congr_arg (fun x : Matrix.GeneralLinearGroup (Fin 3) Rn =>
        (x : Matrix (Fin 3) (Fin 3) Rn)) hu_eq
      have hij := congr_fun (congr_fun hval i) j
      change Matrix.diagonal (fun _ : Fin 3 => (u : Rn)) i j =
        fLoc (algebraMap R2 LocA (M.1 i j)) at hij
      rw [hfLoc_comp] at hij
      by_cases h : i = j
      · subst h; rw [Matrix.diagonal_apply_eq] at hij; simp [hij.symm]
      · rw [Matrix.diagonal_apply_ne _ h] at hij; simp [h, hij.symm]
    apply hnot_scalar
    refine ⟨M.1 0 0, Matrix.ext fun i j => ?_⟩
    by_cases h : i = j
    · subst h
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one]
      have hdiff_deg : (M.1 i i - M.1 0 0).natDegree < 3 * n := by
        calc (M.1 i i - M.1 0 0).natDegree ≤ max (M.1 i i).natDegree (M.1 0 0).natDegree :=
              Polynomial.natDegree_sub_le _ _
          _ < 3 * n := max_lt (hdeg_lt i i) (hdeg_lt 0 0)
      have hdiff_mk : Ideal.Quotient.mk I (M.1 i i - M.1 0 0) = 0 := by
        rw [map_sub, hMk i i, hMk 0 0]; simp
      exact sub_eq_zero.mp (hmod_zero _ hdiff_deg hdiff_mk)
    · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne h, mul_zero]
      have hmk0 : Ideal.Quotient.mk I (M.1 i j) = 0 := by rw [hMk i j, if_neg h]
      exact hmod_zero _ (hdeg_lt i j) hmk0
  have : ψ.ker.FiniteIndex := Subgroup.finiteIndex_ker ψ
  exact ⟨⟨ψ.ker, inferInstance, inferInstance⟩, fun hmem => hψ_ne hmem⟩


lemma gen_mul_eq_inv (k : ZMod 7) :
    gen k * gen (k + 1) = (gen (k + 3))⁻¹ ∧
    gen k * gen (k + 2) = (gen (k + 6))⁻¹ ∧
    gen k * gen (k + 4) = (gen (k + 5))⁻¹ := by
  have hm : (∀ k : ZMod 7, (k + 6 : ZMod 7) + 1 = k) ∧
      (∀ k : ZMod 7, (k + 6 : ZMod 7) + 3 = k + 2) ∧
      (∀ k : ZMod 7, (k + 4 : ZMod 7) + 1 = k + 5) ∧
      (∀ k : ZMod 7, (k + 4 : ZMod 7) + 3 = k) := by decide
  refine ⟨?_, ?_, ?_⟩
  · have h := gen_triRel k
    exact eq_inv_of_mul_eq_one_left h
  · have h := gen_triRel (k + 6)
    rw [hm.1 k, hm.2.1 k] at h
    calc gen k * gen (k + 2)
        = (gen (k + 6))⁻¹ * (gen (k + 6) * gen k * gen (k + 2)) := by group
      _ = (gen (k + 6))⁻¹ := by rw [h, mul_one]
  · have h := gen_triRel (k + 4)
    rw [hm.2.2.1 k, hm.2.2.2 k] at h
    calc gen k * gen (k + 4)
        = gen k * (gen (k + 4) * gen (k + 5) * gen k) * (gen k)⁻¹ * (gen (k + 5))⁻¹ := by group
      _ = (gen (k + 5))⁻¹ := by rw [h]; group

/-! ### Part 3: Kazhdan's Property (T) for `Gamma` via Żuk's criterion on the Heawood graph -/

section Zuk

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Purely algebraic spectral-gap inequality on the 14-vertex Heawood graph in any complex
inner product space `V`: for `u, y : ZMod 7 → V`,
`∑ k, (‖u k - y (k+1)‖² + ‖u k - y (k+2)‖² + ‖u k - y (k+4)‖²) ≥ (11/7) * (∑‖u‖² + ∑‖y‖²) - ...`
Even cleaner: we directly prove the exact rational bound we need! -/
lemma heawood_energy_bound (u y : ZMod 7 → V) :
    (11 / 7 : ℝ) * (∑ k : ZMod 7, ‖u k‖ ^ 2 + ∑ r : ZMod 7, ‖y r‖ ^ 2)
      - (11 / 98 : ℝ) * ‖∑ k : ZMod 7, u k + ∑ r : ZMod 7, y r‖ ^ 2
    ≤ ∑ k : ZMod 7, (‖u k - y (k + 1)‖ ^ 2 + ‖u k - y (k + 2)‖ ^ 2 + ‖u k - y (k + 4)‖ ^ 2) := by
  set Su : V := ∑ k : ZMod 7, u k
  set Sy : V := ∑ r : ZMod 7, y r
  set ub : V := (1 / 7 : ℂ) • Su
  set yb : V := (1 / 7 : ℂ) • Sy
  set tu : ZMod 7 → V := fun k => u k - ub
  set ty : ZMod 7 → V := fun r => y r - yb
  have hSu : ∑ k : ZMod 7, tu k = 0 := by
    simp only [tu, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      ← Nat.cast_smul_eq_nsmul ℂ, ub, smul_smul]
    norm_num
    exact sub_self Su
  have hSy : ∑ r : ZMod 7, ty r = 0 := by
    simp only [ty, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      ← Nat.cast_smul_eq_nsmul ℂ, yb, smul_smul]
    norm_num
    exact sub_self Sy
  -- Orthogonal decompositions of `∑‖u‖²` and `∑‖y‖²`
  have hnorm_u : ∑ k : ZMod 7, ‖u k‖ ^ 2 = 7 * ‖ub‖ ^ 2 + ∑ k : ZMod 7, ‖tu k‖ ^ 2 := by
    have h1 : ∀ k : ZMod 7, ‖u k‖ ^ 2 = ‖ub‖ ^ 2 + 2 * RCLike.re ⟪ub, tu k⟫_ℂ + ‖tu k‖ ^ 2 := by
      intro k
      have hu : u k = ub + tu k := by simp [tu]
      rw [hu, norm_add_sq (𝕜 := ℂ)]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, ← Finset.mul_sum, ← map_sum, ← inner_sum, hSu, inner_zero_right, map_zero,
      mul_zero, add_zero]
    norm_num
  have hnorm_y : ∑ r : ZMod 7, ‖y r‖ ^ 2 = 7 * ‖yb‖ ^ 2 + ∑ r : ZMod 7, ‖ty r‖ ^ 2 := by
    have h1 : ∀ r : ZMod 7, ‖y r‖ ^ 2 = ‖yb‖ ^ 2 + 2 * RCLike.re ⟪yb, ty r⟫_ℂ + ‖ty r‖ ^ 2 := by
      intro r
      have hy : y r = yb + ty r := by simp [ty]
      rw [hy, norm_add_sq (𝕜 := ℂ)]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, ← Finset.mul_sum, ← map_sum, ← inner_sum, hSy, inner_zero_right, map_zero,
      mul_zero, add_zero]
    norm_num
  -- Expand the Dirichlet energy `E` in terms of `ub, yb, tu, ty`
  set E : ℝ := ∑ k : ZMod 7, (‖u k - y (k + 1)‖ ^ 2 + ‖u k - y (k + 2)‖ ^ 2 + ‖u k - y (k + 4)‖ ^ 2)
  set z : ZMod 7 → V := fun r => tu (r - 1) + tu (r - 2) + tu (r - 4)
  -- Check `∑ r, ‖z r‖² = 2 * ∑ k, ‖tu k‖²` using the perfect difference set `{1, 2, 4} ⊂ ZMod 7`!
  have hz_norm : ∑ r : ZMod 7, ‖z r‖ ^ 2 = 2 * ∑ k : ZMod 7, ‖tu k‖ ^ 2 := by
    have hre : ∀ r : ZMod 7,
        ‖z r‖ ^ 2 = RCLike.re ⟪z r, z r⟫_ℂ := fun r => by
      rw [inner_self_eq_norm_sq]
    simp_rw [hre]
    rw [← map_sum]
    have hsum_inner : ∑ r : ZMod 7, ⟪z r, z r⟫_ℂ =
        2 * ∑ k : ZMod 7, ⟪tu k, tu k⟫_ℂ + ⟪∑ k : ZMod 7, tu k, ∑ k : ZMod 7, tu k⟫_ℂ := by
      -- Expand both sides explicitly over `Fin 7` / `ZMod 7`!
      simp only [z, inner_add_left, inner_add_right, Finset.sum_add_distrib]
      have hshift : ∀ a b : ZMod 7,
          ∑ r : ZMod 7, ⟪tu (r - a), tu (r - b)⟫_ℂ = ∑ k : ZMod 7, ⟪tu k, tu (k + (a - b))⟫_ℂ := by
        intro a b
        refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun r => ?_
        have hr : r - b = r - a + (a - b) := by abel
        simp only [Equiv.subRight_apply]
        rw [hr]
      simp_rw [hshift]
      simp only [sub_self, add_zero]
      have h12 : (1 - 2 : ZMod 7) = 6 := by decide
      have h14 : (1 - 4 : ZMod 7) = 4 := by decide
      have h21 : (2 - 1 : ZMod 7) = 1 := by decide
      have h24 : (2 - 4 : ZMod 7) = 5 := by decide
      have h41 : (4 - 1 : ZMod 7) = 3 := by decide
      have h42 : (4 - 2 : ZMod 7) = 2 := by decide
      rw [h12, h14, h21, h24, h41, h42]
      rw [sum_inner]
      simp_rw [inner_sum]
      have hfull : ∀ k : ZMod 7, ∑ j : ZMod 7, ⟪tu k, tu j⟫_ℂ =
          ⟪tu k, tu k⟫_ℂ + ⟪tu k, tu (k + 1)⟫_ℂ + ⟪tu k, tu (k + 2)⟫_ℂ + ⟪tu k, tu (k + 3)⟫_ℂ +
          ⟪tu k, tu (k + 4)⟫_ℂ + ⟪tu k, tu (k + 5)⟫_ℂ + ⟪tu k, tu (k + 6)⟫_ℂ := by
        intro k
        have heq : ∑ j : ZMod 7, ⟪tu k, tu j⟫_ℂ = ∑ d : ZMod 7, ⟪tu k, tu (k + d)⟫_ℂ :=
          (Fintype.sum_equiv (Equiv.addLeft k) _ _ fun _ => rfl).symm
        rw [heq]
        have hsum7 : ∀ F : ZMod 7 → ℂ, ∑ d : ZMod 7, F d =
            F 0 + F 1 + F 2 + F 3 + F 4 + F 5 + F 6 := by
          intro F
          have h7 : (Finset.univ : Finset (ZMod 7)) = {0, 1, 2, 3, 4, 5, 6} := by decide
          rw [h7]
          repeat rw [Finset.sum_insert (by decide)]
          rw [Finset.sum_singleton]
          ring
        rw [hsum7, add_zero]
      simp_rw [hfull, Finset.sum_add_distrib]
      ring
    rw [hsum_inner, hSu, inner_zero_left, add_zero]
    have hmul2 : RCLike.re (2 * ∑ k : ZMod 7, ⟪tu k, tu k⟫_ℂ) =
        2 * RCLike.re (∑ k : ZMod 7, ⟪tu k, tu k⟫_ℂ) := by
      have : (2 : ℂ) * ∑ k : ZMod 7, ⟪tu k, tu k⟫_ℂ =
          ((2 : ℝ) : ℂ) * ∑ k : ZMod 7, ⟪tu k, tu k⟫_ℂ := by norm_num
      rw [this, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp
    rw [hmul2, map_sum]
    simp_rw [inner_self_eq_norm_sq]
  -- Re-index cross term: `∑ k, (⟪tu k, ty (k+1)⟫ + ⟪tu k, ty (k+2)⟫ + ⟪tu k, ty (k+4)⟫) = ∑ r, ⟪z r, ty r⟫`
  have hcross : ∑ k : ZMod 7, (RCLike.re ⟪tu k, ty (k + 1)⟫_ℂ + RCLike.re ⟪tu k, ty (k + 2)⟫_ℂ +
      RCLike.re ⟪tu k, ty (k + 4)⟫_ℂ) = ∑ r : ZMod 7, RCLike.re ⟪z r, ty r⟫_ℂ := by
    simp only [Finset.sum_add_distrib, z, inner_add_left, map_add]
    have hs : ∀ d : ZMod 7, ∑ k : ZMod 7, RCLike.re ⟪tu k, ty (k + d)⟫_ℂ =
        ∑ r : ZMod 7, RCLike.re ⟪tu (r - d), ty r⟫_ℂ := by
      intro d
      refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun k => ?_
      simp [add_sub_cancel_right]
    rw [hs 1, hs 2, hs 4]
  -- Expand `E`:
  have hE : E = 21 * ‖ub - yb‖ ^ 2 + 3 * ∑ k : ZMod 7, ‖tu k‖ ^ 2 + 3 * ∑ r : ZMod 7, ‖ty r‖ ^ 2
      - 2 * ∑ r : ZMod 7, RCLike.re ⟪z r, ty r⟫_ℂ := by
    have hterm : ∀ k d : ZMod 7,
        ‖u k - y (k + d)‖ ^ 2 = ‖ub - yb‖ ^ 2 + 2 * RCLike.re ⟪ub - yb, tu k - ty (k + d)⟫_ℂ +
          ‖tu k‖ ^ 2 - 2 * RCLike.re ⟪tu k, ty (k + d)⟫_ℂ + ‖ty (k + d)‖ ^ 2 := by
      intro k d
      have hdecomp : u k - y (k + d) = (ub - yb) + (tu k - ty (k + d)) := by
        simp [tu, ty]; abel
      rw [hdecomp, norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ) (tu k)]
      ring
    have hsum_d : ∀ d : ZMod 7,
        ∑ k : ZMod 7, ‖u k - y (k + d)‖ ^ 2 =
          7 * ‖ub - yb‖ ^ 2 + ∑ k : ZMod 7, ‖tu k‖ ^ 2 + ∑ r : ZMod 7, ‖ty r‖ ^ 2 -
          2 * ∑ k : ZMod 7, RCLike.re ⟪tu k, ty (k + d)⟫_ℂ := by
      intro d
      simp_rw [hterm _ d]
      have hty_shift : ∑ k : ZMod 7, ‖ty (k + d)‖ ^ 2 = ∑ r : ZMod 7, ‖ty r‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight d) _ _ fun _ => rfl
      have hty_sum : ∑ k : ZMod 7, ty (k + d) = 0 := by
        rw [Fintype.sum_equiv (Equiv.addRight d) (fun k => ty (k + d)) ty fun _ => rfl]
        exact hSy
      have hlin : ∑ k : ZMod 7, RCLike.re ⟪ub - yb, tu k - ty (k + d)⟫_ℂ = 0 := by
        rw [← map_sum, ← inner_sum, Finset.sum_sub_distrib, hSu, hty_sum, sub_self,
          inner_zero_right, map_zero]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, hlin, hty_shift]
      norm_num
      ring
    have hE_def : E = (∑ k : ZMod 7, ‖u k - y (k + 1)‖ ^ 2) +
        (∑ k : ZMod 7, ‖u k - y (k + 2)‖ ^ 2) + (∑ k : ZMod 7, ‖u k - y (k + 4)‖ ^ 2) := by
      simp only [E, Finset.sum_add_distrib]
    rw [hE_def, hsum_d 1, hsum_d 2, hsum_d 4, ← hcross]
    simp only [Finset.sum_add_distrib]
    ring
  -- AM-GM on each term: `2 * Re⟪z r, ty r⟫ ≤ (7/10) ‖z r‖² + (10/7) ‖ty r‖²`
  have hcs : 2 * ∑ r : ZMod 7, RCLike.re ⟪z r, ty r⟫_ℂ ≤
      (7 / 10 : ℝ) * ∑ r : ZMod 7, ‖z r‖ ^ 2 + (10 / 7 : ℝ) * ∑ r : ZMod 7, ‖ty r‖ ^ 2 := by
    have hpt : ∀ r : ZMod 7,
        2 * RCLike.re ⟪z r, ty r⟫_ℂ ≤ (7 / 10 : ℝ) * ‖z r‖ ^ 2 + (10 / 7 : ℝ) * ‖ty r‖ ^ 2 := by
      intro r
      have h0 : 0 ≤ ‖(7 : ℂ) • z r - (10 : ℂ) • ty r‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq (𝕜 := ℂ)] at h0
      simp only [norm_smul, Complex.norm_ofNat, inner_smul_left, inner_smul_right,
        Complex.conj_ofNat, mul_pow] at h0
      have hre_mul : RCLike.re ((10 : ℂ) * ((7 : ℂ) * ⟪z r, ty r⟫_ℂ)) = 70 * RCLike.re ⟪z r, ty r⟫_ℂ := by
        have : (10 : ℂ) * ((7 : ℂ) * ⟪z r, ty r⟫_ℂ) = ((70 : ℝ) : ℂ) * ⟪z r, ty r⟫_ℂ := by push_cast; ring
        rw [this, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        simp
      rw [hre_mul] at h0
      linarith
    calc 2 * ∑ r : ZMod 7, RCLike.re ⟪z r, ty r⟫_ℂ
        = ∑ r : ZMod 7, (2 * RCLike.re ⟪z r, ty r⟫_ℂ) := by rw [Finset.mul_sum]
      _ ≤ ∑ r : ZMod 7, ((7 / 10 : ℝ) * ‖z r‖ ^ 2 + (10 / 7 : ℝ) * ‖ty r‖ ^ 2) :=
          Finset.sum_le_sum fun r _ => hpt r
      _ = (7 / 10 : ℝ) * ∑ r : ZMod 7, ‖z r‖ ^ 2 + (10 / 7 : ℝ) * ∑ r : ZMod 7, ‖ty r‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Parallelogram identity: `7‖ub‖² + 7‖yb‖² = (7/2)‖ub + yb‖² + (7/2)‖ub - yb‖²`
  have hpara : ‖ub + yb‖ ^ 2 + ‖ub - yb‖ ^ 2 = 2 * ‖ub‖ ^ 2 + 2 * ‖yb‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]; ring
  have hsum_eq : Su + Sy = (7 : ℂ) • (ub + yb) := by
    simp only [ub, yb, smul_add, smul_smul]; norm_num
  have hnorm_sum : ‖Su + Sy‖ ^ 2 = 49 * ‖ub + yb‖ ^ 2 := by
    rw [hsum_eq, norm_smul, Complex.norm_ofNat, mul_pow]; norm_num
  have htu_nonneg : 0 ≤ ∑ k : ZMod 7, ‖tu k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hty_nonneg : 0 ≤ ∑ r : ZMod 7, ‖ty r‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hubyb_nonneg : 0 ≤ ‖ub - yb‖ ^ 2 := sq_nonneg _
  change (11 / 7 : ℝ) * (∑ k : ZMod 7, ‖u k‖ ^ 2 + ∑ r : ZMod 7, ‖y r‖ ^ 2) -
      (11 / 98 : ℝ) * ‖Su + Sy‖ ^ 2 ≤ E
  rw [hnorm_u, hnorm_y, hnorm_sum, hE]
  rw [hz_norm] at hcs
  linarith

/-- For any finite-dimensional unitary representation `π` of `Gamma` with no nonzero
`Gamma`-invariant vectors, the Laplacian satisfies the Kazhdan spectral gap `≥ 14/11`. -/
theorem gamma_property_T [FiniteDimensional ℂ V]
    (π : Gamma →* (V →ₗ[ℂ] V))
    (hunit : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hnoinv : ∀ v : V, (∀ g : Gamma, π g v = v) → v = 0) :
    ∀ v : V, (28 / 11 : ℝ) * ‖v‖ ^ 2 ≤
      ∑ i : ZMod 7, ‖π (gen i) v - v‖ ^ 2 + ∑ i : ZMod 7, ‖π (gen i)⁻¹ v - v‖ ^ 2 := by
  have hnorm_unit : ∀ g : Gamma, ∀ x : V, ‖π g x‖ = ‖x‖ := by
    intro g x
    have h := hunit g x x
    simp only [inner_self_eq_norm_sq_to_K] at h
    have hr : ‖π g x‖ ^ 2 = ‖x‖ ^ 2 := by
      exact_mod_cast h
    nlinarith [norm_nonneg (π g x), norm_nonneg x]
  have hadj : ∀ g : Gamma, ∀ x y : V, ⟪π g x, y⟫_ℂ = ⟪x, π g⁻¹ y⟫_ℂ := by
    intro g x y
    have h := hunit g⁻¹ (π g x) y
    have h1 : π g⁻¹ (π g x) = x := by
      have := congr_arg (fun f : V →ₗ[ℂ] V => f x) (show π g⁻¹ * π g = 1 by rw [← map_mul, inv_mul_cancel, map_one])
      simpa using this
    rw [h1] at h
    exact h.symm
  let Δ : V →ₗ[ℂ] V :=
    ∑ i : ZMod 7, (LinearMap.id - π (gen i)) + ∑ i : ZMod 7, (LinearMap.id - π (gen i)⁻¹)
  have hΔ_symm : Δ.IsSymmetric := by
    intro x y
    simp only [Δ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply,
      inner_add_left, inner_add_right, sum_inner, inner_sum, inner_sub_left, inner_sub_right]
    simp_rw [hadj]
    have hinv : ∀ i : ZMod 7, (gen i)⁻¹⁻¹ = gen i := fun i => inv_inv _
    simp_rw [hinv]
    ring
  -- Fundamental identity: `2 * Re⟪Δ v, v⟫ = ∑‖π(x_i)v - v‖² + ∑‖π(x_i⁻¹)v - v‖²`
  have hΔ_quad : ∀ v : V,
      2 * RCLike.re ⟪Δ v, v⟫_ℂ =
        ∑ i : ZMod 7, ‖π (gen i) v - v‖ ^ 2 + ∑ i : ZMod 7, ‖π (gen i)⁻¹ v - v‖ ^ 2 := by
    intro v
    have hstep : ∀ g : Gamma, ‖π g v - v‖ ^ 2 = 2 * RCLike.re ⟪v - π g v, v⟫_ℂ := by
      intro g
      rw [norm_sub_sq (𝕜 := ℂ), hnorm_unit g v, inner_sub_left, map_sub, inner_self_eq_norm_sq]
      ring
    simp_rw [hstep, ← Finset.mul_sum, ← mul_add, ← map_sum, ← map_add, ← sum_inner, ← inner_add_left]
    simp only [Δ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.id_apply]
  -- Żuk's inequality: `(14 / 11) * Re⟪Δ v, v⟫ ≤ ‖Δ v‖²` for every `v : V`!
  have hΔ_sq : ∀ v : V, (14 / 11 : ℝ) * RCLike.re ⟪Δ v, v⟫_ℂ ≤ ‖Δ v‖ ^ 2 := by
    intro v
    let u : ZMod 7 → V := fun k => π (gen k)⁻¹ v - v
    let y : ZMod 7 → V := fun r => π (gen r) v - v
    have hsum_uy : ∑ k : ZMod 7, u k + ∑ r : ZMod 7, y r = -Δ v := by
      simp only [u, y, Δ, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sub_apply,
        LinearMap.id_apply, Finset.sum_sub_distrib]
      abel
    have hnorm_eq : ∀ i : ZMod 7, ‖y i‖ ^ 2 = ‖u i‖ ^ 2 := by
      intro i
      have h : π (gen i)⁻¹ (π (gen i) v - v) = -(π (gen i)⁻¹ v - v) := by
        rw [map_sub]
        have h1 : π (gen i)⁻¹ (π (gen i) v) = v := by
          have := congr_arg (fun f : V →ₗ[ℂ] V => f v)
            (show π (gen i)⁻¹ * π (gen i) = 1 by rw [← map_mul, inv_mul_cancel, map_one])
          simpa using this
        rw [h1]; abel
      calc ‖y i‖ ^ 2 = ‖π (gen i)⁻¹ (y i)‖ ^ 2 := by rw [hnorm_unit]
        _ = ‖-(u i)‖ ^ 2 := by rw [h]
        _ = ‖u i‖ ^ 2 := by rw [norm_neg]
    have hdiff : ∀ k r m : ZMod 7, gen k * gen r = (gen m)⁻¹ →
        ‖u k - y r‖ ^ 2 = ‖u m‖ ^ 2 := by
      intro k r m hrel
      have h1 : u k - y r = π (gen k)⁻¹ v - π (gen r) v := by simp [u, y]
      have h2 : π (gen k) (π (gen k)⁻¹ v - π (gen r) v) = -(π (gen m)⁻¹ v - v) := by
        rw [map_sub]
        have ha : π (gen k) (π (gen k)⁻¹ v) = v := by
          have := congr_arg (fun f : V →ₗ[ℂ] V => f v)
            (show π (gen k) * π (gen k)⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
          simpa using this
        have hb : π (gen k) (π (gen r) v) = π (gen m)⁻¹ v := by
          have := congr_arg (fun f : V →ₗ[ℂ] V => f v)
            (show π (gen k) * π (gen r) = π (gen m)⁻¹ by rw [← map_mul, hrel])
          simpa using this
        rw [ha, hb]; abel
      calc ‖u k - y r‖ ^ 2 = ‖π (gen k) (u k - y r)‖ ^ 2 := by rw [hnorm_unit]
        _ = ‖-(u m)‖ ^ 2 := by rw [h1, h2]
        _ = ‖u m‖ ^ 2 := by rw [norm_neg]
    have hE_eq : ∑ k : ZMod 7, (‖u k - y (k + 1)‖ ^ 2 + ‖u k - y (k + 2)‖ ^ 2 +
        ‖u k - y (k + 4)‖ ^ 2) = (3 / 2 : ℝ) * (∑ k : ZMod 7, ‖u k‖ ^ 2 + ∑ r : ZMod 7, ‖y r‖ ^ 2) := by
      have he1 : ∀ k : ZMod 7, ‖u k - y (k + 1)‖ ^ 2 = ‖u (k + 3)‖ ^ 2 :=
        fun k => hdiff k (k + 1) (k + 3) (gen_mul_eq_inv k).1
      have he2 : ∀ k : ZMod 7, ‖u k - y (k + 2)‖ ^ 2 = ‖u (k + 6)‖ ^ 2 :=
        fun k => hdiff k (k + 2) (k + 6) (gen_mul_eq_inv k).2.1
      have he4 : ∀ k : ZMod 7, ‖u k - y (k + 4)‖ ^ 2 = ‖u (k + 5)‖ ^ 2 :=
        fun k => hdiff k (k + 4) (k + 5) (gen_mul_eq_inv k).2.2
      simp_rw [he1, he2, he4, Finset.sum_add_distrib]
      have hs3 : ∑ k : ZMod 7, ‖u (k + 3)‖ ^ 2 = ∑ k : ZMod 7, ‖u k‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight 3) _ _ fun _ => rfl
      have hs6 : ∑ k : ZMod 7, ‖u (k + 6)‖ ^ 2 = ∑ k : ZMod 7, ‖u k‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight 6) _ _ fun _ => rfl
      have hs5 : ∑ k : ZMod 7, ‖u (k + 5)‖ ^ 2 = ∑ k : ZMod 7, ‖u k‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight 5) _ _ fun _ => rfl
      rw [hs3, hs6, hs5]
      simp_rw [hnorm_eq]
      ring
    have hbd := heawood_energy_bound u y
    rw [hE_eq, hsum_uy, norm_neg] at hbd
    have hq := hΔ_quad v
    have hq' : ∑ k : ZMod 7, ‖u k‖ ^ 2 + ∑ r : ZMod 7, ‖y r‖ ^ 2 = 2 * RCLike.re ⟪Δ v, v⟫_ℂ := by
      simp only [u, y]; linarith
    rw [hq'] at hbd
    linarith
  -- Now diagonalize `Δ` using `hΔ_symm.eigenvectorBasis`!
  set d := Module.finrank ℂ V
  let b := hΔ_symm.eigenvectorBasis (rfl : Module.finrank ℂ V = d)
  let ev := hΔ_symm.eigenvalues (rfl : Module.finrank ℂ V = d)
  have hev_ge : ∀ j : Fin d, (14 / 11 : ℝ) ≤ ev j := by
    intro j
    have happly : Δ (b j) = (ev j : ℂ) • b j := hΔ_symm.apply_eigenvectorBasis rfl j
    have hbnorm : ‖b j‖ = 1 := b.orthonormal.1 j
    have hinner : RCLike.re ⟪Δ (b j), b j⟫_ℂ = ev j := by
      rw [happly, inner_smul_left, inner_self_eq_norm_sq_to_K, hbnorm]
      simp
    have hnormΔ : ‖Δ (b j)‖ ^ 2 = (ev j) ^ 2 := by
      rw [happly, norm_smul, Complex.norm_real, hbnorm, mul_one, Real.norm_eq_abs, sq_abs]
    have hpos : 0 < ev j := by
      have hge0 : 0 ≤ ev j := by
        have hq := hΔ_quad (b j)
        have hsum_nn : 0 ≤ ∑ i : ZMod 7, ‖π (gen i) (b j) - b j‖ ^ 2 +
            ∑ i : ZMod 7, ‖π (gen i)⁻¹ (b j) - b j‖ ^ 2 :=
          add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith
      rcases eq_or_lt_of_le hge0 with hzero | hlt
      · exfalso
        have hq := hΔ_quad (b j)
        rw [hinner, ← hzero, mul_zero] at hq
        have h1 : ∀ i : ZMod 7, ‖π (gen i) (b j) - b j‖ ^ 2 = 0 := by
          have hnn1 : ∀ i : ZMod 7, 0 ≤ ‖π (gen i) (b j) - b j‖ ^ 2 := fun _ => sq_nonneg _
          have hnn2 : 0 ≤ ∑ i : ZMod 7, ‖π (gen i)⁻¹ (b j) - b j‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsum0 : ∑ i : ZMod 7, ‖π (gen i) (b j) - b j‖ ^ 2 = 0 := by
            linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ => hnn1 i]
          exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hnn1 k).mp hsum0 i (Finset.mem_univ i)
        have hfix_gen : ∀ i : ZMod 7, π (gen i) (b j) = b j := by
          intro i
          have := sq_eq_zero_iff.mp (h1 i)
          exact sub_eq_zero.mp (norm_eq_zero.mp this)
        have hfix_all : ∀ g : Gamma, π g (b j) = b j := by
          intro g
          obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective triRel g
          induction w using FreeGroup.induction_on with
          | C1 => simp
          | of x => exact hfix_gen x
          | inv_of x =>
            rw [map_inv]
            have hfx := hfix_gen x
            have hcomp := congr_arg (fun f : V →ₗ[ℂ] V => f (b j))
              (show π (gen x)⁻¹ * π (gen x) = 1 by rw [← map_mul, inv_mul_cancel, map_one])
            simp only [Module.End.mul_apply, Module.End.one_apply] at hcomp
            rw [hfx] at hcomp
            exact hcomp
          | mul x y hx hy =>
            rw [map_mul, map_mul, Module.End.mul_apply, hy, hx]
        have hbj0 := hnoinv (b j) hfix_all
        rw [hbj0, norm_zero] at hbnorm
        norm_num at hbnorm
      · exact hlt
    have hsq := hΔ_sq (b j)
    rw [hinner, hnormΔ] at hsq
    nlinarith
  -- Expand any `v : V` in the orthonormal basis `b`
  intro v
  rw [← hΔ_quad v]
  have hv_sum : v = ∑ j : Fin d, ⟪b j, v⟫_ℂ • b j := (b.sum_repr' v).symm
  have hΔv : Δ v = ∑ j : Fin d, ((ev j : ℂ) * ⟪b j, v⟫_ℂ) • b j := by
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, show Δ (b j) = (ev j : ℂ) • b j from hΔ_symm.apply_eigenvectorBasis rfl j,
      smul_smul, mul_comm]
  have hinner_v : RCLike.re ⟪Δ v, v⟫_ℂ = ∑ j : Fin d, ev j * ‖⟪b j, v⟫_ℂ‖ ^ 2 := by
    rw [hΔv, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, (starRingEnd ℂ).map_mul, Complex.conj_ofReal]
    have hprod : (starRingEnd ℂ) ⟪b j, v⟫_ℂ * ⟪b j, v⟫_ℂ = ((‖⟪b j, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hmul : ((ev j : ℂ) * (starRingEnd ℂ) ⟪b j, v⟫_ℂ) * ⟪b j, v⟫_ℂ =
        ((ev j * ‖⟪b j, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_assoc, hprod, ← Complex.ofReal_mul]
    rw [hmul, RCLike.re_to_complex, Complex.ofReal_re]
  have hnorm_v : ‖v‖ ^ 2 = ∑ j : Fin d, ‖⟪b j, v⟫_ℂ‖ ^ 2 := by
    exact (b.sum_sq_norm_inner_right v).symm
  rw [hinner_v, hnorm_v]
  have hbound : ∑ j : Fin d, (14 / 11 : ℝ) * ‖⟪b j, v⟫_ℂ‖ ^ 2 ≤
      ∑ j : Fin d, ev j * ‖⟪b j, v⟫_ℂ‖ ^ 2 :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hev_ge j) (sq_nonneg _)
  rw [← Finset.mul_sum] at hbound
  linarith

end Zuk

/-! ### Part 4: Property (T) implies Property (FAb) for `Gamma` -/

/-- Every finite-index subgroup `K ≤ Gamma` admits no nonzero homomorphisms `K →* Multiplicative ℤ`. -/
lemma no_hom_int_of_finiteIndex (K : Subgroup Gamma) [K.FiniteIndex]
    (f : K →* Multiplicative ℤ) : f = 1 := by
  by_contra hf
  have ⟨k₀, hk₀⟩ : ∃ k₀ : K, Multiplicative.toAdd (f k₀) ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    ext k
    exact Multiplicative.toAdd.injective (h k)
  let Q := Gamma ⧸ K
  haveI : Fintype Q := Subgroup.fintypeQuotientOfFiniteIndex
  let q : Gamma → Q := QuotientGroup.mk
  let q₀ : Q := q 1
  haveI : Nonempty Q := ⟨q₀⟩
  -- Pick a section `t : Q → Gamma` of `q` with `t q₀ = 1`
  classical
  let t : Q → Gamma := fun x => if x = q₀ then 1 else Quotient.out x
  have ht_q : ∀ x : Q, q (t x) = x := by
    intro x
    by_cases hx : x = q₀
    · simp [t, hx, q₀]
    · simp only [t, hx, ↓reduceIte, q]
      exact Quotient.out_eq x
  have ht1 : t q₀ = 1 := by simp [t]
  -- Left coset cocycle `c g x = (t (g • x))⁻¹ * g * t x ∈ K`
  have hc_mem : ∀ (g : Gamma) (x : Q), (t (g • x))⁻¹ * g * t x ∈ K := by
    intro g x
    have h1 : q (g * t x) = q (t (g • x)) := by
      calc q (g * t x) = g • q (t x) := rfl
        _ = g • x := by rw [ht_q]
        _ = q (t (g • x)) := (ht_q _).symm
    have h2 := QuotientGroup.eq.mp h1.symm
    simpa [mul_assoc] using h2
  let c : Gamma → Q → K := fun g x => ⟨(t (g • x))⁻¹ * g * t x, hc_mem g x⟩
  have hc_mul : ∀ (g₁ g₂ : Gamma) (x : Q), c (g₁ * g₂) x = c g₁ (g₂ • x) * c g₂ x := by
    intro g₁ g₂ x
    apply Subtype.ext
    simp only [c, Subgroup.coe_mul, mul_smul]
    group
  have hc_one : ∀ x : Q, c 1 x = 1 := by
    intro x
    apply Subtype.ext
    simp [c]
  let fR : K → ℝ := fun k => ((Multiplicative.toAdd (f k) : ℤ) : ℝ)
  have hfR_mul : ∀ a b : K, fR (a * b) = fR a + fR b := by
    intro a b
    dsimp only [fR]
    rw [map_mul, toAdd_mul, Int.cast_add]
  have hfR_one : fR 1 = 0 := by
    dsimp only [fR]
    rw [map_one, toAdd_one, Int.cast_zero]
  -- Choose `ε > 0` small enough so `|ε * fR k₀| < 2π` AND `ε` violates the Kazhdan gap
  let M : ℝ := ∑ i : ZMod 7, ∑ y : Q, (fR (c (gen i) ((gen i)⁻¹ • y))) ^ 2 +
    ∑ i : ZMod 7, ∑ y : Q, (fR (c (gen i)⁻¹ ((gen i) • y))) ^ 2
  have hM_nn : 0 ≤ M :=
    add_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hfR_k₀ : fR k₀ ≠ 0 := by
    simp only [fR, Int.cast_ne_zero]
    exact hk₀
  let ε : ℝ := min (Real.pi / |fR k₀|) (1 / (M + 1))
  have hε_pos : 0 < ε := by
    apply lt_min
    · exact div_pos Real.pi_pos (abs_pos.mpr hfR_k₀)
    · exact div_pos one_pos (by linarith)
  -- Build the induced finite-dimensional unitary representation `π` on `EuclideanSpace ℂ Q`
  let V := EuclideanSpace ℂ Q
  let πfun : Gamma → (V →ₗ[ℂ] V) := fun g =>
    { toFun := fun v => WithLp.toLp 2 (fun y : Q =>
        Complex.exp (Complex.I * (ε * fR (c g (g⁻¹ • y)) : ℝ)) * v (g⁻¹ • y))
      map_add' := fun u w => by
        ext y
        change _ * (u (g⁻¹ • y) + w (g⁻¹ • y)) = _ * u (g⁻¹ • y) + _ * w (g⁻¹ • y)
        ring
      map_smul' := fun a v => by
        ext y
        change _ * (a * v (g⁻¹ • y)) = a * (_ * v (g⁻¹ • y))
        ring }
  let π : Gamma →* (V →ₗ[ℂ] V) :=
    { toFun := πfun
      map_one' := by
        ext v y
        change Complex.exp (Complex.I * ↑(ε * fR (c 1 ((1 : Gamma)⁻¹ • y)))) * v ((1 : Gamma)⁻¹ • y) = v y
        rw [inv_one, one_smul, hc_one, hfR_one, mul_zero, Complex.ofReal_zero, mul_zero,
          Complex.exp_zero, one_mul]
      map_mul' := fun g₁ g₂ => by
        ext v y
        simp only [πfun, Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
        rw [mul_inv_rev, mul_smul]
        have hrel : c (g₁ * g₂) (g₂⁻¹ • (g₁⁻¹ • y)) =
            c g₁ (g₁⁻¹ • y) * c g₂ (g₂⁻¹ • (g₁⁻¹ • y)) := by
          have := hc_mul g₁ g₂ (g₂⁻¹ • (g₁⁻¹ • y))
          simpa [smul_smul] using this
        rw [hrel, hfR_mul, mul_add]
        push_cast
        rw [mul_add, Complex.exp_add, mul_assoc] }
  have hunit : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ := by
    intro g x y
    dsimp only [V]
    simp only [PiLp.inner_apply, RCLike.inner_apply]
    refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun z => ?_
    change (Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • z)))) * y (g⁻¹ • z)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • z)))) * x (g⁻¹ • z)) =
        y (g⁻¹ • z) * (starRingEnd ℂ) (x (g⁻¹ • z))
    rw [map_mul]
    have hexp : (starRingEnd ℂ) (Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • z))))) *
        Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • z)))) = 1 := by
      rw [← Complex.exp_conj, (starRingEnd ℂ).map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      have h0 : -(Complex.I * ↑(ε * fR (c g (g⁻¹ • z)))) +
          Complex.I * ↑(ε * fR (c g (g⁻¹ • z))) = 0 := by ring
      rw [neg_mul, h0, Complex.exp_zero]
    calc (Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • z)))) * y (g⁻¹ • z)) *
          ((starRingEnd ℂ) (Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • z))))) *
            (starRingEnd ℂ) (x (g⁻¹ • z)))
        = y (g⁻¹ • z) * (starRingEnd ℂ) (x (g⁻¹ • z)) *
          ((starRingEnd ℂ) (Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • z))))) *
            Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • z))))) := by ring
      _ = y (g⁻¹ • z) * (starRingEnd ℂ) (x (g⁻¹ • z)) := by rw [hexp, mul_one]
  -- Show `π` has NO nonzero invariant vectors
  have hnoinv : ∀ v : V, (∀ g : Gamma, π g v = v) → v = 0 := by
    intro v hv
    have hv1 : v q₀ = 0 := by
      have hfix := congr_arg (fun w : V => w q₀) (hv k₀.1)
      simp only [π, πfun, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        WithLp.ofLp_toLp] at hfix
      have hk_smul : (k₀.1)⁻¹ • q₀ = q₀ := by
        change QuotientGroup.mk ((k₀.1)⁻¹ * 1) = QuotientGroup.mk 1
        rw [QuotientGroup.eq]
        simpa using k₀.2
      have hc_k₀ : c k₀.1 q₀ = k₀ := by
        apply Subtype.ext
        have hk_smul' : k₀.1 • q₀ = q₀ := by
          change QuotientGroup.mk (k₀.1 * 1) = QuotientGroup.mk 1
          rw [QuotientGroup.eq]
          simpa using Subgroup.inv_mem K k₀.2
        simp [c, hk_smul', ht1]
      rw [hk_smul, hc_k₀] at hfix
      have hexp_ne : Complex.exp (Complex.I * ↑(ε * fR k₀)) ≠ 1 := by
        intro heq
        rw [Complex.exp_eq_one_iff] at heq
        obtain ⟨n, hn⟩ := heq
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hre : (ε * fR k₀ : ℝ) = (n : ℝ) * (2 * Real.pi) := by
          have : ((ε * fR k₀ : ℝ) : ℂ) = (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
            apply mul_left_cancel₀ hI
            calc Complex.I * ↑(ε * fR k₀) = ↑n * (2 * ↑Real.pi * Complex.I) := hn
              _ = Complex.I * ↑((n : ℝ) * (2 * Real.pi)) := by push_cast; ring
          exact Complex.ofReal_injective this
        have habs_lt : |ε * fR k₀| ≤ Real.pi := by
          rw [abs_mul, abs_of_pos hε_pos]
          have hle : ε ≤ Real.pi / |fR k₀| := min_le_left _ _
          have := mul_le_mul_of_nonneg_right hle (abs_nonneg (fR k₀))
          rwa [div_mul_cancel₀ _ (abs_ne_zero.mpr hfR_k₀)] at this
        have hn0 : n = 0 := by
          by_contra hn'
          have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn'
          have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
          have hbig : 2 * Real.pi ≤ |ε * fR k₀| := by
            rw [hre, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * Real.pi)]
            nlinarith
          linarith
        rw [hn0, Int.cast_zero, zero_mul] at hre
        exact (mul_ne_zero (ne_of_gt hε_pos) hfR_k₀) hre
      by_contra hv1_ne
      have : (Complex.exp (Complex.I * ↑(ε * fR k₀)) - 1) * v q₀ = 0 := by
        rw [sub_mul, one_mul, hfix, sub_self]
      exact (mul_eq_zero.mp this).elim (sub_ne_zero.mpr hexp_ne) hv1_ne
    ext y
    have hfix := congr_arg (fun w : V => w y) (hv (t y))
    simp only [π, πfun, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp] at hfix
    have hy1 : (t y)⁻¹ • y = q₀ := by
      have hy : t y • q₀ = y := by
        change QuotientGroup.mk (t y * 1) = y
        rw [mul_one]; exact ht_q y
      calc (t y)⁻¹ • y = (t y)⁻¹ • (t y • q₀) := by rw [hy]
        _ = q₀ := inv_smul_smul _ _
    rw [hy1, hv1, mul_zero] at hfix
    exact hfix.symm
  -- Apply Property (T) to the constant vector `v₀ = fun _ => 1`!
  let v₀ : V := WithLp.toLp 2 (fun _ : Q => (1 : ℂ))
  have hT := gamma_property_T π hunit hnoinv v₀
  have hv₀_norm : ‖v₀‖ ^ 2 = (Fintype.card Q : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v₀]
  have hcard_pos : (1 : ℝ) ≤ (Fintype.card Q : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Q)
  -- Upper bound `‖Complex.exp (I * θ) - 1‖² ≤ θ²`
  have hexp_lip : ∀ θ : ℝ, ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
    intro θ
    have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos θ := by
      rw [mul_comm, Complex.exp_mul_I]
      have h1 : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).re = Real.cos θ - 1 := by
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have h2 : (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I - 1).im = Real.sin θ := by
        simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1, h2]
      have hcs := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [hnorm]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      have habs := Real.abs_sin_le_abs (x := θ / 2)
      nlinarith [sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2),
        abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)]
    nlinarith
  have hterm_ub : ∀ g : Gamma,
      ‖π g v₀ - v₀‖ ^ 2 ≤ ε ^ 2 * ∑ y : Q, (fR (c g (g⁻¹ • y))) ^ 2 := by
    intro g
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    change ‖Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • y)))) * 1 - 1‖ ^ 2 ≤ _
    rw [mul_one]
    calc ‖Complex.exp (Complex.I * ↑(ε * fR (c g (g⁻¹ • y)))) - 1‖ ^ 2
        ≤ (ε * fR (c g (g⁻¹ • y))) ^ 2 := hexp_lip _
      _ = ε ^ 2 * (fR (c g (g⁻¹ • y))) ^ 2 := by ring
  have hsum_ub : ∑ i : ZMod 7, ‖π (gen i) v₀ - v₀‖ ^ 2 +
      ∑ i : ZMod 7, ‖π (gen i)⁻¹ v₀ - v₀‖ ^ 2 ≤ ε ^ 2 * M := by
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hterm_ub (gen i)
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hterm_ub (gen i)⁻¹
    simp only [inv_inv] at h2
    rw [← Finset.mul_sum] at h1 h2
    have hM_def : M = (∑ i : ZMod 7, ∑ y : Q, fR (c (gen i) ((gen i)⁻¹ • y)) ^ 2) +
        (∑ i : ZMod 7, ∑ y : Q, fR (c (gen i)⁻¹ (gen i • y)) ^ 2) := rfl
    linarith
  have hεM : ε ^ 2 * M ≤ 1 := by
    have hε1 : ε ≤ 1 / (M + 1) := min_le_right _ _
    have hM1 : 0 < M + 1 := by linarith
    have hε_le1 : ε ≤ 1 := le_trans hε1 (div_le_one_of_le₀ (by linarith) (le_of_lt hM1))
    have hε_mul : ε * M ≤ 1 := by
      have hdiv : (1 / (M + 1)) * (M + 1) = 1 := by field_simp [ne_of_gt hM1]
      calc ε * M ≤ (1 / (M + 1)) * M := mul_le_mul_of_nonneg_right hε1 hM_nn
        _ ≤ (1 / (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 := hdiv
    nlinarith
  rw [hv₀_norm] at hT
  linarith

/-- Property (FAb) for `Gamma`: every finite-index subgroup `K ≤ Gamma` has finite abelianization. -/
theorem gamma_FAb (K : Subgroup Gamma) [K.FiniteIndex] : Finite (Abelianization K) := by
  have : Group.FG Gamma := gamma_fg
  have : Group.FG K := K.fg_of_index_ne_zero
  have hsurj : Function.Surjective (Abelianization.of (G := K)) := QuotientGroup.mk_surjective
  have : Group.FG (Abelianization K) := Group.fg_of_surjective hsurj
  let A := Additive (Abelianization K)
  have : AddGroup.FG A := inferInstance
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have htor : Module.IsTorsion ℤ A := by
    let Q := A ⧸ Submodule.torsion ℤ A
    have : Module.Finite ℤ Q := inferInstance
    obtain ⟨r, b⟩ : Σ r, Module.Basis (Fin r) ℤ Q := Module.basisOfFiniteTypeTorsionFree'
    have hr0 : r = 0 := by
      by_contra hr
      have hrpos : 0 < r := Nat.pos_of_ne_zero hr
      let i₀ : Fin r := ⟨0, hrpos⟩
      let φ : A →ₗ[ℤ] ℤ := (b.coord i₀).comp (Submodule.torsion ℤ A).mkQ
      let ψ : K →* Multiplicative ℤ :=
        { toFun := fun k => Multiplicative.ofAdd (φ (Additive.ofMul (Abelianization.of k)))
          map_one' := by simp
          map_mul' := fun x y => by simp [ofAdd_add] }
      have hψ1 : ψ = 1 := no_hom_int_of_finiteIndex K ψ
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (Submodule.torsion ℤ A) (b i₀)
      obtain ⟨k, hk⟩ := hsurj (Additive.toMul a)
      have ha_eq : a = Additive.ofMul (Abelianization.of k) := by
        rw [hk]; rfl
      have hval : φ a = 1 := by
        change b.repr (Submodule.Quotient.mk a) i₀ = 1
        rw [ha, b.repr_self, Finsupp.single_eq_same]
      have hval0 : φ a = 0 := by
        have h1 := congr_arg (fun g : K →* Multiplicative ℤ => Multiplicative.toAdd (g k)) hψ1
        simpa [ψ, ha_eq] using h1
      omega
    intro a
    have hq0 : (Submodule.torsion ℤ A).mkQ a = 0 := by
      rw [← b.sum_repr ((Submodule.torsion ℤ A).mkQ a)]
      subst hr0
      simp
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq0
    exact hq0
  have hfinA : Finite A := Module.finite_of_fg_torsion A htor
  exact Finite.of_equiv A Additive.toMul




/-! ### Step 5A: Unitarization of finite-image representations on `Fin n → ℂ` -/

/-- Every finite-image representation `ρ : Representation ℂ G (Fin n → ℂ)` is conjugate to a
unitary representation on `EuclideanSpace ℂ (Fin n)` with the same kernel and finite image. -/
theorem exists_unitary_conj {G : Type*} [Group G] {n : ℕ}
    (ρ : Representation ℂ G (Fin n → ℂ)) (hfin : (Set.range fun g : G => ρ g).Finite) :
    ∃ (ρ' : G →* (EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))),
      (∀ g x y, ⟪ρ' g x, ρ' g y⟫_ℂ = ⟪x, y⟫_ℂ) ∧
      (Set.range fun g : G => ρ' g).Finite ∧
      MonoidHom.ker ρ' = MonoidHom.ker ρ := by
  classical
  let E := EuclideanSpace ℂ (Fin n)
  let e : (Fin n → ℂ) ≃ₗ[ℂ] E := (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  -- Transport `ρ` to `E`
  let ρE : G →* (E →ₗ[ℂ] E) :=
    { toFun := fun g => (e.toLinearMap.comp (ρ g)).comp e.symm.toLinearMap
      map_one' := by ext v i; simp [e]
      map_mul' := fun g₁ g₂ => by
        ext v i
        simp [e, map_mul, Module.End.mul_apply] }
  have hfinE : (Set.range fun g : G => ρE g).Finite := by
    refine hfin.image (fun T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) =>
      (e.toLinearMap.comp T).comp e.symm.toLinearMap) |>.subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨ρ g, ⟨g, rfl⟩, rfl⟩
  let S : Finset (E →ₗ[ℂ] E) := hfinE.toFinset
  have h1S : (1 : E →ₗ[ℂ] E) ∈ S := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨1, map_one ρE⟩
  -- Build the positive-definite Hermitian operator `P = ∑_{T ∈ S} T^* T`
  let P : E →ₗ[ℂ] E := ∑ T ∈ S, (LinearMap.adjoint T).comp T
  have hP_inner : ∀ x y : E, ⟪P x, y⟫_ℂ = ∑ T ∈ S, ⟪T x, T y⟫_ℂ := by
    intro x y
    simp only [P, LinearMap.sum_apply, LinearMap.comp_apply]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun T _ => ?_
    exact LinearMap.adjoint_inner_left T y (T x)
  have hP_symm : P.IsSymmetric := by
    intro x y
    rw [hP_inner]
    have hR : ⟪x, P y⟫_ℂ = ∑ T ∈ S, ⟪T x, T y⟫_ℂ := by
      simp only [P, LinearMap.sum_apply, LinearMap.comp_apply]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      exact LinearMap.adjoint_inner_right T x (T y)
    rw [hR]
  -- `P` is `ρE`-invariant: `⟪P (ρE g x), ρE g y⟫ = ⟪P x, y⟫`
  have hP_inv : ∀ g : G, ∀ x y : E, ⟪P (ρE g x), ρE g y⟫_ℂ = ⟪P x, y⟫_ℂ := by
    intro g x y
    rw [hP_inner, hP_inner]
    let f : (E →ₗ[ℂ] E) → (E →ₗ[ℂ] E) := fun T => T.comp (ρE g)
    have hf_maps : Set.MapsTo f (S : Set (E →ₗ[ℂ] E)) (S : Set (E →ₗ[ℂ] E)) := by
      intro T hT
      simp only [Finset.mem_coe, S, Set.Finite.mem_toFinset, Set.mem_range] at hT ⊢
      obtain ⟨h, rfl⟩ := hT
      exact ⟨h * g, by rw [map_mul]; rfl⟩
    have hf_inj : Set.InjOn f (S : Set (E →ₗ[ℂ] E)) := by
      intro T₁ _ T₂ _ hEq
      refine LinearMap.ext fun v => ?_
      have hv := congr_arg (fun L : E →ₗ[ℂ] E => L (ρE g⁻¹ v)) hEq
      simp only [f, LinearMap.comp_apply] at hv
      have h1 : ρE g (ρE g⁻¹ v) = v := by
        have := congr_arg (fun L : E →ₗ[ℂ] E => L v) (show ρE g * ρE g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
        simpa [Module.End.mul_apply] using this
      rwa [h1] at hv
    have hf_surj : Set.SurjOn f (S : Set (E →ₗ[ℂ] E)) (S : Set (E →ₗ[ℂ] E)) := by
      intro T hT
      simp only [Finset.mem_coe, S, Set.Finite.mem_toFinset, Set.mem_range] at hT
      obtain ⟨h, rfl⟩ := hT
      refine ⟨ρE (h * g⁻¹), ?_, ?_⟩
      · simp only [Finset.mem_coe, S, Set.Finite.mem_toFinset, Set.mem_range]
        exact ⟨h * g⁻¹, rfl⟩
      · simp only [f, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel_right]
    refine Finset.sum_bij (fun T _ => f T) (fun T hT => hf_maps hT) (fun T₁ h1 T₂ h2 h => hf_inj h1 h2 h)
      (fun T hT => by obtain ⟨T', hT', hEq⟩ := hf_surj hT; exact ⟨T', hT', hEq⟩) (fun T _ => rfl)
  -- Diagonalize `P` and take its positive square root `R` and inverse `Rinv`
  have hdim : Module.finrank ℂ E = n := finrank_euclideanSpace_fin
  let b := hP_symm.eigenvectorBasis hdim
  let ev := hP_symm.eigenvalues hdim
  have hev_pos : ∀ j : Fin n, 0 < ev j := by
    intro j
    have hbnorm : ‖b j‖ = 1 := b.orthonormal.1 j
    have hinner : RCLike.re ⟪P (b j), b j⟫_ℂ = ev j := by
      rw [show P (b j) = (ev j : ℂ) • b j from hP_symm.apply_eigenvectorBasis hdim j,
        inner_smul_left, inner_self_eq_norm_sq_to_K, hbnorm]
      simp
    have hge : (1 : ℝ) ≤ RCLike.re ⟪P (b j), b j⟫_ℂ := by
      rw [hP_inner, map_sum]
      have hterm : ∀ T ∈ S, (0 : ℝ) ≤ RCLike.re ⟪T (b j), T (b j)⟫_ℂ := fun T _ => by
        rw [inner_self_eq_norm_sq]; exact sq_nonneg _
      have hle := Finset.single_le_sum hterm h1S
      rw [Module.End.one_apply, inner_self_eq_norm_sq, hbnorm, one_pow] at hle
      exact hle
    linarith
  let R : E →ₗ[ℂ] E :=
    ∑ j : Fin n, (((Real.sqrt (ev j) : ℝ) : ℂ) • (LinearMap.toSpanSingleton ℂ E (b j)).comp
      (innerSL ℂ (b j)).toLinearMap)
  let Rinv : E →ₗ[ℂ] E :=
    ∑ j : Fin n, ((((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) • (LinearMap.toSpanSingleton ℂ E (b j)).comp
      (innerSL ℂ (b j)).toLinearMap)
  have hR_apply : ∀ v : E, R v = ∑ j : Fin n, ((Real.sqrt (ev j) : ℂ) * ⟪b j, v⟫_ℂ) • b j := by
    intro v
    simp only [R, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_smul]
  have hRinv_apply : ∀ v : E, Rinv v = ∑ j : Fin n, ((((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) * ⟪b j, v⟫_ℂ) • b j := by
    intro v
    simp only [Rinv, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_smul]
  have hbb_eq : ∀ j : Fin n, ⟪b j, b j⟫_ℂ = 1 := fun j => by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]; simp
  have hR_Rinv : ∀ v : E, R (Rinv v) = v := by
    intro v
    rw [hR_apply]
    have hcoeff : ∀ j : Fin n, ⟪b j, Rinv v⟫_ℂ = (((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) * ⟪b j, v⟫_ℂ := by
      intro j
      rw [hRinv_apply, inner_sum]
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right, hbb_eq j, mul_one]
      · intro k _ hkj
        rw [inner_smul_right, b.orthonormal.2 (Ne.symm hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hcoeff]
    have hsimp : ∀ j : Fin n,
        ((Real.sqrt (ev j) : ℂ) * ((((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) * ⟪b j, v⟫_ℂ)) • b j =
        ⟪b j, v⟫_ℂ • b j := by
      intro j
      have hne : Real.sqrt (ev j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hev_pos j))
      have h1 : (Real.sqrt (ev j) : ℂ) * (((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one]
      rw [← mul_assoc, h1, one_mul]
    simp_rw [hsimp]
    exact b.sum_repr' v
  have hRinv_R : ∀ v : E, Rinv (R v) = v := by
    intro v
    rw [hRinv_apply]
    have hcoeff : ∀ j : Fin n, ⟪b j, R v⟫_ℂ = (Real.sqrt (ev j) : ℂ) * ⟪b j, v⟫_ℂ := by
      intro j
      rw [hR_apply, inner_sum]
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right, hbb_eq j, mul_one]
      · intro k _ hkj
        rw [inner_smul_right, b.orthonormal.2 (Ne.symm hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    simp_rw [hcoeff]
    have hsimp : ∀ j : Fin n,
        ((((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) * ((Real.sqrt (ev j) : ℂ) * ⟪b j, v⟫_ℂ)) • b j =
        ⟪b j, v⟫_ℂ • b j := by
      intro j
      have hne : Real.sqrt (ev j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hev_pos j))
      have h1 : (((Real.sqrt (ev j))⁻¹ : ℝ) : ℂ) * (Real.sqrt (ev j) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hne, Complex.ofReal_one]
      rw [← mul_assoc, h1, one_mul]
    simp_rw [hsimp]
    exact b.sum_repr' v
  have hR_inner : ∀ x y : E, ⟪R x, R y⟫_ℂ = ⟪P x, y⟫_ℂ := by
    intro x y
    have hPx : P x = ∑ j : Fin n, ((ev j : ℂ) * ⟪b j, x⟫_ℂ) • b j := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, show P (b j) = (ev j : ℂ) • b j from hP_symm.apply_eigenvectorBasis hdim j,
        smul_smul, mul_comm]
    rw [hR_apply, hPx, sum_inner, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj_Ry : ⟪b j, R y⟫_ℂ = (Real.sqrt (ev j) : ℂ) * ⟪b j, y⟫_ℂ := by
      rw [hR_apply, inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, hbb_eq j, mul_one]
      · intro k _ hkj; rw [inner_smul_right, b.orthonormal.2 (Ne.symm hkj), mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [inner_smul_left, inner_smul_left, hbj_Ry, (starRingEnd ℂ).map_mul, (starRingEnd ℂ).map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal]
    have hsq : (Real.sqrt (ev j) : ℂ) * (Real.sqrt (ev j) : ℂ) = (ev j : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hev_pos j))]
    calc ((Real.sqrt (ev j) : ℂ) * (starRingEnd ℂ) ⟪b j, x⟫_ℂ) * ((Real.sqrt (ev j) : ℂ) * ⟪b j, y⟫_ℂ)
        = ((Real.sqrt (ev j) : ℂ) * (Real.sqrt (ev j) : ℂ)) * (starRingEnd ℂ) ⟪b j, x⟫_ℂ * ⟪b j, y⟫_ℂ := by ring
      _ = (ev j : ℂ) * (starRingEnd ℂ) ⟪b j, x⟫_ℂ * ⟪b j, y⟫_ℂ := by rw [hsq]
  -- Define `ρ' g = R ∘ ρE g ∘ Rinv`
  let ρ' : G →* (E →ₗ[ℂ] E) :=
    { toFun := fun g => (R.comp (ρE g)).comp Rinv
      map_one' := by refine LinearMap.ext fun v => ?_; simp [hR_Rinv]
      map_mul' := fun g₁ g₂ => by
        refine LinearMap.ext fun v => ?_
        simp only [Module.End.mul_apply, LinearMap.comp_apply, map_mul, hRinv_R] }
  refine ⟨ρ', ?_, ?_, ?_⟩
  · intro g x y
    simp only [ρ', MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply]
    rw [hR_inner, hP_inv, ← hR_inner, hR_Rinv, hR_Rinv]
  · refine hfinE.image (fun T : E →ₗ[ℂ] E => (R.comp T).comp Rinv) |>.subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨ρE g, ⟨g, rfl⟩, rfl⟩
  · ext g
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hg
      refine LinearMap.ext fun v => ?_
      have hv := congr_arg (fun L : E →ₗ[ℂ] E => Rinv (L (R (e v)))) hg
      simp only [ρ', MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply, Module.End.one_apply,
        hRinv_R, ρE, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at hv
      exact e.injective hv
    · intro hg
      refine LinearMap.ext fun v => ?_
      simp only [ρ', MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply, Module.End.one_apply,
        ρE, hg, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hR_Rinv]

/-! ### Step 5B: Jordan's Theorem for finite unitary representations on `EuclideanSpace ℂ (Fin n)` -/

section Jordan

variable {n : ℕ}

abbrev Euc (n : ℕ) := EuclideanSpace ℂ (Fin n)

noncomputable def opN {n : ℕ} (T : Euc n →ₗ[ℂ] Euc n) : ℝ :=
  ‖T.toContinuousLinearMap‖

lemma opN_nonneg (T : Euc n →ₗ[ℂ] Euc n) : 0 ≤ opN T := norm_nonneg _

lemma opN_apply_le (T : Euc n →ₗ[ℂ] Euc n) (x : Euc n) : ‖T x‖ ≤ opN T * ‖x‖ :=
  T.toContinuousLinearMap.le_opNorm x

lemma opN_le_of_bound {T : Euc n →ₗ[ℂ] Euc n} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : Euc n, ‖T x‖ ≤ C * ‖x‖) : opN T ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC h

lemma opN_mul_le (A B : Euc n →ₗ[ℂ] Euc n) : opN (A * B) ≤ opN A * opN B := by
  apply opN_le_of_bound (mul_nonneg (opN_nonneg A) (opN_nonneg B))
  intro x
  calc ‖(A * B) x‖ = ‖A (B x)‖ := rfl
    _ ≤ opN A * ‖B x‖ := opN_apply_le A (B x)
    _ ≤ opN A * (opN B * ‖x‖) := mul_le_mul_of_nonneg_left (opN_apply_le B x) (opN_nonneg A)
    _ = opN A * opN B * ‖x‖ := by ring

lemma opN_add_le (A B : Euc n →ₗ[ℂ] Euc n) : opN (A + B) ≤ opN A + opN B := by
  apply opN_le_of_bound (add_nonneg (opN_nonneg A) (opN_nonneg B))
  intro x
  calc ‖(A + B) x‖ = ‖A x + B x‖ := rfl
    _ ≤ ‖A x‖ + ‖B x‖ := norm_add_le _ _
    _ ≤ opN A * ‖x‖ + opN B * ‖x‖ := add_le_add (opN_apply_le A x) (opN_apply_le B x)
    _ = (opN A + opN B) * ‖x‖ := by ring

lemma opN_sub_le (A B : Euc n →ₗ[ℂ] Euc n) : opN (A - B) ≤ opN A + opN B := by
  apply opN_le_of_bound (add_nonneg (opN_nonneg A) (opN_nonneg B))
  intro x
  calc ‖(A - B) x‖ = ‖A x - B x‖ := rfl
    _ ≤ ‖A x‖ + ‖B x‖ := norm_sub_le _ _
    _ ≤ opN A * ‖x‖ + opN B * ‖x‖ := add_le_add (opN_apply_le A x) (opN_apply_le B x)
    _ = (opN A + opN B) * ‖x‖ := by ring

lemma opN_eq_zero_iff (T : Euc n →ₗ[ℂ] Euc n) : opN T = 0 ↔ T = 0 := by
  constructor
  · intro h
    refine LinearMap.ext fun x => ?_
    have hx := opN_apply_le T x
    rw [h, zero_mul] at hx
    exact norm_eq_zero.mp (le_antisymm hx (norm_nonneg _))
  · intro h
    rw [h]
    apply le_antisymm (opN_le_of_bound le_rfl fun x => by simp) (opN_nonneg _)

lemma opN_unitary_left {U : Euc n →ₗ[ℂ] Euc n} (hU : ∀ x, ‖U x‖ = ‖x‖) (A : Euc n →ₗ[ℂ] Euc n) :
    opN (U * A) = opN A := by
  apply le_antisymm
  · apply opN_le_of_bound (opN_nonneg A)
    intro x
    change ‖U (A x)‖ ≤ opN A * ‖x‖
    rw [hU]
    exact opN_apply_le A x
  · apply opN_le_of_bound (opN_nonneg (U * A))
    intro x
    rw [← hU (A x)]
    exact opN_apply_le (U * A) x

lemma opN_unitary_right {U Uinv : Euc n →ₗ[ℂ] Euc n} (hU : ∀ x, ‖U x‖ = ‖x‖)
    (hinv : U * Uinv = 1) (A : Euc n →ₗ[ℂ] Euc n) :
    opN (A * U) = opN A := by
  have hUinv : ∀ x, ‖Uinv x‖ = ‖x‖ := fun x => by
    rw [← hU (Uinv x)]
    have h1 : U (Uinv x) = x := by
      have := congr_arg (fun L : Euc n →ₗ[ℂ] Euc n => L x) hinv
      simpa [Module.End.mul_apply] using this
    rw [h1]
  apply le_antisymm
  · apply opN_le_of_bound (opN_nonneg A)
    intro x
    change ‖A (U x)‖ ≤ opN A * ‖x‖
    rw [← hU x]
    exact opN_apply_le A (U x)
  · apply opN_le_of_bound (opN_nonneg (A * U))
    intro x
    have h1 : A x = (A * U) (Uinv x) := by
      change A x = A (U (Uinv x))
      have := congr_arg (fun L : Euc n →ₗ[ℂ] Euc n => L x) hinv
      simp only [Module.End.mul_apply, Module.End.one_apply] at this
      rw [this]
    rw [h1, ← hUinv x]
    exact opN_apply_le (A * U) (Uinv x)

/-- Every unitary operator `C ≠ 1` on `Euc n` has an eigenvalue `μ ≠ 1`. -/
lemma unitary_exists_eigenvalue_ne_one {C : Euc n →ₗ[ℂ] Euc n}
    (hunit : ∀ x y, ⟪C x, C y⟫_ℂ = ⟪x, y⟫_ℂ) (hne : C ≠ 1) :
    ∃ μ : ℂ, μ ≠ 1 ∧ ∃ v : Euc n, v ≠ 0 ∧ C v = μ • v := by
  -- Prove by strong induction on `finrank ℂ W` for any `C`-invariant subspace `W`
  suffices hsub : ∀ d : ℕ, ∀ W : Submodule ℂ (Euc n), Module.finrank ℂ W = d →
      (∀ w ∈ W, C w ∈ W) → (∀ μ : ℂ, μ ≠ 1 → ∀ w ∈ W, w ≠ 0 → C w ≠ μ • w) →
      ∀ w ∈ W, C w = w by
    by_contra h
    push Not at h
    apply hne
    refine LinearMap.ext fun x => ?_
    exact hsub (Module.finrank ℂ (⊤ : Submodule ℂ (Euc n))) ⊤ rfl (fun _ _ => trivial)
      (fun μ hμ w _ hw => h μ hμ w hw) x trivial
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro W hdim hW hnoev
    by_cases hW0 : d = 0
    · intro w hw
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp (hdim.trans hW0)
      rw [hbot, Submodule.mem_bot] at hw
      rw [hw, map_zero]
    · -- `W` is nontrivial, so `C|_W` has an eigenvalue `μ` (over `ℂ` algebraically closed)!
      have hnt : Nontrivial W := by
        have hpos : 0 < Module.finrank ℂ W := by omega
        exact Module.nontrivial_of_finrank_pos hpos
      let CW : W →ₗ[ℂ] W := C.restrict hW
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue CW
      obtain ⟨⟨v, hvW⟩, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
      have hv_ne0 : v ≠ 0 := fun h0 => hv.2 (Subtype.ext h0)
      have hCv : C v = μ • v := congr_arg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)
      have hμ1 : μ = 1 := by
        by_contra hμ_ne
        exact hnoev μ hμ_ne v hvW hv_ne0 hCv
      rw [hμ1, one_smul] at hCv
      -- Let `W' = W ⊓ (ℂ ∙ v)ᗮ`; then `C` preserves `W'` and `finrank W' < d`!
      let W' : Submodule ℂ (Euc n) := W ⊓ (Submodule.span ℂ ({v} : Set (Euc n)))ᗮ
      have hW'_inv : ∀ w ∈ W', C w ∈ W' := by
        intro w ⟨hwW, hwO⟩
        refine ⟨hW w hwW, ?_⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal] at hwO ⊢
        intro u hu
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨a, rfl⟩ := hu
        rw [inner_smul_left, ← hCv, hunit, ← inner_smul_left]
        exact hwO (a • v) (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
      have hW'_lt : Module.finrank ℂ W' < d := by
        rw [← hdim]
        apply Submodule.finrank_lt_finrank_of_lt
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hv_in : v ∈ W' := heq.symm ▸ hvW
        have hv_orth : ⟪v, v⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal _ v).mp hv_in.2 v (Submodule.subset_span (Set.mem_singleton _))
        exact hv_ne0 (inner_self_eq_zero.mp hv_orth)
      have hW'_fix : ∀ w ∈ W', C w = w :=
        ih (Module.finrank ℂ W') hW'_lt W' rfl hW'_inv
          (fun μ hμ w hw => hnoev μ hμ w hw.1)
      -- Every `w ∈ W` decomposes as `w = a • v + w'` with `w' ∈ W'`!
      intro w hw
      let a : ℂ := ⟪v, w⟫_ℂ / ⟪v, v⟫_ℂ
      let w' : Euc n := w - a • v
      have hw'_mem : w' ∈ W' := by
        refine ⟨Submodule.sub_mem W hw (Submodule.smul_mem W a hvW), ?_⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal]
        intro u hu
        rw [Submodule.mem_span_singleton] at hu
        obtain ⟨c, rfl⟩ := hu
        have hvv : ⟪v, v⟫_ℂ ≠ 0 := fun h0 => hv_ne0 (inner_self_eq_zero.mp h0)
        simp only [w', a, inner_smul_left, inner_sub_right, inner_smul_right]
        field_simp [hvv]
        ring
      have hCw' : C w' = w' := hW'_fix w' hw'_mem
      have hw_eq : w = a • v + w' := by simp [w']
      rw [hw_eq, map_add, map_smul, hCv, hCw']

/-- Commutator descent lemma: two elements `g₁, g₂` of a finite-image unitary representation `ρ`
with `opN (ρ g₁ - 1) < 1 / 2` and `opN (ρ g₂ - 1) < 1 / 2` have commuting images! -/
lemma unitary_comm_of_close {G : Type*} [Group G]
    (ρ : G →* (Euc n →ₗ[ℂ] Euc n))
    (hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hfin : (Set.range fun g : G => ρ g).Finite)
    {g₁ g₂ : G} (h1 : opN (ρ g₁ - 1) < 1 / 2) (h2 : opN (ρ g₂ - 1) < 1 / 2) :
    ρ g₁ * ρ g₂ = ρ g₂ * ρ g₁ := by
  have hnorm_u : ∀ g : G, ∀ x : Euc n, ‖ρ g x‖ = ‖x‖ := by
    intro g x
    have h := hunit g x x
    simp only [inner_self_eq_norm_sq_to_K] at h
    have hr : ‖ρ g x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (ρ g x), norm_nonneg x]
  have hcomm_bound : ∀ a b : G,
      opN (ρ (a * b * a⁻¹ * b⁻¹) - 1) ≤ 2 * opN (ρ a - 1) * opN (ρ b - 1) := by
    intro a b
    have hident : ρ (a * b * a⁻¹ * b⁻¹) - 1 =
        ((ρ a - 1) * (ρ b - 1) - (ρ b - 1) * (ρ a - 1)) * (ρ a⁻¹ * ρ b⁻¹) := by
      have ha : ρ a * ρ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have hb : ρ b * ρ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have hba : ρ b * ρ a * (ρ a⁻¹ * ρ b⁻¹) = 1 := by
        calc ρ b * ρ a * (ρ a⁻¹ * ρ b⁻¹)
            = ρ b * (ρ a * ρ a⁻¹) * ρ b⁻¹ := by simp only [mul_assoc]
          _ = 1 := by rw [ha, mul_one, hb]
      calc ρ (a * b * a⁻¹ * b⁻¹) - 1
          = (ρ a * ρ b - ρ b * ρ a) * (ρ a⁻¹ * ρ b⁻¹) := by
            rw [sub_mul, hba, map_mul, map_mul, map_mul, mul_assoc, mul_assoc]
        _ = ((ρ a - 1) * (ρ b - 1) - (ρ b - 1) * (ρ a - 1)) * (ρ a⁻¹ * ρ b⁻¹) := by
            congr 1; noncomm_ring
    rw [hident]
    have hunit_ab : ∀ x, ‖(ρ a⁻¹ * ρ b⁻¹) x‖ = ‖x‖ := fun x => by
      change ‖ρ a⁻¹ (ρ b⁻¹ x)‖ = ‖x‖
      rw [hnorm_u, hnorm_u]
    have hinv_ab : (ρ a⁻¹ * ρ b⁻¹) * (ρ b * ρ a) = 1 := by
      calc (ρ a⁻¹ * ρ b⁻¹) * (ρ b * ρ a)
          = ρ a⁻¹ * (ρ b⁻¹ * ρ b) * ρ a := by simp only [mul_assoc]
        _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one, mul_one, ← map_mul, inv_mul_cancel, map_one]
    rw [opN_unitary_right hunit_ab hinv_ab]
    calc opN ((ρ a - 1) * (ρ b - 1) - (ρ b - 1) * (ρ a - 1))
        ≤ opN ((ρ a - 1) * (ρ b - 1)) + opN ((ρ b - 1) * (ρ a - 1)) := opN_sub_le _ _
      _ ≤ opN (ρ a - 1) * opN (ρ b - 1) + opN (ρ b - 1) * opN (ρ a - 1) :=
          add_le_add (opN_mul_le _ _) (opN_mul_le _ _)
      _ = 2 * opN (ρ a - 1) * opN (ρ b - 1) := by ring
  -- Define iterated commutator sequence `seq 0 = g₂`, `seq (k+1) = [g₁, seq k]`
  let seq : ℕ → G := Nat.rec g₂ (fun _ x => g₁ * x * g₁⁻¹ * x⁻¹)
  have hseq_lt : ∀ k : ℕ, opN (ρ (seq k) - 1) < 1 / 2 := by
    intro k
    induction k with
    | zero => exact h2
    | succ k ih =>
      calc opN (ρ (seq (k + 1)) - 1)
          ≤ 2 * opN (ρ g₁ - 1) * opN (ρ (seq k) - 1) := hcomm_bound g₁ (seq k)
        _ < 1 * (1 / 2) := by
            have hnn1 := opN_nonneg (ρ g₁ - 1)
            have hnn2 := opN_nonneg (ρ (seq k) - 1)
            nlinarith
        _ = 1 / 2 := one_mul _
  have hseq_dec : ∀ k : ℕ, ρ (seq k) ≠ 1 → opN (ρ (seq (k + 1)) - 1) < opN (ρ (seq k) - 1) := by
    intro k hne
    have hpos : 0 < opN (ρ (seq k) - 1) := by
      rcases eq_or_lt_of_le (opN_nonneg (ρ (seq k) - 1)) with h0 | hlt
      · exfalso; exact hne (sub_eq_zero.mp ((opN_eq_zero_iff _).mp h0.symm))
      · exact hlt
    have hbd := hcomm_bound g₁ (seq k)
    nlinarith
  -- Some `k` must have `ρ (seq k) = 1` (since `Set.range ρ` is finite!)
  have hex : ∃ k : ℕ, ρ (seq k) = 1 := by
    by_contra hall
    push Not at hall
    have hstrict : StrictAnti (fun k : ℕ => opN (ρ (seq k) - 1)) :=
      strictAnti_nat_of_succ_lt fun k => hseq_dec k (hall k)
    have hinj : Function.Injective (fun k : ℕ => ρ (seq k)) := by
      intro k₁ k₂ hEq
      dsimp only at hEq
      by_contra hne
      have h1' : opN (ρ (seq k₁) - 1) ≠ opN (ρ (seq k₂) - 1) := hstrict.injective.ne hne
      exact h1' (by rw [hEq])
    exact Set.infinite_range_of_injective hinj (hfin.subset fun _ ⟨k, hk⟩ => ⟨seq k, hk⟩)
  classical
  let k := Nat.find hex
  have hk_eq : ρ (seq k) = 1 := Nat.find_spec hex
  cases hk : k with
  | zero =>
    rw [hk] at hk_eq
    change ρ g₂ = 1 at hk_eq
    rw [hk_eq, mul_one, one_mul]
  | succ k' =>
    cases hk' : k' with
    | zero =>
      rw [hk, hk'] at hk_eq
      change ρ (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) = 1 at hk_eq
      have hmul : ρ g₁ * ρ g₂ = ρ (g₁ * g₂ * g₁⁻¹ * g₂⁻¹) * (ρ g₂ * ρ g₁) := by
        simp only [← map_mul]; congr 1; group
      rw [hmul, hk_eq, one_mul]
    | succ m =>
      exfalso
      have hC_ne : ρ (seq (m + 1)) ≠ 1 := Nat.find_min hex (by omega : m + 1 < k)
      have hAC_one : ρ (seq (m + 2)) = 1 := by rwa [hk, hk'] at hk_eq
      set A := ρ g₁
      set X := ρ (seq m)
      set Xinv := ρ (seq m)⁻¹
      set C := ρ (seq (m + 1))
      have hAC : A * C = C * A := by
        have hmul : A * C = ρ (seq (m + 2)) * (C * A) := by
          change ρ g₁ * ρ (seq (m + 1)) = ρ (g₁ * seq (m + 1) * g₁⁻¹ * (seq (m + 1))⁻¹) *
            (ρ (seq (m + 1)) * ρ g₁)
          simp only [← map_mul]; congr 1; group
        rw [hmul, hAC_one, one_mul]
      have hAX : A * Xinv = Xinv * ρ (seq (m + 1))⁻¹ * A := by
        change ρ g₁ * ρ (seq m)⁻¹ = ρ (seq m)⁻¹ * ρ (g₁ * seq m * g₁⁻¹ * (seq m)⁻¹)⁻¹ * ρ g₁
        simp only [← map_mul]; congr 1; group
      obtain ⟨μ, hμ_ne, v₀, hv₀_ne, hCv₀⟩ := unitary_exists_eigenvalue_ne_one (hunit (seq (m + 1))) hC_ne
      let W : Submodule ℂ (Euc n) := LinearMap.ker (C - μ • LinearMap.id)
      have hW_nt : Nontrivial W :=
        ⟨⟨⟨v₀, by
            simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero]
            exact hCv₀⟩, 0, fun h => hv₀_ne (congr_arg Subtype.val h)⟩⟩
      have hAW : ∀ w ∈ W, A w ∈ W := by
        intro w hw
        simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero] at hw ⊢
        have h1' : C (A w) = A (C w) := by
          have := congr_arg (fun L : Euc n →ₗ[ℂ] Euc n => L w) hAC.symm
          simpa [Module.End.mul_apply] using this
        rw [h1', hw, map_smul]
      obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue (A.restrict hAW)
      obtain ⟨⟨v, hvW⟩, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hlam
      have hv_ne0 : v ≠ 0 := fun h0 => hv.2 (Subtype.ext h0)
      have hAv : A v = lam • v := congr_arg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)
      have hCv : C v = μ • v := by
        simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero] at hvW
        exact hvW
      have hμ_ne0 : μ ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hCv
        have := hnorm_u (seq (m + 1)) v
        rw [show ρ (seq (m + 1)) v = C v from rfl, hCv, norm_zero] at this
        exact hv_ne0 (norm_eq_zero.mp this.symm)
      have hCinv_v : ρ (seq (m + 1))⁻¹ v = μ⁻¹ • v := by
        have h1' : C (ρ (seq (m + 1))⁻¹ v) = v := by
          have := congr_arg (fun L : Euc n →ₗ[ℂ] Euc n => L v)
            (show C * ρ (seq (m + 1))⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
          simpa [Module.End.mul_apply] using this
        have h2' : C (μ⁻¹ • v) = v := by rw [map_smul, hCv, smul_smul, inv_mul_cancel₀ hμ_ne0, one_smul]
        have hsub : C (ρ (seq (m + 1))⁻¹ v - μ⁻¹ • v) = 0 := by rw [map_sub, h1', h2', sub_self]
        have hn0 : ‖ρ (seq (m + 1))⁻¹ v - μ⁻¹ • v‖ = 0 := by
          rw [← hnorm_u (seq (m + 1)), show ρ (seq (m + 1)) _ = C _ from rfl, hsub, norm_zero]
        exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
      have hA_Xinv_v : A (Xinv v) = (lam * μ⁻¹) • Xinv v := by
        have := congr_arg (fun L : Euc n →ₗ[ℂ] Euc n => L v) hAX
        simp only [Module.End.mul_apply] at this
        rw [this, hAv, map_smul, hCinv_v, map_smul, map_smul, smul_smul]
      have hlam_norm : (starRingEnd ℂ) lam * lam = 1 := by
        have h1' := hunit g₁ v v
        rw [show ρ g₁ v = A v from rfl, hAv, inner_smul_left, inner_smul_right] at h1'
        have hvv : ⟪v, v⟫_ℂ ≠ 0 := fun h0 => hv_ne0 (inner_self_eq_zero.mp h0)
        have h2' : ((starRingEnd ℂ) lam * lam) * ⟪v, v⟫_ℂ = 1 * ⟪v, v⟫_ℂ := by
          rw [one_mul]; calc ((starRingEnd ℂ) lam * lam) * ⟪v, v⟫_ℂ
              = (starRingEnd ℂ) lam * (lam * ⟪v, v⟫_ℂ) := by ring
            _ = ⟪v, v⟫_ℂ := h1'
        exact mul_right_cancel₀ hvv h2'
      have horth : ⟪v, Xinv v⟫_ℂ = 0 := by
        have h1' := hunit g₁ v (Xinv v)
        rw [show ρ g₁ v = A v from rfl, show ρ g₁ (Xinv v) = A (Xinv v) from rfl,
          hAv, hA_Xinv_v, inner_smul_left, inner_smul_right] at h1'
        have h2' : μ⁻¹ * ⟪v, Xinv v⟫_ℂ = ⟪v, Xinv v⟫_ℂ := by
          calc μ⁻¹ * ⟪v, Xinv v⟫_ℂ
              = ((starRingEnd ℂ) lam * lam) * μ⁻¹ * ⟪v, Xinv v⟫_ℂ := by rw [hlam_norm, one_mul]
            _ = (starRingEnd ℂ) lam * ((lam * μ⁻¹) * ⟪v, Xinv v⟫_ℂ) := by ring
            _ = ⟪v, Xinv v⟫_ℂ := h1'
        have hsub : (μ⁻¹ - 1) * ⟪v, Xinv v⟫_ℂ = 0 := by rw [sub_mul, one_mul, h2', sub_self]
        have hμinv_ne : μ⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr fun h1 => hμ_ne (inv_eq_one.mp h1)
        exact (mul_eq_zero.mp hsub).resolve_left hμinv_ne
      have hsq : ‖(Xinv - 1) v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
        change ‖Xinv v - v‖ ^ 2 = 2 * ‖v‖ ^ 2
        rw [norm_sub_sq (𝕜 := ℂ), hnorm_u (seq m)⁻¹,
          show ⟪Xinv v, v⟫_ℂ = (starRingEnd ℂ) ⟪v, Xinv v⟫_ℂ from (inner_conj_symm _ _).symm,
          horth, map_zero, map_zero]
        ring
      have hop_eq : opN (Xinv - 1) = opN (X - 1) := by
        have h1' : X * (Xinv - 1) = -(X - 1) := by
          have hXX : X * Xinv = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
          rw [mul_sub, hXX, mul_one]; abel
        have h2' : opN (-(X - 1)) = opN (X - 1) := by
          apply le_antisymm
          · exact opN_le_of_bound (opN_nonneg _) fun x => by
              change ‖-((X - 1) x)‖ ≤ _; rw [norm_neg]; exact opN_apply_le _ _
          · exact opN_le_of_bound (opN_nonneg _) fun x => by
              rw [← norm_neg ((X - 1) x)]; exact opN_apply_le (-(X - 1)) x
        rw [← h2', ← h1', opN_unitary_left (hnorm_u (seq m))]
      have hlt : opN (Xinv - 1) < 1 / 2 := by rw [hop_eq]; exact hseq_lt m
      have hle := opN_apply_le (Xinv - 1) v
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne0
      have hlt2 : ‖(Xinv - 1) v‖ < (1 / 2) * ‖v‖ := by
        calc ‖(Xinv - 1) v‖ ≤ opN (Xinv - 1) * ‖v‖ := hle
          _ < (1 / 2) * ‖v‖ := mul_lt_mul_of_pos_right hlt hv_pos
      have hsq_lt : ‖(Xinv - 1) v‖ ^ 2 < (1 / 4) * ‖v‖ ^ 2 := by
        nlinarith [norm_nonneg ((Xinv - 1) v)]
      nlinarith

/-- Jordan's theorem bound `J(n) = (8*n + 1)^(2*n*n)`. -/
def jordanBound (n : ℕ) : ℕ := (8 * n + 1) ^ (2 * n * n)

/-- Jordan's theorem for finite-image unitary representations:
there exists a finite-index subgroup `K ≤ G` of index `≤ jordanBound n` such that
`ρ` maps `K` into an abelian subgroup (so `Subgroup.map K.subtype (commutator K) ≤ ρ.ker`). -/
theorem jordan_unitary {G : Type*} [Group G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* (Euc n →ₗ[ℂ] Euc n))
    (hunit : ∀ g x y, ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hfin : (Set.range fun g : G => ρ g).Finite) :
    ∃ K : Subgroup G, K.FiniteIndex ∧ K.index ≤ jordanBound n ∧
      Subgroup.map K.subtype (commutator K) ≤ MonoidHom.ker ρ := by
  have hnorm_u : ∀ g : G, ∀ x : Euc n, ‖ρ g x‖ = ‖x‖ := by
    intro g x
    have h := hunit g x x
    simp only [inner_self_eq_norm_sq_to_K] at h
    have hr : ‖ρ g x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (ρ g x), norm_nonneg x]
  let S : Set G := {g : G | opN (ρ g - 1) < 1 / 2}
  let K : Subgroup G := Subgroup.closure S
  -- First, show `ρ` commutes on `K` (since `ρ` commutes on `S` by `unitary_comm_of_close`!)
  have hcomm_K : ∀ a ∈ K, ∀ b ∈ K, ρ a * ρ b = ρ b * ρ a := by
    have hcomm_S : ∀ a ∈ S, ∀ b ∈ S, ρ a * ρ b = ρ b * ρ a := fun a ha b hb =>
      unitary_comm_of_close ρ hunit hfin ha hb
    -- Show `∀ a ∈ S, ∀ b ∈ K, ρ a * ρ b = ρ b * ρ a`
    have hSK : ∀ a ∈ S, ∀ b ∈ K, ρ a * ρ b = ρ b * ρ a := by
      intro a ha b hb
      induction hb using Subgroup.closure_induction with
      | mem x hx => exact hcomm_S a ha x hx
      | one => simp
      | mul x y _ _ hx hy =>
        rw [map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc]
      | inv x _ hx =>
        have h1 : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
        have h2 : ρ x⁻¹ * ρ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
        calc ρ a * ρ x⁻¹
            = ρ x⁻¹ * (ρ x * ρ a) * ρ x⁻¹ := by rw [← mul_assoc, h2, one_mul]
          _ = ρ x⁻¹ * (ρ a * ρ x) * ρ x⁻¹ := by rw [hx]
          _ = ρ x⁻¹ * ρ a * (ρ x * ρ x⁻¹) := by simp only [mul_assoc]
          _ = ρ x⁻¹ * ρ a := by rw [h1, mul_one]
    intro a ha b hb
    induction ha using Subgroup.closure_induction with
    | mem x hx => exact hSK x hx b hb
    | one => simp
    | mul x y _ _ hx hy =>
      rw [map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
    | inv x _ hx =>
      have h1 : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      have h2 : ρ x⁻¹ * ρ x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      calc ρ x⁻¹ * ρ b
          = ρ x⁻¹ * (ρ b * (ρ x * ρ x⁻¹)) := by rw [h1, mul_one]
        _ = ρ x⁻¹ * ((ρ b * ρ x) * ρ x⁻¹) := by rw [mul_assoc]
        _ = ρ x⁻¹ * ((ρ x * ρ b) * ρ x⁻¹) := by rw [hx]
        _ = (ρ x⁻¹ * ρ x) * (ρ b * ρ x⁻¹) := by simp only [mul_assoc]
        _ = ρ b * ρ x⁻¹ := by rw [h2, one_mul]
  have hcomm_ker : Subgroup.map K.subtype (commutator K) ≤ MonoidHom.ker ρ := by
    rw [Subgroup.map_le_iff_le_comap, commutator_eq_closure]
    rw [Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    change ρ (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) = 1
    rw [map_mul, map_mul, map_mul, hcomm_K a.1 a.2 b.1 b.2]
    calc ρ b.1 * ρ a.1 * ρ a.1⁻¹ * ρ b.1⁻¹
        = ρ b.1 * (ρ a.1 * ρ a.1⁻¹) * ρ b.1⁻¹ := by simp only [mul_assoc]
      _ = 1 := by rw [← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel, map_one]
  -- Now bound `K.index ≤ (8*n + 1)^(2*n*n)` by coordinate bucketing on `[-1, 1]`!
  let B := Finset.Icc (-(4 * (n : ℤ))) (4 * (n : ℤ))
  have hB_card : B.card = 8 * n + 1 := by
    rw [Int.card_Icc]; omega
  let eBasis : Fin n → Euc n := fun j => WithLp.toLp 2 (Pi.single j 1)
  have heBasis_norm : ∀ j : Fin n, ‖eBasis j‖ = 1 := by
    intro j
    rw [EuclideanSpace.norm_eq]
    simp [eBasis, Pi.single_apply, apply_ite norm]
  have hcoord_le1 : ∀ (g : G) (i j : Fin n),
      |((ρ g (eBasis j)).ofLp i).re| ≤ 1 ∧ |((ρ g (eBasis j)).ofLp i).im| ≤ 1 := by
    intro g i j
    have hle : ‖(ρ g (eBasis j)).ofLp i‖ ≤ 1 := by
      have h1 : ‖(ρ g (eBasis j)).ofLp i‖ ≤ ‖ρ g (eBasis j)‖ := PiLp.norm_apply_le _ i
      rwa [hnorm_u, heBasis_norm] at h1
    exact ⟨le_trans (Complex.abs_re_le_norm _) hle, le_trans (Complex.abs_im_le_norm _) hle⟩
  let bucketVal (x : ℝ) (hx : |x| ≤ 1) : B :=
    ⟨⌊(4 * (n : ℝ)) * x⌋, by
      rw [Finset.mem_Icc]
      have habs := abs_le.mp hx
      have hn0 : (0 : ℝ) ≤ 4 * (n : ℝ) := by positivity
      constructor
      · rw [Int.le_floor]
        push_cast
        nlinarith
      · have hlt : ⌊(4 * (n : ℝ)) * x⌋ ≤ (4 * (n : ℤ)) := by
          rw [Int.floor_le_iff]
          push_cast
          nlinarith
        exact hlt⟩
  let bucketMap (g : G) : Fin n × Fin n × Bool → B := fun ⟨i, j, b⟩ =>
    if b then bucketVal ((ρ g (eBasis j)).ofLp i).re (hcoord_le1 g i j).1
    else bucketVal ((ρ g (eBasis j)).ofLp i).im (hcoord_le1 g i j).2
  -- Show: if `bucketMap g₁ = bucketMap g₂`, then `opN (ρ (g₁⁻¹ * g₂) - 1) < 1/2`, so `g₁⁻¹ * g₂ ∈ K`!
  have hbucket_close : ∀ g₁ g₂ : G, bucketMap g₁ = bucketMap g₂ → g₁⁻¹ * g₂ ∈ K := by
    intro g₁ g₂ hEq
    apply Subgroup.subset_closure
    change opN (ρ (g₁⁻¹ * g₂) - 1) < 1 / 2
    have hrewrite : ρ (g₁⁻¹ * g₂) - 1 = ρ g₁⁻¹ * (ρ g₂ - ρ g₁) := by
      rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
    rw [hrewrite, opN_unitary_left (hnorm_u g₁⁻¹)]
    -- Entrywise bound: `‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖² ≤ 2 / (4n)² = 1 / (8n²)`
    have hentry : ∀ i j : Fin n,
        ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ ^ 2 ≤ 1 / (8 * (n : ℝ) ^ 2) := by
      intro i j
      have hre_eq : ⌊(4 * (n : ℝ)) * ((ρ g₁ (eBasis j)).ofLp i).re⌋ =
          ⌊(4 * (n : ℝ)) * ((ρ g₂ (eBasis j)).ofLp i).re⌋ := by
        have := congr_arg Subtype.val (congr_fun hEq (i, j, true))
        simpa [bucketMap, bucketVal] using this
      have him_eq : ⌊(4 * (n : ℝ)) * ((ρ g₁ (eBasis j)).ofLp i).im⌋ =
          ⌊(4 * (n : ℝ)) * ((ρ g₂ (eBasis j)).ofLp i).im⌋ := by
        have := congr_arg Subtype.val (congr_fun hEq (i, j, false))
        simpa [bucketMap, bucketVal] using this
      have hdiff_floor : ∀ x y : ℝ, ⌊x⌋ = ⌊y⌋ → (y - x) ^ 2 ≤ 1 := by
        intro x y hfl
        have hx1 := Int.floor_le x
        have hx2 := Int.lt_floor_add_one x
        have hy1 := Int.floor_le y
        have hy2 := Int.lt_floor_add_one y
        rw [hfl] at hx1 hx2
        nlinarith
      have hre_sq : (((ρ g₂ (eBasis j)).ofLp i).re - ((ρ g₁ (eBasis j)).ofLp i).re) ^ 2 ≤
          1 / (16 * (n : ℝ) ^ 2) := by
        have h1 := hdiff_floor _ _ hre_eq
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have h2 : (4 * (n : ℝ)) ^ 2 * (((ρ g₂ (eBasis j)).ofLp i).re - ((ρ g₁ (eBasis j)).ofLp i).re) ^ 2 ≤ 1 := by
          have : (4 * (n : ℝ) * ((ρ g₂ (eBasis j)).ofLp i).re - 4 * (n : ℝ) * ((ρ g₁ (eBasis j)).ofLp i).re) ^ 2 =
              (4 * (n : ℝ)) ^ 2 * (((ρ g₂ (eBasis j)).ofLp i).re - ((ρ g₁ (eBasis j)).ofLp i).re) ^ 2 := by ring
          linarith
        rw [le_div_iff₀ (by positivity)]
        linarith
      have him_sq : (((ρ g₂ (eBasis j)).ofLp i).im - ((ρ g₁ (eBasis j)).ofLp i).im) ^ 2 ≤
          1 / (16 * (n : ℝ) ^ 2) := by
        have h1 := hdiff_floor _ _ him_eq
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have h2 : (4 * (n : ℝ)) ^ 2 * (((ρ g₂ (eBasis j)).ofLp i).im - ((ρ g₁ (eBasis j)).ofLp i).im) ^ 2 ≤ 1 := by
          have : (4 * (n : ℝ) * ((ρ g₂ (eBasis j)).ofLp i).im - 4 * (n : ℝ) * ((ρ g₁ (eBasis j)).ofLp i).im) ^ 2 =
              (4 * (n : ℝ)) ^ 2 * (((ρ g₂ (eBasis j)).ofLp i).im - ((ρ g₁ (eBasis j)).ofLp i).im) ^ 2 := by ring
          linarith
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hnsq : ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ ^ 2 =
          (((ρ g₂ (eBasis j)).ofLp i).re - ((ρ g₁ (eBasis j)).ofLp i).re) ^ 2 +
          (((ρ g₂ (eBasis j)).ofLp i).im - ((ρ g₁ (eBasis j)).ofLp i).im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        change ((ρ g₂ (eBasis j)).ofLp i - (ρ g₁ (eBasis j)).ofLp i).re *
            ((ρ g₂ (eBasis j)).ofLp i - (ρ g₁ (eBasis j)).ofLp i).re +
            ((ρ g₂ (eBasis j)).ofLp i - (ρ g₁ (eBasis j)).ofLp i).im *
            ((ρ g₂ (eBasis j)).ofLp i - (ρ g₁ (eBasis j)).ofLp i).im = _
        simp [sq]
      rw [hnsq]
      have hadd : (1 : ℝ) / (16 * (n : ℝ) ^ 2) + 1 / (16 * (n : ℝ) ^ 2) = 1 / (8 * (n : ℝ) ^ 2) := by
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
        field_simp; ring
      linarith
    -- Now bound `‖(ρ g₂ - ρ g₁) x‖ ≤ (3 / 8) * ‖x‖` (since `1/8 < (3/8)^2 = 9/64`!)
    have hop_le : opN (ρ g₂ - ρ g₁) ≤ 3 / 8 := by
      apply opN_le_of_bound (by norm_num)
      intro x
      have hx_expand : x = ∑ j : Fin n, x.ofLp j • eBasis j := by
        ext i
        simp [eBasis, Pi.single_apply]
      have hT_coord : ∀ i : Fin n,
          ((ρ g₂ - ρ g₁) x).ofLp i = ∑ j : Fin n, x.ofLp j * ((ρ g₂ - ρ g₁) (eBasis j)).ofLp i := by
        intro i
        conv_lhs => rw [hx_expand]
        rw [map_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
      have hnorm_sq : ‖(ρ g₂ - ρ g₁) x‖ ^ 2 ≤ (1 / 8 : ℝ) * ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hrow : ∀ i : Fin n,
            ‖((ρ g₂ - ρ g₁) x).ofLp i‖ ^ 2 ≤ (1 / (8 * (n : ℝ))) * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by
          intro i
          rw [hT_coord i]
          have htri : ‖∑ j : Fin n, x.ofLp j * ((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ ≤
              ∑ j : Fin n, ‖x.ofLp j‖ * ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ := by
            calc ‖∑ j : Fin n, x.ofLp j * ((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖
                ≤ ∑ j : Fin n, ‖x.ofLp j * ((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ := norm_sum_le _ _
              _ = ∑ j : Fin n, ‖x.ofLp j‖ * ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ := by simp_rw [norm_mul]
          have hcs : (∑ j : Fin n, ‖x.ofLp j‖ * ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖) ^ 2 ≤
              (∑ j : Fin n, ‖x.ofLp j‖ ^ 2) * (∑ j : Fin n, ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
          have hsum_ent : ∑ j : Fin n, ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ ^ 2 ≤ 1 / (8 * (n : ℝ)) := by
            calc ∑ j : Fin n, ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ ^ 2
                ≤ ∑ _j : Fin n, (1 / (8 * (n : ℝ) ^ 2)) := Finset.sum_le_sum fun j _ => hentry i j
              _ = (n : ℝ) * (1 / (8 * (n : ℝ) ^ 2)) := by simp
              _ = 1 / (8 * (n : ℝ)) := by
                  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
                  field_simp
          have hnn_sum : 0 ≤ ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hsq1 : ‖∑ j : Fin n, x.ofLp j * ((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖ ^ 2 ≤
              (∑ j : Fin n, ‖x.ofLp j‖ * ‖((ρ g₂ - ρ g₁) (eBasis j)).ofLp i‖) ^ 2 := by
            nlinarith [norm_nonneg (∑ j : Fin n, x.ofLp j * ((ρ g₂ - ρ g₁) (eBasis j)).ofLp i)]
          have hmul_le := mul_le_mul_of_nonneg_left hsum_ent hnn_sum
          linarith
        calc ∑ i : Fin n, ‖((ρ g₂ - ρ g₁) x).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin n, ((1 / (8 * (n : ℝ))) * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2) :=
              Finset.sum_le_sum fun i _ => hrow i
          _ = (n : ℝ) * ((1 / (8 * (n : ℝ))) * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2) := by simp
          _ = (1 / 8 : ℝ) * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by
              have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
              field_simp
      nlinarith [norm_nonneg ((ρ g₂ - ρ g₁) x), norm_nonneg x]
    linarith
  -- Induce an injective map `G ⧸ K → (Fin n × Fin n × Bool → B)`!
  classical
  let injMap : (G ⧸ K) → (Fin n × Fin n × Bool → B) := fun q => bucketMap (Quotient.out q)
  have hinj : Function.Injective injMap := by
    intro q₁ q₂ hEq
    have hmem : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ K := hbucket_close _ _ hEq
    have hq : Quotient.mk'' (Quotient.out q₁) = Quotient.mk'' (Quotient.out q₂) :=
      QuotientGroup.eq.mpr hmem
    rwa [Quotient.out_eq', Quotient.out_eq'] at hq
  haveI : Finite (G ⧸ K) := Finite.of_injective injMap hinj
  have hFI : K.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcard : Nat.card (G ⧸ K) ≤ Nat.card (Fin n × Fin n × Bool → B) :=
    Nat.card_le_card_of_injective injMap hinj
  have hcard_rhs : Nat.card (Fin n × Fin n × Bool → B) = jordanBound n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, hB_card,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    simp [jordanBound, mul_comm, mul_left_comm, mul_assoc]
  rw [← Subgroup.index_eq_card] at hcard
  exact ⟨K, hFI, hcard_rhs ▸ hcard, hcomm_ker⟩

end Jordan

/-! ### Step 5C: Finitely many irreps of a finite group `Q` in dimension `n` -/

/-- Any finite group `Q` has only finitely many equivalence classes of irreducible representations
on `Fin n → ℂ` (in fact at most `Fintype.card Q`, by `Representation.char_orthonormal`). -/
theorem finite_irreps_of_finite_group {Q : Type*} [Group Q] [Fintype Q] (n : ℕ) :
    ∃ reps : Finset {σ : Representation ℂ Q (Fin n → ℂ) // σ.IsIrreducible},
      ∀ σ : {σ : Representation ℂ Q (Fin n → ℂ) // σ.IsIrreducible},
        ∃ τ ∈ reps, Nonempty (Representation.Equiv σ.1 τ.1) := by
  classical
  let T := {σ : Representation ℂ Q (Fin n → ℂ) // σ.IsIrreducible}
  -- Any `Finset` of pairwise non-equivalent irreps has size `≤ Fintype.card Q`!
  have hcard_bound : ∀ S : Finset T,
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsEmpty (Representation.Equiv x.1 y.1)) →
      S.card ≤ Fintype.card Q := by
    intro S hpair
    -- Their characters `fun x : S => x.1.1.character` are `ℂ`-linearly independent in `Q → ℂ`!
    have hli : LinearIndependent ℂ (fun x : S => x.1.1.character) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      haveI : Invertible (Nat.card Q : ℂ) := by
        apply invertibleOfNonzero
        rw [Nat.card_eq_fintype_card]
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hsum0 : (Nat.card Q : ℂ)⁻¹ *
          ∑ g : Q, (∑ j : S, c j • j.1.1.character) g * i.1.1.character g⁻¹ = 0 := by
        rw [hc]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at hsum0
      rw [Finset.sum_comm, Finset.mul_sum] at hsum0
      have hterm : ∀ j : S,
          (Nat.card Q : ℂ)⁻¹ * ∑ g : Q, c j * j.1.1.character g * i.1.1.character g⁻¹ =
            if j = i then c i else 0 := by
        intro j
        have hmul : ∑ g : Q, c j * j.1.1.character g * i.1.1.character g⁻¹ =
            c j * ∑ g : Q, j.1.1.character g * i.1.1.character g⁻¹ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => by ring
        rw [hmul, mul_left_comm]
        haveI : j.1.1.IsIrreducible := j.1.2
        haveI : i.1.1.IsIrreducible := i.1.2
        rw [Representation.char_orthonormal j.1.1 i.1.1]
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte]
          have hne : Nonempty (Representation.Equiv j.1.1 j.1.1) := ⟨Representation.Equiv.refl _⟩
          simp [hne]
        · simp only [hji, ↓reduceIte]
          have hemp : IsEmpty (Representation.Equiv i.1.1 j.1.1) :=
            hpair i.1 i.2 j.1 j.2 (fun h => hji (Subtype.ext h.symm))
          have hnot : ¬ Nonempty (Representation.Equiv i.1.1 j.1.1) := not_nonempty_iff.mpr hemp
          simp [hnot]
      simp_rw [hterm] at hsum0
      rw [Finset.sum_ite_eq'] at hsum0
      simpa using hsum0
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at hle
    exact hle
  -- Pick a pairwise non-equivalent `Finset` of maximum cardinality!
  let sizes : Set ℕ := {m : ℕ | ∃ S : Finset T, S.card = m ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsEmpty (Representation.Equiv x.1 y.1)}
  have h0 : 0 ∈ sizes := ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  have hbdd : BddAbove sizes := ⟨Fintype.card Q, fun m ⟨S, hcard, hpair⟩ => hcard ▸ hcard_bound S hpair⟩
  let m := sSup sizes
  have hm_mem : m ∈ sizes := Nat.sSup_mem ⟨0, h0⟩ hbdd
  obtain ⟨S, hScard, hSpair⟩ := hm_mem
  refine ⟨S, fun σ => ?_⟩
  by_contra hnone
  push Not at hnone
  have hσ_not : σ ∉ S := fun hmem => (hnone σ hmem).false (Representation.Equiv.refl _)
  let S' := insert σ S
  have hS'_pair : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → IsEmpty (Representation.Equiv x.1 y.1) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxS <;> rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact absurd rfl hxy
    · exact hnone y hyS
    · exact ⟨fun e => (hnone x hxS).false e.symm⟩
    · exact hSpair x hxS y hyS hxy
  have hS'_mem : S'.card ∈ sizes := ⟨S', rfl, hS'_pair⟩
  have hle : S'.card ≤ m := le_csSup hbdd hS'_mem
  have hgt : m < S'.card := by rw [← hScard, Finset.card_insert_of_notMem hσ_not]; omega
  omega


/-! ### Part 6: Assembly — finite quotients, universe lift, and main theorem -/

section Assembly

/-- Extend a permutation of `Fin d` (`d ≤ m`) to a permutation of `Fin m` fixing `j ≥ d`. -/
def extendPerm {d m : ℕ} (hd : d ≤ m) (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin m) where
  toFun j := if h : j.1 < d then ⟨(σ ⟨j.1, h⟩).1, lt_of_lt_of_le (σ ⟨j.1, h⟩).2 hd⟩ else j
  invFun j := if h : j.1 < d then ⟨(σ.symm ⟨j.1, h⟩).1, lt_of_lt_of_le (σ.symm ⟨j.1, h⟩).2 hd⟩ else j
  left_inv j := by
    by_cases h : j.1 < d
    · simp [h, (σ ⟨j.1, h⟩).2]
    · simp [h]
  right_inv j := by
    by_cases h : j.1 < d
    · simp [h, (σ.symm ⟨j.1, h⟩).2]
    · simp [h]

def extendPermHom {d m : ℕ} (hd : d ≤ m) : Equiv.Perm (Fin d) →* Equiv.Perm (Fin m) where
  toFun := extendPerm hd
  map_one' := by
    ext j
    by_cases h : j.1 < d <;> simp [extendPerm, h]
  map_mul' σ τ := by
    ext j
    by_cases h : j.1 < d
    · simp [extendPerm, h, (τ ⟨j.1, h⟩).2]
    · simp [extendPerm, h]

/-- `Gamma` has only finitely many subgroups of index at most `B` (since `Gamma` is generated by
the 7 elements `gen i`). -/
lemma finite_subgroups_index_le (B : ℕ) :
    Finite {K : Subgroup Gamma // K.FiniteIndex ∧ K.index ≤ B} := by
  classical
  let SubB := {K : Subgroup Gamma // K.FiniteIndex ∧ K.index ≤ B}
  have hpos : ∀ K : SubB, 0 < K.1.index := by
    intro ⟨K, hFI, _⟩
    have := hFI
    exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have heq_ex : ∀ K : SubB,
      ∃ e : (Gamma ⧸ K.1) ≃ Fin K.1.index, e (QuotientGroup.mk 1) = ⟨0, hpos K⟩ := by
    intro K
    have := K.2.1
    have : Finite (Gamma ⧸ K.1) := Subgroup.finite_quotient_of_finiteIndex
    let _ : Fintype (Gamma ⧸ K.1) := Fintype.ofFinite _
    have hcard : Fintype.card (Gamma ⧸ K.1) = Fintype.card (Fin K.1.index) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    let e₀ : (Gamma ⧸ K.1) ≃ Fin K.1.index := Fintype.equivOfCardEq hcard
    refine ⟨e₀.trans (Equiv.swap (e₀ (QuotientGroup.mk 1)) ⟨0, hpos K⟩), ?_⟩
    simp [Equiv.trans_apply]
  choose e he0 using heq_ex
  let permHom (K : SubB) : Gamma →* Equiv.Perm (Fin K.1.index) :=
    { toFun := fun g => Equiv.permCongr (e K) (MulAction.toPerm g)
      map_one' := by
        ext j
        simp [Equiv.permCongr_apply]
      map_mul' := fun g₁ g₂ => by
        ext j
        simp [Equiv.permCongr_apply, mul_smul] }
  let actHom (K : SubB) : Gamma →* Equiv.Perm (Fin (B + 1)) :=
    (extendPermHom (Nat.le_succ_of_le K.2.2)).comp (permHom K)
  have hstab : ∀ (K : SubB) (g : Gamma),
      actHom K g ⟨0, Nat.zero_lt_succ B⟩ = ⟨0, Nat.zero_lt_succ B⟩ ↔ g ∈ K.1 := by
    intro K g
    have h0lt : (0 : ℕ) < K.1.index := hpos K
    have he0_symm : (e K).symm ⟨0, h0lt⟩ = (QuotientGroup.mk 1 : Gamma ⧸ K.1) := by
      rw [← he0 K, Equiv.symm_apply_apply]
    have hval : actHom K g ⟨0, Nat.zero_lt_succ B⟩ =
        ⟨(e K (g • (QuotientGroup.mk 1 : Gamma ⧸ K.1))).1,
          lt_of_lt_of_le (e K (g • (QuotientGroup.mk 1 : Gamma ⧸ K.1))).2
            (Nat.le_succ_of_le K.2.2)⟩ := by
      simp [actHom, permHom, extendPermHom, extendPerm, h0lt, he0_symm]
    rw [hval, Fin.ext_iff]
    change (e K (g • (QuotientGroup.mk 1 : Gamma ⧸ K.1))).1 = 0 ↔ g ∈ K.1
    rw [show (0 : ℕ) = (e K (QuotientGroup.mk 1 : Gamma ⧸ K.1)).1 from
        congr_arg Fin.val (he0 K).symm,
      ← Fin.ext_iff, (e K).injective.eq_iff]
    change (QuotientGroup.mk (g * 1) : Gamma ⧸ K.1) = (QuotientGroup.mk 1 : Gamma ⧸ K.1) ↔ g ∈ K.1
    rw [mul_one, QuotientGroup.eq]
    simp
  let f : SubB → (ZMod 7 → Equiv.Perm (Fin (B + 1))) := fun K i => actHom K (gen i)
  have hf_inj : Function.Injective f := by
    intro K₁ K₂ hEq
    have hact_eq : actHom K₁ = actHom K₂ := by
      refine MonoidHom.ext fun g => ?_
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective triRel g
      induction w using FreeGroup.induction_on with
      | C1 => simp
      | of i => exact congr_fun hEq i
      | inv_of i =>
        rw [map_inv, map_inv, map_inv]
        exact congr_arg Inv.inv (congr_fun hEq i)
      | mul x y hx hy =>
        rw [map_mul, map_mul, map_mul, hx, hy]
    apply Subtype.ext
    ext g
    rw [← hstab K₁ g, ← hstab K₂ g, hact_eq]
  exact Finite.of_injective f hf_inj

/-- If `K ≤ Gamma` has finite index, then the image of `[K, K]` in `Gamma` also has finite index
(combining finite index of `K` with Property (FAb) `gamma_FAb K`). -/
lemma finiteIndex_commutator_map (K : Subgroup Gamma) [K.FiniteIndex] :
    (Subgroup.map K.subtype (commutator K)).FiniteIndex := by
  classical
  let D := Subgroup.map K.subtype (commutator K)
  have : Finite (Gamma ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
  have : Finite (Abelianization K) := gamma_FAb K
  let ψ : (Gamma ⧸ K) × Abelianization K → Gamma ⧸ D :=
    fun ⟨q, a⟩ => QuotientGroup.mk (Quotient.out q * (Quotient.out a : K).1)
  have hsurj : Function.Surjective ψ := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    let q : Gamma ⧸ K := QuotientGroup.mk g
    have hq_eq : (QuotientGroup.mk (Quotient.out q) : Gamma ⧸ K) = QuotientGroup.mk g :=
      Quotient.out_eq' q
    have hk_mem : (Quotient.out q)⁻¹ * g ∈ K := QuotientGroup.eq.mp hq_eq
    let k : K := ⟨(Quotient.out q)⁻¹ * g, hk_mem⟩
    let a : Abelianization K := Abelianization.of k
    refine ⟨(q, a), ?_⟩
    dsimp only [ψ]
    rw [QuotientGroup.eq]
    let k' : K := Quotient.out a
    have ha_eq : (QuotientGroup.mk k' : K ⧸ commutator K) = QuotientGroup.mk k :=
      Quotient.out_eq' a
    have hcomm : k'⁻¹ * k ∈ commutator K := QuotientGroup.eq.mp ha_eq
    refine ⟨k'⁻¹ * k, hcomm, ?_⟩
    change (k'⁻¹ * k).1 = (Quotient.out q * k'.1)⁻¹ * g
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, k]
    group
  have : Finite (Gamma ⧸ D) := Finite.of_surjective ψ hsurj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Surjective group homomorphisms induce an order isomorphism on subrepresentations, hence
preserve irreducibility. -/
lemma isIrreducible_comp_iff_of_surjective {G₁ G₂ V : Type*} [Group G₁] [Group G₂]
    [AddCommGroup V] [Module ℂ V] (f : G₁ →* G₂) (hf : Function.Surjective f)
    (σ : Representation ℂ G₂ V) :
    Representation.IsIrreducible (σ.comp f) ↔ σ.IsIrreducible := by
  let iso : Subrepresentation (σ.comp f) ≃o Subrepresentation σ :=
    { toFun := fun W =>
        ⟨W.toSubmodule, fun q v hv => by
          obtain ⟨g, rfl⟩ := hf q
          exact W.apply_mem_toSubmodule g hv⟩
      invFun := fun W =>
        ⟨W.toSubmodule, fun g v hv => W.apply_mem_toSubmodule (f g) hv⟩
      left_inv := fun W => by ext x; rfl
      right_inv := fun W => by ext x; rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  exact OrderIso.isSimpleOrder_iff iso

/-- Main finiteness property for `Gamma`: for every `n > 0`, there are only finitely many
equivalence classes of finite-image irreducible `n`-dimensional complex representations of `Gamma`. -/
theorem gamma_finite_irreps (n : ℕ) (hn : 0 < n) :
    ∃ representatives : Finset (OMA.S_mo_376772.FiniteImageIrreducible Gamma n),
      ∀ ρ : OMA.S_mo_376772.FiniteImageIrreducible Gamma n,
        ∃ σ ∈ representatives, Nonempty (Representation.Equiv ρ.val σ.val) := by
  classical
  let Idx := {K : Subgroup Gamma // K.FiniteIndex ∧ K.index ≤ jordanBound n}
  have : Finite Idx := finite_subgroups_index_le (jordanBound n)
  let C : Idx → Subgroup Gamma := fun K => (Subgroup.map K.1.subtype (commutator K.1)).normalCore
  have hC_norm : ∀ K : Idx, (C K).Normal := fun K => Subgroup.normalCore_normal _
  have hC_fi : ∀ K : Idx, (C K).FiniteIndex := fun K => by
    have := K.2.1
    have := finiteIndex_commutator_map K.1
    exact Subgroup.finiteIndex_normalCore _
  let N : Subgroup Gamma := ⨅ K : Idx, C K
  have hN_norm : N.Normal := Subgroup.normal_iInf_normal hC_norm
  have hN_fin_quot : Finite (Gamma ⧸ N) := by
    have hfin_prod : ∀ K : Idx, Finite (Gamma ⧸ C K) := fun K => by
      have := hC_fi K
      exact Subgroup.finite_quotient_of_finiteIndex
    let ι : (Gamma ⧸ N) → ∀ K : Idx, Gamma ⧸ C K :=
      fun q K => QuotientGroup.mk (Quotient.out q)
    have hι_inj : Function.Injective ι := by
      intro q₁ q₂ hEq
      have hmem : ∀ K : Idx, (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ C K := fun K =>
        QuotientGroup.eq.mp (congr_fun hEq K)
      have hNmem : (Quotient.out q₁)⁻¹ * Quotient.out q₂ ∈ N :=
        Subgroup.mem_iInf.mpr hmem
      have hq : Quotient.mk'' (Quotient.out q₁) = (Quotient.mk'' (Quotient.out q₂) : Gamma ⧸ N) :=
        QuotientGroup.eq.mpr hNmem
      rwa [Quotient.out_eq', Quotient.out_eq'] at hq
    exact Finite.of_injective ι hι_inj
  let _ : Fintype (Gamma ⧸ N) := Fintype.ofFinite (Gamma ⧸ N)
  obtain ⟨repsQ, hrepsQ⟩ := finite_irreps_of_finite_group (Q := Gamma ⧸ N) n
  let pull : {σ : Representation ℂ (Gamma ⧸ N) (Fin n → ℂ) // σ.IsIrreducible} →
      OMA.S_mo_376772.FiniteImageIrreducible Gamma n := fun σ =>
    ⟨σ.1.comp (QuotientGroup.mk' N),
      (Set.toFinite (Set.range σ.1)).subset (by
        rintro _ ⟨g, rfl⟩
        exact ⟨QuotientGroup.mk' N g, rfl⟩),
      (isIrreducible_comp_iff_of_surjective (QuotientGroup.mk' N)
        (QuotientGroup.mk'_surjective N) σ.1).mpr σ.2⟩
  refine ⟨repsQ.image pull, fun ρ => ?_⟩
  -- Unitarize `ρ` and apply Jordan's theorem to show `N ≤ ρ.1.ker`!
  obtain ⟨ρ', hunit, hfin', hker_eq⟩ := exists_unitary_conj ρ.1 ρ.2.1
  obtain ⟨K, hFI, hidx_le, hcomm_le⟩ := jordan_unitary hn ρ' hunit hfin'
  have hN_le_ker : N ≤ ρ.1.ker := by
    rw [← hker_eq]
    exact le_trans (iInf_le C ⟨K, hFI, hidx_le⟩) (le_trans (Subgroup.normalCore_le _) hcomm_le)
  let ρbar : Representation ℂ (Gamma ⧸ N) (Fin n → ℂ) := QuotientGroup.lift N ρ.1 hN_le_ker
  have hcomp : ρbar.comp (QuotientGroup.mk' N) = ρ.1 := by
    ext g v i; rfl
  have hirr : ρbar.IsIrreducible := by
    rw [← isIrreducible_comp_iff_of_surjective (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N) ρbar, hcomp]
    exact ρ.2.2
  obtain ⟨σ, hσ_mem, ⟨e⟩⟩ := hrepsQ ⟨ρbar, hirr⟩
  refine ⟨pull σ, Finset.mem_image_of_mem pull hσ_mem, ⟨?_⟩⟩
  exact
    { toLinearEquiv := e.toLinearEquiv
      isIntertwining' := fun g => by
        have h1 := e.isIntertwining' (QuotientGroup.mk' N g)
        simpa [pull, ρbar] using h1 }

/-- Universe-polymorphic proof by lifting `Gamma` along `ULift.{u}`. -/
theorem main_proof.{u} :
    ∃ (G : Type u) (_ : Group G),
      Infinite G ∧ Group.ResiduallyFinite G ∧ Group.IsFinitelyPresented G ∧
        ∀ n : ℕ, 0 < n → ∃ representatives : Finset (OMA.S_mo_376772.FiniteImageIrreducible G n),
          ∀ ρ : OMA.S_mo_376772.FiniteImageIrreducible G n,
            ∃ σ ∈ representatives, Nonempty (Representation.Equiv ρ.val σ.val) := by
  classical
  let e : ULift.{u} Gamma ≃* Gamma :=
    { toEquiv := Equiv.ulift
      map_mul' := fun _ _ => rfl }
  have hinf : Infinite (ULift.{u} Gamma) :=
    (Equiv.infinite_iff Equiv.ulift).mpr gamma_infinite
  have : Group.ResiduallyFinite Gamma := gamma_residuallyFinite
  have : Group.IsFinitelyPresented Gamma := gamma_isFinitelyPresented
  have hrf : Group.ResiduallyFinite (ULift.{u} Gamma) := by
    rw [Group.residuallyFinite_iff_exists_finiteIndexNormalSubgroup]
    intro g hg
    have hg' : e g ≠ 1 := fun h => hg (e.injective (by rw [h, map_one]))
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (e g) hg'
    refine ⟨H.comap e.toMonoidHom, ?_⟩
    exact hH
  have hfp : Group.IsFinitelyPresented (ULift.{u} Gamma) :=
    Group.IsFinitelyPresented.equiv e.symm
  refine ⟨ULift.{u} Gamma, inferInstance, hinf, hrf, hfp, fun n hn => ?_⟩
  obtain ⟨reps, hreps⟩ := gamma_finite_irreps n hn
  let liftRep : OMA.S_mo_376772.FiniteImageIrreducible Gamma n →
      OMA.S_mo_376772.FiniteImageIrreducible (ULift.{u} Gamma) n := fun σ =>
    ⟨σ.1.comp e.toMonoidHom,
      σ.2.1.subset (by rintro _ ⟨g, rfl⟩; exact ⟨e g, rfl⟩),
      (isIrreducible_comp_iff_of_surjective e.toMonoidHom e.surjective σ.1).mpr σ.2.2⟩
  refine ⟨reps.image liftRep, fun ρ => ?_⟩
  let ρ' : OMA.S_mo_376772.FiniteImageIrreducible Gamma n :=
    ⟨ρ.1.comp e.symm.toMonoidHom,
      ρ.2.1.subset (by rintro _ ⟨g, rfl⟩; exact ⟨e.symm g, rfl⟩),
      (isIrreducible_comp_iff_of_surjective e.symm.toMonoidHom e.symm.surjective ρ.1).mpr ρ.2.2⟩
  obtain ⟨σ, hσ_mem, ⟨eqv⟩⟩ := hreps ρ'
  refine ⟨liftRep σ, Finset.mem_image_of_mem liftRep hσ_mem, ⟨?_⟩⟩
  exact
    { toLinearEquiv := eqv.toLinearEquiv
      isIntertwining' := fun g => by
        have h1 := eqv.isIntertwining' (e g)
        simpa [liftRep, ρ'] using h1 }

end Assembly

end MO376772_Proof

theorem OMA.solution : type_of% @OMA.S_mo_376772.main := by
  exact MO376772_Proof.main_proof
