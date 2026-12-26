import OMAStatements.S_mo_223829

namespace OMA.P_mo_223829

open OMA.S_mo_223829
open scoped TensorProduct Matrix

universe u

section Part1_ZeroFreeBounds

lemma pole_zero_bound (r m B β : ℝ) (hr : 0 < r) (hrm : r < m) (hB : 0 < B) (hβ : β < 1)
    (hineq : ∀ σ : ℝ, 1 < σ → 0 ≤ r / (σ - 1) - m / (σ - β) + B) :
    (Real.sqrt m - Real.sqrt r) ^ 2 / B ≤ 1 - β := by
  have hm : 0 < m := lt_trans hr hrm
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hdiff_pos : 0 < Real.sqrt m - Real.sqrt r :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hr.le hrm)
  have hδ : 0 < 1 - β := sub_pos.mpr hβ
  let t : ℝ := Real.sqrt r / (Real.sqrt m - Real.sqrt r)
  have ht_pos : 0 < t := div_pos hsr hdiff_pos
  have ht1_pos : 0 < t + 1 := by linarith
  let σ : ℝ := 1 + t * (1 - β)
  have hσ1 : 1 < σ := by
    dsimp only [σ]
    linarith [mul_pos ht_pos hδ]
  have hσ_sub_1 : σ - 1 = t * (1 - β) := by dsimp only [σ]; ring
  have hσ_sub_β : σ - β = (t + 1) * (1 - β) := by dsimp only [σ]; ring
  have hspec := hineq σ hσ1
  rw [hσ_sub_1, hσ_sub_β] at hspec
  have hsr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hsm2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm.le
  have ht_plus_1 : t + 1 = Real.sqrt m / (Real.sqrt m - Real.sqrt r) := by
    dsimp only [t]
    field_simp [hdiff_pos.ne']
    ring
  have hval : m / ((t + 1) * (1 - β)) - r / (t * (1 - β)) =
      (Real.sqrt m - Real.sqrt r) ^ 2 / (1 - β) := by
    rw [ht_plus_1]
    dsimp only [t]
    have hsm_ne : Real.sqrt m ≠ 0 := hsm.ne'
    have hsr_ne : Real.sqrt r ≠ 0 := hsr.ne'
    have hdiff_ne : Real.sqrt m - Real.sqrt r ≠ 0 := hdiff_pos.ne'
    have hδ_ne : 1 - β ≠ 0 := hδ.ne'
    field_simp [hsm_ne, hsr_ne, hdiff_ne, hδ_ne]
    nlinarith [hsr2, hsm2]
  have hleB : (Real.sqrt m - Real.sqrt r) ^ 2 / (1 - β) ≤ B := by
    linarith [hspec, hval]
  rw [div_le_iff₀ hB]
  rw [div_le_iff₀ hδ] at hleB
  linarith

lemma pole_zero_obstruction (r m B β : ℝ) (hm : 0 < m) (hmr : m ≤ r) (hB : 0 ≤ B) (hβ : β < 1)
    (σ : ℝ) (hσ : 1 < σ) : 0 ≤ r / (σ - 1) - m / (σ - β) + B := by
  have h1 : 0 < σ - 1 := sub_pos.mpr hσ
  have h2 : σ - 1 < σ - β := by linarith
  have h3 : 0 < σ - β := lt_trans h1 h2
  have hdiv : m / (σ - β) ≤ r / (σ - 1) := by
    rw [div_le_div_iff₀ h3 h1]
    nlinarith
  linarith

end Part1_ZeroFreeBounds

section Part2_RankinSelbergCalculus

lemma rankin_selberg_hermitian_nonneg (N : ℕ) (α : Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, α i * star (α j)).re = ‖∑ i : Fin N, α i‖ ^ 2 ∧
    0 ≤ (∑ i : Fin N, ∑ j : Fin N, α i * star (α j)).re := by
  have hfactor : ∑ i : Fin N, ∑ j : Fin N, α i * star (α j) =
      (∑ i : Fin N, α i) * star (∑ j : Fin N, α j) := by
    rw [Finset.sum_mul]
    congr 1
    ext i
    rw [star_sum, Finset.mul_sum]
  rw [hfactor]
  have hre : ((∑ i : Fin N, α i) * star (∑ j : Fin N, α j)).re = ‖∑ i : Fin N, α i‖ ^ 2 := by
    let z : ℂ := ∑ i : Fin N, α i
    change (z * star z).re = ‖z‖ ^ 2
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact ⟨hre, by rw [hre]; exact sq_nonneg _⟩

lemma non_self_dual_constant :
    (Real.sqrt 4 - Real.sqrt 3) ^ 2 = 7 - 4 * Real.sqrt 3 ∧
    0 < (Real.sqrt 4 - Real.sqrt 3) ^ 2 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · rw [h4]
    nlinarith [h3]
  · exact sq_pos_of_pos (sub_pos.mpr hlt)

lemma self_dual_two_constituent_obstruction (c₀ c₁ : ℕ) :
    2 * c₀ * c₁ ≤ c₀ ^ 2 + c₁ ^ 2 := by
  zify
  nlinarith [sq_nonneg ((c₀ : ℤ) - (c₁ : ℤ))]

end Part2_RankinSelbergCalculus

section Part3_AdjointSplitting

variable {K : Type u} [Field K]

lemma slEval_equivariant (n : ℕ) (g : (Matrix (Fin n) (Fin n) K)ˣ)
    (x : (Fin n → K) ⊗[K] slSubmodule K n) :
    slEval K n (TensorProduct.map (glActVec K g) (glConjSl K g) x) =
    glActVec K g (slEval K n x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v A =>
    change (g.val * A.1 * g⁻¹.val).mulVec (g.val.mulVec v) = g.val.mulVec (A.1.mulVec v)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul,
      Matrix.mul_one, ← Matrix.mulVec_mulVec]
  | add a b iha ihb => simp [map_add, iha, ihb]

lemma slEmbed_equivariant [CharZero K] (n : ℕ) (hn : n ≠ 0)
    (g : (Matrix (Fin n) (Fin n) K)ˣ) (v : Fin n → K) :
    TensorProduct.map (glActVec K g) (glConjSl K g) (slEmbed K n hn v) =
    slEmbed K n hn (glActVec K g v) := by
  have hgei : ∀ i : Fin n, glActVec K g (Pi.single i (1 : K)) =
      ∑ j : Fin n, g.val j i • Pi.single j (1 : K) := by
    intro i
    ext a
    simp only [glActVec, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq Finset.univ a]
    simp
  have hB : ∀ j : Fin n,
      ∑ i : Fin n, g.val j i • glConjSl K g (slCompMat K n hn i v) =
      slCompMat K n hn j (glActVec K g v) := by
    intro j
    apply Subtype.ext
    ext a b
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, glConjSl, slCompMat,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.sub_apply, Matrix.of_apply, glActVec, Matrix.mulVecLin_apply]
    have hterm : ∀ i : Fin n,
        (g.val * (Matrix.of (fun r s => v r * if s = i then (1 : K) else 0) -
          (v i / (n : K)) • (1 : Matrix (Fin n) (Fin n) K)) * g⁻¹.val) a b =
        (g.val.mulVec v) a * g⁻¹.val i b - (v i / (n : K)) * (1 : Matrix (Fin n) (Fin n) K) a b := by
      intro i
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Units.mul_inv]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      congr 1
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.mulVec, dotProduct]
      calc ∑ x : Fin n, (∑ y : Fin n, g.val a y * (v y * if x = i then (1 : K) else 0)) * g⁻¹.val x b
          = ∑ x : Fin n, (if x = i then (∑ y : Fin n, g.val a y * v y) * g⁻¹.val x b else 0) := by
              congr 1; ext x
              by_cases hxi : x = i
              · simp [hxi]
              · simp [hxi]
        _ = (∑ y : Fin n, g.val a y * v y) * g⁻¹.val i b := by
              simp
    simp_rw [hterm, mul_sub]
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin n, g.val j i * (g.val.mulVec v a * g⁻¹.val i b) =
        g.val.mulVec v a * if b = j then (1 : K) else 0 := by
      have hgg : (g.val * g⁻¹.val) j b = (1 : Matrix (Fin n) (Fin n) K) j b := by
        rw [Units.mul_inv]
      simp only [Matrix.mul_apply, Matrix.one_apply] at hgg
      calc ∑ i : Fin n, g.val j i * (g.val.mulVec v a * g⁻¹.val i b)
          = g.val.mulVec v a * ∑ i : Fin n, g.val j i * g⁻¹.val i b := by
              rw [Finset.mul_sum]; congr 1; ext i; ring
        _ = g.val.mulVec v a * if j = b then (1 : K) else 0 := by rw [hgg]
        _ = g.val.mulVec v a * if b = j then (1 : K) else 0 := by
              simp only [eq_comm (a := j) (b := b)]
    have h2 : ∑ i : Fin n, g.val j i * (v i / (n : K) * (1 : Matrix (Fin n) (Fin n) K) a b) =
        g.val.mulVec v j / (n : K) * (1 : Matrix (Fin n) (Fin n) K) a b := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_div, Finset.sum_mul]
      congr 1; ext i; ring
    rw [h1, h2]
  calc TensorProduct.map (glActVec K g) (glConjSl K g) (slEmbed K n hn v)
      = ∑ i : Fin n, (glActVec K g (Pi.single i (1 : K))) ⊗ₜ[K]
          glConjSl K g (slCompMat K n hn i v) := by
            simp only [slEmbed, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
              TensorProduct.mk_apply, map_sum, TensorProduct.map_tmul]
    _ = ∑ i : Fin n, (∑ j : Fin n, g.val j i • Pi.single j (1 : K)) ⊗ₜ[K]
          glConjSl K g (slCompMat K n hn i v) := by
            congr 1; ext i; rw [hgei i]
    _ = ∑ i : Fin n, ∑ j : Fin n,
          Pi.single j (1 : K) ⊗ₜ[K] (g.val j i • glConjSl K g (slCompMat K n hn i v)) := by
            congr 1; ext i
            rw [TensorProduct.sum_tmul]
            congr 1; ext j
            rw [TensorProduct.smul_tmul]
    _ = ∑ j : Fin n, ∑ i : Fin n,
          Pi.single j (1 : K) ⊗ₜ[K] (g.val j i • glConjSl K g (slCompMat K n hn i v)) :=
            Finset.sum_comm
    _ = ∑ j : Fin n, Pi.single j (1 : K) ⊗ₜ[K]
          (∑ i : Fin n, g.val j i • glConjSl K g (slCompMat K n hn i v)) := by
            congr 1; ext j
            rw [← TensorProduct.tmul_sum]
    _ = ∑ j : Fin n, Pi.single j (1 : K) ⊗ₜ[K] slCompMat K n hn j (glActVec K g v) := by
            congr 1; ext j; rw [hB j]
    _ = slEmbed K n hn (glActVec K g v) := by
            simp only [slEmbed, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
              TensorProduct.mk_apply]

lemma slEval_comp_slEmbed [CharZero K] (n : ℕ) (hn : n ≠ 0) (v : Fin n → K) :
    slEval K n (slEmbed K n hn v) = ((((n : K) ^ 2 - 1) / (n : K)) • v) := by
  ext a
  simp only [slEmbed, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply,
    TensorProduct.mk_apply, map_sum, slEval, TensorProduct.lift.tmul, LinearMap.coe_mk,
    AddHom.coe_mk, slCompMat, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin n,
      (∑ x : Fin n,
        (Matrix.of (fun r s => v r * if s = i then (1 : K) else 0) -
          (v i / (n : K)) • (1 : Matrix (Fin n) (Fin n) K)) a x *
        (Pi.single i (1 : K) : Fin n → K) x) =
      v a - (if a = i then v i / (n : K) else 0) := by
    intro i
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ i]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq Finset.univ a]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hnK]

lemma slEmbed_split_of_two_le [CharZero K] (n : ℕ) (hn : n ≠ 0) (hn2 : 2 ≤ n) :
    ∃ p : ((Fin n → K) ⊗[K] slSubmodule K n) →ₗ[K] (Fin n → K),
      (∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (x : (Fin n → K) ⊗[K] slSubmodule K n),
        p (TensorProduct.map (glActVec K g) (glConjSl K g) x) = glActVec K g (p x)) ∧
      ∀ v : Fin n → K, p (slEmbed K n hn v) = v := by
  let c : K := ((n : K) ^ 2 - 1) / (n : K)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hnum : (n : K) ^ 2 - 1 ≠ 0 := by
      have hnat : n ^ 2 ≠ 1 := by nlinarith
      have hcast : ((n ^ 2 : ℕ) : K) ≠ ((1 : ℕ) : K) := Nat.cast_injective.ne hnat
      push_cast at hcast
      exact sub_ne_zero.mpr hcast
    exact div_ne_zero hnum hnK
  refine ⟨c⁻¹ • slEval K n, ?_, ?_⟩
  · intro g x
    simp only [LinearMap.smul_apply, slEval_equivariant, map_smul]
  · intro v
    rw [LinearMap.smul_apply, slEval_comp_slEmbed, smul_smul]
    change (c⁻¹ * c) • v = v
    rw [inv_mul_cancel₀ hc_ne, one_smul]

lemma sl1_trivial :
    (∀ A : slSubmodule K 1, A = 0) ∧
    (∀ f : (Fin 1 → K) →ₗ[K] ((Fin 1 → K) ⊗[K] slSubmodule K 1), f = 0) := by
  have hA : ∀ A : slSubmodule K 1, A = 0 := by
    intro A
    apply Subtype.ext
    ext i j
    fin_cases i; fin_cases j
    have htr : Matrix.trace A.1 = 0 := A.2
    simpa [Matrix.trace, Matrix.diag] using htr
  refine ⟨hA, ?_⟩
  intro f
  ext v
  have hsub : Subsingleton ((Fin 1 → K) ⊗[K] slSubmodule K 1) := by
    have h1 : Subsingleton (slSubmodule K 1) := ⟨fun a b => (hA a).trans (hA b).symm⟩
    refine ⟨fun x y => ?_⟩
    have hx : x = 0 := by
      induction x using TensorProduct.induction_on with
      | zero => rfl
      | tmul u a => rw [hA a, TensorProduct.tmul_zero]
      | add a b iha ihb => rw [iha, ihb, add_zero]
    have hy : y = 0 := by
      induction y using TensorProduct.induction_on with
      | zero => rfl
      | tmul u a => rw [hA a, TensorProduct.tmul_zero]
      | add a b iha ihb => rw [iha, ihb, add_zero]
    exact hx.trans hy.symm
  exact Subsingleton.elim _ _

end Part3_AdjointSplitting

section Part4_GL3_vs_GL4

lemma det_cols_eq_dot_cross {K : Type u} [CommRing K] (w u v : Fin 3 → K) :
    (Matrix.of (fun i j : Fin 3 => match j with | ⟨0, _⟩ => w i | ⟨1, _⟩ => u i | ⟨2, _⟩ => v i)).det =
    dotProduct w (crossProd K u v) := by
  rw [Matrix.det_fin_three]
  simp [dotProduct, Fin.sum_univ_three, crossProd]
  ring

lemma crossProd_so3_equivariant {K : Type u} [CommRing K]
    (g : Matrix (Fin 3) (Fin 3) K) (hO : gᵀ * g = 1) (hdet : g.det = 1)
    (u v : Fin 3 → K) :
    crossProd K (g.mulVec u) (g.mulVec v) = g.mulVec (crossProd K u v) := by
  have hO' : g * gᵀ = 1 := by
    have hadj : g * g.adjugate = 1 := by
      rw [Matrix.mul_adjugate, hdet, one_smul]
    have hT : gᵀ = g.adjugate := by
      calc gᵀ = gᵀ * (g * g.adjugate) := by rw [hadj, Matrix.mul_one]
        _ = (gᵀ * g) * g.adjugate := by rw [Matrix.mul_assoc]
        _ = g.adjugate := by rw [hO, Matrix.one_mul]
    rw [hT, hadj]
  have hdot : ∀ w : Fin 3 → K,
      dotProduct (g.mulVec w) (crossProd K (g.mulVec u) (g.mulVec v)) =
      dotProduct (g.mulVec w) (g.mulVec (crossProd K u v)) := by
    intro w
    let M : Matrix (Fin 3) (Fin 3) K :=
      Matrix.of (fun i j : Fin 3 => match j with | ⟨0, _⟩ => w i | ⟨1, _⟩ => u i | ⟨2, _⟩ => v i)
    have hgM : g * M =
        Matrix.of (fun i j : Fin 3 =>
          match j with
          | ⟨0, _⟩ => g.mulVec w i
          | ⟨1, _⟩ => g.mulVec u i
          | ⟨2, _⟩ => g.mulVec v i) := by
      ext i j
      fin_cases j <;> simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h1 : dotProduct (g.mulVec w) (crossProd K (g.mulVec u) (g.mulVec v)) = (g * M).det := by
      rw [hgM, det_cols_eq_dot_cross]
    have h2 : (g * M).det = dotProduct w (crossProd K u v) := by
      rw [Matrix.det_mul, hdet, one_mul, det_cols_eq_dot_cross]
    have h3 : dotProduct (g.mulVec w) (g.mulVec (crossProd K u v)) =
        dotProduct w (crossProd K u v) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hO, Matrix.vecMul_one]
    rw [h1, h2, h3]
  ext i
  have hspec := hdot (gᵀ.mulVec (Pi.single i (1 : K)))
  rw [Matrix.mulVec_mulVec, hO', Matrix.one_mulVec] at hspec
  simpa [dotProduct, Pi.single_apply] using hspec

lemma crossProdTensor_so3_and_nonzero (K : Type u) [CommRing K] :
    (∀ (g : Matrix (Fin 3) (Fin 3) K), gᵀ * g = 1 → g.det = 1 →
      ∀ x : (Fin 3 → K) ⊗[K] (Fin 3 → K),
        crossProdTensor K (TensorProduct.map (Matrix.mulVecLin g) (Matrix.mulVecLin g) x) =
        Matrix.mulVecLin g (crossProdTensor K x)) ∧
    (Nontrivial K → crossProdTensor K ≠ 0) := by
  constructor
  · intro g hO hdet x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      simpa [crossProdTensor] using crossProd_so3_equivariant g hO hdet u v
    | add a b iha ihb => simp [map_add, iha, ihb]
  · intro _ h0
    let e₀ : Fin 3 → K := Pi.single 0 1
    let e₁ : Fin 3 → K := Pi.single 1 1
    have hv := congrFun (congrArg (fun f => f (e₀ ⊗ₜ[K] e₁)) h0) 2
    simp [crossProdTensor, crossProd, e₀, e₁] at hv

lemma even_rank_central_involution_obstruction (K : Type u) [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    let negI : Matrix (Fin (2 * k)) (Fin (2 * k)) K := -(1 : Matrix (Fin (2 * k)) (Fin (2 * k)) K)
    negIᵀ * negI = 1 ∧ negI.det = 1 ∧
    (∀ T : ((Fin (2 * k) → K) ⊗[K] (Fin (2 * k) → K)) →ₗ[K] (Fin (2 * k) → K),
      (∀ x, T (TensorProduct.map (Matrix.mulVecLin negI) (Matrix.mulVecLin negI) x) =
        Matrix.mulVecLin negI (T x)) → T = 0) ∧
    (∀ S : (Fin (2 * k) → K) →ₗ[K] ((Fin (2 * k) → K) ⊗[K] (Fin (2 * k) → K)),
      (∀ v, TensorProduct.map (Matrix.mulVecLin negI) (Matrix.mulVecLin negI) (S v) =
        S (Matrix.mulVecLin negI v)) → S = 0) := by
  dsimp only
  let negI : Matrix (Fin (2 * k)) (Fin (2 * k)) K := -(1 : Matrix (Fin (2 * k)) (Fin (2 * k)) K)
  have hO : negIᵀ * negI = 1 := by
    simp [negI]
  have hdet : negI.det = 1 := by
    have hsm : negI = (-1 : K) • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) K) := by
      simp [negI]
    rw [hsm, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, pow_mul]
    norm_num
  have hmulVec : ∀ v : Fin (2 * k) → K, Matrix.mulVecLin negI v = -v := by
    intro v
    simp [negI]
  have htensor : ∀ x : (Fin (2 * k) → K) ⊗[K] (Fin (2 * k) → K),
      TensorProduct.map (Matrix.mulVecLin negI) (Matrix.mulVecLin negI) x = x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      rw [TensorProduct.map_tmul, hmulVec, hmulVec, TensorProduct.neg_tmul,
        TensorProduct.tmul_neg, neg_neg]
    | add a b iha ihb => simp [map_add, iha, ihb]
  refine ⟨hO, hdet, ?_, ?_⟩
  · intro T hT
    apply LinearMap.ext
    intro x
    ext i
    have hx := hT x
    rw [htensor x, hmulVec] at hx
    have hi : T x i = -(T x i) := congrFun hx i
    have h2x : (2 : K) * (T x i) = 0 := by linear_combination hi
    exact (mul_eq_zero.mp h2x).resolve_left h2
  · intro S hS
    apply LinearMap.ext
    intro v
    have hv := hS v
    rw [htensor (S v), hmulVec, map_neg] at hv
    have h2S : (2 : K) • S v = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hv
    have hinv := congrArg (fun z => (2 : K)⁻¹ • z) h2S
    simpa [smul_smul, inv_mul_cancel₀ h2] using hinv

end Part4_GL3_vs_GL4

end OMA.P_mo_223829

open OMA.S_mo_223829 OMA.P_mo_223829

theorem OMA.solution : type_of% @OMA.S_mo_223829.main :=
  ⟨pole_zero_bound,
   pole_zero_obstruction,
   rankin_selberg_hermitian_nonneg,
   non_self_dual_constant,
   self_dual_two_constituent_obstruction,
   fun _ _ _ n hn =>
     ⟨slEval_equivariant n,
      slEmbed_equivariant n hn,
      slEval_comp_slEmbed n hn,
      slEmbed_split_of_two_le n hn⟩,
   fun _ _ => sl1_trivial,
   fun K _ => crossProdTensor_so3_and_nonzero K,
   fun K _ h2 k => even_rank_central_involution_obstruction K h2 k⟩
