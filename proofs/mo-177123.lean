import OMAStatements.S_mo_177123

open scoped Matrix Topology
open Filter

namespace OMA_mo_177123_Proof

open OMA.S_mo_177123

/-! ### Step 1: Symbolic expansion matches matrix multiplication and conjugate transpose -/

private lemma evalEntry_conjEntry {n : ℕ} (x : Fin n → ℂ) (e : Entry n) :
    evalEntry x (conjEntry e) = starRingEnd ℂ (evalEntry x e) := by
  cases e with
  | zero => simp [conjEntry, evalEntry]
  | const c => simp [conjEntry, evalEntry]
  | var i b =>
      cases b <;> simp [conjEntry, evalEntry, evalFactor]

private lemma evalMatrix_conjTransposeSpec {n r c : ℕ} (x : Fin n → ℂ) (M : MatrixSpec n r c) :
    evalMatrix x (conjTransposeSpec M) = (evalMatrix x M)ᴴ := by
  ext i j
  simp [evalMatrix, conjTransposeSpec, Matrix.conjTranspose_apply, evalEntry_conjEntry]

private lemma evalPoly_append {n : ℕ} (x : Fin n → ℂ) (p q : Poly n) :
    evalPoly x (p ++ q) = evalPoly x p + evalPoly x q := by
  simp [evalPoly, List.map_append, List.sum_append]

private lemma evalPoly_entryToPoly {n : ℕ} (x : Fin n → ℂ) (e : Entry n) :
    evalPoly x (entryToPoly e) = evalEntry x e := by
  cases e with
  | zero => simp [entryToPoly, evalPoly, evalEntry]
  | const c => simp [entryToPoly, evalPoly, evalTerm, evalEntry]
  | var i b => simp [entryToPoly, evalPoly, evalTerm, evalEntry]

private lemma evalTerm_mulTerm {n : ℕ} (x : Fin n → ℂ) (a b : Term n) :
    evalTerm x (mulTerm a b) = evalTerm x a * evalTerm x b := by
  simp [evalTerm, mulTerm, List.map_append, List.prod_append]
  ring

private lemma evalPoly_mulTerm_map {n : ℕ} (x : Fin n → ℂ) (a : Term n) (q : Poly n) :
    evalPoly x (q.map (mulTerm a)) = evalTerm x a * evalPoly x q := by
  induction q with
  | nil => simp [evalPoly]
  | cons b bs ih =>
      simp only [List.map_cons, evalPoly, List.sum_cons, evalTerm_mulTerm] at ih ⊢
      rw [ih]
      ring

private lemma evalPoly_mulPoly {n : ℕ} (x : Fin n → ℂ) (p q : Poly n) :
    evalPoly x (mulPoly p q) = evalPoly x p * evalPoly x q := by
  induction p with
  | nil => simp [mulPoly, evalPoly]
  | cons a as ih =>
      simp only [mulPoly, List.flatMap_cons]
      rw [evalPoly_append, evalPoly_mulTerm_map]
      change evalTerm x a * evalPoly x q + evalPoly x (mulPoly as q) =
        evalPoly x (a :: as) * evalPoly x q
      rw [ih]
      simp only [evalPoly, List.map_cons, List.sum_cons]
      ring

private lemma evalPoly_negPoly {n : ℕ} (x : Fin n → ℂ) (p : Poly n) :
    evalPoly x (negPoly p) = -evalPoly x p := by
  induction p with
  | nil => simp [negPoly, evalPoly]
  | cons a as ih =>
      simp only [negPoly, List.map_cons, evalPoly, List.sum_cons, evalTerm] at ih ⊢
      rw [ih]
      ring

private lemma evalPoly_flatMap {n α : ℕ} (x : Fin n → ℂ) (l : List (Fin α))
    (f : Fin α → Poly n) :
    evalPoly x (l.flatMap f) = (l.map fun m => evalPoly x (f m)).sum := by
  induction l with
  | nil => simp [evalPoly]
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [evalPoly_append, ih]

private lemma sum_finRange_eq {α : Type*} [AddCommMonoid α] (k : ℕ) (f : Fin k → α) :
    ((List.finRange k).map f).sum = ∑ m : Fin k, f m := by
  rw [← Fin.sum_univ_def]

private lemma evalPoly_expandMul {n r k c : ℕ} (x : Fin n → ℂ)
    (A : MatrixSpec n r k) (B : MatrixSpec n k c) (i : Fin r) (j : Fin c) :
    evalPoly x (expandMul A B i j) = (evalMatrix x A * evalMatrix x B) i j := by
  unfold expandMul
  rw [evalPoly_flatMap, sum_finRange_eq]
  simp [Matrix.mul_apply, evalPoly_mulPoly, evalPoly_entryToPoly, evalMatrix]

private lemma evalPoly_expandMul3 {n r k l c : ℕ} (x : Fin n → ℂ)
    (A : MatrixSpec n r k) (B : MatrixSpec n k l) (C : MatrixSpec n l c)
    (i : Fin r) (j : Fin c) :
    evalPoly x (expandMul3 A B C i j) =
      (evalMatrix x A * evalMatrix x B * evalMatrix x C) i j := by
  unfold expandMul3
  rw [evalPoly_flatMap, sum_finRange_eq]
  simp [Matrix.mul_apply, evalPoly_mulPoly, evalPoly_expandMul, evalPoly_entryToPoly, evalMatrix]

private lemma evalPoly_pentagonResidual {n r k l s c : ℕ} (x : Fin n → ℂ)
    (A : MatrixSpec n r k) (B : MatrixSpec n k l) (C : MatrixSpec n l c)
    (D : MatrixSpec n r s) (E : MatrixSpec n s c) (i : Fin r) (j : Fin c) :
    evalPoly x (pentagonResidual A B C D E i j) =
      (evalMatrix x A * evalMatrix x B * evalMatrix x C -
        evalMatrix x D * evalMatrix x E) i j := by
  unfold pentagonResidual
  rw [evalPoly_append, evalPoly_negPoly, evalPoly_expandMul3, evalPoly_expandMul]
  simp [sub_eq_add_neg]

/-! ### Step 2: Unit polydisc and unit box from unitarity -/

private lemma unitarity_entry_bounds {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ)
    (hU : Uᴴ * U = 1) (i j : Fin d) :
    ‖U i j‖ ≤ 1 ∧ |(U i j).re| ≤ 1 ∧ |(U i j).im| ≤ 1 := by
  have hdiag : (Uᴴ * U) j j = (1 : ℂ) := by
    rw [hU]; simp
  have hsum_c : (∑ k : Fin d, ((‖U k j‖ ^ 2 : ℝ) : ℂ)) = (1 : ℂ) := by
    convert hdiag using 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsum : ∑ k : Fin d, ‖U k j‖ ^ 2 = 1 := by
    exact_mod_cast hsum_c
  have hle_sq : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖U k j‖) (Finset.mem_univ i)
  have hnorm : ‖U i j‖ ≤ 1 := by
    nlinarith [norm_nonneg (U i j)]
  exact ⟨hnorm, (Complex.abs_re_le_norm (U i j)).trans hnorm,
    (Complex.abs_im_le_norm (U i j)).trans hnorm⟩

/-! ### Step 3: Local coordinate repair preserves unit polydisc and reduces energy -/

private lemma localRepair_spec {n : ℕ} (eqs : List (Poly n)) (tol : ℝ)
    (c : Fin n → ℂ) (hc : c ∈ unitPolydisc n) :
    localRepair eqs tol c ∈ unitPolydisc n ∧
    residualEnergy eqs (localRepair eqs tol c) ≤ residualEnergy eqs c := by
  unfold localRepair
  by_cases h : ∃ p ∈ eqs, tol < ‖evalPoly c p‖
  · simp only [dif_pos h]
    by_cases h2 : ∃ i ∈ polyVars (Classical.choose h), ∃ z : ℂ, ‖z‖ ≤ 1 ∧
        residualEnergy eqs (Function.update c i z) < residualEnergy eqs c
    · simp only [dif_pos h2]
      have hz := (Classical.choose_spec h2).2
      have hspec := Classical.choose_spec hz
      refine ⟨?_, le_of_lt hspec.2⟩
      intro j
      by_cases hj : j = Classical.choose h2
      · subst hj; simp [hspec.1]
      · simp [Function.update_of_ne hj, hc j]
    · simp only [dif_neg h2]
      exact ⟨hc, le_rfl⟩
  · simp only [dif_neg h]
    exact ⟨hc, le_rfl⟩

/-! ### Step 4: Occurrence-radius error bound and decreasing halving budget -/

private lemma evalFactor_norm_le_one {n : ℕ} {x : Fin n → ℂ} (hx : x ∈ unitPolydisc n)
    (f : Factor n) : ‖evalFactor x f‖ ≤ 1 := by
  cases hf : f.2 <;> simp [evalFactor, hf, hx f.1]

private lemma evalFactor_sub_norm_le {n : ℕ} (x y : Fin n → ℂ) (f : Factor n) :
    ‖evalFactor x f - evalFactor y f‖ = ‖x f.1 - y f.1‖ := by
  cases hf : f.2
  · simp [evalFactor, hf]
  · simp only [evalFactor, hf, ↓reduceIte, ← map_sub]
    exact Complex.norm_conj _

private lemma prod_evalFactor_norm_le_one {n : ℕ} {x : Fin n → ℂ} (hx : x ∈ unitPolydisc n)
    (fs : List (Factor n)) : ‖(fs.map (evalFactor x)).prod‖ ≤ 1 := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul]
      calc ‖evalFactor x f‖ * ‖(fs.map (evalFactor x)).prod‖
          ≤ 1 * 1 := mul_le_mul (evalFactor_norm_le_one hx f) ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

private lemma prod_evalFactor_sub_norm_le {n : ℕ} {x y : Fin n → ℂ} {r : Fin n → ℝ}
    (hx : x ∈ unitPolydisc n) (hy : y ∈ unitPolydisc n)
    (hxy : ∀ i, ‖x i - y i‖ ≤ r i) (fs : List (Factor n)) :
    ‖(fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod‖ ≤
      (fs.map fun f => r f.1).sum := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have htel : evalFactor x f * (fs.map (evalFactor x)).prod -
            evalFactor y f * (fs.map (evalFactor y)).prod =
          (evalFactor x f - evalFactor y f) * (fs.map (evalFactor x)).prod +
            evalFactor y f * ((fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod) := by
        ring
      rw [htel]
      have h1 : ‖(evalFactor x f - evalFactor y f) * (fs.map (evalFactor x)).prod‖ ≤ r f.1 := by
        rw [norm_mul, evalFactor_sub_norm_le]
        calc ‖x f.1 - y f.1‖ * ‖(fs.map (evalFactor x)).prod‖
            ≤ r f.1 * 1 := mul_le_mul (hxy f.1) (prod_evalFactor_norm_le_one hx fs)
                (norm_nonneg _) ((norm_nonneg _).trans (hxy f.1))
          _ = r f.1 := mul_one _
      have h2 : ‖evalFactor y f * ((fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod)‖ ≤
          (fs.map fun f => r f.1).sum := by
        rw [norm_mul]
        calc ‖evalFactor y f‖ * ‖(fs.map (evalFactor x)).prod - (fs.map (evalFactor y)).prod‖
            ≤ 1 * (fs.map fun f => r f.1).sum :=
                mul_le_mul (evalFactor_norm_le_one hy f) ih (norm_nonneg _) zero_le_one
          _ = (fs.map fun f => r f.1).sum := one_mul _
      exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma evalTerm_sub_norm_le {n : ℕ} {x y : Fin n → ℂ} {r : Fin n → ℝ}
    (hx : x ∈ unitPolydisc n) (hy : y ∈ unitPolydisc n)
    (hxy : ∀ i, ‖x i - y i‖ ≤ r i) (t : Term n) :
    ‖evalTerm x t - evalTerm y t‖ ≤ termRadiusBound r t := by
  unfold evalTerm termRadiusBound
  rw [← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (prod_evalFactor_sub_norm_le hx hy hxy t.factors) (norm_nonneg _)

private lemma evalPoly_sub_norm_le {n : ℕ} {x y : Fin n → ℂ} {r : Fin n → ℝ}
    (hx : x ∈ unitPolydisc n) (hy : y ∈ unitPolydisc n)
    (hxy : ∀ i, ‖x i - y i‖ ≤ r i) (p : Poly n) :
    ‖evalPoly x p - evalPoly y p‖ ≤ polyRadiusBound r p := by
  induction p with
  | nil => simp [evalPoly, polyRadiusBound]
  | cons t ts ih =>
      simp only [evalPoly, polyRadiusBound, List.map_cons, List.sum_cons] at ih ⊢
      have htel : (evalTerm x t + (ts.map (evalTerm x)).sum) -
            (evalTerm y t + (ts.map (evalTerm y)).sum) =
          (evalTerm x t - evalTerm y t) +
            ((ts.map (evalTerm x)).sum - (ts.map (evalTerm y)).sum) := by
        ring
      rw [htel]
      exact (norm_add_le _ _).trans (add_le_add (evalTerm_sub_norm_le hx hy hxy t) ih)

private lemma halvingsNeeded_half_lt {δ r : ℝ} (hδ : 0 < δ) (hr : δ < r) :
    halvingsNeeded δ (r / 2) < halvingsNeeded δ r := by
  unfold halvingsNeeded
  rw [if_neg (not_le.mpr hr)]
  have h1 : 1 < r / δ := (one_lt_div hδ).mpr hr
  have hceil_ge : 2 ≤ Nat.ceil (r / δ) := by
    have : 1 < Nat.ceil (r / δ) := by
      exact_mod_cast (lt_of_lt_of_le h1 (Nat.le_ceil (r / δ)))
    omega
  set k := Nat.clog 2 (Nat.ceil (r / δ)) with hk_def
  have hk_pos : 0 < k := by
    rw [hk_def]
    exact Nat.clog_pos (by omega) (by omega)
  split_ifs with hhalf
  · exact hk_pos
  · have hpow : Nat.ceil (r / δ) ≤ 2 ^ k := Nat.le_pow_clog (by omega) _
    have hdiv_le : r / 2 / δ ≤ (2 ^ (k - 1) : ℕ) := by
      have hpow_r : (Nat.ceil (r / δ) : ℝ) ≤ (2 ^ k : ℕ) := by exact_mod_cast hpow
      have hle_r : r / δ ≤ (2 ^ k : ℕ) := (Nat.le_ceil _).trans hpow_r
      have h2k : ((2 ^ k : ℕ) : ℝ) = 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
        push_cast
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [pow_succ]
        ring
      rw [h2k] at hle_r
      have hrew : r / 2 / δ = (r / δ) / 2 := by ring
      rw [hrew]
      linarith
    have hceil_half : Nat.ceil (r / 2 / δ) ≤ 2 ^ (k - 1) := Nat.ceil_le.mpr hdiv_le
    have hclog_half : Nat.clog 2 (Nat.ceil (r / 2 / δ)) ≤ k - 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr hceil_half
    omega

private lemma radiusBudget_split_lt {n : ℕ} (δ : ℝ) (B : Box n) (i : Fin n) (isIm : Bool)
    (hδ : 0 < δ) (hbig : if isIm then δ < B.imRad i else δ < B.reRad i) :
    radiusBudget δ (B.split i isIm).1 < radiusBudget δ B ∧
    radiusBudget δ (B.split i isIm).2 < radiusBudget δ B := by
  cases isIm
  · simp only [Bool.false_eq_true, ↓reduceIte] at hbig
    have hlt := halvingsNeeded_half_lt hδ hbig
    constructor <;>
    · unfold radiusBudget
      refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, ?_⟩
      · intro j _
        by_cases hj : j = i
        · subst hj; simp [Box.split, hlt.le]
        · simp [Box.split, Function.update_of_ne hj]
      · simp [Box.split, hlt]
  · simp only [↓reduceIte] at hbig
    have hlt := halvingsNeeded_half_lt hδ hbig
    constructor <;>
    · unfold radiusBudget
      refine Finset.sum_lt_sum ?_ ⟨i, Finset.mem_univ i, ?_⟩
      · intro j _
        by_cases hj : j = i
        · subst hj; simp [Box.split, hlt.le]
        · simp [Box.split, Function.update_of_ne hj]
      · simp [Box.split, hlt]

/-! ### Step 5: Soundness of `solvePentagon` -/

private lemma clampUnit_mem (z : ℂ) : ‖clampUnit z‖ ≤ 1 := by
  unfold clampUnit
  split_ifs with hz
  · exact hz
  · have hpos : 0 < ‖z‖ := by linarith
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

private lemma clampVec_mem {n : ℕ} (x : Fin n → ℂ) : clampVec x ∈ unitPolydisc n :=
  fun i => clampUnit_mem (x i)

private lemma unitPolydisc_subset_unitBox {n : ℕ} {x : Fin n → ℂ} (hx : x ∈ unitPolydisc n) :
    x ∈ unitBox n :=
  fun i => ⟨(Complex.abs_re_le_norm (x i)).trans (hx i),
            (Complex.abs_im_le_norm (x i)).trans (hx i)⟩

private lemma clampUnit_dist_le {z w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖clampUnit z - w‖ ≤ ‖z - w‖ := by
  unfold clampUnit
  split_ifs with hz
  · exact le_rfl
  · have hgt : 1 < ‖z‖ := not_le.mp hz
    have hpos : 0 < ‖z‖ := by linarith
    set r := ‖z‖ with hr_def
    have hsq : ‖z / (r : ℂ) - w‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
      have hre : (z / (r : ℂ)).re = z.re / r := by simp [Complex.div_ofReal_re]
      have him : (z / (r : ℂ)).im = z.im / r := by simp [Complex.div_ofReal_im]
      have hns1 : ‖z - w‖ ^ 2 = (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      have hns2 : ‖z / (r : ℂ) - w‖ ^ 2 = (z.re / r - w.re) ^ 2 + (z.im / r - w.im) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [hre, him, sq]
      have hzr : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
        rw [hr_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hwr : w.re ^ 2 + w.im ^ 2 ≤ 1 := by
        have : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
        nlinarith
      have hcs : z.re * w.re + z.im * w.im ≤ r := by
        have h1 : (z.re * w.re + z.im * w.im) ^ 2 ≤
            (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
          nlinarith [sq_nonneg (z.re * w.im - z.im * w.re)]
        have h2 : (z.re ^ 2 + z.im ^ 2) * (w.re ^ 2 + w.im ^ 2) ≤ r ^ 2 := by
          rw [hzr]; nlinarith
        nlinarith
      rw [hns1, hns2]
      have hdiff : ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) -
            ((z.re / r - w.re) ^ 2 + (z.im / r - w.im) ^ 2) =
          (r - 1) * ((r + 1) - 2 * (z.re * w.re + z.im * w.im) / r) := by
        field_simp [hpos.ne']
        nlinarith [hzr]
      have hterm : 0 ≤ (r + 1) - 2 * (z.re * w.re + z.im * w.im) / r := by
        have hdiv : (z.re * w.re + z.im * w.im) / r ≤ 1 := (div_le_one hpos).mpr hcs
        have hrew : 2 * (z.re * w.re + z.im * w.im) / r =
            2 * ((z.re * w.re + z.im * w.im) / r) := by ring
        rw [hrew]; linarith
      nlinarith
    nlinarith [norm_nonneg (z / (r : ℂ) - w), norm_nonneg (z - w)]

private lemma box_dist_le_rad {n : ℕ} {B : Box n} {x : Fin n → ℂ} (hx : B.mem x) (i : Fin n) :
    ‖x i - B.center i‖ ≤ B.rad i := by
  have h1 : ‖x i - B.center i‖ ≤ |(x i - B.center i).re| + |(x i - B.center i).im| :=
    Complex.norm_le_abs_re_add_abs_im (x i - B.center i)
  have h2 := hx i
  simp only [Complex.sub_re, Complex.sub_im] at h1
  exact h1.trans (add_le_add h2.1 h2.2)

private lemma box_clamp_dist_le_rad {n : ℕ} {B : Box n} {x : Fin n → ℂ}
    (hxB : B.mem x) (hxU : x ∈ unitPolydisc n) (i : Fin n) :
    ‖x i - clampVec B.center i‖ ≤ B.rad i := by
  rw [norm_sub_rev]
  exact (clampUnit_dist_le (hxU i)).trans (by rw [norm_sub_rev]; exact box_dist_le_rad hxB i)

private lemma box_mem_split {n : ℕ} (B : Box n) (i : Fin n) (isIm : Bool)
    {x : Fin n → ℂ} (hx : B.mem x) :
    (B.split i isIm).1.mem x ∨ (B.split i isIm).2.mem x := by
  cases isIm
  · simp only [Box.split, Bool.false_eq_true, ↓reduceIte]
    by_cases hside : (x i).re ≤ (B.center i).re
    · left
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have hbi := hx j
        exact ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hbi.1).1], by linarith⟩, hbi.2⟩
      · simp [Function.update_of_ne hj, hx j]
    · right
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have hbi := hx j
        exact ⟨abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hbi.1).2]⟩, hbi.2⟩
      · simp [Function.update_of_ne hj, hx j]
  · simp only [Box.split, ↓reduceIte]
    by_cases hside : (x i).im ≤ (B.center i).im
    · left
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have hbi := hx j
        exact ⟨hbi.1, abs_le.mpr ⟨by linarith [(abs_le.mp hbi.2).1], by linarith⟩⟩
      · simp [Function.update_of_ne hj, hx j]
    · right
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        have hbi := hx j
        exact ⟨hbi.1, abs_le.mpr ⟨by linarith, by linarith [(abs_le.mp hbi.2).2]⟩⟩
      · simp [Function.update_of_ne hj, hx j]

private lemma unitBoxInit_mem_of_unitPolydisc {n : ℕ} {x : Fin n → ℂ}
    (hx : x ∈ unitPolydisc n) : (unitBoxInit n).mem x := by
  intro i
  simp [unitBoxInit, (Complex.abs_re_le_norm (x i)).trans (hx i),
    (Complex.abs_im_le_norm (x i)).trans (hx i)]

private lemma foldl_max_ge_init {n : ℕ} (l : List (Poly n)) (a : ℝ) :
    a ≤ l.foldl (fun acc p => max acc (polyWeight p)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons p ps ih =>
      exact (le_max_left a (polyWeight p)).trans (ih (max a (polyWeight p)))

private lemma foldl_max_ge_mem {n : ℕ} (l : List (Poly n)) (a : ℝ) {p : Poly n} (hp : p ∈ l) :
    polyWeight p ≤ l.foldl (fun acc q => max acc (polyWeight q)) a := by
  induction l generalizing a with
  | nil => cases hp
  | cons q qs ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact (le_max_right a (polyWeight p)).trans (foldl_max_ge_init qs _)
      · exact ih (max a (polyWeight q)) hmem

private lemma systemWeight_ge_one {n : ℕ} (eqs : List (Poly n)) :
    1 ≤ systemWeight eqs :=
  foldl_max_ge_init eqs 1

private lemma polyWeight_le_systemWeight {n : ℕ} {eqs : List (Poly n)} {p : Poly n}
    (hp : p ∈ eqs) : polyWeight p ≤ systemWeight eqs :=
  foldl_max_ge_mem eqs 1 hp

private lemma list_sum_map_le_mul_length {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ)
    (hf : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ c * (l.length : ℝ) := by
  induction l with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : f a ≤ c := hf a (by simp)
      have has := ih fun b hb => hf b (by simp [hb])
      linarith

private lemma termRadiusBound_le_of_vars_le {n : ℕ} (r : Fin n → ℝ) (c : ℝ) (t : Term n)
    (h : ∀ i ∈ t.factors.map Prod.fst, r i ≤ c) :
    termRadiusBound r t ≤ ‖t.coeff‖ * (t.factors.length : ℝ) * c := by
  unfold termRadiusBound
  have hsum : (t.factors.map fun f => r f.1).sum ≤ c * (t.factors.length : ℝ) :=
    list_sum_map_le_mul_length t.factors (fun f => r f.1) c fun f hf =>
      h f.1 (List.mem_map_of_mem (f := Prod.fst) hf)
  calc ‖t.coeff‖ * (t.factors.map fun f => r f.1).sum
      ≤ ‖t.coeff‖ * (c * (t.factors.length : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = ‖t.coeff‖ * (t.factors.length : ℝ) * c := by ring

private lemma polyRadiusBound_le_weight_mul {n : ℕ} (r : Fin n → ℝ) (c : ℝ) (p : Poly n)
    (h : ∀ i ∈ polyVars p, r i ≤ c) :
    polyRadiusBound r p ≤ polyWeight p * c := by
  induction p with
  | nil => simp [polyRadiusBound, polyWeight]
  | cons t ts ih =>
      have ht : termRadiusBound r t ≤ ‖t.coeff‖ * (t.factors.length : ℝ) * c :=
        termRadiusBound_le_of_vars_le r c t fun i hi => by
          apply h i
          simp [polyVars, hi]
      have hts : polyRadiusBound r ts ≤ polyWeight ts * c :=
        ih fun i hi => by
          apply h i
          simp only [polyVars, List.flatMap_cons, List.mem_append]
          exact Or.inr hi
      calc polyRadiusBound r (t :: ts)
          = termRadiusBound r t + polyRadiusBound r ts := by
              simp [polyRadiusBound]
        _ ≤ ‖t.coeff‖ * (t.factors.length : ℝ) * c + polyWeight ts * c :=
              add_le_add ht hts
        _ = (‖t.coeff‖ * (t.factors.length : ℝ) + polyWeight ts) * c := by ring
        _ = polyWeight (t :: ts) * c := by
              simp [polyWeight]

private lemma polyRadiusBound_le_tol {n : ℕ} {eqs : List (Poly n)} {tol : ℝ} {B : Box n}
    {p : Poly n} (hp : p ∈ eqs) (htol : 0 < tol)
    (hvars : ∀ i ∈ polyVars p, B.reRad i ≤ targetDelta eqs tol ∧ B.imRad i ≤ targetDelta eqs tol) :
    polyRadiusBound B.rad p ≤ tol := by
  set δ := targetDelta eqs tol with hδ_def
  have hW_pos : 0 < systemWeight eqs := lt_of_lt_of_le zero_lt_one (systemWeight_ge_one eqs)
  have hδ_pos : 0 < δ := by
    rw [hδ_def, targetDelta]
    exact div_pos htol (by linarith)
  have h1 : polyRadiusBound B.rad p ≤ polyWeight p * (2 * δ) :=
    polyRadiusBound_le_weight_mul B.rad (2 * δ) p fun i hi => by
      have hvi := hvars i hi
      unfold Box.rad; linarith
  have h2 : polyWeight p * (2 * δ) ≤ systemWeight eqs * (2 * δ) :=
    mul_le_mul_of_nonneg_right (polyWeight_le_systemWeight hp) (by linarith)
  have h3 : systemWeight eqs * (2 * δ) = tol := by
    rw [hδ_def, targetDelta]
    field_simp [hW_pos.ne']
  linarith

private lemma halvingsNeeded_eq_zero_iff {δ r : ℝ} (hδ : 0 < δ) :
    halvingsNeeded δ r = 0 → r ≤ δ := by
  intro h
  unfold halvingsNeeded at h
  by_contra hgt
  rw [if_neg hgt] at h
  have h1 : 1 < r / δ := (one_lt_div hδ).mpr (not_le.mp hgt)
  have hceil_ge : 2 ≤ Nat.ceil (r / δ) := by
    have : 1 < Nat.ceil (r / δ) := by
      exact_mod_cast (lt_of_lt_of_le h1 (Nat.le_ceil (r / δ)))
    omega
  have hpos : 0 < Nat.clog 2 (Nat.ceil (r / δ)) := Nat.clog_pos (by omega) (by omega)
  omega

private lemma solveBox_sound {n : ℕ} (eqs : List (Poly n)) (tol : ℝ) (htol : 0 < tol)
    (fuel : ℕ) (B : Box n) (hfuel : radiusBudget (targetDelta eqs tol) B ≤ fuel) :
    match solveBox eqs tol (targetDelta eqs tol) fuel B with
    | some y => y ∈ unitPolydisc n ∧ y ∈ unitBox n ∧ ∀ p ∈ eqs, ‖evalPoly y p‖ ≤ tol
    | none => ¬ ∃ x ∈ unitPolydisc n, B.mem x ∧ ∀ p ∈ eqs, evalPoly x p = 0 := by
  set δ := targetDelta eqs tol with hδ_def
  have hW_pos : 0 < systemWeight eqs := lt_of_lt_of_le zero_lt_one (systemWeight_ge_one eqs)
  have hδ_pos : 0 < δ := by
    rw [hδ_def, targetDelta]; exact div_pos htol (by linarith)
  induction fuel generalizing B with
  | zero =>
      simp only [solveBox]
      set c := clampVec B.center
      set y := localRepair eqs tol c
      split_ifs with hy hc
      · have hyU : y ∈ unitPolydisc n := (localRepair_spec eqs tol c (clampVec_mem B.center)).1
        exact ⟨hyU, unitPolydisc_subset_unitBox hyU, hy⟩
      · have hcU : c ∈ unitPolydisc n := clampVec_mem B.center
        exact ⟨hcU, unitPolydisc_subset_unitBox hcU, hc⟩
      · rintro ⟨x, hxU, hxB, hx0⟩
        apply hc
        intro p hp
        have hbud0 : radiusBudget δ B = 0 := Nat.le_zero.mp hfuel
        have hleδ : ∀ i : Fin n, B.reRad i ≤ δ ∧ B.imRad i ≤ δ := fun i => by
          have hi : halvingsNeeded δ (B.reRad i) + halvingsNeeded δ (B.imRad i) = 0 :=
            (Finset.sum_eq_zero_iff.mp hbud0) i (Finset.mem_univ i)
          exact ⟨halvingsNeeded_eq_zero_iff hδ_pos (by omega),
                 halvingsNeeded_eq_zero_iff hδ_pos (by omega)⟩
        have hbound : ‖evalPoly c p‖ ≤ polyRadiusBound B.rad p := by
          have h := evalPoly_sub_norm_le (r := B.rad) (clampVec_mem B.center) hxU
            (fun i => by rw [norm_sub_rev]; exact box_clamp_dist_le_rad hxB hxU i) p
          rwa [hx0 p hp, sub_zero] at h
        exact hbound.trans (polyRadiusBound_le_tol hp htol fun i _ => hleδ i)
  | succ fuel ih =>
      simp only [solveBox]
      set c := clampVec B.center
      set y := localRepair eqs tol c
      split_ifs with hy hc hexcl hsplit
      · have hyU : y ∈ unitPolydisc n := (localRepair_spec eqs tol c (clampVec_mem B.center)).1
        exact ⟨hyU, unitPolydisc_subset_unitBox hyU, hy⟩
      · have hcU : c ∈ unitPolydisc n := clampVec_mem B.center
        exact ⟨hcU, unitPolydisc_subset_unitBox hcU, hc⟩
      · rintro ⟨x, hxU, hxB, hx0⟩
        obtain ⟨p, hp, hgt⟩ := hexcl
        have hbound : ‖evalPoly c p‖ ≤ polyRadiusBound B.rad p := by
          have h := evalPoly_sub_norm_le (r := B.rad) (clampVec_mem B.center) hxU
            (fun i => by rw [norm_sub_rev]; exact box_clamp_dist_le_rad hxB hxU i) p
          rwa [hx0 p hp, sub_zero] at h
        linarith
      · set i := Classical.choose (Classical.choose_spec hsplit).2
        set isIm := !(δ < B.reRad i)
        have hbig : if isIm then δ < B.imRad i else δ < B.reRad i := by
          have hi := (Classical.choose_spec (Classical.choose_spec hsplit).2).2
          by_cases hre : δ < B.reRad i
          · simp [isIm, hre]
          · simp only [isIm, hre]
            exact hi.resolve_left hre
        have ⟨hlo_lt, hhi_lt⟩ := radiusBudget_split_lt δ B i isIm hδ_pos hbig
        have hlo_ih := ih (B.split i isIm).1 (by omega)
        have hhi_ih := ih (B.split i isIm).2 (by omega)
        cases hlo_res : solveBox eqs tol δ fuel (B.split i isIm).1 with
        | some sol =>
            rw [hlo_res] at hlo_ih
            exact hlo_ih
        | none =>
            rw [hlo_res] at hlo_ih
            cases hhi_res : solveBox eqs tol δ fuel (B.split i isIm).2 with
            | some sol =>
                rw [hhi_res] at hhi_ih
                exact hhi_ih
            | none =>
                rw [hhi_res] at hhi_ih
                rintro ⟨x, hxU, hxB, hx0⟩
                rcases box_mem_split B i isIm hxB with hmem | hmem
                · exact hlo_ih ⟨x, hxU, hmem, hx0⟩
                · exact hhi_ih ⟨x, hxU, hmem, hx0⟩
      · rintro ⟨x, hxU, hxB, hx0⟩
        apply hc
        intro p hp
        have hvars : ∀ i ∈ polyVars p, B.reRad i ≤ δ ∧ B.imRad i ≤ δ := by
          intro i hi
          by_contra hnot
          apply hsplit
          refine ⟨p, hp, i, hi, ?_⟩
          by_cases hre : δ < B.reRad i
          · exact Or.inl hre
          · exact Or.inr (by
              by_contra him
              exact hnot ⟨not_lt.mp hre, not_lt.mp him⟩)
        have hbound : ‖evalPoly c p‖ ≤ polyRadiusBound B.rad p := by
          have h := evalPoly_sub_norm_le (r := B.rad) (clampVec_mem B.center) hxU
            (fun i => by rw [norm_sub_rev]; exact box_clamp_dist_le_rad hxB hxU i) p
          rwa [hx0 p hp, sub_zero] at h
        exact hbound.trans (polyRadiusBound_le_tol hp htol hvars)

private lemma solvePentagon_sound {n : ℕ} (eqs : List (Poly n)) (tol : ℝ) (htol : 0 < tol) :
    match solvePentagon eqs tol with
    | some y => y ∈ unitPolydisc n ∧ y ∈ unitBox n ∧ ∀ p ∈ eqs, ‖evalPoly y p‖ ≤ tol
    | none => ¬ ∃ x ∈ unitPolydisc n, ∀ p ∈ eqs, evalPoly x p = 0 := by
  unfold solvePentagon
  have h := solveBox_sound eqs tol htol (radiusBudget (targetDelta eqs tol) (unitBoxInit n))
    (unitBoxInit n) le_rfl
  cases hres : solveBox eqs tol (targetDelta eqs tol)
      (radiusBudget (targetDelta eqs tol) (unitBoxInit n)) (unitBoxInit n) with
  | some y => rw [hres] at h; exact h
  | none =>
      rw [hres] at h
      rintro ⟨x, hxU, hx0⟩
      exact h ⟨x, hxU, unitBoxInit_mem_of_unitPolydisc hxU, hx0⟩

/-! ### Step 6: Compactness characterization -/

private lemma continuous_evalFactor {n : ℕ} (f : Factor n) :
    Continuous (fun x : Fin n → ℂ => evalFactor x f) := by
  cases hf : f.2
  · simp only [evalFactor, hf, Bool.false_eq_true, ↓reduceIte]
    exact continuous_apply f.1
  · simp only [evalFactor, hf, ↓reduceIte]
    exact Complex.continuous_conj.comp (continuous_apply f.1)

private lemma continuous_evalTerm {n : ℕ} (t : Term n) :
    Continuous (fun x : Fin n → ℂ => evalTerm x t) := by
  unfold evalTerm
  apply Continuous.mul continuous_const
  induction t.factors with
  | nil => simpa using continuous_const
  | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons]
      exact (continuous_evalFactor f).mul ih

private lemma continuous_evalPoly {n : ℕ} (p : Poly n) :
    Continuous (fun x : Fin n → ℂ => evalPoly x p) := by
  unfold evalPoly
  induction p with
  | nil => simpa using continuous_const
  | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (continuous_evalTerm t).add ih

private lemma isCompact_unitPolydisc (n : ℕ) : IsCompact (unitPolydisc n) := by
  have heq : unitPolydisc n = Set.univ.pi fun _ : Fin n => Metric.closedBall (0 : ℂ) 1 := by
    ext x
    simp [unitPolydisc, Metric.mem_closedBall, dist_zero_right]
  rw [heq]
  exact isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1

private lemma exists_exact_iff_forall_tol {n : ℕ} (eqs : List (Poly n)) :
    (∃ x ∈ unitPolydisc n, ∀ p ∈ eqs, evalPoly x p = 0) ↔
      ∀ tol : ℝ, 0 < tol → (solvePentagon eqs tol).isSome := by
  constructor
  · intro hex tol htol
    have hs := solvePentagon_sound eqs tol htol
    cases hres : solvePentagon eqs tol with
    | some y => simp
    | none =>
        rw [hres] at hs
        exact (hs hex).elim
  · intro hall
    have hseq : ∀ k : ℕ, ∃ x ∈ unitPolydisc n,
        ∀ p ∈ eqs, ‖evalPoly x p‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hsome := hall _ hpos
      have hs := solvePentagon_sound eqs (1 / ((k : ℝ) + 1)) hpos
      cases hres : solvePentagon eqs (1 / ((k : ℝ) + 1)) with
      | none =>
          rw [hres] at hsome
          cases hsome
      | some y =>
          rw [hres] at hs
          exact ⟨y, hs.1, hs.2.2⟩
    choose seq hmem hbound using hseq
    obtain ⟨x, hxU, φ, hφ_mono, hφ_tend⟩ := (isCompact_unitPolydisc n).tendsto_subseq hmem
    refine ⟨x, hxU, ?_⟩
    intro p hp
    have hcont : Continuous (fun y : Fin n → ℂ => ‖evalPoly y p‖) :=
      continuous_norm.comp (continuous_evalPoly p)
    have ht_lhs : Tendsto (fun k => ‖evalPoly (seq (φ k)) p‖) atTop (𝓝 ‖evalPoly x p‖) :=
      (hcont.tendsto x).comp hφ_tend
    have ht_rhs : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hle : ∀ k : ℕ, ‖evalPoly (seq (φ k)) p‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k
      have h1 := hbound (φ k) p hp
      have h2 : (1 : ℝ) / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        have : k ≤ φ k := hφ_mono.id_le k
        exact_mod_cast Nat.add_le_add_right this 1
      exact h1.trans h2
    have hnorm_le : ‖evalPoly x p‖ ≤ 0 :=
      le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hle)
    exact norm_le_zero_iff.mp hnorm_le

end OMA_mo_177123_Proof

theorem OMA.solution : type_of% @OMA.S_mo_177123.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r k l s c x M A B C D E
    exact ⟨OMA_mo_177123_Proof.evalMatrix_conjTransposeSpec x M,
           OMA_mo_177123_Proof.evalPoly_pentagonResidual x A B C D E⟩
  · intro d U hU i j
    exact OMA_mo_177123_Proof.unitarity_entry_bounds U hU i j
  · intro n eqs tol c hc
    exact OMA_mo_177123_Proof.localRepair_spec eqs tol c hc
  · intro n x y r p hx hy hxy
    exact OMA_mo_177123_Proof.evalPoly_sub_norm_le hx hy hxy p
  · intro n δ B i isIm hδ hbig
    exact OMA_mo_177123_Proof.radiusBudget_split_lt δ B i isIm hδ hbig
  · intro n eqs tol htol
    exact OMA_mo_177123_Proof.solvePentagon_sound eqs tol htol
  · intro n eqs
    exact OMA_mo_177123_Proof.exists_exact_iff_forall_tol eqs
