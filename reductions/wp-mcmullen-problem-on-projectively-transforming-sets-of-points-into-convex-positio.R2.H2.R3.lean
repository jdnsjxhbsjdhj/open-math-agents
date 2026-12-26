import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2

/-!
# Gale-Dual Full-Spark Tope-Domination Reduction for McMullen's Problem (`R2.H2.R3`)

This reduction unconditionally proves the full Gale-dual / tope-domination obstruction theorem
for McMullen's problem on `2 d + 2` points in `ℝ^d`:

Given any full-spark `(d + 1) × (2 d + 2)` real matrix `W` (every `(d + 1) × (d + 1)` column
submatrix has nonzero determinant) whose tope set dominates the sign hypercube `{±1}^(2 d + 2)`
at Hamming radius 1 — i.e. for every sign vector `s : Fin (2 * d + 2) → Bool` there exist
`u : Fin (d + 1) → ℝ` and `i : Fin (2 * d + 2)` such that `(W.vecMul u)` agrees weakly with `s`
on every `j ≠ i` and disagrees strictly with `s` at `i` — we construct an explicit general-position
point configuration `x : Fin (2 * d + 2) → (Fin d → ℝ)` that cannot be projectively mapped into
convex position (`¬ McMullenProp d (2 * d + 2)`).

Proof outline inside this reduction:
1. Split `W = [W₁ | W₂]` into two `(d + 1) × (d + 1)` blocks (`W₁` invertible by full spark)
   and form the explicit Gale dual `V = [-(W₁⁻¹ * W₂)ᵀ | I]` satisfying `V * Wᵀ = 0`.
2. Prove full-spark duality: every `(d + 1) × (d + 1)` submatrix of `V` has nonzero determinant.
3. Choose a moment vector `h = (1, t, ..., t^d)` avoiding all columns of `V` via polynomial roots,
   and form the upper-triangular unit-determinant matrix `Q` with first row `h`.
4. Dehomogenize `Q * V` to obtain `x : Fin (2 * d + 2) → (Fin d → ℝ)` in general position
   (`GenPos x`), and lift the Gale-domination witness `W.vecMul u` for the projective sign pattern
   to an explicit convex combination (`Finset.centerMass`) witnessing `y i ∈ convexHull ℝ (y '' {j | j ≠ i})`.

This splits `R2.H2` cleanly along the classical known/open boundary into two pure linear-algebraic
hypotheses with no projective geometry, convex hulls, or affine independence left in the goals:
- `H1`: Gale-dual full-spark radius-1 tope-domination obstructions in the known dimensions
  `2 ≤ d ≤ 4` (ranks 3, 4, 5).
- `H2`: Gale-dual full-spark radius-1 tope-domination obstructions in the open higher dimensions
  `5 ≤ d` (rank `d + 1 ≥ 6`).
-/

namespace OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R3

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio
open scoped BigOperators Matrix

private lemma sum_fin_two_mul_add_two {d : ℕ} (f : Fin (2 * d + 2) → ℝ) :
    ∑ j : Fin (2 * d + 2), f j =
      (∑ c : Fin (d + 1), f ⟨c.1, by omega⟩) +
      (∑ c : Fin (d + 1), f ⟨c.1 + (d + 1), by omega⟩) := by
  have h1 : (∑ j : Fin (2 * d + 2), f j) =
      ∑ j : Fin ((d + 1) + (d + 1)), f (j.cast (by omega)) := by
    refine Fintype.sum_equiv (finCongr (by omega)) _ _ ?_
    intro j
    rfl
  rw [h1, Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun c _ => ?_
    rfl
  · refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ext
    simp

private lemma gale_dual_orth {d : ℕ} (W : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ)
    (hspark : ∀ e : Fin (d + 1) → Fin (2 * d + 2), StrictMono e →
      (W.submatrix id e).det ≠ 0) :
    let W₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun r c => W r ⟨c.1, by omega⟩
    let W₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun r c => W r ⟨c.1 + (d + 1), by omega⟩
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := W₁⁻¹ * W₂
    let V : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ :=
      fun k j => if h : j.1 < d + 1 then -M ⟨j.1, h⟩ k
                 else if j.1 - (d + 1) = k.1 then 1 else 0
    V * Wᵀ = 0 := by
  intro W₁ W₂ M V
  have hW₁_det : W₁.det ≠ 0 := by
    let e : Fin (d + 1) → Fin (2 * d + 2) := fun c => ⟨c.1, by omega⟩
    have he : StrictMono e := fun a b hab => hab
    have hsub : W.submatrix id e = W₁ := rfl
    rw [← hsub]
    exact hspark e he
  have hW₁_mul : W₁ * M = W₂ := by
    dsimp only [M]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv W₁ (isUnit_iff_ne_zero.mpr hW₁_det),
      Matrix.one_mul]
  ext k r
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsplit := sum_fin_two_mul_add_two (fun j => V k j * Wᵀ j r)
  rw [hsplit]
  have hfirst : (∑ c : Fin (d + 1), V k ⟨c.1, by omega⟩ * Wᵀ ⟨c.1, by omega⟩ r) = -(W₁ * M) r k := by
    rw [Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [V, W₁, Matrix.transpose_apply, c.2, dite_true]
    ring
  have hsecond : (∑ c : Fin (d + 1), V k ⟨c.1 + (d + 1), by omega⟩ * Wᵀ ⟨c.1 + (d + 1), by omega⟩ r) = W₂ r k := by
    have hterm : ∀ c : Fin (d + 1),
        V k ⟨c.1 + (d + 1), by omega⟩ * Wᵀ ⟨c.1 + (d + 1), by omega⟩ r =
          if c = k then W₂ r c else 0 := by
      intro c
      have hnot : ¬ (c.1 + (d + 1) < d + 1) := by omega
      have hsub : c.1 + (d + 1) - (d + 1) = c.1 := by omega
      simp only [V, W₂, Matrix.transpose_apply, hnot, dite_false, hsub]
      by_cases hck : c = k
      · subst hck
        simp
      · have hck' : c.1 ≠ k.1 := fun h => hck (Fin.ext h)
        simp [hck, hck']
    simp_rw [hterm]
    simp
  rw [hfirst, hsecond, hW₁_mul, neg_add_cancel]

private lemma gale_dual_full_spark {d : ℕ} (W : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ)
    (hspark : ∀ e : Fin (d + 1) → Fin (2 * d + 2), StrictMono e →
      (W.submatrix id e).det ≠ 0) :
    let W₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun r c => W r ⟨c.1, by omega⟩
    let W₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun r c => W r ⟨c.1 + (d + 1), by omega⟩
    let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := W₁⁻¹ * W₂
    let V : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ :=
      fun k j => if h : j.1 < d + 1 then -M ⟨j.1, h⟩ k
                 else if j.1 - (d + 1) = k.1 then 1 else 0
    ∀ e : Fin (d + 1) → Fin (2 * d + 2), StrictMono e → (V.submatrix id e).det ≠ 0 := by
  intro W₁ W₂ M V e he hdet0
  have horth : V * Wᵀ = 0 := gale_dual_orth W hspark
  have hdetT : (V.submatrix id e)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    exact hdet0
  obtain ⟨z, hz_ne, hz_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  let v : Fin (2 * d + 2) → ℝ := Vᵀ.mulVec z
  have hv_on_e : ∀ i : Fin (d + 1), v (e i) = 0 := by
    intro i
    have hi := congrFun hz_zero i
    simpa [v, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply] using hi
  have hWv : W.mulVec v = 0 := by
    have h1 : W * Vᵀ = 0 := by
      have := congrArg Matrix.transpose horth
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using this
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
  let S : Finset (Fin (2 * d + 2)) := Finset.univ.image e
  have hScard : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ he.injective, Finset.card_univ, Fintype.card_fin]
  let Sc : Finset (Fin (2 * d + 2)) := Sᶜ
  have hSccard : Sc.card = d + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hScard]
    omega
  let e' : Fin (d + 1) ≃o Sc := Sc.orderIsoOfFin hSccard
  let f' : Fin (d + 1) → Fin (2 * d + 2) := fun i => (e' i).1
  have hf'_mono : StrictMono f' := fun a b hab => e'.strictMono hab
  have hsub_zero : (W.submatrix id f').mulVec (fun i => v (f' i)) = 0 := by
    ext r
    have hr := congrFun hWv r
    rw [Matrix.mulVec, dotProduct] at hr ⊢
    rw [Pi.zero_apply] at hr ⊢
    rw [← hr]
    have hsum_Sc : (∑ j : Fin (2 * d + 2), W r j * v j) = ∑ j ∈ Sc, W r j * v j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Sc) ?_
      intro j _ hjSc
      have hjS : j ∈ S := by
        simpa [Sc] using hjSc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hjS
      rw [hv_on_e i, mul_zero]
    rw [hsum_Sc]
    rw [← Finset.sum_coe_sort Sc (fun j => W r j * v j)]
    refine Fintype.sum_equiv e'.toEquiv _ _ ?_
    intro i
    simp [Matrix.submatrix_apply, f']
  have hv_on_f' : (fun i => v (f' i)) = 0 := by
    by_contra hne
    have hdet' := Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i => v (f' i), hne, hsub_zero⟩
    exact hspark f' hf'_mono hdet'
  have hv_all : ∀ j : Fin (2 * d + 2), v j = 0 := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact hv_on_e i
    · have hjSc : j ∈ Sc := by simpa [Sc] using hj
      have h1 := congrFun hv_on_f' (e'.symm ⟨j, hjSc⟩)
      simpa [f'] using h1
  apply hz_ne
  ext k
  have hk := hv_all ⟨k.1 + (d + 1), by omega⟩
  have hnot : ¬ (k.1 + (d + 1) < d + 1) := by omega
  have hsub : k.1 + (d + 1) - (d + 1) = k.1 := by omega
  have hval : v ⟨k.1 + (d + 1), by omega⟩ = z k := by
    dsimp only [v]
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ m : Fin (d + 1),
        Vᵀ ⟨k.1 + (d + 1), by omega⟩ m * z m = if m = k then z m else 0 := by
      intro m
      rw [Matrix.transpose_apply]
      dsimp only [V]
      rw [dif_neg hnot, hsub]
      by_cases hmk : m = k
      · subst hmk
        simp
      · have hmk' : k.1 ≠ m.1 := fun h => hmk (Fin.ext h.symm)
        simp [hmk, hmk']
    simp_rw [hterm]
    simp
  rw [hval] at hk
  exact hk

private lemma exists_moment_avoiding_cols {d : ℕ}
    (V : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ)
    (hcol_ne : ∀ j : Fin (2 * d + 2), ∃ k : Fin (d + 1), V k j ≠ 0) :
    ∃ t : ℝ, ∀ j : Fin (2 * d + 2),
      (∑ k : Fin (d + 1), t ^ k.1 * V k j) ≠ 0 := by
  let p : Fin (2 * d + 2) → Polynomial ℝ := fun j =>
    ∑ k : Fin (d + 1), Polynomial.C (V k j) * Polynomial.X ^ k.1
  have hp_ne : ∀ j : Fin (2 * d + 2), p j ≠ 0 := by
    intro j hp0
    obtain ⟨k₀, hk₀⟩ := hcol_ne j
    have hcoeff : (p j).coeff k₀.1 = V k₀ j := by
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k _ hk
        have hne : k₀.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ k₀) h
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact hk₀ hcoeff.symm
  let P : Polynomial ℝ := ∏ j : Fin (2 * d + 2), p j
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hp_ne j
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
  refine ⟨t, fun j hzero => ht ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simpa [mul_comm] using hzero

private lemma affineIndependent_of_homog_det_ne_zero {d : ℕ}
    {p : Fin (d + 1) → (Fin d → ℝ)}
    (h : (Matrix.of fun i : Fin (d + 1) => Matrix.vecCons (1 : ℝ) (p i)).det ≠ 0) :
    AffineIndependent ℝ p := by
  have hli : LinearIndependent ℝ
      (fun i : Fin (d + 1) => Matrix.vecCons (1 : ℝ) (p i)) :=
    Matrix.linearIndependent_rows_of_det_ne_zero h
  refine affineIndependent_iff.mpr fun s w hw hp => (linearIndependent_iff'.mp hli) s w ?_
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa only [Finset.sum_apply, Pi.zero_apply, Pi.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, mul_one] using hw
  · simpa only [Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_succ, Pi.zero_apply]
      using congrFun hp k

private lemma not_projToConvex_of_signed_dep {d n : ℕ}
    (x : Fin n → (Fin d → ℝ))
    (hdep : ∀ s : Fin n → Bool,
      ∃ (w : Fin n → ℝ) (i : Fin n),
        (∑ j : Fin n, w j) = 0 ∧
        (∀ k : Fin d, (∑ j : Fin n, w j * x j k) = 0) ∧
        (∀ j : Fin n, j ≠ i → 0 ≤ if s j then w j else -w j) ∧
        (if s i then w i else -w i) < 0) :
    ¬ ProjToConvex x := by
  rintro ⟨A, b, c, δ, _, hne, hconv⟩
  let lam : Fin n → ℝ := fun j => c ⬝ᵥ x j + δ
  let s : Fin n → Bool := fun j => decide (0 < lam j)
  obtain ⟨w, i, hsum_w, hsum_wx, hnonneg, hneg⟩ := hdep s
  let α : Fin n → ℝ := fun j => lam j * w j
  have hα_sign : ∀ j : Fin n, α j = |lam j| * (if s j then w j else -w j) := by
    intro j
    dsimp only [α, s]
    by_cases hpos : 0 < lam j
    · simp [hpos, abs_of_pos hpos]
    · have hlt : lam j < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hne j)
      simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte, abs_of_neg hlt]
      ring
  have hα_nonneg : ∀ j : Fin n, j ≠ i → 0 ≤ α j := by
    intro j hji
    rw [hα_sign j]
    exact mul_nonneg (abs_nonneg _) (hnonneg j hji)
  have hα_i_neg : α i < 0 := by
    rw [hα_sign i]
    exact mul_neg_of_pos_of_neg (abs_pos.mpr (hne i)) hneg
  have hsum_α : ∑ j : Fin n, α j = 0 := by
    have h1 : ∑ j : Fin n, α j =
        (∑ k : Fin d, c k * (∑ j : Fin n, w j * x j k)) + δ * (∑ j : Fin n, w j) := by
      simp only [α, lam, dotProduct, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
    rw [h1, hsum_w, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [hsum_wx k, mul_zero]
  let y : Fin n → (Fin d → ℝ) := fun j => (lam j)⁻¹ • (A.mulVec (x j) + b)
  have hsum_αy : ∑ j : Fin n, α j • y j = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hterm : ∀ j : Fin n, α j * y j k = w j * (A.mulVec (x j) k + b k) := by
      intro j
      dsimp only [α, y]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      have hlj : lam j ≠ 0 := hne j
      field_simp [hlj]
    simp_rw [hterm]
    have h2 : ∑ j : Fin n, w j * (A.mulVec (x j) k + b k) =
        (∑ m : Fin d, A k m * (∑ j : Fin n, w j * x j m)) + b k * (∑ j : Fin n, w j) := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        ring
    rw [h2, hsum_w, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [hsum_wx m, mul_zero]
  let S : Finset (Fin n) := Finset.univ.erase i
  have hsum_S : ∑ j ∈ S, α j = -α i := by
    have := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
    linarith
  have hsum_S_pos : 0 < ∑ j ∈ S, α j := by
    rw [hsum_S]
    linarith
  have hsum_Sy : ∑ j ∈ S, α j • y j = (-α i) • y i := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => α j • y j) (Finset.mem_univ i)
    rw [hsum_αy] at hsplit
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right hsplit
  have hcm : S.centerMass α y = y i := by
    rw [Finset.centerMass, hsum_S, hsum_Sy, smul_smul, inv_mul_cancel₀ (ne_of_gt (by linarith)),
      one_smul]
  have hmem : y i ∈ convexHull ℝ (y '' {j : Fin n | j ≠ i}) := by
    rw [← hcm]
    refine (convex_convexHull ℝ (y '' {j : Fin n | j ≠ i})).centerMass_mem
      (fun j hj => hα_nonneg j (Finset.ne_of_mem_erase hj)) hsum_S_pos ?_
    intro j hj
    exact subset_convexHull ℝ _ ⟨j, Finset.ne_of_mem_erase hj, rfl⟩
  exact hconv i hmem

private lemma not_mcMullenProp_of_gale {d : ℕ}
    (W : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ)
    (hspark : ∀ e : Fin (d + 1) → Fin (2 * d + 2), StrictMono e →
      (W.submatrix id e).det ≠ 0)
    (hdom : ∀ s : Fin (2 * d + 2) → Bool,
      ∃ (u : Fin (d + 1) → ℝ) (i : Fin (2 * d + 2)),
        (∀ j : Fin (2 * d + 2), j ≠ i →
          0 ≤ if s j then W.vecMul u j else -(W.vecMul u j)) ∧
        (if s i then W.vecMul u i else -(W.vecMul u i)) < 0) :
    ¬ McMullenProp d (2 * d + 2) := by
  let W₁ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun r c => W r ⟨c.1, by omega⟩
  let W₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun r c => W r ⟨c.1 + (d + 1), by omega⟩
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := W₁⁻¹ * W₂
  let V : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ :=
    fun k j => if h : j.1 < d + 1 then -M ⟨j.1, h⟩ k
               else if j.1 - (d + 1) = k.1 then 1 else 0
  have horth : V * Wᵀ = 0 := gale_dual_orth W hspark
  have hVspark : ∀ e : Fin (d + 1) → Fin (2 * d + 2), StrictMono e →
      (V.submatrix id e).det ≠ 0 := gale_dual_full_spark W hspark
  have hcol_ne : ∀ j : Fin (2 * d + 2), ∃ k : Fin (d + 1), V k j ≠ 0 := by
    intro j
    by_contra hall
    push Not at hall
    by_cases hj : j.1 < d + 1
    · let e : Fin (d + 1) → Fin (2 * d + 2) := fun c => ⟨c.1, by omega⟩
      have he : StrictMono e := fun a b hab => hab
      have hdet0 : (V.submatrix id e).det = 0 :=
        Matrix.det_eq_zero_of_column_eq_zero ⟨j.1, hj⟩ (fun k => hall k)
      exact hVspark e he hdet0
    · let e : Fin (d + 1) → Fin (2 * d + 2) := fun c => ⟨c.1 + (d + 1), by omega⟩
      have he : StrictMono e := fun a b hab => by
        show a.1 + (d + 1) < b.1 + (d + 1)
        exact Nat.add_lt_add_right hab (d + 1)
      have hdet0 : (V.submatrix id e).det = 0 := by
        refine Matrix.det_eq_zero_of_column_eq_zero ⟨j.1 - (d + 1), by omega⟩ fun k => ?_
        have hidx : e ⟨j.1 - (d + 1), by omega⟩ = j := by
          ext
          dsimp only [e]
          omega
        simpa [Matrix.submatrix_apply, hidx] using hall k
      exact hVspark e he hdet0
  obtain ⟨t, ht⟩ := exists_moment_avoiding_cols V hcol_ne
  let Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun r c =>
    if r = 0 then t ^ c.1 else if r = c then 1 else 0
  have hQ_tri : Q.BlockTriangular id := by
    intro r c hcr
    have hr0 : r ≠ 0 := by
      intro h0
      subst h0
      exact not_lt_of_ge (Fin.zero_le c) hcr
    have hrc : r ≠ c := ne_of_gt hcr
    simp [Q, hr0, hrc]
  have hQ_det : Q.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hQ_tri]
    refine Finset.prod_eq_one fun r _ => ?_
    by_cases hr0 : r = 0
    · subst hr0
      simp [Q]
    · simp [Q, hr0]
  let lam : Fin (2 * d + 2) → ℝ := fun j => ∑ k : Fin (d + 1), t ^ k.1 * V k j
  have hlam_ne : ∀ j : Fin (2 * d + 2), lam j ≠ 0 := ht
  have hQV_zero : ∀ j : Fin (2 * d + 2), (Q * V) 0 j = lam j := by
    intro j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Q]
  let x : Fin (2 * d + 2) → (Fin d → ℝ) := fun j k => (lam j)⁻¹ * (Q * V) k.succ j
  have hx_homog : ∀ (j : Fin (2 * d + 2)) (r : Fin (d + 1)),
      Matrix.vecCons (1 : ℝ) (x j) r = (lam j)⁻¹ * (Q * V) r j := by
    intro j r
    refine Fin.cases ?_ (fun k => ?_) r
    · simp [hQV_zero j, inv_mul_cancel₀ (hlam_ne j)]
    · simp [x]
  have hgenPos : GenPos x := by
    intro S hS
    let e : Fin (d + 1) ≃o S := S.orderIsoOfFin hS
    let f : Fin (d + 1) → Fin (2 * d + 2) := fun i => (e i).1
    have hf_mono : StrictMono f := fun a b hab => e.strictMono hab
    have hHdet : (Matrix.of fun i : Fin (d + 1) => Matrix.vecCons (1 : ℝ) (x (f i))).det ≠ 0 := by
      have hmat :
          (Matrix.of fun i : Fin (d + 1) => Matrix.vecCons (1 : ℝ) (x (f i))) =
            Matrix.diagonal (fun i : Fin (d + 1) => (lam (f i))⁻¹) *
              ((Q * V).submatrix id f)ᵀ := by
        ext i r
        rw [Matrix.diagonal_mul]
        simp [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, hx_homog (f i) r]
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_transpose]
      have hsub : (Q * V).submatrix id f = Q * V.submatrix id f := by
        ext r i
        simp [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [hsub, Matrix.det_mul, hQ_det, one_mul]
      refine mul_ne_zero ?_ (hVspark f hf_mono)
      exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hlam_ne (f i))
    have hi := (affineIndependent_of_homog_det_ne_zero hHdet).comp_embedding
      e.symm.toOrderEmbedding.toEmbedding
    convert hi using 1
    funext i
    exact congrArg (fun j : S => x j.1) (e.apply_symm_apply i).symm
  have hnotProj : ¬ ProjToConvex x := by
    apply not_projToConvex_of_signed_dep x
    intro s
    let s' : Fin (2 * d + 2) → Bool := fun j => xor (s j) (decide (lam j < 0))
    obtain ⟨u, i, hnonneg, hneg⟩ := hdom s'
    let w : Fin (2 * d + 2) → ℝ := fun j => lam j * W.vecMul u j
    refine ⟨w, i, ?_, ?_, ?_, ?_⟩
    · have hQVw : (Q * V).mulVec (W.vecMul u) = 0 := by
        have h1 : V.mulVec (W.vecMul u) = 0 := by
          have : W.vecMul u = Wᵀ.mulVec u := by
            ext j
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
          rw [this, Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec]
        rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
      have h0 := congrFun hQVw 0
      simpa [Matrix.mulVec, dotProduct, w, hQV_zero, mul_comm] using h0
    · intro k
      have hQVw : (Q * V).mulVec (W.vecMul u) = 0 := by
        have h1 : V.mulVec (W.vecMul u) = 0 := by
          have : W.vecMul u = Wᵀ.mulVec u := by
            ext j
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
          rw [this, Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec]
        rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
      have hk := congrFun hQVw k.succ
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
      rw [← hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [w, x]
      have hlj : lam j ≠ 0 := hlam_ne j
      field_simp [hlj]
    · intro j hji
      have hj := hnonneg j hji
      dsimp only [w, s'] at hj ⊢
      by_cases hlt : lam j < 0
      · have hpos : 0 < -lam j := neg_pos.mpr hlt
        cases hsb : s j
        · simp only [hsb, hlt, decide_true, Bool.xor_true] at hj ⊢
          have : -(lam j * W.vecMul u j) = (-lam j) * W.vecMul u j := by ring
          rw [this]
          exact mul_nonneg (le_of_lt hpos) hj
        · simp only [hsb, hlt, decide_true, Bool.xor_true, ↓reduceIte] at hj ⊢
          have : lam j * W.vecMul u j = (-lam j) * -(W.vecMul u j) := by ring
          rw [this]
          exact mul_nonneg (le_of_lt hpos) hj
      · have hpos : 0 < lam j := lt_of_le_of_ne (not_lt.mp hlt) (hlam_ne j).symm
        cases hsb : s j
        · simp only [hsb, hlt, decide_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          have : -(lam j * W.vecMul u j) = lam j * -(W.vecMul u j) := by ring
          rw [this]
          exact mul_nonneg (le_of_lt hpos) hj
        · simp only [hsb, hlt, decide_false, Bool.xor_false, ↓reduceIte] at hj ⊢
          exact mul_nonneg (le_of_lt hpos) hj
    · dsimp only [w, s'] at hneg ⊢
      by_cases hlt : lam i < 0
      · have hpos : 0 < -lam i := neg_pos.mpr hlt
        cases hsb : s i
        · simp only [hsb, hlt, decide_true, Bool.xor_true] at hneg ⊢
          have : -(lam i * W.vecMul u i) = (-lam i) * W.vecMul u i := by ring
          rw [this]
          exact mul_neg_of_pos_of_neg hpos hneg
        · simp only [hsb, hlt, decide_true, Bool.xor_true, ↓reduceIte] at hneg ⊢
          have : lam i * W.vecMul u i = (-lam i) * -(W.vecMul u i) := by ring
          rw [this]
          exact mul_neg_of_pos_of_neg hpos hneg
      · have hpos : 0 < lam i := lt_of_le_of_ne (not_lt.mp hlt) (hlam_ne i).symm
        cases hsb : s i
        · simp only [hsb, hlt, decide_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] at hneg ⊢
          have : -(lam i * W.vecMul u i) = lam i * -(W.vecMul u i) := by ring
          rw [this]
          exact mul_neg_of_pos_of_neg hpos hneg
        · simp only [hsb, hlt, decide_false, Bool.xor_false, ↓reduceIte] at hneg ⊢
          exact mul_neg_of_pos_of_neg hpos hneg
  intro hM
  exact hnotProj (hM x hgenPos)

/-- Gale-dual full-spark radius-1 tope-domination obstructions in the known dimensions
`2 ≤ d ≤ 4` (ranks 3, 4, 5). -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 4 →
    ∃ W : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ,
      (∀ e : Fin (d + 1) → Fin (2 * d + 2), StrictMono e →
        (W.submatrix id e).det ≠ 0) ∧
      (∀ s : Fin (2 * d + 2) → Bool,
        ∃ (u : Fin (d + 1) → ℝ) (i : Fin (2 * d + 2)),
          (∀ j : Fin (2 * d + 2), j ≠ i →
            0 ≤ if s j then W.vecMul u j else -(W.vecMul u j)) ∧
          (if s i then W.vecMul u i else -(W.vecMul u i)) < 0)

/-- Gale-dual full-spark radius-1 tope-domination obstructions in the open higher dimensions
`5 ≤ d` (rank `d + 1 ≥ 6`). -/
def H2 : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    ∃ W : Matrix (Fin (d + 1)) (Fin (2 * d + 2)) ℝ,
      (∀ e : Fin (d + 1) → Fin (2 * d + 2), StrictMono e →
        (W.submatrix id e).det ≠ 0) ∧
      (∀ s : Fin (2 * d + 2) → Bool,
        ∃ (u : Fin (d + 1) → ℝ) (i : Fin (2 * d + 2)),
          (∀ j : Fin (2 * d + 2), j ≠ i →
            0 ≤ if s j then W.vecMul u j else -(W.vecMul u j)) ∧
          (if s i then W.vecMul u i else -(W.vecMul u i)) < 0)

theorem main : H1 → H2 →
    OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2.H2 := by
  intro h1 h2 d hd
  by_cases hle : d ≤ 4
  · obtain ⟨W, hspark, hdom⟩ := h1 d hd hle
    exact not_mcMullenProp_of_gale W hspark hdom
  · obtain ⟨W, hspark, hdom⟩ := h2 d (by omega)
    exact not_mcMullenProp_of_gale W hspark hdom

end OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R3
