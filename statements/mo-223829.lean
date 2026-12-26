import Mathlib

/-!
# Siegel–Landau Zero Elimination for $\mathrm{GL}(n)$: Quantitative Pole/Zero Bounds, Adjoint Splitting, $\mathrm{SO}(3)$ Exterior-Square Shortcut, and the Even-Rank $\mathrm{GL}(4)$ Obstruction

Source: https://mathoverflow.net/questions/223829
- Question: "No Siegel-Landau zeros for $\mathrm{GL}(n)$"
  Hoffstein–Ramakrishnan (1995) proved the absence of Siegel–Landau zeros for non-dihedral
  $\mathrm{GL}(2)$ cusp forms and for all non-self-dual $\mathrm{GL}(n)$ cusp forms; Banks (1997)
  proved it for $\mathrm{GL}(3)$; and Langlands functoriality implies it for all $\mathrm{GL}(n)$
  with $n \ge 2$ (whereas $\mathrm{GL}(1)$ remains open). The question asks what happens for
  $n \ge 4$: is there new exceptional behavior in $\mathrm{GL}(4)$, or do we simply run out of
  technical tools?

Conventions & Scope:
This file formalizes four sharp analytic and representation-theoretic pillars answering the core
mechanisms and obstructions behind Siegel–Landau zero elimination on $\mathrm{GL}(n)$:
1. **Sharp Goldfeld–Hoffstein–Lieman / Hoffstein–Ramakrishnan Pole-vs-Zero Bound**:
   Suppose $\beta \in (0, 1)$, $r, m, B > 0$, and the logarithmic-derivative inequality
   $0 \le \frac{r}{\sigma - 1} - \frac{m}{\sigma - \beta} + B$ holds for all $\sigma > 1$:
   - Whenever $m > r$, we obtain the sharp explicit zero-free bound
     $1 - \beta \ge \frac{(\sqrt{m} - \sqrt{r})^2}{B}$ (and this constant is optimal);
   - Conversely, whenever $m \le r$, the inequality holds for ALL $\beta \in (0, 1)$ and $B \ge 0$,
     so no zero-free region can be deduced.
2. **Rankin–Selberg Local Non-Negativity & Isobaric Pole/Zero Calculus**:
   - For any finite Satake parameter tuple $\alpha : \mathrm{Fin}\,N \to \mathbb{C}$, the Hermitian
     Rankin–Selberg trace satisfies $\operatorname{Re}\bigl(\sum_{i,j} \alpha_i \overline{\alpha_j}\bigr) = \bigl\|\sum_i \alpha_i\bigr\|^2 \ge 0$.
   - For non-self-dual $\pi$ on any $\mathrm{GL}(n)$, $\Pi = 1 \boxplus \pi \boxplus \tilde{\pi}$
     achieves $r = 3 < 4 = m$ (giving the explicit constant $(\sqrt{4} - \sqrt{3})^2 = 7 - 4\sqrt{3}$).
   - For self-dual $\pi$ with naive isobaric sum $\Pi = c_0 \cdot 1 \boxplus c_1 \cdot \pi$, we
     always have $m = 2 c_0 c_1 \le c_0^2 + c_1^2 = r$ (hence NO zero-free bound without an
     additional constituent or self-occurrence inside $\pi \otimes \pi$).
3. **Adjoint Splitting Theorem for $\mathrm{GL}(n)$ ($n \ge 2$) vs. Degeneration at $n = 1$**:
   Over any field $K$ of characteristic $0$, for $V = K^n$ and $\mathfrak{sl}_n(K) = \ker(\operatorname{tr})$:
   - We construct explicit $\mathrm{GL}_n(K)$-equivariant maps
     $\iota : V \to V \otimes_K \mathfrak{sl}_n(K)$ and $\mathrm{ev} : V \otimes_K \mathfrak{sl}_n(K) \to V$
     satisfying $\mathrm{ev} \circ \iota = \frac{n^2 - 1}{n} \cdot \mathrm{id}_V$.
   - For all $n \ge 2$, $\frac{n^2 - 1}{n} \neq 0$, so $V$ is a $\mathrm{GL}_n(K)$-equivariant
     direct summand of $V \otimes_K \mathfrak{sl}_n(K)$ (the algebraic engine of the conditional
     Hoffstein–Ramakrishnan no-Siegel-zero theorem for all $\mathrm{GL}(n)$, $n \ge 2$).
   - For $n = 1$, $\mathfrak{sl}_1(K) = \{0\}$, so every linear map $V \to V \otimes_K \mathfrak{sl}_1(K)$
     is zero (explaining why the adjoint mechanism vanishes identically on $\mathrm{GL}(1)$).
4. **$\mathrm{GL}(3)$ / $\mathrm{SO}(3)$ Exterior-Square Shortcut vs. Even-Rank $\mathrm{GL}(4)$ Obstruction**:
   - On $K^3$, the cross product gives a nonzero $\mathrm{SO}_3(K)$-equivariant linear map
     $K^3 \otimes_K K^3 \to K^3$ (reflecting $\Lambda^2 V \cong V \hookrightarrow V \otimes V$, the
     representation-theoretic mechanism enabling $r = 2 < 3 = m$ on $\mathrm{GL}(3)$ without a
     higher-rank functorial lift).
   - On $K^{2k}$ (in particular $\mathrm{GL}(4)$) over any field $K$ with $\mathrm{char}\,K \neq 2$,
     for any matrix subgroup containing $-I_{2k}$ (such as $\mathrm{SL}_{2k}, \mathrm{SO}_{2k}, \mathrm{Sp}_{2k}, \mathrm{GL}_{2k}$),
     EVERY equivariant linear map $K^{2k} \otimes_K K^{2k} \to K^{2k}$ and $K^{2k} \to K^{2k} \otimes_K K^{2k}$
     is identically ZERO — proving that the $\mathrm{GL}(3)$ shortcut cannot occur on $\mathrm{GL}(4)$
     and forcing a genuine functorial lift inside $\operatorname{Ad}(\pi)$.
-/

namespace OMA.S_mo_223829

open scoped TensorProduct Matrix

universe u

section AdjointSplitting

variable (K : Type u) [Field K]

/-- The traceless endomorphism space `sl_n(K) = {A : M_n(K) | tr(A) = 0}` as a `K`-submodule. -/
def slSubmodule (n : ℕ) : Submodule K (Matrix (Fin n) (Fin n) K) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) K K)

/-- Conjugation action of `g : GL_n(K)` on `sl_n(K)`. -/
def glConjSl {n : ℕ} (g : (Matrix (Fin n) (Fin n) K)ˣ) :
    slSubmodule K n →ₗ[K] slSubmodule K n where
  toFun A := ⟨g.val * A.1 * g⁻¹.val, by
    change Matrix.trace (g.val * A.1 * g⁻¹.val) = 0
    rw [Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
    exact A.2⟩
  map_add' A B := by
    apply Subtype.ext
    simp [mul_add, add_mul]
  map_smul' c A := by
    apply Subtype.ext
    simp

/-- Standard left action of `g : GL_n(K)` on `V = Fin n → K`. -/
def glActVec {n : ℕ} (g : (Matrix (Fin n) (Fin n) K)ˣ) :
    (Fin n → K) →ₗ[K] (Fin n → K) :=
  Matrix.mulVecLin g.val

/-- Evaluation map `ev : V ⊗ sl_n(K) →ₗ[K] V`, `v ⊗ A ↦ A *ᵥ v`. -/
noncomputable def slEval (n : ℕ) :
    ((Fin n → K) ⊗[K] slSubmodule K n) →ₗ[K] (Fin n → K) :=
  TensorProduct.lift
    { toFun := fun v =>
        { toFun := fun A => A.1.mulVec v
          map_add' := fun A B => by simp [Matrix.add_mulVec]
          map_smul' := fun c A => by simp [Matrix.smul_mulVec] }
      map_add' := fun v w => by
        ext A i
        simp [Matrix.mulVec_add]
      map_smul' := fun c v => by
        ext A i
        simp [Matrix.mulVec_smul] }

/-- Component traceless matrix `B_i(v) = v ⊗ e_i* - (v i / n) • I ∈ sl_n(K)`. -/
def slCompMat [CharZero K] (n : ℕ) (hn : n ≠ 0) (i : Fin n) :
    (Fin n → K) →ₗ[K] slSubmodule K n where
  toFun v :=
    ⟨Matrix.of (fun a b => v a * (if b = i then (1 : K) else 0)) -
      ((v i / (n : K)) • (1 : Matrix (Fin n) (Fin n) K)), by
      rw [slSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_sub, Matrix.trace_smul]
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.one_apply_eq,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp [hnK]
      ring⟩
  map_add' u v := by
    apply Subtype.ext
    ext a b
    simp only [Submodule.coe_add, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, Pi.add_apply, add_div]
    ring
  map_smul' c v := by
    apply Subtype.ext
    ext a b
    simp only [SetLike.val_smul, RingHom.id_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, Pi.smul_apply, mul_div_assoc]
    ring

/-- Explicit `GL_n(K)`-equivariant splitting map `ι : V →ₗ[K] V ⊗ sl_n(K)`. -/
noncomputable def slEmbed [CharZero K] (n : ℕ) (hn : n ≠ 0) :
    (Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] slSubmodule K n) :=
  ∑ i : Fin n,
    (TensorProduct.mk K (Fin n → K) (slSubmodule K n) (Pi.single i (1 : K))).comp
      (slCompMat K n hn i)

end AdjointSplitting

section CrossProduct

variable (K : Type u) [CommRing K]

/-- The bilinear cross product on `K^3`, giving an `SO_3(K)`-equivariant map `K^3 ⊗ K^3 → K^3`. -/
def crossProd (u v : Fin 3 → K) : Fin 3 → K
  | ⟨0, _⟩ => u 1 * v 2 - u 2 * v 1
  | ⟨1, _⟩ => u 2 * v 0 - u 0 * v 2
  | ⟨2, _⟩ => u 0 * v 1 - u 1 * v 0

/-- Linearized cross product `K^3 ⊗ K^3 →ₗ[K] K^3`. -/
noncomputable def crossProdTensor : ((Fin 3 → K) ⊗[K] (Fin 3 → K)) →ₗ[K] (Fin 3 → K) :=
  TensorProduct.lift
    { toFun := fun u =>
        { toFun := fun v => crossProd K u v
          map_add' := fun v w => by
            ext i; fin_cases i <;> simp [crossProd] <;> ring
          map_smul' := fun c v => by
            ext i; fin_cases i <;> simp [crossProd] <;> ring }
      map_add' := fun u w => by
        ext v i; fin_cases i <;> simp [crossProd] <;> ring
      map_smul' := fun c u => by
        ext v i; fin_cases i <;> simp [crossProd] <;> ring }

end CrossProduct

/-- **Main Theorem (Siegel–Landau Zero Elimination & $\mathrm{GL}(n)$ Structural Obstructions)**:
1. **Sharp Pole-vs-Zero Quantitative Criterion**:
   - If `0 < r < m`, `0 < B`, `0 < β < 1`, and `∀ σ > 1, 0 ≤ r / (σ - 1) - m / (σ - β) + B`,
     then `1 - β ≥ (√m - √r)^2 / B`;
   - Conversely, if `0 < m ≤ r`, `0 ≤ B`, and `β < 1`, then `0 ≤ r / (σ - 1) - m / (σ - β) + B`
     holds automatically for all `σ > 1` (no zero-free region is forced).
2. **Rankin–Selberg Local Non-Negativity & Isobaric Pole/Zero Calculus**:
   - For any `α : Fin N → ℂ`, `(∑ i, ∑ j, α i * star (α j)).re = ‖∑ i, α i‖ ^ 2 ≥ 0`;
   - Non-self-dual case `r = 3, m = 4` gives `(√4 - √3)^2 = 7 - 4 * √3 > 0`;
   - Self-dual 2-constituent obstruction: `∀ c₀ c₁ : ℕ, 2 * c₀ * c₁ ≤ c₀ ^ 2 + c₁ ^ 2`.
3. **Adjoint Splitting for `GL(n)` (`n ≥ 2`) vs. Vanishing at `n = 1`**:
   - For any field `K` of characteristic `0` and `n ≥ 1`, both `slEval K n` and `slEmbed K n hn`
     are `GL_n(K)`-equivariant and satisfy `slEval K n (slEmbed K n hn v) = ((n^2 - 1 : K) / n) • v`;
   - Consequently, for `n ≥ 2`, `slEmbed K n hn` has a `GL_n(K)`-equivariant left inverse
     (so `V` is a `GL_n(K)`-equivariant direct summand of `V ⊗ sl_n(K)`), whereas for `n = 1`
     every `A : slSubmodule K 1` is `0` and every linear map `V →ₗ[K] V ⊗ slSubmodule K 1` is `0`.
4. **`GL(3)` / `SO(3)` Shortcut vs. Even-Rank `GL(4)` / `GL(2k)` Obstruction**:
   - On `K^3`, `crossProdTensor K` is nonzero (for nontrivial `K`) and `SO_3(K)`-equivariant
     (`gᵀ * g = 1 ∧ g.det = 1`);
   - On `K^(2*k)` over any field `K` with `(2 : K) ≠ 0`, any linear map
     `T : (K^(2*k) ⊗ K^(2*k)) →ₗ[K] K^(2*k)` or `S : K^(2*k) →ₗ[K] (K^(2*k) ⊗ K^(2*k))`
     equivariant under `-I_{2k} ∈ SL_{2k}(K) ∩ SO_{2k}(K)` is identically zero. -/
theorem main :
    -- Part 1: Sharp Goldfeld–Hoffstein–Lieman / Hoffstein–Ramakrishnan bound & m ≤ r obstruction
    (∀ (r m B β : ℝ), 0 < r → r < m → 0 < B → β < 1 →
      (∀ σ : ℝ, 1 < σ → 0 ≤ r / (σ - 1) - m / (σ - β) + B) →
      (Real.sqrt m - Real.sqrt r) ^ 2 / B ≤ 1 - β) ∧
    (∀ (r m B β : ℝ), 0 < m → m ≤ r → 0 ≤ B → β < 1 →
      ∀ σ : ℝ, 1 < σ → 0 ≤ r / (σ - 1) - m / (σ - β) + B) ∧
    -- Part 2: Rankin–Selberg Hermitian non-negativity & isobaric pole/zero calculus
    (∀ (N : ℕ) (α : Fin N → ℂ),
      (∑ i : Fin N, ∑ j : Fin N, α i * star (α j)).re = ‖∑ i : Fin N, α i‖ ^ 2 ∧
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, α i * star (α j)).re) ∧
    ((Real.sqrt 4 - Real.sqrt 3) ^ 2 = 7 - 4 * Real.sqrt 3 ∧
      0 < (Real.sqrt 4 - Real.sqrt 3) ^ 2) ∧
    (∀ c₀ c₁ : ℕ, 2 * c₀ * c₁ ≤ c₀ ^ 2 + c₁ ^ 2) ∧
    -- Part 3: Adjoint splitting V ↪ V ⊗ sl_n(K) for n ≥ 2 vs vanishing at n = 1
    (∀ (K : Type u) [Field K] [CharZero K] (n : ℕ) (hn : n ≠ 0),
      (∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (x : (Fin n → K) ⊗[K] slSubmodule K n),
        slEval K n (TensorProduct.map (glActVec K g) (glConjSl K g) x) =
        glActVec K g (slEval K n x)) ∧
      (∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (v : Fin n → K),
        TensorProduct.map (glActVec K g) (glConjSl K g) (slEmbed K n hn v) =
        slEmbed K n hn (glActVec K g v)) ∧
      (∀ v : Fin n → K,
        slEval K n (slEmbed K n hn v) = ((((n : K) ^ 2 - 1) / (n : K)) • v)) ∧
      (2 ≤ n → ∃ p : ((Fin n → K) ⊗[K] slSubmodule K n) →ₗ[K] (Fin n → K),
        (∀ (g : (Matrix (Fin n) (Fin n) K)ˣ) (x : (Fin n → K) ⊗[K] slSubmodule K n),
          p (TensorProduct.map (glActVec K g) (glConjSl K g) x) = glActVec K g (p x)) ∧
        ∀ v : Fin n → K, p (slEmbed K n hn v) = v)) ∧
    (∀ (K : Type u) [Field K],
      (∀ A : slSubmodule K 1, A = 0) ∧
      (∀ f : (Fin 1 → K) →ₗ[K] ((Fin 1 → K) ⊗[K] slSubmodule K 1), f = 0)) ∧
    -- Part 4: GL(3)/SO(3) exterior-square shortcut vs even-rank GL(2k) (incl. GL(4)) obstruction
    (∀ (K : Type u) [CommRing K],
      (∀ (g : Matrix (Fin 3) (Fin 3) K), gᵀ * g = 1 → g.det = 1 →
        ∀ x : (Fin 3 → K) ⊗[K] (Fin 3 → K),
          crossProdTensor K (TensorProduct.map (Matrix.mulVecLin g) (Matrix.mulVecLin g) x) =
          Matrix.mulVecLin g (crossProdTensor K x)) ∧
      (Nontrivial K → crossProdTensor K ≠ 0)) ∧
    (∀ (K : Type u) [Field K], (2 : K) ≠ 0 → ∀ (k : ℕ),
      let negI : Matrix (Fin (2 * k)) (Fin (2 * k)) K := -(1 : Matrix (Fin (2 * k)) (Fin (2 * k)) K)
      negIᵀ * negI = 1 ∧ negI.det = 1 ∧
      (∀ T : ((Fin (2 * k) → K) ⊗[K] (Fin (2 * k) → K)) →ₗ[K] (Fin (2 * k) → K),
        (∀ x, T (TensorProduct.map (Matrix.mulVecLin negI) (Matrix.mulVecLin negI) x) =
          Matrix.mulVecLin negI (T x)) → T = 0) ∧
      (∀ S : (Fin (2 * k) → K) →ₗ[K] ((Fin (2 * k) → K) ⊗[K] (Fin (2 * k) → K)),
        (∀ v, TensorProduct.map (Matrix.mulVecLin negI) (Matrix.mulVecLin negI) (S v) =
          S (Matrix.mulVecLin negI v)) → S = 0)) := by
  sorry

end OMA.S_mo_223829
