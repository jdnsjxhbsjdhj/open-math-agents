import OMAReductions.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1
import Mathlib.Topology.Order.IntermediateValue

-- Credit: @bigdegenenergy

/-!
Sub-reduction `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R2.H1.R1.H2.R1` of the Bombieri-De Giorgi-Giusti
(1969) entire minimal graph pillar `DeGiorgi.DeGiorgi_ge_nine.R1.H1.R2.H1.R1.H2`.

In `main` and its helper lemmas, we prove unconditionally in Lean 4:
1. Householder reflection isometries in `R^n` (`exists_linearIsometryEquiv_map`) and block
   `O(4) x O(4)` isometries on `R^8`.
2. Linear isometry, negation, and additive-constant invariance of the minimal graph operator
   `M[u] = (1 + |grad u|^2) * Delta u - D^2 u(grad u, grad u)`.
3. Full comparison principle for the minimal graph operator on arbitrary bounded open sets
   `U subset R^8` for functions in `C^0(closure U) cap C^2(U)` via exponential perturbation
   `u + eps * exp(alpha * x_0)` on the compact interior superlevel set.
4. Uniqueness, `O(4) x O(4)`-invariance, swap-antisymmetry, vanishing on the Simons cone
   `{|y| = |z|}`, and `R^2`-Lipschitz dependence on the boundary parameter `lam` for finite-ball
   minimal graph solutions with boundary data `lam * (|y|^2 - |z|^2)`.
5. Exact verification of the polynomial BDG subsolution `W_0(y, z) = |y|^4 - |z|^4`
   (`M[W_0] = 24 (s - t) (1 + 8 (s + t) (s - t)^2) > 0` on `{|y| > |z|}`), yielding
   `1 <= u_{R, R^2}(e_0)` by comparison on `B_R cap {|y| > |z|}` and hence existence of a
   normalizing parameter `lam_k in [0, (k + 2)^2]` with `u_k(e_0) = 1` by IVT.
6. Inheritance of `O(4) x O(4)`-invariance, swap-antisymmetry, `F(0) = 0`, `F(e_0) = 1`, and
   unboundedness above in the entire-space limit.

The four open hypotheses isolate the classical PDE theorems:
- `H1`: Finite-ball minimal graph Dirichlet existence on `B(0, R) subset R^8` with smooth
  quadratic boundary data `lam * (|y|^2 - |z|^2)` (Jenkins-Serrin 1968).
- `H2`: Uniform local `L^infty` bound on every ball `B(0, r)` for the normalized BDG finite-ball
  solutions `u_k` on `B(0, k + 2)` with `u_k(e_0) = 1` (Bombieri-De Giorgi-Giusti 1969).
- `H3`: Interior elliptic compactness on expanding balls `B(0, k + 2)` for locally uniformly
  bounded `C^2` minimal graphs (Bombieri-De Giorgi-Miranda 1969 + Schauder).
- `H4`: Liouville theorem for bounded entire `C^2` minimal graphs on `R^8`
  (Bombieri-De Giorgi-Miranda 1969 + Moser 1961).
-/

namespace OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1_H2_R1

open EuclideanGeometry InnerProductSpace Set Filter Metric
open scoped Laplacian Topology

/-- Pillar 1 (Jenkins-Serrin 1968 Dirichlet existence on balls):
For every radius `R > 0` and parameter `lam : R`, there exists a `C^0(closedBall 0 R) cap C^2(ball 0 R)`
solution of the minimal graph equation on `B(0, R) subset R^8` equal to `lam * (|y|^2 - |z|^2)`
on the sphere `|x| = R`. -/
def H1 : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ (lam : ℝ),
    ∃ u : ℝ^8 → ℝ,
      ContinuousOn u (Metric.closedBall 0 R) ∧
      ContDiffOn ℝ 2 u (Metric.ball 0 R) ∧
      (∀ x : ℝ^8, ‖x‖ < R →
        let g : ℝ^8 :=
          ∑ i : Fin 8, fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
        (1 + ‖g‖ ^ 2) * (Δ u) x - iteratedFDeriv ℝ 2 u x ![g, g] = 0) ∧
      (∀ x : ℝ^8, ‖x‖ = R →
        u x = lam * ((∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) -
          (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2)))

/-- Pillar 2 (Bombieri-De Giorgi-Giusti 1969 uniform local `L^infty` bound):
For the sequence of normalized minimal graph solutions `u_k` on `B(0, k + 2)` with boundary data
`lam_k * (|y|^2 - |z|^2)` and normalization `u_k(e_0) = 1`, `|u_k|` is uniformly bounded on every
fixed ball `B(0, r)`. -/
def H2 : Prop :=
  ∀ (u : ℕ → ℝ^8 → ℝ) (lam : ℕ → ℝ),
    (∀ k : ℕ, ContinuousOn (u k) (Metric.closedBall 0 ((k : ℝ) + 2))) →
    (∀ k : ℕ, ContDiffOn ℝ 2 (u k) (Metric.ball 0 ((k : ℝ) + 2))) →
    (∀ k : ℕ, ∀ x : ℝ^8, ‖x‖ < (k : ℝ) + 2 →
      let g : ℝ^8 :=
        ∑ i : Fin 8, fderiv ℝ (u k) x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
      (1 + ‖g‖ ^ 2) * (Δ (u k)) x - iteratedFDeriv ℝ 2 (u k) x ![g, g] = 0) →
    (∀ k : ℕ, ∀ x : ℝ^8, ‖x‖ = (k : ℝ) + 2 →
      u k x = lam k * ((∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2) -
        (∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2))) →
    (∀ k : ℕ, u k (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = 1) →
    ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ k : ℕ, ∀ x : ℝ^8,
      ‖x‖ < r → ‖x‖ < (k : ℝ) + 2 → |u k x| ≤ C

/-- Pillar 3 (Bombieri-De Giorgi-Miranda 1969 + Schauder interior compactness):
Any locally uniformly bounded sequence of `C^2` minimal graphs on expanding balls `B(0, k + 2)`
admits a subsequence converging pointwise to an entire `C^2` minimal graph `F : R^8 -> R`. -/
def H3 : Prop :=
  ∀ u : ℕ → ℝ^8 → ℝ,
    (∀ k : ℕ, ContDiffOn ℝ 2 (u k) (Metric.ball 0 ((k : ℝ) + 2))) →
    (∀ k : ℕ, ∀ x : ℝ^8, ‖x‖ < (k : ℝ) + 2 →
      let g : ℝ^8 :=
        ∑ i : Fin 8, fderiv ℝ (u k) x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
      (1 + ‖g‖ ^ 2) * (Δ (u k)) x - iteratedFDeriv ℝ 2 (u k) x ![g, g] = 0) →
    (∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ k : ℕ, ∀ x : ℝ^8,
      ‖x‖ < r → ‖x‖ < (k : ℝ) + 2 → |u k x| ≤ C) →
    ∃ (F : ℝ^8 → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      ContDiff ℝ 2 F ∧
      (∀ x : ℝ^8,
        let g : ℝ^8 :=
          ∑ i : Fin 8, fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
        (1 + ‖g‖ ^ 2) * (Δ F) x - iteratedFDeriv ℝ 2 F x ![g, g] = 0) ∧
      (∀ x : ℝ^8, Tendsto (fun k => u (φ k) x) atTop (𝓝 (F x)))

/-- Pillar 4 (Liouville theorem for bounded entire minimal graphs, BDM 1969 + Moser 1961):
Every bounded entire `C^2` minimal graph `F : R^8 -> R` is constant. -/
def H4 : Prop :=
  ∀ F : ℝ^8 → ℝ,
    ContDiff ℝ 2 F →
    (∀ x : ℝ^8,
      let g : ℝ^8 :=
        ∑ i : Fin 8, fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)
      (1 + ‖g‖ ^ 2) * (Δ F) x - iteratedFDeriv ℝ 2 F x ![g, g] = 0) →
    (∃ C : ℝ, ∀ x : ℝ^8, |F x| ≤ C) →
    ∀ x y : ℝ^8, F x = F y

section

private def normSqY (x : ℝ^8) : ℝ :=
  ∑ i : Fin 4, (x ⟨i.1, by omega⟩) ^ 2

private def normSqZ (x : ℝ^8) : ℝ :=
  ∑ i : Fin 4, (x ⟨i.1 + 4, by omega⟩) ^ 2

private def swapIdx8 (i : Fin 8) : Fin 8 :=
  ⟨(i.1 + 4) % 8, Nat.mod_lt _ (by omega)⟩

private def swap8 (x : ℝ^8) : ℝ^8 :=
  WithLp.toLp 2 (fun i : Fin 8 => x (swapIdx8 i))

private noncomputable def grad8 (f : ℝ^8 → ℝ) (x : ℝ^8) : ℝ^8 :=
  ∑ i : Fin 8, fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) • EuclideanSpace.single i (1 : ℝ)

private noncomputable def minGraphOp (f : ℝ^8 → ℝ) (x : ℝ^8) : ℝ :=
  (1 + ‖grad8 f x‖ ^ 2) * (Δ f) x - iteratedFDeriv ℝ 2 f x ![grad8 f x, grad8 f x]

private lemma normSq_eq_normSqY_add_normSqZ (x : ℝ^8) :
    ‖x‖ ^ 2 = normSqY x + normSqZ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, normSqY, normSqZ, Fin.sum_univ_eight, Fin.sum_univ_four]
  change x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 =
    (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + (x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2)
  ring

private lemma normSqY_nonneg (x : ℝ^8) : 0 ≤ normSqY x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normSqZ_nonneg (x : ℝ^8) : 0 ≤ normSqZ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normSqY_swap8 (x : ℝ^8) : normSqY (swap8 x) = normSqZ x := by
  simp only [normSqY, normSqZ, swap8, swapIdx8, Fin.sum_univ_four]
  rfl

private lemma normSqZ_swap8 (x : ℝ^8) : normSqZ (swap8 x) = normSqY x := by
  simp only [normSqY, normSqZ, swap8, swapIdx8, Fin.sum_univ_four]
  rfl

private lemma inner_grad8 (f : ℝ^8 → ℝ) (x v : ℝ^8) :
    inner ℝ (grad8 f x) v = fderiv ℝ f x v := by
  have hv : v = ∑ i : Fin 8, (v i) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [grad8, sum_inner, real_inner_smul_left, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : inner ℝ (EuclideanSpace.single i (1 : ℝ)) v = v i := by
    simp [EuclideanSpace.inner_single_left]
  rw [hs, mul_comm]

private lemma grad8_eq_of_fderiv_eq {f g : ℝ^8 → ℝ} {x : ℝ^8}
    (h : fderiv ℝ f x = fderiv ℝ g x) : grad8 f x = grad8 g x := by
  simp only [grad8, h]

private lemma grad8_add {f g : ℝ^8 → ℝ} {x : ℝ^8}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    grad8 (f + g) x = grad8 f x + grad8 g x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_add_left, inner_grad8, inner_grad8, inner_grad8, fderiv_add hf hg]
  rfl

private lemma grad8_neg (f : ℝ^8 → ℝ) (x : ℝ^8) :
    grad8 (-f) x = -(grad8 f x) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_neg_left, inner_grad8, inner_grad8, fderiv_neg]
  rfl

private lemma grad8_add_const (f : ℝ^8 → ℝ) (c : ℝ) (x : ℝ^8) :
    grad8 (fun y => f y + c) x = grad8 f x := by
  apply grad8_eq_of_fderiv_eq
  exact fderiv_add_const c

/-- Householder reflection linear isometry equivalence mapping `a` to `b` when `‖a‖ = ‖b‖`. -/
private noncomputable def householderEquiv {n : ℕ} (a b : ℝ^n) (h : ‖a‖ = ‖b‖) :
    ℝ^n ≃ₗᵢ[ℝ] ℝ^n := by
  classical
  by_cases hab : a = b
  · exact LinearIsometryEquiv.refl ℝ (ℝ^n)
  · let w : ℝ^n := a - b
    have hw : w ≠ 0 := sub_ne_zero.mpr hab
    have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let Tfun : ℝ^n → ℝ^n := fun v => v - (2 * inner ℝ v w / ‖w‖ ^ 2) • w
    have hadd : ∀ u v : ℝ^n, Tfun (u + v) = Tfun u + Tfun v := fun u v => by
      dsimp [Tfun]
      rw [inner_add_left]
      have h1 : 2 * (inner ℝ u w + inner ℝ v w) / ‖w‖ ^ 2 =
          2 * inner ℝ u w / ‖w‖ ^ 2 + 2 * inner ℝ v w / ‖w‖ ^ 2 := by ring
      rw [h1, add_smul]
      abel
    have hsmul : ∀ (c : ℝ) (v : ℝ^n), Tfun (c • v) = c • Tfun v := fun c v => by
      dsimp [Tfun]
      rw [real_inner_smul_left]
      have h1 : 2 * (c * inner ℝ v w) / ‖w‖ ^ 2 = c * (2 * inner ℝ v w / ‖w‖ ^ 2) := by ring
      rw [h1, mul_smul]
      exact (smul_sub c v ((2 * inner ℝ v w / ‖w‖ ^ 2) • w)).symm
    have hinv : ∀ v : ℝ^n, Tfun (Tfun v) = v := fun v => by
      dsimp [Tfun]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h1 : 2 * (inner ℝ v w - 2 * inner ℝ v w / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
          -(2 * inner ℝ v w / ‖w‖ ^ 2) := by
        field_simp [hwn]
        ring
      rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hnorm : ∀ v : ℝ^n, ‖Tfun v‖ = ‖v‖ := fun v => by
      have hsq : ‖Tfun v‖ ^ 2 = ‖v‖ ^ 2 := by
        dsimp [Tfun]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        field_simp [hwn]
        ring
      nlinarith [norm_nonneg (Tfun v), norm_nonneg v]
    exact
      { toFun := Tfun
        map_add' := hadd
        map_smul' := hsmul
        invFun := Tfun
        left_inv := hinv
        right_inv := hinv
        norm_map' := hnorm }

private lemma householderEquiv_apply {n : ℕ} (a b : ℝ^n) (h : ‖a‖ = ‖b‖) :
    householderEquiv a b h a = b := by
  classical
  unfold householderEquiv
  split_ifs with hab
  · simp [hab]
  · change a - (2 * inner ℝ a (a - b) / ‖a - b‖ ^ 2) • (a - b) = b
    have hw : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hwn : ‖a - b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hnum : 2 * inner ℝ a (a - b) = ‖a - b‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, h]
      ring
    rw [hnum, div_self hwn, one_smul, sub_sub_cancel]

/-- Block `O(4) x O(4)` linear isometry mapping `x` to `y` whenever `|x_Y|^2 = |y_Y|^2` and
`|x_Z|^2 = |y_Z|^2`. -/
private lemma exists_block_isometry (x y : ℝ^8)
    (hY : normSqY x = normSqY y) (hZ : normSqZ x = normSqZ y) :
    ∃ T : ℝ^8 ≃ₗᵢ[ℝ] ℝ^8,
      T x = y ∧
      (∀ z : ℝ^8, normSqY (T z) = normSqY z) ∧
      (∀ z : ℝ^8, normSqZ (T z) = normSqZ z) := by
  let xY : ℝ^4 := WithLp.toLp 2 (fun i : Fin 4 => x ⟨i.1, by omega⟩)
  let yY : ℝ^4 := WithLp.toLp 2 (fun i : Fin 4 => y ⟨i.1, by omega⟩)
  let xZ : ℝ^4 := WithLp.toLp 2 (fun i : Fin 4 => x ⟨i.1 + 4, by omega⟩)
  let yZ : ℝ^4 := WithLp.toLp 2 (fun i : Fin 4 => y ⟨i.1 + 4, by omega⟩)
  have hYnorm : ‖xY‖ = ‖yY‖ := by
    have hsq : ‖xY‖ ^ 2 = ‖yY‖ ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, xY, yY, normSqY] using hY
    nlinarith [norm_nonneg xY, norm_nonneg yY]
  have hZnorm : ‖xZ‖ = ‖yZ‖ := by
    have hsq : ‖xZ‖ ^ 2 = ‖yZ‖ ^ 2 := by
      simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, xZ, yZ, normSqZ] using hZ
    nlinarith [norm_nonneg xZ, norm_nonneg yZ]
  let TY : ℝ^4 ≃ₗᵢ[ℝ] ℝ^4 := householderEquiv xY yY hYnorm
  let TZ : ℝ^4 ≃ₗᵢ[ℝ] ℝ^4 := householderEquiv xZ yZ hZnorm
  let splitY : ℝ^8 → ℝ^4 := fun z => WithLp.toLp 2 (fun i : Fin 4 => z ⟨i.1, by omega⟩)
  let splitZ : ℝ^8 → ℝ^4 := fun z => WithLp.toLp 2 (fun i : Fin 4 => z ⟨i.1 + 4, by omega⟩)
  let join : ℝ^4 → ℝ^4 → ℝ^8 := fun u v =>
    WithLp.toLp 2 (fun i : Fin 8 => if hi : i.1 < 4 then u ⟨i.1, hi⟩ else v ⟨i.1 - 4, by omega⟩)
  have hjoinY : ∀ u v : ℝ^4, normSqY (join u v) = ‖u‖ ^ 2 := fun u v => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [normSqY, join, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
    rfl
  have hjoinZ : ∀ u v : ℝ^4, normSqZ (join u v) = ‖v‖ ^ 2 := fun u v => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [normSqZ, join, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
    rfl
  have hsplitY_sq : ∀ z : ℝ^8, ‖splitY z‖ ^ 2 = normSqY z := fun z => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [normSqY, splitY, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
  have hsplitZ_sq : ∀ z : ℝ^8, ‖splitZ z‖ ^ 2 = normSqZ z := fun z => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [normSqZ, splitZ, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
  let Tfun : ℝ^8 → ℝ^8 := fun z => join (TY (splitY z)) (TZ (splitZ z))
  let Tinv : ℝ^8 → ℝ^8 := fun z => join (TY.symm (splitY z)) (TZ.symm (splitZ z))
  have hsplitY_add : ∀ a b : ℝ^8, splitY (a + b) = splitY a + splitY b := fun a b => by
    ext i; rfl
  have hsplitZ_add : ∀ a b : ℝ^8, splitZ (a + b) = splitZ a + splitZ b := fun a b => by
    ext i; rfl
  have hsplitY_smul : ∀ (c : ℝ) (a : ℝ^8), splitY (c • a) = c • splitY a := fun c a => by
    ext i; rfl
  have hsplitZ_smul : ∀ (c : ℝ) (a : ℝ^8), splitZ (c • a) = c • splitZ a := fun c a => by
    ext i; rfl
  have hsplitY_join : ∀ u v : ℝ^4, splitY (join u v) = u := fun u v => by
    ext i; fin_cases i <;> rfl
  have hsplitZ_join : ∀ u v : ℝ^4, splitZ (join u v) = v := fun u v => by
    ext i; fin_cases i <;> rfl
  have hjoin_split : ∀ z : ℝ^8, join (splitY z) (splitZ z) = z := fun z => by
    ext i; fin_cases i <;> rfl
  let hT : ℝ^8 ≃ₗᵢ[ℝ] ℝ^8 :=
    { toFun := Tfun
      invFun := Tinv
      map_add' := fun a b => by
        ext i
        dsimp [Tfun, join]
        rw [hsplitY_add, hsplitZ_add, map_add, map_add]
        split_ifs <;> rfl
      map_smul' := fun c a => by
        ext i
        dsimp [Tfun, join]
        rw [hsplitY_smul, hsplitZ_smul, map_smul, map_smul]
        split_ifs <;> rfl
      left_inv := fun z => by
        dsimp [Tfun, Tinv]
        rw [hsplitY_join, hsplitZ_join, TY.symm_apply_apply, TZ.symm_apply_apply, hjoin_split]
      right_inv := fun z => by
        dsimp [Tfun, Tinv]
        rw [hsplitY_join, hsplitZ_join, TY.apply_symm_apply, TZ.apply_symm_apply, hjoin_split]
      norm_map' := fun z => by
        change ‖Tfun z‖ = ‖z‖
        have hsq : ‖Tfun z‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [normSq_eq_normSqY_add_normSqZ, normSq_eq_normSqY_add_normSqZ]
          dsimp [Tfun]
          rw [hjoinY, hjoinZ, TY.norm_map, TZ.norm_map, hsplitY_sq, hsplitZ_sq]
        nlinarith [norm_nonneg (Tfun z), norm_nonneg z] }
  refine ⟨hT, ?_, ?_, ?_⟩
  · change join (TY xY) (TZ xZ) = y
    rw [householderEquiv_apply, householderEquiv_apply]
    exact hjoin_split y
  · intro z
    change normSqY (join (TY (splitY z)) (TZ (splitZ z))) = normSqY z
    rw [hjoinY, TY.norm_map, hsplitY_sq]
  · intro z
    change normSqZ (join (TY (splitY z)) (TZ (splitZ z))) = normSqZ z
    rw [hjoinZ, TZ.norm_map, hsplitZ_sq]

private noncomputable def swap8Equiv : ℝ^8 ≃ₗᵢ[ℝ] ℝ^8 :=
  { toFun := swap8
    invFun := swap8
    map_add' := fun a b => by ext i; rfl
    map_smul' := fun c a => by ext i; rfl
    left_inv := fun x => by ext i; fin_cases i <;> rfl
    right_inv := fun x => by ext i; fin_cases i <;> rfl
    norm_map' := fun x => by
      change ‖swap8 x‖ = ‖x‖
      have hsq : ‖swap8 x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [normSq_eq_normSqY_add_normSqZ, normSq_eq_normSqY_add_normSqZ,
          normSqY_swap8, normSqZ_swap8, add_comm]
      nlinarith [norm_nonneg (swap8 x), norm_nonneg x] }

private lemma minGraphOp_comp_isometry (T : ℝ^8 ≃ₗᵢ[ℝ] ℝ^8) {f : ℝ^8 → ℝ} {x : ℝ^8}
    (hf : ContDiffAt ℝ 2 f (T x)) :
    minGraphOp (f ∘ T) x = minGraphOp f (T x) := by
  have hf_diff : DifferentiableAt ℝ f (T x) := hf.differentiableAt (by norm_num)
  have hcomp_fderiv : fderiv ℝ (f ∘ T) x = (fderiv ℝ f (T x)).comp T.toContinuousLinearMap := by
    exact (hf_diff.hasFDerivAt.comp x T.toContinuousLinearMap.hasFDerivAt).fderiv
  have hgrad : grad8 (f ∘ T) x = T.symm (grad8 f (T x)) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_grad8, hcomp_fderiv, ContinuousLinearMap.comp_apply, ← inner_grad8]
    have h1 := T.inner_map_map (T.symm (grad8 f (T x))) v
    simpa using h1
  have hTgrad : T (grad8 (f ∘ T) x) = grad8 f (T x) := by
    rw [hgrad, T.apply_symm_apply]
  have hnorm_grad : ‖grad8 (f ∘ T) x‖ = ‖grad8 f (T x)‖ := by
    rw [hgrad, T.symm.norm_map]
  have h2comp : ∀ v w : ℝ^8,
      iteratedFDeriv ℝ 2 (f ∘ T) x ![v, w] = iteratedFDeriv ℝ 2 f (T x) ![T v, T w] := by
    intro v w
    have heq := T.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
      (Set.mem_univ (T x)) 2
    simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at heq
    have hval := congrFun (congrArg DFunLike.coe heq) ![v, w]
    change iteratedFDeriv ℝ 2 (f ∘ T.toContinuousLinearEquiv) x ![v, w] = _
    rw [hval]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  have hlap : (Δ (f ∘ T)) x = (Δ f) (T x) := by
    let b := EuclideanSpace.basisFun (Fin 8) ℝ
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ T) b,
        laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map T)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h2comp, OrthonormalBasis.map_apply]
  simp only [minGraphOp, hnorm_grad, hlap, h2comp, hTgrad]

private lemma minGraphOp_neg (f : ℝ^8 → ℝ) (x : ℝ^8) :
    minGraphOp (-f) x = -(minGraphOp f x) := by
  have hgrad : grad8 (-f) x = -(grad8 f x) := grad8_neg f x
  have hlap : (Δ (-f)) x = -((Δ f) x) := by
    let b := EuclideanSpace.basisFun (Fin 8) ℝ
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (-f) b,
        laplacian_eq_iteratedFDeriv_orthonormalBasis f b, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_neg_apply]
    rfl
  have hhess : iteratedFDeriv ℝ 2 (-f) x ![grad8 (-f) x, grad8 (-f) x] =
      -(iteratedFDeriv ℝ 2 f x ![grad8 f x, grad8 f x]) := by
    rw [hgrad, iteratedFDeriv_neg_apply]
    change -(iteratedFDeriv ℝ 2 f x ![-(grad8 f x), -(grad8 f x)]) = _
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, ContinuousLinearMap.neg_apply,
      neg_neg]
  rw [minGraphOp, minGraphOp, hhess, hgrad, norm_neg, hlap]
  ring

private lemma minGraphOp_add_const (f : ℝ^8 → ℝ) (c : ℝ) (x : ℝ^8) :
    minGraphOp (fun y => f y + c) x = minGraphOp f x := by
  have hgrad : grad8 (fun y => f y + c) x = grad8 f x := grad8_add_const f c x
  have h2 : iteratedFDeriv ℝ 2 (fun y => f y + c) x = iteratedFDeriv ℝ 2 f x := by
    have h1 : fderiv ℝ (fun y => f y + c) = fderiv ℝ f := by
      funext y; exact fderiv_add_const c
    ext m
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, h1]
  have hlap : (Δ (fun y => f y + c)) x = (Δ f) x := by
    let b := EuclideanSpace.basisFun (Fin 8) ℝ
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => f y + c) b,
        laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
    simp only [h2]
  simp only [minGraphOp, hgrad, hlap, h2]

private lemma iteratedFDeriv_two_line {f : ℝ^8 → ℝ} {x : ℝ^8} (hf : ContDiffAt ℝ 2 f x) (w : ℝ^8) :
    iteratedFDeriv ℝ 2 f x ![w, w] = deriv (deriv (fun t : ℝ => f (x + t • w))) 0 := by
  have hnhds : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hlin : Continuous (fun t : ℝ => x + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlin0 : (fun t : ℝ => x + t • w) 0 = x := by simp
  have hft : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (x + t • w) :=
    (hlin.continuousAt (x := (0 : ℝ))).eventually (by simpa [hlin0] using hnhds)
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • w) w t := by
    simpa using (((hasDerivAt_id t).smul_const w).const_add x)
  have h2nz : (2 : WithTop ℕ∞) ≠ 0 := by simp
  have hderiv_ev : deriv (fun t : ℝ => f (x + t • w)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => fderiv ℝ f (x + t • w) w := by
    filter_upwards [hft] with t ht
    have hcomp := (ht.differentiableAt h2nz).hasFDerivAt.comp_hasDerivAt t (hl t)
    exact hcomp.deriv
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_cast)
  have hfd1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hf1.differentiableAt one_ne_zero).hasFDerivAt
  have h2 := (hfd1.comp_hasDerivAt_of_eq (0 : ℝ) (hl 0) (by simp)).clm_apply
    (hasDerivAt_const (0 : ℝ) w)
  rw [hderiv_ev.deriv_eq, iteratedFDeriv_two_apply]
  have h2d := h2.deriv
  simp only [Function.comp_def, map_zero, add_zero] at h2d
  exact h2d.symm

private lemma iteratedFDeriv_two_nonpos_of_isLocalMax {d : ℝ^8 → ℝ} {x : ℝ^8}
    (hd : ContDiffAt ℝ 2 d x) (hmax : IsLocalMax d x) (w : ℝ^8) :
    iteratedFDeriv ℝ 2 d x ![w, w] ≤ 0 := by
  rw [iteratedFDeriv_two_line hd w]
  let g : ℝ → ℝ := fun t => d (x + t • w)
  have hlin : Continuous (fun t : ℝ => x + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hg_max : IsLocalMax g 0 := by
    have h0 : x + (0 : ℝ) • w = x := by simp
    have hmem : ∀ᶠ y in 𝓝 x, d y ≤ d x := hmax
    rw [← h0] at hmem
    exact (hlin.continuousAt (x := (0 : ℝ))).eventually hmem
  have hg_min : IsLocalMin (-g) 0 := hg_max.neg
  have hg_cont : ContinuousAt g 0 := by
    have h0 : x + (0 : ℝ) • w = x := by simp
    have hc : ContinuousAt d ((fun t : ℝ => x + t • w) 0) := by simpa [h0] using hd.continuousAt
    exact ContinuousAt.comp (f := fun t : ℝ => x + t • w) hc (hlin.continuousAt (x := (0 : ℝ)))
  by_contra! hpos
  have hneg : deriv (deriv (-g)) 0 < 0 := by
    have h1 : deriv (-g) = -(deriv g) := by funext t; exact deriv.neg
    have h2 : deriv (deriv (-g)) 0 = -(deriv (deriv g) 0) := by
      rw [h1]; exact deriv.neg
    linarith
  have hloc_max : IsLocalMax (-g) 0 :=
    isLocalMax_of_deriv_deriv_neg hneg hg_min.deriv_eq_zero hg_cont.neg
  have heq : (-g) =ᶠ[𝓝 (0 : ℝ)] fun _ => (-g) 0 :=
    (hg_min.and hloc_max).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv (-g)) 0 = 0 := by simpa using heq.deriv.deriv_eq
  linarith

private lemma minGraphOp_le_at_localMax {u v : ℝ^8 → ℝ} {x : ℝ^8}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hmax : IsLocalMax (fun y => u y - v y) x) :
    minGraphOp u x ≤ minGraphOp v x := by
  let d : ℝ^8 → ℝ := fun y => u y - v y
  have hd : ContDiffAt ℝ 2 d x := hu.sub hv
  have hfd0 : fderiv ℝ d x = 0 := hmax.fderiv_eq_zero
  have hfduv : fderiv ℝ u x = fderiv ℝ v x := by
    have hsub := fderiv_sub (hu.differentiableAt (by norm_num)) (hv.differentiableAt (by norm_num))
    change fderiv ℝ (u - v) x = 0 at hfd0
    rw [hsub, sub_eq_zero] at hfd0
    exact hfd0
  have hguv : grad8 u x = grad8 v x := grad8_eq_of_fderiv_eq hfduv
  let g : ℝ^8 := grad8 u x
  have hhess_le : ∀ w : ℝ^8, iteratedFDeriv ℝ 2 d x ![w, w] ≤ 0 :=
    iteratedFDeriv_two_nonpos_of_isLocalMax hd hmax
  have hdiff_op : (1 + ‖g‖ ^ 2) * (Δ d) x - iteratedFDeriv ℝ 2 d x ![g, g] ≤ 0 := by
    by_cases hg0 : g = 0
    · rw [hg0, norm_zero, sq, mul_zero, add_zero, one_mul]
      have h0 : iteratedFDeriv ℝ 2 d x ![0, 0] = 0 := by
        rw [iteratedFDeriv_two_apply]; simp
      rw [h0, sub_zero, laplacian_eq_iteratedFDeriv_orthonormalBasis d (EuclideanSpace.basisFun (Fin 8) ℝ)]
      exact Finset.sum_nonpos fun i _ => hhess_le _
    · let e0 : ℝ^8 := EuclideanSpace.single (0 : Fin 8) (1 : ℝ)
      let ghat : ℝ^8 := (‖g‖⁻¹) • g
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      have hghat_norm : ‖ghat‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg g)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg0)]
      let T : ℝ^8 ≃ₗᵢ[ℝ] ℝ^8 := householderEquiv e0 ghat (by rw [he0_norm, hghat_norm])
      let b := (EuclideanSpace.basisFun (Fin 8) ℝ).map T
      have hb0 : b 0 = ghat := by
        rw [OrthonormalBasis.map_apply]
        simpa [e0] using householderEquiv_apply e0 ghat (by rw [he0_norm, hghat_norm])
      have hg_eq : g = ‖g‖ • b 0 := by
        rw [hb0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg0), one_smul]
      have hhess_g : iteratedFDeriv ℝ 2 d x ![g, g] = ‖g‖ ^ 2 * iteratedFDeriv ℝ 2 d x ![b 0, b 0] := by
        conv_lhs => rw [hg_eq]
        rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_smul,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        ring
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis d b, hhess_g]
      dsimp only
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8))]
      have hrest : ∑ i ∈ Finset.univ.erase (0 : Fin 8), iteratedFDeriv ℝ 2 d x ![b i, b i] ≤ 0 :=
        Finset.sum_nonpos fun i _ => hhess_le (b i)
      have hfirst : iteratedFDeriv ℝ 2 d x ![b 0, b 0] ≤ 0 := hhess_le (b 0)
      nlinarith [sq_nonneg ‖g‖]
  have hlap_sub : (Δ d) x = (Δ u) x - (Δ v) x := hu.laplacian_sub hv
  have h2_sub : iteratedFDeriv ℝ 2 d x = iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 v x := by
    have hadd : u = d + v := by funext y; dsimp [d]; ring
    have h1 := iteratedFDeriv_add_apply (i := 2) hd hv
    rw [← hadd] at h1
    exact eq_sub_of_add_eq h1.symm
  have h2_apply : iteratedFDeriv ℝ 2 d x ![g, g] =
      iteratedFDeriv ℝ 2 u x ![g, g] - iteratedFDeriv ℝ 2 v x ![g, g] := by
    rw [h2_sub]; rfl
  rw [hlap_sub, h2_apply] at hdiff_op
  change (1 + ‖g‖ ^ 2) * (Δ u) x - iteratedFDeriv ℝ 2 u x ![g, g] ≤
    (1 + ‖grad8 v x‖ ^ 2) * (Δ v) x - iteratedFDeriv ℝ 2 v x ![grad8 v x, grad8 v x]
  rw [← hguv]
  linarith

private lemma exp_perturbation_derivs (ε α : ℝ) (x : ℝ^8) :
    let ψ : ℝ^8 → ℝ := fun y => ε * Real.exp (α * y 0)
    ContDiff ℝ 2 ψ ∧
    grad8 ψ x = (α * ψ x) • EuclideanSpace.single (0 : Fin 8) (1 : ℝ) ∧
    (Δ ψ) x = α ^ 2 * ψ x ∧
    ∀ w : ℝ^8, iteratedFDeriv ℝ 2 ψ x ![w, w] = α ^ 2 * ψ x * (w 0) ^ 2 := by
  let coord0 : ℝ^8 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 8)
  let ψ : ℝ^8 → ℝ := fun y => ε * Real.exp (α * y 0)
  have hcont : ContDiff ℝ 2 ψ := by
    change ContDiff ℝ 2 (fun y : ℝ^8 => ε * Real.exp (α * coord0 y))
    fun_prop
  have hfderiv : ∀ y : ℝ^8, HasFDerivAt ψ ((α * ψ y) • coord0) y := fun y => by
    have h1 : HasDerivAt (fun t : ℝ => ε * Real.exp (α * t)) (α * (ε * Real.exp (α * y 0))) (y 0) := by
      have ha : HasDerivAt (fun t : ℝ => α * t) α (y 0) := by
        simpa using (hasDerivAt_id (y 0)).const_mul α
      have he : HasDerivAt (fun t : ℝ => Real.exp (α * t)) (Real.exp (α * y 0) * α) (y 0) :=
        ha.exp
      simpa [mul_comm, mul_left_comm, mul_assoc] using he.const_mul ε
    have h2 : HasFDerivAt coord0 coord0 y := coord0.hasFDerivAt
    simpa [ψ, coord0, Function.comp_def] using h1.comp_hasFDerivAt y h2
  have hfderiv_eq : fderiv ℝ ψ = fun y => (α * ψ y) • coord0 :=
    funext fun y => (hfderiv y).fderiv
  have hgrad : grad8 ψ x = (α * ψ x) • EuclideanSpace.single (0 : Fin 8) (1 : ℝ) := by
    apply ext_inner_right ℝ
    intro v
    rw [inner_grad8, hfderiv_eq, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul,
      real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp [coord0]
  have h2_apply : ∀ w : ℝ^8, iteratedFDeriv ℝ 2 ψ x ![w, w] = α ^ 2 * ψ x * (w 0) ^ 2 := by
    intro w
    rw [iteratedFDeriv_two_line hcont.contDiffAt w]
    have hfun : (fun s : ℝ => ψ (x + s • w)) = fun s => ε * Real.exp (α * (x 0 + s * w 0)) := by
      funext s; simp [ψ]
    rw [hfun]
    have h1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ε * Real.exp (α * (x 0 + s * w 0)))
        (α * w 0 * (ε * Real.exp (α * (x 0 + t * w 0)))) t := fun t => by
      have ha : HasDerivAt (fun s : ℝ => α * (x 0 + s * w 0)) (α * (1 * w 0)) t :=
        (((hasDerivAt_id t).mul_const (w 0)).const_add (x 0)).const_mul α
      refine ((ha.exp).const_mul ε).congr_deriv ?_
      ring
    have hd1 : deriv (fun s : ℝ => ε * Real.exp (α * (x 0 + s * w 0))) =
        fun t => α * w 0 * (ε * Real.exp (α * (x 0 + t * w 0))) :=
      funext fun t => (h1 t).deriv
    rw [hd1]
    have h2 := (h1 0).const_mul (α * w 0)
    rw [h2.deriv]
    simp only [zero_mul, add_zero, ψ]
    ring
  have hlap : (Δ ψ) x = α ^ 2 * ψ x := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis ψ (EuclideanSpace.basisFun (Fin 8) ℝ)]
    simp_rw [h2_apply]
    rw [Fin.sum_univ_eight]
    simp [EuclideanSpace.basisFun_apply]
  exact ⟨hcont, hgrad, hlap, h2_apply⟩

/-- Full comparison principle for the minimal graph operator on any bounded open set `U subset R^8`. -/
private theorem minGraph_comparison {U : Set (ℝ^8)} (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {u v : ℝ^8 → ℝ}
    (hu_cont : ContinuousOn u (closure U)) (hv_cont : ContinuousOn v (closure U))
    (hu_reg : ContDiffOn ℝ 2 u U) (hv_reg : ContDiffOn ℝ 2 v U)
    (hu_sub : ∀ x ∈ U, 0 ≤ minGraphOp u x) (hv_sup : ∀ x ∈ U, minGraphOp v x ≤ 0)
    (hbdr : ∀ x ∈ frontier U, u x ≤ v x) :
    ∀ x ∈ closure U, u x ≤ v x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hcl_compact : IsCompact (closure U) :=
    (isBounded_iff_subset_closedBall 0).mp hU_bdd.closure |>.elim fun R hR =>
      (isCompact_closedBall (0 : ℝ^8) R).of_isClosed_subset isClosed_closure hR
  have hdiff_cont : ContinuousOn (fun y => u y - v y) (closure U) := hu_cont.sub hv_cont
  obtain ⟨xm, hxm_cl, hxm_max⟩ := hcl_compact.exists_isMaxOn ⟨x, hx⟩ hdiff_cont
  let δ : ℝ := u xm - v xm
  have hδ : 0 < δ := lt_of_lt_of_le (sub_pos.mpr hlt) (hxm_max hx)
  let K : Set (ℝ^8) := {y ∈ closure U | δ / 2 ≤ u y - v y}
  have hK_sub_U : K ⊆ U := by
    intro y hy
    by_contra hyU
    have hyfr : y ∈ frontier U := ⟨hy.1, by rwa [hU_open.interior_eq]⟩
    have hle := hbdr y hyfr
    linarith [hy.2]
  have hK_closed : IsClosed K := by
    have h1 : K = closure U ∩ {y | δ / 2 ≤ u y - v y} := rfl
    have h2 : ContinuousOn (fun y => u y - v y) (closure U) := hdiff_cont
    have hpre : IsClosed {y ∈ closure U | δ / 2 ≤ u y - v y} :=
      h2.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    exact hpre
  have hK_compact : IsCompact K :=
    hcl_compact.of_isClosed_subset hK_closed (fun y hy => hy.1)
  have hxm_K : xm ∈ K := ⟨hxm_cl, by dsimp [δ]; linarith⟩
  have hgrad_cont : ContinuousOn (fun y => ‖grad8 u y‖) K := by
    have hfd : ContinuousOn (fderiv ℝ u) U := by
      have h1 := hu_reg.continuousOn_fderivWithin hU_open.uniqueDiffOn (by norm_num)
      refine h1.congr fun y hy => ?_
      exact (fderivWithin_of_isOpen hU_open hy).symm
    have hgc : ContinuousOn (grad8 u) U := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact ((hfd.clm_apply continuousOn_const).smul continuousOn_const)
    exact (hgc.mono hK_sub_U).norm
  have h2_cont : ContinuousOn (fun y => ‖iteratedFDeriv ℝ 2 u y‖) K := by
    have h2u : ContinuousOn (iteratedFDeriv ℝ 2 u) U := by
      have h1 := hu_reg.continuousOn_iteratedFDerivWithin (m := 2) (by norm_num) hU_open.uniqueDiffOn
      refine h1.congr fun y hy => ?_
      exact (iteratedFDerivWithin_of_isOpen 2 hU_open hy).symm
    exact (h2u.mono hK_sub_U).norm
  have hlap_cont : ContinuousOn (fun y => |(Δ u) y|) K := by
    have h2u : ContinuousOn (iteratedFDeriv ℝ 2 u) U := by
      have h1 := hu_reg.continuousOn_iteratedFDerivWithin (m := 2) (by norm_num) hU_open.uniqueDiffOn
      refine h1.congr fun y hy => ?_
      exact (iteratedFDerivWithin_of_isOpen 2 hU_open hy).symm
    have hlc : ContinuousOn (Δ u) U := by
      have heq : ∀ y ∈ U, (Δ u) y =
          ∑ i : Fin 8, iteratedFDeriv ℝ 2 u y
            ![EuclideanSpace.basisFun (Fin 8) ℝ i, EuclideanSpace.basisFun (Fin 8) ℝ i] :=
        fun y _ => congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun (Fin 8) ℝ)) y
      refine ContinuousOn.congr ?_ heq
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ^8) ℝ
        ![EuclideanSpace.basisFun (Fin 8) ℝ i, EuclideanSpace.basisFun (Fin 8) ℝ i]).continuous.comp_continuousOn h2u
    exact (hlc.mono hK_sub_U).abs
  obtain ⟨x1, _, hx1⟩ := hK_compact.exists_isMaxOn ⟨xm, hxm_K⟩ hgrad_cont
  obtain ⟨x2, _, hx2⟩ := hK_compact.exists_isMaxOn ⟨xm, hxm_K⟩ h2_cont
  obtain ⟨x3, _, hx3⟩ := hK_compact.exists_isMaxOn ⟨xm, hxm_K⟩ hlap_cont
  let C : ℝ := max (max ‖grad8 u x1‖ ‖iteratedFDeriv ℝ 2 u x2‖) (max |(Δ u) x3| 0)
  have hC0 : 0 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hCg : ∀ y ∈ K, ‖grad8 u y‖ ≤ C := fun y hy =>
    le_trans (hx1 hy) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC2 : ∀ y ∈ K, ‖iteratedFDeriv ℝ 2 u y‖ ≤ C := fun y hy =>
    le_trans (hx2 hy) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hCl : ∀ y ∈ K, |(Δ u) y| ≤ C := fun y hy =>
    le_trans (hx3 hy) (le_trans (le_max_left _ _) (le_max_right _ _))
  obtain ⟨R, hR⟩ := (isBounded_iff_subset_closedBall (0 : ℝ^8)).mp hU_bdd.closure
  let R0 : ℝ := max R 0
  have hR0 : 0 ≤ R0 := le_max_right _ _
  have hcoord_le : ∀ y ∈ closure U, y 0 ≤ R0 := fun y hy => by
    have hny : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 8)
    exact le_trans (le_abs_self _) (le_trans h0 (le_trans hny (le_max_left _ _)))
  let α : ℝ := 4 * C ^ 2 + 2 * C + 1
  have hα : 1 ≤ α := by dsimp [α]; nlinarith
  have hα_pos : 0 < α := by linarith
  let Mexp : ℝ := Real.exp (α * R0)
  have hMexp : 0 < Mexp := Real.exp_pos _
  let ε : ℝ := min (1 / (α * Mexp)) (δ / (4 * Mexp))
  have hε_pos : 0 < ε := lt_min (div_pos one_pos (mul_pos hα_pos hMexp))
    (div_pos hδ (mul_pos (by norm_num) hMexp))
  let ψ : ℝ^8 → ℝ := fun y => ε * Real.exp (α * y 0)
  have hψ_pos : ∀ y : ℝ^8, 0 < ψ y := fun y => mul_pos hε_pos (Real.exp_pos _)
  have hψ_le_M : ∀ y ∈ closure U, ψ y ≤ ε * Mexp := fun y hy => by
    dsimp [ψ, Mexp]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hcoord_le y hy) hα_pos.le)) hε_pos.le
  have hψ_small : ∀ y ∈ closure U, ψ y < δ / 3 := fun y hy => by
    have h1 : ε * Mexp ≤ δ / 4 := by
      calc ε * Mexp ≤ (δ / (4 * Mexp)) * Mexp :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hMexp.le
        _ = δ / 4 := by field_simp [hMexp.ne']
    linarith [hψ_le_M y hy]
  have hαψ_le1 : ∀ y ∈ closure U, α * ψ y ≤ 1 := fun y hy => by
    have h1 : α * (ε * Mexp) ≤ 1 := by
      calc α * (ε * Mexp) ≤ α * ((1 / (α * Mexp)) * Mexp) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (min_le_left _ _) hMexp.le) hα_pos.le
        _ = 1 := by field_simp [hα_pos.ne', hMexp.ne']
    exact le_trans (mul_le_mul_of_nonneg_left (hψ_le_M y hy) hα_pos.le) h1
  have hψ_cont : ContDiff ℝ 2 ψ := (exp_perturbation_derivs ε α 0).1
  have hcomb_cont : ContinuousOn (fun y => (u y + ψ y) - v y) (closure U) :=
    (hu_cont.add hψ_cont.continuous.continuousOn).sub hv_cont
  obtain ⟨xs, hxs_cl, hxs_max⟩ := hcl_compact.exists_isMaxOn ⟨xm, hxm_cl⟩ hcomb_cont
  have hxs_K : xs ∈ K := by
    refine ⟨hxs_cl, ?_⟩
    have hm1 := hxs_max hxm_cl
    change (u xm + ψ xm) - v xm ≤ (u xs + ψ xs) - v xs at hm1
    have hsm := hψ_small xs hxs_cl
    have hpm := hψ_pos xm
    dsimp [δ] at hsm ⊢
    linarith
  have hxs_U : xs ∈ U := hK_sub_U hxs_K
  have hu_at : ContDiffAt ℝ 2 u xs := hu_reg.contDiffAt (hU_open.mem_nhds hxs_U)
  have hv_at : ContDiffAt ℝ 2 v xs := hv_reg.contDiffAt (hU_open.mem_nhds hxs_U)
  have hψ_at : ContDiffAt ℝ 2 ψ xs := hψ_cont.contDiffAt
  have hloc_max : IsLocalMax (fun y => (u + ψ) y - v y) xs := by
    filter_upwards [hU_open.mem_nhds hxs_U] with y hy
    exact hxs_max (subset_closure hy)
  have hle_op : minGraphOp (u + ψ) xs ≤ minGraphOp v xs :=
    minGraphOp_le_at_localMax (hu_at.add hψ_at) hv_at hloc_max
  have hpos_op : 0 < minGraphOp (u + ψ) xs := by
    obtain ⟨_, hgrad_ψ, hlap_ψ, h2_ψ⟩ := exp_perturbation_derivs ε α xs
    let g : ℝ^8 := grad8 u xs
    let p : ℝ^8 := grad8 ψ xs
    have hgp : grad8 (u + ψ) xs = g + p :=
      grad8_add (hu_at.differentiableAt (by norm_num)) (hψ_at.differentiableAt (by norm_num))
    have hlap_add : (Δ (u + ψ)) xs = (Δ u) xs + (Δ ψ) xs := hu_at.laplacian_add hψ_at
    have h2_add : iteratedFDeriv ℝ 2 (u + ψ) xs ![g + p, g + p] =
        iteratedFDeriv ℝ 2 u xs ![g + p, g + p] + iteratedFDeriv ℝ 2 ψ xs ![g + p, g + p] := by
      rw [iteratedFDeriv_add_apply (i := 2) hu_at hψ_at]; rfl
    have h2u_expand : iteratedFDeriv ℝ 2 u xs ![g + p, g + p] =
        iteratedFDeriv ℝ 2 u xs ![g, g] + iteratedFDeriv ℝ 2 u xs ![g, p] +
        iteratedFDeriv ℝ 2 u xs ![p, g] + iteratedFDeriv ℝ 2 u xs ![p, p] := by
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_add, ContinuousLinearMap.add_apply]
      ring
    have hnorm_gp : ‖g + p‖ ^ 2 = ‖g‖ ^ 2 + 2 * inner ℝ g p + ‖p‖ ^ 2 := norm_add_sq_real g p
    have hnorm_p : ‖p‖ = α * ψ xs := by
      dsimp [p]
      rw [hgrad_ψ, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hα_pos (hψ_pos xs))]
      simp
    have hgp0_le : ((g + p) 0) ^ 2 ≤ ‖g + p‖ ^ 2 := by
      have h0 : |(g + p) 0| ≤ ‖g + p‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (g + p) (0 : Fin 8)
      calc (g + p) 0 ^ 2 = |(g + p) 0| ^ 2 := (sq_abs _).symm
        _ ≤ ‖g + p‖ ^ 2 := by gcongr
    have hgood : α ^ 2 * ψ xs ≤
        (1 + ‖g + p‖ ^ 2) * (Δ ψ) xs - iteratedFDeriv ℝ 2 ψ xs ![g + p, g + p] := by
      rw [hlap_ψ, h2_ψ]
      have hterm : 0 ≤ α ^ 2 * ψ xs * (‖g + p‖ ^ 2 - (g + p) 0 ^ 2) :=
        mul_nonneg (mul_nonneg (sq_nonneg α) (hψ_pos xs).le) (sub_nonneg.mpr hgp0_le)
      linarith
    have hg_le : ‖g‖ ≤ C := hCg xs hxs_K
    have h2u_le : ‖iteratedFDeriv ℝ 2 u xs‖ ≤ C := hC2 xs hxs_K
    have hl_le : |(Δ u) xs| ≤ C := hCl xs hxs_K
    have hp_le1 : ‖p‖ ≤ 1 := by rw [hnorm_p]; exact hαψ_le1 xs hxs_cl
    have herr1 : |(2 * inner ℝ g p + ‖p‖ ^ 2) * (Δ u) xs| ≤ (2 * C ^ 2 + C) * ‖p‖ := by
      rw [abs_mul]
      have hi : |inner ℝ g p| ≤ C * ‖p‖ :=
        le_trans (abs_real_inner_le_norm g p) (mul_le_mul_of_nonneg_right hg_le (norm_nonneg p))
      have hp2 : ‖p‖ ^ 2 ≤ ‖p‖ := by nlinarith [norm_nonneg p, hp_le1]
      have h1 : |2 * inner ℝ g p + ‖p‖ ^ 2| ≤ 2 * C * ‖p‖ + ‖p‖ := by
        have htri := abs_add_le (2 * inner ℝ g p) (‖p‖ ^ 2)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (sq_nonneg ‖p‖)] at htri
        linarith
      have h2 : |2 * inner ℝ g p + ‖p‖ ^ 2| * |(Δ u) xs| ≤ (2 * C * ‖p‖ + ‖p‖) * C :=
        mul_le_mul h1 hl_le (abs_nonneg _) (by positivity)
      linarith
    have hmul_bd : ∀ a b : ℝ^8, |iteratedFDeriv ℝ 2 u xs ![a, b]| ≤ C * ‖a‖ * ‖b‖ := fun a b => by
      have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 u xs) ![a, b]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs] at h1
      have h2 : ‖iteratedFDeriv ℝ 2 u xs‖ * (‖a‖ * ‖b‖) ≤ C * (‖a‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_right h2u_le (mul_nonneg (norm_nonneg a) (norm_nonneg b))
      linarith
    have herr2 : |iteratedFDeriv ℝ 2 u xs ![g, p]| ≤ C ^ 2 * ‖p‖ := by
      calc |iteratedFDeriv ℝ 2 u xs ![g, p]| ≤ C * ‖g‖ * ‖p‖ := hmul_bd g p
        _ ≤ C * C * ‖p‖ := by gcongr
        _ = C ^ 2 * ‖p‖ := by ring
    have herr3 : |iteratedFDeriv ℝ 2 u xs ![p, g]| ≤ C ^ 2 * ‖p‖ := by
      calc |iteratedFDeriv ℝ 2 u xs ![p, g]| ≤ C * ‖p‖ * ‖g‖ := hmul_bd p g
        _ ≤ C * ‖p‖ * C := by gcongr
        _ = C ^ 2 * ‖p‖ := by ring
    have herr4 : |iteratedFDeriv ℝ 2 u xs ![p, p]| ≤ C * ‖p‖ := by
      calc |iteratedFDeriv ℝ 2 u xs ![p, p]| ≤ C * ‖p‖ * ‖p‖ := hmul_bd p p
        _ ≤ C * ‖p‖ * 1 := by gcongr
        _ = C * ‖p‖ := by ring
    have hu_sub_xs : 0 ≤ (1 + ‖g‖ ^ 2) * (Δ u) xs - iteratedFDeriv ℝ 2 u xs ![g, g] :=
      hu_sub xs hxs_U
    have hexpand : minGraphOp (u + ψ) xs =
        ((1 + ‖g‖ ^ 2) * (Δ u) xs - iteratedFDeriv ℝ 2 u xs ![g, g]) +
        ((1 + ‖g + p‖ ^ 2) * (Δ ψ) xs - iteratedFDeriv ℝ 2 ψ xs ![g + p, g + p]) +
        (2 * inner ℝ g p + ‖p‖ ^ 2) * (Δ u) xs -
        iteratedFDeriv ℝ 2 u xs ![g, p] -
        iteratedFDeriv ℝ 2 u xs ![p, g] -
        iteratedFDeriv ℝ 2 u xs ![p, p] := by
      simp only [minGraphOp, hgp, hlap_add, h2_add, h2u_expand, hnorm_gp]
      ring
    rw [hexpand]
    have he1 := (abs_le.mp herr1).1
    have he2 := (abs_le.mp herr2).2
    have he3 := (abs_le.mp herr3).2
    have he4 := (abs_le.mp herr4).2
    have hα_gap : (4 * C ^ 2 + 2 * C) * ‖p‖ < α ^ 2 * ψ xs := by
      rw [hnorm_p]
      have h1 : (4 * C ^ 2 + 2 * C) * (α * ψ xs) < α * (α * ψ xs) :=
        mul_lt_mul_of_pos_right (by dsimp [α]; linarith) (mul_pos hα_pos (hψ_pos xs))
      linarith
    linarith
  linarith [hv_sup xs hxs_U]

/-- Explicit BDG polynomial subsolution `W₀(y, z) = |y|^4 - |z|^4`. -/
private def bdgW0 (x : ℝ^8) : ℝ :=
  (normSqY x) ^ 2 - (normSqZ x) ^ 2

private def projY (x : ℝ^8) : ℝ^8 :=
  WithLp.toLp 2 (fun i : Fin 8 => if i.1 < 4 then x i else 0)

private def projZ (x : ℝ^8) : ℝ^8 :=
  WithLp.toLp 2 (fun i : Fin 8 => if 4 ≤ i.1 then x i else 0)

private lemma projY_add (a b : ℝ^8) : projY (a + b) = projY a + projY b := by
  ext i; by_cases hi : i.1 < 4 <;> simp [projY, hi]

private lemma projY_smul (c : ℝ) (a : ℝ^8) : projY (c • a) = c • projY a := by
  ext i; by_cases hi : i.1 < 4 <;> simp [projY, hi]

private lemma projZ_add (a b : ℝ^8) : projZ (a + b) = projZ a + projZ b := by
  ext i; by_cases hi : 4 ≤ i.1 <;> simp [projZ, hi]

private lemma projZ_smul (c : ℝ) (a : ℝ^8) : projZ (c • a) = c • projZ a := by
  ext i; by_cases hi : 4 ≤ i.1 <;> simp [projZ, hi]

private lemma inner_projY (x v : ℝ^8) :
    inner ℝ (projY x) (projY v) = inner ℝ (projY x) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, projY,
    Fin.sum_univ_eight]
  simp

private lemma inner_projZ (x v : ℝ^8) :
    inner ℝ (projZ x) (projZ v) = inner ℝ (projZ x) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, projZ,
    Fin.sum_univ_eight]
  simp

private lemma inner_projY_projZ (x v : ℝ^8) :
    inner ℝ (projY x) (projZ v) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, projY, projZ,
    Fin.sum_univ_eight]
  simp

private lemma normSqY_eq_inner (x : ℝ^8) : normSqY x = inner ℝ (projY x) (projY x) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, projY,
    normSqY, Fin.sum_univ_eight, Fin.sum_univ_four]
  simp
  ring

private lemma normSqZ_eq_inner (x : ℝ^8) : normSqZ x = inner ℝ (projZ x) (projZ x) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, projZ,
    normSqZ, Fin.sum_univ_eight, Fin.sum_univ_four]
  simp
  ring

private lemma bdgW0_contDiff : ContDiff ℝ 2 bdgW0 := by
  have hY : ContDiff ℝ 2 normSqY := by
    unfold normSqY
    refine ContDiff.sum fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1, by omega⟩ : Fin 8) : ℝ^8 →L[ℝ] ℝ).contDiff).pow 2
  have hZ : ContDiff ℝ 2 normSqZ := by
    unfold normSqZ
    refine ContDiff.sum fun i _ => ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (⟨i.1 + 4, by omega⟩ : Fin 8) : ℝ^8 →L[ℝ] ℝ).contDiff).pow 2
  exact (hY.pow 2).sub (hZ.pow 2)

private lemma hasDerivAt_quad (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + 2 * s * b + s ^ 2 * c) (2 * b + 2 * t * c) t := by
  have d1 : HasDerivAt (fun s : ℝ => 2 * s * b) (2 * 1 * b) t :=
    ((hasDerivAt_id t).const_mul 2).mul_const b
  have d2 : HasDerivAt (fun s : ℝ => s ^ 2 * c) (2 * t ^ 1 * c) t :=
    (hasDerivAt_pow 2 t).mul_const c
  refine ((d1.const_add a).fun_add d2).congr_deriv ?_
  ring

private lemma hasDerivAt_quad_sq (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => (a + 2 * s * b + s ^ 2 * c) ^ 2)
      (2 * (a + 2 * t * b + t ^ 2 * c) * (2 * b + 2 * t * c)) t := by
  refine ((hasDerivAt_quad a b c t).pow 2).congr_deriv ?_
  ring

private lemma hasDerivAt_quad_sq_deriv_zero (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * (a + 2 * t * b + t ^ 2 * c) * (2 * b + 2 * t * c))
      (8 * b ^ 2 + 4 * a * c) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * (a + 2 * t * b + t ^ 2 * c))
      (2 * (2 * b + 2 * 0 * c)) 0 :=
    (hasDerivAt_quad a b c 0).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ => 2 * b + 2 * t * c) (2 * 1 * c) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const c).const_add (2 * b)
  refine (h1.fun_mul h2).congr_deriv ?_
  ring

private lemma bdgW0_minGraphOp_pos (x : ℝ^8) (h : normSqZ x < normSqY x) :
    0 < minGraphOp bdgW0 x := by
  have hline : ∀ y w : ℝ^8, ∀ t : ℝ,
      bdgW0 (y + t • w) =
        (normSqY y + 2 * t * inner ℝ (projY y) (projY w) + t ^ 2 * normSqY w) ^ 2 -
        (normSqZ y + 2 * t * inner ℝ (projZ y) (projZ w) + t ^ 2 * normSqZ w) ^ 2 := by
    intro y w t
    have hY : normSqY (y + t • w) =
        normSqY y + 2 * t * inner ℝ (projY y) (projY w) + t ^ 2 * normSqY w := by
      rw [normSqY_eq_inner, normSqY_eq_inner, normSqY_eq_inner, projY_add, projY_smul,
        inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_comm (projY w) (projY y)]
      ring
    have hZ : normSqZ (y + t • w) =
        normSqZ y + 2 * t * inner ℝ (projZ y) (projZ w) + t ^ 2 * normSqZ w := by
      rw [normSqZ_eq_inner, normSqZ_eq_inner, normSqZ_eq_inner, projZ_add, projZ_smul,
        inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_comm (projZ w) (projZ y)]
      ring
    simp only [bdgW0, hY, hZ]
  have hfderiv : ∀ w : ℝ^8, fderiv ℝ bdgW0 x w =
      4 * normSqY x * inner ℝ (projY x) (projY w) -
      4 * normSqZ x * inner ℝ (projZ x) (projZ w) := by
    intro w
    have h1 : HasDerivAt (fun t : ℝ => bdgW0 (x + t • w)) (fderiv ℝ bdgW0 x w) 0 := by
      have hl : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have hd := (bdgW0_contDiff.differentiable (by norm_num) (x + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 hl
      simpa [Function.comp_def] using hd
    have h2 : HasDerivAt (fun t : ℝ => bdgW0 (x + t • w))
        (4 * normSqY x * inner ℝ (projY x) (projY w) -
         4 * normSqZ x * inner ℝ (projZ x) (projZ w)) 0 := by
      have heq : (fun t : ℝ => bdgW0 (x + t • w)) = fun t =>
          (normSqY x + 2 * t * inner ℝ (projY x) (projY w) + t ^ 2 * normSqY w) ^ 2 -
          (normSqZ x + 2 * t * inner ℝ (projZ x) (projZ w) + t ^ 2 * normSqZ w) ^ 2 :=
        funext (hline x w)
      rw [heq]
      have hA := hasDerivAt_quad_sq (normSqY x) (inner ℝ (projY x) (projY w)) (normSqY w) 0
      have hB := hasDerivAt_quad_sq (normSqZ x) (inner ℝ (projZ x) (projZ w)) (normSqZ w) 0
      refine (hA.fun_sub hB).congr_deriv ?_
      ring
    exact h1.unique h2
  have h2_val : ∀ w : ℝ^8, iteratedFDeriv ℝ 2 bdgW0 x ![w, w] =
      8 * (inner ℝ (projY x) (projY w)) ^ 2 + 4 * normSqY x * normSqY w -
      (8 * (inner ℝ (projZ x) (projZ w)) ^ 2 + 4 * normSqZ x * normSqZ w) := by
    intro w
    rw [iteratedFDeriv_two_line bdgW0_contDiff.contDiffAt w]
    let aY := normSqY x
    let bY := inner ℝ (projY x) (projY w)
    let cY := normSqY w
    let aZ := normSqZ x
    let bZ := inner ℝ (projZ x) (projZ w)
    let cZ := normSqZ w
    have heq : (fun t : ℝ => bdgW0 (x + t • w)) =
        fun t => (aY + 2 * t * bY + t ^ 2 * cY) ^ 2 - (aZ + 2 * t * bZ + t ^ 2 * cZ) ^ 2 :=
      funext (hline x w)
    rw [heq]
    have hderiv1 : deriv (fun s : ℝ => (aY + 2 * s * bY + s ^ 2 * cY) ^ 2 -
        (aZ + 2 * s * bZ + s ^ 2 * cZ) ^ 2) =
        fun t => 2 * (aY + 2 * t * bY + t ^ 2 * cY) * (2 * bY + 2 * t * cY) -
          2 * (aZ + 2 * t * bZ + t ^ 2 * cZ) * (2 * bZ + 2 * t * cZ) :=
      funext fun t => ((hasDerivAt_quad_sq aY bY cY t).fun_sub (hasDerivAt_quad_sq aZ bZ cZ t)).deriv
    rw [hderiv1]
    exact ((hasDerivAt_quad_sq_deriv_zero aY bY cY).fun_sub
      (hasDerivAt_quad_sq_deriv_zero aZ bZ cZ)).deriv
  have hgrad : grad8 bdgW0 x = (4 * normSqY x) • projY x - (4 * normSqZ x) • projZ x := by
    apply ext_inner_right ℝ
    intro w
    rw [inner_grad8, hfderiv, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      inner_projY, inner_projZ]
  have hlap : (Δ bdgW0) x = 24 * (normSqY x - normSqZ x) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis bdgW0 (EuclideanSpace.basisFun (Fin 8) ℝ)]
    simp_rw [h2_val]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, projY, projZ,
      EuclideanSpace.basisFun_apply, normSqY, normSqZ,
      Fin.sum_univ_eight, Fin.sum_univ_four]
    simp
    ring
  have hPY_grad : projY (grad8 bdgW0 x) = (4 * normSqY x) • projY x := by
    rw [hgrad]
    ext i
    change (if i.1 < 4 then (4 * normSqY x) * (if i.1 < 4 then x i else 0) -
      (4 * normSqZ x) * (if 4 ≤ i.1 then x i else 0) else 0) =
      (4 * normSqY x) * (if i.1 < 4 then x i else 0)
    by_cases hi : i.1 < 4
    · have hnot : ¬ (4 ≤ i.1) := by omega
      simp [hi, hnot]
    · simp [hi]
  have hPZ_grad : projZ (grad8 bdgW0 x) = -(4 * normSqZ x) • projZ x := by
    rw [hgrad]
    ext i
    change (if 4 ≤ i.1 then (4 * normSqY x) * (if i.1 < 4 then x i else 0) -
      (4 * normSqZ x) * (if 4 ≤ i.1 then x i else 0) else 0) =
      -(4 * normSqZ x) * (if 4 ≤ i.1 then x i else 0)
    by_cases hi : 4 ≤ i.1
    · have hnot : ¬ (i.1 < 4) := by omega
      simp [hi, hnot]
    · simp [hi]
  have hnorm_grad : ‖grad8 bdgW0 x‖ ^ 2 = 16 * ((normSqY x) ^ 3 + (normSqZ x) ^ 3) := by
    rw [hgrad, norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      real_inner_smul_left, real_inner_smul_right, inner_projY_projZ,
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← normSqY_eq_inner, ← normSqZ_eq_inner]
    ring
  have hhess_grad : iteratedFDeriv ℝ 2 bdgW0 x ![grad8 bdgW0 x, grad8 bdgW0 x] =
      192 * ((normSqY x) ^ 4 - (normSqZ x) ^ 4) := by
    rw [h2_val, normSqY_eq_inner (grad8 bdgW0 x), normSqZ_eq_inner (grad8 bdgW0 x),
      hPY_grad, hPZ_grad]
    simp only [real_inner_smul_right, real_inner_smul_left, neg_smul, inner_neg_left,
      inner_neg_right, neg_neg, ← normSqY_eq_inner, ← normSqZ_eq_inner]
    ring
  have hfactor : minGraphOp bdgW0 x =
      24 * (normSqY x - normSqZ x) *
        (1 + 8 * (normSqY x + normSqZ x) * (normSqY x - normSqZ x) ^ 2) := by
    simp only [minGraphOp, hnorm_grad, hlap, hhess_grad]
    ring
  rw [hfactor]
  have hs0 := normSqY_nonneg x
  have ht0 := normSqZ_nonneg x
  have hpos1 : 0 < 24 * (normSqY x - normSqZ x) := by linarith
  have hpos2 : 0 < 1 + 8 * (normSqY x + normSqZ x) * (normSqY x - normSqZ x) ^ 2 := by
    have hnn : 0 ≤ 8 * (normSqY x + normSqZ x) * (normSqY x - normSqZ x) ^ 2 := by positivity
    linarith
  exact mul_pos hpos1 hpos2

private lemma ball_frontier_eq {R : ℝ} (_hR : 0 < R) :
    ∀ x ∈ frontier (Metric.ball (0 : ℝ^8) R), ‖x‖ = R := by
  intro x hx
  have hcl : x ∈ Metric.closedBall (0 : ℝ^8) R :=
    closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hx.1
  have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl
  have hnot : ¬ ‖x‖ < R := by
    intro hlt
    exact hx.2 (by rw [Metric.isOpen_ball.interior_eq]; simpa [Metric.mem_ball, dist_zero_right] using hlt)
  linarith

private lemma dirichlet_unique {R : ℝ} (hR : 0 < R) {u v : ℝ^8 → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall 0 R))
    (hv_cont : ContinuousOn v (Metric.closedBall 0 R))
    (hu_reg : ContDiffOn ℝ 2 u (Metric.ball 0 R))
    (hv_reg : ContDiffOn ℝ 2 v (Metric.ball 0 R))
    (hu_pde : ∀ x : ℝ^8, ‖x‖ < R → minGraphOp u x = 0)
    (hv_pde : ∀ x : ℝ^8, ‖x‖ < R → minGraphOp v x = 0)
    (hbdr : ∀ x : ℝ^8, ‖x‖ = R → u x = v x) :
    ∀ x : ℝ^8, ‖x‖ ≤ R → u x = v x := by
  have hcl_eq : closure (Metric.ball (0 : ℝ^8) R) = Metric.closedBall 0 R :=
    closure_ball (0 : ℝ^8) hR.ne'
  have hle : ∀ x ∈ closure (Metric.ball (0 : ℝ^8) R), u x ≤ v x :=
    minGraph_comparison Metric.isOpen_ball Metric.isBounded_ball
      (by rwa [hcl_eq]) (by rwa [hcl_eq]) hu_reg hv_reg
      (fun x hx => (hu_pde x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).ge)
      (fun x hx => (hv_pde x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).le)
      (fun x hx => (hbdr x (ball_frontier_eq hR x hx)).le)
  have hge : ∀ x ∈ closure (Metric.ball (0 : ℝ^8) R), v x ≤ u x :=
    minGraph_comparison Metric.isOpen_ball Metric.isBounded_ball
      (by rwa [hcl_eq]) (by rwa [hcl_eq]) hv_reg hu_reg
      (fun x hx => (hv_pde x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).ge)
      (fun x hx => (hu_pde x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).le)
      (fun x hx => (hbdr x (ball_frontier_eq hR x hx)).ge)
  intro x hx
  have hxcl : x ∈ closure (Metric.ball (0 : ℝ^8) R) := by
    rw [hcl_eq]; simpa [Metric.mem_closedBall, dist_zero_right] using hx
  exact le_antisymm (hle x hxcl) (hge x hxcl)

private lemma dirichlet_symmetries {R lam : ℝ} (hR : 0 < R) {u : ℝ^8 → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall 0 R))
    (hu_reg : ContDiffOn ℝ 2 u (Metric.ball 0 R))
    (hu_pde : ∀ x : ℝ^8, ‖x‖ < R → minGraphOp u x = 0)
    (hu_bdr : ∀ x : ℝ^8, ‖x‖ = R → u x = lam * (normSqY x - normSqZ x)) :
    (∀ x y : ℝ^8, ‖x‖ ≤ R → ‖y‖ ≤ R → normSqY x = normSqY y → normSqZ x = normSqZ y → u x = u y) ∧
    (∀ x : ℝ^8, ‖x‖ ≤ R → u (swap8 x) = -u x) := by
  constructor
  · intro x y hx _ hY hZ
    obtain ⟨T, hTxy, hTY, hTZ⟩ := exists_block_isometry x y hY hZ
    have hball : ∀ z : ℝ^8, ‖T z‖ = ‖z‖ := T.norm_map
    have hmap_cl : MapsTo T (Metric.closedBall 0 R) (Metric.closedBall 0 R) := fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right, hball] using hz
    have hmap_op : MapsTo T (Metric.ball 0 R) (Metric.ball 0 R) := fun z hz => by
      simpa [Metric.mem_ball, dist_zero_right, hball] using hz
    have hv_cont : ContinuousOn (u ∘ T) (Metric.closedBall 0 R) :=
      hu_cont.comp T.continuous.continuousOn hmap_cl
    have hv_reg : ContDiffOn ℝ 2 (u ∘ T) (Metric.ball 0 R) :=
      hu_reg.comp T.toContinuousLinearMap.contDiff.contDiffOn hmap_op
    have hv_pde : ∀ z : ℝ^8, ‖z‖ < R → minGraphOp (u ∘ T) z = 0 := fun z hz => by
      have hTz : T z ∈ Metric.ball (0 : ℝ^8) R := by
        simpa [Metric.mem_ball, dist_zero_right, hball] using hz
      rw [minGraphOp_comp_isometry T (hu_reg.contDiffAt (Metric.isOpen_ball.mem_nhds hTz))]
      exact hu_pde (T z) (by rwa [hball])
    have hv_bdr : ∀ z : ℝ^8, ‖z‖ = R → (u ∘ T) z = u z := fun z hz => by
      change u (T z) = u z
      rw [hu_bdr (T z) (by rwa [hball]), hu_bdr z hz, hTY z, hTZ z]
    have heq := dirichlet_unique hR hv_cont hu_cont hv_reg hu_reg hv_pde hu_pde hv_bdr x hx
    change u (T x) = u x at heq
    rw [hTxy] at heq
    exact heq.symm
  · intro x hx
    let T := swap8Equiv
    have hball : ∀ z : ℝ^8, ‖T z‖ = ‖z‖ := T.norm_map
    have hmap_cl : MapsTo T (Metric.closedBall 0 R) (Metric.closedBall 0 R) := fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right, hball] using hz
    have hmap_op : MapsTo T (Metric.ball 0 R) (Metric.ball 0 R) := fun z hz => by
      simpa [Metric.mem_ball, dist_zero_right, hball] using hz
    let v : ℝ^8 → ℝ := -(u ∘ T)
    have hv_cont : ContinuousOn v (Metric.closedBall 0 R) :=
      (hu_cont.comp T.continuous.continuousOn hmap_cl).neg
    have hv_reg : ContDiffOn ℝ 2 v (Metric.ball 0 R) :=
      (hu_reg.comp T.toContinuousLinearMap.contDiff.contDiffOn hmap_op).neg
    have hv_pde : ∀ z : ℝ^8, ‖z‖ < R → minGraphOp v z = 0 := fun z hz => by
      have hTz : T z ∈ Metric.ball (0 : ℝ^8) R := by
        simpa [Metric.mem_ball, dist_zero_right, hball] using hz
      dsimp [v]
      rw [minGraphOp_neg, minGraphOp_comp_isometry T
        (hu_reg.contDiffAt (Metric.isOpen_ball.mem_nhds hTz)),
        hu_pde (T z) (by rwa [hball]), neg_zero]
    have hv_bdr : ∀ z : ℝ^8, ‖z‖ = R → v z = u z := fun z hz => by
      change -(u (swap8 z)) = u z
      have hsn : ‖swap8 z‖ = R := (hball z).trans hz
      rw [hu_bdr (swap8 z) hsn, hu_bdr z hz,
        normSqY_swap8, normSqZ_swap8]
      ring
    have heq := dirichlet_unique hR hv_cont hu_cont hv_reg hu_reg hv_pde hu_pde hv_bdr x hx
    change -(u (swap8 x)) = u x at heq
    linarith

private lemma dirichlet_lip {R lam₁ lam₂ : ℝ} (hR : 0 < R) {u₁ u₂ : ℝ^8 → ℝ}
    (h1_cont : ContinuousOn u₁ (Metric.closedBall 0 R))
    (h2_cont : ContinuousOn u₂ (Metric.closedBall 0 R))
    (h1_reg : ContDiffOn ℝ 2 u₁ (Metric.ball 0 R))
    (h2_reg : ContDiffOn ℝ 2 u₂ (Metric.ball 0 R))
    (h1_pde : ∀ x : ℝ^8, ‖x‖ < R → minGraphOp u₁ x = 0)
    (h2_pde : ∀ x : ℝ^8, ‖x‖ < R → minGraphOp u₂ x = 0)
    (h1_bdr : ∀ x : ℝ^8, ‖x‖ = R → u₁ x = lam₁ * (normSqY x - normSqZ x))
    (h2_bdr : ∀ x : ℝ^8, ‖x‖ = R → u₂ x = lam₂ * (normSqY x - normSqZ x)) :
    ∀ x : ℝ^8, ‖x‖ ≤ R → |u₁ x - u₂ x| ≤ |lam₁ - lam₂| * R ^ 2 := by
  let M : ℝ := |lam₁ - lam₂| * R ^ 2
  have hcl_eq : closure (Metric.ball (0 : ℝ^8) R) = Metric.closedBall 0 R :=
    closure_ball (0 : ℝ^8) hR.ne'
  have hbdr_diff : ∀ x : ℝ^8, ‖x‖ = R → |u₁ x - u₂ x| ≤ M := fun x hx => by
    rw [h1_bdr x hx, h2_bdr x hx, ← sub_mul, abs_mul]
    have hdiff_le : |normSqY x - normSqZ x| ≤ R ^ 2 := by
      have hsum : normSqY x + normSqZ x = R ^ 2 := by
        rw [← normSq_eq_normSqY_add_normSqZ, hx]
      have hY := normSqY_nonneg x
      have hZ := normSqZ_nonneg x
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
  have hup : ∀ x ∈ closure (Metric.ball (0 : ℝ^8) R), u₁ x ≤ u₂ x + M :=
    minGraph_comparison Metric.isOpen_ball Metric.isBounded_ball
      (by rwa [hcl_eq]) ((by rwa [hcl_eq] : ContinuousOn u₂ _).add continuousOn_const)
      h1_reg (h2_reg.add contDiffOn_const)
      (fun x hx => (h1_pde x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).ge)
      (fun x hx => by
        rw [minGraphOp_add_const]
        exact (h2_pde x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).le)
      (fun x hx => by
        have h := (abs_le.mp (hbdr_diff x (ball_frontier_eq hR x hx))).2
        linarith)
  have hlo : ∀ x ∈ closure (Metric.ball (0 : ℝ^8) R), u₂ x ≤ u₁ x + M :=
    minGraph_comparison Metric.isOpen_ball Metric.isBounded_ball
      (by rwa [hcl_eq]) ((by rwa [hcl_eq] : ContinuousOn u₁ _).add continuousOn_const)
      h2_reg (h1_reg.add contDiffOn_const)
      (fun x hx => (h2_pde x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).ge)
      (fun x hx => by
        rw [minGraphOp_add_const]
        exact (h1_pde x (by simpa [Metric.mem_ball, dist_zero_right] using hx)).le)
      (fun x hx => by
        have h := (abs_le.mp (hbdr_diff x (ball_frontier_eq hR x hx))).1
        linarith)
  intro x hx
  have hxcl : x ∈ closure (Metric.ball (0 : ℝ^8) R) := by
    rw [hcl_eq]; simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rw [abs_le]
  exact ⟨by linarith [hlo x hxcl], by linarith [hup x hxcl]⟩

private lemma exists_normalized_dirichlet (h1 : H1) (R : ℝ) (hR : 1 < R) :
    ∃ (lam : ℝ) (u : ℝ^8 → ℝ),
      ContinuousOn u (Metric.closedBall 0 R) ∧
      ContDiffOn ℝ 2 u (Metric.ball 0 R) ∧
      (∀ x : ℝ^8, ‖x‖ < R → minGraphOp u x = 0) ∧
      (∀ x : ℝ^8, ‖x‖ = R → u x = lam * (normSqY x - normSqZ x)) ∧
      u (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = 1 := by
  have hR0 : 0 < R := by linarith
  choose sol hsol_cont hsol_reg hsol_pde hsol_bdr using fun lam => h1 R hR0 lam
  let p0 : ℝ^8 := EuclideanSpace.single (0 : Fin 8) (1 : ℝ)
  have hp0_norm : ‖p0‖ = 1 := by simp [p0]
  have hp0_le : ‖p0‖ ≤ R := by linarith
  let φ : ℝ → ℝ := fun lam => sol lam p0
  have hφ_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro lam ε hε
    refine ⟨ε / R ^ 2, div_pos hε (sq_pos_of_pos hR0), fun lam' hdist => ?_⟩
    have hlip := dirichlet_lip hR0 (hsol_cont lam') (hsol_cont lam) (hsol_reg lam') (hsol_reg lam)
      (hsol_pde lam') (hsol_pde lam) (hsol_bdr lam') (hsol_bdr lam) p0 hp0_le
    rw [Real.dist_eq] at hdist ⊢
    calc |sol lam' p0 - sol lam p0| ≤ |lam' - lam| * R ^ 2 := hlip
      _ < (ε / R ^ 2) * R ^ 2 := mul_lt_mul_of_pos_right hdist (sq_pos_of_pos hR0)
      _ = ε := div_mul_cancel₀ ε (sq_pos_of_pos hR0).ne'
  have hφ0 : φ 0 = 0 := by
    have h0 := dirichlet_unique hR0 (v := fun _ : ℝ^8 => (0 : ℝ))
      (hsol_cont 0) continuousOn_const (hsol_reg 0) contDiffOn_const
      (hsol_pde 0)
      (fun x _ => by
        simp only [minGraphOp]
        have h2 : iteratedFDeriv ℝ 2 (fun _ : ℝ^8 => (0 : ℝ)) x = 0 := by
          rw [iteratedFDeriv_const_of_ne (by norm_num)]
          rfl
        have hlap : (Δ (fun _ : ℝ^8 => (0 : ℝ))) x = 0 := by
          rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 8) ℝ)]
          simp [h2]
        rw [hlap, h2]
        simp)
      (fun x hx => by rw [hsol_bdr 0 x hx, zero_mul]) p0 hp0_le
    exact h0
  have hφR2 : 1 ≤ φ (R ^ 2) := by
    let U : Set (ℝ^8) := Metric.ball 0 R ∩ {x : ℝ^8 | normSqZ x < normSqY x}
    have hY_cont : Continuous normSqY := by
      unfold normSqY
      exact continuous_finsetSum _ fun i _ => ((EuclideanSpace.proj (⟨i.1, by omega⟩ : Fin 8)).continuous).pow 2
    have hZ_cont : Continuous normSqZ := by
      unfold normSqZ
      exact continuous_finsetSum _ fun i _ => ((EuclideanSpace.proj (⟨i.1 + 4, by omega⟩ : Fin 8)).continuous).pow 2
    have hU_open : IsOpen U := Metric.isOpen_ball.inter (isOpen_lt hZ_cont hY_cont)
    have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.inter_subset_left
    have hU_cl_sub : closure U ⊆ Metric.closedBall 0 R ∩ {x : ℝ^8 | normSqZ x ≤ normSqY x} :=
      closure_minimal (fun x hx => ⟨Metric.ball_subset_closedBall hx.1, show normSqZ x ≤ normSqY x from le_of_lt hx.2⟩)
        (Metric.isClosed_closedBall.inter (isClosed_le hZ_cont hY_cont))
    have hsym := dirichlet_symmetries hR0 (hsol_cont (R ^ 2)) (hsol_reg (R ^ 2))
      (hsol_pde (R ^ 2)) (hsol_bdr (R ^ 2))
    have hcmp := minGraph_comparison hU_open hU_bdd
      bdgW0_contDiff.continuous.continuousOn
      ((hsol_cont (R ^ 2)).mono (hU_cl_sub.trans Set.inter_subset_left))
      bdgW0_contDiff.contDiffOn
      ((hsol_reg (R ^ 2)).mono Set.inter_subset_left)
      (fun x hx => (bdgW0_minGraphOp_pos x hx.2).le)
      (fun x hx => (hsol_pde (R ^ 2) x (by simpa [Metric.mem_ball, dist_zero_right] using hx.1)).le)
      (fun x hx => by
        have hcl := hU_cl_sub hx.1
        have hnorm_le : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl.1
        have hZY_le : normSqZ x ≤ normSqY x := hcl.2
        have hnotU : x ∉ U := by
          have h2 := hx.2
          rwa [hU_open.interior_eq] at h2
        by_cases hnorm_eq : ‖x‖ = R
        · rw [hsol_bdr (R ^ 2) x hnorm_eq]
          have hsum : normSqY x + normSqZ x = R ^ 2 := by
            rw [← normSq_eq_normSqY_add_normSqZ, hnorm_eq]
          change normSqY x ^ 2 - normSqZ x ^ 2 ≤ R ^ 2 * (normSqY x - normSqZ x)
          nlinarith
        · have hnorm_lt : ‖x‖ < R := lt_of_le_of_ne hnorm_le hnorm_eq
          have hZY_eq : normSqZ x = normSqY x := by
            by_contra hne
            exact hnotU ⟨by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt,
              lt_of_le_of_ne hZY_le hne⟩
          have hW0_zero : bdgW0 x = 0 := by dsimp [bdgW0]; rw [hZY_eq, sub_self]
          have hswap_norm : ‖swap8 x‖ ≤ R := by
            have h := swap8Equiv.norm_map x
            change ‖swap8 x‖ = ‖x‖ at h
            linarith
          have hinv := hsym.1 (swap8 x) x hswap_norm hnorm_le
            (by rw [normSqY_swap8, hZY_eq]) (by rw [normSqZ_swap8, hZY_eq])
          have hanti := hsym.2 x hnorm_le
          linarith)
    have hp0_U : p0 ∈ U := by
      refine ⟨by simpa [Metric.mem_ball, dist_zero_right, hp0_norm] using hR, ?_⟩
      simp only [normSqY, normSqZ, p0, Fin.sum_univ_four]
      simp
    have hle := hcmp p0 (subset_closure hp0_U)
    have hW0_p0 : bdgW0 p0 = 1 := by
      simp only [bdgW0, normSqY, normSqZ, p0, Fin.sum_univ_four]
      simp
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (φ 0) (φ (R ^ 2)) := ⟨by linarith, hφR2⟩
  obtain ⟨lam, _, hlam⟩ := intermediate_value_Icc (sq_nonneg R) hφ_cont.continuousOn hmem
  exact ⟨lam, sol lam, hsol_cont lam, hsol_reg lam, hsol_pde lam, hsol_bdr lam, hlam⟩

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4 _hW
  choose lam u hu_cont hu_reg hu_pde hu_bdr hu_p0 using
    fun k : ℕ => exists_normalized_dirichlet h1 ((k : ℝ) + 2) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hloc_bd := h2 u lam hu_cont hu_reg hu_pde hu_bdr hu_p0
  obtain ⟨F, φ, hφ_mono, hF_reg, hF_pde, hconv⟩ := h3 u hu_reg hu_pde hloc_bd
  have hsym : ∀ k : ℕ,
      (∀ x y : ℝ^8, ‖x‖ ≤ (k : ℝ) + 2 → ‖y‖ ≤ (k : ℝ) + 2 →
        normSqY x = normSqY y → normSqZ x = normSqZ y → u k x = u k y) ∧
      (∀ x : ℝ^8, ‖x‖ ≤ (k : ℝ) + 2 → u k (swap8 x) = -u k x) :=
    fun k => dirichlet_symmetries (by positivity) (hu_cont k) (hu_reg k) (hu_pde k) (hu_bdr k)
  have hlarge : ∀ x : ℝ^8, ∀ᶠ k in atTop, ‖x‖ ≤ ((φ k : ℕ) : ℝ) + 2 := by
    intro x
    have hnat : Tendsto (fun k => ((φ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop
    filter_upwards [hnat.eventually_ge_atTop ‖x‖] with k hk
    linarith
  have hF_rad : ∀ x y : ℝ^8, normSqY x = normSqY y → normSqZ x = normSqZ y → F x = F y := by
    intro x y hY hZ
    have hev : (fun k => u (φ k) x) =ᶠ[atTop] (fun k => u (φ k) y) := by
      filter_upwards [hlarge x, hlarge y] with k hkx hky
      exact (hsym (φ k)).1 x y hkx hky hY hZ
    exact tendsto_nhds_unique (hconv x) ((hconv y).congr' hev.symm)
  have hF_swap : ∀ x : ℝ^8, F (swap8 x) = -F x := by
    intro x
    have hev : (fun k => u (φ k) (swap8 x)) =ᶠ[atTop] (fun k => -u (φ k) x) := by
      filter_upwards [hlarge x] with k hkx
      exact (hsym (φ k)).2 x hkx
    exact tendsto_nhds_unique (hconv (swap8 x)) (((hconv x).neg).congr' hev.symm)
  have hF_zero : F 0 = 0 := by
    have hs0 : swap8 (0 : ℝ^8) = 0 := by ext i; rfl
    have h := hF_swap 0
    rw [hs0] at h
    linarith
  have hF_p0 : F (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) = 1 := by
    have hc : Tendsto (fun k => u (φ k) (EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) atTop (𝓝 1) := by
      simp_rw [hu_p0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hconv (EuclideanSpace.single (0 : Fin 8) (1 : ℝ))) hc
  have hF_unb : ∀ M : ℝ, ∃ x : ℝ^8, M < F x := by
    intro M
    by_contra hbd
    push Not at hbd
    have habs : ∃ C : ℝ, ∀ x : ℝ^8, |F x| ≤ C := by
      refine ⟨max M 0, fun x => abs_le.mpr ⟨?_, le_trans (hbd x) (le_max_left _ _)⟩⟩
      have hs := hbd (swap8 x)
      rw [hF_swap x] at hs
      have hM0 : M ≤ max M 0 := le_max_left _ _
      linarith
    have hconst := h4 F hF_reg hF_pde habs (EuclideanSpace.single (0 : Fin 8) (1 : ℝ)) 0
    linarith
  exact ⟨F, hF_reg, hF_rad, hF_swap, hF_pde, hF_unb⟩

end OMA.R_DeGiorgi_DeGiorgi_ge_nine_R1_H1_R2_H1_R1_H2_R1
