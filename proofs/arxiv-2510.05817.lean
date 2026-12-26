import OMAStatements.S_arxiv_2510_05817

/-!
# Proof for arXiv:2510.05817 (Remark 13, Section 3.3)

We establish the existence of the Kazhdan-Lusztig bar involution and basis for every finite
Coxeter system `(W, S)` and prove that an element `w ∈ W` satisfies
`{x ∈ W | x ≥_L w} = {y ∈ W | ∃ a ∈ W, y = a * w ∧ ℓ(a * w) = ℓ(a) + ℓ(w)}`
if and only if `w` is the longest element of a standard parabolic subgroup of `W`.

## Proof outline

1. **Geometric representation (`section GeomRep`)**: Using Chebyshev polynomials of the second
   kind, we construct the Tits geometric representation `ρ : W →* GL(B → ℝ)` and prove the
   Positivity Theorem (`ρ(w) e_i > 0` iff `¬ IsRightDescent w i`), faithfulness, the 1-step
   exchange lemma, the positive root inversion set `InvRoot cs w`, the existence and properties
   of the longest element `w₀`, and the characterization of parabolic longest elements.
2. **Iwahori-Hecke algebra and KL basis (`section HeckeAndKL`)**: We prove left/right Hecke
   operator commutation, freeness of `HeckeAlgebra cs` with standard basis `{H_w}`, existence
   and uniqueness of the bar involution `bar` and Kazhdan-Lusztig basis `{kl w}` by
   length-stratified recursion, exact left/right simple KL multiplication formulas, right-descent
   monotonicity along `≤_L`, and the KL star-step lemma (`μ(s_t x, x) = 1`).
3. **Resolution of Remark 13 (`main_proof`)**: If `U_I \ U(w)` is nonempty for `I = R(w)`, a
   maximal-length element `z ∈ U_I \ U(w)` has a unique left ascent `t`, and the KL star-step
   lemma forces `s_t z = w₀`, yielding a simple root `e_{r₀} ∉ InvRoot w` such that
   `InvRoot z = Φ⁺ \ {e_{r₀}}`, contradicting `z ∉ U(w)`.
-/

namespace OMA_P_arxiv_2510_05817

open OMA.S_arxiv_2510_05817
open scoped Classical

section GeomRep

/-- The canonical symmetric bilinear form entry `B(e_i, e_j)` of the Coxeter matrix `M`. -/
noncomputable def bForm {B : Type} (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

lemma bForm_self {B : Type} (M : CoxeterMatrix B) (i : B) : bForm M i i = 1 := by
  simp [bForm]

lemma bForm_symm {B : Type} (M : CoxeterMatrix B) (i j : B) : bForm M i j = bForm M j i := by
  simp [bForm, M.symmetric i j]

/-- Bilinear pairing `B(u, v)` on `B → ℝ`. -/
noncomputable def bFormEval {B : Type} [Fintype B] (M : CoxeterMatrix B) (u v : B → ℝ) : ℝ :=
  ∑ i : B, ∑ j : B, bForm M i j * u i * v j

/-- Basis vector `e_i` in `B → ℝ`. -/
def eVec {B : Type} [DecidableEq B] (i : B) : B → ℝ := Pi.single i 1

lemma bFormEval_symm {B : Type} [Fintype B] (M : CoxeterMatrix B) (u v : B → ℝ) :
    bFormEval M u v = bFormEval M v u := by
  simp only [bFormEval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
    rw [bForm_symm]; ring

lemma bFormEval_eVec_left {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bFormEval M (eVec i) v = ∑ j : B, bForm M i j * v j := by
  simp [bFormEval, eVec, Pi.single_apply]

lemma bFormEval_eVec_eVec {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i j : B) :
    bFormEval M (eVec i) (eVec j) = bForm M i j := by
  rw [bFormEval_eVec_left]
  simp [eVec, Pi.single_apply]

lemma bFormEval_add_right {B : Type} [Fintype B] (M : CoxeterMatrix B) (u v₁ v₂ : B → ℝ) :
    bFormEval M u (v₁ + v₂) = bFormEval M u v₁ + bFormEval M u v₂ := by
  simp only [bFormEval, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma bFormEval_smul_right {B : Type} [Fintype B] (M : CoxeterMatrix B) (u v : B → ℝ) (c : ℝ) :
    bFormEval M u (c • v) = c * bFormEval M u v := by
  simp only [bFormEval, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma bFormEval_sub_right {B : Type} [Fintype B] (M : CoxeterMatrix B) (u v₁ v₂ : B → ℝ) :
    bFormEval M u (v₁ - v₂) = bFormEval M u v₁ - bFormEval M u v₂ := by
  rw [sub_eq_add_neg, bFormEval_add_right]
  have : bFormEval M u (-v₂) = -bFormEval M u v₂ := by
    simpa using bFormEval_smul_right M u v₂ (-1)
  linarith

/-- Reflection `σ_i` in the geometric representation of `M`. -/
noncomputable def geomReflFun {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : B → ℝ :=
  v - (2 * bFormEval M (eVec i) v) • eVec i

lemma geomReflFun_add {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) (u v : B → ℝ) :
    geomReflFun M i (u + v) = geomReflFun M i u + geomReflFun M i v := by
  ext k; simp [geomReflFun, bFormEval_add_right]; ring

lemma geomReflFun_smul {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) (c : ℝ) (v : B → ℝ) :
    geomReflFun M i (c • v) = c • geomReflFun M i v := by
  ext k; simp [geomReflFun, bFormEval_smul_right]; ring

lemma geomReflFun_apply_ne {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i k : B) (h : k ≠ i) (v : B → ℝ) :
    geomReflFun M i v k = v k := by
  simp [geomReflFun, eVec, Pi.single_eq_of_ne h]

lemma geomReflFun_eVec_self {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) :
    geomReflFun M i (eVec i) = -eVec i := by
  ext k; simp [geomReflFun, bFormEval_eVec_eVec, bForm_self]; ring

lemma geomReflFun_eVec_other {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i j : B) :
    geomReflFun M i (eVec j) = eVec j + (-2 * bForm M i j) • eVec i := by
  ext k; simp [geomReflFun, bFormEval_eVec_eVec]; ring

lemma geomReflFun_involutive {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    geomReflFun M i (geomReflFun M i v) = v := by
  ext k
  simp only [geomReflFun, bFormEval_sub_right, bFormEval_smul_right, bFormEval_eVec_eVec,
    bForm_self, mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma geomReflFun_preserves_bForm {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) (u v : B → ℝ) :
    bFormEval M (geomReflFun M i u) (geomReflFun M i v) = bFormEval M u v := by
  set α := 2 * bFormEval M (eVec i) u
  set β := 2 * bFormEval M (eVec i) v
  change bFormEval M (u - α • eVec i) (v - β • eVec i) = bFormEval M u v
  rw [bFormEval_sub_right, bFormEval_smul_right, bFormEval_symm M (u - α • eVec i) v,
    bFormEval_sub_right, bFormEval_smul_right, bFormEval_symm M (u - α • eVec i) (eVec i),
    bFormEval_sub_right, bFormEval_smul_right, bFormEval_eVec_eVec, bForm_self,
    bFormEval_symm M v u, bFormEval_symm M v (eVec i)]
  dsimp [α, β]; ring

/-- `σ_i` as a linear equivalence of `B → ℝ`. -/
noncomputable def geomRefl {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) : (B → ℝ) ≃ₗ[ℝ] (B → ℝ) :=
  { toFun := geomReflFun M i
    invFun := geomReflFun M i
    map_add' := geomReflFun_add M i
    map_smul' := geomReflFun_smul M i
    left_inv := geomReflFun_involutive M i
    right_inv := geomReflFun_involutive M i }

@[simp]
lemma geomRefl_apply {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    geomRefl M i v = geomReflFun M i v := rfl

/-- Chebyshev polynomial of the second kind evaluated at `c`. -/
def chebU (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => 2 * c * chebU c (k + 1) - chebU c k

lemma chebU_one (k : ℕ) : chebU 1 k = (k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | n + 2 =>
      rw [chebU, ih (n + 1) (by omega), ih n (by omega)]
      push_cast; ring

lemma chebU_cos (θ : ℝ) (k : ℕ) :
    chebU (Real.cos θ) k * Real.sin θ = Real.sin ((k : ℝ) * θ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [chebU]
    | 1 => simp [chebU]
    | n + 2 =>
      rw [chebU, sub_mul, mul_assoc, ih (n + 1) (by omega), ih n (by omega)]
      have h1 : Real.sin (((n + 2 : ℕ) : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ + θ) := by push_cast; ring_nf
      have h2 : Real.sin ((n : ℝ) * θ) =
          Real.sin (((n + 1 : ℕ) : ℝ) * θ - θ) := by push_cast; ring_nf
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring

lemma geomRefl_pair_comb {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i j : B) (a b : ℝ) :
    geomRefl M j (a • eVec i + b • eVec j) =
      a • eVec i + (2 * (-bForm M i j) * a - b) • eVec j := by
  rw [map_add, map_smul, map_smul, geomRefl_apply, geomRefl_apply,
    geomReflFun_eVec_other, geomReflFun_eVec_self, bForm_symm M j i]
  ext k; simp; ring

lemma geomRefl_pair_comb' {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i j : B) (a b : ℝ) :
    geomRefl M i (a • eVec i + b • eVec j) =
      (2 * (-bForm M i j) * b - a) • eVec i + b • eVec j := by
  have := geomRefl_pair_comb M j i b a
  rw [bForm_symm M j i, add_comm (b • eVec j)] at this
  simpa [add_comm] using this

lemma geomRefl_pow_eVec {B : Type} [Fintype B] [DecidableEq B]
    (M : CoxeterMatrix B) (i j : B) (k : ℕ) :
    ((geomRefl M i * geomRefl M j) ^ k) (eVec i) =
      chebU (-bForm M i j) (2 * k + 1) • eVec i + chebU (-bForm M i j) (2 * k) • eVec j := by
  induction k with
  | zero => simp [chebU]
  | succ k ih =>
    rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ih,
      geomRefl_pair_comb, geomRefl_pair_comb']
    have h1 : 2 * (-bForm M i j) * chebU (-bForm M i j) (2 * k + 1) -
        chebU (-bForm M i j) (2 * k) = chebU (-bForm M i j) (2 * k + 2) := by
      simp [chebU]
    have h2 : 2 * (-bForm M i j) * chebU (-bForm M i j) (2 * k + 2) -
        chebU (-bForm M i j) (2 * k + 1) = chebU (-bForm M i j) (2 * k + 3) := by
      simp [chebU]
    rw [h1, h2]
    have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
    have e2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [e1, e2]

lemma geomRefl_isLiftable {B : Type} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B) :
    M.IsLiftable (fun i => geomRefl M i) := by
  intro i j
  by_cases h0 : M i j = 0
  · rw [h0, pow_zero]
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one]
    ext v k
    exact congrFun (geomReflFun_involutive M i v) k
  have hm2 : 2 ≤ M i j := by
    have h1 := M.off_diagonal i j hij
    omega
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ hm_pos]
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have hc : -bForm M i j = Real.cos θ := by simp [bForm, h0, θ, m]
  have hU2m : chebU (Real.cos θ) (2 * m) = 0 := by
    have h := chebU_cos θ (2 * m)
    have harg : ((2 * m : ℕ) : ℝ) * θ = 2 * Real.pi := by
      dsimp [θ]; push_cast; field_simp
    rw [harg, Real.sin_two_pi] at h
    exact (mul_eq_zero.mp h).resolve_right hsin_ne
  have hU2m1 : chebU (Real.cos θ) (2 * m + 1) = 1 := by
    have h := chebU_cos θ (2 * m + 1)
    have harg : ((2 * m + 1 : ℕ) : ℝ) * θ = θ + 2 * Real.pi := by
      dsimp [θ]; push_cast; field_simp; ring
    rw [harg, Real.sin_add_two_pi] at h
    exact mul_right_cancel₀ hsin_ne (by simpa using h)
  have he_i : ((geomRefl M i * geomRefl M j) ^ m) (eVec i) = eVec i := by
    rw [geomRefl_pow_eVec, hc, hU2m1, hU2m]
    simp
  have he_j_rev : ((geomRefl M j * geomRefl M i) ^ m) (eVec j) = eVec j := by
    rw [geomRefl_pow_eVec, bForm_symm M j i, hc, hU2m1, hU2m]
    simp
  have hinv_pair : (geomRefl M i * geomRefl M j) * (geomRefl M j * geomRefl M i) = 1 := by
    ext v k
    change (geomRefl M i (geomRefl M j (geomRefl M j (geomRefl M i v)))) k = v k
    simp only [geomRefl_apply, geomReflFun_involutive]
  have hpow_inv :
      ((geomRefl M i * geomRefl M j) ^ m) * ((geomRefl M j * geomRefl M i) ^ m) = 1 := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, pow_succ']
      calc
        ((geomRefl M i * geomRefl M j) ^ r * (geomRefl M i * geomRefl M j)) *
            ((geomRefl M j * geomRefl M i) * (geomRefl M j * geomRefl M i) ^ r)
          = (geomRefl M i * geomRefl M j) ^ r *
              ((geomRefl M i * geomRefl M j) * (geomRefl M j * geomRefl M i)) *
              (geomRefl M j * geomRefl M i) ^ r := by simp [mul_assoc]
        _ = (geomRefl M i * geomRefl M j) ^ r * (geomRefl M j * geomRefl M i) ^ r := by
            rw [hinv_pair, mul_one]
        _ = 1 := ih
  have he_j : ((geomRefl M i * geomRefl M j) ^ m) (eVec j) = eVec j := by
    have := congrArg (fun f : (B → ℝ) ≃ₗ[ℝ] (B → ℝ) => f (eVec j)) hpow_inv
    rw [LinearEquiv.mul_apply, he_j_rev] at this
    simpa using this
  ext v k
  change (((geomRefl M i * geomRefl M j) ^ m) v) k = v k
  set c := Real.cos θ
  set d := 1 - c ^ 2
  have hd_pos : 0 < d := by
    dsimp [d, c]
    have := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_pos_of_pos hsin_pos]
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  set bi := bFormEval M (eVec i) v
  set bj := bFormEval M (eVec j) v
  set a := (bi + c * bj) / d
  set b := (c * bi + bj) / d
  set u := v - a • eVec i - b • eVec j
  have hui : bFormEval M (eVec i) u = 0 := by
    dsimp [u]
    rw [bFormEval_sub_right, bFormEval_sub_right, bFormEval_smul_right, bFormEval_smul_right,
      bFormEval_eVec_eVec, bFormEval_eVec_eVec, bForm_self]
    have hbij : bForm M i j = -c := by linarith [hc]
    rw [hbij]
    have hd_ne' : 1 - c ^ 2 ≠ 0 := hd_ne
    dsimp [a, b, bi, bj, d]
    field_simp [hd_ne']; ring
  have huj : bFormEval M (eVec j) u = 0 := by
    dsimp [u]
    rw [bFormEval_sub_right, bFormEval_sub_right, bFormEval_smul_right, bFormEval_smul_right,
      bFormEval_eVec_eVec, bFormEval_eVec_eVec, bForm_self, bForm_symm M j i]
    have hbij : bForm M i j = -c := by linarith [hc]
    rw [hbij]
    have hd_ne' : 1 - c ^ 2 ≠ 0 := hd_ne
    dsimp [a, b, bi, bj, d]
    field_simp [hd_ne']; ring
  have hu_j : geomRefl M j u = u := by
    rw [geomRefl_apply, geomReflFun, huj, mul_zero, zero_smul, sub_zero]
  have hu_i : geomRefl M i u = u := by
    rw [geomRefl_apply, geomReflFun, hui, mul_zero, zero_smul, sub_zero]
  have hfix_u : ∀ r : ℕ, ((geomRefl M i * geomRefl M j) ^ r) u = u := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', LinearEquiv.mul_apply, LinearEquiv.mul_apply, ihr, hu_j, hu_i]
  have hv_eq : v = a • eVec i + b • eVec j + u := by dsimp [u]; abel
  conv_lhs => rw [hv_eq]
  rw [map_add, map_add, map_smul, map_smul, he_i, he_j, hfix_u m, ← hv_eq]

/-- The geometric representation `ρ : W →* ((B → ℝ) ≃ₗ[ℝ] (B → ℝ))`. -/
noncomputable def geomRep {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : W →* ((B → ℝ) ≃ₗ[ℝ] (B → ℝ)) :=
  cs.lift ⟨fun i => geomRefl M i, geomRefl_isLiftable M⟩

@[simp]
lemma geomRep_simple {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    geomRep cs (cs.simple i) = geomRefl M i :=
  cs.lift_apply_simple _ i

lemma geomRep_preserves_bForm {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (u v : B → ℝ) :
    bFormEval M (geomRep cs w u) (geomRep cs w v) = bFormEval M u v := by
  induction w using cs.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    simp only [map_mul, LinearEquiv.mul_apply, geomRep_simple, geomRefl_apply,
      geomReflFun_preserves_bForm, ih]

/-- Positive cone in `B → ℝ`: nonnegative coordinates, not identically zero. -/
def IsPosVec {B : Type} (v : B → ℝ) : Prop := (∀ k, 0 ≤ v k) ∧ ∃ k, 0 < v k

/-- Negative cone in `B → ℝ`: nonpositive coordinates, not identically zero. -/
def IsNegVec {B : Type} (v : B → ℝ) : Prop := IsPosVec (-v)

lemma isPosVec_eVec {B : Type} [DecidableEq B] (i : B) : IsPosVec (eVec i) := by
  refine ⟨fun k => ?_, i, by simp [eVec]⟩
  by_cases h : k = i <;> simp [eVec, h]

lemma isPosVec_add_smul {B : Type} {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  rcases lt_or_eq_of_le ha with ha' | rfl
  · obtain ⟨k, hk⟩ := hu.2
    exact ⟨k, add_pos_of_pos_of_nonneg (mul_pos ha' hk) (mul_nonneg hb (hv.1 k))⟩
  · have hb' : 0 < b := by linarith
    obtain ⟨k, hk⟩ := hv.2
    exact ⟨k, by simpa using mul_pos hb' hk⟩

lemma isPosVec_not_isNegVec {B : Type} {v : B → ℝ} (hp : IsPosVec v) (hn : IsNegVec v) : False := by
  obtain ⟨k, hk⟩ := hp.2
  have := hn.1 k
  simp only [Pi.neg_apply] at this
  linarith

lemma geomRep_alternatingWord_eVec {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i j : B) (k : ℕ) :
    geomRep cs (cs.wordProd (CoxeterSystem.alternatingWord i j k)) (eVec i) =
      if Even k then
        chebU (-bForm M i j) (k + 1) • eVec i + chebU (-bForm M i j) k • eVec j
      else
        chebU (-bForm M i j) k • eVec i + chebU (-bForm M i j) (k + 1) • eVec j := by
  induction k with
  | zero => simp [CoxeterSystem.alternatingWord, chebU]
  | succ k ih =>
    rw [CoxeterSystem.alternatingWord_succ', cs.wordProd_cons, map_mul, LinearEquiv.mul_apply, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_pos hk, if_pos hk, if_neg hk1, geomRep_simple, geomRefl_pair_comb]
      have : 2 * (-bForm M i j) * chebU (-bForm M i j) (k + 1) - chebU (-bForm M i j) k =
          chebU (-bForm M i j) (k + 2) := by simp [chebU]
      rw [this]
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      rw [if_neg hk, if_neg hk, if_pos hk1, geomRep_simple, geomRefl_pair_comb']
      have : 2 * (-bForm M i j) * chebU (-bForm M i j) (k + 1) - chebU (-bForm M i j) k =
          chebU (-bForm M i j) (k + 2) := by simp [chebU]
      rw [this]

lemma list_eq_alternatingWord_of_mem_pair {B : Type} :
    ∀ (ω : List B) {i j : B},
      i ≠ j →
      (∀ x ∈ ω, x = i ∨ x = j) →
      (∀ k (hk : k + 1 < ω.length), ω[k] ≠ ω[k + 1]) →
      (∀ ω', ω ≠ ω' ++ [i]) →
      ω = CoxeterSystem.alternatingWord i j ω.length := by
  intro ω
  induction ω using List.reverseRecOn with
  | nil => intro i j _ _ _ _; rfl
  | append_singleton ω a ih =>
    intro i j hij hmem hadj hlast
    have ha_ne_i : a ≠ i := fun h => hlast ω (by rw [h])
    have ha_eq_j : a = j := (hmem a (by simp)).resolve_left ha_ne_i
    subst a
    rw [List.length_append, List.length_singleton, CoxeterSystem.alternatingWord_succ,
      List.concat_eq_append]
    congr 1
    apply ih hij.symm
    · intro x hx
      exact (hmem x (List.mem_append_left _ hx)).symm
    · intro k hk
      have hk' : k + 1 < (ω ++ [j]).length := by simp; omega
      have h := hadj k hk'
      rw [List.getElem_append_left (by omega), List.getElem_append_left hk] at h
      exact h
    · intro ω' hω'
      subst hω'
      have hk : ω'.length + 1 < ((ω' ++ [j]) ++ [j]).length := by simp
      have h := hadj ω'.length hk
      have h1 : (ω' ++ [j] ++ [j])[ω'.length]'(by simp) = j := by
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by omega)]
        simp
      have h2 : (ω' ++ [j] ++ [j])[ω'.length + 1]'(by simp) = j := by
        rw [List.getElem_append_right (by simp)]
        simp
      exact h (h1.trans h2.symm)

lemma isReduced_no_adj_eq {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {ω : List B} (hω : cs.IsReduced ω)
    (k : ℕ) (hk : k + 1 < ω.length) : ω[k] ≠ ω[k + 1] := by
  intro heq
  set ω' := ω.take k ++ ω.drop (k + 2)
  have hprod : cs.wordProd ω' = cs.wordProd ω := by
    have hsplit : ω = ω.take k ++ [ω[k], ω[k + 1]] ++ ω.drop (k + 2) := by
      have h1 : ω.take (k + 2) = ω.take k ++ [ω[k], ω[k + 1]] := by
        rw [List.take_add]
        congr 1
        apply List.ext_getElem
        · simp; omega
        · intro r hr1 hr2
          simp only [List.getElem_take, List.getElem_drop]
          rcases r with _ | r
          · simp
          · rcases r with _ | r
            · simp
            · simp at hr2
      rw [← h1, List.take_append_drop]
    conv_rhs => rw [hsplit]
    simp only [ω', cs.wordProd_append, cs.wordProd_cons, cs.wordProd_nil, mul_one, heq,
      cs.simple_mul_simple_self]
  have hlen : ω'.length + 2 = ω.length := by
    dsimp [ω']
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  have hle : cs.length (cs.wordProd ω) ≤ ω'.length := by
    rw [← hprod]; exact cs.length_wordProd_le ω'
  have : ω.length ≤ ω'.length := hω.eq ▸ hle
  omega

lemma descendPair {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i j : B) :
    ∀ (n : ℕ) (w : W), cs.length w = n →
      ∃ (u : W) (ω : List B),
        w = u * cs.wordProd ω ∧
        cs.length w = cs.length u + ω.length ∧
        (∀ x ∈ ω, x = i ∨ x = j) ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen
    by_cases hi : cs.IsRightDescent w i
    · have hl : cs.length (w * cs.simple i) < n := by rw [← hlen]; exact hi
      obtain ⟨u, ω, hwu, hlu, hmem, hui, huj⟩ := ih _ hl (w * cs.simple i) rfl
      refine ⟨u, ω ++ [i], ?_, ?_, ?_, hui, huj⟩
      · rw [cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc, ← hwu,
          cs.simple_mul_simple_cancel_right]
      · have h1 := cs.isRightDescent_iff.mp hi
        rw [List.length_append, List.length_singleton, ← h1, hlu, add_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hmem x hx
        · left; simpa using hx
    · by_cases hj : cs.IsRightDescent w j
      · have hl : cs.length (w * cs.simple j) < n := by rw [← hlen]; exact hj
        obtain ⟨u, ω, hwu, hlu, hmem, hui, huj⟩ := ih _ hl (w * cs.simple j) rfl
        refine ⟨u, ω ++ [j], ?_, ?_, ?_, hui, huj⟩
        · rw [cs.wordProd_append, cs.wordProd_singleton, ← mul_assoc, ← hwu,
            cs.simple_mul_simple_cancel_right]
        · have h1 := cs.isRightDescent_iff.mp hj
          rw [List.length_append, List.length_singleton, ← h1, hlu, add_assoc]
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hmem x hx
          · right; simpa using hx
      · exact ⟨w, [], by simp, by simp, by simp, hi, hj⟩

lemma chebU_pair_pos {B : Type} (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    {k : ℕ} (hk : M i j = 0 ∨ k < M i j) :
    0 ≤ chebU (-bForm M i j) k ∧
      0 ≤ chebU (-bForm M i j) (k + 1) ∧
      0 < chebU (-bForm M i j) k + chebU (-bForm M i j) (k + 1) := by
  by_cases h0 : M i j = 0
  · have hc : -bForm M i j = 1 := by simp [bForm, h0]
    rw [hc, chebU_one, chebU_one]
    refine ⟨by positivity, by positivity, by positivity⟩
  · have hlt : k < M i j := hk.resolve_left h0
    have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hθ_pos : 0 < θ := div_pos Real.pi_pos hm_pos
    have hθ_lt : θ < Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hc : -bForm M i j = Real.cos θ := by simp [bForm, h0, θ, m]
    rw [hc]
    have hUk : 0 ≤ chebU (Real.cos θ) k := by
      have h := chebU_cos θ k
      have harg_nn : 0 ≤ (k : ℝ) * θ := by positivity
      have harg_le : (k : ℝ) * θ ≤ Real.pi := by
        dsimp [θ]
        rw [mul_div_assoc', div_le_iff₀ hm_pos]
        have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hlt
        nlinarith [Real.pi_pos]
      have hs : 0 ≤ Real.sin ((k : ℝ) * θ) := Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le
      nlinarith
    have hUk1 : 0 ≤ chebU (Real.cos θ) (k + 1) := by
      have h := chebU_cos θ (k + 1)
      have harg_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * θ := by positivity
      have harg_le : ((k + 1 : ℕ) : ℝ) * θ ≤ Real.pi := by
        dsimp [θ]
        rw [mul_div_assoc', div_le_iff₀ hm_pos]
        have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        nlinarith [Real.pi_pos]
      have hs : 0 ≤ Real.sin (((k + 1 : ℕ) : ℝ) * θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi harg_nn harg_le
      nlinarith
    refine ⟨hUk, hUk1, ?_⟩
    by_cases hk0 : k = 0
    · subst hk0; simp [chebU]
    · have harg_pos : 0 < (k : ℝ) * θ := mul_pos (by positivity) hθ_pos
      have harg_lt : (k : ℝ) * θ < Real.pi := by
        dsimp [θ]
        rw [mul_div_assoc', div_lt_iff₀ hm_pos]
        have : (k : ℝ) < (m : ℝ) := by exact_mod_cast hlt
        nlinarith [Real.pi_pos]
      have hs : 0 < Real.sin ((k : ℝ) * θ) := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      have h := chebU_cos θ k
      have hUk_pos : 0 < chebU (Real.cos θ) k := by nlinarith
      linarith

/-- Positivity Theorem (Humphreys §5.4): `¬ IsRightDescent w i → IsPosVec (ρ(w) e_i)`. -/
theorem geomRep_pos_of_not_isRightDescent {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W) (i : B), cs.length w = n → ¬ cs.IsRightDescent w i →
      IsPosVec (geomRep cs w (eVec i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i hlen hni
    by_cases hw : w = 1
    · subst hw; simpa using isPosVec_eVec i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, ω, hwu, hlu, hmem, hui, huj⟩ := descendPair cs i j n w hlen
      have hω_ne : ω ≠ [] := by
        intro hnil; subst hnil
        simp only [cs.wordProd_nil, mul_one] at hwu
        exact huj (hwu ▸ hj)
      have hulen : cs.length u < n := by
        have : 0 < ω.length := List.length_pos_iff.mpr hω_ne
        omega
      have hred : cs.IsReduced ω := by
        have h1 := cs.length_wordProd_le ω
        have h2 : cs.length w ≤ cs.length u + cs.length (cs.wordProd ω) := by
          rw [hwu]; exact cs.length_mul_le _ _
        unfold CoxeterSystem.IsReduced; omega
      have hlast : ∀ ω', ω ≠ ω' ++ [i] := by
        intro ω' hω'
        have hws : w * cs.simple i = u * cs.wordProd ω' := by
          rw [hwu, hω', cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
            cs.simple_mul_simple_cancel_right]
        have hle : cs.length (w * cs.simple i) ≤ cs.length u + ω'.length := by
          rw [hws]
          exact (cs.length_mul_le _ _).trans (Nat.add_le_add_left (cs.length_wordProd_le _) _)
        have hωlen : ω.length = ω'.length + 1 := by rw [hω']; simp
        have : cs.length (w * cs.simple i) < cs.length w := by omega
        exact hni this
      have halt : ω = CoxeterSystem.alternatingWord i j ω.length :=
        list_eq_alternatingWord_of_mem_pair ω hij hmem (isReduced_no_adj_eq cs hred) hlast
      have hk_bound : M i j = 0 ∨ ω.length < M i j := by
        by_cases h0 : M i j = 0
        · exact Or.inl h0
        · right
          have hle : ω.length ≤ M i j := by
            by_contra hgt
            push Not at hgt
            exact cs.not_isReduced_alternatingWord i j h0 hgt (halt ▸ hred)
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact hlt
          · exfalso
            have hm2 : 2 ≤ M i j := by have := M.off_diagonal i j hij; omega
            have hprod_eq : cs.wordProd ω =
                cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)) * cs.simple i := by
              rw [halt, heq]
              have hbr : cs.wordProd (CoxeterSystem.alternatingWord i j (M i j)) =
                  cs.wordProd (CoxeterSystem.alternatingWord j i (M i j)) := by
                simpa [CoxeterSystem.braidWord, M.symmetric j i] using cs.wordProd_braidWord_eq i j
              have hm_succ : M i j = (M i j - 1) + 1 := by omega
              rw [hbr]
              conv_lhs => rw [hm_succ]
              rw [CoxeterSystem.alternatingWord_succ, cs.wordProd_concat]
            have hws : w * cs.simple i =
                u * cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)) := by
              rw [hwu, hprod_eq, mul_assoc, cs.simple_mul_simple_cancel_right]
            have hle' : cs.length (w * cs.simple i) ≤ cs.length u + (M i j - 1) := by
              rw [hws]
              calc
                cs.length (u * cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)))
                  ≤ cs.length u +
                      cs.length (cs.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (CoxeterSystem.alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [CoxeterSystem.length_alternatingWord]
            have : cs.length (w * cs.simple i) < cs.length w := by omega
            exact hni this
      have hui_pos : IsPosVec (geomRep cs u (eVec i)) := ih _ hulen u i rfl hui
      have huj_pos : IsPosVec (geomRep cs u (eVec j)) := ih _ hulen u j rfl huj
      obtain ⟨hU0, hU1, hUsum⟩ := chebU_pair_pos M hij hk_bound
      rw [hwu, map_mul, LinearEquiv.mul_apply, halt, geomRep_alternatingWord_eVec]
      by_cases hev : Even ω.length
      · rw [if_pos hev, map_add, map_smul, map_smul]
        exact isPosVec_add_smul hui_pos huj_pos hU1 hU0 (by linarith)
      · rw [if_neg hev, map_add, map_smul, map_smul]
        exact isPosVec_add_smul hui_pos huj_pos hU0 hU1 hUsum

lemma geomRep_neg_of_isRightDescent {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : W} {i : B} (h : cs.IsRightDescent w i) :
    IsNegVec (geomRep cs w (eVec i)) := by
  have hni : ¬ cs.IsRightDescent (w * cs.simple i) i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
  have hpos := geomRep_pos_of_not_isRightDescent cs _ (w * cs.simple i) i rfl hni
  rw [map_mul, LinearEquiv.mul_apply, geomRep_simple, geomRefl_apply,
    geomReflFun_eVec_self, map_neg] at hpos
  exact hpos

lemma geomRep_pos_iff_not_isRightDescent {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (i : B) :
    IsPosVec (geomRep cs w (eVec i)) ↔ ¬ cs.IsRightDescent w i := by
  constructor
  · intro hp hd
    exact isPosVec_not_isNegVec hp (geomRep_neg_of_isRightDescent cs hd)
  · exact geomRep_pos_of_not_isRightDescent cs _ w i rfl

lemma geomRep_neg_iff_isRightDescent {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (i : B) :
    IsNegVec (geomRep cs w (eVec i)) ↔ cs.IsRightDescent w i := by
  constructor
  · intro hn
    by_contra hni
    exact isPosVec_not_isNegVec (geomRep_pos_of_not_isRightDescent cs _ w i rfl hni) hn
  · exact geomRep_neg_of_isRightDescent cs

lemma geomRep_injective {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Function.Injective (geomRep cs) := by
  intro x y hxy
  suffices h1 : x⁻¹ * y = 1 by
    calc x = x * (x⁻¹ * y) := by rw [h1, mul_one]
    _ = y := by group
  by_contra hne
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
  have hneg := geomRep_neg_of_isRightDescent cs hi
  have heq : geomRep cs (x⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, hxy, inv_mul_cancel]
  rw [heq] at hneg
  exact isPosVec_not_isNegVec (isPosVec_eVec i) hneg

/-- The set of positive roots in the geometric representation of `cs`. -/
def PhiPos {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Set (B → ℝ) :=
  {v | (∃ (x : W) (i : B), v = geomRep cs x (eVec i)) ∧ IsPosVec v}

lemma eVec_mem_phiPos {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) : eVec i ∈ PhiPos cs :=
  ⟨⟨1, i, by simp⟩, isPosVec_eVec i⟩

lemma root_isPosVec_or_isNegVec {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x : W) (i : B) :
    IsPosVec (geomRep cs x (eVec i)) ∨ IsNegVec (geomRep cs x (eVec i)) := by
  by_cases h : cs.IsRightDescent x i
  · exact Or.inr (geomRep_neg_of_isRightDescent cs h)
  · exact Or.inl (geomRep_pos_of_not_isRightDescent cs _ x i rfl h)

lemma bFormEval_root_self {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (x : W) (i : B) :
    bFormEval M (geomRep cs x (eVec i)) (geomRep cs x (eVec i)) = 1 := by
  rw [geomRep_preserves_bForm, bFormEval_eVec_eVec, bForm_self]

lemma geomRefl_mem_phiPos_of_ne {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {i : B} {v : B → ℝ}
    (hv : v ∈ PhiPos cs) (hne : v ≠ eVec i) :
    geomRefl M i v ∈ PhiPos cs := by
  obtain ⟨⟨x, k, rfl⟩, hpos⟩ := hv
  have hroot : ∃ (y : W) (m : B), geomRefl M i (geomRep cs x (eVec k)) = geomRep cs y (eVec m) :=
    ⟨cs.simple i * x, k, by rw [map_mul, LinearEquiv.mul_apply, geomRep_simple]⟩
  refine ⟨hroot, ?_⟩
  rcases root_isPosVec_or_isNegVec cs (cs.simple i * x) k with hp | hn
  · simpa [map_mul, LinearEquiv.mul_apply, geomRep_simple] using hp
  · exfalso
    have hneg : IsNegVec (geomRefl M i (geomRep cs x (eVec k))) := by
      simpa [map_mul, LinearEquiv.mul_apply, geomRep_simple] using hn
    have hzero : ∀ j : B, j ≠ i → geomRep cs x (eVec k) j = 0 := by
      intro j hji
      have h1 : 0 ≤ geomRep cs x (eVec k) j := hpos.1 j
      have h2 : 0 ≤ -(geomRefl M i (geomRep cs x (eVec k)) j) := hneg.1 j
      rw [geomRefl_apply, geomReflFun_apply_ne M i j hji] at h2
      linarith
    set c := geomRep cs x (eVec k) i
    have hvec : geomRep cs x (eVec k) = c • eVec i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [c, eVec]
      · rw [hzero j hji]; simp [eVec, Pi.single_eq_of_ne hji]
    have hc_pos : 0 < c := by
      obtain ⟨j, hj⟩ := hpos.2
      by_cases hji : j = i
      · subst hji; exact hj
      · rw [hzero j hji] at hj; exact absurd hj (lt_irrefl 0)
    have hnorm := bFormEval_root_self cs x k
    rw [hvec, bFormEval_smul_right, bFormEval_symm, bFormEval_smul_right,
      bFormEval_eVec_eVec, bForm_self] at hnorm
    have hc_eq : c = 1 := by nlinarith
    rw [hc_eq, one_smul] at hvec
    exact hne hvec

/-- Crucial 1-step exchange lemma: `¬ IsLeftDescent w i ∧ ¬ IsRightDescent w j ∧
IsRightDescent (s_i * w) j → s_i * w * s_j = w`. -/
lemma left_right_exchange {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : W} {i j : B}
    (_hL : ¬ cs.IsLeftDescent w i) (hR : ¬ cs.IsRightDescent w j)
    (hLR : cs.IsRightDescent (cs.simple i * w) j) :
    cs.simple i * w * cs.simple j = w := by
  have hv_pos : geomRep cs w (eVec j) ∈ PhiPos cs :=
    ⟨⟨w, j, rfl⟩, geomRep_pos_of_not_isRightDescent cs _ w j rfl hR⟩
  have hneg : IsNegVec (geomRefl M i (geomRep cs w (eVec j))) := by
    have := geomRep_neg_of_isRightDescent cs hLR
    simpa [map_mul, LinearEquiv.mul_apply, geomRep_simple] using this
  have hveq : geomRep cs w (eVec j) = eVec i := by
    by_contra hne
    exact isPosVec_not_isNegVec (geomRefl_mem_phiPos_of_ne cs hv_pos hne).2 hneg
  apply geomRep_injective cs
  ext u k
  have hstep : geomRep cs w (geomRefl M j u) = geomReflFun M i (geomRep cs w u) := by
    rw [geomRefl_apply, geomReflFun, map_sub, map_smul, hveq]
    have hB : bFormEval M (eVec j) u = bFormEval M (eVec i) (geomRep cs w u) := by
      rw [← geomRep_preserves_bForm cs w (eVec j) u, hveq]
    rw [hB]; rfl
  rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
    geomRep_simple, geomRep_simple, hstep, geomRefl_apply, geomReflFun_involutive]

/-- The set of positive roots sent to negative roots by `w`. -/
def InvRoot {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : Set (B → ℝ) :=
  {v | v ∈ PhiPos cs ∧ IsNegVec (geomRep cs w v)}

lemma invRoot_one {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : InvRoot cs 1 = ∅ := by
  ext v
  simp only [InvRoot, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hv hn
  simp only [map_one, LinearEquiv.coe_one, id_eq] at hn
  exact isPosVec_not_isNegVec hv.2 hn

lemma eVec_mem_invRoot_iff {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (i : B) :
    eVec i ∈ InvRoot cs w ↔ cs.IsRightDescent w i := by
  simp [InvRoot, eVec_mem_phiPos, geomRep_neg_iff_isRightDescent]

lemma invRoot_simple_mul_of_not_isLeftDescent {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : W} {i : B}
    (h : ¬ cs.IsLeftDescent w i) :
    InvRoot cs (cs.simple i * w) = insert (geomRep cs w⁻¹ (eVec i)) (InvRoot cs w) ∧
      geomRep cs w⁻¹ (eVec i) ∉ InvRoot cs w := by
  have hwinv : ¬ cs.IsRightDescent w⁻¹ i := by rwa [cs.isRightDescent_inv_iff]
  have hv0_pos : geomRep cs w⁻¹ (eVec i) ∈ PhiPos cs :=
    ⟨⟨w⁻¹, i, rfl⟩, geomRep_pos_of_not_isRightDescent cs _ w⁻¹ i rfl hwinv⟩
  have hnotmem : geomRep cs w⁻¹ (eVec i) ∉ InvRoot cs w := by
    intro hmem
    have hn := hmem.2
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at hn
    exact isPosVec_not_isNegVec (isPosVec_eVec i) hn
  refine ⟨?_, hnotmem⟩
  ext v
  simp only [Set.mem_insert_iff, InvRoot, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hv, hneg⟩
    by_cases hveq : v = geomRep cs w⁻¹ (eVec i)
    · exact Or.inl hveq
    · right
      refine ⟨hv, ?_⟩
      obtain ⟨⟨x, k, rfl⟩, _⟩ := hv
      rcases root_isPosVec_or_isNegVec cs (w * x) k with hp | hn
      · exfalso
        have hwx_pos : geomRep cs w (geomRep cs x (eVec k)) ∈ PhiPos cs :=
          ⟨⟨w * x, k, by rw [map_mul, LinearEquiv.mul_apply]⟩,
            by simpa [map_mul, LinearEquiv.mul_apply] using hp⟩
        have hwx_ne : geomRep cs w (geomRep cs x (eVec k)) ≠ eVec i := by
          intro heq
          apply hveq
          have := congrArg (geomRep cs w⁻¹) heq
          rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
          exact this
        have hpos' := (geomRefl_mem_phiPos_of_ne cs hwx_pos hwx_ne).2
        rw [map_mul, LinearEquiv.mul_apply, geomRep_simple] at hneg
        exact isPosVec_not_isNegVec hpos' hneg
      · simpa [map_mul, LinearEquiv.mul_apply] using hn
  · rintro (rfl | ⟨hv, hneg⟩)
    · refine ⟨hv0_pos, ?_⟩
      have hcalc : geomRep cs (cs.simple i * w) (geomRep cs w⁻¹ (eVec i)) = -eVec i := by
        rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel_right, geomRep_simple,
          geomRefl_apply, geomReflFun_eVec_self]
      rw [hcalc]
      show IsPosVec (- -eVec i)
      rw [neg_neg]
      exact isPosVec_eVec i
    · refine ⟨hv, ?_⟩
      obtain ⟨⟨x, k, rfl⟩, hpos⟩ := hv
      have hneg_pos : -geomRep cs w (geomRep cs x (eVec k)) ∈ PhiPos cs := by
        refine ⟨⟨w * x * cs.simple k, k, ?_⟩, hneg⟩
        rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply,
          geomRep_simple, geomRefl_apply, geomReflFun_eVec_self, map_neg, map_neg]
      have hneg_ne : -geomRep cs w (geomRep cs x (eVec k)) ≠ eVec i := by
        intro heq
        have h1 : geomRep cs x (eVec k) = -geomRep cs w⁻¹ (eVec i) := by
          have := congrArg (geomRep cs w⁻¹) heq
          rw [map_neg, ← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
          exact neg_eq_iff_eq_neg.mp this
        have : IsNegVec (geomRep cs x (eVec k)) := by
          rw [h1]; show IsPosVec (- -geomRep cs w⁻¹ (eVec i)); rw [neg_neg]; exact hv0_pos.2
        exact isPosVec_not_isNegVec hpos this
      have hpos' := (geomRefl_mem_phiPos_of_ne cs hneg_pos hneg_ne).2
      rw [map_neg] at hpos'
      simpa [IsNegVec, map_mul, LinearEquiv.mul_apply, geomRep_simple] using hpos'

lemma invRoot_subset_of_leftWeak {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w y a : W}
    (hy : y = a * w) (hl : cs.length (a * w) = cs.length a + cs.length w) :
    InvRoot cs w ⊆ InvRoot cs y := by
  subst hy
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced a
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hred' : cs.IsReduced ω := hred.drop 1
    have hlen_cons : cs.length (cs.simple i * cs.wordProd ω) = 1 + cs.length (cs.wordProd ω) := by
      rw [← cs.wordProd_cons, hred.eq, hred'.eq]; simp; omega
    have hle1 : cs.length (cs.wordProd ω * w) ≤ cs.length (cs.wordProd ω) + cs.length w :=
      cs.length_mul_le _ _
    have hle2 : cs.length (cs.simple i * (cs.wordProd ω * w)) ≤
        1 + cs.length (cs.wordProd ω * w) := by
      simpa [cs.length_simple] using cs.length_mul_le (cs.simple i) (cs.wordProd ω * w)
    rw [cs.wordProd_cons, mul_assoc] at hl
    have hl' : cs.length (cs.wordProd ω * w) = cs.length (cs.wordProd ω) + cs.length w := by
      omega
    have hnotL : ¬ cs.IsLeftDescent (cs.wordProd ω * w) i := by
      rw [cs.not_isLeftDescent_iff]; omega
    have hsub := ih hred' hl'
    rw [cs.wordProd_cons, mul_assoc, (invRoot_simple_mul_of_not_isLeftDescent cs hnotL).1]
    exact hsub.trans (Set.subset_insert _ _)

lemma invRoot_eq_iff_eq {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {x y : W} :
    InvRoot cs x = InvRoot cs y ↔ x = y := by
  constructor
  · intro heq
    suffices h1 : y * x⁻¹ = 1 by
      calc x = (y * x⁻¹)⁻¹ * y := by group
      _ = y := by rw [h1, inv_one, one_mul]
    by_contra hne
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hne
    have hneg := geomRep_neg_of_isRightDescent cs hi
    rcases root_isPosVec_or_isNegVec cs x⁻¹ i with hp | hn
    · have hu_pos : geomRep cs x⁻¹ (eVec i) ∈ PhiPos cs := ⟨⟨x⁻¹, i, rfl⟩, hp⟩
      have hu_y : geomRep cs x⁻¹ (eVec i) ∈ InvRoot cs y := by
        refine ⟨hu_pos, ?_⟩
        simpa [map_mul, LinearEquiv.mul_apply] using hneg
      rw [← heq] at hu_y
      have := hu_y.2
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
      exact isPosVec_not_isNegVec (isPosVec_eVec i) this
    · have hu_pos : -geomRep cs x⁻¹ (eVec i) ∈ PhiPos cs := by
        refine ⟨⟨x⁻¹ * cs.simple i, i, ?_⟩, hn⟩
        rw [map_mul, LinearEquiv.mul_apply, geomRep_simple, geomRefl_apply,
          geomReflFun_eVec_self, map_neg]
      have hu_x : -geomRep cs x⁻¹ (eVec i) ∈ InvRoot cs x := by
        refine ⟨hu_pos, ?_⟩
        rw [map_neg, ← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        show IsPosVec (- -eVec i); rw [neg_neg]; exact isPosVec_eVec i
      rw [heq] at hu_x
      have := hu_x.2
      rw [map_neg] at this
      have hpos_yx : IsPosVec (geomRep cs (y * x⁻¹) (eVec i)) := by
        simpa [IsNegVec, map_mul, LinearEquiv.mul_apply] using this
      exact isPosVec_not_isNegVec hpos_yx hneg
  · rintro rfl; rfl

lemma leftWeak_of_invRoot_subset {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w y : W), cs.length y = n → InvRoot cs w ⊆ InvRoot cs y →
      ∃ a : W, y = a * w ∧ cs.length (a * w) = cs.length a + cs.length w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w y hlen hsub
    by_cases hwy : y = w
    · subst hwy; exact ⟨1, by simp, by simp⟩
    · have hne : y * w⁻¹ ≠ 1 := fun h => hwy (by calc y = (y * w⁻¹) * w := by group
        _ = w := by rw [h, one_mul])
      obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
      have hi' : cs.IsRightDescent (w * y⁻¹) i := by
        have := cs.isRightDescent_inv_iff.mpr hi
        simpa [mul_inv_rev] using this
      have hneg_wy : IsNegVec (geomRep cs (w * y⁻¹) (eVec i)) :=
        geomRep_neg_of_isRightDescent cs hi'
      have hy_L : cs.IsLeftDescent y i := by
        rw [← cs.isRightDescent_inv_iff, ← geomRep_neg_iff_isRightDescent]
        rcases root_isPosVec_or_isNegVec cs y⁻¹ i with hp | hn
        · exfalso
          have hu_pos : geomRep cs y⁻¹ (eVec i) ∈ PhiPos cs := ⟨⟨y⁻¹, i, rfl⟩, hp⟩
          have hu_w : geomRep cs y⁻¹ (eVec i) ∈ InvRoot cs w := by
            refine ⟨hu_pos, ?_⟩
            simpa [map_mul, LinearEquiv.mul_apply] using hneg_wy
          have hu_y := hsub hu_w
          have := hu_y.2
          rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
          exact isPosVec_not_isNegVec (isPosVec_eVec i) this
        · exact hn
      have hnotL : ¬ cs.IsLeftDescent (cs.simple i * y) i :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hy_L
      have hstep := (invRoot_simple_mul_of_not_isLeftDescent cs hnotL).1
      rw [cs.simple_mul_simple_cancel_left] at hstep
      have hsub' : InvRoot cs w ⊆ InvRoot cs (cs.simple i * y) := by
        intro v hv
        have hvy := hsub hv
        rw [hstep] at hvy
        rcases Set.mem_insert_iff.mp hvy with rfl | hmem
        · exfalso
          have hpos_v : IsPosVec (geomRep cs w (geomRep cs (cs.simple i * y)⁻¹ (eVec i))) := by
            rw [mul_inv_rev, cs.inv_simple, map_mul, LinearEquiv.mul_apply,
              geomRep_simple, geomRefl_apply, geomReflFun_eVec_self, map_neg, map_neg]
            simpa [IsNegVec, map_mul, LinearEquiv.mul_apply] using hneg_wy
          exact isPosVec_not_isNegVec hpos_v hv.2
        · exact hmem
      have hlt : cs.length (cs.simple i * y) < n := by rw [← hlen]; exact hy_L
      obtain ⟨a', ha', hla'⟩ := ih _ hlt w (cs.simple i * y) rfl hsub'
      refine ⟨cs.simple i * a', ?_, ?_⟩
      · calc y = cs.simple i * (cs.simple i * y) := by rw [cs.simple_mul_simple_cancel_left]
        _ = cs.simple i * (a' * w) := by rw [ha']
        _ = (cs.simple i * a') * w := by rw [mul_assoc]
      · have h1 := cs.isLeftDescent_iff.mp hy_L
        have h2 : cs.length (cs.simple i * a') ≤ 1 + cs.length a' := by
          simpa [cs.length_simple] using cs.length_mul_le (cs.simple i) a'
        have h3 : cs.length ((cs.simple i * a') * w) ≤
            cs.length (cs.simple i * a') + cs.length w := cs.length_mul_le _ _
        have h4 : (cs.simple i * a') * w = y := by
          rw [mul_assoc, ← ha', cs.simple_mul_simple_cancel_left]
        rw [h4] at h3 ⊢
        rw [← ha'] at hla'
        omega

lemma invRoot_subset_iff_leftWeak {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w y : W) :
    InvRoot cs w ⊆ InvRoot cs y ↔
      ∃ a : W, y = a * w ∧ cs.length (a * w) = cs.length a + cs.length w :=
  ⟨leftWeak_of_invRoot_subset cs _ w y rfl,
    fun ⟨_, hy, hl⟩ => invRoot_subset_of_leftWeak cs hy hl⟩

lemma exists_longest_element {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∃ w₀ : W, (∀ w : W, cs.length w ≤ cs.length w₀) ∧
      (∀ i : B, cs.IsLeftDescent w₀ i) ∧ (∀ i : B, cs.IsRightDescent w₀ i) ∧
      InvRoot cs w₀ = PhiPos cs := by
  obtain ⟨w₀, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset W) cs.length
    ⟨1, Finset.mem_univ 1⟩
  have hL : ∀ i : B, cs.IsLeftDescent w₀ i := by
    intro i
    have hle := hmax (cs.simple i * w₀) (Finset.mem_univ _)
    exact lt_of_le_of_ne hle (cs.length_simple_mul_ne w₀ i)
  have hR : ∀ i : B, cs.IsRightDescent w₀ i := by
    intro i
    have hle := hmax (w₀ * cs.simple i) (Finset.mem_univ _)
    exact lt_of_le_of_ne hle (cs.length_mul_simple_ne w₀ i)
  have hPhi : InvRoot cs w₀ = PhiPos cs := by
    apply Set.Subset.antisymm (fun _ h => h.1)
    intro v hv
    refine ⟨hv, ?_⟩
    have hv_sum : v = ∑ k : B, v k • eVec k := by
      ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
    rw [hv_sum, map_sum]
    have hall : ∀ k : B, IsNegVec (geomRep cs w₀ (eVec k)) := fun k =>
      geomRep_neg_of_isRightDescent cs (hR k)
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg fun k _ => ?_
      have h1 : 0 ≤ v k := hv.2.1 k
      have h2 : 0 ≤ -(geomRep cs w₀ (eVec k) j) := (hall k).1 j
      nlinarith
    · obtain ⟨k₀, hk₀⟩ := hv.2.2
      obtain ⟨j₀, hj₀⟩ := (hall k₀).2
      refine ⟨j₀, ?_⟩
      simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]
      have hterm : 0 < -(v k₀ * geomRep cs w₀ (eVec k₀) j₀) := by
        have : 0 < -(geomRep cs w₀ (eVec k₀) j₀) := hj₀
        nlinarith
      exact Finset.sum_pos' (fun k _ => by
        have h1 : 0 ≤ v k := hv.2.1 k
        have h2 : 0 ≤ -(geomRep cs w₀ (eVec k) j₀) := (hall k).1 j₀
        nlinarith) ⟨k₀, Finset.mem_univ k₀, hterm⟩
  exact ⟨w₀, fun w => hmax w (Finset.mem_univ w), hL, hR, hPhi⟩

lemma longest_maps_simple_neg {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w₀ : W}
    (hR : ∀ i : B, cs.IsRightDescent w₀ i) (hPhi : InvRoot cs w₀ = PhiPos cs) (t : B) :
    ∃ r₀ : B, geomRep cs w₀ (eVec r₀) = -eVec t := by
  have hw₀_inv : w₀⁻¹ = w₀ := by
    rw [← invRoot_eq_iff_eq cs, hPhi]
    apply Set.Subset.antisymm (fun _ h => h.1)
    intro v hv
    refine ⟨hv, ?_⟩
    have hv_sum : v = ∑ k : B, v k • eVec k := by
      ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
    rw [hv_sum, map_sum]
    have hL : ∀ k : B, cs.IsRightDescent w₀⁻¹ k := by
      intro k; rw [cs.isRightDescent_inv_iff]
      have : cs.length (cs.simple k * w₀) < cs.length w₀ := by
        by_contra h
        have hsub := invRoot_simple_mul_of_not_isLeftDescent cs h
        have hmem : geomRep cs w₀⁻¹ (eVec k) ∈ PhiPos cs :=
          ⟨⟨w₀⁻¹, k, rfl⟩, geomRep_pos_of_not_isRightDescent cs _ w₀⁻¹ k rfl
            (by rwa [cs.isRightDescent_inv_iff])⟩
        exact hsub.2 (hPhi.symm ▸ hmem)
      exact this
    have hall : ∀ k : B, IsNegVec (geomRep cs w₀⁻¹ (eVec k)) := fun k =>
      geomRep_neg_of_isRightDescent cs (hL k)
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_nonneg fun k _ => by
        have h1 : 0 ≤ v k := hv.2.1 k
        have h2 : 0 ≤ -(geomRep cs w₀⁻¹ (eVec k) j) := (hall k).1 j
        nlinarith
    · obtain ⟨k₀, hk₀⟩ := hv.2.2
      obtain ⟨j₀, hj₀⟩ := (hall k₀).2
      refine ⟨j₀, ?_⟩
      simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_pos' (fun k _ => by
          have h1 : 0 ≤ v k := hv.2.1 k
          have h2 : 0 ≤ -(geomRep cs w₀⁻¹ (eVec k) j₀) := (hall k).1 j₀
          nlinarith)
        ⟨k₀, Finset.mem_univ k₀, by
          have : 0 < -(geomRep cs w₀⁻¹ (eVec k₀) j₀) := hj₀
          nlinarith⟩
  set v₀ := -geomRep cs w₀ (eVec t)
  have hv₀_pos : IsPosVec v₀ := geomRep_neg_of_isRightDescent cs (hR t)
  have hv₀_img : geomRep cs w₀ v₀ = -eVec t := by
    dsimp [v₀]
    rw [map_neg, ← LinearEquiv.mul_apply, ← map_mul]
    have : w₀ * w₀ = 1 := by nth_rw 1 [← hw₀_inv]; exact inv_mul_cancel w₀
    rw [this, map_one, LinearEquiv.coe_one, id_eq]
  obtain ⟨r₀, hr₀⟩ := hv₀_pos.2
  refine ⟨r₀, ?_⟩
  have hsum : ∑ k : B, v₀ k • geomRep cs w₀ (eVec k) = -eVec t := by
    rw [← hv₀_img]
    have hv_sum : v₀ = ∑ k : B, v₀ k • eVec k := by
      ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv_sum, map_sum]
    simp
  have hall : ∀ k : B, IsNegVec (geomRep cs w₀ (eVec k)) := fun k =>
    geomRep_neg_of_isRightDescent cs (hR k)
  have hzero : ∀ j : B, j ≠ t → geomRep cs w₀ (eVec r₀) j = 0 := by
    intro j hjt
    have hcoord := congrFun hsum j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hcoord
    rw [eVec, Pi.single_eq_of_ne hjt, neg_zero] at hcoord
    have hneg_all : ∀ k ∈ (Finset.univ : Finset B), 0 ≤ -(v₀ k * geomRep cs w₀ (eVec k) j) := by
      intro k _
      have h1 : 0 ≤ v₀ k := hv₀_pos.1 k
      have h2 : 0 ≤ -(geomRep cs w₀ (eVec k) j) := (hall k).1 j
      nlinarith
    have hsum_zero : ∑ k : B, -(v₀ k * geomRep cs w₀ (eVec k) j) = 0 := by
      rw [Finset.sum_neg_distrib, hcoord, neg_zero]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg hneg_all).mp hsum_zero r₀ (Finset.mem_univ r₀)
    have : v₀ r₀ * geomRep cs w₀ (eVec r₀) j = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hr₀)
  set c := -(geomRep cs w₀ (eVec r₀) t)
  have hvec : geomRep cs w₀ (eVec r₀) = (-c) • eVec t := by
    ext j
    by_cases hjt : j = t
    · subst hjt; simp [c, eVec]
    · rw [hzero j hjt]; simp [eVec, Pi.single_eq_of_ne hjt]
  have hc_pos : 0 < c := by
    obtain ⟨j, hj⟩ := (hall r₀).2
    by_cases hjt : j = t
    · subst hjt; exact hj
    · have : geomRep cs w₀ (eVec r₀) j = 0 := hzero j hjt
      simp only [Pi.neg_apply, this, neg_zero] at hj
      exact absurd hj (lt_irrefl 0)
  have hnorm := bFormEval_root_self cs w₀ r₀
  rw [hvec, bFormEval_smul_right, bFormEval_symm, bFormEval_smul_right,
    bFormEval_eVec_eVec, bForm_self] at hnorm
  have hc_eq : c = 1 := by nlinarith
  rw [hc_eq] at hvec
  simpa using hvec

lemma parabolic_preserves_outside_coord {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {I : Set B} {y : W}
    (hy : y ∈ parabolicSubgroup cs I) (v : B → ℝ) {j : B} (hj : j ∉ I) :
    geomRep cs y v j = v j := by
  induction hy using Subgroup.closure_induction generalizing v with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [geomRep_simple, geomRefl_apply, geomReflFun_apply_ne M i j (fun heq => hj (heq ▸ hi))]
  | one => simp
  | mul x₁ x₂ _ _ ih₁ ih₂ =>
    rw [map_mul, LinearEquiv.mul_apply, ih₁, ih₂]
  | inv x _ ih =>
    have := ih (geomRep cs x⁻¹ v)
    rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      LinearEquiv.coe_one, id_eq] at this
    exact this.symm

lemma isParabolicLongest_rightDescents {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {I : Set B} {w : W}
    (hw : w ∈ parabolicSubgroup cs I)
    (hmax : ∀ y ∈ parabolicSubgroup cs I, cs.length y ≤ cs.length w) :
    ∀ i : B, cs.IsRightDescent w i ↔ i ∈ I := by
  intro i
  constructor
  · intro hR
    by_contra hi
    have hneg := geomRep_neg_of_isRightDescent cs hR
    have hcoord := parabolic_preserves_outside_coord cs hw (eVec i) hi
    have h1 : 0 ≤ -(geomRep cs w (eVec i) i) := hneg.1 i
    rw [hcoord] at h1
    simp [eVec] at h1
    linarith
  · intro hi
    have hmem : w * cs.simple i ∈ parabolicSubgroup cs I :=
      Subgroup.mul_mem _ hw (Subgroup.subset_closure ⟨i, hi, rfl⟩)
    exact lt_of_le_of_ne (hmax _ hmem) (cs.length_mul_simple_ne w i)

lemma parabolicLongest_of_leftWeak_eq_rightDescents {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)
    (heq : ∀ y : W, (∀ i : B, cs.IsRightDescent w i → cs.IsRightDescent y i) →
      InvRoot cs w ⊆ InvRoot cs y) :
    IsParabolicLongest cs w := by
  set I : Set B := {i : B | cs.IsRightDescent w i}
  have hnonempty : (Finset.univ.filter fun y : W => y ∈ parabolicSubgroup cs I).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, Subgroup.one_mem _⟩⟩
  obtain ⟨wI, hwI_f, hmax⟩ := Finset.exists_max_image _ cs.length hnonempty
  have hwI : wI ∈ parabolicSubgroup cs I := (Finset.mem_filter.mp hwI_f).2
  have hmax' : ∀ y ∈ parabolicSubgroup cs I, cs.length y ≤ cs.length wI := fun y hy =>
    hmax y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  have hwI_R : ∀ i : B, cs.IsRightDescent w i → cs.IsRightDescent wI i := fun i hi =>
    (isParabolicLongest_rightDescents cs hwI hmax' i).mpr hi
  have hsub1 : InvRoot cs w ⊆ InvRoot cs wI := heq wI hwI_R
  -- Conversely, every positive root in InvRoot cs wI has support inside I, hence is in InvRoot w.
  have hsub2 : InvRoot cs wI ⊆ InvRoot cs w := by
    intro v hv
    refine ⟨hv.1, ?_⟩
    have hv_zero : ∀ j : B, j ∉ I → v j = 0 := by
      intro j hj
      have hcoord := parabolic_preserves_outside_coord cs hwI v hj
      have h1 : 0 ≤ v j := hv.1.2.1 j
      have h2 : 0 ≤ -(geomRep cs wI v j) := hv.2.1 j
      rw [hcoord] at h2
      linarith
    have hv_sum : v = ∑ k : B, v k • eVec k := by
      ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
    rw [hv_sum, map_sum]
    have hall : ∀ k : B, k ∈ I → IsNegVec (geomRep cs w (eVec k)) := fun k hk =>
      geomRep_neg_of_isRightDescent cs hk
    refine ⟨fun j => ?_, ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_nonneg fun k _ => ?_
      by_cases hk : k ∈ I
      · have h1 : 0 ≤ v k := hv.1.2.1 k
        have h2 : 0 ≤ -(geomRep cs w (eVec k) j) := (hall k hk).1 j
        nlinarith
      · rw [hv_zero k hk, zero_mul, neg_zero]
    · obtain ⟨k₀, hk₀⟩ := hv.1.2.2
      have hk₀I : k₀ ∈ I := by
        by_contra h
        rw [hv_zero k₀ h] at hk₀; exact lt_irrefl 0 hk₀
      obtain ⟨j₀, hj₀⟩ := (hall k₀ hk₀I).2
      refine ⟨j₀, ?_⟩
      simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
      · by_cases hk : k ∈ I
        · have h1 : 0 ≤ v k := hv.1.2.1 k
          have h2 : 0 ≤ -(geomRep cs w (eVec k) j₀) := (hall k hk).1 j₀
          nlinarith
        · rw [hv_zero k hk, zero_mul, neg_zero]
      · have : 0 < -(geomRep cs w (eVec k₀) j₀) := hj₀
        nlinarith
  have hw_eq : w = wI := (invRoot_eq_iff_eq cs).mp (Set.Subset.antisymm hsub1 hsub2)
  exact ⟨I, hw_eq ▸ hwI, hw_eq ▸ hmax'⟩

end GeomRep

section HeckeAndKL

open LaurentPolynomial

noncomputable local instance heckeAlgebraRing {B W : Type*} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : Ring (HeckeAlgebra cs) :=
  { (HeckeAlgebra cs).toSemiring with
    neg := fun h => ⟨-h.1, by
      have h1 := (HeckeAlgebra cs).smul_mem h.2 (-1 : LaurentPolynomial ℤ)
      have h2 : (-1 : LaurentPolynomial ℤ) • h.1 = -h.1 := by ext x; simp
      rwa [h2] at h1⟩
    sub := fun h₁ h₂ => ⟨h₁.1 - h₂.1, by
      have h1 := (HeckeAlgebra cs).smul_mem h₂.2 (-1 : LaurentPolynomial ℤ)
      have h2 : (-1 : LaurentPolynomial ℤ) • h₂.1 = -h₂.1 := by ext x; simp
      rw [h2] at h1
      have hsub : h₁.1 - h₂.1 = h₁.1 + -h₂.1 := sub_eq_add_neg h₁.1 h₂.1
      rw [hsub]
      exact (HeckeAlgebra cs).add_mem h₁.2 h1⟩
    sub_eq_add_neg := fun h₁ h₂ => Subtype.ext (sub_eq_add_neg h₁.1 h₂.1)
    neg_add_cancel := fun h => Subtype.ext (neg_add_cancel h.1)
    zsmul := fun n h => ⟨n • h.1, by
      have h1 := (HeckeAlgebra cs).smul_mem h.2 (n : LaurentPolynomial ℤ)
      have h2 : (n : LaurentPolynomial ℤ) • h.1 = n • h.1 := by
        ext x; simp [Int.cast_smul_eq_zsmul]
      rwa [h2] at h1⟩
    zsmul_zero' := fun h => Subtype.ext (zero_zsmul h.1)
    zsmul_succ' := fun n h => Subtype.ext (by
      change ((n.succ : ℤ) • h.1) = ((n : ℤ) • h.1) + h.1
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
    zsmul_neg' := fun n h => Subtype.ext (by
      change (Int.negSucc n : ℤ) • h.1 = -(((n.succ : ℤ) • h.1))
      rw [show (Int.negSucc n : ℤ) = -(n.succ : ℤ) by omega]
      exact neg_zsmul h.1 (n.succ : ℤ)) }

lemma isLeftDescent_simple_mul_of_not {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} {i : B} (h : ¬ cs.IsLeftDescent w i) :
    cs.IsLeftDescent (cs.simple i * w) i :=
  (cs.isLeftDescent_iff_not_isLeftDescent_mul (w := cs.simple i * w)).mpr
    (by rwa [cs.simple_mul_simple_cancel_left])

lemma isRightDescent_mul_simple_of_not {B W : Type} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {w : W} {j : B} (h : ¬ cs.IsRightDescent w j) :
    cs.IsRightDescent (w * cs.simple j) j :=
  (cs.isRightDescent_iff_not_isRightDescent_mul (w := w * cs.simple j)).mpr
    (by rwa [cs.simple_mul_simple_cancel_right])

lemma laurent_coeff_add (p q : LaurentPolynomial ℤ) (n : ℤ) :
    (p + q).coeff n = p.coeff n + q.coeff n := rfl

lemma laurent_coeff_sub (p q : LaurentPolynomial ℤ) (n : ℤ) :
    (p - q).coeff n = p.coeff n - q.coeff n := rfl

lemma laurent_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial ℤ) (n : ℤ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  rw [AddMonoidAlgebra.coeff_sum]
  simp

lemma laurent_coeff_C_mul (a : ℤ) (p : LaurentPolynomial ℤ) (n : ℤ) :
    (LaurentPolynomial.C a * p).coeff n = a * p.coeff n := by
  change (AddMonoidAlgebra.single 0 a * p).coeff n = a * p.coeff n
  rw [AddMonoidAlgebra.coeff_single_mul_apply]
  simp

/-- Shorthand for `v = T 1` in `ℤ[v, v⁻¹]`. -/
noncomputable abbrev vT : LaurentPolynomial ℤ := LaurentPolynomial.T 1

/-- Shorthand for `v⁻¹ = T (-1)` in `ℤ[v, v⁻¹]`. -/
noncomputable abbrev vInvT : LaurentPolynomial ℤ := LaurentPolynomial.T (-1)

lemma vT_mul_vInvT : vT * vInvT = (1 : LaurentPolynomial ℤ) := by
  rw [vT, vInvT, ← LaurentPolynomial.T_add]
  simp [LaurentPolynomial.T_zero]

lemma vInvT_mul_vT : vInvT * vT = (1 : LaurentPolynomial ℤ) := by
  rw [mul_comm, vT_mul_vInvT]

/-- Right Hecke operator `R_{s_j}` on `HeckeMod W`. -/
noncomputable def rightHeckeOp {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (j : B) :
    Module.End (LaurentPolynomial ℤ) (HeckeMod W) :=
  Finsupp.lsum (LaurentPolynomial ℤ) fun w : W =>
    LinearMap.toSpanSingleton (LaurentPolynomial ℤ) (HeckeMod W)
      (if cs.length (w * cs.simple j) > cs.length w then
        Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ)
      else
        Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ) +
          (vInvT - vT) • Finsupp.single w (1 : LaurentPolynomial ℤ))

lemma leftHeckeOp_single {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) (w : W) :
    leftHeckeOp cs i (Finsupp.single w (1 : LaurentPolynomial ℤ)) =
      if ¬ cs.IsLeftDescent w i then
        Finsupp.single (cs.simple i * w) (1 : LaurentPolynomial ℤ)
      else
        Finsupp.single (cs.simple i * w) (1 : LaurentPolynomial ℤ) +
          (vInvT - vT) • Finsupp.single w (1 : LaurentPolynomial ℤ) := by
  unfold leftHeckeOp
  simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  have hiff : cs.length (cs.simple i * w) > cs.length w ↔ ¬ cs.IsLeftDescent w i := by
    rw [cs.not_isLeftDescent_iff]
    constructor
    · intro h; exact (cs.length_simple_mul w i).resolve_right (by omega)
    · intro h; omega
  by_cases h : ¬ cs.IsLeftDescent w i
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hg => h (hiff.mp hg)), if_neg h]

lemma rightHeckeOp_single {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (j : B) (w : W) :
    rightHeckeOp cs j (Finsupp.single w (1 : LaurentPolynomial ℤ)) =
      if ¬ cs.IsRightDescent w j then
        Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ)
      else
        Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ) +
          (vInvT - vT) • Finsupp.single w (1 : LaurentPolynomial ℤ) := by
  unfold rightHeckeOp
  simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  have hiff : cs.length (w * cs.simple j) > cs.length w ↔ ¬ cs.IsRightDescent w j := by
    rw [cs.not_isRightDescent_iff]
    constructor
    · intro h; exact (cs.length_mul_simple w j).resolve_right (by omega)
    · intro h; omega
  by_cases h : ¬ cs.IsRightDescent w j
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun hg => h (hiff.mp hg)), if_neg h]

lemma left_right_exchange' {B W : Type} [Fintype B] [DecidableEq B] [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : W} {i j : B}
    (hL : ¬ cs.IsLeftDescent w i) (hR : ¬ cs.IsRightDescent w j)
    (hRL : cs.IsLeftDescent (w * cs.simple j) i) :
    cs.simple i * w * cs.simple j = w := by
  have h1 : ¬ cs.IsLeftDescent w⁻¹ j := by rwa [cs.isLeftDescent_inv_iff]
  have h2 : ¬ cs.IsRightDescent w⁻¹ i := by rwa [cs.isRightDescent_inv_iff]
  have h3 : cs.IsRightDescent (cs.simple j * w⁻¹) i := by
    have := cs.isRightDescent_inv_iff.mpr hRL
    simpa [mul_inv_rev] using this
  have heq := left_right_exchange cs h1 h2 h3
  have := congrArg (·⁻¹) heq
  simpa [mul_inv_rev, mul_assoc] using this

lemma leftHeckeOp_comm_rightHeckeOp {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i j : B) :
    leftHeckeOp cs i * rightHeckeOp cs j = rightHeckeOp cs j * leftHeckeOp cs i := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.End.mul_apply, Finsupp.lsingle_apply]
  by_cases hL : cs.IsLeftDescent w i <;> by_cases hR : cs.IsRightDescent w j
  · -- Both L and R descents
    have h1 := cs.isLeftDescent_iff.mp hL
    have h2 := cs.isRightDescent_iff.mp hR
    by_cases hLR : cs.IsRightDescent (cs.simple i * w) j
    · have hRL : cs.IsLeftDescent (w * cs.simple j) i := by
        have h3 := cs.isRightDescent_iff.mp hLR
        rw [cs.isLeftDescent_iff]
        have := cs.length_simple_mul (w * cs.simple j) i
        rw [← mul_assoc] at this ⊢
        omega
      rw [rightHeckeOp_single, if_neg (not_not.mpr hR), map_add, map_smul,
        leftHeckeOp_single, if_neg (not_not.mpr hRL),
        leftHeckeOp_single, if_neg (not_not.mpr hL), map_add, map_smul,
        rightHeckeOp_single, if_neg (not_not.mpr hLR),
        rightHeckeOp_single, if_neg (not_not.mpr hR), mul_assoc, smul_add, smul_add,
        add_assoc, add_assoc, add_left_comm ((vInvT - vT) •
          Finsupp.single (w * cs.simple j) (1 : LaurentPolynomial ℤ))]
    · have heq : cs.simple i * w = w * cs.simple j := by
        have hL' : ¬ cs.IsLeftDescent (cs.simple i * w) i :=
          cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hL
        have hLR' : cs.IsRightDescent (cs.simple i * (cs.simple i * w)) j := by
          rwa [cs.simple_mul_simple_cancel_left]
        have h := left_right_exchange cs hL' hLR hLR'
        rw [cs.simple_mul_simple_cancel_left] at h
        exact h.symm
      have hRL : ¬ cs.IsLeftDescent (w * cs.simple j) i := by
        rw [← heq]; exact cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hL
      rw [rightHeckeOp_single, if_neg (not_not.mpr hR), map_add, map_smul,
        leftHeckeOp_single, if_pos hRL,
        leftHeckeOp_single, if_neg (not_not.mpr hL), map_add, map_smul,
        rightHeckeOp_single, if_pos hLR, rightHeckeOp_single, if_neg (not_not.mpr hR),
        heq, cs.simple_mul_simple_cancel_right]
      rw [← heq, cs.simple_mul_simple_cancel_left, smul_add]
  · -- L descent, not R descent
    have h1 := cs.isLeftDescent_iff.mp hL
    have h2 := cs.not_isRightDescent_iff.mp hR
    have hLR : ¬ cs.IsRightDescent (cs.simple i * w) j := by
      intro hc
      have h3 := cs.isRightDescent_iff.mp hc
      have h4 := cs.length_simple_mul (w * cs.simple j) i
      rw [← mul_assoc] at h4
      omega
    have hRL : cs.IsLeftDescent (w * cs.simple j) i := by
      have h3 := cs.not_isRightDescent_iff.mp hLR
      rw [cs.isLeftDescent_iff, ← mul_assoc]
      omega
    rw [rightHeckeOp_single, if_pos hR, leftHeckeOp_single, if_neg (not_not.mpr hRL),
      leftHeckeOp_single, if_neg (not_not.mpr hL), map_add, map_smul,
      rightHeckeOp_single, if_pos hLR, rightHeckeOp_single, if_pos hR, mul_assoc]
  · -- Not L descent, R descent
    have h1 := cs.not_isLeftDescent_iff.mp hL
    have h2 := cs.isRightDescent_iff.mp hR
    have hRL : ¬ cs.IsLeftDescent (w * cs.simple j) i := by
      intro hc
      have h3 := cs.isLeftDescent_iff.mp hc
      have h4 := cs.length_mul_simple (cs.simple i * w) j
      rw [mul_assoc] at h4
      omega
    have hLR : cs.IsRightDescent (cs.simple i * w) j := by
      have h3 := cs.not_isLeftDescent_iff.mp hRL
      rw [cs.isRightDescent_iff, mul_assoc]
      omega
    rw [rightHeckeOp_single, if_neg (not_not.mpr hR), map_add, map_smul,
      leftHeckeOp_single, if_pos hRL, leftHeckeOp_single, if_pos hL,
      rightHeckeOp_single, if_neg (not_not.mpr hLR), mul_assoc]
  · -- Neither L nor R descent
    by_cases hLR : cs.IsRightDescent (cs.simple i * w) j
    · have heq := left_right_exchange cs hL hR hLR
      have hsw : cs.simple i * w = w * cs.simple j := by
        calc cs.simple i * w = (cs.simple i * w * cs.simple j) * cs.simple j := by
              rw [cs.simple_mul_simple_cancel_right]
          _ = w * cs.simple j := by rw [heq]
      have hRL : cs.IsLeftDescent (w * cs.simple j) i := by
        rw [← hsw]; exact isLeftDescent_simple_mul_of_not cs hL
      rw [rightHeckeOp_single, if_pos hR, leftHeckeOp_single, if_neg (not_not.mpr hRL),
        leftHeckeOp_single, if_pos hL, rightHeckeOp_single, if_neg (not_not.mpr hLR),
        ← hsw, cs.simple_mul_simple_cancel_left, hsw, cs.simple_mul_simple_cancel_right]
    · have hRL : ¬ cs.IsLeftDescent (w * cs.simple j) i := by
        intro hc
        have heq := left_right_exchange' cs hL hR hc
        have h1 := cs.not_isLeftDescent_iff.mp hL
        have h2 : cs.length (cs.simple i * w * cs.simple j) < cs.length (cs.simple i * w) := by
          rw [heq]; omega
        exact hLR h2
      rw [rightHeckeOp_single, if_pos hR, leftHeckeOp_single, if_pos hRL,
        leftHeckeOp_single, if_pos hL, rightHeckeOp_single, if_pos hLR, mul_assoc]

lemma leftHeckeOp_sq {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    leftHeckeOp cs i * leftHeckeOp cs i = 1 + (vInvT - vT) • leftHeckeOp cs i := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simp only [LinearMap.coe_comp, Function.comp_apply, Module.End.mul_apply, Finsupp.lsingle_apply,
    LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
  by_cases hL : cs.IsLeftDescent w i
  · have hL' : ¬ cs.IsLeftDescent (cs.simple i * w) i :=
      cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hL
    rw [leftHeckeOp_single, if_neg (not_not.mpr hL), map_add, map_smul,
      leftHeckeOp_single, if_pos hL', cs.simple_mul_simple_cancel_left,
      leftHeckeOp_single, if_neg (not_not.mpr hL), smul_add]
  · have hL' : cs.IsLeftDescent (cs.simple i * w) i :=
      isLeftDescent_simple_mul_of_not cs hL
    rw [leftHeckeOp_single, if_pos hL, leftHeckeOp_single, if_neg (not_not.mpr hL'),
      cs.simple_mul_simple_cancel_left]

lemma stdSimple_sq {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    stdSimple cs i * stdSimple cs i = 1 + (vInvT - vT) • stdSimple cs i := by
  apply Subtype.ext
  exact leftHeckeOp_sq cs i

/-- Explicit inverse `H_{s_i}⁻¹ = H_{s_i} + (v - v⁻¹) · 1` in `HeckeAlgebra cs`. -/
noncomputable def stdSimpleInv {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) : HeckeAlgebra cs :=
  stdSimple cs i + (vT - vInvT) • (1 : HeckeAlgebra cs)

lemma stdSimple_mul_inv {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    stdSimple cs i * stdSimpleInv cs i = 1 := by
  rw [stdSimpleInv, mul_add, stdSimple_sq, mul_smul_comm, mul_one]
  have : (vInvT - vT) • stdSimple cs i + (vT - vInvT) • stdSimple cs i = 0 := by
    rw [← add_smul, show (vInvT - vT) + (vT - vInvT) = 0 by ring, zero_smul]
  rw [add_assoc, this, add_zero]

lemma stdSimpleInv_mul {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    stdSimpleInv cs i * stdSimple cs i = 1 := by
  rw [stdSimpleInv, add_mul, stdSimple_sq, smul_mul_assoc, one_mul]
  have : (vInvT - vT) • stdSimple cs i + (vT - vInvT) • stdSimple cs i = 0 := by
    rw [← add_smul, show (vInvT - vT) + (vT - vInvT) = 0 by ring, zero_smul]
  rw [add_assoc, this, add_zero]

lemma hecke_comm_rightHeckeOp {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (h : HeckeAlgebra cs) (j : B) :
    h.1 * rightHeckeOp cs j = rightHeckeOp cs j * h.1 := by
  obtain ⟨f, hf⟩ := h
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact leftHeckeOp_comm_rightHeckeOp cs i j
  | algebraMap a =>
    ext m
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ ihx ihy =>
    rw [add_mul, mul_add, ihx, ihy]
  | mul x y _ _ ihx ihy =>
    rw [mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]

lemma heckeEvalOne_zero {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    heckeEvalOne cs 0 = 0 := rfl

lemma heckeEvalOne_add {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (h₁ h₂ : HeckeAlgebra cs) :
    heckeEvalOne cs (h₁ + h₂) = heckeEvalOne cs h₁ + heckeEvalOne cs h₂ := by
  simp [heckeEvalOne]

lemma heckeEvalOne_sub {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (h₁ h₂ : HeckeAlgebra cs) :
    heckeEvalOne cs (h₁ - h₂) = heckeEvalOne cs h₁ - heckeEvalOne cs h₂ :=
  LinearMap.sub_apply h₁.1 h₂.1 _

lemma heckeEvalOne_smul {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (a : LaurentPolynomial ℤ) (h : HeckeAlgebra cs) :
    heckeEvalOne cs (a • h) = a • heckeEvalOne cs h := by
  simp [heckeEvalOne]

lemma heckeEvalOne_sum {B W ι : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (s : Finset ι) (f : ι → HeckeAlgebra cs) :
    heckeEvalOne cs (∑ x ∈ s, f x) = ∑ x ∈ s, heckeEvalOne cs (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp [heckeEvalOne]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, heckeEvalOne_add, ih]

lemma heckeEvalOne_mul {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (h₁ h₂ : HeckeAlgebra cs) :
    heckeEvalOne cs (h₁ * h₂) = h₁.1 (heckeEvalOne cs h₂) := rfl

lemma heckeEvalOne_one {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    heckeEvalOne cs 1 = Finsupp.single 1 (1 : LaurentPolynomial ℤ) := rfl

lemma heckeEvalOne_injective {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    Function.Injective (heckeEvalOne cs) := by
  intro h₁ h₂ heq
  suffices h0 : ∀ h : HeckeAlgebra cs, heckeEvalOne cs h = 0 → h = 0 by
    have := h0 (h₁ - h₂) (by rw [heckeEvalOne_sub, heq, sub_self])
    exact sub_eq_zero.mp this
  intro h hh
  have hsingle : ∀ (n : ℕ) (w : W), cs.length w = n →
      h.1 (Finsupp.single w (1 : LaurentPolynomial ℤ)) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen
      by_cases hw : w = 1
      · subst hw; exact hh
      · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw
        have hlt : cs.length (w * cs.simple j) < n := by rw [← hlen]; exact hj
        have hnr : ¬ cs.IsRightDescent (w * cs.simple j) j :=
          cs.isRightDescent_iff_not_isRightDescent_mul.mp hj
        have hR : rightHeckeOp cs j (Finsupp.single (w * cs.simple j) 1) =
            Finsupp.single w 1 := by
          rw [rightHeckeOp_single, if_pos hnr, cs.simple_mul_simple_cancel_right]
        rw [← hR, ← Module.End.mul_apply, hecke_comm_rightHeckeOp cs h j, Module.End.mul_apply,
          ih _ hlt (w * cs.simple j) rfl, map_zero]
  apply Subtype.ext
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simpa using hsingle _ w rfl

lemma heckeEvalOne_surjective_single {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W), cs.length w = n →
      ∃ h : HeckeAlgebra cs, heckeEvalOne cs h = Finsupp.single w (1 : LaurentPolynomial ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen
    by_cases hw : w = 1
    · subst hw; exact ⟨1, rfl⟩
    · obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
      have hlt : cs.length (cs.simple i * w) < n := by rw [← hlen]; exact hi
      have hnl : ¬ cs.IsLeftDescent (cs.simple i * w) i :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
      obtain ⟨h', hh'⟩ := ih _ hlt (cs.simple i * w) rfl
      refine ⟨stdSimple cs i * h', ?_⟩
      rw [heckeEvalOne_mul, hh']
      change leftHeckeOp cs i (Finsupp.single (cs.simple i * w) 1) = Finsupp.single w 1
      rw [leftHeckeOp_single, if_pos hnl, cs.simple_mul_simple_cancel_left]

/-- Standard basis element `H_w ∈ HeckeAlgebra cs`. -/
noncomputable def stdBasis {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : HeckeAlgebra cs :=
  Classical.choose (heckeEvalOne_surjective_single cs _ w rfl)

@[simp]
lemma heckeEvalOne_stdBasis {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) :
    heckeEvalOne cs (stdBasis cs w) = Finsupp.single w (1 : LaurentPolynomial ℤ) :=
  Classical.choose_spec (heckeEvalOne_surjective_single cs _ w rfl)

lemma stdBasis_one {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : stdBasis cs 1 = 1 :=
  heckeEvalOne_injective cs (by simp [heckeEvalOne_one])

lemma stdBasis_simple {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    stdBasis cs (cs.simple i) = stdSimple cs i := by
  apply heckeEvalOne_injective cs
  rw [heckeEvalOne_stdBasis]
  change Finsupp.single (cs.simple i) 1 = leftHeckeOp cs i (Finsupp.single 1 1)
  rw [leftHeckeOp_single, if_pos (cs.not_isLeftDescent_one i), mul_one]

lemma stdSimple_mul_stdBasis {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) (w : W) :
    stdSimple cs i * stdBasis cs w =
      if ¬ cs.IsLeftDescent w i then
        stdBasis cs (cs.simple i * w)
      else
        stdBasis cs (cs.simple i * w) + (vInvT - vT) • stdBasis cs w := by
  apply heckeEvalOne_injective cs
  rw [heckeEvalOne_mul, heckeEvalOne_stdBasis]
  change leftHeckeOp cs i (Finsupp.single w 1) = _
  rw [leftHeckeOp_single]
  by_cases h : ¬ cs.IsLeftDescent w i
  · rw [if_pos h, if_pos h, heckeEvalOne_stdBasis]
  · rw [if_neg h, if_neg h, heckeEvalOne_add, heckeEvalOne_smul, heckeEvalOne_stdBasis,
      heckeEvalOne_stdBasis]

lemma stdBasis_mul_stdSimple {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) (j : B) :
    stdBasis cs w * stdSimple cs j =
      if ¬ cs.IsRightDescent w j then
        stdBasis cs (w * cs.simple j)
      else
        stdBasis cs (w * cs.simple j) + (vInvT - vT) • stdBasis cs w := by
  apply heckeEvalOne_injective cs
  have hs1 : heckeEvalOne cs (stdSimple cs j) = rightHeckeOp cs j (Finsupp.single 1 1) := by
    rw [← stdBasis_simple, heckeEvalOne_stdBasis, rightHeckeOp_single,
      if_pos (cs.not_isRightDescent_one j), one_mul]
  rw [heckeEvalOne_mul, hs1, ← Module.End.mul_apply, hecke_comm_rightHeckeOp,
    Module.End.mul_apply]
  change rightHeckeOp cs j (heckeEvalOne cs (stdBasis cs w)) = _
  rw [heckeEvalOne_stdBasis, rightHeckeOp_single]
  by_cases h : ¬ cs.IsRightDescent w j
  · rw [if_pos h, if_pos h, heckeEvalOne_stdBasis]
  · rw [if_neg h, if_neg h, heckeEvalOne_add, heckeEvalOne_smul, heckeEvalOne_stdBasis,
      heckeEvalOne_stdBasis]

lemma hecke_eq_sum_stdBasis {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (h : HeckeAlgebra cs) :
    h = ∑ w : W, (heckeEvalOne cs h w) • stdBasis cs w := by
  apply heckeEvalOne_injective cs
  rw [heckeEvalOne_sum]
  ext x
  simp [heckeEvalOne_smul]

lemma stdBasis_exists_inv {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W), cs.length w = n →
      ∃ g : HeckeAlgebra cs, stdBasis cs w * g = 1 ∧ g * stdBasis cs w = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen
    by_cases hw : w = 1
    · subst hw; exact ⟨1, by simp [stdBasis_one], by simp [stdBasis_one]⟩
    · obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
      have hlt : cs.length (cs.simple i * w) < n := by rw [← hlen]; exact hi
      have hnl : ¬ cs.IsLeftDescent (cs.simple i * w) i :=
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
      obtain ⟨g', hg1, hg2⟩ := ih _ hlt (cs.simple i * w) rfl
      have hprod : stdBasis cs w = stdSimple cs i * stdBasis cs (cs.simple i * w) := by
        rw [stdSimple_mul_stdBasis, if_pos hnl, cs.simple_mul_simple_cancel_left]
      refine ⟨g' * stdSimpleInv cs i, ?_, ?_⟩
      · rw [hprod, mul_assoc, ← mul_assoc (stdBasis cs _), hg1, one_mul, stdSimple_mul_inv]
      · rw [hprod, mul_assoc, ← mul_assoc (stdSimpleInv cs i), stdSimpleInv_mul, one_mul, hg2]

/-- Two-sided inverse `(H_w)⁻¹` in `HeckeAlgebra cs`. -/
noncomputable def stdBasisInv {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) : HeckeAlgebra cs :=
  Classical.choose (stdBasis_exists_inv cs _ w rfl)

lemma stdBasis_mul_inv {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) :
    stdBasis cs w * stdBasisInv cs w = 1 :=
  (Classical.choose_spec (stdBasis_exists_inv cs _ w rfl)).1

lemma stdBasisInv_mul {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) :
    stdBasisInv cs w * stdBasis cs w = 1 :=
  (Classical.choose_spec (stdBasis_exists_inv cs _ w rfl)).2

lemma stdBasisInv_unique {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {w : W} {g : HeckeAlgebra cs}
    (hg : stdBasis cs w * g = 1) : g = stdBasisInv cs w := by
  calc g = 1 * g := (one_mul g).symm
    _ = (stdBasisInv cs w * stdBasis cs w) * g := by rw [stdBasisInv_mul]
    _ = stdBasisInv cs w * (stdBasis cs w * g) := by rw [mul_assoc]
    _ = stdBasisInv cs w := by rw [hg, mul_one]

lemma stdBasisInv_one {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) : stdBasisInv cs 1 = 1 :=
  (stdBasisInv_unique cs (by simp [stdBasis_one])).symm

lemma stdBasisInv_simple {B W : Type} [Fintype B] [DecidableEq B] [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    stdBasisInv cs (cs.simple i) = stdSimpleInv cs i :=
  (stdBasisInv_unique cs (by rw [stdBasis_simple, stdSimple_mul_inv])).symm

/-- Constructive bar involution function on `HeckeAlgebra cs`: `H_w ↦ (H_{w⁻¹})⁻¹`, `v ↦ v⁻¹`. -/
noncomputable def barFun {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (h : HeckeAlgebra cs) : HeckeAlgebra cs :=
  ∑ w : W, (LaurentPolynomial.invert (heckeEvalOne cs h w)) • stdBasisInv cs w⁻¹

lemma barFun_add {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (h₁ h₂ : HeckeAlgebra cs) :
    barFun cs (h₁ + h₂) = barFun cs h₁ + barFun cs h₂ := by
  simp only [barFun, heckeEvalOne_add, Finsupp.add_apply, map_add, add_smul, Finset.sum_add_distrib]

lemma barFun_smul {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (a : LaurentPolynomial ℤ) (h : HeckeAlgebra cs) :
    barFun cs (a • h) = LaurentPolynomial.invert a • barFun cs h := by
  simp only [barFun, heckeEvalOne_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
    Finset.smul_sum, mul_smul]

lemma barFun_stdBasis {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W) :
    barFun cs (stdBasis cs w) = stdBasisInv cs w⁻¹ := by
  simp [barFun, Finsupp.single_apply]

lemma barFun_one {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    barFun cs 1 = 1 := by
  conv_lhs => rw [← stdBasis_one cs]
  rw [barFun_stdBasis, inv_one, stdBasisInv_one]

lemma barFun_stdSimple_mul_stdBasis {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (i : B) (w : W) :
    barFun cs (stdSimple cs i * stdBasis cs w) = stdSimpleInv cs i * barFun cs (stdBasis cs w) := by
  rw [stdSimple_mul_stdBasis, barFun_stdBasis]
  by_cases hL : ¬ cs.IsLeftDescent w i
  · rw [if_pos hL, barFun_stdBasis, mul_inv_rev, cs.inv_simple]
    have hR : ¬ cs.IsRightDescent w⁻¹ i := by rwa [cs.isRightDescent_inv_iff]
    have hmul : stdBasis cs (w⁻¹ * cs.simple i) = stdBasis cs w⁻¹ * stdSimple cs i := by
      rw [stdBasis_mul_stdSimple, if_pos hR]
    symm
    apply stdBasisInv_unique cs
    rw [hmul, mul_assoc, ← mul_assoc (stdSimple cs i), stdSimple_mul_inv, one_mul, stdBasis_mul_inv]
  · rw [if_neg hL, barFun_add, barFun_smul, barFun_stdBasis, barFun_stdBasis, mul_inv_rev,
      cs.inv_simple]
    have hL' : cs.IsLeftDescent w i := not_not.mp hL
    have hR : cs.IsRightDescent w⁻¹ i := cs.isRightDescent_inv_iff.mpr hL'
    have hR' : ¬ cs.IsRightDescent (w⁻¹ * cs.simple i) i :=
      cs.isRightDescent_iff_not_isRightDescent_mul.mp hR
    have hmul : stdBasis cs w⁻¹ = stdBasis cs (w⁻¹ * cs.simple i) * stdSimple cs i := by
      rw [stdBasis_mul_stdSimple, if_pos hR', cs.simple_mul_simple_cancel_right]
    have hinv_eq : stdBasisInv cs (w⁻¹ * cs.simple i) = stdSimple cs i * stdBasisInv cs w⁻¹ := by
      symm
      apply stdBasisInv_unique cs
      rw [← mul_assoc, ← hmul, stdBasis_mul_inv]
    have hinv_v : LaurentPolynomial.invert (vInvT - vT) = vT - vInvT := by
      simp [vT, vInvT]
    rw [hinv_eq, hinv_v, stdSimpleInv, add_mul, smul_mul_assoc, one_mul]

lemma barFun_stdSimple_mul {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (i : B) (h : HeckeAlgebra cs) :
    barFun cs (stdSimple cs i * h) = stdSimpleInv cs i * barFun cs h := by
  conv_lhs => rw [hecke_eq_sum_stdBasis cs h]
  conv_rhs => rw [hecke_eq_sum_stdBasis cs h]
  rw [Finset.mul_sum]
  have hsum : ∀ (s : Finset W) (f : W → HeckeAlgebra cs),
      barFun cs (∑ x ∈ s, f x) = ∑ x ∈ s, barFun cs (f x) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [barFun, heckeEvalOne]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, barFun_add, ih]
  rw [hsum, hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_smul_comm, barFun_smul, barFun_smul, barFun_stdSimple_mul_stdBasis, mul_smul_comm]

lemma barFun_mul {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (h₁ h₂ : HeckeAlgebra cs) :
    barFun cs (h₁ * h₂) = barFun cs h₁ * barFun cs h₂ := by
  obtain ⟨f, hf⟩ := h₁
  induction hf using Algebra.adjoin_induction generalizing h₂ with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    change barFun cs (stdSimple cs i * h₂) = barFun cs (stdSimple cs i) * barFun cs h₂
    rw [barFun_stdSimple_mul, ← stdBasis_simple, barFun_stdBasis, cs.inv_simple,
      stdBasisInv_simple]
  | algebraMap a =>
    have ha : (⟨algebraMap (LaurentPolynomial ℤ) _ a, Subalgebra.algebraMap_mem _ a⟩ :
        HeckeAlgebra cs) = a • 1 := by
      apply Subtype.ext; simp [Algebra.algebraMap_eq_smul_one]
    rw [ha, smul_mul_assoc, one_mul, barFun_smul, barFun_smul, barFun_one, smul_mul_assoc, one_mul]
  | add x y hx hy ihx ihy =>
    change barFun cs ((⟨x, hx⟩ + ⟨y, hy⟩) * h₂) =
      barFun cs (⟨x, hx⟩ + ⟨y, hy⟩) * barFun cs h₂
    rw [add_mul, barFun_add, barFun_add, add_mul, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change barFun cs ((⟨x, hx⟩ * ⟨y, hy⟩) * h₂) =
      barFun cs (⟨x, hx⟩ * ⟨y, hy⟩) * barFun cs h₂
    rw [mul_assoc, ihx (⟨y, hy⟩ * h₂), ihy h₂, ← mul_assoc, ← ihx ⟨y, hy⟩]

/-- The constructed bar involution `barAlg cs : HeckeAlgebra cs →+* HeckeAlgebra cs`. -/
noncomputable def barAlg {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    HeckeAlgebra cs →+* HeckeAlgebra cs where
  toFun := barFun cs
  map_one' := barFun_one cs
  map_mul' := barFun_mul cs
  map_zero' := by simp [barFun, heckeEvalOne]
  map_add' := barFun_add cs

lemma isBarInvolution_barAlg {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    IsBarInvolution cs (barAlg cs) := by
  refine ⟨fun a => ?_, fun i => ?_⟩
  · have ha : algebraMap (LaurentPolynomial ℤ) (HeckeAlgebra cs) a = a • 1 :=
      Algebra.algebraMap_eq_smul_one a
    have ha' : algebraMap (LaurentPolynomial ℤ) (HeckeAlgebra cs) (LaurentPolynomial.invert a) =
        LaurentPolynomial.invert a • 1 := Algebra.algebraMap_eq_smul_one _
    change barFun cs _ = _
    rw [ha, ha', barFun_smul, barFun_one]
  · have hb : barAlg cs (stdSimple cs i) = stdSimpleInv cs i := by
      change barFun cs (stdSimple cs i) = stdSimpleInv cs i
      rw [← stdBasis_simple, barFun_stdBasis, cs.inv_simple, stdBasisInv_simple]
    rw [hb]
    exact ⟨stdSimpleInv_mul cs i, stdSimple_mul_inv cs i⟩

lemma bar_eq_barAlg {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar) :
    bar = barAlg cs := by
  apply RingHom.ext
  intro h
  obtain ⟨f, hf⟩ := h
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    change bar (stdSimple cs i) = barAlg cs (stdSimple cs i)
    have h1 := (hbar.2 i).2
    have h2 := ((isBarInvolution_barAlg cs).2 i).1
    calc bar (stdSimple cs i) = 1 * bar (stdSimple cs i) := (one_mul _).symm
      _ = (barAlg cs (stdSimple cs i) * stdSimple cs i) * bar (stdSimple cs i) := by rw [h2]
      _ = barAlg cs (stdSimple cs i) * (stdSimple cs i * bar (stdSimple cs i)) := by rw [mul_assoc]
      _ = barAlg cs (stdSimple cs i) := by rw [h1, mul_one]
  | algebraMap a =>
    change bar (algebraMap _ _ a) = barAlg cs (algebraMap _ _ a)
    rw [hbar.1, (isBarInvolution_barAlg cs).1]
  | add x y hx hy ihx ihy =>
    change bar (⟨x, hx⟩ + ⟨y, hy⟩) = barAlg cs (⟨x, hx⟩ + ⟨y, hy⟩)
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change bar (⟨x, hx⟩ * ⟨y, hy⟩) = barAlg cs (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [map_mul, map_mul, ihx, ihy]

lemma bar_smul {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    (a : LaurentPolynomial ℤ) (h : HeckeAlgebra cs) :
    bar (a • h) = LaurentPolynomial.invert a • bar h := by
  rw [bar_eq_barAlg cs hbar]; exact barFun_smul cs a h

lemma bar_stdSimple {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar) (i : B) :
    bar (stdSimple cs i) = stdSimpleInv cs i := by
  rw [bar_eq_barAlg cs hbar]
  change barFun cs (stdSimple cs i) = stdSimpleInv cs i
  rw [← stdBasis_simple, barFun_stdBasis, cs.inv_simple, stdBasisInv_simple]

lemma bar_stdBasis_support {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar) :
    ∀ (n : ℕ) (w : W), cs.length w = n →
      heckeEvalOne cs (bar (stdBasis cs w)) w = 1 ∧
      ∀ x : W, cs.length w ≤ cs.length x → x ≠ w → heckeEvalOne cs (bar (stdBasis cs w)) x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen
    by_cases hw : w = 1
    · subst hw
      rw [stdBasis_one, bar.map_one, heckeEvalOne_one]
      exact ⟨by simp, fun x _ hne => by simp [Ne.symm hne]⟩
    · obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw
      set y := cs.simple i * w
      have hly : cs.length y + 1 = cs.length w := cs.isLeftDescent_iff.mp hi
      have hnl : ¬ cs.IsLeftDescent y i := cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
      have hstd : stdBasis cs w = stdSimple cs i * stdBasis cs y := by
        rw [stdSimple_mul_stdBasis, if_pos hnl, cs.simple_mul_simple_cancel_left]
      have hby := ih _ (by omega) y rfl
      have hbar_w : bar (stdBasis cs w) =
          (stdSimple cs i + (vT - vInvT) • (1 : HeckeAlgebra cs)) * bar (stdBasis cs y) := by
        rw [hstd, map_mul, bar_stdSimple cs hbar, stdSimpleInv]
      have hexp : bar (stdBasis cs w) =
          ∑ u : W, (heckeEvalOne cs (bar (stdBasis cs y)) u) •
            (stdSimple cs i * stdBasis cs u + (vT - vInvT) • stdBasis cs u) := by
        rw [hbar_w]
        conv_lhs => rw [hecke_eq_sum_stdBasis cs (bar (stdBasis cs y))]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [mul_smul_comm, add_mul, smul_mul_assoc, one_mul]
      have hcoeff : ∀ x : W, cs.length w ≤ cs.length x →
          heckeEvalOne cs (bar (stdBasis cs w)) x = if x = w then 1 else 0 := by
        intro x hlx
        rw [hexp, heckeEvalOne_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
          Finsupp.smul_apply, smul_eq_mul]
        have hterm : ∀ u : W,
            heckeEvalOne cs (bar (stdBasis cs y)) u *
              heckeEvalOne cs (stdSimple cs i * stdBasis cs u + (vT - vInvT) • stdBasis cs u) x =
            if u = y ∧ x = w then 1 else 0 := by
          intro u
          by_cases huy : u = y
          · subst huy
            rw [hby.1, one_mul, stdSimple_mul_stdBasis, if_pos hnl,
              cs.simple_mul_simple_cancel_left, heckeEvalOne_add, heckeEvalOne_smul,
              heckeEvalOne_stdBasis, heckeEvalOne_stdBasis, Finsupp.add_apply, Finsupp.smul_apply,
              smul_eq_mul]
            have hxy : y ≠ x := fun h => by subst h; omega
            simp [Finsupp.single_apply, hxy, eq_comm]
          · by_cases hlu : cs.length y ≤ cs.length u
            · rw [hby.2 u hlu huy, zero_mul, if_neg (fun h => huy h.1)]
            · have hlult : cs.length u < cs.length y := by omega
              have hux : u ≠ x := fun h => by subst h; omega
              have hsiu_lt : cs.length (cs.simple i * u) < cs.length x := by
                have := cs.length_simple_mul u i; omega
              have hsiux : cs.simple i * u ≠ x := fun h => by subst h; omega
              rw [if_neg (fun h => huy h.1), stdSimple_mul_stdBasis]
              by_cases hLu : ¬ cs.IsLeftDescent u i
              · rw [if_pos hLu, heckeEvalOne_add, heckeEvalOne_smul, heckeEvalOne_stdBasis,
                  heckeEvalOne_stdBasis, Finsupp.add_apply, Finsupp.smul_apply]
                simp [hsiux, hux]
              · rw [if_neg hLu, heckeEvalOne_add, heckeEvalOne_add, heckeEvalOne_smul,
                  heckeEvalOne_smul, heckeEvalOne_stdBasis, heckeEvalOne_stdBasis,
                  Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
                simp [hsiux, hux]
        simp_rw [hterm]
        by_cases hxw : x = w <;> simp [hxw]
      exact ⟨by simpa using hcoeff w le_rfl, fun x hlx hne => by simpa [hne] using hcoeff x hlx⟩

lemma bar_stdBasis_cov_coeff {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {x : W} {t : B} (ht : cs.IsLeftDescent x t) :
    heckeEvalOne cs (bar (stdBasis cs x)) (cs.simple t * x) = vT - vInvT := by
  set z := cs.simple t * x
  have hlz : cs.length z + 1 = cs.length x := cs.isLeftDescent_iff.mp ht
  have hnl : ¬ cs.IsLeftDescent z t := cs.isLeftDescent_iff_not_isLeftDescent_mul.mp ht
  have hstd : stdBasis cs x = stdSimple cs t * stdBasis cs z := by
    rw [stdSimple_mul_stdBasis, if_pos hnl, cs.simple_mul_simple_cancel_left]
  have hbz := bar_stdBasis_support cs hbar _ z rfl
  have hexp : bar (stdBasis cs x) =
      ∑ u : W, (heckeEvalOne cs (bar (stdBasis cs z)) u) •
        (stdSimple cs t * stdBasis cs u + (vT - vInvT) • stdBasis cs u) := by
    rw [hstd, map_mul, bar_stdSimple cs hbar, stdSimpleInv]
    conv_lhs => rw [hecke_eq_sum_stdBasis cs (bar (stdBasis cs z))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_smul_comm, add_mul, smul_mul_assoc, one_mul]
  rw [hexp, heckeEvalOne_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
    Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ u : W,
      heckeEvalOne cs (bar (stdBasis cs z)) u *
        heckeEvalOne cs (stdSimple cs t * stdBasis cs u + (vT - vInvT) • stdBasis cs u) z =
      if u = z then vT - vInvT else 0 := by
    intro u
    by_cases huz : u = z
    · subst huz
      rw [if_pos rfl, hbz.1, one_mul, stdSimple_mul_stdBasis, if_pos hnl,
        cs.simple_mul_simple_cancel_left, heckeEvalOne_add, heckeEvalOne_smul,
        heckeEvalOne_stdBasis, heckeEvalOne_stdBasis, Finsupp.add_apply, Finsupp.smul_apply,
        smul_eq_mul]
      have hxz : x ≠ z := fun h => by rw [h] at hlz; omega
      simp [hxz]
    · rw [if_neg huz]
      by_cases hlu : cs.length z ≤ cs.length u
      · rw [hbz.2 u hlu huz, zero_mul]
      · have hlult : cs.length u < cs.length z := by omega
        have hstu : cs.simple t * u ≠ z := by
          intro h
          have : u = x := by
            calc u = cs.simple t * (cs.simple t * u) := by rw [cs.simple_mul_simple_cancel_left]
              _ = cs.simple t * z := by rw [h]
              _ = x := cs.simple_mul_simple_cancel_left t
          subst this; omega
        rw [stdSimple_mul_stdBasis]
        by_cases hLu : ¬ cs.IsLeftDescent u t
        · rw [if_pos hLu, heckeEvalOne_add, heckeEvalOne_smul, heckeEvalOne_stdBasis,
            heckeEvalOne_stdBasis, Finsupp.add_apply, Finsupp.smul_apply]
          simp [hstu, huz]
        · rw [if_neg hLu, heckeEvalOne_add, heckeEvalOne_add, heckeEvalOne_smul,
            heckeEvalOne_smul, heckeEvalOne_stdBasis, heckeEvalOne_stdBasis,
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
          simp [hstu, huz]
  simp_rw [hterm]
  simp

lemma bar_inv_zero_of_pos_poly {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {h : HeckeAlgebra cs} (hb : bar h = h)
    (hpos : ∀ x : W, ∀ n : ℤ, n ≤ 0 → (heckeEvalOne cs h x).coeff n = 0) :
    h = 0 := by
  by_contra hne
  have hsup : (Finset.univ.filter fun x : W => heckeEvalOne cs h x ≠ 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    apply heckeEvalOne_injective cs
    apply Finsupp.ext
    intro x
    have : x ∉ Finset.univ.filter (fun x : W => heckeEvalOne cs h x ≠ 0) := by
      rw [hempty]; exact Finset.notMem_empty x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
    rw [this, heckeEvalOne_zero, Finsupp.zero_apply]
  obtain ⟨x, hxf, hxmax⟩ := Finset.exists_max_image _ cs.length hsup
  have hpx : heckeEvalOne cs h x ≠ 0 := (Finset.mem_filter.mp hxf).2
  have hgt : ∀ u : W, cs.length x < cs.length u → heckeEvalOne cs h u = 0 := by
    intro u hlu
    by_contra hne'
    have := hxmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne'⟩)
    omega
  have hbar_coeff : heckeEvalOne cs (bar h) x = LaurentPolynomial.invert (heckeEvalOne cs h x) := by
    conv_lhs => rw [hecke_eq_sum_stdBasis cs h, map_sum, heckeEvalOne_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, bar_smul cs hbar, heckeEvalOne_smul,
      Finsupp.smul_apply, smul_eq_mul]
    have hterm : ∀ u : W,
        LaurentPolynomial.invert (heckeEvalOne cs h u) *
          heckeEvalOne cs (bar (stdBasis cs u)) x =
        if u = x then LaurentPolynomial.invert (heckeEvalOne cs h x) else 0 := by
      intro u
      by_cases hux : u = x
      · subst hux
        rw [if_pos rfl, (bar_stdBasis_support cs hbar _ u rfl).1, mul_one]
      · rw [if_neg hux]
        by_cases hlu : cs.length u ≤ cs.length x
        · rw [(bar_stdBasis_support cs hbar _ u rfl).2 x hlu (Ne.symm hux), mul_zero]
        · rw [hgt u (by omega), map_zero, zero_mul]
    simp_rw [hterm]
    simp
  rw [hb] at hbar_coeff
  apply hpx
  apply LaurentPolynomial.ext
  intro n
  by_cases hn : n ≤ 0
  · rw [hpos x n hn]; simp
  · have hneg : -n ≤ 0 := by omega
    rw [hbar_coeff, LaurentPolynomial.invert_apply, hpos x (-n) hneg]; simp

lemma kl_support_le {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl) (w : W) :
    ∀ x : W, cs.length w ≤ cs.length x → x ≠ w → heckeEvalOne cs (kl w) x = 0 := by
  by_contra h
  push Not at h
  have hsup : (Finset.univ.filter fun x : W =>
      cs.length w ≤ cs.length x ∧ x ≠ w ∧ heckeEvalOne cs (kl w) x ≠ 0).Nonempty := by
    obtain ⟨x, hl, hne, hp⟩ := h
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hl, hne, hp⟩⟩
  obtain ⟨x, hxf, hxmax⟩ := Finset.exists_max_image _ cs.length hsup
  obtain ⟨hlx, hxw, hpx⟩ := (Finset.mem_filter.mp hxf).2
  have hgt : ∀ u : W, cs.length x < cs.length u → heckeEvalOne cs (kl w) u = 0 := by
    intro u hlu
    by_contra hne'
    have huw : u ≠ w := fun heq => by subst heq; omega
    have := hxmax u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega, huw, hne'⟩)
    omega
  have hbar_coeff : heckeEvalOne cs (bar (kl w)) x =
      LaurentPolynomial.invert (heckeEvalOne cs (kl w) x) := by
    conv_lhs => rw [hecke_eq_sum_stdBasis cs (kl w), map_sum, heckeEvalOne_sum]
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, bar_smul cs hbar, heckeEvalOne_smul,
      Finsupp.smul_apply, smul_eq_mul]
    have hterm : ∀ u : W,
        LaurentPolynomial.invert (heckeEvalOne cs (kl w) u) *
          heckeEvalOne cs (bar (stdBasis cs u)) x =
        if u = x then LaurentPolynomial.invert (heckeEvalOne cs (kl w) x) else 0 := by
      intro u
      by_cases hux : u = x
      · subst hux; rw [if_pos rfl, (bar_stdBasis_support cs hbar _ u rfl).1, mul_one]
      · rw [if_neg hux]
        by_cases hlu : cs.length u ≤ cs.length x
        · rw [(bar_stdBasis_support cs hbar _ u rfl).2 x hlu (Ne.symm hux), mul_zero]
        · rw [hgt u (by omega), map_zero, zero_mul]
    simp_rw [hterm]
    simp
  rw [(hkl w).1] at hbar_coeff
  apply hpx
  apply LaurentPolynomial.ext
  intro n
  by_cases hn : n ≤ 0
  · rw [(hkl w).2.2 x hxw n hn]; simp
  · rw [hbar_coeff, LaurentPolynomial.invert_apply, (hkl w).2.2 x hxw (-n) (by omega)]; simp

lemma kl_unique_elem {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl) {w : W} {h : HeckeAlgebra cs}
    (hb : bar h = h) (hw : heckeEvalOne cs h w = 1)
    (hpos : ∀ x : W, x ≠ w → ∀ n : ℤ, n ≤ 0 → (heckeEvalOne cs h x).coeff n = 0) :
    h = kl w := by
  suffices h0 : h - kl w = 0 from sub_eq_zero.mp h0
  apply bar_inv_zero_of_pos_poly cs hbar (by rw [map_sub, hb, (hkl w).1])
  intro x n hn
  rw [heckeEvalOne_sub, Finsupp.sub_apply, laurent_coeff_sub]
  by_cases hxw : x = w
  · subst hxw; rw [hw, (hkl x).2.1, sub_self]
  · rw [hpos x hxw n hn, (hkl w).2.2 x hxw n hn, sub_self]

lemma kl_linear_unique {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl)
    {c₁ c₂ : W → LaurentPolynomial ℤ}
    (heq : ∑ z : W, c₁ z • kl z = ∑ z : W, c₂ z • kl z) : c₁ = c₂ := by
  suffices h0 : ∀ c : W → LaurentPolynomial ℤ, ∑ z : W, c z • kl z = 0 → ∀ z, c z = 0 by
    funext z
    have hdiff : ∑ w : W, (c₁ w - c₂ w) • kl w = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, heq, sub_self]
    exact sub_eq_zero.mp (h0 _ hdiff z)
  intro c hc
  by_contra hne
  push Not at hne
  have hsup : (Finset.univ.filter fun z : W => c z ≠ 0).Nonempty := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
  obtain ⟨x, hxf, hxmax⟩ := Finset.exists_max_image _ cs.length hsup
  have hcx : c x ≠ 0 := (Finset.mem_filter.mp hxf).2
  have hzero : heckeEvalOne cs (∑ z : W, c z • kl z) x = 0 := by rw [hc]; simp [heckeEvalOne]
  rw [heckeEvalOne_sum] at hzero
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
    Finsupp.smul_apply, smul_eq_mul] at hzero
  have hterm : ∀ z : W, c z * heckeEvalOne cs (kl z) x = if z = x then c x else 0 := by
    intro z
    by_cases hzx : z = x
    · subst hzx; rw [if_pos rfl, (hkl z).2.1, mul_one]
    · rw [if_neg hzx]
      by_cases hl : cs.length z ≤ cs.length x
      · rw [kl_support_le cs hbar hkl z x hl (Ne.symm hzx), mul_zero]
      · have hcz : c z = 0 := by
          by_contra hne'
          have := hxmax z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hne'⟩)
          omega
        rw [hcz, zero_mul]
  simp_rw [hterm] at hzero
  simp at hzero
  exact hcx hzero

/-- Simple KL generator `C_i = H_{s_i} + v · 1`. -/
noncomputable def klSimple {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) : HeckeAlgebra cs :=
  stdSimple cs i + vT • (1 : HeckeAlgebra cs)

lemma bar_klSimple {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar) (i : B) :
    bar (klSimple cs i) = klSimple cs i := by
  rw [klSimple, map_add, bar_stdSimple cs hbar, stdSimpleInv, bar_smul cs hbar, map_one]
  have hinv : LaurentPolynomial.invert vT = vInvT := by simp [vT, vInvT]
  rw [hinv, add_assoc, ← add_smul]
  have : (vT - vInvT) + vInvT = vT := by ring
  rw [this]

lemma klSimple_sq {B W : Type} [Group W] [DecidableEq W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (i : B) :
    klSimple cs i * klSimple cs i = (vT + vInvT) • klSimple cs i := by
  rw [klSimple, add_mul, mul_add, mul_add, stdSimple_sq]
  simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one, smul_smul, smul_add]
  have hcoeff1 : (vInvT - vT) + vT + vT = vT + vInvT := by ring
  have hcoeff2 : (1 : LaurentPolynomial ℤ) + vT * vT = (vT + vInvT) * vT := by
    rw [add_mul, vInvT_mul_vT]; ring
  calc
    (1 : HeckeAlgebra cs) + (vInvT - vT) • stdSimple cs i +
        vT • stdSimple cs i + (vT • stdSimple cs i + (vT * vT) • (1 : HeckeAlgebra cs))
      = (((vInvT - vT) + vT + vT) • stdSimple cs i) +
          (((1 : LaurentPolynomial ℤ) + vT * vT) • (1 : HeckeAlgebra cs)) := by
        simp only [add_smul, one_smul]; abel
    _ = (vT + vInvT) • stdSimple cs i + ((vT + vInvT) * vT) • (1 : HeckeAlgebra cs) := by
        rw [hcoeff1, hcoeff2]

lemma kl_simple_eq {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl) (i : B) :
    kl (cs.simple i) = klSimple cs i := by
  symm
  apply kl_unique_elem cs hbar hkl (bar_klSimple cs hbar i)
  · rw [klSimple, heckeEvalOne_add, heckeEvalOne_smul, ← stdBasis_simple,
      heckeEvalOne_stdBasis, heckeEvalOne_one, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hne : (1 : W) ≠ cs.simple i := fun h => by
      have := congrArg cs.length h; simp [cs.length_simple] at this
    simp [hne]
  · intro x hne n hn
    rw [klSimple, heckeEvalOne_add, heckeEvalOne_smul, ← stdBasis_simple,
      heckeEvalOne_stdBasis, heckeEvalOne_one, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have hne' : cs.simple i ≠ x := Ne.symm hne
    by_cases hx1 : x = 1
    · subst hx1
      simp only [Finsupp.single_apply, hne', ↓reduceIte, zero_add, mul_one, vT,
        LaurentPolynomial.T_apply]
      rw [if_neg (by omega)]
    · simp [hne', Ne.symm hx1]

lemma coeff_klSimple_mul_left {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (i : B) (h : HeckeAlgebra cs) (z : W) :
    heckeEvalOne cs (klSimple cs i * h) z =
      heckeEvalOne cs h (cs.simple i * z) +
        (if cs.IsLeftDescent z i then vInvT else vT) * heckeEvalOne cs h z := by
  conv_lhs => rw [hecke_eq_sum_stdBasis cs h, Finset.mul_sum, heckeEvalOne_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, mul_smul_comm, heckeEvalOne_smul,
    Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ u : W,
      heckeEvalOne cs h u * heckeEvalOne cs (klSimple cs i * stdBasis cs u) z =
      (if u = cs.simple i * z then heckeEvalOne cs h (cs.simple i * z) else 0) +
      (if u = z then
        (if cs.IsLeftDescent z i then vInvT else vT) * heckeEvalOne cs h z else 0) := by
    intro u
    rw [klSimple, add_mul, smul_mul_assoc, one_mul, stdSimple_mul_stdBasis]
    have hsi_ne : cs.simple i * u ≠ u := fun h => by
      have := congrArg cs.length h; exact cs.length_simple_mul_ne u i this
    have hu_eq : cs.simple i * u = z ↔ u = cs.simple i * z := by
      constructor
      · intro h; rw [← h, cs.simple_mul_simple_cancel_left]
      · intro h; rw [h, cs.simple_mul_simple_cancel_left]
    by_cases hLu : cs.IsLeftDescent u i
    · rw [if_neg (not_not.mpr hLu), add_assoc, ← add_smul]
      have hv : (vInvT - vT) + vT = vInvT := by ring
      rw [hv, heckeEvalOne_add, heckeEvalOne_smul, heckeEvalOne_stdBasis, heckeEvalOne_stdBasis,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mul_add, Finsupp.single_apply,
        Finsupp.single_apply]
      simp only [hu_eq]
      by_cases h1 : u = cs.simple i * z
      · have h2 : u ≠ z := fun h => hsi_ne (by rw [h, ← h1, h])
        simp only [if_pos h1, if_neg h2, mul_one, mul_zero, add_zero]
        rw [h1]
      · by_cases h2 : u = z
        · subst h2
          simp only [if_neg h1, ↓reduceIte, if_pos hLu, mul_zero, zero_add, mul_one]
          exact mul_comm _ _
        · simp only [if_neg h1, if_neg h2, mul_zero, add_zero]
    · rw [if_pos hLu, heckeEvalOne_add, heckeEvalOne_smul, heckeEvalOne_stdBasis,
        heckeEvalOne_stdBasis, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mul_add,
        Finsupp.single_apply, Finsupp.single_apply]
      simp only [hu_eq]
      by_cases h1 : u = cs.simple i * z
      · have h2 : u ≠ z := fun h => hsi_ne (by rw [h, ← h1, h])
        simp only [if_pos h1, if_neg h2, mul_one, mul_zero, add_zero]
        rw [h1]
      · by_cases h2 : u = z
        · subst h2
          simp only [if_neg h1, ↓reduceIte, if_neg hLu, mul_zero, zero_add, mul_one]
          exact mul_comm _ _
        · simp only [if_neg h1, if_neg h2, mul_zero, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

lemma coeff_mul_klSimple_right {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (j : B) (h : HeckeAlgebra cs) (z : W) :
    heckeEvalOne cs (h * klSimple cs j) z =
      heckeEvalOne cs h (z * cs.simple j) +
        (if cs.IsRightDescent z j then vInvT else vT) * heckeEvalOne cs h z := by
  conv_lhs => rw [hecke_eq_sum_stdBasis cs h, Finset.sum_mul, heckeEvalOne_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, smul_mul_assoc, heckeEvalOne_smul,
    Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ u : W,
      heckeEvalOne cs h u * heckeEvalOne cs (stdBasis cs u * klSimple cs j) z =
      (if u = z * cs.simple j then heckeEvalOne cs h (z * cs.simple j) else 0) +
      (if u = z then
        (if cs.IsRightDescent z j then vInvT else vT) * heckeEvalOne cs h z else 0) := by
    intro u
    rw [klSimple, mul_add, mul_smul_comm, mul_one, stdBasis_mul_stdSimple]
    have hus_ne : u * cs.simple j ≠ u := fun h => by
      have := congrArg cs.length h; exact cs.length_mul_simple_ne u j this
    have hu_eq : u * cs.simple j = z ↔ u = z * cs.simple j := by
      constructor
      · intro h; rw [← h, cs.simple_mul_simple_cancel_right]
      · intro h; rw [h, cs.simple_mul_simple_cancel_right]
    by_cases hRu : cs.IsRightDescent u j
    · rw [if_neg (not_not.mpr hRu), add_assoc, ← add_smul]
      have hv : (vInvT - vT) + vT = vInvT := by ring
      rw [hv, heckeEvalOne_add, heckeEvalOne_smul, heckeEvalOne_stdBasis, heckeEvalOne_stdBasis,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mul_add, Finsupp.single_apply,
        Finsupp.single_apply]
      simp only [hu_eq]
      by_cases h1 : u = z * cs.simple j
      · have h2 : u ≠ z := fun h => hus_ne (by rw [h, ← h1, h])
        simp only [if_pos h1, if_neg h2, mul_one, mul_zero, add_zero]
        rw [h1]
      · by_cases h2 : u = z
        · subst h2
          simp only [if_neg h1, ↓reduceIte, if_pos hRu, mul_zero, zero_add, mul_one]
          exact mul_comm _ _
        · simp only [if_neg h1, if_neg h2, mul_zero, add_zero]
    · rw [if_pos hRu, heckeEvalOne_add, heckeEvalOne_smul, heckeEvalOne_stdBasis,
        heckeEvalOne_stdBasis, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, mul_add,
        Finsupp.single_apply, Finsupp.single_apply]
      simp only [hu_eq]
      by_cases h1 : u = z * cs.simple j
      · have h2 : u ≠ z := fun h => hus_ne (by rw [h, ← h1, h])
        simp only [if_pos h1, if_neg h2, mul_one, mul_zero, add_zero]
        rw [h1]
      · by_cases h2 : u = z
        · subst h2
          simp only [if_neg h1, ↓reduceIte, if_neg hRu, mul_zero, zero_add, mul_one]
          exact mul_comm _ _
        · simp only [if_neg h1, if_neg h2, mul_zero, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp

lemma coeff_vT_mul (p : LaurentPolynomial ℤ) (n : ℤ) :
    (vT * p).coeff n = p.coeff (n - 1) := by
  rw [vT, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1; ring

lemma coeff_vInvT_mul (p : LaurentPolynomial ℤ) (n : ℤ) :
    (vInvT * p).coeff n = p.coeff (n + 1) := by
  rw [vInvT, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1; ring

/-- Existence of the Kazhdan-Lusztig basis via non-dependent length-stratified recursion. -/
noncomputable def klRec {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ℕ → W → HeckeAlgebra cs
  | 0, w => if w = 1 then 1 else 0
  | n + 1, w =>
    if cs.length w ≤ n then
      klRec cs n w
    else if h : cs.length w = n + 1 then
      let i := Classical.choose (cs.exists_leftDescent_of_ne_one (fun (h1 : w = 1) => by
        rw [h1, cs.length_one] at h; omega))
      let u := klSimple cs i * klRec cs n (cs.simple i * w)
      u - ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z ≤ n),
            (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0)) • klRec cs n z
    else
      0

lemma klRec_spec {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∀ (n : ℕ) (w : W), cs.length w ≤ n →
      barAlg cs (klRec cs n w) = klRec cs n w ∧
      heckeEvalOne cs (klRec cs n w) w = 1 ∧
      (∀ x : W, x ≠ w → ∀ k : ℤ, k ≤ 0 → (heckeEvalOne cs (klRec cs n w) x).coeff k = 0) ∧
      (∀ x : W, cs.length w ≤ cs.length x → x ≠ w → heckeEvalOne cs (klRec cs n w) x = 0) := by
  intro n
  induction n with
  | zero =>
    intro w hlen
    have hw : w = 1 := cs.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    subst hw
    have h0 : klRec cs 0 1 = 1 := by simp [klRec]
    rw [h0, map_one, heckeEvalOne_one]
    exact ⟨rfl, by simp, fun x hne k _ => by simp [Ne.symm hne],
      fun x _ hne => by simp [Ne.symm hne]⟩
  | succ n ih =>
    intro w hlen
    by_cases hle : cs.length w ≤ n
    · simp only [klRec, hle, ↓reduceIte]; exact ih w hle
    · have hwlen : cs.length w = n + 1 := by omega
      have hne1 : w ≠ 1 := fun h1 => by rw [h1, cs.length_one] at hwlen; omega
      set i := Classical.choose (cs.exists_leftDescent_of_ne_one hne1)
      have hi : cs.IsLeftDescent w i := Classical.choose_spec (cs.exists_leftDescent_of_ne_one hne1)
      set y := cs.simple i * w
      have hly : cs.length y = n := by
        have := cs.isLeftDescent_iff.mp hi
        change cs.length y + 1 = cs.length w at this
        omega
      have hnl : ¬ cs.IsLeftDescent y i := cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hi
      set u := klSimple cs i * klRec cs n y
      have hrec : klRec cs (n + 1) w =
          u - ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z ≤ n),
            (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0)) • klRec cs n z := by
        rw [klRec, if_neg hle, dif_pos hwlen]
      have hy := ih y (by omega)
      have hbar_u : barAlg cs u = u := by
        rw [map_mul, bar_klSimple cs (isBarInvolution_barAlg cs), hy.1]
      have hbar_w : barAlg cs (klRec cs (n + 1) w) = klRec cs (n + 1) w := by
        rw [hrec, map_sub, hbar_u, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun z hz => ?_
        have hlz : cs.length z ≤ n := (Finset.mem_filter.mp hz).2
        rw [bar_smul cs (isBarInvolution_barAlg cs), LaurentPolynomial.invert_C, (ih z hlz).1]
      have hu_sup : ∀ x : W, n + 1 ≤ cs.length x → x ≠ w → heckeEvalOne cs u x = 0 := by
        intro x hlx hxw
        rw [coeff_klSimple_mul_left]
        have hx_ne_y : x ≠ y := fun h => by subst h; omega
        have h1 : heckeEvalOne cs (klRec cs n y) x = 0 := hy.2.2.2 x (by omega) hx_ne_y
        have hsix_ne_y : cs.simple i * x ≠ y := fun h => hxw (by
          calc x = cs.simple i * (cs.simple i * x) := by rw [cs.simple_mul_simple_cancel_left]
            _ = cs.simple i * y := by rw [h]
            _ = w := cs.simple_mul_simple_cancel_left i)
        have hsix_len : cs.length y ≤ cs.length (cs.simple i * x) := by
          have := cs.length_simple_mul x i; omega
        have h2 : heckeEvalOne cs (klRec cs n y) (cs.simple i * x) = 0 :=
          hy.2.2.2 (cs.simple i * x) hsix_len hsix_ne_y
        rw [h1, h2, mul_zero, add_zero]
      have hu_w : heckeEvalOne cs u w = 1 := by
        rw [coeff_klSimple_mul_left]
        have hwy : w ≠ y := fun h => by rw [h] at hwlen; omega
        rw [hy.2.2.2 w (by omega) hwy, mul_zero, add_zero, hy.2.1]
      have hsum_gt : ∀ x : W, n + 1 ≤ cs.length x →
          heckeEvalOne cs (∑ z ∈ Finset.univ.filter (fun z : W => cs.length z ≤ n),
            (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0)) • klRec cs n z) x = 0 := by
        intro x hlx
        rw [heckeEvalOne_sum]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
          Finsupp.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hlz : cs.length z ≤ n := (Finset.mem_filter.mp hz).2
        have hxz : x ≠ z := fun h => by subst h; omega
        rw [(ih z hlz).2.2.2 x (by omega) hxz, mul_zero]
      have hw1 : heckeEvalOne cs (klRec cs (n + 1) w) w = 1 := by
        rw [hrec, heckeEvalOne_sub, Finsupp.sub_apply, hu_w, hsum_gt w (by omega), sub_zero]
      have hsup_w : ∀ x : W, cs.length w ≤ cs.length x → x ≠ w →
          heckeEvalOne cs (klRec cs (n + 1) w) x = 0 := by
        intro x hlx hxw
        rw [hrec, heckeEvalOne_sub, Finsupp.sub_apply, hu_sup x (by omega) hxw,
          hsum_gt x (by omega), sub_self]
      have hpos_w : ∀ x : W, x ≠ w → ∀ k : ℤ, k ≤ 0 →
          (heckeEvalOne cs (klRec cs (n + 1) w) x).coeff k = 0 := by
        intro x hxw k hk
        by_cases hlx : n + 1 ≤ cs.length x
        · rw [hsup_w x (by omega) hxw]; simp
        · have hlx_le : cs.length x ≤ n := by omega
          rw [hrec, heckeEvalOne_sub, Finsupp.sub_apply, laurent_coeff_sub, heckeEvalOne_sum]
          simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
            Finsupp.smul_apply, smul_eq_mul, laurent_coeff_sum]
          have hsum_coeff :
              ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z ≤ n),
                (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) *
                  heckeEvalOne cs (klRec cs n z) x).coeff k =
              if k = 0 then (heckeEvalOne cs u x).coeff 0 else 0 := by
            have hterm : ∀ z ∈ Finset.univ.filter (fun z : W => cs.length z ≤ n),
                (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) *
                  heckeEvalOne cs (klRec cs n z) x).coeff k =
                if z = x ∧ k = 0 then (heckeEvalOne cs u x).coeff 0 else 0 := by
              intro z hz
              have hlz : cs.length z ≤ n := (Finset.mem_filter.mp hz).2
              rw [laurent_coeff_C_mul]
              by_cases hzx : z = x
              · subst hzx
                rw [(ih z hlz).2.1]
                by_cases hk0 : k = 0
                · subst hk0; simp [← LaurentPolynomial.T_zero]
                · rw [if_neg (fun h => hk0 h.2), ← LaurentPolynomial.T_zero,
                    LaurentPolynomial.T_apply, if_neg (Ne.symm hk0), mul_zero]
              · rw [if_neg (fun h => hzx h.1), (ih z hlz).2.2.1 x (Ne.symm hzx) k hk, mul_zero]
            rw [Finset.sum_congr rfl hterm]
            by_cases hk0 : k = 0
            · subst hk0; simp [hlx_le]
            · simp [hk0]
          rw [hsum_coeff]
          by_cases hk0 : k = 0
          · subst hk0; rw [if_pos rfl, sub_self]
          · rw [if_neg hk0, sub_zero]
            rw [coeff_klSimple_mul_left, laurent_coeff_add]
            have hsix_ne_y : cs.simple i * x ≠ y := fun h => hxw (by
              calc x = cs.simple i * (cs.simple i * x) := by rw [cs.simple_mul_simple_cancel_left]
                _ = cs.simple i * y := by rw [h]
                _ = w := cs.simple_mul_simple_cancel_left i)
            have hpart1 : (heckeEvalOne cs (klRec cs n y) (cs.simple i * x)).coeff k = 0 :=
              hy.2.2.1 (cs.simple i * x) hsix_ne_y k hk
            rw [hpart1, zero_add]
            by_cases hLx : cs.IsLeftDescent x i
            · rw [if_pos hLx, coeff_vInvT_mul]
              have hxy : x ≠ y := fun h => hnl (h ▸ hLx)
              exact hy.2.2.1 x hxy (k + 1) (by omega)
            · rw [if_neg hLx, coeff_vT_mul]
              by_cases hxy : x = y
              · subst hxy
                rw [hy.2.1, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
                  if_neg (by omega)]
              · exact hy.2.2.1 x hxy (k - 1) (by omega)
      exact ⟨hbar_w, hw1, hpos_w, hsup_w⟩

lemma exists_bar_and_kl {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) :
    ∃ (bar : HeckeAlgebra cs →+* HeckeAlgebra cs) (kl : W → HeckeAlgebra cs),
      IsBarInvolution cs bar ∧ IsKLBasis cs bar kl := by
  refine ⟨barAlg cs, fun w => klRec cs (cs.length w) w, isBarInvolution_barAlg cs, fun w => ?_⟩
  have h := klRec_spec cs (cs.length w) w le_rfl
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Exact left KL multiplication formula when `¬ IsLeftDescent y i`. -/
lemma klSimple_mul_kl_of_not_isLeftDescent {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl)
    {y : W} {i : B} (hnl : ¬ cs.IsLeftDescent y i) :
    klSimple cs i * kl y =
      kl (cs.simple i * y) +
        ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z < cs.length (cs.simple i * y) ∧
            cs.IsLeftDescent z i),
          (LaurentPolynomial.C ((heckeEvalOne cs (klSimple cs i * kl y) z).coeff 0)) • kl z := by
  set w := cs.simple i * y
  set u := klSimple cs i * kl y
  have hlw : cs.length w = cs.length y + 1 := cs.not_isLeftDescent_iff.mp hnl
  have hzero_nonL : ∀ z : W, cs.length z < cs.length w → ¬ cs.IsLeftDescent z i →
      (heckeEvalOne cs u z).coeff 0 = 0 := by
    intro z hlz hnLz
    rw [coeff_klSimple_mul_left, laurent_coeff_add, if_neg hnLz, coeff_vT_mul]
    have hsiz_ne_y : cs.simple i * z ≠ y := fun h => by
      have : z = w := by
        calc z = cs.simple i * (cs.simple i * z) := by rw [cs.simple_mul_simple_cancel_left]
          _ = cs.simple i * y := by rw [h]
      subst this; omega
    have h1 : (heckeEvalOne cs (kl y) (cs.simple i * z)).coeff 0 = 0 :=
      (hkl y).2.2 (cs.simple i * z) hsiz_ne_y 0 le_rfl
    have h2 : (heckeEvalOne cs (kl y) z).coeff (0 - 1) = 0 := by
      by_cases hzy : z = y
      · subst hzy
        rw [(hkl z).2.1, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg (by omega)]
      · exact (hkl y).2.2 z hzy (-1) (by omega)
    rw [h1, h2, add_zero]
  suffices hkl_w : kl w =
      u - ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z < cs.length w ∧ cs.IsLeftDescent z i),
        (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0)) • kl z by
    rw [hkl_w, sub_add_cancel]
  symm
  apply kl_unique_elem cs hbar hkl
  · rw [map_sub, map_mul, bar_klSimple cs hbar, (hkl y).1, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [bar_smul cs hbar, LaurentPolynomial.invert_C, (hkl z).1]
  · rw [heckeEvalOne_sub, Finsupp.sub_apply, heckeEvalOne_sum]
    have hsum_w : (∑ z ∈ Finset.univ.filter (fun z : W =>
        cs.length z < cs.length w ∧ cs.IsLeftDescent z i),
        heckeEvalOne cs (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) • kl z)) w = 0 := by
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
        Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hlz := (Finset.mem_filter.mp hz).2.1
      rw [kl_support_le cs hbar hkl z w (le_of_lt hlz) (fun h => by subst h; omega), mul_zero]
    rw [hsum_w, sub_zero, coeff_klSimple_mul_left, cs.simple_mul_simple_cancel_left, (hkl y).2.1,
      kl_support_le cs hbar hkl y w (by omega) (fun h => by rw [h] at hlw; omega), mul_zero,
      add_zero]
  · intro x hxw k hk
    by_cases hlx : cs.length w ≤ cs.length x
    · rw [heckeEvalOne_sub, Finsupp.sub_apply, heckeEvalOne_sum]
      have hux : heckeEvalOne cs u x = 0 := by
        rw [coeff_klSimple_mul_left]
        have hxy : x ≠ y := fun h => by subst h; omega
        have hsix_ne_y : cs.simple i * x ≠ y := fun h => hxw (by
          calc x = cs.simple i * (cs.simple i * x) := by rw [cs.simple_mul_simple_cancel_left]
            _ = cs.simple i * y := by rw [h])
        have hsix_len : cs.length y ≤ cs.length (cs.simple i * x) := by
          have := cs.length_simple_mul x i; omega
        rw [kl_support_le cs hbar hkl y (cs.simple i * x) hsix_len hsix_ne_y,
          kl_support_le cs hbar hkl y x (by omega) hxy, mul_zero, add_zero]
      have hsum_x : (∑ z ∈ Finset.univ.filter (fun z : W =>
          cs.length z < cs.length w ∧ cs.IsLeftDescent z i),
          heckeEvalOne cs (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) • kl z)) x = 0 := by
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
          Finsupp.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hlz := (Finset.mem_filter.mp hz).2.1
        rw [kl_support_le cs hbar hkl z x (by omega) (fun h => by subst h; omega), mul_zero]
      rw [hux, hsum_x, sub_self]; simp
    · have hlx_lt : cs.length x < cs.length w := by omega
      rw [heckeEvalOne_sub, Finsupp.sub_apply, laurent_coeff_sub, heckeEvalOne_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
        Finsupp.smul_apply, smul_eq_mul, laurent_coeff_sum]
      have hsum_c :
          ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z < cs.length w ∧ cs.IsLeftDescent z i),
            (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) *
              heckeEvalOne cs (kl z) x).coeff k =
          if k = 0 ∧ cs.IsLeftDescent x i then (heckeEvalOne cs u x).coeff 0 else 0 := by
        have hterm : ∀ z ∈ Finset.univ.filter (fun z : W =>
            cs.length z < cs.length w ∧ cs.IsLeftDescent z i),
            (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) *
              heckeEvalOne cs (kl z) x).coeff k =
            if z = x ∧ k = 0 then (heckeEvalOne cs u x).coeff 0 else 0 := by
          intro z _
          rw [laurent_coeff_C_mul]
          by_cases hzx : z = x
          · subst hzx
            rw [(hkl z).2.1]
            by_cases hk0 : k = 0
            · subst hk0; simp [← LaurentPolynomial.T_zero]
            · rw [if_neg (fun h => hk0 h.2), ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
                if_neg (Ne.symm hk0), mul_zero]
          · rw [if_neg (fun h => hzx h.1), (hkl z).2.2 x (Ne.symm hzx) k hk, mul_zero]
        rw [Finset.sum_congr rfl hterm]
        by_cases hk0 : k = 0 <;> by_cases hLx : cs.IsLeftDescent x i <;> simp [hk0, hLx, hlx_lt]
      rw [hsum_c]
      by_cases hk0 : k = 0
      · subst hk0
        by_cases hLx : cs.IsLeftDescent x i
        · simp [hLx]
        · simp [hLx, hzero_nonL x hlx_lt hLx]
      · rw [if_neg (fun h => hk0 h.1), sub_zero]
        rw [coeff_klSimple_mul_left, laurent_coeff_add]
        have hsix_ne_y : cs.simple i * x ≠ y := fun h => hxw (by
          calc x = cs.simple i * (cs.simple i * x) := by rw [cs.simple_mul_simple_cancel_left]
            _ = cs.simple i * y := by rw [h])
        rw [(hkl y).2.2 (cs.simple i * x) hsix_ne_y k hk, zero_add]
        by_cases hLx : cs.IsLeftDescent x i
        · rw [if_pos hLx, coeff_vInvT_mul]
          have hxy : x ≠ y := fun h => hnl (h ▸ hLx)
          exact (hkl y).2.2 x hxy (k + 1) (by omega)
        · rw [if_neg hLx, coeff_vT_mul]
          by_cases hxy : x = y
          · subst hxy
            rw [(hkl x).2.1, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
              if_neg (by omega)]
          · exact (hkl y).2.2 x hxy (k - 1) (by omega)

/-- Exact right KL multiplication formula when `¬ IsRightDescent y j`. -/
lemma kl_mul_klSimple_of_not_isRightDescent {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl)
    {y : W} {j : B} (hnr : ¬ cs.IsRightDescent y j) :
    kl y * klSimple cs j =
      kl (y * cs.simple j) +
        ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z < cs.length (y * cs.simple j) ∧
            cs.IsRightDescent z j),
          (LaurentPolynomial.C ((heckeEvalOne cs (kl y * klSimple cs j) z).coeff 0)) • kl z := by
  set w := y * cs.simple j
  set u := kl y * klSimple cs j
  have hlw : cs.length w = cs.length y + 1 := cs.not_isRightDescent_iff.mp hnr
  have hzero_nonR : ∀ z : W, cs.length z < cs.length w → ¬ cs.IsRightDescent z j →
      (heckeEvalOne cs u z).coeff 0 = 0 := by
    intro z hlz hnRz
    rw [coeff_mul_klSimple_right, laurent_coeff_add, if_neg hnRz, coeff_vT_mul]
    have hzs_ne_y : z * cs.simple j ≠ y := fun h => by
      have : z = w := by
        calc z = (z * cs.simple j) * cs.simple j := by rw [cs.simple_mul_simple_cancel_right]
          _ = y * cs.simple j := by rw [h]
      subst this; omega
    have h1 : (heckeEvalOne cs (kl y) (z * cs.simple j)).coeff 0 = 0 :=
      (hkl y).2.2 (z * cs.simple j) hzs_ne_y 0 le_rfl
    have h2 : (heckeEvalOne cs (kl y) z).coeff (0 - 1) = 0 := by
      by_cases hzy : z = y
      · subst hzy
        rw [(hkl z).2.1, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg (by omega)]
      · exact (hkl y).2.2 z hzy (-1) (by omega)
    rw [h1, h2, add_zero]
  suffices hkl_w : kl w =
      u - ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z < cs.length w ∧ cs.IsRightDescent z j),
        (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0)) • kl z by
    rw [hkl_w, sub_add_cancel]
  symm
  apply kl_unique_elem cs hbar hkl
  · rw [map_sub, map_mul, (hkl y).1, bar_klSimple cs hbar, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [bar_smul cs hbar, LaurentPolynomial.invert_C, (hkl z).1]
  · rw [heckeEvalOne_sub, Finsupp.sub_apply, heckeEvalOne_sum]
    have hsum_w : (∑ z ∈ Finset.univ.filter (fun z : W =>
        cs.length z < cs.length w ∧ cs.IsRightDescent z j),
        heckeEvalOne cs (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) • kl z)) w = 0 := by
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
        Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hlz := (Finset.mem_filter.mp hz).2.1
      rw [kl_support_le cs hbar hkl z w (le_of_lt hlz) (fun h => by subst h; omega), mul_zero]
    rw [hsum_w, sub_zero, coeff_mul_klSimple_right, cs.simple_mul_simple_cancel_right, (hkl y).2.1,
      kl_support_le cs hbar hkl y w (by omega) (fun h => by rw [h] at hlw; omega), mul_zero,
      add_zero]
  · intro x hxw k hk
    by_cases hlx : cs.length w ≤ cs.length x
    · rw [heckeEvalOne_sub, Finsupp.sub_apply, heckeEvalOne_sum]
      have hux : heckeEvalOne cs u x = 0 := by
        rw [coeff_mul_klSimple_right]
        have hxy : x ≠ y := fun h => by subst h; omega
        have hxs_ne_y : x * cs.simple j ≠ y := fun h => hxw (by
          calc x = (x * cs.simple j) * cs.simple j := by rw [cs.simple_mul_simple_cancel_right]
            _ = y * cs.simple j := by rw [h])
        have hxs_len : cs.length y ≤ cs.length (x * cs.simple j) := by
          have := cs.length_mul_simple x j; omega
        rw [kl_support_le cs hbar hkl y (x * cs.simple j) hxs_len hxs_ne_y,
          kl_support_le cs hbar hkl y x (by omega) hxy, mul_zero, add_zero]
      have hsum_x : (∑ z ∈ Finset.univ.filter (fun z : W =>
          cs.length z < cs.length w ∧ cs.IsRightDescent z j),
          heckeEvalOne cs (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) • kl z)) x = 0 := by
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
          Finsupp.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun z hz => ?_
        have hlz := (Finset.mem_filter.mp hz).2.1
        rw [kl_support_le cs hbar hkl z x (by omega) (fun h => by subst h; omega), mul_zero]
      rw [hux, hsum_x, sub_self]; simp
    · have hlx_lt : cs.length x < cs.length w := by omega
      rw [heckeEvalOne_sub, Finsupp.sub_apply, laurent_coeff_sub, heckeEvalOne_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, heckeEvalOne_smul,
        Finsupp.smul_apply, smul_eq_mul, laurent_coeff_sum]
      have hsum_c :
          ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z < cs.length w ∧ cs.IsRightDescent z j),
            (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) *
              heckeEvalOne cs (kl z) x).coeff k =
          if k = 0 ∧ cs.IsRightDescent x j then (heckeEvalOne cs u x).coeff 0 else 0 := by
        have hterm : ∀ z ∈ Finset.univ.filter (fun z : W =>
            cs.length z < cs.length w ∧ cs.IsRightDescent z j),
            (LaurentPolynomial.C ((heckeEvalOne cs u z).coeff 0) *
              heckeEvalOne cs (kl z) x).coeff k =
            if z = x ∧ k = 0 then (heckeEvalOne cs u x).coeff 0 else 0 := by
          intro z _
          rw [laurent_coeff_C_mul]
          by_cases hzx : z = x
          · subst hzx
            rw [(hkl z).2.1]
            by_cases hk0 : k = 0
            · subst hk0; simp [← LaurentPolynomial.T_zero]
            · rw [if_neg (fun h => hk0 h.2), ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
                if_neg (Ne.symm hk0), mul_zero]
          · rw [if_neg (fun h => hzx h.1), (hkl z).2.2 x (Ne.symm hzx) k hk, mul_zero]
        rw [Finset.sum_congr rfl hterm]
        by_cases hk0 : k = 0 <;> by_cases hRx : cs.IsRightDescent x j <;> simp [hk0, hRx, hlx_lt]
      rw [hsum_c]
      by_cases hk0 : k = 0
      · subst hk0
        by_cases hRx : cs.IsRightDescent x j
        · simp [hRx]
        · simp [hRx, hzero_nonR x hlx_lt hRx]
      · rw [if_neg (fun h => hk0 h.1), sub_zero]
        rw [coeff_mul_klSimple_right, laurent_coeff_add]
        have hxs_ne_y : x * cs.simple j ≠ y := fun h => hxw (by
          calc x = (x * cs.simple j) * cs.simple j := by rw [cs.simple_mul_simple_cancel_right]
            _ = y * cs.simple j := by rw [h])
        rw [(hkl y).2.2 (x * cs.simple j) hxs_ne_y k hk, zero_add]
        by_cases hRx : cs.IsRightDescent x j
        · rw [if_pos hRx, coeff_vInvT_mul]
          have hxy : x ≠ y := fun h => hnr (h ▸ hRx)
          exact (hkl y).2.2 x hxy (k + 1) (by omega)
        · rw [if_neg hRx, coeff_vT_mul]
          by_cases hxy : x = y
          · subst hxy
            rw [(hkl x).2.1, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply,
              if_neg (by omega)]
          · exact (hkl y).2.2 x hxy (k - 1) (by omega)

lemma kl_mul_klSimple_of_isRightDescent {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl) (j : B) :
    ∀ (n : ℕ) (w : W), cs.length w = n → cs.IsRightDescent w j →
      kl w * klSimple cs j = (vT + vInvT) • kl w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hR
    set y := w * cs.simple j
    have hnr : ¬ cs.IsRightDescent y j := cs.isRightDescent_iff_not_isRightDescent_mul.mp hR
    have hform := kl_mul_klSimple_of_not_isRightDescent cs hbar hkl hnr
    rw [cs.simple_mul_simple_cancel_right] at hform
    have hkl_w : kl w = kl y * klSimple cs j -
        ∑ z ∈ Finset.univ.filter (fun z : W => cs.length z < cs.length w ∧ cs.IsRightDescent z j),
          (LaurentPolynomial.C ((heckeEvalOne cs (kl y * klSimple cs j) z).coeff 0)) • kl z := by
      exact eq_sub_of_add_eq hform.symm
    rw [hkl_w, sub_mul, mul_assoc, klSimple_sq, mul_smul_comm, Finset.sum_mul, smul_sub,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hlz, hRz⟩ := (Finset.mem_filter.mp hz).2
    rw [smul_mul_assoc, ih _ (by omega) z rfl hRz, smul_comm]

/-- Right descent monotonicity of the left KL preorder (Björner-Brenti Prop. 6.2.7). -/
lemma rightDescent_mono_of_klLeftLE {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl)
    {x y : W} (hxy : KLLeftLE cs kl x y) :
    ∀ j : B, cs.IsRightDescent x j → cs.IsRightDescent y j := by
  induction hxy with
  | refl => intro j hj; exact hj
  | @tail y₁ y₂ _ hstep ih =>
    intro j hj
    have hRj := ih j hj
    obtain ⟨w, c, hmul, hcy⟩ := hstep
    by_contra hnR
    -- Multiply `kl w * kl y₁ = ∑ z, c z • kl z` on the right by `klSimple cs j`.
    have hLHS : (kl w * kl y₁) * klSimple cs j =
        ∑ z : W, ((vT + vInvT) * c z) • kl z := by
      rw [mul_assoc, kl_mul_klSimple_of_isRightDescent cs hbar hkl j _ y₁ rfl hRj,
        mul_smul_comm, hmul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun z _ => by rw [mul_smul]
    -- Expand each `kl z * klSimple cs j` in the KL basis; every term has `j` as right descent!
    have hexpand : ∀ z : W, ∃ d : W → LaurentPolynomial ℤ,
        kl z * klSimple cs j = ∑ u : W, d u • kl u ∧ ∀ u, ¬ cs.IsRightDescent u j → d u = 0 := by
      intro z
      by_cases hRz : cs.IsRightDescent z j
      · refine ⟨fun u => if u = z then vT + vInvT else 0, ?_, fun u hnu => ?_⟩
        · rw [kl_mul_klSimple_of_isRightDescent cs hbar hkl j _ z rfl hRz]
          simp
        · dsimp only
          rw [if_neg (fun (h : u = z) => hnu (h ▸ hRz))]
      · have hform := kl_mul_klSimple_of_not_isRightDescent cs hbar hkl hRz
        have hRzs : cs.IsRightDescent (z * cs.simple j) j :=
          isRightDescent_mul_simple_of_not cs hRz
        refine ⟨fun u =>
            (if u = z * cs.simple j then 1 else 0) +
            (if cs.length u < cs.length (z * cs.simple j) ∧ cs.IsRightDescent u j then
              LaurentPolynomial.C ((heckeEvalOne cs (kl z * klSimple cs j) u).coeff 0) else 0),
          ?_, fun u hnu => ?_⟩
        · conv_lhs => rw [hform]
          simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_filter]
        · dsimp only
          rw [if_neg (fun (h : u = z * cs.simple j) => hnu (h ▸ hRzs)), if_neg (fun h => hnu h.2),
            add_zero]
    choose d hd_eq hd_zero using hexpand
    have hRHS : (∑ z : W, c z • kl z) * klSimple cs j =
        ∑ u : W, (∑ z : W, c z * d z u) • kl u := by
      rw [Finset.sum_mul]
      calc
        ∑ z : W, (c z • kl z) * klSimple cs j
          = ∑ z : W, ∑ u : W, (c z * d z u) • kl u := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [smul_mul_assoc, hd_eq z, Finset.smul_sum]
            refine Finset.sum_congr rfl fun u _ => by rw [mul_smul]
        _ = ∑ u : W, ∑ z : W, (c z * d z u) • kl u := Finset.sum_comm
        _ = ∑ u : W, (∑ z : W, c z * d z u) • kl u := by
            refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_smul]
    have heq_sums : ∑ z : W, ((vT + vInvT) * c z) • kl z =
        ∑ u : W, (∑ z : W, c z * d z u) • kl u := by
      rw [← hLHS, hmul, hRHS]
    have hcoeff_eq := congrFun (kl_linear_unique cs hbar hkl heq_sums) y₂
    have hrhs0 : ∑ z : W, c z * d z y₂ = 0 :=
      Finset.sum_eq_zero fun z _ => by rw [hd_zero z y₂ hnR, mul_zero]
    rw [hrhs0] at hcoeff_eq
    have hvne : (vT + vInvT : LaurentPolynomial ℤ) ≠ 0 := by
      intro h0
      have := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) h0
      simp [vT, vInvT] at this
    exact hcy ((mul_eq_zero.mp hcoeff_eq).resolve_left hvne)

lemma klStepLeft_simple_mul {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl)
    {y : W} {i : B} (hnl : ¬ cs.IsLeftDescent y i) :
    KLStepLeft cs kl y (cs.simple i * y) := by
  have hform := klSimple_mul_kl_of_not_isLeftDescent cs hbar hkl hnl
  refine ⟨cs.simple i, fun z =>
    (if z = cs.simple i * y then 1 else 0) +
    (if cs.length z < cs.length (cs.simple i * y) ∧ cs.IsLeftDescent z i then
      LaurentPolynomial.C ((heckeEvalOne cs (klSimple cs i * kl y) z).coeff 0) else 0),
    ?_, ?_⟩
  · conv_lhs => rw [kl_simple_eq cs hbar hkl i, hform]
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_filter]
  · simp

lemma klLeftLE_of_leftWeak {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl)
    {w y a : W} (hy : y = a * w) (hl : cs.length (a * w) = cs.length a + cs.length w) :
    KLLeftLE cs kl w y := by
  subst hy
  obtain ⟨ω, hred, rfl⟩ := cs.exists_isReduced a
  induction ω with
  | nil =>
    rw [cs.wordProd_nil, one_mul]
    exact Relation.ReflTransGen.refl
  | cons i ω ih =>
    have hred' : cs.IsReduced ω := hred.drop 1
    have hlen_cons : cs.length (cs.simple i * cs.wordProd ω) = 1 + cs.length (cs.wordProd ω) := by
      rw [← cs.wordProd_cons, hred.eq, hred'.eq]; simp; omega
    have hle1 : cs.length (cs.wordProd ω * w) ≤ cs.length (cs.wordProd ω) + cs.length w :=
      cs.length_mul_le _ _
    have hle2 : cs.length (cs.simple i * (cs.wordProd ω * w)) ≤
        1 + cs.length (cs.wordProd ω * w) := by
      simpa [cs.length_simple] using cs.length_mul_le (cs.simple i) (cs.wordProd ω * w)
    rw [cs.wordProd_cons, mul_assoc] at hl
    have hl' : cs.length (cs.wordProd ω * w) = cs.length (cs.wordProd ω) + cs.length w := by omega
    have hnl : ¬ cs.IsLeftDescent (cs.wordProd ω * w) i := by
      rw [cs.not_isLeftDescent_iff]; omega
    rw [cs.wordProd_cons, mul_assoc]
    exact Relation.ReflTransGen.tail (ih hred' hl') (klStepLeft_simple_mul cs hbar hkl hnl)

/-- Key KL star-step lemma: if `¬ IsLeftDescent x i`, `IsLeftDescent x t`, and
`IsLeftDescent (s_t * x) i`, then `KLStepLeft cs kl x (s_t * x)` (via `μ(s_t * x, x) = 1`). -/
lemma klStepLeft_cov_of_star {B W : Type} [Fintype B] [DecidableEq B]
    [Group W] [Fintype W] [DecidableEq W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {bar : HeckeAlgebra cs →+* HeckeAlgebra cs} (hbar : IsBarInvolution cs bar)
    {kl : W → HeckeAlgebra cs} (hkl : IsKLBasis cs bar kl)
    {x : W} {i t : B} (hni : ¬ cs.IsLeftDescent x i) (ht : cs.IsLeftDescent x t)
    (hzi : cs.IsLeftDescent (cs.simple t * x) i) :
    KLStepLeft cs kl x (cs.simple t * x) := by
  set z := cs.simple t * x
  have hlz : cs.length z + 1 = cs.length x := cs.isLeftDescent_iff.mp ht
  have hlsix : cs.length (cs.simple i * x) = cs.length x + 1 := cs.not_isLeftDescent_iff.mp hni
  -- Step 1: prove `(heckeEvalOne cs (kl x) z).coeff 1 = 1` using `bar (kl x) = kl x`.
  have hmu : (heckeEvalOne cs (kl x) z).coeff 1 = 1 := by
    have hbar_z : heckeEvalOne cs (bar (kl x)) z =
        (vT - vInvT) + LaurentPolynomial.invert (heckeEvalOne cs (kl x) z) := by
      conv_lhs => rw [hecke_eq_sum_stdBasis cs (kl x), map_sum, heckeEvalOne_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, bar_smul cs hbar, heckeEvalOne_smul,
        Finsupp.smul_apply, smul_eq_mul]
      have hterm : ∀ u : W,
          LaurentPolynomial.invert (heckeEvalOne cs (kl x) u) *
            heckeEvalOne cs (bar (stdBasis cs u)) z =
          (if u = x then vT - vInvT else 0) +
          (if u = z then LaurentPolynomial.invert (heckeEvalOne cs (kl x) z) else 0) := by
        intro u
        have hxz : x ≠ z := fun h => by rw [h] at hlz; omega
        by_cases hux : u = x
        · subst hux
          rw [if_pos rfl, if_neg hxz, add_zero, (hkl u).2.1, map_one, one_mul,
            bar_stdBasis_cov_coeff cs hbar ht]
        · by_cases huz : u = z
          · subst huz
            rw [if_neg hux, if_pos rfl, zero_add,
              (bar_stdBasis_support cs hbar _ z rfl).1, mul_one]
          · rw [if_neg hux, if_neg huz, add_zero]
            by_cases hlu : cs.length u ≤ cs.length z
            · rw [(bar_stdBasis_support cs hbar _ u rfl).2 z hlu (Ne.symm huz), mul_zero]
            · have hlux : cs.length x ≤ cs.length u := by omega
              rw [kl_support_le cs hbar hkl x u hlux hux, map_zero, zero_mul]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp
    rw [(hkl x).1] at hbar_z
    have hc1 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) hbar_z
    rw [laurent_coeff_add, laurent_coeff_sub, LaurentPolynomial.invert_apply] at hc1
    have hzx : z ≠ x := fun h => by rw [h] at hlz; omega
    have hneg1 : (heckeEvalOne cs (kl x) z).coeff (-1) = 0 := (hkl x).2.2 z hzx (-1) (by omega)
    rw [hneg1] at hc1
    simpa [vT, vInvT] using hc1
  -- Step 2: compute `(heckeEvalOne cs (klSimple cs i * kl x) z).coeff 0 = 1`.
  have hc0 : (heckeEvalOne cs (klSimple cs i * kl x) z).coeff 0 = 1 := by
    rw [coeff_klSimple_mul_left, laurent_coeff_add, if_pos hzi, coeff_vInvT_mul]
    have hlsiz : cs.length (cs.simple i * z) + 1 = cs.length z := cs.isLeftDescent_iff.mp hzi
    have hsiz_ne_x : cs.simple i * z ≠ x := fun h => by rw [h] at hlsiz; omega
    rw [(hkl x).2.2 (cs.simple i * z) hsiz_ne_x 0 le_rfl, zero_add, zero_add, hmu]
  -- Step 3: read off `KLStepLeft` from `klSimple_mul_kl_of_not_isLeftDescent`.
  have hform := klSimple_mul_kl_of_not_isLeftDescent cs hbar hkl hni
  refine ⟨cs.simple i, fun u =>
    (if u = cs.simple i * x then 1 else 0) +
    (if cs.length u < cs.length (cs.simple i * x) ∧ cs.IsLeftDescent u i then
      LaurentPolynomial.C ((heckeEvalOne cs (klSimple cs i * kl x) u).coeff 0) else 0),
    ?_, ?_⟩
  · conv_lhs => rw [kl_simple_eq cs hbar hkl i, hform]
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_filter]
  · dsimp only
    have hzne : z ≠ cs.simple i * x := fun h => by rw [h] at hlz; omega
    rw [if_neg hzne, zero_add, if_pos ⟨by omega, hzi⟩, hc0, map_one]
    exact one_ne_zero

/-- Main theorem resolving Remark 13 (Section 3.3) of Creedon-Mazorchuk (arXiv:2510.05817). -/
theorem main_proof :
    ∀ {B W : Type} [Fintype B] [DecidableEq B] [Group W] [Fintype W] [DecidableEq W]
      {M : CoxeterMatrix B} (cs : CoxeterSystem M W),
      (∃ (bar : HeckeAlgebra cs →+* HeckeAlgebra cs) (kl : W → HeckeAlgebra cs),
        IsBarInvolution cs bar ∧ IsKLBasis cs bar kl) ∧
      ∀ (bar : HeckeAlgebra cs →+* HeckeAlgebra cs) (kl : W → HeckeAlgebra cs),
        IsBarInvolution cs bar → IsKLBasis cs bar kl →
        ∀ w : W,
          ({x : W | KLLeftLE cs kl w x} =
            {y : W | ∃ a : W, y = a * w ∧ cs.length (a * w) = cs.length a + cs.length w}) ↔
          IsParabolicLongest cs w := by
  intro B W _ _ _ _ _ M cs
  refine ⟨exists_bar_and_kl cs, fun bar kl hbar hkl w => ⟨?_, ?_⟩⟩
  · -- Forward direction: Corollary 3.3.45 condition implies `IsParabolicLongest cs w`.
    intro heq
    apply parabolicLongest_of_leftWeak_eq_rightDescents cs w
    intro y0 hy0
    by_contra hnot
    -- Let `U_I = {z | R(w) ⊆ R(z)}` and `U(w) = {z | InvRoot w ⊆ InvRoot z}`.
    have hnonempty : (Finset.univ.filter fun z : W =>
        (∀ i : B, cs.IsRightDescent w i → cs.IsRightDescent z i) ∧
        ¬ InvRoot cs w ⊆ InvRoot cs z).Nonempty :=
      ⟨y0, Finset.mem_filter.mpr ⟨Finset.mem_univ y0, hy0, hnot⟩⟩
    obtain ⟨z, hzf, hzmax⟩ := Finset.exists_max_image _ cs.length hnonempty
    obtain ⟨hzR, hznot⟩ := (Finset.mem_filter.mp hzf).2
    obtain ⟨w₀, hw₀_max, hw₀_L, hw₀_R, hw₀_Phi⟩ := exists_longest_element cs
    have hzw₀ : z ≠ w₀ := by
      intro h; subst h
      exact hznot (fun v hv => hw₀_Phi.symm ▸ hv.1)
    -- Every `t` with `¬ IsLeftDescent z t` satisfies `s_t * z ∈ U(w)`.
    have hstep_in : ∀ t : B, ¬ cs.IsLeftDescent z t →
        InvRoot cs w ⊆ InvRoot cs (cs.simple t * z) := by
      intro t hnt
      have hstz_R : ∀ i : B, cs.IsRightDescent w i → cs.IsRightDescent (cs.simple t * z) i := by
        intro i hi
        have h1 := cs.isRightDescent_iff.mp (hzR i hi)
        have h2 := cs.not_isLeftDescent_iff.mp hnt
        have h3 : cs.length (cs.simple t * z * cs.simple i) ≤ 1 + cs.length (z * cs.simple i) := by
          rw [mul_assoc]
          simpa [cs.length_simple] using cs.length_mul_le (cs.simple t) (z * cs.simple i)
        unfold CoxeterSystem.IsRightDescent; omega
      by_contra hbad
      have hle := hzmax (cs.simple t * z) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstz_R, hbad⟩)
      have := cs.not_isLeftDescent_iff.mp hnt
      omega
    -- There exists at least one `t` with `¬ IsLeftDescent z t`.
    have hex_t : ∃ t : B, ¬ cs.IsLeftDescent z t := by
      by_contra hall
      push Not at hall
      -- Every `i` is a left descent of `z`, so `z = w₀`!
      have hPhi_z : InvRoot cs z⁻¹ = PhiPos cs := by
        apply Set.Subset.antisymm (fun _ h => h.1)
        intro v hv
        refine ⟨hv, ?_⟩
        have hv_sum : v = ∑ k : B, v k • eVec k := by
          ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
        rw [hv_sum, map_sum]
        have hall' : ∀ k : B, IsNegVec (geomRep cs z⁻¹ (eVec k)) := fun k =>
          geomRep_neg_of_isRightDescent cs (cs.isRightDescent_inv_iff.mpr (hall k))
        refine ⟨fun j => ?_, ?_⟩
        · simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_nonneg fun k _ => by
            have h1 : 0 ≤ v k := hv.2.1 k
            have h2 : 0 ≤ -(geomRep cs z⁻¹ (eVec k) j) := (hall' k).1 j
            nlinarith
        · obtain ⟨k₀, hk₀⟩ := hv.2.2
          obtain ⟨j₀, hj₀⟩ := (hall' k₀).2
          refine ⟨j₀, ?_⟩
          simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_pos' (fun k _ => by
              have h1 : 0 ≤ v k := hv.2.1 k
              have h2 : 0 ≤ -(geomRep cs z⁻¹ (eVec k) j₀) := (hall' k).1 j₀
              nlinarith)
            ⟨k₀, Finset.mem_univ k₀, by
              have : 0 < -(geomRep cs z⁻¹ (eVec k₀) j₀) := hj₀
              nlinarith⟩
      have hw₀_inv_Phi : InvRoot cs w₀⁻¹ = PhiPos cs := by
        apply Set.Subset.antisymm (fun _ h => h.1)
        intro v hv
        refine ⟨hv, ?_⟩
        have hv_sum : v = ∑ k : B, v k • eVec k := by
          ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
        rw [hv_sum, map_sum]
        have hall' : ∀ k : B, IsNegVec (geomRep cs w₀⁻¹ (eVec k)) := fun k =>
          geomRep_neg_of_isRightDescent cs (cs.isRightDescent_inv_iff.mpr (hw₀_L k))
        refine ⟨fun j => ?_, ?_⟩
        · simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_nonneg fun k _ => by
            have h1 : 0 ≤ v k := hv.2.1 k
            have h2 : 0 ≤ -(geomRep cs w₀⁻¹ (eVec k) j) := (hall' k).1 j
            nlinarith
        · obtain ⟨k₀, hk₀⟩ := hv.2.2
          obtain ⟨j₀, hj₀⟩ := (hall' k₀).2
          refine ⟨j₀, ?_⟩
          simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_pos' (fun k _ => by
              have h1 : 0 ≤ v k := hv.2.1 k
              have h2 : 0 ≤ -(geomRep cs w₀⁻¹ (eVec k) j₀) := (hall' k).1 j₀
              nlinarith)
            ⟨k₀, Finset.mem_univ k₀, by
              have : 0 < -(geomRep cs w₀⁻¹ (eVec k₀) j₀) := hj₀
              nlinarith⟩
      have : z⁻¹ = w₀⁻¹ := (invRoot_eq_iff_eq cs).mp (hPhi_z.trans hw₀_inv_Phi.symm)
      exact hzw₀ (inv_injective this)
    obtain ⟨t, hnt⟩ := hex_t
    -- Uniqueness of `t`: if `s ≠ t` also had `¬ IsLeftDescent z s`, their meet gives `z ∈ U(w)`!
    have ht_uniq : ∀ s : B, s ≠ t → cs.IsLeftDescent z s := by
      intro s hst
      by_contra hns
      apply hznot
      intro v hv
      have h1 := hstep_in t hnt hv
      have h2 := hstep_in s hns hv
      rw [(invRoot_simple_mul_of_not_isLeftDescent cs hnt).1] at h1
      rw [(invRoot_simple_mul_of_not_isLeftDescent cs hns).1] at h2
      rcases Set.mem_insert_iff.mp h1 with hvt | hmem
      · rcases Set.mem_insert_iff.mp h2 with hvs | hmem
        · exfalso
          have heq_e : eVec t = eVec s := (geomRep cs z⁻¹).injective (hvt.symm.trans hvs)
          have := congrFun heq_e s
          simp [eVec, Pi.single_eq_of_ne hst] at this
        · exact hmem
      · exact hmem
    -- Now prove `cs.simple t * z = w₀` via `klStepLeft_cov_of_star`!
    have hstz_L : ∀ s : B, cs.IsLeftDescent (cs.simple t * z) s := by
      intro s
      by_cases hst : s = t
      · subst hst; exact isLeftDescent_simple_mul_of_not cs hnt
      · by_contra hns
        have hzs : cs.IsLeftDescent z s := ht_uniq s hst
        have hstz_t : cs.IsLeftDescent (cs.simple t * z) t :=
          isLeftDescent_simple_mul_of_not cs hnt
        have hstep_kl : KLStepLeft cs kl (cs.simple t * z) z := by
          have := klStepLeft_cov_of_star cs hbar hkl hns hstz_t
            (by rwa [cs.simple_mul_simple_cancel_left])
          rwa [cs.simple_mul_simple_cancel_left] at this
        have hstz_U : cs.simple t * z ∈ {y : W | ∃ a : W, y = a * w ∧
            cs.length (a * w) = cs.length a + cs.length w} :=
          (invRoot_subset_iff_leftWeak cs w (cs.simple t * z)).mp (hstep_in t hnt)
        have hstz_KL : KLLeftLE cs kl w (cs.simple t * z) := by
          have : cs.simple t * z ∈ {x : W | KLLeftLE cs kl w x} := heq.symm ▸ hstz_U
          exact this
        have hz_KL : KLLeftLE cs kl w z := Relation.ReflTransGen.tail hstz_KL hstep_kl
        have hz_U : z ∈ {y : W | ∃ a : W, y = a * w ∧
            cs.length (a * w) = cs.length a + cs.length w} := heq ▸ hz_KL
        exact hznot ((invRoot_subset_iff_leftWeak cs w z).mpr hz_U)
    -- Therefore `cs.simple t * z = w₀`.
    have hstz_eq_w₀ : cs.simple t * z = w₀ := by
      have hPhi_stz : InvRoot cs (cs.simple t * z)⁻¹ = PhiPos cs := by
        apply Set.Subset.antisymm (fun _ h => h.1)
        intro v hv
        refine ⟨hv, ?_⟩
        have hv_sum : v = ∑ k : B, v k • eVec k := by
          ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
        rw [hv_sum, map_sum]
        have hall' : ∀ k : B, IsNegVec (geomRep cs (cs.simple t * z)⁻¹ (eVec k)) := fun k =>
          geomRep_neg_of_isRightDescent cs (cs.isRightDescent_inv_iff.mpr (hstz_L k))
        refine ⟨fun j => ?_, ?_⟩
        · simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_nonneg fun k _ => by
            have h1 : 0 ≤ v k := hv.2.1 k
            have h2 : 0 ≤ -(geomRep cs (cs.simple t * z)⁻¹ (eVec k) j) := (hall' k).1 j
            nlinarith
        · obtain ⟨k₀, hk₀⟩ := hv.2.2
          obtain ⟨j₀, hj₀⟩ := (hall' k₀).2
          refine ⟨j₀, ?_⟩
          simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_pos' (fun k _ => by
              have h1 : 0 ≤ v k := hv.2.1 k
              have h2 : 0 ≤ -(geomRep cs (cs.simple t * z)⁻¹ (eVec k) j₀) := (hall' k).1 j₀
              nlinarith)
            ⟨k₀, Finset.mem_univ k₀, by
              have : 0 < -(geomRep cs (cs.simple t * z)⁻¹ (eVec k₀) j₀) := hj₀
              nlinarith⟩
      have hw₀_inv_Phi : InvRoot cs w₀⁻¹ = PhiPos cs := by
        apply Set.Subset.antisymm (fun _ h => h.1)
        intro v hv
        refine ⟨hv, ?_⟩
        have hv_sum : v = ∑ k : B, v k • eVec k := by
          ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
        rw [hv_sum, map_sum]
        have hall' : ∀ k : B, IsNegVec (geomRep cs w₀⁻¹ (eVec k)) := fun k =>
          geomRep_neg_of_isRightDescent cs (cs.isRightDescent_inv_iff.mpr (hw₀_L k))
        refine ⟨fun j => ?_, ?_⟩
        · simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_nonneg fun k _ => by
            have h1 : 0 ≤ v k := hv.2.1 k
            have h2 : 0 ≤ -(geomRep cs w₀⁻¹ (eVec k) j) := (hall' k).1 j
            nlinarith
        · obtain ⟨k₀, hk₀⟩ := hv.2.2
          obtain ⟨j₀, hj₀⟩ := (hall' k₀).2
          refine ⟨j₀, ?_⟩
          simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
            smul_eq_mul, ← Finset.sum_neg_distrib]
          exact Finset.sum_pos' (fun k _ => by
              have h1 : 0 ≤ v k := hv.2.1 k
              have h2 : 0 ≤ -(geomRep cs w₀⁻¹ (eVec k) j₀) := (hall' k).1 j₀
              nlinarith)
            ⟨k₀, Finset.mem_univ k₀, by
              have : 0 < -(geomRep cs w₀⁻¹ (eVec k₀) j₀) := hj₀
              nlinarith⟩
      exact inv_injective ((invRoot_eq_iff_eq cs).mp (hPhi_stz.trans hw₀_inv_Phi.symm))
    -- Final contradiction via `r₀` with `ρ(w₀) e_{r₀} = -e_t`!
    obtain ⟨r₀, hr₀⟩ := longest_maps_simple_neg cs hw₀_R hw₀_Phi t
    have hz_eq : z = cs.simple t * w₀ := by
      rw [← hstz_eq_w₀, cs.simple_mul_simple_cancel_left]
    have hz_r₀_pos : IsPosVec (geomRep cs z (eVec r₀)) := by
      rw [hz_eq, map_mul, LinearEquiv.mul_apply, hr₀, geomRep_simple, map_neg,
        geomRefl_apply, geomReflFun_eVec_self, neg_neg]
      exact isPosVec_eVec t
    have hz_not_r₀ : ¬ cs.IsRightDescent z r₀ :=
      (geomRep_pos_iff_not_isRightDescent cs z r₀).mp hz_r₀_pos
    have hw_not_r₀ : ¬ cs.IsRightDescent w r₀ := fun h => hz_not_r₀ (hzR r₀ h)
    have her₀_not_w : eVec r₀ ∉ InvRoot cs w := by
      rwa [eVec_mem_invRoot_iff]
    have hinv_eq : geomRep cs z⁻¹ (eVec t) = eVec r₀ := by
      apply (geomRep cs z).injective
      rw [← LinearEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one,
        LinearEquiv.coe_one, id_eq, hz_eq, map_mul, LinearEquiv.mul_apply, hr₀,
        geomRep_simple, map_neg, geomRefl_apply, geomReflFun_eVec_self, neg_neg]
    have hPhi_ins : PhiPos cs = insert (eVec r₀) (InvRoot cs z) := by
      rw [← hw₀_Phi, ← hstz_eq_w₀, (invRoot_simple_mul_of_not_isLeftDescent cs hnt).1, hinv_eq]
    apply hznot
    intro v hv
    have hv_phi : v ∈ PhiPos cs := hv.1
    rw [hPhi_ins] at hv_phi
    rcases Set.mem_insert_iff.mp hv_phi with rfl | hmem
    · exact absurd hv her₀_not_w
    · exact hmem
  · -- Backward direction: `IsParabolicLongest cs w` implies Corollary 3.3.45 condition.
    rintro ⟨I, hwI, hmax⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hkl_le
      rw [← invRoot_subset_iff_leftWeak cs w x]
      intro v hv
      refine ⟨hv.1, ?_⟩
      have hv_zero : ∀ j : B, j ∉ I → v j = 0 := by
        intro j hj
        have hcoord := parabolic_preserves_outside_coord cs hwI v hj
        have h1 : 0 ≤ v j := hv.1.2.1 j
        have h2 : 0 ≤ -(geomRep cs w v j) := hv.2.1 j
        rw [hcoord] at h2
        linarith
      have hv_sum : v = ∑ k : B, v k • eVec k := by
        ext j; simp [eVec, Finset.sum_apply, Pi.single_apply]
      rw [hv_sum, map_sum]
      have hxR : ∀ k : B, k ∈ I → cs.IsRightDescent x k := fun k hk =>
        rightDescent_mono_of_klLeftLE cs hbar hkl hkl_le k
          ((isParabolicLongest_rightDescents cs hwI hmax k).mpr hk)
      have hall : ∀ k : B, k ∈ I → IsNegVec (geomRep cs x (eVec k)) := fun k hk =>
        geomRep_neg_of_isRightDescent cs (hxR k hk)
      refine ⟨fun j => ?_, ?_⟩
      · simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
          smul_eq_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_nonneg fun k _ => ?_
        by_cases hk : k ∈ I
        · have h1 : 0 ≤ v k := hv.1.2.1 k
          have h2 : 0 ≤ -(geomRep cs x (eVec k) j) := (hall k hk).1 j
          nlinarith
        · rw [hv_zero k hk, zero_mul, neg_zero]
      · obtain ⟨k₀, hk₀⟩ := hv.1.2.2
        have hk₀I : k₀ ∈ I := by
          by_contra h
          rw [hv_zero k₀ h] at hk₀; exact lt_irrefl 0 hk₀
        obtain ⟨j₀, hj₀⟩ := (hall k₀ hk₀I).2
        refine ⟨j₀, ?_⟩
        simp only [Pi.neg_apply, Finset.sum_apply, LinearEquiv.map_smul, Pi.smul_apply,
          smul_eq_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
        · by_cases hk : k ∈ I
          · have h1 : 0 ≤ v k := hv.1.2.1 k
            have h2 : 0 ≤ -(geomRep cs x (eVec k) j₀) := (hall k hk).1 j₀
            nlinarith
          · rw [hv_zero k hk, zero_mul, neg_zero]
        · have : 0 < -(geomRep cs x (eVec k₀) j₀) := hj₀
          nlinarith
    · rintro ⟨a, rfl, hl⟩
      exact klLeftLE_of_leftWeak cs hbar hkl rfl hl

end HeckeAndKL

end OMA_P_arxiv_2510_05817

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05817.main :=
  OMA_P_arxiv_2510_05817.main_proof
