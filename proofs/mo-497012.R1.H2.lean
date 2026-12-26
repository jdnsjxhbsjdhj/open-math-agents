import OMAReductions.R_mo_497012_R1
import Mathlib

-- Credit: @longvvy

namespace OMA.P_mo_497012_R1_H2

open OMA.S_mo_497012
open scoped Classical

section TitsRep

variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

private abbrev B (r : ℕ) := Fin (r + 1)

private lemma msimple_eq (i : B r) : M.toCoxeterSystem.simple i = M.simple i := rfl

private lemma msimple_mul_self (i : B r) : M.simple i * M.simple i = 1 :=
  M.toCoxeterSystem.simple_mul_simple_self i

private lemma mul_msimple_cancel_right (x : M.Group) (i : B r) :
    x * M.simple i * M.simple i = x :=
  M.toCoxeterSystem.simple_mul_simple_cancel_right i

private lemma msimple_mul_cancel_left (i : B r) (x : M.Group) :
    M.simple i * (M.simple i * x) = x :=
  M.toCoxeterSystem.simple_mul_simple_cancel_left i

private lemma inv_msimple (i : B r) : (M.simple i)⁻¹ = M.simple i :=
  M.toCoxeterSystem.inv_simple i

private lemma length_msimple (i : B r) : M.toCoxeterSystem.length (M.simple i) = 1 :=
  M.toCoxeterSystem.length_simple i

private lemma length_mul_msimple (x : M.Group) (i : B r) :
    M.toCoxeterSystem.length (x * M.simple i) = M.toCoxeterSystem.length x + 1 ∨
      M.toCoxeterSystem.length (x * M.simple i) + 1 = M.toCoxeterSystem.length x :=
  M.toCoxeterSystem.length_mul_simple x i

private lemma length_msimple_mul (x : M.Group) (i : B r) :
    M.toCoxeterSystem.length (M.simple i * x) = M.toCoxeterSystem.length x + 1 ∨
      M.toCoxeterSystem.length (M.simple i * x) + 1 = M.toCoxeterSystem.length x :=
  M.toCoxeterSystem.length_simple_mul x i

private lemma isRightDescent_m_iff (x : M.Group) (i : B r) :
    M.toCoxeterSystem.IsRightDescent x i ↔
      M.toCoxeterSystem.length (x * M.simple i) + 1 = M.toCoxeterSystem.length x :=
  M.toCoxeterSystem.isRightDescent_iff

private lemma not_isRightDescent_m_iff (x : M.Group) (i : B r) :
    ¬M.toCoxeterSystem.IsRightDescent x i ↔
      M.toCoxeterSystem.length (x * M.simple i) = M.toCoxeterSystem.length x + 1 :=
  M.toCoxeterSystem.not_isRightDescent_iff

private lemma isLeftDescent_m_iff (x : M.Group) (i : B r) :
    M.toCoxeterSystem.IsLeftDescent x i ↔
      M.toCoxeterSystem.length (M.simple i * x) + 1 = M.toCoxeterSystem.length x :=
  M.toCoxeterSystem.isLeftDescent_iff

private lemma not_isLeftDescent_m_iff (x : M.Group) (i : B r) :
    ¬M.toCoxeterSystem.IsLeftDescent x i ↔
      M.toCoxeterSystem.length (M.simple i * x) = M.toCoxeterSystem.length x + 1 :=
  M.toCoxeterSystem.not_isLeftDescent_iff

private lemma wordProd_cons_m (i : B r) (ω : List (B r)) :
    M.toCoxeterSystem.wordProd (i :: ω) = M.simple i * M.toCoxeterSystem.wordProd ω :=
  M.toCoxeterSystem.wordProd_cons i ω

private lemma wordProd_singleton_m (i : B r) :
    M.toCoxeterSystem.wordProd [i] = M.simple i :=
  M.toCoxeterSystem.wordProd_singleton i

private lemma wordProd_concat_m (i : B r) (ω : List (B r)) :
    M.toCoxeterSystem.wordProd (ω.concat i) = M.toCoxeterSystem.wordProd ω * M.simple i :=
  M.toCoxeterSystem.wordProd_concat i ω

private noncomputable def gramEntry (i j : B r) : ℝ :=
  if M i j = 0 then -1 else -Real.cos (Real.pi / (M i j : ℝ))

private lemma gramEntry_symm (i j : B r) : gramEntry M i j = gramEntry M j i := by
  simp only [gramEntry, M.symmetric i j]

private lemma gramEntry_self (i : B r) : gramEntry M i i = 1 := by
  simp [gramEntry]

private noncomputable def bform (u v : B r → ℝ) : ℝ :=
  ∑ i : B r, ∑ j : B r, u i * gramEntry M i j * v j

private lemma bform_symm (u v : B r → ℝ) : bform M u v = bform M v u := by
  unfold bform
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [gramEntry_symm]
  ring

private lemma bform_add_left (u₁ u₂ v : B r → ℝ) :
    bform M (u₁ + u₂) v = bform M u₁ v + bform M u₂ v := by
  simp only [bform, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma bform_smul_left (c : ℝ) (u v : B r → ℝ) :
    bform M (c • u) v = c * bform M u v := by
  simp only [bform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma bform_add_right (u v₁ v₂ : B r → ℝ) :
    bform M u (v₁ + v₂) = bform M u v₁ + bform M u v₂ := by
  rw [bform_symm, bform_add_left, bform_symm M v₁ u, bform_symm M v₂ u]

private lemma bform_smul_right (c : ℝ) (u v : B r → ℝ) :
    bform M u (c • v) = c * bform M u v := by
  rw [bform_symm, bform_smul_left, bform_symm]

private lemma bform_sub_left (u₁ u₂ v : B r → ℝ) :
    bform M (u₁ - u₂) v = bform M u₁ v - bform M u₂ v := by
  rw [sub_eq_add_neg, bform_add_left, ← neg_one_smul ℝ u₂, bform_smul_left]
  ring

private lemma bform_sub_right (u v₁ v₂ : B r → ℝ) :
    bform M u (v₁ - v₂) = bform M u v₁ - bform M u v₂ := by
  rw [bform_symm, bform_sub_left, bform_symm M v₁ u, bform_symm M v₂ u]

private noncomputable def eb (i : B r) : B r → ℝ := Pi.single i 1

private lemma bform_eb_left (i : B r) (v : B r → ℝ) :
    bform M (eb i) v = ∑ j : B r, gramEntry M i j * v j := by
  unfold bform eb
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma bform_eb_right (v : B r → ℝ) (i : B r) :
    bform M v (eb i) = ∑ j : B r, gramEntry M i j * v j := by
  rw [bform_symm, bform_eb_left]

private lemma bform_eb_eb (i j : B r) : bform M (eb i) (eb j) = gramEntry M i j := by
  rw [bform_eb_left, Finset.sum_eq_single j]
  · simp [eb]
  · intro k _ hkj
    simp [eb, Pi.single_eq_of_ne hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private noncomputable def refl (i : B r) : Module.End ℝ (B r → ℝ) where
  toFun v := v - (2 * bform M v (eb i)) • eb i
  map_add' u v := by
    rw [bform_add_left]
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  map_smul' c v := by
    rw [bform_smul_left]
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma refl_apply (i : B r) (v : B r → ℝ) :
    refl M i v = v - (2 * bform M v (eb i)) • eb i := rfl

private lemma refl_eb_self (i : B r) : refl M i (eb i) = -eb i := by
  rw [refl_apply, bform_eb_eb, gramEntry_self]
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  ring

private lemma refl_eb (i j : B r) :
    refl M i (eb j) = eb j - (2 * gramEntry M j i) • eb i := by
  rw [refl_apply, bform_eb_eb]

private lemma bform_refl (i : B r) (u v : B r → ℝ) :
    bform M (refl M i u) (refl M i v) = bform M u v := by
  simp only [refl_apply, bform_sub_left, bform_sub_right, bform_smul_left, bform_smul_right,
    bform_eb_eb, gramEntry_self]
  rw [bform_symm M (eb i) v]
  ring

private lemma refl_mul_self (i : B r) : refl M i * refl M i = 1 := by
  apply LinearMap.ext
  intro v
  ext k
  change (refl M i (refl M i v)) k = v k
  simp only [refl_apply, bform_sub_left, bform_smul_left, bform_eb_eb, gramEntry_self,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private noncomputable def cheb (θ : ℝ) (k : ℤ) : ℝ :=
  Real.sin ((k : ℝ) * θ) / Real.sin θ

private lemma cheb_zero (θ : ℝ) : cheb θ 0 = 0 := by simp [cheb]

private lemma cheb_one {θ : ℝ} (hθ : Real.sin θ ≠ 0) : cheb θ 1 = 1 := by
  simp [cheb, hθ]

private lemma cheb_neg_one {θ : ℝ} (hθ : Real.sin θ ≠ 0) : cheb θ (-1) = -1 := by
  simp [cheb, Real.sin_neg, hθ]

private lemma cheb_rec (θ : ℝ) (k : ℤ) :
    2 * Real.cos θ * cheb θ k - cheb θ (k - 1) = cheb θ (k + 1) := by
  unfold cheb
  have h1 : Real.sin (((k + 1 : ℤ) : ℝ) * θ) =
      Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ := by
    have : ((k + 1 : ℤ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [this, Real.sin_add]
  have h2 : Real.sin (((k - 1 : ℤ) : ℝ) * θ) =
      Real.sin ((k : ℝ) * θ) * Real.cos θ - Real.cos ((k : ℝ) * θ) * Real.sin θ := by
    have : ((k - 1 : ℤ) : ℝ) * θ = (k : ℝ) * θ - θ := by push_cast; ring
    rw [this, Real.sin_sub]
  rw [h1, h2]
  ring

private lemma refl_prod_pow_eb {i j : B r} (hm : M i j ≠ 0) (hij : i ≠ j) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    ((refl M i * refl M j) ^ k) (eb i) =
      cheb θ (2 * k + 1) • eb i + cheb θ (2 * k) • eb j ∧
    ((refl M i * refl M j) ^ k) (eb j) =
      (-cheb θ (2 * k)) • eb i + (-cheb θ (2 * k - 1)) • eb j := by
  intro θ
  have hm2 : 2 ≤ M i j := by
    have h1 := M.off_diagonal i j hij
    omega
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (M i j : ℝ))]
    have : (1 : ℝ) < (M i j : ℝ) := by exact_mod_cast (show 1 < M i j by omega)
    nlinarith [Real.pi_pos]
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hgram : gramEntry M i j = -Real.cos θ := by simp [gramEntry, hm, θ]
  have hgram' : gramEntry M j i = -Real.cos θ := by rw [gramEntry_symm, hgram]
  have hri_ei : refl M i (eb i) = -eb i := refl_eb_self M i
  have hri_ej : refl M i (eb j) = eb j + (2 * Real.cos θ) • eb i := by
    rw [refl_eb, hgram', mul_neg, neg_smul, sub_neg_eq_add]
  have hrj_ej : refl M j (eb j) = -eb j := refl_eb_self M j
  have hrj_ei : refl M j (eb i) = eb i + (2 * Real.cos θ) • eb j := by
    rw [refl_eb, hgram, mul_neg, neg_smul, sub_neg_eq_add]
  have hstep : ∀ a b : ℝ,
      (refl M i * refl M j) (a • eb i + b • eb j) =
        ((4 * Real.cos θ ^ 2 - 1) * a - 2 * Real.cos θ * b) • eb i +
        (2 * Real.cos θ * a - b) • eb j := by
    intro a b
    change refl M i (refl M j (a • eb i + b • eb j)) = _
    rw [map_add, map_smul, map_smul, hrj_ei, hrj_ej]
    rw [map_add, map_smul, map_smul, map_add, map_smul, map_neg, hri_ei, hri_ej]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  induction k with
  | zero =>
    constructor
    · simp [cheb_one hsin, cheb_zero]
    · simp [cheb_neg_one hsin, cheb_zero]
  | succ k ih =>
    rw [pow_succ']
    constructor
    · change (refl M i * refl M j) (((refl M i * refl M j) ^ k) (eb i)) = _
      rw [ih.1, hstep]
      have hc1 : 2 * Real.cos θ * cheb θ (2 * (k : ℤ) + 1) - cheb θ (2 * (k : ℤ)) =
          cheb θ (2 * (k : ℤ) + 2) := by
        simpa [add_sub_cancel_right, show (2 * (k : ℤ) + 1) + 1 = 2 * (k : ℤ) + 2 by ring] using
          cheb_rec θ (2 * (k : ℤ) + 1)
      have hc2 : 2 * Real.cos θ * cheb θ (2 * (k : ℤ) + 2) - cheb θ (2 * (k : ℤ) + 1) =
          cheb θ (2 * (k : ℤ) + 3) := by
        simpa [show (2 * (k : ℤ) + 2) - 1 = 2 * (k : ℤ) + 1 by ring,
          show (2 * (k : ℤ) + 2) + 1 = 2 * (k : ℤ) + 3 by ring] using cheb_rec θ (2 * (k : ℤ) + 2)
      have he1 : (4 * Real.cos θ ^ 2 - 1) * cheb θ (2 * (k : ℤ) + 1) -
          2 * Real.cos θ * cheb θ (2 * (k : ℤ)) = cheb θ (2 * ((k + 1 : ℕ) : ℤ) + 1) := by
        push_cast
        have : 2 * ((k : ℤ) + 1) + 1 = 2 * (k : ℤ) + 3 := by ring
        rw [this, ← hc2, ← hc1]
        ring
      have he2 : 2 * Real.cos θ * cheb θ (2 * (k : ℤ) + 1) - cheb θ (2 * (k : ℤ)) =
          cheb θ (2 * ((k + 1 : ℕ) : ℤ)) := by
        push_cast
        have : 2 * ((k : ℤ) + 1) = 2 * (k : ℤ) + 2 := by ring
        rw [this, ← hc1]
      rw [he1, he2]
    · change (refl M i * refl M j) (((refl M i * refl M j) ^ k) (eb j)) = _
      rw [ih.2, hstep]
      have hc1 : 2 * Real.cos θ * cheb θ (2 * (k : ℤ)) - cheb θ (2 * (k : ℤ) - 1) =
          cheb θ (2 * (k : ℤ) + 1) := cheb_rec θ (2 * (k : ℤ))
      have hc2 : 2 * Real.cos θ * cheb θ (2 * (k : ℤ) + 1) - cheb θ (2 * (k : ℤ)) =
          cheb θ (2 * (k : ℤ) + 2) := by
        simpa [add_sub_cancel_right, show (2 * (k : ℤ) + 1) + 1 = 2 * (k : ℤ) + 2 by ring] using
          cheb_rec θ (2 * (k : ℤ) + 1)
      have he1 : (4 * Real.cos θ ^ 2 - 1) * (-cheb θ (2 * (k : ℤ))) -
          2 * Real.cos θ * (-cheb θ (2 * (k : ℤ) - 1)) = -cheb θ (2 * ((k + 1 : ℕ) : ℤ)) := by
        push_cast
        have : 2 * ((k : ℤ) + 1) = 2 * (k : ℤ) + 2 := by ring
        rw [this, ← hc2, ← hc1]
        ring
      have he2 : 2 * Real.cos θ * (-cheb θ (2 * (k : ℤ))) - (-cheb θ (2 * (k : ℤ) - 1)) =
          -cheb θ (2 * ((k + 1 : ℕ) : ℤ) - 1) := by
        push_cast
        have : 2 * ((k : ℤ) + 1) - 1 = 2 * (k : ℤ) + 1 := by ring
        rw [this, ← hc1]
        ring
      rw [he1, he2]

private lemma refl_isLiftable : M.IsLiftable (refl M) := by
  intro i j
  by_cases hm : M i j = 0
  · simp [hm]
  by_cases hij : i = j
  · subst hij
    simp [refl_mul_self]
  have hm2 : 2 ≤ M i j := by
    have := M.off_diagonal i j hij
    omega
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
    have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
  have h2mθ : (2 * (m : ℝ)) * θ = 2 * Real.pi := by
    dsimp [θ]; field_simp [hm_ne]
  have hcheb0 : cheb θ (2 * m) = 0 := by
    unfold cheb
    have : ((2 * m : ℤ) : ℝ) * θ = 2 * Real.pi := by push_cast; exact h2mθ
    rw [this, Real.sin_two_pi, zero_div]
  have hcheb1 : cheb θ (2 * m + 1) = 1 := by
    unfold cheb
    have : ((2 * m + 1 : ℤ) : ℝ) * θ = θ + 2 * Real.pi := by push_cast; linarith
    rw [this, Real.sin_add_two_pi, div_self hsin_ne]
  have hchebm1 : cheb θ (2 * m - 1) = -1 := by
    unfold cheb
    have : ((2 * m - 1 : ℤ) : ℝ) * θ = -θ + 2 * Real.pi := by push_cast; linarith
    rw [this, Real.sin_add_two_pi, Real.sin_neg, neg_div, div_self hsin_ne]
  have hpow := refl_prod_pow_eb M hm hij m
  have hei : ((refl M i * refl M j) ^ m) (eb i) = eb i := by
    have := hpow.1
    rw [hcheb1, hcheb0] at this
    simpa using this
  have hej : ((refl M i * refl M j) ^ m) (eb j) = eb j := by
    have := hpow.2
    rw [hcheb0, hchebm1] at this
    simpa using this
  apply LinearMap.ext
  intro v
  have hgram : gramEntry M i j = -Real.cos θ := by simp [gramEntry, hm, θ, m]
  have hgram' : gramEntry M j i = -Real.cos θ := by rw [gramEntry_symm, hgram]
  set s2 := Real.sin θ ^ 2
  have hs2_ne : s2 ≠ 0 := pow_ne_zero 2 hsin_ne
  set bi := bform M v (eb i)
  set bj := bform M v (eb j)
  set a := (bi + Real.cos θ * bj) / s2
  set b := (bj + Real.cos θ * bi) / s2
  set w := v - a • eb i - b • eb j
  have hcs : s2 = 1 - Real.cos θ ^ 2 := by
    dsimp [s2]; linarith [Real.sin_sq_add_cos_sq θ]
  have hwi : bform M w (eb i) = 0 := by
    simp only [w, bform_sub_left, bform_smul_left, bform_eb_eb, gramEntry_self, hgram']
    dsimp [a, b, bi, bj]
    field_simp [hs2_ne]
    rw [hcs]
    ring
  have hwj : bform M w (eb j) = 0 := by
    simp only [w, bform_sub_left, bform_smul_left, bform_eb_eb, gramEntry_self, hgram]
    dsimp [a, b, bi, bj]
    field_simp [hs2_ne]
    rw [hcs]
    ring
  have hw_fix : (refl M i * refl M j) w = w := by
    change refl M i (refl M j w) = w
    have h1 : refl M j w = w := by rw [refl_apply, hwj]; simp
    rw [h1, refl_apply, hwi]; simp
  have hw_pow : ∀ n : ℕ, ((refl M i * refl M j) ^ n) w = w := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ']
      change (refl M i * refl M j) (((refl M i * refl M j) ^ n) w) = w
      rw [ih, hw_fix]
  have hv_eq : v = w + a • eb i + b • eb j := by
    dsimp [w]; abel
  conv_lhs => rw [hv_eq]
  rw [map_add, map_add, map_smul, map_smul, hw_pow m, hei, hej, ← hv_eq]
  rfl

private noncomputable def titsRep : M.Group →* Module.End ℝ (B r → ℝ) :=
  M.toCoxeterSystem.lift ⟨refl M, refl_isLiftable M⟩

private lemma titsRep_simple (i : B r) : titsRep M (M.simple i) = refl M i :=
  M.toCoxeterSystem.lift_apply_simple (refl_isLiftable M) i

private lemma bform_titsRep (w : M.Group) (u v : B r → ℝ) :
    bform M (titsRep M w u) (titsRep M w v) = bform M u v := by
  refine M.toCoxeterSystem.simple_induction_left
    (p := fun w => bform M (titsRep M w u) (titsRep M w v) = bform M u v) w
    (by simp) fun x i ih => ?_
  rw [map_mul]
  change bform M (titsRep M (M.simple i) (titsRep M x u))
    (titsRep M (M.simple i) (titsRep M x v)) = bform M u v
  rw [titsRep_simple, bform_refl, ih]

private def IsPos (v : B r → ℝ) : Prop :=
  v ≠ 0 ∧ ∀ j : B r, 0 ≤ v j

private lemma isPos_eb (i : B r) : IsPos (eb i) := by
  refine ⟨?_, fun j => ?_⟩
  · intro h
    have := congrFun h i
    simp [eb] at this
  · by_cases h : j = i
    · subst h; simp [eb]
    · simp [eb, Pi.single_eq_of_ne h]

private lemma not_isPos_neg {v : B r → ℝ} (hv : IsPos v) : ¬IsPos (-v) := by
  intro hneg
  apply hv.1
  ext j
  have h1 := hv.2 j
  have h2 := hneg.2 j
  simp only [Pi.neg_apply, Pi.zero_apply] at h2 ⊢
  linarith

private lemma isPos_add_smul {u v : B r → ℝ} {a b : ℝ}
    (hu : IsPos u) (hv : IsPos v) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    IsPos (a • u + b • v) := by
  refine ⟨?_, fun k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hu.2 k, hv.2 k]⟩
  intro hzero
  by_cases ha0 : 0 < a
  · apply hu.1
    ext k
    have hk := congrFun hzero k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
    have : 0 ≤ b * v k := mul_nonneg hb (hv.2 k)
    have : 0 ≤ a * u k := mul_nonneg ha (hu.2 k)
    nlinarith
  · have hb0 : 0 < b := by linarith
    apply hv.1
    ext k
    have hk := congrFun hzero k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hk ⊢
    have : 0 ≤ a * u k := mul_nonneg ha (hu.2 k)
    have : 0 ≤ b * v k := mul_nonneg hb (hv.2 k)
    nlinarith

private lemma titsRep_alternatingWord_eb {i j : B r} (hij : i ≠ j) (k : ℕ)
    (hk : M i j ≠ 0 → k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧
      titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) (eb i) =
        a • eb i + b • eb j := by
  by_cases hm : M i j = 0
  · have hri_ei : refl M i (eb i) = -eb i := refl_eb_self M i
    have hri_ej : refl M i (eb j) = eb j + (2 : ℝ) • eb i := by
      rw [refl_eb, gramEntry_symm]; simp [gramEntry, hm, sub_neg_eq_add]
    have hrj_ej : refl M j (eb j) = -eb j := refl_eb_self M j
    have hrj_ei : refl M j (eb i) = eb i + (2 : ℝ) • eb j := by
      rw [refl_eb]; simp [gramEntry, hm, sub_neg_eq_add]
    suffices h : titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) (eb i) =
        if Even k then ((k + 1 : ℕ) : ℝ) • eb i + (k : ℝ) • eb j
        else (k : ℝ) • eb i + ((k + 1 : ℕ) : ℝ) • eb j by
      rw [h]
      split_ifs
      · exact ⟨(k + 1 : ℕ), k, by positivity, by positivity, by positivity, rfl⟩
      · exact ⟨k, (k + 1 : ℕ), by positivity, by positivity, by positivity, rfl⟩
    clear hk
    induction k with
    | zero => simp [CoxeterSystem.alternatingWord]
    | succ k ih =>
      rw [CoxeterSystem.alternatingWord_succ', M.toCoxeterSystem.wordProd_cons, map_mul]
      change titsRep M (M.simple _)
        (titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) (eb i)) = _
      rw [ih, titsRep_simple]
      by_cases he : Even k
      · have ho : ¬Even (k + 1) := by simp [he, parity_simps]
        simp only [he, ho, ↓reduceIte, map_add, map_smul, hrj_ei, hrj_ej]
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        push_cast
        ring
      · have he' : Even (k + 1) := by
          rw [Nat.even_add_one]; exact he
        simp only [he, he', ↓reduceIte, map_add, map_smul, hri_ei, hri_ej]
        ext x
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        push_cast
        ring
  · have hkm : k < M i j := hk hm
    have hm2 : 2 ≤ M i j := by
      have := M.off_diagonal i j hij
      omega
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (m : ℝ))]
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hsin_ne : Real.sin θ ≠ 0 := ne_of_gt hsin_pos
    have hgram : gramEntry M i j = -Real.cos θ := by simp [gramEntry, hm, θ, m]
    have hgram' : gramEntry M j i = -Real.cos θ := by rw [gramEntry_symm, hgram]
    have hri_ei : refl M i (eb i) = -eb i := refl_eb_self M i
    have hri_ej : refl M i (eb j) = eb j + (2 * Real.cos θ) • eb i := by
      rw [refl_eb, hgram', mul_neg, neg_smul, sub_neg_eq_add]
    have hrj_ej : refl M j (eb j) = -eb j := refl_eb_self M j
    have hrj_ei : refl M j (eb i) = eb i + (2 * Real.cos θ) • eb j := by
      rw [refl_eb, hgram, mul_neg, neg_smul, sub_neg_eq_add]
    have hform : ∀ n : ℕ,
        titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j n)) (eb i) =
          if Even n then cheb θ (n + 1) • eb i + cheb θ n • eb j
          else cheb θ n • eb i + cheb θ (n + 1) • eb j := by
      intro n
      induction n with
      | zero => simp [CoxeterSystem.alternatingWord, cheb_one hsin_ne, cheb_zero]
      | succ n ih =>
        rw [CoxeterSystem.alternatingWord_succ', M.toCoxeterSystem.wordProd_cons, map_mul]
        change titsRep M (M.simple _)
          (titsRep M (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j n)) (eb i)) = _
        rw [ih, titsRep_simple]
        have hrec : 2 * Real.cos θ * cheb θ ((n : ℤ) + 1) - cheb θ (n : ℤ) =
            cheb θ (((n + 1 : ℕ) : ℤ) + 1) := by
          have := cheb_rec θ ((n : ℤ) + 1)
          simpa [add_sub_cancel_right, Nat.cast_add, add_assoc] using this
        by_cases he : Even n
        · have ho : ¬Even (n + 1) := by simp [he, parity_simps]
          simp only [he, ho, ↓reduceIte, map_add, map_smul, hrj_ei, hrj_ej]
          ext x
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
          rw [hcast]
          have hrec' : 2 * Real.cos θ * cheb θ ((n : ℤ) + 1) - cheb θ (n : ℤ) =
              cheb θ ((n : ℤ) + 1 + 1) := by
            simpa [hcast] using hrec
          linarith [congrArg (· * eb j x) hrec']
        · have he' : Even (n + 1) := by rw [Nat.even_add_one]; exact he
          simp only [he, he', ↓reduceIte, map_add, map_smul, hri_ei, hri_ej]
          ext x
          simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
          have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
          rw [hcast]
          have hrec' : 2 * Real.cos θ * cheb θ ((n : ℤ) + 1) - cheb θ (n : ℤ) =
              cheb θ ((n : ℤ) + 1 + 1) := by
            simpa [hcast] using hrec
          linarith [congrArg (· * eb i x) hrec']
    have hnonneg : ∀ t : ℕ, t ≤ m → 0 ≤ cheb θ t := by
      intro t ht
      unfold cheb
      apply div_nonneg _ (le_of_lt hsin_pos)
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · positivity
      · have ht' : (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast ht
        have : ((t : ℤ) : ℝ) * θ = ((t : ℝ) / (m : ℝ)) * Real.pi := by
          dsimp [θ]; push_cast; ring
        rw [this]
        have hdiv : (t : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr ht'
        nlinarith [Real.pi_pos]
    have hpos : ∀ t : ℕ, 0 < t → t < m → 0 < cheb θ t := by
      intro t ht0 htm
      unfold cheb
      apply div_pos _ hsin_pos
      apply Real.sin_pos_of_pos_of_lt_pi
      · have : (0 : ℝ) < ((t : ℤ) : ℝ) := by exact_mod_cast ht0
        exact mul_pos this hθ_pos
      · have ht' : (t : ℝ) < (m : ℝ) := by exact_mod_cast htm
        have : ((t : ℤ) : ℝ) * θ = ((t : ℝ) / (m : ℝ)) * Real.pi := by
          dsimp [θ]; push_cast; ring
        rw [this]
        have hdiv : (t : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr ht'
        nlinarith [Real.pi_pos]
    have hcheb_k : 0 ≤ cheb θ k := hnonneg k (le_of_lt hkm)
    have hcheb_k1 : 0 ≤ cheb θ (k + 1) := hnonneg (k + 1) hkm
    have hsum_pos : 0 < cheb θ k + cheb θ (k + 1) := by
      by_cases hk0 : k = 0
      · subst hk0
        have h1 : 0 < cheb θ 1 := by rw [cheb_one hsin_ne]; norm_num
        simp only [Nat.cast_zero, zero_add] at hcheb_k hcheb_k1 ⊢
        linarith
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have := hpos k hk_pos hkm
        linarith
    rw [hform k]
    split_ifs
    · exact ⟨cheb θ (k + 1), cheb θ k, hcheb_k1, hcheb_k, by linarith, rfl⟩
    · exact ⟨cheb θ k, cheb θ (k + 1), hcheb_k, hcheb_k1, hsum_pos, rfl⟩

private lemma exists_dihedral_min (w : M.Group) (i j : B r)
    (hi : ¬M.toCoxeterSystem.IsRightDescent w i)
    (hj : M.toCoxeterSystem.IsRightDescent w j) :
    ∃ (w' : M.Group) (k : ℕ), 1 ≤ k ∧
      w = w' * M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k) ∧
      M.toCoxeterSystem.length w = M.toCoxeterSystem.length w' + k ∧
      ¬M.toCoxeterSystem.IsRightDescent w' i ∧
      ¬M.toCoxeterSystem.IsRightDescent w' j := by
  have aux : ∀ (n : ℕ) (z : M.Group) (a b : B r),
      M.toCoxeterSystem.length z = n →
      ¬M.toCoxeterSystem.IsRightDescent z a →
      M.toCoxeterSystem.IsRightDescent z b →
      ∃ (w' : M.Group) (k : ℕ), 1 ≤ k ∧
        z = w' * M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord a b k) ∧
        M.toCoxeterSystem.length z = M.toCoxeterSystem.length w' + k ∧
        ¬M.toCoxeterSystem.IsRightDescent w' a ∧
        ¬M.toCoxeterSystem.IsRightDescent w' b := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro z a b hlen ha hb
      set z₁ := z * M.simple b
      have hz₁_len : M.toCoxeterSystem.length z₁ + 1 = n := by
        rw [← hlen]
        exact (isRightDescent_m_iff M z b).mp hb
      have hz₁_b : ¬M.toCoxeterSystem.IsRightDescent z₁ b := by
        exact M.toCoxeterSystem.isRightDescent_iff_not_isRightDescent_mul.mp hb
      by_cases hz₁_a : M.toCoxeterSystem.IsRightDescent z₁ a
      · obtain ⟨w', k, hk1, hz₁_eq, hz₁_len_eq, hw'b, hw'a⟩ :=
          ih (M.toCoxeterSystem.length z₁) (by omega) z₁ b a rfl hz₁_b hz₁_a
        refine ⟨w', k + 1, by omega, ?_, ?_, hw'a, hw'b⟩
        · rw [CoxeterSystem.alternatingWord_succ, wordProd_concat_m,
            ← mul_assoc, ← hz₁_eq, mul_msimple_cancel_right]
        · omega
      · refine ⟨z₁, 1, le_rfl, ?_, ?_, hz₁_a, hz₁_b⟩
        · simp only [CoxeterSystem.alternatingWord, List.concat_nil, wordProd_singleton_m, z₁,
            mul_msimple_cancel_right]
        · omega
  exact aux (M.toCoxeterSystem.length w) w i j rfl hi hj

private lemma isPos_titsRep_eb_of_not_isRightDescent (w : M.Group) (i : B r)
    (hi : ¬M.toCoxeterSystem.IsRightDescent w i) :
    IsPos (titsRep M w (eb i)) := by
  have aux : ∀ n : ℕ, ∀ w : M.Group, M.toCoxeterSystem.length w = n →
      ∀ i : B r, ¬M.toCoxeterSystem.IsRightDescent w i → IsPos (titsRep M w (eb i)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hlen i hi
      by_cases hw : w = 1
      · subst hw
        simpa using isPos_eb i
      obtain ⟨j, hj⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hw
      have hij : i ≠ j := by
        rintro rfl
        exact hi hj
      obtain ⟨w', k, hk1, hw_eq, hlen_eq, hw'i, hw'j⟩ :=
        exists_dihedral_min M w i j hi hj
      have hlen_lt : M.toCoxeterSystem.length w' < n := by omega
      have hpos_i : IsPos (titsRep M w' (eb i)) := ih _ hlen_lt w' rfl i hw'i
      have hpos_j : IsPos (titsRep M w' (eb j)) := ih _ hlen_lt w' rfl j hw'j
      have hred : M.toCoxeterSystem.IsReduced (CoxeterSystem.alternatingWord i j k) := by
        unfold CoxeterSystem.IsReduced
        have hle1 := M.toCoxeterSystem.length_wordProd_le (CoxeterSystem.alternatingWord i j k)
        have hle2 := M.toCoxeterSystem.length_mul_le w'
          (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k))
        rw [← hw_eq, hlen_eq] at hle2
        rw [CoxeterSystem.length_alternatingWord] at hle1 ⊢
        omega
      have hk_lt : M i j ≠ 0 → k < M i j := by
        intro hm
        have hle : k ≤ M i j := by
          by_contra hgt
          push Not at hgt
          exact M.toCoxeterSystem.not_isReduced_alternatingWord i j hm hgt hred
        by_contra hnotlt
        have hkeq : k = M i j := by omega
        have hm_pos : 1 ≤ M i j := Nat.pos_of_ne_zero hm
        have hbraid : M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j (M i j)) =
            M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord j i (M i j)) := by
          have hb := M.toCoxeterSystem.wordProd_braidWord_eq i j
          simpa [CoxeterSystem.braidWord, M.symmetric j i] using hb
        have hbraid_split :
            M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord j i (M i j)) =
            M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)) *
              M.simple i := by
          have hm' : M i j = (M i j - 1) + 1 := by omega
          conv_lhs => rw [hm', CoxeterSystem.alternatingWord_succ]
          exact wordProd_concat_m M i _
        have hws : w * M.simple i =
            w' * M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)) := by
          rw [hw_eq, hkeq, hbraid, hbraid_split, mul_assoc, mul_msimple_cancel_right]
        have hlen_ws : M.toCoxeterSystem.length (w * M.simple i) ≤
            M.toCoxeterSystem.length w' + (M i j - 1) := by
          rw [hws]
          calc M.toCoxeterSystem.length
                (w' * M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1)))
              ≤ M.toCoxeterSystem.length w' +
                M.toCoxeterSystem.length
                  (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j (M i j - 1))) :=
                M.toCoxeterSystem.length_mul_le _ _
            _ ≤ M.toCoxeterSystem.length w' + (CoxeterSystem.alternatingWord i j (M i j - 1)).length :=
                Nat.add_le_add_left (M.toCoxeterSystem.length_wordProd_le _) _
            _ = M.toCoxeterSystem.length w' + (M i j - 1) := by
                rw [CoxeterSystem.length_alternatingWord]
        have hnotd := (not_isRightDescent_m_iff M w i).mp hi
        omega
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_eb M hij k hk_lt
      rw [hw_eq, map_mul]
      change titsRep M w' (titsRep M
        (M.toCoxeterSystem.wordProd (CoxeterSystem.alternatingWord i j k)) (eb i)) |> IsPos
      rw [halt, map_add, map_smul, map_smul]
      exact isPos_add_smul hpos_i hpos_j ha hb hab
  exact aux (M.toCoxeterSystem.length w) w rfl i hi

private lemma isPos_neg_titsRep_eb_of_isRightDescent (w : M.Group) (i : B r)
    (hi : M.toCoxeterSystem.IsRightDescent w i) :
    IsPos (-titsRep M w (eb i)) := by
  have h1 : ¬M.toCoxeterSystem.IsRightDescent (w * M.simple i) i :=
    M.toCoxeterSystem.isRightDescent_iff_not_isRightDescent_mul.mp hi
  have h2 := isPos_titsRep_eb_of_not_isRightDescent M (w * M.simple i) i h1
  have heq : titsRep M (w * M.simple i) (eb i) = -titsRep M w (eb i) := by
    rw [map_mul]
    change titsRep M w (titsRep M (M.simple i) (eb i)) = -titsRep M w (eb i)
    rw [titsRep_simple, refl_eb_self, map_neg]
  rwa [heq] at h2

private lemma titsRep_injective : Function.Injective (titsRep M) := by
  intro x y hxy
  have h1 : titsRep M (x⁻¹ * y) = 1 := by
    rw [map_mul, ← hxy, ← map_mul, inv_mul_cancel, map_one]
  suffices hz : x⁻¹ * y = 1 by
    exact inv_mul_eq_one.mp hz
  by_contra hne
  obtain ⟨i, hi⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hne
  have hneg := isPos_neg_titsRep_eb_of_isRightDescent M (x⁻¹ * y) i hi
  rw [h1] at hneg
  exact not_isPos_neg (isPos_eb i) hneg

private lemma refl_neg_pos_eq_eb {a : B r} {v : B r → ℝ}
    (hv : IsPos v) (hneg : IsPos (-refl M a v)) (hnorm : bform M v v = 1) :
    v = eb a := by
  have hzero : ∀ b : B r, b ≠ a → v b = 0 := by
    intro b hba
    have h1 := hv.2 b
    have h2 := hneg.2 b
    simp only [Pi.neg_apply, refl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eb,
      Pi.single_eq_of_ne hba, mul_zero, sub_zero] at h2
    linarith
  have hv_eq : v = (v a) • eb a := by
    ext b
    by_cases hba : b = a
    · subst hba; simp [eb]
    · simp [eb, Pi.single_eq_of_ne hba, hzero b hba]
  have hsq : (v a) ^ 2 = 1 := by
    have := hnorm
    rw [hv_eq, bform_smul_left, bform_smul_right, bform_eb_eb, gramEntry_self] at this
    linarith
  have hva_nonneg : 0 ≤ v a := hv.2 a
  have hva : v a = 1 := by nlinarith
  rw [hv_eq, hva, one_smul]

private lemma titsRep_reflection_root {t : M.Group} (ht : M.toCoxeterSystem.IsReflection t) :
    ∃ α : B r → ℝ, IsPos α ∧ bform M α α = 1 ∧
      (∀ w : M.Group, IsPos (titsRep M w α) ∨ IsPos (-titsRep M w α)) ∧
      (∀ v : B r → ℝ, titsRep M t v = v - (2 * bform M v α) • α) := by
  obtain ⟨u, i, rfl⟩ := ht
  have hchoice : ∃ α : B r → ℝ, (α = titsRep M u (eb i) ∨ α = -titsRep M u (eb i)) ∧ IsPos α := by
    by_cases hd : M.toCoxeterSystem.IsRightDescent u i
    · exact ⟨-titsRep M u (eb i), Or.inr rfl, isPos_neg_titsRep_eb_of_isRightDescent M u i hd⟩
    · exact ⟨titsRep M u (eb i), Or.inl rfl, isPos_titsRep_eb_of_not_isRightDescent M u i hd⟩
  obtain ⟨α, hα_eq, hα_pos⟩ := hchoice
  refine ⟨α, hα_pos, ?_, ?_, ?_⟩
  · rcases hα_eq with rfl | rfl
    · rw [bform_titsRep, bform_eb_eb, gramEntry_self]
    · rw [← neg_one_smul ℝ, bform_smul_left, bform_smul_right, bform_titsRep, bform_eb_eb,
        gramEntry_self]
      ring
  · intro w
    by_cases hd : M.toCoxeterSystem.IsRightDescent (w * u) i
    · have hp := isPos_neg_titsRep_eb_of_isRightDescent M (w * u) i hd
      rw [map_mul] at hp
      rcases hα_eq with rfl | rfl
      · exact Or.inr hp
      · left; simpa [map_neg] using hp
    · have hp := isPos_titsRep_eb_of_not_isRightDescent M (w * u) i hd
      rw [map_mul] at hp
      rcases hα_eq with rfl | rfl
      · exact Or.inl hp
      · right; simpa [map_neg] using hp
  · intro v
    have hconj : titsRep M (u * M.simple i * u⁻¹) v =
        v - (2 * bform M v (titsRep M u (eb i))) • titsRep M u (eb i) := by
      have h1 : titsRep M (u * M.simple i * u⁻¹) v =
          titsRep M u (refl M i (titsRep M u⁻¹ v)) := by
        simp [map_mul, titsRep_simple]
      rw [h1, refl_apply, map_sub, map_smul]
      have huu : titsRep M u (titsRep M u⁻¹ v) = v := by
        change (titsRep M u * titsRep M u⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      have hbf : bform M (titsRep M u⁻¹ v) (eb i) = bform M v (titsRep M u (eb i)) := by
        rw [← bform_titsRep M u (titsRep M u⁻¹ v) (eb i), huu]
      rw [huu, hbf]
    rw [msimple_eq, hconj]
    rcases hα_eq with rfl | rfl
    · rfl
    · rw [← neg_one_smul ℝ (titsRep M u (eb i)), bform_smul_right]
      ext k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring

private lemma strong_exchange_of_neg {ω : List (B r)} {t : M.Group} {α : B r → ℝ}
    (hα_pos : IsPos α) (hα_norm : bform M α α = 1)
    (hα_sign : ∀ w : M.Group, IsPos (titsRep M w α) ∨ IsPos (-titsRep M w α))
    (hα_refl : ∀ v : B r → ℝ, titsRep M t v = v - (2 * bform M v α) • α)
    (hneg : IsPos (-titsRep M (M.toCoxeterSystem.wordProd ω) α)) :
    ∃ j < ω.length,
      M.toCoxeterSystem.wordProd ω * t = M.toCoxeterSystem.wordProd (ω.eraseIdx j) := by
  let P : ℕ → Prop := fun k => IsPos (titsRep M (M.toCoxeterSystem.wordProd (ω.drop k)) α)
  have hP_end : P ω.length := by
    simp only [P, List.drop_length, CoxeterSystem.wordProd_nil, map_one]
    exact hα_pos
  have hP_zero : ¬P 0 := by
    simp only [P, List.drop_zero]
    intro hp
    exact not_isPos_neg hp hneg
  have hex : ∃ j < ω.length, ¬P j ∧ P (j + 1) := by
    have hmin : ∃ m, P m := ⟨ω.length, hP_end⟩
    let m := Nat.find hmin
    have hm : P m := Nat.find_spec hmin
    have hm_ne : m ≠ 0 := by
      intro h0; rw [h0] at hm; exact hP_zero hm
    have hm_le : m ≤ ω.length := Nat.find_min' hmin hP_end
    refine ⟨m - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩
    exact Nat.find_min hmin (by omega)
  obtain ⟨j, hj, hnotPj, hPj1⟩ := hex
  set u := M.toCoxeterSystem.wordProd (ω.drop (j + 1))
  set a := ω[j]
  have hdrop : ω.drop j = a :: ω.drop (j + 1) := List.drop_eq_getElem_cons hj
  have hneg_j : IsPos (-refl M a (titsRep M u α)) := by
    rcases hα_sign (M.toCoxeterSystem.wordProd (ω.drop j)) with hp | hn
    · exact absurd hp hnotPj
    · rw [hdrop, M.toCoxeterSystem.wordProd_cons, map_mul] at hn
      simpa [titsRep_simple, u] using hn
  have huα : titsRep M u α = eb a :=
    refl_neg_pos_eq_eb M hPj1 hneg_j (by rw [bform_titsRep, hα_norm])
  have hconj_eq : u * t * u⁻¹ = M.simple a := by
    apply titsRep_injective M
    apply LinearMap.ext
    intro v
    have h1 : titsRep M (u * t * u⁻¹) v = titsRep M u (titsRep M t (titsRep M u⁻¹ v)) := by
      simp [map_mul]
    rw [h1, hα_refl, map_sub, map_smul]
    have huu : titsRep M u (titsRep M u⁻¹ v) = v := by
      change (titsRep M u * titsRep M u⁻¹) v = v
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    have hbf : bform M (titsRep M u⁻¹ v) α = bform M v (eb a) := by
      rw [← bform_titsRep M u (titsRep M u⁻¹ v) α, huu, huα]
    rw [huu, huα, hbf, titsRep_simple, refl_apply]
  have hut : u * t = M.simple a * u := by
    calc u * t = (u * t * u⁻¹) * u := by group
      _ = M.simple a * u := by rw [hconj_eq]
  refine ⟨j, hj, ?_⟩
  have hsplit : ω = ω.take j ++ a :: ω.drop (j + 1) := by
    rw [← hdrop, List.take_append_drop]
  have herase : ω.eraseIdx j = ω.take j ++ ω.drop (j + 1) :=
    List.eraseIdx_eq_take_drop_succ ω j
  rw [herase]
  conv_lhs => rw [hsplit]
  simp only [M.toCoxeterSystem.wordProd_append, wordProd_cons_m]
  rw [mul_assoc, mul_assoc, hut, ← mul_assoc (M.simple a), msimple_mul_self, one_mul]

private lemma strong_exchange_right {ω : List (B r)} {t : M.Group}
    (ht : M.toCoxeterSystem.IsReflection t)
    (hlt : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω * t) <
      M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω)) :
    ∃ j < ω.length,
      M.toCoxeterSystem.wordProd ω * t = M.toCoxeterSystem.wordProd (ω.eraseIdx j) := by
  obtain ⟨α, hα_pos, hα_norm, hα_sign, hα_refl⟩ := titsRep_reflection_root M ht
  have hneg : IsPos (-titsRep M (M.toCoxeterSystem.wordProd ω) α) := by
    rcases hα_sign (M.toCoxeterSystem.wordProd ω) with hp | hn
    · exfalso
      obtain ⟨η, hη_red, hη_eq⟩ :=
        M.toCoxeterSystem.exists_isReduced (M.toCoxeterSystem.wordProd ω * t)
      have htα : titsRep M t α = -α := by
        rw [hα_refl, hα_norm]
        ext k
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        ring
      have hneg' : IsPos (-titsRep M (M.toCoxeterSystem.wordProd η) α) := by
        rw [← hη_eq, map_mul]
        change IsPos (-titsRep M (M.toCoxeterSystem.wordProd ω) (titsRep M t α))
        rw [htα, map_neg, neg_neg]
        exact hp
      obtain ⟨j, hj, hdel⟩ := strong_exchange_of_neg M hα_pos hα_norm hα_sign hα_refl hneg'
      have hback : M.toCoxeterSystem.wordProd η * t = M.toCoxeterSystem.wordProd ω := by
        rw [← hη_eq, mul_assoc, ht.mul_self, mul_one]
      rw [hback] at hdel
      have hle : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω) ≤
          (η.eraseIdx j).length := by
        rw [hdel]; exact M.toCoxeterSystem.length_wordProd_le _
      have hlen_er : (η.eraseIdx j).length + 1 = η.length := List.length_eraseIdx_add_one hj
      have hlen_η : η.length = M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω * t) := by
        rw [← hη_red.eq, ← hη_eq]
      omega
    · exact hn
  exact strong_exchange_of_neg M hα_pos hα_norm hα_sign hα_refl hneg

private lemma exchange_right {ω : List (B r)} {i : B r}
    (hd : M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd ω) i) :
    ∃ j < ω.length,
      M.toCoxeterSystem.wordProd ω * M.simple i = M.toCoxeterSystem.wordProd (ω.eraseIdx j) :=
  strong_exchange_right M (M.toCoxeterSystem.isReflection_simple i) hd

private lemma square_exchange {x : M.Group} {s t : B r}
    (_hs : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple s * x))
    (ht : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple t))
    (hst : M.toCoxeterSystem.length (M.simple s * x * M.simple t) <
      M.toCoxeterSystem.length (M.simple s * x)) :
    M.simple s * x = x * M.simple t := by
  obtain ⟨ω, hω_red, hω_eq⟩ := M.toCoxeterSystem.exists_isReduced x
  have hds : M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd (s :: ω)) t := by
    unfold CoxeterSystem.IsRightDescent
    rw [wordProd_cons_m, ← hω_eq, msimple_eq]
    exact hst
  obtain ⟨j, hj, heq⟩ := exchange_right M hds
  cases j with
  | zero =>
    simp only [List.eraseIdx_zero, List.tail_cons, wordProd_cons_m, ← hω_eq] at heq
    calc M.simple s * x = (M.simple s * x * M.simple t) * M.simple t := by
          rw [mul_msimple_cancel_right]
      _ = x * M.simple t := by rw [heq]
  | succ j' =>
    exfalso
    simp only [List.eraseIdx_cons_succ, wordProd_cons_m, ← hω_eq] at heq
    have hxt : x * M.simple t = M.toCoxeterSystem.wordProd (ω.eraseIdx j') := by
      have := congrArg (M.simple s * ·) heq
      simpa only [← mul_assoc, msimple_mul_self, one_mul] using this
    have hj' : j' < ω.length := by simpa using hj
    have hle := M.toCoxeterSystem.length_wordProd_le (ω.eraseIdx j')
    rw [← hxt] at hle
    have hlen_er := List.length_eraseIdx_add_one hj'
    have hlen_x : ω.length = M.toCoxeterSystem.length x := by rw [← hω_red.eq, ← hω_eq]
    omega

private lemma dominant_of_right_descent {x : M.Group} {s : B r}
    (hx : IsDominant M x)
    (hd : M.toCoxeterSystem.length (x * M.simple s) < M.toCoxeterSystem.length x) :
    IsDominant M (x * M.simple s) := by
  intro i hi
  have h1 := (isRightDescent_m_iff M x s).mp hd
  have h2 := (not_isLeftDescent_m_iff M x i).mp (show ¬M.toCoxeterSystem.IsLeftDescent x i by
    unfold CoxeterSystem.IsLeftDescent; rw [msimple_eq]; have := hx i hi; omega)
  by_contra hnot
  have hd2 : M.toCoxeterSystem.IsLeftDescent (x * M.simple s) i := by
    unfold CoxeterSystem.IsLeftDescent
    rw [msimple_eq]
    rcases length_msimple_mul M (x * M.simple s) i with h | h <;> omega
  have h3 := (isLeftDescent_m_iff M (x * M.simple s) i).mp hd2
  have h4 := M.toCoxeterSystem.length_mul_le (M.simple i * (x * M.simple s)) (M.simple s)
  have heq : M.simple i * (x * M.simple s) * M.simple s = M.simple i * x := by
    rw [mul_assoc, mul_msimple_cancel_right]
  rw [heq, length_msimple] at h4
  omega

private lemma deodhar_not_dominant {x : M.Group} {s : B r}
    (hx : IsDominant M x) (hnot : ¬IsDominant M (x * M.simple s)) :
    M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) ∧
      ∃ i : B r, i.val ≠ 0 ∧ x * M.simple s = M.simple i * x := by
  have hinc : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) := by
    by_contra hle
    have hd : M.toCoxeterSystem.length (x * M.simple s) < M.toCoxeterSystem.length x := by
      rcases length_mul_msimple M x s with h | h <;> omega
    exact hnot (dominant_of_right_descent M hx hd)
  refine ⟨hinc, ?_⟩
  unfold IsDominant at hnot
  push Not at hnot
  obtain ⟨i, hi0, hile⟩ := hnot
  have hxi : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple i * x) := hx i hi0
  have hlt_ixs : M.toCoxeterSystem.length (M.simple i * x * M.simple s) <
      M.toCoxeterSystem.length (M.simple i * x) := by
    have h1 := (not_isRightDescent_m_iff M x s).mp (show ¬M.toCoxeterSystem.IsRightDescent x s by
      unfold CoxeterSystem.IsRightDescent; rw [msimple_eq]; omega)
    have h2 := (not_isLeftDescent_m_iff M x i).mp (show ¬M.toCoxeterSystem.IsLeftDescent x i by
      unfold CoxeterSystem.IsLeftDescent; rw [msimple_eq]; omega)
    rcases length_msimple_mul M (x * M.simple s) i with h | h
    · omega
    · rw [mul_assoc]; omega
  exact ⟨i, hi0, (square_exchange M hxi hinc hlt_ixs).symm⟩

private lemma exists_reduced_sublist (ω : List (B r)) :
    ∃ η : List (B r), η.Sublist ω ∧ M.toCoxeterSystem.IsReduced η ∧
      M.toCoxeterSystem.wordProd η = M.toCoxeterSystem.wordProd ω := by
  have aux : ∀ n : ℕ, ∀ ω : List (B r), ω.length = n →
      ∃ η : List (B r), η.Sublist ω ∧ M.toCoxeterSystem.IsReduced η ∧
        M.toCoxeterSystem.wordProd η = M.toCoxeterSystem.wordProd ω := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ω hlen
      by_cases hred : M.toCoxeterSystem.IsReduced ω
      · exact ⟨ω, List.Sublist.refl _, hred, rfl⟩
      have hbad : ∃ (k : ℕ) (hk : k < ω.length),
          M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd (ω.take k)) (ω[k]'hk) := by
        by_contra hall
        push Not at hall
        apply hred
        unfold CoxeterSystem.IsReduced
        suffices ∀ k ≤ ω.length, M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd (ω.take k)) = k by
          simpa using this ω.length le_rfl
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ihk =>
          intro hk
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega : k < ω.length)]
          simp only [Option.toList_some, M.toCoxeterSystem.wordProd_append, wordProd_singleton_m]
          have hnd := hall k (by omega)
          rw [(not_isRightDescent_m_iff M _ _).mp hnd, ihk (by omega)]
      obtain ⟨k, hk, hdk⟩ := hbad
      obtain ⟨j, hj, heq⟩ := exchange_right M hdk
      have hj_lt : j < k := by
        have htl : (ω.take k).length = k := List.length_take_of_le (le_of_lt hk)
        omega
      let ω' := (ω.take k).eraseIdx j ++ ω.drop (k + 1)
      have hsub : ω'.Sublist ω := by
        have h1 : ((ω.take k).eraseIdx j).Sublist (ω.take k) := List.eraseIdx_sublist _ _
        have h2 : (ω.drop (k + 1)).Sublist (ω.drop k) := by
          rw [List.drop_eq_getElem_cons hk]
          exact List.sublist_cons_self _ _
        have h3 := h1.append h2
        rwa [List.take_append_drop] at h3
      have hprod : M.toCoxeterSystem.wordProd ω' = M.toCoxeterSystem.wordProd ω := by
        have hsplit : ω = ω.take k ++ ω[k] :: ω.drop (k + 1) := by
          rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
        conv_rhs => rw [hsplit]
        simp only [ω', M.toCoxeterSystem.wordProd_append, wordProd_cons_m, ← heq, mul_assoc]
      have hlt : ω'.length < n := by
        have htl : (ω.take k).length = k := List.length_take_of_le (le_of_lt hk)
        have her : ((ω.take k).eraseIdx j).length + 1 = (ω.take k).length :=
          List.length_eraseIdx_add_one hj
        simp only [ω', List.length_append, List.length_drop]
        omega
      obtain ⟨η, hη_sub, hη_red, hη_prod⟩ := ih ω'.length hlt ω' rfl
      exact ⟨η, hη_sub.trans hsub, hη_red, hη_prod.trans hprod⟩
  exact aux ω.length ω rfl

private def Wf : Subgroup M.Group :=
  Subgroup.closure {g | ∃ i : B r, i.val ≠ 0 ∧ g = M.simple i}

private lemma mem_Wf_iff {u : M.Group} :
    u ∈ Wf M ↔ ∃ ω : List (B r), (∀ i ∈ ω, i.val ≠ 0) ∧ M.toCoxeterSystem.wordProd ω = u := by
  constructor
  · intro hu
    refine Subgroup.closure_induction
      (p := fun g _ => ∃ ω : List (B r), (∀ i ∈ ω, i.val ≠ 0) ∧ M.toCoxeterSystem.wordProd ω = g)
      ?_ ?_ ?_ ?_ hu
    · rintro g ⟨i, hi, rfl⟩
      exact ⟨[i], by simpa using hi, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro _ _ _ _ ⟨ω₁, h₁, rfl⟩ ⟨ω₂, h₂, rfl⟩
      exact ⟨ω₁ ++ ω₂, fun i hi => by
        rcases List.mem_append.mp hi with h | h
        · exact h₁ i h
        · exact h₂ i h, by rw [M.toCoxeterSystem.wordProd_append]⟩
    · rintro _ _ ⟨ω, hω, rfl⟩
      exact ⟨ω.reverse, fun i hi => hω i (List.mem_reverse.mp hi),
        M.toCoxeterSystem.wordProd_reverse ω⟩
  · rintro ⟨ω, hω, rfl⟩
    induction ω with
    | nil => simp
    | cons i ω ih =>
      rw [M.toCoxeterSystem.wordProd_cons]
      apply Subgroup.mul_mem
      · exact Subgroup.subset_closure ⟨i, hω i (by simp), rfl⟩
      · exact ih (fun j hj => hω j (by simp [hj]))

private lemma simple_mem_Wf {i : B r} (hi : i.val ≠ 0) : M.simple i ∈ Wf M :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

private lemma exists_reduced_word_of_mem_Wf {u : M.Group} (hu : u ∈ Wf M) :
    ∃ ω : List (B r), (∀ i ∈ ω, i.val ≠ 0) ∧ M.toCoxeterSystem.IsReduced ω ∧
      M.toCoxeterSystem.wordProd ω = u := by
  obtain ⟨ω, hω, rfl⟩ := (mem_Wf_iff M).mp hu
  obtain ⟨η, hsub, hred, hprod⟩ := exists_reduced_sublist M ω
  exact ⟨η, fun i hi => hω i (hsub.subset hi), hred, hprod⟩

private lemma titsRep_Wf_zero_coord {u : M.Group} (hu : u ∈ Wf M) (v : B r → ℝ) :
    titsRep M u v 0 = v 0 := by
  obtain ⟨ω, hω, rfl⟩ := (mem_Wf_iff M).mp hu
  clear hu
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [wordProd_cons_m, map_mul]
    change (titsRep M (M.simple i) (titsRep M (M.toCoxeterSystem.wordProd ω) v)) 0 = v 0
    have hi0 : (0 : B r) ≠ i := by
      intro h; exact hω i (by simp) (congrArg Fin.val h.symm)
    rw [titsRep_simple, refl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, eb, Pi.single_eq_of_ne hi0, mul_zero,
      sub_zero]
    exact ih (fun j hj => hω j (by simp [hj]))

private lemma length_mul_dominant {u y : M.Group} (hu : u ∈ Wf M) (hy : IsDominant M y) :
    M.toCoxeterSystem.length (u * y) = M.toCoxeterSystem.length u + M.toCoxeterSystem.length y := by
  have step : ∀ (v : M.Group), v ∈ Wf M → ∀ i : B r, i.val ≠ 0 →
      ¬M.toCoxeterSystem.IsRightDescent v i →
      ¬M.toCoxeterSystem.IsRightDescent (y⁻¹ * v) i := by
    intro v hv i hi0 hnd
    have hpos_v : IsPos (titsRep M v (eb i)) :=
      isPos_titsRep_eb_of_not_isRightDescent M v i hnd
    have h0 : titsRep M v (eb i) 0 = 0 := by
      rw [titsRep_Wf_zero_coord M hv]
      have : (0 : B r) ≠ i := fun h => hi0 (congrArg Fin.val h.symm)
      simp [eb, Pi.single_eq_of_ne this]
    have hdom_inv : ∀ j : B r, j.val ≠ 0 → IsPos (titsRep M y⁻¹ (eb j)) := by
      intro j hj0
      apply isPos_titsRep_eb_of_not_isRightDescent
      rw [M.toCoxeterSystem.isRightDescent_inv_iff]
      unfold CoxeterSystem.IsLeftDescent
      rw [msimple_eq]
      have := hy j hj0
      omega
    have hdecomp : titsRep M v (eb i) = ∑ j : B r, (titsRep M v (eb i) j) • eb j := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eb]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hpos_yv : IsPos (titsRep M (y⁻¹ * v) (eb i)) := by
      rw [map_mul]
      change IsPos (titsRep M y⁻¹ (titsRep M v (eb i)))
      rw [hdecomp, map_sum]
      have hterm_nonneg : ∀ j : B r, ∀ k : B r,
          0 ≤ ((titsRep M v (eb i) j) • titsRep M y⁻¹ (eb j)) k := by
        intro j k
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hj0 : j.val = 0
        · have hjz : j = 0 := Fin.ext hj0
          subst hjz; rw [h0, zero_mul]
        · exact mul_nonneg (hpos_v.2 j) ((hdom_inv j hj0).2 k)
      refine ⟨?_, fun k => by
        rw [Finset.sum_apply]
        exact Finset.sum_nonneg fun j _ => by
          rw [map_smul]; exact hterm_nonneg j k⟩
      intro hzero
      obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : B r, titsRep M v (eb i) j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hpos_v.1 (funext hall)
      have hj₀_pos : 0 < titsRep M v (eb i) j₀ := lt_of_le_of_ne (hpos_v.2 j₀) (Ne.symm hj₀_ne)
      have hj₀_val : j₀.val ≠ 0 := by
        intro h; have : j₀ = 0 := Fin.ext h; subst this; exact hj₀_ne h0
      have hpos_j₀ := hdom_inv j₀ hj₀_val
      obtain ⟨k₀, hk₀_ne⟩ : ∃ k₀ : B r, titsRep M y⁻¹ (eb j₀) k₀ ≠ 0 := by
        by_contra hall; push Not at hall
        exact hpos_j₀.1 (funext hall)
      have hk₀_pos : 0 < titsRep M y⁻¹ (eb j₀) k₀ :=
        lt_of_le_of_ne (hpos_j₀.2 k₀) (Ne.symm hk₀_ne)
      have hsum0 := congrFun hzero k₀
      rw [Finset.sum_apply, Pi.zero_apply] at hsum0
      have hge : ((titsRep M v (eb i) j₀) • titsRep M y⁻¹ (eb j₀)) k₀ ≤
          ∑ j : B r, (titsRep M y⁻¹ ((titsRep M v (eb i) j) • eb j)) k₀ := by
        have := Finset.single_le_sum (f := fun j : B r =>
          (titsRep M y⁻¹ ((titsRep M v (eb i) j) • eb j)) k₀)
          (fun j _ => by rw [map_smul]; exact hterm_nonneg j k₀) (Finset.mem_univ j₀)
        simpa [map_smul] using this
      simp only [Pi.smul_apply, smul_eq_mul] at hge
      nlinarith
    intro hd
    exact not_isPos_neg hpos_yv (isPos_neg_titsRep_eb_of_isRightDescent M (y⁻¹ * v) i hd)
  obtain ⟨ω, hω_nz, hω_red, rfl⟩ := exists_reduced_word_of_mem_Wf M hu
  induction ω with
  | nil => simp
  | cons i ω ih =>
    have hω_red' : M.toCoxeterSystem.IsReduced ω := by
      simpa using hω_red.drop 1
    have hω_mem : M.toCoxeterSystem.wordProd ω ∈ Wf M :=
      (mem_Wf_iff M).mpr ⟨ω, fun j hj => hω_nz j (by simp [hj]), rfl⟩
    have hi0 : i.val ≠ 0 := hω_nz i (by simp)
    have hnd_inv : ¬M.toCoxeterSystem.IsRightDescent (M.toCoxeterSystem.wordProd ω)⁻¹ i := by
      rw [M.toCoxeterSystem.isRightDescent_inv_iff]
      unfold CoxeterSystem.IsLeftDescent
      rw [← M.toCoxeterSystem.wordProd_cons, hω_red.eq, hω_red'.eq]
      simp
    have hnd_step := step (M.toCoxeterSystem.wordProd ω)⁻¹ (Subgroup.inv_mem _ hω_mem) i hi0 hnd_inv
    have hleft : ¬M.toCoxeterSystem.IsLeftDescent (M.toCoxeterSystem.wordProd ω * y) i := by
      rw [← M.toCoxeterSystem.isRightDescent_inv_iff, mul_inv_rev]
      exact hnd_step
    rw [wordProd_cons_m, mul_assoc,
      (not_isLeftDescent_m_iff M _ _).mp hleft,
      ih (fun j hj => hω_nz j (by simp [hj])) hω_red' hω_mem]
    have hlen_cons : M.toCoxeterSystem.length (M.simple i * M.toCoxeterSystem.wordProd ω) =
        M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd ω) + 1 := by
      rw [← wordProd_cons_m, hω_red.eq, hω_red'.eq]
      simp
    rw [hlen_cons]
    omega

private lemma exists_unique_parabolic (x : M.Group) :
    ∃! p : M.Group × M.Group, p.1 ∈ Wf M ∧ IsDominant M p.2 ∧ x = p.1 * p.2 := by
  have hex : ∀ n : ℕ, ∀ x : M.Group, M.toCoxeterSystem.length x = n →
      ∃ u y : M.Group, u ∈ Wf M ∧ IsDominant M y ∧ x = u * y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hlen
      by_cases hd : IsDominant M x
      · exact ⟨1, x, Subgroup.one_mem _, hd, by simp⟩
      unfold IsDominant at hd
      push Not at hd
      obtain ⟨i, hi0, hile⟩ := hd
      have hlt : M.toCoxeterSystem.length (M.simple i * x) < n := by
        rcases length_msimple_mul M x i with h | h <;> omega
      obtain ⟨u', y, hu', hy, hxy⟩ := ih _ hlt (M.simple i * x) rfl
      refine ⟨M.simple i * u', y, Subgroup.mul_mem _ (simple_mem_Wf M hi0) hu', hy, ?_⟩
      rw [mul_assoc, ← hxy, msimple_mul_cancel_left]
  obtain ⟨u, y, hu, hy, hxy⟩ := hex (M.toCoxeterSystem.length x) x rfl
  refine ⟨(u, y), ⟨hu, hy, hxy⟩, ?_⟩
  rintro ⟨u', y'⟩ ⟨hu', hy', hxy'⟩
  dsimp only at hu' hy' hxy'
  have hrel : y = (u⁻¹ * u') * y' := by
    calc y = u⁻¹ * x := by rw [hxy]; group
      _ = (u⁻¹ * u') * y' := by rw [hxy']; group
  have hrel' : y' = (u'⁻¹ * u) * y := by
    calc y' = u'⁻¹ * x := by rw [hxy']; group
      _ = (u'⁻¹ * u) * y := by rw [hxy]; group
  have h1 := length_mul_dominant M (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hu') hy'
  have h2 := length_mul_dominant M (Subgroup.mul_mem _ (Subgroup.inv_mem _ hu') hu) hy
  rw [← hrel] at h1
  rw [← hrel'] at h2
  have hzero : M.toCoxeterSystem.length (u⁻¹ * u') = 0 := by omega
  have huu : u⁻¹ * u' = 1 := M.toCoxeterSystem.length_eq_zero_iff.mp hzero
  have hu_eq : u' = u := (inv_mul_eq_one.mp huu).symm
  subst hu_eq
  have hy_eq : y' = y := by
    rw [hrel, inv_mul_cancel, one_mul]
  subst hy_eq
  rfl

private noncomputable def paraU (x : M.Group) : M.Group :=
  (exists_unique_parabolic M x).choose.1

private noncomputable def paraY (x : M.Group) : M.Group :=
  (exists_unique_parabolic M x).choose.2

private lemma paraU_mem (x : M.Group) : paraU M x ∈ Wf M :=
  (exists_unique_parabolic M x).choose_spec.1.1

private lemma paraY_dom (x : M.Group) : IsDominant M (paraY M x) :=
  (exists_unique_parabolic M x).choose_spec.1.2.1

private lemma para_mul (x : M.Group) : x = paraU M x * paraY M x :=
  (exists_unique_parabolic M x).choose_spec.1.2.2

private lemma para_eq {x u y : M.Group} (hu : u ∈ Wf M) (hy : IsDominant M y) (hxy : x = u * y) :
    paraU M x = u ∧ paraY M x = y := by
  have huniq := (exists_unique_parabolic M x).choose_spec.2 (u, y) ⟨hu, hy, hxy⟩
  exact ⟨congrArg Prod.fst huniq.symm, congrArg Prod.snd huniq.symm⟩

private lemma para_of_dominant {y : M.Group} (hy : IsDominant M y) :
    paraU M y = 1 ∧ paraY M y = y :=
  para_eq M (Subgroup.one_mem _) hy (one_mul y).symm

private lemma para_simple_mul {x : M.Group} {i : B r} (hi : i.val ≠ 0) :
    paraU M (M.simple i * x) = M.simple i * paraU M x ∧ paraY M (M.simple i * x) = paraY M x :=
  para_eq M (Subgroup.mul_mem _ (simple_mem_Wf M hi) (paraU_mem M x)) (paraY_dom M x)
    (by rw [mul_assoc, ← para_mul])

private lemma length_para (x : M.Group) :
    M.toCoxeterSystem.length x =
      M.toCoxeterSystem.length (paraU M x) + M.toCoxeterSystem.length (paraY M x) := by
  conv_lhs => rw [para_mul M x]
  exact length_mul_dominant M (paraU_mem M x) (paraY_dom M x)

/-! ### Bruhat Order Equivalence & Transitivity -/

private def bruhatStep (y x : M.Group) : Prop :=
  ∃ t : M.Group, M.toCoxeterSystem.IsReflection t ∧ y = x * t ∧
    M.toCoxeterSystem.length y < M.toCoxeterSystem.length x

private def bruhatRel (y x : M.Group) : Prop :=
  Relation.ReflTransGen (bruhatStep M) y x

private lemma bruhatRel_refl (x : M.Group) : bruhatRel M x x :=
  Relation.ReflTransGen.refl

private lemma bruhatRel_trans {z y x : M.Group}
    (hzy : bruhatRel M z y) (hyx : bruhatRel M y x) : bruhatRel M z x :=
  Relation.ReflTransGen.trans hzy hyx

private lemma length_le_of_bruhatRel {y x : M.Group} (h : bruhatRel M y x) :
    M.toCoxeterSystem.length y ≤ M.toCoxeterSystem.length x := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    obtain ⟨_, _, _, hlt⟩ := hstep
    omega

private lemma length_lt_of_bruhatRel_ne {y x : M.Group} (h : bruhatRel M y x) (hne : y ≠ x) :
    M.toCoxeterSystem.length y < M.toCoxeterSystem.length x := by
  cases h with
  | refl => exact absurd rfl hne
  | tail h1 hstep =>
    obtain ⟨_, _, _, hlt⟩ := hstep
    have hle := length_le_of_bruhatRel M h1
    omega

private lemma exists_sublist_of_bruhatRel {y x : M.Group} (h : bruhatRel M y x) :
    ∀ w : List (B r), M.toCoxeterSystem.wordProd w = x →
      ∃ u : List (B r), u.Sublist w ∧ M.toCoxeterSystem.wordProd u = y := by
  induction h with
  | refl =>
    intro w hw
    exact ⟨w, List.Sublist.refl w, hw⟩
  | tail h1 hstep ih =>
    intro w hw
    obtain ⟨t, ht, hyeq, hlt⟩ := hstep
    rw [← hw] at hlt hyeq
    have hlt' : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd w * t) <
        M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd w) := by
      rwa [← hyeq]
    obtain ⟨j, hj, herase⟩ := strong_exchange_right M ht hlt'
    obtain ⟨u, hu_sub, hu_prod⟩ := ih (w.eraseIdx j) (herase.symm.trans hyeq.symm)
    exact ⟨u, hu_sub.trans (List.eraseIdx_sublist w j), hu_prod⟩

private lemma sublist_append_singleton_cases {α : Type*} {u w : List α} {s : α}
    (h : u.Sublist (w ++ [s])) :
    u.Sublist w ∨ ∃ u' : List α, u'.Sublist w ∧ u = u' ++ [s] := by
  have hrev : u.reverse.Sublist (s :: w.reverse) := by
    simpa [List.reverse_append] using List.Sublist.reverse h
  generalize hv : u.reverse = v at hrev
  cases hrev with
  | cons _ h1 =>
    left
    have := List.Sublist.reverse h1
    simpa [← hv] using this
  | cons_cons _ h1 =>
    rename_i l1
    right
    refine ⟨l1.reverse, ?_, ?_⟩
    · simpa using List.Sublist.reverse h1
    · have h2 := congrArg List.reverse hv
      simpa using h2

private lemma bruhatRel_of_sublist_reduced {x y : M.Group} {w u : List (B r)}
    (hw_red : M.toCoxeterSystem.IsReduced w) (hw_eq : M.toCoxeterSystem.wordProd w = x)
    (hu_sub : u.Sublist w) (hu_eq : M.toCoxeterSystem.wordProd u = y) :
    bruhatRel M y x := by
  have aux : ∀ n : ℕ, ∀ (x y : M.Group) (w u : List (B r)),
      M.toCoxeterSystem.length x = n →
      M.toCoxeterSystem.IsReduced w → M.toCoxeterSystem.wordProd w = x →
      u.Sublist w → M.toCoxeterSystem.wordProd u = y →
      bruhatRel M y x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y w u hlen hw_red hw_eq hu_sub hu_eq
      rcases List.eq_nil_or_concat w with rfl | ⟨w', s, rfl⟩
      · have hu_nil : u = [] := List.sublist_nil.mp hu_sub
        subst hu_nil
        rw [← hu_eq, ← hw_eq]
        exact bruhatRel_refl M _
      rw [List.concat_eq_append] at hw_red hw_eq hu_sub
      set x' := M.toCoxeterSystem.wordProd w'
      have hw'_red : M.toCoxeterSystem.IsReduced w' := by
        have htake := hw_red.take w'.length
        simpa [List.take_left] using htake
      have hx_eq : x = x' * M.simple s := by
        rw [← hw_eq, M.toCoxeterSystem.wordProd_append, wordProd_singleton_m]
      have hx'_len : M.toCoxeterSystem.length x' + 1 = n := by
        have h1 : w'.length + 1 = (w' ++ [s]).length := by simp
        have h2 : M.toCoxeterSystem.length x = (w' ++ [s]).length := by
          rw [← hw_eq, hw_red.eq]
        have h3 : M.toCoxeterSystem.length x' = w'.length := hw'_red.eq
        omega
      have hx_step : bruhatStep M x' x :=
        ⟨M.simple s, M.toCoxeterSystem.isReflection_simple s,
          by rw [hx_eq, mul_msimple_cancel_right], by omega⟩
      rcases sublist_append_singleton_cases hu_sub with hu_w' | ⟨u', hu'_sub, rfl⟩
      · have hy_x' : bruhatRel M y x' :=
          ih (M.toCoxeterSystem.length x') (by omega) x' y w' u rfl hw'_red rfl hu_w' hu_eq
        exact Relation.ReflTransGen.tail hy_x' hx_step
      · set y' := M.toCoxeterSystem.wordProd u'
        have hy_eq : y = y' * M.simple s := by
          rw [← hu_eq, M.toCoxeterSystem.wordProd_append, wordProd_singleton_m]
        have hy'_x' : bruhatRel M y' x' :=
          ih (M.toCoxeterSystem.length x') (by omega) x' y' w' u' rfl hw'_red rfl hu'_sub rfl
        rw [hy_eq]
        rcases Relation.ReflTransGen.cases_tail hy'_x' with hy'eq | ⟨z, h_y'z, h_zx'⟩
        · rw [← hy'eq, ← hx_eq]; exact bruhatRel_refl M x
        · obtain ⟨t, ht, hz_eq, hz_lt⟩ := h_zx'
          have hz_len_lt : M.toCoxeterSystem.length z < M.toCoxeterSystem.length x' := hz_lt
          by_cases hzs : M.toCoxeterSystem.length z < M.toCoxeterSystem.length (z * M.simple s)
          · obtain ⟨v', hv'_red, hv'_eq⟩ := M.toCoxeterSystem.exists_isReduced z
            have hv_red : M.toCoxeterSystem.IsReduced (v' ++ [s]) := by
              unfold CoxeterSystem.IsReduced
              rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m,
                ← hv'_eq, List.length_append, List.length_singleton, ← hv'_red.eq, ← hv'_eq]
              exact (not_isRightDescent_m_iff M z s).mp
                (show ¬M.toCoxeterSystem.IsRightDescent z s by
                  unfold CoxeterSystem.IsRightDescent; rw [msimple_eq]; omega)
            obtain ⟨u₁, hu₁_sub, hu₁_eq⟩ := exists_sublist_of_bruhatRel M h_y'z v' hv'_eq.symm
            have hys_zs : bruhatRel M (y' * M.simple s) (z * M.simple s) := by
              have hzs_len : M.toCoxeterSystem.length (z * M.simple s) < n := by
                have := (not_isRightDescent_m_iff M z s).mp
                  (show ¬M.toCoxeterSystem.IsRightDescent z s by
                    unfold CoxeterSystem.IsRightDescent; rw [msimple_eq]; omega)
                omega
              exact ih (M.toCoxeterSystem.length (z * M.simple s)) hzs_len (z * M.simple s)
                (y' * M.simple s) (v' ++ [s]) (u₁ ++ [s]) rfl hv_red
                (by rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, ← hv'_eq])
                (hu₁_sub.append (List.Sublist.refl [s]))
                (by rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, hu₁_eq])
            have hzs_step : bruhatStep M (z * M.simple s) x := by
              refine ⟨M.simple s * t * M.simple s, ?_, ?_, ?_⟩
              · have := ht.conj (M.simple s)
                simpa [inv_msimple] using this
              · rw [hx_eq, hz_eq]
                calc x' * t * M.simple s
                    = x' * (M.simple s * M.simple s) * t * M.simple s := by
                      rw [msimple_mul_self, mul_one]
                  _ = x' * M.simple s * (M.simple s * t * M.simple s) := by
                      simp [mul_assoc]
              · have := (not_isRightDescent_m_iff M z s).mp
                  (show ¬M.toCoxeterSystem.IsRightDescent z s by
                    unfold CoxeterSystem.IsRightDescent; rw [msimple_eq]; omega)
                omega
            exact Relation.ReflTransGen.tail hys_zs hzs_step
          · have hzs_lt : M.toCoxeterSystem.length (z * M.simple s) <
                M.toCoxeterSystem.length z := by
              rcases length_mul_msimple M z s with h | h <;> omega
            obtain ⟨v'', hv''_red, hv''_eq⟩ := M.toCoxeterSystem.exists_isReduced (z * M.simple s)
            have hv_red : M.toCoxeterSystem.IsReduced (v'' ++ [s]) := by
              unfold CoxeterSystem.IsReduced
              rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m,
                ← hv''_eq, mul_msimple_cancel_right, List.length_append,
                List.length_singleton, ← hv''_red.eq, ← hv''_eq]
              exact ((isRightDescent_m_iff M z s).mp hzs_lt).symm
            have hv_eq : M.toCoxeterSystem.wordProd (v'' ++ [s]) = z := by
              rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m,
                ← hv''_eq, mul_msimple_cancel_right]
            obtain ⟨u₁, hu₁_sub, hu₁_eq⟩ := exists_sublist_of_bruhatRel M h_y'z (v'' ++ [s]) hv_eq
            have hys_z : bruhatRel M (y' * M.simple s) z := by
              rcases sublist_append_singleton_cases hu₁_sub with hu₁_v'' | ⟨u₂, hu₂_sub, rfl⟩
              · exact ih (M.toCoxeterSystem.length z) (by omega) z (y' * M.simple s)
                  (v'' ++ [s]) (u₁ ++ [s]) rfl hv_red hv_eq
                  (hu₁_v''.append (List.Sublist.refl [s]))
                  (by rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, hu₁_eq])
              · have hu₂_eq : M.toCoxeterSystem.wordProd u₂ = y' * M.simple s := by
                  rw [← hu₁_eq, M.toCoxeterSystem.wordProd_append, wordProd_singleton_m,
                    mul_msimple_cancel_right]
                exact ih (M.toCoxeterSystem.length z) (by omega) z (y' * M.simple s)
                  (v'' ++ [s]) u₂ rfl hv_red hv_eq
                  (hu₂_sub.trans (List.sublist_append_left v'' [s])) hu₂_eq
            exact Relation.ReflTransGen.tail
              (Relation.ReflTransGen.tail hys_z ⟨t, ht, hz_eq, hz_lt⟩) hx_step
  exact aux (M.toCoxeterSystem.length x) x y w u rfl hw_red hw_eq hu_sub hu_eq

private lemma bruhatLE_iff_bruhatRel (y x : M.Group) :
    bruhatLE M y x ↔ bruhatRel M y x := by
  constructor
  · rintro ⟨u, w, hu_sub, _, hw_red, hu_eq, hw_eq⟩
    exact bruhatRel_of_sublist_reduced M hw_red hw_eq hu_sub hu_eq
  · intro h
    obtain ⟨w, hw_red, hw_eq⟩ := M.toCoxeterSystem.exists_isReduced x
    obtain ⟨u, hu_sub, hu_eq⟩ := exists_sublist_of_bruhatRel M h w hw_eq.symm
    obtain ⟨u', hu'_sub, hu'_red, hu'_prod⟩ := exists_reduced_sublist M u
    exact ⟨u', w, hu'_sub.trans hu_sub, hu'_red, hw_red, hu'_prod.trans hu_eq, hw_eq.symm⟩

private lemma bruhatLE_refl (x : M.Group) : bruhatLE M x x :=
  (bruhatLE_iff_bruhatRel M x x).mpr (bruhatRel_refl M x)

private lemma bruhatLE_trans {z y x : M.Group}
    (hzy : bruhatLE M z y) (hyx : bruhatLE M y x) : bruhatLE M z x :=
  (bruhatLE_iff_bruhatRel M z x).mpr
    (bruhatRel_trans M ((bruhatLE_iff_bruhatRel M z y).mp hzy)
      ((bruhatLE_iff_bruhatRel M y x).mp hyx))

private lemma length_le_of_bruhatLE {y x : M.Group} (h : bruhatLE M y x) :
    M.toCoxeterSystem.length y ≤ M.toCoxeterSystem.length x :=
  length_le_of_bruhatRel M ((bruhatLE_iff_bruhatRel M y x).mp h)

private lemma length_lt_of_bruhatLE_ne {y x : M.Group} (h : bruhatLE M y x) (hne : y ≠ x) :
    M.toCoxeterSystem.length y < M.toCoxeterSystem.length x :=
  length_lt_of_bruhatRel_ne M ((bruhatLE_iff_bruhatRel M y x).mp h) hne

end TitsRep

/-! ### Section 2: Humphreys Hecke Module & Antispherical Projection -/

section HeckeModule

variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

private abbrev LPoly := LaurentPolynomial ℤ
private abbrev ModV (M : CoxeterMatrix (Fin (r + 1))) := M.Group →₀ LPoly

private noncomputable def vT : LPoly := LaurentPolynomial.T 1
private noncomputable def vInv : LPoly := LaurentPolynomial.T (-1)

private lemma vT_mul_vInv : vT * vInv = 1 := by
  rw [vT, vInv, ← LaurentPolynomial.T_add]
  simp

private lemma vInv_mul_vT : vInv * vT = 1 := by
  rw [vT, vInv, ← LaurentPolynomial.T_add]
  simp

private lemma invert_vT : LaurentPolynomial.invert vT = vInv := by
  simp [vT, vInv]

private lemma invert_vInv : LaurentPolynomial.invert vInv = vT := by
  simp [vT, vInv]

private noncomputable def basisV (x : M.Group) : ModV M := Finsupp.single x 1

private noncomputable def liftV (f : M.Group → ModV M) : ModV M →ₗ[LPoly] ModV M :=
  Finsupp.lsum LPoly fun x => LinearMap.toSpanSingleton LPoly (ModV M) (f x)

private lemma liftV_single (f : M.Group → ModV M) (x : M.Group) (p : LPoly) :
    liftV M f (Finsupp.single x p) = p • f x := by
  simp [liftV]

private lemma liftV_basis (f : M.Group → ModV M) (x : M.Group) :
    liftV M f (basisV M x) = f x := by
  simp [basisV, liftV_single]

private lemma linearMap_ext_basis {φ ψ : ModV M →ₗ[LPoly] ModV M}
    (h : ∀ x : M.Group, φ (basisV M x) = ψ (basisV M x)) : φ = ψ := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext
  intro p
  have hs : Finsupp.single x p = p • basisV M x := by
    simp [basisV, Finsupp.smul_single]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, hs, map_smul, h x]

private noncomputable def opL (s : B r) : ModV M →ₗ[LPoly] ModV M :=
  liftV M fun x =>
    if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple s * x) then
      basisV M (M.simple s * x)
    else
      basisV M (M.simple s * x) + (vInv - vT) • basisV M x

private noncomputable def opR (s : B r) : ModV M →ₗ[LPoly] ModV M :=
  liftV M fun x =>
    if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) then
      basisV M (x * M.simple s)
    else
      basisV M (x * M.simple s) + (vInv - vT) • basisV M x

private noncomputable def opLInv (s : B r) : ModV M →ₗ[LPoly] ModV M :=
  opL M s + (vT - vInv) • LinearMap.id

private noncomputable def opRInv (s : B r) : ModV M →ₗ[LPoly] ModV M :=
  opR M s + (vT - vInv) • LinearMap.id

private lemma opL_basis (s : B r) (x : M.Group) :
    opL M s (basisV M x) =
      if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple s * x) then
        basisV M (M.simple s * x)
      else
        basisV M (M.simple s * x) + (vInv - vT) • basisV M x :=
  liftV_basis M _ x

private lemma opR_basis (s : B r) (x : M.Group) :
    opR M s (basisV M x) =
      if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) then
        basisV M (x * M.simple s)
      else
        basisV M (x * M.simple s) + (vInv - vT) • basisV M x :=
  liftV_basis M _ x

private lemma opRInv_basis (s : B r) (x : M.Group) :
    opRInv M s (basisV M x) =
      if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) then
        basisV M (x * M.simple s) + (vT - vInv) • basisV M x
      else
        basisV M (x * M.simple s) := by
  simp only [opRInv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, opR_basis]
  split_ifs
  · rfl
  · rw [add_assoc, ← add_smul]
    have : (vInv - vT) + (vT - vInv) = 0 := by ring
    rw [this, zero_smul, add_zero]

private lemma opLInv_basis (s : B r) (x : M.Group) :
    opLInv M s (basisV M x) =
      if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple s * x) then
        basisV M (M.simple s * x) + (vT - vInv) • basisV M x
      else
        basisV M (M.simple s * x) := by
  simp only [opLInv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, opL_basis]
  split_ifs
  · rfl
  · rw [add_assoc, ← add_smul]
    have : (vInv - vT) + (vT - vInv) = 0 := by ring
    rw [this, zero_smul, add_zero]

private lemma opR_comp_opRInv (s : B r) : opR M s ∘ₗ opRInv M s = LinearMap.id := by
  apply linearMap_ext_basis
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, opRInv_basis]
  split_ifs with h
  · have hnot : ¬M.toCoxeterSystem.length (x * M.simple s) <
        M.toCoxeterSystem.length (x * M.simple s * M.simple s) := by
      rw [mul_msimple_cancel_right]; omega
    rw [map_add, map_smul, opR_basis, opR_basis, if_neg hnot, if_pos h,
      mul_msimple_cancel_right, add_assoc, ← add_smul]
    have : (vInv - vT) + (vT - vInv) = 0 := by ring
    rw [this, zero_smul, add_zero]
  · have hlt : M.toCoxeterSystem.length (x * M.simple s) <
        M.toCoxeterSystem.length (x * M.simple s * M.simple s) := by
      rw [mul_msimple_cancel_right]
      rcases length_mul_msimple M x s with h1 | h1 <;> omega
    rw [opR_basis, if_pos hlt, mul_msimple_cancel_right]

private lemma opRInv_comp_opR (s : B r) : opRInv M s ∘ₗ opR M s = LinearMap.id := by
  apply linearMap_ext_basis
  intro x
  simp only [LinearMap.comp_apply, LinearMap.id_apply, opR_basis]
  split_ifs with h
  · have hnot : ¬M.toCoxeterSystem.length (x * M.simple s) <
        M.toCoxeterSystem.length (x * M.simple s * M.simple s) := by
      rw [mul_msimple_cancel_right]; omega
    rw [opRInv_basis, if_neg hnot, mul_msimple_cancel_right]
  · have hlt : M.toCoxeterSystem.length (x * M.simple s) <
        M.toCoxeterSystem.length (x * M.simple s * M.simple s) := by
      rw [mul_msimple_cancel_right]
      rcases length_mul_msimple M x s with h1 | h1 <;> omega
    rw [map_add, map_smul, opRInv_basis, opRInv_basis, if_pos hlt, if_neg h,
      mul_msimple_cancel_right, add_assoc, ← add_smul]
    have : (vT - vInv) + (vInv - vT) = 0 := by ring
    rw [this, zero_smul, add_zero]

private lemma opL_comp_opR (s t : B r) : opL M s ∘ₗ opR M t = opR M t ∘ₗ opL M s := by
  apply linearMap_ext_basis
  intro x
  simp only [LinearMap.comp_apply, opL_basis, opR_basis]
  have h1 := length_msimple_mul M x s
  have h2 := length_mul_msimple M x t
  have h3 := length_msimple_mul M (x * M.simple t) s
  have h4 := length_mul_msimple M (M.simple s * x) t
  have hassoc : M.simple s * (x * M.simple t) = M.simple s * x * M.simple t := (mul_assoc _ _ _).symm
  rw [hassoc] at h3
  by_cases hs : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (M.simple s * x) <;>
    by_cases ht : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple t)
  · -- Case (T, T)
    simp only [hs, ht, ↓reduceIte, opL_basis, opR_basis, hassoc]
    by_cases hst : M.toCoxeterSystem.length (M.simple s * x) <
        M.toCoxeterSystem.length (M.simple s * x * M.simple t)
    · have hts : M.toCoxeterSystem.length (x * M.simple t) <
          M.toCoxeterSystem.length (M.simple s * x * M.simple t) := by omega
      rw [if_pos hts, if_pos hst]
    · have hts : ¬M.toCoxeterSystem.length (x * M.simple t) <
          M.toCoxeterSystem.length (M.simple s * x * M.simple t) := by omega
      rw [if_neg hts, if_neg hst]
      have hsq : M.simple s * x = x * M.simple t := square_exchange M hs ht (by omega)
      rw [hsq]
  · -- Case (T, F)
    simp only [hs, ht, ↓reduceIte, map_add, map_smul, opL_basis, opR_basis, hassoc]
    have hts : M.toCoxeterSystem.length (x * M.simple t) <
        M.toCoxeterSystem.length (M.simple s * x * M.simple t) := by omega
    have hst : ¬M.toCoxeterSystem.length (M.simple s * x) <
        M.toCoxeterSystem.length (M.simple s * x * M.simple t) := by omega
    rw [if_pos hts, if_neg hst]
  · -- Case (F, T)
    simp only [hs, ht, ↓reduceIte, map_add, map_smul, opL_basis, opR_basis, hassoc]
    have hts : ¬M.toCoxeterSystem.length (x * M.simple t) <
        M.toCoxeterSystem.length (M.simple s * x * M.simple t) := by omega
    have hst : M.toCoxeterSystem.length (M.simple s * x) <
        M.toCoxeterSystem.length (M.simple s * x * M.simple t) := by omega
    rw [if_neg hts, if_pos hst]
  · -- Case (F, F)
    simp only [hs, ht, ↓reduceIte, map_add, map_smul, opL_basis, opR_basis, hassoc]
    by_cases hst : M.toCoxeterSystem.length (M.simple s * x) <
        M.toCoxeterSystem.length (M.simple s * x * M.simple t)
    · have hts : M.toCoxeterSystem.length (x * M.simple t) <
          M.toCoxeterSystem.length (M.simple s * x * M.simple t) := by omega
      rw [if_pos hts, if_pos hst]
      have hsq_z : M.simple s * (M.simple s * x) = (M.simple s * x) * M.simple t := by
        apply square_exchange M
        · rw [msimple_mul_cancel_left]; omega
        · exact hst
        · rw [msimple_mul_cancel_left]; omega
      have hsq : M.simple s * x = x * M.simple t := by
        rw [msimple_mul_cancel_left] at hsq_z
        calc M.simple s * x = M.simple s * (M.simple s * x * M.simple t) := by rw [← hsq_z]
          _ = x * M.simple t := by rw [← mul_assoc, ← mul_assoc, msimple_mul_self, one_mul]
      rw [hsq]
    · have hts : ¬M.toCoxeterSystem.length (x * M.simple t) <
          M.toCoxeterSystem.length (M.simple s * x * M.simple t) := by omega
      rw [if_neg hts, if_neg hst]
      simp only [smul_add]
      abel

private lemma opL_comp_opRInv (s t : B r) : opL M s ∘ₗ opRInv M t = opRInv M t ∘ₗ opL M s := by
  apply LinearMap.ext
  intro c
  simp only [LinearMap.comp_apply, opRInv, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul]
  have h := LinearMap.congr_fun (opL_comp_opR M s t) c
  simp only [LinearMap.comp_apply] at h
  rw [h]

private lemma opLInv_comp_opRInv (s t : B r) :
    opLInv M s ∘ₗ opRInv M t = opRInv M t ∘ₗ opLInv M s := by
  apply LinearMap.ext
  intro c
  simp only [LinearMap.comp_apply, opLInv, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul]
  have h := LinearMap.congr_fun (opL_comp_opRInv M s t) c
  simp only [LinearMap.comp_apply] at h
  rw [h]

/-! ### Antispherical Projection `projPi` -/

private noncomputable def projPi : ModV M →ₗ[LPoly] ModV M :=
  liftV M fun x => ((-vT) ^ M.toCoxeterSystem.length (paraU M x)) • basisV M (paraY M x)

private lemma projPi_basis (x : M.Group) :
    projPi M (basisV M x) =
      ((-vT) ^ M.toCoxeterSystem.length (paraU M x)) • basisV M (paraY M x) :=
  liftV_basis M _ x

private lemma projPi_basis_of_dominant {y : M.Group} (hy : IsDominant M y) :
    projPi M (basisV M y) = basisV M y := by
  rw [projPi_basis, (para_of_dominant M hy).1, (para_of_dominant M hy).2,
    M.toCoxeterSystem.length_one, pow_zero, one_smul]

private def IsDomSupp (c : ModV M) : Prop :=
  ∀ y : M.Group, c y ≠ 0 → IsDominant M y

private lemma isDomSupp_projPi (c : ModV M) : IsDomSupp M (projPi M c) := by
  intro y hy
  by_contra hnot
  apply hy
  clear hy
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | single x p =>
    rw [show Finsupp.single x p = p • basisV M x by simp [basisV, Finsupp.smul_single],
      map_smul, projPi_basis, smul_smul, Finsupp.smul_apply, basisV, Finsupp.single_apply]
    split_ifs with heq
    · exfalso; exact hnot (heq ▸ paraY_dom M x)
    · simp

private lemma projPi_eq_self_of_isDomSupp {c : ModV M} (hc : IsDomSupp M c) :
    projPi M c = c := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add x p f hx hp ih =>
    have hdom_x : IsDominant M x := by
      apply hc x
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hx, add_zero]
      exact hp
    have hdom_f : IsDomSupp M f := by
      intro y hy
      apply hc y
      have hyx : y ≠ x := fun h => hx (h ▸ Finsupp.mem_support_iff.mpr hy)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hyx, zero_add]
      exact hy
    rw [map_add, ih hdom_f,
      show Finsupp.single x p = p • basisV M x by simp [basisV, Finsupp.smul_single],
      map_smul, projPi_basis_of_dominant M hdom_x]

private lemma projPi_comp_opL {i : B r} (hi : i.val ≠ 0) :
    projPi M ∘ₗ opL M i = (-vT) • projPi M := by
  apply linearMap_ext_basis
  intro x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, opL_basis]
  have hpara := para_simple_mul M (x := x) hi
  have hlen_x := length_para M x
  have hlen_sx := length_para M (M.simple i * x)
  rw [hpara.1, hpara.2] at hlen_sx
  split_ifs with hlt
  · rw [projPi_basis, projPi_basis, hpara.1, hpara.2]
    have hlu : M.toCoxeterSystem.length (M.simple i * paraU M x) =
        M.toCoxeterSystem.length (paraU M x) + 1 := by
      rcases length_msimple_mul M (paraU M x) i with h | h <;> omega
    rw [hlu, pow_succ', smul_smul]
  · rw [map_add, map_smul, projPi_basis, projPi_basis, hpara.1, hpara.2]
    have hlu : M.toCoxeterSystem.length (M.simple i * paraU M x) + 1 =
        M.toCoxeterSystem.length (paraU M x) := by
      rcases length_msimple_mul M (paraU M x) i with h | h <;> omega
    set m := M.toCoxeterSystem.length (M.simple i * paraU M x)
    rw [← hlu, smul_smul, smul_smul, ← add_smul]
    congr 1
    have hcalc : (-vT) ^ m + (vInv - vT) * (-vT) ^ (m + 1) = (-vT) * (-vT) ^ (m + 1) := by
      rw [pow_succ']
      have h1 : vInv * (-vT) = -1 := by
        calc vInv * (-vT) = -(vInv * vT) := by ring
          _ = -1 := by rw [vInv_mul_vT]
      calc (-vT) ^ m + (vInv - vT) * ((-vT) * (-vT) ^ m)
          = (-vT) ^ m + (vInv * (-vT) - vT * (-vT)) * (-vT) ^ m := by ring
        _ = (-vT) ^ m + (-1 - vT * (-vT)) * (-vT) ^ m := by rw [h1]
        _ = (-vT) * ((-vT) * (-vT) ^ m) := by ring
    exact hcalc

private lemma projPi_comp_opLInv {i : B r} (hi : i.val ≠ 0) :
    projPi M ∘ₗ opLInv M i = (-vInv) • projPi M := by
  apply LinearMap.ext
  intro c
  simp only [LinearMap.comp_apply, opLInv, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul]
  have h := LinearMap.congr_fun (projPi_comp_opL M hi) c
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, ← add_smul]
  congr 1
  ring

private noncomputable def stepOp (s : B r) : ModV M →ₗ[LPoly] ModV M :=
  liftV M fun x =>
    if IsDominant M (x * M.simple s) then
      if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) then
        basisV M (x * M.simple s)
      else
        basisV M (x * M.simple s) + (vInv - vT) • basisV M x
    else
      (-vT) • basisV M x

private noncomputable def stepInvOp (s : B r) : ModV M →ₗ[LPoly] ModV M :=
  liftV M fun x =>
    if IsDominant M (x * M.simple s) then
      if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) then
        basisV M (x * M.simple s) + (vT - vInv) • basisV M x
      else
        basisV M (x * M.simple s)
    else
      (-vInv) • basisV M x

private lemma stepOp_basis (s : B r) (x : M.Group) :
    stepOp M s (basisV M x) =
      if IsDominant M (x * M.simple s) then
        if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) then
          basisV M (x * M.simple s)
        else
          basisV M (x * M.simple s) + (vInv - vT) • basisV M x
      else
        (-vT) • basisV M x :=
  liftV_basis M _ x

private lemma stepInvOp_basis (s : B r) (x : M.Group) :
    stepInvOp M s (basisV M x) =
      if IsDominant M (x * M.simple s) then
        if M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s) then
          basisV M (x * M.simple s) + (vT - vInv) • basisV M x
        else
          basisV M (x * M.simple s)
      else
        (-vInv) • basisV M x :=
  liftV_basis M _ x

private lemma projPi_comp_opR (s : B r) : projPi M ∘ₗ opR M s = stepOp M s ∘ₗ projPi M := by
  apply linearMap_ext_basis
  have aux : ∀ n : ℕ, ∀ x : M.Group, M.toCoxeterSystem.length (paraU M x) = n →
      projPi M (opR M s (basisV M x)) = stepOp M s (projPi M (basisV M x)) := by
    intro n
    induction n with
    | zero =>
      intro x hlen
      have hu : paraU M x = 1 := M.toCoxeterSystem.length_eq_zero_iff.mp hlen
      have hx_eq : x = paraY M x := by
        conv_lhs => rw [para_mul M x, hu, one_mul]
      have hx_dom : IsDominant M x := hx_eq ▸ paraY_dom M x
      rw [projPi_basis_of_dominant M hx_dom, opR_basis, stepOp_basis]
      by_cases hdom : IsDominant M (x * M.simple s)
      · rw [if_pos hdom]
        split_ifs with hlt
        · exact projPi_basis_of_dominant M hdom
        · rw [map_add, map_smul, projPi_basis_of_dominant M hdom,
            projPi_basis_of_dominant M hx_dom]
      · rw [if_neg hdom]
        obtain ⟨hlt, i, hi0, hxs_eq⟩ := deodhar_not_dominant M hx_dom hdom
        rw [if_pos hlt, hxs_eq, projPi_basis]
        have hpara := para_eq M (simple_mem_Wf M hi0) hx_dom rfl
        rw [hpara.1, hpara.2, length_msimple, pow_one]
    | succ n ih =>
      intro x hlen
      obtain ⟨ω, hω_nz, hω_red, hω_eq⟩ := exists_reduced_word_of_mem_Wf M (paraU_mem M x)
      cases ω with
      | nil =>
        have : paraU M x = 1 := by simpa using hω_eq.symm
        rw [this, M.toCoxeterSystem.length_one] at hlen
        omega
      | cons i ω' =>
        have hi0 : i.val ≠ 0 := hω_nz i (by simp)
        set u' := M.toCoxeterSystem.wordProd ω'
        have hu'_mem : u' ∈ Wf M :=
          (mem_Wf_iff M).mpr ⟨ω', fun j hj => hω_nz j (by simp [hj]), rfl⟩
        have hω'_red : M.toCoxeterSystem.IsReduced ω' := by simpa using hω_red.drop 1
        have hu'_len : M.toCoxeterSystem.length u' = n := by
          have h1 : M.toCoxeterSystem.length (paraU M x) = (i :: ω').length := by
            rw [← hω_eq, hω_red.eq]
          have h2 : M.toCoxeterSystem.length u' = ω'.length := hω'_red.eq
          simp only [List.length_cons] at h1
          omega
        set x' := u' * paraY M x
        have hpara_x' := para_eq M hu'_mem (paraY_dom M x) rfl
        have hx_eq : x = M.simple i * x' := by
          conv_lhs => rw [para_mul M x, ← hω_eq, wordProd_cons_m, mul_assoc]
        have hlt_x' : M.toCoxeterSystem.length x' < M.toCoxeterSystem.length (M.simple i * x') := by
          rw [← hx_eq, length_para M x, length_para M x', hpara_x'.1, hpara_x'.2]
          omega
        have hbx : basisV M x = opL M i (basisV M x') := by
          rw [opL_basis, if_pos hlt_x', ← hx_eq]
        rw [hbx]
        have hcomm := LinearMap.congr_fun (opL_comp_opR M i s) (basisV M x')
        simp only [LinearMap.comp_apply] at hcomm
        have hpiL := fun z => LinearMap.congr_fun (projPi_comp_opL M hi0) z
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hpiL
        rw [← hcomm, hpiL, hpiL, map_smul, ih x' (by rw [hpara_x'.1, hu'_len])]
  intro x
  exact aux (M.toCoxeterSystem.length (paraU M x)) x rfl

private lemma projPi_comp_opRInv (s : B r) :
    projPi M ∘ₗ opRInv M s = stepInvOp M s ∘ₗ projPi M := by
  have hstep_eq : stepInvOp M s = stepOp M s + (vT - vInv) • LinearMap.id := by
    apply linearMap_ext_basis
    intro x
    simp only [stepInvOp_basis, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      stepOp_basis]
    split_ifs
    · rfl
    · rw [add_assoc, ← add_smul]
      have : (vInv - vT) + (vT - vInv) = 0 := by ring
      rw [this, zero_smul, add_zero]
    · rw [← add_smul]
      congr 1
      ring
  rw [hstep_eq]
  apply LinearMap.ext
  intro c
  simp only [LinearMap.comp_apply, opRInv, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_add, map_smul]
  have h := LinearMap.congr_fun (projPi_comp_opR M s) c
  simp only [LinearMap.comp_apply] at h
  rw [h]

private lemma stepInvOp_eq_stepOp_add (s : B r) (c : ModV M) :
    stepInvOp M s c = stepOp M s c + (vT - vInv) • c := by
  have h : stepInvOp M s = stepOp M s + (vT - vInv) • LinearMap.id := by
    apply linearMap_ext_basis
    intro x
    simp only [stepInvOp_basis, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      stepOp_basis]
    split_ifs
    · rfl
    · rw [add_assoc, ← add_smul]
      have : (vInv - vT) + (vT - vInv) = 0 := by ring
      rw [this, zero_smul, add_zero]
    · rw [← add_smul]; congr 1; ring
  exact LinearMap.congr_fun h c

private lemma stepInvOp_stepInvOp_of_isDomSupp (s : B r) {c : ModV M} (hc : IsDomSupp M c) :
    stepInvOp M s (stepInvOp M s c) = c + (vT - vInv) • stepInvOp M s c := by
  have hpi : projPi M c = c := projPi_eq_self_of_isDomSupp M hc
  have h1 := fun z => LinearMap.congr_fun (projPi_comp_opRInv M s) z
  simp only [LinearMap.comp_apply] at h1
  have h2 := fun z => LinearMap.congr_fun (opR_comp_opRInv M s) z
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
  have hsq : opRInv M s (opRInv M s c) = c + (vT - vInv) • opRInv M s c := by
    simp only [opRInv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have : opR M s (opRInv M s c) = c := h2 c
    simp only [opRInv, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply] at this
    rw [this]
  calc stepInvOp M s (stepInvOp M s c)
      = stepInvOp M s (stepInvOp M s (projPi M c)) := by rw [hpi]
    _ = stepInvOp M s (projPi M (opRInv M s c)) := by rw [← h1]
    _ = projPi M (opRInv M s (opRInv M s c)) := by rw [← h1]
    _ = projPi M (c + (vT - vInv) • opRInv M s c) := by rw [hsq]
    _ = projPi M c + (vT - vInv) • projPi M (opRInv M s c) := by rw [map_add, map_smul]
    _ = c + (vT - vInv) • stepInvOp M s c := by rw [h1, hpi]

private lemma barOfWord_eq_foldl_stepInvOp (w : List (B r)) :
    barOfWord M w = w.foldl (fun c s => stepInvOp M s c) (basisV M 1) := by
  unfold barOfWord
  have hstep : ∀ (c : ModV M) (s : B r),
      (c.sum fun x p =>
        let xs := x * M.simple s
        let terms := inverseSimpleTerms x xs (decide (IsDominant M xs))
          (decide (M.toCoxeterSystem.length x < M.toCoxeterSystem.length xs))
        terms.foldl (fun acc (y, exponent, coeff) =>
          acc + Finsupp.single y (p * LaurentPolynomial.C coeff * LaurentPolynomial.T exponent)) 0) =
      stepInvOp M s c := by
    intro c s
    have hsingle : ∀ (x : M.Group) (p : LPoly),
        (let xs := x * M.simple s
        let terms := inverseSimpleTerms x xs (decide (IsDominant M xs))
          (decide (M.toCoxeterSystem.length x < M.toCoxeterSystem.length xs))
        terms.foldl (fun acc (y, exponent, coeff) =>
          acc + Finsupp.single y (p * LaurentPolynomial.C coeff * LaurentPolynomial.T exponent)) 0) =
        p • stepInvOp M s (basisV M x) := by
      intro x p
      dsimp only [inverseSimpleTerms]
      rw [stepInvOp_basis]
      by_cases hdom : IsDominant M (x * M.simple s)
      · simp only [decide_eq_true_eq, hdom, ↓reduceIte]
        by_cases hlt : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s)
        · simp only [hlt, ↓reduceIte, List.foldl_cons, List.foldl_nil, zero_add]
          rw [smul_add, smul_smul, basisV, basisV, Finsupp.smul_single, Finsupp.smul_single,
            smul_eq_mul, smul_eq_mul, mul_one, mul_one, add_assoc]
          congr 1
          · simp [LaurentPolynomial.T_zero]
          · rw [← Finsupp.single_add]
            congr 1
            simp only [vT, vInv, map_one, map_neg]
            ring
        · simp only [hlt, ↓reduceIte, List.foldl_cons, List.foldl_nil, zero_add]
          simp [basisV, Finsupp.smul_single, LaurentPolynomial.T_zero]
      · simp only [decide_eq_true_eq, hdom, ↓reduceIte, List.foldl_cons, List.foldl_nil, zero_add]
        rw [smul_smul, basisV, Finsupp.smul_single, smul_eq_mul, mul_one]
        congr 1
        simp only [vInv, map_neg, map_one]
        ring
    rw [Finsupp.sum]
    calc ∑ x ∈ c.support,
          (let xs := x * M.simple s
          let terms := inverseSimpleTerms x xs (decide (IsDominant M xs))
            (decide (M.toCoxeterSystem.length x < M.toCoxeterSystem.length xs))
          terms.foldl (fun acc (y, exponent, coeff) =>
            acc + Finsupp.single y (c x * LaurentPolynomial.C coeff * LaurentPolynomial.T exponent)) 0)
        = ∑ x ∈ c.support, c x • stepInvOp M s (basisV M x) := by
          refine Finset.sum_congr rfl fun x _ => hsingle x (c x)
      _ = stepInvOp M s (∑ x ∈ c.support, c x • basisV M x) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun x _ => (map_smul _ _ _).symm
      _ = stepInvOp M s c := by
          congr 1
          conv_rhs => rw [← Finsupp.sum_single c]
          simp [Finsupp.sum, basisV, Finsupp.smul_single]
  have hfold : ∀ (w : List (B r)) (c : ModV M),
      w.foldl (fun c s =>
        c.sum fun x p =>
          let xs := x * M.simple s
          let terms := inverseSimpleTerms x xs (decide (IsDominant M xs))
            (decide (M.toCoxeterSystem.length x < M.toCoxeterSystem.length xs))
          terms.foldl (fun acc (y, exponent, coeff) =>
            acc + Finsupp.single y (p * LaurentPolynomial.C coeff * LaurentPolynomial.T exponent)) 0) c =
      w.foldl (fun c s => stepInvOp M s c) c := by
    intro w
    induction w with
    | nil => intro c; rfl
    | cons s w ih =>
      intro c
      simp only [List.foldl_cons, hstep c s]
      exact ih _
  exact hfold w (basisV M 1)

/-! ### Section 3: Word Independence & Bar Involution -/

private noncomputable def opLWord (w : List (B r)) : ModV M →ₗ[LPoly] ModV M :=
  w.foldr (fun s f => opL M s ∘ₗ f) LinearMap.id

private noncomputable def opRWord (w : List (B r)) : ModV M →ₗ[LPoly] ModV M :=
  w.foldl (fun f s => opR M s ∘ₗ f) LinearMap.id

private noncomputable def opRInvWord (w : List (B r)) : ModV M →ₗ[LPoly] ModV M :=
  w.foldl (fun f s => opRInv M s ∘ₗ f) LinearMap.id

private lemma foldl_comp_linearMap {α : Type*} (F : α → ModV M →ₗ[LPoly] ModV M)
    (w : List α) (g : ModV M →ₗ[LPoly] ModV M) :
    w.foldl (fun f s => F s ∘ₗ f) g = w.foldl (fun f s => F s ∘ₗ f) LinearMap.id ∘ₗ g := by
  induction w generalizing g with
  | nil => simp
  | cons s w ih =>
    simp only [List.foldl_cons]
    rw [ih (F s ∘ₗ g), ih (F s ∘ₗ LinearMap.id), LinearMap.comp_assoc, LinearMap.comp_id]

private lemma opRWord_nil : opRWord M [] = LinearMap.id := rfl

private lemma opRWord_append_singleton (w : List (B r)) (s : B r) :
    opRWord M (w ++ [s]) = opR M s ∘ₗ opRWord M w := by
  simp [opRWord]

private lemma opRInvWord_nil : opRInvWord M [] = LinearMap.id := rfl

private lemma opRInvWord_cons (s : B r) (w : List (B r)) :
    opRInvWord M (s :: w) = opRInvWord M w ∘ₗ opRInv M s := by
  simp only [opRInvWord, List.foldl_cons]
  rw [foldl_comp_linearMap, LinearMap.comp_id]

private lemma opRInvWord_append_singleton (w : List (B r)) (s : B r) :
    opRInvWord M (w ++ [s]) = opRInv M s ∘ₗ opRInvWord M w := by
  simp [opRInvWord]

private lemma opLWord_nil : opLWord M [] = LinearMap.id := rfl

private lemma opLWord_cons (s : B r) (w : List (B r)) :
    opLWord M (s :: w) = opL M s ∘ₗ opLWord M w := rfl

private lemma opRWord_basis_one {w : List (B r)} (hw : M.toCoxeterSystem.IsReduced w) :
    opRWord M w (basisV M 1) = basisV M (M.toCoxeterSystem.wordProd w) := by
  induction w using List.reverseRecOn with
  | nil => simp [opRWord]
  | append_singleton w s ih =>
    have hw' : M.toCoxeterSystem.IsReduced w := by
      have := hw.take w.length
      simpa [List.take_left] using this
    rw [opRWord_append_singleton, LinearMap.comp_apply, ih hw', opR_basis]
    have hlt : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd w) <
        M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd w * M.simple s) := by
      have h1 := hw.eq
      rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m,
        List.length_append, List.length_singleton] at h1
      rw [hw'.eq]; omega
    rw [if_pos hlt, M.toCoxeterSystem.wordProd_append, wordProd_singleton_m]

private lemma opLWord_basis_one {w : List (B r)} (hw : M.toCoxeterSystem.IsReduced w) :
    opLWord M w (basisV M 1) = basisV M (M.toCoxeterSystem.wordProd w) := by
  induction w with
  | nil => simp [opLWord]
  | cons s w ih =>
    have hw' : M.toCoxeterSystem.IsReduced w := by simpa using hw.drop 1
    rw [opLWord_cons, LinearMap.comp_apply, ih hw', opL_basis]
    have hlt : M.toCoxeterSystem.length (M.toCoxeterSystem.wordProd w) <
        M.toCoxeterSystem.length (M.simple s * M.toCoxeterSystem.wordProd w) := by
      have h1 := hw.eq
      rw [wordProd_cons_m, List.length_cons] at h1
      rw [hw'.eq]; omega
    rw [if_pos hlt, wordProd_cons_m]

private lemma opLWord_comp_opRWord (w₁ w₂ : List (B r)) :
    opLWord M w₁ ∘ₗ opRWord M w₂ = opRWord M w₂ ∘ₗ opLWord M w₁ := by
  have step : ∀ (s : B r) (w : List (B r)),
      opL M s ∘ₗ opRWord M w = opRWord M w ∘ₗ opL M s := by
    intro s w
    induction w using List.reverseRecOn with
    | nil => simp [opRWord]
    | append_singleton w t ih =>
      rw [opRWord_append_singleton, ← LinearMap.comp_assoc, opL_comp_opR,
        LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]
  induction w₁ with
  | nil => simp [opLWord]
  | cons s w₁ ih =>
    rw [opLWord_cons, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc, step,
      LinearMap.comp_assoc]

private lemma opLInv_comp_opRInvWord (s : B r) (w : List (B r)) :
    opLInv M s ∘ₗ opRInvWord M w = opRInvWord M w ∘ₗ opLInv M s := by
  induction w using List.reverseRecOn with
  | nil => simp [opRInvWord]
  | append_singleton w t ih =>
    rw [opRInvWord_append_singleton, ← LinearMap.comp_assoc, opLInv_comp_opRInv,
      LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc]

private lemma opRWord_eq_of_isReduced {w₁ w₂ : List (B r)}
    (h₁ : M.toCoxeterSystem.IsReduced w₁) (h₂ : M.toCoxeterSystem.IsReduced w₂)
    (heq : M.toCoxeterSystem.wordProd w₁ = M.toCoxeterSystem.wordProd w₂) :
    opRWord M w₁ = opRWord M w₂ := by
  apply linearMap_ext_basis
  intro y
  obtain ⟨η, hη_red, hη_eq⟩ := M.toCoxeterSystem.exists_isReduced y
  have hby : basisV M y = opLWord M η (basisV M 1) := by
    rw [opLWord_basis_one M hη_red, ← hη_eq]
  rw [hby]
  have hc1 := LinearMap.congr_fun (opLWord_comp_opRWord M η w₁) (basisV M 1)
  have hc2 := LinearMap.congr_fun (opLWord_comp_opRWord M η w₂) (basisV M 1)
  simp only [LinearMap.comp_apply] at hc1 hc2
  rw [← hc1, ← hc2, opRWord_basis_one M h₁, opRWord_basis_one M h₂, heq]

private lemma opRInvWord_comp_opRWord_reverse (w : List (B r)) :
    opRInvWord M w ∘ₗ opRWord M w.reverse = LinearMap.id := by
  induction w with
  | nil => simp [opRInvWord, opRWord]
  | cons s w ih =>
    apply LinearMap.ext
    intro c
    rw [opRInvWord_cons, List.reverse_cons, opRWord_append_singleton]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have h1 := LinearMap.congr_fun (opRInv_comp_opR M s) (opRWord M w.reverse c)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1]
    exact LinearMap.congr_fun ih c

private lemma opRWord_reverse_comp_opRInvWord (w : List (B r)) :
    opRWord M w.reverse ∘ₗ opRInvWord M w = LinearMap.id := by
  induction w with
  | nil => simp [opRInvWord, opRWord]
  | cons s w ih =>
    apply LinearMap.ext
    intro c
    rw [opRInvWord_cons, List.reverse_cons, opRWord_append_singleton]
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have h1 := LinearMap.congr_fun ih (opRInv M s c)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [h1]
    exact LinearMap.congr_fun (opR_comp_opRInv M s) c

private lemma opRInvWord_eq_of_isReduced {w₁ w₂ : List (B r)}
    (h₁ : M.toCoxeterSystem.IsReduced w₁) (h₂ : M.toCoxeterSystem.IsReduced w₂)
    (heq : M.toCoxeterSystem.wordProd w₁ = M.toCoxeterSystem.wordProd w₂) :
    opRInvWord M w₁ = opRInvWord M w₂ := by
  have hrev : opRWord M w₁.reverse = opRWord M w₂.reverse :=
    opRWord_eq_of_isReduced M h₁.reverse h₂.reverse
      (by simp [M.toCoxeterSystem.wordProd_reverse, heq])
  calc opRInvWord M w₁
      = opRInvWord M w₁ ∘ₗ LinearMap.id := by simp
    _ = opRInvWord M w₁ ∘ₗ (opRWord M w₂.reverse ∘ₗ opRInvWord M w₂) := by
        rw [opRWord_reverse_comp_opRInvWord]
    _ = (opRInvWord M w₁ ∘ₗ opRWord M w₁.reverse) ∘ₗ opRInvWord M w₂ := by
        rw [← hrev, LinearMap.comp_assoc]
    _ = opRInvWord M w₂ := by
        rw [opRInvWord_comp_opRWord_reverse, LinearMap.id_comp]

private lemma barOfWord_eq_projPi_opRInvWord (w : List (B r)) :
    barOfWord M w = projPi M (opRInvWord M w (basisV M 1)) := by
  rw [barOfWord_eq_foldl_stepInvOp]
  induction w using List.reverseRecOn with
  | nil =>
    simp only [List.foldl_nil, opRInvWord_nil, LinearMap.id_apply]
    have hdom1 : IsDominant M (1 : M.Group) := by
      intro s _; rw [M.toCoxeterSystem.length_one, mul_one, length_msimple]; omega
    exact (projPi_basis_of_dominant M hdom1).symm
  | append_singleton w s ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, opRInvWord_append_singleton,
      LinearMap.comp_apply]
    have h := LinearMap.congr_fun (projPi_comp_opRInv M s) (opRInvWord M w (basisV M 1))
    simp only [LinearMap.comp_apply] at h
    exact h.symm

private lemma barOfWord_eq_of_isReduced {w₁ w₂ : List (B r)}
    (h₁ : M.toCoxeterSystem.IsReduced w₁) (h₂ : M.toCoxeterSystem.IsReduced w₂)
    (heq : M.toCoxeterSystem.wordProd w₁ = M.toCoxeterSystem.wordProd w₂) :
    barOfWord M w₁ = barOfWord M w₂ := by
  rw [barOfWord_eq_projPi_opRInvWord, barOfWord_eq_projPi_opRInvWord,
    opRInvWord_eq_of_isReduced M h₁ h₂ heq]

private noncomputable def barBasis (x : M.Group) : ModV M :=
  barOfWord M (Classical.choose (M.toCoxeterSystem.exists_isReduced x))

private lemma barBasis_eq_barOfWord {w : List (B r)} (hw : M.toCoxeterSystem.IsReduced w) :
    barBasis M (M.toCoxeterSystem.wordProd w) = barOfWord M w := by
  unfold barBasis
  have hspec := Classical.choose_spec (M.toCoxeterSystem.exists_isReduced (M.toCoxeterSystem.wordProd w))
  exact barOfWord_eq_of_isReduced M hspec.1 hw hspec.2.symm

private noncomputable def barMap (c : ModV M) : ModV M :=
  c.sum fun x p => (LaurentPolynomial.invert p) • barBasis M x

private lemma isBarInvariant_iff (c : ModV M) : IsBarInvariant M c ↔ c = barMap M c := Iff.rfl

private lemma barMap_zero : barMap M 0 = 0 := by simp [barMap]

private lemma barMap_add (c₁ c₂ : ModV M) : barMap M (c₁ + c₂) = barMap M c₁ + barMap M c₂ := by
  unfold barMap
  refine Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul])

private lemma barMap_neg (c : ModV M) : barMap M (-c) = -barMap M c := by
  have h := barMap_add M c (-c)
  rw [add_neg_cancel, barMap_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma barMap_sub (c₁ c₂ : ModV M) : barMap M (c₁ - c₂) = barMap M c₁ - barMap M c₂ := by
  rw [sub_eq_add_neg, barMap_add, barMap_neg, ← sub_eq_add_neg]

private lemma barMap_single (x : M.Group) (p : LPoly) :
    barMap M (Finsupp.single x p) = (LaurentPolynomial.invert p) • barBasis M x := by
  unfold barMap
  rw [Finsupp.sum_single_index (by simp)]

private lemma barMap_basis (x : M.Group) : barMap M (basisV M x) = barBasis M x := by
  rw [basisV, barMap_single, map_one, one_smul]

private lemma barMap_smul (p : LPoly) (c : ModV M) :
    barMap M (p • c) = (LaurentPolynomial.invert p) • barMap M c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [barMap_zero]
  | add f g hf hg => simp [smul_add, barMap_add, hf, hg]
  | single x q =>
    rw [Finsupp.smul_single, smul_eq_mul, barMap_single, barMap_single, map_mul, smul_smul]

private lemma barMap_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ModV M) :
    barMap M (∑ i ∈ s, f i) = ∑ i ∈ s, barMap M (f i) := by
  induction s using Finset.induction with
  | empty => simp [barMap_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, barMap_add, ih]

private lemma isDomSupp_barBasis (x : M.Group) : IsDomSupp M (barBasis M x) := by
  unfold barBasis
  rw [barOfWord_eq_projPi_opRInvWord]
  exact isDomSupp_projPi M _

private lemma isDomSupp_barMap (c : ModV M) : IsDomSupp M (barMap M c) := by
  induction c using Finsupp.induction_linear with
  | zero => intro y hy; simp [barMap_zero] at hy
  | add f g hf hg =>
    intro y hy
    rw [barMap_add, Finsupp.add_apply] at hy
    by_cases h1 : barMap M f y = 0
    · apply hg y
      intro h2; exact hy (by simp [h1, h2])
    · exact hf y h1
  | single x p =>
    intro y hy
    rw [barMap_single, Finsupp.smul_apply] at hy
    apply isDomSupp_barBasis M x y
    intro h0; exact hy (by simp [h0])

private lemma barMap_stepOp_basis {x : M.Group} (hx : IsDominant M x) (s : B r) :
    barMap M (stepOp M s (basisV M x)) = stepInvOp M s (barMap M (basisV M x)) := by
  obtain ⟨w, hw_red, hw_eq⟩ := M.toCoxeterSystem.exists_isReduced x
  have hbx : barMap M (basisV M x) = barOfWord M w := by
    rw [barMap_basis, hw_eq, barBasis_eq_barOfWord M hw_red]
  rw [stepOp_basis]
  by_cases hdom : IsDominant M (x * M.simple s)
  · rw [if_pos hdom]
    by_cases hlt : M.toCoxeterSystem.length x < M.toCoxeterSystem.length (x * M.simple s)
    · rw [if_pos hlt]
      have hws_red : M.toCoxeterSystem.IsReduced (w ++ [s]) := by
        unfold CoxeterSystem.IsReduced
        rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, ← hw_eq,
          List.length_append, List.length_singleton, ← hw_red.eq, ← hw_eq]
        exact (not_isRightDescent_m_iff M x s).mp
          (show ¬M.toCoxeterSystem.IsRightDescent x s by
            unfold CoxeterSystem.IsRightDescent; rw [msimple_eq]; omega)
      have hws_prod : M.toCoxeterSystem.wordProd (w ++ [s]) = x * M.simple s := by
        rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, ← hw_eq]
      rw [barMap_basis, ← hws_prod, barBasis_eq_barOfWord M hws_red, hbx,
        barOfWord_eq_foldl_stepInvOp, barOfWord_eq_foldl_stepInvOp,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    · rw [if_neg hlt]
      set x' := x * M.simple s
      have hx'_lt : M.toCoxeterSystem.length x' < M.toCoxeterSystem.length (x' * M.simple s) := by
        rw [show x' * M.simple s = x by exact mul_msimple_cancel_right M x s]
        dsimp only [x'] at hlt ⊢
        rcases length_mul_msimple M x s with h | h <;> omega
      obtain ⟨w', hw'_red, hw'_eq⟩ := M.toCoxeterSystem.exists_isReduced x'
      have hw's_red : M.toCoxeterSystem.IsReduced (w' ++ [s]) := by
        unfold CoxeterSystem.IsReduced
        rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, ← hw'_eq,
          List.length_append, List.length_singleton, ← hw'_red.eq, ← hw'_eq]
        exact (not_isRightDescent_m_iff M x' s).mp
          (show ¬M.toCoxeterSystem.IsRightDescent x' s by
            unfold CoxeterSystem.IsRightDescent; rw [msimple_eq]; omega)
      have hw's_prod : M.toCoxeterSystem.wordProd (w' ++ [s]) = x := by
        rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, ← hw'_eq]
        exact mul_msimple_cancel_right M x s
      have hbar_x : barMap M (basisV M x) = stepInvOp M s (barMap M (basisV M x')) := by
        rw [barMap_basis, ← hw's_prod, barBasis_eq_barOfWord M hw's_red, barMap_basis, hw'_eq,
          barBasis_eq_barOfWord M hw'_red, barOfWord_eq_foldl_stepInvOp,
          barOfWord_eq_foldl_stepInvOp, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [barMap_add, barMap_smul, map_sub, invert_vInv, invert_vT, hbar_x,
        stepInvOp_stepInvOp_of_isDomSupp M s (isDomSupp_barMap M _)]
  · rw [if_neg hdom]
    obtain ⟨hlt, i, hi0, hxs_eq⟩ := deodhar_not_dominant M hx hdom
    have hws_red : M.toCoxeterSystem.IsReduced (w ++ [s]) := by
      unfold CoxeterSystem.IsReduced
      rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, ← hw_eq,
        List.length_append, List.length_singleton, ← hw_red.eq, ← hw_eq]
      exact (not_isRightDescent_m_iff M x s).mp
        (show ¬M.toCoxeterSystem.IsRightDescent x s by
          unfold CoxeterSystem.IsRightDescent; rw [msimple_eq]; omega)
    have hiw_red : M.toCoxeterSystem.IsReduced (i :: w) := by
      unfold CoxeterSystem.IsReduced
      rw [wordProd_cons_m, ← hw_eq, ← hxs_eq, List.length_cons,
        ← hw_red.eq, ← hw_eq]
      exact (not_isRightDescent_m_iff M x s).mp
        (show ¬M.toCoxeterSystem.IsRightDescent x s by
          unfold CoxeterSystem.IsRightDescent; rw [msimple_eq]; omega)
    have hprod_eq : M.toCoxeterSystem.wordProd (w ++ [s]) = M.toCoxeterSystem.wordProd (i :: w) := by
      rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m,
        wordProd_cons_m, ← hw_eq, hxs_eq]
    have hrinv_eq : opRInvWord M (w ++ [s]) = opRInvWord M (i :: w) :=
      opRInvWord_eq_of_isReduced M hws_red hiw_red hprod_eq
    have hRInv_one : opRInv M i (basisV M 1) = opLInv M i (basisV M 1) := by
      rw [opRInv_basis, opLInv_basis]
      simp
    have hstep_pi := LinearMap.congr_fun (projPi_comp_opRInv M s) (opRInvWord M w (basisV M 1))
    simp only [LinearMap.comp_apply] at hstep_pi
    have hcomm := LinearMap.congr_fun (opLInv_comp_opRInvWord M i w) (basisV M 1)
    simp only [LinearMap.comp_apply] at hcomm
    have hpiL := LinearMap.congr_fun (projPi_comp_opLInv M hi0) (opRInvWord M w (basisV M 1))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hpiL
    rw [barMap_smul, map_neg, invert_vT, hbx, barOfWord_eq_projPi_opRInvWord, ← hstep_pi]
    change (-vInv) • projPi M (opRInvWord M w (basisV M 1)) =
      projPi M ((opRInv M s ∘ₗ opRInvWord M w) (basisV M 1))
    rw [← opRInvWord_append_singleton, hrinv_eq, opRInvWord_cons, LinearMap.comp_apply,
      hRInv_one, ← hcomm, hpiL]

private lemma barMap_stepOp {c : ModV M} (hc : IsDomSupp M c) (s : B r) :
    barMap M (stepOp M s c) = stepInvOp M s (barMap M c) := by
  induction c using Finsupp.induction with
  | zero => simp [barMap_zero]
  | single_add x p f hx hp ih =>
    have hdom_x : IsDominant M x := by
      apply hc x
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hx, add_zero]
      exact hp
    have hdom_f : IsDomSupp M f := by
      intro y hy
      apply hc y
      have hyx : y ≠ x := fun h => hx (h ▸ Finsupp.mem_support_iff.mpr hy)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hyx, zero_add]
      exact hy
    rw [map_add, barMap_add, barMap_add, map_add, ih hdom_f,
      show Finsupp.single x p = p • basisV M x by simp [basisV, Finsupp.smul_single],
      map_smul, barMap_smul, barMap_smul, map_smul, barMap_stepOp_basis M hdom_x s]

private lemma barMap_stepInvOp {c : ModV M} (hc : IsDomSupp M c) (s : B r) :
    barMap M (stepInvOp M s c) = stepOp M s (barMap M c) := by
  rw [stepInvOp_eq_stepOp_add, barMap_add, barMap_smul, map_sub, invert_vT, invert_vInv,
    barMap_stepOp M hc s, stepInvOp_eq_stepOp_add, add_assoc, ← add_smul]
  have : (vT - vInv) + (vInv - vT) = 0 := by ring
  rw [this, zero_smul, add_zero]

private lemma barMap_barMap_basis {x : M.Group} (hx : IsDominant M x) :
    barMap M (barMap M (basisV M x)) = basisV M x := by
  have aux : ∀ n : ℕ, ∀ x : M.Group, M.toCoxeterSystem.length x = n → IsDominant M x →
      barMap M (barMap M (basisV M x)) = basisV M x := by
    intro n
    induction n with
    | zero =>
      intro x hlen _
      have hx1 : x = 1 := M.toCoxeterSystem.length_eq_zero_iff.mp hlen
      subst hx1
      have h1 : barMap M (basisV M 1) = basisV M 1 := by
        rw [barMap_basis, ← M.toCoxeterSystem.wordProd_nil,
          barBasis_eq_barOfWord M (by simp [CoxeterSystem.IsReduced]),
          barOfWord_eq_foldl_stepInvOp]
        rfl
      rw [h1, h1]
    | succ n ih =>
      intro x hlen hx_dom
      have hx_ne : x ≠ 1 := by
        intro h; subst h; simp at hlen
      obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_rightDescent_of_ne_one hx_ne
      set x' := x * M.simple s
      have hx'_dom : IsDominant M x' := dominant_of_right_descent M hx_dom hs
      have hx'_len : M.toCoxeterSystem.length x' = n := by
        have := (isRightDescent_m_iff M x s).mp hs
        dsimp only [x']; omega
      have hstep_x : stepOp M s (basisV M x') = basisV M x := by
        rw [stepOp_basis]
        have hx's : x' * M.simple s = x := mul_msimple_cancel_right M x s
        rw [hx's, if_pos hx_dom, if_pos (by omega)]
      have hdom_bx' : IsDomSupp M (basisV M x') := by
        intro y hy
        rw [basisV, Finsupp.single_apply] at hy
        split_ifs at hy with heq
        · exact heq ▸ hx'_dom
        · exact absurd rfl hy
      rw [← hstep_x, barMap_stepOp M hdom_bx' s,
        barMap_stepInvOp M (isDomSupp_barMap M _) s, ih x' hx'_len hx'_dom]
  exact aux (M.toCoxeterSystem.length x) x rfl hx

private lemma barMap_barMap_of_isDomSupp {c : ModV M} (hc : IsDomSupp M c) :
    barMap M (barMap M c) = c := by
  induction c using Finsupp.induction with
  | zero => simp [barMap_zero]
  | single_add x p f hx hp ih =>
    have hdom_x : IsDominant M x := by
      apply hc x
      rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hx, add_zero]
      exact hp
    have hdom_f : IsDomSupp M f := by
      intro y hy
      apply hc y
      have hyx : y ≠ x := fun h => hx (h ▸ Finsupp.mem_support_iff.mpr hy)
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hyx, zero_add]
      exact hy
    rw [barMap_add, barMap_add, ih hdom_f,
      show Finsupp.single x p = p • basisV M x by simp [basisV, Finsupp.smul_single],
      barMap_smul, barMap_smul, barMap_barMap_basis M hdom_x]
    have hinv : LaurentPolynomial.invert (LaurentPolynomial.invert p) = p :=
      LaurentPolynomial.invert.apply_symm_apply p
    rw [hinv]

/-! ### Section 4: Bruhat Unitriangularity of `barOfWord` -/

private lemma barOfWord_support_and_leading {w : List (B r)}
    (hw_red : M.toCoxeterSystem.IsReduced w)
    (hw_dom : IsDominant M (M.toCoxeterSystem.wordProd w)) :
    (barOfWord M w) (M.toCoxeterSystem.wordProd w) = 1 ∧
    ∀ y : M.Group, (barOfWord M w) y ≠ 0 →
      IsDominant M y ∧ bruhatLE M y (M.toCoxeterSystem.wordProd w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [barOfWord_eq_foldl_stepInvOp]
    simp only [List.foldl_nil, M.toCoxeterSystem.wordProd_nil, basisV]
    refine ⟨Finsupp.single_eq_same, fun y hy => ?_⟩
    rw [Finsupp.single_apply] at hy
    split_ifs at hy with heq
    · subst heq; exact ⟨hw_dom, bruhatLE_refl M 1⟩
    · exact absurd rfl hy
  | append_singleton w s ih =>
    set x' := M.toCoxeterSystem.wordProd w
    set x := x' * M.simple s
    have hx_eq : M.toCoxeterSystem.wordProd (w ++ [s]) = x := by
      rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m]
    rw [hx_eq] at hw_dom ⊢
    have hw'_red : M.toCoxeterSystem.IsReduced w := by
      have := hw_red.take w.length
      simpa [List.take_left] using this
    have hlen_lt : M.toCoxeterSystem.length x' < M.toCoxeterSystem.length x := by
      have h1 := hw_red.eq
      rw [hx_eq, List.length_append, List.length_singleton] at h1
      have h2 := hw'_red.eq
      dsimp only [x'] at h2 ⊢
      omega
    have hx'_dom : IsDominant M x' := by
      have hxs : x * M.simple s = x' := mul_msimple_cancel_right M x' s
      have hhd : M.toCoxeterSystem.length (x * M.simple s) < M.toCoxeterSystem.length x := by
        rwa [hxs]
      simpa [hxs] using dominant_of_right_descent M hw_dom hhd
    obtain ⟨ih_lead, ih_supp⟩ := ih hw'_red hx'_dom
    have hbar_step : barOfWord M (w ++ [s]) = stepInvOp M s (barOfWord M w) := by
      rw [barOfWord_eq_foldl_stepInvOp, barOfWord_eq_foldl_stepInvOp,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hstep_expand : ∀ c : ModV M, ∀ z : M.Group,
        (stepInvOp M s c) z = ∑ y ∈ c.support, c y * (stepInvOp M s (basisV M y)) z := by
      intro c z
      have hc : c = ∑ y ∈ c.support, c y • basisV M y := by
        conv_lhs => rw [← Finsupp.sum_single c]
        simp [Finsupp.sum, basisV, Finsupp.smul_single]
      conv_lhs => rw [hc]
      rw [map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hsupp : ∀ z : M.Group, (barOfWord M (w ++ [s])) z ≠ 0 →
        IsDominant M z ∧ bruhatLE M z x := by
      intro z hz
      have hz_dom : IsDominant M z := by
        rw [barOfWord_eq_projPi_opRInvWord] at hz
        exact isDomSupp_projPi M _ z hz
      refine ⟨hz_dom, ?_⟩
      rw [hbar_step, hstep_expand] at hz
      obtain ⟨y, hy_mem, hy_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have hy_supp := ih_supp y (Finsupp.mem_support_iff.mp hy_mem)
      obtain ⟨u, hu_sub, hu_eq⟩ :=
        exists_sublist_of_bruhatRel M ((bruhatLE_iff_bruhatRel M y x').mp hy_supp.2) w rfl
      have hterm_nz : (stepInvOp M s (basisV M y)) z ≠ 0 := right_ne_zero_of_mul hy_nz
      rw [stepInvOp_basis] at hterm_nz
      have hz_cases : z = y ∨ z = y * M.simple s := by
        split_ifs at hterm_nz
        · rw [Finsupp.add_apply, Finsupp.smul_apply, basisV, basisV, Finsupp.single_apply,
            Finsupp.single_apply] at hterm_nz
          by_cases h1 : y * M.simple s = z
          · exact Or.inr h1.symm
          · by_cases h2 : y = z
            · exact Or.inl h2.symm
            · simp [h1, h2] at hterm_nz
        · rw [basisV, Finsupp.single_apply] at hterm_nz
          split_ifs at hterm_nz with h1
          · exact Or.inr h1.symm
          · exact absurd rfl hterm_nz
        · rw [Finsupp.smul_apply, basisV, Finsupp.single_apply] at hterm_nz
          split_ifs at hterm_nz with h1
          · exact Or.inl h1.symm
          · simp at hterm_nz
      rw [bruhatLE_iff_bruhatRel]
      rcases hz_cases with rfl | rfl
      · exact bruhatRel_of_sublist_reduced M hw_red hx_eq
          (hu_sub.trans (List.sublist_append_left w [s])) hu_eq
      · exact bruhatRel_of_sublist_reduced M hw_red hx_eq
          (hu_sub.append (List.Sublist.refl [s]))
          (by rw [M.toCoxeterSystem.wordProd_append, wordProd_singleton_m, hu_eq])
    refine ⟨?_, hsupp⟩
    rw [hbar_step, hstep_expand]
    have hx'_mem : x' ∈ (barOfWord M w).support := by
      rw [Finsupp.mem_support_iff, ih_lead]; exact one_ne_zero
    rw [Finset.sum_eq_single x']
    · rw [ih_lead, one_mul, stepInvOp_basis, if_pos hw_dom, if_pos hlen_lt,
        Finsupp.add_apply, Finsupp.smul_apply, basisV, basisV, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (show x ≠ x' by
          intro h; have := congrArg M.toCoxeterSystem.length h; omega),
        smul_zero, add_zero]
    · intro y hy_mem hy_ne
      have hy_bruhat := (ih_supp y (Finsupp.mem_support_iff.mp hy_mem)).2
      have hy_len : M.toCoxeterSystem.length y < M.toCoxeterSystem.length x' :=
        length_lt_of_bruhatLE_ne M hy_bruhat hy_ne
      have hy_ne_x : x ≠ y := by
        intro h; subst h; omega
      have hys_ne_x : x ≠ y * M.simple s := by
        intro h
        have h1 := M.toCoxeterSystem.length_mul_le y (M.simple s)
        rw [← h, length_msimple] at h1
        omega
      have hterm0 : (stepInvOp M s (basisV M y)) x = 0 := by
        rw [stepInvOp_basis]
        split_ifs
        · rw [Finsupp.add_apply, Finsupp.smul_apply, basisV, basisV,
            Finsupp.single_eq_of_ne hys_ne_x, Finsupp.single_eq_of_ne hy_ne_x, smul_zero, add_zero]
        · rw [basisV, Finsupp.single_eq_of_ne hys_ne_x]
        · rw [Finsupp.smul_apply, basisV, Finsupp.single_eq_of_ne hy_ne_x, smul_zero]
      rw [hterm0, mul_zero]
    · intro hnot; exact absurd hx'_mem hnot

private lemma barBasis_leading {x : M.Group} (hx : IsDominant M x) :
    (barBasis M x) x = 1 := by
  obtain ⟨w, hw_red, hw_eq⟩ := M.toCoxeterSystem.exists_isReduced x
  rw [hw_eq, barBasis_eq_barOfWord M hw_red]
  exact (barOfWord_support_and_leading M hw_red (hw_eq ▸ hx)).1

private lemma barBasis_support {x y : M.Group} (hx : IsDominant M x) (hy : (barBasis M x) y ≠ 0) :
    IsDominant M y ∧ bruhatLE M y x := by
  obtain ⟨w, hw_red, hw_eq⟩ := M.toCoxeterSystem.exists_isReduced x
  rw [hw_eq, barBasis_eq_barOfWord M hw_red] at hy
  have h := (barOfWord_support_and_leading M hw_red (hw_eq ▸ hx)).2 y hy
  rwa [← hw_eq] at h

end HeckeModule

/-! ### Section 5: Positive-Degree Polynomials & Canonical Basis Construction -/

section CanonicalBasis

variable {r : ℕ} (M : CoxeterMatrix (Fin (r + 1)))

private def PosPoly (p : LPoly) : Prop :=
  ∃ q : Polynomial ℤ, p = LaurentPolynomial.T 1 * Polynomial.toLaurent q

private lemma posPoly_zero : PosPoly 0 := ⟨0, by simp⟩

private lemma posPoly_add {p₁ p₂ : LPoly} (h₁ : PosPoly p₁) (h₂ : PosPoly p₂) :
    PosPoly (p₁ + p₂) := by
  obtain ⟨q₁, rfl⟩ := h₁
  obtain ⟨q₂, rfl⟩ := h₂
  exact ⟨q₁ + q₂, by rw [map_add, mul_add]⟩

private lemma posPoly_mul {p₁ p₂ : LPoly} (h₁ : PosPoly p₁) (h₂ : PosPoly p₂) :
    PosPoly (p₁ * p₂) := by
  obtain ⟨q₁, rfl⟩ := h₁
  obtain ⟨q₂, rfl⟩ := h₂
  refine ⟨q₁ * Polynomial.X * q₂, ?_⟩
  simp only [map_mul, Polynomial.toLaurent_X]
  ring

private lemma posPoly_finset_sum {ι : Type*} (s : Finset ι) (f : ι → LPoly)
    (hf : ∀ i ∈ s, PosPoly (f i)) : PosPoly (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simpa using posPoly_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact posPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma laurent_decomp (p : LPoly) :
    p = LaurentPolynomial.T 1 * Polynomial.toLaurent
          (LaurentPolynomial.trunc (LaurentPolynomial.T (-1) * p)) +
        LaurentPolynomial.C (p.coeff 0) +
        LaurentPolynomial.invert
          (LaurentPolynomial.T 1 * Polynomial.toLaurent
            (LaurentPolynomial.trunc (LaurentPolynomial.T (-1) * LaurentPolynomial.invert p))) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    conv_lhs => rw [hp, hq]
    ring
  | C_mul_T n a =>
    have hmul : LaurentPolynomial.T (-1) * (LaurentPolynomial.C a * LaurentPolynomial.T n) =
        LaurentPolynomial.C a * LaurentPolynomial.T (n - 1) := by
      rw [← mul_assoc, LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add]
      ring_nf
    have hinv_mul : LaurentPolynomial.T (-1) *
        LaurentPolynomial.invert (LaurentPolynomial.C a * LaurentPolynomial.T n) =
        LaurentPolynomial.C a * LaurentPolynomial.T (-n - 1) := by
      simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
      rw [← mul_assoc, LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add]
      ring_nf
    have hcoeff0 : (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff 0 =
        if n = 0 then a else 0 := by
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
      by_cases h : n = 0 <;> simp [h]
    have hmon : ∀ (m : ℕ) (c : ℤ),
        Polynomial.toLaurent (Polynomial.monomial m c) =
          LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ) := by
      intro m c
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X_pow]
    rw [hmul, hinv_mul, LaurentPolynomial.trunc_C_mul_T, LaurentPolynomial.trunc_C_mul_T, hcoeff0]
    by_cases hn_pos : 0 < n
    · have h1 : 0 ≤ n - 1 := by omega
      have h2 : ¬0 ≤ -n - 1 := by omega
      have h3 : n ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceIte, map_zero, mul_zero, add_zero, hmon]
      rw [← mul_assoc, LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add]
      have hnat : ((n - 1).toNat : ℤ) + 1 = n := by omega
      rw [add_comm, hnat]
    · by_cases hn_zero : n = 0
      · subst hn_zero
        simp [LaurentPolynomial.T_zero]
      · have h1 : ¬0 ≤ n - 1 := by omega
        have h2 : 0 ≤ -n - 1 := by omega
        simp only [h1, h2, hn_zero, ↓reduceIte, map_zero, mul_zero, zero_add, hmon,
          map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.invert_C]
        rw [← mul_assoc, LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add]
        have hnat : (-1 : ℤ) + -((-n - 1).toNat : ℤ) = n := by omega
        rw [hnat]

private lemma exists_posPoly_of_invert_eq_neg {p : LPoly}
    (h : LaurentPolynomial.invert p = -p) :
    ∃ a : LPoly, PosPoly a ∧ p = a - LaurentPolynomial.invert a := by
  have hc0 : p.coeff 0 = 0 := by
    have h0 := congrArg (fun f : LPoly => f.coeff 0) h
    simp only [LaurentPolynomial.invert_apply, neg_zero, AddMonoidAlgebra.coeff_neg,
      Finsupp.neg_apply] at h0
    omega
  set q := LaurentPolynomial.trunc (LaurentPolynomial.T (-1) * p)
  set a := LaurentPolynomial.T 1 * Polynomial.toLaurent q
  refine ⟨a, ⟨q, rfl⟩, ?_⟩
  have hd := laurent_decomp p
  rw [hc0, map_zero, add_zero, h, mul_neg, map_neg, map_neg, mul_neg, map_neg] at hd
  simpa [a, q, sub_eq_add_neg] using hd

private lemma isCanonical_zero_of_not_dom_bruhat {x y : M.Group} {c : ModV M}
    (hx : IsDominant M x) (hc : IsCanonical M x c)
    (hnot : ¬(IsDominant M y ∧ bruhatLE M y x)) : c y = 0 := by
  by_cases hyx : y = x
  · exfalso; subst hyx; exact hnot ⟨hx, bruhatLE_refl M y⟩
  · have h := hc.2.1 y hyx
    simpa [hnot] using h

private lemma isCanonical_zero_of_length_gt {x y : M.Group} {c : ModV M}
    (hx : IsDominant M x) (hc : IsCanonical M x c)
    (hlt : M.toCoxeterSystem.length x < M.toCoxeterSystem.length y) : c y = 0 := by
  apply isCanonical_zero_of_not_dom_bruhat M hx hc
  rintro ⟨_, hle⟩
  have := length_le_of_bruhatLE M hle
  omega

private lemma isCanonical_zero_of_length_eq_ne {x y : M.Group} {c : ModV M}
    (hx : IsDominant M x) (hc : IsCanonical M x c)
    (heq : M.toCoxeterSystem.length y = M.toCoxeterSystem.length x) (hne : y ≠ x) : c y = 0 := by
  apply isCanonical_zero_of_not_dom_bruhat M hx hc
  rintro ⟨_, hle⟩
  have := length_lt_of_bruhatLE_ne M hle hne
  omega

theorem exists_isCanonical (x : M.Group) (hx : IsDominant M x) :
    ∃ c : ModV M, IsCanonical M x c := by
  have aux : ∀ n : ℕ, ∀ x : M.Group, M.toCoxeterSystem.length x = n → IsDominant M x →
      ∃ c : ModV M, IsCanonical M x c := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hlen hx
      have hcanon : ∀ y : M.Group, IsDominant M y → M.toCoxeterSystem.length y < n →
          ∃ c : ModV M, IsCanonical M y c :=
        fun y hy hlt => ih (M.toCoxeterSystem.length y) hlt y rfl hy
      let Good : ℕ → ModV M → Prop := fun k d =>
        d x = 1 ∧
        (∀ y : M.Group, y ≠ x →
          if IsDominant M y ∧ bruhatLE M y x then PosPoly (d y) else d y = 0) ∧
        (∀ y : M.Group, k ≤ M.toCoxeterSystem.length y → (barMap M d - d) y = 0)
      have hbase : Good n (basisV M x) := by
        refine ⟨by simp [basisV], ?_, ?_⟩
        · intro y hy
          split_ifs
          · rw [basisV, Finsupp.single_eq_of_ne hy]
            exact posPoly_zero
          · rw [basisV, Finsupp.single_eq_of_ne hy]
        · intro y hy
          rw [Finsupp.sub_apply, barMap_basis]
          by_cases hyx : y = x
          · subst hyx
            rw [barBasis_leading M hx, basisV, Finsupp.single_eq_same, sub_self]
          · have hbx : (basisV M x) y = 0 := by rw [basisV, Finsupp.single_eq_of_ne hyx]
            have hbar0 : (barBasis M x) y = 0 := by
              by_contra hnz
              have hbr := (barBasis_support M hx hnz).2
              have hlt := length_lt_of_bruhatLE_ne M hbr hyx
              omega
            rw [hbar0, hbx, sub_self]
      have hstep : ∀ k : ℕ, k < n → ∀ d : ModV M, Good (k + 1) d → ∃ d' : ModV M, Good k d' := by
        intro k hk d hd
        obtain ⟨hdx, hd_coeff, hd_van⟩ := hd
        have hd_supp : ∀ y : M.Group, d y ≠ 0 → IsDominant M y ∧ bruhatLE M y x := by
          intro y hy
          by_cases hyx : y = x
          · subst hyx; exact ⟨hx, bruhatLE_refl M y⟩
          · have h := hd_coeff y hyx
            by_contra hnot
            rw [if_neg hnot] at h
            exact hy h
        have hd_dom : IsDomSupp M d := fun y hy => (hd_supp y hy).1
        set Δ := barMap M d - d
        have hΔ_bar : barMap M Δ = -Δ := by
          rw [barMap_sub, barMap_barMap_of_isDomSupp M hd_dom, neg_sub]
        have hΔ_supp : ∀ y : M.Group, Δ y ≠ 0 → IsDominant M y ∧ bruhatLE M y x := by
          intro y hy
          have hbar_supp : ∀ z : M.Group, (barMap M d) z ≠ 0 → IsDominant M z ∧ bruhatLE M z x := by
            intro z hz
            have hsum : (barMap M d) z = ∑ w ∈ d.support,
                LaurentPolynomial.invert (d w) * (barBasis M w) z := by
              simp only [barMap, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply,
                smul_eq_mul]
            rw [hsum] at hz
            obtain ⟨w, hw_mem, hw_nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
            have hw_info := hd_supp w (Finsupp.mem_support_iff.mp hw_mem)
            have hbz := barBasis_support M hw_info.1 (right_ne_zero_of_mul hw_nz)
            exact ⟨hbz.1, bruhatLE_trans M hbz.2 hw_info.2⟩
          rw [Finsupp.sub_apply] at hy
          by_cases h1 : (barMap M d) y = 0
          · apply hd_supp y
            intro h2; exact hy (by simp [h1, h2])
          · exact hbar_supp y h1
        set S := Δ.support.filter fun y => M.toCoxeterSystem.length y = k
        have hS_info : ∀ y ∈ S, IsDominant M y ∧ bruhatLE M y x ∧ M.toCoxeterSystem.length y = k := by
          intro y hy
          rw [Finset.mem_filter] at hy
          have hinfo := hΔ_supp y (Finsupp.mem_support_iff.mp hy.1)
          exact ⟨hinfo.1, hinfo.2, hy.2⟩
        have hS_antisym : ∀ y ∈ S, LaurentPolynomial.invert (Δ y) = -Δ y := by
          intro y hy
          obtain ⟨hy_dom, _, hy_len⟩ := hS_info y hy
          have h1 : (barMap M Δ) y = -Δ y := by
            rw [hΔ_bar, Finsupp.neg_apply]
          have h2 : (barMap M Δ) y = LaurentPolynomial.invert (Δ y) := by
            have hsum : (barMap M Δ) y = ∑ z ∈ Δ.support,
                LaurentPolynomial.invert (Δ z) * (barBasis M z) y := by
              simp only [barMap, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply,
                smul_eq_mul]
            rw [hsum, Finset.sum_eq_single y]
            · rw [barBasis_leading M hy_dom, mul_one]
            · intro z hz_mem hz_ne
              have hz_dom := (hΔ_supp z (Finsupp.mem_support_iff.mp hz_mem)).1
              have hbz0 : (barBasis M z) y = 0 := by
                by_contra hnz
                have hbr := (barBasis_support M hz_dom hnz).2
                have hlt := length_lt_of_bruhatLE_ne M hbr (Ne.symm hz_ne)
                have h0 := hd_van z (by omega)
                exact (Finsupp.mem_support_iff.mp hz_mem) h0
              rw [hbz0, mul_zero]
            · intro hnot
              exfalso; exact hnot (Finset.mem_filter.mp hy).1
          rw [← h2, h1]
        have hchoice : ∀ y : M.Group, y ∈ S →
            ∃ a : LPoly, PosPoly a ∧ Δ y = a - LaurentPolynomial.invert a ∧
              ∃ c : ModV M, IsCanonical M y c := by
          intro y hy
          obtain ⟨a, ha_pos, ha_eq⟩ := exists_posPoly_of_invert_eq_neg (hS_antisym y hy)
          obtain ⟨hy_dom, _, hy_len⟩ := hS_info y hy
          obtain ⟨c, hc⟩ := hcanon y hy_dom (by omega)
          exact ⟨a, ha_pos, ha_eq, c, hc⟩
        let aOf : M.Group → LPoly := fun y =>
          if hy : y ∈ S then (hchoice y hy).choose else 0
        let cOf : M.Group → ModV M := fun y =>
          if hy : y ∈ S then (hchoice y hy).choose_spec.2.2.choose else 0
        have ha_pos : ∀ y ∈ S, PosPoly (aOf y) := fun y hy => by
          simp only [aOf, dif_pos hy]; exact (hchoice y hy).choose_spec.1
        have ha_eq : ∀ y ∈ S, Δ y = aOf y - LaurentPolynomial.invert (aOf y) := fun y hy => by
          simp only [aOf, dif_pos hy]; exact (hchoice y hy).choose_spec.2.1
        have hc_canon : ∀ y ∈ S, IsCanonical M y (cOf y) := fun y hy => by
          simp only [cOf, dif_pos hy]; exact (hchoice y hy).choose_spec.2.2.choose_spec
        let d' : ModV M := d + ∑ y ∈ S, aOf y • cOf y
        refine ⟨d', ?_, ?_, ?_⟩
        · -- d' x = 1
          simp only [d', Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
            smul_eq_mul, hdx]
          have hsum0 : ∑ y ∈ S, aOf y * (cOf y) x = 0 := by
            apply Finset.sum_eq_zero
            intro y hy
            obtain ⟨hy_dom, _, hy_len⟩ := hS_info y hy
            have hc0 : (cOf y) x = 0 :=
              isCanonical_zero_of_length_gt M hy_dom (hc_canon y hy) (by omega)
            rw [hc0, mul_zero]
          rw [hsum0, add_zero]
        · -- coefficient condition for z ≠ x
          intro z hzx
          simp only [d', Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply,
            smul_eq_mul]
          by_cases hdom_br : IsDominant M z ∧ bruhatLE M z x
          · rw [if_pos hdom_br]
            have hdz : PosPoly (d z) := by
              have h := hd_coeff z hzx
              simpa [hdom_br] using h
            apply posPoly_add hdz
            apply posPoly_finset_sum
            intro y hy
            have hay := ha_pos y hy
            have hcy := hc_canon y hy
            by_cases hzy : z = y
            · subst hzy
              rw [hcy.1, mul_one]
              exact hay
            · have hcz := hcy.2.1 z hzy
              split_ifs at hcz
              · exact posPoly_mul hay hcz
              · rw [hcz, mul_zero]; exact posPoly_zero
          · rw [if_neg hdom_br]
            have hdz : d z = 0 := by
              have h := hd_coeff z hzx
              simpa [hdom_br] using h
            rw [hdz, zero_add]
            apply Finset.sum_eq_zero
            intro y hy
            obtain ⟨hy_dom, hy_br, _⟩ := hS_info y hy
            have hnot_zy : ¬(IsDominant M z ∧ bruhatLE M z y) := by
              rintro ⟨hz_dom, hz_br⟩
              exact hdom_br ⟨hz_dom, bruhatLE_trans M hz_br hy_br⟩
            have hc0 : (cOf y) z = 0 :=
              isCanonical_zero_of_not_dom_bruhat M hy_dom (hc_canon y hy) hnot_zy
            rw [hc0, mul_zero]
        · -- vanishing of (barMap d' - d') z for k ≤ length z
          intro z hz_len
          have hbar_d' : barMap M d' - d' = Δ - ∑ y ∈ S, (Δ y) • cOf y := by
            simp only [d', barMap_add, barMap_finset_sum]
            have hterm : ∀ y ∈ S, barMap M (aOf y • cOf y) - aOf y • cOf y = -(Δ y • cOf y) := by
              intro y hy
              rw [barMap_smul, ← (isBarInvariant_iff M _).mp (hc_canon y hy).2.2, ← sub_smul,
                ha_eq y hy, ← neg_smul]
              congr 1
              ring
            calc barMap M d + ∑ y ∈ S, barMap M (aOf y • cOf y) - (d + ∑ y ∈ S, aOf y • cOf y)
                = (barMap M d - d) + ∑ y ∈ S, (barMap M (aOf y • cOf y) - aOf y • cOf y) := by
                  rw [Finset.sum_sub_distrib]; abel
              _ = Δ + ∑ y ∈ S, -(Δ y • cOf y) := by
                  congr 1; exact Finset.sum_congr rfl hterm
              _ = Δ - ∑ y ∈ S, (Δ y) • cOf y := by
                  rw [Finset.sum_neg_distrib, sub_eq_add_neg]
          rw [hbar_d', Finsupp.sub_apply, Finsupp.finsetSum_apply]
          by_cases hgt : k + 1 ≤ M.toCoxeterSystem.length z
          · have hΔz : Δ z = 0 := hd_van z hgt
            have hsum0 : ∑ y ∈ S, ((Δ y) • cOf y) z = 0 := by
              apply Finset.sum_eq_zero
              intro y hy
              obtain ⟨hy_dom, _, hy_len⟩ := hS_info y hy
              rw [Finsupp.smul_apply, smul_eq_mul,
                isCanonical_zero_of_length_gt M hy_dom (hc_canon y hy) (by omega), mul_zero]
            rw [hΔz, hsum0, sub_zero]
          · have hzeq : M.toCoxeterSystem.length z = k := by omega
            by_cases hzS : z ∈ S
            · rw [Finset.sum_eq_single z]
              · rw [Finsupp.smul_apply, smul_eq_mul, (hc_canon z hzS).1, mul_one, sub_self]
              · intro y hy hyz
                obtain ⟨hy_dom, _, hy_len⟩ := hS_info y hy
                rw [Finsupp.smul_apply, smul_eq_mul,
                  isCanonical_zero_of_length_eq_ne M hy_dom (hc_canon y hy) (by omega) (Ne.symm hyz),
                  mul_zero]
              · intro hnot; exact absurd hzS hnot
            · have hΔz : Δ z = 0 := by
                by_contra hnz
                exact hzS (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hnz, hzeq⟩)
              have hsum0 : ∑ y ∈ S, ((Δ y) • cOf y) z = 0 := by
                apply Finset.sum_eq_zero
                intro y hy
                have hyz : z ≠ y := fun h => hzS (h ▸ hy)
                obtain ⟨hy_dom, _, hy_len⟩ := hS_info y hy
                rw [Finsupp.smul_apply, smul_eq_mul,
                  isCanonical_zero_of_length_eq_ne M hy_dom (hc_canon y hy) (by omega) hyz,
                  mul_zero]
              rw [hΔz, hsum0, sub_zero]
      have hdesc : ∀ m : ℕ, m ≤ n → ∃ d : ModV M, Good (n - m) d := by
        intro m hm
        induction m with
        | zero => exact ⟨basisV M x, by simpa using hbase⟩
        | succ m ihm =>
          obtain ⟨d, hd⟩ := ihm (by omega)
          have hnm : n - (m + 1) + 1 = n - m := by omega
          rw [← hnm] at hd
          exact hstep (n - (m + 1)) (by omega) d hd
      obtain ⟨d, hdx, hd_coeff, hd_van⟩ := hdesc n le_rfl
      refine ⟨d, hdx, hd_coeff, ?_⟩
      rw [isBarInvariant_iff]
      apply Finsupp.ext
      intro y
      have h0 := hd_van y (by omega)
      rw [Finsupp.sub_apply] at h0
      exact (sub_eq_zero.mp h0).symm
  exact aux (M.toCoxeterSystem.length x) x rfl hx

end CanonicalBasis

end OMA.P_mo_497012_R1_H2

theorem OMA.solution : OMA.R_mo_497012_R1.H2 := by
  intro d M _ x hx
  exact OMA.P_mo_497012_R1_H2.exists_isCanonical M x hx

