import OMAReductions.R_mo_485683_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_485683_R1_H3_R1_H1_R1_H3

open OMA.S_mo_485683
open OMA.R_mo_485683_R1_H3_R1_H1_R1
open scoped ENNReal InnerProductSpace

section AbstractGNS

variable {A : Type} [Ring A] [Algebra ℂ A] [Star A]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

private def ScalesNorm (L : Submodule ℂ A) (Φ : L →ₗ[ℂ] F)
    (α : A ≃⋆ₐ[ℂ] A) (s : ℝ) : Prop :=
  (∀ T : L, α T.1 ∈ L ∧ ∀ h : α T.1 ∈ L, ‖Φ ⟨α T.1, h⟩‖ ^ 2 = Real.exp s * ‖Φ T‖ ^ 2) ∧
  (∀ T : L, α.symm T.1 ∈ L ∧ ∀ h : α.symm T.1 ∈ L, ‖Φ ⟨α.symm T.1, h⟩‖ ^ 2 = Real.exp (-s) * ‖Φ T‖ ^ 2)

private lemma scalesNorm_one (L : Submodule ℂ A) (Φ : L →ₗ[ℂ] F) :
    ScalesNorm L Φ 1 0 := by
  constructor
  · intro T
    refine ⟨T.2, fun h => ?_⟩
    change ‖Φ ⟨T.1, h⟩‖ ^ 2 = Real.exp 0 * ‖Φ T‖ ^ 2
    simp
  · intro T
    refine ⟨T.2, fun h => ?_⟩
    change ‖Φ ⟨T.1, h⟩‖ ^ 2 = Real.exp (-0) * ‖Φ T‖ ^ 2
    simp

private lemma scalesNorm_inv {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s) :
    ScalesNorm L Φ α⁻¹ (-s) := by
  constructor
  · exact hα.2
  · intro T
    simpa only [StarAlgEquiv.aut_inv, StarAlgEquiv.symm_symm, neg_neg] using hα.1 T

private lemma scalesNorm_mul {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    {α β : A ≃⋆ₐ[ℂ] A} {s t : ℝ}
    (hα : ScalesNorm L Φ α s) (hβ : ScalesNorm L Φ β t) :
    ScalesNorm L Φ (α * β) (s + t) := by
  constructor
  · intro T
    have hβT := hβ.1 T
    have hαT := hα.1 ⟨β T.1, hβT.1⟩
    refine ⟨hαT.1, fun h => ?_⟩
    change ‖Φ ⟨α (β T.1), h⟩‖ ^ 2 = Real.exp (s + t) * ‖Φ T‖ ^ 2
    rw [hαT.2 h, hβT.2 hβT.1, ← mul_assoc, ← Real.exp_add]
  · intro T
    have hαT := hα.2 T
    have hβT := hβ.2 ⟨α.symm T.1, hαT.1⟩
    refine ⟨hβT.1, fun h => ?_⟩
    change ‖Φ ⟨β.symm (α.symm T.1), h⟩‖ ^ 2 = Real.exp (-(s + t)) * ‖Φ T‖ ^ 2
    rw [hβT.2 h, hαT.2 hαT.1, ← mul_assoc, ← Real.exp_add]
    have h0 : -t + -s = -(s + t) := by ring
    rw [h0]

private lemma scalesNorm_npow {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s) (m : ℕ) :
    ScalesNorm L Φ (α ^ m) ((m : ℝ) * s) := by
  induction m with
  | zero =>
    simpa only [pow_zero, Nat.cast_zero, zero_mul] using scalesNorm_one L Φ
  | succ m ih =>
    have h := scalesNorm_mul hα ih
    have heq : s + (m : ℝ) * s = ((m + 1 : ℕ) : ℝ) * s := by push_cast; ring
    rw [pow_succ', ← heq]
    exact h

private lemma scalesNorm_zpow {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s) (k : ℤ) :
    ScalesNorm L Φ (α ^ k) ((k : ℝ) * s) := by
  cases k with
  | ofNat m =>
    change ScalesNorm L Φ (α ^ (m : ℤ)) (((m : ℤ) : ℝ) * s)
    rw [zpow_natCast, Int.cast_natCast]
    exact scalesNorm_npow hα m
  | negSucc m =>
    have h := scalesNorm_inv (scalesNorm_npow hα (m + 1))
    have heq : -(((m + 1 : ℕ) : ℝ) * s) = ((Int.negSucc m : ℤ) : ℝ) * s := by
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [zpow_negSucc, ← heq]
    exact h

private noncomputable def scaledEquiv {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s) :
    L ≃ₗ[ℂ] L where
  toFun T := (Real.exp (-s / 2) : ℂ) • ⟨α T.1, (hα.1 T).1⟩
  invFun T := (Real.exp (s / 2) : ℂ) • ⟨α.symm T.1, (hα.2 T).1⟩
  map_add' x y := by
    apply Subtype.ext
    change (Real.exp (-s / 2) : ℂ) • α (x.1 + y.1) =
      (Real.exp (-s / 2) : ℂ) • α x.1 + (Real.exp (-s / 2) : ℂ) • α y.1
    rw [map_add, smul_add]
  map_smul' c x := by
    apply Subtype.ext
    change (Real.exp (-s / 2) : ℂ) • α (c • x.1) = c • ((Real.exp (-s / 2) : ℂ) • α x.1)
    rw [map_smul, smul_comm]
  left_inv T := by
    apply Subtype.ext
    change (Real.exp (s / 2) : ℂ) • α.symm ((Real.exp (-s / 2) : ℂ) • α T.1) = T.1
    rw [map_smul, α.symm_apply_apply, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : s / 2 + -s / 2 = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]
  right_inv T := by
    apply Subtype.ext
    change (Real.exp (-s / 2) : ℂ) • α ((Real.exp (s / 2) : ℂ) • α.symm T.1) = T.1
    rw [map_smul, α.apply_symm_apply, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : -s / 2 + s / 2 = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]

private noncomputable def unitaryOfNorm [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s) :
    F ≃ₗᵢ[ℂ] F :=
  (scaledEquiv hα).extendOfIsometry Φ Φ hDense hDense (fun T => by
    have hnormSq := (hα.1 T).2 (hα.1 T).1
    have hLHS : ‖Φ (scaledEquiv hα T)‖ ^ 2 = ‖Φ T‖ ^ 2 := by
      change ‖Φ ((Real.exp (-s / 2) : ℂ) • ⟨α T.1, _⟩)‖ ^ 2 = _
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _),
        mul_pow, hnormSq, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      have h0 : (2 : ℕ) * (-s / 2) + s = 0 := by push_cast; ring
      rw [h0, Real.exp_zero, one_mul]
    nlinarith [norm_nonneg (Φ (scaledEquiv hα T)), norm_nonneg (Φ T)])

private lemma unitaryOfNorm_apply [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s)
    (T : L) (hmem : α T.1 ∈ L) :
    unitaryOfNorm hDense hα (Φ T) = (Real.exp (-s / 2) : ℂ) • Φ ⟨α T.1, hmem⟩ := by
  unfold unitaryOfNorm
  rw [LinearEquiv.extendOfIsometry_eq]
  change Φ ((Real.exp (-s / 2) : ℂ) • ⟨α T.1, _⟩) = _
  rw [map_smul]

private lemma unitaryOfNorm_symm_apply [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s)
    (T : L) (hmem : α.symm T.1 ∈ L) :
    (unitaryOfNorm hDense hα).symm (Φ T) = (Real.exp (s / 2) : ℂ) • Φ ⟨α.symm T.1, hmem⟩ := by
  unfold unitaryOfNorm
  rw [LinearEquiv.extendOfIsometry_symm_eq]
  change Φ ((Real.exp (s / 2) : ℂ) • ⟨α.symm T.1, _⟩) = _
  rw [map_smul]

omit [Star A] in
private lemma lie_eq_on_dense {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) (u v : F ≃ₗᵢ[ℂ] F)
    (h : ∀ T : L, u (Φ T) = v (Φ T)) : u = v := by
  apply LinearIsometryEquiv.ext; intro x
  exact congr_fun (hDense.equalizer u.continuous v.continuous (funext h)) x

omit [Star A] in
private lemma clm_eq_on_dense {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) (S T : F →L[ℂ] F)
    (h : ∀ x : L, S (Φ x) = T (Φ x)) : S = T := by
  apply ContinuousLinearMap.ext; intro x
  exact congr_fun (hDense.equalizer S.continuous T.continuous (funext h)) x

private lemma unitaryOfNorm_congr [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) {α β : A ≃⋆ₐ[ℂ] A} {s t : ℝ}
    (hα : ScalesNorm L Φ α s) (hβ : ScalesNorm L Φ β t)
    (hαβ : α = β) (hst : s = t) :
    unitaryOfNorm hDense hα = unitaryOfNorm hDense hβ := by
  subst hαβ
  subst hst
  rfl

private lemma unitaryOfNorm_one [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) (h1 : ScalesNorm L Φ 1 0) :
    unitaryOfNorm hDense h1 = 1 := by
  refine lie_eq_on_dense hDense _ _ fun T => ?_
  rw [unitaryOfNorm_apply hDense h1 T T.2]
  simp

private lemma unitaryOfNorm_mul [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) {α β : A ≃⋆ₐ[ℂ] A} {s t : ℝ}
    (hα : ScalesNorm L Φ α s) (hβ : ScalesNorm L Φ β t)
    (hαβ : ScalesNorm L Φ (α * β) (s + t)) :
    unitaryOfNorm hDense hα * unitaryOfNorm hDense hβ = unitaryOfNorm hDense hαβ := by
  refine lie_eq_on_dense hDense _ _ fun T => ?_
  have hβmem : β T.1 ∈ L := (hβ.1 T).1
  have hαmem : α (β T.1) ∈ L := (hα.1 ⟨β T.1, hβmem⟩).1
  change unitaryOfNorm hDense hα (unitaryOfNorm hDense hβ (Φ T)) = _
  rw [unitaryOfNorm_apply hDense hβ T hβmem, map_smul,
    unitaryOfNorm_apply hDense hα ⟨β T.1, hβmem⟩ hαmem,
    unitaryOfNorm_apply hDense hαβ T hαmem,
    smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  have h0 : -t / 2 + -s / 2 = -(s + t) / 2 := by ring
  rw [h0]
  rfl

private lemma unitaryOfNorm_npow [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s) (m : ℕ) :
    (unitaryOfNorm hDense hα) ^ m = unitaryOfNorm hDense (scalesNorm_npow hα m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact ((unitaryOfNorm_congr hDense (scalesNorm_npow hα 0) (scalesNorm_one L Φ)
      (pow_zero α) (by simp)).trans (unitaryOfNorm_one hDense (scalesNorm_one L Φ))).symm
  | succ m ih =>
    rw [pow_succ', ih]
    have hmul := unitaryOfNorm_mul hDense hα (scalesNorm_npow hα m)
      (scalesNorm_mul hα (scalesNorm_npow hα m))
    rw [hmul]
    exact unitaryOfNorm_congr hDense _ _ (pow_succ' α m).symm (by push_cast; ring)

private lemma unitaryOfNorm_zpow [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s) (k : ℤ) :
    (unitaryOfNorm hDense hα) ^ k = unitaryOfNorm hDense (scalesNorm_zpow hα k) := by
  cases k with
  | ofNat m =>
    change (unitaryOfNorm hDense hα) ^ (m : ℤ) = _
    rw [zpow_natCast, unitaryOfNorm_npow hDense hα m]
    exact unitaryOfNorm_congr hDense _ _ (zpow_natCast α m).symm (by simp)
  | negSucc m =>
    have hInv : (unitaryOfNorm hDense hα) ^ Int.negSucc m *
        (unitaryOfNorm hDense hα) ^ (m + 1) = 1 := by
      rw [zpow_negSucc, inv_mul_cancel]
    have hRHS : unitaryOfNorm hDense (scalesNorm_zpow hα (Int.negSucc m)) *
        (unitaryOfNorm hDense hα) ^ (m + 1) = 1 := by
      rw [unitaryOfNorm_npow hDense hα (m + 1)]
      have hmul := unitaryOfNorm_mul hDense
        (scalesNorm_zpow hα (Int.negSucc m)) (scalesNorm_npow hα (m + 1))
        (scalesNorm_mul (scalesNorm_zpow hα (Int.negSucc m)) (scalesNorm_npow hα (m + 1)))
      rw [hmul]
      exact (unitaryOfNorm_congr hDense _ (scalesNorm_one L Φ)
        (by rw [zpow_negSucc, inv_mul_cancel])
        (by simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]; ring)).trans
        (unitaryOfNorm_one hDense (scalesNorm_one L Φ))
    exact mul_right_cancel (hInv.trans hRHS.symm)

private lemma unitaryOfNorm_conj [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) (ρ : A → F →L[ℂ] F)
    (hMul : ∀ (a : A) (S : L), a * S.1 ∈ L)
    (hρ : ∀ (a : A) (S : L), ρ a (Φ S) = Φ ⟨a * S.1, hMul a S⟩)
    {α : A ≃⋆ₐ[ℂ] A} {s : ℝ} (hα : ScalesNorm L Φ α s) (T : A) :
    (unitaryOfNorm hDense hα).conjStarAlgEquiv (ρ T) = ρ (α T) := by
  refine clm_eq_on_dense hDense _ _ fun S => ?_
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have hSinv : α.symm S.1 ∈ L := (hα.2 S).1
  rw [unitaryOfNorm_symm_apply hDense hα S hSinv, map_smul, map_smul,
    hρ T ⟨α.symm S.1, hSinv⟩]
  have hTS : α (T * α.symm S.1) = α T * S.1 := by
    rw [map_mul, α.apply_symm_apply]
  have hmemTS : α (T * α.symm S.1) ∈ L := by
    rw [hTS]
    exact hMul (α T) S
  rw [unitaryOfNorm_apply hDense hα ⟨T * α.symm S.1, hMul T ⟨α.symm S.1, hSinv⟩⟩ hmemTS,
    smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
  have h0 : s / 2 + -s / 2 = 0 := by ring
  rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul, hρ (α T) S]
  congr 1
  exact Subtype.ext hTS

private theorem build_unitaries [CompleteSpace F] {L : Submodule ℂ A} {Φ : L →ₗ[ℂ] F}
    (hDense : DenseRange Φ) (ρ : A → F →L[ℂ] F)
    (hMul : ∀ (a : A) (S : L), a * S.1 ∈ L)
    (hρ : ∀ (a : A) (S : L), ρ a (Φ S) = Φ ⟨a * S.1, hMul a S⟩)
    (D : ℕ → A ≃⋆ₐ[ℂ] A)
    (hD : ∀ n, D (n + 1) ^ (n + 1) = D n)
    (hSN : ∀ n, ScalesNorm L Φ (D n) (((1 : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ))
    (hNear : ∀ (T : L) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (k : ℤ),
      let q : ℝ := (((k : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ)
      |q| < δ → ∀ (hmem : (D n ^ k) T.1 ∈ L),
        ‖(Real.exp (-q / 2) : ℂ) • Φ ⟨(D n ^ k) T.1, hmem⟩ - Φ T‖ < ε) :
    ∃ U : ℕ → F ≃ₗᵢ[ℂ] F,
      (∀ n, U (n + 1) ^ (n + 1) = U n) ∧
      (∀ n k (T : A),
        (U n ^ (k : ℤ)).conjStarAlgEquiv (ρ T) = ρ ((D n ^ k) T)) ∧
      ∀ (v : F) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (n : ℕ) (k : ℤ), |(((k : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ)| < δ →
          dist ((U n ^ k) v) v < ε := by
  let U (n : ℕ) : F ≃ₗᵢ[ℂ] F := unitaryOfNorm hDense (hSN n)
  have hSNnk (n : ℕ) (k : ℤ) :
      ScalesNorm L Φ (D n ^ k) (((k : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ) := by
    have h := scalesNorm_zpow (hSN n) k
    simpa only [grid_mul] using h
  have hUzpow (n : ℕ) (k : ℤ) : U n ^ k = unitaryOfNorm hDense (hSNnk n k) := by
    dsimp only [U]
    rw [unitaryOfNorm_zpow hDense (hSN n) k]
    exact unitaryOfNorm_congr hDense _ _ rfl (grid_mul n k)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro n
    have hpow : U (n + 1) ^ (n + 1) = U (n + 1) ^ ((n + 1 : ℕ) : ℤ) :=
      (zpow_natCast (U (n + 1)) (n + 1)).symm
    rw [hpow, hUzpow (n + 1) ((n + 1 : ℕ) : ℤ)]
    have hstep : ((((n + 1 : ℕ) : ℤ) : ℚ) / ((n + 1).factorial : ℚ) : ℚ) =
        (1 : ℚ) / (n.factorial : ℚ) := by
      simpa only [one_mul, Int.cast_one] using grid_succ n 1
    exact unitaryOfNorm_congr hDense _ _
      (by rw [zpow_natCast, hD n]) (congr_arg (fun q : ℚ => (q : ℝ)) hstep)
  · intro n k T
    rw [hUzpow n k]
    exact unitaryOfNorm_conj hDense ρ hMul hρ (hSNnk n k) T
  · intro v ε hε
    have hε3 : 0 < ε / 3 := by linarith
    obtain ⟨T, hTv⟩ := hDense.exists_dist_lt v hε3
    obtain ⟨δ, hδ, hnear⟩ := hNear T (ε / 3) hε3
    refine ⟨δ, hδ, fun n k hq => ?_⟩
    have hmem : (D n ^ k) T.1 ∈ L := ((hSNnk n k).1 T).1
    have hDistT : dist ((U n ^ k) (Φ T)) (Φ T) < ε / 3 := by
      rw [dist_eq_norm, hUzpow n k, unitaryOfNorm_apply hDense (hSNnk n k) T hmem]
      exact hnear n k hq hmem
    have hDistV : dist ((U n ^ k) v) ((U n ^ k) (Φ T)) = dist v (Φ T) :=
      (U n ^ k).dist_map v (Φ T)
    calc
      dist ((U n ^ k) v) v
          ≤ dist ((U n ^ k) v) ((U n ^ k) (Φ T)) + dist ((U n ^ k) (Φ T)) v :=
        dist_triangle _ _ _
      _ ≤ dist ((U n ^ k) v) ((U n ^ k) (Φ T)) +
          (dist ((U n ^ k) (Φ T)) (Φ T) + dist (Φ T) v) := by
        linarith [dist_triangle ((U n ^ k) (Φ T)) (Φ T) v]
      _ = dist v (Φ T) + dist ((U n ^ k) (Φ T)) (Φ T) + dist v (Φ T) := by
        rw [hDistV, dist_comm (Φ T) v]; ring
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

end AbstractGNS

private lemma starAlgEquiv_map_star_mul {A : Type*} [Mul A] [Add A] [Star A] [SMul ℂ A]
    (α : A ≃⋆ₐ[ℂ] A) (x : A) : α (star x * x) = star (α x) * α x := by
  rw [map_mul, map_star]

private lemma isPositive_star_mul_self {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (T : X →L[ℂ] X) :
    (star T * T).IsPositive :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).mp (star_mul_self_nonneg T)

private lemma coe_star_mul_self {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X]
    (N : VonNeumannAlgebra X) (T : N.toStarSubalgebra) :
    ((star T * T : N.toStarSubalgebra) : X →L[ℂ] X) = star (T : X →L[ℂ] X) * (T : X →L[ℂ] X) := rfl

private lemma sub_smul_val {A : Type*} [Ring A] [Algebra ℂ A] (L : Submodule ℂ A)
    (c : ℂ) (x y : L) : ((c • x - y : L) : A) = c • (x : A) - (y : A) := rfl

private lemma starSubalgebra_sub_smul_val {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] (N : VonNeumannAlgebra X)
    (c : ℂ) (x y : N.toStarSubalgebra) :
    ((c • x - y : N.toStarSubalgebra) : X →L[ℂ] X) = c • (x : X →L[ℂ] X) - (y : X →L[ℂ] X) := rfl

private lemma linearMap_map_sub_smul {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (c : ℂ) (x y : V) :
    f (c • x - y) = c • f x - f y := by
  rw [map_sub, map_smul]

noncomputable abbrev E (G : Type) := lp (fun _ : ℕ => H G ℕ) 2

private lemma memℓp_two_iff {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] {f : ∀ i, F i} :
    Memℓp f 2 ↔ Summable (fun i => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma norm_sq_eq_tsum {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (f : lp F 2) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private noncomputable def singleLI (G : Type) (n : ℕ) : H G ℕ →ₗᵢ[ℂ] E G where
  toFun ξ := lp.single (E := fun _ : ℕ => H G ℕ) 2 n ξ
  map_add' x y := by
    classical
    apply lp.ext; funext k
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  map_smul' c x := by
    classical
    apply lp.ext; funext k
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  norm_map' ξ :=
    lp.norm_single (E := fun _ : ℕ => H G ℕ) (p := 2) (by norm_num) n ξ

private lemma singleLI_apply (G : Type) (n : ℕ) (ξ : H G ℕ) (k : ℕ) :
    singleLI G n ξ k = if k = n then ξ else 0 := by
  classical
  change lp.single (E := fun _ : ℕ => H G ℕ) 2 n ξ k = _
  rw [lp.single_apply, Pi.single_apply]

private noncomputable def evalCLM (G : Type) (n : ℕ) : E G →L[ℂ] H G ℕ :=
  LinearMap.mkContinuous
    { toFun := fun x => x n
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
    1
    (fun x => by
      change ‖x n‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using lp.norm_apply_le_norm (p := 2) (by norm_num) x n)

private noncomputable def shiftOp (G : Type) (i j : ℕ) : E G →L[ℂ] E G :=
  (singleLI G i).toContinuousLinearMap.comp (evalCLM G j)

private lemma shiftOp_apply (G : Type) (i j : ℕ) (x : E G) (k : ℕ) :
    shiftOp G i j x k = if k = i then x j else 0 := by
  change singleLI G i (x j) k = _
  exact singleLI_apply G i (x j) k

private lemma memℓp_diag {G : Type} (T : Op G ℕ) (x : E G) :
    Memℓp (fun n => T (x n)) 2 := by
  rw [memℓp_two_iff]
  have hx : Summable (fun n => ‖x n‖ ^ 2) := memℓp_two_iff.mp (lp.memℓp x)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) (hx.mul_left (‖T‖ ^ 2))
  calc
    ‖T (x n)‖ ^ 2 ≤ (‖T‖ * ‖x n‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (x n)) 2
    _ = ‖T‖ ^ 2 * ‖x n‖ ^ 2 := by ring

private noncomputable def diagCLM {G : Type} (T : Op G ℕ) : E G →L[ℂ] E G :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => T (x n), memℓp_diag T x⟩
      map_add' := fun x y => by
        apply lp.ext; funext n
        simp only [lp.coeFn_add, Pi.add_apply, map_add]
      map_smul' := fun c x => by
        apply lp.ext; funext n
        simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply] }
    ‖T‖
    (fun x => by
      change ‖(⟨fun n => T (x n), memℓp_diag T x⟩ : E G)‖ ≤ ‖T‖ * ‖x‖
      have hsq : ‖(⟨fun n => T (x n), memℓp_diag T x⟩ : E G)‖ ^ 2 ≤ (‖T‖ * ‖x‖) ^ 2 := by
        rw [norm_sq_eq_tsum, mul_pow, norm_sq_eq_tsum, ← tsum_mul_left]
        have hx : Summable (fun n => ‖x n‖ ^ 2) := memℓp_two_iff.mp (lp.memℓp x)
        have hTx : Summable (fun n => ‖T (x n)‖ ^ 2) := memℓp_two_iff.mp (memℓp_diag T x)
        refine hTx.tsum_le_tsum (fun n => ?_) (hx.mul_left (‖T‖ ^ 2))
        calc
          ‖T (x n)‖ ^ 2 ≤ (‖T‖ * ‖x n‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (x n)) 2
          _ = ‖T‖ ^ 2 * ‖x n‖ ^ 2 := by ring
      have hnonneg : 0 ≤ ‖T‖ * ‖x‖ := mul_nonneg (norm_nonneg T) (norm_nonneg x)
      nlinarith [norm_nonneg (⟨fun n => T (x n), memℓp_diag T x⟩ : E G)])

private lemma diagCLM_apply {G : Type} (T : Op G ℕ) (x : E G) (n : ℕ) :
    diagCLM T x n = T (x n) := rfl

private noncomputable def diagOp (G : Type) : Op G ℕ →⋆ₐ[ℂ] (E G →L[ℂ] E G) where
  toFun := diagCLM
  map_one' := by apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n; rfl
  map_mul' S T := by apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n; rfl
  map_zero' := by apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n; simp [diagCLM_apply]
  map_add' S T := by apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n; simp [diagCLM_apply]
  commutes' c := by
    apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
    simp [diagCLM_apply, Algebra.algebraMap_eq_smul_one]
  map_star' T := by
    apply ContinuousLinearMap.ext; intro x
    refine ext_inner_right ℂ fun y => ?_
    rw [ContinuousLinearMap.star_eq_adjoint (diagCLM T), ContinuousLinearMap.adjoint_inner_left,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1
    ext n
    rw [diagCLM_apply, diagCLM_apply, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]

private lemma diagOp_injective (G : Type) : Function.Injective (diagOp G) := by
  intro S T hST
  apply ContinuousLinearMap.ext; intro ξ
  have h := congr_arg (fun A : E G →L[ℂ] E G => A (singleLI G 0 ξ) 0) hST
  simpa only [diagOp, StarAlgHom.coe_mk, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, diagCLM_apply, singleLI_apply, ↓reduceIte] using h

private lemma shiftOp_comm_diagOp {G : Type} (i j : ℕ) (T : Op G ℕ) :
    diagOp G T * shiftOp G i j = shiftOp G i j * diagOp G T := by
  apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext k
  change T (shiftOp G i j x k) = shiftOp G i j (diagCLM T x) k
  rw [shiftOp_apply, shiftOp_apply, diagCLM_apply]
  split_ifs <;> simp

private noncomputable def diagVNA {G : Type} (N : VonNeumannAlgebra (H G ℕ)) :
    VonNeumannAlgebra (E G) where
  toStarSubalgebra := N.toStarSubalgebra.map (diagOp G)
  centralizer_centralizer' := by
    apply Set.Subset.antisymm
    · intro S hS
      have hShift : ∀ n : ℕ, shiftOp G 0 n ∈
          Set.centralizer ((N.toStarSubalgebra.map (diagOp G) : StarSubalgebra ℂ (E G →L[ℂ] E G)) :
            Set (E G →L[ℂ] E G)) := by
        intro n A hA
        rcases hA with ⟨T, _, rfl⟩
        exact shiftOp_comm_diagOp 0 n T
      let T : Op G ℕ := (evalCLM G 0).comp (S.comp (singleLI G 0).toContinuousLinearMap)
      have hSeq : S = diagOp G T := by
        apply ContinuousLinearMap.ext; intro x; apply lp.ext; funext n
        have hComm := hS (shiftOp G 0 n) (hShift n)
        have h0 := congr_arg (fun A : E G →L[ℂ] E G => A x 0) hComm
        have hL : (shiftOp G 0 n * S) x 0 = S x n := by
          change shiftOp G 0 n (S x) 0 = S x n
          rw [shiftOp_apply]
          simp
        have hR : (S * shiftOp G 0 n) x 0 = T (x n) := by
          have hsh : shiftOp G 0 n x = singleLI G 0 (x n) := by
            apply lp.ext; funext k
            rw [shiftOp_apply, singleLI_apply]
          change S (shiftOp G 0 n x) 0 = S (singleLI G 0 (x n)) 0
          rw [hsh]
        rw [hL, hR] at h0
        exact h0
      have hTmem : T ∈ (N : Set (Op G ℕ)) := by
        rw [← N.centralizer_centralizer]
        intro A hA
        have hAdiag : diagOp G A ∈
            Set.centralizer ((N.toStarSubalgebra.map (diagOp G) : StarSubalgebra ℂ (E G →L[ℂ] E G)) :
              Set (E G →L[ℂ] E G)) := by
          intro B hB
          rcases hB with ⟨C, hC, rfl⟩
          change diagOp G C * diagOp G A = diagOp G A * diagOp G C
          rw [← map_mul, ← map_mul, hA C hC]
        have hComm := hS (diagOp G A) hAdiag
        rw [hSeq, ← map_mul, ← map_mul] at hComm
        exact diagOp_injective G hComm
      exact ⟨T, hTmem, hSeq.symm⟩
    · intro x hx y hy
      exact (hy x hx).symm

private noncomputable def diagEquiv {G : Type} (N : VonNeumannAlgebra (H G ℕ)) :
    N.toStarSubalgebra ≃⋆ₐ[ℂ] (diagVNA N).toStarSubalgebra :=
  StarAlgEquiv.ofBijective
    ({ toFun := fun T => ⟨diagOp G T.1, ⟨T.1, T.2, rfl⟩⟩
       map_one' := Subtype.ext (map_one (diagOp G))
       map_mul' := fun x y => Subtype.ext (map_mul (diagOp G) x.1 y.1)
       map_zero' := Subtype.ext (map_zero (diagOp G))
       map_add' := fun x y => Subtype.ext (map_add (diagOp G) x.1 y.1)
       commutes' := fun c => Subtype.ext ((diagOp G).commutes c)
       map_star' := fun x => Subtype.ext (map_star (diagOp G) x.1) } :
      N.toStarSubalgebra →⋆ₐ[ℂ] (diagVNA N).toStarSubalgebra)
    ⟨fun x y h => Subtype.ext (diagOp_injective G (congr_arg Subtype.val h)),
      fun y => by
        rcases y with ⟨S, T, hT, rfl⟩
        exact ⟨⟨T, hT⟩, rfl⟩⟩

private lemma diagEquiv_coe {G : Type} (N : VonNeumannAlgebra (H G ℕ)) (T : N.toStarSubalgebra) :
    (diagEquiv N T : E G →L[ℂ] E G) = diagOp G (T : Op G ℕ) := rfl

private lemma singleLI_zero_equivariant {G : Type} (N : VonNeumannAlgebra (H G ℕ))
    (T : N.toStarSubalgebra) (ξ : H G ℕ) :
    singleLI G 0 ((T : Op G ℕ) ξ) = (diagEquiv N T : E G →L[ℂ] E G) (singleLI G 0 ξ) := by
  apply lp.ext; funext k
  rw [diagEquiv_coe]
  change singleLI G 0 ((T : Op G ℕ) ξ) k = (T : Op G ℕ) (singleLI G 0 ξ k)
  rw [singleLI_apply, singleLI_apply]
  split_ifs <;> simp

private lemma memℓp_perm {G : Type} (e : G × ℕ ≃ G × ℕ) (x : H G ℕ) :
    Memℓp (fun p => x (e.symm p)) 2 := by
  rw [memℓp_two_iff]
  exact (Equiv.summable_iff e.symm).mpr (memℓp_two_iff.mp (lp.memℓp x))

private noncomputable def permOp (G : Type) (e : G × ℕ ≃ G × ℕ) : Op G ℕ :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun p => x (e.symm p), memℓp_perm e x⟩
      map_add' := fun x y => by apply lp.ext; funext p; rfl
      map_smul' := fun c x => by apply lp.ext; funext p; rfl }
    1
    (fun x => by
      change ‖(⟨fun p => x (e.symm p), memℓp_perm e x⟩ : H G ℕ)‖ ≤ 1 * ‖x‖
      have hsq : ‖(⟨fun p => x (e.symm p), memℓp_perm e x⟩ : H G ℕ)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
        exact Equiv.tsum_eq e.symm (fun p => ‖x p‖ ^ 2)
      nlinarith [norm_nonneg (⟨fun p => x (e.symm p), memℓp_perm e x⟩ : H G ℕ), norm_nonneg x])

private lemma basisVector_eq_single {G : Type} [DecidableEq (G × ℕ)] (v : G × ℕ) :
    basisVector v = lp.single (E := fun _ : G × ℕ => ℂ) 2 v (1 : ℂ) := by
  unfold basisVector
  congr 1
  exact Subsingleton.elim _ _

private lemma permOp_basisVector (G : Type) (e : G × ℕ ≃ G × ℕ) (v : G × ℕ) :
    permOp G e (basisVector v) = basisVector (e v) := by
  classical
  apply lp.ext; funext p
  change basisVector v (e.symm p) = basisVector (e v) p
  rw [basisVector_eq_single, basisVector_eq_single,
    lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : p = e v
  · simp [h]
  · have h' : e.symm p ≠ v := fun heq => h (e.symm_apply_eq.mp heq)
    simp [h, h']

private lemma memℓp_projCoord {G : Type} (i : ℕ) (x : H G ℕ) :
    Memℓp (fun p : G × ℕ => if p.2 = i then x p else 0) 2 := by
  rw [memℓp_two_iff]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) (memℓp_two_iff.mp (lp.memℓp x))
  split_ifs
  · exact le_rfl
  · simp

private noncomputable def projCoord (G : Type) (i : ℕ) : Op G ℕ :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun p => if p.2 = i then x p else 0, memℓp_projCoord i x⟩
      map_add' := fun x y => by
        apply lp.ext; funext p
        change (if p.2 = i then x p + y p else 0) =
          (if p.2 = i then x p else 0) + (if p.2 = i then y p else 0)
        split_ifs <;> simp
      map_smul' := fun c x => by
        apply lp.ext; funext p
        change (if p.2 = i then c • x p else 0) = c • (if p.2 = i then x p else 0)
        split_ifs <;> simp }
    1
    (fun x => by
      change ‖(⟨fun p => if p.2 = i then x p else 0, memℓp_projCoord i x⟩ : H G ℕ)‖ ≤ 1 * ‖x‖
      have hsq : ‖(⟨fun p => if p.2 = i then x p else 0, memℓp_projCoord i x⟩ : H G ℕ)‖ ^ 2 ≤
          ‖x‖ ^ 2 := by
        rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
        refine (memℓp_two_iff.mp (memℓp_projCoord i x)).tsum_le_tsum (fun p => ?_)
          (memℓp_two_iff.mp (lp.memℓp x))
        dsimp only
        split_ifs
        · exact le_rfl
        · simp
      nlinarith [norm_nonneg (⟨fun p => if p.2 = i then x p else 0, memℓp_projCoord i x⟩ : H G ℕ),
        norm_nonneg x])

private lemma projCoord_basisVector (G : Type) (i : ℕ) (g : G) (k : ℕ) :
    projCoord G i (basisVector (g, k)) = if k = i then basisVector (g, k) else 0 := by
  apply lp.ext; funext ⟨h, l⟩
  change (if l = i then basisVector (g, k) (h, l) else 0) =
    (if k = i then basisVector (g, k) else 0) (h, l)
  unfold basisVector
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte, lp.single_apply, Pi.single_apply]
    by_cases hli : l = k
    · simp [hli]
    · have hne : (h, l) ≠ (g, k) := fun heq => hli (congr_arg Prod.snd heq)
      simp [hli, hne]
  · simp only [hki, ↓reduceIte, lp.coeFn_zero, Pi.zero_apply, lp.single_apply, Pi.single_apply]
    by_cases hli : l = i
    · subst hli
      simp only [↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      exact hki (congr_arg Prod.snd heq).symm
    · simp [hli]

private noncomputable def leftTrans (G : Type) [Group G] (g : G) : Op G ℕ :=
  permOp G ((Equiv.mulLeft g).prodCongr (Equiv.refl ℕ))

private lemma leftTrans_basisVector (G : Type) [Group G] (g h : G) (k : ℕ) :
    leftTrans G g (basisVector (h, k)) = basisVector (g * h, k) :=
  permOp_basisVector G ((Equiv.mulLeft g).prodCongr (Equiv.refl ℕ)) (h, k)

private lemma leftTrans_mem_translations (G : Type) [Group G] (g : G) :
    leftTrans G g ∈ translations G ℕ :=
  ⟨g, fun h k => leftTrans_basisVector G g h k⟩

private noncomputable def matUnit (G : Type) (i j : ℕ) : Op G ℕ :=
  (projCoord G i).comp (permOp G ((Equiv.refl G).prodCongr (Equiv.swap i j)))

private lemma matUnit_basisVector (G : Type) (i j : ℕ) (g : G) (k : ℕ) :
    matUnit G i j (basisVector (g, k)) = if k = j then basisVector (g, i) else 0 := by
  change projCoord G i (permOp G ((Equiv.refl G).prodCongr (Equiv.swap i j)) (basisVector (g, k))) = _
  rw [permOp_basisVector]
  change projCoord G i (basisVector (g, Equiv.swap i j k)) = _
  rw [projCoord_basisVector]
  by_cases hkj : k = j
  · subst hkj
    simp [Equiv.swap_apply_right]
  · have hne : Equiv.swap i j k ≠ i := by
      intro h
      apply hkj
      have := congr_arg (Equiv.swap i j) h
      simpa [Equiv.swap_apply_left] using this
    simp [hkj, hne]

private lemma matUnit_mem_matrixUnits (G : Type) (i j : ℕ) :
    matUnit G i j ∈ matrixUnits G :=
  ⟨i, j, fun g k => matUnit_basisVector G i j g k⟩

private lemma inner_basisVector_left {G : Type} (v : G × ℕ) (x : H G ℕ) :
    ⟪basisVector v, x⟫_ℂ = x v := by
  classical
  rw [basisVector_eq_single, lp.inner_single_left]
  simp only [RCLike.inner_apply, map_one, mul_one]

private lemma stabilizedTrace_star_mul_self {G : Type} [Group G] (T : Op G ℕ) :
    stabilizedTrace (star T * T) =
      ∑' n : ℕ, ENNReal.ofReal (‖T (basisVector ((1 : G), n))‖ ^ 2) := by
  unfold stabilizedTrace
  congr 1
  ext n
  have h : (⟪basisVector ((1 : G), n), (star T * T) (basisVector ((1 : G), n))⟫_ℂ).re =
      ‖T (basisVector ((1 : G), n))‖ ^ 2 := by
    have h1 := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right T (basisVector ((1 : G), n))
    rw [← ContinuousLinearMap.star_eq_adjoint] at h1
    exact h1.symm
  rw [h]

private lemma memℓp_row_iff {G : Type} [Group G] (T : Op G ℕ) :
    Memℓp (fun n : ℕ => T (basisVector ((1 : G), n))) 2 ↔
      stabilizedTrace (star T * T) ≠ ⊤ := by
  rw [memℓp_two_iff, stabilizedTrace_star_mul_self]
  let g : ℕ → NNReal := fun n => ⟨‖T (basisVector ((1 : G), n))‖ ^ 2, sq_nonneg _⟩
  have hEq : (fun n => ENNReal.ofReal (‖T (basisVector ((1 : G), n))‖ ^ 2)) =
      fun n => (g n : ℝ≥0∞) := by
    ext n
    exact ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)
  rw [hEq, ENNReal.tsum_coe_ne_top_iff_summable_coe]
  exact Iff.rfl

private noncomputable def L2N {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ)) :
    Submodule ℂ N.toStarSubalgebra where
  carrier := {T | Memℓp (fun n : ℕ => (T : Op G ℕ) (basisVector ((1 : G), n))) 2}
  zero_mem' := by
    change Memℓp (fun _ : ℕ => (0 : H G ℕ)) 2
    rw [memℓp_two_iff]
    simp
  add_mem' {x y} hx hy := by
    change Memℓp (fun n : ℕ => (x : Op G ℕ) (basisVector ((1 : G), n)) +
      (y : Op G ℕ) (basisVector ((1 : G), n))) 2
    exact hx.add hy
  smul_mem' c {x} hx := by
    change Memℓp (fun n : ℕ => c • (x : Op G ℕ) (basisVector ((1 : G), n))) 2
    exact hx.const_smul c

private noncomputable def Phi {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ)) :
    L2N N →ₗ[ℂ] E G where
  toFun T := ⟨fun n => (T.1 : Op G ℕ) (basisVector ((1 : G), n)), T.2⟩
  map_add' x y := by apply lp.ext; funext n; rfl
  map_smul' c x := by apply lp.ext; funext n; rfl

private lemma ofReal_norm_sq_Phi {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (T : L2N N) :
    ENNReal.ofReal (‖Phi N T‖ ^ 2) =
      stabilizedTrace (star (T.1 : Op G ℕ) * (T.1 : Op G ℕ)) := by
  rw [stabilizedTrace_star_mul_self, norm_sq_eq_tsum]
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (memℓp_two_iff.mp T.2)

private lemma mul_mem_L2N {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (A : N.toStarSubalgebra) (T : L2N N) :
    A * T.1 ∈ L2N N := by
  change Memℓp (fun n : ℕ => (A : Op G ℕ) ((T.1 : Op G ℕ) (basisVector ((1 : G), n)))) 2
  exact memℓp_diag (A : Op G ℕ) (Phi N T)

private lemma diagEquiv_Phi {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (A : N.toStarSubalgebra) (T : L2N N) :
    (diagEquiv N A : E G →L[ℂ] E G) (Phi N T) = Phi N ⟨A * T.1, mul_mem_L2N N A T⟩ := by
  apply lp.ext; funext n; rfl

private lemma denseRange_Phi {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (hN : (N : Set (Op G ℕ)) = bicommutant (translations G ℕ ∪ matrixUnits G)) :
    DenseRange (Phi N) := by
  have hSub : ∀ S : Set (Op G ℕ), S ⊆ bicommutant S := fun S x hx y hy => (hy x hx).symm
  have hMemRange : ∀ (g : G) (m n : ℕ),
      singleLI G n (basisVector (g, m)) ∈ (Phi N).range := by
    intro g m n
    have hLg : leftTrans G g ∈ N.toStarSubalgebra := by
      rw [VonNeumannAlgebra.mem_carrier, hN]
      exact hSub _ (Or.inl (leftTrans_mem_translations G g))
    have hEmn : matUnit G m n ∈ N.toStarSubalgebra := by
      rw [VonNeumannAlgebra.mem_carrier, hN]
      exact hSub _ (Or.inr (matUnit_mem_matrixUnits G m n))
    let T : N.toStarSubalgebra := ⟨leftTrans G g * matUnit G m n, mul_mem hLg hEmn⟩
    have hTvec : (fun k : ℕ => (T : Op G ℕ) (basisVector ((1 : G), k))) =
        fun k : ℕ => singleLI G n (basisVector (g, m)) k := by
      funext k
      change leftTrans G g (matUnit G m n (basisVector ((1 : G), k))) = _
      rw [matUnit_basisVector, singleLI_apply]
      split_ifs
      · rw [leftTrans_basisVector, mul_one]
      · simp
    have hTmem : T ∈ L2N N := by
      change Memℓp (fun k : ℕ => (T : Op G ℕ) (basisVector ((1 : G), k))) 2
      rw [hTvec]
      exact lp.memℓp (singleLI G n (basisVector (g, m)))
    refine ⟨⟨T, hTmem⟩, ?_⟩
    apply lp.ext; funext k
    exact congr_fun hTvec k
  have hOrtho : ((Phi N).range)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    apply lp.ext; funext n; apply lp.ext; funext ⟨g, m⟩
    have h0 := hx (singleLI G n (basisVector (g, m))) (hMemRange g m n)
    have h1 : ⟪lp.single (E := fun _ : ℕ => H G ℕ) 2 n (basisVector (g, m)), x⟫_ℂ = 0 := h0
    rw [lp.inner_single_left, inner_basisVector_left] at h1
    simp only [lp.coeFn_zero, Pi.zero_apply]
    exact h1
  have hClosure : (Phi N).range.topologicalClosure = ⊤ :=
    (Submodule.topologicalClosure_eq_top_iff).mpr hOrtho
  have hDense : Dense ((Phi N).range : Set (E G)) :=
    (Submodule.dense_iff_topologicalClosure_eq_top).mpr hClosure
  simpa only [DenseRange, LinearMap.coe_range] using hDense

set_option maxHeartbeats 1200000 in
private lemma map_mem_L2N_of_scalesTrace {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (α : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (s : ℝ)
    (hα : ScalesTrace α (Real.exp s)) (T : L2N N) :
    α T.1 ∈ L2N N ∧
      ∀ hmem : α T.1 ∈ L2N N, ‖Phi N ⟨α T.1, hmem⟩‖ ^ 2 = Real.exp s * ‖Phi N T‖ ^ 2 := by
  have hPos : ((star T.1 * T.1 : N.toStarSubalgebra) : Op G ℕ).IsPositive :=
    isPositive_star_mul_self (T.1 : Op G ℕ)
  have hEq : stabilizedTrace (star (α T.1 : Op G ℕ) * (α T.1 : Op G ℕ)) =
      ENNReal.ofReal (Real.exp s) * stabilizedTrace (star (T.1 : Op G ℕ) * (T.1 : Op G ℕ)) := by
    have h := hα (star T.1 * T.1) hPos
    rw [congr_arg Subtype.val (starAlgEquiv_map_star_mul α T.1), coe_star_mul_self N T.1] at h
    exact h
  have hFin : stabilizedTrace (star (T.1 : Op G ℕ) * (T.1 : Op G ℕ)) ≠ ⊤ :=
    (memℓp_row_iff (T.1 : Op G ℕ)).mp T.2
  have hFinα : stabilizedTrace (star (α T.1 : Op G ℕ) * (α T.1 : Op G ℕ)) ≠ ⊤ := by
    rw [hEq]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin
  have hmem : α T.1 ∈ L2N N := (memℓp_row_iff (α T.1 : Op G ℕ)).mpr hFinα
  refine ⟨hmem, fun hmem' => ?_⟩
  have h1 : ENNReal.ofReal (‖Phi N ⟨α T.1, hmem'⟩‖ ^ 2) =
      ENNReal.ofReal (Real.exp s * ‖Phi N T‖ ^ 2) := by
    calc
      ENNReal.ofReal (‖Phi N ⟨α T.1, hmem'⟩‖ ^ 2)
          = stabilizedTrace (star (α T.1 : Op G ℕ) * (α T.1 : Op G ℕ)) :=
        ofReal_norm_sq_Phi N ⟨α T.1, hmem'⟩
      _ = ENNReal.ofReal (Real.exp s) *
            stabilizedTrace (star (T.1 : Op G ℕ) * (T.1 : Op G ℕ)) := hEq
      _ = ENNReal.ofReal (Real.exp s) * ENNReal.ofReal (‖Phi N T‖ ^ 2) :=
        congr_arg (ENNReal.ofReal (Real.exp s) * ·) (ofReal_norm_sq_Phi N T).symm
      _ = ENNReal.ofReal (Real.exp s * ‖Phi N T‖ ^ 2) :=
        (ENNReal.ofReal_mul (Real.exp_nonneg s)).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (mul_nonneg (Real.exp_nonneg s) (sq_nonneg _))).mp h1

private lemma scalesNorm_of_scalesTrace {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (α : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (s : ℝ)
    (hα : ScalesTrace α (Real.exp s)) :
    ScalesNorm (L2N N) (Phi N) α s := by
  have hαInv : ScalesTrace α.symm (Real.exp (-s)) := by
    have h := scale_zpow α s hα (-1)
    simpa only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul, StarAlgEquiv.aut_inv] using h
  exact ⟨map_mem_L2N_of_scalesTrace N α s hα, map_mem_L2N_of_scalesTrace N α.symm (-s) hαInv⟩

set_option maxHeartbeats 1200000 in
private lemma nearNorm_of_nearTrace {G : Type} [Group G] (N : VonNeumannAlgebra (H G ℕ))
    (D : ℕ → N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra)
    (hNear : ∀ (T : N.toStarSubalgebra), stabilizedTrace (star (T : Op G ℕ) * (T : Op G ℕ)) ≠ ⊤ →
      ∀ ε > (0 : ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (k : ℤ),
        let q : ℝ := ((k : ℚ) / (n.factorial : ℚ) : ℚ)
        |q| < δ →
          let Δ : Op G ℕ := (Real.exp (-q / 2) : ℂ) • ((D n ^ k) T : Op G ℕ) - (T : Op G ℕ)
          stabilizedTrace (star Δ * Δ) < ENNReal.ofReal ε) :
    ∀ (T : L2N N) (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (k : ℤ),
      let q : ℝ := (((k : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ)
      |q| < δ → ∀ (hmem : (D n ^ k) T.1 ∈ L2N N),
        ‖(Real.exp (-q / 2) : ℂ) • Phi N ⟨(D n ^ k) T.1, hmem⟩ - Phi N T‖ < ε := by
  intro T ε hε
  have hTfin : stabilizedTrace (star (T.1 : Op G ℕ) * (T.1 : Op G ℕ)) ≠ ⊤ :=
    (memℓp_row_iff (T.1 : Op G ℕ)).mp T.2
  obtain ⟨δ, hδ, hnear⟩ := hNear T.1 hTfin (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨δ, hδ, fun n k hq hmem => ?_⟩
  let q : ℝ := (((k : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ)
  let c : ℂ := (Real.exp (-q / 2) : ℂ)
  let S : L2N N := ⟨(D n ^ k) T.1, hmem⟩
  let Δsub : L2N N := c • S - T
  have hΔ1 : Δsub.1 = c • S.1 - T.1 := sub_smul_val (L2N N) c S T
  have hΔcoe : (Δsub.1 : Op G ℕ) = c • ((D n ^ k) T.1 : Op G ℕ) - (T.1 : Op G ℕ) :=
    (congr_arg Subtype.val hΔ1).trans (starSubalgebra_sub_smul_val N c S.1 T.1)
  have hPhiΔ : Phi N Δsub = c • Phi N S - Phi N T :=
    linearMap_map_sub_smul (Phi N) c S T
  have hTraceLt : stabilizedTrace (star (Δsub.1 : Op G ℕ) * (Δsub.1 : Op G ℕ)) <
      ENNReal.ofReal (ε ^ 2) := by
    rw [hΔcoe]
    exact hnear n k hq
  have hSqLt : ‖Phi N Δsub‖ ^ 2 < ε ^ 2 :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).mp
      ((ofReal_norm_sq_Phi N Δsub).trans_lt hTraceLt)
  rw [hPhiΔ] at hSqLt
  nlinarith [norm_nonneg (c • Phi N S - Phi N T)]

set_option maxHeartbeats 1600000 in
theorem h3_solution : OMA.R_mo_485683_R1_H3_R1_H1_R1.H3 := by
  intro G _ N hN D hD hScale hNear
  have hDense : DenseRange (Phi N) := denseRange_Phi N hN
  have hSN (n : ℕ) :
      ScalesNorm (L2N N) (Phi N) (D n) (((1 : ℚ) / (n.factorial : ℚ) : ℚ) : ℝ) :=
    scalesNorm_of_scalesTrace N (D n) _ (hScale n)
  have hNearNorm := nearNorm_of_nearTrace N D hNear
  obtain ⟨U, hU1, hU2, hU3⟩ := build_unitaries hDense
    (fun A => (diagEquiv N A : E G →L[ℂ] E G)) (mul_mem_L2N N) (diagEquiv_Phi N)
    D hD hSN hNearNorm
  exact ⟨E G, inferInstance, inferInstance, inferInstance,
    diagVNA N, diagEquiv N, singleLI G 0, U,
    singleLI_zero_equivariant N, hU1, hU2, hU3⟩

end OMA.P_mo_485683_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_mo_485683_R1_H3_R1_H1_R1.H3 :=
  OMA.P_mo_485683_R1_H3_R1_H1_R1_H3.h3_solution
