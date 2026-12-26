-- Credit: @longvvy
import OMAReductions.R_mo_188161_R2
import Mathlib

/-!
# John's Ellipsoid Theorem and Decomposition of the Identity

We prove `OMA.R_mo_188161_R2.H2` following Keith Ball's (1992) short proof:
1. Pull the norm on `X` back along a linear equivalence `(Fin d → ℝ) ≃ₗ[ℝ] X`
   and choose a matrix `T₀` maximizing `T.det` among all linear maps sending
   the Euclidean unit ball into the unit ball of `N`.
2. Setting `e := φ ∘ T₀`, every `A` with `‖e (A x)‖ ≤ ‖x‖₂` has `A.det ≤ 1`.
3. By Hahn–Banach, every contact point `u ∈ C := {u ∈ S | ‖e u‖ = 1}` yields a
   supporting functional `x ↦ ∑ k, u k * x k` bounded by `‖e x‖`.
4. By geometric Hahn–Banach in `EuclideanSpace ℝ (Fin d × Fin d)`, the scaled
   identity `(1/d) • I` lies in `convexHull ℝ {u ⊗ u | u ∈ C}`: otherwise a
   perturbation `I + ε • H'` with `tr(H') > 0` and `uᵀ H' u < 0` on `C` keeps
   `‖e ((I + ε H') x)‖ ≤ ‖x‖₂` while increasing the determinant above `1`.
5. Filtering to positive weights gives the desired John decomposition.
-/

namespace JohnEllipsoid

open scoped BigOperators RealInnerProductSpace
open Finset Matrix

private def euclSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ k : Fin d, (x k) ^ 2

private lemma euclSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ euclSq x :=
  sum_nonneg fun _ _ => sq_nonneg _

private lemma euclSq_eq_zero {d : ℕ} {x : Fin d → ℝ} (h : euclSq x = 0) : x = 0 := by
  funext k
  have hk := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h k (mem_univ k)
  exact sq_eq_zero_iff.mp hk

private lemma euclSq_smul {d : ℕ} (a : ℝ) (x : Fin d → ℝ) :
    euclSq (a • x) = a ^ 2 * euclSq x := by
  simp only [euclSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]

private lemma euclSq_expand {d : ℕ} (x y : Fin d → ℝ) :
    euclSq (x + y) = euclSq x + 2 * (∑ k : Fin d, x k * y k) + euclSq y := by
  simp only [euclSq, Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum]

private lemma det_one_add_smul_hasDerivAt {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • H).det) H.trace 0 := by
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      HasDerivAt (fun t : ℝ => (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * H (σ i) i))
        (if σ = 1 then H.trace else 0) 0 := by
    intro σ
    have hf : ∀ i ∈ (univ : Finset (Fin d)),
        HasDerivAt (fun t : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * H (σ i) i)
          (H (σ i) i) 0 := by
      intro i _
      have h1 := ((hasDerivAt_id' (0 : ℝ)).mul_const (H (σ i) i)).const_add
        ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i)
      rw [one_mul] at h1
      exact h1
    have hprod := HasDerivAt.fun_finsetProd hf
    have hsm := hprod.const_mul (Equiv.Perm.sign σ : ℝ)
    have hval : (Equiv.Perm.sign σ : ℝ) *
        ∑ i ∈ univ, (∏ j ∈ univ.erase i, ((1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + 0 * H (σ j) j)) * H (σ i) i =
        if σ = 1 then H.trace else 0 := by
      simp only [zero_mul, add_zero]
      by_cases hσ : σ = 1
      · subst hσ
        simp [Matrix.trace, Matrix.one_apply]
      · simp only [hσ, if_false]
        have hmove : ∃ a : Fin d, σ a ≠ a := by
          by_contra hall; push Not at hall
          exact hσ (Equiv.ext hall)
        obtain ⟨a, ha⟩ := hmove
        have hb_ex : ∃ b : Fin d, b ≠ a ∧ σ b ≠ b :=
          ⟨σ a, ha, fun hfix => ha (σ.injective hfix)⟩
        obtain ⟨b, hba, hb⟩ := hb_ex
        have hzero : ∑ i : Fin d,
            (∏ j ∈ univ.erase i, (1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j) * H (σ i) i = 0 := by
          refine sum_eq_zero fun i _ => ?_
          have hpick : ∃ j ∈ univ.erase i, σ j ≠ j := by
            by_cases hia : i = a
            · exact ⟨b, mem_erase.mpr ⟨hia ▸ hba, mem_univ b⟩, hb⟩
            · exact ⟨a, mem_erase.mpr ⟨Ne.symm hia, mem_univ a⟩, ha⟩
          obtain ⟨j, hj, hσj⟩ := hpick
          have hp0 : ∏ k ∈ univ.erase i, (1 : Matrix (Fin d) (Fin d) ℝ) (σ k) k = 0 :=
            prod_eq_zero hj (by simp [hσj])
          simp [hp0]
        simp [hzero]
    rw [← hval]
    exact hsm
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset (Equiv.Perm (Fin d)))) (fun σ _ => hterm σ)
  have hfn : (fun t : ℝ => (1 + t • H).det) =
      fun t : ℝ => ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∏ i : Fin d, ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * H (σ i) i) := by
    funext t
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have htgt : ∑ σ : Equiv.Perm (Fin d), (if σ = 1 then H.trace else 0) = H.trace := by simp
  rw [hfn, ← htgt]
  exact hsum

private lemma main_proof
    (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (hd_pos : 1 ≤ Module.finrank ℝ X) :
    ∃ (e : (Fin (Module.finrank ℝ X) → ℝ) ≃ₗ[ℝ] X)
      (m : ℕ) (u : Fin m → Fin (Module.finrank ℝ X) → ℝ) (c : Fin m → ℝ),
      (∀ x, ‖e x‖ ^ 2 ≤ ∑ k, (x k) ^ 2) ∧
      (∀ i, 0 < c i ∧ ∑ k, (u i k) ^ 2 = 1 ∧ ‖e (u i)‖ = 1 ∧
        ∀ x, |∑ k, u i k * x k| ≤ ‖e x‖) ∧
      (∀ x : Fin (Module.finrank ℝ X) → ℝ,
        ∑ i, c i * (∑ k, u i k * x k) ^ 2 = ∑ k, (x k) ^ 2) := by
  let d := Module.finrank ℝ X
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 1: Pull the norm back to `Fin d → ℝ` via a linear equivalence `φ`.
  let b := Module.finBasis ℝ X
  let φ : (Fin d → ℝ) ≃ₗ[ℝ] X := b.equivFun.symm
  let φCLM : (Fin d → ℝ) →L[ℝ] X := φ.toLinearMap.toContinuousLinearMap
  let φInvCLM : X →L[ℝ] (Fin d → ℝ) := φ.symm.toLinearMap.toContinuousLinearMap
  let N : (Fin d → ℝ) → ℝ := fun x => ‖φ x‖
  have hN_cont : Continuous N := continuous_norm.comp φCLM.continuous
  -- Step 2: Maximize `T.det` over the compact set `K_mat`.
  let Kmat : Set (Matrix (Fin d) (Fin d) ℝ) :=
    {T | ∀ x : Fin d → ℝ, N (T.mulVec x) ^ 2 ≤ euclSq x}
  have hmulVec_cont : ∀ x : Fin d → ℝ, Continuous (fun T : Matrix (Fin d) (Fin d) ℝ => T.mulVec x) := by
    intro x
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_apply i : Continuous (fun T : Fin d → Fin d → ℝ => T i))).mul continuous_const
  have hK_closed : IsClosed Kmat := by
    have : Kmat = ⋂ x : Fin d → ℝ, {T : Matrix (Fin d) (Fin d) ℝ | N (T.mulVec x) ^ 2 ≤ euclSq x} := by
      ext T; simp [Kmat]
    rw [this]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    exact (hN_cont.comp (hmulVec_cont x)).pow 2
  have hK_bdd : Kmat ⊆ Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Icc (-‖φInvCLM‖) ‖φInvCLM‖)) := by
    intro T hT i _ j _
    let ej : Fin d → ℝ := Pi.single j 1
    have hej_sq : euclSq ej = 1 := by
      simp [euclSq, ej, Pi.single_apply]
    have hN_le : N (T.mulVec ej) ≤ 1 := by
      have := hT ej; rw [hej_sq] at this
      nlinarith [norm_nonneg (φ (T.mulVec ej))]
    have hnorm_le : ‖T.mulVec ej‖ ≤ ‖φInvCLM‖ := by
      have h1 : φInvCLM (φ (T.mulVec ej)) = T.mulVec ej := φ.symm_apply_apply _
      calc ‖T.mulVec ej‖ = ‖φInvCLM (φ (T.mulVec ej))‖ := by rw [h1]
        _ ≤ ‖φInvCLM‖ * ‖φ (T.mulVec ej)‖ := φInvCLM.le_opNorm _
        _ ≤ ‖φInvCLM‖ * 1 := mul_le_mul_of_nonneg_left hN_le (norm_nonneg _)
        _ = ‖φInvCLM‖ := mul_one _
    have hcoord : |T i j| ≤ ‖T.mulVec ej‖ := by
      have heq : T.mulVec ej i = T i j := by simp [Matrix.mulVec, dotProduct, ej, Pi.single_apply]
      rw [← heq]
      exact norm_le_pi_norm (T.mulVec ej) i
    exact abs_le.mp (hcoord.trans hnorm_le)
  have hK_compact : IsCompact Kmat :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hK_closed hK_bdd
  -- Exhibit `r • 1 ∈ Kmat` with `r > 0` so `Kmat` is nonempty and `max det > 0`.
  let r : ℝ := 1 / ((‖φCLM‖ + 1) * Real.sqrt (d : ℝ))
  have hr_pos : 0 < r := by positivity
  have hr_mem : r • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ Kmat := by
    intro x
    have hpi_le : ‖x‖ ≤ Real.sqrt (euclSq x) := by
      refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.mpr fun k => ?_
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      exact single_le_sum (fun i _ => sq_nonneg (x i)) (mem_univ k)
    have hNx : N x ≤ (‖φCLM‖ + 1) * Real.sqrt (euclSq x) := by
      calc ‖φCLM x‖ ≤ ‖φCLM‖ * ‖x‖ := φCLM.le_opNorm x
        _ ≤ (‖φCLM‖ + 1) * Real.sqrt (euclSq x) := by nlinarith [norm_nonneg φCLM, norm_nonneg x, Real.sqrt_nonneg (euclSq x)]
    have h1 : N ((r • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec x) = r * N x := by
      simp [Matrix.smul_mulVec, N, map_smul, norm_smul, abs_of_pos hr_pos]
    have hsqrt_ge : 1 ≤ Real.sqrt (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      simpa using Real.sqrt_le_sqrt this
    have hrN : r * N x ≤ Real.sqrt (euclSq x) := by
      calc r * N x ≤ r * ((‖φCLM‖ + 1) * Real.sqrt (euclSq x)) :=
            mul_le_mul_of_nonneg_left hNx hr_pos.le
        _ = Real.sqrt (euclSq x) / Real.sqrt (d : ℝ) := by
            dsimp [r]; field_simp
        _ ≤ Real.sqrt (euclSq x) := div_le_self (Real.sqrt_nonneg _) hsqrt_ge
    rw [h1]
    have hN_nonneg : 0 ≤ N x := norm_nonneg (φ x)
    nlinarith [Real.sq_sqrt (euclSq_nonneg x), hr_pos, hN_nonneg, mul_nonneg hr_pos.le hN_nonneg]
  have hdet_cont : Continuous (fun T : Matrix (Fin d) (Fin d) ℝ => T.det) := by
    simp only [Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => ?_
    refine continuous_const.smul (continuous_finsetProd _ fun i _ => ?_)
    exact (continuous_apply i).comp (continuous_apply (σ i))
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := hK_compact.exists_isMaxOn ⟨_, hr_mem⟩ hdet_cont.continuousOn
  have hT₀_det_pos : 0 < T₀.det := by
    have hle : (r • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≤ T₀.det := hT₀_max hr_mem
    have hpos : 0 < (r • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
      rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      exact pow_pos hr_pos d
    linarith
  have hT₀_unit : IsUnit T₀.det := isUnit_iff_ne_zero.mpr hT₀_det_pos.ne'
  let eLin : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' T₀) (Matrix.toLin' T₀⁻¹)
      (by
        apply LinearMap.ext; intro x
        change T₀.mulVec (T₀⁻¹.mulVec x) = x
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv T₀ hT₀_unit, Matrix.one_mulVec])
      (by
        apply LinearMap.ext; intro x
        change T₀⁻¹.mulVec (T₀.mulVec x) = x
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T₀ hT₀_unit, Matrix.one_mulVec])
  let e : (Fin d → ℝ) ≃ₗ[ℝ] X := eLin.trans φ
  have he_norm_le : ∀ x : Fin d → ℝ, ‖e x‖ ^ 2 ≤ euclSq x := fun x => hT₀_mem x
  have hdet_le_one : ∀ A : Matrix (Fin d) (Fin d) ℝ,
      (∀ x : Fin d → ℝ, ‖e (A.mulVec x)‖ ^ 2 ≤ euclSq x) → A.det ≤ 1 := by
    intro A hA
    have hmem : T₀ * A ∈ Kmat := fun x => by
      have := hA x
      simpa [e, eLin, φ, N, Matrix.toLin'_apply, Matrix.mulVec_mulVec] using this
    have hle : (T₀ * A).det ≤ T₀.det := hT₀_max hmem
    rw [Matrix.det_mul] at hle
    nlinarith
  -- Step 3: Contact set and Hahn–Banach supporting functionals.
  let S : Set (Fin d → ℝ) := {u | euclSq u = 1}
  let C : Set (Fin d → ℝ) := {u | euclSq u = 1 ∧ ‖e u‖ = 1}
  have heu_cont : Continuous (euclSq (d := d)) :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).pow 2
  have he_cont : Continuous (fun x : Fin d → ℝ => ‖e x‖) :=
    continuous_norm.comp e.toLinearMap.toContinuousLinearMap.continuous
  have hS_compact : IsCompact S := by
    have hcl : IsClosed S := isClosed_eq heu_cont continuous_const
    have hbdd : S ⊆ Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
      intro u hu k _
      have hk : (u k) ^ 2 ≤ 1 := by
        rw [← hu]; exact single_le_sum (fun i _ => sq_nonneg (u i)) (mem_univ k)
      exact abs_le.mp (by nlinarith [abs_nonneg (u k), sq_abs (u k)])
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hbdd
  have hC_compact : IsCompact C :=
    hS_compact.of_isClosed_subset
      ((isClosed_eq heu_cont continuous_const).inter (isClosed_eq he_cont continuous_const))
      (fun _ hu => hu.1)
  have hsupport : ∀ u ∈ C, ∀ x : Fin d → ℝ, |∑ k : Fin d, u k * x k| ≤ ‖e x‖ := by
    intro u ⟨huS, huN⟩
    have hne : ‖e u‖ ≠ 0 := by rw [huN]; norm_num
    obtain ⟨f, hf_norm, hf_val⟩ := exists_dual_vector ℝ (e u) hne
    rw [huN] at hf_val
    replace hf_val : f (e u) = 1 := by simpa using hf_val
    let v : Fin d → ℝ := fun k => f (e (Pi.single k 1))
    have hfe : ∀ x : Fin d → ℝ, f (e x) = ∑ k : Fin d, v k * x k := by
      intro x
      have hx : x = ∑ k : Fin d, x k • (Pi.single k (1 : ℝ) : Fin d → ℝ) := by
        funext j; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      simp [map_sum, map_smul, v, mul_comm]
    have hfe_le : ∀ x : Fin d → ℝ, |f (e x)| ≤ ‖e x‖ := fun x => by
      calc |f (e x)| = ‖f (e x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f‖ * ‖e x‖ := f.le_opNorm (e x)
        _ = ‖e x‖ := by rw [hf_norm, one_mul]
    have hv_sq : euclSq v ≤ 1 := by
      have h1 : euclSq v = f (e v) := by
        rw [hfe]; simp [euclSq, sq]
      have h2 : f (e v) ≤ ‖e v‖ := (le_abs_self _).trans (hfe_le v)
      have h3 : ‖e v‖ ^ 2 ≤ euclSq v := he_norm_le v
      nlinarith [norm_nonneg (e v), euclSq_nonneg v]
    have hvu : ∑ k : Fin d, v k * u k = 1 := by rw [← hfe, hf_val]
    have hdiff_zero : euclSq (v - u) = 0 := by
      have hle : euclSq (v - u) ≤ 0 := by
        have := euclSq_expand v (-u)
        have he_neg : v - u = v + (-u) := sub_eq_add_neg v u
        have heu_neg : euclSq (-u) = euclSq u := by simp [euclSq]
        have hdot_neg : ∑ k : Fin d, v k * (-u) k = -(∑ k : Fin d, v k * u k) := by
          simp [sum_neg_distrib]
        rw [he_neg, this, heu_neg, hdot_neg, huS, hvu]
        linarith
      exact le_antisymm hle (euclSq_nonneg _)
    have hvu_eq : v = u := sub_eq_zero.mp (euclSq_eq_zero hdiff_zero)
    intro x
    rw [← hvu_eq, ← hfe]
    exact hfe_le x
  -- Step 4: Convex separation in `EuclideanSpace ℝ (Fin d × Fin d)`.
  let E := EuclideanSpace ℝ (Fin d × Fin d)
  let rankOne : (Fin d → ℝ) → E := fun u => (WithLp.equiv 2 (Fin d × Fin d → ℝ)).symm (fun p => u p.1 * u p.2)
  let eye : E := (WithLp.equiv 2 (Fin d × Fin d → ℝ)).symm (fun p => if p.1 = p.2 then (1 / (d : ℝ)) else 0)
  have hr1_cont : Continuous rankOne := by
    let toE : (Fin d × Fin d → ℝ) →L[ℝ] E :=
      (WithLp.linearEquiv 2 ℝ (Fin d × Fin d → ℝ)).symm.toLinearMap.toContinuousLinearMap
    refine toE.continuous.comp ?_
    refine continuous_pi fun p => (continuous_apply p.1).mul (continuous_apply p.2)
  let P : Set E := rankOne '' C
  let Q : Set E := convexHull ℝ P
  have hP_compact : IsCompact P := hC_compact.image hr1_cont
  have hQ_compact : IsCompact Q := by
    let K := d * d + 1
    let S_K : Set (Fin K → ℝ) := stdSimplex ℝ (Fin K)
    have hSK_compact : IsCompact S_K := isCompact_stdSimplex ℝ (Fin K)
    have hPK_compact : IsCompact (Set.pi Set.univ fun _ : Fin K => P) :=
      isCompact_univ_pi fun _ => hP_compact
    let comb : (Fin K → ℝ) × (Fin K → E) → E := fun wz => ∑ i : Fin K, wz.1 i • wz.2 i
    have hcomb_cont : Continuous comb :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hQ_eq : Q = comb '' (S_K ×ˢ Set.pi Set.univ fun _ : Fin K => P) := by
      ext y; constructor
      · intro hy
        by_cases hP_emp : P = ∅
        · dsimp only [Q] at hy; rw [hP_emp, convexHull_empty] at hy; exact hy.elim
        obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.mpr hP_emp
        let t := Caratheodory.minCardFinsetOfMemConvexHull hy
        have ht_sub : (t : Set E) ⊆ P := Caratheodory.minCardFinsetOfMemConvexHull_subseteq hy
        have ht_mem : y ∈ convexHull ℝ (t : Set E) := Caratheodory.mem_minCardFinsetOfMemConvexHull hy
        have ht_ind : AffineIndependent ℝ ((↑) : t → E) :=
          Caratheodory.affineIndependent_minCardFinsetOfMemConvexHull hy
        have ht_ne : t.Nonempty := Caratheodory.minCardFinsetOfMemConvexHull_nonempty hy
        have ht_card : t.card ≤ K := by
          obtain ⟨q₀, hq₀⟩ := ht_ne
          have hli := (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : t → E) ⟨q₀, hq₀⟩).mp ht_ind
          have h1 := hli.fintype_card_le_finrank
          have hcard : Fintype.card {x : t // x ≠ ⟨q₀, hq₀⟩} = t.card - 1 := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_unique]
          have hfin : Module.finrank ℝ E = d * d := by
            rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ (Fin d × Fin d → ℝ))]
            simp [Fintype.card_prod, Fintype.card_fin]
          rw [hcard, hfin] at h1
          have hpos : 1 ≤ t.card := card_pos.mpr ⟨q₀, hq₀⟩
          omega
        rw [Finset.convexHull_eq] at ht_mem
        obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := ht_mem
        have hw_sum' : ∑ j : t, w j.val = 1 := by
          rw [Finset.sum_coe_sort t]; exact hw_sum
        have hw_eq' : ∑ j : t, w j.val • j.val = y := by
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hw_eq
          have : ∑ j : t, w j.val • j.val = ∑ j ∈ t, w j • j := Finset.sum_coe_sort t (fun j => w j • j)
          rw [this]; exact hw_eq
        have heq_t : t.card ≤ K := ht_card
        let emb : Fin t.card ≃ t := t.equivFin.symm
        let w' : Fin K → ℝ := fun i => if h : i.val < t.card then w (emb ⟨i.val, h⟩).val else 0
        let z' : Fin K → E := fun i => if h : i.val < t.card then (emb ⟨i.val, h⟩).val else p₀
        have hsum_eq : ∀ {α : Type} [AddCommMonoid α] (g : t → α) (g0 : α),
            (∑ i : Fin K, if h : i.val < t.card then g (emb ⟨i.val, h⟩) else g0) =
            (∑ j : t, g j) + (K - t.card) • g0 := by
          intro α _ g g0
          have hsplit : (univ : Finset (Fin K)) =
              (univ.filter fun i : Fin K => i.val < t.card) ∪
              (univ.filter fun i : Fin K => ¬ i.val < t.card) := by
            ext i; simp [lt_or_ge]
          have hdisj : Disjoint (univ.filter fun i : Fin K => i.val < t.card)
                                (univ.filter fun i : Fin K => ¬ i.val < t.card) := by
            rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
          rw [hsplit, sum_union hdisj]
          congr 1
          · refine sum_bij (fun i hi => emb ⟨i.val, (mem_filter.mp hi).2⟩)
              (fun _ _ => mem_univ _)
              (fun i₁ hi₁ i₂ hi₂ he => Fin.ext (by simpa using congrArg Fin.val (emb.injective he)))
              (fun j _ => ⟨⟨(emb.symm j).val, (emb.symm j).isLt.trans_le heq_t⟩,
                mem_filter.mpr ⟨mem_univ _, (emb.symm j).isLt⟩, by simp⟩)
              (fun i hi => by simp [(mem_filter.mp hi).2])
          · have hconst : ∑ i ∈ univ.filter (fun i : Fin K => ¬ i.val < t.card),
                (if h : i.val < t.card then g (emb ⟨i.val, h⟩) else g0) =
                (univ.filter fun i : Fin K => ¬ i.val < t.card).card • g0 := by
              rw [show (∑ i ∈ univ.filter (fun i : Fin K => ¬ i.val < t.card),
                (if h : i.val < t.card then g (emb ⟨i.val, h⟩) else g0)) =
                ∑ _i ∈ univ.filter (fun i : Fin K => ¬ i.val < t.card), g0 from
                sum_congr rfl fun i hi => by simp [(mem_filter.mp hi).2], sum_const]
            have hcard_c : (univ.filter fun i : Fin K => ¬ i.val < t.card).card = K - t.card := by
              have h1 : (univ.filter fun i : Fin K => i.val < t.card).card = t.card := by
                refine card_bij (fun i hi => (⟨i.val, (mem_filter.mp hi).2⟩ : Fin t.card))
                  (fun _ _ => mem_univ _)
                  (fun _ _ _ _ he => Fin.ext (by simpa using congrArg Fin.val he))
                  (fun j _ => ⟨⟨j.val, j.isLt.trans_le heq_t⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
                  |>.trans (Fintype.card_fin t.card)
              have h2 := card_union_of_disjoint hdisj
              rw [← hsplit, card_univ, Fintype.card_fin, h1] at h2; omega
            rw [hconst, hcard_c]
        refine ⟨(w', z'), ⟨⟨fun i => by dsimp [w']; split_ifs with h; exact hw_nn _ (emb ⟨i.val, h⟩).property; exact le_rfl, ?_⟩, ?_⟩, ?_⟩
        · dsimp [w']; rw [hsum_eq (fun j : t => w j.val) 0, smul_zero, add_zero]
          exact hw_sum'
        · intro i _; dsimp [z']; split_ifs with h
          · exact ht_sub (emb ⟨i.val, h⟩).property
          · exact hp₀
        · dsimp [comb, w', z']
          have : (∑ i : Fin K, (if h : i.val < t.card then w (emb ⟨i.val, h⟩).val else 0) •
              (if h : i.val < t.card then (emb ⟨i.val, h⟩).val else p₀)) =
              ∑ i : Fin K, if h : i.val < t.card then w (emb ⟨i.val, h⟩).val • (emb ⟨i.val, h⟩).val else 0 := by
            refine sum_congr rfl fun i _ => by split_ifs <;> simp
          rw [this, hsum_eq (fun j : t => w j.val • j.val) 0, smul_zero, add_zero]
          exact hw_eq'
      · rintro ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ P).sum_mem (fun i _ => hw.1 i) hw.2
          (fun i _ => subset_convexHull ℝ P (hz i (Set.mem_univ i)))
    rw [hQ_eq]
    exact (hSK_compact.prod hPK_compact).image hcomb_cont
  have hQ_closed : IsClosed Q := hQ_compact.isClosed
  have hQ_convex : Convex ℝ Q := convex_convexHull ℝ P
  have heye_mem : eye ∈ Q := by
    by_contra hnot
    obtain ⟨L, α, β, hL_lt, hαβ, hL_gt⟩ := geometric_hahn_banach_compact_closed
      hQ_convex hQ_compact (convex_singleton eye) isClosed_singleton
      (Set.disjoint_singleton_right.mpr hnot)
    let Hmat : Matrix (Fin d) (Fin d) ℝ :=
      fun i j => L ((WithLp.equiv 2 (Fin d × Fin d → ℝ)).symm (Pi.single (i, j) 1))
    have hL_eval : ∀ z : E, L z = ∑ i : Fin d, ∑ j : Fin d, Hmat i j * z (i, j) := by
      intro z
      have hz : z = ∑ p : Fin d × Fin d, z p • (WithLp.equiv 2 (Fin d × Fin d → ℝ)).symm (Pi.single p 1) := by
        ext p
        simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      simp [map_sum, map_smul, Hmat, Fintype.sum_prod_type, mul_comm]
    let H : Matrix (Fin d) (Fin d) ℝ := Hmat - α • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hH_trace : 0 < H.trace := by
      have hgt : α < L eye := hαβ.trans (hL_gt eye rfl)
      rw [hL_eval eye] at hgt
      have hLeye : ∑ i : Fin d, ∑ j : Fin d, Hmat i j * eye (i, j) = Hmat.trace / (d : ℝ) := by
        simp [eye, Matrix.trace, div_eq_mul_inv, Finset.sum_mul]
      rw [hLeye] at hgt
      have htr : H.trace = Hmat.trace - (d : ℝ) * α := by
        simp [H, Matrix.trace, sum_sub_distrib]
      rw [htr]
      have := (lt_div_iff₀ hd_rpos).mp hgt
      linarith
    have hH_neg : ∀ u ∈ C, ∑ k : Fin d, u k * H.mulVec u k < 0 := by
      intro u hu
      have hlt : L (rankOne u) < α := hL_lt (rankOne u) (subset_convexHull ℝ P ⟨u, hu, rfl⟩)
      rw [hL_eval (rankOne u)] at hlt
      have hsum_eq : ∑ k : Fin d, u k * H.mulVec u k =
          (∑ i : Fin d, ∑ j : Fin d, Hmat i j * (u i * u j)) - α * euclSq u := by
        simp only [H, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, sub_mul, sum_sub_distrib, mul_sum, mul_sub]
        congr 1
        · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
        · simp [euclSq, sq, mul_sum, mul_left_comm]
      have hr1_eq : ∑ i : Fin d, ∑ j : Fin d, Hmat i j * (rankOne u) (i, j) =
          ∑ i : Fin d, ∑ j : Fin d, Hmat i j * (u i * u j) := rfl
      rw [hr1_eq] at hlt
      rw [hsum_eq, hu.1]
      linarith
    -- Perturb `A ε = 1 + ε • H`.
    have hdet_gt : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 1 < (1 + ε • H).det := by
      have hderiv := det_one_add_smul_hasDerivAt H
      have hslope : Filter.Tendsto (fun ε : ℝ => ((1 + ε • H).det - 1) / ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds H.trace) := by
        have := hderiv.tendsto_slope_zero_right
        simpa [Matrix.det_one, smul_eq_mul, div_eq_inv_mul] using this
      filter_upwards [hslope.eventually (lt_mem_nhds hH_trace), self_mem_nhdsWithin] with ε hε hε_pos
      have hpos : 0 < ε := hε_pos
      have := (lt_div_iff₀ hpos).mp (by simpa [zero_mul] using hε)
      linarith
    -- Bound `‖e ((1 + ε H) u)‖ ≤ 1` for all `u ∈ S` and small `ε > 0`.
    let qH : (Fin d → ℝ) → ℝ := fun u => ∑ k : Fin d, u k * H.mulVec u k
    have hmulVec_cont' : ∀ k : Fin d, Continuous (fun u : Fin d → ℝ => H.mulVec u k) := fun k => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have hqH_cont : Continuous qH :=
      continuous_finsetSum _ fun k _ => (continuous_apply k).mul (hmulVec_cont' k)
    let M : ℝ := (∑ i : Fin d, ∑ j : Fin d, (H i j) ^ 2) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (H i j) ^ 2 :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hHu_bound : ∀ u ∈ S, euclSq (H.mulVec u) ≤ M := by
      intro u hu
      have h1 : euclSq (H.mulVec u) ≤ ∑ i : Fin d, ∑ j : Fin d, (H i j) ^ 2 := by
        refine sum_le_sum fun i _ => ?_
        have hcs : (∑ j : Fin d, H i j * u j) ^ 2 ≤ (∑ j : Fin d, (H i j) ^ 2) * (∑ j : Fin d, (u j) ^ 2) :=
          sum_mul_sq_le_sq_mul_sq univ (fun j => H i j) u
        rw [show (∑ j : Fin d, (u j) ^ 2) = 1 from hu, mul_one] at hcs
        simpa [Matrix.mulVec, dotProduct] using hcs
      linarith
    -- Split `S` into `U := {u ∈ S | qH u < -δ}` and `S \ U` (compact, disjoint from `C`).
    have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ C, qH u < -δ := by
      by_cases hC_ne : C.Nonempty
      · obtain ⟨u₀, hu₀, hmax⟩ := hC_compact.exists_isMaxOn hC_ne hqH_cont.continuousOn
        have hneg : qH u₀ < 0 := hH_neg u₀ hu₀
        exact ⟨-qH u₀ / 2, by linarith, fun u hu => by have hle : qH u ≤ qH u₀ := hmax hu; linarith⟩
      · exact ⟨1, by norm_num, fun u hu => absurd ⟨u, hu⟩ hC_ne⟩
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := hδ_ex
    let Krest : Set (Fin d → ℝ) := S ∩ {u | -δ ≤ qH u}
    have hKrest_compact : IsCompact Krest :=
      hS_compact.of_isClosed_subset
        ((isClosed_eq heu_cont continuous_const).inter (isClosed_le continuous_const hqH_cont))
        (fun _ hu => hu.1)
    have hη_ex : ∃ η : ℝ, 0 < η ∧ ∀ u ∈ Krest, ‖e u‖ ≤ 1 - η := by
      by_cases hKr_ne : Krest.Nonempty
      · obtain ⟨u₁, hu₁, hmax⟩ := hKrest_compact.exists_isMaxOn hKr_ne he_cont.continuousOn
        have hlt1 : ‖e u₁‖ < 1 := by
          have hle1 : ‖e u₁‖ ≤ 1 := by
            have := he_norm_le u₁; rw [hu₁.1] at this; nlinarith [norm_nonneg (e u₁)]
          refine lt_of_le_of_ne hle1 fun heq1 => ?_
          have hu₁C : u₁ ∈ C := ⟨hu₁.1, heq1⟩
          have := hδ_lt u₁ hu₁C
          have hge : -δ ≤ qH u₁ := hu₁.2
          linarith
        exact ⟨1 - ‖e u₁‖, by linarith, fun u hu => by have hle : ‖e u‖ ≤ ‖e u₁‖ := hmax hu; linarith⟩
      · exact ⟨1, by norm_num, fun u hu => absurd ⟨u, hu⟩ hKr_ne⟩
    obtain ⟨η, hη_pos, hη_le⟩ := hη_ex
    let ε₀ : ℝ := min (2 * δ / M) (η / Real.sqrt M)
    have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
    have hsmall : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ 1 < (1 + ε • H).det := by
      have h1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε < ε₀ :=
        nhdsWithin_le_nhds (gt_mem_nhds hε₀_pos)
      obtain ⟨ε, hε_gt, hε_lt, hε_pos⟩ := (hdet_gt.and (h1.and self_mem_nhdsWithin)).exists
      exact ⟨ε, hε_pos, hε_lt.le, hε_gt⟩
    obtain ⟨ε, hε_pos, hε_le, hε_det⟩ := hsmall
    have hA_bound : ∀ x : Fin d → ℝ, ‖e ((1 + ε • H).mulVec x)‖ ^ 2 ≤ euclSq x := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp [euclSq]
      have hx_pos : 0 < euclSq x := lt_of_le_of_ne (euclSq_nonneg x) fun h0 => hx (euclSq_eq_zero h0.symm)
      let t : ℝ := Real.sqrt (euclSq x)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr hx_pos
      let u : Fin d → ℝ := t⁻¹ • x
      have huS : u ∈ S := by
        show euclSq u = 1
        rw [euclSq_smul, inv_pow, Real.sq_sqrt hx_pos.le, inv_mul_cancel₀ hx_pos.ne']
      have hu_norm : ‖e ((1 + ε • H).mulVec u)‖ ≤ 1 := by
        have hHu : euclSq (H.mulVec u) ≤ M := hHu_bound u huS
        have hHu_n : ‖e (H.mulVec u)‖ ≤ Real.sqrt M := by
          have := he_norm_le (H.mulVec u)
          exact le_of_sq_le_sq (by rw [Real.sq_sqrt hM_pos.le]; exact this.trans hHu) (Real.sqrt_nonneg M)
        by_cases hq : qH u < -δ
        · have heq : (1 + ε • H).mulVec u = u + ε • H.mulVec u := by
            simp [Matrix.add_mulVec, Matrix.smul_mulVec]
          have hsq : euclSq ((1 + ε • H).mulVec u) ≤ 1 := by
            rw [heq, euclSq_expand, huS, euclSq_smul]
            have hdot : ∑ k : Fin d, u k * (ε • H.mulVec u) k = ε * qH u := by
              simp [qH, mul_sum, mul_left_comm]
            rw [hdot]
            have hε1 : ε * M ≤ 2 * δ := by
              have : ε ≤ 2 * δ / M := hε_le.trans (min_le_left _ _)
              exact (le_div_iff₀ hM_pos).mp this
            nlinarith
          have := (he_norm_le ((1 + ε • H).mulVec u)).trans hsq
          nlinarith [norm_nonneg (e ((1 + ε • H).mulVec u))]
        · push Not at hq
          have huK : u ∈ Krest := ⟨huS, hq⟩
          have htri : ‖e ((1 + ε • H).mulVec u)‖ ≤ ‖e u‖ + ε * ‖e (H.mulVec u)‖ := by
            have heq : e ((1 + ε • H).mulVec u) = e u + ε • e (H.mulVec u) := by
              simp [Matrix.add_mulVec, Matrix.smul_mulVec, map_add, map_smul]
            rw [heq]
            calc ‖e u + ε • e (H.mulVec u)‖ ≤ ‖e u‖ + ‖ε • e (H.mulVec u)‖ := norm_add_le _ _
              _ = ‖e u‖ + ε * ‖e (H.mulVec u)‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
          have hε2 : ε * Real.sqrt M ≤ η := by
            have : ε ≤ η / Real.sqrt M := hε_le.trans (min_le_right _ _)
            exact (le_div_iff₀ (Real.sqrt_pos.mpr hM_pos)).mp this
          have h1 := hη_le u huK
          nlinarith [mul_le_mul_of_nonneg_left hHu_n hε_pos.le]
      have hx_eq : x = t • u := by simp [u, smul_smul, ht_pos.ne']
      calc ‖e ((1 + ε • H).mulVec x)‖ ^ 2
          = t ^ 2 * ‖e ((1 + ε • H).mulVec u)‖ ^ 2 := by
            rw [hx_eq, Matrix.mulVec_smul, map_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
        _ ≤ t ^ 2 * 1 ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2) (sq_nonneg t)
        _ = euclSq x := by simp [t, Real.sq_sqrt hx_pos.le]
    linarith [hdet_le_one (1 + ε • H) hA_bound]
  -- Step 5: Extract a finite positive convex combination from `eye ∈ convexHull ℝ P`.
  rw [mem_convexHull_iff_exists_fintype] at heye_mem
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_eq⟩ := heye_mem
  let Ipos : Finset ι := univ.filter fun i => 0 < w i
  let equiv := Ipos.equivFin.symm
  let m := Ipos.card
  let u_raw : Fin m → Fin d → ℝ := fun i => Classical.choose (hz_mem (equiv i).val)
  have hu_spec : ∀ i : Fin m, u_raw i ∈ C ∧ rankOne (u_raw i) = z (equiv i).val :=
    fun i => Classical.choose_spec (hz_mem (equiv i).val)
  let c : Fin m → ℝ := fun i => (d : ℝ) * w (equiv i).val
  refine ⟨e, m, u_raw, c, he_norm_le, ?_, ?_⟩
  · intro i
    have hpos : 0 < w (equiv i).val := (mem_filter.mp (equiv i).property).2
    refine ⟨mul_pos hd_rpos hpos, (hu_spec i).1.1, (hu_spec i).1.2, hsupport (u_raw i) (hu_spec i).1⟩
  · intro x
    have hcoord : ∀ a b : Fin d, ∑ i : Fin m, c i * (u_raw i a * u_raw i b) =
        if a = b then (1 : ℝ) else 0 := by
      intro a b
      have heval := congrArg (fun v : E => v (a, b)) hz_eq
      rw [WithLp.ofLp_sum, Finset.sum_apply] at heval
      have heval' : (∑ j : ι, w j * z j (a, b)) = if a = b then (1 / (d : ℝ)) else 0 := by
        calc ∑ j : ι, w j * z j (a, b)
            = ∑ j : ι, (w j • z j).ofLp (a, b) := sum_congr rfl fun _ _ => rfl
          _ = eye.ofLp (a, b) := heval
          _ = if a = b then (1 / (d : ℝ)) else 0 := rfl
      have hfilt : ∑ j : ι, w j * z j (a, b) = ∑ j ∈ Ipos, w j * z j (a, b) := by
        symm
        refine sum_subset (subset_univ _) fun j _ hj => ?_
        have h0 : w j = 0 := le_antisymm (by
          by_contra hgt; push Not at hgt; exact hj (mem_filter.mpr ⟨mem_univ j, hgt⟩)) (hw_nn j)
        simp [h0]
      rw [hfilt] at heval'
      have hreindex : ∑ j ∈ Ipos, w j * z j (a, b) = ∑ i : Fin m, w (equiv i).val * (u_raw i a * u_raw i b) := by
        rw [← sum_coe_sort Ipos (fun j => w j * z j (a, b)),
            ← Equiv.sum_comp equiv (fun j : Ipos => w j.val * z j.val (a, b))]
        refine sum_congr rfl fun i _ => ?_
        have := congrArg (fun v : E => v (a, b)) (hu_spec i).2
        change u_raw i a * u_raw i b = z (equiv i).val (a, b) at this
        simp [this]
      rw [hreindex] at heval'
      calc ∑ i : Fin m, c i * (u_raw i a * u_raw i b)
          = (d : ℝ) * ∑ i : Fin m, w (equiv i).val * (u_raw i a * u_raw i b) := by
            simp only [c, mul_assoc, ← mul_sum]
        _ = (d : ℝ) * (if a = b then (1 / (d : ℝ)) else 0) := by rw [heval']
        _ = if a = b then (1 : ℝ) else 0 := by split_ifs <;> [field_simp; exact mul_zero _]
    calc ∑ i : Fin m, c i * (∑ k : Fin d, u_raw i k * x k) ^ 2
        = ∑ i : Fin m, c i * ∑ a : Fin d, ∑ b : Fin d, (u_raw i a * u_raw i b) * (x a * x b) := by
          refine sum_congr rfl fun i _ => congrArg (c i * ·) ?_
          rw [sq, sum_mul_sum]
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      _ = ∑ a : Fin d, ∑ b : Fin d, (∑ i : Fin m, c i * (u_raw i a * u_raw i b)) * (x a * x b) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun a _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun b _ => ?_
          rw [sum_mul]
          exact sum_congr rfl fun i _ => by ring
      _ = ∑ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℝ) else 0) * (x a * x b) := by
          simp_rw [hcoord]
      _ = ∑ k : Fin d, (x k) ^ 2 := by
          refine sum_congr rfl fun k _ => by simp [sq]

end JohnEllipsoid

theorem OMA.solution : OMA.R_mo_188161_R2.H2 := by
  intro X _ _ _ hd
  exact JohnEllipsoid.main_proof X hd
