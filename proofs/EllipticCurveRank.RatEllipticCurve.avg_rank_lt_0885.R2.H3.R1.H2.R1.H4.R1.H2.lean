import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Discriminant
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Tactic

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H2

open Finset NumberField Ideal
open scoped Classical NumberField nonZeroDivisors

private lemma irreducible_X_sq_sub_of_neg {d : ℤ} (hd : d < 0) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) := by
  set f : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (d : ℚ)
  have hdeg : f.natDegree = 2 := by dsimp only [f]; compute_degree!
  have hf0 : f ≠ 0 := by intro h; rw [h] at hdeg; norm_num at hdeg
  have hnoroot : ∀ r : ℚ, f.eval r ≠ 0 := by
    intro r hr
    dsimp only [f] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hr
    have hdq : (d : ℚ) < 0 := by exact_mod_cast hd
    nlinarith [sq_nonneg r]
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hgh
    have hg0 : g ≠ 0 := fun h0 => hf0 (by rw [hgh, h0, zero_mul])
    have hh0 : h ≠ 0 := fun h0 => hf0 (by rw [hgh, h0, mul_zero])
    have hsum : g.natDegree + h.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hg0 hh0, ← hgh, hdeg]
    by_cases hg : g.natDegree = 0
    · left
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hg0, hg]
      rfl
    · by_cases hh : h.natDegree = 0
      · right
        rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hh0, hh]
        rfl
      · exfalso
        have hg1 : g.natDegree = 1 := by omega
        have hlc : g.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hg0
          rwa [Polynomial.leadingCoeff, hg1] at this
        let r : ℚ := -g.coeff 0 / g.coeff 1
        have hgr : g.eval r = 0 := by
          rw [Polynomial.eval_eq_sum_range, hg1, Finset.sum_range_succ, Finset.sum_range_one]
          simp only [pow_zero, mul_one, pow_one, r]
          field_simp [hlc]
          ring
        have hfr : f.eval r = 0 := by rw [hgh, Polynomial.eval_mul, hgr, zero_mul]
        exact hnoroot r hfr

private lemma sum_divisors_card_le (M : ℕ) (hM : 1 ≤ M) :
    ((∑ n ∈ Finset.Icc 1 M, n.divisors.card : ℕ) : ℝ) ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have hswap : (∑ n ∈ Finset.Icc 1 M, n.divisors.card) = ∑ k ∈ Finset.Icc 1 M, M / k := by
    have h1 : (∑ n ∈ Finset.Icc 1 M, n.divisors.card) =
        ∑ n ∈ Finset.Icc 1 M, ∑ _d ∈ n.divisors, (1 : ℕ) := by simp
    rw [h1, Finset.sum_sigma']
    have h2 : (∑ k ∈ Finset.Icc 1 M, M / k) =
        ∑ k ∈ Finset.Icc 1 M, ∑ _m ∈ Finset.Icc 1 (M / k), (1 : ℕ) := by simp
    rw [h2, Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => ⟨p.2, p.1 / p.2⟩)
      (fun q => ⟨q.1 * q.2, q.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hn1, hnM⟩, ⟨hdn, _⟩⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hdn_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
      exact ⟨⟨hd1, by omega⟩, ⟨Nat.div_pos hdn_le (by omega), Nat.div_le_div_right hnM⟩⟩
    · rintro ⟨k, m⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
      rcases hq with ⟨⟨hk1, hkM⟩, ⟨hm1, hmM⟩⟩
      have hkm_le : k * m ≤ M := (Nat.mul_le_mul_left k hmM).trans (Nat.mul_div_le M k)
      exact ⟨⟨Nat.mul_pos (by omega) (by omega), hkm_le⟩,
        ⟨dvd_mul_right k m, Nat.mul_ne_zero (by omega) (by omega)⟩⟩
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
      exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
    · rintro ⟨k, m⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
      exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m (by omega : 0 < k)))
    · rintro ⟨_, _⟩ _; rfl
  rw [hswap]
  have hharm : ∀ M' : ℕ, 1 ≤ M' →
      (∑ k ∈ Finset.Icc 1 M', (1 : ℝ) / (k : ℝ)) ≤ Real.log (M' : ℝ) + 1 := by
    intro M' hM'
    induction M' with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
        have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
        have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          have h1 : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
          rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
          have hrew : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hm1_pos.ne']; ring
          linarith
        linarith [ih hm]
  have hle_div : ((∑ k ∈ Finset.Icc 1 M, M / k : ℕ) : ℝ) ≤
      (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := by
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have h1 : ((M / k : ℕ) : ℝ) * (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_mul_le_self M k
    have h2 : ((M / k : ℕ) : ℝ) ≤ (M : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr h1
    linarith [show (M : ℝ) * (1 / (k : ℝ)) = (M : ℝ) / (k : ℝ) by ring]
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  calc ((∑ k ∈ Finset.Icc 1 M, M / k : ℕ) : ℝ)
      ≤ (M : ℝ) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) := hle_div
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := mul_le_mul_of_nonneg_left (hharm M hM) hM_nn

private noncomputable abbrev fpoly (d : ℤ) : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C (d : ℚ)

private lemma fpoly_natDegree (d : ℤ) : (fpoly d).natDegree = 2 := by
  dsimp only [fpoly]
  compute_degree!

private lemma fpoly_monic (d : ℤ) : (fpoly d).Monic := by
  dsimp only [fpoly]
  exact Polynomial.monic_X_pow_sub_C (d : ℚ) (by decide)

private lemma fpoly_ne_zero (d : ℤ) : fpoly d ≠ 0 := (fpoly_monic d).ne_zero

private abbrev QK (d : ℤ) := AdjoinRoot (fpoly d)

private lemma root_sq (d : ℤ) :
    AdjoinRoot.root (fpoly d) ^ 2 = AdjoinRoot.of (fpoly d) (d : ℚ) := by
  have hev := AdjoinRoot.eval₂_root (fpoly d)
  dsimp only [fpoly] at hev
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hev
  exact sub_eq_zero.mp hev

private lemma root_sq_int (d : ℤ) :
    AdjoinRoot.root (fpoly d) ^ 2 = (d : QK d) := by
  rw [root_sq, map_intCast]

private lemma root_isIntegral (d : ℤ) :
    IsIntegral ℤ (AdjoinRoot.root (fpoly d)) := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C d, Polynomial.monic_X_pow_sub_C d (by decide), ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
  rw [root_sq_int]
  simp

private lemma neg_root_eval_zero (d : ℤ) :
    Polynomial.eval₂ (Algebra.ofId ℚ (QK d)) (-AdjoinRoot.root (fpoly d)) (fpoly d) = 0 := by
  dsimp only [fpoly]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, even_two,
    Even.neg_pow]
  rw [root_sq]
  exact sub_self _

private noncomputable def conjK (d : ℤ) : QK d ≃ₐ[ℚ] QK d :=
  let f : QK d →ₐ[ℚ] QK d :=
    AdjoinRoot.liftAlgHom (fpoly d) (Algebra.ofId ℚ (QK d)) (-AdjoinRoot.root (fpoly d)) (neg_root_eval_zero d)
  AlgEquiv.ofAlgHom f f
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, AdjoinRoot.liftAlgHom_root, map_neg, neg_neg]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, AdjoinRoot.liftAlgHom_root, map_neg, neg_neg]))

private lemma conjK_root (d : ℤ) : conjK d (AdjoinRoot.root (fpoly d)) = -AdjoinRoot.root (fpoly d) := by
  unfold conjK
  exact AdjoinRoot.liftAlgHom_root (fpoly d) (Algebra.ofId ℚ (QK d)) (-AdjoinRoot.root (fpoly d)) (neg_root_eval_zero d)

private lemma conjK_invol (d : ℤ) (x : QK d) : conjK d (conjK d x) = x := by
  have h : (conjK d).trans (conjK d) = AlgEquiv.refl := by
    apply AlgEquiv.coe_toAlgHom_injective
    apply AdjoinRoot.algHom_ext
    simp [conjK_root]
  exact AlgEquiv.congr_fun h x

section WithFact

variable (d : ℤ) [Fact (Irreducible (fpoly d))]

private lemma of_eq_ratCast (q : ℚ) : AdjoinRoot.of (fpoly d) q = (q : QK d) := by
  simp

private lemma finrank_QK : Module.finrank ℚ (QK d) = 2 := by
  let pb := AdjoinRoot.powerBasis (fpoly_ne_zero d)
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, fpoly_natDegree]

private lemma basis_repr_QK (z : QK d) :
    ∃ u v : ℚ, z = (u : QK d) + (v : QK d) * AdjoinRoot.root (fpoly d) := by
  let pb := AdjoinRoot.powerBasis (fpoly_ne_zero d)
  have hdim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis_dim]
  let b : Module.Basis (Fin 2) ℚ (QK d) := pb.basis.reindex (finCongr hdim)
  have hb0 : b 0 = 1 := by simp [b, pb, PowerBasis.coe_basis]
  have hb1 : b 1 = AdjoinRoot.root (fpoly d) := by simp [b, pb, PowerBasis.coe_basis]
  refine ⟨b.repr z 0, b.repr z 1, ?_⟩
  have hsum := (b.sum_repr z).symm
  rw [Fin.sum_univ_two, hb0, hb1] at hsum
  simp only [Algebra.smul_def, mul_one] at hsum
  change z = AdjoinRoot.of (fpoly d) (b.repr z 0) +
      AdjoinRoot.of (fpoly d) (b.repr z 1) * AdjoinRoot.root (fpoly d) at hsum
  rw [of_eq_ratCast d, of_eq_ratCast d] at hsum
  exact hsum

private lemma root_not_rat (hd : d < 0) (u v : ℚ)
    (h : (u : QK d) + (v : QK d) * AdjoinRoot.root (fpoly d) = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hv0
    have hrt : AdjoinRoot.root (fpoly d) = ((-u / v : ℚ) : QK d) := by
      have hvK : (v : QK d) ≠ 0 := by exact_mod_cast hv0
      apply mul_left_cancel₀ hvK
      have h1 : (v : QK d) * ((-u / v : ℚ) : QK d) = -(u : QK d) := by
        push_cast
        field_simp [hvK]
      rw [h1]
      exact eq_neg_of_add_eq_zero_right h
    have hsq := root_sq_int d
    rw [hrt] at hsq
    have hq : (-u / v) ^ 2 = (d : ℚ) := by
      have hcast : ((((-u / v) ^ 2 : ℚ) : QK d)) = ((d : ℚ) : QK d) := by
        rw [Rat.cast_pow, hsq, Rat.cast_intCast]
      exact Rat.cast_injective hcast
    have hdq : (d : ℚ) < 0 := by exact_mod_cast hd
    nlinarith [sq_nonneg (-u / v)]
  subst hv
  simp only [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨Rat.cast_injective (by rw [h, Rat.cast_zero]), rfl⟩

private lemma leftMulMatrix_QK (u v : ℚ) :
    let pb := AdjoinRoot.powerBasis (fpoly_ne_zero d)
    let hdim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis_dim]
    let b : Module.Basis (Fin 2) ℚ (QK d) := pb.basis.reindex (finCongr hdim)
    Algebra.leftMulMatrix b ((u : QK d) + (v : QK d) * AdjoinRoot.root (fpoly d)) =
      !![u, (d : ℚ) * v; v, u] := by
  let pb := AdjoinRoot.powerBasis (fpoly_ne_zero d)
  have hdim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis_dim]
  let b : Module.Basis (Fin 2) ℚ (QK d) := pb.basis.reindex (finCongr hdim)
  set z : QK d := (u : QK d) + (v : QK d) * AdjoinRoot.root (fpoly d)
  have hb0 : b 0 = 1 := by simp [b, pb, PowerBasis.coe_basis]
  have hb1 : b 1 = AdjoinRoot.root (fpoly d) := by simp [b, pb, PowerBasis.coe_basis]
  have hcol : ∀ k : Fin 2, z * b k = ∑ l : Fin 2, (!![u, (d : ℚ) * v; v, u] l k) • b l := by
    intro k
    fin_cases k
    · change z * b 0 = _
      rw [hb0, Fin.sum_univ_two, hb0, hb1]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.smul_def, mul_one]
      change z = AdjoinRoot.of (fpoly d) u + AdjoinRoot.of (fpoly d) v * AdjoinRoot.root (fpoly d)
      rw [of_eq_ratCast d, of_eq_ratCast d]
    · change z * b 1 = _
      rw [hb1, Fin.sum_univ_two, hb0, hb1]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.smul_def, mul_one]
      change z * AdjoinRoot.root (fpoly d) =
        AdjoinRoot.of (fpoly d) ((d : ℚ) * v) + AdjoinRoot.of (fpoly d) u * AdjoinRoot.root (fpoly d)
      rw [of_eq_ratCast d, of_eq_ratCast d]
      dsimp only [z]
      calc ((u : QK d) + (v : QK d) * AdjoinRoot.root (fpoly d)) * AdjoinRoot.root (fpoly d)
          = (u : QK d) * AdjoinRoot.root (fpoly d) + (v : QK d) * AdjoinRoot.root (fpoly d) ^ 2 := by ring
        _ = (u : QK d) * AdjoinRoot.root (fpoly d) + (v : QK d) * (d : QK d) := by rw [root_sq_int]
        _ = (((d : ℚ) * v : ℚ) : QK d) + (u : QK d) * AdjoinRoot.root (fpoly d) := by push_cast; ring
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  change (b.repr (z * b j)) i = !![u, (d : ℚ) * v; v, u] i j
  rw [hcol j, map_sum]
  simp only [map_smul, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp

private lemma norm_QK_eq (u v : ℚ) :
    Algebra.norm ℚ ((u : QK d) + (v : QK d) * AdjoinRoot.root (fpoly d)) = u ^ 2 - (d : ℚ) * v ^ 2 := by
  let pb := AdjoinRoot.powerBasis (fpoly_ne_zero d)
  have hdim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis_dim]
  let b : Module.Basis (Fin 2) ℚ (QK d) := pb.basis.reindex (finCongr hdim)
  rw [Algebra.norm_eq_matrix_det b, leftMulMatrix_QK d u v, Matrix.det_fin_two]
  simp
  ring

private lemma trace_QK_eq (u v : ℚ) :
    Algebra.trace ℚ (QK d) ((u : QK d) + (v : QK d) * AdjoinRoot.root (fpoly d)) = 2 * u := by
  let pb := AdjoinRoot.powerBasis (fpoly_ne_zero d)
  have hdim : pb.dim = 2 := by simp [pb, AdjoinRoot.powerBasis_dim]
  let b : Module.Basis (Fin 2) ℚ (QK d) := pb.basis.reindex (finCongr hdim)
  rw [Algebra.trace_eq_matrix_trace b, leftMulMatrix_QK d u v, Matrix.trace_fin_two]
  simp
  ring

private lemma exists_two_mul_int (hd_sq : Squarefree d) (x : 𝓞 (QK d)) :
    ∃ a b : ℤ, (2 : QK d) * (x : QK d) = (a : QK d) + (b : QK d) * AdjoinRoot.root (fpoly d) := by
  obtain ⟨u, v, huv⟩ := basis_repr_QK d (x : QK d)
  have htr_int : IsIntegral ℤ (2 * u) := by
    rw [← trace_QK_eq d u v, ← huv]
    exact Algebra.isIntegral_trace x.2
  have hnm_int : IsIntegral ℤ (u ^ 2 - (d : ℚ) * v ^ 2) := by
    rw [← norm_QK_eq d u v, ← huv]
    exact Algebra.isIntegral_norm ℚ x.2
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr_int
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnm_int
  have ha' : (a : ℚ) = 2 * u := ha
  have hm' : (m : ℚ) = u ^ 2 - (d : ℚ) * v ^ 2 := hm
  have hdv2 : (d : ℚ) * (2 * v) ^ 2 = ((a ^ 2 - 4 * m : ℤ) : ℚ) := by
    push_cast
    rw [ha', hm']
    ring
  set q : ℚ := 2 * v
  have hq_den : q.den = 1 := by
    have hmul : (d : ℤ) * q.num ^ 2 = (a ^ 2 - 4 * m) * (q.den : ℤ) ^ 2 := by
      have hcast : (((d : ℤ) * q.num ^ 2 : ℤ) : ℚ) = (((a ^ 2 - 4 * m) * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
        push_cast
        have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := q.num_div_den.symm
        have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
        have h1 : (d : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (a ^ 2 - 4 * m : ℚ) := by
          rw [← hqeq]; exact_mod_cast hdv2
        field_simp [hden0] at h1
        linarith
      exact Int.cast_injective hcast
    have hdvd_nat : q.den ^ 2 ∣ d.natAbs * q.num.natAbs ^ 2 := by
      have hdvdZ : ((q.den : ℤ) ^ 2) ∣ (d : ℤ) * q.num ^ 2 := ⟨a ^ 2 - 4 * m, by linarith⟩
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvdZ
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.symm).pow 2 2
    have hdvd_d : q.den ^ 2 ∣ d.natAbs := hcop.dvd_of_dvd_mul_right hdvd_nat
    have hsq_nat : Squarefree d.natAbs := by
      intro n hn
      have hZ : ((n : ℤ) * (n : ℤ)) ∣ d := by
        have h1 : ((n * n : ℕ) : ℤ) ∣ (d.natAbs : ℤ) := Int.ofNat_dvd.mpr hn
        rw [Nat.cast_mul] at h1
        exact h1.trans Int.natAbs_dvd_self
      have hu : IsUnit (n : ℤ) := hd_sq (n : ℤ) hZ
      exact Nat.isUnit_iff.mpr (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
    have hunit : IsUnit q.den := hsq_nat q.den (by simpa [sq] using hdvd_d)
    exact Nat.isUnit_iff.mp hunit
  refine ⟨a, q.num, ?_⟩
  have hq_eq : (q.num : ℚ) = 2 * v := by
    have := q.num_div_den
    rw [hq_den] at this
    simpa [q] using this
  rw [huv]
  have hu2 : ((2 : QK d) * (u : QK d)) = (a : QK d) := by
    have : ((2 * u : ℚ) : QK d) = ((a : ℚ) : QK d) := by rw [ha']
    simpa using this
  have hv2 : ((2 : QK d) * (v : QK d)) = (q.num : QK d) := by
    have : ((2 * v : ℚ) : QK d) = ((q.num : ℚ) : QK d) := by rw [hq_eq]
    simpa using this
  calc (2 : QK d) * ((u : QK d) + (v : QK d) * AdjoinRoot.root (fpoly d))
      = (2 : QK d) * (u : QK d) + ((2 : QK d) * (v : QK d)) * AdjoinRoot.root (fpoly d) := by ring
    _ = (a : QK d) + (q.num : QK d) * AdjoinRoot.root (fpoly d) := by rw [hu2, hv2]

private lemma norm_int_eq_of_two_mul (x : 𝓞 (QK d)) (a b : ℤ)
    (h : (2 : QK d) * (x : QK d) = (a : QK d) + (b : QK d) * AdjoinRoot.root (fpoly d)) :
    4 * Algebra.norm ℤ x = a ^ 2 - d * b ^ 2 := by
  have hx : (x : QK d) = (((a : ℚ) / 2 : ℚ) : QK d) + (((b : ℚ) / 2 : ℚ) : QK d) * AdjoinRoot.root (fpoly d) := by
    apply mul_left_cancel₀ (show (2 : QK d) ≠ 0 by norm_num)
    rw [h]
    push_cast
    ring
  have hnormQ : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : QK d) :=
    Algebra.coe_norm_int x
  rw [hx, norm_QK_eq d] at hnormQ
  have hcast : ((4 * Algebra.norm ℤ x : ℤ) : ℚ) = ((a ^ 2 - d * b ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [hnormQ]
    ring
  exact Int.cast_injective hcast

private noncomputable def conjO : 𝓞 (QK d) ≃+* 𝓞 (QK d) :=
  { toFun := fun x => ⟨conjK d x.1, x.2.map ((conjK d).toAlgHom.restrictScalars ℤ)⟩
    invFun := fun x => ⟨conjK d x.1, x.2.map ((conjK d).toAlgHom.restrictScalars ℤ)⟩
    left_inv := fun x => Subtype.ext (conjK_invol d x.1)
    right_inv := fun x => Subtype.ext (conjK_invol d x.1)
    map_mul' := fun x y => Subtype.ext (map_mul (conjK d) x.1 y.1)
    map_add' := fun x y => Subtype.ext (map_add (conjK d) x.1 y.1) }

private lemma conjO_invol (x : 𝓞 (QK d)) : conjO d (conjO d x) = x :=
  Subtype.ext (conjK_invol d x.1)

private lemma ideal_map_conjO_eq_comap (I : Ideal (𝓞 (QK d))) :
    I.map (conjO d).toRingHom = I.comap (conjO d).toRingHom := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective (conjO d).toRingHom (conjO d).surjective]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change conjO d (conjO d y) ∈ I
    rw [conjO_invol d y]
    exact hy
  · intro hx
    exact ⟨conjO d x, hx, conjO_invol d x⟩

private lemma conjO_eq_self_of_norm_lt (hd_sq : Squarefree d) (hd_neg : d < 0)
    (x : 𝓞 (QK d)) (hlt : 4 * (Algebra.norm ℤ x).natAbs < d.natAbs) : conjO d x = x := by
  obtain ⟨a, b, hab⟩ := exists_two_mul_int d hd_sq x
  have hnm := norm_int_eq_of_two_mul d x a b hab
  have hdn : -d = (d.natAbs : ℤ) := by omega
  have hnm_pos : 4 * Algebra.norm ℤ x = a ^ 2 + (d.natAbs : ℤ) * b ^ 2 := by nlinarith
  have hnm_nn : 0 ≤ Algebra.norm ℤ x := by nlinarith
  have hnm_abs : ((Algebra.norm ℤ x).natAbs : ℤ) = Algebra.norm ℤ x := Int.natAbs_of_nonneg hnm_nn
  have hb0 : b = 0 := by
    by_contra hbne
    have hcases : b ≤ -1 ∨ 1 ≤ b := by omega
    have hb2 : 1 ≤ b ^ 2 := by rcases hcases with h | h <;> nlinarith
    have hltZ : 4 * Algebra.norm ℤ x < (d.natAbs : ℤ) := by
      have : (4 * (Algebra.norm ℤ x).natAbs : ℤ) < (d.natAbs : ℤ) := by exact_mod_cast hlt
      linarith
    nlinarith [sq_nonneg a]
  subst hb0
  simp only [Int.cast_zero, zero_mul, add_zero] at hab
  apply Subtype.ext
  change conjK d (x : QK d) = (x : QK d)
  apply mul_left_cancel₀ (show (2 : QK d) ≠ 0 by norm_num)
  have hmap := congrArg (conjK d) hab
  rw [map_mul, map_ofNat, map_intCast] at hmap
  rw [hmap, ← hab]

private lemma abs_discr_QK_le (hd_neg : d < 0) :
    (NumberField.discr (QK d)).natAbs ≤ 4 * d.natAbs := by
  let b := NumberField.RingOfIntegers.basis (QK d)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 (QK d))) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank,
      finrank_QK d]
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 (QK d)) ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let b2 : Module.Basis (Fin 2) ℤ (𝓞 (QK d)) := b.reindex e
  have hdiscr_eq : Algebra.discr ℤ b2 = NumberField.discr (QK d) :=
    NumberField.discr_eq_discr (QK d) b2
  let ω : 𝓞 (QK d) := ⟨AdjoinRoot.root (fpoly d), root_isIntegral d⟩
  let v : Fin 2 → 𝓞 (QK d) := ![1, ω]
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => b2.repr (v i) j
  have hv_eq : v = Matrix.mulVec (P.map (algebraMap ℤ (𝓞 (QK d)))) b2 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, P, Matrix.of_apply,
      ← Algebra.smul_def]
    exact (b2.sum_repr (v i)).symm
  have hdiscr_v : Algebra.discr ℤ v = P.det ^ 2 * Algebra.discr ℤ b2 := by
    rw [hv_eq]
    exact Algebra.discr_of_matrix_mulVec b2 P
  have hv_calc : Algebra.discr ℤ v = 4 * d := by
    rw [Algebra.discr_def, Matrix.det_fin_two]
    have htr : ∀ x : 𝓞 (QK d), ((Algebra.trace ℤ (𝓞 (QK d)) x : ℤ) : ℚ) =
        Algebra.trace ℚ (QK d) (x : QK d) := fun x => Algebra.coe_trace_int x
    have h00 : Algebra.trace ℤ (𝓞 (QK d)) (v 0 * v 0) = 2 := by
      apply Int.cast_injective (α := ℚ)
      rw [htr]
      change Algebra.trace ℚ (QK d) ((1 : QK d) * (1 : QK d)) = (2 : ℚ)
      have := trace_QK_eq d 1 0
      simpa using this
    have h01 : Algebra.trace ℤ (𝓞 (QK d)) (v 0 * v 1) = 0 := by
      apply Int.cast_injective (α := ℚ)
      rw [htr]
      change Algebra.trace ℚ (QK d) ((1 : QK d) * AdjoinRoot.root (fpoly d)) = (0 : ℚ)
      have := trace_QK_eq d 0 1
      simpa using this
    have h10 : Algebra.trace ℤ (𝓞 (QK d)) (v 1 * v 0) = 0 := by
      rw [mul_comm]; exact h01
    have h11 : Algebra.trace ℤ (𝓞 (QK d)) (v 1 * v 1) = 2 * d := by
      apply Int.cast_injective (α := ℚ)
      rw [htr]
      change Algebra.trace ℚ (QK d) (AdjoinRoot.root (fpoly d) * AdjoinRoot.root (fpoly d)) = ((2 * d : ℤ) : ℚ)
      rw [← sq, root_sq_int]
      have := trace_QK_eq d (d : ℚ) 0
      simpa using this
    simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, h00, h01, h10, h11]
    ring
  rw [hv_calc, hdiscr_eq] at hdiscr_v
  have hdvd : (NumberField.discr (QK d)).natAbs ∣ 4 * d.natAbs := by
    have hdvdZ : NumberField.discr (QK d) ∣ 4 * d := ⟨P.det ^ 2, by linarith⟩
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_mul] using h1
  exact Nat.le_of_dvd (by have : 0 < d.natAbs := Int.natAbs_pos.mpr (by omega); omega) hdvd

private lemma absNorm_span_nat (a : ℕ) : Ideal.absNorm (Ideal.span {(a : 𝓞 (QK d))}) = a ^ 2 := by
  rw [Ideal.absNorm_span_singleton]
  have hnm : ((Algebra.norm ℤ (a : 𝓞 (QK d)) : ℤ) : ℚ) = Algebra.norm ℚ (((a : 𝓞 (QK d)) : QK d)) :=
    Algebra.coe_norm_int (a : 𝓞 (QK d))
  have hcast : ((a : 𝓞 (QK d)) : QK d) = ((a : ℚ) : QK d) + ((0 : ℚ) : QK d) * AdjoinRoot.root (fpoly d) := by
    simp
  rw [hcast, norm_QK_eq d] at hnm
  have hZ : Algebra.norm ℤ (a : 𝓞 (QK d)) = (a : ℤ) * (a : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [hnm]
    push_cast
    ring
  rw [hZ, Int.natAbs_mul, Int.natAbs_natCast, sq]

private lemma card_ideals_absNorm_prime_pow (p k : ℕ) (hp : p.Prime) :
    Nat.card {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = p ^ k} ≤ k + 1 := by
  set S : Ideal (𝓞 (QK d)) := Ideal.span {(p : 𝓞 (QK d))}
  have hS_norm : Ideal.absNorm S = p ^ 2 := absNorm_span_nat d p
  have hS_ne : S ≠ ⊥ := by
    intro h0
    rw [h0, Ideal.absNorm_bot] at hS_norm
    have := pow_pos hp.pos 2
    omega
  set F : Multiset (Ideal (𝓞 (QK d))) := UniqueFactorizationMonoid.normalizedFactors S
  have hF_prod : F.prod = S := Ideal.prod_normalizedFactors_eq_self hS_ne
  have hF_prime : ∀ Q ∈ F, Prime Q := fun Q hQ => UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
  have hF_norm_ge : ∀ Q ∈ F, p ≤ Ideal.absNorm Q := by
    intro Q hQ
    have hQ_pr : Prime Q := hF_prime Q hQ
    have hQ_dvd : Q ∣ S := hF_prod ▸ Multiset.dvd_prod hQ
    have hQ_ne_top : Q ≠ ⊤ := hQ_pr.not_isUnit ∘ Ideal.isUnit_iff.mpr
    have hQ_gt1 : 1 < Ideal.absNorm Q := by
      have hne0 : Ideal.absNorm Q ≠ 0 := by
        rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact hQ_pr.ne_zero
      have hne1 : Ideal.absNorm Q ≠ 1 := by
        rw [ne_eq, Ideal.absNorm_eq_one_iff]; exact hQ_ne_top
      omega
    have hdvd_p2 : Ideal.absNorm Q ∣ p ^ 2 := by
      rw [← hS_norm]; exact map_dvd Ideal.absNorm hQ_dvd
    have hmin_dvd : (Ideal.absNorm Q).minFac ∣ p :=
      (Nat.minFac_prime (by omega)).dvd_of_dvd_pow ((Nat.minFac_dvd _).trans hdvd_p2)
    have hmin_eq : (Ideal.absNorm Q).minFac = p :=
      ((hp.dvd_iff_eq (Nat.minFac_prime (by omega)).ne_one).mp hmin_dvd).symm
    have hp_dvd : p ∣ Ideal.absNorm Q := hmin_eq ▸ Nat.minFac_dvd _
    exact Nat.le_of_dvd (by omega) hp_dvd
  have hF_card : F.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ F.card := by omega
    have hmult_prod : ∀ M : Multiset ℕ, (∀ n ∈ M, p ≤ n) → p ^ M.card ≤ M.prod := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hle
        rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
        exact Nat.mul_le_mul (hle a (Multiset.mem_cons_self a s))
          (ih fun n hn => hle n (Multiset.mem_cons_of_mem hn))
    have hprod_ge : p ^ F.card ≤ (F.map Ideal.absNorm).prod := by
      rw [← Multiset.card_map Ideal.absNorm F]
      refine hmult_prod _ fun n hn => ?_
      rcases Multiset.mem_map.mp hn with ⟨Q, hQ, rfl⟩
      exact hF_norm_ge Q hQ
    have hprod_eq : (F.map Ideal.absNorm).prod = p ^ 2 := by
      rw [← map_multiset_prod Ideal.absNorm F, hF_prod, hS_norm]
    have hp3 : p ^ 3 ≤ p ^ F.card := Nat.pow_le_pow_right hp.pos h3
    have : p ^ 3 ≤ p ^ 2 := (hp3.trans hprod_ge).trans hprod_eq.le
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hmem_F : ∀ (I : Ideal (𝓞 (QK d))), Ideal.absNorm I = p ^ k →
      ∀ Q ∈ UniqueFactorizationMonoid.normalizedFactors I, Q ∈ F := by
    intro I hI Q hQ
    have hI_ne : I ≠ ⊥ := by
      intro h0; rw [h0, Ideal.absNorm_bot] at hI; exact (pow_pos hp.pos k).ne' hI.symm
    have hQ_pr : Prime Q := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQ_dvd_I : Q ∣ I := (Ideal.prod_normalizedFactors_eq_self hI_ne) ▸ Multiset.dvd_prod hQ
    have hp_mem : (p : 𝓞 (QK d)) ∈ Q := by
      have hpk_mem : ((p ^ k : ℕ) : 𝓞 (QK d)) ∈ Q := by
        have h1 : Ideal.span {(Ideal.absNorm I : 𝓞 (QK d))} ≤ I := Ideal.span_singleton_absNorm_le I
        have h2 : I ≤ Q := Ideal.dvd_iff_le.mp hQ_dvd_I
        rw [hI] at h1
        exact h2 (h1 (Ideal.subset_span (Set.mem_singleton _)))
      have hQp : Q.IsPrime := Ideal.isPrime_of_prime hQ_pr
      rw [Nat.cast_pow] at hpk_mem
      exact hQp.mem_of_pow_mem k hpk_mem
    have hQ_dvd_S : Q ∣ S := Ideal.dvd_iff_le.mpr (Ideal.span_singleton_le_iff_mem Q |>.mpr hp_mem)
    rw [← hF_prod] at hQ_dvd_S
    obtain ⟨R, hR, hQR⟩ := hQ_pr.exists_mem_multiset_dvd hQ_dvd_S
    have hR_pr : Prime R := hF_prime R hR
    have hR_max : R.IsMaximal := (Ideal.isPrime_of_prime hR_pr).isMaximal hR_pr.ne_zero
    have hQ_max : Q.IsMaximal := (Ideal.isPrime_of_prime hQ_pr).isMaximal hQ_pr.ne_zero
    have hle : R ≤ Q := Ideal.dvd_iff_le.mp hQR
    have heq : Q = R := (hR_max.eq_of_le hQ_max.ne_top hle).symm
    exact heq ▸ hR
  have hF_ne0 : F ≠ 0 := by
    intro h0
    rw [h0, Multiset.prod_zero] at hF_prod
    have : Ideal.absNorm S = 1 := by rw [← hF_prod]; simp
    rw [hS_norm] at this
    have hp2 := hp.two_le
    nlinarith
  have hF_eq : (∃ P, P ∈ F ∧ ∀ Q ∈ F, Q = P) ∨
      (∃ P₁ P₂, P₁ ∈ F ∧ P₂ ∈ F ∧ P₁ ≠ P₂ ∧ F = {P₁, P₂}) := by
    obtain ⟨P₁, hP₁⟩ := Multiset.exists_mem_of_ne_zero hF_ne0
    obtain ⟨F', hF'⟩ := Multiset.exists_cons_of_mem hP₁
    by_cases hF'0 : F' = 0
    · rw [hF'0] at hF'
      left
      refine ⟨P₁, hP₁, fun Q hQ => ?_⟩
      rw [hF'] at hQ
      simpa using hQ
    · obtain ⟨P₂, hP₂⟩ := Multiset.exists_mem_of_ne_zero hF'0
      obtain ⟨F'', hF''⟩ := Multiset.exists_cons_of_mem hP₂
      have hF''0 : F'' = 0 := by
        rw [hF', hF'', Multiset.card_cons, Multiset.card_cons] at hF_card
        exact Multiset.card_eq_zero.mp (by omega)
      rw [hF''0] at hF''
      have hF12_eq : F = {P₁, P₂} := by rw [hF', hF'']; rfl
      by_cases h12 : P₁ = P₂
      · subst h12
        left
        refine ⟨P₁, hP₁, fun Q hQ => ?_⟩
        rw [hF12_eq] at hQ
        simp at hQ
        exact hQ
      · right
        refine ⟨P₁, P₂, hP₁, ?_, h12, hF12_eq⟩
        rw [hF12_eq]; simp
  rcases hF_eq with ⟨P, hPF, hP⟩ | ⟨P₁, P₂, hP₁F, hP₂F, h12, hF12⟩
  · let φ : {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = p ^ k} → Fin 1 := fun _ => 0
    have hinj : Function.Injective φ := by
      intro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ _
      have hI₁_ne : I₁ ≠ ⊥ := by intro h; rw [h, Ideal.absNorm_bot] at hI₁; exact (pow_pos hp.pos k).ne' hI₁.symm
      have hI₂_ne : I₂ ≠ ⊥ := by intro h; rw [h, Ideal.absNorm_bot] at hI₂; exact (pow_pos hp.pos k).ne' hI₂.symm
      have hrep : ∀ (I : Ideal (𝓞 (QK d))), I ≠ ⊥ → Ideal.absNorm I = p ^ k →
          I = P ^ (UniqueFactorizationMonoid.normalizedFactors I).card := by
        intro I hIne hIn
        have h1 := Ideal.prod_normalizedFactors_eq_self hIne
        have h2 : UniqueFactorizationMonoid.normalizedFactors I =
            Multiset.replicate (UniqueFactorizationMonoid.normalizedFactors I).card P := by
          rw [Multiset.eq_replicate]
          exact ⟨rfl, fun Q hQ => hP Q (hmem_F I hIn Q hQ)⟩
        rw [h2, Multiset.prod_replicate] at h1
        exact h1.symm
      have h1 := hrep I₁ hI₁_ne hI₁
      have h2 := hrep I₂ hI₂_ne hI₂
      have hP_gt1 : 1 < Ideal.absNorm P := by
        have := hF_norm_ge P hPF; have := hp.two_le; omega
      have hc_eq : (UniqueFactorizationMonoid.normalizedFactors I₁).card =
          (UniqueFactorizationMonoid.normalizedFactors I₂).card := by
        have hpow_eq : Ideal.absNorm P ^ (UniqueFactorizationMonoid.normalizedFactors I₁).card =
            Ideal.absNorm P ^ (UniqueFactorizationMonoid.normalizedFactors I₂).card := by
          rw [← map_pow, ← map_pow, ← h1, ← h2, hI₁, hI₂]
        exact Nat.pow_right_injective hP_gt1 hpow_eq
      apply Subtype.ext
      change I₁ = I₂
      rw [h1, h2, hc_eq]
    have hcard_le := Nat.card_le_card_of_injective φ hinj
    rw [Nat.card_fin] at hcard_le
    omega
  · have hprod12 : Ideal.absNorm P₁ * Ideal.absNorm P₂ = p ^ 2 := by
      have h1 : P₁ * P₂ = S := by rw [← hF_prod, hF12]; simp
      rw [← map_mul, h1, hS_norm]
    have hge1 : p ≤ Ideal.absNorm P₁ := hF_norm_ge P₁ hP₁F
    have hge2 : p ≤ Ideal.absNorm P₂ := hF_norm_ge P₂ hP₂F
    have hp_pos : 0 < p := hp.pos
    have hn1 : Ideal.absNorm P₁ = p := by nlinarith
    have hn2 : Ideal.absNorm P₂ = p := by nlinarith
    have hrep : ∀ (I : Ideal (𝓞 (QK d))), Ideal.absNorm I = p ^ k →
        I = P₁ ^ ((UniqueFactorizationMonoid.normalizedFactors I).count P₁) *
            P₂ ^ ((UniqueFactorizationMonoid.normalizedFactors I).count P₂) ∧
        (UniqueFactorizationMonoid.normalizedFactors I).count P₁ +
          (UniqueFactorizationMonoid.normalizedFactors I).count P₂ = k := by
      intro I hIn
      have hIne : I ≠ ⊥ := by intro h; rw [h, Ideal.absNorm_bot] at hIn; exact (pow_pos hp.pos k).ne' hIn.symm
      set M := UniqueFactorizationMonoid.normalizedFactors I
      have hM_eq : M = Multiset.replicate (M.count P₁) P₁ + Multiset.replicate (M.count P₂) P₂ := by
        ext Q
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        by_cases hQ1 : Q = P₁
        · subst hQ1; simp [Ne.symm h12]
        · by_cases hQ2 : Q = P₂
          · subst hQ2; simp [h12]
          · simp only [Ne.symm hQ1, Ne.symm hQ2, ↓reduceIte, add_zero]
            rw [Multiset.count_eq_zero]
            intro hQM
            have hQF := hmem_F I hIn Q hQM
            rw [hF12] at hQF
            simp [hQ1, hQ2] at hQF
      have hI_eq : I = P₁ ^ (M.count P₁) * P₂ ^ (M.count P₂) := by
        have h1 : M.prod = I := Ideal.prod_normalizedFactors_eq_self hIne
        rw [hM_eq, Multiset.prod_add, Multiset.prod_replicate, Multiset.prod_replicate] at h1
        exact h1.symm
      have hpow_eq : p ^ (M.count P₁ + M.count P₂) = p ^ k := by
        rw [pow_add, ← hIn, hI_eq, map_mul, map_pow, map_pow, hn1, hn2]
      exact ⟨hI_eq, Nat.pow_right_injective hp.one_lt hpow_eq⟩
    let φ : {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = p ^ k} → Fin (k + 1) :=
      fun I => ⟨(UniqueFactorizationMonoid.normalizedFactors I.1).count P₁, by
        have := (hrep I.1 I.2).2; omega⟩
    have hinj : Function.Injective φ := by
      intro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ hEq
      have ha : (UniqueFactorizationMonoid.normalizedFactors I₁).count P₁ =
          (UniqueFactorizationMonoid.normalizedFactors I₂).count P₁ := congrArg Fin.val hEq
      have hr1 := hrep I₁ hI₁
      have hr2 := hrep I₂ hI₂
      have hb : (UniqueFactorizationMonoid.normalizedFactors I₁).count P₂ =
          (UniqueFactorizationMonoid.normalizedFactors I₂).count P₂ := by omega
      apply Subtype.ext
      change I₁ = I₂
      rw [hr1.1, hr2.1, ha, hb]
    have hcard_le := Nat.card_le_card_of_injective φ hinj
    rw [Nat.card_fin] at hcard_le
    exact hcard_le

private lemma card_ideals_absNorm_eq_le (n : ℕ) :
    1 ≤ n → Nat.card {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n} ≤ n.divisors.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases h1 : n = 1
    · subst h1
      have hsub : Subsingleton {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = 1} := by
        constructor
        intro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩
        rw [Ideal.absNorm_eq_one_iff] at hI₁ hI₂
        exact Subtype.ext (hI₁.trans hI₂.symm)
      let φ : {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = 1} → Fin 1 := fun _ => 0
      have hinj : Function.Injective φ := fun a b _ => hsub.elim a b
      have hle := Nat.card_le_card_of_injective φ hinj
      rw [Nat.card_fin] at hle
      simpa only [Nat.divisors_one, Finset.card_singleton] using hle
    · set p : ℕ := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hn0 : n ≠ 0 := by omega
      set k : ℕ := n.factorization p
      have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp hn0 (Nat.minFac_dvd n)
      set m : ℕ := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 => hn0 (by rw [← hmul, hm0, mul_zero])
      have hcop : Nat.Coprime (p ^ k) m := by
        refine Nat.Coprime.pow_left k ?_
        rw [hp.coprime_iff_not_dvd]
        intro hpm
        have hpk1 : p ^ (k + 1) ∣ n := by
          rw [pow_succ, ← hmul]
          exact Nat.mul_dvd_mul_left (p ^ k) hpm
        have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hn0).mp hpk1
        omega
      have hdiv_card : n.divisors.card = (p ^ k).divisors.card * m.divisors.card := by
        rw [← hmul]
        exact Nat.Coprime.card_divisors_mul hcop
      have hpk_div : (p ^ k).divisors.card = k + 1 := by
        rw [Nat.divisors_prime_pow hp]; simp
      have hsplit_I : ∀ I : Ideal (𝓞 (QK d)), Ideal.absNorm I = n →
          I = (I ⊔ Ideal.span {((p ^ k : ℕ) : 𝓞 (QK d))}) * (I ⊔ Ideal.span {(m : 𝓞 (QK d))}) ∧
          Ideal.absNorm (I ⊔ Ideal.span {((p ^ k : ℕ) : 𝓞 (QK d))}) = p ^ k ∧
          Ideal.absNorm (I ⊔ Ideal.span {(m : 𝓞 (QK d))}) = m := by
        intro I hI
        set I₁ := I ⊔ Ideal.span {((p ^ k : ℕ) : 𝓞 (QK d))}
        set I₂ := I ⊔ Ideal.span {(m : 𝓞 (QK d))}
        have hcop_I : IsCoprime I₁ I₂ := by
          rw [Ideal.isCoprime_iff_sup_eq]
          have hbez := Nat.gcd_eq_gcd_ab (p ^ k) m
          rw [hcop.gcd_eq_one] at hbez
          rw [eq_top_iff_one]
          have h1 : (((p ^ k : ℕ) : ℤ) * (Nat.gcdA (p ^ k) m) +
              (m : ℤ) * (Nat.gcdB (p ^ k) m) : 𝓞 (QK d)) = 1 := by
            have hcast : ((((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) m +
                (m : ℤ) * Nat.gcdB (p ^ k) m : ℤ) : 𝓞 (QK d)) = ((1 : ℤ) : 𝓞 (QK d)) := by
              rw [← hbez]; simp
            simpa using hcast
          rw [← h1]
          refine Ideal.add_mem _ ?_ ?_
          · refine Ideal.mem_sup_left (Ideal.mem_sup_right ?_)
            rw [Ideal.mem_span_singleton]
            exact ⟨(Nat.gcdA (p ^ k) m : 𝓞 (QK d)), by push_cast; rfl⟩
          · refine Ideal.mem_sup_right (Ideal.mem_sup_right ?_)
            rw [Ideal.mem_span_singleton]
            exact ⟨(Nat.gcdB (p ^ k) m : 𝓞 (QK d)), by push_cast; rfl⟩
        have hmul_eq : I₁ * I₂ = I := by
          apply le_antisymm
          · have h1 : I₁ * I₂ ≤ I ⊔ Ideal.span {((p ^ k : ℕ) : 𝓞 (QK d))} * Ideal.span {(m : 𝓞 (QK d))} := by
              dsimp only [I₁, I₂]
              rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
              refine sup_le (sup_le (le_sup_of_le_left Ideal.mul_le_right)
                (le_sup_of_le_left Ideal.mul_le_left))
                (sup_le (le_sup_of_le_left Ideal.mul_le_right) le_sup_right)
            have h2 : Ideal.span {((p ^ k : ℕ) : 𝓞 (QK d))} * Ideal.span {(m : 𝓞 (QK d))} ≤ I := by
              rw [Ideal.span_singleton_mul_span_singleton, ← Nat.cast_mul, hmul, ← hI]
              exact Ideal.span_singleton_absNorm_le I
            exact h1.trans (sup_le le_rfl h2)
          · rw [Ideal.mul_eq_inf_of_isCoprime hcop_I]
            exact le_inf le_sup_left le_sup_left
        have hprod_n : Ideal.absNorm I₁ * Ideal.absNorm I₂ = p ^ k * m := by
          rw [← map_mul, hmul_eq, hI, hmul]
        have hd1 : Ideal.absNorm I₁ ∣ (p ^ k) ^ 2 := by
          rw [← absNorm_span_nat d (p ^ k)]
          exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr le_sup_right)
        have hd2 : Ideal.absNorm I₂ ∣ m ^ 2 := by
          rw [← absNorm_span_nat d m]
          exact map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr le_sup_right)
        have hcop_norm1 : Nat.Coprime (Ideal.absNorm I₁) m :=
          ((hcop.pow_left 2).coprime_dvd_left hd1)
        have hcop_norm2 : Nat.Coprime (p ^ k) (Ideal.absNorm I₂) :=
          ((hcop.pow_right 2).coprime_dvd_right hd2)
        have hd1_pk : Ideal.absNorm I₁ ∣ p ^ k := by
          have : Ideal.absNorm I₁ ∣ p ^ k * m := ⟨Ideal.absNorm I₂, hprod_n.symm⟩
          exact hcop_norm1.dvd_of_dvd_mul_right this
        have hd2_m : Ideal.absNorm I₂ ∣ m := by
          have : Ideal.absNorm I₂ ∣ p ^ k * m := ⟨Ideal.absNorm I₁, by linarith⟩
          exact hcop_norm2.symm.dvd_of_dvd_mul_left this
        have hpos1 : 0 < Ideal.absNorm I₁ := Nat.pos_of_dvd_of_pos hd1_pk (pow_pos hp.pos k)
        have hpos2 : 0 < Ideal.absNorm I₂ := Nat.pos_of_dvd_of_pos hd2_m (by omega)
        have hle1 : Ideal.absNorm I₁ ≤ p ^ k := Nat.le_of_dvd (pow_pos hp.pos k) hd1_pk
        have hle2 : Ideal.absNorm I₂ ≤ m := Nat.le_of_dvd (by omega) hd2_m
        have heq1 : Ideal.absNorm I₁ = p ^ k := by nlinarith
        have heq2 : Ideal.absNorm I₂ = m := by nlinarith
        exact ⟨hmul_eq.symm, heq1, heq2⟩
      let ψ : {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n} →
          {J : Ideal (𝓞 (QK d)) // Ideal.absNorm J = p ^ k} ×
          {L : Ideal (𝓞 (QK d)) // Ideal.absNorm L = m} :=
        fun I => (⟨I.1 ⊔ Ideal.span {((p ^ k : ℕ) : 𝓞 (QK d))}, (hsplit_I I.1 I.2).2.1⟩,
                  ⟨I.1 ⊔ Ideal.span {(m : 𝓞 (QK d))}, (hsplit_I I.1 I.2).2.2⟩)
      have hψ_inj : Function.Injective ψ := by
        intro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ hEq
        have h1 := congrArg (fun x => x.1.1) hEq
        have h2 := congrArg (fun x => x.2.1) hEq
        dsimp only [ψ] at h1 h2
        apply Subtype.ext
        change I₁ = I₂
        rw [(hsplit_I I₁ hI₁).1, (hsplit_I I₂ hI₂).1, h1, h2]
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        nlinarith
      have hcard_pk := card_ideals_absNorm_prime_pow d p k hp
      have hcard_m := ih m hm_lt hm1
      have : Finite {J : Ideal (𝓞 (QK d)) // Ideal.absNorm J = p ^ k} :=
        (Ideal.finite_setOfPred_absNorm_eq (p ^ k)).to_subtype
      have : Finite {L : Ideal (𝓞 (QK d)) // Ideal.absNorm L = m} :=
        (Ideal.finite_setOfPred_absNorm_eq m).to_subtype
      have hcard_le := Nat.card_le_card_of_injective ψ hψ_inj
      rw [Nat.card_prod] at hcard_le
      rw [hdiv_card, hpk_div]
      exact hcard_le.trans (Nat.mul_le_mul hcard_pk hcard_m)

private lemma classNumber_QK_le (hd_neg : d < 0) :
    (NumberField.classNumber (QK d) : ℝ) ≤
      6 * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d.natAbs : ℝ) + 1) := by
  set M : ℕ := Nat.floor (2 * Real.sqrt (d.natAbs : ℝ))
  have hd_pos_nat : 1 ≤ d.natAbs := Int.natAbs_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d.natAbs : ℝ) := by exact_mod_cast hd_pos_nat
  have hd_ge1 : (1 : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hd_pos_nat
  have hM1 : 1 ≤ M := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (d.natAbs : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hd_ge1
    have h2 : ((1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d.natAbs : ℝ) := by push_cast; linarith
    exact Nat.le_floor h2
  have hMink_le :
      (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces (QK d) *
        (((Module.finrank ℚ (QK d)).factorial : ℝ) / (Module.finrank ℚ (QK d) : ℝ) ^ Module.finrank ℚ (QK d) *
          Real.sqrt |(NumberField.discr (QK d) : ℝ)|) ≤ 2 * Real.sqrt (d.natAbs : ℝ) := by
    have hfr : Module.finrank ℚ (QK d) = 2 := finrank_QK d
    have hnr := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank (QK d)
    have hnc : NumberField.InfinitePlace.nrComplexPlaces (QK d) ≤ 1 := by omega
    have hpi_gt2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
    have h4pi_ge1 : (1 : ℝ) ≤ 4 / Real.pi := (one_le_div (by positivity)).mpr hpi_lt4.le
    have h4pi_le2 : 4 / Real.pi ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hpow_le : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces (QK d) ≤ 2 := by
      calc (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces (QK d)
          ≤ (4 / Real.pi) ^ 1 := pow_le_pow_right₀ h4pi_ge1 hnc
        _ = 4 / Real.pi := pow_one _
        _ ≤ 2 := h4pi_le2
    have hdiscr_le : |(NumberField.discr (QK d) : ℝ)| ≤ 4 * (d.natAbs : ℝ) := by
      have h1 : (NumberField.discr (QK d)).natAbs ≤ 4 * d.natAbs := abs_discr_QK_le d hd_neg
      have h2 : |(NumberField.discr (QK d) : ℝ)| = ((NumberField.discr (QK d)).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [h2]
      exact_mod_cast h1
    have hsqrt_le : Real.sqrt |(NumberField.discr (QK d) : ℝ)| ≤ 2 * Real.sqrt (d.natAbs : ℝ) := by
      calc Real.sqrt |(NumberField.discr (QK d) : ℝ)|
          ≤ Real.sqrt (4 * (d.natAbs : ℝ)) := Real.sqrt_le_sqrt hdiscr_le
        _ = Real.sqrt 4 * Real.sqrt (d.natAbs : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (d.natAbs : ℝ) := by
              rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hfr]
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ (2 : ℕ) = 1 / 2 := by norm_num
    rw [hfac]
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt |(NumberField.discr (QK d) : ℝ)| := by positivity
    calc (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces (QK d) *
          ((1 / 2 : ℝ) * Real.sqrt |(NumberField.discr (QK d) : ℝ)|)
        ≤ 2 * ((1 / 2 : ℝ) * Real.sqrt |(NumberField.discr (QK d) : ℝ)|) :=
          mul_le_mul_of_nonneg_right hpow_le hnn1
      _ = Real.sqrt |(NumberField.discr (QK d) : ℝ)| := by ring
      _ ≤ 2 * Real.sqrt (d.natAbs : ℝ) := hsqrt_le
  have hrep_M : ∀ C : ClassGroup (𝓞 (QK d)),
      ∃ n ∈ Finset.Icc 1 M, ∃ I : {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n},
        ∃ hI : I.1 ∈ (Ideal (𝓞 (QK d)))⁰, ClassGroup.mk0 ⟨I.1, hI⟩ = C := by
    intro C
    obtain ⟨I, hIC, hInorm⟩ := NumberField.exists_ideal_in_class_of_norm_le C
    have hle_real : (Ideal.absNorm (I : Ideal (𝓞 (QK d))) : ℝ) ≤ 2 * Real.sqrt (d.natAbs : ℝ) :=
      hInorm.trans hMink_le
    have hle_M : Ideal.absNorm (I : Ideal (𝓞 (QK d))) ≤ M := Nat.le_floor hle_real
    have hpos_I : 1 ≤ Ideal.absNorm (I : Ideal (𝓞 (QK d))) := by
      have hne : Ideal.absNorm (I : Ideal (𝓞 (QK d))) ≠ 0 :=
        Ideal.absNorm_ne_zero_of_nonZeroDivisors I
      omega
    exact ⟨Ideal.absNorm (I : Ideal (𝓞 (QK d))), Finset.mem_Icc.mpr ⟨hpos_I, hle_M⟩,
      ⟨I.1, rfl⟩, I.2, hIC⟩
  set Dom := Σ n : Finset.Icc 1 M, {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n.1}
  have : ∀ n : Finset.Icc 1 M, Finite {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n.1} :=
    fun n => (Ideal.finite_setOfPred_absNorm_eq n.1).to_subtype
  have : Finite Dom := inferInstance
  let f : Dom → ClassGroup (𝓞 (QK d)) := fun x =>
    if hI : x.2.1 ∈ (Ideal (𝓞 (QK d)))⁰ then ClassGroup.mk0 ⟨x.2.1, hI⟩ else 1
  have hf_surj : Function.Surjective f := by
    intro C
    obtain ⟨n, hn, I, hI, hIC⟩ := hrep_M C
    refine ⟨⟨⟨n, hn⟩, I⟩, ?_⟩
    dsimp only [f]
    rw [dif_pos hI]
    exact hIC
  have hcl_le_nat : NumberField.classNumber (QK d) ≤ ∑ n ∈ Finset.Icc 1 M, n.divisors.card := by
    have h1 : Nat.card (ClassGroup (𝓞 (QK d))) ≤ Nat.card Dom :=
      Nat.card_le_card_of_surjective f hf_surj
    have h2 : Nat.card Dom = ∑ n : Finset.Icc 1 M, Nat.card {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n.1} := by
      rw [Nat.card_sigma]
    have h3 : NumberField.classNumber (QK d) = Nat.card (ClassGroup (𝓞 (QK d))) := by
      rw [NumberField.classNumber, Nat.card_eq_fintype_card]
    rw [h3]
    calc Nat.card (ClassGroup (𝓞 (QK d)))
        ≤ Nat.card Dom := h1
      _ = ∑ n : Finset.Icc 1 M, Nat.card {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n.1} := h2
      _ = ∑ n ∈ Finset.Icc 1 M, Nat.card {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n} :=
          Finset.sum_coe_sort (Finset.Icc 1 M) (fun n => Nat.card {I : Ideal (𝓞 (QK d)) // Ideal.absNorm I = n})
      _ ≤ ∑ n ∈ Finset.Icc 1 M, n.divisors.card :=
          Finset.sum_le_sum fun n hn => card_ideals_absNorm_eq_le d n (Finset.mem_Icc.mp hn).1
  have hM_le : (M : ℝ) ≤ 2 * Real.sqrt (d.natAbs : ℝ) := Nat.floor_le (by positivity)
  have hsqrt_eq : Real.sqrt (d.natAbs : ℝ) = (d.natAbs : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
  have hlogM_le : Real.log (M : ℝ) + 1 ≤ 3 * (Real.log (d.natAbs : ℝ) + 1) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have h1 : Real.log (M : ℝ) ≤ Real.log (2 * Real.sqrt (d.natAbs : ℝ)) :=
      Real.log_le_log hM_pos hM_le
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hd_pos).ne', Real.log_sqrt hd_pos.le] at h1
    have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hld_nn : 0 ≤ Real.log (d.natAbs : ℝ) := Real.log_nonneg hd_ge1
    linarith
  calc (NumberField.classNumber (QK d) : ℝ)
      ≤ ((∑ n ∈ Finset.Icc 1 M, n.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcl_le_nat
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) := sum_divisors_card_le M hM1
    _ ≤ (2 * Real.sqrt (d.natAbs : ℝ)) * (3 * (Real.log (d.natAbs : ℝ) + 1)) := by
          have hnn : 0 ≤ Real.log (M : ℝ) + 1 := by
            have := Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ)); linarith
          exact mul_le_mul hM_le hlogM_le hnn (by positivity)
    _ = 6 * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d.natAbs : ℝ) + 1) := by rw [hsqrt_eq]; ring

private lemma exists_split_prime_ideal (hd_sq : Squarefree d) (hd_neg : d < 0)
    (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (hndvd : ¬ ((p : ℤ) ∣ d))
    (a : ZMod p) (ha : a ^ 2 = (d : ZMod p)) :
    ∃ P : Ideal (𝓞 (QK d)),
      P.IsMaximal ∧
      Ideal.absNorm P = p ∧
      P ≠ P.map (conjO d).toRingHom ∧
      P * P.map (conjO d).toRingHom = Ideal.span {(p : 𝓞 (QK d))} := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hdvd
    omega
  have huniq : ∀ x : 𝓞 (QK d), ∃! ab : ℤ × ℤ,
      (2 : QK d) * (x : QK d) = (ab.1 : QK d) + (ab.2 : QK d) * AdjoinRoot.root (fpoly d) := by
    intro x
    obtain ⟨u, v, huv⟩ := exists_two_mul_int d hd_sq x
    refine ⟨(u, v), huv, ?_⟩
    rintro ⟨u', v'⟩ huv'
    dsimp only at huv'
    have hsub : (((u' - u : ℤ) : ℚ) : QK d) + (((v' - v : ℤ) : ℚ) : QK d) * AdjoinRoot.root (fpoly d) = 0 := by
      push_cast
      linear_combination huv - huv'
    have h0 := root_not_rat d hd_neg ((u' - u : ℤ) : ℚ) ((v' - v : ℤ) : ℚ) hsub
    have hu : u' = u := by
      have : (u' - u : ℤ) = 0 := Int.cast_injective (α := ℚ) (by simpa using h0.1)
      omega
    have hv : v' = v := by
      have : (v' - v : ℤ) = 0 := Int.cast_injective (α := ℚ) (by simpa using h0.2)
      omega
    exact Prod.ext hu hv
  choose coeff hcoeff hcoeff_uniq using huniq
  have hcoeff_one : coeff 1 = (2, 0) := by
    symm
    exact hcoeff_uniq 1 (2, 0) (by simp)
  have hcoeff_add : ∀ x y : 𝓞 (QK d),
      coeff (x + y) = ((coeff x).1 + (coeff y).1, (coeff x).2 + (coeff y).2) := by
    intro x y
    symm
    refine hcoeff_uniq (x + y) _ ?_
    have hx := hcoeff x
    have hy := hcoeff y
    dsimp only at hx hy ⊢
    push_cast
    linear_combination hx + hy
  have hcoeff_mul : ∀ x y : 𝓞 (QK d),
      2 * (coeff (x * y)).1 = (coeff x).1 * (coeff y).1 + d * (coeff x).2 * (coeff y).2 ∧
      2 * (coeff (x * y)).2 = (coeff x).1 * (coeff y).2 + (coeff x).2 * (coeff y).1 := by
    intro x y
    have hx := hcoeff x
    have hy := hcoeff y
    have hxy := hcoeff (x * y)
    dsimp only at hx hy hxy
    have hmul : (2 : QK d) * ((2 : QK d) * ((x * y : 𝓞 (QK d)) : QK d)) =
        (((coeff x).1 * (coeff y).1 + d * (coeff x).2 * (coeff y).2 : ℤ) : QK d) +
        (((coeff x).1 * (coeff y).2 + (coeff x).2 * (coeff y).1 : ℤ) : QK d) *
          AdjoinRoot.root (fpoly d) := by
      have hcast : ((x * y : 𝓞 (QK d)) : QK d) = (x : QK d) * (y : QK d) := rfl
      rw [hcast]
      have h1 : (2 : QK d) * ((2 : QK d) * ((x : QK d) * (y : QK d))) =
          ((2 : QK d) * (x : QK d)) * ((2 : QK d) * (y : QK d)) := by ring
      rw [h1, hx, hy]
      have h2 : (((coeff x).1 : QK d) + ((coeff x).2 : QK d) * AdjoinRoot.root (fpoly d)) *
          (((coeff y).1 : QK d) + ((coeff y).2 : QK d) * AdjoinRoot.root (fpoly d)) =
          ((coeff x).1 : QK d) * ((coeff y).1 : QK d) +
          ((coeff x).2 : QK d) * ((coeff y).2 : QK d) * AdjoinRoot.root (fpoly d) ^ 2 +
          (((coeff x).1 : QK d) * ((coeff y).2 : QK d) + ((coeff x).2 : QK d) * ((coeff y).1 : QK d)) *
            AdjoinRoot.root (fpoly d) := by ring
      rw [h2, root_sq_int]
      push_cast
      ring
    have hmul2 : (2 : QK d) * ((2 : QK d) * ((x * y : 𝓞 (QK d)) : QK d)) =
        (((2 * (coeff (x * y)).1 : ℤ) : QK d)) +
        (((2 * (coeff (x * y)).2 : ℤ) : QK d)) * AdjoinRoot.root (fpoly d) := by
      rw [hxy]; push_cast; ring
    have hdiff :
        (((2 * (coeff (x * y)).1 - ((coeff x).1 * (coeff y).1 + d * (coeff x).2 * (coeff y).2) : ℤ) : ℚ) : QK d) +
        (((2 * (coeff (x * y)).2 - ((coeff x).1 * (coeff y).2 + (coeff x).2 * (coeff y).1) : ℤ) : ℚ) : QK d) *
          AdjoinRoot.root (fpoly d) = 0 := by
      have hsub : (((2 * (coeff (x * y)).1 : ℤ) : QK d) -
            (((coeff x).1 * (coeff y).1 + d * (coeff x).2 * (coeff y).2 : ℤ) : QK d)) +
          ((((2 * (coeff (x * y)).2 : ℤ) : QK d) -
            (((coeff x).1 * (coeff y).2 + (coeff x).2 * (coeff y).1 : ℤ) : QK d)) *
            AdjoinRoot.root (fpoly d)) = 0 := by
        linear_combination hmul - hmul2
      simpa [Int.cast_sub, Rat.cast_intCast] using hsub
    have h0 := root_not_rat d hd_neg _ _ hdiff
    constructor
    · have : (2 * (coeff (x * y)).1 - ((coeff x).1 * (coeff y).1 + d * (coeff x).2 * (coeff y).2) : ℤ) = 0 :=
        Int.cast_injective (α := ℚ) (by simpa using h0.1)
      omega
    · have : (2 * (coeff (x * y)).2 - ((coeff x).1 * (coeff y).2 + (coeff x).2 * (coeff y).1) : ℤ) = 0 :=
        Int.cast_injective (α := ℚ) (by simpa using h0.2)
      omega
  let φ : 𝓞 (QK d) →+* ZMod p :=
    { toFun := fun x => (((coeff x).1 : ZMod p) + ((coeff x).2 : ZMod p) * a) * (2 : ZMod p)⁻¹
      map_one' := by
        rw [hcoeff_one]
        simp [mul_inv_cancel₀ h2ne]
      map_mul' := fun x y => by
        have hm := hcoeff_mul x y
        have hm1 : (2 : ZMod p) * ((coeff (x * y)).1 : ZMod p) =
            ((coeff x).1 : ZMod p) * ((coeff y).1 : ZMod p) +
            (d : ZMod p) * ((coeff x).2 : ZMod p) * ((coeff y).2 : ZMod p) := by
          have := congrArg (Int.cast (R := ZMod p)) hm.1
          push_cast at this
          exact this
        have hm2 : (2 : ZMod p) * ((coeff (x * y)).2 : ZMod p) =
            ((coeff x).1 : ZMod p) * ((coeff y).2 : ZMod p) +
            ((coeff x).2 : ZMod p) * ((coeff y).1 : ZMod p) := by
          have := congrArg (Int.cast (R := ZMod p)) hm.2
          push_cast at this
          exact this
        apply mul_left_cancel₀ (pow_ne_zero 2 h2ne)
        have hlhs : (2 : ZMod p) ^ 2 *
            ((((coeff (x * y)).1 : ZMod p) + ((coeff (x * y)).2 : ZMod p) * a) * (2 : ZMod p)⁻¹) =
            (2 : ZMod p) * (((coeff (x * y)).1 : ZMod p) + ((coeff (x * y)).2 : ZMod p) * a) := by
          have hc : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          calc (2 : ZMod p) ^ 2 * ((((coeff (x * y)).1 : ZMod p) + ((coeff (x * y)).2 : ZMod p) * a) * (2 : ZMod p)⁻¹)
              = (2 : ZMod p) * (((coeff (x * y)).1 : ZMod p) + ((coeff (x * y)).2 : ZMod p) * a) *
                  ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
            _ = (2 : ZMod p) * (((coeff (x * y)).1 : ZMod p) + ((coeff (x * y)).2 : ZMod p) * a) := by rw [hc, mul_one]
        have hrhs : (2 : ZMod p) ^ 2 *
            (((((coeff x).1 : ZMod p) + ((coeff x).2 : ZMod p) * a) * (2 : ZMod p)⁻¹) *
             ((((coeff y).1 : ZMod p) + ((coeff y).2 : ZMod p) * a) * (2 : ZMod p)⁻¹)) =
            (((coeff x).1 : ZMod p) + ((coeff x).2 : ZMod p) * a) *
            (((coeff y).1 : ZMod p) + ((coeff y).2 : ZMod p) * a) := by
          have hc : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          calc _ = (((coeff x).1 : ZMod p) + ((coeff x).2 : ZMod p) * a) *
                   (((coeff y).1 : ZMod p) + ((coeff y).2 : ZMod p) * a) *
                   ((2 : ZMod p) * (2 : ZMod p)⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
            _ = _ := by rw [hc]; ring
        rw [hlhs, hrhs]
        calc (2 : ZMod p) * (((coeff (x * y)).1 : ZMod p) + ((coeff (x * y)).2 : ZMod p) * a)
            = (2 : ZMod p) * ((coeff (x * y)).1 : ZMod p) + ((2 : ZMod p) * ((coeff (x * y)).2 : ZMod p)) * a := by ring
          _ = (((coeff x).1 : ZMod p) * ((coeff y).1 : ZMod p) + (d : ZMod p) * ((coeff x).2 : ZMod p) * ((coeff y).2 : ZMod p)) +
              (((coeff x).1 : ZMod p) * ((coeff y).2 : ZMod p) + ((coeff x).2 : ZMod p) * ((coeff y).1 : ZMod p)) * a := by
                rw [hm1, hm2]
          _ = (((coeff x).1 : ZMod p) + ((coeff x).2 : ZMod p) * a) *
              (((coeff y).1 : ZMod p) + ((coeff y).2 : ZMod p) * a) := by
                rw [← ha]; ring
      map_zero' := by
        have h0 : coeff 0 = (0, 0) := by symm; exact hcoeff_uniq 0 (0, 0) (by simp)
        rw [h0]; simp
      map_add' := fun x y => by
        rw [hcoeff_add]
        push_cast
        ring }
  have hφ_surj : Function.Surjective φ := by
    intro y
    refine ⟨((y.val : ℕ) : 𝓞 (QK d)), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  set P : Ideal (𝓞 (QK d)) := RingHom.ker φ
  have hP_max : P.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hφ_surj
  have hP_norm : Ideal.absNorm P = p := by
    have heq : (𝓞 (QK d) ⧸ P) ≃+* ZMod p := RingHom.quotientKerEquivOfSurjective hφ_surj
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr heq.toEquiv, Nat.card_zmod]
  set Q : Ideal (𝓞 (QK d)) := P.map (conjO d).toRingHom
  have hQ_max : Q.IsMaximal := by
    rw [show Q = P.comap (conjO d).toRingHom from ideal_map_conjO_eq_comap d P]
    exact Ideal.comap_isMaximal_of_surjective (conjO d).toRingHom (conjO d).surjective
  have hQ_norm : Ideal.absNorm Q = p := by
    have heq : (𝓞 (QK d) ⧸ P) ≃+* (𝓞 (QK d) ⧸ Q) :=
      Ideal.quotientEquiv P Q (conjO d) rfl
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, ← Nat.card_congr heq.toEquiv,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hP_norm]
  have hP_ne_Q : P ≠ Q := by
    let ω : 𝓞 (QK d) := ⟨AdjoinRoot.root (fpoly d), root_isIntegral d⟩
    let z : 𝓞 (QK d) := ω - (a.val : 𝓞 (QK d))
    have hcz : coeff z = (-2 * (a.val : ℤ), 2) := by
      symm
      refine hcoeff_uniq z _ ?_
      change (2 : QK d) * (AdjoinRoot.root (fpoly d) - (a.val : QK d)) = _
      push_cast
      ring
    have hzP : z ∈ P := by
      rw [RingHom.mem_ker]
      change (((coeff z).1 : ZMod p) + ((coeff z).2 : ZMod p) * a) * (2 : ZMod p)⁻¹ = 0
      rw [hcz]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    have hconj_z : conjO d z = -ω - (a.val : 𝓞 (QK d)) := by
      apply Subtype.ext
      change conjK d (AdjoinRoot.root (fpoly d) - (a.val : QK d)) = -AdjoinRoot.root (fpoly d) - (a.val : QK d)
      rw [map_sub, conjK_root, map_natCast]
    have hcz' : coeff (conjO d z) = (-2 * (a.val : ℤ), -2) := by
      symm
      refine hcoeff_uniq (conjO d z) _ ?_
      rw [hconj_z]
      change (2 : QK d) * (-AdjoinRoot.root (fpoly d) - (a.val : QK d)) = _
      push_cast
      ring
    have hz_not_Q : z ∉ Q := by
      intro hzQ
      have hmemP : conjO d z ∈ P := by
        rw [show Q = P.comap (conjO d).toRingHom from ideal_map_conjO_eq_comap d P] at hzQ
        exact hzQ
      rw [RingHom.mem_ker] at hmemP
      change (((coeff (conjO d z)).1 : ZMod p) + ((coeff (conjO d z)).2 : ZMod p) * a) *
          (2 : ZMod p)⁻¹ = 0 at hmemP
      rw [hcz'] at hmemP
      push_cast at hmemP
      rw [ZMod.natCast_zmod_val] at hmemP
      have h2a0 : (-2 * a : ZMod p) = 0 := by
        have h1 : (-2 * a + -2 * a) * (2 : ZMod p)⁻¹ = -2 * a := by
          have hc : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
          calc (-2 * a + -2 * a) * (2 : ZMod p)⁻¹
              = (-2 * a) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
            _ = -2 * a := by rw [hc, mul_one]
        rwa [h1] at hmemP
      have ha0 : a = 0 := by
        have : (2 : ZMod p) * a = 0 := by linear_combination -h2a0
        exact (mul_eq_zero.mp this).resolve_left h2ne
      rw [ha0, zero_pow (by decide : 2 ≠ 0)] at ha
      exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp ha.symm)
    intro hEq
    exact hz_not_Q (hEq ▸ hzP)
  have hPQ_eq : P * Q = Ideal.span {(p : 𝓞 (QK d))} := by
    have hpP : (p : 𝓞 (QK d)) ∈ P := by
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    have hpQ : (p : 𝓞 (QK d)) ∈ Q := by
      have : conjO d (p : 𝓞 (QK d)) = (p : 𝓞 (QK d)) := map_natCast _ p
      rw [← this]
      exact Ideal.mem_map_of_mem _ hpP
    have hcop_PQ : IsCoprime P Q := Ideal.isCoprime_iff_sup_eq.mpr (hP_max.coprime_of_ne hQ_max hP_ne_Q)
    have hle : Ideal.span {(p : 𝓞 (QK d))} ≤ P * Q := by
      rw [Ideal.mul_eq_inf_of_isCoprime hcop_PQ]
      exact le_inf (Ideal.span_singleton_le_iff_mem P |>.mpr hpP)
        (Ideal.span_singleton_le_iff_mem Q |>.mpr hpQ)
    have hnorm_p : Ideal.absNorm (Ideal.span {(p : 𝓞 (QK d))}) = p ^ 2 := absNorm_span_nat d p
    have hnorm_PQ : Ideal.absNorm (P * Q) = p ^ 2 := by
      rw [map_mul, hP_norm, hQ_norm, sq]
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hJ_norm : Ideal.absNorm J = 1 := by
      have h1 : Ideal.absNorm (P * Q) * Ideal.absNorm J = p ^ 2 := by
        rw [← map_mul, ← hJ, hnorm_p]
      rw [hnorm_PQ] at h1
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      nlinarith
    have hJ_top : J = ⊤ := Ideal.absNorm_eq_one_iff.mp hJ_norm
    rw [hJ, hJ_top, Ideal.mul_top]
  exact ⟨P, hP_max, hP_norm, hP_ne_Q, hPQ_eq⟩

private lemma ev_coset_bound (hd_sq : Squarefree d) (hd_neg : d < 0) :
    Nat.card {x : ClassGroup (𝓞 (QK d)) // x ^ 3 = 1} *
      max 1 (((Nat.primesBelow (Nat.floor (((d.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)))).filter
        (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))).card) ≤
      NumberField.classNumber (QK d) := by
  set Z : ℕ := Nat.floor (((d.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ))
  set S : Finset ℕ := (Nat.primesBelow Z).filter
    (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))
  let H : Subgroup (ClassGroup (𝓞 (QK d))) :=
    { carrier := {x | x ^ 3 = 1}
      mul_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb, mul_one]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha, inv_one] }
  have hlag : Nat.card H * H.index = NumberField.classNumber (QK d) := by
    rw [Subgroup.card_mul_index, NumberField.classNumber, Nat.card_eq_fintype_card]
  have hindex_pos : 1 ≤ H.index := Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite)
  have hS_le_index : S.card ≤ H.index := by
    have hex_P : ∀ p : S, ∃ P : Ideal (𝓞 (QK d)),
        P.IsMaximal ∧ Ideal.absNorm P = p.1 ∧ P ≠ P.map (conjO d).toRingHom ∧
        P * P.map (conjO d).toRingHom = Ideal.span {(p.1 : 𝓞 (QK d))} := by
      rintro ⟨p, hpS⟩
      obtain ⟨hpb, hp3, hndvd, a, ha⟩ := Finset.mem_filter.mp hpS
      exact exists_split_prime_ideal d hd_sq hd_neg p (Nat.mem_primesBelow.mp hpb).2 hp3 hndvd a ha
    choose P hP_max hP_norm hP_ne hP_mul using hex_P
    have hP_nz : ∀ p : S, P p ∈ (Ideal (𝓞 (QK d)))⁰ := by
      intro p
      rw [mem_nonZeroDivisors_iff_ne_zero]
      intro h0
      have h1 := hP_norm p
      rw [h0, Ideal.zero_eq_bot, Ideal.absNorm_bot] at h1
      have hpr := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp p.2).1).2
      exact hpr.ne_zero h1.symm
    let ψ : S → ClassGroup (𝓞 (QK d)) ⧸ H :=
      fun p => QuotientGroup.mk (ClassGroup.mk0 ⟨P p, hP_nz p⟩)
    have hψ_inj : Function.Injective ψ := by
      intro p₁ p₂ hEq
      have hmemH : (ClassGroup.mk0 ⟨P p₁, hP_nz p₁⟩)⁻¹ * (ClassGroup.mk0 ⟨P p₂, hP_nz p₂⟩) ∈ H :=
        QuotientGroup.eq.mp hEq
      have hpow3 : ((ClassGroup.mk0 ⟨P p₁, hP_nz p₁⟩)⁻¹ * (ClassGroup.mk0 ⟨P p₂, hP_nz p₂⟩)) ^ 3 = 1 := hmemH
      set Q₁ : Ideal (𝓞 (QK d)) := (P p₁).map (conjO d).toRingHom
      have hQ₁_nz : Q₁ ∈ (Ideal (𝓞 (QK d)))⁰ := by
        rw [mem_nonZeroDivisors_iff_ne_zero]
        intro h0
        have h1 := hP_mul p₁
        change P p₁ * Q₁ = Ideal.span {(p₁.1 : 𝓞 (QK d))} at h1
        rw [h0, mul_zero, Ideal.zero_eq_bot] at h1
        have hpr := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp p₁.2).1).2
        have hsp : (p₁.1 : 𝓞 (QK d)) ∈ (⊥ : Ideal (𝓞 (QK d))) := by
          rw [h1]; exact Ideal.subset_span (Set.mem_singleton _)
        have hnat0 : p₁.1 = 0 := Nat.cast_eq_zero.mp hsp
        exact hpr.ne_zero hnat0
      have hQ₁_inv : ClassGroup.mk0 ⟨Q₁, hQ₁_nz⟩ = (ClassGroup.mk0 ⟨P p₁, hP_nz p₁⟩)⁻¹ := by
        rw [ClassGroup.mk0_eq_mk0_inv_iff]
        have hpr := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp p₁.2).1).2
        refine ⟨(p₁.1 : 𝓞 (QK d)), Nat.cast_ne_zero.mpr hpr.ne_zero, ?_⟩
        rw [mul_comm]
        exact hP_mul p₁
      have hprod_one : ClassGroup.mk0 (⟨Q₁, hQ₁_nz⟩ ^ 3 * ⟨P p₂, hP_nz p₂⟩ ^ 3) = 1 := by
        rw [map_mul, map_pow, map_pow, hQ₁_inv, ← mul_pow]
        exact hpow3
      have hprin : (Q₁ ^ 3 * P p₂ ^ 3).IsPrincipal :=
        (ClassGroup.mk0_eq_one_iff _).mp hprod_one
      obtain ⟨x, hx⟩ := hprin.principal
      have hx' : Q₁ ^ 3 * P p₂ ^ 3 = Ideal.span {x} := hx
      have hQ₁_norm : Ideal.absNorm Q₁ = p₁.1 := by
        have h1 : Ideal.absNorm (P p₁ * Q₁) = p₁.1 ^ 2 := by
          rw [hP_mul p₁]; exact absNorm_span_nat d p₁.1
        rw [map_mul, hP_norm p₁] at h1
        have hpr := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp p₁.2).1).2
        nlinarith [hpr.pos]
      have hx_norm : (Algebra.norm ℤ x).natAbs = p₁.1 ^ 3 * p₂.1 ^ 3 := by
        rw [← Ideal.absNorm_span_singleton, ← hx', map_mul, map_pow, map_pow, hQ₁_norm, hP_norm p₂]
      have hp_lt_Z : ∀ p : S, (p.1 : ℝ) < ((d.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ) := by
        intro p
        have hltZ : p.1 < Z := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp p.2).1).1
        have h1 : (p.1 : ℝ) < (Z : ℝ) := by exact_mod_cast hltZ
        have h2 : (Z : ℝ) ≤ ((d.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ) := Nat.floor_le (by positivity)
        linarith
      have h4norm_lt : 4 * (Algebra.norm ℤ x).natAbs < d.natAbs := by
        have h6eq : (((d.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = (d.natAbs : ℝ) / 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have h1 : (p₁.1 : ℝ) ^ (6 : ℕ) < (d.natAbs : ℝ) / 4 := by
          have hpow := pow_lt_pow_left₀ (hp_lt_Z p₁) (Nat.cast_nonneg p₁.1) (by decide : 6 ≠ 0)
          linarith
        have h2 : (p₂.1 : ℝ) ^ (6 : ℕ) < (d.natAbs : ℝ) / 4 := by
          have hpow := pow_lt_pow_left₀ (hp_lt_Z p₂) (Nat.cast_nonneg p₂.1) (by decide : 6 ≠ 0)
          linarith
        have hprod_lt : ((p₁.1 ^ 3 * p₂.1 ^ 3 : ℕ) : ℝ) ^ (2 : ℕ) < ((d.natAbs : ℝ) / 4) ^ (2 : ℕ) := by
          push_cast
          have hrew : ((p₁.1 : ℝ) ^ 3 * (p₂.1 : ℝ) ^ 3) ^ 2 = (p₁.1 : ℝ) ^ 6 * (p₂.1 : ℝ) ^ 6 := by ring
          rw [hrew, sq]
          exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
        have hlt_real : ((p₁.1 ^ 3 * p₂.1 ^ 3 : ℕ) : ℝ) < (d.natAbs : ℝ) / 4 := by
          nlinarith [show (0 : ℝ) ≤ ((p₁.1 ^ 3 * p₂.1 ^ 3 : ℕ) : ℝ) by positivity,
            show (0 : ℝ) ≤ (d.natAbs : ℝ) / 4 by positivity]
        rw [hx_norm]
        have h4lt : ((4 * (p₁.1 ^ 3 * p₂.1 ^ 3) : ℕ) : ℝ) < (d.natAbs : ℝ) := by
          have hcast : ((4 * (p₁.1 ^ 3 * p₂.1 ^ 3) : ℕ) : ℝ) =
              4 * ((p₁.1 ^ 3 * p₂.1 ^ 3 : ℕ) : ℝ) := by push_cast; rfl
          linarith
        exact_mod_cast h4lt
      have hconj_x : conjO d x = x := conjO_eq_self_of_norm_lt d hd_sq hd_neg x h4norm_lt
      have hmap_eq : (Q₁ ^ 3 * P p₂ ^ 3).map (conjO d).toRingHom = Q₁ ^ 3 * P p₂ ^ 3 := by
        rw [hx', Ideal.map_span, Set.image_singleton]
        change Ideal.span {conjO d x} = Ideal.span {x}
        rw [hconj_x]
      have hQ₁_map : Q₁.map (conjO d).toRingHom = P p₁ := by
        dsimp only [Q₁]
        rw [Ideal.map_map]
        have hcomp : (conjO d).toRingHom.comp (conjO d).toRingHom = RingHom.id _ :=
          RingHom.ext fun y => conjO_invol d y
        rw [hcomp, Ideal.map_id]
      rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow, hQ₁_map] at hmap_eq
      have hP₁_dvd : P p₁ ∣ Q₁ ^ 3 * P p₂ ^ 3 := by
        rw [← hmap_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
      have hP₁_pr : Prime (P p₁) := Ideal.prime_of_isPrime (by
        have := hP_nz p₁; rwa [mem_nonZeroDivisors_iff_ne_zero] at this) (hP_max p₁).isPrime
      have hor : P p₁ ∣ Q₁ ∨ P p₁ ∣ P p₂ := by
        rcases hP₁_pr.dvd_or_dvd hP₁_dvd with hQ | hP2
        · left; exact hP₁_pr.dvd_of_dvd_pow hQ
        · right; exact hP₁_pr.dvd_of_dvd_pow hP2
      rcases hor with hPQ | hPP
      · exfalso
        have hQ₁_max : Q₁.IsMaximal := by
          rw [show Q₁ = (P p₁).comap (conjO d).toRingHom from
            ideal_map_conjO_eq_comap d (P p₁)]
          exact Ideal.comap_isMaximal_of_surjective (conjO d).toRingHom (conjO d).surjective
        have hle : Q₁ ≤ P p₁ := Ideal.dvd_iff_le.mp hPQ
        have heq := hQ₁_max.eq_of_le (hP_max p₁).ne_top hle
        exact hP_ne p₁ heq.symm
      · have hle : P p₂ ≤ P p₁ := Ideal.dvd_iff_le.mp hPP
        have heq := (hP_max p₂).eq_of_le (hP_max p₁).ne_top hle
        have hnorm_eq : p₁.1 = p₂.1 := by
          rw [← hP_norm p₁, ← hP_norm p₂, heq]
        exact Subtype.ext hnorm_eq
    have hcard_le := Nat.card_le_card_of_injective ψ hψ_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard_le
    exact hcard_le
  have hmax_le : max 1 S.card ≤ H.index := max_le hindex_pos hS_le_index
  have hH_eq : Nat.card {x : ClassGroup (𝓞 (QK d)) // x ^ 3 = 1} = Nat.card H := rfl
  rw [hH_eq, ← hlag]
  exact Nat.mul_le_mul_left (Nat.card H) hmax_le

end WithFact

theorem h2_proved :
    ∃ C : ℝ, ∀ d : ℤ, Squarefree d → d < 0 →
      ((if h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) then
          letI : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := ⟨h⟩
          Nat.card {x : ClassGroup (NumberField.RingOfIntegers
            (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)))) // x ^ 3 = 1}
        else 1 : ℕ) : ℝ) *
      ((max 1 (((Nat.primesBelow (Nat.floor (((d.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)))).filter
        (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))).card) : ℕ) : ℝ) ≤
      C * (d.natAbs : ℝ) ^ (1 / 2 : ℝ) * (Real.log (d.natAbs : ℝ) + 1) := by
  refine ⟨6, fun d hd_sq hd_neg => ?_⟩
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ)) :=
    irreducible_X_sq_sub_of_neg hd_neg
  rw [dif_pos hirr]
  have : Fact (Irreducible (fpoly d)) := ⟨hirr⟩
  have h1 := ev_coset_bound d hd_sq hd_neg
  have h2 := classNumber_QK_le d hd_neg
  have h1R :
      (Nat.card {x : ClassGroup (𝓞 (QK d)) // x ^ 3 = 1} : ℝ) *
        ((max 1 (((Nat.primesBelow (Nat.floor (((d.natAbs : ℝ) / 4) ^ (1 / 6 : ℝ)))).filter
          (fun p : ℕ => 3 < p ∧ ¬ ((p : ℤ) ∣ d) ∧ ∃ a : ZMod p, a ^ 2 = (d : ZMod p))).card) : ℕ) : ℝ) ≤
        (NumberField.classNumber (QK d) : ℝ) := by
    exact_mod_cast h1
  exact h1R.trans h2

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H2.h2_proved
