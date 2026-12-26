import OMAStatements.S_mo_503432
import Mathlib

namespace OMA_H_O
open OMA.S_mo_503432
open scoped ContDiff ComplexOrder ComplexConjugate

lemma d {f : ℝ → ℝ} (A B C : ℝ) (h : ∀ t, f t = A + (B * t + C * t ^ 2)) : deriv f 0 = B := by
  rw [funext h]
  exact ((((hasDerivAt_id' (0:ℝ)).const_mul B).add ((hasDerivAt_pow 2 0).const_mul C)).const_add A).deriv.trans (by simp)

noncomputable def phi {n : ℕ} (k : ℕ) (w : Fin n → ℂ) : ℝ :=
  ∑ i : Fin n, if i.val < k then 2 * Real.pi * ((w i).re ^ 2 + (w i).im ^ 2) else 0

noncomputable def cc (k q : ℕ) : ℝ := if q < k then 4 * Real.pi else 0

lemma phi_add {n : ℕ} (k : ℕ) (z : Fin n → ℂ) (q : Fin n) (u : ℂ) :
    phi k (z + Pi.single q u) = phi k z +
      cc k q * ((z q).re * u.re + (z q).im * u.im + (u.re ^ 2 + u.im ^ 2) / 2) := by
  unfold phi
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Fintype.sum_eq_single q]
  · simp [cc]; split_ifs <;> ring
  · intro i h; simp [h]

lemma pR {n : ℕ} (k : ℕ) (q : Fin n) : partialRe (phi k) q = (fun z => cc k q * (z q).re) ∧
    partialIm (phi k) q = fun z => cc k q * (z q).im := by
  constructor <;> ext z <;> exact d (phi k z) _ (cc k q / 2) fun t => by simp [phi_add]; ring

noncomputable def E {n : ℕ} (k : ℕ) (l z : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, if i.val < k then 2 * (Real.pi : ℂ) * (conj (l i) * z i + conj (l i) * l i / 2) else 0

lemma E_re {n : ℕ} (k : ℕ) (l z : Fin n → ℂ) :
    phi k (z + l) = phi k z + 2 * (E k l z).re := by
  unfold phi E
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · have : 2 * (Real.pi : ℂ) * (conj (l i) * z i + conj (l i) * l i / 2)
        = ((Real.pi : ℝ) : ℂ) * (2 * (conj (l i) * z i) + conj (l i) * l i) := by ring
    rw [this, Complex.re_ofReal_mul]
    simp
    ring
  · simp

noncomputable def Lb (n k : ℕ) (l : Fin n) : TorusLineBundle n (gaussianLattice n) where
  factor lam z := Complex.exp (Complex.I * ((lam.1 l).re : ℂ) + E k lam.1 z)
  factor_ne_zero _ _ := Complex.exp_ne_zero _
  factor_holomorphic lam := by
    unfold E
    refine ((Differentiable.fun_sum fun i _ => ?_).const_add _).cexp
    split_ifs <;> fun_prop
  cocycle lam mu z := by
    rw [← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
    choose a b h using lam.2
    choose c e h' using mu.2
    refine ⟨∑ i : Fin n, if i.val < k then b i * c i - a i * e i else 0, ?_⟩
    have key : E k (lam + mu).1 z = E k lam.1 (z + mu.1) + E k mu.1 z +
        ((∑ i : Fin n, if i.val < k then b i * c i - a i * e i else 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold E
      rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs
      · simp only [AddSubgroup.coe_add, Pi.add_apply, h, h', map_add, map_mul, Complex.conj_I, map_intCast]
        push_cast
        ring
      · simp
    rw [key]
    simp only [AddSubgroup.coe_add, Pi.add_apply, Complex.add_re, Complex.ofReal_add]
    ring

noncomputable def hm (n k : ℕ) (l : Fin n) : SmoothHermitianMetric (Lb n k l) where
  weight z := Real.exp (-phi k z)
  smooth := by
    unfold phi
    refine (ContDiff.sum fun i _ => ?_).neg.exp
    split_ifs
    exacts [contDiff_const.mul (((Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ i)).pow 2).add
        ((Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ i)).pow 2)), contDiff_const]
  pos _ := Real.exp_pos _
  equivariant lam z := by
    simp only [Lb]
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, E_re]
    congr 1
    simp

lemma curv (n k : ℕ) (l : Fin n) (z : Fin n → ℂ) :
    curvatureMatrix (hm n k l) z =
      Matrix.diagonal (fun i : Fin n => ((cc k i / 2 : ℝ) : ℂ)) := by
  have h0 : (fun w => -Real.log ((hm n k l).weight w)) = phi k := by
    funext w; simp [hm]
  ext p q
  simp only [curvatureMatrix, h0, Matrix.of_apply, pR]
  rcases eq_or_ne p q with rfl | h <;> simp [partialRe, partialIm, *] <;> ring

lemma fr (t : ℂ) : t - (⌊t.re⌋ + ⌊t.im⌋ * Complex.I) ∈ Metric.closedBall 0 2 := by
  rw [mem_closedBall_zero_iff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp [Int.abs_fract]
  linarith [Int.fract_lt_one t.re, Int.fract_lt_one t.im]

lemma nosec (n : ℕ) (l : Fin n) (m : ℕ) (hm : 1 ≤ m) (f : (Fin n → ℂ) → ℂ)
    (hf : IsGlobalSection (Lb n l l) m f) (z : Fin n → ℂ) : f z = 0 := by
  obtain ⟨hd, hs⟩ := hf
  let g : ℂ → ℂ := fun t => f (z + Pi.single l t)
  have hE : ∀ v w, E l (Pi.single l v) w = 0 := fun v w =>
    Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun hi => by
      simp [Pi.single_eq_of_ne (show i < l from hi).ne]
  have hper : ∀ (a b : ℤ) (t : ℂ), g (t + (a + b * Complex.I)) =
      Complex.exp (Complex.I * a) ^ m * g t := by
    intro a b t
    have h := hs ⟨Pi.single l (a + b * Complex.I), fun i =>
      if hi : i = l then ⟨a, b, by simp [hi]⟩ else ⟨0, 0, by simp [hi]⟩⟩ (z + Pi.single l t)
    simp only [Lb, hE] at h
    simp only [g]
    rw [Pi.single_add, ← add_assoc, h]
    simp
  have hg : Differentiable ℂ g :=
    hd.comp ((ContinuousLinearMap.single ℂ (fun _ => ℂ) l).differentiable.const_add z)
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0:ℂ) 2).exists_bound_of_continuousOn hg.continuous.continuousOn
  have hb : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [← sub_add_cancel t (⌊t.re⌋ + ⌊t.im⌋ * Complex.I), hper]
    simpa [Complex.norm_exp] using hC _ (fr t)
  rcases mul_left_eq_self₀.1 ((hg.apply_eq_apply_of_bounded hb _ 0).symm.trans (hper 1 0 0)).symm with h3 | h3
  · rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h3
    obtain ⟨j, hj⟩ := h3
    have h4 : (m:ℝ) = j * (2 * Real.pi) := by simpa using congrArg Complex.im hj
    have hj0 : (j:ℝ) ≠ 0 := by rintro h; simp [h] at h4; omega
    exact (irrational_pi ⟨m / (2 * j), by push_cast; rw [h4]; field_simp⟩).elim
  · simpa [g] using h3

lemma cpt (n : ℕ) : CompactSpace ((Fin n → ℂ) ⧸ gaussianLattice n) :=
  ⟨((isCompact_univ_pi fun _ => isCompact_closedBall (0:ℂ) 2).image
    (f := ((↑) : (Fin n → ℂ) → (Fin n → ℂ) ⧸ gaussianLattice n)) continuous_quotient_mk').of_isClosed_subset
    isClosed_univ fun x _ => QuotientAddGroup.induction_on x fun t =>
      ⟨fun i => t i - (⌊(t i).re⌋ + ⌊(t i).im⌋ * Complex.I), fun i _ => fr _,
        QuotientAddGroup.eq.2 fun i => ⟨⌊(t i).re⌋, ⌊(t i).im⌋, by simp⟩⟩⟩

instance closedL (n : ℕ) : IsClosed (gaussianLattice n : Set (Fin n → ℂ)) := by
  have hr := Int.isClosedEmbedding_coe_real.isClosed_range
  convert isClosed_iInter fun i : Fin n =>
    (hr.preimage (Complex.continuous_re.comp (continuous_apply i))).inter
      (hr.preimage (Complex.continuous_im.comp (continuous_apply i)))
  ext v
  simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range, Function.comp]
  exact forall_congr' fun i => ⟨fun ⟨a, b, h⟩ => ⟨⟨a, by simp [h]⟩, b, by simp [h]⟩,
    fun ⟨⟨a, ha⟩, b, hb⟩ => ⟨a, b, Complex.ext (by simp [ha]) (by simp [hb])⟩⟩

lemma eig (n k : ℕ) (hk : k < n) (z : Fin n → ℂ) :
    ∃ hpsd : (curvatureMatrix (hm n k ⟨k, hk⟩) z).PosSemidef,
      (Finset.univ.filter (fun i : Fin n => 0 < hpsd.isHermitian.eigenvalues i)).card = k := by
  have hp : (Matrix.diagonal fun i : Fin n => ((cc k i / 2 : ℝ) : ℂ)).PosSemidef :=
    .diagonal fun i => Complex.zero_le_real.2 (by unfold cc; split_ifs <;> positivity)
  rw [curv]
  refine ⟨hp, ?_⟩
  have h1 := hp.isHermitian.rank_eq_card_non_zero_eigs
  rw [Matrix.rank_diagonal, Fintype.card_subtype, Fintype.card_subtype] at h1
  refine .trans ?_ (h1.symm.trans ?_)
  · congr 1; ext i; simpa using (hp.eigenvalues_nonneg i).lt_iff_ne'
  · simp [cc, Real.pi_ne_zero, Fin.card_filter_val_lt, hk.le]

end OMA_H_O

open OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_503432.main := by
  intro n k _ hk
  exact ⟨cpt n, inferInstance, Lb n k ⟨k, hk⟩, hm n k ⟨k, hk⟩, eig n k hk, nosec n ⟨k, hk⟩⟩
