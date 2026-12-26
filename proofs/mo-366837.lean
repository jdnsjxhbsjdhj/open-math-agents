import OMAStatements.S_mo_366837
import Mathlib

namespace OMA_Helpers
open Filter Topology OMA.S_mo_366837

theorem part1 (X : Type) [TopologicalSpace X] [T2Space X] [BaireSpace X] (f : X ≃ₜ X)
    (hf : ∀ x, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) :
    IsOpen (boundedSet f) ∧ Dense (boundedSet f) ∧ f ⁻¹' boundedSet f = boundedSet f := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro x ⟨N, hN, h⟩
    filter_upwards [eventually_eventually_nhds.2 h] with y hy
    exact ⟨N, hN, hy⟩
  · have hc : ∀ N : ℕ, IsClosed {x | f^[N+1] x = x} := fun N =>
      isClosed_eq (f.continuous.iterate _) continuous_id
    have hU : (⋃ N : ℕ, {x | f^[N+1] x = x}) = Set.univ := by
      ext x
      obtain ⟨n, hn, h⟩ := hf x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      refine ⟨n - 1, ?_⟩
      show f^[n-1+1] x = x
      rwa [Nat.sub_add_cancel hn]
    refine (dense_iUnion_interior_of_closed hc hU).mono ?_
    intro x hx
    obtain ⟨N, hN⟩ := Set.mem_iUnion.1 hx
    exact ⟨N+1, N.succ_pos, mem_interior_iff_mem_nhds.1 hN⟩
  · ext x
    constructor
    · rintro ⟨N, hN, h⟩
      refine ⟨N, hN, ?_⟩
      filter_upwards [f.continuous.continuousAt.eventually h] with y hy
      apply f.injective
      rwa [← Function.iterate_succ_apply' f N y, Function.iterate_succ_apply]
    · rintro ⟨N, hN, h⟩
      refine ⟨N, hN, ?_⟩
      have h' : ∀ᶠ y in 𝓝 (f.symm (f x)), f^[N] y = y := by simpa using h
      filter_upwards [f.symm.continuous.continuousAt.eventually h'] with y hy
      have h2 := congrArg f hy
      rw [← Function.iterate_succ_apply' f N, Function.iterate_succ_apply] at h2
      simpa using h2

theorem part2 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : WithTop ℕ∞) (h : E → E) (n : ℕ) (hr : 1 ≤ r) (hn : 0 < n) (hh : ContDiffAt ℝ r h 0)
    (h0 : h 0 = 0) (hp : ∀ᶠ x in 𝓝 0, h^[n] x = x) :
    (fderiv ℝ h 0) ^ n = 1 ∧
        ∃ φ : OpenPartialHomeomorph E E, 0 ∈ φ.source ∧ φ 0 = 0 ∧
          ContDiffAt ℝ r φ 0 ∧ ContDiffAt ℝ r φ.symm 0 ∧
          HasFDerivAt φ (ContinuousLinearMap.id ℝ E) 0 ∧
          ∀ᶠ x in 𝓝 0, φ (h x) = fderiv ℝ h 0 (φ x) := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hd : HasFDerivAt h (fderiv ℝ h 0) 0 := (hh.differentiableAt hr0).hasFDerivAt
  set L := fderiv ℝ h 0 with hLdef
  have hit : ∀ i, HasFDerivAt h^[i] (L ^ i) 0 := fun i => hd.iterate h0 i
  have hi0 : ∀ i, h^[i] 0 = 0 := fun i => Function.iterate_fixed h0 i
  have hci : ∀ i, ContDiffAt ℝ r h^[i] 0 := by
    intro i
    induction i with
    | zero => exact contDiffAt_id
    | succ i ih =>
      rw [Function.iterate_succ']
      exact ContDiffAt.comp 0 (by rw [hi0]; exact hh) ih
  have hLn : L ^ n = 1 := by
    have h1 : HasFDerivAt h^[n] (ContinuousLinearMap.id ℝ E) 0 :=
      (hasFDerivAt_id (0:E)).congr_of_eventuallyEq hp
    exact (hit n).unique h1
  refine ⟨hLn, ?_⟩
  let g : E → E := fun x => (n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, (L ^ (n - i)) (h^[i] x)
  have hgc : ContDiffAt ℝ r g 0 := by
    refine ContDiffAt.const_smul _ (ContDiffAt.sum fun i _ => ?_)
    exact (L ^ (n - i)).contDiff.contDiffAt.comp 0 (hci i)
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ E) 0 := by
    have h1 : HasFDerivAt g
        ((n:ℝ)⁻¹ • ∑ i ∈ Finset.range n, (L ^ (n - i)).comp (L ^ i)) 0 := by
      refine HasFDerivAt.const_smul (HasFDerivAt.fun_sum fun i _ => ?_) _
      exact (L ^ (n - i)).hasFDerivAt.comp 0 (hit i)
    convert h1 using 1
    have h2 : ∀ i ∈ Finset.range n, (L ^ (n - i)).comp (L ^ i) = 1 := by
      intro i hi
      have := Finset.mem_range.1 hi
      change L ^ (n - i) * L ^ i = 1
      rw [← pow_add, Nat.sub_add_cancel this.le, hLn]
    rw [Finset.sum_congr rfl h2]
    ext x
    simp [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hnR]
  have hg0 : g 0 = 0 := by simp [g, hi0]
  have hgd' : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) 0 := hgd
  let φ := hgc.toOpenPartialHomeomorph g hgd' hr0
  have hφ : (φ : E → E) = g := rfl
  have hs : (0:E) ∈ φ.source := hgc.mem_toOpenPartialHomeomorph_source hgd' hr0
  refine ⟨φ, hs, hg0, hgc, ?_, hgd, ?_⟩
  · have := hgc.to_localInverse hgd' hr0
    rw [hg0] at this
    exact this
  · filter_upwards [hp] with x hx
    rw [hφ]
    simp only [g, map_smul, map_sum]
    congr 1
    have e1 : ∀ i ∈ Finset.range n, (L ^ (n - i)) (h^[i] (h x)) =
        L ((L ^ (n - (i+1))) (h^[i+1] x)) := by
      intro i hi
      have := Finset.mem_range.1 hi
      have e : n - i = (n - (i+1)) + 1 := by omega
      rw [e, pow_succ', Function.iterate_succ_apply]
      rfl
    rw [Finset.sum_congr rfl e1, ← sub_eq_zero, ← Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun i => L ((L ^ (n - i)) (h^[i] x)))]
    simp [hLn, hx]

theorem rot_pow (z : ℂ) (n : ℕ) : rot z ^ n = rot (z ^ n) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [rot]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem part3 (L : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ) (hn : 0 < n) (hL : L ^ n = 1)
    (hd : 0 < L.det) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ), Q.det ≠ 0 ∧ z ^ n = 1 ∧ L * Q = Q * rot z := by
  have hd1 : L.det = 1 := by
    have : L.det ^ n = 1 := by rw [← Matrix.det_pow, hL, Matrix.det_one]
    exact (pow_eq_one_iff_of_nonneg hd.le hn.ne').1 this
  have hd2 := hd1
  rw [Matrix.det_fin_two] at hd2
  by_cases ht : (L 0 0 + L 1 1) ^ 2 < 4
  · obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = 1 - (L 0 0 + L 1 1) ^ 2 / 4 :=
      ⟨√(1 - (L 0 0 + L 1 1) ^ 2 / 4), Real.sqrt_pos.2 (by linarith),
        Real.sq_sqrt (by linarith)⟩
    have hc : L 1 0 ≠ 0 := by
      intro hc
      rw [hc] at hd2
      nlinarith [sq_nonneg (L 0 0 - L 1 1)]
    let z : ℂ := ⟨(L 0 0 + L 1 1) / 2, s⟩
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![s, (L 0 0 - L 1 1) / 2; 0, L 1 0]
    have hQ : Q.det ≠ 0 := by
      simp [Q, Matrix.det_fin_two, hc, hs.ne']
    have hLQ : L * Q = Q * rot z := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Q, rot, z, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith
    refine ⟨Q, z, hQ, ?_, hLQ⟩
    have hk : ∀ k : ℕ, L ^ k * Q = Q * rot z ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, mul_assoc, hLQ, ← mul_assoc, ih, mul_assoc, ← pow_succ]
    have h1 := hk n
    rw [hL, one_mul, rot_pow] at h1
    have hu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hQ)
    have h2 : rot (z ^ n) = 1 := hu.mul_left_cancel (by rw [← h1, mul_one])
    apply Complex.ext
    · simpa [rot] using congrFun (congrFun h2 0) 0
    · simpa [rot] using congrFun (congrFun h2 1) 0
  · push Not at ht
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l ^ 2 - (L 0 0 + L 1 1) * l + 1 = 0 := by
      refine ⟨((L 0 0 + L 1 1) + √((L 0 0 + L 1 1) ^ 2 - 4)) / 2, ?_⟩
      have := Real.sq_sqrt (show 0 ≤ (L 0 0 + L 1 1) ^ 2 - 4 by linarith)
      nlinarith
    have hdet : (L - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
      simp [Matrix.det_fin_two]
      nlinarith
    obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have hv3 : L.mulVec v = l • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv2
      exact hv2
    have hk : ∀ k : ℕ, (L ^ k).mulVec v = l ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv3, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
    have hln : l ^ n = 1 := by
      have h1 := hk n
      rw [hL, Matrix.one_mulVec] at h1
      have h2 : (l ^ n - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hv)
    have hl2 : l * l = 1 := by
      have h1 : |l| ^ n = 1 := by rw [← abs_pow, hln, abs_one]
      have h2 := (pow_eq_one_iff_of_nonneg (abs_nonneg l) hn.ne').1 h1
      rw [← abs_mul_abs_self, h2, one_mul]
    have htr : L 0 0 + L 1 1 = 2 * l := by
      linear_combination (-l) * hl + (l - (L 0 0 + L 1 1)) * hl2
    have hN : (l • L - 1) * (l • L - 1) = 0 := by
      have h11 : L 1 1 = 2 * l - L 0 0 := by linarith
      rw [h11] at hd2
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h11]
      · linear_combination (2 * l * L 0 0 - 1) * hl2 - l * l * hd2
      · linear_combination (2 * l * L 0 1) * hl2
      · linear_combination (2 * l * L 1 0) * hl2
      · linear_combination (4 * l * l - 2 * l * L 0 0 - 1) * hl2 - l * l * hd2
    have hM : ∀ k : ℕ, (l • L) ^ k = 1 + (k:ℝ) • (l • L - 1) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e : l • L = 1 + (l • L - 1) := by abel
        rw [pow_succ, ih]
        nth_rewrite 2 [e]
        rw [mul_add, mul_one, add_mul, one_mul, smul_mul_assoc, hN, smul_zero, add_zero]
        push_cast
        rw [add_smul, one_smul, add_assoc]
    have h1 := hM n
    rw [smul_pow, hln, hL, one_smul] at h1
    have h2 : (n:ℝ) • (l • L - 1) = 0 := by simpa using h1
    have h3 : l • L = 1 := sub_eq_zero.1
      ((smul_eq_zero.1 h2).resolve_left (by exact_mod_cast hn.ne'))
    have h4 : L = l • 1 := by rw [← h3, smul_smul, hl2, one_smul]
    refine ⟨1, (l : ℂ), by simp, by exact_mod_cast hln, ?_⟩
    rw [mul_one, one_mul, h4]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rot]

theorem part4 (f : ℝ ≃ₜ ℝ) (hf : ∀ x, ∃ n : ℕ, 0 < n ∧ f^[n] x = x) (x : ℝ) : f (f x) = x := by
  have hm : StrictMono (f^[2]) := by
    rcases f.continuous.strictMono_of_inj f.injective with h | h
    · exact h.comp h
    · exact h.comp h
  obtain ⟨n, hn, hx⟩ := hf x
  have hx2 : (f^[2])^[n] x = x := by
    rw [← Function.iterate_mul, mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed hx 2
  change f^[2] x = x
  rcases lt_trichotomy (f^[2] x) x with h | h | h
  · have := hm.strictAnti_iterate_of_map_lt h hn
    simp only [Function.iterate_zero, id] at this
    exact absurd hx2 this.ne
  · exact h
  · have := hm.strictMono_iterate_of_lt_map h hn
    simp only [Function.iterate_zero, id] at this
    exact absurd hx2 this.ne'

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_366837.main := by
  exact ⟨OMA_Helpers.part1, OMA_Helpers.part2, OMA_Helpers.part3, OMA_Helpers.part4⟩
