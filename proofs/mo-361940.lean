import OMAStatements.S_mo_361940
import Mathlib

namespace OMA.P_mo_361940

open OMA.S_mo_361940

/-! ### Section 1: Trigonometric Orthogonality & $SU(2)_k$ Modular $S$-Matrix -/

lemma sum_cos_pi_mul_div (N : ℕ) (hN : 2 ≤ N) (c : ℤ) (hc0 : c ≠ 0)
    (hc_bound : -(2 * (N : ℤ)) < c ∧ c < 2 * (N : ℤ)) :
    2 * ∑ m ∈ Finset.Ico 1 N, Real.cos (Real.pi * (c : ℝ) * (m : ℝ) / (N : ℝ)) =
      -(1 + (-1 : ℝ) ^ c) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  -- Roots-of-unity sum over m ∈ range (2 * N)
  let θ : ℝ := Real.pi * (c : ℝ) / (N : ℝ)
  let z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_pow : z ^ (2 * N) = 1 := by
    dsimp only [z, θ]
    rw [← Complex.exp_nat_mul]
    have hexp : ((2 * N : ℕ) : ℂ) * (Complex.I * ((Real.pi * (c : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
        (c : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN_c]
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I c
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    rcases hz1 with ⟨q, hq⟩
    have hq_mul : Complex.I * (θ : ℂ) = Complex.I * ((2 * (q : ℝ) * Real.pi : ℝ) : ℂ) := by
      push_cast; linear_combination hq
    have hθ_c : (θ : ℂ) = ((2 * (q : ℝ) * Real.pi : ℝ) : ℂ) :=
      mul_left_cancel₀ Complex.I_ne_zero hq_mul
    have hθ_r : θ = 2 * (q : ℝ) * Real.pi := Complex.ofReal_injective hθ_c
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hdiv : (c : ℝ) / (N : ℝ) = 2 * (q : ℝ) := by
      have : Real.pi * ((c : ℝ) / (N : ℝ)) = Real.pi * (2 * (q : ℝ)) := by
        dsimp only [θ] at hθ_r
        rw [mul_div_assoc] at hθ_r
        linarith
      exact mul_left_cancel₀ hpi this
    have hc_eq : (c : ℝ) = 2 * (N : ℝ) * (q : ℝ) := by
      have := (div_eq_iff hN_ne).mp hdiv
      linarith
    have hc_int : c = 2 * (N : ℤ) * q := by
      exact_mod_cast hc_eq
    have hq_zero : q = 0 := by nlinarith
    rw [hq_zero, mul_zero] at hc_int
    exact hc0 hc_int
  have hgeom : ∑ m ∈ Finset.range (2 * N), z ^ m = 0 := by
    have h := geom_sum_mul z (2 * N)
    rw [hz_pow, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz_ne_one)
  have hre : ∑ m ∈ Finset.range (2 * N), Real.cos ((m : ℝ) * θ) = 0 := by
    have h0 := congrArg Complex.re hgeom
    rw [Complex.re_sum, Complex.zero_re] at h0
    refine Eq.trans ?_ h0
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (Complex.I * (θ : ℂ)) = (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  -- Split range (2 * N) = {0} ∪ Ico 1 N ∪ {N} ∪ Ico (N + 1) (2 * N)
  have hsplit1 : ∑ m ∈ Finset.range (2 * N), Real.cos ((m : ℝ) * θ) =
      (∑ m ∈ Finset.range N, Real.cos ((m : ℝ) * θ)) +
      (∑ m ∈ Finset.Ico N (2 * N), Real.cos ((m : ℝ) * θ)) := by
    rw [← Finset.sum_union]
    · congr 1
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    · rw [Finset.disjoint_left]
      intro m hm1 hm2
      rw [Finset.mem_range] at hm1
      rw [Finset.mem_Ico] at hm2
      omega
  have hfirst : ∑ m ∈ Finset.range N, Real.cos ((m : ℝ) * θ) =
      1 + ∑ m ∈ Finset.Ico 1 N, Real.cos ((m : ℝ) * θ) := by
    have h0mem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0mem]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  have hsecond : ∑ m ∈ Finset.Ico N (2 * N), Real.cos ((m : ℝ) * θ) =
      (-1 : ℝ) ^ c + ∑ m ∈ Finset.Ico 1 N, Real.cos ((m : ℝ) * θ) := by
    have hNmem : N ∈ Finset.Ico N (2 * N) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hNmem]
    have hcosN : Real.cos ((N : ℝ) * θ) = (-1 : ℝ) ^ c := by
      have harg : (N : ℝ) * θ = (c : ℝ) * Real.pi := by
        dsimp only [θ]; field_simp [hN_ne]
      rw [harg, Real.cos_int_mul_pi]
    rw [hcosN]
    congr 1
    refine Finset.sum_bij (fun m _ => 2 * N - m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_Ico] at hm
      rw [Finset.mem_Ico]
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_erase, Finset.mem_Ico] at hm₁ hm₂
      omega
    · intro t ht
      rw [Finset.mem_Ico] at ht
      refine ⟨2 * N - t, ?_, by omega⟩
      rw [Finset.mem_erase, Finset.mem_Ico]
      omega
    · intro m hm
      rw [Finset.mem_erase, Finset.mem_Ico] at hm
      have hsub : ((2 * N - m : ℕ) : ℝ) * θ = (c : ℝ) * (2 * Real.pi) - (m : ℝ) * θ := by
        have hm_le : m ≤ 2 * N := by omega
        rw [Nat.cast_sub hm_le]
        dsimp only [θ]
        push_cast
        field_simp [hN_ne]
      rw [hsub, show (c : ℝ) * (2 * Real.pi) - (m : ℝ) * θ = -((m : ℝ) * θ) + (c : ℝ) * (2 * Real.pi) by ring]
      rw [Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have harg_eq : ∀ m : ℕ, (m : ℝ) * θ = Real.pi * (c : ℝ) * (m : ℝ) / (N : ℝ) := by
    intro m; dsimp only [θ]; ring
  rw [hsplit1, hfirst, hsecond] at hre
  simp_rw [harg_eq] at hre
  linarith

lemma su2S_symm (k : ℕ) (j l : Fin (k + 1)) : su2S k j l = su2S k l j := by
  unfold su2S
  congr 2
  ring

lemma su2S_orthog (k : ℕ) (j l : Fin (k + 1)) :
    ∑ m : Fin (k + 1), su2S k j m * su2S k m l = if j = l then 1 else 0 := by
  let N : ℕ := k + 2
  have hN : 2 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN_cast : (N : ℝ) = (k : ℝ) + 2 := by dsimp [N]; push_cast; ring
  have hsqrt_sq : (Real.sqrt (2 / ((k : ℝ) + 2))) ^ 2 = 2 / (N : ℝ) := by
    rw [Real.sq_sqrt (by positivity), hN_cast]
  have hsum_step :
      ∑ m : Fin (k + 1), su2S k j m * su2S k m l =
        (1 / (N : ℝ)) *
          ∑ m ∈ Finset.Ico 1 N,
            (Real.cos (Real.pi * (((j.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) * (m : ℝ) / (N : ℝ)) -
             Real.cos (Real.pi * (((j.val : ℤ) + (l.val : ℤ) + 2 : ℤ) : ℝ) * (m : ℝ) / (N : ℝ))) := by
    have hbij :
        ∑ m : Fin (k + 1), su2S k j m * su2S k m l =
          (1 / (N : ℝ)) *
            ∑ m ∈ Finset.Ico 1 N,
              2 * Real.sin (Real.pi * ((j.val : ℝ) + 1) * (m : ℝ) / (N : ℝ)) *
                Real.sin (Real.pi * ((l.val : ℝ) + 1) * (m : ℝ) / (N : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun (m : Fin (k + 1)) _ => m.val + 1) ?_ ?_ ?_ ?_
      · intro m _
        rw [Finset.mem_Ico]
        have hm := m.isLt
        omega
      · intro a _ b _ h
        exact Fin.ext (by omega)
      · intro t ht
        rw [Finset.mem_Ico] at ht
        exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro m _
        unfold su2S
        have hcast : ((m.val + 1 : ℕ) : ℝ) = (m.val : ℝ) + 1 := by push_cast; ring
        rw [hcast, ← hN_cast]
        have h1 :
            Real.sqrt (2 / (N : ℝ)) *
              Real.sin (Real.pi * ((j.val : ℝ) + 1) * ((m.val : ℝ) + 1) / (N : ℝ)) *
              (Real.sqrt (2 / (N : ℝ)) *
                Real.sin (Real.pi * ((m.val : ℝ) + 1) * ((l.val : ℝ) + 1) / (N : ℝ))) =
            (Real.sqrt (2 / (N : ℝ))) ^ 2 *
              (Real.sin (Real.pi * ((j.val : ℝ) + 1) * ((m.val : ℝ) + 1) / (N : ℝ)) *
                Real.sin (Real.pi * ((l.val : ℝ) + 1) * ((m.val : ℝ) + 1) / (N : ℝ))) := by
          have harg : Real.pi * ((m.val : ℝ) + 1) * ((l.val : ℝ) + 1) / (N : ℝ) =
              Real.pi * ((l.val : ℝ) + 1) * ((m.val : ℝ) + 1) / (N : ℝ) := by ring
          rw [harg]; ring
        rw [h1, Real.sq_sqrt (by positivity)]
        ring
    rw [hbij]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    have htrig := Real.two_mul_sin_mul_sin
      (Real.pi * ((j.val : ℝ) + 1) * (m : ℝ) / (N : ℝ))
      (Real.pi * ((l.val : ℝ) + 1) * (m : ℝ) / (N : ℝ))
    have ha1 :
        Real.pi * ((j.val : ℝ) + 1) * (m : ℝ) / (N : ℝ) -
          Real.pi * ((l.val : ℝ) + 1) * (m : ℝ) / (N : ℝ) =
        Real.pi * (((j.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) * (m : ℝ) / (N : ℝ) := by
      push_cast; ring
    have ha2 :
        Real.pi * ((j.val : ℝ) + 1) * (m : ℝ) / (N : ℝ) +
          Real.pi * ((l.val : ℝ) + 1) * (m : ℝ) / (N : ℝ) =
        Real.pi * (((j.val : ℤ) + (l.val : ℤ) + 2 : ℤ) : ℝ) * (m : ℝ) / (N : ℝ) := by
      push_cast; ring
    rw [← ha1, ← ha2]
    linarith [htrig]
  rw [hsum_step, Finset.sum_sub_distrib]
  have hsum2 :
      2 * ∑ m ∈ Finset.Ico 1 N,
        Real.cos (Real.pi * (((j.val : ℤ) + (l.val : ℤ) + 2 : ℤ) : ℝ) * (m : ℝ) / (N : ℝ)) =
      -(1 + (-1 : ℝ) ^ ((j.val : ℤ) + (l.val : ℤ) + 2)) := by
    apply sum_cos_pi_mul_div N hN ((j.val : ℤ) + (l.val : ℤ) + 2)
    · omega
    · have hj := j.isLt; have hl := l.isLt; constructor <;> omega
  by_cases hjl : j = l
  · subst hjl
    rw [if_pos rfl]
    have hsum1 :
        ∑ m ∈ Finset.Ico 1 N,
          Real.cos (Real.pi * (((j.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) * (m : ℝ) / (N : ℝ)) =
        (N : ℝ) - 1 := by
      simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub (by omega)]
      simp
    have heven : (-1 : ℝ) ^ ((j.val : ℤ) + (j.val : ℤ) + 2) = 1 := by
      have h2 : (j.val : ℤ) + (j.val : ℤ) + 2 = 2 * ((j.val : ℤ) + 1) := by ring
      rw [h2, zpow_mul]
      norm_num
    rw [heven] at hsum2
    rw [hsum1]
    have hval2 :
        ∑ m ∈ Finset.Ico 1 N,
          Real.cos (Real.pi * (((j.val : ℤ) + (j.val : ℤ) + 2 : ℤ) : ℝ) * (m : ℝ) / (N : ℝ)) = -1 := by
      linarith
    rw [hval2]
    field_simp [hN_ne]
    ring
  · rw [if_neg hjl]
    have hne : (j.val : ℤ) - (l.val : ℤ) ≠ 0 := by
      intro h; apply hjl; exact Fin.ext (by omega)
    have hsum1 :
        2 * ∑ m ∈ Finset.Ico 1 N,
          Real.cos (Real.pi * (((j.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) * (m : ℝ) / (N : ℝ)) =
        -(1 + (-1 : ℝ) ^ ((j.val : ℤ) - (l.val : ℤ))) := by
      apply sum_cos_pi_mul_div N hN ((j.val : ℤ) - (l.val : ℤ)) hne
      have hj := j.isLt; have hl := l.isLt; constructor <;> omega
    have hparity : (-1 : ℝ) ^ ((j.val : ℤ) + (l.val : ℤ) + 2) =
        (-1 : ℝ) ^ ((j.val : ℤ) - (l.val : ℤ)) := by
      have hdiff : (j.val : ℤ) + (l.val : ℤ) + 2 =
          ((j.val : ℤ) - (l.val : ℤ)) + 2 * ((l.val : ℤ) + 1) := by ring
      rw [hdiff, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
      norm_num
    rw [hparity] at hsum2
    have hdiff0 :
        (∑ m ∈ Finset.Ico 1 N,
          Real.cos (Real.pi * (((j.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) * (m : ℝ) / (N : ℝ))) -
        (∑ m ∈ Finset.Ico 1 N,
          Real.cos (Real.pi * (((j.val : ℤ) + (l.val : ℤ) + 2 : ℤ) : ℝ) * (m : ℝ) / (N : ℝ))) = 0 := by
      linarith
    rw [hdiff0, mul_zero]

lemma su2S_zero_pos (k : ℕ) (j : Fin (k + 1)) :
    0 < su2S k ⟨0, Nat.zero_lt_succ k⟩ j := by
  unfold su2S
  apply mul_pos
  · exact Real.sqrt_pos.mpr (by positivity)
  · apply Real.sin_pos_of_pos_of_lt_pi
    · have hpi := Real.pi_pos
      positivity
    · have hpi := Real.pi_pos
      have hj : (j.val : ℝ) + 1 < (k : ℝ) + 2 := by
        have := j.isLt
        exact_mod_cast (show j.val + 1 < k + 2 by omega)
      have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ hden]
      dsimp
      simp only [Nat.cast_zero, zero_add, mul_one]
      nlinarith

lemma quantumDim_pos (k : ℕ) (j : Fin (k + 1)) : 0 < quantumDim k j :=
  div_pos (su2S_zero_pos k j) (su2S_zero_pos k ⟨0, Nat.zero_lt_succ k⟩)

lemma total_quantumDim_sq (k : ℕ) :
    ∑ j : Fin (k + 1), (quantumDim k j) ^ 2 =
      ((k : ℝ) + 2) / (2 * (Real.sin (Real.pi / ((k : ℝ) + 2))) ^ 2) := by
  let z0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  have hS0_pos : 0 < su2S k z0 z0 := su2S_zero_pos k z0
  have hS0_ne : su2S k z0 z0 ≠ 0 := ne_of_gt hS0_pos
  have hsum : ∑ j : Fin (k + 1), (quantumDim k j) ^ 2 = ((su2S k z0 z0) ^ 2)⁻¹ := by
    have h1 : ∑ j : Fin (k + 1), (quantumDim k j) ^ 2 =
        (∑ j : Fin (k + 1), su2S k z0 j * su2S k j z0) / (su2S k z0 z0) ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold quantumDim
      rw [div_pow, sq, su2S_symm k j z0]
    rw [h1, su2S_orthog k z0 z0, if_pos rfl, one_div]
  rw [hsum]
  have hS0_sq : (su2S k z0 z0) ^ 2 =
      2 / ((k : ℝ) + 2) * (Real.sin (Real.pi / ((k : ℝ) + 2))) ^ 2 := by
    unfold su2S
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    congr 2
    dsimp [z0]
    ring
  rw [hS0_sq]
  have hden : (k : ℝ) + 2 ≠ 0 := by positivity
  have hsin_ne : Real.sin (Real.pi / ((k : ℝ) + 2)) ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact div_pos Real.pi_pos (by positivity)
    · rw [div_lt_iff₀ (by positivity)]
      have hpi := Real.pi_pos
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith
  field_simp [hden, hsin_ne]

/-! ### Section 2: Verlinde Fusion Ring & $A_{k+1}$ Fundamental Fusion Rule -/

lemma verlinde_axioms (k : ℕ) (i j l m : Fin (k + 1)) :
    verlindeFusion k i j m = verlindeFusion k j i m ∧
    verlindeFusion k ⟨0, Nat.zero_lt_succ k⟩ j m = (if j = m then 1 else 0) ∧
    (∑ p : Fin (k + 1), verlindeFusion k i j p * verlindeFusion k p l m =
      ∑ p : Fin (k + 1), verlindeFusion k j l p * verlindeFusion k i p m) := by
  let z0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold verlindeFusion
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  · unfold verlindeFusion
    have hsimp : ∀ r : Fin (k + 1),
        su2S k z0 r * su2S k j r * su2S k m r / su2S k z0 r = su2S k j r * su2S k r m := by
      intro r
      have hne : su2S k z0 r ≠ 0 := ne_of_gt (su2S_zero_pos k r)
      rw [su2S_symm k m r]
      field_simp [hne]
    change ∑ r : Fin (k + 1), su2S k z0 r * su2S k j r * su2S k m r / su2S k z0 r = _
    simp_rw [hsimp]
    exact su2S_orthog k j m
  · have h4 : ∀ a b c d : Fin (k + 1),
        ∑ p : Fin (k + 1), verlindeFusion k a b p * verlindeFusion k p c d =
          ∑ r : Fin (k + 1),
            su2S k a r * su2S k b r * su2S k c r * su2S k d r / (su2S k z0 r) ^ 2 := by
      intro a b c d
      unfold verlindeFusion
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      have hinner :
          ∑ s : Fin (k + 1),
            ∑ p : Fin (k + 1),
              (su2S k a r * su2S k b r * su2S k p r / su2S k z0 r) *
                (su2S k p s * su2S k c s * su2S k d s / su2S k z0 s) =
          ∑ s : Fin (k + 1),
            ((su2S k a r * su2S k b r / su2S k z0 r) *
              (su2S k c s * su2S k d s / su2S k z0 s)) *
              (∑ p : Fin (k + 1), su2S k r p * su2S k p s) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [su2S_symm k p r]
        ring
      rw [hinner]
      simp_rw [su2S_orthog k r]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    rw [h4 i j l m]
    have h4' :
        ∑ p : Fin (k + 1), verlindeFusion k j l p * verlindeFusion k i p m =
          ∑ p : Fin (k + 1), verlindeFusion k j l p * verlindeFusion k p i m := by
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      unfold verlindeFusion
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h4', h4 j l i m]
    refine Finset.sum_congr rfl fun r _ => by ring

lemma verlinde_diagonalization (k : ℕ) (i r s : Fin (k + 1)) :
    ∑ j : Fin (k + 1), ∑ m : Fin (k + 1),
      su2S k r j * verlindeFusion k i j m * su2S k m s =
        if r = s then su2S k i r / su2S k ⟨0, Nat.zero_lt_succ k⟩ r else 0 := by
  let z0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  unfold verlindeFusion
  have h1 :
      ∑ j : Fin (k + 1), ∑ m : Fin (k + 1),
        su2S k r j *
          (∑ t : Fin (k + 1), su2S k i t * su2S k j t * su2S k m t / su2S k z0 t) *
          su2S k m s =
      ∑ t : Fin (k + 1),
        (su2S k i t / su2S k z0 t) *
          (∑ j : Fin (k + 1), su2S k r j * su2S k j t) *
          (∑ m : Fin (k + 1), su2S k t m * su2S k m s) := by
    calc ∑ j : Fin (k + 1), ∑ m : Fin (k + 1),
          su2S k r j *
            (∑ t : Fin (k + 1), su2S k i t * su2S k j t * su2S k m t / su2S k z0 t) *
            su2S k m s
        = ∑ j : Fin (k + 1), ∑ m : Fin (k + 1), ∑ t : Fin (k + 1),
            (su2S k i t / su2S k z0 t) * (su2S k r j * su2S k j t) *
              (su2S k t m * su2S k m s) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [su2S_symm k m t]
          ring
      _ = ∑ j : Fin (k + 1), ∑ t : Fin (k + 1), ∑ m : Fin (k + 1),
            (su2S k i t / su2S k z0 t) * (su2S k r j * su2S k j t) *
              (su2S k t m * su2S k m s) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ t : Fin (k + 1), ∑ j : Fin (k + 1), ∑ m : Fin (k + 1),
            (su2S k i t / su2S k z0 t) * (su2S k r j * su2S k j t) *
              (su2S k t m * su2S k m s) := Finset.sum_comm
      _ = ∑ t : Fin (k + 1),
            (su2S k i t / su2S k z0 t) *
              (∑ j : Fin (k + 1), su2S k r j * su2S k j t) *
              (∑ m : Fin (k + 1), su2S k t m * su2S k m s) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          rw [← Finset.mul_sum]
  rw [h1]
  simp_rw [su2S_orthog k r, su2S_orthog k _ s]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases hrs : r = s
  · subst hrs
    rw [if_pos rfl]
    have : ∀ t : Fin (k + 1),
        (if t = r then if r = t then su2S k i t / su2S k z0 t else 0 else 0) =
          if t = r then su2S k i r / su2S k z0 r else 0 := by
      intro t
      by_cases htr : t = r
      · subst htr; simp
      · simp [htr]
    simp_rw [this]
    simp [z0]
  · rw [if_neg hrs]
    apply Finset.sum_eq_zero
    intro t _
    by_cases htr : t = s
    · subst htr; simp [hrs]
    · simp [htr]

lemma verlinde_fundamental_A_dynkin (k : ℕ) (hk : 1 ≤ k) (j m : Fin (k + 1)) :
    verlindeFusion k ⟨1, by omega⟩ j m =
      if j.val + 1 = m.val ∨ m.val + 1 = j.val then 1 else 0 := by
  let z0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  let z1 : Fin (k + 1) := ⟨1, by omega⟩
  have hratio : ∀ r : Fin (k + 1),
      su2S k z1 r / su2S k z0 r =
        2 * Real.cos (Real.pi * ((r.val : ℝ) + 1) / ((k : ℝ) + 2)) := by
    intro r
    let θ := Real.pi * ((r.val : ℝ) + 1) / ((k : ℝ) + 2)
    have hsin_ne : Real.sin θ ≠ 0 := by
      apply ne_of_gt
      apply Real.sin_pos_of_pos_of_lt_pi
      · have := Real.pi_pos; positivity
      · have hr : (r.val : ℝ) + 1 < (k : ℝ) + 2 := by
          have := r.isLt; exact_mod_cast (show r.val + 1 < k + 2 by omega)
        have hden : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        rw [div_lt_iff₀ hden]; nlinarith [Real.pi_pos]
    have hsqrt_ne : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    have h1 : su2S k z1 r = Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (2 * θ) := by
      unfold su2S
      congr 2
      dsimp only [z1, θ]
      ring
    have h0 : su2S k z0 r = Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin θ := by
      unfold su2S
      congr 2
      dsimp only [z0, θ]
      ring
    rw [h1, h0, Real.sin_two_mul]
    field_simp [hsqrt_ne, hsin_ne]
    rfl
  have htrig_id : ∀ (a : ℝ) (θ : ℝ),
      2 * Real.cos θ * Real.sin (a * θ) = Real.sin ((a + 1) * θ) + Real.sin ((a - 1) * θ) := by
    intro a θ
    have hadd : (a + 1) * θ = a * θ + θ := by ring
    have hsub : (a - 1) * θ = a * θ - θ := by ring
    rw [hadd, hsub, Real.sin_add, Real.sin_sub]
    ring
  have hstep : ∀ r : Fin (k + 1),
      su2S k z1 r * su2S k j r / su2S k z0 r =
        (if h : j.val + 1 < k + 1 then su2S k ⟨j.val + 1, h⟩ r else 0) +
        (if h : 0 < j.val then su2S k ⟨j.val - 1, by omega⟩ r else 0) := by
    intro r
    let θ := Real.pi * ((r.val : ℝ) + 1) / ((k : ℝ) + 2)
    have hmul : su2S k z1 r * su2S k j r / su2S k z0 r = (su2S k z1 r / su2S k z0 r) * su2S k j r := by
      ring
    rw [hmul, hratio r]
    have hSj : su2S k j r = Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (((j.val : ℝ) + 1) * θ) := by
      unfold su2S; congr 2; dsimp only [θ]; ring
    rw [hSj]
    have hexpand :
        2 * Real.cos θ * (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (((j.val : ℝ) + 1) * θ)) =
          Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (((j.val : ℝ) + 2) * θ) +
          Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin ((j.val : ℝ) * θ) := by
      have := htrig_id ((j.val : ℝ) + 1) θ
      have ha1 : ((j.val : ℝ) + 1) + 1 = (j.val : ℝ) + 2 := by ring
      have ha2 : ((j.val : ℝ) + 1) - 1 = (j.val : ℝ) := by ring
      rw [ha1, ha2] at this
      calc 2 * Real.cos θ * (Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (((j.val : ℝ) + 1) * θ))
          = Real.sqrt (2 / ((k : ℝ) + 2)) * (2 * Real.cos θ * Real.sin (((j.val : ℝ) + 1) * θ)) := by ring
        _ = Real.sqrt (2 / ((k : ℝ) + 2)) * (Real.sin (((j.val : ℝ) + 2) * θ) + Real.sin ((j.val : ℝ) * θ)) := by
            rw [this]
        _ = _ := by ring
    rw [hexpand]
    have hhi :
        Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin (((j.val : ℝ) + 2) * θ) =
          if h : j.val + 1 < k + 1 then su2S k ⟨j.val + 1, h⟩ r else 0 := by
      by_cases h : j.val + 1 < k + 1
      · rw [dif_pos h]
        unfold su2S; congr 2; dsimp only [θ]; push_cast; ring
      · rw [dif_neg h]
        have hjk : j.val = k := by have := j.isLt; omega
        rw [hjk]
        have harg : ((k : ℝ) + 2) * θ = ((r.val + 1 : ℕ) : ℝ) * Real.pi := by
          dsimp only [θ]
          have hden : (k : ℝ) + 2 ≠ 0 := by positivity
          push_cast; field_simp [hden]
        rw [harg, Real.sin_nat_mul_pi, mul_zero]
    have hlo :
        Real.sqrt (2 / ((k : ℝ) + 2)) * Real.sin ((j.val : ℝ) * θ) =
          if h : 0 < j.val then su2S k ⟨j.val - 1, by omega⟩ r else 0 := by
      by_cases h : 0 < j.val
      · rw [dif_pos h]
        unfold su2S; congr 2; dsimp only [θ]
        rw [Nat.cast_sub (by omega)]
        push_cast; ring
      · rw [dif_neg h]
        have hj0 : j.val = 0 := by omega
        rw [hj0]; simp
    rw [hhi, hlo]
  unfold verlindeFusion
  have hsum :
      ∑ r : Fin (k + 1), su2S k z1 r * su2S k j r * su2S k m r / su2S k z0 r =
        (if h : j.val + 1 < k + 1 then
          ∑ r : Fin (k + 1), su2S k ⟨j.val + 1, h⟩ r * su2S k r m else 0) +
        (if h : 0 < j.val then
          ∑ r : Fin (k + 1), su2S k ⟨j.val - 1, by omega⟩ r * su2S k r m else 0) := by
    have hterm : ∀ r : Fin (k + 1),
        su2S k z1 r * su2S k j r * su2S k m r / su2S k z0 r =
          (if h : j.val + 1 < k + 1 then su2S k ⟨j.val + 1, h⟩ r * su2S k r m else 0) +
          (if h : 0 < j.val then su2S k ⟨j.val - 1, by omega⟩ r * su2S k r m else 0) := by
      intro r
      have h1 := hstep r
      have h2 : su2S k z1 r * su2S k j r * su2S k m r / su2S k z0 r =
          (su2S k z1 r * su2S k j r / su2S k z0 r) * su2S k r m := by
        rw [su2S_symm k m r]; ring
      rw [h2, h1, add_mul]
      split_ifs <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    · by_cases h : j.val + 1 < k + 1 <;> simp [h]
    · by_cases h : 0 < j.val <;> simp [h]
  change ∑ r : Fin (k + 1), su2S k z1 r * su2S k j r * su2S k m r / su2S k z0 r = _
  rw [hsum]
  by_cases h1 : j.val + 1 < k + 1 <;> by_cases h2 : 0 < j.val
  · rw [dif_pos h1, dif_pos h2, su2S_orthog, su2S_orthog]
    by_cases hm1 : (⟨j.val + 1, h1⟩ : Fin (k + 1)) = m
    · have hval : j.val + 1 = m.val := congrArg Fin.val hm1
      have hne2 : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) ≠ m := fun heq => by
        have := congrArg Fin.val heq; dsimp at this; omega
      rw [if_pos hm1, if_neg hne2, if_pos (Or.inl hval), add_zero]
    · by_cases hm2 : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) = m
      · have hval : m.val + 1 = j.val := by
          have := congrArg Fin.val hm2; dsimp at this; omega
        rw [if_neg hm1, if_pos hm2, if_pos (Or.inr hval), zero_add]
      · have hnot : ¬ (j.val + 1 = m.val ∨ m.val + 1 = j.val) := by
          rintro (ha | hb)
          · exact hm1 (Fin.ext ha)
          · exact hm2 (Fin.ext (by dsimp; omega))
        rw [if_neg hm1, if_neg hm2, if_neg hnot, add_zero]
  · rw [dif_pos h1, dif_neg h2, su2S_orthog, add_zero]
    have hj0 : j.val = 0 := by omega
    by_cases hm1 : (⟨j.val + 1, h1⟩ : Fin (k + 1)) = m
    · have hval : j.val + 1 = m.val := congrArg Fin.val hm1
      rw [if_pos hm1, if_pos (Or.inl hval)]
    · have hnot : ¬ (j.val + 1 = m.val ∨ m.val + 1 = j.val) := by
        rintro (ha | hb)
        · exact hm1 (Fin.ext ha)
        · omega
      rw [if_neg hm1, if_neg hnot]
  · rw [dif_neg h1, dif_pos h2, su2S_orthog, zero_add]
    have hjk : j.val = k := by have := j.isLt; omega
    by_cases hm2 : (⟨j.val - 1, by omega⟩ : Fin (k + 1)) = m
    · have hval : m.val + 1 = j.val := by
        have := congrArg Fin.val hm2; dsimp at this; omega
      rw [if_pos hm2, if_pos (Or.inr hval)]
    · have hnot : ¬ (j.val + 1 = m.val ∨ m.val + 1 = j.val) := by
        rintro (ha | hb)
        · have := m.isLt; omega
        · exact hm2 (Fin.ext (by dsimp; omega))
      rw [if_neg hm2, if_neg hnot]
  · exfalso; have := j.isLt; omega

/-! ### Section 3: Verlinde Genus-$g$ Dimension & Frobenius TQFT -/

lemma verlindeDim_props (k : ℕ) :
    verlindeDim k 0 = 1 ∧
    verlindeDim k 1 = (k : ℝ) + 1 ∧
    (∀ g : ℕ, 0 < verlindeDim k g) ∧
    (∀ g : ℕ, frobeniusGenusPartition (fun r => (su2S k ⟨0, Nat.zero_lt_succ k⟩ r) ^ 2) g =
      verlindeDim k g) := by
  let z0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold verlindeDim
    have h1 : ∑ r : Fin (k + 1), (su2S k z0 r) ^ (2 - 2 * (0 : ℤ)) =
        ∑ r : Fin (k + 1), su2S k z0 r * su2S k r z0 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [su2S_symm k r z0]
      norm_num [sq]
    change ∑ r : Fin (k + 1), (su2S k z0 r) ^ (2 - 2 * (0 : ℤ)) = 1
    rw [h1, su2S_orthog k z0 z0, if_pos rfl]
  · unfold verlindeDim
    simp
  · intro g
    unfold verlindeDim
    apply Finset.sum_pos
    · intro r _
      exact zpow_pos (su2S_zero_pos k r) _
    · exact ⟨z0, Finset.mem_univ z0⟩
  · intro g
    unfold frobeniusGenusPartition verlindeDim
    refine Finset.sum_congr rfl fun r _ => ?_
    have hne : su2S k z0 r ≠ 0 := ne_of_gt (su2S_zero_pos k r)
    have h1 : ((su2S k z0 r) ^ 2)⁻¹ ^ g = (su2S k z0 r) ^ (-(2 * (g : ℤ))) := by
      rw [inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg]
      congr 1
    have h2 : (su2S k z0 r) ^ (2 : ℕ) = (su2S k z0 r) ^ (2 : ℤ) := (zpow_natCast _ 2).symm
    change (su2S k z0 r) ^ 2 * ((su2S k z0 r) ^ 2)⁻¹ ^ g = (su2S k z0 r) ^ (2 - 2 * (g : ℤ))
    rw [h1, h2, ← zpow_add₀ hne]
    congr 1

/-! ### Section 4: Exact Chern–Simons Level Quantization -/

lemma chern_simons_level_quantization (k : ℝ) :
    (∀ n : ℤ, Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi * (n : ℂ))) = 1) ↔
      ∃ m : ℤ, k = (m : ℝ) := by
  constructor
  · intro h
    have h1 := h 1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨m, hm⟩
    have hm' : ((k : ℂ) - (m : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
      simp only [Int.cast_one, mul_one] at hm
      linear_combination hm
    have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hkm : (k : ℂ) = (m : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp hm').resolve_right hpi_ne)
    refine ⟨m, ?_⟩
    exact Complex.ofReal_injective (by simpa using hkm)
  · rintro ⟨m, rfl⟩ n
    have hexp : Complex.I * ((m : ℝ) : ℂ) * (2 * Real.pi * (n : ℂ)) =
        ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hexp]
    exact Complex.exp_int_mul_two_pi_mul_I (m * n)

/-! ### Final Assembly -/

theorem main_proof : type_of% @OMA.S_mo_361940.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    exact ⟨su2S_symm k, su2S_orthog k, fun j => ⟨su2S_zero_pos k j, quantumDim_pos k j⟩,
      total_quantumDim_sq k⟩
  · exact ⟨verlinde_axioms, verlinde_diagonalization, verlinde_fundamental_A_dynkin⟩
  · exact verlindeDim_props
  · exact chern_simons_level_quantization

end OMA.P_mo_361940

theorem OMA.solution : type_of% @OMA.S_mo_361940.main :=
  OMA.P_mo_361940.main_proof
