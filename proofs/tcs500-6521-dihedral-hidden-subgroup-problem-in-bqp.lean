import OMAStatements.S_tcs500_6521_dihedral_hidden_subgroup_problem_in_bqp
import Mathlib

namespace OMA.S_tcs500_6521_dihedral_hidden_subgroup_problem_in_bqp

open scoped BigOperators

/-! ### Section 1: Dihedral Hidden Subgroup ↔ Hidden Shift Equivalence -/

lemma mem_hiddenSubgroup_iff {N : ℕ} (s : ZMod N) (g : DihedralGroup N) :
    g ∈ hiddenSubgroup N s ↔ g = DihedralGroup.r 0 ∨ g = DihedralGroup.sr s :=
  Iff.rfl

theorem hidesSubgroup_iff_hiddenShift (N : ℕ) (α : Type) (s : ZMod N)
    (f : DihedralGroup N → α) :
    HidesSubgroup s f ↔
      Function.Injective (fun x : ZMod N => f (DihedralGroup.r x)) ∧
      ∀ x : ZMod N, f (DihedralGroup.sr (x + s)) = f (DihedralGroup.r x) := by
  constructor
  · intro hf
    constructor
    · intro x y hxy
      have hmem := (hf (DihedralGroup.r x) (DihedralGroup.r y)).mp hxy
      rw [mem_hiddenSubgroup_iff] at hmem
      simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false,
        show DihedralGroup.r y * (DihedralGroup.r x)⁻¹ = DihedralGroup.r (y - x) by
          simp [sub_eq_add_neg]] at hmem
      exact (sub_eq_zero.mp hmem).symm
    · intro x
      have hmem : DihedralGroup.sr (x + s) * (DihedralGroup.r x)⁻¹ ∈ hiddenSubgroup N s := by
        rw [mem_hiddenSubgroup_iff]
        right
        simp [add_comm]
      exact ((hf (DihedralGroup.r x) (DihedralGroup.sr (x + s))).mpr hmem).symm
  · rintro ⟨hinj, hshift⟩ g₁ g₂
    rw [mem_hiddenSubgroup_iff]
    cases g₁ with
    | r x =>
      cases g₂ with
      | r y =>
        have hmul : DihedralGroup.r y * (DihedralGroup.r x)⁻¹ = DihedralGroup.r (y - x) := by
          simp [sub_eq_add_neg]
        rw [hmul]
        simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false]
        constructor
        · intro h
          have hxy := hinj h
          subst hxy; ring
        · intro h
          have hxy : y = x := sub_eq_zero.mp h
          subst hxy; rfl
      | sr y =>
        have hmul : DihedralGroup.sr y * (DihedralGroup.r x)⁻¹ = DihedralGroup.sr (y - x) := by
          simp [sub_eq_add_neg]
        rw [hmul]
        simp only [reduceCtorEq, DihedralGroup.sr.injEq, false_or]
        have hy : f (DihedralGroup.sr y) = f (DihedralGroup.r (y - s)) := by
          have := hshift (y - s)
          simpa [sub_add_cancel] using this
        rw [hy]
        constructor
        · intro h
          have hxy := hinj h
          rw [hxy]; ring
        · intro h
          have hxy : x = y - s := by
            calc x = y - (y - x) := by ring
              _ = y - s := by rw [h]
          rw [hxy]
    | sr x =>
      have hx : f (DihedralGroup.sr x) = f (DihedralGroup.r (x - s)) := by
        have := hshift (x - s)
        simpa [sub_add_cancel] using this
      cases g₂ with
      | r y =>
        have hmul : DihedralGroup.r y * (DihedralGroup.sr x)⁻¹ = DihedralGroup.sr (x - y) := by
          simp
        rw [hmul]
        simp only [reduceCtorEq, DihedralGroup.sr.injEq, false_or]
        rw [hx]
        constructor
        · intro h
          have hxy := hinj h
          rw [← hxy]; ring
        · intro h
          have hxy : x - s = y := by
            calc x - s = x - (x - y) := by rw [← h]
              _ = y := by ring
          rw [hxy]
      | sr y =>
        have hy : f (DihedralGroup.sr y) = f (DihedralGroup.r (y - s)) := by
          have := hshift (y - s)
          simpa [sub_add_cancel] using this
        have hmul : DihedralGroup.sr y * (DihedralGroup.sr x)⁻¹ = DihedralGroup.r (x - y) := by
          simp
        rw [hmul]
        simp only [DihedralGroup.r.injEq, reduceCtorEq, or_false]
        rw [hx, hy]
        constructor
        · intro h
          have hxy := hinj h
          have : x = y := by
            calc x = (x - s) + s := by ring
              _ = (y - s) + s := by rw [hxy]
              _ = y := by ring
          subst this; ring
        · intro h
          have : x = y := sub_eq_zero.mp h
          subst this; rfl

/-! ### Section 2: `N`-th Root of Unity Characters & Orthogonality -/

lemma neZero_cast_C (N : ℕ) [NeZero N] : (N : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (NeZero.ne N)

lemma pos_cast_R (N : ℕ) [NeZero N] : (0 : ℝ) < (N : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))

lemma rootOfUnity_zero (N : ℕ) [NeZero N] : rootOfUnity N 0 = 1 := by
  unfold rootOfUnity
  simp

lemma rootOfUnity_add (N : ℕ) [NeZero N] (a b : ZMod N) :
    rootOfUnity N (a + b) = rootOfUnity N a * rootOfUnity N b := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := neZero_cast_C N
  have hval : (a.val + b.val : ℕ) = (a + b).val + ((a.val + b.val) / N) * N := by
    have h1 := ZMod.val_add a b
    have h2 := Nat.mod_add_div (a.val + b.val) N
    rw [h1]
    linarith
  have hvalC : ((a.val : ℂ) + (b.val : ℂ)) =
      ((a + b).val : ℂ) + (((a.val + b.val) / N : ℕ) : ℂ) * (N : ℂ) := by
    exact_mod_cast hval
  have hexp_eq :
      2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ) +
      2 * Real.pi * Complex.I * (b.val : ℂ) / (N : ℂ) =
      2 * Real.pi * Complex.I * ((a + b).val : ℂ) / (N : ℂ) +
      (((a.val + b.val) / N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [← add_div, ← mul_add, hvalC]
    field_simp [hN]
  rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

lemma rootOfUnity_neg (N : ℕ) [NeZero N] (a : ZMod N) :
    rootOfUnity N (-a) = (rootOfUnity N a)⁻¹ := by
  have h : rootOfUnity N (-a) * rootOfUnity N a = 1 := by
    rw [← rootOfUnity_add, neg_add_cancel, rootOfUnity_zero]
  exact eq_inv_of_mul_eq_one_left h

lemma rootOfUnity_sub (N : ℕ) [NeZero N] (a b : ZMod N) :
    rootOfUnity N (a - b) = rootOfUnity N a * (rootOfUnity N b)⁻¹ := by
  rw [sub_eq_add_neg, rootOfUnity_add, rootOfUnity_neg]

lemma star_rootOfUnity (N : ℕ) [NeZero N] (a : ZMod N) :
    star (rootOfUnity N a) = rootOfUnity N (-a) := by
  rw [rootOfUnity_neg]
  unfold rootOfUnity
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  ring

lemma norm_rootOfUnity (N : ℕ) [NeZero N] (a : ZMod N) :
    ‖rootOfUnity N a‖ = 1 := by
  unfold rootOfUnity
  have hrew : 2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [hrew, Complex.norm_exp_ofReal_mul_I]

lemma rootOfUnity_pow_nat (N : ℕ) [NeZero N] (a : ZMod N) :
    ∀ m : ℕ, rootOfUnity N (a * (m : ZMod N)) = (rootOfUnity N a) ^ m
  | 0 => by simp [rootOfUnity_zero]
  | m + 1 => by
      rw [Nat.cast_succ, mul_add, mul_one, rootOfUnity_add, rootOfUnity_pow_nat N a m, pow_succ]

lemma rootOfUnity_eq_one_iff (N : ℕ) [NeZero N] (a : ZMod N) :
    rootOfUnity N a = 1 ↔ a = 0 := by
  constructor
  · intro h
    unfold rootOfUnity at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hN : (N : ℂ) ≠ 0 := neZero_cast_C N
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      exact mul_ne_zero (by exact_mod_cast h2pi) Complex.I_ne_zero
    have hmul : (a.val : ℂ) = (m : ℂ) * (N : ℂ) := by
      have h1 : 2 * Real.pi * Complex.I * (a.val : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by
        calc 2 * Real.pi * Complex.I * (a.val : ℂ)
            = (2 * Real.pi * Complex.I * (a.val : ℂ) / (N : ℂ)) * (N : ℂ) :=
              (div_mul_cancel₀ _ hN).symm
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) * (N : ℂ) := by rw [hm]
      have h2 : (2 * Real.pi * Complex.I) * (a.val : ℂ) =
          (2 * Real.pi * Complex.I) * ((m : ℂ) * (N : ℂ)) := by
        linear_combination h1
      exact mul_left_cancel₀ hpi h2
    have hmulZ : (a.val : ℤ) = m * (N : ℤ) := by exact_mod_cast hmul
    have hlt : a.val < N := a.val_lt
    have hm0 : m = 0 := by nlinarith
    subst hm0
    have ha0 : a.val = 0 := by
      simp only [zero_mul, Nat.cast_eq_zero] at hmulZ
      exact hmulZ
    exact (ZMod.val_eq_zero a).mp ha0
  · rintro rfl
    exact rootOfUnity_zero N

/-- Exact character orthogonality sum on `ZMod N`. -/
lemma sum_rootOfUnity_mul (N : ℕ) [NeZero N] (d : ZMod N) :
    ∑ k : ZMod N, rootOfUnity N (d * k) = if d = 0 then (N : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [rootOfUnity_zero, ZMod.card]
  · rw [if_neg hd]
    set S : ℂ := ∑ k : ZMod N, rootOfUnity N (d * k)
    have hshift : rootOfUnity N d * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hstep : ∀ k : ZMod N,
          rootOfUnity N d * rootOfUnity N (d * k) = rootOfUnity N (d * (k + 1)) := by
        intro k
        rw [← rootOfUnity_add]
        congr 1; ring
      simp_rw [hstep]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun k => rootOfUnity N (d * k))
    have hfac : (rootOfUnity N d - 1) * S = 0 := by linear_combination hshift
    have hne : rootOfUnity N d - 1 ≠ 0 := by
      intro h0
      exact hd ((rootOfUnity_eq_one_iff N d).mp (sub_eq_zero.mp h0))
    exact (mul_eq_zero.mp hfac).resolve_left hne

/-! ### Section 3: QFT Unitarity & Dihedral Coset-State Reduction -/

lemma inv_sqrt_mul_self_C (N : ℕ) [NeZero N] :
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * (N : ℂ) = 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := pos_cast_R N
  have hR : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) * (N : ℝ) = 1 := by
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hNpos)
    have hne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
    field_simp [hne]
    linarith
  exact_mod_cast hR

lemma inv_sqrt2_mul_self_C :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) * 2 = 1 := by
  have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) * 2 = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hne]
    linarith
  exact_mod_cast hR

lemma qftMatrix_isUnitary (N : ℕ) [NeZero N] :
    (qftMatrix N).conjTranspose * qftMatrix N = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, qftMatrix,
    Matrix.of_apply]
  have hterm : ∀ k : ZMod N,
      star (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * x)) *
        (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * y)) =
      (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
        rootOfUnity N ((y - x) * k) := by
    intro k
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_rootOfUnity]
    have hmul : rootOfUnity N (-(k * x)) * rootOfUnity N (k * y) =
        rootOfUnity N ((y - x) * k) := by
      rw [← rootOfUnity_add]
      congr 1; ring
    calc ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (-(k * x)) *
          (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * y))
        = (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            (rootOfUnity N (-(k * x)) * rootOfUnity N (k * y)) := by ring
      _ = (((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ)) *
            rootOfUnity N ((y - x) * k) := by rw [hmul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_rootOfUnity_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, ↓reduceIte]
    exact inv_sqrt_mul_self_C N
  · have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    rw [if_neg hne, if_neg hxy, mul_zero]

theorem qft_coset_spec (N : ℕ) [NeZero N] :
    (qftMatrix N).conjTranspose * qftMatrix N = 1 ∧
    ∀ (s x k : ZMod N),
      (∀ b : Bool,
        applyQFT2 N (cosetState N s x) (b, k) =
          ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * x) *
            kuperbergState N s k b) ∧
      (∑ b : Bool, ‖applyQFT2 N (cosetState N s x) (b, k)‖ ^ 2 = 1 / (N : ℝ)) := by
  refine ⟨qftMatrix_isUnitary N, fun s x k => ?_⟩
  have hamp : ∀ b : Bool,
      applyQFT2 N (cosetState N s x) (b, k) =
        ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * x) *
          kuperbergState N s k b := by
    intro b
    unfold applyQFT2 cosetState qftMatrix kuperbergState
    cases b
    · simp only [Matrix.of_apply, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx; simp [hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · simp only [Matrix.of_apply, Bool.true_eq_false, ↓reduceIte, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single (x + s)]
      · simp only [↓reduceIte]
        have hadd : rootOfUnity N (k * (x + s)) = rootOfUnity N (k * x) * rootOfUnity N (s * k) := by
          rw [← rootOfUnity_add]; congr 1; ring
        rw [hadd]; ring
      · intro y _ hy; simp [hy]
      · intro hx; exact absurd (Finset.mem_univ (x + s)) hx
  refine ⟨hamp, ?_⟩
  simp_rw [hamp]
  have hNpos : (0 : ℝ) < (N : ℝ) := pos_cast_R N
  have hnorm_kuper : ∀ b : Bool, ‖kuperbergState N s k b‖ ^ 2 = 1 / 2 := by
    intro b
    unfold kuperbergState
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      one_div, inv_pow, Real.sq_sqrt (by norm_num)]
    cases b
    · simp
    · simp [norm_rootOfUnity]
  have hnorm_fac : ∀ b : Bool,
      ‖((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * x) * kuperbergState N s k b‖ ^ 2 =
        (1 / (N : ℝ)) * (1 / 2) := by
    intro b
    rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_rootOfUnity, one_pow, mul_one,
      one_div, inv_pow, Real.sq_sqrt (le_of_lt hNpos), hnorm_kuper b]
    ring
  simp_rw [hnorm_fac]
  simp only [Fintype.sum_bool]
  ring

/-! ### Section 4: Kuperberg's Quantum Sieve Combination & Exact Parity Extraction -/

theorem kuperberg_sieve_spec (N : ℕ) [NeZero N] (s j k : ZMod N) :
    (∀ c : Bool,
      applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, false) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * kuperbergState N s (j + k) c ∧
      applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, true) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (s * k) * kuperbergState N s (j - k) c) ∧
    (∑ c : Bool, ‖applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2)
        (c, false)‖ ^ 2 = 1 / 2) ∧
    (∑ c : Bool, ‖applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2)
        (c, true)‖ ^ 2 = 1 / 2) := by
  have hamp : ∀ c : Bool,
      applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, false) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * kuperbergState N s (j + k) c ∧
      applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, true) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (s * k) * kuperbergState N s (j - k) c := by
    intro c
    unfold applyCNOT kuperbergState
    cases c
    · constructor
      · simp
      · simp; ring
    · constructor
      · simp only [Bool.false_xor, Bool.true_eq_false, ↓reduceIte]
        have hadd : rootOfUnity N (s * (j + k)) =
            rootOfUnity N (s * j) * rootOfUnity N (s * k) := by
          rw [← rootOfUnity_add]; congr 1; ring
        rw [hadd]; ring
      · simp only [Bool.true_xor, Bool.not_true, Bool.true_eq_false, ↓reduceIte, mul_one]
        have hsub : rootOfUnity N (s * k) * rootOfUnity N (s * (j - k)) =
            rootOfUnity N (s * j) := by
          rw [← rootOfUnity_add]; congr 1; ring
        calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (s * j) *
              ((1 / Real.sqrt 2 : ℝ) : ℂ)
            = ((1 / Real.sqrt 2 : ℝ) : ℂ) *
                (rootOfUnity N (s * k) * rootOfUnity N (s * (j - k))) *
                ((1 / Real.sqrt 2 : ℝ) : ℂ) := by rw [hsub]
          _ = ((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (s * k) *
                (((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (s * (j - k))) := by ring
  have hnorm_kuper : ∀ (m : ZMod N) (c : Bool), ‖kuperbergState N s m c‖ ^ 2 = 1 / 2 := by
    intro m c
    unfold kuperbergState
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      one_div, inv_pow, Real.sq_sqrt (by norm_num)]
    cases c
    · simp
    · simp [norm_rootOfUnity]
  refine ⟨hamp, ?_, ?_⟩
  · have hpt : ∀ c : Bool,
        ‖applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, false)‖ ^ 2 =
          1 / 4 := by
      intro c
      rw [(hamp c).1, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        one_div, inv_pow, Real.sq_sqrt (by norm_num), hnorm_kuper (j + k) c]
      norm_num
    simp_rw [hpt]
    simp only [Fintype.sum_bool]
    norm_num
  · have hpt : ∀ c : Bool,
        ‖applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, true)‖ ^ 2 =
          1 / 4 := by
      intro c
      rw [(hamp c).2, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_rootOfUnity, one_pow, mul_one,
        one_div, inv_pow, Real.sq_sqrt (by norm_num), hnorm_kuper (j - k) c]
      norm_num
    simp_rw [hpt]
    simp only [Fintype.sum_bool]
    norm_num

/-- Part 3b: Exact parity extraction for even `N = 2 M` (`M ≥ 1`) via Hadamard on `|ψ_M(s)⟩`. -/
theorem kuperberg_parity_spec (M : ℕ) [NeZero M] (s : ZMod (2 * M)) :
    ‖applyHadamard (kuperbergState (2 * M) s (M : ZMod (2 * M))) false‖ ^ 2 =
      (if s.val % 2 = 0 then (1 : ℝ) else 0) ∧
    ‖applyHadamard (kuperbergState (2 * M) s (M : ZMod (2 * M))) true‖ ^ 2 =
      (if s.val % 2 = 0 then (0 : ℝ) else 1) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hMval : ((M : ZMod (2 * M)).val) = M := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have homegaM : rootOfUnity (2 * M) (M : ZMod (2 * M)) = -1 := by
    unfold rootOfUnity
    rw [hMval]
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have harg : 2 * Real.pi * Complex.I * (M : ℂ) / ((2 * M : ℕ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      field_simp [hMC]
    rw [harg, Complex.exp_pi_mul_I]
  have hphase : rootOfUnity (2 * M) (s * (M : ZMod (2 * M))) =
      if s.val % 2 = 0 then (1 : ℂ) else -1 := by
    have hs_eq : s = (s.val : ZMod (2 * M)) := (ZMod.natCast_zmod_val s).symm
    have hmul_eq : s * (M : ZMod (2 * M)) = (M : ZMod (2 * M)) * (s.val : ZMod (2 * M)) := by
      rw [mul_comm s (M : ZMod (2 * M)), ← hs_eq]
    rw [hmul_eq, rootOfUnity_pow_nat, homegaM]
    rcases Nat.mod_two_eq_zero_or_one s.val with h0 | h1
    · rw [if_pos h0]
      obtain ⟨q, hq⟩ : 2 ∣ s.val := Nat.dvd_of_mod_eq_zero h0
      rw [hq, pow_mul]
      norm_num
    · rw [if_neg (by omega)]
      have hq : s.val = 2 * (s.val / 2) + 1 := by omega
      rw [hq, pow_succ, pow_mul]
      norm_num
  have h12 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have := inv_sqrt2_mul_self_C
    linear_combination this / 2
  unfold applyHadamard kuperbergState
  simp only [↓reduceIte, Bool.true_eq_false, mul_one, hphase]
  split_ifs with hpar
  · constructor
    · have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) + 1 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * 1)) = 1 := by
        linear_combination 2 * h12
      rw [hval]; norm_num
    · have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) + -1 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * 1)) = 0 := by
        ring
      rw [hval]; norm_num
  · constructor
    · have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) + 1 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -1)) = 0 := by
        ring
      rw [hval]; norm_num
    · have hval : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) + -1 * (((1 / Real.sqrt 2 : ℝ) : ℂ) * -1)) = 1 := by
        linear_combination 2 * h12
      rw [hval]; norm_num

/-! ### Section 5: Ettinger–Høyer Average Fidelity Theorem -/

lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Part 4: Ettinger–Høyer exact average squared fidelity across uniform `k ∈ ZMod N`. -/
theorem ettinger_hoyer_fidelity (N : ℕ) [NeZero N] (s s' : ZMod N) :
    (∑ k : ZMod N, ‖qubitIP (kuperbergState N s k) (kuperbergState N s' k)‖ ^ 2) / (N : ℝ) =
      if s = s' then 1 else 1 / 2 := by
  have h12 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    have := inv_sqrt2_mul_self_C
    linear_combination this / 2
  have hstar_s2 : star ((1 / Real.sqrt 2 : ℝ) : ℂ) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hip : ∀ k : ZMod N,
      qubitIP (kuperbergState N s k) (kuperbergState N s' k) =
        (1 / 2 : ℂ) * (1 + rootOfUnity N ((s' - s) * k)) := by
    intro k
    unfold qubitIP kuperbergState
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, mul_one, star_mul', star_one,
      hstar_s2, star_rootOfUnity]
    have hmul : rootOfUnity N (-(s * k)) * rootOfUnity N (s' * k) =
        rootOfUnity N ((s' - s) * k) := by
      rw [← rootOfUnity_add]; congr 1; ring
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (-(s * k)) *
          (((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (s' * k)) +
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
            (1 + rootOfUnity N (-(s * k)) * rootOfUnity N (s' * k)) := by ring
      _ = (1 / 2 : ℂ) * (1 + rootOfUnity N ((s' - s) * k)) := by rw [h12, hmul]
  have hsumC :
      ((∑ k : ZMod N, ‖qubitIP (kuperbergState N s k) (kuperbergState N s' k)‖ ^ 2 : ℝ) : ℂ) =
        if s = s' then (N : ℂ) else (N : ℂ) / 2 := by
    rw [Complex.ofReal_sum]
    have hterm : ∀ k : ZMod N,
        ((‖qubitIP (kuperbergState N s k) (kuperbergState N s' k)‖ ^ 2 : ℝ) : ℂ) =
          (1 / 4 : ℂ) * (2 + rootOfUnity N ((s' - s) * k) + rootOfUnity N ((s - s') * k)) := by
      intro k
      rw [← star_mul_self_eq_norm_sq, hip k]
      rw [star_mul', star_add, star_one, star_rootOfUnity]
      have h12star : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.star_def, Complex.conj_ofReal]
      rw [h12star]
      have hneg : -((s' - s) * k) = (s - s') * k := by ring
      have hprod : rootOfUnity N ((s - s') * k) * rootOfUnity N ((s' - s) * k) = 1 := by
        rw [← rootOfUnity_add]
        have : (s - s') * k + (s' - s) * k = 0 := by ring
        rw [this, rootOfUnity_zero]
      rw [hneg]
      calc (1 / 2 : ℂ) * (1 + rootOfUnity N ((s - s') * k)) *
            ((1 / 2 : ℂ) * (1 + rootOfUnity N ((s' - s) * k)))
          = (1 / 4 : ℂ) * (1 + rootOfUnity N ((s' - s) * k) + rootOfUnity N ((s - s') * k) +
              rootOfUnity N ((s - s') * k) * rootOfUnity N ((s' - s) * k)) := by ring
        _ = (1 / 4 : ℂ) * (2 + rootOfUnity N ((s' - s) * k) + rootOfUnity N ((s - s') * k)) := by
            rw [hprod]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      sum_rootOfUnity_mul, sum_rootOfUnity_mul]
    by_cases hss : s = s'
    · subst hss
      simp only [sub_self, ↓reduceIte]
      ring
    · have h1 : s' - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hss)
      have h2 : s - s' ≠ 0 := sub_ne_zero.mpr hss
      rw [if_neg h1, if_neg h2, if_neg hss]
      ring
  have hsumR :
      ∑ k : ZMod N, ‖qubitIP (kuperbergState N s k) (kuperbergState N s' k)‖ ^ 2 =
        if s = s' then (N : ℝ) else (N : ℝ) / 2 := by
    by_cases hss : s = s'
    · rw [if_pos hss] at hsumC ⊢
      exact_mod_cast hsumC
    · rw [if_neg hss] at hsumC ⊢
      have hcast : ((N : ℂ) / 2) = (((N : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast] at hsumC
      exact Complex.ofReal_injective hsumC
  rw [hsumR]
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt (pos_cast_R N)
  split_ifs <;> field_simp [hNne]

/-! ### Main Theorem -/

theorem main_proof :
    (∀ (N : ℕ) (α : Type) (s : ZMod N) (f : DihedralGroup N → α),
      HidesSubgroup s f ↔
        Function.Injective (fun x : ZMod N => f (DihedralGroup.r x)) ∧
        ∀ x : ZMod N, f (DihedralGroup.sr (x + s)) = f (DihedralGroup.r x)) ∧
    (∀ (N : ℕ) [NeZero N],
      (qftMatrix N).conjTranspose * qftMatrix N = 1 ∧
      ∀ (s x k : ZMod N),
        (∀ b : Bool,
          applyQFT2 N (cosetState N s x) (b, k) =
            ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) * rootOfUnity N (k * x) *
              kuperbergState N s k b) ∧
        (∑ b : Bool, ‖applyQFT2 N (cosetState N s x) (b, k)‖ ^ 2 = 1 / (N : ℝ))) ∧
    (∀ (N : ℕ) [NeZero N] (s j k : ZMod N),
      (∀ c : Bool,
        applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, false) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * kuperbergState N s (j + k) c ∧
        applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2) (c, true) =
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * rootOfUnity N (s * k) * kuperbergState N s (j - k) c) ∧
      (∑ c : Bool, ‖applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2)
          (c, false)‖ ^ 2 = 1 / 2) ∧
      (∑ c : Bool, ‖applyCNOT (fun p => kuperbergState N s j p.1 * kuperbergState N s k p.2)
          (c, true)‖ ^ 2 = 1 / 2)) ∧
    (∀ (M : ℕ) [NeZero M] (s : ZMod (2 * M)),
      ‖applyHadamard (kuperbergState (2 * M) s (M : ZMod (2 * M))) false‖ ^ 2 =
        (if s.val % 2 = 0 then (1 : ℝ) else 0) ∧
      ‖applyHadamard (kuperbergState (2 * M) s (M : ZMod (2 * M))) true‖ ^ 2 =
        (if s.val % 2 = 0 then (0 : ℝ) else 1)) ∧
    (∀ (N : ℕ) [NeZero N] (s s' : ZMod N),
      (∑ k : ZMod N, ‖qubitIP (kuperbergState N s k) (kuperbergState N s' k)‖ ^ 2) / (N : ℝ) =
        if s = s' then 1 else 1 / 2) :=
  ⟨hidesSubgroup_iff_hiddenShift, fun N _ => qft_coset_spec N,
    fun N _ => kuperberg_sieve_spec N, fun M _ => kuperberg_parity_spec M,
    fun N _ => ettinger_hoyer_fidelity N⟩

end OMA.S_tcs500_6521_dihedral_hidden_subgroup_problem_in_bqp

theorem OMA.solution :
    type_of% @OMA.S_tcs500_6521_dihedral_hidden_subgroup_problem_in_bqp.main :=
  OMA.S_tcs500_6521_dihedral_hidden_subgroup_problem_in_bqp.main_proof
