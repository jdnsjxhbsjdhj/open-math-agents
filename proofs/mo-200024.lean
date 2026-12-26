import OMAStatements.S_mo_200024

open OMA.S_mo_200024
open scoped BigOperators

private noncomputable def diagSU (θ : ℝ) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![Complex.exp (Complex.I * θ), Complex.exp (-(Complex.I * θ))],
    by
      constructor
      · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.diagonal] <;>
          rw [← Complex.exp_conj, ← Complex.exp_add] <;>
          simp [Complex.conj_I, Complex.conj_ofReal]
      · simp [Matrix.det_diagonal, ← Complex.exp_add]⟩

private noncomputable def weight (d : ℕ) (θ : ℝ) (k : Fin (d + 1)) : ℂ :=
  Complex.exp (Complex.I * ((((d : ℤ) - 2 * (k.val : ℤ) : ℤ) : ℂ) * θ))

private theorem diag_mono (d : ℕ) (θ : ℝ) (k : Fin (d + 1)) :
    su2Act (diagSU θ) (mono d k) = weight d θ k • mono d k := by
  funext z
  have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
  have hcast : ((d - k.val : ℕ) : ℂ) = (d : ℂ) - k.val := Nat.cast_sub hk
  simp [su2Act, diagSU, mono, weight, Fin.sum_univ_two, Matrix.diagonal_apply,
    mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_add, hcast]
  rw [show Complex.I * ((↑d - 2 * (↑k.val : ℂ)) * ↑θ) =
    (↑d - ↑k.val) * (Complex.I * ↑θ) + -(↑k.val * (Complex.I * ↑θ)) by ring,
    Complex.exp_add]
  ring

private theorem act_sum (g : Matrix.specialUnitaryGroup (Fin 2) ℂ) {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) (v : ι → (Fin 2 → ℂ) → ℂ) :
    su2Act g (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • su2Act g (v i) := by
  ext z
  simp [su2Act, Finset.sum_apply]

private theorem act_mem (d : ℕ) (g : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ HomogPoly d) :
    su2Act g f ∈ HomogPoly d := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf
  rw [act_sum]
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
  let a (i : Fin 2) (m j : ℕ) : ℂ :=
    g.val 0 i ^ (m - j) * g.val 1 i ^ j * (m.choose j : ℂ)
  have he : su2Act g (mono d k) =
      ∑ j ∈ Finset.range (d - k.val + 1), ∑ l ∈ Finset.range (k.val + 1),
        (a 0 (d - k.val) j * a 1 k.val l) •
          (fun z : Fin 2 → ℂ => z 0 ^ (d - (j + l)) * z 1 ^ (j + l)) := by
    ext z
    simp only [su2Act, mono, Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [add_comm (g.val 0 0 * z 0), add_comm (g.val 0 1 * z 0),
      add_pow, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hj' := Finset.mem_range.mp hj
    have hl' := Finset.mem_range.mp hl
    have h : d - (j + l) = (d - k.val - j) + (k.val - l) := by omega
    simp only [a, mul_pow, h, pow_add]
    ring
  change su2Act g (mono d k) ∈ HomogPoly d
  rw [he]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.sum_mem
  intro l hl
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨j + l, by
    have := Finset.mem_range.mp hj
    have := Finset.mem_range.mp hl
    omega⟩, rfl⟩

private theorem isolate (d : ℕ) (θ : ℝ)
    (hinj : Function.Injective (weight d θ))
    (W : Submodule ℂ ((Fin 2 → ℂ) → ℂ))
    (hW : ∀ g f, f ∈ W → su2Act g f ∈ W)
    (s : Finset (Fin (d + 1))) (c : Fin (d + 1) → ℂ)
    (hc : (∑ i ∈ s, c i • mono d i) ∈ W) :
    ∀ k ∈ s, c k • mono d k ∈ W := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    let b : Fin (d + 1) → ℂ := fun i => c i * weight d θ i - weight d θ j * c i
    have hm := W.sub_mem (hW (diagSU θ) _ hc) (W.smul_mem (weight d θ j) hc)
    rw [act_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj] at hm
    simp only [diag_mono, smul_smul, ← sub_smul, mul_comm (c j) (weight d θ j),
      sub_self, zero_smul, zero_add] at hm
    have hs (i) (hi : i ∈ s) : c i • mono d i ∈ W := by
      have ht := ih b hm i hi
      have hn : weight d θ i - weight d θ j ≠ 0 :=
        sub_ne_zero.mpr (hinj.ne (fun e => hj (e ▸ hi)))
      have he : b i = (weight d θ i - weight d θ j) * c i := by dsimp [b]; ring
      rw [he, ← smul_smul] at ht
      simpa [smul_smul, hn] using W.smul_mem (weight d θ i - weight d θ j)⁻¹ ht
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [Finset.sum_insert hj] at hc
      simpa using W.sub_mem hc (W.sum_mem hs)
    · exact hs k hk

private theorem distinct_weights (d : ℕ) :
    Function.Injective (weight d (1 / ((d : ℝ) + 1))) := by
  let θ : ℝ := 1 / ((d : ℝ) + 1)
  let a (k : Fin (d + 1)) : ℝ := ((d : ℝ) - 2 * k.val) * θ
  have ha (k : Fin (d + 1)) : -1 ≤ a k ∧ a k ≤ 1 := by
    have hk : (k.val : ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ k.isLt
    have hz : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    have hp : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    dsimp [a, θ]
    rw [mul_one_div, le_div_iff₀ hp, div_le_iff₀ hp]
    constructor <;> linarith
  have he (k : Fin (d + 1)) : weight d θ k = Complex.exp (Complex.I * (a k : ℂ)) := by
    simp [weight, a]
  intro i j h
  change weight d θ i = weight d θ j at h
  rw [he, he] at h
  have hb (k : Fin (d + 1)) :
      -Real.pi < (Complex.I * (a k : ℂ)).im ∧
        (Complex.I * (a k : ℂ)).im ≤ Real.pi := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, one_mul, zero_add]
    obtain ⟨hl, hu⟩ := ha k
    constructor <;> linarith [Real.pi_gt_three]
  have hh := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hb i).1 (hb i).2 (hb j).1 (hb j).2 h
  have hh' := congrArg Complex.im hh
  simp [Complex.mul_im] at hh'
  have hθ : θ ≠ 0 := by dsimp [θ]; positivity
  have hval := mul_right_cancel₀ hθ hh'
  apply Fin.ext
  have : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast this

private noncomputable def rotSU : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![3 / 5, 4 / 5; -(4 / 5), 3 / 5], by
    constructor
    · rw [SetLike.mem_coe, Matrix.mem_unitaryGroup_iff]
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.star_def, map_ofNat]
    · change Matrix.det !![(3 : ℂ) / 5, 4 / 5; -(4 / 5), 3 / 5] = 1
      norm_num [Matrix.det_fin_two_of]⟩

private theorem rot_zero (d : ℕ) :
    su2Act rotSU (mono d 0) =
      ∑ k : Fin (d + 1), (((3 : ℂ) / 5) ^ (d - k.val) *
        (-(4 / 5 : ℂ)) ^ k.val * (d.choose k.val : ℂ)) • mono d k := by
  ext z
  simp only [su2Act, mono, Fin.sum_univ_two, rotSU, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Fin.val_zero, Nat.sub_zero, pow_zero,
    mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change ((3 / 5 : ℂ) * z 0 + -(4 / 5 : ℂ) * z 1) ^ d = _
  rw [add_comm, add_pow, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (3 / 5 : ℂ) ^ (d - i) * (-(4 / 5 : ℂ)) ^ i * (d.choose i : ℂ) *
      (z 0 ^ (d - i) * z 1 ^ i)) (d + 1)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_pow]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_200024.main := by
  classical
  intro d
  refine ⟨fun g f hf => act_mem d g hf, diag_mono d, ?_⟩
  intro W hle hW hne
  have extract (c : Fin (d + 1) → ℂ) (hc : (∑ i, c i • mono d i) ∈ W)
      (k : Fin (d + 1)) (hk : c k ≠ 0) : mono d k ∈ W := by
    have h := isolate d _ (distinct_weights d) W hW Finset.univ c hc k (Finset.mem_univ _)
    simpa [smul_smul, hk] using W.smul_mem (c k)⁻¹ h
  obtain ⟨f, hf, hn⟩ := W.ne_bot_iff.mp hne
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hle hf)
  have hex : ∃ k, c k ≠ 0 := by
    by_contra! h
    exact hn (by simp [h])
  obtain ⟨k, hk⟩ := hex
  have hrot := hW rotSU _ (extract c hf k hk)
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hle hrot)
  change (∑ i, b i • mono d i) = su2Act rotSU (mono d k) at hb
  have hb0 : b 0 ≠ 0 := by
    have e := congrFun hb (![1, 0] : Fin 2 → ℂ)
    rw [Finset.sum_apply, Finset.sum_eq_single 0] at e
    · simp [mono, su2Act, rotSU, Fin.sum_univ_two] at e
      rw [e]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
    · intro i _ hi
      have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [mono, zero_pow hv]
    · simp
  have hm := hW rotSU _ (extract b (hb ▸ hrot) 0 hb0)
  rw [rot_zero] at hm
  refine le_antisymm hle (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  apply extract _ hm i
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ (by norm_num)))
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne')
