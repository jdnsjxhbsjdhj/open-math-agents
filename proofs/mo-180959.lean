import OMAStatements.S_mo_180959

open OMA.S_mo_180959
open scoped BigOperators

private theorem phase (x : ℤ) :
    Complex.exp (Complex.I * ((x : ℝ) * Real.pi / 8 : ℝ)) = 1 ↔ (16 : ℤ) ∣ x := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have h := congrArg Complex.im hn
    simp [Complex.mul_im, Complex.mul_re] at h
    have he : ((x : ℝ) - 16 * (n : ℝ)) * Real.pi = 0 := by
      linear_combination 8 * h
    have hx : (x : ℝ) = 16 * (n : ℝ) := sub_eq_zero.mp
      ((mul_eq_zero.mp he).resolve_right Real.pi_ne_zero)
    exact ⟨n, by exact_mod_cast hx⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

private theorem amb_phase (k s : ℤ) :
    Complex.exp (Complex.I * (csAmb k s : ℂ)) = 1 ↔ (16 : ℤ) ∣ k * s := by
  have h : csAmb k s = ((k * s : ℤ) : ℝ) * Real.pi / 8 := by
    unfold csAmb
    push_cast
    ring
  rw [h, phase]

theorem OMA.solution : type_of% @OMA.S_mo_180959.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k p s
    constructor
    · field_simp [Real.pi_ne_zero]
      <;> ring
    · intro h
      rw [h]
      unfold csAmb
      ring
  · intro k
    simp only [amb_phase]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h
      simpa using h 1
    · intro h s
      exact dvd_mul_of_dvd_left h s
    · intro h
      obtain ⟨n, hn⟩ := h 1
      refine ⟨n, ?_⟩
      simp only [mul_one] at hn
      omega
    · rintro ⟨n, rfl⟩ m
      exact ⟨n * m, by ring⟩
    · intro m
      exact ⟨k * m, by ring⟩
  · intro N F hF
    have hij (i j : Fin N) : F j i = -F i j := by
      have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) hF
      simpa using h
    have htr : -(F * F).trace = ∑ i : Fin N, ∑ j : Fin N, (F i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hij i j]
      ring
    refine ⟨htr, ?_, ?_⟩
    · rw [htr]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    · rw [htr]
      constructor
      · intro hz
        have hr := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (F i j))).mp hz
        ext i j
        have hc := (Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ => sq_nonneg (F i j))).mp (hr i (Finset.mem_univ i))
        have hs := hc j (Finset.mem_univ j)
        simpa using hs
      · rintro rfl
        simp
  · intro N A t hA
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    have hd (i j : Fin N) := ((hA i j).hasDerivAt).mul ((hA j i).hasDerivAt)
    have hs : HasDerivAt
        (fun s => ∑ i : Fin N, ∑ j : Fin N, A s i j * A s j i)
        (∑ i : Fin N, ∑ j : Fin N,
          (deriv (fun s => A s i j) t * A t j i +
            A t i j * deriv (fun s => A s j i) t)) t := by
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j _
      exact hd i j
    convert hs using 1
    simp only [Finset.sum_add_distrib]
    have he : (∑ i : Fin N, ∑ j : Fin N, A t i j * deriv (fun s => A s j i) t) =
        ∑ i : Fin N, ∑ j : Fin N, deriv (fun s => A s i j) t * A t j i := by
      rw [Finset.sum_comm]
      simp only [mul_comm (A t _ _) (deriv _ _)]
    rw [he]
    ring
