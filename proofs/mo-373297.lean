import OMAStatements.S_mo_373297

open OMA.S_mo_373297 Matrix

lemma tr3 (a b c d e f g' h i : ℝ) :
    (!![a, b, c; d, e, f; g', h, i])ᵀ = !![a, d, g'; b, e, h; c, f, i] := by
  ext x y; fin_cases x <;> fin_cases y <;> rfl

lemma m0 : M 0 = !![-1, 0, 0; 2, 1, 0; 2, 0, 1] := rfl
lemma m1 : M 1 = !![1, 2, 0; 0, -1, 0; 0, 2, 1] := rfl
lemma m2 : M 2 = !![1, 0, 2; 0, 1, 2; 0, 0, -1] := rfl

lemma gval : g = !![-1, -2, -6; 2, 3, 10; 2, 6, 15] := by
  unfold g
  rw [m0, m1, m2, Matrix.mul_fin_three, Matrix.mul_fin_three]
  norm_num

lemma inv_iso : ∀ i, M i * M i = 1 ∧ (M i)ᵀ * Q * M i = Q := by
  intro i
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals
    simp only [m0, m1, m2, Q, tr3, Matrix.mul_fin_three, Matrix.one_fin_three]
    norm_num

lemma giso : gᵀ * Q * g = Q := by
  rw [gval]
  unfold Q
  rw [tr3, Matrix.mul_fin_three, Matrix.mul_fin_three]
  norm_num

lemma powiso (k : ℕ) : (g ^ k)ᵀ * Q * g ^ k = Q := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, transpose_mul]
    calc gᵀ * (g ^ n)ᵀ * Q * (g ^ n * g) = gᵀ * ((g ^ n)ᵀ * Q * g ^ n) * g := by
          simp only [Matrix.mul_assoc]
      _ = Q := by rw [ih, giso]

lemma bil (A : Matrix (Fin 3) (Fin 3) ℝ) (h : Aᵀ * Q * A = Q) (u w : Fin 3 → ℝ) :
    (A *ᵥ u) ⬝ᵥ (Q *ᵥ (A *ᵥ w)) = u ⬝ᵥ (Q *ᵥ w) := by
  conv_rhs => rw [← h]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose]

lemma eigpow (u : Fin 3 → ℝ) (l : ℝ) (h : g *ᵥ u = l • u) (k : ℕ) :
    (g ^ k) *ᵥ u = l ^ k • u := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ']

lemma orth (u v : Fin 3 → ℝ) (l : ℝ) (h : g *ᵥ u = l • u) (k : ℕ) (hl : l ^ k ≠ 1)
    (hv : (g ^ k) *ᵥ v = v) : u ⬝ᵥ (Q *ᵥ v) = 0 := by
  have h1 := bil (g ^ k) (powiso k) u v
  rw [eigpow u l h, hv, smul_dotProduct, smul_eq_mul] at h1
  have : (l ^ k - 1) * (u ⬝ᵥ (Q *ᵥ v)) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · exact absurd (by linarith) hl
  · exact h2

lemma fixed_shape (k : ℕ) (hk : 1 ≤ k) (v : Fin 3 → ℝ) (hv : (g ^ k) *ᵥ v = v) :
    v 2 = v 0 ∧ v 1 = -3 * v 0 := by
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h2 : 2 < Real.sqrt 5 := by
    have := Real.sqrt_nonneg 5
    nlinarith
  have h3 : Real.sqrt 5 < 9 / 4 := by
    have := Real.sqrt_nonneg 5
    nlinarith
  set s := Real.sqrt 5 with hs
  set p : ℝ := (1 + s) / 2 with hp
  let up : Fin 3 → ℝ := ![1 - p, 1, p]
  let um : Fin 3 → ℝ := ![p, 1, 1 - p]
  have e1 : g *ᵥ up = (9 + 4 * s) • up := by
    rw [gval]; funext i; fin_cases i <;>
      simp [up, hp, mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith
  have e2 : g *ᵥ um = (9 - 4 * s) • um := by
    rw [gval]; funext i; fin_cases i <;>
      simp [um, hp, mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith
  have l1 : (9 + 4 * s) ^ k ≠ 1 := by
    have : 1 < (9 + 4 * s) ^ k := one_lt_pow₀ (by linarith) (by omega)
    exact ne_of_gt this
  have l2 : (9 - 4 * s) ^ k ≠ 1 := by
    have : (9 - 4 * s) ^ k < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    exact ne_of_lt this
  have o1 := orth up v _ e1 k l1 hv
  have o2 := orth um v _ e2 k l2 hv
  simp [up, um, Q, mulVec, dotProduct, Fin.sum_univ_three] at o1 o2
  have d : s * (v 0 - v 2) = 0 := by
    rw [hp] at o1 o2; linear_combination (1/2 : ℝ) * o1 - (1/2 : ℝ) * o2
  have h02 : v 2 = v 0 := by
    rcases mul_eq_zero.mp d with h | h
    · linarith
    · linarith
  refine ⟨h02, ?_⟩
  rw [h02] at o1
  linear_combination (1/2 : ℝ) * o1

lemma qform (v : Fin 3 → ℝ) : q v = 4 * (v 0 * v 1 + v 0 * v 2 + v 1 * v 2) := by
  simp [q, Q, mulVec, dotProduct, Fin.sum_univ_three]
  ring

lemma neg_part (k : ℕ) (hk : 1 ≤ k) (v : Fin 3 → ℝ) (hv : (g ^ k) *ᵥ v = v) : q v ≤ 0 := by
  obtain ⟨a, b⟩ := fixed_shape k hk v hv
  rw [qform, a, b]
  nlinarith [sq_nonneg (v 0)]

theorem OMA.solution : type_of% @OMA.S_mo_373297.main := by
  have pos : 0 < q ![1, 1, 1] := by
    rw [qform]
    have h2 : (![1, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
    simp [h2]
    norm_num
  refine ⟨inv_iso, giso, neg_part, ?_, ?_, pos⟩
  · intro v hv
    obtain ⟨a, b⟩ := fixed_shape 1 le_rfl v (by rwa [pow_one])
    rw [gval] at hv
    have h0 := congrFun hv 0
    simp [mulVec, dotProduct, Fin.sum_univ_three] at h0
    rw [a, b] at h0
    have z : v 0 = 0 := by linarith
    funext i
    fin_cases i
    · exact z
    · change v 1 = 0
      rw [b, z]; ring
    · change v 2 = 0
      rw [a, z]
  · intro k hk h
    have := neg_part k hk ![1, 1, 1] (by rw [h, one_mulVec])
    linarith
