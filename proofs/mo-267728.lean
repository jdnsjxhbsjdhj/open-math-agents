import OMAStatements.S_mo_267728

open OMA.S_mo_267728

private theorem chain_bound (d : ℝ) (hd : 2 ≤ d) (k : ℕ)
    (v : Fin (k + 1) → ℝ) :
    chainQuad (k + 1) d v + (v (Fin.last k)) ^ 2 ≤ 0 ∧
    (chainQuad (k + 1) d v = 0 → v = 0) := by
  induction k with
  | zero =>
    have hform : chainQuad 1 d v = (-d) * (v 0)^2 := by
      simp [chainQuad, Fin.sum_univ_one]
    have hp := mul_nonneg (show 0 ≤ d - 2 by linarith) (sq_nonneg (v 0))
    have hl : Fin.last 0 = (0 : Fin 1) := rfl
    rw [hform, hl]
    constructor
    · nlinarith [sq_nonneg (v 0)]
    · intro h
      have hz : v 0 = 0 := by
        by_contra hn
        nlinarith [sq_pos_of_ne_zero hn]
      funext i
      rw [show i = 0 by apply Fin.ext; have hi := i.isLt; change i.val < 1 at hi; change i.val = 0; omega]
      exact hz
  | succ k ih =>
    let w : Fin (k + 1) → ℝ := fun i => v i.castSucc
    let x := w (Fin.last k)
    let y := v (Fin.last (k + 1))
    have hform : chainQuad (k + 2) d v = chainQuad (k + 1) d w + (-d) * y^2 + 2*x*y := by
      unfold chainQuad
      rw [Fin.sum_univ_castSucc (n := k + 1)]
      conv_lhs =>
        arg 2
        arg 2
        change ∑ i : Fin (k + 1), v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩
        rw [Fin.sum_univ_castSucc (n := k)]
      change
        ((∑ i : Fin (k + 1), (-d) * (w i)^2) + (-d) * y^2) +
            2 * ((∑ i : Fin k, w ⟨i.val, by omega⟩ * w ⟨i.val + 1, by omega⟩) + x*y)
          = (∑ i : Fin (k + 1), (-d) * (w i)^2) +
              2 * (∑ i : Fin k, w ⟨i.val, by omega⟩ * w ⟨i.val + 1, by omega⟩) +
              (-d) * y^2 + 2*x*y
      ring
    have hb : chainQuad (k + 1) d w + x^2 ≤ 0 := (ih w).1
    have hp := mul_nonneg (show 0 ≤ d - 2 by linarith) (sq_nonneg y)
    have hbound : chainQuad (k + 2) d v + y^2 ≤ 0 := by
      rw [hform]
      nlinarith [sq_nonneg (x-y)]
    refine ⟨hbound, ?_⟩
    intro h
    have hy : y = 0 := by
      rw [h] at hbound
      nlinarith
    have hw : w = 0 := (ih w).2 (by rw [hform, hy] at h; simpa using h)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hy
    · exact congrFun hw j

theorem OMA.solution : type_of% @OMA.S_mo_267728.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d a hd
    have hp : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    constructor
    · intro h
      have hz : (a + 1) * (d : ℚ) = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with ha | hd0
      · linarith
      · linarith
    · rintro rfl
      ring
  · intro d a hd
    have hp : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    have hdiv : (2 / (d : ℚ)) * d = 2 := div_mul_cancel₀ _ hp.ne'
    constructor
    · intro h
      have hz : (a - (-1 + 2 / (d : ℚ))) * d = 0 := by nlinarith
      rcases mul_eq_zero.mp hz with ha | hd0
      · linarith
      · linarith
    · rintro rfl
      nlinarith
  · intro d hd
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      norm_num
    · rintro rfl
      norm_num
    · intro hd3
      have hp : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
      have hlt : (2 : ℚ) < d := by exact_mod_cast (show 2 < d by omega)
      constructor
      · linarith [div_pos (show (0 : ℚ) < 2 by norm_num) hp]
      · have hh := (div_lt_one hp).2 hlt
        linarith
  · intro n d hn hd v
    cases n with
    | zero => omega
    | succ k =>
      obtain ⟨hb, he⟩ := chain_bound d hd k v
      exact ⟨by linarith [sq_nonneg (v (Fin.last k))], he⟩
