import OMAStatements.S_mo_304639

section

open OMA.S_mo_304639

theorem twist_formula (v x : ℤ × ℤ) :
    act2 (dehn v) x = (x.1 + symp v x * v.1, x.2 + symp v x * v.2) := by
  ext <;> simp [act2, dehn, symp] <;> ring

theorem twist_det (v : ℤ × ℤ) : (dehn v).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [dehn]
  ring

theorem twist_equiv (g : Matrix (Fin 2) (Fin 2) ℤ) (v : ℤ × ℤ)
    (h : g.det = 1) : dehn (act2 g v) * g = g * dehn v := by
  rw [Matrix.det_fin_two] at h
  ext i j
  simp [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> simp [dehn, act2] <;> grind

theorem OMA.solution : type_of% @OMA.S_mo_304639.main := by
  refine ⟨fun v => ⟨twist_det v, by rw [Matrix.trace_fin_two]; simp [dehn], ?_,
    by simp [twist_formula, symp, mul_comm]⟩,
    fun v x y => ⟨twist_formula v x, by simp [twist_formula, symp]; ring⟩,
    twist_equiv, fun u v => twist_equiv _ v (twist_det u), fun u v h => ?_,
    fun _ => by simp only [sigma1, sigma2, hurwitz, twist_formula, symp]; ring_nf,
    by decide, ⟨rfl, by delta isPrim; decide, ?_⟩, fun u v x => ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> simp [dehn] <;> ring
  · rw [isPrim, ← Int.isCoprime_iff_gcd_eq_one] at h ⊢
    obtain ⟨x, y, h⟩ := h
    exact ⟨x * dehn u 1 1 - y * dehn u 1 0, y * dehn u 0 0 - x * dehn u 0 1,
      by simp [hurwitz, act2, dehn]; grind⟩
  · rw [← (by decide : (dehn e1 * dehn e2) ^ 12 = 1)]
    simp [monoProd, k3Cycles, List.replicate_succ, pow_succ, mul_assoc]
  · simp only [hurwitz, twist_formula]
    constructor <;> rintro ⟨a, b, rfl⟩
    exacts [⟨b, a - b * symp u v, by ring_nf⟩, ⟨a * symp u v + b, a, by ring_nf⟩]

end
