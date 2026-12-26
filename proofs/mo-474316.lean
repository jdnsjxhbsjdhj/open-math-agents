import OMAStatements.S_mo_474316
import Mathlib

private lemma mo474316_L {a0 a1 c0 c1 b k : ℂ} (d : ℂ) (ha : a0 ≠ 0 ∨ a1 ≠ 0) (hb : b ≠ 0)
    (hk : k ≠ 0) (h0 : c0 * d = k * (a0 * b)) (h1 : c1 * d = k * (a1 * b)) :
    ∃ l, l ≠ 0 ∧ (c0, c1) = (l * a0, l * a1) := by
  have hd : d ≠ 0 := by rintro rfl; simp_all
  exact ⟨k * b / d, by simp [*], Prod.ext (by field_simp; linear_combination h0)
    (by field_simp; linear_combination h1)⟩

open OMA.S_mo_474316 in
theorem OMA.solution : type_of% @OMA.S_mo_474316.main := by
  refine ⟨?_, ?_, fun x y => by simp [muDiag, segre]; ring, ?_, ?_, ?_, ?_,
    fun t ht => by simpa using hasDerivAt_inv ht⟩
  · intro u _ z
    simp only [conifold, rhoDiag, rhoOpp, muDiag, muOpp]
    exact ⟨fun h => ⟨by linear_combination u ^ 2 * h, by linear_combination u * u⁻¹ * h⟩,
      fun v => by simp [mul_left_comm], fun h => by simp [h]⟩
  · intro z
    refine ⟨fun h => ?_, by rintro ⟨x, y, rfl⟩; simp only [conifold, segre]; ring⟩
    obtain ⟨z1, z2, z3, z4⟩ := z
    simp only [conifold] at h
    rcases eq_or_ne z1 0 with rfl | h1
    · rcases mul_eq_zero.1 (h.symm.trans (zero_mul z2)) with rfl | rfl
      exacts [⟨(0, 1), (z4, z2), by simp [segre]⟩, ⟨(z3, z2), (0, 1), by simp [segre]⟩]
    · exact ⟨(1, z4 / z1), (z1, z3), by simp [segre, h1]; field_simp; linear_combination -h⟩
  · rintro ⟨a0, a1⟩ ⟨b0, b1⟩ ⟨c0, c1⟩ ⟨d0, d1⟩ hx hy - -
    refine ⟨fun ⟨c, hc, h⟩ => ?_, fun ⟨l, m, hl, hm, e, e'⟩ =>
      ⟨l * m, mul_ne_zero hl hm, by rw [e, e']; simp only [segre, rhoDiag, mul_mul_mul_comm]⟩⟩
    simp only [segre, rhoDiag, Prod.mk.injEq, ne_eq, Prod.mk_eq_zero, not_and_or] at h hx hy
    obtain ⟨h00, h11, h01, h10⟩ := h
    obtain ⟨l, hl, e⟩ := hy.elim
      (mo474316_L _ hx · hc h00 h10) (mo474316_L _ hx · hc h01 h11)
    obtain ⟨m, hm, e'⟩ : ∃ m, m ≠ 0 ∧ (d0, d1) = (m * b0, m * b1) :=
      hx.elim
        (mo474316_L c0 hy · hc (by linear_combination h00) (by linear_combination h01))
        (mo474316_L c1 hy · hc (by linear_combination h10) (by linear_combination h11))
    exact ⟨l, m, hl, hm, e, e'⟩
  · intro r hr z hcon hmu
    simp only [conifold] at hcon
    refine ⟨?_, fun h1 h2 => (div_eq_div_iff h1 fun h => by simp_all).2
      (by linear_combination -hcon), fun h1 _ => Prod.ext (div_mul_cancel₀ _ h1).symm
      (by field_simp; linear_combination hcon), fun u _ _ => by field_simp⟩
    by_contra! h0
    simp only [muOpp, h0, norm_zero] at hmu
    linarith [sq_nonneg ‖z.2.1‖, sq_nonneg ‖z.2.2.2‖]
  · intro w
    refine ⟨fun h => ?_, by rintro ⟨x, rfl⟩; simp [veronese, mul_pow]⟩
    obtain ⟨w1, w2, w3⟩ := w
    obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w1 two_pos
    obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w2 two_pos
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((mul_pow a b 2).trans h) with h | h
    exacts [⟨(a, b), by simp [veronese, h]⟩, ⟨(a, -b), by simp [veronese, h]⟩]
  · rintro ⟨x0, x1⟩ ⟨y0, y1⟩
    simp only [veronese, Prod.mk.injEq]
    refine ⟨?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
    rintro ⟨h1, h2, h3⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1.symm with h | h <;> subst y0 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2.symm with h | h <;> subst y1 <;>
      first
      | simpa
      | (rcases mul_eq_zero.1 (by linear_combination h3 / 2 : x0 * x1 = 0) with rfl | rfl <;> simp)
