import OMAStatements.S_mo_439499

/-!
Source: https://mathoverflow.net/questions/439499
Credit: @Kay0k1

A relation between classes of distinct curves is an equality of two effective cycles without
common components; its square is nonnegative, so the Hodge index theorem kills both sides.
-/

namespace OMA.P_mo_439499

variable {N : Type} [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
  (B : N →ₗ[ℝ] N →ₗ[ℝ] ℝ) {ι : Type} (C : ι → N)

lemma bound (h : N) (hh : 0 < B h h)
    (neg : ∀ a : ι →₀ ℝ, a ≠ 0 →
      B (Finsupp.linearCombination ℝ C a) (Finsupp.linearCombination ℝ C a) < 0) :
    LinearIndependent ℝ C ∧ Finite ι ∧ Nat.card ι + 1 ≤ Module.finrank ℝ N := by
  have li : LinearIndependent ℝ C := by
    rw [linearIndependent_iff]
    intro a ha
    by_contra h0
    have := neg a h0
    rw [ha] at this
    simp at this
  have hn : h ∉ Submodule.span ℝ (Set.range C) := by
    intro hm
    obtain ⟨a, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hm
    have e : (a.sum fun i c => c • C i) = Finsupp.linearCombination ℝ C a := rfl
    rw [e] at hh
    by_cases h0 : a = 0
    · subst h0; simp at hh
    · exact absurd hh (not_lt.mpr (neg a h0).le)
  have li' : LinearIndependent ℝ (fun o : Option ι => o.casesOn' h C) :=
    (linearIndependent_option' (x := h) (v := C)).2 ⟨li, hn⟩
  have fi : Finite ι := li.finite
  refine ⟨li, fi, ?_⟩
  have := Fintype.ofFinite ι
  have := li'.fintype_card_le_finrank
  rwa [Fintype.card_option, ← Nat.card_eq_fintype_card] at this

lemma negdef (symm : ∀ x y, B x y = B y x) (h H : N)
    (hodge : ∀ x, B H x = 0 → x ≠ 0 → B x x < 0)
    (orth : ∀ i, B H (C i) = 0) (nn : ∀ i j, i ≠ j → 0 ≤ B (C i) (C j))
    (pos : ∀ i, 0 < B h (C i)) (a : ι →₀ ℝ) (ha : a ≠ 0) :
    B (Finsupp.linearCombination ℝ C a) (Finsupp.linearCombination ℝ C a) < 0 := by
  have orth' (b : ι → ℝ) : B H (∑ i ∈ a.support, b i • C i) = 0 := by
    simp [map_sum, orth]
  have e : Finsupp.linearCombination ℝ C a = ∑ i ∈ a.support, a i • C i := rfl
  rw [e]
  refine hodge _ (orth' _) fun h0 => ha ?_
  let P := ∑ i ∈ a.support, (max (a i) 0) • C i
  let M := ∑ i ∈ a.support, (max (-a i) 0) • C i
  have hPM : P = M := by
    rw [← sub_eq_zero, ← h0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
    congr 1
    rcases le_total (a i) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have sq : 0 ≤ B P M := by
    simp only [P, M, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have : max (-a i) 0 * max (a i) 0 = 0 := by
        rcases le_total (a i) 0 with h | h
        · rw [max_eq_right h, mul_zero]
        · rw [max_eq_right (by linarith : -a i ≤ 0), zero_mul]
      first
        | (rw [← mul_assoc, this, zero_mul])
        | (rw [← mul_assoc, mul_comm (max (a i) 0), this, zero_mul])
    · have := nn i j hij
      have := nn j i (Ne.symm hij)
      positivity
  have P0 : P = 0 := by
    by_contra hP
    have := hodge P (orth' _) hP
    rw [← hPM] at sq
    linarith
  have z (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hs : ∑ i ∈ a.support, b i • C i = 0) :
      ∀ i ∈ a.support, b i = 0 := by
    have h1 : ∑ i ∈ a.support, b i * B h (C i) = 0 := by
      have := congrArg (B h) hs
      simpa [map_sum] using this
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hb j) (pos j).le)).1 h1 i hi
    exact (mul_eq_zero.1 this).resolve_right (pos i).ne'
  ext i
  by_cases hi : i ∈ a.support
  · have h1 := z _ (fun i => le_max_right _ _) P0 i hi
    have h2 := z _ (fun i => le_max_right _ _) (hPM.symm.trans P0) i hi
    have h3 := le_max_left (a i) 0
    have h4 := le_max_left (-a i) 0
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    linarith
  · simpa using hi

end OMA.P_mo_439499

open OMA.P_mo_439499 in
theorem OMA.solution : type_of% @OMA.S_mo_439499.main := by
  intro N _ _ _ B symm h hh ι C
  refine ⟨bound B C h hh, fun H _ hodge orth nn pos => ?_⟩
  have neg := negdef B C symm h H hodge orth nn pos
  exact ⟨neg, (bound B C h hh neg).2⟩
