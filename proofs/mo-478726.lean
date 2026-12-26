import OMAStatements.S_mo_478726
import Mathlib

namespace OMA_Helpers
open LaurentPolynomial OMA.S_mo_478726

lemma const_of_invert (P : Polynomial ℤ)
    (h : invert (Polynomial.toLaurent P) = Polynomial.toLaurent P) :
    P = Polynomial.C (P.coeff 0) := by
  by_cases hP : P = 0
  · simp [hP]
  have h1 := LaurentPolynomial.toLaurent_reverse P
  rw [h, ← Polynomial.toLaurent_X_pow, ← map_mul] at h1
  have h2 := Polynomial.toLaurent_injective h1
  have h3 := Polynomial.reverse_natDegree_le P
  rw [h2, Polynomial.natDegree_mul_X_pow _ hP] at h3
  exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)

lemma exists_clear {I : Type} (s : Finset I) (p : I → ℤ[T;T⁻¹]) :
    ∃ n : ℕ, ∃ P : I → Polynomial ℤ, ∀ a ∈ s, Polynomial.toLaurent (P a) = p a * T n := by
  classical
  choose N Q hQ using fun a => LaurentPolynomial.exists_T_pow (p a)
  refine ⟨∑ a ∈ s, N a, fun a => Q a * Polynomial.X ^ (∑ b ∈ s.erase a, N b), fun a ha => ?_⟩
  rw [map_mul, hQ, Polynomial.toLaurent_X_pow, mul_assoc, ← T_add,
    ← Finset.add_sum_erase s N ha]
  push_cast
  rfl

lemma key {I : Type} [DecidableEq I] (s : Finset I) (P : I → Polynomial ℤ)
    (G : I → I → Polynomial ℤ) (hG : ∀ a b, (G a b).coeff 0 = if a = b then 1 else 0) :
    (∑ a ∈ s, ∑ b ∈ s, P a * P b * G a b).coeff 0 = ∑ a ∈ s, (P a).coeff 0 ^ 2 := by
  simp only [Polynomial.finset_sum_coeff, Polynomial.mul_coeff_zero, hG]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp [ha, sq]

lemma core {I : Type} [DecidableEq I] (s : Finset I) (p : I → ℤ[T;T⁻¹])
    (g : I → I → ℤ[T;T⁻¹]) (hg : ∀ a b, InShift (if a = b then 1 else 0) (g a b))
    (hp : ∀ a ∈ s, invert (p a) = p a)
    (h : InShift 1 (∑ a ∈ s, ∑ b ∈ s, p a * p b * g a b)) :
    ∃ a ∈ s, (p a = 1 ∨ p a = -1) ∧ ∀ b ∈ s, b ≠ a → p b = 0 := by
  classical
  choose G hG hG0 using hg
  obtain ⟨H, hH, hH0⟩ := h
  have hex := exists_clear s p
  obtain ⟨P, hP⟩ := Nat.find_spec hex
  have hmin := fun m => Nat.find_min (m := m) hex
  generalize Nat.find hex = n at hP hmin
  have e : ∑ a ∈ s, ∑ b ∈ s, P a * P b * G a b = H * Polynomial.X ^ (2 * n) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hH, Polynomial.toLaurent_X_pow, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [map_mul, map_mul, hP a ha, hP b hb, hG]
    have : (T ((2 * n : ℕ) : ℤ) : ℤ[T;T⁻¹]) = T n * T n := by
      rw [← T_add]; congr 1; push_cast; ring
    rw [this]; ring
  have k := key s P G hG0
  rw [e] at k
  rcases n with _ | n
  · simp only [mul_zero, pow_zero, mul_one, hH0] at k
    have hc : ∀ a ∈ s, p a = Polynomial.toLaurent (Polynomial.C ((P a).coeff 0)) := by
      intro a ha
      have h1 : Polynomial.toLaurent (P a) = p a := by simpa using hP a ha
      rw [← const_of_invert (P a) (by rw [h1]; exact hp a ha), h1]
    have : ∃ a ∈ s, (P a).coeff 0 ≠ 0 := by
      by_contra hh
      push Not at hh
      rw [Finset.sum_eq_zero (fun a ha => by rw [hh a ha]; rfl)] at k
      exact one_ne_zero k
    obtain ⟨a, ha, hne⟩ := this
    have hpos : 0 < (P a).coeff 0 ^ 2 := by positivity
    rw [← Finset.add_sum_erase s _ ha] at k
    have hnn : 0 ≤ ∑ b ∈ s.erase a, (P b).coeff 0 ^ 2 :=
      Finset.sum_nonneg fun b _ => sq_nonneg _
    have h0 : ∑ b ∈ s.erase a, (P b).coeff 0 ^ 2 = 0 := by omega
    have h1 : (P a).coeff 0 ^ 2 = 1 := by omega
    refine ⟨a, ha, ?_, fun b hb hba => ?_⟩
    · rw [hc a ha]
      have h2 : ((P a).coeff 0 - 1) * ((P a).coeff 0 + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp h2 with h | h
      · left
        rw [show (P a).coeff 0 = 1 by omega]
        simp
      · right
        rw [show (P a).coeff 0 = -1 by omega]
        simp
    · have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp h0 b
        (Finset.mem_erase.mpr ⟨hba, hb⟩)
      rw [hc b hb, pow_eq_zero_iff (two_ne_zero) |>.mp this]
      simp
  · exfalso
    have hz : (H * Polynomial.X ^ (2 * (n + 1))).coeff 0 = 0 := by
      simp [Polynomial.mul_coeff_zero]
    rw [hz] at k
    have k' := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp k.symm
    refine hmin n (Nat.lt_succ_self n) ⟨fun a => (P a).divX, fun a ha => ?_⟩
    have h1 := Polynomial.divX_mul_X_add (P a)
    rw [pow_eq_zero_iff (two_ne_zero) |>.mp (k' a ha), map_zero, add_zero] at h1
    have h2 := hP a ha
    rw [← h1, map_mul, Polynomial.toLaurent_X, Nat.cast_succ, T_add, ← mul_assoc] at h2
    exact (isUnit_T 1).mul_right_cancel h2

end OMA_Helpers

open LaurentPolynomial OMA.S_mo_478726 in
theorem OMA.solution : type_of% @OMA.S_mo_478726.main := by
  intro M I _ _ _ β pair τ C hβ hl hτ hr hC hCC
  have first : ∀ ξ : M, (β ξ = ξ ∧ InShift 1 (pair ξ ξ)) ↔ ∃ a, ξ = C a ∨ ξ = -C a := by
    intro ξ
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨s, p, rfl⟩ : ∃ (s : Finset I) (p : I → ℤ[T;T⁻¹]), ξ = ∑ a ∈ s, p a • C a :=
        ⟨(C.repr ξ).support, C.repr ξ, by
          conv_lhs => rw [← C.linearCombination_repr ξ]
          rfl⟩
      have hp : ∀ a ∈ s, invert (p a) = p a := by
        intro a ha
        simp only [map_sum, hβ, hC] at h1
        have := congrArg (fun x => C.repr x a) h1
        simpa [Finsupp.single_apply, ha] using this
      have hτp : ∀ a ∈ s, τ (p a) = p a := by
        intro a ha
        rcases hτ with h | h
        · exact h _
        · rw [h, hp a ha]
      have e : pair (∑ a ∈ s, p a • C a) (∑ a ∈ s, p a • C a)
          = ∑ a ∈ s, ∑ b ∈ s, p a * p b * pair (C a) (C b) := by
        rw [map_sum pair, AddMonoidHom.finset_sum_apply]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hl, hr, hτp b hb, mul_assoc]
      rw [e] at h2
      obtain ⟨a, ha, h3, h4⟩ := OMA_Helpers.core s p _ hCC hp h2
      refine ⟨a, ?_⟩
      rw [Finset.sum_eq_single_of_mem a ha (fun b hb hba => by rw [h4 b hb hba, zero_smul])]
      rcases h3 with h | h <;> simp [h]
    · rintro ⟨a, rfl | rfl⟩
      · exact ⟨hC a, by simpa using hCC a a⟩
      · exact ⟨by rw [map_neg, hC], by simpa using hCC a a⟩
  refine ⟨first, fun J _ D h1 h2 b => (first (D b)).mp ⟨h1 b, by simpa using h2 b b⟩⟩
