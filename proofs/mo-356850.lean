import OMAStatements.S_mo_356850

namespace OMA_Helpers
open OMA.S_mo_356850 MvPolynomial

lemma const_of_nonpos {n b : ℕ} (hb : 1 ≤ b) {Z : Set (Pt n)} {m : ℤ} (hm : m ≤ 0)
    {s : Pt n → ℂ} (h : IsSection b Z m s) : ∃ k, ∀ p ∈ Z, s p = k := by
  obtain ⟨G, hG, hs⟩ := h
  have hd : ∀ d ∈ G.support, d = 0 := by
    intro d hd
    have h1 := hG d hd
    have h2 : ∀ i, (0:ℤ) ≤ (d (some i) : ℤ) := fun i => by positivity
    have h3 : (0:ℤ) ≤ ∑ i, (d (some i) : ℤ) := Finset.sum_nonneg (fun i _ => h2 i)
    have h4 : (0:ℤ) ≤ (b:ℤ) * d none := by positivity
    have hsum : ∑ i, (d (some i) : ℤ) = 0 := by linarith
    have hnone : (b:ℤ) * d none = 0 := by linarith
    have hb' : (b:ℤ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
    have hn0 : d none = 0 := by
      have := (mul_eq_zero.mp hnone).resolve_left hb'
      exact_mod_cast this
    have hs0 : ∀ i, d (some i) = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h2 i)).mp hsum i (Finset.mem_univ _)
      exact_mod_cast this
    ext o
    cases o with
    | none => simpa using hn0
    | some i => simpa using hs0 i
  refine ⟨∑ d ∈ G.support, coeff d G, fun p hp => ?_⟩
  rw [hs p hp, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl (fun d hdm => ?_)
  rw [hd d hdm]; simp

end OMA_Helpers

open OMA.S_mo_356850 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_356850.main := by
  intro n b hn hb F hF
  have hsqrt : ∀ x : Fin (n+1) → ℂ, ∃ w : ℂ, w ^ 2 = eval x F :=
    fun x => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  refine ⟨?_, ?_⟩
  · intro r m c hr hc hnz
    have hm : 1 ≤ m := by
      by_contra hlt
      push_neg at hlt
      have hm0 : m ≤ 0 := by omega
      obtain ⟨I, p, hp, hne⟩ := hnz
      choose k hk using fun I => OMA_Helpers.const_of_nonpos hb hm0 (hc.isSection I)
      obtain ⟨w, hw⟩ := hsqrt (Pi.single (I 0) 1)
      have hq : ((Pi.single (I 0) 1 : Fin (n+1) → ℂ), w) ∈ cover F := by
        refine ⟨?_, hw⟩
        intro h0
        have := congrArg (fun q : Pt n => q.1 (I 0)) h0
        simp at this
      have h1 := hc.contraction (Fin.tail I) _ hq
      simp only [hk _ _ hq] at h1
      rw [Finset.sum_eq_single (I 0)] at h1
      · simp [Fin.cons_self_tail] at h1
        rw [hk I p hp] at hne
        exact hne h1
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    have hn' : (r + 1 : ℚ) < n := by exact_mod_cast hr
    have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · intro a ha
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h; push_neg at h; exact ha (funext h)
    haveI : Nontrivial (Fin (n+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
    obtain ⟨j, hj⟩ := exists_ne i
    set x : Fin (n+1) → ℂ := Pi.single i (a j) - Pi.single j (a i) with hx
    obtain ⟨w, hw⟩ := hsqrt x
    have hmem : (x, w) ∈ hyperplane F a := by
      refine ⟨⟨?_, hw⟩, ?_⟩
      · intro h0
        have := congrArg (fun q : Pt n => q.1 j) h0
        simp [hx, Pi.single_apply, hj, hj.symm, hi] at this
      · simp [hx, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_comm]
    refine ⟨⟨_, hmem⟩, ?_⟩
    intro h
    have key := h 0 0 (fun I _ => a (I 0)) (by omega) ⟨?_, ?_, ?_⟩ ⟨fun _ => i, _, hmem, by simpa using hi⟩
    · have hn0 : (0:ℚ) < n := by exact_mod_cast (by omega : 0 < n)
      have : (-2 : ℚ) / n < 0 := div_neg_of_neg_of_pos (by norm_num) hn0
      norm_num at key
      linarith
    · intro I
      refine ⟨C (a (I 0)), ?_, ?_⟩
      · intro d hd
        rw [mem_support_iff, coeff_C] at hd
        split_ifs at hd with h0
        · subst h0; simp
        · exact absurd rfl hd
      · intro p _; simp
    · intro I e p _
      have : e = 1 := Equiv.ext (fun z => Subsingleton.elim (α := Fin 1) _ _)
      subst this; simp
    · intro J p hp
      have := hp.2
      simp only [Fin.cons_zero]
      rw [← this]; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
