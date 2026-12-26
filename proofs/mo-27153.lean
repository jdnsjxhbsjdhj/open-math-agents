import OMAStatements.S_mo_27153
import Mathlib

namespace OMA_H_S
open OMA.S_mo_27153
variable {K : Type} [Field K]

lemma h_apply (w : ℕ → K) (v : ℕ →₀ K) (n : ℕ) : hOp w v n = w n * v n := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [map_add, hf, hg, mul_add]
  | single a b =>
    simp only [hOp, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul]
    by_cases h : a = n
    · subst h; simp [mul_comm]
    · simp [h]

lemma key (w : ℕ → K) (hw : Function.Injective w) (S : Submodule K (ℕ →₀ K))
    (hS : ∀ v ∈ S, hOp w v ∈ S) :
    ∀ (s : Finset ℕ) (v : ℕ →₀ K), v.support = s → v ∈ S → ∀ n ∈ s, Finsupp.single n (1:K) ∈ S := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro v hv hvS n hn
    have other : ∀ m ∈ s, ∀ n ∈ s, n ≠ m → Finsupp.single n (1:K) ∈ S := by
      intro m hm n hn hnm
      have hsup : (hOp w v - w m • v).support = s.erase m := by
        ext j
        simp only [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.smul_apply, h_apply,
          smul_eq_mul, Finset.mem_erase, ← sub_mul, ne_eq, mul_eq_zero, not_or, sub_eq_zero, ← hv]
        rw [hw.eq_iff]
      exact ih _ (Finset.erase_ssubset hm) _ hsup (S.sub_mem (hS v hvS) (S.smul_mem _ hvS)) n
        (Finset.mem_erase.2 ⟨hnm, hn⟩)
    by_cases h : ∃ m ∈ s, m ≠ n
    · obtain ⟨m, hm, hmn⟩ := h
      exact other m hm n hn hmn.symm
    · push Not at h
      have hs : v.support = {n} := by
        rw [hv]; ext j; simp only [Finset.mem_singleton]
        exact ⟨h j, fun e => e ▸ hn⟩
      obtain ⟨hne, he⟩ := Finsupp.support_eq_singleton.1 hs
      have := S.smul_mem (v n)⁻¹ hvS
      rw [he, Finsupp.smul_single, smul_eq_mul] at this
      simpa [inv_mul_cancel₀ hne] using this

lemma le_of (f : (ℕ →₀ K) →ₗ[K] (ℕ →₀ K)) (k : ℕ)
    (hf : ∀ n, k ≤ n → f (Finsupp.single n 1) ∈ Finsupp.supported K K (Set.Ici k)) :
    ∀ v ∈ Finsupp.supported K K (Set.Ici k), f v ∈ Finsupp.supported K K (Set.Ici k) := by
  have : Finsupp.supported K K (Set.Ici k) ≤ (Finsupp.supported K K (Set.Ici k)).comap f := by
    conv_lhs => rw [Finsupp.supported_eq_span_single]
    rw [Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    exact hf n hn
  exact fun v hv => this hv

lemma mem_sing (k n : ℕ) (a : K) (h : k ≤ n) :
    Finsupp.single n a ∈ Finsupp.supported K K (Set.Ici k) :=
  Finsupp.single_mem_supported K a h

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_27153.main := by
  intro K _ w c hw S
  open OMA.S_mo_27153 OMA_H_S in
  constructor
  · rintro ⟨hh, hx, hy⟩
    classical
    by_cases hb : S = ⊥
    · exact Or.inl hb
    right
    have hk := key w hw S hh
    have hex : ∃ n, Finsupp.single n (1:K) ∈ S := by
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff S).1 hb
      obtain ⟨n, hn⟩ := Finsupp.support_nonempty_iff.2 hv0
      exact ⟨n, hk _ v rfl hv n hn⟩
    have up : ∀ n, Nat.find hex ≤ n → Finsupp.single n (1:K) ∈ S := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact Nat.find_spec hex
      | succ n _ ih =>
        have := hx _ ih
        simpa [xOp] using this
    refine ⟨Nat.find hex, ?_, ?_⟩
    · by_contra hc
      push Not at hc
      obtain ⟨h0, hc⟩ := hc
      have := hy _ (Nat.find_spec hex)
      simp only [yOp, Finsupp.linearCombination_single, one_smul, if_neg h0] at this
      have := S.smul_mem (c (Nat.find hex))⁻¹ this
      rw [Finsupp.smul_single, smul_eq_mul, inv_mul_cancel₀ hc] at this
      exact Nat.find_min hex (Nat.sub_one_lt h0) this
    · apply le_antisymm
      · intro v hv
        rw [Finsupp.mem_supported]
        intro n hn
        exact Nat.find_min' hex (hk _ v rfl hv n hn)
      · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
        rintro _ ⟨n, hn, rfl⟩
        exact up n hn
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · refine ⟨?_, ?_, ?_⟩ <;> intro v hv <;> simp [(Submodule.mem_bot K).1 hv]
    refine ⟨le_of _ k ?_, le_of _ k ?_, le_of _ k ?_⟩
    · intro n hn
      simp only [hOp, Finsupp.linearCombination_single, one_smul]
      exact mem_sing k n _ hn
    · intro n hn
      simp only [xOp, Finsupp.linearCombination_single, one_smul]
      exact mem_sing k _ _ (by omega)
    · intro n hn
      simp only [yOp, Finsupp.linearCombination_single, one_smul]
      split_ifs with h0
      · exact zero_mem _
      rcases eq_or_lt_of_le hn with h | h
      · subst h
        rcases hk with hk | hk
        · exact absurd hk h0
        · rw [hk, Finsupp.single_zero]; exact zero_mem _
      · exact mem_sing k _ _ (by omega)
