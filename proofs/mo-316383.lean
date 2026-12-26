import OMAStatements.S_mo_316383
import Mathlib

open OMA.S_mo_316383

theorem OMA.solution : type_of% @OMA.S_mo_316383.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    unfold h0O h1O
    omega
  · intro a
    unfold h0E h1E h0sl h1sl h0O h1O
    by_cases ha : a = 0
    · subst ha
      simp
    · simp only [ha, ↓reduceIte]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · dsimp only
    have hU_open : ∀ N : ℕ, hnTopology.IsOpen { a : ℕ | h0E a ≤ (N : ℤ) } := by
      intro N a b hab hb
      have hmono : h0E a ≤ h0E b := by
        unfold h0E h0O
        cases a with
        | zero =>
          cases b with
          | zero => exact le_rfl
          | succ b => simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one]; omega
        | succ a =>
          cases b with
          | zero => omega
          | succ b =>
            have : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast (Nat.succ_le_succ_iff.mp hab)
            simp only [Nat.cast_add, Nat.cast_one]; omega
      exact hmono.trans hb
    have hU_cov : (⋃ N : ℕ, { a : ℕ | h0E a ≤ (N : ℤ) }) = Set.univ := by
      ext a
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      refine ⟨a + 2, ?_⟩
      unfold h0E h0O
      omega
    have hU_nofin : ∀ s : Finset ℕ, (⋃ N ∈ s, { a : ℕ | h0E a ≤ (N : ℤ) }) ≠ Set.univ := by
      intro s hcov
      let M : ℕ := s.sup id + 2
      have hM : M ∈ ⋃ N ∈ s, { a : ℕ | h0E a ≤ (N : ℤ) } := by
        rw [hcov]
        trivial
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hM
      obtain ⟨N, hNs, hle⟩ := hM
      have hNle : N ≤ s.sup id := Finset.le_sup (f := id) hNs
      unfold h0E h0O at hle
      omega
    refine ⟨hU_open, hU_cov, hU_nofin, ?_⟩
    intro hcomp
    letI : TopologicalSpace ℕ := hnTopology
    obtain ⟨s, hs⟩ := hcomp.isCompact_univ.elim_finite_subcover
      (fun N : ℕ => { a : ℕ | h0E a ≤ (N : ℤ) })
      hU_open
      (by rw [hU_cov])
    apply hU_nofin s
    exact Set.eq_univ_of_univ_subset hs
  · intro k _ hfg
    obtain ⟨s, hs⟩ := hfg
    let M : ℕ := (s.biUnion fun f => f.support).sup id + 1
    have hM_mem : Finsupp.single M (1 : k) ∈ Submodule.span k (s : Set (ℕ →₀ k)) := by
      rw [hs]
      trivial
    have hzero : ∀ f ∈ Submodule.span k (s : Set (ℕ →₀ k)), f M = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · intro g hg
        by_contra hne
        have hsupp : M ∈ g.support := Finsupp.mem_support_iff.mpr hne
        have hbi : M ∈ s.biUnion fun h => h.support := Finset.mem_biUnion.mpr ⟨g, hg, hsupp⟩
        have hle : M ≤ (s.biUnion fun h => h.support).sup id := Finset.le_sup (f := id) hbi
        omega
      · simp
      · intro x y _ _ hx hy; simp [hx, hy]
      · intro c x _ hx; simp [hx]
    have := hzero _ hM_mem
    simp at this
