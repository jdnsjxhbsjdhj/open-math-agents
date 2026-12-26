import OMAReductions.R_mo_326372_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_326372_R1_H3_R1_H2_R1_H1

private lemma exists_inj_mem_of_bounded_fibers (𝒰 : Ultrafilter ℕ) (p : ℕ → ℕ)
    (M : ℕ) (hM : ∀ c : ℕ, ∃ s : Finset ℕ, s.card ≤ M ∧ ∀ n : ℕ, p n = c → n ∈ s) :
    ∃ A ∈ 𝒰, Set.InjOn p A := by
  choose s hs_card hs_mem using hM
  let color : ℕ → ℕ := fun n => ((s (p n)).filter (· < n)).card
  have hcol_lt : ∀ n : ℕ, color n < M := by
    intro n
    have hmem : n ∈ s (p n) := hs_mem (p n) n rfl
    have hss : (s (p n)).filter (· < n) ⊂ s (p n) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro heq
      have h1 : n ∈ (s (p n)).filter (· < n) := heq.symm ▸ hmem
      exact (lt_irrefl n) (Finset.mem_filter.mp h1).2
    exact lt_of_lt_of_le (Finset.card_lt_card hss) (hs_card (p n))
  have huniv : (⋃ i ∈ ((Finset.range M : Finset ℕ) : Set ℕ), {n : ℕ | color n = i}) = Set.univ := by
    ext n
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_range, Set.mem_setOf,
      Set.mem_univ, iff_true]
    exact ⟨color n, hcol_lt n, rfl⟩
  have hmem_univ : (⋃ i ∈ ((Finset.range M : Finset ℕ) : Set ℕ), {n : ℕ | color n = i}) ∈ 𝒰 := by
    rw [huniv]
    exact Filter.univ_mem
  rcases (Ultrafilter.finite_biUnion_mem_iff (Finset.range M).finite_toSet).mp hmem_univ with
    ⟨i, _, hi⟩
  refine ⟨{n : ℕ | color n = i}, hi, ?_⟩
  intro x hx y hy hpxy
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exfalso
    have hx_mem : x ∈ s (p y) := hs_mem (p y) x hpxy
    have hss : (s (p y)).filter (· < x) ⊂ (s (p y)).filter (· < y) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hlt⟩
      · intro heqf
        have h1 : x ∈ (s (p y)).filter (· < x) := by
          rw [heqf, Finset.mem_filter]
          exact ⟨hx_mem, hlt⟩
        exact (lt_irrefl x) (Finset.mem_filter.mp h1).2
    have hcard : ((s (p y)).filter (· < x)).card < ((s (p y)).filter (· < y)).card :=
      Finset.card_lt_card hss
    have hcx : color x = ((s (p y)).filter (· < x)).card := by
      simp only [color, hpxy]
    have hcy : color y = ((s (p y)).filter (· < y)).card := rfl
    have heqi : color x = color y := by
      change color x = i at hx
      change color y = i at hy
      exact hx.trans hy.symm
    omega
  · exact heq
  · exfalso
    have hy_mem : y ∈ s (p x) := hs_mem (p x) y hpxy.symm
    have hss : (s (p x)).filter (· < y) ⊂ (s (p x)).filter (· < x) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        exact ⟨hz.1, lt_trans hz.2 hgt⟩
      · intro heqf
        have h1 : y ∈ (s (p x)).filter (· < y) := by
          rw [heqf, Finset.mem_filter]
          exact ⟨hy_mem, hgt⟩
        exact (lt_irrefl y) (Finset.mem_filter.mp h1).2
    have hcard : ((s (p x)).filter (· < y)).card < ((s (p x)).filter (· < x)).card :=
      Finset.card_lt_card hss
    have hcy : color y = ((s (p x)).filter (· < y)).card := by
      simp only [color, hpxy]
    have hcx : color x = ((s (p x)).filter (· < x)).card := rfl
    have heqi : color x = color y := by
      change color x = i at hx
      change color y = i at hy
      exact hx.trans hy.symm
    omega

end OMA.P_mo_326372_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_326372_R1_H3_R1_H2_R1.H1 := by
  intro 𝒰 _ hPPoint P hP
  have hstep : ∀ k : ℕ, ∃ A ∈ 𝒰, Set.InjOn (P k) A := by
    intro k
    rcases hP k with ⟨M, hM⟩
    exact OMA.P_mo_326372_R1_H3_R1_H2_R1_H1.exists_inj_mem_of_bounded_fibers 𝒰 (P k) M hM
  choose A hA_mem hA_inj using hstep
  rcases hPPoint A hA_mem with ⟨U, hU_mem, hU_fin⟩
  refine ⟨U, hU_mem, fun k => ⟨U \ A k, hU_fin k, ?_⟩⟩
  intro x hx y hy hxy
  have hxA : x ∈ A k := by
    by_contra hnx
    exact hx.2 ⟨hx.1, hnx⟩
  have hyA : y ∈ A k := by
    by_contra hny
    exact hy.2 ⟨hy.1, hny⟩
  exact hA_inj k hxA hyA hxy
