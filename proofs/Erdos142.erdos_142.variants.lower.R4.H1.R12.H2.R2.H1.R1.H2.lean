import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1
import Mathlib

/-!
If no pair has a positive difference, every pair in the set is `(a, 0)` with `a` in `B`.
The set is then inside the image of `Icc 1 N`, so it has at most `N` elements.
-/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1.H2 := by
  intro k N hk B hB hN
  by_contra hcon
  push Not at hcon
  have hsub : {p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B} ⊆
      (fun a : ℕ => ((a, 0) : ℕ × ℕ)) '' (Set.Icc 1 N) := by
    rintro ⟨a, d⟩ hp
    have hd : d = 0 := by
      by_contra hd
      obtain ⟨i, hi, hni⟩ := hcon a d (Nat.pos_of_ne_zero hd)
      exact hni (hp i hi)
    subst hd
    have ha : a ∈ B := by
      have h0 := hp 0 (by omega)
      simpa using h0
    exact ⟨a, hB ha, rfl⟩
  have hfin : ((fun a : ℕ => ((a, 0) : ℕ × ℕ)) '' (Set.Icc 1 N)).Finite :=
    (Set.finite_Icc 1 N).image _
  have h1 := Set.ncard_le_ncard hsub hfin
  have h2 : ((fun a : ℕ => ((a, 0) : ℕ × ℕ)) '' (Set.Icc 1 N)).ncard ≤ (Set.Icc 1 N).ncard :=
    Set.ncard_image_le (Set.finite_Icc 1 N)
  have h3 : (Set.Icc 1 N).ncard = N := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset]
    simp
  omega
