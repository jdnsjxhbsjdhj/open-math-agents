import OMAReductions.R_Erdos979_erdos_979_R1_H3_R1
import Mathlib

/-!
# Erdos979.erdos_979.R1.H3.R1.H1: cofinal large solution sets give `limsup = ⊤`

For every `N` and `M` the hypothesis gives `n ≥ N` and a finset `T ⊆ solutionSet n k` with
`M ≤ |T|`, so `⨆ i ≥ N, encard (solutionSet i k) ≥ M` for all `M`, hence it is `⊤`, and the
infimum over `N` is `⊤`.
-/

open Erdos979 in
theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H3_R1.H1 := by
  intro h k hk
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine iInf_eq_top.mpr fun N => ?_
  have q : ∀ M : ℕ, (M : ℕ∞) ≤ ⨆ i ≥ N, (solutionSet i k).encard := by
    intro M
    obtain ⟨n, hn, T, hM, hT⟩ := h k hk M N
    calc
      (M : ℕ∞) ≤ (T.card : ℕ∞) := by exact_mod_cast hM
      _ = (T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
      _ ≤ (solutionSet n k).encard := Set.encard_le_encard (fun P hP => hT P hP)
      _ ≤ ⨆ i ≥ N, (solutionSet i k).encard :=
        le_iSup₂ (f := fun i (_ : i ≥ N) => (solutionSet i k).encard) n hn
  generalize (⨆ i ≥ N, (solutionSet i k).encard) = x at q ⊢
  by_contra hn
  obtain ⟨a, ha⟩ : ∃ a : ℕ, x = a := ⟨x.toNat, (ENat.coe_toNat hn).symm⟩
  have z := q (a + 1)
  rw [ha] at z
  have := Nat.cast_le.mp z
  omega
