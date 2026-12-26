import OMAStatements.S_mo_403967
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_403967

theorem ker_iff (K : Type) [Field K] (n : ℕ) (v : Fin (n + 1) → K) :
    shift K (n + 1) v = 0 ↔ ∀ i : Fin (n + 1), i ≠ 0 → v i = 0 := by
  constructor
  · intro h i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    have h1 := congrFun h j.castSucc
    have h2 : j.val + 1 < n + 1 := by omega
    simp only [shift, Fin.val_castSucc, h2, dif_pos, Pi.zero_apply] at h1
    exact h1
  · intro h
    funext i
    simp only [shift, Pi.zero_apply]
    split_ifs with h1
    · exact h _ (fun h2 => Nat.succ_ne_zero _ (congrArg Fin.val h2))
    · rfl

theorem socle (K : Type) [Field K] (n : ℕ) (W : Submodule K (Fin (n + 1) → K))
    (hW : ∀ v ∈ W, shift K (n + 1) v ∈ W) (m : ℕ) :
    ∀ v ∈ W, v ≠ 0 → (∀ i : Fin (n + 1), m ≤ i.val → v i = 0) →
      (Pi.single 0 1 : Fin (n + 1) → K) ∈ W := by
  induction m with
  | zero =>
    intro v _ hv h
    exact absurd (funext fun i => h i (Nat.zero_le _)) hv
  | succ m ih =>
    intro v hvW hv h
    by_cases hs : shift K (n + 1) v = 0
    · have hk := (ker_iff K n v).mp hs
      have h0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        funext i
        by_cases hi : i = 0
        · rw [hi]; exact h0
        · exact hk i hi
      have he : (Pi.single 0 1 : Fin (n + 1) → K) = (v 0)⁻¹ • v := by
        funext i
        by_cases hi : i = 0
        · subst hi; simp [h0]
        · simp [hi, hk i hi]
      rw [he]
      exact W.smul_mem _ hvW
    · refine ih _ (hW v hvW) hs ?_
      intro i hi
      simp only [shift]
      split_ifs with h1
      · exact h _ (Nat.succ_le_succ hi)
      · rfl

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_403967.main := by
  intro K _ n W hW
  refine ⟨OMA_Helpers.ker_iff K n, fun hne => ?_⟩
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact OMA_Helpers.socle K n W hW (n + 1) v hv hv0
    (fun i hi => absurd i.isLt (Nat.not_lt.mpr hi))
