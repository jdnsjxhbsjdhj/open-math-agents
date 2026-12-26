import OMAReductions.R_OeisA87571_conjecture_R1_H2_R1
import Mathlib

namespace OMA.R_OeisA87571_conjecture_R1_H2_R1_H2_R1

private lemma a_ne_zero_of_prime {n k : ℕ} (hk : k < n)
    (hp : (OeisA87571.concatNum n k).Prime) : OeisA87571.a n ≠ 0 := by
  have hmem : OeisA87571.concatNum n k ∈
      (List.range n).map (OeisA87571.concatNum n) := by
    apply List.mem_map.mpr
    exact ⟨k, List.mem_range.mpr hk, rfl⟩
  have hfound : (((List.range n).map (OeisA87571.concatNum n)).find? Nat.Prime).isSome = true := by
    exact List.find?_isSome.mpr ⟨_, hmem, decide_eq_true hp⟩
  unfold OeisA87571.a
  cases h : ((List.range n).map (OeisA87571.concatNum n)).find? Nat.Prime with
  | none => simpa [h] using hfound
  | some v =>
    have hvb : decide (Nat.Prime v) = true := List.find?_some (p := fun x : ℕ => decide (Nat.Prime x)) h
    have hv : Nat.Prime v := of_decide_eq_true hvb
    simpa [h] using hv.ne_zero

def H1 : Prop := ∀ M : ℕ, 680 < M → M < 684 → ∃ n : ℕ, M < n ∧ 1 < n ∧ ¬ n.Prime ∧ OeisA87571.a n ≠ 0

def H2 : Prop := ∀ M : ℕ, 684 ≤ M → ∃ n : ℕ, M < n ∧ 1 < n ∧ ¬ n.Prime ∧ OeisA87571.a n ≠ 0

theorem H1_holds : H1 := by
  intro M hlo hhi
  refine ⟨684, hhi, by norm_num, by norm_num, ?_⟩
  apply a_ne_zero_of_prime (n := 684) (k := 1) (by omega)
  change Nat.Prime 684683
  norm_num

theorem main : H1 → H2 → OMA.R_OeisA87571_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hlt : M < 684
  · exact h1 M hlo hlt
  · exact h2 M (by omega)

end OMA.R_OeisA87571_conjecture_R1_H2_R1_H2_R1
