import OMAReductions.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1

-- Step OeisA120424.conjecture2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA120424.conjecture2.R2.H2.R1.H2.R1
-- Credit: @huurou

open OeisA120424

/-- 連続する2項を保持し、各ステップで漸化式を1回だけ計算する。 -/
private def halfFibPair : ℕ → ℕ × ℕ
  | 0 => (1, 3)
  | n + 1 =>
    let p := halfFibPair n
    (p.2, f p.2 + f p.1)

private lemma halfFibPair_spec (n : ℕ) :
    (halfFibPair n).1 = a n ∧ (halfFibPair n).2 = a (n + 1) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    exact ⟨ih.2, by
      change f (halfFibPair n).2 + f (halfFibPair n).1 = a (n + 1 + 1)
      rw [ih.1, ih.2, a]⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma noPowersInRange :
    ∀ i : Fin 301, 9 ≤ i.val →
      2 ^ Nat.log 2 (f (halfFibPair i.val).1) ≠ f (halfFibPair i.val).1 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1.H1 := by
  intro i k hi300 hi9 hx
  have h := noPowersInRange ⟨i, by omega⟩ hi9
  change 2 ^ Nat.log 2 (f (halfFibPair i).1) ≠ f (halfFibPair i).1 at h
  rw [(halfFibPair_spec i).1, hx, Nat.log_pow (by decide : 1 < 2)] at h
  exact False.elim (h rfl)
