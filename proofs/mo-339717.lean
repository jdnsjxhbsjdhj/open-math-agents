import OMAStatements.S_mo_339717
import Mathlib

open OMA.S_mo_339717

theorem OMA.solution : type_of% @OMA.S_mo_339717.main := by
  intro S _ Q _ forget hc n D p q h
  obtain ⟨x, hp, hx⟩ := h
  obtain ⟨y, hy⟩ := (closure_nonempty_iff.mp ⟨x, hx⟩)
  have he : height p n = height q n := hp.1.trans hy.1.symm
  have corner (i : ℕ) (hi : i + 1 < n) (hd : q (i+1) < q i) :
      height q (i+1) ≤ height p (i+1) := by
    apply hp.2.2.1 (i+1) hi.le
    exact closure_minimal (fun z hz => hz.2.2.2 i hi hd)
      (hc (i+1) (height q (i+1))).isClosed_range hx
  have step (f : ℕ → ℚ) (i : ℕ) : height f (i+1) = height f i + f i :=
    Finset.sum_range_succ f i
  have impossible (m i : ℕ) (hm : i + 1 + m = n)
      (hb : height p (i+1) < height q (i+1)) (hs : p i < q i) : False := by
    induction m generalizing i with
    | zero =>
      rw [Nat.add_zero] at hm
      rw [hm, he] at hb
      exact lt_irrefl _ hb
    | succ m ih =>
      have hi : i + 1 < n := by omega
      have hq : q i ≤ q (i+1) := le_of_not_gt fun hd => hb.not_ge (corner i hi hd)
      have hs' := lt_of_le_of_lt (hp.2.1 i hi) (lt_of_lt_of_le hs hq)
      apply ih (i+1) (by omega) _ hs'
      rw [step p (i+1), step q (i+1)]
      exact add_lt_add hb hs'
  have bound (k : ℕ) (hk : k ≤ n) : height q k ≤ height p k := by
    induction k with
    | zero => simp [height]
    | succ i ih =>
      by_contra! hb
      apply impossible (n - (i+1)) i (by omega) hb
      rw [step p i, step q i] at hb
      exact lt_of_not_ge fun hle => hb.not_ge (add_le_add (ih (by omega)) hle)
  refine ⟨he, fun k hk => ⟨bound k hk, ?_⟩⟩
  rw [he]
  exact sub_le_sub_left (bound k hk) _
