import OMAStatements.S_mo_370597
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Nat.Find

-- Credit: @pankajarm

open OMA.S_mo_370597 Function

namespace OMA.P_mo_370597

lemma transfer_pow_entry {α : Type} [Fintype α] [DecidableEq α]
    (f : α → α) (m : ℕ) (x y : α) :
    (transfer f ^ m) x y = if f^[m] x = y then 1 else 0 := by
  induction m generalizing x with
  | zero => by_cases h : x = y <;> simp [Matrix.one_apply, h]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single (f x)]
    · have hxx : transfer f x (f x) = 1 := by simp [transfer]
      rw [hxx, one_mul, ih, iterate_succ_apply] <;>
        by_cases h : f^[m] (f x) = y <;> simp [h]
    · intro z _ hz
      simp [transfer, hz.symm]
    · simp

lemma transfer_zero {α : Type} [Fintype α] [DecidableEq α]
    (f : α → α) (m : ℕ) (x y : α) :
    (transfer f ^ m) x y = 0 ↔ f^[m] x ≠ y := by
  rw [transfer_pow_entry]
  by_cases h : f^[m] x = y <;> simp [h]

lemma dead_later {α : Type} {f : Option α → Option α} (hf : f none = none)
    {x : Option α} {i j : ℕ} (hij : i ≤ j) (hi : f^[i] x = none) :
    f^[j] x = none := by
  rw [← Nat.sub_add_cancel hij, iterate_add_apply, hi, iterate_fixed hf]

lemma live_forever {α : Type} [Fintype α] {f : Option α → Option α}
    (hf : f none = none) {x : Option α} (h : f^[Fintype.card α] x ≠ none) :
    ∀ m : ℕ, f^[m] x ≠ none := by
  classical
  by_contra hn
  push_neg at hn
  let d := Nat.find hn
  have hd : f^[d] x = none := Nat.find_spec hn
  have hNd : Fintype.card α < d := by
    by_contra! hle
    exact h (dead_later hf hle hd)
  have alive (i : Fin (Fintype.card α + 1)) : (f^[i.val] x).isSome := by
    have hi' : i.val < d := by have := i.isLt; omega
    have hi : f^[i.val] x ≠ none := Nat.find_min hn hi'
    cases he : f^[i.val] x <;> simp_all
  let g (i : Fin (Fintype.card α + 1)) : α := (f^[i.val] x).get (alive i)
  obtain ⟨i, j, hnij, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have heq : f^[i.val] x = f^[j.val] x := by
    simpa [g] using congrArg some hij
  have ordered (u v : Fin (Fintype.card α + 1)) (huv : u.val < v.val)
      (he : f^[u.val] x = f^[v.val] x) : False := by
    have hvd : v.val ≤ d := by have := v.isLt; omega
    have hh := congrArg (f^[d - v.val]) he
    rw [← iterate_add_apply, ← iterate_add_apply, Nat.sub_add_cancel hvd, hd] at hh
    exact Nat.find_min hn (by omega) hh
  rcases lt_or_gt_of_ne hnij with hlt | hgt
  · exact ordered i j hlt heq
  · exact ordered j i hgt heq.symm

variable {a b n : ℕ}

def hasReturn (full : Bool) (s : Config a b n) (m : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r ≤ m ∧
    ∃ t, step^[r] (some s) = some t ∧ returned full s t = true

lemma stop_iterate (full : Bool) (s : Config a b n) (m : ℕ) :
    (hasReturn full s m → (stop full s)^[m] (some s) = none) ∧
    (¬ hasReturn full s m → (stop full s)^[m] (some s) = step^[m] (some s)) := by
  induction m with
  | zero => simp [hasReturn]
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply' step]
    by_cases h : hasReturn full s m
    · rw [ih.1 h]
      have hs : hasReturn full s (m + 1) := by
        obtain ⟨r, hr, hrm, t, ht, hret⟩ := h
        exact ⟨r, hr, by omega, t, ht, hret⟩
      exact ⟨fun _ => rfl, fun hn => (hn hs).elim⟩
    · rw [ih.2 h]
      have next : hasReturn full s (m + 1) ↔
          ∃ t, step (step^[m] (some s)) = some t ∧ returned full s t = true := by
        constructor
        · rintro ⟨r, hr, hrm, t, ht, hret⟩
          have hre : r = m + 1 := by
            by_contra hne
            exact h ⟨r, hr, by omega, t, ht, hret⟩
          subst r
          exact ⟨t, by simpa only [iterate_succ_apply'] using ht, hret⟩
        · rintro ⟨t, ht, hret⟩
          exact ⟨m + 1, by omega, le_rfl, t, by rwa [iterate_succ_apply'], hret⟩
      change (_ → (step (step^[m] (some s))).filter _ = none) ∧
        (_ → (step (step^[m] (some s))).filter _ = _)
      rw [next]
      cases he : step (step^[m] (some s)) with
      | none => simp
      | some t => cases hr : returned full s t <;> simp [Option.filter, hr]

lemma stop_dead_iff (full : Bool) (s : Config a b n) (m : ℕ)
    (hlive : step^[m] (some s) ≠ none) :
    (stop full s)^[m] (some s) = none ↔ hasReturn full s m := by
  refine ⟨fun hd => ?_, (stop_iterate full s m).1⟩
  by_contra hn
  exact hlive ((stop_iterate full s m).2 hn ▸ hd)

end OMA.P_mo_370597

open OMA.P_mo_370597

theorem OMA.solution : type_of% @OMA.S_mo_370597.main := by
  intro a b n full k
  let N := Fintype.card (Config a b n)
  let B := min k N
  change maximum a b n full ≤ B ↔ ∀ s : Config a b n,
    (∀ m : ℕ, step^[m] (some s) ≠ none) → hasReturn full s k
  unfold maximum
  simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_range, transfer_zero]
  change (∀ s : Config a b n, step^[N] (some s) ≠ none → ∀ i : ℕ, i < N + 1 →
    (if (stop full s)^[i] (some s) ≠ none then i + 1 else 0) ≤ B) ↔ _
  have hBN : B ≤ N := min_le_right _ _
  have hBk : B ≤ k := min_le_left _ _
  constructor
  · intro h s hlive
    have hb := h s (hlive N) B (by omega)
    have hd : (stop full s)^[B] (some s) = none := by
      by_contra hd
      simp [hd] at hb
    exact (stop_dead_iff full s k (hlive k)).mp (dead_later rfl hBk hd)
  · intro h s hs i hi
    have hlive := live_forever rfl hs
    have hk := (stop_dead_iff full s k (hlive k)).mpr (h s hlive)
    have hB : (stop full s)^[B] (some s) = none := by
      rcases le_total k N with hle | hle
      · simpa [B, min_eq_left hle] using hk
      · rw [show B = N from min_eq_right hle]
        by_contra hn
        exact live_forever rfl hn k hk
    by_cases hle : B ≤ i
    · simp [dead_later rfl hle hB]
    · split
      · omega
      · exact Nat.zero_le _
