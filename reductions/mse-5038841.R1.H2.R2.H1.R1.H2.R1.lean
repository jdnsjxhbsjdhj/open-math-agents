import OMAReductions.R_mse_5038841_R1_H2_R2_H1_R1
import Mathlib

/-!
# Reduction mse-5038841.R1.H2.R2.H1.R1.H2.R1: forced escape and recurrent choice

The target is the open tail: a start `n ≥ 327680` with infinitely many reachable numbers has a
route to a smaller positive number. Assume it has none, so every reachable number is `≥ n`.
Call a number live if infinitely many numbers are reachable from it.

* If some live `k` reachable from `n` reaches no live odd multiple of `5`, then no choice is left
  on the live route from `k`: it is the ordinary Collatz orbit of `k`. It never repeats, and it
  contains no multiple of `5` at all, since halving an even multiple of `5` leads to an odd one.
  Cut at its least term, it is a sequence excluded by `H1`.
* Otherwise every live number reachable from `n` reaches a live odd multiple of `5`, which is
  `≥ 5 * n` since dividing it by `5` may not go below `n`. `H2` excludes this.

`H1` is a statement about the ordinary Collatz map only. `H2` keeps the optional division. The
residue conditions of the target are not repeated: they follow from `n` being least among the
numbers reachable from it. Both hypotheses are implied by the root statement, and both are open.
-/

-- Reduction mse-5038841.R1.H2.R2.H1.R1.H2.R1 of mse-5038841.R1.H2.R2.H1.R1.H2
-- Credit: @bigdegenenergy

namespace OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1

open OMA.S_mse_5038841 Relation

/-- No forced escape: no ordinary Collatz orbit without repetition starts at its least term
`a 0 ≥ 327680` and avoids the multiples of `5`. -/
def H1 : Prop := ∀ a : ℕ → ℕ, 327680 ≤ a 0 → (∀ j, a 0 ≤ a j) →
  (∀ j, a (j + 1) = if a j % 2 = 0 then a j / 2 else 3 * a j + 1) →
  (∀ j, a j % 5 ≠ 0) → Function.Injective a → False

/-- No recurrent escape: it is impossible that `n ≥ 327680` is least among the infinitely many
numbers reachable from it, while each of these with infinitely many reachable numbers reaches an
odd multiple of `5` (at least `5 * n`) that again has infinitely many reachable numbers. -/
def H2 : Prop := ∀ n : ℕ, 327680 ≤ n → (∀ k, ReflTransGen Move n k → n ≤ k) →
  {k : ℕ | ReflTransGen Move n k}.Infinite →
  (∀ k, ReflTransGen Move n k → {m : ℕ | ReflTransGen Move k m}.Infinite →
    ∃ y, ReflTransGen Move k y ∧ y % 2 = 1 ∧ y % 5 = 0 ∧ 5 * n ≤ y ∧
      {m : ℕ | ReflTransGen Move y m}.Infinite) → False

section Helpers

private def C (m : ℕ) : ℕ := if m % 2 = 0 then m / 2 else 3 * m + 1

private lemma move_C (m : ℕ) : Move m (C m) := by
  unfold C
  split_ifs with h
  · exact Or.inl ⟨Nat.even_iff.mpr h, rfl⟩
  · exact Or.inr (Or.inr ⟨Nat.odd_iff.mpr (by omega), rfl⟩)

private lemma forced {m k : ℕ} (h : Move m k) (h5 : ¬ (m % 2 = 1 ∧ m % 5 = 0)) : k = C m := by
  unfold C
  simp only [Move, Nat.even_iff, Nat.odd_iff] at h
  split_ifs <;> omega

private lemma move_pos {x y : ℕ} (hx : 0 < x) (h : Move x y) : 0 < y := by
  simp only [Move, Nat.even_iff, Nat.odd_iff] at h
  omega

private lemma reach_pos {x y : ℕ} (hx : 0 < x) (h : ReflTransGen Move x y) : 0 < y := by
  induction h with
  | refl => exact hx
  | tail _ hm ih => exact move_pos ih hm

private lemma live_step {m : ℕ} (h5 : ¬ (m % 2 = 1 ∧ m % 5 = 0))
    (h : {k : ℕ | ReflTransGen Move m k}.Infinite) :
    {k : ℕ | ReflTransGen Move (C m) k}.Infinite := by
  intro hf
  refine h ((hf.insert m).subset ?_)
  intro k hk
  rcases ReflTransGen.cases_head hk with rfl | ⟨c, hc, hck⟩
  · exact Set.mem_insert _ _
  · rw [forced hc h5] at hck
    exact Set.mem_insert_of_mem _ hck

/-- A live number that reaches no live odd multiple of `5` gives a sequence excluded by `H1`. -/
private lemma forced_escape (h1 : H1) {k : ℕ} (hge : ∀ m, ReflTransGen Move k m → 327680 ≤ m)
    (hinf : {m : ℕ | ReflTransGen Move k m}.Infinite)
    (hno : ∀ y, ReflTransGen Move k y → y % 2 = 1 → y % 5 = 0 →
      ¬ {m : ℕ | ReflTransGen Move y m}.Infinite) : False := by
  let a : ℕ → ℕ := fun j => C^[j] k
  have hs : ∀ j, a (j + 1) = C (a j) := fun j => Function.iterate_succ_apply' C j k
  have hlive : ∀ j, ReflTransGen Move k (a j) ∧ {m : ℕ | ReflTransGen Move (a j) m}.Infinite := by
    intro j
    induction j with
    | zero => exact ⟨.refl, hinf⟩
    | succ j ih =>
      rw [hs]
      exact ⟨ih.1.tail (move_C _), live_step (fun h => hno _ ih.1 h.1 h.2 ih.2) ih.2⟩
  have hodd : ∀ j, ¬ (a j % 2 = 1 ∧ a j % 5 = 0) :=
    fun j h => hno _ (hlive j).1 h.1 h.2 (hlive j).2
  have hbig : ∀ j, 327680 ≤ a j := fun j => hge _ (hlive j).1
  have h5 : ∀ v j, a j = v → a j % 5 ≠ 0 := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro j hj h0
      have ho := hodd j
      have hb := hbig j
      have e : a (j + 1) = a j / 2 := by
        rw [hs, C, if_pos (by omega)]
      exact ih (a j / 2) (by omega) (j + 1) e (by omega)
  have hrange : ∀ m, ReflTransGen Move k m → ∃ j, a j = m := by
    intro m hm
    induction hm with
    | refl => exact ⟨0, rfl⟩
    | tail _ hmv ih =>
      obtain ⟨j, rfl⟩ := ih
      exact ⟨j + 1, by rw [hs, forced hmv (hodd j)]⟩
  have hne : ∀ i j, i < j → a i ≠ a j := by
    intro i j hij he
    have hfold : ∀ m, ∃ l, l < j ∧ a m = a l := by
      intro m
      induction m with
      | zero => exact ⟨0, by omega, rfl⟩
      | succ m ih =>
        obtain ⟨l, hl, hml⟩ := ih
        by_cases hlj : l + 1 < j
        · exact ⟨l + 1, hlj, by rw [hs, hs, hml]⟩
        · have : l + 1 = j := by omega
          exact ⟨i, hij, by rw [he, ← this, hs, hs, hml]⟩
    refine hinf (((Set.finite_Iio j).image a).subset ?_)
    intro m hm
    obtain ⟨t, rfl⟩ := hrange m hm
    obtain ⟨l, hl, hml⟩ := hfold t
    exact ⟨l, hl, hml.symm⟩
  have hinj : Function.Injective a := by
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (hne i j h)
    · exact h
    · exact absurd he.symm (hne j i h)
  obtain ⟨v, ⟨t, rfl⟩, hmin⟩ : ∃ v, (∃ t, a t = v) ∧ ∀ j, v ≤ a j := by
    classical
    have hex : ∃ v, ∃ t, a t = v := ⟨_, 0, rfl⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j => Nat.find_min' hex ⟨j, rfl⟩⟩
  refine h1 (fun j => a (t + j)) (hbig _) (fun j => hmin _) (fun j => hs (t + j))
    (fun j => h5 _ _ rfl) ?_
  intro i j he
  have := hinj he
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_mse_5038841_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hn _ _ hinf
  by_contra hcon
  have hge : ∀ k, ReflTransGen Move n k → n ≤ k := by
    intro k hk
    by_contra hlt
    exact hcon ⟨k, reach_pos (by omega) hk, by omega, hk⟩
  refine h2 n hn hge hinf ?_
  intro k hk hkinf
  by_contra hno
  refine forced_escape h1 (fun m hm => hn.trans (hge m (hk.trans hm))) hkinf ?_
  intro y hy h2y h5y hyinf
  refine hno ⟨y, hy, h2y, h5y, ?_, hyinf⟩
  have hd : Move y (y / 5) :=
    Or.inr (Or.inl ⟨Nat.odd_iff.mpr h2y, Nat.dvd_of_mod_eq_zero h5y, rfl⟩)
  have := hge _ ((hk.trans hy).tail hd)
  omega

end OMA.R_mse_5038841_R1_H2_R2_H1_R1_H2_R1
