import OMAReductions.R_wpc_jones_unknot_R1

-- Reduction wpc-jones-unknot.R1.H2.R2 of step wpc-jones-unknot.R1.H2
-- Credit: @winsid96

/-!
# Two extremal state sums for the Jones unknot problem

For either sign b, take cups exactly at the P crossings of sign b.
Let c be the resulting number of circles, g the number of distinct generators
at these crossings and L the word length. A unit Jones polynomial implies

  L + 1 ≤ c + 3 P,    L + 2 g ≤ n + 4 P.

The first bound uses a coloring injection between any two state graphs.
The second also uses the circle count below. They eliminate the entire
one-sign case for L > n and restrict the number of repeated crossings.

When the first inequality is strict, all extremal contributions must cancel.
There must then be a single flip increasing c. Equality requires a signed
extremal sum of absolute value one, and cannot hold for both signs.
All polynomial and graph calculations below are independent of knot closure.
-/

namespace OMA.R_wpc_jones_unknot_R1_H2_R2

open OMA.S_wpc_jones_unknot Finset LaurentPolynomial
open scoped Classical

-- The six lemmas from chooseReps through circleBound are JonesStateCount,
-- LTS Wiki declarations 2804497 to 2804502, checked here against stateGraph.
-- https://wiki.lefttosolve.com/api/decl/2804502
-- Source: submitted/5b46f3173e8a52b8b694.lean (via LTS Wiki)
private lemma chooseReps {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (S : Finset α) :
    ∃ R ⊆ S, Set.InjOn f (R : Set α) ∧ R.image f = S.image f := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, by simp, rfl⟩
  | @insert a S _ ih =>
    obtain ⟨R, hR, hi, he⟩ := ih
    by_cases h : f a ∈ R.image f
    · exact ⟨R, hR.trans (subset_insert _ _), hi, by rw [image_insert, ← he, insert_eq_of_mem h]⟩
    refine ⟨insert a R, insert_subset_insert a hR, ?_, by rw [image_insert, image_insert, he]⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
    · rfl
    · exact (h (mem_image.mpr ⟨_, hy', hxy.symm⟩)).elim
    · exact (h (mem_image.mpr ⟨_, hx', hxy⟩)).elim
    · exact hi hx' hy' hxy

private lemma columnSum {A : Type} [AddCommGroup A] {m : ℕ}
    (x : Fin (m + 1) → A) :
    ∑ k : Fin m, (x k.succ - x k.castSucc) = x (Fin.last m) - x 0 := by
  rw [sum_sub_distrib]
  have e := (Fin.sum_univ_succ x).symm.trans (Fin.sum_univ_castSucc x)
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm, e, add_comm]

private lemma jumpsSum {A : Type} [AddCommGroup A] {m n : ℕ}
    (i : Fin m → Fin n) (d : Fin m → A) (x : Fin (m + 1) → Fin (n + 1) → A)
    (hc : ∀ j, x 0 j = x (Fin.last m) j)
    (hd : ∀ k : Fin m, ∀ j : Fin (n + 1), x k.succ j - x k.castSucc j =
      (if (i k).val = j.val then d k else 0) +
      (if (i k).val + 1 = j.val then d k else 0)) :
    ∀ l : ℕ, l ≤ n → (∑ k, if (i k).val = l then d k else 0) = 0 := by
  have step (l : ℕ) (hl : l ≤ n) :
      (∑ k, if (i k).val = l then d k else 0) +
        (∑ k, if (i k).val + 1 = l then d k else 0) = 0 := by
    let j : Fin (n + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
    rw [← sum_add_distrib]
    calc
      _ = ∑ k : Fin m, (x k.succ j - x k.castSucc j) :=
        sum_congr rfl fun k _ => (hd k j).symm
      _ = 0 := by rw [columnSum (fun r => x r j), hc j, sub_self]
  intro l
  induction l with
  | zero => simpa using step 0 (Nat.zero_le _)
  | succ l ih =>
    intro hl
    simpa [ih (by omega)] using step (l + 1) hl

private lemma arcLabels {n : ℕ} {w : Word n} {s : Fin w.length → Bool}
    {A : Type} [AddCommGroup A]
    (x : Fin (w.length + 1) → Fin (n + 1) → A)
    (hx : ∀ r j t l, stateArc w s (r, j) (t, l) → x r j = x t l)
    (k : Fin w.length) (j : Fin (n + 1)) :
    let i := (w.get k).1
    let d := if s k then x k.succ i.castSucc - x k.castSucc i.castSucc else 0
    x k.succ j - x k.castSucc j =
      (if i.val = j.val then d else 0) + (if i.val + 1 = j.val then d else 0) := by
  let i := (w.get k).1
  dsimp only
  by_cases hs : s k = true
  · have top : x k.castSucc i.castSucc = x k.castSucc i.succ := by
      apply hx
      exact Or.inr ⟨k, by simp only [hs, if_true]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    have bot : x k.succ i.castSucc = x k.succ i.succ := by
      apply hx
      exact Or.inr ⟨k, by simp only [hs, if_true]; exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
    by_cases h : i.val = j.val
    · have : j = i.castSucc := Fin.ext h.symm
      subst j
      simp [hs, i]
    by_cases g : i.val + 1 = j.val
    · have : j = i.succ := Fin.ext g.symm
      subst j
      simp [hs, i] at top bot ⊢
      rw [top, bot]
    have st : x k.castSucc j = x k.succ j := by
      apply hx
      exact Or.inr ⟨k, by simp only [hs, if_true]; exact Or.inl ⟨⟨rfl, rfl, trivial⟩, Ne.symm h, Ne.symm g⟩⟩
    simp only [i] at h g
    simp only [if_neg h, if_neg g, st, sub_self, add_zero]
  · have st : x k.castSucc j = x k.succ j := by
      apply hx
      exact Or.inr ⟨k, by simp only [hs]; exact ⟨rfl, rfl, trivial⟩⟩
    simp [hs, st]

private lemma labelsZero {n : ℕ} {w : Word n} {s : Fin w.length → Bool}
    {A : Type} [AddCommGroup A]
    (x : Fin (w.length + 1) → Fin (n + 1) → A)
    (hx : ∀ r j t l, stateArc w s (r, j) (t, l) → x r j = x t l)
    (R : Finset (Fin w.length))
    (hi : Set.InjOn (fun k => (w.get k).1) (R : Set _))
    (h0 : x 0 0 = 0)
    (hcol : ∀ j : Fin n, j ∉ (univ.filter (fun k => s k = true)).image
        (fun k => (w.get k).1) → x 0 j.succ = 0)
    (hjump : ∀ k ∈ (univ.filter (fun k => s k = true)) \ R,
      x k.succ (w.get k).1.castSucc = x k.castSucc (w.get k).1.castSucc) :
    ∀ r j, x r j = 0 := by
  let i (k : Fin w.length) := (w.get k).1
  let d (k : Fin w.length) := if s k then
    x k.succ (i k).castSucc - x k.castSucc (i k).castSucc else 0
  have hc (j) : x 0 j = x (Fin.last w.length) j := hx _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  have sums := jumpsSum i d x hc (arcLabels x hx)
  have out (k : Fin w.length) (hk : k ∉ R) : d k = 0 := by
    by_cases hs : s k = true
    · have hh := hjump k (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs⟩, hk⟩)
      simp only [d, hs, if_true, i, hh, sub_self]
    · simp [d, hs]
  have dz (k) : d k = 0 := by
    by_cases hk : k ∈ R
    · have h := sums (i k).val (i k).isLt.le
      rw [sum_eq_single k] at h
      · simpa only [if_true] using h
      · intro l _ hne
        by_cases hl : l ∈ R
        · exact if_neg (fun e => hne (hi hl hk (Fin.ext e)))
        · simp [out l hl]
      · simp
    · exact out k hk
  have rows (r) (j) : x r j = x 0 j := by
    induction r using Fin.induction with
    | zero => rfl
    | succ k ih =>
      have hh := arcLabels x hx k j
      change x k.succ j - x k.castSucc j =
        (if (i k).val = j.val then d k else 0) +
        (if (i k).val + 1 = j.val then d k else 0) at hh
      simp only [dz, ite_self, add_zero, sub_eq_zero] at hh
      exact hh.trans ih
  intro r j
  rw [rows]
  induction j using Fin.induction with
  | zero => exact h0
  | succ j ih =>
    by_cases hj : j ∈ (univ.filter (fun k => s k = true)).image (fun k => (w.get k).1)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      have hs := (mem_filter.mp hk).2
      have top : x k.castSucc (i k).castSucc = x k.castSucc (i k).succ := by
        apply hx
        exact Or.inr ⟨k, by simp only [hs, if_true]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
      rw [rows, rows k.castSucc] at top
      exact top.symm.trans ih
    · exact hcol j hj

lemma circleBound {n : ℕ} (w : Word n) (s : Fin w.length → Bool) :
    let Q := univ.filter (fun k => s k = true)
    Nat.card (stateGraph w s).ConnectedComponent +
      2 * (Q.image (fun k => (w.get k).1)).card ≤ n + 1 + Q.card := by
  let Q := univ.filter (fun k => s k = true)
  let i (k : Fin w.length) := (w.get k).1
  let U := Q.image i
  obtain ⟨R, hR, hi, he⟩ := chooseReps i Q
  have cr : R.card = U.card := (card_image_iff.mpr hi).symm.trans (congrArg card he)
  let G := stateGraph w s
  let color (f : G.ConnectedComponent → ZMod 2) (r : Fin (w.length + 1)) (j : Fin (n + 1)) :=
    f (G.connectedComponentMk (r, j))
  let code (f : G.ConnectedComponent → ZMod 2) :
      ZMod 2 × (↥(Uᶜ) → ZMod 2) × (↥(Q \ R) → ZMod 2) :=
    (color f 0 0, fun j => color f 0 j.val.succ,
      fun k => color f k.val.succ (i k.val).castSucc - color f k.val.castSucc (i k.val).castSucc)
  have hinj : Function.Injective code := by
    intro f g e
    let x (r : Fin (w.length + 1)) (j : Fin (n + 1)) := color f r j - color g r j
    have hx : ∀ r j t l, stateArc w s (r, j) (t, l) → x r j = x t l := by
      intro r j t l ha
      have eq : G.connectedComponentMk (r, j) = G.connectedComponentMk (t, l) := by
        by_cases h : (r, j) = (t, l)
        · rw [h]
        · have a : G.Adj (r, j) (t, l) := ⟨h, Or.inl ha⟩
          exact SimpleGraph.ConnectedComponent.sound a.reachable
      simp only [x, color, eq]
    have hzero : ∀ r j, x r j = 0 := by
      refine labelsZero x hx R hi (sub_eq_zero.mpr (congrArg Prod.fst e)) ?_ ?_
      · intro j hj
        exact sub_eq_zero.mpr (congrFun (congrArg (fun z => z.2.1) e)
          (⟨j, mem_compl.mpr hj⟩ : ↥(Uᶜ)))
      · intro k hk
        have hk' := congrFun (congrArg (fun z => z.2.2) e) (⟨k, hk⟩ : ↥(Q \ R))
        change color f k.succ (i k).castSucc - color f k.castSucc (i k).castSucc =
          color g k.succ (i k).castSucc - color g k.castSucc (i k).castSucc at hk'
        dsimp only [x]
        rw [sub_eq_sub_iff_add_eq_add] at hk' ⊢
        exact hk'.trans (add_comm _ _)
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ v => exact sub_eq_zero.mp (hzero v.1 v.2)
  have hc := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_fun, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_zmod, Nat.card_eq_fintype_card (α := ↥(Uᶜ)), Nat.card_eq_fintype_card (α := ↥(Q \ R)),
    Fintype.card_coe, Fintype.card_coe, card_compl, Fintype.card_fin, card_sdiff_of_subset hR,
    cr, ← pow_add, ← pow_succ'] at hc
  have hn := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hc
  have hU : U.card ≤ n := by simpa using card_le_univ U
  have hQ : U.card ≤ Q.card := card_image_le
  change Nat.card G.ConnectedComponent + 2 * U.card ≤ n + 1 + Q.card
  omega

private lemma transfer {n : ℕ} {w : Word n} {s t : Fin w.length → Bool}
    (x : StateVertex w → ZMod 2)
    (hx : ∀ a b, stateArc w s a b → x a = x b)
    (h : ∀ k, s k ≠ t k →
      let i := (w.get k).1
      x (k.castSucc, i.castSucc) - x (k.succ, i.castSucc) +
        (x (k.castSucc, i.castSucc) - x (k.castSucc, i.succ)) = 0) :
    ∀ a b, stateArc w t a b → x a = x b := by
  intro a b hab
  rcases hab with hc | ⟨k, hk⟩
  · exact hx _ _ (.inl hc)
  by_cases he : s k = t k
  · exact hx _ _ (.inr ⟨k, by rw [he]; exact hk⟩)
  let i := (w.get k).1
  have jump := h k he
  dsimp only at jump hk
  have sq : x (k.castSucc, i.castSucc) = x (k.succ, i.castSucc) ∧
      x (k.castSucc, i.castSucc) = x (k.castSucc, i.succ) ∧
      x (k.castSucc, i.castSucc) = x (k.succ, i.succ) := by
    change x (k.castSucc, i.castSucc) - x (k.succ, i.castSucc) +
      (x (k.castSucc, i.castSucc) - x (k.castSucc, i.succ)) = 0 at jump
    by_cases hs : s k = true
    · have top : x (k.castSucc, i.castSucc) = x (k.castSucc, i.succ) :=
        hx _ _ (.inr ⟨k, by simp only [hs, if_true]; exact .inr (.inl ⟨rfl,rfl,rfl,rfl⟩)⟩)
      have bot : x (k.succ, i.castSucc) = x (k.succ, i.succ) :=
        hx _ _ (.inr ⟨k, by simp only [hs, if_true]; exact .inr (.inr ⟨rfl,rfl,rfl,rfl⟩)⟩)
      rw [← top, sub_self, add_zero, sub_eq_zero] at jump
      exact ⟨jump, top, jump.trans bot⟩
    · have st (j : Fin (n+1)) : x (k.castSucc, j) = x (k.succ, j) :=
        hx _ _ (.inr ⟨k, by simp only [hs]; exact ⟨rfl,rfl,trivial⟩⟩)
      rw [← st, sub_self, zero_add, sub_eq_zero] at jump
      exact ⟨st _, jump, jump.trans (st _)⟩
  have straight (j : Fin (n+1)) : x (k.castSucc, j) = x (k.succ, j) := by
    by_cases h₁ : j.val = i.val
    · rw [show j = i.castSucc from Fin.ext h₁]
      exact sq.1
    by_cases h₂ : j.val = i.val + 1
    · rw [show j = i.succ from Fin.ext h₂]
      exact sq.2.1.symm.trans sq.2.2
    apply hx
    refine .inr ⟨k, ?_⟩
    dsimp only
    split
    · exact .inl ⟨⟨rfl,rfl,rfl⟩,h₁,h₂⟩
    · exact ⟨rfl,rfl,rfl⟩
  obtain ⟨r,j⟩ := a
  obtain ⟨u,l⟩ := b
  dsimp only at hk
  have pass (hr : r.val = k.val) (hu : u.val = k.val+1) (hj : j = l) :
      x (r,j) = x (u,l) := by
    rw [show r = k.castSucc from Fin.ext hr, show u = k.succ from Fin.ext hu, hj]
    exact straight l
  split at hk
  · rcases hk with ⟨⟨hr,hu,hj⟩,_,_⟩ | ⟨hr,hu,hj,hl⟩ | ⟨hr,hu,hj,hl⟩
    · exact pass hr hu hj
    · rw [show r = k.castSucc from Fin.ext hr, show u = k.castSucc from Fin.ext hu,
        show j = i.castSucc from Fin.ext hj, show l = i.succ from Fin.ext hl]
      exact sq.2.1
    · rw [show r = k.succ from Fin.ext hr, show u = k.succ from Fin.ext hu,
        show j = i.castSucc from Fin.ext hj, show l = i.succ from Fin.ext hl]
      exact sq.1.symm.trans sq.2.2
  · exact pass hk.1 hk.2.1 hk.2.2

/-- One extra bit per differing smoothing suffices to encode a component coloring. -/
lemma circleCompare {n : ℕ} (w : Word n) (s t : Fin w.length → Bool) :
    Nat.card (stateGraph w s).ConnectedComponent ≤
      Nat.card (stateGraph w t).ConnectedComponent + (univ.filter fun k => s k ≠ t k).card := by
  let G := stateGraph w s
  let H := stateGraph w t
  let E := univ.filter fun k => s k ≠ t k
  let pick : H.ConnectedComponent → StateVertex w := @Quotient.out _ H.reachableSetoid
  let c (f : G.ConnectedComponent → ZMod 2) (v : StateVertex w) := f (G.connectedComponentMk v)
  let tag (f : G.ConnectedComponent → ZMod 2) (k : ↥E) :=
    let i := (w.get k.val).1
    c f (k.val.castSucc, i.castSucc) - c f (k.val.succ, i.castSucc) +
      (c f (k.val.castSucc, i.castSucc) - c f (k.val.castSucc, i.succ))
  let code (f : G.ConnectedComponent → ZMod 2) :=
    ((fun a : H.ConnectedComponent => c f (pick a)), tag f)
  have inj : Function.Injective code := by
    intro f g h
    let x (v : StateVertex w) := c f v - c g v
    have hx : ∀ a b, stateArc w s a b → x a = x b := by
      intro a b hab
      by_cases he : a = b
      · rw [he]
      have e : G.connectedComponentMk a = G.connectedComponentMk b :=
        SimpleGraph.ConnectedComponent.sound (show G.Adj a b from ⟨he, .inl hab⟩).reachable
      simp only [x, c, e]
    have hy : ∀ a b, stateArc w t a b → x a = x b := by
      apply transfer x hx
      intro k hk
      have hh := congrFun (congrArg Prod.snd h) (⟨k, mem_filter.mpr ⟨mem_univ _,hk⟩⟩ : ↥E)
      dsimp only [code, tag] at hh
      dsimp only [x]
      linear_combination hh
    have along {a b : StateVertex w} (p : H.Walk a b) : x a = x b := by
      induction p with
      | nil => rfl
      | @cons v u _ adj _ ih =>
        apply Eq.trans _ ih
        rcases adj.2 with he | he
        · exact hy v u he
        · exact (hy u v he).symm
    funext y
    induction y using SimpleGraph.ConnectedComponent.ind with
    | _ v =>
      let j := H.connectedComponentMk v
      have he : H.connectedComponentMk (pick j) = j := @Quotient.out_eq _ H.reachableSetoid j
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact he
      have hz : x (pick j) = 0 := sub_eq_zero.mpr (congrFun (congrArg Prod.fst h) j)
      exact sub_eq_zero.mp ((along p).symm.trans hz)
  have hc := Nat.card_le_card_of_injective code inj
  rw [Nat.card_fun, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := ↥E), Fintype.card_coe, ← pow_add] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hc

/-- The coefficient at or beyond the outermost possible exponent, in either orientation. -/
lemma tip (a k z D : ℤ) (hD : D = 1 ∨ D = -1) (m : ℕ)
    (hz : D * k + 2 * m ≤ D * z) :
    (C a * T k * (-T 2 - T (-2)) ^ m : LaurentPolynomial ℤ).coeff z =
      if D * k + 2 * m = D * z then a * (-1) ^ m else 0 := by
  induction m generalizing k with
  | zero =>
    rw [pow_zero, mul_one, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    rcases hD with rfl | rfl <;> simp
  | succ m ih =>
    have e : (C a * T k * (-T 2 - T (-2)) ^ (m + 1) : LaurentPolynomial ℤ) =
        -(C a * T (k + 2) * (-T 2 - T (-2)) ^ m) -
          C a * T (k + -2) * (-T 2 - T (-2)) ^ m := by
      rw [pow_succ, T_add, T_add]
      ring
    rw [e, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg,
      Finsupp.sub_apply, Finsupp.neg_apply,
      ih (k + 2) (by rcases hD with rfl | rfl <;> simp at hz ⊢ <;> omega),
      ih (k + -2) (by rcases hD with rfl | rfl <;> simp at hz ⊢ <;> omega), pow_succ]
    rcases hD with rfl | rfl <;> simp at hz ⊢ <;> split_ifs <;> omega

lemma oriented {n : ℕ} (w : Word n) (b : Bool) (s : Fin w.length → Bool) :
    let t := fun k : Fin w.length => decide ((w.get k).2 = b)
    let D : ℤ := if b then -1 else 1
    D * (∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1) =
      w.length - 2 * ((univ.filter fun k => s k ≠ t k).card : ℤ) ∧
    D * (∑ k : Fin w.length, if (w.get k).2 then 1 else -1) =
      w.length - 2 * ((univ.filter fun k => (w.get k).2 = b).card : ℤ) := by
  let t := fun k : Fin w.length => decide ((w.get k).2 = b)
  have count (P : Fin w.length → Prop) [DecidablePred P] :
      (∑ k : Fin w.length, ((1:ℤ) - 2 * (if P k then 1 else 0))) =
        w.length - 2 * ((univ.filter P).card : ℤ) := by
    rw [sum_sub_distrib, ← mul_sum, sum_boole]
    simp
  constructor
  · rw [mul_sum, ← count (fun k => s k ≠ t k)]
    apply sum_congr rfl
    intro k _
    have f (b u v : Bool) : (if b then (-1 : ℤ) else 1) * (if u = v then -1 else 1) =
        1 - 2 * (if u ≠ decide (v = b) then 1 else 0) := by
      cases b <;> cases u <;> cases v <;> decide
    exact f b (s k) (w.get k).2
  · rw [mul_sum, ← count (fun k => (w.get k).2 = b)]
    apply sum_congr rfl
    intro k _
    cases b <;> cases hc : (w.get k).2 <;> simp

lemma circlesPos {n : ℕ} (w : Word n) (s : Fin w.length → Bool) :
    1 ≤ Nat.card (stateGraph w s).ConnectedComponent := by
  let : Nonempty (stateGraph w s).ConnectedComponent :=
    ⟨(stateGraph w s).connectedComponentMk (0, 0)⟩
  exact Nat.card_pos

/-- An exact signed state sum at the extreme, zero strictly beyond it. -/
lemma extremeCoeff {n : ℕ} (w : Word n) (b : Bool) (z : ℤ) :
    let t := fun k : Fin w.length => decide ((w.get k).2 = b)
    let D : ℤ := if b then -1 else 1
    let P := (univ.filter fun k : Fin w.length => (w.get k).2 = b).card
    let c := fun s => Nat.card (stateGraph w s).ConnectedComponent
    let B : ℤ := 2 * ((c t : ℤ) - 1 + 3 * P - w.length)
    let W : ℤ := ∑ k : Fin w.length, if (w.get k).2 then 1 else -1
    let a : ℤ := if Even W then 1 else -1
    B ≤ D * z →
    (jones w).coeff z =
      if B = D * z then a * ∑ s : Fin w.length → Bool,
        if c s = c t + (univ.filter fun k => s k ≠ t k).card
        then (-1 : ℤ) ^ (c s - 1) else 0
      else 0 := by
  intro t D P c B W a hz
  have hD : D = 1 ∨ D = -1 := by unfold D; split <;> simp
  let E (s : Fin w.length → Bool) : ℤ := ∑ k : Fin w.length, if s k = (w.get k).2 then -1 else 1
  change (C a * T (-3 * W) * (∑ s : Fin w.length → Bool,
      T (E s) * (-T 2 - T (-2)) ^ (c s - 1)) : LaurentPolynomial ℤ).coeff z = _
  rw [mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, mul_sum _ _ a, ite_sum_zero]
  apply sum_congr rfl
  intro s _
  let d := (univ.filter fun k => s k ≠ t k).card
  have h1 : D * E s = w.length - 2 * (d : ℤ) := (oriented w b s).1
  have h2 : D * W = w.length - 2 * (P : ℤ) := (oriented w b s).2
  have hp : 1 ≤ c s := circlesPos w s
  have hc : c s ≤ c t + d := circleCompare w s t
  have e : D * (-3 * W + E s) + 2 * (↑(c s - 1) : ℤ) =
      B + 2 * ((c s : ℤ) - c t - d) := by
    rw [Nat.cast_sub hp, Nat.cast_one]
    dsimp only [B]
    linear_combination h1 - 3 * h2
  rw [← mul_assoc, mul_assoc (C a), ← T_add, tip a _ _ D hD _ (by rw [e]; omega), e]
  change (if B + 2 * ((c s : ℤ) - c t - d) = D * z then a * (-1) ^ (c s - 1) else 0) =
    if B = D * z then a * (if c s = c t + d then (-1) ^ (c s - 1) else 0) else 0
  split_ifs <;> omega

/-- Cancellation at an extreme requires a one-crossing change increasing the circle count. -/
lemma jump {n : ℕ} (w : Word n) (t : Fin w.length → Bool) :
    let c := fun s => Nat.card (stateGraph w s).ConnectedComponent
    (∑ s : Fin w.length → Bool,
      if c s = c t + (univ.filter fun k => s k ≠ t k).card
      then (-1 : ℤ) ^ (c s - 1) else 0) = 0 →
    ∃ u : Fin w.length → Bool, (univ.filter fun k => u k ≠ t k).card = 1 ∧ c u = c t + 1 := by
  intro c h
  by_contra hno
  rw [sum_eq_single t] at h
  · simp at h
  · intro s _ hst
    apply if_neg
    intro he
    obtain ⟨k,hk⟩ : ∃ k, s k ≠ t k := Function.ne_iff.mp hst
    let u := fun j => if j = k then s j else t j
    let A := univ.filter fun j => s j ≠ t j
    have hmem : k ∈ A := mem_filter.mpr ⟨mem_univ _, hk⟩
    have e₁ : (univ.filter fun j => u j ≠ t j) = {k} := by
      ext j
      by_cases h : j = k <;> simp [u, h, hk]
    have e₂ : (univ.filter fun j => s j ≠ u j) = A.erase k := by
      ext j
      by_cases h : j = k <;> simp [A, u, h]
    have h₁ : c u ≤ c t + (univ.filter fun j => u j ≠ t j).card := circleCompare w u t
    have h₂ : c s ≤ c u + (univ.filter fun j => s j ≠ u j).card := circleCompare w s u
    rw [e₁, card_singleton] at h₁
    rw [e₂, card_erase_of_mem hmem] at h₂
    change c s = c t + A.card at he
    have hA : 0 < A.card := card_pos.mpr ⟨k,hmem⟩
    exact hno ⟨u, by rw [e₁, card_singleton], by omega⟩
  · simp

/-- Two sign-sensitive crossing bounds and the precise cancellation alternative. -/
lemma constraints {n : ℕ} (w : Word n) (hj : jones w = 1) (b : Bool) :
    let t := fun (b : Bool) (k : Fin w.length) => decide ((w.get k).2 = b)
    let P := fun b => (univ.filter fun k : Fin w.length => (w.get k).2 = b).card
    let c := fun s => Nat.card (stateGraph w s).ConnectedComponent
    let d := fun s (b : Bool) => (univ.filter fun k => s k ≠ t b k).card
    let A := fun b => ∑ s : Fin w.length → Bool,
      if c s = c (t b) + d s b then (-1 : ℤ) ^ (c s - 1) else 0
    w.length + 2 * ((univ.filter fun k : Fin w.length => (w.get k).2 = b).image
      (fun k => (w.get k).1)).card ≤ n + 4 * P b ∧
    ((w.length + 1 < c (t b) + 3 * P b ∧ A b = 0 ∧
        ∃ u, d u b = 1 ∧ c u = c (t b) + 1) ∨
      (w.length + 1 = c (t b) + 3 * P b ∧ (A b = 1 ∨ A b = -1))) := by
  intro t P c d A
  let D : ℤ := if b then -1 else 1
  let B : ℤ := 2 * ((c (t b) : ℤ) - 1 + 3 * P b - w.length)
  let W : ℤ := ∑ k : Fin w.length, if (w.get k).2 then 1 else -1
  let a : ℤ := if Even W then 1 else -1
  have coeff (z : ℤ) (hz : B ≤ D * z) :
      (1 : LaurentPolynomial ℤ).coeff z = if B = D * z then a * A b else 0 := by
    rw [← hj]
    exact extremeCoeff w b z hz
  have hn : 0 ≤ B := by
    by_contra! h
    have he := coeff 0 (by rw [mul_zero]; exact h.le)
    rw [mul_zero, if_neg h.ne, AddMonoidAlgebra.coeff_one_zero] at he
    contradiction
  have hl : w.length + 1 ≤ c (t b) + 3 * P b := by unfold B at hn; omega
  constructor
  · let Q := univ.filter fun k : Fin w.length => (w.get k).2 = b
    have hQ : (univ.filter fun k => t b k = true) = Q := by
      ext k
      simp [t, Q]
    have h := circleBound w (t b)
    change c (t b) + 2 * ((univ.filter fun k => t b k = true).image
      (fun k => (w.get k).1)).card ≤ n + 1 + (univ.filter fun k => t b k = true).card at h
    rw [hQ] at h
    change w.length + 2 * (Q.image (fun k => (w.get k).1)).card ≤ n + 4 * Q.card
    change w.length + 1 ≤ c (t b) + 3 * Q.card at hl
    omega
  rcases hl.eq_or_lt with h | h
  · right
    refine ⟨h, ?_⟩
    have he : B = D * 0 := by rw [mul_zero]; unfold B; omega
    have ha := coeff 0 he.le
    rw [if_pos he, AddMonoidAlgebra.coeff_one_zero] at ha
    unfold a at ha
    split at ha <;> simp at ha <;> omega
  · left
    have hp : 0 < B := by unfold B; omega
    have he : B = D * (D * B) := by unfold D; split <;> simp
    have hz : D * B ≠ 0 := by unfold D; split <;> simp [hp.ne']
    have ha := coeff (D * B) he.le
    rw [if_pos he, ← T_zero, T_apply, if_neg (Ne.symm hz)] at ha
    have hA : A b = 0 := by
      unfold a at ha
      split at ha <;> simp at ha <;> omega
    exact ⟨h, hA, jump w (t b) hA⟩

/-- Both extreme coefficients cancel. Each preferred state has a circle-increasing flip. -/
def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ w : Word n, n + 1 ≤ w.length →
    (∀ i : Fin n, ∃ x ∈ w, x.1 = i) → closesToKnot w → jones w = 1 →
    let t := fun (b : Bool) (k : Fin w.length) => decide ((w.get k).2 = b)
    let P := fun b => (univ.filter fun k : Fin w.length => (w.get k).2 = b).card
    let c := fun s => Nat.card (stateGraph w s).ConnectedComponent
    let d := fun s (b : Bool) => (univ.filter fun k => s k ≠ t b k).card
    let A := fun b => ∑ s : Fin w.length → Bool,
      if c s = c (t b) + d s b then (-1 : ℤ) ^ (c s - 1) else 0
    (∀ b, w.length + 2 * ((univ.filter fun k : Fin w.length => (w.get k).2 = b).image
      (fun k => (w.get k).1)).card ≤ n + 4 * P b) →
    (∀ b, w.length + 1 < c (t b) + 3 * P b ∧ A b = 0 ∧
        ∃ u, d u b = 1 ∧ c u = c (t b) + 1) →
    Relation.EqvGen MarkovMove ⟨n,w⟩ ⟨0,[]⟩

/-- One extreme survives at degree zero. The other has a circle-increasing flip. -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ w : Word n, n + 1 ≤ w.length →
    (∀ i : Fin n, ∃ x ∈ w, x.1 = i) → closesToKnot w → jones w = 1 →
    let t := fun (b : Bool) (k : Fin w.length) => decide ((w.get k).2 = b)
    let P := fun b => (univ.filter fun k : Fin w.length => (w.get k).2 = b).card
    let c := fun s => Nat.card (stateGraph w s).ConnectedComponent
    let d := fun s (b : Bool) => (univ.filter fun k => s k ≠ t b k).card
    let A := fun b => ∑ s : Fin w.length → Bool,
      if c s = c (t b) + d s b then (-1 : ℤ) ^ (c s - 1) else 0
    (∀ b, w.length + 2 * ((univ.filter fun k : Fin w.length => (w.get k).2 = b).image
      (fun k => (w.get k).1)).card ≤ n + 4 * P b) →
    ∀ b, (w.length + 1 = c (t b) + 3 * P b ∧ (A b = 1 ∨ A b = -1)) →
    (w.length + 1 < c (t (!b)) + 3 * P (!b) ∧ A (!b) = 0 ∧
        ∃ u, d u (!b) = 1 ∧ c u = c (t (!b)) + 1) →
    Relation.EqvGen MarkovMove ⟨n,w⟩ ⟨0,[]⟩

theorem main : H1 → H2 → OMA.R_wpc_jones_unknot_R1.H2 := by
  intro h₁ h₂ n hn w hl hall hk hj
  have hc := constraints w hj
  have hb := fun b => (hc b).1
  have h := fun b => (hc b).2
  rcases h false with hf | hf <;> rcases h true with ht | ht
  · apply h₁ n hn w hl hall hk hj hb
    rintro (_ | _)
    · exact hf
    · exact ht
  · exact h₂ n hn w hl hall hk hj hb true ht hf
  · exact h₂ n hn w hl hall hk hj hb false hf ht
  · have hsum :
        (univ.filter fun k : Fin w.length => (w.get k).2 = true).card +
        (univ.filter fun k : Fin w.length => (w.get k).2 = false).card = w.length := by
      simpa using card_filter_add_card_filter_not
        (s := univ) (p := fun k : Fin w.length => (w.get k).2 = true)
    have hf' := hf.1
    have ht' := ht.1
    dsimp only at hf' ht'
    omega

end OMA.R_wpc_jones_unknot_R1_H2_R2
