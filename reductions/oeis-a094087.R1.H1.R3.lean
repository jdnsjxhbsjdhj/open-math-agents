import OMAReductions.R_oeis_a094087_R1

/-!
# A094087. Cross-axis excess and compatible contractions

Credit: @billylubanski with Codex (GPT-6). Richard Bean's conjecture from
OEIS A094087, stated by Sudharsan Rajendiran. Parent reduction by @Hiphex.

The first step gives a lower bound valid for every cover. Our proof uses
adjacent pairs to transfer excess between the two axes, extending @bug2k4's
isolated-row argument (TwoDirections.md, commit
4df77362174dbf13cc3fb45929f504b4c878af0e of bug2k4/lefttosolve-research).
It yields |D| ≥ mr + ceil(3m/7). The second step only concerns the narrow
band above that bound and below the conjectured minimum.

Keep n = m − 5 consecutive rows and, independently, n consecutive columns.
A and B cover the two rectangles obtained by the separate operations.
Label their centers by their old coordinates, giving sets U and V.
Retain old centers kept by both, and project new centers from either
operation. Projection preserves service to every surviving client.
A client can remain uncovered only if every server it had on each
rectangle was an old center removed by the other operation. Q repairs
these conflicts. The budget includes old centers lost in both operations
exactly once as a correction to adding the two savings. If it holds, the
net saving is at least 2m − 3, precisely the induction increment.
-/

namespace OMA.R_oeis_a094087_R1_H1_R3

open Finset OMA.S_oeis_a094087

/-- The two-axis excess estimate, equivalent to 7(5|D|−m²) ≥ 8m. -/
def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    let m := 5*r+1
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    7*(m*r)+3*m ≤ 7*D.card

/-- Independent rectangular repairs with a budget for simultaneous losses. -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    let m := 5*r+1
    let n := 5*(r-1)+1
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    7*(m*r)+3*m ≤ 7*D.card → D.card+2 ≤ m*r+3*r →
    let hit {u v : ℕ} (p : ZMod u × ZMod v) (x : ZMod u) (y : ZMod v) : Prop :=
      p = (x,y) ∨ (p.1 = x ∧ (p.2 = y+1 ∨ p.2 = y-1)) ∨
        (p.2 = y ∧ (p.1 = x+1 ∨ p.1 = x-1))
    ∃ (a b : ZMod m) (A : Finset (ZMod n × ZMod m)) (B : Finset (ZMod m × ZMod n))
        (Q : Finset (ZMod n × ZMod n)),
      let f (i : ZMod n) := a + i.val
      let g (j : ZMod n) := b + j.val
      let F (p : ZMod n × ZMod m) := (f p.1, p.2)
      let G (p : ZMod m × ZMod n) := (p.1, g p.2)
      let U := A.image F
      let V := B.image G
      (∀ i j, ∃ p ∈ A, hit p i j) ∧ (∀ i j, ∃ p ∈ B, hit p i j) ∧
      (∀ i j, (∀ p ∈ A, hit p i (g j) → F p ∈ D \ V) →
        (∀ p ∈ B, hit p (f i) j → G p ∈ D \ U) →
        ∃ q ∈ Q, q = (i,j) ∨ Adj q (i,j)) ∧
      A.card + B.card + (D \ (U ∪ V)).card + Q.card + (2*n+7) ≤ 2*D.card

variable {m n : ℕ} [NeZero n]

/-- Collapse the deleted interval to its two bordering points.
The neighbor just past n−1 is sent back to n−1. All deeper deleted
points, including the one just before 0, can go to 0. -/
private theorem retract (hm : n+5 = m) (a : ZMod m) :
    let f (i : ZMod n) := a + i.val
    ∃ π : ZMod m → ZMod n, (∀ i, π (f i) = i) ∧
      (∀ i, π (f i + 1) = i ∨ π (f i + 1) = i+1) ∧
      (∀ i, π (f i - 1) = i ∨ π (f i - 1) = i-1) := by
  intro f
  let π (z : ZMod m) : ZMod n :=
    if (z-a).val < n then ((z-a).val : ZMod n) else
    if (z-a).val = n then -1 else 0
  have eval (k : ℕ) (hk : k < m) :
      π (a + k) = if k < n then (k : ZMod n) else if k = n then -1 else 0 := by
    dsimp only [π]
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt hk]
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i
    have hi := i.val_lt
    dsimp only [f]
    rw [eval _ (by omega), if_pos hi, ZMod.natCast_zmod_val]
  · intro i
    have hi := i.val_lt
    dsimp only [f]
    rw [add_assoc, ← Nat.cast_succ, eval _ (by omega)]
    by_cases h : i.val+1 < n
    · right
      rw [if_pos h, Nat.cast_succ, ZMod.natCast_zmod_val]
    · left
      have hn : i.val+1 = n := by omega
      rw [if_neg h, if_pos hn]
      have e : (i:ZMod n) + 1 = 0 := by
        conv_lhs => lhs; rw [← ZMod.natCast_zmod_val i]
        rw [← Nat.cast_succ, Nat.succ_eq_add_one, hn, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left e).symm
  · intro i
    have hi := i.val_lt
    dsimp only [f]
    by_cases h : i.val = 0
    · left
      have eq : i = 0 := by simpa using congrArg (fun t : ℕ => (t:ZMod n)) h
      have hh : (a:ZMod m) + (i.val : ZMod m) - 1 = a + ((m-1:ℕ) : ZMod m) := by
        rw [h, Nat.cast_zero, add_zero, Nat.cast_sub (by omega), Nat.cast_one, ZMod.natCast_self]
        ring
      rw [hh, eval _ (by omega), if_neg (by omega), if_neg (by omega), eq]
    · right
      rw [add_sub_assoc, ← Nat.cast_one (R := ZMod m), ← Nat.cast_sub (by omega),
        eval _ (by omega), if_pos (by omega), Nat.cast_sub (by omega), Nat.cast_one,
        ZMod.natCast_zmod_val]

private theorem cut_budget {α : Type} [DecidableEq α] (D U V : Finset α) :
    let R := ((U ∪ V) \ D) ∪ (U ∩ V)
    R.card + D.card ≤ U.card + V.card + (D \ (U ∪ V)).card := by
  intro R
  have a := card_sdiff_add_card (U ∪ V) D
  have b := card_sdiff_add_card D (U ∪ V)
  rw [union_comm D (U ∪ V)] at b
  have c := card_union_add_card_inter U V
  have d : R.card ≤ ((U ∪ V) \ D).card + (U ∩ V).card := card_union_le _ _
  omega

private theorem lost {α : Type} [DecidableEq α] {D U V : Finset α} {x : α}
    (h : x ∈ U) (hx : x ∉ ((U ∪ V) \ D) ∪ (U ∩ V)) : x ∈ D \ V := by
  simp only [mem_union, mem_sdiff, mem_inter] at hx ⊢
  tauto

/-- Combine two separately repaired rectangles. Their loss sets may overlap.
The only uncovered clients are those which lost every server on both sides. -/
theorem contract (hm : n+5 = m) (D : Finset (ZMod m × ZMod m))
    (pieces :
    let hit {u v : ℕ} (p : ZMod u × ZMod v) (x : ZMod u) (y : ZMod v) : Prop :=
      p = (x,y) ∨ (p.1 = x ∧ (p.2 = y+1 ∨ p.2 = y-1)) ∨
        (p.2 = y ∧ (p.1 = x+1 ∨ p.1 = x-1))
    ∃ (a b : ZMod m) (A : Finset (ZMod n × ZMod m)) (B : Finset (ZMod m × ZMod n))
        (Q : Finset (ZMod n × ZMod n)),
      let f (i : ZMod n) := a + i.val
      let g (j : ZMod n) := b + j.val
      let F (p : ZMod n × ZMod m) := (f p.1, p.2)
      let G (p : ZMod m × ZMod n) := (p.1, g p.2)
      let U := A.image F
      let V := B.image G
      (∀ i j, ∃ p ∈ A, hit p i j) ∧ (∀ i j, ∃ p ∈ B, hit p i j) ∧
      (∀ i j, (∀ p ∈ A, hit p i (g j) → F p ∈ D \ V) →
        (∀ p ∈ B, hit p (f i) j → G p ∈ D \ U) →
        ∃ q ∈ Q, q = (i,j) ∨ Adj q (i,j)) ∧
      A.card + B.card + (D \ (U ∪ V)).card + Q.card + (2*n+7) ≤ 2*D.card) :
    ∃ E : Finset (ZMod n × ZMod n), (∀ v, ∃ d ∈ E, d = v ∨ Adj d v) ∧
      E.card + (2*n+7) ≤ D.card := by
  obtain ⟨a,b,A,B,Q,hA,hB,conf,budget⟩ := pieces
  let f (i : ZMod n) := a + i.val
  let g (j : ZMod n) := b + j.val
  let F (p : ZMod n × ZMod m) := (f p.1, p.2)
  let G (p : ZMod m × ZMod n) := (p.1, g p.2)
  let U := A.image F
  let V := B.image G
  let R := ((U ∪ V) \ D) ∪ (U ∩ V)
  obtain ⟨π,hπ,πp,πm⟩ := retract hm a
  obtain ⟨ρ,hρ,ρp,ρm⟩ := retract hm b
  let P (x : ZMod m × ZMod m) := (π x.1, ρ x.2)
  let E := R.image P ∪ Q
  refine ⟨E, ?_, ?_⟩
  · rintro ⟨i,j⟩
    by_cases served : ∃ d ∈ R.image P, d = (i,j) ∨ Adj d (i,j)
    · obtain ⟨d,hd,h⟩ := served
      exact ⟨d,mem_union_left _ hd,h⟩
    have hmiss (x : ZMod m × ZMod m) (xx : P x = (i,j) ∨ Adj (P x) (i,j)) : x ∉ R :=
      fun hx => served ⟨P x,mem_image_of_mem P hx,xx⟩
    suffices ∃ q ∈ Q, q = (i,j) ∨ Adj q (i,j) by
      obtain ⟨q,hq,h⟩ := this
      exact ⟨q,mem_union_right _ hq,h⟩
    apply conf i j
    · rintro ⟨x,y⟩ hxy h
      apply lost (D := D) (V := V) (U := U) (mem_image_of_mem F hxy)
      apply hmiss
      change (π (f x),ρ y) = (i,j) ∨ Adj (π (f x),ρ y) (i,j)
      have e : π (f x) = x := hπ x
      have c : ρ (g j) = j := hρ j
      have p : ρ (g j + 1) = j ∨ ρ (g j + 1) = j+1 := ρp j
      have t : ρ (g j - 1) = j ∨ ρ (g j - 1) = j-1 := ρm j
      rw [e]
      change (x,y) = (i,g j) ∨ (x=i ∧ (y=g j+1 ∨ y=g j-1)) ∨
        (y=g j ∧ (x=i+1 ∨ x=i-1)) at h
      simp only [Prod.mk.injEq, Adj] at h ⊢
      rcases h with ⟨hx,hy⟩|⟨hx,hy|hy⟩|⟨hy,hx⟩ <;> rw [hy] <;> tauto
    · rintro ⟨x,y⟩ hxy h
      apply lost (D := D) (V := U) (U := V) (mem_image_of_mem G hxy)
      rw [union_comm V U, inter_comm V U]
      apply hmiss
      change (π x,ρ (g y)) = (i,j) ∨ Adj (π x,ρ (g y)) (i,j)
      have e : ρ (g y) = y := hρ y
      have c : π (f i) = i := hπ i
      have p : π (f i + 1) = i ∨ π (f i + 1) = i+1 := πp i
      have t : π (f i - 1) = i ∨ π (f i - 1) = i-1 := πm i
      rw [e]
      change (x,y) = (f i,j) ∨ (x=f i ∧ (y=j+1 ∨ y=j-1)) ∨
        (y=j ∧ (x=f i+1 ∨ x=f i-1)) at h
      simp only [Prod.mk.injEq, Adj] at h ⊢
      rcases h with ⟨hx,hy⟩|⟨hx,hy⟩|⟨hy,hx|hx⟩ <;> rw [hx] <;> tauto
  · change A.card + B.card + (D \ (U ∪ V)).card + Q.card + (2*n+7) ≤ 2*D.card at budget
    have a0 : U.card ≤ A.card := card_image_le
    have b0 : V.card ≤ B.card := card_image_le
    have d0 : R.card + D.card ≤ U.card + V.card + (D \ (U ∪ V)).card :=
      cut_budget D U V
    have k : E.card ≤ (R.image P).card + Q.card := card_union_le _ _
    have h : (R.image P).card ≤ R.card := card_image_le
    omega

private theorem six (D : Finset (ZMod 6 × ZMod 6))
    (hd : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) : 8 ≤ D.card := by
  let plus (p : ZMod 6 × ZMod 6) : Finset (ZMod 6 × ZMod 6) :=
    {p, (p.1-1,p.2), (p.1+1,p.2), (p.1,p.2-1), (p.1,p.2+1)}
  have h : (univ : Finset (ZMod 6 × ZMod 6)) ⊆ D.biUnion plus := by
    rintro ⟨i,j⟩ _
    obtain ⟨⟨x,y⟩,he,s⟩ := hd (i,j)
    refine mem_biUnion.mpr ⟨(x,y),he,?_⟩
    simp only [Adj, Prod.mk.injEq] at s
    rcases s with ⟨rfl,rfl⟩|⟨rfl,h|h⟩|⟨rfl,h|h⟩
    · simp [plus]
    all_goals rw [h]; simp [plus]
  have he : ∀ p, (plus p).card ≤ 5 := by
    intro p
    unfold plus
    repeat' apply le_trans (card_insert_le _ _) (Nat.add_le_add_right _ 1)
    simp
  have u := (card_le_card h).trans card_biUnion_le
  have t := u.trans (sum_le_sum (fun p _ => he p))
  simp only [card_univ, Fintype.card_prod, ZMod.card, sum_const, smul_eq_mul] at t
  omega

theorem main : H1 → H2 → OMA.R_oeis_a094087_R1.H1 := by
  intro bound strips
  have lower (r : ℕ) (hr : 1 ≤ r) :
      ∀ D : Finset (ZMod (5*r+1) × ZMod (5*r+1)),
        (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) → (5*r+1)*r+3*r-1 ≤ D.card := by
    induction r, hr using Nat.le_induction with
    | base =>
      intro D hd
      exact six D hd
    | succ r hr ih =>
      intro D hd
      have low := bound (r+1) (by omega) D hd
      change 7*((5*(r+1)+1)*(r+1))+3*(5*(r+1)+1) ≤ 7*D.card at low
      by_cases small : r = 1
      · subst r
        omega
      by_contra bad
      have up : D.card+2 ≤ (5*(r+1)+1)*(r+1)+3*(r+1) := by omega
      have witness := strips (r+1) (by omega) D hd low up
      obtain ⟨E,he,count⟩ := contract (n := 5*r+1) (by omega) D witness
      have recb := ih E he
      have calc' : (5*(r+1)+1)*(r+1)+3*(r+1) =
          (5*r+1)*r+3*r+(2*(5*r+1)+7) := by ring
      omega
  intro r hr
  unfold a
  apply le_csInf
  · exact ⟨(univ : Finset (ZMod (5*r+1) × ZMod (5*r+1))).card, univ, rfl,
      fun v ↦ ⟨v, mem_univ _, Or.inl rfl⟩⟩
  · rintro k ⟨D, rfl, hd⟩
    rw [show 5*r^2+4*r = (5*r+1)*r+3*r by ring]
    exact lower r hr D hd

end OMA.R_oeis_a094087_R1_H1_R3
