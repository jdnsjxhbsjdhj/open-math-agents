import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Lone-Edge `H(n) = 19` Closure of `n ≤ 105` and `n ≥ 159`

Reduces the lone-edge branch `19 ≤ Erdos151.H n` (`...R1.H2.R1.H3.R1.H2.R1.H2.R1.H2`) to:
- `H1`: lone-edge `K_4`-free graphs at `Erdos151.H n = 19` on the 53 finite orders `106 ≤ n ≤ 158`
  (retaining all parent structural, Folkman, `τ_2`-deletion, KNS `27/7/6`, and Full-Link Peeling
  hypotheses, plus the derived lone-edge cover lower bound `n - 132 ≤ C.card`),
- `H2`: lone-edge `K_4`-free graphs at `20 ≤ Erdos151.H n`.

Both tails at `H(n) = 19` are closed unconditionally:
1. `n ≤ 105`: ruled out by a pure-kernel proof of `R(3, 19) ≥ 106` via a 105-vertex 18-regular
   triangle-free circulant graph on `ℤ/105ℤ` with cyclic-gap (`g ∈ {2, 3, 4, 5}`) and reflection
   symmetry reduction.
2. `n ≥ 159`: ruled out by generalizing the small-Ramsey parity step (`parity_odd`: giving
   `R(4, 5) - 1 ≤ 30`, `R(3, 6) - 1 ≤ 18`, ..., `R(4, 10) - 1 ≤ 199`) and scaling the pivot-load
   argument to `H(n) = 19` (`cap = 18`), eliminating ALL exceptional centers for every `n ≥ 159`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

section
namespace Erdos151Threshold19

private def Free {V : Type} (E : V → V → Prop) (l : List V) : Prop :=
  (∀ a ∈ l, ∀ b ∈ l, E a b → ∃ z, E a z ∧ E b z) ∧
  (∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, E a b → E a c → ¬ E b c)

private def Eligible {V : Type} (E : V → V → Prop) (l : List V) (x : V) : Prop :=
  (∀ a ∈ l, E x a → ∃ z, E x z ∧ E a z) ∧
  (∀ a ∈ l, ∀ b ∈ l, E x a → E x b → ¬ E a b)

private theorem freeCons {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) {l : List V} {x : V}
    (base : Free E l) (eligible : Eligible E l x) : Free E (x :: l) := by
  constructor
  · intro a ha b hb edge
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact False.elim (irr _ edge)
    · exact eligible.1 _ inB edge
    · obtain ⟨z,hb,ha'⟩ := eligible.1 _ inA (symm edge)
      exact ⟨z,ha',hb⟩
    · exact base.1 a inA b inB edge
  · intro a ha b hb c hc ab ac bc
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB <;>
      rcases List.mem_cons.mp hc with rfl | inC
    · exact irr _ ab
    · exact irr _ ab
    · exact irr _ ac
    · exact eligible.2 b inB c inC ab ac bc
    · exact irr _ bc
    · exact eligible.2 a inA c inC (symm ab) bc ac
    · exact eligible.2 a inA b inB (symm ac) (symm bc) ab
    · exact base.2 a inA b inB c inC ab ac bc

private theorem eligibleCons {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) {l : List V} {x y : V}
    (ok : Eligible E l x) (pair : E x y → ∃ z, E x z ∧ E y z)
    (tri : ∀ a ∈ l, E x y → E x a → ¬ E y a) : Eligible E (y :: l) x := by
  constructor
  · intro a ha; rcases List.mem_cons.mp ha with rfl | ha
    · exact pair
    · exact ok.1 a ha
  · intro a ha b hb xa xb ab
    rcases List.mem_cons.mp ha with rfl | inA <;> rcases List.mem_cons.mp hb with rfl | inB
    · exact irr _ ab
    · exact tri b inB xa xb ab
    · exact tri a inA xb xa (symm ab)
    · exact ok.2 a inA b inB xa xb ab

/-- A regular helper `w` and two pivot representatives would add three
vertices after deleting two. An exact representative `u` has no neighbors
among the retained labels. Only a bare representative edge can block this. -/
private theorem regularForcesBare {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (u v w : V)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length + 2)
    (distinct : (v :: u :: w :: r).Nodup) (base : Free E r)
    (uOK : Eligible E r u) (vOK : Eligible E r v) (wOK : Eligible E r w)
    (uw : ¬ E u w) (vw : ¬ E v w) (exactU : ∀ a ∈ r, ¬ E u a) :
    E v u ∧ ¬ ∃ z, E v z ∧ E u z := by
  classical
  apply Classical.byContradiction
  intro nonbare
  have witnessed : E v u → ∃ z, E v z ∧ E u z := by
    intro h; apply Classical.byContradiction; exact fun hn => nonbare ⟨h,hn⟩
  have addW := freeCons (E := E) symm irr base wOK
  have u1 := eligibleCons (E := E) symm irr uOK (fun e => False.elim (uw e))
      (fun _ _ e => False.elim (uw e))
  have v1 := eligibleCons (E := E) symm irr vOK (fun e => False.elim (vw e))
      (fun _ _ e => False.elim (vw e))
  have v2 := eligibleCons (E := E) symm irr v1 witnessed (by
    intro a ha _ _; rcases List.mem_cons.mp ha with rfl | ha
    · exact uw
    · exact exactU _ ha)
  have h := cap _ distinct (freeCons (E := E) symm irr (freeCons (E := E) symm irr addW u1) v2)
  simp at h

/-- Simultaneously adjoin pairwise nonadjacent outsiders, each of which is
eligible on the retained anchors. The helper can be one of the outsiders. -/
private theorem appendIndependent {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r w : List V)
    (base : Free E r) (ok : ∀ x ∈ w, Eligible E r x)
    (indep : ∀ x ∈ w, ∀ y ∈ w, ¬ E x y) : Free E (w ++ r) := by
  induction w with
  | nil => exact base
  | cons x w ih =>
    have tail := ih (fun a ha => ok a (by simp [ha]))
      (fun a ha b hb => indep a (by simp [ha]) b (by simp [hb]))
    have xOK := ok x (by simp)
    have ne : ∀ a ∈ w, ¬ E x a := fun a ha => indep x (by simp) a (by simp [ha])
    apply freeCons (E := E) symm irr tail
    constructor
    · intro a ha edge; rcases List.mem_append.mp ha with inW | inR
      · exact False.elim (ne a inW edge)
      · exact xOK.1 a inR edge
    · intro a ha b hb xa xb ab
      rcases List.mem_append.mp ha with inW | inR
      · exact ne a inW xa
      rcases List.mem_append.mp hb with inW | inR'
      · exact ne b inW xb
      · exact xOK.2 a inR b inR' xa xb ab

private theorem independentFree {V : Type} {E : V → V → Prop} {r : List V}
    (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b) : Free E r := by
  constructor
  · intro a ha b hb ab; exact False.elim (indep a ha b hb ab)
  · intro a ha b hb _ _ ab; exact False.elim (indep a ha b hb ab)

/-- An outsider to an independent set attaining the safe-set cap has a
bare neighbor there. Applied to a pure extra's neighborhood, this gives
the helper required for every core--extra pair. -/
private theorem independentForcesBare {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (x : V)
    (nd : r.Nodup) (out : x ∉ r) (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length) :
    ∃ a ∈ r, E x a ∧ ¬ ∃ z, E x z ∧ E a z := by
  classical
  apply Classical.byContradiction
  intro none
  have eligible : Eligible E r x := by
    constructor
    · intro a ha edge; apply Classical.byContradiction
      exact fun h => none ⟨a,ha,edge,h⟩
    · intro a ha b hb _ _; exact indep a ha b hb
  have h := cap (x :: r) (List.nodup_cons.mpr ⟨out,nd⟩)
    (freeCons (E := E) symm irr (independentFree indep) eligible)
  simp only [List.length_cons] at h; omega

/-- If two outsiders have only a common deleted anchor as their possible
bare neighbor, their bare spokes make them nonadjacent, and both enter.
In a pure neighborhood this forbids two missing helper pairs at one extra. -/
private theorem uniqueBareCollision {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r : List V) (v x y : V)
    (distinct : (x :: y :: r).Nodup) (indep : ∀ a ∈ r, ∀ b ∈ r, ¬ E a b)
    (noCommon : ∀ z, E v z → ¬ E x z) (vy : E v y)
    (xEdges : ∀ a ∈ r, E x a → ∃ z, E x z ∧ E a z)
    (yEdges : ∀ a ∈ r, E y a → ∃ z, E y z ∧ E a z)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ r.length + 1) : False := by
  have xy : ¬ E x y := noCommon y vy
  have xOK : Eligible E r x := ⟨xEdges,fun a ha b hb _ _ => indep a ha b hb⟩
  have yOK : Eligible E r y := ⟨yEdges,fun a ha b hb _ _ => indep a ha b hb⟩
  have newX := eligibleCons (E := E) symm irr xOK (fun e => False.elim (xy e))
    (fun _ _ e => False.elim (xy e))
  have f := freeCons (E := E) symm irr (freeCons (E := E) symm irr (independentFree indep) yOK) newX
  have h := cap _ distinct f
  simp only [List.length_cons] at h; omega

/-- A sole exact core representative `t` has no neighbor among retained
anchors. A blocking edge from it to the independent representatives and
helper must be bare. This is the exchange rule used in the marker certificate. -/
private theorem soleCoreBlocks {V : Type} {E : V → V → Prop}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a) (r w : List V) (t : V)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ (w ++ r).length)
    (distinct : (t :: (w ++ r)).Nodup) (base : Free E r)
    (ok : ∀ x ∈ w, Eligible E r x) (indep : ∀ x ∈ w, ∀ y ∈ w, ¬ E x y)
    (miss : ∀ a ∈ r, ¬ E t a) : ∃ x ∈ w, E t x ∧ ¬ ∃ z, E t z ∧ E x z := by
  classical
  apply Classical.byContradiction
  intro none
  have tOK : Eligible E (w ++ r) t := by
    constructor
    · intro a ha ta; rcases List.mem_append.mp ha with inW | inR
      · apply Classical.byContradiction
        exact fun h => none ⟨a,inW,ta,h⟩
      · exact False.elim (miss a inR ta)
    · intro a ha b hb ta tb ab
      rcases List.mem_append.mp ha with aw | ar <;> rcases List.mem_append.mp hb with bw | br
      · exact indep a aw b bw ab
      · exact miss b br tb
      · exact miss a ar ta
      · exact miss b br tb
  have result := freeCons (E := E) symm irr (appendIndependent (E := E) symm irr r w base ok indep) tOK
  have bad := cap _ distinct result
  simp only [List.length_cons] at bad
  omega



private structure Center where
  coreDegree : Nat
  ambientDegree : Nat
  linkEdges : Nat

private def allowance19 (d : Nat) : Nat :=
  if d = 9 then 379 else if d = 10 then 328 else if d = 11 then 283
  else if d = 12 then 242 else if d = 13 then 205 else if d = 14 then 170
  else if d = 15 then 137 else if d = 16 then 104 else if d = 17 then 70 else 36

/-- At threshold 19 and order `n ≥ 159`, parity-sharpened Ramsey bounds eliminate ALL exceptional
centers (the tightest case `n = 159, c = 9, d = 9` gives `2 * e ≤ 26 < 27 = 3 * 9`). -/
private theorem centerBound19 {n : Nat} (p : Center) (order : 159 ≤ n)
    (coreMin : 8 ≤ p.coreDegree) (sub : p.coreDegree ≤ p.ambientDegree)
    (maxDeg : p.ambientDegree ≤ 18) (eight : p.coreDegree = 8 → p.linkEdges ≤ 12)
    (pivot : 9 ≤ p.ambientDegree → 2*p.linkEdges + 7*p.coreDegree + 4*(n-1-p.ambientDegree)
      ≤ 34*p.ambientDegree + allowance19 p.ambientDegree) :
    2*p.linkEdges ≤ 3*p.coreDegree ∧ (2*p.linkEdges = 3*p.coreDegree → p.coreDegree = 8) := by
  rcases p with ⟨c,d,e⟩
  dsimp only at *
  by_cases hc : c = 8
  · have := eight hc; omega
  · have hd : d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨ d = 17 ∨ d = 18 := by omega
    have budget := pivot (by omega)
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [allowance19] at budget <;> omega

private theorem centerContradiction (centers : List Center)
    (rank : (centers.map (fun p => 3*p.coreDegree)).sum ≤ (centers.map (fun p => 2*p.linkEdges)).sum)
    (someOther : ∃ p ∈ centers, p.coreDegree ≠ 8)
    (localBound : ∀ p ∈ centers, 2*p.linkEdges ≤ 3*p.coreDegree ∧
      (2*p.linkEdges = 3*p.coreDegree → p.coreDegree = 8)) : False := by
  have sumBound : ∀ l : List Center, (∀ p ∈ l, 2*p.linkEdges ≤ 3*p.coreDegree) →
      (l.map (fun p => 2*p.linkEdges)).sum ≤ (l.map (fun p => 3*p.coreDegree)).sum := by
    intro l h
    induction l with
    | nil => simp
    | cons x xs ih =>
      have head := h x (by simp)
      have tail := ih (fun p hp => h p (by simp [hp]))
      simp only [List.map_cons, List.sum_cons]; omega
  induction centers with
  | nil => simp at someOther
  | cons x xs ih =>
    obtain ⟨p,hp,hne⟩ := someOther
    have head := localBound x (by simp)
    have tail := fun p (hp : p ∈ xs) => localBound p (by simp [hp])
    simp only [List.map_cons, List.sum_cons] at rank
    rcases List.mem_cons.mp hp with rfl | hp
    · have hsum := sumBound xs (fun v hv => (tail v hv).1)
      have strict : 2*p.linkEdges < 3*p.coreDegree := by
        have := head.2; omega
      omega
    · apply ih (by omega) ⟨p,hp,hne⟩ tail



end Erdos151Threshold19
end

section
namespace Erdos151GraphRows

private def Bare {V : Type} (E : V → V → Prop) (w x : V) : Prop :=
  E w x ∧ ¬ ∃ z, E w z ∧ E x z

end Erdos151GraphRows
end

section
namespace Erdos151PivotLoss
noncomputable section
open Erdos151Threshold19
open Erdos151GraphRows (Bare)

variable {V : Type} {E : V → V → Prop}

private def total (xs : List V) (f : V → Nat) : Nat := (xs.map f).sum

@[simp] private theorem total_nil (f : V → Nat) : total [] f = 0 := rfl
@[simp] private theorem total_cons (x : V) (xs : List V) (f : V → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

private theorem total_le {xs : List V} {f g : V → Nat} (h : ∀ x ∈ xs, f x ≤ g x) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem total_add (xs : List V) (f g : V → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons,ih]; omega

private theorem total_const (xs : List V) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]

private theorem total_swap {W : Type} (xs : List V) (ys : List W) (f : V → W → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih => simp only [total_cons,ih,total_add]

private noncomputable def select (xs : List V) (p : V → Prop) : List V := by
  classical exact xs.filter (fun x => decide (p x))

@[simp] private theorem mem_select {xs : List V} {p : V → Prop} {x : V} :
    x ∈ select xs p ↔ x ∈ xs ∧ p x := by classical simp [select]

private theorem total_select (xs : List V) (p : V → Prop) (f : V → Nat)
    (zero : ∀ x ∈ xs, ¬ p x → f x = 0) : total xs f = total (select xs p) f := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    have ht := ih (fun a ha => zero a (by simp [ha]))
    by_cases h : p x
    · simpa [select,h] using congrArg (f x + ·) ht
    · simpa [select,h,zero x (by simp) h] using ht

private def nbrs (E : V → V → Prop) (S : List V) (x : V) := select S (E x)

private def cost (E : V → V → Prop) (S : List V) (x : V) : Nat :=
  let ns := nbrs E S x
  ns.length + (select ns (Bare E x)).length

private def Clear (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  (∀ a ∈ ns, a ≠ s → ¬ Bare E x a) ∧
  (∀ a ∈ ns, a ≠ s → ∀ b ∈ ns, b ≠ s → ¬ E a b)

private def Exact (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  Bare E x s ∧ ∀ a ∈ ns, a = s

private def Strong (E : V → V → Prop) (ns : List V) (x s : V) : Prop :=
  Bare E x s ∨ ∀ a ∈ ns, a ≠ s → E s a

private noncomputable def weight (E : V → V → Prop) (ns : List V) (x s : V) : Nat := by
  classical
  exact if s ∈ ns ∧ Clear E ns x s then
    if Exact E ns x s then 4 else if Strong E ns x s then 2 else 1 else 0

private def charge (E : V → V → Prop) (S : List V) (x s : V) :=
  weight E (nbrs E S x) x s

private theorem positive_iff (ns : List V) (x s : V) :
    0 < weight E ns x s ↔ s ∈ ns ∧ Clear E ns x s := by
  classical
  unfold weight
  split <;> rename_i h
  · simp only [h]; split <;> first | decide | split <;> decide
  · simp [h]

private theorem eligible_of_clear {S : List V} {x s : V} (cl : Clear E (nbrs E S x) x s) :
    Eligible E (select S (· ≠ s)) x := by
  classical
  constructor
  · intro a ha edge
    obtain ⟨inside,ne⟩ := mem_select.mp ha
    exact Classical.byContradiction (fun no =>
      cl.1 a (mem_select.mpr ⟨inside,edge⟩) ne ⟨edge,no⟩)
  · intro a ha b hb ea eb
    obtain ⟨ma,na⟩ := mem_select.mp ha
    obtain ⟨mb,nb⟩ := mem_select.mp hb
    exact cl.2 a (mem_select.mpr ⟨ma,ea⟩) na b (mem_select.mpr ⟨mb,eb⟩) nb

private theorem obstruction_of_ineligible {S : List V} {x : V} (bad : ¬ Eligible E S x) :
    (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b) := by
  classical
  apply Classical.byContradiction
  intro none
  apply bad
  constructor
  · intro a ha edge
    exact Classical.byContradiction (fun no =>
      none (.inl ⟨a, mem_select.mpr ⟨ha,edge⟩, edge,no⟩))
  · intro a ha b hb ea eb ab
    exact none (.inr ⟨a,mem_select.mpr ⟨ha,ea⟩,b,mem_select.mpr ⟨hb,eb⟩,ab⟩)

/-- The safe-set cap forces an actual obstruction in every exterior row. -/
private theorem row_obstruction (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup) (out : x ∉ S)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ S.length) :
    (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b) := by
  apply obstruction_of_ineligible
  intro ok
  have h := cap _ (List.nodup_cons.mpr ⟨out,nd⟩) (freeCons (E := E) symm irr safe ok)
  simp at h

private theorem small_row (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (ns : List V) (x : V) (nd : ns.Nodup)
    (tri : ∀ a ∈ ns, ∀ b ∈ ns, ∀ c ∈ ns, E a b → E a c → ¬ E b c)
    (bad : (∃ a ∈ ns, Bare E x a) ∨ (∃ a ∈ ns, ∃ b ∈ ns, E a b)) :
    2 * (4 - (ns.length + (select ns (Bare E x)).length)) ≤ total ns (weight E ns x) := by
  classical
  by_cases high : 4 ≤ ns.length + (select ns (Bare E x)).length
  · have : 4 - (ns.length + (select ns (Bare E x)).length) = 0 := by omega
    simp [this]
  obtain _ | ⟨a,tail⟩ := ns
  · simp at bad
  obtain _ | ⟨b,tail⟩ := tail
  · have bare : Bare E x a := by simpa [irr] using bad
    simp [select,weight,Clear,Exact,bare]
  obtain _ | ⟨c,tail⟩ := tail
  · have ne : a ≠ b := by simpa using nd
    have rev : E b a ↔ E a b := ⟨symm,symm⟩
    by_cases ba : Bare E x a <;> by_cases bb : Bare E x b <;> by_cases ab : E a b <;>
      simp_all [select,weight,Clear,Exact,Strong,Ne.symm ne]
  obtain _ | ⟨d,tail⟩ := tail
  · have nab : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have nac : a ≠ c := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have nbc : b ≠ c := fun h => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [h])
    have rab : E b a ↔ E a b := ⟨symm,symm⟩
    have rac : E c a ↔ E a c := ⟨symm,symm⟩
    have rbc : E c b ↔ E b c := ⟨symm,symm⟩
    have noTri := tri a (by simp) b (by simp) c (by simp)
    have none : ¬ Bare E x a ∧ ¬ Bare E x b ∧ ¬ Bare E x c := by
      by_cases ha : Bare E x a <;> by_cases hb : Bare E x b <;> by_cases hc : Bare E x c <;>
        simp_all [select]
    obtain ⟨ba,bb,bc⟩ := none
    by_cases ab : E a b <;> by_cases ac : E a c <;> by_cases ed : E b c <;>
      simp_all [select,weight,Clear,Strong,Exact,Ne.symm nab,Ne.symm nac,Ne.symm nbc]
  · simp at high; omega

/-- Each outsider pays its entire positive deficit from actual possible
one-pivot exchanges. A two- or three-neighbor row is handled explicitly. -/
private theorem deficit_of_obstruction (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup)
    (bad : (∃ a ∈ nbrs E S x, Bare E x a) ∨ (∃ a ∈ nbrs E S x, ∃ b ∈ nbrs E S x, E a b)) :
    2 * (4 - cost E S x) ≤ total S (charge E S x) := by
  classical
  have hn : (nbrs E S x).Nodup := nd.sublist List.filter_sublist
  have ht := small_row (E := E) symm irr (nbrs E S x) x hn
    (fun a ha b hb c hc => safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1)
    bad
  rw [total_select S (E x) _ (by
    intro a _ na
    have : a ∉ nbrs E S x := fun h => na (mem_select.mp h).2
    simp [charge,weight,this])]
  exact ht

private theorem row_deficit (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    {S : List V} {x : V} (safe : Free E S) (nd : S.Nodup) (out : x ∉ S)
    (cap : ∀ l, l.Nodup → Free E l → l.length ≤ S.length) :
    2 * (4 - cost E S x) ≤ total S (charge E S x) :=
  deficit_of_obstruction (E := E) symm irr safe nd (row_obstruction (E := E) symm irr safe nd out cap)

private structure Neighborhood (E : V → V → Prop) (S X : List V) (capacity : Nat := S.length) : Prop where
  symm : ∀ {a b}, E a b → E b a
  irr : ∀ a, ¬ E a a
  four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b
  distinct : S.Nodup
  distinctOutside : X.Nodup
  exterior : ∀ x ∈ X, x ∉ S
  safe : Free E S
  cap : ∀ l, l.Nodup → Free E l → l.length ≤ capacity

private theorem free_of_common_center {v : V} {S : List V}
    (symm : ∀ {a b}, E a b → E b a)
    (four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (spokes : ∀ a ∈ S, E a v) : Free E S := by
  exact ⟨fun a ha b hb _ => ⟨v,spokes a ha,spokes b hb⟩,
    fun a ha b hb c hc => four (symm (spokes a ha)) (symm (spokes b hb)) (symm (spokes c hc))⟩

/-- Every open neighborhood is safe, so its size is bounded by the safe-set cap. -/
private theorem Neighborhood.degree_le_cap {S X world : List V} {k : Nat}
    (G : Neighborhood E S X k) (distinct : world.Nodup) (s : V) :
    (nbrs E world s).length ≤ k :=
  G.cap _ (distinct.sublist List.filter_sublist) (free_of_common_center (E := E) G.symm G.four
    (fun _ hx => G.symm (mem_select.mp hx).2))


/-- Any safe list of size at least fifteen supplies its first fifteen
vertices. The neighborhood used as a starting set may be smaller. -/
private theorem neighborhood_under_no_nineteen {v : V} {S X : List V}
    (symm : ∀ {a b}, E a b → E b a) (irr : ∀ a, ¬ E a a)
    (four : ∀ {s x y b}, E s x → E s y → E s b → E x y → E x b → ¬ E y b)
    (world : (v :: (S ++ X)).Nodup) (spokes : ∀ a ∈ S, E a v)
    (no : ¬ ∃ L : List V, L.Nodup ∧ L.length = 19 ∧ Free E L) : Neighborhood E S X 18 := by
  have partition := List.nodup_append.mp (List.nodup_cons.mp world).2
  have safe := free_of_common_center (E := E) symm four spokes
  refine ⟨symm,irr,four,partition.1,partition.2.1,
    fun x hx hs => partition.2.2 x hs x hx rfl,safe,?_⟩
  intro L nd free
  apply Nat.le_of_not_gt; intro large
  let T := L.take 19
  have sub {x : V} (h : x ∈ T) : x ∈ L := List.mem_of_mem_take h
  have len : T.length = 19 := by simp [T,List.length_take,Nat.min_eq_left (show 19 ≤ L.length by omega)]
  exact no ⟨T,nd.sublist (List.take_sublist ..),len,
    fun a ha b hb => free.1 a (sub ha) b (sub hb),
    fun a ha b hb c hc => free.2 a (sub ha) b (sub hb) c (sub hc)⟩


private def Full (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, Exact E (nbrs E S x) x s

private def Active (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, 0 < charge E S x s

private def Pure (E : V → V → Prop) (s : V) := ∀ x, E x s → Bare E x s

private theorem select_omit_length {S : List V} (nd : S.Nodup) {s : V} (hs : s ∈ S) :
    (select S (· ≠ s)).length + 1 = S.length := by
  classical
  have same : select S (· ≠ s) = S.erase s := by
    rw [nd.erase_eq_filter]; unfold select
    apply List.filter_congr; intro x _; by_cases h : x = s <;> simp [h]
  have nonempty := List.length_pos_of_mem hs
  rw [same,List.length_erase_of_mem hs]; omega

/-- Two distinct outsiders that both fit after dropping one pivot must
be adjacent. Neither can have a bare spoke or have all remaining
neighbors adjacent to the pivot. In each such case both would fit. -/
private theorem participant_pair {S X : List V} (G : Neighborhood E S X) {s x y : V}
    (hs : s ∈ S) (hx : x ∈ X) (hy : y ∈ X) (ne : x ≠ y)
    (px : 0 < charge E S x s) (py : 0 < charge E S y s) :
    E x y ∧ ¬ Strong E (nbrs E S x) x s := by
  classical
  obtain ⟨xs,cx⟩ := (positive_iff (E := E) _ _ _).mp px
  obtain ⟨ys,cy⟩ := (positive_iff (E := E) _ _ _).mp py
  have ex := (mem_select.mp xs).2
  have ey := (mem_select.mp ys).2
  let kept := select S (· ≠ s)
  have has {a : V} (h : a ∈ kept) : a ∈ S ∧ a ≠ s := mem_select.mp h
  have safe : Free E kept := ⟨fun a ha b hb => G.safe.1 a (has ha).1 b (has hb).1,
    fun a ha b hb c hc => G.safe.2 a (has ha).1 b (has hb).1 c (has hc).1⟩
  have nd : kept.Nodup := G.distinct.sublist List.filter_sublist
  have fresh {w : V} (hw : w ∈ X) : w ∉ kept := fun h => G.exterior w hw (has h).1
  have nd2 : (x :: y :: kept).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,fresh hx],List.nodup_cons.mpr ⟨fresh hy,nd⟩⟩
  have impossible (noTri : ∀ a ∈ kept, E x y → E x a → ¬ E y a) : False := by
    have yok := freeCons (E := E) G.symm G.irr safe (eligible_of_clear cy)
    have xok := eligibleCons (E := E) G.symm G.irr (eligible_of_clear cx)
      (fun _ => ⟨s,ex,ey⟩) noTri
    have bound := G.cap _ nd2 (freeCons (E := E) G.symm G.irr yok xok)
    have len := select_omit_length G.distinct hs
    change kept.length + 1 = S.length at len
    simp only [List.length_cons] at bound; omega
  constructor
  · exact Classical.byContradiction (fun no => impossible (fun _ _ e => False.elim (no e)))
  · intro strong
    apply impossible
    intro a ha xy xa ya
    rcases strong with bare | joined
    · exact bare.2 ⟨y,xy,G.symm ey⟩
    · have sa := joined a (mem_select.mpr ⟨(has ha).1,xa⟩) (has ha).2
      exact G.four (G.symm ex) (G.symm ey) sa xy xa ya

private theorem weight_le (ns : List V) (x s : V) :
    weight E ns x s ≤ 4 ∧ (¬ Exact E ns x s → weight E ns x s ≤ 2) ∧
    (¬ Strong E ns x s → weight E ns x s ≤ 1) := by
  classical
  have h : Exact E ns x s → Strong E ns x s := fun ex => .inl ex.1
  unfold weight
  split <;> (first | split <;> (first | split | skip) | skip) <;> simp_all

/-- Every pivot has load at most two units. A pivot with no singleton
bare representative loses at least one unit; an inactive pivot loses two. -/
private theorem pivot_caps {S X : List V} (G : Neighborhood E S X) {s : V} (hs : s ∈ S) :
    let load := total X (fun x => charge E S x s)
    load ≤ 4 ∧ (¬ Full E S X s → load ≤ 2) ∧ (¬ Active E S X s → load = 0) := by
  classical
  let part := select X (fun x => 0 < charge E S x s)
  have elem {x : V} (h : x ∈ part) : x ∈ X ∧ 0 < charge E S x s := mem_select.mp h
  have distinct : part.Nodup := G.distinctOutside.sublist List.filter_sublist
  have adjacent {x y : V} (hx : x ∈ part) (hy : y ∈ part) (ne : x ≠ y) :=
    participant_pair G hs (elem hx).1 (elem hy).1 ne (elem hx).2 (elem hy).2
  have spoke {x : V} (hx : x ∈ part) : E s x := G.symm
    (mem_select.mp ((positive_iff (E := E) _ _ _).mp (elem hx).2).1).2
  have eq := total_select X (fun x => 0 < charge E S x s) (fun x => charge E S x s)
    (fun _ _ hn => by omega)
  change _ = total part _ at eq
  dsimp only; rw [eq]
  cases h : part with
  | nil => simp
  | cons x tail =>
    have hx : x ∈ part := by simp [h]
    have active : Active E S X s := ⟨x,(elem hx).1,(elem hx).2⟩
    cases ht : tail with
    | nil =>
      have lim := weight_le (E := E) (nbrs E S x) x s
      simpa [active,charge] using And.intro lim.1
        (fun (no : ¬ Full E S X s) => lim.2.1 (fun ex => no ⟨x,(elem hx).1,ex⟩))
    | cons y rest =>
      have hy : y ∈ part := by simp [h,ht]
      have nd : (x :: y :: rest).Nodup := by simpa [h,ht] using distinct
      have xy : x ≠ y := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
      cases hr : rest with
      | nil =>
        have wx := (weight_le (E := E) (nbrs E S x) x s).2.2 (adjacent hx hy xy).2
        have wy := (weight_le (E := E) (nbrs E S y) y s).2.2 (adjacent hy hx xy.symm).2
        simp [charge,active]; omega
      | cons z more =>
        have hz : z ∈ part := by simp [h,ht,hr]
        have xz : x ≠ z := fun e => (List.nodup_cons.mp nd).1 (by simp [hr,e])
        have yz : y ≠ z := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [hr,e])
        exact False.elim (G.four (spoke hx) (spoke hy) (spoke hz)
          (adjacent hx hy xy).1 (adjacent hx hz xz).1 (adjacent hy hz yz).1)

/-- An active pure pivot has a unique participant, with a bare spoke and
an eligible exchange. An exact representative has no other anchor neighbor. -/
private theorem pure_representative {S X : List V} (G : Neighborhood E S X) {s : V}
    (hs : s ∈ S) (pure : Pure E s) (active : Active E S X s) :
    ∃ x ∈ X, Bare E x s ∧ Eligible E (select S (· ≠ s)) x ∧
      ∀ y ∈ X, 0 < charge E S y s → y = x := by
  classical
  obtain ⟨x,hx,px⟩ := active
  obtain ⟨xs,clear⟩ := (positive_iff (E := E) _ _ _).mp px
  have bare := pure x (mem_select.mp xs).2
  refine ⟨x,hx,bare,eligible_of_clear clear,?_⟩
  intro y hy py
  exact Classical.byContradiction (fun ne =>
    (participant_pair G hs hx hy (Ne.symm ne) px py).2 (.inl bare))

private def flag (p : Prop) : Nat := by classical exact if p then 1 else 0

@[simp] private theorem total_append (xs ys : List V) (f : V → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by simp [total,List.sum_append]

private theorem total_scale (xs : List V) (k : Nat) (f : V → Nat) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem total_flag (xs : List V) (p : V → Prop) :
    total xs (fun x => flag (p x)) = (select xs p).length := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih => by_cases h : p x <;> simp [select,flag,h,Nat.add_comm] at ih ⊢ <;> exact ih

private theorem select_mono {xs : List V} {p q : V → Prop} (incl : ∀ x, p x → q x) :
    (select xs p).length ≤ (select xs q).length := by
  rw [← total_flag,← total_flag]
  apply total_le
  intro x _; classical
  by_cases h : p x
  · simp [flag,h,incl x h]
  · simp [flag,h]

private theorem cost_counts (S : List V) (x : V) :
    cost E S x = total S (fun s => flag (E x s)) + total S (fun s => flag (Bare E x s)) := by
  classical
  rw [total_flag,total_flag]
  change (select S (E x)).length + (select (select S (E x)) (Bare E x)).length =
    (select S (E x)).length + (select S (Bare E x)).length
  apply congrArg ((select S (E x)).length + ·)
  unfold select; rw [List.filter_filter]; apply congrArg List.length; apply List.filter_congr
  intro s _; by_cases h : Bare E x s <;> first | simp [h,h.1] | simp [h]

private theorem transpose_counts {R : V → V → Prop} (symm : ∀ {x y}, R x y → R y x)
    (S X : List V) :
    total X (fun x => total S (fun s => flag (R x s))) =
      total S (fun s => (select X (R s)).length) := by
  rw [total_swap]
  apply Nat.le_antisymm
  all_goals
    apply total_le; intro s _
    rw [← total_flag]
    apply total_le; intro x _
    have h : R x s ↔ R s x := ⟨symm,symm⟩
    rw [h]

private theorem total_cost_by_anchor (symm : ∀ {x y}, E x y → E y x) (S X : List V) :
    total X (cost E S) = total S (fun s => (nbrs E X s).length) +
      total S (fun s => (select X (Bare E s)).length) := by
  have per : cost E S = fun x => total S (fun s => flag (E x s)) + total S (fun s => flag (Bare E x s)) :=
    funext (cost_counts S)
  rw [per,total_add,transpose_counts (R := E) symm,
    transpose_counts (R := Bare E) (fun h => ⟨symm h.1, fun ⟨z,ey,ex⟩ => h.2 ⟨z,ex,ey⟩⟩)]
  rfl



private theorem exterior_degree18 {v s : V} (S X : List V) (spoke : E s v)
    (degree : (nbrs E (v :: (S ++ X)) s).length ≤ 18) :
    (nbrs E X s).length + (nbrs E S s).length ≤ 17 := by
  classical
  simp [nbrs,select,spoke] at degree
  dsimp [nbrs,select]; omega

/-- Number of incident edges that belong to at least one triangle. -/
private def nonbareDegree (E : V → V → Prop) (world : List V) (s : V) : Nat :=
  (select world (fun y => E s y ∧ ¬ Bare E s y)).length

private theorem bare_exterior_add_nonbare {v s : V} (S X : List V) :
    (select X (Bare E s)).length + nonbareDegree E (v :: (S ++ X)) s ≤
      (nbrs E (v :: (S ++ X)) s).length := by
  classical
  let world := v :: (S ++ X)
  have splitEdge : total world (fun y => flag (Bare E s y) + flag (E s y ∧ ¬ Bare E s y)) ≤
      total world (fun y => flag (E s y)) := by
    apply total_le; intro y _
    by_cases b : Bare E s y
    · simp [flag,b,b.1]
    · simp [flag,b]
  rw [total_add,total_flag,total_flag,total_flag] at splitEdge
  have small : (select X (Bare E s)).length ≤ (select world (Bare E s)).length := by
    dsimp [world,select]; by_cases h : Bare E s v <;> simp [h]; omega
  change (select X (Bare E s)).length + (select world _).length ≤ (select world (E s)).length
  omega



private theorem core_bare18 {v s : V} (S X : List V)
    (degree : (nbrs E (v :: (S ++ X)) s).length ≤ 18)
    (nonbare : 8 ≤ (select (v :: (S ++ X)) (fun y => E s y ∧ ¬ Bare E s y)).length) :
    (select X (Bare E s)).length ≤ 10 := by
  have bound := bare_exterior_add_nonbare (E := E) (v := v) (s := s) S X
  change 8 ≤ nonbareDegree E (v :: (S ++ X)) s at nonbare
  omega


end
end Erdos151PivotLoss
end

section
namespace Erdos151MarkerExchange
open Erdos151Threshold19
open Erdos151GraphRows (Bare)
open Erdos151PivotLoss
noncomputable section
variable {V : Type} {E : V → V → Prop}

private def rep (E : V → V → Prop) (S X : List V) (s : V) : V := by
  classical
  exact if f : Full E S X s then Classical.choose f else
    if a : Active E S X s then Classical.choose a else s

private theorem exact_rep {S X : List V} {s : V} (f : Full E S X s) :
    rep E S X s ∈ X ∧ Exact E (nbrs E S (rep E S X s)) (rep E S X s) s := by
  classical
  simpa [rep,f] using Classical.choose_spec f

private theorem exact_clear {S : List V} {s x : V} (hs : s ∈ S)
    (ex : Exact E (nbrs E S x) x s) : 0 < charge E S x s := by
  apply (positive_iff _ _ _).mpr
  exact ⟨mem_select.mpr ⟨hs,ex.1.1⟩, fun a ha ne => False.elim (ne (ex.2 _ ha)),
    fun a ha ne => False.elim (ne (ex.2 _ ha))⟩

private theorem full_active {S X : List V} {s : V} (hs : s ∈ S) (full : Full E S X s) :
    Active E S X s := by
  obtain ⟨x,hx,ex⟩ := full
  exact ⟨x,hx,exact_clear hs ex⟩

private theorem active_rep {S X : List V} {s : V} (hs : s ∈ S) (a : Active E S X s) :
    rep E S X s ∈ X ∧ 0 < charge E S (rep E S X s) s := by
  classical
  by_cases h : Full E S X s
  · obtain ⟨out,ex⟩ := exact_rep h
    exact ⟨out,exact_clear hs ex⟩
  · simpa [rep,h,a] using Classical.choose_spec a

private def Reaches (E : V → V → Prop) (S X : List V) (marker s : V) : Prop :=
  Full E S X s ∧ Bare E marker (rep E S X s)


private theorem total_split (xs : List V) (p : V → Prop) (f : V → Nat) :
    total (select xs p) f + total (select xs (fun x => ¬ p x)) f = total xs f := by
  classical
  induction xs with
  | nil => simp [select]
  | cons x xs ih => by_cases h : p x <;> simp [select,h] at * <;> omega

private theorem length_split (xs : List V) (p : V → Prop) :
    (select xs p).length + (select xs (fun x => ¬ p x)).length = xs.length := by
  simpa [total_const] using total_split xs p (fun _ => 1)

private theorem one_card {xs : List V} (nd : xs.Nodup) (y : V) :
    (select xs (fun x => x = y)).length ≤ 1 := by
  classical
  have same : select xs (fun x => x = y) = xs.filter (· == y) := by
    unfold select; apply List.filter_congr; intro x _; by_cases h : x = y <;> simp [h]
  rw [same,← List.count_eq_length_filter]
  exact (List.nodup_iff_count.mp nd) y

private theorem total_mem {xs : List V} {x : V} (mem : x ∈ xs) (f : V → Nat) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · simp
    · have := ih h; simp only [total_cons]; omega

private theorem flag_mem {xs : List V} {x : V} {p : V → Prop} (hx : x ∈ xs) (yes : p x) :
    1 ≤ total xs (fun y => flag (p y)) := by
  simpa [flag,yes] using total_mem hx (fun y => flag (p y))

private theorem of_short {xs : List V} (len : xs.length ≤ 1) {a b : V} (ha : a ∈ xs) (hb : b ∈ xs) :
    a = b := by
  cases xs with
  | nil => simp at ha
  | cons c tail =>
    cases tail with
    | nil => simp_all
    | cons d more => simp at len

private theorem bare_symm (symm : ∀ {a b}, E a b → E b a) {a b : V}
    (h : Bare E a b) : Bare E b a := ⟨symm h.1,fun ⟨z,bz,az⟩ => h.2 ⟨z,az,bz⟩⟩


private theorem low_cost_eligible {S : List V} {w : V} (irr : ∀ a, ¬ E a a)
    (low : cost E S w ≤ 1) : Eligible E S w := by
  classical
  let ns := nbrs E S w
  change ns.length + (select ns (Bare E w)).length ≤ 1 at low
  constructor
  · intro a ha wa
    apply Classical.byContradiction
    intro no
    have h₁ : a ∈ ns := mem_select.mpr ⟨ha,wa⟩
    have h₂ : a ∈ select ns (Bare E w) := mem_select.mpr ⟨h₁,wa,no⟩
    have := List.length_pos_of_mem h₁; have := List.length_pos_of_mem h₂; omega
  · intro a ha b hb wa wb
    have eq := of_short (xs := ns) (by omega) (mem_select.mpr ⟨ha,wa⟩) (mem_select.mpr ⟨hb,wb⟩)
    rw [eq]; exact irr b

private theorem regular_after_drops {S D : List V} {w : V} (irr : ∀ a, ¬ E a a)
    (dS : S.Nodup) (dD : D.Nodup) (sub : ∀ a ∈ D, a ∈ S) (bare : ∀ a ∈ D, Bare E w a)
    (small : cost E S w ≤ 2 * D.length + 1) :
    let R := select S (fun a => a ∉ D)
    R.length + D.length = S.length ∧ Eligible E R w := by
  classical
  let K := select S (fun a => a ∈ D)
  let R := select S (fun a => a ∉ D)
  have ndK : K.Nodup := dS.sublist List.filter_sublist
  have perm : K.Perm D := (List.perm_ext_iff_of_nodup ndK dD).mpr (fun a => by
    constructor
    · exact fun h => (mem_select.mp h).2
    · exact fun h => mem_select.mpr ⟨sub a h,h⟩)
  have lens := length_split S (fun a => a ∈ D)
  change K.length + R.length = S.length at lens
  have klen := perm.length_eq
  refine ⟨by change R.length + D.length = S.length; omega,low_cost_eligible irr ?_⟩
  let edge := fun a => flag (E w a)
  let heavy := fun a => flag (Bare E w a)
  have same (f : V → Nat) (h : ∀ a ∈ K, 1 ≤ f a) : D.length ≤ total K f := by
    have t := total_le h; simpa [total_const,klen] using t
  have edges := same edge (fun a ha => by simp [edge,flag,(bare a (mem_select.mp ha).2).1])
  have bares := same heavy (fun a ha => by simp [heavy,flag,bare a (mem_select.mp ha).2])
  have e := total_split S (fun a => a ∈ D) edge
  have b := total_split S (fun a => a ∈ D) heavy
  change total K edge + total R edge = total S edge at e
  change total K heavy + total R heavy = total S heavy at b
  rw [cost_counts] at small ⊢
  change total S edge + total S heavy ≤ _ at small
  change total R edge + total R heavy ≤ 1
  omega

private theorem eligible_subset {S R : List V} {x : V} (ok : Eligible E S x)
    (sub : ∀ b ∈ R, b ∈ S) : Eligible E R x :=
  ⟨fun a ha => ok.1 a (sub a ha),fun a ha b hb => ok.2 a (sub a ha) b (sub b hb)⟩

private theorem free_subset {S R : List V} (safe : Free E S) (sub : ∀ b ∈ R, b ∈ S) :
    Free E R := ⟨fun a ha b hb => safe.1 a (sub a ha) b (sub b hb),
      fun a ha b hb c hc => safe.2 a (sub a ha) b (sub b hb) c (sub c hc)⟩

/-- For a missing marker--core edge, *every* exterior vertex bare to
both anchors must be heavy. The predicate uses the actual graph edges. -/
private theorem miss_requires_heavy {S X : List V} (G : Neighborhood E S X) {p a w : V}
    (hp : p ∈ S) (ha : a ∈ S) (ne : p ≠ a) (pure : Pure E p)
    (act : Active E S X p) (full : Full E S X a) (hw : w ∈ X)
    (wp : Bare E w p) (wa : Bare E w a)
    (miss : ¬ Reaches E S X (rep E S X p) a) : 6 ≤ cost E S w := by
  classical
  apply Nat.le_of_not_gt
  intro light
  let D := [p,a]
  let R := select S (fun s => s ∉ D)
  let u := rep E S X a
  let t := rep E S X p
  have dD : D.Nodup := by simp [D,ne]
  have sub : ∀ s ∈ D, s ∈ S := by simp [D,hp,ha]
  have bs : ∀ s ∈ D, Bare E w s := by simp [D,wp,wa]
  obtain ⟨len,wOK⟩ := regular_after_drops G.irr G.distinct dD sub bs (by simp [D]; omega)
  change R.length + 2 = S.length at len
  change Eligible E R w at wOK
  have inside {s : V} (h : s ∈ R) : s ∈ S ∧ s ≠ p ∧ s ≠ a := by
    simpa [R,D] using h
  have Rnd : R.Nodup := G.distinct.sublist List.filter_sublist
  obtain ⟨hu,ex⟩ := exact_rep full
  obtain ⟨ht,positive⟩ := active_rep hp act
  obtain ⟨tp,clear⟩ := (positive_iff (E := E) _ _ _).mp positive
  change u ∈ X at hu
  change t ∈ X at ht
  change Clear E (nbrs E S t) t p at clear
  have bt : Bare E t p := pure t (mem_select.mp tp).2
  have uOnly {b : V} (hb : b ∈ S) (ub : E u b) : b = a := ex.2 b (mem_select.mpr ⟨hb,ub⟩)
  have tu : t ≠ u := fun eq => ne (uOnly hp (eq ▸ bt.1))
  have uw : u ≠ w := fun eq => ne (uOnly hp (eq ▸ wp.1))
  have tw : t ≠ w := by
    intro eq
    have ta : E t a := eq ▸ wa.1
    exact clear.1 a (mem_select.mpr ⟨ha,ta⟩) ne.symm (eq ▸ wa)
  have fresh {x : V} (hx : x ∈ X) : x ∉ R := fun h => G.exterior x hx (inside h).1
  have nd : (t :: u :: w :: R).Nodup := by
    simp [Rnd,tu,uw,tw,fresh ht,fresh hu,fresh hw]
  have uIso : ∀ s ∈ R, ¬ E u s := fun s h e => (inside h).2.2 (uOnly (inside h).1 e)
  have uOK : Eligible E R u := ⟨fun s h e => False.elim (uIso s h e),
    fun s h _ _ e => False.elim (uIso s h e)⟩
  have tOK : Eligible E R t := eligible_subset (eligible_of_clear clear)
    (fun s h => mem_select.mpr ⟨(inside h).1,(inside h).2.1⟩)
  have forced := regularForcesBare (E := E) G.symm G.irr R u t w (fun l nd fr => len ▸ G.cap l nd fr)
    nd (free_subset G.safe (fun _ h => (inside h).1)) uOK tOK wOK
    (fun e => wa.2 ⟨u,G.symm e,G.symm ex.1.1⟩)
    (fun e => wp.2 ⟨t,G.symm e,G.symm bt.1⟩) uIso
  exact miss ⟨full,forced⟩

/-- In a pure degree-twelve neighborhood, the independent-set cap supplies
an exterior common bare helper for each nonbare core spoke. -/
private theorem pure_core_helper {S X : List V} (G : Neighborhood E S X) {v p s : V}
    (nd : (v :: (S ++ X)).Nodup) (hp : p ∈ S) (hs : s ∈ S)
    (spokes : ∀ a ∈ S, E a v) (pure : Pure E p) (coreSpoke : ¬ Bare E s v)
    (deg : (nbrs E (v :: (S ++ X)) p).length = S.length) :
    ∃ w ∈ X, Bare E w p ∧ Bare E w s := by
  classical
  let N := nbrs E (v :: (S ++ X)) p
  have ndN : N.Nodup := nd.sublist List.filter_sublist
  have noS {a : V} (ha : a ∈ S) : ¬ E p a := fun pa =>
    (pure v (G.symm (spokes p hp))).2 ⟨a,G.symm (spokes a ha),pa⟩
  have notIn : s ∉ N := fun h => noS hs (mem_select.mp h).2
  have ind : ∀ a ∈ N, ∀ b ∈ N, ¬ E a b := fun a ha b hb ab =>
    (pure a (G.symm (mem_select.mp ha).2)).2 ⟨b,ab,(mem_select.mp hb).2⟩
  obtain ⟨w,hw,bare⟩ := independentForcesBare (E := E) G.symm G.irr N s ndN notIn ind
    (fun l ld fr => deg.symm ▸ G.cap l ld fr)
  obtain ⟨mem,pw⟩ := mem_select.mp hw
  have outside : w ∈ X := by
    rcases List.mem_cons.mp mem with rfl | other
    · exact False.elim (coreSpoke bare)
    rcases List.mem_append.mp other with kept | out
    · exact False.elim (noS kept pw)
    · exact out
  exact ⟨w,outside,pure w (G.symm pw),bare_symm (E := E) G.symm bare⟩


private theorem total_eq {xs : List V} {f g : V → Nat} (eq : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_le (fun x hx => Nat.le_of_eq (eq x hx)))
    (total_le (fun x hx => Nat.le_of_eq (eq x hx).symm))


private def hits (E : V → V → Prop) (w : V) (L : List V) :=
  total L (fun a => flag (Bare E w a))

private theorem weighted_hits {A P : List V} (w : V) :
    2 * (hits E w A + hits E w P) ≤ cost E (A ++ P) w := by
  classical
  have sub := total_le (xs := A ++ P) (f := fun a => flag (Bare E w a))
    (g := fun a => flag (E w a)) (fun a _ => by
      by_cases b : Bare E w a
      · simp [flag,b,b.1]
      · simp [flag,b])
  rw [cost_counts]
  change 2 * (total A _ + total P _) ≤ _
  rw [← total_append]
  omega

end
end Erdos151MarkerExchange
end

section
namespace Erdos151SeventeenPivots
open Erdos151Threshold19 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {E : V → V → Prop} {S X : List V}

private def Single (E : V → V → Prop) (S : List V) (x s : V) : Prop :=
  s ∈ nbrs E S x ∧ ∀ t ∈ nbrs E S x, t = s

private def points (E : V → V → Prop) (S : List V) (x s : V) : Nat := by
  classical exact if Single E S x s then 4 else charge E S x s

private def Double (E : V → V → Prop) (S X : List V) (s : V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ Single E S x s ∧ Single E S y s

private theorem Single.strong {x s : V} (h : Single E S x s) : Strong E (nbrs E S x) x s :=
  Or.inr (fun a ha ne => False.elim (ne (h.2 a ha)))

private theorem points_bounds {x s : V} :
    points E S x s ≤ 4 ∧ (¬ Single E S x s → points E S x s ≤ 2) ∧
      (¬ Strong E (nbrs E S x) x s → points E S x s ≤ 1) := by
  classical
  have old := weight_le (E := E) (nbrs E S x) x s
  by_cases h : Single E S x s
  · simp [points,h,h.strong]
  · by_cases mem : s ∈ nbrs E S x
    · have no : ¬ Exact E (nbrs E S x) x s := fun ex => h ⟨mem,ex.2⟩
      simp only [points,if_neg h,charge]
      exact ⟨old.1,fun _ => old.2.1 no,old.2.2⟩
    · simp [points,h,charge,weight,mem]

private theorem positive_info {x s : V} (pos : 0 < points E S x s) :
    s ∈ nbrs E S x ∧ Clear E (nbrs E S x) x s := by
  classical
  by_cases h : Single E S x s
  · exact ⟨h.1,fun a ha ne => False.elim (ne (h.2 a ha)),
      fun a ha ne => False.elim (ne (h.2 a ha))⟩
  · exact (positive_iff (E := E) _ _ _).mp (by simpa [points,h,charge] using pos)

private theorem charged_row (G : Neighborhood E S X 18) {x : V} (hit : ∃ s ∈ S, E x s) :
    2 * (4 - cost E S x) ≤ total S (points E S x) + 2 * flag (Eligible E S x) := by
  classical
  have upgraded := total_le (xs := S) (f := charge E S x) (g := points E S x) (by
    intro s _; by_cases h : Single E S x s
    · simpa only [points,if_pos h,charge] using (weight_le (E := E) (nbrs E S x) x s).1
    · simp [points,h])
  by_cases ok : Eligible E S x
  · let N := nbrs E S x
    obtain ⟨s,hs,edge⟩ := hit
    have mem : s ∈ N := mem_select.mpr ⟨hs,edge⟩
    have size : N.length ≤ cost E S x := Nat.le_add_right ..
    have count : N.length ≤ total S (points E S x) := by
      have per (t : V) (ht : t ∈ S) : flag (E x t) ≤ points E S x t := by
        by_cases xt : E x t
        · have tm : t ∈ N := mem_select.mpr ⟨ht,xt⟩
          have clear : Clear E N x t := ⟨fun a ha _ b => b.2 (ok.1 a (mem_select.mp ha).1 b.1),
            fun a ha _ b hb _ => ok.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1
              (mem_select.mp ha).2 (mem_select.mp hb).2⟩
          have pos := (positive_iff (E := E) N x t).mpr ⟨tm,clear⟩
          by_cases single : Single E S x t
          · simp [flag,xt,points,single]
          · simp only [flag,if_pos xt,points,if_neg single,charge]
            change 1 ≤ weight E N x t
            omega
        · simp [flag,xt]
      change (select S (E x)).length ≤ total S (points E S x)
      simpa only [total_flag] using total_le (xs := S) per
    by_cases one : N.length ≤ 1
    · have single : Single E S x s := ⟨mem,fun t ht => of_short one ht mem⟩
      have bound := total_mem hs (points E S x)
      have eq : points E S x s = 4 := by simp [points,single]
      have pos := List.length_pos_of_mem mem
      rw [eq] at bound
      simp only [flag,if_pos ok]; omega
    · simp only [flag,if_pos ok]; omega
  · have pay := deficit_of_obstruction (E := E) G.symm G.irr G.safe G.distinct (obstruction_of_ineligible ok)
    omega

private def PairOK (E : V → V → Prop) (S : List V) (s x y : V) : Prop :=
  Strong E (nbrs E S x) x s ∨ Strong E (nbrs E S y) y s ∨ ¬ E x y

/-- Three positive participants can join after deleting their shared
pivot if every adjacent pair includes a strong participant. -/
private theorem no_three (G : Neighborhood E S X 18) (seventeen : S.length = 17)
    {s x y z : V} (hs : s ∈ S) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (px : 0 < points E S x s) (py : 0 < points E S y s) (pz : 0 < points E S z s)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (pairXY : PairOK E S s x y) (pairXZ : PairOK E S s x z) (pairYZ : PairOK E S s y z) : False := by
  classical
  let R := select S (· ≠ s)
  have spoke {a : V} (pa : 0 < points E S a s) : E a s := (mem_select.mp (positive_info pa).1).2
  have ok {a : V} (pa : 0 < points E S a s) : Eligible E R a := eligible_of_clear (positive_info pa).2
  have common {a b : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s) :
      E a b → ∃ t, E a t ∧ E b t := fun _ => ⟨s,spoke pa,spoke pb⟩
  have strongTriangle {a b t : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s)
      (strong : Strong E (nbrs E S a) a s) (ht : t ∈ R) (ab : E a b) (at' : E a t) (bt : E b t) : False := by
    rcases strong with bare | joined
    · exact bare.2 ⟨b,ab,G.symm (spoke pb)⟩
    · obtain ⟨ts,ne⟩ := mem_select.mp ht
      exact G.four (G.symm (spoke pa)) (G.symm (spoke pb)) (joined t (mem_select.mpr ⟨ts,at'⟩) ne) ab at' bt
  have mix {a b : V} (pa : 0 < points E S a s) (pb : 0 < points E S b s) (h : PairOK E S s a b) :
      ∀ t ∈ R, E a b → E a t → ¬ E b t := by
    intro t ht ab ea eb; rcases h with sa | sb | no
    · exact strongTriangle pa pb sa ht ab ea eb
    · exact strongTriangle pb pa sb ht (G.symm ab) eb ea
    · exact no ab
  have safeR : Free E R := ⟨fun a ha b hb => G.safe.1 a (mem_select.mp ha).1 b (mem_select.mp hb).1,
    fun a ha b hb c hc => G.safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1⟩
  have safeZ := freeCons (E := E) G.symm G.irr safeR (ok pz)
  have yOK := eligibleCons (E := E) G.symm G.irr (ok py) (common py pz) (mix py pz pairYZ)
  have xOK := eligibleCons (E := E) G.symm G.irr (ok px) (common px pz) (mix px pz pairXZ)
  have xAll := eligibleCons (E := E) G.symm G.irr xOK (common px py) (by
    intro t ht ab at' bt
    rcases List.mem_cons.mp ht with rfl | h
    · exact G.four (G.symm (spoke px)) (G.symm (spoke py)) (G.symm (spoke pz)) ab at' bt
    · exact mix px py pairXY t h ab at' bt)
  have safe := freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr safeZ yOK) xAll
  have ndR : R.Nodup := G.distinct.sublist List.filter_sublist
  have out {a : V} (ha : a ∈ X) : a ∉ R := fun h => G.exterior a ha (mem_select.mp h).1
  have nd : (x :: y :: z :: R).Nodup := by simp [xy,xz,yz,out hx,out hy,out hz,ndR]
  have limit := G.cap _ nd safe
  have len := select_omit_length G.distinct hs
  change R.length + 1 = S.length at len
  simp only [List.length_cons] at limit; omega

/-- If no three distinct members can be picked, a nodup list has size
at most two. -/
private theorem at_most_two {L : List V} (nd : L.Nodup)
    (h : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → False) : L.length ≤ 2 := by
  match L with
  | a :: b :: c :: tail =>
    have ab : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have ac : a ≠ c := fun eq => (List.nodup_cons.mp nd).1 (by simp [eq])
    have bc : b ≠ c := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (by simp [eq])
    exact False.elim (h a (by simp) b (by simp) c (by simp) ab ac bc)
  | [] | [_] | [_,_] => simp

private theorem ramsey_six {L : List V} (nd : L.Nodup)
    (tri : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, E a b → E a c → ¬ E b c)
    (ind : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ≠ b → a ≠ c → b ≠ c → ¬ E a b → ¬ E a c → ¬ E b c → False) :
    L.length ≤ 5 := by
  classical
  cases L with
  | nil => simp
  | cons a tail =>
    have dt := (List.nodup_cons.mp nd).2
    have ha : a ∈ a :: tail := by simp
    have inside {b : V} (hb : b ∈ tail) : b ∈ a :: tail := List.mem_cons_of_mem _ hb
    have ne {b : V} (hb : b ∈ tail) : a ≠ b := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hb)
    let N := select tail (E a)
    let M := select tail (fun b => ¬ E a b)
    have near {b : V} (hb : b ∈ N) := mem_select.mp hb
    have far {b : V} (hb : b ∈ M) := mem_select.mp hb
    have noEdge {b c : V} (hb : b ∈ N) (hc : c ∈ N) := tri a ha b (inside (near hb).1)
      c (inside (near hc).1) (near hb).2 (near hc).2
    have nle := at_most_two (L := N) (dt.sublist List.filter_sublist)
      (fun b hb c hc d hd bc bd cd => ind b (inside (near hb).1) c (inside (near hc).1)
        d (inside (near hd).1) bc bd cd (noEdge hb hc) (noEdge hb hd) (noEdge hc hd))
    have edge {b c : V} (hb : b ∈ M) (hc : c ∈ M) (bc : b ≠ c) : E b c := by
      apply Classical.byContradiction; intro no
      exact ind a ha b (inside (far hb).1) c (inside (far hc).1) (ne (far hb).1) (ne (far hc).1) bc
        (far hb).2 (far hc).2 no
    have mle := at_most_two (L := M) (dt.sublist List.filter_sublist)
      (fun b hb c hc d hd bc bd cd => tri b (inside (far hb).1) c (inside (far hc).1)
        d (inside (far hd).1) (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
    have sum := length_split tail (E a)
    change N.length + M.length = tail.length at sum
    simp only [List.length_cons]; omega

/-- Four units of load are possible only with two singleton outsiders.
Without that pair the load is at most three units. -/
private theorem pivot_capacity (G : Neighborhood E S X 18) (seventeen : S.length = 17) {s : V} (hs : s ∈ S) :
    let load := total X (fun x => points E S x s)
    load ≤ 8 ∧ (¬ Double E S X s → load ≤ 6) := by
  classical
  let f := fun x => points E S x s
  let D := select X (fun x => 0 < f x)
  have norm : total X f = total D f := total_select X _ f (fun _ _ h => by omega)
  have info {a : V} (ha : a ∈ D) : a ∈ X ∧ 0 < points E S a s := mem_select.mp ha
  have nd : D.Nodup := G.distinctOutside.sublist List.filter_sublist
  have forbid {a b c : V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :=
    no_three G seventeen hs (info ha).1 (info hb).1 (info hc).1 (info ha).2 (info hb).2 (info hc).2
  have spoke {a : V} (ha : a ∈ D) : E s a := G.symm (mem_select.mp (positive_info (info ha).2).1).2
  have tri {a b c : V} (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :=
    G.four (spoke ha) (spoke hb) (spoke hc)
  change total X f ≤ 8 ∧ (¬ Double E S X s → total X f ≤ 6)
  rw [norm]
  have cap4 (a : V) : f a ≤ 4 := points_bounds.1
  by_cases small : D.length ≤ 2
  · have upper := total_le (xs := D) (fun a _ => cap4 a)
    rw [total_const] at upper
    refine ⟨by omega,?_⟩
    intro no
    cases hd : D with
    | nil => simp
    | cons a tail =>
      cases ht : tail with
      | nil => simpa using Nat.le_trans (cap4 a) (by decide : 4 ≤ 6)
      | cons b rest =>
        have eq : rest = [] := by
          have len : rest.length = 0 := by simp only [hd,ht,List.length_cons] at small; omega
          exact List.length_eq_zero_iff.mp len
        subst rest
        have ha : a ∈ D := by simp [hd]
        have hb : b ∈ D := by simp [hd,ht]
        have ab : a ≠ b := by simpa [hd,ht] using nd
        have low : f a ≤ 2 ∨ f b ≤ 2 := by
          by_cases sa : Single E S a s
          · exact .inr (points_bounds.2.1 (fun sb => no ⟨a,(info ha).1,b,(info hb).1,ab,sa,sb⟩))
          · exact .inl (points_bounds.2.1 sa)
        have := cap4 a; have := cap4 b
        simp only [total_cons,total_nil,Nat.add_zero]; omega
  have bound : total D f ≤ 6 := by
    by_cases someStrong : ∃ a ∈ D, Strong E (nbrs E S a) a s
    · obtain ⟨a,ha,strong⟩ := someStrong
      let R := select D (· ≠ a)
      have inR {b : V} (hb : b ∈ R) : b ∈ D ∧ b ≠ a := mem_select.mp hb
      have ndR : R.Nodup := nd.sublist List.filter_sublist
      have edge {b c : V} (hb : b ∈ R) (hc : c ∈ R) (bc : b ≠ c) : E b c := by
        apply Classical.byContradiction; intro no
        exact forbid ha (inR hb).1 (inR hc).1 (inR hb).2.symm (inR hc).2.symm bc
          (.inl strong) (.inl strong) (.inr (.inr no))
      have rsize := at_most_two ndR (fun b hb c hc d hd bc bd cd =>
        tri (inR hb).1 (inR hc).1 (inR hd).1 (edge hb hc bc) (edge hb hd bd) (edge hc hd cd))
      have rl := select_omit_length nd ha
      change R.length + 1 = D.length at rl
      have weak {b : V} (hb : b ∈ R) : ¬ Strong E (nbrs E S b) b s := by
        intro strongB
        have len := select_omit_length ndR hb
        obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil (l := select R (· ≠ b)) (by
          intro empty; rw [empty] at len; simp only [List.length_nil] at len; omega)
        obtain ⟨cR,cb⟩ := mem_select.mp hc
        exact forbid ha (inR hb).1 (inR cR).1 (inR hb).2.symm (inR cR).2.symm cb.symm
          (.inl strong) (.inl strong) (.inl strongB)
      have estimate (b : V) (hb : b ∈ D) : f b ≤ 1 + 3 * flag (b = a) := by
        by_cases eq : b = a
        · simpa [flag,eq] using cap4 a
        · simpa [flag,eq] using points_bounds.2.2 (weak (mem_select.mpr ⟨hb,eq⟩))
      have sum := total_le (xs := D) estimate
      rw [total_add,total_const,total_scale,total_flag] at sum
      have single := one_card nd a
      omega
    · have size := ramsey_six (E := E) nd (fun _ ha _ hb _ hc => tri ha hb hc)
        (fun _ ha _ hb _ hc ab ac bc nab nac nbc =>
          forbid ha hb hc ab ac bc (.inr (.inr nab)) (.inr (.inr nac)) (.inr (.inr nbc)))
      have sum := total_le (xs := D) (f := f) (g := fun _ => 1)
        (fun a ha => points_bounds.2.2 (fun h => someStrong ⟨a,ha,h⟩))
      rw [total_const] at sum
      omega
  exact ⟨by omega,fun _ => bound⟩



private def compatible (E : V → V → Prop) (S X : List V) := select X (Eligible E S)

private theorem compatible_adjacent (G : Neighborhood E S X 18) (seventeen : S.length = 17)
    {x y : V} (hx : x ∈ compatible E S X) (hy : y ∈ compatible E S X) (ne : x ≠ y) : E x y := by
  apply Classical.byContradiction; intro no
  obtain ⟨xX,okX⟩ := mem_select.mp hx
  obtain ⟨yX,okY⟩ := mem_select.mp hy
  have safeY := freeCons (E := E) G.symm G.irr G.safe okY
  have ok := eligibleCons (E := E) G.symm G.irr okX (fun e => False.elim (no e))
    (fun _ _ e => False.elim (no e))
  have nd : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
  have cap := G.cap _ nd (freeCons (E := E) G.symm G.irr safeY ok)
  simp [seventeen] at cap

private theorem compatible_at_most_three (G : Neighborhood E S X 18) (seventeen : S.length = 17) :
    (compatible E S X).length ≤ 3 := by
  let W := compatible E S X
  have nd : W.Nodup := G.distinctOutside.sublist List.filter_sublist
  change W.length ≤ 3
  cases eq : W with
  | nil => simp
  | cons a tail =>
    have d : (a :: tail).Nodup := eq ▸ nd
    have ha : a ∈ W := by simp [eq]
    have mem {b : V} (h : b ∈ tail) : b ∈ W := by simp [eq,h]
    have edge {b : V} (h : b ∈ tail) : E a b :=
      compatible_adjacent G seventeen ha (mem h) (fun same => (List.nodup_cons.mp d).1 (same ▸ h))
    have lim := at_most_two (List.nodup_cons.mp d).2 (fun b hb c hc e he bc be ce =>
      G.four (edge hb) (edge hc) (edge he)
        (compatible_adjacent G seventeen (mem hb) (mem hc) bc)
        (compatible_adjacent G seventeen (mem hb) (mem he) be)
        (compatible_adjacent G seventeen (mem hc) (mem he) ce))
    simp only [List.length_cons]; omega

end
end Erdos151SeventeenPivots
end


section
/- The red-plus-bare construction and edge-minimal Ramsey core in the
global reduction of Exten298's Threshold13.md (PR 20460, comment 7248593190). -/
namespace Erdos151Global
open Erdos151Threshold19 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section

private structure Graph (V : Type) where
  adj : V → V → Prop
  symm : ∀ {a b}, adj a b → adj b a
  irr : ∀ a, ¬ adj a a

namespace Graph
variable {V : Type}

private def Sub (F G : Graph V) := ∀ ⦃a b⦄, F.adj a b → G.adj a b
private def Triangle (G : Graph V) (a b c : V) := G.adj a b ∧ G.adj a c ∧ G.adj b c
private def TriangleFree (G : Graph V) := ∀ ⦃a b c⦄, ¬ G.Triangle a b c
private def FourFree (G : Graph V) :=
  ∀ ⦃s x y b⦄, G.adj s x → G.adj s y → G.adj s b → G.adj x y → G.adj x b → ¬ G.adj y b
private def HasSafe (G : Graph V) (k : Nat) := ∃ l : List V, l.Nodup ∧ l.length = k ∧ Free G.adj l
private def Independent (G : Graph V) (l : List V) := ∀ a ∈ l, ∀ b ∈ l, ¬ G.adj a b

/-- The independent-set consequence of H(n) ≥ k used by the core construction. -/
private def RamseyThreshold (n k : Nat) := ∀ F : Graph (Fin n), F.TriangleFree →
  ∃ l : List (Fin n), l.Nodup ∧ l.length = k ∧ F.Independent l

private def SameEdge (a b x y : V) := (x = a ∧ y = b) ∨ (x = b ∧ y = a)

private theorem SameEdge.flip {a b x y : V} (h : SameEdge a b x y) : SameEdge a b y x := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [SameEdge]

private def add (G : Graph V) (a b : V) (ne : a ≠ b) : Graph V where
  adj x y := G.adj x y ∨ SameEdge a b x y
  symm := fun h => h.elim (fun e => .inl (G.symm e)) (fun e => .inr e.flip)
  irr x h := by
    rcases h with old | ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact G.irr x old
    · exact ne h
    · exact ne h.symm

private def erase (G : Graph V) (a b : V) : Graph V where
  adj x y := G.adj x y ∧ ¬ SameEdge a b x y
  symm := fun h => ⟨G.symm h.1,fun eq => h.2 eq.flip⟩
  irr x h := G.irr x h.1

private theorem triangle_of_add {G : Graph V} {a b : V} (ne : a ≠ b)
    (apart : ¬ ∃ z, G.adj a z ∧ G.adj b z) {x y z : V}
    (tri : (G.add a b ne).Triangle x y z) : G.Triangle x y z := by
  let F := G.add a b ne
  have old {s t w : V} (st : F.adj s t) (sw : F.adj s w) (tw : F.adj t w) : G.adj s t := by
    have disjoint (w : V) (aw : F.adj a w) (bw : F.adj b w) : False := by
      have wa : w ≠ a := fun eq => F.irr a (eq ▸ aw)
      have wb : w ≠ b := fun eq => F.irr b (eq ▸ bw)
      have recover {x : V} (xw : F.adj x w) : G.adj x w :=
        xw.resolve_right (fun h => h.elim (fun e => wb e.2) (fun e => wa e.2))
      exact apart ⟨w,recover aw,recover bw⟩
    rcases st with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact h
    · exact False.elim (disjoint w sw tw)
    · exact False.elim (disjoint w tw sw)
  exact ⟨old tri.1 tri.2.1 tri.2.2,old tri.2.1 tri.1 (F.symm tri.2.2),
    old tri.2.2 (F.symm tri.1) (F.symm tri.2.1)⟩

private structure Coloring (G : Graph V) where
  red : Graph V
  blue : Graph V
  edge : ∀ {x y}, G.adj x y ↔ red.adj x y ∨ blue.adj x y
  disjoint : ∀ {x y}, red.adj x y → ¬ blue.adj x y
  redFree : red.TriangleFree
  blueFree : blue.TriangleFree

private def Coloring.swap {G : Graph V} (C : G.Coloring) : G.Coloring where
  red := C.blue
  blue := C.red
  edge := C.edge.trans Or.comm
  disjoint := fun hb hr => C.disjoint hr hb
  redFree := C.blueFree
  blueFree := C.redFree

private def IsRamsey (G : Graph V) := ¬ Nonempty G.Coloring

/-- Including every bare edge in the red subgraph turns any independent
set returned by the triangle-free threshold into an ambient safe set. -/
private theorem ramsey_of_counterexample {n k : Nat} (G : Graph (Fin n))
    (threshold : RamseyThreshold n k) (bad : ¬ G.HasSafe k) : G.IsRamsey := by
  rintro ⟨C⟩
  let F : Graph (Fin n) := {
    adj := fun x y => C.red.adj x y ∨ Bare G.adj x y
    symm := fun h => h.elim (fun r => .inl (C.red.symm r)) (fun b => .inr (bare_symm G.symm b))
    irr := fun x h => h.elim (C.red.irr x) (fun b => G.irr x b.1) }
  have sub : F.Sub G := fun ⦃_ _⦄ h => h.elim (fun r => C.edge.mpr (.inl r)) (fun b => b.1)
  have tf : F.TriangleFree := by
    intro x y z tri
    have red {a b w : Fin n} (ab : F.adj a b) (aw : F.adj a w) (bw : F.adj b w) : C.red.adj a b :=
      ab.resolve_right (fun bare => bare.2 ⟨w,sub aw,sub bw⟩)
    exact C.redFree ⟨red tri.1 tri.2.1 tri.2.2,red tri.2.1 tri.1 (F.symm tri.2.2),
      red tri.2.2 (F.symm tri.1) (F.symm tri.2.1)⟩
  obtain ⟨l,nd,len,ind⟩ := threshold F tf
  apply bad
  refine ⟨l,nd,len,?_,?_⟩
  · intro a ha b hb ab
    apply Classical.byContradiction
    exact fun none => ind a ha b hb (.inr ⟨ab,none⟩)
  · have blue {a b : Fin n} (ha : a ∈ l) (hb : b ∈ l) (ab : G.adj a b) : C.blue.adj a b :=
      (C.edge.mp ab).resolve_left (fun red => ind a ha b hb (.inl red))
    intro a ha b hb c hc ab ac bc
    exact C.blueFree ⟨blue ha hb ab,blue ha hc ac,blue hb hc bc⟩

private def pairs {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

private theorem mem_pairs {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

private def edgeCount {n : Nat} (G : Graph (Fin n)) : Nat :=
  (select (pairs (List.finRange n) (List.finRange n)) (fun e => G.adj e.1 e.2)).length

private theorem strict_count {α : Type} {xs : List α} {P Q : α → Prop}
    (incl : ∀ x, P x → Q x) {w : α} (hw : w ∈ xs) (qw : Q w) (pw : ¬ P w) :
    (select xs P).length < (select xs Q).length := by
  have compare (x : α) : flag (P x) + flag (x = w) ≤ flag (Q x) := by
    by_cases eq : x = w
    · subst x; simp [flag,pw,qw]
    · by_cases p : P x
      · simp [flag,eq,p,incl x p]
      · simp [flag,eq,p]
  have allRows := total_le (xs := xs) (fun x _ => compare x)
  rw [total_add,total_flag,total_flag,total_flag] at allRows
  have pos := List.length_pos_of_mem (mem_select.mpr ⟨hw,rfl⟩ : w ∈ select xs (fun x => x = w))
  omega

private theorem edgeCount_lt {n : Nat} {F G : Graph (Fin n)} (sub : F.Sub G)
    {a b : Fin n} (old : G.adj a b) (lost : ¬ F.adj a b) : F.edgeCount < G.edgeCount :=
  strict_count (fun _ h => sub h) (mem_pairs (List.mem_finRange a) (List.mem_finRange b)) old lost

private theorem minimize {α : Type} (P : α → Prop) (weight : α → Nat) {seed : α} (start : P seed) :
    ∃ a, P a ∧ ∀ b, P b → weight a ≤ weight b := by
  suffices find : ∀ (k : Nat) (a : α), P a → weight a = k →
      ∃ b, P b ∧ ∀ c, P c → weight b ≤ weight c by exact find _ seed start rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha hk
    by_cases next : ∃ b, P b ∧ weight b < k
    · obtain ⟨b,hb,lt⟩ := next
      exact ih _ lt b hb rfl
    · exact ⟨a,ha,fun b hb => Nat.le_of_not_gt (fun lt => next ⟨b,hb,hk ▸ lt⟩)⟩

private def EdgeMinimal (C : Graph V) := C.IsRamsey ∧
  ∀ F : Graph V, F.Sub C → (∃ a b, C.adj a b ∧ ¬ F.adj a b) → Nonempty F.Coloring

private theorem exists_minimal_core {n : Nat} (G : Graph (Fin n)) (ramsey : G.IsRamsey) :
    ∃ C : Graph (Fin n), C.Sub G ∧ C.EdgeMinimal := by
  let P := fun F : Graph (Fin n) => F.Sub G ∧ F.IsRamsey
  obtain ⟨C,hC,least⟩ := minimize P edgeCount (seed := G) ⟨fun ⦃_ _⦄ h => h,ramsey⟩
  refine ⟨C,hC.1,hC.2,?_⟩
  intro F sub missing
  obtain ⟨a,b,old,lost⟩ := missing
  apply Classical.byContradiction
  intro h
  exact (Nat.not_le_of_lt (edgeCount_lt sub old lost)) (least F ⟨fun ⦃_ _⦄ e => hC.1 (sub e),h⟩)

private def Coloring.extendRed {G : Graph V} {a b : V} (ab : G.adj a b)
    (C : (G.erase a b).Coloring) (apart : ¬ ∃ z, C.red.adj a z ∧ C.red.adj b z) : G.Coloring := by
  have ne : a ≠ b := fun eq => G.irr b (eq ▸ ab)
  have existing {x y : V} (e : SameEdge a b x y) : G.adj x y := by
    rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ab
    · exact G.symm ab
  refine ⟨C.red.add a b ne,C.blue,?_,?_,?_,C.blueFree⟩
  · intro x y
    constructor
    · intro xy
      by_cases eq : SameEdge a b x y
      · exact .inl (.inr eq)
      · exact (C.edge.mp ⟨xy,eq⟩).elim (fun r => .inl (.inl r)) Or.inr
    · rintro ((red | eq) | blue)
      · exact (C.edge.mpr (.inl red)).1
      · exact existing eq
      · exact (C.edge.mpr (.inr blue)).1
  · intro x y red blue
    exact red.elim (fun old => C.disjoint old blue) (C.edge.mpr (.inr blue)).2
  · exact fun ⦃_ _ _⦄ tri => C.redFree (triangle_of_add ne apart tri)

/-- A coloring after an edge deletion has both a red two-edge path and
a blue two-edge path connecting its endpoints. Their middle vertices differ. -/
private theorem EdgeMinimal.two_triangles {C : Graph V} (minimal : C.EdgeMinimal) {a b : V} (ab : C.adj a b) :
    ∃ r s, r ≠ s ∧ (C.adj a r ∧ C.adj b r) ∧ (C.adj a s ∧ C.adj b s) := by
  have lost : ¬ (C.erase a b).adj a b := fun e => e.2 (.inl ⟨rfl,rfl⟩)
  obtain ⟨col⟩ := minimal.2 (C.erase a b) (fun ⦃_ _⦄ e => e.1) ⟨a,b,ab,lost⟩
  have path (colors : (C.erase a b).Coloring) : ∃ z, colors.red.adj a z ∧ colors.red.adj b z := by
    apply Classical.byContradiction
    exact fun none => minimal.1 ⟨colors.extendRed ab none⟩
  obtain ⟨r,ar,br⟩ := path col
  obtain ⟨s,as,bs⟩ := path col.swap
  exact ⟨r,s,fun eq => col.disjoint ar (eq ▸ as),
    ⟨(col.edge.mpr (.inl ar)).1,(col.edge.mpr (.inl br)).1⟩,
    ⟨(col.edge.mpr (.inr as)).1,(col.edge.mpr (.inr bs)).1⟩⟩

end Graph
end
end Erdos151Global
end

section
/- Choosing a counterexample with the two host properties used in the
order-61 exchange. This is the triangle-minimality argument in
Threshold13.md and Jump62-11-12.md, specialized to the local safe-set predicate. -/
namespace Erdos151Global.Graph
open Erdos151Threshold19 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {V : Type} {n : Nat}

private def DiameterTwo (G : Graph V) :=
  ∀ a b, a ≠ b → ¬ G.adj a b → ∃ w, G.adj a w ∧ G.adj b w

private def TriangleNeighbors (G : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => G.adj v x ∧ ¬ Bare G.adj v x)

private def HostKinds (G : Graph (Fin n)) :=
  ∀ v, Pure G.adj v ∨ 5 ≤ (G.TriangleNeighbors v).length

private def tripleList (n : Nat) :=
  pairs (List.finRange n) (pairs (List.finRange n) (List.finRange n))

private def triangleCount (G : Graph (Fin n)) :=
  (select (tripleList n) (fun t => G.Triangle t.1 t.2.1 t.2.2)).length

private theorem four_of_triangles {F G : Graph V} (four : G.FourFree)
    (back : ∀ {a b c}, F.Triangle a b c → G.Triangle a b c) : F.FourFree := by
  intro a b c d ab ac ad bc bd cd
  have abc := back ⟨ab,ac,bc⟩
  have abd := back ⟨ab,ad,bd⟩
  have acd := back ⟨ac,ad,cd⟩
  exact four abc.1 abc.2.1 abd.2.1 abc.2.2 abd.2.2 acd.2.2

private theorem free_before_add {G : Graph V} {a b : V} (ne : a ≠ b)
    (apart : ¬ ∃ z, G.adj a z ∧ G.adj b z) {l : List V}
    (free : Free (G.add a b ne).adj l) : Free G.adj l := by
  constructor
  · intro x hx y hy xy
    obtain ⟨z,xz,yz⟩ := free.1 x hx y hy (.inl xy)
    exact ⟨z,(triangle_of_add ne apart ⟨.inl xy,xz,yz⟩).2⟩
  · intro x hx y hy z hz xy xz yz
    exact free.2 x hx y hy z hz (.inl xy) (.inl xz) (.inl yz)

private def prune (G : Graph V) (v : V) (D : V → Prop) : Graph V where
  adj x y := G.adj x y ∧ ¬ (x = v ∧ D y) ∧ ¬ (y = v ∧ D x)
  symm := fun h => ⟨G.symm h.1,h.2.2,h.2.1⟩
  irr x h := G.irr x h.1

/-- Deleting the spokes to D leaves each affected triangle with a
surviving bare spoke. The last condition says that every link neighbor
of the other endpoint is on the deleted side. -/
private structure SpokeCut (G : Graph V) (v : V) (D : V → Prop) : Prop where
  nonbare : ∀ x, D x → G.adj v x ∧ ¬ Bare G.adj v x
  independent : ∀ {x y}, D x → D y → ¬ G.adj x y
  neighbors : ∀ {x y z}, D x → G.adj x y → G.adj v y → G.adj v z → G.adj y z → D z

private theorem free_before_prune {G : Graph V} {v : V} {D : V → Prop}
    (cut : SpokeCut G v D) {l : List V} (free : Free (G.prune v D).adj l) : Free G.adj l := by
  let F := G.prune v D
  have noBare {x y : V} (hx : x ∈ l) (hy : y ∈ l) (bare : Bare F.adj x y) : False :=
    bare.2 (free.1 x hx y hy bare.1)
  have blocked {x y : V} (dx : D x) (vy : G.adj v y) (xy : G.adj x y) : Bare F.adj v y := by
    have kept : ¬ D y := fun dy => cut.independent dx dy xy
    refine ⟨⟨vy,fun h => kept h.2,fun h => G.irr v (h.1 ▸ vy)⟩,?_⟩
    rintro ⟨z,vz,yz⟩
    exact vz.2.1 ⟨rfl,cut.neighbors dx xy vy vz.1 yz.1⟩
  have through {x y : V} (hv : v ∈ l) (hx : x ∈ l) (hy : y ∈ l)
      (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y) : False := by
    by_cases dx : D x
    · exact noBare hv hy (blocked dx vy xy)
    by_cases dy : D y
    · exact noBare hv hx (blocked dy vx (G.symm xy))
    have xv : x ≠ v := fun e => G.irr v (e ▸ vx)
    have yv : y ≠ v := fun e => G.irr v (e ▸ vy)
    exact free.2 v hv x hx y hy ⟨vx,fun h => dx h.2,fun h => xv h.1⟩
      ⟨vy,fun h => dy h.2,fun h => yv h.1⟩ ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
  constructor
  · intro a ha b hb ab
    apply Classical.byContradiction
    intro none
    have bare : Bare G.adj a b := ⟨ab,none⟩
    have kept : F.adj a b := by
      refine ⟨ab,?_,?_⟩
      · rintro ⟨rfl,db⟩
        exact (cut.nonbare _ db).2 bare
      · rintro ⟨rfl,da⟩
        exact (cut.nonbare _ da).2 (bare_symm G.symm bare)
    obtain ⟨z,az,bz⟩ := free.1 a ha b hb kept
    exact none ⟨z,az.1,bz.1⟩
  · intro a ha b hb c hc ab ac bc
    by_cases av : a = v
    · subst a; exact through ha hb hc ab ac bc
    by_cases bv : b = v
    · subst b; exact through hb ha hc (G.symm ab) bc ac
    by_cases cv : c = v
    · subst c; exact through hc ha hb (G.symm ac) (G.symm bc) ab
    have keep {x y : V} (xy : G.adj x y) (xv : x ≠ v) (yv : y ≠ v) : F.adj x y :=
      ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
    exact free.2 a ha b hb c hc (keep ab av bv) (keep ac av cv) (keep bc bv cv)

private theorem triangle_neighbor {G : Graph (Fin n)} {v x y : Fin n}
    (vx : G.adj v x) (vy : G.adj v y) (xy : G.adj x y) : x ∈ G.TriangleNeighbors v :=
  mem_select.mpr ⟨List.mem_finRange x,vx,fun b => b.2 ⟨y,vy,xy⟩⟩

/-- A triangle-free link on at most four nonisolated vertices admits a
nonempty spoke cut. If it has a two-edge path, the neighbors of its middle
vertex form one side. Otherwise a single endpoint of any edge suffices. -/
private theorem small_spoke_cut {G : Graph (Fin n)} (four : G.FourFree) {v : Fin n}
    (impure : ¬ Pure G.adj v) (small : (G.TriangleNeighbors v).length ≤ 4) :
    ∃ (D : Fin n → Prop) (x y : Fin n), SpokeCut G v D ∧ D x ∧ G.Triangle v x y := by
  let T := G.TriangleNeighbors v
  have spoke {x : Fin n} (hx : x ∈ T) : G.adj v x ∧ ¬ Bare G.adj v x := (mem_select.mp hx).2
  have anyTri : ∃ x y, G.Triangle v x y := by
    apply Classical.byContradiction
    intro none
    apply impure
    intro x xv
    exact ⟨xv,fun ⟨y,xy,vy⟩ => none ⟨x,y,G.symm xv,vy,xy⟩⟩
  by_cases fork : ∃ t ∈ T, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ G.adj t a ∧ G.adj t b
  · obtain ⟨t,ht,a,ha,b,hb,ab,ta,tb⟩ := fork
    let D := fun x => x ∈ T ∧ G.adj t x
    have independent {x y : Fin n} (dx : D x) (dy : D y) : ¬ G.adj x y :=
      four (spoke ht).1 (spoke dx.1).1 (spoke dy.1).1 dx.2 dy.2
    have rest {y z : Fin n} (hy : y ∈ T) (hz : z ∈ T)
        (ty : ¬ G.adj t y) (tz : ¬ G.adj t z) (yz : G.adj y z) : False := by
      have five : [t,a,b,y,z].Nodup := by
        simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
        have irr := G.irr
        have zy := G.symm yz
        grind only [irr]
      have sub : [t,a,b,y,z] ⊆ T := by
        intro x hx
        simp only [List.mem_cons,List.not_mem_nil] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | no <;> first | assumption | contradiction
      have many := five.length_le_of_subset sub
      change 5 ≤ (G.TriangleNeighbors v).length at many
      omega
    refine ⟨D,a,t,⟨fun _ dx => spoke dx.1,fun dx dy => independent dx dy,?_⟩,
      ⟨ha,ta⟩,(spoke ha).1,(spoke ht).1,G.symm ta⟩
    intro x y z dx xy vy vz yz
    have hy : y ∈ T := triangle_neighbor vy vz yz
    have hz : z ∈ T := triangle_neighbor vz vy (G.symm yz)
    refine ⟨hz,Classical.byContradiction (fun tz => ?_)⟩
    exact rest hy hz (fun ty => independent dx ⟨hy,ty⟩ xy) tz yz
  · obtain ⟨x,y,vx,vy,xy⟩ := anyTri
    have hx := triangle_neighbor vx vy xy
    refine ⟨(· = x),x,y,⟨fun a eq => eq ▸ spoke hx,?_,?_⟩,rfl,vx,vy,xy⟩
    · rintro _ _ rfl rfl
      exact G.irr _
    · intro a b c eq ab vb vc bc
      subst a
      apply Classical.byContradiction
      intro ne
      exact fork ⟨b,triangle_neighbor vb vc bc,c,triangle_neighbor vc vb (G.symm bc),
        x,hx,ne,bc,G.symm ab⟩

private theorem kinds_of_minimal_triangles {k : Nat} {G : Graph (Fin n)} (four : G.FourFree)
    (bad : ¬ G.HasSafe k) (least : ∀ F : Graph (Fin n), F.FourFree → ¬ F.HasSafe k →
      G.triangleCount ≤ F.triangleCount) : G.HostKinds := by
  intro v
  by_cases pure : Pure G.adj v
  · exact .inl pure
  refine .inr (Nat.le_of_not_gt (fun lt => ?_))
  obtain ⟨D,x,y,cut,dx,tri⟩ := small_spoke_cut four pure (by omega)
  let F := G.prune v D
  have back {a b c : Fin n} (t : F.Triangle a b c) : G.Triangle a b c := ⟨t.1.1,t.2.1.1,t.2.2.1⟩
  have loss : ¬ F.Triangle v x y := fun t => t.1.2.1 ⟨rfl,dx⟩
  have fewer : F.triangleCount < G.triangleCount := strict_count (fun _ t => back t)
    (mem_pairs (List.mem_finRange v) (mem_pairs (List.mem_finRange x) (List.mem_finRange y))) tri loss
  exact (Nat.not_le_of_lt fewer) (least F (four_of_triangles four back)
    (fun ⟨l,nd,length,safe⟩ => bad ⟨l,nd,length,free_before_prune cut safe⟩))

/-- Any fixed-order counterexample supplies a host at the same order that
simultaneously has diameter at most two and zero or at least five nonbare
neighbors at every vertex. -/
private theorem exists_selected_host {k : Nat} (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe k) :
    ∃ F : Graph (Fin n), F.FourFree ∧ ¬ F.HasSafe k ∧ F.DiameterTwo ∧ F.HostKinds := by
  let Bad := fun F : Graph (Fin n) => F.FourFree ∧ ¬ F.HasSafe k
  obtain ⟨M,hM,least⟩ := minimize Bad triangleCount (seed := G) ⟨four,bad⟩
  let optimal := fun F : Graph (Fin n) => Bad F ∧ F.triangleCount = M.triangleCount
  let cap := (pairs (List.finRange n) (List.finRange n)).length
  obtain ⟨F,hF,best⟩ := minimize optimal (fun H => cap - H.edgeCount) (seed := M) ⟨hM,rfl⟩
  have minF (H : Graph (Fin n)) (h4 : H.FourFree) (hb : ¬ H.HasSafe k) :
      F.triangleCount ≤ H.triangleCount := hF.2 ▸ least H ⟨h4,hb⟩
  refine ⟨F,hF.1.1,hF.1.2,?_,kinds_of_minimal_triangles hF.1.1 hF.1.2 minF⟩
  intro a b ne nonedge
  apply Classical.byContradiction
  intro apart
  let J := F.add a b ne
  have back {x y z : Fin n} (t : J.Triangle x y z) : F.Triangle x y z := triangle_of_add ne apart t
  have fwd {x y z : Fin n} (t : F.Triangle x y z) : J.Triangle x y z :=
    ⟨.inl t.1,.inl t.2.1,.inl t.2.2⟩
  have same : J.triangleCount = F.triangleCount :=
    Nat.le_antisymm (select_mono (fun _ t => back t)) (select_mono (fun _ t => fwd t))
  have hJ : optimal J := ⟨⟨four_of_triangles hF.1.1 back,
    fun ⟨l,nd,len,safe⟩ => hF.1.2 ⟨l,nd,len,free_before_add ne apart safe⟩⟩,same.trans hF.2⟩
  have compare := best J hJ
  have grew : F.edgeCount < J.edgeCount :=
    edgeCount_lt (fun ⦃_ _⦄ h => .inl h) (.inr (.inl ⟨rfl,rfl⟩) : J.adj a b) nonedge
  have limit : J.edgeCount ≤ cap := List.length_filter_le ..
  omega

end
end Erdos151Global.Graph
end

section
/- A triangle-free graph on seven vertices can be made bipartite by
deleting at most one edge. This supplies the local coloring extension
for the minimum-degree bound on a K4-free minimal Ramsey core. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {n : Nat}

private def AlmostCut (G : Graph V) (L : List V) :=
  ∃ (side : V → Prop) (a b : V), ∀ x ∈ L, ∀ y ∈ L, G.adj x y →
    (side x ↔ side y) → SameEdge a b x y

private theorem exhaust {xs ys : List V} (nd : xs.Nodup) (sub : xs ⊆ ys)
    (cap : ys.length ≤ xs.length) : ys ⊆ xs := by
  intro x hx
  apply Classical.byContradiction
  intro missing
  have longer := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset
    (show x :: xs ⊆ ys by intro y hy; rcases List.mem_cons.mp hy with rfl | h; exact hx; exact sub h)
  simp only [List.length_cons] at longer
  omega

private def Fork (G : Graph V) (R : List V) :=
  ∃ m ∈ R, ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ G.adj m p ∧ G.adj m q

private theorem only_edge {G : Graph V} {R : List V} (cap : R.length ≤ 3)
    (noFork : ¬ Fork G R) (fallback : V) :
    ∃ a b, ∀ x ∈ R, ∀ y ∈ R, G.adj x y → SameEdge a b x y := by
  by_cases edge : ∃ a ∈ R, ∃ b ∈ R, G.adj a b
  · obtain ⟨a,ha,b,hb,ab⟩ := edge
    have unique {w x y : V} (hw : w ∈ R) (hx : x ∈ R) (hy : y ∈ R)
        (wx : G.adj w x) (wy : G.adj w y) : x = y :=
      Classical.byContradiction (fun ne => noFork ⟨w,hw,x,hx,y,hy,ne,wx,wy⟩)
    refine ⟨a,b,?_⟩
    intro x hx y hy xy
    by_cases xa : x = a
    · subst x; exact .inl ⟨rfl,unique ha hy hb xy ab⟩
    by_cases xb : x = b
    · subst x; exact .inr ⟨rfl,unique hb hy ha xy (G.symm ab)⟩
    have ne : a ≠ b := fun e => G.irr b (e ▸ ab)
    have nd : [x,a,b].Nodup := by simp [xa,xb,ne]
    have sub : [x,a,b] ⊆ R := by simp [List.cons_subset,hx,ha,hb]
    have member := exhaust nd sub (by simpa using cap) hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact False.elim (G.irr _ xy)
    · exact False.elim (xb (unique ha hx hb (G.symm xy) ab))
    · exact False.elim (xa (unique hb hx ha (G.symm xy) (G.symm ab)))
  · exact ⟨fallback,fallback,fun x hx y hy xy => False.elim (edge ⟨x,hx,y,hy,xy⟩)⟩

private theorem enough_degree {G : Graph V} {L : List V} (nd : L.Nodup) (size : L.length = 7)
    (diam : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ G.adj a b → ∃ w ∈ L, G.adj a w ∧ G.adj b w) :
    ∃ t ∈ L, 3 ≤ (nbrs G.adj L t).length := by
  apply Classical.byContradiction
  intro no
  have bound (t : V) (ht : t ∈ L) : (nbrs G.adj L t).length ≤ 2 :=
    Nat.le_of_not_gt (fun h => no ⟨t,ht,h⟩)
  obtain ⟨t,ht⟩ := List.length_pos_iff_exists_mem.mp (show 0 < L.length by omega)
  let A := nbrs G.adj L t
  let rest := fun a => select (nbrs G.adj L a) (· ≠ t)
  have one (a : V) (ha : a ∈ A) : (rest a).length ≤ 1 := by
    obtain ⟨inside,ta⟩ := mem_select.mp ha
    have keep : t ∈ nbrs G.adj L a := mem_select.mpr ⟨ht,G.symm ta⟩
    have count := select_omit_length (nd.sublist List.filter_sublist) keep
    have two := bound a inside
    change (rest a).length + 1 = (nbrs G.adj L a).length at count
    omega
  have cover : L ⊆ t :: (A ++ A.flatMap rest) := by
    intro x hx
    by_cases eq : x = t
    · exact List.mem_cons.mpr (.inl eq)
    by_cases near : G.adj t x
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_select.mpr ⟨hx,near⟩))
    obtain ⟨w,hw,tw,xw⟩ := diam t ht x hx (Ne.symm eq) near
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨w,mem_select.mpr ⟨hw,tw⟩,mem_select.mpr ⟨mem_select.mpr ⟨hx,G.symm xw⟩,eq⟩⟩))
  have paths := total_le (xs := A) one
  rw [total_const] at paths
  have count := nd.length_le_of_subset cover
  simp only [List.length_cons,List.length_append,List.length_flatMap] at count
  change L.length ≤ A.length + total A (fun a => (rest a).length) + 1 at count
  have two : A.length ≤ 2 := bound t ht
  omega

/-- Vertices of L outside the closed neighborhood of t. -/
private def linkRemainder (G : Graph V) (L : List V) (t : V) :=
  select (select L (fun x => ¬ G.adj t x)) (· ≠ t)

@[simp] private theorem mem_linkRemainder {G : Graph V} {L : List V} {t x : V} :
    x ∈ G.linkRemainder L t ↔ x ∈ L ∧ ¬ G.adj t x ∧ x ≠ t := by
  simp [linkRemainder,and_assoc]

private theorem neighbors_remainder_partition {G : Graph V} {L : List V} (nd : L.Nodup) {t : V} (ht : t ∈ L) :
    L.Perm (nbrs G.adj L t ++ (t :: G.linkRemainder L t)) := by
  have ndA : (nbrs G.adj L t).Nodup := nd.sublist List.filter_sublist
  have ndR : (G.linkRemainder L t).Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  have ndT := List.nodup_cons.mpr ⟨fun h => (mem_linkRemainder.mp h).2.2 rfl,ndR⟩
  apply (List.perm_ext_iff_of_nodup nd (List.nodup_append.mpr ⟨ndA,ndT,?_⟩)).mpr
  · intro x
    simp only [List.mem_append,List.mem_cons,mem_linkRemainder,nbrs,mem_select]
    by_cases eq : x = t
    · subst x; simp [ht]
    · by_cases near : G.adj t x <;> simp [eq,near]
  · rintro x hx _ hy rfl
    rcases List.mem_cons.mp hy with rfl | h
    · exact G.irr _ (mem_select.mp hx).2
    · exact (mem_linkRemainder.mp h).2.1 (mem_select.mp hx).2

/-- If the cut through the neighbors of t and the cut obtained by moving
the middle vertex of the path both fail, the middle vertex must have at
least two neighbors on the other side. -/
private theorem path_of_no_almost_cut {G : Graph V} {L : List V} {t : V} (nd : L.Nodup)
    (tf : G.TriangleFree) (blocked : ¬ G.AlmostCut L) (cap : (G.linkRemainder L t).length ≤ 3) :
    ∃ m p q, (G.linkRemainder L t).Perm [m,p,q] ∧ p ≠ q ∧ G.adj m p ∧ G.adj m q ∧
      2 ≤ (nbrs G.adj (nbrs G.adj L t) m).length := by
  let R := G.linkRemainder L t
  have memR {x} : x ∈ R ↔ x ∈ L ∧ ¬ G.adj t x ∧ x ≠ t := mem_linkRemainder
  have independent {x y : V} (tx : G.adj t x) (ty : G.adj t y) (xy : G.adj x y) : False :=
    tf ⟨tx,ty,xy⟩
  have fork : Fork G R := by
    apply Classical.byContradiction
    intro none
    obtain ⟨a,b,only⟩ := only_edge cap none t
    apply blocked
    refine ⟨G.adj t,a,b,?_⟩
    intro x hx y hy xy same
    by_cases tx : G.adj t x
    · exact False.elim (independent tx (same.mp tx) xy)
    have ty : ¬ G.adj t y := fun h => tx (same.mpr h)
    exact only x (memR.mpr ⟨hx,tx,fun e => ty (e ▸ xy)⟩)
      y (memR.mpr ⟨hy,ty,fun e => tx (e ▸ G.symm xy)⟩) xy
  obtain ⟨m,hm,p,hp,q,hq,pq,mp,mq⟩ := fork
  have ne₁ : m ≠ p := fun eq => G.irr p (eq ▸ mp)
  have ne₂ : m ≠ q := fun eq => G.irr q (eq ▸ mq)
  have triple : [m,p,q] ⊆ R := by simp [List.cons_subset,hm,hp,hq]
  have nd3 : [m,p,q].Nodup := by simp [ne₁,ne₂,pq]
  have cover := exhaust nd3 triple (by simpa using cap)
  have ndR : R.Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  refine ⟨m,p,q,(List.perm_ext_iff_of_nodup ndR nd3).mpr (fun _ => ⟨fun h => cover h,fun h => triple h⟩),
    pq,mp,mq,?_⟩
  apply Nat.le_of_not_gt
  intro few
  let hits := nbrs G.adj (nbrs G.adj L t) m
  change hits.length < 2 at few
  have one : ∃ s, ∀ x ∈ L, G.adj t x → G.adj m x → x = s := by
    by_cases has : ∃ s, s ∈ hits
    · obtain ⟨s,hs⟩ := has
      exact ⟨s,fun _ hx tx mx => of_short (xs := hits) (by omega)
        (mem_select.mpr ⟨mem_select.mpr ⟨hx,tx⟩,mx⟩) hs⟩
    · exact ⟨t,fun x hx tx mx => False.elim (has ⟨x,mem_select.mpr ⟨mem_select.mpr ⟨hx,tx⟩,mx⟩⟩)⟩
  have left {x y : V} (hx : x ∈ L) (hy : y ∈ L) (xy : G.adj x y)
      (tx : ¬ G.adj t x) (ty : ¬ G.adj t y) (xm : x ≠ m) (ym : y ≠ m) : False := by
    have ix := cover (memR.mpr ⟨hx,tx,fun e => ty (e ▸ xy)⟩)
    have iy := cover (memR.mpr ⟨hy,ty,fun e => tx (e ▸ G.symm xy)⟩)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ix iy
    rcases ix.resolve_left xm with rfl | rfl <;> rcases iy.resolve_left ym with rfl | rfl
    · exact G.irr _ xy
    · exact tf ⟨mp,mq,xy⟩
    · exact tf ⟨mq,mp,xy⟩
    · exact G.irr _ xy
  obtain ⟨s,only⟩ := one
  let side := fun x => G.adj t x ∨ x = m
  apply blocked
  refine ⟨side,m,s,?_⟩
  intro x hx y hy xy same
  by_cases sx : side x
  · have sy := same.mp sx
    rcases sx with tx | rfl <;> rcases sy with ty | rfl
    · exact False.elim (independent tx ty xy)
    · exact .inr ⟨only x hx tx (G.symm xy),rfl⟩
    · exact .inl ⟨rfl,only y hy ty xy⟩
    · exact False.elim (G.irr _ xy)
  · have sy : ¬ side y := fun h => sx (same.mpr h)
    exact False.elim (left hx hy xy (fun h => sx (.inl h)) (fun h => sy (.inl h))
      (fun h => sx (.inr h)) (fun h => sy (.inr h)))

private theorem almost_of_saturated {G : Graph V} {L : List V} (nd : L.Nodup) (size : L.length = 7)
    (tf : G.TriangleFree)
    (diam : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → ¬ G.adj a b → ∃ w ∈ L, G.adj a w ∧ G.adj b w) :
    G.AlmostCut L := by
  apply Classical.byContradiction
  intro blocked
  have pick : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length ∨
      (3 ≤ (nbrs G.adj L t).length ∧ ∀ z ∈ L, (nbrs G.adj L z).length ≤ 3) := by
    by_cases high : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length
    · obtain ⟨t,ht,deg⟩ := high
      exact ⟨t,ht,.inl deg⟩
    · obtain ⟨t,ht,deg⟩ := enough_degree nd size diam
      exact ⟨t,ht,.inr ⟨deg,fun z hz => Nat.le_of_not_gt (fun lt => high ⟨z,hz,lt⟩)⟩⟩
  obtain ⟨t,ht,deg⟩ := pick
  have partition := (neighbors_remainder_partition (G := G) nd ht).length_eq
  simp only [List.length_append,List.length_cons] at partition
  have small : (G.linkRemainder L t).length ≤ 3 := by rcases deg with h | ⟨h,_⟩ <;> omega
  obtain ⟨m,p,q,perm,pq,mp,mq,hits⟩ := path_of_no_almost_cut nd tf blocked small
  have three : (G.linkRemainder L t).length = 3 := perm.length_eq
  rcases deg with high | ⟨_,low⟩
  · omega
  have members : [m,p,q] ⊆ G.linkRemainder L t := perm.symm.subset
  have hm := mem_linkRemainder.mp (members (by simp : m ∈ [m,p,q]))
  have hp := mem_linkRemainder.mp (members (by simp : p ∈ [m,p,q]))
  have hq := mem_linkRemainder.mp (members (by simp : q ∈ [m,p,q]))
  let H := nbrs G.adj (nbrs G.adj L t) m
  have ndH : H.Nodup := (nd.sublist List.filter_sublist).sublist List.filter_sublist
  have off {x} (hx : ¬ G.adj t x) : x ∉ H := fun h => hx (mem_select.mp (mem_select.mp h).1).2
  have nd4 : (p :: q :: H).Nodup := by simp [pq,off hp.2.1,off hq.2.1,ndH]
  have sub : p :: q :: H ⊆ nbrs G.adj L m := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨hp.1,mp⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact mem_select.mpr ⟨hq.1,mq⟩
    exact mem_select.mpr ⟨(mem_select.mp (mem_select.mp hx).1).1,(mem_select.mp hx).2⟩
  have much := nd4.length_le_of_subset sub
  simp only [List.length_cons] at much
  have bound := low m hm.1
  change 2 ≤ H.length at hits
  omega

/-- Saturate the induced graph within these seven vertices. A saturated
triangle-free graph has a common neighbor for each missing edge. -/
private theorem almost_cut_seven (G : Graph (Fin n)) {L : List (Fin n)} (nd : L.Nodup) (size : L.length = 7)
    (tf : G.TriangleFree) (inside : ∀ {x y}, G.adj x y → x ∈ L ∧ y ∈ L) : G.AlmostCut L := by
  let ok := fun F : Graph (Fin n) => G.Sub F ∧ F.TriangleFree ∧
    ∀ ⦃x y⦄, F.adj x y → x ∈ L ∧ y ∈ L
  let cap := (pairs (List.finRange n) (List.finRange n)).length
  obtain ⟨F,hF,best⟩ := minimize ok (fun F => cap - F.edgeCount) (seed := G)
    ⟨fun ⦃_ _⦄ e => e,tf,fun ⦃_ _⦄ e => inside e⟩
  have diam (a : Fin n) (ha : a ∈ L) (b : Fin n) (hb : b ∈ L) (ne : a ≠ b) (miss : ¬ F.adj a b) :
      ∃ w ∈ L, F.adj a w ∧ F.adj b w := by
    apply Classical.byContradiction
    intro none
    have apart : ¬ ∃ w, F.adj a w ∧ F.adj b w :=
      fun ⟨w,aw,bw⟩ => none ⟨w,(hF.2.2 aw).2,aw,bw⟩
    let J := F.add a b ne
    have keep : ok J := by
      refine ⟨fun ⦃_ _⦄ h => .inl (hF.1 h),fun ⦃_ _ _⦄ tri => hF.2.1 (triangle_of_add ne apart tri),?_⟩
      intro x y h
      rcases h with old | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hF.2.2 old
      · exact ⟨ha,hb⟩
      · exact ⟨hb,ha⟩
    have more := edgeCount_lt (F := F) (G := J) (fun ⦃_ _⦄ e => .inl e) (.inr (.inl ⟨rfl,rfl⟩)) miss
    have bound : J.edgeCount ≤ cap := List.length_filter_le ..
    have opt := best J keep
    omega
  obtain ⟨side,a,b,cut⟩ := almost_of_saturated nd size hF.2.1 diam
  exact ⟨side,a,b,fun x hx y hy e same => cut x hx y hy (hF.1 e) same⟩

end
end Erdos151Global.Graph
end

section
/- The eight-vertex link bound from Exten298's EightRegularCore.md.
An eight-vertex triangle-free graph with no bipartition having at most
one internal edge has degree sum at most 24. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type}

/-- Count ordered adjacent pairs with their endpoints in A and B respectively. -/
private def incidences (G : Graph V) (A B : List V) :=
  total A (fun a => total B (fun b => flag (G.adj a b)))

private theorem incidences_comm (G : Graph V) (A B : List V) :
    incidences G A B = incidences G B A := by
  unfold incidences
  rw [total_swap]
  apply total_eq
  intro b _
  apply total_eq
  intro a _
  rw [show (G.adj a b) = (G.adj b a) from propext ⟨G.symm,G.symm⟩]

/-- Each edge across the partition contributes twice to the degree sum. -/
private theorem degree_sum_partition (G : Graph V) {L A B : List V} (part : L.Perm (A ++ B)) :
    total L (fun x => (nbrs G.adj L x).length) =
      incidences G A A + 2 * incidences G A B + incidences G B B := by
  have split (X Y Z : List V) : incidences G X (Y ++ Z) = incidences G X Y + incidences G X Z := by
    rw [incidences_comm G X (Y ++ Z),incidences_comm G X Y,incidences_comm G X Z]
    exact total_append ..
  have permute (X : List V) : incidences G L X = incidences G (A ++ B) X :=
    (part.map (fun a => total X (fun b => flag (G.adj a b)))).sum_nat
  calc
    _ = incidences G L L := total_eq (fun x _ => (total_flag L (G.adj x)).symm)
    _ = incidences G (A ++ B) L := permute L
    _ = incidences G L (A ++ B) := incidences_comm G _ _
    _ = incidences G (A ++ B) (A ++ B) := permute _
    _ = incidences G A (A ++ B) + incidences G B (A ++ B) := total_append ..
    _ = _ := by rw [split,split,incidences_comm G B A]; omega

private theorem no_internal_incidences {G : Graph V} {A : List V}
    (indep : G.Independent A) : incidences G A A = 0 := by
  have row (a : V) (ha : a ∈ A) : total A (fun b => flag (G.adj a b)) = 0 := by
    have zero := total_eq (xs := A) (f := fun b => flag (G.adj a b)) (g := fun _ => 0)
      (fun b hb => by simp [flag,indep a ha b hb])
    simpa only [total_const,Nat.mul_zero] using zero
  exact (total_eq row).trans (by simp [total_const])

/-- A member of A joined to the middle of the path misses both ends.
Each remaining member can meet at most the two ends. -/
private theorem path_cross_count {G : Graph V} {A : List V} {t m p q : V}
    (tf : G.TriangleFree) (neighbors : ∀ a ∈ A, G.adj t a) (mp : G.adj m p) (mq : G.adj m q) :
    incidences G A [t,m,p,q] + (nbrs G.adj A m).length ≤ A.length * 3 := by
  have row (a : V) (ha : a ∈ A) :
      total [t,m,p,q] (fun x => flag (G.adj a x)) + flag (G.adj m a) ≤ 3 := by
    have at' := G.symm (neighbors a ha)
    by_cases ma : G.adj m a
    · have ap : ¬ G.adj a p := fun e => tf ⟨ma,mp,e⟩
      have aq : ¬ G.adj a q := fun e => tf ⟨ma,mq,e⟩
      simp [flag,at',G.symm ma,ap,aq,ma]
    · have am : ¬ G.adj a m := fun e => ma (G.symm e)
      by_cases ap : G.adj a p <;> by_cases aq : G.adj a q <;> simp [flag,at',am,ap,aq,ma]
  have count := total_le (xs := A) row
  rw [total_add,total_flag,total_const] at count
  exact count

/-- The degree sum of an eight-vertex triangle-free graph whose every
bipartition leaves at least two internal edges is at most twenty-four. -/
private theorem degree_sum_le_twenty_four {G : Graph V} {L : List V} (nd : L.Nodup)
    (eight : L.length = 8) (tf : G.TriangleFree) (blocked : ¬ G.AlmostCut L) :
    total L (fun x => (nbrs G.adj L x).length) ≤ 24 := by
  by_cases high : ∃ t ∈ L, 4 ≤ (nbrs G.adj L t).length
  case neg =>
    have bound := total_le (xs := L) (f := fun x => (nbrs G.adj L x).length) (g := fun _ => 3)
      (fun x hx => Nat.le_of_not_gt (fun large => high ⟨x,hx,large⟩))
    simpa only [total_const,eight] using bound
  case pos =>
    obtain ⟨t,ht,high⟩ := high
    let A := nbrs G.adj L t
    have partition := neighbors_remainder_partition (G := G) nd ht
    have size := partition.length_eq
    simp only [List.length_append,List.length_cons] at size
    obtain ⟨m,p,q,path,_,mp,mq,hits⟩ := path_of_no_almost_cut nd tf blocked
      (show (G.linkRemainder L t).length ≤ 3 by omega)
    have three : (G.linkRemainder L t).length = 3 := path.length_eq
    have four : A.length = 4 := by change (nbrs G.adj L t).length = 4; omega
    have part : L.Perm (A ++ [t,m,p,q]) := partition.trans (List.Perm.append_left A (path.cons t))
    have inR := path.symm.subset
    have tm := (mem_linkRemainder.mp (inR (by simp : m ∈ [m,p,q]))).2.1
    have tp := (mem_linkRemainder.mp (inR (by simp : p ∈ [m,p,q]))).2.1
    have tq := (mem_linkRemainder.mp (inR (by simp : q ∈ [m,p,q]))).2.1
    have pq : ¬ G.adj p q := fun e => tf ⟨mp,mq,e⟩
    have reverse {x y : V} (no : ¬ G.adj x y) : ¬ G.adj y x := fun e => no (G.symm e)
    have internal : incidences G [t,m,p,q] [t,m,p,q] = 4 := by
      simp [incidences,flag,G.irr,tm,tp,tq,reverse tm,reverse tp,reverse tq,
        mp,mq,G.symm mp,G.symm mq,pq,reverse pq]
    have indep : G.Independent A := fun x hx y hy xy =>
      tf ⟨(mem_select.mp hx).2,(mem_select.mp hy).2,xy⟩
    have cross := path_cross_count (A := A) tf (fun _ h => (mem_select.mp h).2) mp mq
    change 2 ≤ (nbrs G.adj A m).length at hits
    have sum := degree_sum_partition G part
    rw [no_internal_incidences indep,internal] at sum
    omega

end
end Erdos151Global.Graph
end

section
/- The minimum-degree-eight theorem for a K4-free edge-minimal triangle-Ramsey
core, in the range needed by H3. The proof extends a coloring over a
vertex using the almost-bipartite seven-vertex link. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {V : Type} {n : Nat}

private def fromCover (G R B : Graph V) (tfR : R.TriangleFree) (tfB : B.TriangleFree)
    (edge : ∀ {x y}, G.adj x y ↔ R.adj x y ∨ B.adj x y) : G.Coloring := by
  let B' : Graph V := { adj := fun x y => B.adj x y ∧ ¬ R.adj x y
                        symm := fun h => ⟨B.symm h.1,fun r => h.2 (R.symm r)⟩
                        irr := fun x h => B.irr x h.1 }
  refine ⟨R,B',?_,fun r b => b.2 r,tfR,fun ⦃_ _ _⦄ tri => tfB ⟨tri.1.1,tri.2.1.1,tri.2.2.1⟩⟩
  intro x y
  refine edge.trans ⟨?_,fun h => h.elim Or.inl (fun b => .inr b.1)⟩
  intro h
  by_cases r : R.adj x y
  · exact .inl r
  · exact .inr ⟨h.resolve_left r,r⟩

private def attach (H G : Graph V) (v : V) (red : V → Prop) : Graph V where
  adj x y := H.adj x y ∨ (x = v ∧ G.adj v y ∧ red y) ∨ (y = v ∧ G.adj v x ∧ red x)
  symm := fun h => h.elim (fun e => .inl (H.symm e)) (fun e => .inr e.symm)
  irr x h := by
    rcases h with old | ⟨rfl,vx,_⟩ | ⟨rfl,vx,_⟩
    · exact H.irr x old
    · exact G.irr _ vx
    · exact G.irr _ vx

private theorem tf_attach {G H : Graph V} {v : V} {red : V → Prop} (tf : H.TriangleFree)
    (isolated : ∀ x, ¬ H.adj v x)
    (ok : ∀ {x y}, G.adj v x → G.adj v y → red x → red y → ¬ H.adj x y) :
    (attach H G v red).TriangleFree := by
  let F := attach H G v red
  have spoke {x} (h : F.adj v x) : G.adj v x ∧ red x := by
    rcases h with old | ⟨_,ok⟩ | ⟨_,vv,_⟩
    · exact False.elim (isolated _ old)
    · exact ok
    · exact False.elim (G.irr v vv)
  have old {x y} (xy : F.adj x y) (xv : x ≠ v) (yv : y ≠ v) : H.adj x y :=
    xy.resolve_right (fun h => h.elim (fun e => xv e.1) (fun e => yv e.1))
  have atV {x y} (vx : F.adj v x) (vy : F.adj v y) (xy : F.adj x y) : False :=
    ok (spoke vx).1 (spoke vy).1 (spoke vx).2 (spoke vy).2
      (old xy (fun e => F.irr v (e ▸ vx)) (fun e => F.irr v (e ▸ vy)))
  intro a b c tri
  obtain ⟨ab,ac,bc⟩ := tri
  by_cases av : a = v
  · subst a; exact atV ab ac bc
  by_cases bv : b = v
  · subst b; exact atV (F.symm ab) bc ac
  by_cases cv : c = v
  · subst c; exact atV (F.symm ac) (F.symm bc) ab
  exact tf ⟨old ab av bv,old ac av cv,old bc bv cv⟩

private theorem extend_over_cut {G : Graph V} {v : V}
    (col : (G.prune v (fun _ => True)).Coloring) (side : V → Prop) (a b : V)
    (cut : ∀ {x y}, G.adj v x → G.adj v y → G.adj x y →
      (side x ↔ side y) → SameEdge a b x y) : Nonempty G.Coloring := by
  classical
  let red := fun x => (side x ↔ side a) ↔ ¬ col.red.adj a b
  have parity {x y} (eq : red x ↔ red y) : side x ↔ side y := by
    change (((side x ↔ side a) ↔ ¬ col.red.adj a b) ↔ ((side y ↔ side a) ↔ ¬ col.red.adj a b)) at eq
    grind only
  have redOk {x y} (vx : G.adj v x) (vy : G.adj v y) (rx : red x) (ry : red y) (xy : col.red.adj x y) : False := by
    have eq := cut vx vy (col.edge.mpr (.inl xy)).1 (parity ⟨fun _ => ry,fun _ => rx⟩)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact rx.mp Iff.rfl xy
    · exact ry.mp Iff.rfl (col.red.symm xy)
  have blueOk {x y} (vx : G.adj v x) (vy : G.adj v y) (bx : ¬ red x) (by' : ¬ red y) (xy : col.blue.adj x y) : False := by
    have eq := cut vx vy (col.edge.mpr (.inr xy)).1
      (parity ⟨fun r => False.elim (bx r),fun r => False.elim (by' r)⟩)
    rcases eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bx ⟨fun _ r => col.disjoint r xy,fun _ => Iff.rfl⟩
    · exact by' ⟨fun _ r => col.disjoint r (col.blue.symm xy),fun _ => Iff.rfl⟩
  have oldIso {x} (edge : (G.prune v (fun _ => True)).adj v x) : False := edge.2.1 ⟨rfl,trivial⟩
  let R := attach col.red G v red
  let B := attach col.blue G v (fun x => ¬ red x)
  refine ⟨fromCover G R B (tf_attach col.redFree (fun _ h => oldIso (col.edge.mpr (.inl h))) redOk)
    (tf_attach col.blueFree (fun _ h => oldIso (col.edge.mpr (.inr h))) blueOk) ?_⟩
  intro x y
  constructor
  · intro xy
    by_cases xv : x = v
    · subst x
      by_cases h : red y
      · exact .inl (.inr (.inl ⟨rfl,xy,h⟩))
      · exact .inr (.inr (.inl ⟨rfl,xy,h⟩))
    by_cases yv : y = v
    · subst y
      by_cases h : red x
      · exact .inl (.inr (.inr ⟨rfl,G.symm xy,h⟩))
      · exact .inr (.inr (.inr ⟨rfl,G.symm xy,h⟩))
    have kept : (G.prune v (fun _ => True)).adj x y := ⟨xy,fun h => xv h.1,fun h => yv h.1⟩
    exact (col.edge.mp kept).elim (fun r => .inl (.inl r)) (fun b => .inr (.inl b))
  · rintro ((old | ⟨rfl,e,_⟩ | ⟨rfl,e,_⟩) | (old | ⟨rfl,e,_⟩ | ⟨rfl,e,_⟩))
    · exact (col.edge.mpr (.inl old)).1
    · exact e
    · exact G.symm e
    · exact (col.edge.mpr (.inr old)).1
    · exact e
    · exact G.symm e

/-- Edges of the graph induced by the neighbors of v, on the original vertex type. -/
private def link (G : Graph V) (v : V) : Graph V where
  adj x y := G.adj v x ∧ G.adj v y ∧ G.adj x y
  symm := fun h => ⟨h.2.1,h.1,G.symm h.2.2⟩
  irr x h := G.irr x h.2.2

private theorem triangleFree_link {G : Graph V} (four : G.FourFree) (v : V) : (G.link v).TriangleFree :=
  fun ⦃_ _ _⦄ tri => four tri.1.1 tri.1.2.1 tri.2.1.2.1 tri.1.2.2 tri.2.1.2.2 tri.2.2.2.2

/-- An almost-bipartite link would extend a coloring after deleting all spokes. -/
private theorem EdgeMinimal.no_almost_cut_link {G : Graph V} (minimal : G.EdgeMinimal) {v : V}
    (active : ∃ w, G.adj v w) {L : List V} (inL : ∀ {x}, G.adj v x → x ∈ L) :
    ¬ (G.link v).AlmostCut L := by
  rintro ⟨side,a,b,cut⟩
  obtain ⟨w,vw⟩ := active
  obtain ⟨col⟩ := minimal.2 (G.prune v (fun _ => True)) (fun ⦃_ _⦄ e => e.1)
    ⟨v,w,vw,fun e => e.2.1 ⟨rfl,trivial⟩⟩
  exact minimal.1 (extend_over_cut col side a b
    (fun vx vy xy same => cut _ (inL vx) _ (inL vy) ⟨vx,vy,xy⟩ same))

private theorem EdgeMinimal.degree_at_least_eight {G : Graph (Fin n)} (minimal : G.EdgeMinimal)
    (four : G.FourFree) (order : 7 ≤ n) {v : Fin n} (active : ∃ w, G.adj v w) :
    8 ≤ (nbrs G.adj (List.finRange n) v).length := by
  apply Nat.le_of_not_gt
  intro small
  let A := nbrs G.adj (List.finRange n) v
  change A.length < 8 at small
  let rest := select (List.finRange n) (fun x => ¬ G.adj v x)
  let L := A ++ rest.take (7 - A.length)
  have sizeA : A.length ≤ 7 := by omega
  have both := length_split (List.finRange n) (G.adj v)
  change A.length + rest.length = _ at both
  rw [List.length_finRange] at both
  have size : L.length = 7 := by
    simp only [L,List.length_append,List.length_take,Nat.min_eq_left (show 7-A.length ≤ rest.length by omega)]
    omega
  have ndA : A.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have ndRest : rest.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have nd : L.Nodup := List.nodup_append.mpr ⟨ndA,ndRest.sublist (List.take_sublist ..),by
    rintro x hx _ hy rfl
    exact (mem_select.mp (List.mem_of_mem_take hy)).2 (mem_select.mp hx).2⟩
  have inL {x} (vx : G.adj v x) : x ∈ L := List.mem_append_left _ (mem_select.mpr ⟨List.mem_finRange x,vx⟩)
  exact minimal.no_almost_cut_link active inL
    (almost_cut_seven (G.link v) nd size (triangleFree_link four v) (fun h => ⟨inL h.1,inL h.2.1⟩))

end
end Erdos151Global.Graph
end

section
/- The exceptional-center theorem applied to the actual center, links
and complement of an embedded Ramsey core. -/
namespace Erdos151Global.Graph
open Erdos151Threshold19 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151GraphRows (Bare)
noncomputable section
variable {n : Nat} {F C : Graph (Fin n)}

private def neighbors (G : Graph (Fin n)) (v : Fin n) := nbrs G.adj (List.finRange n) v
private def extras (F C : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => F.adj v x ∧ ¬ C.adj v x)
private def exterior (F : Graph (Fin n)) (v : Fin n) :=
  select (List.finRange n) (fun x => x ≠ v ∧ ¬ F.adj v x)
private def anchors (F C : Graph (Fin n)) (v : Fin n) := C.neighbors v ++ F.extras C v
private def world (F C : Graph (Fin n)) (v : Fin n) := v :: (F.anchors C v ++ F.exterior v)

@[simp] private theorem mem_neighbors {G : Graph (Fin n)} {v x : Fin n} :
    x ∈ G.neighbors v ↔ G.adj v x := by simp [neighbors,nbrs,List.mem_finRange]

@[simp] private theorem mem_extras {v x : Fin n} :
    x ∈ F.extras C v ↔ F.adj v x ∧ ¬ C.adj v x := by simp [extras,List.mem_finRange]

@[simp] private theorem mem_exterior {v x : Fin n} :
    x ∈ F.exterior v ↔ x ≠ v ∧ ¬ F.adj v x := by simp [exterior,List.mem_finRange]

private theorem mem_anchors (sub : C.Sub F) {v x : Fin n} : x ∈ F.anchors C v ↔ F.adj v x := by
  simp only [anchors,List.mem_append,mem_neighbors,mem_extras]
  exact ⟨fun h => h.elim (fun e => sub e) And.left,fun e => by
    by_cases c : C.adj v x
    · exact .inl c
    · exact .inr ⟨e,c⟩⟩

private theorem world_covers (sub : C.Sub F) (v x : Fin n) : x ∈ F.world C v := by
  by_cases eq : x = v
  · simp [world,eq]
  by_cases adj : F.adj v x
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ ((mem_anchors sub).mpr adj))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_exterior.mpr ⟨eq,adj⟩))

private theorem world_nodup (sub : C.Sub F) (v : Fin n) : (F.world C v).Nodup := by
  have core : (C.neighbors v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have extra : (F.extras C v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have out : (F.exterior v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have split : (F.anchors C v).Nodup := List.nodup_append.mpr ⟨core,extra,by
    rintro x hx _ hy rfl
    exact (mem_extras.mp hy).2 (mem_neighbors.mp hx)⟩
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_append.mpr ⟨split,out,?_⟩⟩
  · intro hv
    rcases List.mem_append.mp hv with h | h
    · exact F.irr v ((mem_anchors sub).mp h)
    · exact (mem_exterior.mp h).1 rfl
  · rintro x hx _ hy rfl
    exact (mem_exterior.mp hy).2 ((mem_anchors sub).mp hx)

private theorem world_order (sub : C.Sub F) (v : Fin n) : (F.world C v).length = n := by
  have upper := (world_nodup sub v).length_le_of_subset (fun x _ => List.mem_finRange x)
  have lower := (List.nodup_finRange n).length_le_of_subset (fun x _ => world_covers sub v x)
  simp only [List.length_finRange] at upper lower
  omega

/-- Each edge of the core link is counted once using the order on its endpoints. -/
private def linkEdges (C : Graph (Fin n)) (v : Fin n) :=
  total (C.neighbors v) (fun a => (select (C.neighbors v) (fun b => a < b ∧ C.adj a b)).length)

private theorem link_double_count (C : Graph (Fin n)) (v : Fin n) :
    2 * C.linkEdges v = total (C.neighbors v) (fun a => (nbrs C.adj (C.neighbors v) a).length) := by
  let ns := C.neighbors v
  let up := fun (a b : Fin n) => flag (a < b ∧ C.adj a b)
  have split (a b : Fin n) : flag (C.adj a b) = up a b + up b a := by
    by_cases e : C.adj a b
    · have ne : a ≠ b := fun eq => C.irr b (eq ▸ e)
      by_cases lt : a < b
      · simp [up,flag,e,lt,show ¬ b < a by omega]
      · simp [up,flag,e,C.symm e,lt,show b < a by omega]
    · have back : ¬ C.adj b a := fun h => e (C.symm h)
      simp [up,flag,e,back]
  have row (a : Fin n) : (nbrs C.adj ns a).length = total ns (up a) + total ns (fun b => up b a) := by
    rw [← total_add]
    exact (total_flag ns (C.adj a)).symm.trans (total_eq (fun b _ => split a b))
  have count := total_eq (xs := ns) (fun a _ => row a)
  rw [total_add,total_swap ns ns (fun a b => up b a)] at count
  have oriented : C.linkEdges v = total ns (fun a => total ns (up a)) :=
    total_eq (fun a _ => (total_flag ns (fun b => a < b ∧ C.adj a b)).symm)
  change 2 * C.linkEdges v = total ns (fun a => (nbrs C.adj ns a).length)
  rw [oriented,Nat.two_mul]
  exact count.symm

/-- At a degree-eight vertex of a K4-free edge-minimal Ramsey core, the
eight core neighbors span at most twelve unordered core edges. -/
private theorem EdgeMinimal.link_edges_le_twelve (minimal : C.EdgeMinimal) (four : C.FourFree)
    {v : Fin n} (eight : (C.neighbors v).length = 8) : C.linkEdges v ≤ 12 := by
  let L := C.neighbors v
  have nd : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  obtain ⟨w,hw⟩ := List.length_pos_iff_exists_mem.mp (show 0 < (C.neighbors v).length by omega)
  have blocked : ¬ (C.link v).AlmostCut L :=
    minimal.no_almost_cut_link ⟨w,mem_neighbors.mp hw⟩ (fun e => mem_neighbors.mpr e)
  have bound := degree_sum_le_twenty_four nd eight (triangleFree_link four v) blocked
  have same (a : Fin n) (ha : a ∈ L) : nbrs (C.link v).adj L a = nbrs C.adj L a := by
    apply List.filter_congr
    intro b hb
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun e => e.2.2,fun e => ⟨mem_neighbors.mp ha,mem_neighbors.mp hb,e⟩⟩
  have degrees := total_eq (xs := L) (fun a ha => congrArg List.length (same a ha))
  have twice := link_double_count C v
  change 2 * C.linkEdges v = total L (fun a => (nbrs C.adj L a).length) at twice
  change total L (fun a => (nbrs (C.link v).adj L a).length) ≤ 24 at bound
  omega

private def centerData (F C : Graph (Fin n)) (v : Fin n) : Center :=
  ⟨(C.neighbors v).length,(F.anchors C v).length,C.linkEdges v⟩

private theorem link_le_host (sub : C.Sub F) (v : Fin n) :
    2 * C.linkEdges v ≤ total (F.anchors C v) (fun a => (nbrs F.adj (F.anchors C v) a).length) := by
  rw [link_double_count]
  have row (a : Fin n) : (nbrs C.adj (C.neighbors v) a).length ≤ (nbrs F.adj (F.anchors C v) a).length := by
    have nd : (C.neighbors v).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
    apply (nd.sublist List.filter_sublist).length_le_of_subset
    intro b hb
    obtain ⟨inCore,ab⟩ := mem_select.mp hb
    exact mem_select.mpr ⟨List.mem_append_left _ inCore,sub ab⟩
  have rows := total_le (xs := C.neighbors v) (fun a _ => row a)
  change _ ≤ total (C.neighbors v ++ F.extras C v) _
  rw [total_append]
  omega

private theorem core_edges_nonbare (sub : C.Sub F) (minimal : C.EdgeMinimal) {a b : Fin n} (ab : C.adj a b) :
    ¬ Bare F.adj a b := by
  obtain ⟨z,_,_,⟨az,bz⟩,_⟩ := minimal.two_triangles ab
  exact fun bare => bare.2 ⟨z,sub az,sub bz⟩

private def CoreMinEight (C : Graph (Fin n)) :=
  ∀ v, (∃ w, C.adj v w) → 8 ≤ (C.neighbors v).length

private theorem sub_four (sub : C.Sub F) (four : F.FourFree) : C.FourFree := by
  intro a b c d ab ac ad bc bd cd
  exact four (sub ab) (sub ac) (sub ad) (sub bc) (sub bd) (sub cd)

private theorem local_nonbare (sub : C.Sub F) (minimal : C.EdgeMinimal) (v s : Fin n) :
    (C.neighbors s).length ≤ nonbareDegree F.adj (F.world C v) s := by
  have nd : (C.neighbors s).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  apply nd.length_le_of_subset
  intro x hx
  have e := mem_neighbors.mp hx
  exact mem_select.mpr ⟨world_covers sub v x,sub e,core_edges_nonbare sub minimal e⟩

private theorem local_kinds (sub : C.Sub F) (kinds : F.HostKinds) (v x : Fin n) :
    Pure F.adj x ∨ 5 ≤ nonbareDegree F.adj (F.world C v) x := by
  rcases kinds x with pure | five
  · exact .inl pure
  · apply Or.inr
    apply Nat.le_trans five
    have nd : (F.TriangleNeighbors x).Nodup := (List.nodup_finRange n).sublist List.filter_sublist
    exact nd.length_le_of_subset (fun z hz => mem_select.mpr ⟨world_covers sub v z,(mem_select.mp hz).2⟩)


private structure ReducedCore19 (F C : Graph (Fin n)) : Prop where
  four : F.FourFree
  bad : ¬ F.HasSafe 19
  radius : F.DiameterTwo
  kinds : F.HostKinds
  sub : C.Sub F
  minimal : C.EdgeMinimal

private theorem exists_reduced_core19 (threshold : RamseyThreshold n 19)
    (G : Graph (Fin n)) (four : G.FourFree) (bad : ¬ G.HasSafe 19) :
    ∃ F C : Graph (Fin n), ReducedCore19 F C := by
  obtain ⟨F,h4,hbad,radius,kinds⟩ := exists_selected_host G four bad
  obtain ⟨C,sub,minimal⟩ := exists_minimal_core F (ramsey_of_counterexample F threshold hbad)
  exact ⟨F,C,h4,hbad,radius,kinds,sub,minimal⟩

private theorem ReducedCore19.min_eight (h : ReducedCore19 F C) (order : 7 ≤ n) : C.CoreMinEight :=
  fun _ hv => h.minimal.degree_at_least_eight (sub_four h.sub h.four) order hv

private theorem ReducedCore19.eight_link (h : ReducedCore19 F C) {v : Fin n}
    (eight : (C.neighbors v).length = 8) : C.linkEdges v ≤ 12 :=
  h.minimal.link_edges_le_twelve (sub_four h.sub h.four) eight

private theorem ReducedCore19.degree_bound (h : ReducedCore19 F C) (v : Fin n) :
    (F.anchors C v).length ≤ 18 := by
  have G := neighborhood_under_no_nineteen (E := F.adj) F.symm F.irr (fun e => h.four e)
    (world_nodup h.sub v) (fun _ hx => F.symm ((mem_anchors h.sub).mp hx)) h.bad
  exact G.cap _ G.distinct G.safe

private def activeVertices (C : Graph (Fin n)) :=
  select (List.finRange n) (fun v => ∃ w, C.adj v w)

private def centers (F C : Graph (Fin n)) := (C.activeVertices).map (F.centerData C)

private structure CoreBounds19 (F C : Graph (Fin n)) : Prop where
  rank : total C.activeVertices (fun v => 3 * (C.neighbors v).length) ≤
    total C.activeVertices (fun v => 2 * C.linkEdges v)
  notRegular : ∃ v ∈ C.activeVertices, (C.neighbors v).length ≠ 8
  pivot : ∀ v ∈ C.activeVertices, 9 ≤ (F.anchors C v).length →
    2 * C.linkEdges v + 7 * (C.neighbors v).length + 4 * (n - 1 - (F.anchors C v).length) ≤
    34 * (F.anchors C v).length + allowance19 (F.anchors C v).length

private theorem safe_nineteen_of_core_bounds (order : 159 ≤ n) (threshold : RamseyThreshold n 19)
    (counts : ∀ F C : Graph (Fin n), ReducedCore19 F C → CoreBounds19 F C)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 19 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨F,C,h⟩ := exists_reduced_core19 threshold G four bad
  have H := counts F C h
  apply centerContradiction (F.centers C)
  · simpa only [centers,List.map_map,Function.comp_def,centerData,total] using H.rank
  · obtain ⟨v,hv,other⟩ := H.notRegular
    exact ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,other⟩
  · intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    apply centerBound19 _ order (h.min_eight (by omega) v (mem_select.mp hv).2) _ (h.degree_bound v)
      (fun eight => h.eight_link eight) (H.pivot v hv)
    simp [centerData,anchors]

end
end Erdos151Global.Graph
end

section
/- Integer elimination for the triangle-by-edge incidence equations.
A homogeneous system with fewer equations than unknowns has a nonzero
integer solution. The proof eliminates one variable without division. -/
namespace Erdos151Incidence

private def dot {V : Type} (xs : List V) (a w : V → Int) : Int :=
  (xs.map (fun x => a x * w x)).sum

private theorem dot_elim {V : Type} (xs : List V) (a b w : V → Int) (p q : Int) :
    dot xs (fun x => p * b x - q * a x) w = p * dot xs b w - q * dot xs a w := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    change (p * b x - q * a x) * w x + dot xs (fun z => p * b z - q * a z) w =
      p * (b x * w x + dot xs b w) - q * (a x * w x + dot xs a w)
    rw [ih]
    grind only

private theorem dot_scaled {V : Type} (xs : List V) (a b w : V → Int) (p : Int)
    (h : ∀ x ∈ xs, b x = p * w x) : dot xs a b = p * dot xs a w := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    change a x * b x + dot xs a b = p * (a x * w x + dot xs a w)
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    grind only

private theorem sum_perm {l m : List Int} (p : l.Perm m) : l.sum = m.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ a b => exact a.trans b

private theorem kernel_of_fewer {V : Type} (xs : List V) (nd : xs.Nodup) (rows : List (V → Int))
    (short : rows.length < xs.length) :
    ∃ w : V → Int, (∃ x ∈ xs, w x ≠ 0) ∧ ∀ a ∈ rows, dot xs a w = 0 := by
  classical
  generalize lenEq : rows.length = k
  induction k generalizing xs rows with
  | zero =>
    have empty := List.length_eq_zero_iff.mp lenEq
    subst rows
    obtain ⟨x,mem⟩ := List.length_pos_iff_exists_mem.mp short
    exact ⟨fun _ => 1,⟨x,mem,by simp⟩,by simp⟩
  | succ k ih =>
    obtain ⟨a,rows,rfl⟩ := List.exists_cons_of_ne_nil (show rows ≠ [] by rintro rfl; simp at lenEq)
    have sizeRows : rows.length = k := by simpa using lenEq
    by_cases pivot : ∃ x ∈ xs, a x ≠ 0
    · obtain ⟨x,mem,nonzero⟩ := pivot
      let rest := xs.erase x
      have perm : xs.Perm (x :: rest) := List.perm_cons_erase mem
      have clean := List.nodup_cons.mp (perm.nodup_iff.mp nd)
      let eliminate := fun (b : V → Int) y => a x * b y - b x * a y
      have size := perm.length_eq
      simp only [List.length_cons] at size short
      obtain ⟨w,⟨y,hy,wy⟩,zero⟩ := ih rest clean.2 (rows.map eliminate)
        (by simp; omega) (by simpa using sizeRows)
      let w' := fun z => if z = x then -(dot rest a w) else a x * w z
      have outside : ∀ z ∈ rest, w' z = a x * w z := fun z hz => by
        have ne : z ≠ x := fun eq => clean.1 (eq ▸ hz)
        simp [w',ne]
      refine ⟨w',⟨y,perm.symm.subset (by simp [hy]),?_⟩,?_⟩
      · rw [outside y hy]
        exact Int.mul_ne_zero nonzero wy
      · intro b hb
        have order := sum_perm (perm.map (fun z => b z * w' z))
        change dot xs b w' = b x * w' x + dot rest b w' at order
        rw [order,dot_scaled rest b w' w (a x) outside,show w' x = -(dot rest a w) by simp [w']]
        rcases List.mem_cons.mp hb with rfl | tail
        · grind only
        · have h := zero (eliminate b) (List.mem_map.mpr ⟨b,tail,rfl⟩)
          change dot rest (fun z => a x * b z - b x * a z) w = 0 at h
          rw [dot_elim] at h
          grind only
    · obtain ⟨w,pos,zero⟩ := ih xs nd rows (by simp at short; omega) sizeRows
      refine ⟨w,pos,?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | tail
      · have allZero : ∀ x ∈ xs, b x * w x = 0 := fun x hx => by
          rw [show b x = 0 from Classical.byContradiction (fun n => pivot ⟨x,hx,n⟩), Int.zero_mul]
        unfold dot
        rw [List.map_congr_left (g := fun _ => (0 : Int)) allZero]
        simp [List.map_const']
      · exact zero b tail

end Erdos151Incidence
end

section
/- The triangle incidence inequality for a finite edge-minimal Ramsey graph.
Edges and triangles appear once, in increasing vertex order. -/
namespace Erdos151Global.Graph
open Erdos151PivotLoss Erdos151MarkerExchange Erdos151Incidence
noncomputable section
variable {n : Nat} {C : Graph (Fin n)}

private abbrev EdgeKey (n : Nat) := Fin n × Fin n
private abbrev TriKey (n : Nat) := Fin n × Fin n × Fin n

private def key (a b : Fin n) : EdgeKey n := if a < b then (a,b) else (b,a)
private theorem key_comm (a b : Fin n) : key a b = key b a := by
  by_cases eq : a = b
  · subst b; rfl
  · by_cases lt : a < b <;> simp [key,lt,show (b < a) = (¬ a < b) by apply propext; omega]
private theorem key_lt {a b : Fin n} (h : a < b) : key a b = (a,b) := by
  simp [key,h]

private def edgeKeys (C : Graph (Fin n)) :=
  select (pairs (List.finRange n) (List.finRange n)) (fun e => e.1 < e.2 ∧ C.adj e.1 e.2)
private def triKeys (C : Graph (Fin n)) :=
  let vs := List.finRange n
  select (pairs vs (pairs vs vs)) (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ C.Triangle t.1 t.2.1 t.2.2)

@[simp] private theorem edgeKeys_mem {a b : Fin n} : (a,b) ∈ C.edgeKeys ↔ a < b ∧ C.adj a b :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨mem_pairs (List.mem_finRange a) (List.mem_finRange b),h⟩⟩

@[simp] private theorem triKeys_mem {a b c : Fin n} : (a,b,c) ∈ C.triKeys ↔ a < b ∧ b < c ∧ C.Triangle a b c :=
  ⟨fun h => (mem_select.mp h).2,fun h => mem_select.mpr ⟨mem_pairs (List.mem_finRange a)
    (mem_pairs (List.mem_finRange b) (List.mem_finRange c)),h⟩⟩

private theorem pairs_nodup {V W : Type} {xs : List V} {ys : List W} (a : xs.Nodup) (b : ys.Nodup) :
    (pairs xs ys).Nodup := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    have clean := List.nodup_cons.mp a
    apply List.nodup_append.mpr
    refine ⟨?_,ih clean.2,?_⟩
    · refine List.Nodup.map (f := fun y => (x, y)) ?_ b
      intro a c eq
      exact (Prod.mk.inj eq).2
    · rintro _ ha _ hb rfl
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨z,hz,other⟩ := List.mem_flatMap.mp hb
      obtain ⟨_,_,eq⟩ := List.mem_map.mp other
      exact clean.1 ((Prod.mk.inj eq).1 ▸ hz)

private theorem edgeKeys_nodup (C : Graph (Fin n)) : C.edgeKeys.Nodup :=
  (pairs_nodup (List.nodup_finRange n) (List.nodup_finRange n)).sublist List.filter_sublist

private theorem total_pairs {V W : Type} (xs : List V) (ys : List W) (f : V × W → Nat) :
    total (pairs xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (ys.map (fun y => (x,y)) ++ pairs xs ys) f =
      total ys (fun y => f (x,y)) + total xs (fun z => total ys (fun y => f (z,y)))
    rw [total_append,ih]
    simp [total,List.map_map,Function.comp_def]

private theorem select_weight {V : Type} (xs : List V) (P : V → Prop) (f : V → Nat) :
    total (select xs P) f = total xs (fun x => @ite Nat (P x) (Classical.propDecidable _) (f x) 0) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases hx : P x <;> simp [select,hx] at * <;> omega

private def pairSum (f : Fin n → Fin n → Nat) := total (List.finRange n) fun a => total (List.finRange n) (f a)
private def tripleSum (f : Fin n → Fin n → Fin n → Nat) := total (List.finRange n) fun a => pairSum (f a)

private theorem pair_symm (f : Fin n → Fin n → Nat) : pairSum (fun a b => f b a) = pairSum f := total_swap ..
private theorem triple_12 (f : Fin n → Fin n → Fin n → Nat) : tripleSum (fun a b c => f b a c) = tripleSum f :=
  total_swap _ _ (fun a b => total (List.finRange n) (f b a))
private theorem triple_23 (f : Fin n → Fin n → Fin n → Nat) : tripleSum (fun a b c => f a c b) = tripleSum f :=
  total_eq (fun a _ => pair_symm (f a))
private theorem pair_add (f g : Fin n → Fin n → Nat) :
    pairSum (fun a b => f a b + g a b) = pairSum f + pairSum g := by
  unfold pairSum; simp only [total_add]
private theorem triple_add (f g : Fin n → Fin n → Fin n → Nat) :
    tripleSum (fun a b c => f a b c + g a b c) = tripleSum f + tripleSum g := by
  unfold tripleSum; simp only [pair_add,total_add]

private theorem count_degrees (C : Graph (Fin n)) :
    total C.activeVertices (fun v => (C.neighbors v).length) = 2 * C.edgeKeys.length := by
  let vs := List.finRange n
  let f := fun (a b : Fin n) => flag (a < b ∧ C.adj a b)
  have count : C.edgeKeys.length = pairSum f := (total_flag ..).symm.trans (total_pairs vs vs _)
  have h (a b : Fin n) : flag (C.adj a b) = f a b + f b a := by
    by_cases ab : C.adj a b
    · have ne : a ≠ b := fun e => C.irr b (e ▸ ab)
      by_cases lt : a < b <;> simp [f,flag,ab,C.symm ab,lt,show (b < a) = (¬ a < b) by apply propext; omega]
    · have ba : ¬ C.adj b a := fun e => ab (C.symm e)
      simp [f,flag,ab,ba]
  have active := total_select vs (fun a => ∃ w, C.adj a w) (fun a => (C.neighbors a).length)
    (fun a _ no => List.length_eq_zero_iff.mpr (List.eq_nil_iff_forall_not_mem.mpr (fun b hb => no ⟨b,mem_neighbors.mp hb⟩)))
  change total vs _ = total C.activeVertices _ at active
  rw [←active,count,Nat.two_mul]
  calc
    _ = pairSum (fun a b => f a b + f b a) := total_eq (fun a _ =>
      (total_flag vs (C.adj a)).symm.trans (total_eq (fun b _ => h a b)))
    _ = _ := by rw [pair_add,pair_symm]

private theorem count_links (C : Graph (Fin n)) :
    total C.activeVertices C.linkEdges = 3 * C.triKeys.length := by
  classical
  let vs := List.finRange n
  let f := fun (a b c : Fin n) => flag (a < b ∧ b < c ∧ C.Triangle a b c)
  have cnt : C.triKeys.length = tripleSum f := by
    rw [triKeys,←total_flag,total_pairs]
    exact total_eq (fun a _ => total_pairs vs vs _)
  have row (v : Fin n) : C.linkEdges v = pairSum (fun a b => flag (a < b ∧ C.Triangle v a b)) := by
    unfold linkEdges neighbors nbrs pairSum
    rw [select_weight]
    apply total_eq
    intro a _
    rw [←total_flag,select_weight]
    by_cases va : C.adj v a
    · simp only [va,ite_true]
      apply total_eq; intro b _
      by_cases vb : C.adj v b <;> simp [flag,Triangle,va,vb,and_comm]
    · simp [va,flag,Triangle,total_const]
  have split (v a b : Fin n) : flag (a < b ∧ C.Triangle v a b) = f v a b + f a v b + f a b v := by
    by_cases tri : C.Triangle v a b
    · obtain ⟨va,vb,ab⟩ := tri
      have ne₁ : v ≠ a := fun e => C.irr a (e ▸ va)
      have ne₂ : v ≠ b := fun e => C.irr b (e ▸ vb)
      simp only [f,Triangle,va,vb,ab,C.symm va,C.symm vb,and_true,flag]
      split <;> split <;> split <;> split <;> omega
    · have t₁ : ¬ C.Triangle a v b := fun t => tri ⟨C.symm t.1,t.2.2,t.2.1⟩
      have t₂ : ¬ C.Triangle a b v := fun t => tri ⟨C.symm t.2.1,C.symm t.2.2,t.1⟩
      simp [f,flag,tri,t₁,t₂]
  have active := total_select vs (fun a => ∃ w, C.adj a w) C.linkEdges (fun a _ no => by
    have empty : C.neighbors a = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b hb => no ⟨b,mem_neighbors.mp hb⟩)
    simp [linkEdges,empty])
  change total vs _ = total C.activeVertices _ at active
  rw [←active,cnt]
  calc
    _ = tripleSum (fun v a b => f v a b + f a v b + f a b v) :=
      total_eq (fun v _ => (row v).trans (total_eq (fun a _ => total_eq (fun b _ => split v a b))))
    _ = _ := by
      rw [triple_add,triple_add,triple_12 f,
        triple_12 (fun a b c => f a c b),triple_23 f]
      omega

/-- A symmetric Boolean color on edges gives a Ramsey coloring if every triangle is mixed. -/
private theorem coloring_of_bits {V : Type} (G : Graph V) (color : V → V → Bool)
    (flip : ∀ a b, color a b = color b a)
    (mixed : ∀ {a b c}, G.Triangle a b c → color a b = color a c → color a b ≠ color b c) :
    Nonempty G.Coloring := by
  let part (q : Bool) : Graph V := {
    adj := fun a b => G.adj a b ∧ color a b = q
    symm := fun {a b} h => ⟨G.symm h.1,(flip b a).trans h.2⟩
    irr := fun a h => G.irr a h.1 }
  have tf (q : Bool) : (part q).TriangleFree := fun ⦃_ _ _⦄ ⟨h,k,l⟩ =>
    mixed ⟨h.1,k.1,l.1⟩ (h.2.trans k.2.symm) (h.2.trans l.2.symm)
  refine ⟨part true,part false,?_,fun r b => Bool.noConfusion (r.2.symm.trans b.2),tf _,tf _⟩
  intro x y
  exact ⟨fun e => by cases h : color x y <;> simp [part,e,h],fun h => h.elim And.left And.left⟩

private theorem EdgeMinimal.zero_weights (minimal : C.EdgeMinimal) (w : EdgeKey n → Int)
    (zero : ∀ {a b c}, C.Triangle a b c → w (key a b) + w (key a c) + w (key b c) = 0)
    {a b : Fin n} (ab : C.adj a b) : w (key a b) = 0 := by
  classical
  apply Classical.byContradiction
  intro nonzero
  let val := fun a b => w (key a b)
  have flip (x y : Fin n) : val x y = val y x := congrArg w (key_comm x y)
  let F : Graph (Fin n) := {
    adj := fun x y => C.adj x y ∧ val x y = 0
    symm := fun {x y} h => ⟨C.symm h.1,(flip y x).trans h.2⟩
    irr := fun x h => C.irr x h.1 }
  obtain ⟨col⟩ := minimal.2 F (fun ⦃_ _⦄ h => h.1) ⟨a,b,ab,fun h => nonzero h.2⟩
  let color := fun x y => decide (0 < val x y ∨ (val x y = 0 ∧ col.red.adj x y))
  apply minimal.1 (coloring_of_bits C color ?_ ?_)
  · intro x y
    simp only [color,flip x y,show col.red.adj x y = col.red.adj y x from propext ⟨col.red.symm,col.red.symm⟩]
  · intro x y z tri eq₁ eq₂
    have sum := zero tri
    change val x y + val x z + val y z = 0 at sum
    by_cases red : color x y = true
    · have get {i j} (h : color i j = true) : 0 < val i j ∨ (val i j = 0 ∧ col.red.adj i j) := of_decide_eq_true h
      have p := get red
      have q := get (eq₁ ▸ red)
      have r := get (eq₂ ▸ red)
      exact col.redFree ⟨(p.resolve_left (by omega)).2,(q.resolve_left (by omega)).2,(r.resolve_left (by omega)).2⟩
    · have get {i j} (h : color i j ≠ true) : val i j ≤ 0 ∧ (val i j = 0 → ¬ col.red.adj i j) := by
        have no : ¬ (0 < val i j ∨ (val i j = 0 ∧ col.red.adj i j)) := fun yes => h (decide_eq_true yes)
        exact ⟨by omega,fun eq e => no (.inr ⟨eq,e⟩)⟩
      have p := get red
      have q := get (eq₁ ▸ red)
      have r := get (eq₂ ▸ red)
      have blue {i j} (e : C.adj i j) (eq : val i j = 0) (nr : val i j = 0 → ¬ col.red.adj i j) :=
        (col.edge.mp (show F.adj i j from ⟨e,eq⟩)).resolve_left (nr eq)
      exact col.blueFree ⟨blue tri.1 (by omega) p.2,blue tri.2.1 (by omega) q.2,blue tri.2.2 (by omega) r.2⟩

private def indicator {V : Type} [DecidableEq V] (x y : V) : Int := if y = x then 1 else 0

private theorem dot_unit {V : Type} [DecidableEq V] (xs : List V) (nd : xs.Nodup) (x : V) (w : V → Int) :
    dot xs (indicator x) w = if x ∈ xs then w x else 0 := by
  induction xs with
  | nil => simp [dot]
  | cons y ys ih =>
    obtain ⟨outside,tail⟩ := List.nodup_cons.mp nd
    change indicator x y * w y + dot ys (indicator x) w = _
    rw [ih tail]
    by_cases eq : y = x
    · subst y; simp [indicator,outside]
    · by_cases mem : x ∈ ys <;> simp [indicator,eq,Ne.symm eq,mem]

private def incidence (t : TriKey n) (e : EdgeKey n) : Int :=
  indicator (t.1,t.2.1) e + indicator (t.1,t.2.2) e + indicator (t.2.1,t.2.2) e

private theorem dot_add {V : Type} (xs : List V) (a b w : V → Int) :
    dot xs (fun x => a x + b x) w = dot xs a w + dot xs b w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (a x + b x) * w x + dot xs (fun y => a y + b y) w =
      (a x * w x + dot xs a w) + (b x * w x + dot xs b w)
    rw [ih]; grind only

private theorem triangle_row {a b c : Fin n} (h : (a,b,c) ∈ C.triKeys) (w : EdgeKey n → Int) :
    dot C.edgeKeys (incidence (a,b,c)) w = w (key a b) + w (key a c) + w (key b c) := by
  obtain ⟨lt,gt,ab,ac,bc⟩ := triKeys_mem.mp h
  have outer : a < c := by omega
  change dot C.edgeKeys (fun e => indicator (a,b) e + indicator (a,c) e + indicator (b,c) e) w = _
  rw [dot_add,dot_add]
  simp [dot_unit _ (edgeKeys_nodup C),lt,gt,outer,ab,ac,bc,key_lt]

/-- Full column rank, expressed without a choice of coefficient field. -/
private theorem EdgeMinimal.trivial_kernel (minimal : C.EdgeMinimal) (w : EdgeKey n → Int)
    (zero : ∀ t ∈ C.triKeys, dot C.edgeKeys (incidence t) w = 0) :
    ∀ e ∈ C.edgeKeys, w e = 0 := by
  have inc (a b c : Fin n) (ab : a < b) (bc : b < c) (t : C.Triangle a b c) :=
    (triangle_row (triKeys_mem.mpr ⟨ab,bc,t⟩) w).symm.trans (zero _ (triKeys_mem.mpr ⟨ab,bc,t⟩))
  have full {a b c : Fin n} (t : C.Triangle a b c) : w (key a b) + w (key a c) + w (key b c) = 0 := by
    obtain ⟨ab,ac,bc⟩ := t
    have ne {i j} (h : C.adj i j) : i ≠ j := fun e => C.irr j (e ▸ h)
    have := ne ab; have := ne ac; have := ne bc
    have perm : (a < b ∧ b < c) ∨ (a < c ∧ c < b) ∨ (b < a ∧ a < c) ∨ (b < c ∧ c < a)
        ∨ (c < a ∧ a < b) ∨ (c < b ∧ b < a) := by omega
    have kab := key_comm a b; have kac := key_comm a c; have kbc := key_comm b c
    rcases perm with h|h|h|h|h|h
    · exact inc _ _ _ h.1 h.2 ⟨ab,ac,bc⟩
    · have := inc _ _ _ h.1 h.2 ⟨ac,ab,C.symm bc⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm ab,bc,ac⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨bc,C.symm ab,C.symm ac⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm ac,C.symm bc,ab⟩; grind only
    · have := inc _ _ _ h.1 h.2 ⟨C.symm bc,C.symm ac,C.symm ab⟩; grind only
  rintro ⟨a,b⟩ mem
  obtain ⟨lt,ab⟩ := edgeKeys_mem.mp mem
  simpa [key_lt lt] using minimal.zero_weights w full ab

private theorem EdgeMinimal.edges_le_triangles (minimal : C.EdgeMinimal) : C.edgeKeys.length ≤ C.triKeys.length := by
  apply Nat.le_of_not_gt
  intro fewer
  obtain ⟨w,⟨e,mem,ne⟩,zero⟩ := kernel_of_fewer C.edgeKeys (edgeKeys_nodup C) (C.triKeys.map incidence) (by simpa using fewer)
  exact ne (minimal.trivial_kernel w (fun t ht => zero _ (List.mem_map.mpr ⟨t,ht,rfl⟩)) e mem)

private theorem EdgeMinimal.incidence_inequality (minimal : C.EdgeMinimal) :
    total C.activeVertices (fun v => 3 * (C.neighbors v).length) ≤ total C.activeVertices (fun v => 2 * C.linkEdges v) := by
  rw [total_scale,total_scale,count_degrees,count_links]
  have := minimal.edges_le_triangles
  omega


end
end Erdos151Global.Graph
end

section
/- A finite certificate for the saturated links. Its leaves use triangle-freeness,
the edge count, the cut obstruction or a relabeling that increases the adjacency
word. Surviving graphs are identified by an explicit permutation. -/
namespace Erdos151LinkForms
open Erdos151PivotLoss Erdos151MarkerExchange
private abbrev I := Fin 8
private abbrev K := Fin 28
private abbrev Word := K → Bool
private def slots : List (I × I) := [(6,7),(5,7),(4,7),(3,7),(2,7),(1,7),(0,7),(5,6),(4,6),(3,6),(2,6),(1,6),(0,6),(4,5),(3,5),(2,5),(1,5),(0,5),(3,4),(2,4),(1,4),(0,4),(2,3),(1,3),(0,3),(1,2),(0,2),(0,1)]
private def ends (k : K) : I × I := slots[k.val]'(by exact k.isLt)
private def index (i j : I) : K :=
  ⟨27 - (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val), by omega⟩
private def read (w : Word) (i j : I) : Bool := (i != j) && w (index i j)
private def bits (n : Nat) : Word := fun k => n.testBit k.val
private def card (w : Word) := ((List.finRange 28).filter w).length
private def inside (w : Word) (s : Nat) : Word := fun k =>
  w k && (s.testBit (ends k).1.val == s.testBit (ends k).2.val)
private def score (w : Word) := total (List.finRange 28) fun k => if w k then 2^k.val else 0

private def permWord (w : Word) (p : I → I) : Word := fun k => read w (p (ends k).1) (p (ends k).2)
private def swap (a b x : I) : I := if x = a then b else if x = b then a else x

private def ladder (i j : I) : Bool := decide ((i.val + 1) % 8 = j.val ∨
  (j.val + 1) % 8 = i.val ∨ (i.val + 4) % 8 = j.val)
private def other (i j : I) : Bool :=
  [(0,1),(0,2),(0,3),(0,4),(5,6),(5,7),(5,1),(5,2),(3,6),(3,7),(4,6),(4,7)].any
    (fun (e : I × I) => (i,j) == e || (j,i) == e)

private structure Perm8 where
  f : I → I
  inv : I → I
  leftInv : ∀ i, inv (f i) = i
  rightInv : ∀ i, f (inv i) = i

private def Perm8.transpose (a b : I) : Perm8 :=
  ⟨swap a b,swap a b,by intro x; unfold swap; split <;> split <;> grind,by intro x; unfold swap; split <;> split <;> grind⟩

private structure Admissible (w : Word) : Prop where
  twelve : card w = 12
  triangle : ∀ i j k, read w i j = true → read w i k = true → read w j k ≠ true
  cut : ∀ s, 2 ≤ card (inside w s)
  lex : ∀ a b, score (permWord w (swap a b)) ≤ score w

private def Fits (w : Word) (shape : I → I → Bool) := ∃ p : Perm8, ∀ i j, read w (p.f i) (p.f j) = shape i j

private def Below (a b : Word) := ∀ i, a i = true → b i = true
private theorem card_mono {a b : Word} (h : Below a b) : card a ≤ card b :=
  ((List.nodup_finRange 28).sublist List.filter_sublist).length_le_of_subset
    (fun i hi => List.mem_filter.mpr ⟨(List.mem_filter.mp hi).1,h i (List.mem_filter.mp hi).2⟩)
private theorem read_mono {a b : Word} (h : Below a b) {i j : I} (e : read a i j = true) :
    read b i j = true := by
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp e).1,h _ (Bool.and_eq_true_iff.mp e).2⟩
private theorem score_mono {a b : Word} (h : Below a b) : score a ≤ score b :=
  total_le (fun i _ => by
    by_cases v : a i = true
    · simp [v,h i v]
    · simp [v])

private inductive Trace where
  | count
  | triangle (i j k : I)
  | cut (mask : Nat)
  | order (a b : I)
  | form (second : Bool) (perm : Nat)
  | branch (bit : K) (yes no : Trace)

private def target (b : Bool) := if b then other else ladder
private def accept (perms : Nat → Perm8) (lo hi : Nat) : Trace → Bool
  | .count => decide (12 < card (bits lo) ∨ card (bits hi) < 12)
  | .triangle i j k => read (bits lo) i j && read (bits lo) i k && read (bits lo) j k
  | .cut s => decide (card (inside (bits hi) s) < 2)
  | .order a b => decide (score (bits hi) < score (permWord (bits lo) (swap a b)))
  | .form q p => decide (∀ i j, read (bits lo) ((perms p).f i) ((perms p).f j) = target q i j ∧
      read (bits hi) ((perms p).f i) ((perms p).f j) = target q i j)
  | .branch k y n => accept perms (lo ||| 2^k.val) hi y && accept perms lo (hi &&& (2^28-1-2^k.val)) n

private theorem clear_mask : ∀ i j : K, (2^28-1-2^i.val : Nat).testBit j.val = decide (i ≠ j) := by decide
private theorem sound (perms : Nat → Perm8) (w : Word) (ok : Admissible w) (t : Trace) (lo hi : Nat)
    (low : Below (bits lo) w) (high : Below w (bits hi)) (valid : accept perms lo hi t = true) :
    Fits w ladder ∨ Fits w other := by
  induction t generalizing lo hi with
  | count =>
    have h : 12 < card (bits lo) ∨ card (bits hi) < 12 := of_decide_eq_true valid
    have := card_mono low; have := card_mono high; have := ok.twelve; omega
  | triangle i j k =>
    obtain ⟨both,c⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    exact False.elim (ok.triangle i j k (read_mono low a) (read_mono low b) (read_mono low c))
  | cut s =>
    have h : card (inside (bits hi) s) < 2 := of_decide_eq_true valid
    have le := card_mono (a := inside w s) (b := inside (bits hi) s) (fun i e =>
      Bool.and_eq_true_iff.mpr ⟨high i (Bool.and_eq_true_iff.mp e).1,(Bool.and_eq_true_iff.mp e).2⟩)
    have := ok.cut s; omega
  | order a b =>
    have h : score (bits hi) < score (permWord (bits lo) (swap a b)) := of_decide_eq_true valid
    have le := score_mono (a := permWord (bits lo) (swap a b)) (b := permWord w (swap a b)) (fun _ e => read_mono low e)
    have := score_mono high; have := ok.lex a b; omega
  | form q p =>
    have h : ∀ i j, read (bits lo) ((perms p).f i) ((perms p).f j) = target q i j ∧
        read (bits hi) ((perms p).f i) ((perms p).f j) = target q i j := of_decide_eq_true valid
    have fit : Fits w (target q) := by
      refine ⟨perms p,fun i j => ?_⟩
      have ⟨l,r⟩ := h i j
      cases c : target q i j with
      | true => exact read_mono low (l.trans c)
      | false => exact Bool.eq_false_iff.mpr (fun yes => by rw [read_mono high yes,c] at r; contradiction)
    cases q <;> simp [target] at fit <;> grind only
  | branch k y n iy iN =>
    obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp valid
    by_cases h : w k = true
    · apply iy _ _ ?_ high p
      intro i ei
      simp only [bits,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ei
      rcases ei with old | same
      · exact low i old
      · exact (Fin.ext same) ▸ h
    · apply iN _ _ low ?_ q
      intro i ei
      have ne : k ≠ i := fun eq => h (eq ▸ ei)
      simp only [bits,Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨high i ei,(clear_mask k i).trans (decide_eq_true ne)⟩

end Erdos151LinkForms
end

section
/- Certificate for the eight-vertex equality cases. Indices in a branch
refer to the unordered pairs in slots. Each leaf names its checked reason. -/
namespace Erdos151LinkForms

private def p0 : Perm8 := ⟨fun i => #[0,3,4,1,2,7,5,6][i.val], fun i => #[0,3,4,1,2,6,7,5][i.val], by decide, by decide⟩
private def p1 : Perm8 := ⟨fun i => #[0,1,2,3,4,5,6,7][i.val], fun i => #[0,1,2,3,4,5,6,7][i.val], by decide, by decide⟩
private def p2 : Perm8 := ⟨fun i => #[3,6,7,0,4,5,1,2][i.val], fun i => #[3,6,7,0,4,5,1,2][i.val], by decide, by decide⟩
private def p3 : Perm8 := ⟨fun i => #[1,5,6,0,4,7,2,3][i.val], fun i => #[3,0,6,7,4,1,2,5][i.val], by decide, by decide⟩
private def p4 : Perm8 := ⟨fun i => #[0,2,6,5,1,4,7,3][i.val], fun i => #[0,4,1,7,5,3,2,6][i.val], by decide, by decide⟩
private def p5 : Perm8 := ⟨fun i => #[0,1,5,6,2,4,7,3][i.val], fun i => #[0,1,4,7,5,2,3,6][i.val], by decide, by decide⟩
private def p6 : Perm8 := ⟨fun i => #[1,0,3,4,5,2,6,7][i.val], fun i => #[1,0,5,2,3,4,6,7][i.val], by decide, by decide⟩
private def witnesses (i : Nat) : Perm8 :=
  match i with
  | 0 => p0
  | 1 => p1
  | 2 => p2
  | 3 => p3
  | 4 => p4
  | 5 => p5
  | 6 => p6
  | _ => p0

set_option maxRecDepth 16000 in
private def node0 : Trace := (.branch 14 (.triangle 0 3 5) (.branch 13 (.triangle 0 4 5) (.branch 12 (.branch 11 (.triangle 0 1 6) (.branch 10 (.triangle 0 2 6) (.branch 9 (.triangle 0 3 6) (.branch 8 (.triangle 0 4 6) (.branch 7 (.triangle 0 5 6) (.cut 126)))))) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 6 7) (.cut 62)) (.branch 6 (.order 6 7) (.cut 62))) (.branch 7 (.order 4 5) (.branch 6 (.order 6 7) (.cut 62)))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 6 7) (.cut 62))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.order 2 5) (.branch 6 (.order 6 7) (.cut 62)))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.order 1 5) (.cut 126)))))))))
set_option maxRecDepth 16000 in
private def node1 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.branch 7 .count (.branch 6 .count (.branch 5 .count (.branch 4 .count (.branch 3 .count (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 .count (.branch 3 .count (.branch 2 .count (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.cut 97))))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 30))) (.branch 2 (.order 3 4) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)) (.cut 97)))))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.order 2 4) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97))) (.branch 3 (.order 2 3) (.cut 97))))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.order 0 5) (.branch 6 (.order 5 7) (.cut 94)))))))) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.cut 97))))))) (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 30)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 30))) (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.cut 97)) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 6 7) (.branch 1 (.triangle 1 5 7) (.cut 30)))) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 1 5 7) (.cut 30))) (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.cut 97)))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.cut 30)) (.cut 97)) (.cut 97)))))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.cut 97))) (.branch 3 (.order 2 3) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.branch 2 (.order 6 7) .count))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.order 2 3) .count)))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 1 3) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) (.cut 94))))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.branch 3 (.order 5 7) (.branch 2 (.order 3 4) (.branch 1 (.triangle 1 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 1 5 7) (.cut 30)) (.branch 1 (.triangle 1 5 7) .count)) (.branch 2 (.order 3 4) .count))) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.form true 0) .count) .count) .count) .count))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 1 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97)))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.cut 30)) (.branch 1 (.triangle 2 5 7) (.cut 30))) (.branch 2 (.order 3 4) (.cut 97))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 30)) (.cut 30)) (.cut 97)) (.cut 97)))))) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 1 5 7) .count)) (.branch 2 (.branch 1 (.triangle 1 5 7) .count) .count))) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) (.cut 30)) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count)))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count) .count) .count))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.form true 1)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.branch 2 (.order 3 4) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) (.cut 94))))))))))
set_option maxRecDepth 16000 in
private def node2 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.order 2 4) (.branch 12 (.order 5 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 5 7) (.branch 5 (.branch 4 (.order 5 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 30))) (.branch 1 (.branch 0 .count (.cut 60)) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.order 3 4) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.order 2 3) (.branch 2 (.order 2 4) .count))))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.cut 30)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.order 3 4) .count)) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count))) (.branch 6 (.order 5 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.order 2 3) (.branch 8 (.order 2 4) (.branch 7 (.branch 6 (.order 5 7) (.cut 94)) (.branch 6 (.order 5 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node3 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.order 1 4) (.branch 12 (.order 5 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 1 4) (.branch 7 (.branch 6 (.order 5 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node4 : Trace := (.branch 19 (.triangle 0 2 4) (.branch 18 (.triangle 0 3 4) (.branch 17 (.branch 16 (.triangle 0 1 5) (.branch 15 (.triangle 0 2 5) node0)) (.branch 16 (.branch 15 node1 node2) (.branch 15 (.order 1 2) node3)))))
set_option maxRecDepth 16000 in
private def node5 : Trace := (.branch 14 (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.branch 8 .count (.branch 7 .count (.branch 6 .count (.branch 5 .count (.branch 4 .count (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 .count (.branch 3 .count (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 0 4) (.branch 7 (.order 0 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113))))))))))) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 14)))) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.branch 0 .count (.form true 2)) (.cut 78))) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113)))))) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113))))))))))))
set_option maxRecDepth 16000 in
private def node6 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 2 3) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.form true 3) .count) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 14)))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 .count (.cut 46)) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.order 2 3) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.order 6 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.branch 0 (.triangle 5 6 7) .count) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.cut 113)) (.cut 113))))))) (.branch 9 (.order 2 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))))))))))
set_option maxRecDepth 16000 in
private def node7 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.order 0 4) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.cut 110))))))))))
set_option maxRecDepth 16000 in
private def node8 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.branch 9 (.order 4 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.branch 3 (.order 4 7) (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14)))) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.order 1 2) (.cut 113))))))) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 57))) (.branch 1 (.order 4 5) (.cut 78))) (.branch 2 (.branch 1 (.branch 0 .count (.cut 49)) (.branch 0 (.triangle 4 6 7) .count)) (.branch 1 (.order 4 5) .count)))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.cut 113)))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.cut 113)))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 1 2) .count)))))))))))
set_option maxRecDepth 16000 in
private def node9 : Trace := (.branch 14 (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.triangle 1 4 7) (.branch 1 (.triangle 1 5 7) (.cut 14))) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 6 7) (.cut 113))) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113)) (.cut 113)))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 3 5 7) (.cut 14))) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.form false 4) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.cut 113)) (.cut 113))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 113)))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.cut 49))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))))))))) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 5 7) (.branch 3 (.order 5 7) .count)) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) .count) .count) .count))))))) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 .count (.cut 46)) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.form false 5)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.cut 113))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.order 6 7) .count)) (.cut 113)) (.cut 113)))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 5 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 57)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.order 6 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node10 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.cut 110))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 4 7) (.cut 110)))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node11 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 4 6) (.branch 11 (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 4 7) (.branch 5 (.branch 4 (.order 4 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 60))) (.branch 1 (.order 4 5) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.branch 0 .count (.cut 60)) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.order 4 5) .count))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 6 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node12 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 28)))) (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 28))) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.order 2 3) (.branch 2 (.branch 1 (.triangle 4 5 7) (.branch 0 (.triangle 4 6 7) .count)) (.cut 97))))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.order 2 3) (.cut 113))))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 4 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 6 7) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 5 7) (.branch 1 (.triangle 2 5 7) .count)) (.cut 113)) (.cut 113)))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 2 3) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 5 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 5 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count) .count))))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count)))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node13 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) (.cut 110))) (.branch 7 (.branch 6 (.order 4 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 4 7) .count))))))) (.branch 12 (.order 4 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 2 3) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 4 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node14 : Trace := (.branch 19 (.branch 18 (.branch 17 (.order 4 5) (.branch 16 (.branch 15 node5 node6) (.branch 15 (.order 1 2) node7))) (.branch 17 (.order 4 5) (.branch 16 (.branch 15 node8 node9) (.branch 15 (.order 1 2) node10)))) (.branch 18 (.order 2 3) (.branch 17 (.order 4 5) (.branch 16 (.branch 15 (.order 4 5) node11) (.branch 15 node12 node13)))))
set_option maxRecDepth 16000 in
private def node15 : Trace := (.branch 14 (.order 1 3) (.branch 13 (.branch 12 (.order 4 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 4 7) .count)) (.branch 7 (.order 4 5) .count)))))) (.branch 12 (.order 4 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 1 3) (.branch 8 (.order 5 6) .count)))))))
set_option maxRecDepth 16000 in
private def node16 : Trace := (.branch 23 (.triangle 0 1 3) (.branch 22 (.triangle 0 2 3) (.branch 21 (.branch 20 (.triangle 0 1 4) node4) (.branch 20 node14 (.branch 19 (.order 1 2) (.branch 18 (.order 1 3) (.branch 17 (.order 4 5) (.branch 16 (.order 4 5) (.branch 15 (.order 1 2) node15)))))))))
set_option maxRecDepth 16000 in
private def node17 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.branch 3 .count (.branch 2 .count (.branch 1 .count (.cut 6)))) (.cut 121)) (.cut 121)))))) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 6 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.order 0 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))))))))
set_option maxRecDepth 16000 in
private def node18 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 5 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 5 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.triangle 2 4 7) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count))) (.cut 121)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))))))))
set_option maxRecDepth 16000 in
private def node19 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.order 0 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 0 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 1 2) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node20 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 4 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 4 7) (.cut 121)) (.cut 121))))))) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.branch 0 .count (.form true 6)) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.order 4 5) .count))) (.branch 3 (.order 0 3) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.order 6 7) .count) .count)) (.cut 121))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node21 : Trace := (.branch 14 (.triangle 2 3 5) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.order 0 3) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count)))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.triangle 2 3 7) (.branch 2 (.order 6 7) .count)) (.cut 121))))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 0 3) .count))))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 0 3) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.cut 121)))))) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node22 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 0 3) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node23 : Trace := (.branch 19 (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 node17 node18) (.branch 15 (.order 1 2) node19)))) (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 (.order 4 5) node20) (.branch 15 node21 node22)))))
set_option maxRecDepth 16000 in
private def node24 : Trace := (.branch 14 (.order 0 3) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 1 2) (.branch 9 (.order 0 3) (.branch 8 (.order 5 6) (.branch 7 (.order 4 5) .count))))))))
set_option maxRecDepth 16000 in
private def node25 : Trace := (.branch 14 (.triangle 1 3 5) (.branch 13 (.triangle 1 4 5) (.branch 12 (.order 3 6) (.branch 11 (.branch 10 (.order 3 6) (.branch 9 (.triangle 1 3 6) (.branch 8 (.triangle 1 4 6) (.branch 7 (.triangle 1 5 6) (.branch 6 (.order 3 7) (.branch 5 (.branch 4 (.order 3 7) .count) .count)))))) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 60))) (.branch 1 (.order 4 5) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.order 3 4) (.branch 1 (.order 3 5) .count))) (.branch 3 (.branch 2 (.branch 1 (.branch 0 .count (.cut 57)) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.order 4 5) .count)) (.branch 2 (.order 3 4) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.branch 1 (.order 6 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.branch 0 (.triangle 2 6 7) .count) .count)) (.branch 2 (.order 3 4) .count)) (.branch 3 (.branch 2 (.branch 1 (.branch 0 (.triangle 3 6 7) .count) .count) .count) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) .count) .count) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 6 7) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node26 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 .count (.branch 1 .count (.branch 0 .count (.cut 28)))) (.branch 2 (.order 3 4) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)))) (.branch 3 (.branch 2 (.branch 1 .count (.branch 0 .count (.cut 28))) (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count))) (.branch 2 (.order 3 4) (.cut 98))))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 6 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count)) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.branch 1 (.triangle 4 5 7) .count) .count))))))) (.branch 8 (.order 3 4) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.order 3 4) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) (.branch 0 (.triangle 3 6 7) .count)) (.branch 1 (.triangle 3 5 7) .count)) (.branch 2 (.order 3 4) .count)))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.order 6 7) .count) .count)))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.branch 2 (.order 5 7) (.branch 1 (.triangle 2 5 7) .count)) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count)))))) (.branch 8 (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.triangle 2 5 7) .count) .count)) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.branch 3 (.order 6 7) .count) .count)))))) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node27 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 5 7) .count)) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 5 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node28 : Trace := (.branch 19 (.order 3 4) (.branch 18 (.triangle 1 3 4) (.branch 17 (.order 3 5) (.branch 16 (.branch 15 (.order 3 5) node25) (.branch 15 node26 node27)))))
set_option maxRecDepth 16000 in
private def node29 : Trace := (.branch 14 (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) (.branch 0 (.triangle 2 6 7) .count))) (.branch 2 (.triangle 2 4 7) (.branch 1 (.triangle 2 5 7) .count))) (.branch 3 (.branch 2 (.triangle 3 4 7) (.branch 1 (.triangle 3 5 7) .count)) (.cut 113))))))) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.order 6 7) (.branch 2 (.triangle 2 4 7) .count)) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count))))))) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count)))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) (.branch 2 (.branch 1 (.branch 0 (.triangle 4 6 7) .count) .count) .count))))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count))))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))))))))) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.order 5 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.branch 3 (.order 5 7) .count) .count)))))) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.branch 2 (.triangle 3 4 7) .count) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))))))))
set_option maxRecDepth 16000 in
private def node30 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) (.branch 3 (.order 6 7) .count)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node31 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.branch 9 (.order 4 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) (.cut 57)))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count)))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count)))))))))
set_option maxRecDepth 16000 in
private def node32 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) (.branch 3 (.branch 2 (.branch 1 (.triangle 3 5 7) .count) .count) .count))))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))))) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 5 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node33 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) (.cut 118)))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) (.branch 4 (.order 4 7) .count))) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 3 7) .count)))))))) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 5 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count))) (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 4 7) .count)) (.branch 6 (.order 3 7) .count))))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 5 6) (.branch 8 (.order 5 6) (.branch 7 (.branch 6 (.order 3 7) .count) .count))))))))
set_option maxRecDepth 16000 in
private def node34 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 4 6) (.branch 8 (.branch 7 (.triangle 4 5 6) (.branch 6 (.order 3 7) .count)) (.branch 7 (.order 4 5) .count)))))) (.branch 12 (.order 3 6) (.branch 11 (.order 4 6) (.branch 10 (.order 4 6) (.branch 9 (.order 4 6) (.branch 8 (.order 5 6) .count)))))))
set_option maxRecDepth 16000 in
private def node35 : Trace := (.branch 19 (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 node29 node30))) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 node31 node32)))) (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 4 5) node33))) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 4 5) node34)))))
set_option maxRecDepth 16000 in
private def node36 : Trace := (.branch 14 (.branch 13 (.triangle 3 4 5) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.branch 8 (.triangle 3 4 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 3 7) .count))) (.branch 8 (.branch 7 (.branch 6 (.order 3 7) (.branch 5 (.order 3 7) .count)) (.branch 6 (.order 3 7) .count)) (.branch 7 (.order 4 5) .count))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) .count)))))))
set_option maxRecDepth 16000 in
private def node37 : Trace := (.branch 14 (.order 4 5) (.branch 13 (.order 3 4) (.branch 12 (.order 3 6) (.branch 11 (.order 3 6) (.branch 10 (.order 1 2) (.branch 9 (.order 4 6) .count))))))
set_option maxRecDepth 16000 in
private def node38 : Trace := (.branch 19 (.order 1 2) (.branch 18 (.branch 17 (.order 3 5) (.branch 16 (.order 3 5) (.branch 15 (.order 1 2) node36))) (.branch 17 (.order 3 5) (.branch 16 (.order 3 5) (.branch 15 (.order 1 2) node37)))))
set_option maxRecDepth 16000 in
private def node39 : Trace := (.branch 23 (.branch 22 (.branch 21 (.order 3 4) (.branch 20 node23 (.branch 19 (.order 1 2) (.branch 18 (.order 0 3) (.branch 17 (.order 3 5) (.branch 16 (.order 4 5) (.branch 15 (.order 1 2) node24))))))) (.branch 21 (.order 3 4) (.branch 20 node28 node35))) (.branch 22 (.order 1 2) (.branch 21 (.order 3 4) (.branch 20 (.order 3 4) node38))))
set_option maxRecDepth 16000 in
private def node40 : Trace := (.branch 14 (.triangle 2 3 5) (.branch 13 (.triangle 2 4 5) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.branch 9 (.triangle 2 3 6) (.branch 8 (.triangle 2 4 6) (.branch 7 (.triangle 2 5 6) (.branch 6 (.order 2 7) .count)))) (.branch 9 (.branch 8 (.branch 7 (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) (.branch 4 (.order 6 7) .count))) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count))) (.branch 7 (.order 4 5) (.branch 6 (.order 2 7) .count))) (.branch 8 (.order 3 4) (.branch 7 (.order 3 5) .count))))))))
set_option maxRecDepth 16000 in
private def node41 : Trace := (.branch 14 (.branch 13 (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) (.branch 4 (.order 5 7) .count)))) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count)))) (.branch 8 (.order 3 4) (.branch 7 (.order 2 5) (.branch 6 (.order 2 7) .count))))))) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.branch 8 (.order 5 6) (.branch 7 (.triangle 3 5 6) (.branch 6 (.order 2 7) .count))) (.branch 8 (.branch 7 (.branch 6 (.order 2 7) (.branch 5 (.order 0 1) .count)) (.branch 6 (.order 2 7) .count)) (.branch 7 (.branch 6 (.order 2 7) .count) .count))))))) (.branch 13 (.order 3 4) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 5 6) (.branch 9 (.order 5 6) (.branch 8 (.order 3 4) .count)))))))
set_option maxRecDepth 16000 in
private def node42 : Trace := (.branch 14 (.order 2 3) (.branch 13 (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) (.branch 8 (.branch 7 (.triangle 4 5 6) .count) .count))))) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 4 6) (.branch 9 (.order 2 3) .count))))))
set_option maxRecDepth 16000 in
private def node43 : Trace := (.branch 19 (.branch 18 (.triangle 2 3 4) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 node40 node41)))) (.branch 18 (.order 2 3) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 (.order 4 5) node42)))))
set_option maxRecDepth 16000 in
private def node44 : Trace := (.branch 19 (.order 3 4) (.branch 18 (.order 2 3) (.branch 17 (.order 2 5) (.branch 16 (.order 0 1) (.branch 15 (.order 3 5) (.branch 14 (.order 2 3) (.branch 13 (.order 2 4) (.branch 12 (.order 2 6) (.branch 11 (.order 0 1) (.branch 10 (.order 3 6) .count))))))))))
set_option maxRecDepth 16000 in
private def node45 : Trace := (.branch 23 (.order 0 1) (.branch 22 (.branch 21 (.order 2 4) (.branch 20 (.order 0 1) node43)) (.branch 21 (.order 2 4) (.branch 20 (.order 0 1) node44))))
set_option maxRecDepth 16000 in
private def node46 : Trace := (.branch 19 (.order 0 2) (.branch 18 (.order 0 3) (.branch 17 (.order 1 5) (.branch 16 (.order 0 1) (.branch 15 (.order 0 2) (.branch 14 (.order 0 3) (.branch 13 (.order 0 4) (.cut 63))))))))
set_option maxRecDepth 16000 in
private def tree : Trace := (.branch 27 (.branch 26 (.branch 25 (.triangle 0 1 2) (.branch 24 node16 node39)) (.branch 25 (.order 0 1) (.branch 24 (.order 2 3) node45))) (.branch 26 (.order 1 2) (.branch 25 (.order 0 1) (.branch 24 (.order 1 3) (.branch 23 (.order 0 1) (.branch 22 (.order 0 2) (.branch 21 (.order 1 4) (.branch 20 (.order 0 1) node46))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 80000000 in
private theorem checked : accept witnesses 0 (2^28-1) tree = true := by decide

private theorem classify (w : Word) (a : Admissible w) : Fits w ladder ∨ Fits w other :=
  sound witnesses w a tree _ _ (fun i h => by simp [bits] at h)
    (fun i _ => (Nat.testBit_two_pow_sub_one 28 i.val).trans (decide_eq_true i.isLt)) checked

end Erdos151LinkForms
end

section
/- Transport the finite equality classification to actual core neighborhoods. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {v : Fin n}

private structure Frame (C : Graph (Fin n)) (v : Fin n) where
  pt : I → Fin n
  inj : ∀ {i j}, pt i = pt j → i = j
  covers : ∀ x, C.adj v x ↔ ∃ i, pt i = x

private structure LinkModel (C : Graph (Fin n)) (v : Fin n) (shape : I → I → Bool) extends Frame C v where
  adj : ∀ i j, C.adj (pt i) (pt j) ↔ shape i j = true

private theorem Frame.near (f : Frame C v) (i : I) : C.adj v (f.pt i) := (f.covers _).mpr ⟨i,rfl⟩

private theorem exists_frame (h : (C.neighbors v).length = 8) : Nonempty (Frame C v) := by
  let L := C.neighbors v
  have nd : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  let pt := fun (i : I) => L[i.val]'(by have := i.isLt; change L.length = 8 at h; omega)
  refine ⟨pt,fun {i j} eq => Fin.ext ((List.getElem_inj nd).mp eq),?_⟩
  intro x
  rw [←mem_neighbors,List.mem_iff_getElem]
  exact ⟨fun ⟨i,lt,eq⟩ => ⟨⟨i,by omega⟩,eq⟩,fun ⟨i,eq⟩ => ⟨i.val,by have := i.isLt; omega,eq⟩⟩

private def Frame.word (f : Frame C v) : Word := fun k => @decide (C.adj (f.pt (ends k).1) (f.pt (ends k).2)) (Classical.propDecidable _)

private theorem ends_index : ∀ i j : I, i ≠ j → ends (index i j) = (i,j) ∨ ends (index i j) = (j,i) := by decide
private theorem index_ends : ∀ k : K, index (ends k).1 (ends k).2 = k := by decide
private theorem index_flip : ∀ i j : I, index i j = index j i := by decide

private theorem Frame.read_word (f : Frame C v) (i j : I) : read f.word i j = true ↔ C.adj (f.pt i) (f.pt j) := by
  by_cases eq : i = j
  · subst j; simp [Erdos151LinkForms.read,C.irr]
  · rcases ends_index i j eq with h|h
    · simp [Erdos151LinkForms.read,eq,Frame.word,h]
    · simp [Erdos151LinkForms.read,eq,Frame.word,h,show C.adj (f.pt j) (f.pt i) ↔ C.adj (f.pt i) (f.pt j) from ⟨C.symm,C.symm⟩]

private def Frame.relabel (f : Frame C v) (p : Perm8) : Frame C v where
  pt := fun i => f.pt (p.f i)
  inj := fun {i j} h => (p.leftInv i).symm.trans ((congrArg p.inv (f.inj h)).trans (p.leftInv j))
  covers x := (f.covers x).trans ⟨fun ⟨j,e⟩ => ⟨p.inv j,by simpa [p.rightInv] using e⟩,fun ⟨i,e⟩ => ⟨_,e⟩⟩

private theorem Frame.permuted (f : Frame C v) (p : Perm8) : (f.relabel p).word = permWord f.word p.f := by
  classical
  funext k
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (f.read_word _ _).symm

private theorem Frame.card_word (f : Frame C v) : card f.word = C.linkEdges v := by
  classical
  let L := C.neighbors v
  let S := select (pairs L L) (fun e => e.1 < e.2 ∧ C.adj e.1 e.2)
  let T := (List.finRange 28).filter f.word
  let edge := fun k : K => key (f.pt (ends k).1) (f.pt (ends k).2)
  have count : S.length = C.linkEdges v := by
    rw [show S.length = total (pairs L L) (fun e => flag (e.1 < e.2 ∧ C.adj e.1 e.2)) from (total_flag ..).symm,total_pairs]
    exact total_eq (fun a _ => total_flag L _)
  have matchKey {a b d e : Fin n} (h : key a b = key d e) : (a = d ∧ b = e) ∨ (a = e ∧ b = d) := by
    simp only [key] at h
    split at h <;> split at h <;> grind only [Prod.mk.inj]
  have inj {k l : K} (eq : edge k = edge l) : k = l := by
    rcases matchKey eq with h|h
    · rw [←index_ends k,←index_ends l,f.inj h.1,f.inj h.2]
    · rw [←index_ends k,←index_ends l,f.inj h.1,f.inj h.2,index_flip]
  have ndT : T.Nodup := (List.nodup_finRange 28).sublist List.filter_sublist
  have ndE : (T.map edge).Nodup := List.Nodup.map (f := edge) (fun {_ _} h => inj h) ndT
  have ndL : L.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have ndS : S.Nodup := (pairs_nodup ndL ndL).sublist List.filter_sublist
  have eq : (T.map edge).Perm S := by
    apply (List.perm_ext_iff_of_nodup ndE ndS).mpr
    rintro ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨k,mem,eq⟩ := List.mem_map.mp h
      let x := f.pt (ends k).1
      let y := f.pt (ends k).2
      have xy : C.adj x y := of_decide_eq_true (List.mem_filter.mp mem).2
      have hx : x ∈ L := mem_neighbors.mpr (f.near _)
      have hy : y ∈ L := mem_neighbors.mpr (f.near _)
      have ne : x ≠ y := fun e => C.irr y (e ▸ xy)
      change (if x < y then (x,y) else (y,x)) = (a,b) at eq
      split at eq
      · rw [←eq]; exact mem_select.mpr ⟨mem_pairs hx hy,by assumption,xy⟩
      · have yx : y < x := by omega
        rw [←eq]; exact mem_select.mpr ⟨mem_pairs hy hx,yx,C.symm xy⟩
    · intro mem
      obtain ⟨m,lt,ab⟩ := mem_select.mp mem
      obtain ⟨x,hx,bs⟩ := List.mem_flatMap.mp m
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp bs
      cases eq
      obtain ⟨i,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hx)
      obtain ⟨j,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hy)
      have ne : i ≠ j := fun h => C.irr _ (h ▸ ab)
      refine List.mem_map.mpr ⟨index i j,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,?_⟩
      · exact (Bool.and_eq_true_iff.mp ((f.read_word i j).mpr ab)).2
      · rcases ends_index i j ne with h|h
        · simp [edge,h,key_lt lt]
        · simp [edge,h,key_comm (f.pt j) (f.pt i),key_lt lt]
  simpa [card,T] using eq.length_eq.trans count

private theorem Frame.cut_bound (f : Frame C v) (minimal : C.EdgeMinimal) (s : Nat) :
    2 ≤ card (inside f.word s) := by
  classical
  apply Nat.le_of_not_gt
  intro few
  let cutEdges := (List.finRange 28).filter (inside f.word s)
  have short : cutEdges.length ≤ 1 := by change cutEdges.length < 2 at few; omega
  obtain ⟨k,hk⟩ : ∃ k : K, ∀ l ∈ cutEdges, l = k := by
    cases e : cutEdges with
    | nil => exact ⟨0,by simp⟩
    | cons k rest =>
      have : rest = [] := List.length_eq_zero_iff.mp (by rw [e] at short; simp only [List.length_cons] at short; omega)
      subst rest; exact ⟨k,by simp⟩
  let side := fun x => ∃ i : I, f.pt i = x ∧ s.testBit i.val = true
  have idxSide (i : I) : side (f.pt i) ↔ s.testBit i.val = true :=
    ⟨fun ⟨j,eq,yes⟩ => f.inj eq ▸ yes,fun yes => ⟨i,rfl,yes⟩⟩
  apply minimal.no_almost_cut_link ⟨f.pt 0,f.near 0⟩ (fun e => mem_neighbors.mpr e)
  refine ⟨side,f.pt (ends k).1,f.pt (ends k).2,?_⟩
  intro x hx y hy e same
  obtain ⟨i,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hx)
  obtain ⟨j,rfl⟩ := (f.covers _).mp (mem_neighbors.mp hy)
  have ab := e.2.2
  have ne : i ≠ j := fun eq => C.irr _ (eq ▸ ab)
  have sides : s.testBit i.val = s.testBit j.val :=
    Bool.eq_iff_iff.mpr ((idxSide i).symm.trans (same.trans (idxSide j)))
  have mem : index i j ∈ cutEdges := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ((f.read_word i j).mpr ab)).2,?_⟩⟩
    rcases ends_index i j ne with h|h <;> simp [h,sides]
  rw [←hk _ mem]
  rcases ends_index i j ne with h|h <;> simp [h,SameEdge]

private theorem saturated_models (minimal : C.EdgeMinimal) (four : C.FourFree)
    (eight : (C.neighbors v).length = 8) (tight : C.linkEdges v = 12) :
    Nonempty (LinkModel C v ladder) ∨ Nonempty (LinkModel C v other) := by
  obtain ⟨initial⟩ := exists_frame eight
  obtain ⟨f,_,opt⟩ := minimize (fun _ : Frame C v => True) (fun f => 268435455 - score f.word) (seed := initial) trivial
  have cap (w : Word) : score w ≤ 268435455 := by
    have h : score w ≤ score (fun _ => true) := total_le (fun i _ => by cases w i <;> simp)
    exact Nat.le_trans h (by decide)
  have ok : Admissible f.word := {
    twelve := f.card_word.trans tight
    triangle := fun i j k a b c => four (f.near i) (f.near j) (f.near k) ((f.read_word _ _).mp a) ((f.read_word _ _).mp b) ((f.read_word _ _).mp c)
    cut := f.cut_bound minimal
    lex := fun a b => by
      have h := opt (f.relabel (.transpose a b)) trivial
      rw [f.permuted] at h
      change 268435455 - score f.word ≤ 268435455 - score (permWord f.word (swap a b)) at h
      have := cap f.word; have := cap (permWord f.word (swap a b)); omega }
  have convert {g} (h : Fits f.word g) : Nonempty (LinkModel C v g) := by
    obtain ⟨p,good⟩ := h
    exact ⟨f.relabel p,fun i j => (f.read_word _ _).symm.trans (by rw [good])⟩
  exact (classify f.word ok).elim (fun h => .inl (convert h)) (fun h => .inr (convert h))

end
end Erdos151Global.Graph
end

section
/- Equality of the global incidence counts leaves no redundant triangle equation.
The eight faces of an octahedron supply such a redundancy by alternating signs. -/
namespace Erdos151Global.Graph
open Erdos151Incidence Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)}

private def RegularEight (C : Graph (Fin n)) := ∀ v ∈ C.activeVertices, (C.neighbors v).length = 8

private theorem tight_rows {V : Type} {xs : List V} {f g : V → Nat}
    (le : ∀ x ∈ xs, f x ≤ g x) (ge : total xs g ≤ total xs f) : ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hd := le x (by simp)
    have tail : ∀ y ∈ xs, f y ≤ g y := fun y hy => le y (by simp [hy])
    have ht := total_le tail
    simp only [total_cons] at ge
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · omega
    · exact ih tail (by omega) y mem

private theorem EdgeMinimal.saturation (minimal : C.EdgeMinimal) (four : C.FourFree) (regular : C.RegularEight) :
    (∀ v ∈ C.activeVertices, C.linkEdges v = 12) ∧ C.triKeys.length = C.edgeKeys.length := by
  have localLe (v) (hv : v ∈ C.activeVertices) : 2 * C.linkEdges v ≤ 3 * (C.neighbors v).length := by
    have h := regular v hv
    have := minimal.link_edges_le_twelve four h
    omega
  have rank := minimal.incidence_inequality
  have point := tight_rows localLe rank
  refine ⟨fun v hv => by have := point v hv; have := regular v hv; omega,?_⟩
  have back := total_le localLe
  rw [total_scale,total_scale,count_degrees,count_links] at back
  have := minimal.edges_le_triangles
  omega

private def sorted (a b c : Fin n) : TriKey n :=
  if a < b then if b < c then (a,b,c) else if a < c then (a,c,b) else (c,a,b)
  else if a < c then (b,a,c) else if b < c then (b,c,a) else (c,b,a)

private theorem sorted_vertices (a b c x : Fin n) :
    x ∈ [(sorted a b c).1,(sorted a b c).2.1,(sorted a b c).2.2] ↔ x ∈ [a,b,c] := by
  unfold sorted
  split <;> split <;> (try split) <;> simp [or_left_comm,or_comm]

private theorem sorted_face {a b c : Fin n} (t : C.Triangle a b c) :
    sorted a b c ∈ C.triKeys ∧ ∀ w : EdgeKey n → Int,
    dot C.edgeKeys (incidence (sorted a b c)) w = w (key a b) + w (key a c) + w (key b c) := by
  obtain ⟨ab,ac,bc⟩ := t
  have ne {i j} (h : C.adj i j) : i ≠ j := fun e => C.irr j (e ▸ h)
  have := ne ab; have := ne ac; have := ne bc
  have ba := C.symm ab; have ca := C.symm ac; have cb := C.symm bc
  have e₁ := key_comm a b; have e₂ := key_comm a c; have e₃ := key_comm b c
  unfold sorted
  split <;> split <;> (try split) <;> constructor
  all_goals first
    | exact triKeys_mem.mpr ⟨by omega,by omega,by assumption,by assumption,by assumption⟩
    | intro w
      rw [triangle_row (triKeys_mem.mpr ⟨by omega,by omega,by assumption,by assumption,by assumption⟩)] <;> grind only

private structure Octahedron (C : Graph (Fin n)) where
  p : Bool → Fin n
  q : Bool → Fin n
  r : Bool → Fin n
  pNe : p false ≠ p true
  qNe : q false ≠ q true
  rNe : r false ≠ r true
  pq : ∀ i j, C.adj (p i) (q j)
  pr : ∀ i k, C.adj (p i) (r k)
  qr : ∀ j k, C.adj (q j) (r k)

private theorem EdgeMinimal.no_octahedron (minimal : C.EdgeMinimal) (square : C.triKeys.length ≤ C.edgeKeys.length)
    (o : Octahedron C) : False := by
  classical
  let face := fun i j k => sorted (o.p i) (o.q j) (o.r k)
  have tri (i j k : Bool) : C.Triangle (o.p i) (o.q j) (o.r k) := ⟨o.pq i j,o.pr i k,o.qr j k⟩
  have mem (i j k : Bool) := (sorted_face (tri i j k)).1
  let t := face false false false
  let rest := C.triKeys.erase t
  have shorter : (rest.map incidence).length < C.edgeKeys.length := by
    have len := (List.perm_cons_erase (mem false false false)).length_eq
    change C.triKeys.length = (t :: rest).length at len
    simp only [List.length_cons,List.length_map] at *
    omega
  obtain ⟨w,⟨e,he,nonzero⟩,ann⟩ := kernel_of_fewer C.edgeKeys (edgeKeys_nodup C) (rest.map incidence) shorter
  have off (s : TriKey n) (hs : s ∈ C.triKeys) (ne : s ≠ t) : dot C.edgeKeys (incidence s) w = 0 :=
    ann _ (List.mem_map.mpr ⟨s,(List.mem_erase_of_ne ne).mpr hs,rfl⟩)
  have distinct {x y} (edge : C.adj x y) : x ≠ y := fun h => C.irr y (h ▸ edge)
  have missing (i j k : Bool) (different : i = true ∨ j = true ∨ k = true) : face i j k ≠ t := by
    intro same
    have inside (x : Fin n) (h : x ∈ [o.p i,o.q j,o.r k]) : x ∈ [o.p false,o.q false,o.r false] := by
      have prev := (sorted_vertices _ _ _ x).mpr h
      change x ∈ [(face i j k).1,(face i j k).2.1,(face i j k).2.2] at prev
      rw [same] at prev
      exact (sorted_vertices _ _ _ x).mp prev
    rcases different with rfl|rfl|rfl
    · have h := inside (o.p true) (by simp)
      simp [Ne.symm o.pNe,distinct (o.pq true false),distinct (o.pr true false)] at h
    · have h := inside (o.q true) (by simp)
      simp [Ne.symm o.qNe,Ne.symm (distinct (o.pq false true)),distinct (o.qr true false)] at h
    · have h := inside (o.r true) (by simp)
      simp [Ne.symm o.rNe,Ne.symm (distinct (o.pr false true)),Ne.symm (distinct (o.qr false true))] at h
  have known (i j k : Bool) (d : i = true ∨ j = true ∨ k = true) :
      w (key (o.p i) (o.q j)) + w (key (o.p i) (o.r k)) + w (key (o.q j) (o.r k)) = 0 :=
    ((sorted_face (tri i j k)).2 w).symm.trans (off _ (mem i j k) (missing i j k d))
  have last : dot C.edgeKeys (incidence t) w = 0 := by
    rw [(sorted_face (tri false false false)).2 w]
    have := known false false true (by simp)
    have := known false true false (by simp)
    have := known true false false (by simp)
    have := known false true true (by simp)
    have := known true false true (by simp)
    have := known true true false (by simp)
    have := known true true true (by simp)
    omega
  exact nonzero (minimal.trivial_kernel w (fun s hs => by
    by_cases eq : s = t
    · exact eq ▸ last
    · exact off s hs eq) e he)

end
end Erdos151Global.Graph
end

section
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {v : Fin n}

private def codegree (C : Graph (Fin n)) (u v : Fin n) :=
  (select (List.finRange n) (fun z => C.adj u z ∧ C.adj v z)).length

private theorem codegree_symm (C : Graph (Fin n)) (u v : Fin n) : C.codegree u v = C.codegree v u := by
  have eq : (fun z => C.adj u z ∧ C.adj v z) = (fun z => C.adj v z ∧ C.adj u z) :=
    funext (fun _ => propext And.comm)
  simp only [codegree,eq]

private def formDegree (g : I → I → Bool) (i : I) := ((List.finRange 8).filter (g i)).length

private theorem LinkModel.codegree {g} (m : LinkModel C v g) (i : I) :
    C.codegree v (m.pt i) = formDegree g i := by
  let ix := (List.finRange 8).filter (g i)
  let ns := select (List.finRange n) (fun z => C.adj v z ∧ C.adj (m.pt i) z)
  have clean : ix.Nodup := (List.nodup_finRange 8).sublist List.filter_sublist
  have nd : (ix.map m.pt).Nodup :=
    List.Nodup.map (f := m.pt) (fun {_ _} h => m.inj h) clean
  have nds : ns.Nodup := (List.nodup_finRange n).sublist List.filter_sublist
  have perm : ns.Perm (ix.map m.pt) := by
    apply (List.perm_ext_iff_of_nodup nds nd).mpr
    intro z
    constructor
    · intro hz
      obtain ⟨vz,iz⟩ := (mem_select.mp hz).2
      obtain ⟨j,rfl⟩ := (m.covers z).mp vz
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,(m.adj _ _).mp iz⟩,rfl⟩
    · intro hz
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      exact mem_select.mpr ⟨List.mem_finRange _,m.near _,(m.adj _ _).mpr (List.mem_filter.mp hj).2⟩
  change ns.length = ix.length
  simpa only [List.length_map] using perm.length_eq

private def DegreeRules (g : I → I → Bool) := ∀ i j, g i j = true →
  (formDegree g i = 2 → formDegree g j = 4) ∧ (formDegree g i = 4 → formDegree g j ≠ 4)
private theorem rules_ladder : DegreeRules ladder := by unfold DegreeRules; decide
private theorem rules_other : DegreeRules other := by unfold DegreeRules; decide

private theorem EdgeMinimal.ladder_links (minimal : C.EdgeMinimal) (four : C.FourFree) (reg : C.RegularEight)
    {v : Fin n} (active : v ∈ C.activeVertices) : Nonempty (LinkModel C v ladder) := by
  let forms := fun (z : Fin n) (hz : z ∈ C.activeVertices) =>
    saturated_models minimal four (reg z hz) ((minimal.saturation four reg).1 z hz)
  have rules {z x y : Fin n} (zx : C.adj z x) (zy : C.adj z y) (xy : C.adj x y) :
      (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) := by
    have lift {g} (m : LinkModel C z g) (r : DegreeRules g) :
        (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) := by
      obtain ⟨i,hi⟩ := (m.covers _).mp zx
      obtain ⟨j,hj⟩ := (m.covers _).mp zy
      exact (show (C.codegree z x = 2 → C.codegree z y = 4) ∧ (C.codegree z x = 4 → C.codegree z y ≠ 4) by
        rw [←hi,←hj,m.codegree,m.codegree]
        exact r i j ((m.adj _ _).mp (hi.symm ▸ hj.symm ▸ xy)))
    rcases forms z (mem_select.mpr ⟨List.mem_finRange _,x,zx⟩) with hm | hm
    · exact hm.elim (fun m => lift m rules_ladder)
    · exact hm.elim (fun m => lift m rules_other)
  rcases forms v active with good | hm
  · exact good
  · obtain ⟨m⟩ := hm
    let x := m.pt 1
    let z := m.pt 0
    have vx : C.adj v x := m.near _
    have vz : C.adj v z := m.near _
    have xz : C.adj x z := (m.adj 1 0).mpr (by decide)
    have two : C.codegree v x = 2 := (m.codegree 1).trans (by decide)
    have a := (rules vx vz xz).1 two
    have b := (rules (C.symm vx) xz vz).1 ((codegree_symm C x v).trans two)
    exact False.elim ((rules (C.symm vz) (C.symm xz) vx).2 ((codegree_symm C z v).trans a) ((codegree_symm C z x).trans b))

end
end Erdos151Global.Graph
end

section
/- Boundary colorings for a Möbius ladder with vertex zero removed.
Each entry gives a family of two spoke assignments and their seven colors.
The kernel checks both assignments against all nine surviving edges. -/
namespace Erdos151LinkForms
private abbrev Port := Fin 3
private abbrev Family := Fin 4
private def port (i : Port) : I := #[1,4,7][i.val]
private def sideEdge (i : Fin 9) : I × I := #[(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(1,5),(2,6),(3,7)][i.val]
private def mixed (a b c : Bool) : Bool := !((a == b) && (a == c))
private def portColor (f : Family) (t : Bool) (i : Port) : Bool :=
  let first := if f.val < 2 then f.val == 1 else t
  if i.val == 0 then first else if i.val == 1 then (if f.val < 2 then t else f.val == 3) else !first

private def table : Array Nat := #[
  46424,46424,23253,46544,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  46424,46424,23403,23403,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  46424,46424,23253,23253,46408,46408,46408,46408,23133,23189,23189,23189,12106,19274,19274,19274,
  46424,46424,23403,23403,46408,46408,46408,46408,7709,23189,23189,23189,3914,19274,19274,19274,
  46424,46424,23403,46544,46408,46408,46408,46408,54616,54616,23189,53648,54600,54600,54600,53576,
  38232,38232,23339,23339,38216,38216,38216,38216,38168,38168,23189,38288,38152,38152,38152,38152,
  46424,46424,23403,23403,46408,46408,46408,46408,23189,23189,23189,23189,19274,19274,19274,19274,
  38232,38232,23339,23339,38216,38216,38216,38216,38168,38168,23189,23189,38152,38152,38152,38152,
  46424,46416,23253,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  46424,46416,14933,45392,46408,46408,46408,45376,23125,23125,23125,23125,11082,11082,11082,11074,
  46424,46416,6741,45392,46408,46408,46408,45376,6677,6677,6677,6677,2890,2890,2890,2882,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,55632,23189,53584,19274,19274,19274,53568,
  38232,38224,23339,37200,38216,38216,38216,37184,38168,38160,23189,37136,38152,38152,38152,37120,
  46424,46416,23403,45392,46408,46408,46408,45376,23189,23189,23189,23189,19274,19274,19274,19266,
  38232,38224,6955,37200,38216,38216,38216,37184,38168,38160,6677,37136,38152,38152,38152,37120,
  22229,23253,21205,21205,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  13917,23253,14037,21205,46408,46408,46408,46408,22109,23189,21141,21141,22093,19274,21069,21125,
  5725,23403,5995,21355,46408,46408,46408,46408,5661,23189,5781,21141,5645,19274,5645,21125,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,54600,54600,54600,53576,
  22315,23339,21291,21291,38216,38216,38216,38216,22165,23189,21141,21141,38152,38152,38152,38152,
  22379,23403,21355,21355,46408,46408,46408,46408,22165,23189,21141,21141,22157,19274,21125,21125,
  5931,23339,5931,21291,38216,38216,38216,38216,5661,23189,5781,21141,38152,38152,38152,38152,
  23253,23253,21205,21205,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  13909,14933,12885,12885,46408,46408,46408,45376,23125,23125,21077,21077,10058,11082,21061,21061,
  5717,6741,4693,4693,46408,46408,46408,45376,5653,6677,4629,4629,5645,2890,4613,4613,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,53568,
  23339,23339,21291,21283,38216,38216,38216,37184,23189,23189,21141,21141,38152,38152,38152,37120,
  23403,23403,21355,21347,46408,46408,46408,45376,23189,23189,21141,21141,19274,19274,21125,21125,
  5931,6955,4907,4899,38216,38216,38216,37184,5653,6677,4629,4629,38152,38152,38152,37120]
set_option maxRecDepth 16000 in
private def entry (b : Fin 512) := table[b.val]'(by exact b.isLt)
private def family (b : Fin 512) : Family := ⟨entry b % 4,Nat.mod_lt _ (by decide)⟩
private def spoke (b : Fin 512) (t : Bool) (i : I) :=
  let w := if t then entry b / 512 else entry b / 4
  w.testBit (i.val-1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem valid_spokes : ∀ (b : Fin 512) (t : Bool),
    (∀ i : Fin 9, mixed (spoke b t (sideEdge i).1) (spoke b t (sideEdge i).2) (b.val.testBit i.val) = true) ∧
    (∀ i : Port, spoke b t (port i) = portColor (family b) t i) := by decide

private def permutationAt (a b c : Port) (i : Port) : Port := #[a,b,c][i.val]

/-- If the two middle ports differ, the two families can choose compatible
assignments and a color for the edge joining the centers. -/
private theorem align_ports : ∀ (a b c : Port), a ≠ b → a ≠ c → b ≠ c → b ≠ 1 →
    ∀ f g : Family, ∃ t u z : Bool, ∀ i : Port, mixed z (portColor f t i) (portColor g u (permutationAt a b c i)) = true := by decide

private theorem edge_covered : ∀ i j : I, i ≠ 0 → j ≠ 0 → ladder i j = true →
    ∃ k : Fin 9, sideEdge k = (i,j) ∨ sideEdge k = (j,i) := by decide
private theorem at_zero : ∀ i : I, ladder 0 i = true ↔ ∃ j : Port, port j = i := by decide
private theorem port_inj : ∀ i j : Port, port i = port j → i = j := by decide

private def encodeNine (f : Fin 9 → Bool) : Fin 512 :=
  let b := BitVec.ofBoolListLE (List.ofFn f)
  ⟨b.toNat,by have h := b.isLt; simpa [b] using h⟩

private theorem encodeNine_bit (f : Fin 9 → Bool) (k : Fin 9) : (encodeNine f).val.testBit k.val = f k := by
  change (BitVec.ofBoolListLE (List.ofFn f)).getLsbD k.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  have lt : k.val < (List.ofFn f).length := by simpa only [List.length_ofFn] using k.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_ofFn]

end Erdos151LinkForms
end

section
/- A coloring extension over two adjacent centers. When their ladder chords
point to different common neighbors, the boundary colors always extend. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms
noncomputable section
variable {n : Nat} {C : Graph (Fin n)} {u v : Fin n}

private theorem mix₁ : ∀ a b c : Bool, mixed a b c = mixed b a c := by decide
private theorem mix₂ : ∀ a b c : Bool, mixed a b c = mixed a c b := by decide
private theorem mix₃ : ∀ a b c : Bool, mixed a b c = mixed c b a := by decide

private def Coloring.bit {G : Graph (Fin n)} (col : G.Coloring) (x y : Fin n) :=
  @decide (col.red.adj x y) (Classical.propDecidable _)
private theorem Coloring.bit_symm {G : Graph (Fin n)} (col : G.Coloring) (x y : Fin n) : col.bit x y = col.bit y x := by
  classical
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans ((show col.red.adj x y ↔ col.red.adj y x from
    ⟨col.red.symm,col.red.symm⟩).trans decide_eq_true_iff.symm))
private theorem Coloring.bit_mixed {G : Graph (Fin n)} (col : G.Coloring) {x y z : Fin n} (h : G.Triangle x y z) :
    mixed (col.bit x y) (col.bit x z) (col.bit y z) = true := by
  classical
  have red {a b} (h : col.bit a b = true) : col.red.adj a b := of_decide_eq_true h
  have blue {a b} (edge : G.adj a b) (no : col.bit a b = false) : col.blue.adj a b :=
    (col.edge.mp edge).resolve_left (fun r => Bool.noConfusion (no.symm.trans (decide_eq_true r)))
  cases a : col.bit x y <;> cases b : col.bit x z <;> cases c : col.bit y z <;> try rfl
  · exact False.elim (col.blueFree ⟨blue h.1 a,blue h.2.1 b,blue h.2.2 c⟩)
  · exact False.elim (col.redFree ⟨red a,red b,red c⟩)

private theorem glue {u v : Fin n} (uv : C.adj u v) (col : (C.erase u v).Coloring)
    (f g : Fin n → Bool) (z : Bool)
    (left : ∀ {a b}, C.Triangle u a b → a ≠ v → b ≠ v → mixed (f a) (f b) (col.bit a b) = true)
    (right : ∀ {a b}, C.Triangle v a b → a ≠ u → b ≠ u → mixed (g a) (g b) (col.bit a b) = true)
    (both : ∀ {a}, C.adj u a → C.adj v a → mixed z (f a) (g a) = true) : Nonempty C.Coloring := by
  let color := fun x y => if x = u then (if y = v then z else f y) else
    if y = u then (if x = v then z else f x) else if x = v then g y else if y = v then g x else col.bit x y
  have ne {a b} (ab : C.adj a b) : a ≠ b := fun eq => C.irr b (eq ▸ ab)
  have un := ne uv
  have flip (a b : Fin n) : color a b = color b a := by
    by_cases au : a = u <;> by_cases bu : b = u <;> by_cases av : a = v <;> by_cases bv : b = v <;>
      simp [color,au,bu,av,bv,un,Ne.symm un,col.bit_symm a b] at *
  have atU {a b : Fin n} (tri : C.Triangle u a b) :
      mixed (color u a) (color u b) (color a b) = true := by
    obtain ⟨ua,ub,ab⟩ := tri
    have au := Ne.symm (ne ua); have bu := Ne.symm (ne ub)
    by_cases av : a = v
    · subst a
      simpa [color,un,Ne.symm un,bu,Ne.symm (ne ab)] using both ub ab
    by_cases bv : b = v
    · subst b
      simpa [color,un,Ne.symm un,au,av,mix₁ (f a) z] using both ua (C.symm ab)
    simpa [color,au,bu,av,bv] using left ⟨ua,ub,ab⟩ av bv
  have atV {a b : Fin n} (tri : C.Triangle v a b) (au : a ≠ u) (bu : b ≠ u) :
      mixed (color v a) (color v b) (color a b) = true := by
    simpa [color,Ne.symm un,au,bu,Ne.symm (ne tri.1),Ne.symm (ne tri.2.1)] using right tri au bu
  apply coloring_of_bits C color flip
  intro a b c tri e₁ e₂
  have contradiction (ok : mixed (color a b) (color a c) (color b c) = true) : False := by
    simp [mixed,←e₁,←e₂] at ok
  apply contradiction
  obtain ⟨ab,ac,bc⟩ := tri
  by_cases au : a = u
  · subst a; exact atU ⟨ab,ac,bc⟩
  by_cases bu : b = u
  · subst b; rw [flip a u,mix₂]; exact atU ⟨C.symm ab,bc,ac⟩
  by_cases cu : c = u
  · subst c; rw [flip a u,flip b u,mix₃,mix₁]; exact atU ⟨C.symm ac,C.symm bc,ab⟩
  by_cases av : a = v
  · subst a; exact atV ⟨ab,ac,bc⟩ bu cu
  by_cases bv : b = v
  · subst b; rw [flip a v,mix₂]; exact atV ⟨C.symm ab,bc,ac⟩ au cu
  by_cases cv : c = v
  · subst c; rw [flip a v,flip b v,mix₃,mix₁]; exact atV ⟨C.symm ac,C.symm bc,ab⟩ au bu
  have kept {a b : Fin n} (e : C.adj a b) (hu : a ≠ u) (hv : a ≠ v) : (C.erase u v).adj a b :=
    ⟨e,fun h => h.elim (fun z => hu z.1) (fun z => hv z.1)⟩
  simpa [color,au,bu,cu,av,bv,cv] using col.bit_mixed ⟨kept ab au av,kept ac au av,kept bc bu bv⟩

private def boundary {x : Fin n} (m : LinkModel C x ladder) (base : Fin n → Fin n → Bool) : Fin 512 :=
  encodeNine (fun k => base (m.pt (sideEdge k).1) (m.pt (sideEdge k).2))

private theorem local_paint {x : Fin n} (m : LinkModel C x ladder) (base : Fin n → Fin n → Bool)
    (sym : ∀ a b, base a b = base b a) (t : Bool) :
    ∃ f : Fin n → Bool,
      (∀ {a b}, C.Triangle x a b → a ≠ m.pt 0 → b ≠ m.pt 0 → mixed (f a) (f b) (base a b) = true) ∧
      ∀ i : Port, f (m.pt (port i)) = portColor (family (boundary m base)) t i := by
  classical
  let b := boundary m base
  let f := fun z => if h : ∃ i, m.pt i = z then spoke b t (Classical.choose h) else false
  have actual (i : I) : f (m.pt i) = spoke b t i := by
    have h : ∃ j, m.pt j = m.pt i := ⟨i,rfl⟩
    simp [f,h,m.inj (Classical.choose_spec h)]
  refine ⟨f,?_,fun i => (actual _).trans ((valid_spokes b t).2 i)⟩
  intro a c tri a0 c0
  obtain ⟨i,rfl⟩ := (m.covers _).mp tri.1
  obtain ⟨j,rfl⟩ := (m.covers _).mp tri.2.1
  have ni : i ≠ 0 := fun h => a0 (congrArg m.pt h)
  have nj : j ≠ 0 := fun h => c0 (congrArg m.pt h)
  obtain ⟨k,h⟩ := edge_covered i j ni nj ((m.adj _ _).mp tri.2.2)
  have val := (valid_spokes b t).1 k
  have encoded : b.val.testBit k.val = base (m.pt (sideEdge k).1) (m.pt (sideEdge k).2) := encodeNine_bit _ _
  rw [encoded] at val
  rw [actual,actual]
  rcases h with h|h
  · simpa [h] using val
  · simpa [h,sym (m.pt j) (m.pt i),mix₁ (spoke b t j) (spoke b t i)] using val

private theorem port_cover (m : LinkModel C u ladder) (root : m.pt 0 = v) {a : Fin n}
    (ua : C.adj u a) (va : C.adj v a) : ∃ i : Port, m.pt (port i) = a := by
  obtain ⟨i,rfl⟩ := (m.covers _).mp ua
  obtain ⟨k,hk⟩ := (at_zero i).mp ((m.adj 0 i).mp (root.symm ▸ va))
  exact ⟨k,congrArg m.pt hk⟩

/-- The chord through the other center must select the same common neighbor
at both ends of a core edge. -/
private theorem EdgeMinimal.chords_agree (minimal : C.EdgeMinimal)
    (m : LinkModel C u ladder) (l : LinkModel C v ladder) (hm : m.pt 0 = v) (hl : l.pt 0 = u) :
    m.pt 4 = l.pt 4 := by
  classical
  apply Classical.byContradiction
  intro diff
  have uv : C.adj u v := hm ▸ m.near 0
  obtain ⟨col⟩ := minimal.2 (C.erase u v) (fun ⦃_ _⦄ h => h.1) ⟨u,v,uv,fun h => h.2 (.inl ⟨rfl,rfl⟩)⟩
  have find (i : Port) : ∃ j : Port, l.pt (port j) = m.pt (port i) := by
    apply port_cover l hl
    · rw [←hm]; exact (m.adj _ _).mpr ((at_zero _).mpr ⟨i,rfl⟩)
    · exact m.near _
  let p := fun i => Classical.choose (find i)
  have spec (i : Port) : l.pt (port (p i)) = m.pt (port i) := Classical.choose_spec (find i)
  have inj {i j : Port} (eq : p i = p j) : i = j :=
    port_inj _ _ (m.inj ((spec i).symm.trans ((congrArg (fun k => l.pt (port k)) eq).trans (spec j))))
  have different : p 1 ≠ 1 := fun eq => diff (by simpa [eq,port] using (spec 1).symm)
  obtain ⟨t,s,z,join⟩ := align_ports (p 0) (p 1) (p 2) (fun e => (by decide : (0:Port) ≠ 1) (inj e))
    (fun e => (by decide : (0:Port) ≠ 2) (inj e)) (fun e => (by decide : (1:Port) ≠ 2) (inj e)) different
    (family (boundary m col.bit)) (family (boundary l col.bit))
  obtain ⟨f,goodF,portsF⟩ := local_paint m col.bit col.bit_symm t
  obtain ⟨g,goodG,portsG⟩ := local_paint l col.bit col.bit_symm s
  apply minimal.1 (glue uv col f g z (hm ▸ goodF) (hl ▸ goodG) ?_)
  intro a ua va
  obtain ⟨i,rfl⟩ := port_cover m hm ua va
  rw [portsF,←spec i,portsG]
  have eq : permutationAt (p 0) (p 1) (p 2) i = p i := by
    have h := (by decide : ∀ k : Port, k = 0 ∨ k = 1 ∨ k = 2) i
    rcases h with rfl|rfl|rfl <;> rfl
  simpa only [eq] using join i

end
end Erdos151Global.Graph
end

section
/- An eight-regular K4-free minimal Ramsey core is impossible. Consistency
of ladder chords across adjacent centers forces an octahedron. -/
namespace Erdos151Global.Graph
open Erdos151LinkForms Erdos151PivotLoss Erdos151MarkerExchange Erdos151Threshold19
noncomputable section
variable {n : Nat} {C F : Graph (Fin n)} {v : Fin n}

private def rot (i j : I) : I := ⟨(i.val+j.val)%8,Nat.mod_lt _ (by decide)⟩
private def back (i j : I) : I := ⟨(j.val+8-i.val)%8,Nat.mod_lt _ (by decide)⟩
private def opp (i : I) := rot i 4
private theorem rotations : ∀ i j : I, back i (rot i j) = j ∧ rot i (back i j) = j := by decide
private theorem preserves : ∀ i j k : I, ladder (rot i j) (rot i k) = ladder j k := by decide
private theorem opp_preserves : ∀ i j : I, ladder (opp i) (opp j) = ladder i j := by decide
private theorem opp_twice : ∀ i : I, opp (opp i) = i := by decide
private theorem rot_zero : ∀ i : I, rot i 0 = i := by decide

private def LinkModel.rotate (m : LinkModel C v ladder) (i : I) : LinkModel C v ladder :=
  let p : Perm8 := ⟨rot i,back i,fun j => (rotations i j).1,fun j => (rotations i j).2⟩
  ⟨m.toFrame.relabel p,fun j k => (m.adj _ _).trans (by rw [preserves])⟩

private theorem mates (minimal : C.EdgeMinimal) {u v : Fin n} (m : LinkModel C u ladder) (l : LinkModel C v ladder)
    {i j : I} (a : m.pt i = v) (b : l.pt j = u) : m.pt (opp i) = l.pt (opp j) := by
  apply minimal.chords_agree (m.rotate i) (l.rotate j)
  · change m.pt (rot i 0) = v; rwa [rot_zero]
  · change l.pt (rot j 0) = u; rwa [rot_zero]

private theorem regular_octahedron (minimal : C.EdgeMinimal) (four : C.FourFree) (reg : C.RegularEight) :
    Nonempty (Octahedron C) := by
  have edge : ∃ u v, C.adj u v := by
    apply Classical.byContradiction
    intro none
    exact minimal.1 (coloring_of_bits C (fun _ _ => false) (fun _ _ => rfl)
      (fun {a b c} tri => False.elim (none ⟨a,b,tri.1⟩)))
  obtain ⟨v,w,vw⟩ := edge
  have model {x y} (e : C.adj x y) :=
    minimal.ladder_links four reg (mem_select.mpr ⟨List.mem_finRange _,y,e⟩)
  obtain ⟨h⟩ := model vw
  let a := h.pt 0
  let b := h.pt 1
  let c := h.pt 4
  let d := h.pt 5
  have va : C.adj v a := h.near _
  have vb : C.adj v b := h.near _
  have vc : C.adj v c := h.near _
  have vd : C.adj v d := h.near _
  have ab : C.adj a b := (h.adj 0 1).mpr (by decide)
  have ac : C.adj a c := (h.adj 0 4).mpr (by decide)
  have bd : C.adj b d := (h.adj 1 5).mpr (by decide)
  have cd : C.adj c d := (h.adj 4 5).mpr (by decide)
  obtain ⟨ma⟩ := model (C.symm va)
  obtain ⟨mb⟩ := model (C.symm vb)
  obtain ⟨i,hi⟩ := (ma.covers _).mp (C.symm va)
  obtain ⟨j,hj⟩ := (ma.covers _).mp ab
  obtain ⟨s,hs⟩ := (mb.covers _).mp (C.symm vb)
  obtain ⟨t,ht⟩ := (mb.covers _).mp (C.symm ab)
  have cpos : ma.pt (opp i) = c := mates minimal ma h hi (j := 0) rfl
  have dpos : mb.pt (opp s) = d := mates minimal mb h hs (j := 1) rfl
  let k := ma.pt (opp j)
  have kpos : k = mb.pt (opp t) := mates minimal ma mb hj ht
  have ak : C.adj a k := ma.near _
  have bk : C.adj b k := kpos ▸ mb.near (opp t)
  have parallel {x : Fin n} (m : LinkModel C x ladder) (i j : I) (e : C.adj (m.pt i) (m.pt j)) :
      C.adj (m.pt (opp i)) (m.pt (opp j)) := (m.adj _ _).mpr ((opp_preserves _ _).trans ((m.adj _ _).mp e))
  have ck : C.adj c k := cpos ▸ parallel ma i j (by rw [hi,hj]; exact vb)
  have dk : C.adj d k := by rw [←dpos,kpos]; exact parallel mb s t (by rw [hs,ht]; exact va)
  have vk : v ≠ k := by
    intro eq
    have ij : i = opp j := ma.inj (hi.trans eq)
    have cb : c = b := cpos.symm.trans ((congrArg (fun l => ma.pt (opp l)) ij).trans (by rw [opp_twice,hj]))
    exact (by decide : (4:I) ≠ 1) (h.inj cb)
  let p := fun z : Bool => if z then k else v
  let q := fun z : Bool => if z then d else a
  let r := fun z : Bool => if z then c else b
  refine ⟨p,q,r,vk,fun eq => (by decide : (0:I) ≠ 5) (h.inj eq),fun eq => (by decide : (1:I) ≠ 4) (h.inj eq),?_,?_,?_⟩
  all_goals intro x y; cases x <;> cases y <;> simp only [p,q,r,Bool.false_eq_true,ite_false,ite_true] <;>
    first | assumption | apply C.symm; assumption

/-- Isolated vertices may remain in the spanning representation. Regularity
here concerns exactly the vertices incident with a core edge. -/
private theorem EdgeMinimal.not_eight_regular (minimal : C.EdgeMinimal) (four : C.FourFree) : ¬ C.RegularEight := by
  intro regular
  obtain ⟨o⟩ := regular_octahedron minimal four regular
  exact minimal.no_octahedron (Nat.le_of_eq (minimal.saturation four regular).2) o

private theorem EdgeMinimal.exists_degree_ne_eight (minimal : C.EdgeMinimal) (four : C.FourFree) :
    ∃ v ∈ C.activeVertices, (C.neighbors v).length ≠ 8 := by
  apply Classical.byContradiction
  intro none
  exact minimal.not_eight_regular four (fun v hv => Classical.byContradiction (fun ne => none ⟨v,hv,ne⟩))

private theorem EdgeMinimal.exists_degree_at_least_nine (minimal : C.EdgeMinimal) (four : C.FourFree) (order : 7 ≤ n) :
    ∃ v ∈ C.activeVertices, 9 ≤ (C.neighbors v).length := by
  obtain ⟨v,hv,ne⟩ := minimal.exists_degree_ne_eight four
  have lower := minimal.degree_at_least_eight four order (mem_select.mp hv).2
  change 8 ≤ (C.neighbors v).length at lower
  exact ⟨v,hv,by omega⟩


private def PivotBounds19 (F C : Graph (Fin n)) := ∀ v ∈ C.activeVertices, 9 ≤ (F.anchors C v).length →
  2 * C.linkEdges v + 7 * (C.neighbors v).length + 4 * (n - 1 - (F.anchors C v).length) ≤
    34 * (F.anchors C v).length + allowance19 (F.anchors C v).length

private theorem ReducedCore19.bounds_of_pivots (h : ReducedCore19 F C) (pivot : PivotBounds19 F C) :
    CoreBounds19 F C :=
  ⟨h.minimal.incidence_inequality,h.minimal.exists_degree_ne_eight (fun ⦃_ _ _ _⦄ ab ac ad bc bd cd =>
    h.four (h.sub ab) (h.sub ac) (h.sub ad) (h.sub bc) (h.sub bd) (h.sub cd)),pivot⟩

private theorem safe_nineteen_of_pivot_bounds (order : 159 ≤ n) (threshold : RamseyThreshold n 19)
    (pivots : ∀ F C : Graph (Fin n), ReducedCore19 F C → PivotBounds19 F C)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 19 :=
  safe_nineteen_of_core_bounds order threshold (fun F C h => h.bounds_of_pivots (pivots F C h)) G four

end
end Erdos151Global.Graph
end

section
/- Small Ramsey bounds used for the outsiders at a pivot. All bounds
count vertices and refer to lists without repetitions. -/
namespace Erdos151SmallRamsey
open Erdos151PivotLoss Erdos151MarkerExchange
variable {V : Type} {E : V → V → Prop}

private def Hom (R : V → V → Prop) (L : List V) :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b

private def Cap (R : V → V → Prop) (L : List V) (k : Nat) :=
  ∀ T : List V, T ⊆ L → T.Nodup → Hom R T → T.length ≤ k

private abbrev Opp (E : V → V → Prop) := fun a b => ¬ E a b

private def Ramsey (E : V → V → Prop) (c i k : Nat) :=
  ∀ L : List V, L.Nodup → Cap E L c → Cap (fun a b => ¬ E a b) L i → L.length ≤ k

private theorem Cap.restrict {R : V → V → Prop} {K L : List V} {k : Nat}
    (cap : Cap R L k) (sub : K ⊆ L) : Cap R K k :=
  fun T h => cap T (fun _ hx => sub (h hx))

private theorem homCons {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {x : V} {T : List V} (h : Hom R T) (all : ∀ a ∈ T, R x a) : Hom R (x :: T) := by
  intro a ha b hb ne
  rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
  · exact False.elim (ne rfl)
  · exact all _ hb'
  · exact sym (all _ ha')
  · exact h _ ha' _ hb' ne

private theorem capNear {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {x : V} {L : List V} {k : Nat} (nd : (x :: L).Nodup) (cap : Cap R (x :: L) (k+1)) :
    Cap R (select L (R x)) k := by
  intro T sub dist h
  have inc : T ⊆ L := fun _ ht => (mem_select.mp (sub ht)).1
  have xout : x ∉ T := fun hx => (List.nodup_cons.mp nd).1 (inc hx)
  have bound := cap (x :: T) (List.cons_subset_cons _ inc) (List.nodup_cons.mpr ⟨xout,dist⟩)
    (homCons sym h (fun _ ht => (mem_select.mp (sub ht)).2))
  simpa using bound

private theorem opposite_of_one {R : V → V → Prop} (sym : ∀ {a b}, R a b → R b a)
    {L : List V} (cap : Cap R L 1) : Hom (Opp R) L := by
  intro a ha b hb ne edge
  have sub : [a,b] ⊆ L := by simp [ha,hb]
  have pair : Hom R [a,b] := homCons sym (fun x hx y hy h => by simp_all)
    (fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ edge)
  have lim := cap [a,b] sub (by simp [ne]) pair
  simp at lim

private theorem clique_one (sym : ∀ {a b}, E a b → E b a) (i : Nat) : Ramsey E 1 i i :=
  fun L nd c p => p L (fun _ h => h) nd (opposite_of_one sym c)

private theorem independent_one (sym : ∀ {a b}, E a b → E b a) (c : Nat) : Ramsey E c 1 c := by
  intro L nd p i
  apply p L (fun _ h => h) nd
  have h := opposite_of_one (R := Opp E) (fun q r => q (sym r)) i
  exact fun a ha b hb ne => Classical.byContradiction (h a ha b hb ne)

private theorem degree_bounds (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    {L : List V} (nd : L.Nodup) (pc : Cap E L (c+1)) (pi' : Cap (Opp E) L (i+1))
    {x : V} (hx : x ∈ L) :
    (nbrs E L x).length ≤ A ∧ L.length ≤ (nbrs E L x).length + B + 1 := by
  classical
  let T := L.erase x
  have perm : L.Perm (x :: T) := List.perm_cons_erase hx
  have nd' : (x :: T).Nodup := perm.nodup_iff.mp nd
  have sub : (x :: T) ⊆ L := fun _ h => perm.mem_iff.mpr h
  have near := capNear (R := E) sym nd' (pc.restrict sub)
  have far := capNear (R := Opp E) (fun q r => q (sym r)) nd' (pi'.restrict sub)
  have into {P : V → Prop} : select T P ⊆ L :=
    fun _ h => sub (List.mem_cons_of_mem _ (mem_select.mp h).1)
  have b1 := adj _ ((List.nodup_cons.mp nd').2.sublist List.filter_sublist) near (pi'.restrict into)
  have b2 := miss _ ((List.nodup_cons.mp nd').2.sublist List.filter_sublist) (pc.restrict into) far
  have count : (nbrs E L x).length = (select T (E x)).length := by
    simpa [nbrs,select,irr x] using (perm.filter (fun y => decide (E x y))).length_eq
  have part := length_split (V := V) T (fun y => E x y)
  have size := perm.length_eq
  change (select T (fun y => ¬ E x y)).length ≤ B at b2
  simp only [List.length_cons] at size
  change (select T (E x)).length ≤ A at b1
  rw [count]
  refine ⟨b1,?_⟩
  calc
    L.length = T.length + 1 := size
    _ = ((select T (E x)).length + (select T (fun y => ¬ E x y)).length) + 1 := congrArg (· + 1) part.symm
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left b2 _) 1

private theorem recurrence (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B) :
    Ramsey E (c+1) (i+1) (A+B+1) := by
  intro L nd p q
  cases L with
  | nil => simp
  | cons x T =>
    have h := degree_bounds (E := E) sym irr adj miss nd p q (List.mem_cons_self (a := x) (l := T))
    omega

private theorem even_sum (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) (L : List V) :
    ∃ k, total L (fun y => (nbrs E L y).length) = 2*k := by
  classical
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons x T ih =>
    obtain ⟨k,h⟩ := ih
    refine ⟨k + (nbrs E T x).length,?_⟩
    have rows := total_eq (xs := T) (f := fun y => (nbrs E (x :: T) y).length)
      (g := fun y => (nbrs E T y).length + flag (E x y)) (by
        intro y _
        by_cases e : E x y
        · simp [nbrs,select,flag,e,sym e]
        · have back : ¬ E y x := fun yx => e (sym yx)
          simp [nbrs,select,flag,e,back])
    rw [total_cons,rows,total_add,h,total_flag]
    have self : (nbrs E (x :: T) x).length = (nbrs E T x).length := by simp [nbrs,select,irr x]
    rw [self]; change _ + (2*k + (nbrs E T x).length) = _; omega

private theorem parity_nine (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    (sum : A+B+1 = 9) (odd : A % 2 = 1) : Ramsey E (c+1) (i+1) 8 := by
  intro L nd p q
  have lim := recurrence (E := E) sym irr adj miss L nd p q
  apply Classical.byContradiction; intro large
  have nine : L.length = 9 := by omega
  have degrees := total_eq (xs := L) (f := fun y => (nbrs E L y).length) (g := fun _ => A) (by
    intro x hx
    have h := degree_bounds (E := E) sym irr adj miss nd p q hx
    omega)
  obtain ⟨k,hk⟩ := even_sum (E := E) sym irr L
  rw [total_const,nine,hk] at degrees
  omega

private theorem ramsey22 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 2 5 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 2) (independent_one (E := E) sym 2)

private theorem ramsey23 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 3 8 :=
  parity_nine (E := E) sym irr (clique_one (E := E) sym 3) (ramsey22 (E := E) sym irr) rfl rfl

private theorem ramsey32 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 2 8 :=
  parity_nine (E := E) sym irr (ramsey22 (E := E) sym irr) (independent_one (E := E) sym 3) rfl rfl

private theorem ramsey33 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 3 17 :=
  recurrence (E := E) sym irr (ramsey23 (E := E) sym irr) (ramsey32 (E := E) sym irr)

private theorem cap_of_triangle_free {L : List V}
    (tri : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, E a b → E a c → ¬ E b c) : Cap E L 2 := by
  intro T sub nd h
  exact Erdos151SeventeenPivots.at_most_two nd (fun a ha b hb c hc ab ac bc =>
    tri a (sub ha) b (sub hb) c (sub hc) (h a ha b hb ab) (h a ha c hc ac) (h b hb c hc bc))

private theorem cap_of_four_free (four : ∀ {a b c d}, E a b → E a c → E a d → E b c → E b d → ¬ E c d)
    (L : List V) : Cap E L 3 := by
  intro T _ nd h
  cases T with
  | nil => simp
  | cons a T =>
    have inT {x : V} (hx : x ∈ T) := List.mem_cons_of_mem a hx
    have spoke {x : V} (hx : x ∈ T) := h a (by simp) x (inT hx)
      (fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hx))
    have bound := Erdos151SeventeenPivots.at_most_two (List.nodup_cons.mp nd).2 (fun b hb c hc d hd bc bd cd =>
      four (spoke hb) (spoke hc) (spoke hd) (h b (inT hb) c (inT hc) bc)
        (h b (inT hb) d (inT hd) bd) (h c (inT hc) d (inT hd) cd))
    simp only [List.length_cons]; omega

private theorem ramsey24 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 4 13 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 4) (ramsey23 (E := E) sym irr)

private theorem parity_odd (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x)
    {c i A B : Nat} (adj : Ramsey E c (i+1) A) (miss : Ramsey E (c+1) i B)
    (oddN : (A + B + 1) % 2 = 1) (oddA : A % 2 = 1) : Ramsey E (c+1) (i+1) (A + B) := by
  intro L nd p q
  have lim := recurrence (E := E) sym irr adj miss L nd p q
  apply Classical.byContradiction; intro large
  have hlen : L.length = A + B + 1 := by omega
  have degrees := total_eq (xs := L) (f := fun y => (nbrs E L y).length) (g := fun _ => A) (by
    intro x hx
    have h := degree_bounds (E := E) sym irr adj miss nd p q hx
    omega)
  obtain ⟨k, hk⟩ := even_sum (E := E) sym irr L
  rw [total_const, hlen, hk] at degrees
  have hodd : ((A + B + 1) * A) % 2 = 1 := by
    rw [Nat.mul_mod, oddN, oddA]
  omega

private theorem ramsey34 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 4 30 :=
  parity_odd (E := E) sym irr (ramsey24 (E := E) sym irr) (ramsey33 (E := E) sym irr) rfl rfl

private theorem ramsey25 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 5 18 :=
  parity_odd (E := E) sym irr (clique_one (E := E) sym 5) (ramsey24 (E := E) sym irr) rfl rfl

private theorem ramsey35 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 5 49 :=
  recurrence (E := E) sym irr (ramsey25 (E := E) sym irr) (ramsey34 (E := E) sym irr)

private theorem ramsey26 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 6 25 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 6) (ramsey25 (E := E) sym irr)

private theorem ramsey36 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 6 74 :=
  parity_odd (E := E) sym irr (ramsey26 (E := E) sym irr) (ramsey35 (E := E) sym irr) rfl rfl

private theorem ramsey27 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 7 32 :=
  parity_odd (E := E) sym irr (clique_one (E := E) sym 7) (ramsey26 (E := E) sym irr) rfl rfl

private theorem ramsey37 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 7 107 :=
  recurrence (E := E) sym irr (ramsey27 (E := E) sym irr) (ramsey36 (E := E) sym irr)

private theorem ramsey28 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 8 41 :=
  recurrence (E := E) sym irr (clique_one (E := E) sym 8) (ramsey27 (E := E) sym irr)

private theorem ramsey38 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 8 148 :=
  parity_odd (E := E) sym irr (ramsey28 (E := E) sym irr) (ramsey37 (E := E) sym irr) rfl rfl

private theorem ramsey29 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 2 9 50 :=
  parity_odd (E := E) sym irr (clique_one (E := E) sym 9) (ramsey28 (E := E) sym irr) rfl rfl

private theorem ramsey39 (sym : ∀ {a b}, E a b → E b a) (irr : ∀ x, ¬ E x x) : Ramsey E 3 9 199 :=
  recurrence (E := E) sym irr (ramsey29 (E := E) sym irr) (ramsey38 (E := E) sym irr)

end Erdos151SmallRamsey
end


section
/- Outsider deficit bounds at threshold 15 (cap = 14).
For a host neighborhood of size d (9 <= d <= 14), deleting its pivot leaves
room for at most 15 - d participants. Combined with compatible outsiders and
the degree-13 rebate, whole-unit allowances are 159, 131, 105, 80, 54, and 28. -/
namespace Erdos151OutsiderPivots19
open Erdos151Threshold19 Erdos151PivotLoss Erdos151MarkerExchange
open Erdos151SeventeenPivots Erdos151SmallRamsey
noncomputable section
variable {V : Type} {E : V → V → Prop} {S X : List V}

private theorem append_free {T R : List V} (sym : ∀ {x y}, E x y → E y x)
    (base : Free E R) (added : Free E T) (one : ∀ x ∈ T, Eligible E R x)
    (mix : ∀ x ∈ T, ∀ y ∈ T, ∀ t ∈ R, E x y → E x t → ¬ E y t) : Free E (T ++ R) := by
  constructor
  · intro a ha b hb ab
    rcases List.mem_append.mp ha with aT | aR <;> rcases List.mem_append.mp hb with bT | bR
    · exact added.1 a aT b bT ab
    · exact (one a aT).1 b bR ab
    · obtain ⟨z,bz,az⟩ := (one b bT).1 a aR (sym ab)
      exact ⟨z,az,bz⟩
    · exact base.1 a aR b bR ab
  · intro a ha b hb c hc ab ac bc
    rcases List.mem_append.mp ha with aT | aR <;> rcases List.mem_append.mp hb with bT | bR <;>
      rcases List.mem_append.mp hc with cT | cR
    · exact added.2 a aT b bT c cT ab ac bc
    · exact mix a aT b bT c cR ab ac bc
    · exact mix a aT c cT b bR ac ab (sym bc)
    · exact (one a aT).2 b bR c cR ab ac bc
    · exact mix b bT c cT a aR bc (sym ab) (sym ac)
    · exact (one b bT).2 a aR c cR (sym ab) bc ac
    · exact (one c cT).2 a aR b bR (sym ac) (sym bc) ab
    · exact base.2 a aR b bR c cR ab ac bc

private theorem pivot_swap_bound (G : Neighborhood E S X 18) {s : V} (hs : s ∈ S) {K : List V}
    (sub : K ⊆ X) (nd : K.Nodup) (pos : ∀ x ∈ K, 0 < points E S x s)
    (pairs : ∀ x ∈ K, ∀ y ∈ K, E x y → Strong E (nbrs E S x) x s ∨ Strong E (nbrs E S y) y s) :
    K.length + S.length ≤ 19 := by
  let R := select S (· ≠ s)
  have spoke {x : V} (hx : x ∈ K) : E x s := (mem_select.mp (positive_info (pos x hx)).1).2
  have strongTri {x y t : V} (hx : x ∈ K) (hy : y ∈ K) (ht : t ∈ R)
      (strong : Strong E (nbrs E S x) x s) (xy : E x y) (xt : E x t) (yt : E y t) : False := by
    rcases strong with bare | joined
    · exact bare.2 ⟨y,xy,G.symm (spoke hy)⟩
    · obtain ⟨ts,ne⟩ := mem_select.mp ht
      exact G.four (G.symm (spoke hx)) (G.symm (spoke hy)) (joined t (mem_select.mpr ⟨ts,xt⟩) ne) xy xt yt
  have safeR : Free E R := ⟨fun a ha b hb => G.safe.1 a (mem_select.mp ha).1 b (mem_select.mp hb).1,
    fun a ha b hb c hc => G.safe.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1 c (mem_select.mp hc).1⟩
  have safe := append_free (E := E) G.symm safeR (free_of_common_center (E := E) G.symm G.four (fun _ h => spoke h))
    (fun x hx => eligible_of_clear (positive_info (pos x hx)).2) (by
      intro x hx y hy t ht xy xt yt
      rcases pairs x hx y hy xy with st | st
      · exact strongTri hx hy ht st xy xt yt
      · exact strongTri hy hx ht st (G.symm xy) yt xt)
  have dist : (K ++ R).Nodup := List.nodup_append.mpr ⟨nd,G.distinct.sublist List.filter_sublist,
    fun _ hx _ ht eq => G.exterior _ (sub hx) (eq ▸ (mem_select.mp ht).1)⟩
  have bound := G.cap (K ++ R) dist safe
  have size := select_omit_length G.distinct hs
  change R.length + 1 = S.length at size
  rw [List.length_append] at bound
  omega

private theorem pivot_load (G : Neighborhood E S X 18) {s : V} (hs : s ∈ S) :
    total X (fun x => points E S x s) ≤ 4 * (19 - S.length) := by
  classical
  let f := fun x => points E S x s
  let D := select X (fun x => 0 < f x)
  let strong := fun x => Strong E (nbrs E S x) x s
  let A := select D strong
  let W := select D (fun x => ¬ strong x)
  have inD {x : V} (mem : x ∈ D) : x ∈ X ∧ 0 < f x := mem_select.mp mem
  have aD {x : V} (mem : x ∈ A) : x ∈ D := (mem_select.mp mem).1
  have wD {x : V} (mem : x ∈ W) : x ∈ D := (mem_select.mp mem).1
  have dw : D.Nodup := G.distinctOutside.sublist List.filter_sublist
  have wa : A.Nodup := dw.sublist List.filter_sublist
  have ww : W.Nodup := dw.sublist List.filter_sublist
  have spoke {x : V} (mem : x ∈ W) : E x s := (mem_select.mp (positive_info (inD (wD mem)).2).1).2
  have safeW := free_of_common_center (E := E) G.symm G.four (fun x (h : x ∈ W) => spoke h)
  have weakCap := G.cap W ww safeW
  have tri := cap_of_triangle_free safeW.2
  have exchange (J : List V) (sub : J ⊆ W) (nd : J.Nodup) (h : Hom (fun a b => ¬ E a b) J) :
      A.length + J.length + S.length ≤ 19 := by
    have inside {x : V} (hx : x ∈ A ++ J) : x ∈ D := (List.mem_append.mp hx).elim aD (fun j => wD (sub j))
    have dist : (A ++ J).Nodup := List.nodup_append.mpr ⟨wa,nd,fun x hx y hy eq =>
      (mem_select.mp (sub hy)).2 (eq ▸ (mem_select.mp hx).2)⟩
    have cap := pivot_swap_bound G hs (fun _ hx => (inD (inside hx)).1) dist (fun _ hx => (inD (inside hx)).2) (by
      intro x hx y hy xy
      rcases List.mem_append.mp hx with ax | jx
      · exact .inl (mem_select.mp ax).2
      rcases List.mem_append.mp hy with ay | jy
      · exact .inr (mem_select.mp ay).2
      exact False.elim (h x jx y jy (fun eq => G.irr y (eq ▸ xy)) xy))
    simpa only [List.length_append] using cap
  let r := 19 - S.length - A.length
  have base := exchange [] (by simp) (by simp) (by simp [Hom])
  simp only [List.length_nil,Nat.add_zero] at base
  have cap : Cap (fun a b => ¬ E a b) W r := by
    intro T sub nd h
    have lim := exchange T sub nd h
    dsimp [r]; omega
  have weak : W.length ≤ 4*r := by
    by_cases zero : r = 0
    · cases val : W with
      | nil => simp
      | cons x T =>
        have work := cap [x] (by simp [val]) (by simp) (by simp [Hom])
        simp [zero] at work
    by_cases one : r = 1
    · have lim := independent_one (E := E) G.symm 2 W ww tri (one ▸ cap)
      omega
    by_cases two : r = 2
    · have lim := ramsey22 (E := E) G.symm G.irr W ww tri (two ▸ cap)
      omega
    by_cases three : r = 3
    · have lim := ramsey23 (E := E) G.symm G.irr W ww tri (three ▸ cap)
      omega
    by_cases four : r = 4
    · have lim := ramsey24 (E := E) G.symm G.irr W ww tri (four ▸ cap)
      omega
    omega
  have aLoad := total_le (xs := A) (f := f) (g := fun _ => 4)
    (fun _ _ => (points_bounds (E := E) (S := S)).1)
  have wLoad := total_le (xs := W) (f := f) (g := fun _ => 1)
    (fun _ h => (points_bounds (E := E) (S := S)).2.2 (mem_select.mp h).2)
  rw [total_const] at aLoad wLoad
  have split := total_split D strong f
  have onlyPos := total_select X (fun x => 0 < f x) f (fun x _ hx => by omega)
  change total A f + total W f = total D f at split
  change total X f = total D f at onlyPos
  change total X f ≤ _
  dsimp [r] at weak
  omega

private theorem compatible_cap (G : Neighborhood E S X 18) :
    Cap (fun a b => ¬ E a b) (compatible E S X) (18 - S.length) := by
  intro T sub nd h
  have into {x : V} (hx : x ∈ T) : x ∈ X ∧ Eligible E S x := mem_select.mp (sub hx)
  have safe := appendIndependent (E := E) G.symm G.irr S T G.safe (fun _ hx => (into hx).2) (by
    intro x hx y hy xy
    exact h x hx y hy (fun eq => G.irr y (eq ▸ xy)) xy)
  have dist : (T ++ S).Nodup := List.nodup_append.mpr ⟨nd,G.distinct,
    fun _ hx _ hy eq => G.exterior _ (into hx).1 (eq ▸ hy)⟩
  have lim := G.cap _ dist safe
  rw [List.length_append] at lim; omega

private theorem compatible_sizes (G : Neighborhood E S X 18) :
    (S.length = 9 → (compatible E S X).length ≤ 199) ∧
    (S.length = 10 → (compatible E S X).length ≤ 148) ∧
    (S.length = 11 → (compatible E S X).length ≤ 107) ∧
    (S.length = 12 → (compatible E S X).length ≤ 74) ∧
    (S.length = 13 → (compatible E S X).length ≤ 49) ∧
    (S.length = 14 → (compatible E S X).length ≤ 30) ∧
    (S.length = 15 → (compatible E S X).length ≤ 17) ∧
    (S.length = 16 → (compatible E S X).length ≤ 8) ∧
    (S.length = 18 → (compatible E S X).length = 0) := by
  let Y := compatible E S X
  have nd : Y.Nodup := G.distinctOutside.sublist List.filter_sublist
  have c := cap_of_four_free (E := E) G.four Y
  have i : Cap (fun a b => ¬ E a b) Y (18 - S.length) := compatible_cap G
  refine ⟨fun d => ramsey39 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey38 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey37 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey36 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey35 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey34 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey33 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),
    fun d => ramsey32 (E := E) G.symm G.irr Y nd c (by simpa [d] using i),?_⟩
  intro d
  change Y.length = 0
  cases val : Y with
  | nil => rfl
  | cons x T =>
    have lim := i [x] (by simp [val]) (by simp) (by simp [Hom])
    simp [d] at lim

private theorem point_of_eligible {x s : V} (h : Eligible E S x) (mem : s ∈ S) (xs : E x s) :
    0 < points E S x s := by
  classical
  by_cases single : Single E S x s
  · simp [points,single]
  · have clear : Clear E (nbrs E S x) x s :=
      ⟨fun a ha _ b => b.2 (h.1 a (mem_select.mp ha).1 b.1),
       fun a ha _ b hb _ => h.2 a (mem_select.mp ha).1 b (mem_select.mp hb).1
         (mem_select.mp ha).2 (mem_select.mp hb).2⟩
    simpa only [points,if_neg single,charge] using
      (positive_iff (E := E) (nbrs E S x) x s).mpr ⟨mem_select.mpr ⟨mem,xs⟩,clear⟩

private theorem no_double_at_nonsingle (G : Neighborhood E S X 18) (d : S.length = 17)
    {x s : V} (hx : x ∈ X) (hs : s ∈ S) (p : 0 < points E S x s) (ns : ¬ Single E S x s) :
    ¬ Double E S X s := by
  classical
  rintro ⟨a,ha,b,hb,ab,sa,sb⟩
  have xa : x ≠ a := fun eq => ns (eq ▸ sa)
  have xb : x ≠ b := fun eq => ns (eq ▸ sb)
  have lim := pivot_swap_bound G hs (K := [x,a,b]) (by simp [hx,ha,hb]) (by simp [xa,xb,ab]) (by
    intro t ht
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact p
    · simp [points,sa]
    · simp [points,sb]) (by
    intro u hu w hw edge
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hu hw
    rcases hu with rfl | rfl | rfl
    · rcases hw with rfl | rfl | rfl
      · exact False.elim (G.irr _ edge)
      · exact .inr sa.strong
      · exact .inr sb.strong
    · exact .inl sa.strong
    · exact .inl sb.strong)
  simp [d] at lim

private theorem rebate_at_seventeen (G : Neighborhood E S X 18) (d : S.length = 17)
    (large : 3 ≤ (compatible E S X).length) : ∃ s ∈ S, ¬ Double E S X s := by
  classical
  let Y := compatible E S X
  have nd : Y.Nodup := G.distinctOutside.sublist List.filter_sublist
  have common {x y z : V} (hx : x ∈ Y) (hy : y ∈ Y) (xz : E x z) (yz : E y z) (ne : x ≠ y) :
      ∃ t ∈ S, E x t ∧ E y t := by
    apply Classical.byContradiction; intro miss
    obtain ⟨xX,xOK⟩ := mem_select.mp hx
    obtain ⟨yX,yOK⟩ := mem_select.mp hy
    have joint := eligibleCons (E := E) G.symm G.irr xOK (fun _ => ⟨z,xz,yz⟩)
      (fun t ht _ xt yt => miss ⟨t,ht,xt,yt⟩)
    have dist : (x :: y :: S).Nodup := by simp [ne,G.exterior x xX,G.exterior y yX,G.distinct]
    have lim := G.cap _ dist (freeCons (E := E) G.symm G.irr (freeCons (E := E) G.symm G.irr G.safe yOK) joint)
    simp [d] at lim
  change 3 ≤ Y.length at large
  match ey : Y with
  | x :: y :: z :: T =>
    have dist : (x :: y :: z :: T).Nodup := ey ▸ nd
    have hx : x ∈ Y := by simp [ey]
    have hy : y ∈ Y := by simp [ey]
    have hz : z ∈ Y := by simp [ey]
    have xy : x ≠ y := fun eq => (List.nodup_cons.mp dist).1 (by simp [eq])
    have xz : x ≠ z := fun eq => (List.nodup_cons.mp dist).1 (by simp [eq])
    have yz : y ≠ z := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp dist).2).1 (by simp [eq])
    have e1 := compatible_adjacent G d hx hy xy
    have e2 := compatible_adjacent G d hx hz xz
    have e3 := compatible_adjacent G d hy hz yz
    obtain ⟨s,hs,xs,ys⟩ := common (x := x) (y := y) (by simp) (by simp) e2 e3 xy
    obtain ⟨t,ht,xt,zt⟩ := common (x := x) (y := z) (by simp) (by simp) e1 (G.symm e3) xz
    have diff : t ≠ s := fun eq => G.four e1 e2 xs e3 ys (eq ▸ zt)
    obtain ⟨xX,xOK⟩ := mem_select.mp hx
    exact ⟨s,hs,no_double_at_nonsingle G d xX hs (point_of_eligible xOK hs xs)
      (fun one => diff (one.2 t (mem_select.mpr ⟨ht,xt⟩)))⟩
  | [] | [_] | [_,_] => simp at large

private theorem seventeen_total (G : Neighborhood E S X 18) (d : S.length = 17) :
    total S (fun s => total X (fun x => points E S x s)) + 2*(compatible E S X).length ≤ 140 := by
  classical
  let load := fun s => total X (fun x => points E S x s)
  have size := compatible_at_most_three G d
  by_cases small : (compatible E S X).length ≤ 2
  · have lim := total_le (xs := S) (f := load) (g := fun _ => 8) (fun s hs => (pivot_capacity G d hs).1)
    rw [total_const,d] at lim
    change total S load + _ ≤ _
    omega
  · obtain ⟨s,hs,save⟩ := rebate_at_seventeen G d (by omega)
    have lim := total_le (xs := S) (f := fun t => load t + 2 * flag (t = s)) (g := fun _ => 8) (by
      intro t ht
      by_cases eq : t = s
      · subst t
        have saved : load s ≤ 6 := (pivot_capacity G d hs).2 save
        simp [flag]; omega
      · simpa [flag,eq] using (pivot_capacity G d ht).1)
    rw [total_add,total_scale,total_flag,total_const,d] at lim
    have one := List.length_pos_of_mem (mem_select.mpr ⟨hs,rfl⟩ : s ∈ select S (fun t => t = s))
    change total S load + _ ≤ _
    omega

private theorem outsider_deficit19 (G : Neighborhood E S X 18) (lo : 9 ≤ S.length) (hi : S.length ≤ 18)
    (hit : ∀ x ∈ X, ∃ s ∈ S, E x s) :
    total X (fun x => 4 - cost E S x) ≤ allowance19 S.length := by
  have rows := total_le (xs := X) (fun x hx => charged_row G (hit x hx))
  rw [total_scale,total_add,total_scale,total_flag,total_swap X S] at rows
  change 2 * total X (fun x => 4 - cost E S x) ≤
    total S (fun s => total X (fun x => points E S x s)) + 2 * (compatible E S X).length at rows
  have pivots := total_le (xs := S) (fun s hs => pivot_load G (s := s) hs)
  rw [total_const] at pivots
  have sz := compatible_sizes G
  rcases (show S.length = 9 ∨ S.length = 10 ∨ S.length = 11 ∨ S.length = 12 ∨ S.length = 13 ∨
      S.length = 14 ∨ S.length = 15 ∨ S.length = 16 ∨ S.length = 17 ∨ S.length = 18 by omega)
    with d | d | d | d | d | d | d | d | d | d
  · have good := sz.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 379; omega
  · have good := sz.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 328; omega
  · have good := sz.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 283; omega
  · have good := sz.2.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 242; omega
  · have good := sz.2.2.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 205; omega
  · have good := sz.2.2.2.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 170; omega
  · have good := sz.2.2.2.2.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 137; omega
  · have good := sz.2.2.2.2.2.2.2.1 d
    simp only [d] at pivots ⊢
    change _ ≤ 104; omega
  · have joint := seventeen_total G d
    rw [d]; change _ ≤ 70; omega
  · have good := sz.2.2.2.2.2.2.2.2 d
    simp only [d] at pivots ⊢
    change _ ≤ 36; omega

end
end Erdos151OutsiderPivots19
end

section
namespace Erdos151Global.Graph
open Erdos151Threshold19 Erdos151PivotLoss Erdos151MarkerExchange Erdos151OutsiderPivots19
open Erdos151GraphRows (Bare)
noncomputable section
variable {n : Nat} {F C : Graph (Fin n)}

private theorem incidence_cost19 (h : ReducedCore19 F C) (v : Fin n) (order : 7 ≤ n)
    (G : Neighborhood F.adj (F.anchors C v) (F.exterior v) 18) :
    total (F.exterior v) (cost F.adj (F.anchors C v)) + 2*C.linkEdges v + 7*(C.neighbors v).length ≤
      34*(F.anchors C v).length := by
  let A := C.neighbors v
  let P := F.extras C v
  let S := F.anchors C v
  let X := F.exterior v
  have spoke {s : Fin n} (hs : s ∈ S) := F.symm ((mem_anchors h.sub).mp hs)
  have deg (s : Fin n) := G.degree_le_cap (world_nodup h.sub v) s
  have ordinary := total_le (xs := S) (fun s hs => exterior_degree18 S X (spoke hs) (deg s))
  rw [total_add,total_const] at ordinary
  have core := total_le (xs := A) (fun a ha => core_bare18 S X (deg a)
    (Nat.le_trans (h.min_eight order a ⟨v,C.symm (mem_neighbors.mp ha)⟩) (local_nonbare h.sub h.minimal v a)))
  rw [total_const] at core
  have extra := total_le (xs := P) (f := fun p => (select X (Bare F.adj p)).length) (g := fun _ => 17) (by
    intro p hp
    have bd := exterior_degree18 S X (spoke (List.mem_append_right A hp)) (deg p)
    have sub := select_mono (xs := X) (p := Bare F.adj p) (q := F.adj p) (fun _ b => b.1)
    change (select X (Bare F.adj p)).length ≤ (nbrs F.adj X p).length at sub
    omega)
  rw [total_const] at extra
  have count := total_cost_by_anchor (E := F.adj) F.symm S X
  change _ = _ + total (A ++ P) (fun s => (select X (Bare F.adj s)).length) at count
  rw [total_append] at count
  have internal : 2*C.linkEdges v ≤ total S (fun a => (nbrs F.adj S a).length) := link_le_host h.sub v
  have size : S.length = A.length + P.length := List.length_append
  change total X (cost F.adj S) + 2*C.linkEdges v + 7*A.length ≤ 34*S.length
  omega

private theorem ReducedCore19.pivot_bounds19 (h : ReducedCore19 F C) : PivotBounds19 F C := by
  intro v _ lo
  let S := F.anchors C v
  let X := F.exterior v
  have order := world_order h.sub v
  change (v :: (S ++ X)).length = n at order
  simp only [List.length_cons,List.length_append] at order
  have d : 9 ≤ S.length := lo
  have G : Neighborhood F.adj S X 18 := neighborhood_under_no_nineteen (E := F.adj) F.symm F.irr
    (fun e => h.four e) (world_nodup h.sub v) (fun _ hs => F.symm ((mem_anchors h.sub).mp hs)) h.bad
  have deficit := outsider_deficit19 G d (h.degree_bound v) (by
    intro x hx
    have outside := mem_exterior.mp hx
    obtain ⟨s,vs,xs⟩ := h.radius v x (Ne.symm outside.1) outside.2
    exact ⟨s,(mem_anchors h.sub).mpr vs,xs⟩)
  have costBound := incidence_cost19 h v (by omega) G
  change total X (cost F.adj S) + 2*C.linkEdges v + 7*(C.neighbors v).length ≤ 34*S.length at costBound
  have pay := total_le (xs := X) (f := fun _ => 4)
    (g := fun x => cost F.adj S x + (4 - cost F.adj S x)) (fun _ _ => by omega)
  rw [total_add,total_const] at pay
  change 2*C.linkEdges v + 7*(C.neighbors v).length + 4*(n-1-S.length) ≤ 34*S.length + allowance19 S.length
  omega

private theorem safe_nineteen_of_threshold_ge159 (order : 159 ≤ n) (threshold : RamseyThreshold n 19)
    (G : Graph (Fin n)) (four : G.FourFree) : G.HasSafe 19 :=
  safe_nineteen_of_pivot_bounds order threshold (fun _ _ h => h.pivot_bounds19) G four

end
end Erdos151Global.Graph
end

section
open Finset SimpleGraph
open Erdos151Global.Graph

private def fromSimple {n : Nat} (G : SimpleGraph (Fin n)) : Erdos151Global.Graph (Fin n) where
  adj := G.Adj
  symm := fun h => h.symm
  irr := fun _ h => G.irrefl h

private def toSimple {n : Nat} (F : Erdos151Global.Graph (Fin n)) : SimpleGraph (Fin n) where
  Adj := F.adj
  symm := ⟨fun _ _ h => F.symm h⟩
  loopless := ⟨F.irr⟩

private theorem threshold19 {n : Nat} (h : Erdos151.H n = 19) : RamseyThreshold n 19 := by
  classical
  intro F tf
  have three : (toSimple F).CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := SimpleGraph.is3Clique_iff.mp ht
    exact tf (a := a) (b := b) (c := c) ⟨ab,ac,bc⟩
  have hmem : Erdos151.H n ∈
      {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s} :=
    Nat.sSup_mem ⟨0, fun _ _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
      ⟨Fintype.card (Fin n), fun _ hk => let ⟨s, hs⟩ := hk (toSimple F) three; hs.2 ▸ s.card_le_univ⟩
  obtain ⟨I, hI⟩ := hmem (toSimple F) three
  refine ⟨I.toList, I.nodup_toList, by rw [Finset.length_toList, hI.2, h], ?_⟩
  intro a ha b hb ab
  have ne : a ≠ b := by rintro rfl; exact F.irr a ab
  exact hI.1 (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) ne ab

private theorem transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n))
    (hTri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hLone : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - S.card := by
  classical
  have htrans : G.IsCliqueTransversal Sᶜ := by
    intro K ⟨hMax, hCard⟩
    by_contra hnone
    push Not at hnone
    have hKS : K ⊆ S := fun v hv => by
      have := hnone v hv
      simpa using this
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
    have hG_ab : G.Adj a b := hMax.prop ha hb hab
    by_cases hK2 : K.card = 2
    · obtain ⟨z, hza, hzb⟩ := hLone a (hKS ha) b (hKS hb) hG_ab
      have hKeq : K = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hK2, card_pair hab]
      have hzK : z ∉ K := by
        rw [hKeq]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hza.ne, hzb.ne⟩
      have hcl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
        rw [hKeq]
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hza
        · exact hzb
        · exact hza.symm
        · exact absurd rfl hxy
        · exact hG_ab
        · exact hzb.symm
        · exact hG_ab.symm
        · exact absurd rfl hxy
      have hle := hMax.le_of_ge hcl (subset_insert z K)
      exact hzK (hle (mem_insert_self z K))
    · have hK3 : 3 ≤ K.card := by omega
      have hpos : 0 < ((K.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcK : c ∈ K := (mem_erase.mp (mem_erase.mp hc).2).2
      exact hTri a (hKS ha) b (hKS hb) c (hKS hcK)
        ⟨hG_ab, hMax.prop ha hcK hca.symm, hMax.prop hb hcK hcb.symm⟩
  refine Nat.sInf_le ⟨Sᶜ, htrans, ?_⟩
  rw [Finset.card_compl, Fintype.card_fin]

private theorem bound_ge159 {n : ℕ} (order : 159 ≤ n) (h : Erdos151.H n = 19)
    (G : SimpleGraph (Fin n)) (four : G.CliqueFree 4) :
    cliqueTransversalNumber G ≤ n - 19 := by
  classical
  have f4 : (fromSimple G).FourFree := by
    intro s a b c sa sb sc ab ac bc
    have hcl : G.IsNClique 4 ({s, a, b, c} : Finset (Fin n)) := by
      have hsa : s ≠ a := sa.ne
      have hsb : s ≠ b := sb.ne
      have hsc : s ≠ c := sc.ne
      have hab : a ≠ b := ab.ne
      have hac : a ≠ c := ac.ne
      have hbc : b ≠ c := bc.ne
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact sa
        · exact sb
        · exact sc
        · exact sa.symm
        · exact absurd rfl hxy
        · exact ab
        · exact ac
        · exact sb.symm
        · exact ab.symm
        · exact absurd rfl hxy
        · exact bc
        · exact sc.symm
        · exact ac.symm
        · exact bc.symm
        · exact absurd rfl hxy
      · rw [card_insert_of_notMem (by simp [hsa, hsb, hsc]),
            card_insert_of_notMem (by simp [hab, hac]),
            card_pair hbc]
    exact four ({s, a, b, c} : Finset (Fin n)) hcl
  obtain ⟨L, nd, size, safe⟩ := safe_nineteen_of_threshold_ge159 order (threshold19 h) (fromSimple G) f4
  have htr := transversal_of_free (G := G) L.toFinset
    (fun a ha b hb c hc ⟨ab, ac, bc⟩ =>
      safe.2 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) c (List.mem_toFinset.mp hc) ab ac bc)
    (fun a ha b hb ab => by
      obtain ⟨z, az, bz⟩ := safe.1 a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb) ab
      exact ⟨z, (show G.Adj a z from az).symm, (show G.Adj b z from bz).symm⟩)
  rwa [List.toFinset_card_of_nodup nd, size] at htr

end


namespace R319Witness

open Finset SimpleGraph
open scoped Classical

/-- Connection set `S` on `ℤ/105ℤ` (18 elements, symmetric, triangle-free, `1 ∈ S`). -/
private def S_mask : ℕ := 0x100881082044048088104204402

private def rows2 : Array ℕ := #[
  0x100881082044048088104204402, 0x1102104088090110208408805, 0x220420811012022041081100a,
  0x4408410220240440821022014, 0x8810820440480881042044028, 0x11021040880901102084088050,
  0x220420811012022041081100a0, 0x44084102202404408210220140, 0x88108204404808810420440280,
  0x110210408809011020840880500, 0x20420811012022041081100a01, 0x40841022024044082102201402,
  0x81082044048088104204402804, 0x102104088090110208408805008, 0x420811012022041081100a011,
  0x8410220240440821022014022, 0x10820440480881042044028044, 0x21040880901102084088050088,
  0x420811012022041081100a0110, 0x84102202404408210220140220, 0x108204404808810420440280440,
  0x10408809011020840880500881, 0x20811012022041081100a01102, 0x41022024044082102201402204,
  0x82044048088104204402804408, 0x104088090110208408805008810, 0x811012022041081100a011021,
  0x10220240440821022014022042, 0x20440480881042044028044084, 0x40880901102084088050088108,
  0x811012022041081100a0110210, 0x102202404408210220140220420, 0x4404808810420440280440841,
  0x8809011020840880500881082, 0x11012022041081100a01102104, 0x22024044082102201402204208,
  0x44048088104204402804408410, 0x88090110208408805008810820, 0x11012022041081100a011021040,
  0x20240440821022014022042081, 0x40480881042044028044084102, 0x80901102084088050088108204,
  0x1012022041081100a0110210408, 0x2404408210220140220420811, 0x4808810420440280440841022,
  0x9011020840880500881082044, 0x12022041081100a01102104088, 0x24044082102201402204208110,
  0x48088104204402804408410220, 0x90110208408805008810820440, 0x12022041081100a011021040880,
  0x40440821022014022042081101, 0x80881042044028044084102202, 0x101102084088050088108204404,
  0x22041081100a0110210408809, 0x4408210220140220420811012, 0x8810420440280440841022024,
  0x11020840880500881082044048, 0x22041081100a01102104088090, 0x44082102201402204208110120,
  0x88104204402804408410220240, 0x110208408805008810820440480, 0x2041081100a011021040880901,
  0x40821022014022042081101202, 0x81042044028044084102202404, 0x102084088050088108204404808,
  0x41081100a0110210408809011, 0x8210220140220420811012022, 0x10420440280440841022024044,
  0x20840880500881082044048088, 0x41081100a01102104088090110, 0x82102201402204208110120220,
  0x104204402804408410220240440, 0x8408805008810820440480881, 0x1081100a011021040880901102,
  0x21022014022042081101202204, 0x42044028044084102202404408, 0x84088050088108204404808810,
  0x1081100a0110210408809011020, 0x10220140220420811012022041, 0x20440280440841022024044082,
  0x40880500881082044048088104, 0x81100a01102104088090110208, 0x102201402204208110120220410,
  0x4402804408410220240440821, 0x8805008810820440480881042, 0x1100a011021040880901102084,
  0x22014022042081101202204108, 0x44028044084102202404408210, 0x88050088108204404808810420,
  0x1100a0110210408809011020840, 0x20140220420811012022041081, 0x40280440841022024044082102,
  0x80500881082044048088104204, 0x100a01102104088090110208408, 0x1402204208110120220410811,
  0x2804408410220240440821022, 0x5008810820440480881042044, 0xa011021040880901102084088,
  0x14022042081101202204108110, 0x28044084102202404408210220, 0x50088108204404808810420440,
  0xa0110210408809011020840880, 0x140220420811012022041081100, 0x80440841022024044082102201
]

private def rows3 : Array ℕ := #[
  0x180881082044048088104204406, 0x10110210408809011020840880d, 0x220420811012022041081101b,
  0x4408410220240440821022036, 0x881082044048088104204406c, 0x110210408809011020840880d8,
  0x220420811012022041081101b0, 0x44084102202404408210220360, 0x881082044048088104204406c0,
  0x110210408809011020840880d80, 0x20420811012022041081101b01, 0x40841022024044082102203602,
  0x81082044048088104204406c04, 0x10210408809011020840880d808, 0x420811012022041081101b011,
  0x8410220240440821022036022, 0x1082044048088104204406c044, 0x210408809011020840880d8088,
  0x420811012022041081101b0110, 0x84102202404408210220360220, 0x1082044048088104204406c0440,
  0x10408809011020840880d80881, 0x20811012022041081101b01102, 0x41022024044082102203602204,
  0x82044048088104204406c04408, 0x10408809011020840880d808810, 0x811012022041081101b011021,
  0x10220240440821022036022042, 0x2044048088104204406c044084, 0x408809011020840880d8088108,
  0x811012022041081101b0110210, 0x102202404408210220360220420, 0x44048088104204406c0440841,
  0x8809011020840880d80881082, 0x11012022041081101b01102104, 0x22024044082102203602204208,
  0x44048088104204406c04408410, 0x8809011020840880d808810820, 0x11012022041081101b011021040,
  0x20240440821022036022042081, 0x4048088104204406c044084102, 0x809011020840880d8088108204,
  0x1012022041081101b0110210408, 0x2404408210220360220420811, 0x48088104204406c0440841022,
  0x9011020840880d80881082044, 0x12022041081101b01102104088, 0x24044082102203602204208110,
  0x48088104204406c04408410220, 0x9011020840880d808810820440, 0x12022041081101b011021040880,
  0x40440821022036022042081101, 0x8088104204406c044084102202, 0x1011020840880d8088108204404,
  0x22041081101b0110210408809, 0x4408210220360220420811012, 0x88104204406c0440841022024,
  0x11020840880d80881082044048, 0x22041081101b01102104088090, 0x44082102203602204208110120,
  0x88104204406c04408410220240, 0x11020840880d808810820440480, 0x2041081101b011021040880901,
  0x40821022036022042081101202, 0x8104204406c044084102202404, 0x1020840880d8088108204404808,
  0x41081101b0110210408809011, 0x8210220360220420811012022, 0x104204406c0440841022024044,
  0x20840880d80881082044048088, 0x41081101b01102104088090110, 0x82102203602204208110120220,
  0x104204406c04408410220240440, 0x840880d808810820440480881, 0x1081101b011021040880901102,
  0x21022036022042081101202204, 0x4204406c044084102202404408, 0x840880d8088108204404808810,
  0x1081101b0110210408809011020, 0x10220360220420811012022041, 0x204406c0440841022024044082,
  0x40880d80881082044048088104, 0x81101b01102104088090110208, 0x102203602204208110120220410,
  0x4406c04408410220240440821, 0x880d808810820440480881042, 0x1101b011021040880901102084,
  0x22036022042081101202204108, 0x4406c044084102202404408210, 0x880d8088108204404808810420,
  0x1101b0110210408809011020840, 0x20360220420811012022041081, 0x406c0440841022024044082102,
  0x80d80881082044048088104204, 0x101b01102104088090110208408, 0x3602204208110120220410811,
  0x6c04408410220240440821022, 0xd808810820440480881042044, 0x1b011021040880901102084088,
  0x36022042081101202204108110, 0x6c044084102202404408210220, 0xd8088108204404808810420440,
  0x1b0110210408809011020840880, 0x160220420811012022041081101, 0xc0440841022024044082102203
]

private def rows4 : Array ℕ := #[
  0x1c088108204404808810420440e, 0x18110210408809011020840881d, 0x10220420811012022041081103b,
  0x4408410220240440821022077, 0x88108204404808810420440ee, 0x110210408809011020840881dc,
  0x220420811012022041081103b8, 0x44084102202404408210220770, 0x88108204404808810420440ee0,
  0x110210408809011020840881dc0, 0x20420811012022041081103b81, 0x40841022024044082102207702,
  0x8108204404808810420440ee04, 0x10210408809011020840881dc08, 0x420811012022041081103b811,
  0x8410220240440821022077022, 0x108204404808810420440ee044, 0x210408809011020840881dc088,
  0x420811012022041081103b8110, 0x84102202404408210220770220, 0x108204404808810420440ee0440,
  0x10408809011020840881dc0881, 0x20811012022041081103b81102, 0x41022024044082102207702204,
  0x8204404808810420440ee04408, 0x10408809011020840881dc08810, 0x811012022041081103b811021,
  0x10220240440821022077022042, 0x204404808810420440ee044084, 0x408809011020840881dc088108,
  0x811012022041081103b8110210, 0x102202404408210220770220420, 0x4404808810420440ee0440841,
  0x8809011020840881dc0881082, 0x11012022041081103b81102104, 0x22024044082102207702204208,
  0x4404808810420440ee04408410, 0x8809011020840881dc08810820, 0x11012022041081103b811021040,
  0x20240440821022077022042081, 0x404808810420440ee044084102, 0x809011020840881dc088108204,
  0x1012022041081103b8110210408, 0x2404408210220770220420811, 0x4808810420440ee0440841022,
  0x9011020840881dc0881082044, 0x12022041081103b81102104088, 0x24044082102207702204208110,
  0x4808810420440ee04408410220, 0x9011020840881dc08810820440, 0x12022041081103b811021040880,
  0x40440821022077022042081101, 0x808810420440ee044084102202, 0x1011020840881dc088108204404,
  0x22041081103b8110210408809, 0x4408210220770220420811012, 0x8810420440ee0440841022024,
  0x11020840881dc0881082044048, 0x22041081103b81102104088090, 0x44082102207702204208110120,
  0x8810420440ee04408410220240, 0x11020840881dc08810820440480, 0x2041081103b811021040880901,
  0x40821022077022042081101202, 0x810420440ee044084102202404, 0x1020840881dc088108204404808,
  0x41081103b8110210408809011, 0x8210220770220420811012022, 0x10420440ee0440841022024044,
  0x20840881dc0881082044048088, 0x41081103b81102104088090110, 0x82102207702204208110120220,
  0x10420440ee04408410220240440, 0x840881dc08810820440480881, 0x1081103b811021040880901102,
  0x21022077022042081101202204, 0x420440ee044084102202404408, 0x840881dc088108204404808810,
  0x1081103b8110210408809011020, 0x10220770220420811012022041, 0x20440ee0440841022024044082,
  0x40881dc0881082044048088104, 0x81103b81102104088090110208, 0x102207702204208110120220410,
  0x440ee04408410220240440821, 0x881dc08810820440480881042, 0x1103b811021040880901102084,
  0x22077022042081101202204108, 0x440ee044084102202404408210, 0x881dc088108204404808810420,
  0x1103b8110210408809011020840, 0x20770220420811012022041081, 0x40ee0440841022024044082102,
  0x81dc0881082044048088104204, 0x103b81102104088090110208408, 0x7702204208110120220410811,
  0xee04408410220240440821022, 0x1dc08810820440480881042044, 0x3b811021040880901102084088,
  0x77022042081101202204108110, 0xee044084102202404408210220, 0x1dc088108204404808810420440,
  0x1b8110210408809011020840881, 0x170220420811012022041081103, 0xe0440841022024044082102207
]

private def rows5 : Array ℕ := #[
  0x1e088108204404808810420441e, 0x1c110210408809011020840883d, 0x18220420811012022041081107b,
  0x1044084102202404408210220f7, 0x88108204404808810420441ef, 0x110210408809011020840883de,
  0x220420811012022041081107bc, 0x44084102202404408210220f78, 0x88108204404808810420441ef0,
  0x110210408809011020840883de0, 0x20420811012022041081107bc1, 0x4084102202404408210220f782,
  0x8108204404808810420441ef04, 0x10210408809011020840883de08, 0x420811012022041081107bc11,
  0x84102202404408210220f7822, 0x108204404808810420441ef044, 0x210408809011020840883de088,
  0x420811012022041081107bc110, 0x84102202404408210220f78220, 0x108204404808810420441ef0440,
  0x10408809011020840883de0881, 0x20811012022041081107bc1102, 0x4102202404408210220f782204,
  0x8204404808810420441ef04408, 0x10408809011020840883de08810, 0x811012022041081107bc11021,
  0x102202404408210220f7822042, 0x204404808810420441ef044084, 0x408809011020840883de088108,
  0x811012022041081107bc110210, 0x102202404408210220f78220420, 0x4404808810420441ef0440841,
  0x8809011020840883de0881082, 0x11012022041081107bc1102104, 0x2202404408210220f782204208,
  0x4404808810420441ef04408410, 0x8809011020840883de08810820, 0x11012022041081107bc11021040,
  0x202404408210220f7822042081, 0x404808810420441ef044084102, 0x809011020840883de088108204,
  0x1012022041081107bc110210408, 0x2404408210220f78220420811, 0x4808810420441ef0440841022,
  0x9011020840883de0881082044, 0x12022041081107bc1102104088, 0x2404408210220f782204208110,
  0x4808810420441ef04408410220, 0x9011020840883de08810820440, 0x12022041081107bc11021040880,
  0x404408210220f7822042081101, 0x808810420441ef044084102202, 0x1011020840883de088108204404,
  0x22041081107bc110210408809, 0x4408210220f78220420811012, 0x8810420441ef0440841022024,
  0x11020840883de0881082044048, 0x22041081107bc1102104088090, 0x4408210220f782204208110120,
  0x8810420441ef04408410220240, 0x11020840883de08810820440480, 0x2041081107bc11021040880901,
  0x408210220f7822042081101202, 0x810420441ef044084102202404, 0x1020840883de088108204404808,
  0x41081107bc110210408809011, 0x8210220f78220420811012022, 0x10420441ef0440841022024044,
  0x20840883de0881082044048088, 0x41081107bc1102104088090110, 0x8210220f782204208110120220,
  0x10420441ef04408410220240440, 0x840883de08810820440480881, 0x1081107bc11021040880901102,
  0x210220f7822042081101202204, 0x420441ef044084102202404408, 0x840883de088108204404808810,
  0x1081107bc110210408809011020, 0x10220f78220420811012022041, 0x20441ef0440841022024044082,
  0x40883de0881082044048088104, 0x81107bc1102104088090110208, 0x10220f782204208110120220410,
  0x441ef04408410220240440821, 0x883de08810820440480881042, 0x1107bc11021040880901102084,
  0x220f7822042081101202204108, 0x441ef044084102202404408210, 0x883de088108204404808810420,
  0x1107bc110210408809011020840, 0x20f78220420811012022041081, 0x41ef0440841022024044082102,
  0x83de0881082044048088104204, 0x107bc1102104088090110208408, 0xf782204208110120220410811,
  0x1ef04408410220240440821022, 0x3de08810820440480881042044, 0x7bc11021040880901102084088,
  0xf7822042081101202204108110, 0x1ef044084102202404408210220, 0x1de088108204404808810420441,
  0x1bc110210408809011020840883, 0x178220420811012022041081107, 0xf044084102202404408210220f
]

private def R2 (v : ℕ) : ℕ := rows2[v]?.getD 0
private def R3 (v : ℕ) : ℕ := rows3[v]?.getD 0
private def R4 (v : ℕ) : ℕ := rows4[v]?.getD 0
private def R5 (v : ℕ) : ℕ := rows5[v]?.getD 0

private def t2 (i j : Fin 105) : Bool := (R2 i.val).testBit j.val

private def sub105 (a b : ℕ) : ℕ := (a + 105 - b) % 105
private def add105 (a b : ℕ) : ℕ := (a + b) % 105

private lemma sub105_lt (a b : ℕ) : sub105 a b < 105 := Nat.mod_lt _ (by omega)

private lemma add105_sub105 (a d : ℕ) (ha : a < 105) (hd : d < 105) :
    add105 (sub105 a d) d = a := by
  unfold add105 sub105; omega

private lemma sub105_sub105 (a b d : ℕ) (ha : a < 105) (hb : b < 105) (hd : d < 105) :
    sub105 (sub105 a d) (sub105 b d) = sub105 a b := by
  unfold sub105
  by_cases had : d ≤ a <;> by_cases hbd : d ≤ b
  · have h1 : (a + 105 - d) % 105 = a - d := by omega
    have h2 : (b + 105 - d) % 105 = b - d := by omega
    rw [h1, h2]; congr 1; omega
  · have h1 : (a + 105 - d) % 105 = a - d := by omega
    have h2 : (b + 105 - d) % 105 = b + 105 - d := by omega
    rw [h1, h2]; omega
  · have h1 : (a + 105 - d) % 105 = a + 105 - d := by omega
    have h2 : (b + 105 - d) % 105 = b - d := by omega
    rw [h1, h2]; omega
  · have h1 : (a + 105 - d) % 105 = a + 105 - d := by omega
    have h2 : (b + 105 - d) % 105 = b + 105 - d := by omega
    rw [h1, h2]; congr 1; omega

private lemma sub105_self (a : ℕ) (_ha : a < 105) : sub105 a a = 0 := by
  unfold sub105; omega

private def cdist (a b : Fin 105) : ℕ := min (sub105 a.val b.val) (sub105 b.val a.val)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t2_eq_cayley : ∀ a b : Fin 105, t2 a b = S_mask.testBit (sub105 a.val b.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R2_symm : ∀ a b : Fin 105, (R2 a.val).testBit b.val = (R2 b.val).testBit a.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_symm : ∀ a b : Fin 105, (R3 a.val).testBit b.val = (R3 b.val).testBit a.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_symm : ∀ a b : Fin 105, (R4 a.val).testBit b.val = (R4 b.val).testBit a.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R5_symm : ∀ a b : Fin 105, (R5 a.val).testBit b.val = (R5 b.val).testBit a.val := by
  decide +kernel

private lemma R2_irrefl : ∀ a : Fin 105, (R2 a.val).testBit a.val = false := by decide +kernel
private lemma R3_irrefl : ∀ a : Fin 105, (R3 a.val).testBit a.val = false := by decide +kernel
private lemma R4_irrefl : ∀ a : Fin 105, (R4 a.val).testBit a.val = false := by decide +kernel
private lemma R5_irrefl : ∀ a : Fin 105, (R5 a.val).testBit a.val = false := by decide +kernel

private def G : SimpleGraph (Fin 105) where
  Adj i j := t2 i j = true
  symm := ⟨fun i j h => by simpa [t2, R2_symm i j] using h⟩
  loopless := ⟨fun i h => by simp [t2, R2_irrefl i] at h⟩

private def shift (d x : Fin 105) : Fin 105 := ⟨sub105 x.val d.val, sub105_lt _ _⟩

private lemma shift_inj (d : Fin 105) : Function.Injective (shift d) := by
  intro x y h
  have hv : sub105 x.val d.val = sub105 y.val d.val := congrArg Fin.val h
  have := congrArg (fun z => add105 z d.val) hv
  rw [add105_sub105 x.val d.val x.isLt d.isLt, add105_sub105 y.val d.val y.isLt d.isLt] at this
  exact Fin.ext this

private lemma shift_adj (d a b : Fin 105) : t2 (shift d a) (shift d b) = t2 a b := by
  rw [t2_eq_cayley, t2_eq_cayley]
  simp only [shift, sub105_sub105 a.val b.val d.val a.isLt b.isLt d.isLt]

private lemma shift_cdist (d a b : Fin 105) : cdist (shift d a) (shift d b) = cdist a b := by
  simp only [cdist, shift, sub105_sub105 a.val b.val d.val a.isLt b.isLt d.isLt,
    sub105_sub105 b.val a.val d.val b.isLt a.isLt d.isLt]

private lemma edge_zero_disjoint : ∀ b : Fin 105, t2 0 b = true → (R2 0 &&& R2 b.val) = 0 := by
  decide +kernel

private lemma triangle_free : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  let b' := shift a b
  let c' := shift a c
  have h0b : t2 0 b' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub105_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hab
  have h0c : t2 0 c' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub105_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hac
  have hbc' : t2 b' c' = true := by rw [shift_adj]; exact hbc
  have hz := congrArg (fun m : ℕ => m.testBit c'.val) (edge_zero_disjoint b' h0b)
  change (R2 0).testBit c'.val = true at h0c
  change (R2 b'.val).testBit c'.val = true at hbc'
  simp [Nat.testBit_and, h0c, hbc'] at hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_imp : ∀ a b : Fin 105,
    (R3 a.val).testBit b.val = true → t2 a b = true ∨ (a ≠ b ∧ cdist a b < 3) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_imp : ∀ a b : Fin 105,
    (R4 a.val).testBit b.val = true → t2 a b = true ∨ (a ≠ b ∧ cdist a b < 4) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R5_imp : ∀ a b : Fin 105,
    (R5 a.val).testBit b.val = true → t2 a b = true ∨ (a ≠ b ∧ cdist a b < 5) := by
  decide +kernel

private def invG (g : ℕ) (x : Fin 105) : Fin 105 := ⟨sub105 g x.val, sub105_lt _ _⟩

private lemma invG_invol (g : ℕ) (hg : g < 105) (x : Fin 105) :
    invG g (invG g x) = x := by
  apply Fin.ext; simp only [invG, sub105]; omega

private lemma invG_inj (g : ℕ) (hg : g < 105) : Function.Injective (invG g) :=
  fun _ _ h => by have := congrArg (invG g) h; rwa [invG_invol g hg, invG_invol g hg] at this

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R2_inv2 : ∀ a b : Fin 105,
    (R2 (invG 2 a).val).testBit (invG 2 b).val = (R2 a.val).testBit b.val := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_inv3 : ∀ a b : Fin 105,
    (R3 (invG 3 a).val).testBit (invG 3 b).val = (R3 a.val).testBit b.val := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_inv4 : ∀ a b : Fin 105,
    (R4 (invG 4 a).val).testBit (invG 4 b).val = (R4 a.val).testBit b.val := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R5_inv5 : ∀ a b : Fin 105,
    (R5 (invG 5 a).val).testBit (invG 5 b).val = (R5 a.val).testBit b.val := by decide +kernel

private lemma adj_of_one : t2 0 ⟨1, by omega⟩ = true := by decide

/- Generic pure-kernel certificate verifier parameterized by a symmetric loopless row oracle `R`. -/

private def IndepR (R : ℕ → ℕ) (s : Finset (Fin 105)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (R x.val).testBit y.val = false

private def P (R : ℕ → ℕ) (m k : ℕ) : Prop :=
  ∀ s : Finset (Fin 105), (∀ x ∈ s, m.testBit x.val = true) → IndepR R s → s.card < k

private def clrBit (m v : ℕ) : ℕ := m ^^^ (m &&& 2 ^ v)

private def clrv (R : ℕ → ℕ) (m v : ℕ) : ℕ :=
  let m' := clrBit m v
  m' ^^^ (m' &&& R v)

private def rem2 (m a b : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b))
private def rem3 (m a b c : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c))
private def rem4 (m a b c d : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d))
private def rem5 (m a b c d e : ℕ) : ℕ :=
  m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d ||| 2 ^ e))

private lemma tb_clrBit {m v x : ℕ} (h : m.testBit x = true) (hx : x ≠ v) :
    (clrBit m v).testBit x = true := by
  simp [clrBit, Nat.testBit_xor, Nat.testBit_and, h, Nat.testBit_two_pow_of_ne hx.symm]

private lemma tb_clear {r q x : ℕ} (h : r.testBit x = true) (hq : q.testBit x = false) :
    (r ^^^ (r &&& q)).testBit x = true := by
  simp [Nat.testBit_xor, Nat.testBit_and, h, hq]

private lemma mem_clrv {R : ℕ → ℕ} {m v x : ℕ} (hm : m.testBit x = true) (hv : x ≠ v)
    (hn : (R v).testBit x = false) : (clrv R m v).testBit x = true :=
  tb_clear (tb_clrBit hm hv) hn

private lemma indepR_mono {R : ℕ → ℕ} {s s' : Finset (Fin 105)} (hsub : s' ⊆ s)
    (h : IndepR R s) : IndepR R s' :=
  fun x hx y hy hne => h x (hsub hx) y (hsub hy) hne

private lemma card_le_erase_add_one {s : Finset (Fin 105)} {a : Fin 105} :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]; omega

private lemma erase_val (s : Finset (Fin 105)) (v : ℕ) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ v := by
  by_cases hv : v < 105
  · refine ⟨s.erase ⟨v, hv⟩, Finset.erase_subset _ _, card_le_erase_add_one, fun x hx h => ?_⟩
    exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
  · exact ⟨s, subset_rfl, by omega, fun x _ h => hv (h ▸ x.isLt)⟩

private lemma pair_erase {R : ℕ → ℕ}
    (s : Finset (Fin 105)) (a b : ℕ) (hind : IndepR R s) (hab : (R a).testBit b = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b := by
  by_cases hvs : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := hvs
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    refine ⟨fun h => hyx (Fin.ext (h.trans hxa.symm)), fun hyb => ?_⟩
    have hfalse := hind x hx y hys hyx.symm
    rw [hxa, hyb] at hfalse
    simp [hab] at hfalse
  · push Not at hvs
    obtain ⟨s', hss, hc, hv⟩ := erase_val s b
    exact ⟨s', hss, hc, fun x hx => ⟨hvs x (hss hx), hv x hx⟩⟩

private lemma tri_erase {R : ℕ → ℕ}
    (s : Finset (Fin 105)) (a b c : ℕ) (hind : IndepR R s)
    (hab : (R a).testBit b = true) (hac : (R a).testBit c = true) (hbc : (R b).testBit c = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c := by
  by_cases ha : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := ha
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    refine ⟨fun h => hyx (Fin.ext (h.trans hxa.symm)), fun hyb => ?_, fun hyc => ?_⟩
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyb] at hf; simp [hab] at hf
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyc] at hf; simp [hac] at hf
  · push Not at ha
    obtain ⟨s', hss, hc, hv⟩ := pair_erase s b c hind hbc
    exact ⟨s', hss, hc, fun x hx => ⟨ha x (hss hx), (hv x hx).1, (hv x hx).2⟩⟩

private lemma quad_erase {R : ℕ → ℕ}
    (s : Finset (Fin 105)) (a b c d : ℕ) (hind : IndepR R s)
    (hab : (R a).testBit b = true) (hac : (R a).testBit c = true) (had : (R a).testBit d = true)
    (hbc : (R b).testBit c = true) (hbd : (R b).testBit d = true) (hcd : (R c).testBit d = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧
      ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c ∧ x.val ≠ d := by
  by_cases ha : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := ha
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    refine ⟨fun h => hyx (Fin.ext (h.trans hxa.symm)), fun hyb => ?_, fun hyc => ?_, fun hyd => ?_⟩
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyb] at hf; simp [hab] at hf
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyc] at hf; simp [hac] at hf
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyd] at hf; simp [had] at hf
  · push Not at ha
    obtain ⟨s', hss, hc, hv⟩ := tri_erase s b c d hind hbc hbd hcd
    exact ⟨s', hss, hc, fun x hx => ⟨ha x (hss hx), (hv x hx).1, (hv x hx).2.1, (hv x hx).2.2⟩⟩

private lemma c5_erase {R : ℕ → ℕ}
    (s : Finset (Fin 105)) (a b c d e : ℕ) (hind : IndepR R s)
    (hab : (R a).testBit b = true) (hbc : (R b).testBit c = true)
    (hcd : (R c).testBit d = true) (hde : (R d).testBit e = true)
    (hea : (R e).testBit a = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 2 ∧
      ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c ∧ x.val ≠ d ∧ x.val ≠ e := by
  by_cases ha : ∃ u ∈ s, u.val = a
  · obtain ⟨u, hu, hua⟩ := ha
    have hne_b : ∀ x ∈ s.erase u, x.val ≠ b := by
      intro x hx hxb
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hf := hind u hu x hxs hxu.symm; rw [hua, hxb] at hf; simp [hab] at hf
    have hne_e : ∀ x ∈ s.erase u, x.val ≠ e := by
      intro x hx hxe
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hf := hind x hxs u hu hxu; rw [hxe, hua] at hf; simp [hea] at hf
    obtain ⟨s', hs'sub, hs'card, hs'av⟩ :=
      pair_erase (s.erase u) c d (indepR_mono (erase_subset _ _) hind) hcd
    refine ⟨s', hs'sub.trans (erase_subset _ _), ?_, fun x hx => ?_⟩
    · have := card_le_erase_add_one (s := s) (a := u); omega
    · have hxu := hs'sub hx
      exact ⟨fun h => (mem_erase.mp hxu).1 (Fin.ext (h.trans hua.symm)),
        hne_b x hxu, (hs'av x hx).1, (hs'av x hx).2, hne_e x hxu⟩
  · push Not at ha
    obtain ⟨s1, hs1sub, hs1card, hs1av⟩ := pair_erase s b c hind hbc
    obtain ⟨s2, hs2sub, hs2card, hs2av⟩ :=
      pair_erase s1 d e (indepR_mono hs1sub hind) hde
    refine ⟨s2, hs2sub.trans hs1sub, by omega, fun x hx => ?_⟩
    have hx1 := hs2sub hx
    exact ⟨ha x (hs1sub hx1), (hs1av x hx1).1, (hs1av x hx1).2, (hs2av x hx).1, (hs2av x hx).2⟩

private lemma P_branch {R : ℕ → ℕ} (m v k : ℕ)
    (h1 : P R (clrv R m v) k) (h2 : P R (clrBit m v) (k + 1)) : P R m (k + 1) := by
  intro s hs hind
  by_cases hvs : ∃ a ∈ s, a.val = v
  · obtain ⟨a, ha, hav⟩ := hvs
    have hsub : ∀ x ∈ s.erase a, (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxa, hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun h => hxa (Fin.ext (h.trans hav.symm))
      exact mem_clrv (hs x hxs) hne (hav ▸ hind a ha x hxs hxa.symm)
    have := h1 _ hsub (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one ha; omega
  · push Not at hvs
    exact h2 s (fun x hx => tb_clrBit (hs x hx) (hvs x hx)) hind

private def neighborsWithinB (R : ℕ → ℕ) (m v a b : ℕ) : Bool :=
  let row := m &&& R v
  row == (row &&& (2 ^ a ||| 2 ^ b))

private lemma neighbor_mem {R : ℕ → ℕ} {m v a b x : ℕ} (h : neighborsWithinB R m v a b = true)
    (hm : m.testBit x = true) (hx : (R v).testBit x = true) : x = a ∨ x = b := by
  simp only [neighborsWithinB, beq_iff_eq] at h
  have hb := congrArg (fun y : ℕ => y.testBit x) h
  by_contra! hn
  simp [Nat.testBit_and, Nat.testBit_or, hm, hx,
    Nat.testBit_two_pow_of_ne hn.1.symm, Nat.testBit_two_pow_of_ne hn.2.symm] at hb

private lemma P_simp1 {R : ℕ → ℕ} (m v a k : ℕ) (hn : neighborsWithinB R m v a a = true)
    (hi : P R (clrv R m v) k) : P R m (k + 1) := by
  intro s hs hind
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans huv.symm)))
        (huv ▸ hind u hu x hxs hxu.symm)
    have := hi _ hmem (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv R m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      all_goals exact hav x hx h
    have := hi _ hmem (indepR_mono hsub hind); omega

private lemma P_simp2 {R : ℕ → ℕ}
    (m v a b k : ℕ) (hn : neighborsWithinB R m v a b = true)
    (hab : (R a).testBit b = true) (hi : P R (clrv R m v) k) : P R m (k + 1) := by
  intro s hs hind
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans huv.symm)))
        (huv ▸ hind u hu x hxs hxu.symm)
    have := hi _ hmem (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := pair_erase s a b hind hab
    have hmem : ∀ x ∈ s', (clrv R m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      · exact (hav x hx).1 h
      · exact (hav x hx).2 h
    have := hi _ hmem (indepR_mono hsub hind); omega

private def domB (R : ℕ → ℕ) (m u v : ℕ) : Bool :=
  (decide (u < 105)) && m.testBit u && (R u).testBit v &&
    (let nu := m &&& R u
     nu == (nu &&& (R v ||| 2 ^ v)))

private lemma P_dom {R : ℕ → ℕ} (hsym : ∀ a b : Fin 105, (R a.val).testBit b.val = (R b.val).testBit a.val)
    (hirr : ∀ a : Fin 105, (R a.val).testBit a.val = false)
    (m u v k : ℕ) (hd : domB R m u v = true) (hch : P R (clrBit m v) k) : P R m k := by
  simp only [domB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨⟨⟨hu105, hmu⟩, huv⟩, hsub_nu⟩ := hd
  intro s hs hind
  by_cases hv : ∃ w ∈ s, w.val = v
  · obtain ⟨w, hw, hwv⟩ := hv
    let u' : Fin 105 := ⟨u, hu105⟩
    have huw : u' ≠ w := by
      intro h; have h1 := hirr u'
      have : u' = w := h
      have huv' : (R u'.val).testBit u'.val = true := by
        simpa [u', ← hwv, ← congrArg Fin.val this] using huv
      simp [h1] at huv'
    have hu_not_s : u' ∉ s := by
      intro hus
      have hf := hind u' hus w hw huw
      change (R u).testBit w.val = false at hf
      rw [hwv] at hf; simp [huv] at hf
    let s' := insert u' (s.erase w)
    have hs'_card : s'.card = s.card := by
      rw [card_insert_of_notMem (fun h => hu_not_s (mem_of_mem_erase h)), card_erase_add_one hw]
    have hs'_mem : ∀ x ∈ s', (clrBit m v).testBit x.val = true := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact tb_clrBit hmu (fun h => huw (Fin.ext (h.trans hwv.symm)))
      · obtain ⟨hxw, hxs⟩ := mem_erase.mp hx
        exact tb_clrBit (hs x hxs) (fun h => hxw (Fin.ext (h.trans hwv.symm)))
    have hs'_ind : IndepR R s' := by
      have hnu_imp : ∀ x ∈ s.erase w, (R u).testBit x.val = false := by
        intro x hx
        obtain ⟨hxw, hxs⟩ := mem_erase.mp hx
        have hxv : x.val ≠ v := fun h => hxw (Fin.ext (h.trans hwv.symm))
        by_contra! htrue
        have htr : (R u).testBit x.val = true := by simpa using htrue
        have hb := congrArg (fun y : ℕ => y.testBit x.val) hsub_nu
        have hmx := hs x hxs
        have hwf := hind w hw x hxs hxw.symm
        rw [hwv] at hwf
        simp [Nat.testBit_and, Nat.testBit_or, hmx, htr, hwf,
          Nat.testBit_two_pow_of_ne hxv.symm] at hb
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact absurd rfl hne
      · exact hnu_imp y hy
      · rw [hsym x u']; exact hnu_imp x hx
      · exact hind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hne
    rw [← hs'_card]
    exact hch s' hs'_mem hs'_ind
  · push Not at hv
    exact hch s (fun x hx => tb_clrBit (hs x hx) (hv x hx)) hind

private lemma P_fold_single {R : ℕ → ℕ} (m v a b k : ℕ) (hn : neighborsWithinB R m v a b = true)
    (hi : P R (clrv R m v) (k + 1)) (s : Finset (Fin 105))
    (hs : ∀ x ∈ s, m.testBit x.val = true) (hind : IndepR R s)
    (hkeep : ∀ x ∈ s, x.val ≠ b) : s.card < k + 2 := by
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans huv.symm)))
        (huv ▸ hind u hu x hxs hxu.symm)
    have := hi _ hmem (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv R m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      · exact hav x hx h
      · exact hkeep x (hsub hx) h
    have := hi _ hmem (indepR_mono hsub hind); omega

private lemma P_fold {R : ℕ → ℕ} (m v a b k : ℕ) (hn : neighborsWithinB R m v a b = true)
    (hi : P R (clrv R m v) (k + 1)) (hb : P R (clrv R (clrv R m a) b) k) : P R m (k + 2) := by
  intro s hs hind
  by_cases ha : ∃ u ∈ s, u.val = a
  · by_cases hb' : ∃ w ∈ s, w.val = b
    · obtain ⟨u, hu, hua⟩ := ha
      obtain ⟨w, hw, hwb⟩ := hb'
      let rem := (s.erase u).erase w
      have hmem : ∀ x ∈ rem, (clrv R (clrv R m a) b).testBit x.val = true := by
        intro x hx
        obtain ⟨hxw, hx'⟩ := mem_erase.mp hx
        obtain ⟨hxu, hxs⟩ := mem_erase.mp hx'
        have hxa : x.val ≠ a := fun he => hxu (Fin.ext (he.trans hua.symm))
        have hxb : x.val ≠ b := fun he => hxw (Fin.ext (he.trans hwb.symm))
        exact mem_clrv (mem_clrv (hs x hxs) hxa (hua ▸ hind u hu x hxs hxu.symm))
          hxb (hwb ▸ hind w hw x hxs hxw.symm)
      have hsmall := hb _ hmem (indepR_mono ((erase_subset _ _).trans (erase_subset _ _)) hind)
      have hcu := card_le_erase_add_one (s := s) (a := u)
      have hcw : (s.erase u).card ≤ rem.card + 1 := card_le_erase_add_one (s := s.erase u) (a := w)
      omega
    · exact P_fold_single m v a b k hn hi s hs hind (by simpa using hb')
  · have hsym : neighborsWithinB R m v b a = true := by
      simpa [neighborsWithinB, Nat.or_comm] using hn
    exact P_fold_single m v b a k hsym hi s hs hind (by simpa using ha)

private def top (m : ℕ) : ℕ :=
  let (a, m) := if m >>> 64 = 0 then (0, m) else (64, m >>> 64)
  let (b, m) := if m >>> 32 = 0 then (a, m) else (a + 32, m >>> 32)
  let (c, m) := if m >>> 16 = 0 then (b, m) else (b + 16, m >>> 16)
  let (d, m) := if m >>> 8 = 0 then (c, m) else (c + 8, m >>> 8)
  let (e, m) := if m >>> 4 = 0 then (d, m) else (d + 4, m >>> 4)
  let (f, m) := if m >>> 2 = 0 then (e, m) else (e + 2, m >>> 2)
  if m >>> 1 = 0 then f else f + 1

private def smallMask : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => if m = 0 then true else smallMask k (clrBit m (top m))

private lemma smallMask_sound {R : ℕ → ℕ} (k m : ℕ) (h : smallMask k m = true) : P R m k := by
  induction k generalizing m with
  | zero => simp [smallMask] at h
  | succ k ih =>
    intro s hs hind
    by_cases hzero : m = 0
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa [hzero] using hs x hx)
      simp [he]
    · have ht : smallMask k (clrBit m (top m)) = true := by simpa [smallMask, hzero] using h
      obtain ⟨s', hsub, hcard, hav⟩ := erase_val s (top m)
      have hm : ∀ x ∈ s', (clrBit m (top m)).testBit x.val = true := fun x hx =>
        tb_clrBit (hs x (hsub hx)) (hav x hx)
      have := ih _ ht s' hm (indepR_mono hsub hind); omega

private def checkEdges (R : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], m, k => smallMask k m
  | (a, b) :: rest, m, k =>
    match k with
    | 0 => false
    | k' + 1 => (R a).testBit b && checkEdges R rest (rem2 m a b) k'

private lemma checkEdges_sound {R : ℕ → ℕ}
    (es : List (ℕ × ℕ)) : ∀ m k, checkEdges R es m k = true → P R m k := by
  induction es with
  | nil => intro m k h; exact smallMask_sound k m h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro m k h
    cases k with
    | zero => simp [checkEdges] at h
    | succ k' =>
      simp only [checkEdges, Bool.and_eq_true] at h
      obtain ⟨hab, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := pair_erase s a b hind hab
      have hm : ∀ x ∈ s', (rem2 m a b).testBit x.val = true := by
        intro x hx; obtain ⟨ha, hb⟩ := hav x hx
        simp [rem2, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm]
      have := ih _ _ hrest s' hm (indepR_mono hsub hind); omega

private def checkC5s (R : ℕ → ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], es, m, k => checkEdges R es m k
  | (a, b, c, d, e) :: rest, es, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      (R a).testBit b && (R b).testBit c && (R c).testBit d &&
      (R d).testBit e && (R e).testBit a &&
      checkC5s R rest es (rem5 m a b c d e) k'

private lemma checkC5s_sound {R : ℕ → ℕ}
    (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkC5s R cs es m k = true → P R m k := by
  induction cs with
  | nil => intro m k h; exact checkEdges_sound es m k h
  | cons t rest ih =>
    rcases t with ⟨a, b, c, d, e⟩
    intro m k h
    match k with
    | 0 => simp [checkC5s] at h
    | 1 => simp [checkC5s] at h
    | k' + 2 =>
      simp only [checkC5s, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hea⟩, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := c5_erase s a b c d e hind hab hbc hcd hde hea
      have hm : ∀ x ∈ s', (rem5 m a b c d e).testBit x.val = true := by
        intro x hx; obtain ⟨ha, hb, hc, hd, he⟩ := hav x hx
        simp [rem5, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm, hc.symm, hd.symm, he.symm]
      have := ih _ _ hrest s' hm (indepR_mono hsub hind); omega

private def checkTris (R : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], cs, es, m, k => checkC5s R cs es m k
  | (a, b, c) :: rest, cs, es, m, k =>
    match k with
    | 0 => false
    | k' + 1 =>
      (R a).testBit b && (R a).testBit c && (R b).testBit c &&
      checkTris R rest cs es (rem3 m a b c) k'

private lemma checkTris_sound {R : ℕ → ℕ}
    (ts : List (ℕ × ℕ × ℕ)) (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkTris R ts cs es m k = true → P R m k := by
  induction ts with
  | nil => intro m k h; exact checkC5s_sound cs es m k h
  | cons t rest ih =>
    rcases t with ⟨a, b, c⟩
    intro m k h
    cases k with
    | zero => simp [checkTris] at h
    | succ k' =>
      simp only [checkTris, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hab, hac⟩, hbc⟩, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := tri_erase s a b c hind hab hac hbc
      have hm : ∀ x ∈ s', (rem3 m a b c).testBit x.val = true := by
        intro x hx; obtain ⟨ha, hb, hc⟩ := hav x hx
        simp [rem3, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm, hc.symm]
      have := ih _ _ hrest s' hm (indepR_mono hsub hind); omega

private def checkQuads (R : ℕ → ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], ts, cs, es, m, k => checkTris R ts cs es m k
  | (a, b, c, d) :: rest, ts, cs, es, m, k =>
    match k with
    | 0 => false
    | k' + 1 =>
      (R a).testBit b && (R a).testBit c && (R a).testBit d &&
      (R b).testBit c && (R b).testBit d && (R c).testBit d &&
      checkQuads R rest ts cs es (rem4 m a b c d) k'

private lemma checkQuads_sound {R : ℕ → ℕ}
    (qs : List (ℕ × ℕ × ℕ × ℕ)) (ts : List (ℕ × ℕ × ℕ))
    (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkQuads R qs ts cs es m k = true → P R m k := by
  induction qs with
  | nil => intro m k h; exact checkTris_sound ts cs es m k h
  | cons q rest ih =>
    rcases q with ⟨a, b, c, d⟩
    intro m k h
    cases k with
    | zero => simp [checkQuads] at h
    | succ k' =>
      simp only [checkQuads, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := quad_erase s a b c d hind hab hac had hbc hbd hcd
      have hm : ∀ x ∈ s', (rem4 m a b c d).testBit x.val = true := by
        intro x hx; obtain ⟨ha, hb, hc, hd⟩ := hav x hx
        simp [rem4, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm, hc.symm, hd.symm]
      have := ih _ _ hrest s' hm (indepR_mono hsub hind); omega

private inductive Cert
  | E : Cert
  | M : List (ℕ × ℕ) → Cert
  | C : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Cert
  | K : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Cert
  | S1 : ℕ → ℕ → Cert → Cert
  | S2 : ℕ → ℕ → ℕ → Cert → Cert
  | D : ℕ → ℕ → Cert → Cert
  | F : ℕ → ℕ → ℕ → Cert → Cert → Cert
  | B : ℕ → Cert → Cert → Cert

private def verify (R : ℕ → ℕ) : Cert → ℕ → ℕ → Bool
  | .E, m, k => smallMask k m
  | .M es, m, k => checkEdges R es m k
  | .C cs es, m, k => checkC5s R cs es m k
  | .K qs ts cs es, m, k => checkQuads R qs ts cs es m k
  | .S1 v a c, m, k =>
    match k with
    | 0 => false
    | k' + 1 => neighborsWithinB R m v a a && verify R c (clrv R m v) k'
  | .S2 v a b c, m, k =>
    match k with
    | 0 => false
    | k' + 1 => neighborsWithinB R m v a b && (R a).testBit b && verify R c (clrv R m v) k'
  | .D u v c, m, k => domB R m u v && verify R c (clrBit m v) k
  | .F v a b ci cab, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      neighborsWithinB R m v a b &&
      verify R ci (clrv R m v) (k' + 1) &&
      verify R cab (clrv R (clrv R m a) b) k'
  | .B v ci co, m, k =>
    match k with
    | 0 => false
    | k' + 1 => verify R ci (clrv R m v) k' && verify R co (clrBit m v) (k' + 1)

private lemma verify_sound {R : ℕ → ℕ}
    (hsym : ∀ a b : Fin 105, (R a.val).testBit b.val = (R b.val).testBit a.val)
    (hirr : ∀ a : Fin 105, (R a.val).testBit a.val = false)
    (c : Cert) : ∀ m k, verify R c m k = true → P R m k := by
  induction c with
  | E => intro m k h; exact smallMask_sound k m h
  | M es => intro m k h; exact checkEdges_sound es m k h
  | C cs es => intro m k h; exact checkC5s_sound cs es m k h
  | K qs ts cs es => intro m k h; exact checkQuads_sound qs ts cs es m k h
  | S1 v a c ih =>
    intro m k h
    cases k with
    | zero => simp [verify] at h
    | succ k' =>
      simp only [verify, Bool.and_eq_true] at h
      exact P_simp1 m v a k' h.1 (ih _ _ h.2)
  | S2 v a b c ih =>
    intro m k h
    cases k with
    | zero => simp [verify] at h
    | succ k' =>
      simp only [verify, Bool.and_eq_true] at h
      exact P_simp2 m v a b k' h.1.1 h.1.2 (ih _ _ h.2)
  | D u v c ih =>
    intro m k h
    simp only [verify, Bool.and_eq_true] at h
    exact P_dom hsym hirr m u v k h.1 (ih _ _ h.2)
  | F v a b ci cab ihi ihab =>
    intro m k h
    match k with
    | 0 => simp [verify] at h
    | 1 => simp [verify] at h
    | k' + 2 =>
      simp only [verify, Bool.and_eq_true] at h
      exact P_fold m v a b k' h.1.1 (ihi _ _ h.1.2) (ihab _ _ h.2)
  | B v ci co ihi iho =>
    intro m k h
    cases k with
    | zero => simp [verify] at h
    | succ k' =>
      simp only [verify, Bool.and_eq_true] at h
      exact P_branch m v k' (ihi _ _ h.1) (iho _ _ h.2)

/-- Involution symmetry reduction step for a mask invariant under `invG g`. -/
private lemma P_sym_step {R : ℕ → ℕ} {g : ℕ} (hg : g < 105)
    (hinvR : ∀ a b : Fin 105, (R (invG g a).val).testBit (invG g b).val = (R a.val).testBit b.val)
    (m v k : ℕ) (hv : v < 105)
    (hinvM : ∀ x : Fin 105, m.testBit (invG g x).val = m.testBit x.val)
    (hin : P R (clrv R m v) k)
    (hout : P R (rem2 m v (invG g ⟨v, hv⟩).val) (k + 1)) : P R m (k + 1) := by
  intro s hs hind
  let v' : Fin 105 := ⟨v, hv⟩
  let iv' : Fin 105 := invG g v'
  by_cases h1 : v' ∈ s
  · have hsub : ∀ x ∈ s.erase v', (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxv, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun h => hxv (Fin.ext h)) (hind v' h1 x hxs hxv.symm)
    have := hin _ hsub (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one h1; omega
  · by_cases h2 : iv' ∈ s
    · let s' := s.image (invG g)
      have hs'_card : s'.card = s.card := card_image_of_injective s (invG_inj g hg)
      have hv_in : v' ∈ s' := by
        rw [mem_image]; exact ⟨iv', h2, invG_invol g hg v'⟩
      have hs'_mem : ∀ x ∈ s', m.testBit x.val = true := by
        intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        rw [hinvM y]; exact hs y hy
      have hs'_ind : IndepR R s' := by
        intro x hx y hy hne
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        rw [hinvR a b]; exact hind a ha b hb (fun h => hne (congrArg _ h))
      have hsub : ∀ x ∈ s'.erase v', (clrv R m v).testBit x.val = true := by
        intro x hx
        obtain ⟨hxv, hxs⟩ := mem_erase.mp hx
        exact mem_clrv (hs'_mem x hxs) (fun h => hxv (Fin.ext h)) (hs'_ind v' hv_in x hxs hxv.symm)
      have := hin _ hsub (indepR_mono (erase_subset _ _) hs'_ind)
      have := card_erase_add_one hv_in; omega
    · have hsub : ∀ x ∈ s, (rem2 m v iv'.val).testBit x.val = true := by
        intro x hx
        have hxv : x.val ≠ v := fun h => h1 (by convert hx using 1; exact Fin.ext h.symm)
        have hxiv : x.val ≠ iv'.val := fun h => h2 (by convert hx using 1; exact Fin.ext h.symm)
        simp [rem2, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x hx, hxv.symm, hxiv.symm]
      exact hout s hsub hind


/- Certificates for minimum cyclic gap `g = 2` (`cap = 16`, 11 spine steps). -/

private def cert_g2_0 : Cert :=
  .B 102 (.F 13 27 52 (.F 42 74 85 (.F 80 90 94 (.F 58 57 72 (.B 61 (.C [(8,9,30,20,99)]
  [(17,83),(24,38),(25,46),(33,65),(49,50),(55,69),(77,98)]) (.F 22 8 65 (.B 60 (.D 49 35 (.S1 49 0 (.M
  [(20,30),(24,25),(33,87),(47,98),(38,77),(55,69),(82,83)]))) (.C
  [(83,17,49,50,82),(24,25,87,77,38),(33,47,46,20,99)] [(9,35),(30,69),(55,98)])) (.M
  [(17,38),(20,30),(24,25),(35,49),(46,60),(50,82),(69,83),(77,98)]))) (.C [(20,30,9,8,99)]
  [(17,38),(22,65),(24,50),(35,49),(55,69),(77,87),(60,61)])) (.S1 38 77 (.F 30 9 20 (.C
  [(49,35,61,60,50),(22,8,87,33,65)] [(25,46),(57,83),(72,82),(98,99)]) (.S1 49 50 (.D 83 57 (.S1 83 0 (.M
  [(22,61),(25,87),(33,65),(72,98)]))))))) (.C
  [(9,30,69,83,82),(22,61,47,33,65),(49,17,38,24,50),(57,25,98,72,58)] [(55,94),(80,90),(77,87)])) (.S1 30
  69 (.F 49 35 50 (.F 24 25 90 (.S1 80 94 (.F 58 57 72 (.D 83 82 (.S1 83 0 (.F 74 8 60 (.F 22 61 65 (.C
  [(99,33,47,46,85)] [(55,87),(77,98)]) (.S1 46 85 (.S1 77 98 (.E)))) (.S1 33 65 (.S1 55 98 (.E)))))) (.S1
  77 87 (.S1 55 65 (.S1 85 99 (.M [(8,22),(60,61)])))))) (.D 94 55 (.S1 77 0 (.D 83 82 (.D 72 33 (.D 65 22
  (.D 61 60 (.D 74 8 (.S1 61 0 (.S1 65 0 (.S1 72 0 (.S1 74 0 (.S1 83 0 (.S1 85 99 (.E))))))))))))))) (.D 83
  57 (.S1 83 0 (.C [(98,47,8,87,55),(46,72,33,99,85)] [(22,65),(58,90),(80,94)])))))) (.B 8 (.F 13 27 52
  (.F 30 20 69 (.F 42 63 85 (.F 88 49 98 (.F 94 55 80 (.F 65 11 33 (.C
  [(101,17,38,24,50),(60,46,25,35,61),(72,58,57,83,82)] [(36,90),(76,77)]) (.S1 24 38 (.M
  [(17,60),(35,101),(36,46),(57,58),(61,82)]))) (.S1 33 72 (.D 58 57 (.S1 58 0 (.C
  [(77,11,25,24,38),(17,60,50,82,83)] [(35,61),(36,46)]))))) (.D 38 24 (.S1 38 0 (.S1 46 60 (.S1 61 82 (.D
  83 57 (.D 94 80 (.D 101 58 (.S1 83 0 (.S1 94 0 (.S1 101 0 (.M [(11,65),(33,76)])))))))))))) (.D 38 17
  (.S1 38 0 (.S1 88 98 (.F 60 50 61 (.F 82 72 83 (.C [(33,65,11,25,76),(35,36,57,58,101)]
  [(55,94),(80,90)]) (.C [(101,35,36,90,80)] [(11,65),(25,76),(55,94)])) (.S1 25 57 (.S1 83 0 (.M
  [(33,65),(55,94),(58,72),(80,90)])))))))) (.S1 42 85 (.S1 80 94 (.C
  [(58,57,25,98,72),(24,38,17,49,50),(11,65,33,76,77)] [(35,36),(60,61)])))) (.S1 30 69 (.D 85 46 (.S1 85 0
  (.F 60 50 61 (.F 82 72 83 (.F 33 65 76 (.F 55 94 98 (.D 88 49 (.S1 88 0 (.C
  [(63,24,25,11,77),(35,36,57,58,101)] [(80,90)]))) (.S1 11 90 (.S1 24 63 (.D 49 35 (.S1 49 0 (.S1 57 58
  (.E))))))) (.S1 24 63 (.D 94 80 (.S1 94 0 (.M [(35,101),(36,98),(49,88),(57,58)]))))) (.D 88 49 (.S1 88 0
  (.F 36 35 90 (.D 101 80 (.D 94 55 (.D 65 11 (.S1 65 0 (.S1 94 0 (.S1 101 0 (.C [(76,25,24,63,77)]
  []))))))) (.D 65 55 (.E)))))) (.D 83 57 (.S1 25 98 (.S1 63 77 (.S1 83 0 (.S1 88 0 (.M
  [(33,65),(55,94),(58,72),(80,90)]))))))))))) (.B 50 (.F 94 55 80 (.F 65 22 33 (.B 20 (.S1 42 85 (.D 103
  77 (.S1 103 0 (.C [(9,35,25,87,88),(13,27,17,38,92)] [(47,61),(57,83),(58,90),(72,98),(69,70)])))) (.F 99
  85 98 (.F 72 46 58 (.B 9 (.S1 42 74 (.D 103 77 (.S1 103 0 (.M
  [(13,27),(17,83),(38,92),(25,57),(47,90),(61,87),(69,70)])))) (.F 63 42 77 (.F 74 35 88 (.C
  [(90,17,27,70,69)] [(13,52),(25,87),(57,83),(30,103),(47,61),(38,92)]) (.M
  [(13,92),(27,70),(17,38),(30,69),(47,90),(57,83),(52,103)])) (.S1 88 0 (.M
  [(13,92),(27,70),(17,83),(25,57),(35,61),(30,69),(47,90)])))) (.C
  [(61,35,9,88,87),(63,42,52,38,77),(17,27,70,69,83)] [(13,92),(30,103)])) (.D 63 9 (.D 74 35 (.S1 61 87
  (.S1 63 0 (.S1 74 0 (.M [(13,92),(27,70),(17,38),(30,69),(52,103),(57,83),(58,90)])))))))) (.F 58 57 90
  (.F 83 17 69 (.C [(103,30,9,63,77)] [(13,92),(27,70),(20,46),(25,98),(35,74),(38,52),(42,85)]) (.D 92 13
  (.S1 92 0 (.M [(9,35),(20,74),(46,85),(25,98),(42,52),(63,77)])))) (.D 98 77 (.S1 98 0 (.M
  [(9,63),(30,103),(13,92),(27,70),(20,46),(35,74),(38,52),(42,85)]))))) (.F 22 61 88 (.F 27 13 17 (.D 83
  57 (.S1 58 72 (.S1 83 0 (.C [(25,35,74,20,46),(92,30,9,52,38)] [(33,47),(42,63),(77,103),(85,99)])))) (.M
  [(9,30),(20,74),(46,72),(25,35),(33,47),(42,63),(57,58),(77,103),(85,99)])) (.C [(103,30,20,63,77)]
  [(13,27),(17,83),(38,92),(25,46),(33,72),(42,52),(57,58),(85,99)]))) (.B 61 (.F 94 55 80 (.F 65 11 33 (.B
  38 (.S1 13 27 (.C [(101,58,57,83,69),(72,46,20,99,98),(30,9,63,49,103)]
  [(25,76),(36,90),(42,85),(74,88)])) (.B 63 (.S1 74 88 (.C [(52,13,92,30,103),(27,17,83,69,70)]
  [(25,46),(36,57),(58,101),(72,98),(76,90),(85,99)])) (.B 90 (.D 83 57 (.S1 83 0 (.S1 101 0 (.F 25 46 98
  (.S1 72 0 (.S1 77 103 (.C [(27,13,92,49,70),(30,9,88,74,20)] [(42,52),(85,99)]))) (.D 74 42 (.S1 74 0 (.M
  [(9,30),(13,27),(49,70),(52,103)]))))))) (.F 24 25 103 (.S1 76 77 (.B 20 (.S1 9 88 (.S1 42 85 (.M
  [(13,27),(17,83),(49,92),(36,57),(58,101),(72,98),(69,70)]))) (.F 74 42 88 (.F 9 30 52 (.F 13 27 92 (.M
  [(17,49),(36,46),(57,83),(58,101),(69,70),(72,98),(85,99)]) (.M
  [(36,46),(57,58),(69,83),(72,98),(85,99)])) (.M
  [(17,27),(36,46),(49,70),(57,83),(58,101),(72,98),(85,99)])) (.S1 99 0 (.M
  [(13,92),(27,70),(17,83),(30,69),(36,57),(46,72),(58,101)]))))) (.S1 9 88 (.D 92 13 (.S1 36 0 (.D 72 58
  (.S1 72 0 (.S1 92 0 (.M [(17,101),(27,70),(20,74),(42,85),(69,83)]))))))))))) (.F 58 57 101 (.C
  [(92,13,27,17,38),(24,63,9,30,103),(52,20,46,85,42)] [(36,98),(49,70),(69,83),(74,88)]) (.D 98 88 (.S1 98
  0 (.C [(103,24,38,70,49)] [(9,63),(30,92),(13,27),(20,74),(46,85),(42,52)]))))) (.F 11 25 77 (.F 27 13 17
  (.D 83 57 (.S1 36 46 (.S1 58 72 (.S1 33 99 (.D 85 42 (.S1 83 0 (.S1 85 0 (.C
  [(74,20,30,9,88),(52,38,92,49,103)] [(24,63)])))))))) (.M
  [(9,88),(20,30),(24,63),(33,72),(36,46),(57,58),(42,74),(85,99)])) (.D 83 17 (.D 27 13 (.S1 27 0 (.S1 36
  0 (.S1 58 72 (.S1 33 99 (.D 85 42 (.S1 83 0 (.S1 85 0 (.M [(9,30),(20,52),(49,92),(74,88)]))))))))))))
  (.B 98 (.F 11 65 90 (.F 22 76 101 (.S1 33 87 (.D 58 57 (.S1 58 0 (.F 85 42 46 (.F 94 40 80 (.F 18 17 69
  (.F 27 13 70 (.F 29 30 83 (.B 9 (.S1 20 74 (.M [(24,38),(49,92)])) (.F 35 49 74 (.C [(63,20,52,38,24)]
  [(60,92),(82,103)]) (.S1 24 38 (.E)))) (.D 52 38 (.S1 24 63 (.D 49 35 (.S1 49 0 (.S1 52 0 (.S1 60 74
  (.E)))))))) (.C [(82,9,30,29,83)] [(20,63),(24,103),(35,74)])) (.S1 29 0 (.C [(74,20,52,9,35)]
  [(13,92),(24,63),(82,103)]))) (.S1 69 0 (.F 27 13 17 (.B 9 (.S1 20 74 (.M [(24,38),(49,92)])) (.F 35 49
  74 (.C [(63,20,52,38,24)] [(60,92),(82,103)]) (.S1 24 38 (.E)))) (.M
  [(9,82),(35,74),(20,63),(24,103)])))) (.F 13 27 92 (.F 24 38 103 (.F 35 9 49 (.S1 82 83 (.S1 17 18 (.C
  [(80,29,30,40,94)] [(69,70)]))) (.M [(18,69),(29,80),(40,83)])) (.S1 9 35 (.M
  [(18,69),(29,80),(40,83)]))) (.S1 9 35 (.S1 24 103 (.M [(18,69),(29,80),(40,83)])))))))) (.S1 18 57 (.D
  94 40 (.S1 94 0 (.F 27 13 70 (.C [(29,30,9,82,83),(85,42,52,20,46)] [(24,103),(38,92),(49,63),(60,74)])
  (.M [(9,30),(20,46),(24,63),(29,83),(42,74),(82,103)])))))) (.S1 18 57 (.D 94 40 (.S1 87 101 (.S1 94 0
  (.C [(103,30,9,35,49),(27,13,52,38,70),(63,20,46,85,42)] [(29,83),(60,74),(82,92)])))))) (.B 17 (.F 13 52
  92 (.F 58 57 72 (.F 40 30 94 (.F 29 55 80 (.S1 69 70 (.F 47 33 46 (.F 65 11 22 (.F 36 35 87 (.F 25 24 76
  (.C [(99,20,63,42,85)] [(9,82),(74,88),(77,103)]) (.M [(9,82),(20,99),(74,88),(42,85)])) (.S1 76 0 (.M
  [(20,99),(24,63),(42,85),(82,103)]))) (.S1 87 0 (.C [(82,9,35,74,20)] [(24,103),(42,63),(85,99)]))) (.S1
  11 77 (.S1 22 88 (.M [(9,35),(24,63),(42,74),(82,103)]))))) (.C [(11,25,24,63,77),(22,36,35,9,88)]
  [(20,46),(33,47),(42,74),(82,103),(85,99)])) (.S1 70 0 (.S1 82 0 (.F 24 25 63 (.C
  [(11,65,22,76,77),(35,36,87,88,74)] [(33,99),(42,85),(46,47)]) (.D 36 22 (.D 47 33 (.S1 36 0 (.S1 47 0
  (.S1 65 0 (.S1 74 88 (.E))))))))))) (.C [(99,20,63,42,85)]
  [(9,88),(30,69),(11,65),(22,76),(24,103),(35,74),(55,94),(70,80),(77,87)])) (.F 24 25 63 (.C
  [(99,33,47,46,85),(11,65,22,76,77),(35,36,87,88,74)] [(29,55),(40,72),(57,58),(69,70),(80,94)]) (.D 36 22
  (.D 47 33 (.S1 36 0 (.S1 47 0 (.D 65 55 (.S1 58 72 (.S1 29 80 (.S1 40 94 (.S1 65 0 (.S1 69 70 (.S1 74 88
  (.E)))))))))))))) (.F 27 13 70 (.B 46 (.D 99 33 (.S1 99 0 (.B 69 (.S1 29 80 (.S1 40 94 (.S1 57 58 (.F 11
  65 77 (.D 76 22 (.S1 76 0 (.S1 87 88 (.C [(74,35,9,52,42),(38,24,63,49,92)] [(82,103)])))) (.S1 24 0 (.M
  [(9,35),(42,52),(49,88),(82,92)])))))) (.F 18 57 80 (.F 58 90 101 (.F 11 65 77 (.F 22 76 88 (.D 87 55 (.D
  94 40 (.S1 87 0 (.S1 94 0 (.F 29 30 83 (.C [(74,35,9,52,42),(38,24,63,49,92)] [(82,103)]) (.M
  [(24,38),(35,74),(49,63),(42,52)])))))) (.S1 35 0 (.D 94 40 (.S1 94 0 (.F 29 30 83 (.M
  [(24,38),(42,63),(52,103),(82,92)]) (.M [(24,38),(42,52)])))))) (.S1 24 0 (.D 94 40 (.S1 94 0 (.M
  [(9,30),(29,83),(35,49),(42,52),(74,88),(82,92)]))))) (.D 65 55 (.D 94 40 (.S1 65 0 (.S1 94 0 (.C
  [(74,42,52,9,88)] [(29,30),(38,92),(77,103),(49,63),(82,83)])))))) (.D 40 30 (.S1 40 0 (.F 11 65 77 (.C
  [(103,24,38,92,49),(22,76,55,87,88)] [(9,63),(35,74),(42,52)]) (.S1 24 0 (.M
  [(9,35),(42,52),(49,88),(82,92)]))))))))) (.F 85 42 99 (.B 90 (.S1 7 33 (.F 18 57 72 (.F 25 35 87 (.D 101
  22 (.D 65 55 (.D 94 40 (.S1 65 0 (.S1 94 0 (.S1 101 0 (.F 29 30 83 (.B 9 (.S1 20 74 (.M
  [(38,77),(49,92)])) (.F 88 49 74 (.C [(63,20,52,38,77)] [(60,92),(82,103)]) (.D 52 38 (.E)))) (.D 52 38
  (.S1 52 0 (.S1 60 74 (.D 88 49 (.S1 63 77 (.E))))))))))))) (.D 63 20 (.S1 22 65 (.D 94 40 (.S1 63 0 (.S1
  94 0 (.M [(29,30),(38,52),(60,92),(82,83)]))))))) (.D 94 55 (.D 65 22 (.S1 65 0 (.S1 94 0 (.C
  [(101,35,9,88,87),(74,20,30,92,60)] [(38,52),(49,63),(77,103)]))))))) (.B 87 (.S1 11 65 (.S1 22 76 (.S1
  47 57 (.F 58 7 72 (.F 18 69 80 (.D 94 40 (.S1 94 0 (.F 29 30 83 (.B 9 (.S1 20 74 (.M [(24,38),(49,92)]))
  (.F 35 49 74 (.C [(63,20,52,38,24)] [(60,92),(82,103)]) (.S1 24 38 (.E)))) (.D 52 38 (.S1 24 63 (.D 49 35
  (.S1 49 0 (.S1 52 0 (.S1 60 74 (.E)))))))))) (.S1 40 0 (.B 9 (.S1 20 74 (.M [(24,38),(49,92)])) (.F 35 49
  74 (.C [(63,20,52,38,24)] [(60,92),(82,103)]) (.S1 24 38 (.E)))))) (.S1 83 0 (.S1 94 0 (.B 9 (.S1 20 74
  (.M [(24,38),(49,92)])) (.F 35 49 74 (.C [(63,20,30,103,24)] [(38,52),(60,92)]) (.S1 24 38 (.E))))))))))
  (.B 30 (.D 52 38 (.S1 52 0 (.S1 60 74 (.F 24 25 63 (.F 11 65 77 (.C
  [(88,22,36,35,49),(82,72,18,57,83),(47,33,7,58,101)] [(55,76),(80,94)]) (.D 88 49 (.D 94 80 (.S1 7 58
  (.S1 88 0 (.S1 94 0 (.C [(83,57,18,72,82)] [(35,36),(47,101)]))))))) (.D 36 22 (.S1 36 0 (.D 83 82 (.S1
  83 0 (.S1 88 0 (.C [(58,7,33,47,101)] [(18,72),(55,65),(80,94)])))))))))) (.B 82 (.D 52 38 (.S1 40 94
  (.S1 52 0 (.S1 60 74 (.F 24 25 63 (.F 11 65 77 (.F 29 55 80 (.C [(18,57,47,101,69),(35,36,22,88,49)]
  [(7,58),(33,76)]) (.S1 33 47 (.D 58 57 (.S1 58 0 (.M [(22,36),(35,49)]))))) (.S1 29 80 (.D 88 49 (.S1 88
  0 (.C [(69,7,58,57,18)] [(35,36),(47,101)]))))) (.D 36 22 (.S1 36 0 (.S1 88 0 (.F 18 69 80 (.S1 29 55 (.D
  65 33 (.S1 7 58 (.S1 47 101 (.E))))) (.D 47 33 (.E))))))))))) (.B 35 (.D 88 22 (.S1 88 0 (.F 11 65 77 (.F
  20 52 63 (.C [(76,33,7,69,55),(103,24,38,92,60)] [(18,80),(29,83),(40,94),(58,72),(47,57)]) (.S1 60 92
  (.C [(76,33,7,69,55)] [(18,80),(29,83),(40,94),(58,72),(47,57)]))) (.S1 20 52 (.S1 24 0 (.S1 47 57 (.S1
  60 92 (.M [(7,58),(18,69),(29,72),(40,83),(80,94)])))))))) (.F 36 22 57 (.F 47 33 101 (.F 58 7 72 (.F 18
  69 80 (.F 29 55 83 (.D 65 11 (.S1 40 94 (.S1 65 0 (.F 25 24 76 (.B 9 (.S1 20 74 (.M [(38,77),(49,92)]))
  (.C [(103,49,63,20,52)] [(38,77),(60,92),(74,88)])) (.M [(9,52),(20,74),(49,88),(60,92)]))))) (.C
  [(92,38,24,63,49)] [(9,88),(11,25),(20,52),(60,74),(77,103)])) (.D 65 11 (.S1 40 0 (.S1 65 0 (.F 25 24 76
  (.B 9 (.S1 20 74 (.M [(38,77),(49,92)])) (.C [(103,49,63,20,52)] [(38,77),(60,92),(74,88)])) (.M
  [(9,52),(20,74),(49,88),(60,92)])))))) (.D 94 55 (.D 65 11 (.S1 65 0 (.S1 83 0 (.S1 94 0 (.F 25 24 76 (.B
  9 (.S1 20 74 (.M [(38,77),(49,92)])) (.C [(103,49,63,20,52)] [(38,77),(60,92),(74,88)])) (.M
  [(9,52),(20,74),(49,88),(60,92)])))))))) (.S1 18 0 (.C [(94,40,83,29,55),(92,38,24,63,49)]
  [(9,88),(11,25),(20,52),(60,74),(77,103)]))) (.S1 11 77 (.C [(69,7,80,29,55)]
  [(9,52),(20,63),(24,38),(33,72),(40,94),(49,92),(60,74)])))))))) (.B 90 (.S1 7 0 (.C
  [(94,40,30,29,55),(18,57,83,82,72),(9,35,25,87,88),(38,77,103,49,92)] [(22,65)])) (.F 47 57 101 (.F 58 7
  72 (.F 18 69 80 (.F 94 40 55 (.F 29 30 83 (.F 65 11 22 (.C [(36,35,9,88,87),(25,24,38,77,76)]
  [(49,92),(82,103)]) (.S1 87 0 (.M [(9,35),(24,38),(49,92),(82,103)]))) (.C [(65,11,25,76,22)]
  [(24,38),(35,36),(49,88),(77,87)])) (.M [(9,35),(11,25),(22,36),(24,38),(49,88),(77,103),(82,92)])) (.S1
  40 0 (.F 65 11 22 (.C [(36,35,9,88,87),(25,24,38,77,76)] [(49,92),(82,103)]) (.S1 87 0 (.M
  [(9,35),(24,38),(49,92),(82,103)]))))) (.D 94 55 (.S1 83 0 (.S1 94 0 (.F 65 11 22 (.C
  [(36,35,9,88,87),(25,24,38,77,76)] [(30,92),(49,103)]) (.S1 87 0 (.M
  [(9,30),(24,103),(38,92),(35,49)]))))))) (.S1 7 0 (.M
  [(9,30),(11,65),(24,38),(29,72),(55,76),(40,94),(49,88),(77,103),(82,92)])))))) (.F 18 57 72 (.F 94 40 55
  (.F 29 30 83 (.B 87 (.C [(7,46,47,90,58),(24,63,9,82,103)] [(11,65),(20,99),(22,76),(42,85),(35,74)]) (.B
  46 (.D 99 33 (.S1 99 0 (.C [(88,9,35,101,22)] [(11,65),(24,63),(42,74),(58,90),(76,77),(82,103)]))) (.F 7
  33 58 (.F 47 90 101 (.F 36 22 35 (.D 65 11 (.S1 65 0 (.F 25 24 76 (.C [(99,20,63,42,85)]
  [(9,82),(74,88),(77,103)]) (.M [(9,82),(20,99),(74,88),(42,85)])))) (.S1 11 77 (.M
  [(20,99),(24,63),(42,85),(82,103)]))) (.S1 25 0 (.S1 65 0 (.C [(99,20,63,42,85)]
  [(9,82),(74,88),(77,103)])))) (.D 85 42 (.S1 85 0 (.M
  [(9,35),(11,25),(20,82),(63,77),(22,36),(24,103),(74,88)])))))) (.F 99 33 85 (.F 7 46 58 (.F 42 63 74 (.C
  [(24,25,35,36,90),(11,65,22,76,77)] [(47,101),(87,88)]) (.M [(11,65),(25,76),(22,36),(47,90),(87,101)]))
  (.S1 24 63 (.S1 35 74 (.S1 42 0 (.C [(88,22,76,77,87)] [(11,65)]))))) (.M
  [(11,77),(25,35),(22,36),(24,63),(74,88),(58,90)]))) (.B 46 (.S1 33 99 (.M
  [(9,35),(11,77),(22,88),(24,63),(42,74),(58,90),(82,103)])) (.C
  [(88,9,35,36,22),(7,33,47,90,58),(11,25,24,63,77),(42,74,20,99,85)] [(82,103)]))) (.S1 7 0 (.D 94 55 (.S1
  94 0 (.C [(65,11,77,76,22),(85,42,63,20,99)] [(9,88),(30,103),(24,90),(35,74),(87,101)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_0 : verify R2 cert_g2_0 0xec55ad3562b696c55a6b562b80 16 = true := by decide +kernel

private def cert_g2_1 : Cert :=
  .B 57 (.F 13 27 52 (.F 42 63 85 (.B 76 (.S1 11 65 (.S1 24 38 (.C [(4,30,69,15,88),(19,20,46,72,98)]
  [(17,60),(35,101),(61,82),(48,49),(80,94)]))) (.B 69 (.S1 80 94 (.C [(24,38,17,49,50)]
  [(4,88),(11,77),(19,20),(33,65),(72,82),(35,61),(44,98),(46,60)])) (.B 50 (.S1 35 61 (.C
  [(88,4,30,44,98)] [(15,77),(17,90),(38,48),(19,20),(33,65),(37,80),(46,72),(55,94)])) (.F 24 38 90 (.F 48
  49 80 (.F 17 60 101 (.S1 35 61 (.F 37 11 88 (.F 15 77 94 (.M
  [(4,30),(19,33),(20,82),(44,98),(46,72),(55,65)]) (.M [(19,20),(30,44),(33,65),(46,72)])) (.D 44 30 (.S1
  44 0 (.S1 55 94 (.M [(19,33),(20,82),(46,72)])))))) (.C [(88,4,30,44,98)]
  [(11,37),(15,77),(19,20),(33,65),(55,94),(72,82)])) (.S1 15 77 (.S1 11 65 (.M
  [(4,30),(19,20),(33,72),(44,98),(46,60),(61,82)])))) (.D 101 35 (.S1 49 88 (.S1 15 94 (.S1 101 0 (.M
  [(4,30),(19,20),(33,72),(44,98),(46,60),(61,82),(55,65)]))))))))) (.F 35 61 101 (.F 38 17 48 (.D 60 50
  (.S1 60 0 (.D 82 72 (.S1 82 0 (.C [(88,4,30,44,98)] [(11,65),(15,69),(33,76),(55,94),(80,90)]))))) (.M
  [(4,30),(11,50),(15,88),(33,65),(44,76),(55,94),(72,82)])) (.S1 38 48 (.M
  [(4,30),(11,65),(15,88),(33,72),(44,98),(76,90),(55,94)])))) (.F 85 19 46 (.C
  [(60,50,49,35,61),(24,63,77,11,90),(80,94,15,69,101),(30,4,55,65,44)] [(33,76),(72,82),(88,98)]) (.C
  [(61,35,49,50,82),(24,63,77,11,90)] [(4,30),(15,88),(69,101),(44,65),(55,76),(80,94)]))) (.B 90 (.F 94 15
  55 (.F 65 33 44 (.F 83 4 82 (.F 96 30 42 (.F 101 35 50 (.F 25 46 98 (.S1 60 61 (.D 72 71 (.S1 72 0 (.F 19
  20 85 (.F 31 52 63 (.F 13 27 67 (.C [(88,37,38,48,49)] [(77,78)]) (.E)) (.S1 27 48 (.E))) (.F 13 27 67
  (.C [(88,37,38,48,49)] [(77,78)]) (.E)))))) (.S1 61 71 (.M [(13,27),(31,52),(37,38),(48,49)]))) (.M
  [(13,52),(27,48),(19,20),(31,85),(37,38),(46,72),(63,77),(88,98)])) (.S1 19 98 (.F 13 27 67 (.C
  [(25,35,61,60,46),(37,38,48,49,88)] [(50,101),(71,72),(77,78)]) (.S1 25 0 (.S1 38 0 (.S1 49 50 (.S1 60 61
  (.S1 71 72 (.E))))))))) (.D 98 19 (.D 101 35 (.D 60 46 (.D 67 13 (.S1 60 0 (.S1 67 0 (.S1 71 85 (.S1 98 0
  (.S1 101 0 (.M [(27,37),(38,48),(42,52),(49,63)]))))))))))) (.F 96 42 82 (.C
  [(101,35,61,60,50),(25,4,77,67,46),(13,27,37,38,52),(20,63,31,85,71)] [(48,49),(78,88)]) (.D 101 35 (.D
  60 46 (.D 25 4 (.S1 25 0 (.S1 60 0 (.S1 71 0 (.S1 101 0 (.M
  [(13,27),(37,38),(48,49),(67,77),(78,88)])))))))))) (.F 33 19 72 (.F 44 30 83 (.F 96 42 82 (.C
  [(101,35,61,60,50),(49,48,27,37,63)] [(13,67),(20,71),(46,78),(31,85),(38,52)]) (.D 101 35 (.D 60 46 (.D
  67 13 (.D 78 27 (.S1 37 38 (.E))))))) (.C [(101,35,61,60,50)]
  [(13,27),(37,38),(42,63),(52,78),(46,67),(48,49),(71,85)])) (.D 83 44 (.S1 83 0 (.C [(101,35,61,60,50)]
  [(13,67),(27,78),(30,96),(31,63),(37,38),(42,52),(48,49)]))))) (.B 37 (.S1 48 49 (.F 13 52 67 (.F 42 85
  96 (.F 94 15 55 (.F 65 33 44 (.F 19 20 98 (.F 30 4 31 (.S1 77 78 (.F 24 25 50 (.F 83 17 82 (.C
  [(71,61,60,6,72),(35,89,46,100,101)] []) (.S1 6 0 (.S1 35 89 (.S1 46 100 (.E))))) (.S1 6 72 (.S1 17 83
  (.E))))) (.C [(89,35,61,60,46)] [(6,72),(24,78),(50,71),(100,101)])) (.S1 4 83 (.D 31 17 (.S1 31 0 (.M
  [(24,78),(50,60),(35,61),(100,101)]))))) (.F 4 25 77 (.C [(24,50,60,46,78),(6,20,71,17,101)]
  [(31,82),(35,89),(61,100)]) (.D 89 50 (.S1 89 0 (.M [(6,20),(17,71),(31,82),(60,61),(100,101)]))))) (.F
  19 20 33 (.F 24 50 78 (.C [(30,31,17,83,44),(71,61,60,6,72),(35,89,46,100,101)] []) (.S1 6 72 (.S1 61 100
  (.M [(17,31),(30,44)])))) (.D 31 17 (.S1 31 0 (.S1 44 83 (.M [(24,78),(50,60),(35,61),(100,101)]))))))
  (.S1 20 0 (.F 33 65 72 (.C [(44,83,4,25,98),(24,50,89,35,78)] [(15,77),(55,94),(60,61),(100,101)]) (.D 83
  4 (.D 94 15 (.S1 77 78 (.S1 83 0 (.S1 94 0 (.C [(89,35,25,24,50)] [(60,61),(100,101)]))))))))) (.D 89 50
  (.S1 89 0 (.F 15 25 94 (.C [(100,61,60,6,101),(85,19,33,72,71)] [(4,30),(17,83),(44,65),(55,98),(82,96)])
  (.F 19 33 85 (.D 65 44 (.S1 30 96 (.S1 65 0 (.M [(6,60),(17,83),(71,72),(61,82),(100,101)])))) (.M
  [(17,60),(30,96),(44,83),(61,82),(100,101)]))))))) (.B 46 (.F 13 27 52 (.F 42 63 96 (.F 24 38 50 (.F 6 49
  101 (.S1 35 61 (.D 71 17 (.S1 71 0 (.F 11 65 77 (.F 31 30 82 (.F 33 19 76 (.F 80 48 94 (.C
  [(69,15,58,4,55)] [(44,83),(88,98)]) (.M [(4,83),(44,98)])) (.M [(4,88),(15,94),(69,83),(48,80)])) (.C
  [(94,15,58,48,80)] [(19,33),(55,76),(88,98)])) (.S1 19 58 (.D 94 80 (.S1 48 69 (.S1 30 31 (.S1 82 83
  (.E)))))))))) (.D 71 61 (.S1 71 0 (.M
  [(4,30),(11,65),(15,77),(19,98),(33,76),(31,82),(44,83),(55,94)])))) (.D 31 30 (.S1 31 0 (.S1 35 61 (.S1
  80 94 (.M [(4,55),(15,58),(19,33),(44,65),(69,83),(88,98)])))))) (.F 6 38 101 (.S1 35 61 (.D 71 50 (.S1
  11 65 (.S1 71 0 (.C [(83,4,55,76,44)] [(15,58),(19,33),(48,69),(80,94),(88,98)]))))) (.S1 11 65 (.S1 61
  71 (.M [(4,83),(55,94),(15,88),(19,33),(44,76)]))))) (.F 24 50 63 (.D 71 61 (.S1 71 0 (.F 11 65 77 (.C
  [(33,19,58,44,76),(80,94,15,69,101)] [(4,88),(30,96),(35,49),(55,98),(82,83)]) (.S1 19 58 (.D 88 49 (.S1
  35 101 (.S1 80 94 (.S1 88 0 (.M [(30,69),(82,83)]))))))))) (.D 96 30 (.S1 35 61 (.S1 80 94 (.S1 96 0 (.M
  [(4,55),(15,58),(19,33),(44,65),(69,83),(88,98)]))))))) (.B 50 (.F 61 35 100 (.F 80 48 94 (.B 4 (.D 67 13
  (.S1 15 69 (.S1 67 0 (.M [(6,85),(20,63),(17,38),(27,78),(19,33),(31,52),(42,96),(44,65),(72,98)])))) (.F
  25 15 98 (.F 55 65 69 (.F 33 19 72 (.D 58 44 (.D 83 17 (.S1 58 0 (.S1 83 0 (.C
  [(88,67,13,27,78),(77,38,6,20,63)] [(30,96),(31,85),(42,52)]))))) (.M
  [(13,27),(17,31),(30,96),(44,83),(38,52),(42,63),(67,77),(78,88)])) (.C [(96,17,31,52,42)]
  [(6,38),(20,63),(13,27),(19,85),(58,72),(77,78),(67,88)])) (.D 67 13 (.D 83 17 (.S1 33 65 (.S1 67 0 (.S1
  83 0 (.M [(6,20),(27,78),(30,96),(31,85),(38,52),(42,63)])))))))) (.F 13 52 67 (.F 25 4 98 (.D 88 78 (.D
  77 63 (.S1 77 0 (.S1 88 0 (.M [(6,72),(17,31),(19,20),(33,65),(30,96),(44,83),(42,85)]))))) (.S1 33 65
  (.S1 78 0 (.M [(6,20),(17,96),(31,85),(42,63)])))) (.S1 63 0 (.M
  [(4,25),(6,72),(17,83),(19,85),(33,65),(30,96),(44,98)])))) (.S1 13 52 (.C
  [(80,48,58,15,94),(88,4,30,44,98),(72,6,20,19,33),(85,31,17,96,42)] [(55,65),(63,77),(69,83)]))) (.B 77
  (.S1 24 25 (.D 36 35 (.S1 36 0 (.F 13 27 52 (.D 89 88 (.S1 89 0 (.F 42 85 96 (.F 94 55 80 (.F 65 33 44
  (.F 19 20 58 (.F 30 31 69 (.S1 48 49 (.F 83 17 82 (.C [(72,6,60,61,71)] [(100,101)]) (.E))) (.M
  [(6,49),(60,61),(71,72)])) (.D 31 17 (.S1 31 0 (.S1 49 100 (.S1 60 61 (.E)))))) (.C [(100,49,6,60,61)]
  [(17,101),(31,82),(20,71),(48,69)])) (.C [(71,17,31,30,20),(44,58,72,82,83),(6,49,100,61,60)] [(19,33)]))
  (.S1 20 0 (.S1 60 61 (.F 33 65 72 (.C [(83,44,58,48,69)] [(49,100),(55,94),(80,101)]) (.D 83 69 (.D 94 80
  (.S1 48 49 (.S1 83 0 (.S1 94 0 (.S1 100 101 (.E))))))))))))) (.S1 49 88 (.S1 60 61 (.C
  [(101,58,44,30,69),(19,33,72,71,85)] [(55,65),(80,94),(82,83)]))))))) (.F 11 25 65 (.B 17 (.D 100 61 (.S1
  100 0 (.F 13 52 67 (.F 24 63 78 (.S1 42 85 (.F 6 20 72 (.S1 82 0 (.F 33 19 76 (.C
  [(80,48,58,15,94),(35,36,4,88,89),(30,44,98,55,69)] []) (.F 30 4 69 (.S1 48 80 (.D 94 15 (.D 36 35 (.S1
  36 0 (.S1 88 89 (.E)))))) (.S1 35 89 (.E))))) (.S1 44 76 (.M [(4,36),(15,69),(35,89),(48,80),(55,94)]))))
  (.D 82 72 (.S1 6 85 (.S1 82 0 (.C [(98,19,33,76,44)] [(4,30),(15,36),(48,58),(55,69),(80,94)]))))) (.S1
  63 89 (.D 82 72 (.S1 6 85 (.S1 82 0 (.C [(98,19,33,76,44)]
  [(4,30),(15,36),(48,58),(55,69),(80,94)])))))))) (.F 60 6 61 (.B 58 (.S1 33 76 (.S1 80 94 (.F 36 35 98
  (.S1 55 69 (.D 83 82 (.S1 83 0 (.F 71 20 85 (.F 30 31 96 (.F 42 52 63 (.C
  [(13,27,78,24,67),(38,89,88,49,100)] []) (.S1 27 100 (.E))) (.C [(13,27,78,24,67),(38,89,88,49,100)] []))
  (.S1 96 0 (.C [(13,27,78,24,67),(38,89,88,49,100)] [])))))) (.C [(100,27,13,52,38)]
  [(20,71),(30,96),(24,63),(31,82),(42,85),(69,83)])))) (.B 88 (.D 36 35 (.S1 36 0 (.F 13 27 52 (.F 24 38
  63 (.S1 100 101 (.C [(80,48,69,55,94),(42,85,31,30,96),(19,20,71,72,33)] [(44,76),(82,83)])) (.M
  [(19,85),(33,76),(30,44),(55,94),(69,83),(71,72),(80,101),(82,96)])) (.S1 24 63 (.M
  [(19,85),(33,76),(30,44),(55,94),(69,83),(71,72),(80,101),(82,96)]))))) (.B 20 (.S1 31 85 (.S1 42 96 (.F
  13 27 67 (.F 24 38 78 (.D 89 35 (.S1 89 0 (.F 33 72 76 (.F 44 83 98 (.C [(100,49,48,69,101)]
  [(4,55),(15,36),(80,94)]) (.S1 15 94 (.M [(48,49),(80,101)]))) (.C [(83,4,36,15,69)]
  [(48,49),(80,94),(100,101)])))) (.S1 49 0 (.F 33 72 76 (.C [(98,36,4,83,44)] [(15,69),(55,94),(80,101)])
  (.M [(4,83),(15,36),(69,101),(80,94)])))) (.S1 38 0 (.S1 49 0 (.F 33 72 76 (.C [(98,36,4,83,44)]
  [(15,69),(55,94),(80,101)]) (.M [(4,83),(15,36),(69,101),(80,94)]))))))) (.F 71 72 85 (.F 19 33 98 (.F 76
  44 55 (.F 94 15 80 (.F 36 4 35 (.F 67 13 24 (.F 78 27 52 (.C [(42,63,31,30,96),(49,48,69,101,100)]
  [(38,89),(82,83)]) (.S1 49 63 (.D 101 69 (.S1 30 96 (.E))))) (.S1 42 96 (.S1 89 0 (.C [(82,31,30,69,83)]
  [(48,49),(100,101)])))) (.D 69 48 (.S1 69 0 (.M [(13,27),(24,38),(31,52),(42,63),(82,96)])))) (.F 4 30 83
  (.C [(82,31,52,42,96),(13,27,78,24,67)] [(35,49),(38,100),(63,89)]) (.F 42 52 63 (.M
  [(13,67),(27,78),(24,38),(35,89),(49,100)]) (.E)))) (.S1 15 36 (.F 80 48 101 (.C
  [(82,31,52,42,96),(13,27,78,24,67)] [(35,49),(38,100),(63,89)]) (.D 89 63 (.S1 89 0 (.M
  [(13,52),(24,67),(31,82),(42,96)])))))) (.F 4 30 83 (.F 15 69 94 (.F 80 48 101 (.C
  [(82,31,52,42,96),(13,27,78,24,67)] [(35,49),(38,100),(63,89)]) (.D 89 63 (.S1 89 0 (.M
  [(13,52),(24,67),(31,82),(42,96)])))) (.C [(82,31,52,42,96),(13,27,78,24,67)]
  [(35,49),(38,100),(63,89)])) (.S1 15 94 (.C [(42,52,38,24,63),(13,27,78,35,67),(48,49,100,101,80)] []))))
  (.D 96 30 (.S1 96 0 (.F 44 76 83 (.F 4 36 55 (.C [(15,69,48,80,94),(101,35,78,27,100)]
  [(13,52),(24,67),(38,89),(49,63)]) (.M [(13,67),(27,100),(24,38),(48,49),(52,78),(63,89),(80,101)])) (.F
  15 36 94 (.C [(67,13,27,78,24)] [(35,49),(38,52),(48,80),(63,89),(100,101)]) (.D 101 100 (.S1 101 0 (.C
  [(67,13,27,78,24)] [(38,52),(48,49),(63,89)]))))))))))) (.C
  [(98,19,33,76,44),(13,52,78,24,67),(31,30,96,42,63)] [(4,36),(15,58),(48,80),(69,83),(55,94),(88,89)])))
  (.S1 36 0 (.D 94 80 (.S1 94 0 (.F 67 13 88 (.F 78 27 52 (.F 89 38 63 (.F 42 85 96 (.F 19 20 58 (.F 30 31
  69 (.S1 48 49 (.F 83 17 82 (.C [(72,6,60,61,71)] [(100,101)]) (.E))) (.M [(6,49),(60,61),(71,72)])) (.D
  31 17 (.S1 31 0 (.S1 49 100 (.S1 60 61 (.E)))))) (.S1 20 0 (.D 72 58 (.S1 60 61 (.D 83 69 (.S1 48 49 (.S1
  72 0 (.S1 83 0 (.S1 100 101 (.E)))))))))) (.S1 60 61 (.M [(19,85),(58,101),(30,69),(71,72),(82,83)])))
  (.S1 49 63 (.S1 60 61 (.M [(19,85),(58,101),(30,69),(71,72),(82,83)])))) (.B 17 (.D 100 61 (.S1 100 0 (.M
  [(6,20),(19,85),(30,69),(42,63),(72,82),(48,58)]))) (.F 60 6 61 (.C [(38,48,58,101,100),(19,20,30,31,85)]
  [(42,63),(69,83),(71,72),(82,96)]) (.S1 19 58 (.S1 48 69 (.S1 83 0 (.M [(30,31),(42,63)]))))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_1 : verify R2 cert_g2_1 0x35472d71aab697547acb1aa850 16 = true := by decide +kernel

private def cert_g2_2 : Cert :=
  .B 58 (.F 80 70 94 (.F 83 17 69 (.F 96 30 42 (.F 103 52 77 (.B 46 (.C [(38,6,27,13,92)]
  [(9,35),(22,61),(31,63),(33,65),(55,87),(74,88)]) (.F 85 6 31 (.F 20 63 74 (.F 38 92 100 (.C
  [(9,35,25,87,88),(22,61,47,33,65)] [(13,67),(27,78),(55,98)]) (.M
  [(22,65),(25,35),(33,47),(55,87),(67,88)])) (.D 67 13 (.S1 27 78 (.S1 38 92 (.S1 67 0 (.C
  [(98,25,87,33,47)] [(22,61),(55,65)])))))) (.C [(100,9,88,22,61)]
  [(13,67),(25,35),(33,87),(47,98),(55,65),(78,92)]))) (.S1 55 65 (.S1 33 47 (.S1 92 0 (.M
  [(6,27),(22,61),(25,35),(46,85),(74,88)]))))) (.M
  [(6,27),(13,67),(22,61),(25,35),(33,47),(38,100),(77,98),(46,78),(55,65),(87,88)])) (.F 6 20 85 (.C
  [(103,52,9,63,77),(13,67,35,78,92),(65,22,61,47,33)] [(25,98),(46,100),(42,74),(87,88)]) (.D 103 77 (.S1
  103 0 (.M [(9,35),(13,67),(22,65),(61,100),(25,87),(33,47),(78,92),(88,98)]))))) (.S1 17 83 (.F 6 20 85
  (.F 65 22 33 (.C [(103,30,9,63,77),(42,52,78,35,74),(100,46,25,87,61)] [(13,92),(67,88),(47,98)]) (.C
  [(98,25,35,67,77)] [(9,30),(13,92),(52,103),(42,63),(46,78),(74,100)])) (.D 103 77 (.S1 103 0 (.M
  [(9,35),(13,67),(22,65),(61,100),(25,87),(33,47),(78,92),(88,98)])))))) (.B 38 (.F 13 27 67 (.F 80 90 94
  (.F 103 19 30 (.F 96 42 57 (.F 85 31 46 (.F 20 63 74 (.F 9 35 88 (.S1 78 0 (.F 22 61 65 (.C
  [(72,33,87,25,98),(15,47,4,55,69)] [(44,83)]) (.S1 72 98 (.M [(4,25),(15,69)])))) (.D 47 33 (.S1 47 0
  (.S1 72 0 (.M [(44,65),(55,69)]))))) (.S1 78 0 (.F 22 61 65 (.C [(72,33,87,25,98),(15,47,4,55,69)]
  [(44,83)]) (.S1 72 98 (.M [(4,25),(15,69)]))))) (.M
  [(4,55),(9,35),(15,69),(22,61),(33,65),(44,83),(87,88)])) (.S1 20 46 (.M
  [(4,55),(9,35),(15,69),(22,61),(33,65),(44,87),(72,98)]))) (.D 63 42 (.D 72 46 (.D 83 57 (.S1 63 0 (.S1
  72 0 (.S1 83 0 (.M [(15,47),(25,87),(22,61),(35,74),(55,65),(78,88)])))))))) (.F 103 19 30 (.F 96 42 57
  (.F 83 4 44 (.C [(65,22,61,87,33),(72,46,78,88,98)] [(9,63),(20,74),(31,85),(25,35)]) (.S1 22 61 (.S1 33
  72 (.M [(9,35),(20,74),(46,78),(31,63)])))) (.S1 4 88 (.S1 9 35 (.S1 20 46 (.M
  [(22,61),(33,65),(44,87),(72,98)]))))) (.D 65 22 (.D 63 42 (.D 72 46 (.D 83 57 (.S1 63 0 (.S1 65 0 (.S1
  72 0 (.S1 83 0 (.M [(25,35),(61,87),(74,88)]))))))))))) (.F 22 61 65 (.F 72 33 98 (.C
  [(96,30,9,63,42),(20,19,85,31,74),(44,83,4,25,87),(47,15,94,80,90)] [(55,69)]) (.D 103 30 (.S1 4 83 (.S1
  9 63 (.S1 20 74 (.S1 31 85 (.S1 42 96 (.S1 103 0 (.M [(15,69),(80,90)]))))))))) (.S1 72 98 (.C
  [(96,30,9,63,42)] [(4,25),(15,94),(69,83),(19,103),(20,74),(31,85),(80,90)])))) (.B 47 (.D 72 6 (.S1 72 0
  (.F 22 65 88 (.F 25 35 87 (.F 55 69 94 (.F 67 13 77 (.F 80 59 70 (.F 44 30 83 (.F 92 19 78 (.D 103 52
  (.S1 103 0 (.C [(100,9,63,20,74)] [(17,27),(31,85),(42,96)]))) (.D 100 74 (.S1 100 0 (.M
  [(17,31),(42,63)])))) (.S1 19 85 (.D 63 42 (.S1 52 78 (.E))))) (.S1 17 83 (.M
  [(9,63),(30,103),(42,52),(74,100),(78,92)]))) (.M
  [(9,19),(17,83),(31,85),(20,30),(42,96),(74,100),(44,70),(59,80)])) (.S1 44 0 (.F 67 13 77 (.F 92 19 78
  (.D 103 52 (.S1 103 0 (.C [(100,9,63,20,74)] [(17,27),(31,85),(42,96)]))) (.D 100 74 (.S1 100 0 (.M
  [(17,31),(42,63)])))) (.M [(9,100),(19,85),(17,31),(20,74),(42,96)])))) (.D 100 27 (.D 94 80 (.S1 94 0
  (.S1 100 0 (.C [(103,19,70,31,30)] [(13,92),(17,96),(20,52),(59,85),(42,63),(69,83)])))))) (.S1 25 35 (.D
  100 27 (.D 94 80 (.S1 94 0 (.S1 100 0 (.C [(13,52,20,19,92),(59,69,30,31,85)]
  [(17,83),(42,63),(70,96),(77,103)]))))))))) (.B 88 (.F 35 25 61 (.F 77 63 103 (.F 94 55 80 (.F 48 27 69
  (.F 13 52 92 (.C [(42,85,6,57,96),(59,20,46,72,33)] [(17,83),(19,70),(30,31),(44,65),(90,100)]) (.M
  [(6,57),(17,83),(33,59),(44,65),(46,72),(70,96),(90,100)])) (.D 92 19 (.S1 44 65 (.S1 33 72 (.S1 92 0 (.M
  [(20,46),(31,52),(42,85),(57,96)])))))) (.M
  [(6,20),(13,92),(27,100),(17,96),(31,85),(19,33),(30,44),(42,52),(46,72),(57,83)])) (.D 92 13 (.S1 92 0
  (.C [(85,6,27,100,46)] [(17,90),(33,72),(59,80),(44,65),(48,69),(55,94),(57,83),(70,96)])))) (.F 72 6 33
  (.F 65 44 55 (.D 94 80 (.S1 94 0 (.F 48 27 69 (.D 83 17 (.S1 83 0 (.S1 90 0 (.F 13 52 92 (.F 59 20 85 (.C
  [(96,30,31,63,42)] [(19,70),(77,103)]) (.S1 70 96 (.E))) (.S1 59 85 (.S1 63 77 (.E))))))) (.D 92 19 (.D
  96 42 (.D 85 31 (.S1 85 0 (.S1 92 0 (.S1 96 0 (.M [(20,52),(63,77)])))))))))) (.M
  [(13,27),(17,90),(31,52),(19,92),(20,63),(42,96),(48,80),(59,85),(77,103)])) (.M
  [(13,52),(17,31),(30,92),(44,83),(42,63),(48,69),(55,94),(70,80),(77,103)]))) (.B 30 (.F 83 17 57 (.B 27
  (.D 52 42 (.D 74 35 (.S1 52 0 (.S1 63 77 (.D 67 46 (.D 85 19 (.S1 67 0 (.S1 74 0 (.D 90 80 (.S1 85 0 (.S1
  90 0 (.M [(15,25),(22,61),(33,65),(55,87),(72,98)])))))))))))) (.F 13 52 67 (.F 37 63 80 (.D 70 19 (.S1
  70 0 (.F 42 74 85 (.C [(6,72,46,100,90),(48,22,65,33,87)] [(15,25),(35,61),(55,94),(59,98),(77,78)]) (.D
  78 77 (.S1 78 0 (.S1 90 0 (.M [(15,25),(22,61),(33,65),(55,87),(72,98)]))))))) (.S1 15 25 (.M
  [(6,85),(72,98),(19,33),(22,65),(61,100),(35,74),(46,78),(55,87)]))) (.D 63 37 (.S1 63 0 (.C
  [(94,15,25,87,55)] [(6,90),(72,98),(19,33),(22,65),(48,74),(59,85),(61,100),(70,80)]))))) (.S1 13 52 (.C
  [(94,15,77,87,55)] [(19,70),(33,65),(22,48),(35,61),(37,63),(42,74),(46,85),(72,98),(59,80)]))) (.B 27
  (.D 92 19 (.S1 92 0 (.F 22 61 65 (.F 33 72 87 (.F 44 83 98 (.F 80 90 94 (.C
  [(55,4,25,15,69),(96,42,52,31,57)] [(9,63),(35,67),(20,74),(46,85),(77,103)]) (.C [(96,42,52,31,57)]
  [(4,25),(9,63),(35,67),(20,74),(46,85),(77,103)])) (.S1 15 94 (.D 96 42 (.D 103 52 (.S1 80 90 (.S1 96 0
  (.S1 103 0 (.M [(9,35),(20,74),(46,67),(31,63)])))))))) (.S1 4 83 (.D 103 52 (.S1 103 0 (.C
  [(94,15,69,90,80)] [(9,35),(20,63),(31,85),(57,67),(42,74)]))))) (.C
  [(9,52,103,77,63),(4,25,15,69,83),(20,46,85,31,74)] [(42,96),(57,67),(72,98),(80,90)])))) (.B 19 (.F 13
  52 67 (.F 59 69 80 (.S1 37 63 (.F 42 74 96 (.F 31 17 57 (.C [(6,72,46,100,90),(48,22,65,44,87)]
  [(4,83),(15,25),(77,78),(35,61),(55,94)]) (.S1 35 61 (.S1 46 72 (.M
  [(4,55),(15,94),(77,87),(22,48),(44,65)])))) (.D 90 6 (.D 72 46 (.S1 72 0 (.D 78 77 (.S1 78 0 (.S1 90 0
  (.M [(4,25),(15,94),(22,61),(44,65),(55,87)]))))))))) (.M
  [(4,25),(6,57),(17,31),(22,65),(61,100),(35,74),(42,63),(44,87),(46,72),(77,78)])) (.D 72 6 (.D 96 17 (.D
  63 37 (.S1 63 0 (.S1 72 0 (.S1 96 0 (.M
  [(4,25),(15,94),(69,83),(22,61),(48,74),(44,65),(55,87),(59,80),(90,100)])))))))) (.F 92 13 78 (.B 69
  (.S1 80 94 (.F 4 25 77 (.D 103 52 (.S1 103 0 (.F 17 31 96 (.F 22 61 65 (.C [(98,44,87,33,72)]
  [(6,85),(20,74),(9,35),(42,63),(46,67),(57,100)]) (.S1 9 63 (.D 98 72 (.S1 98 0 (.M
  [(6,20),(42,74),(46,85),(57,67)]))))) (.M [(6,20),(9,35),(22,61),(33,65),(44,87),(46,67),(72,98)]))))
  (.S1 44 65 (.S1 22 61 (.S1 33 72 (.M [(6,20),(9,52),(17,96),(31,85),(42,74)])))))) (.B 25 (.S1 67 77 (.F
  55 65 94 (.C [(103,37,63,9,52),(22,48,74,100,61),(20,6,72,33,59)]
  [(17,31),(42,85),(44,83),(70,96),(80,90)]) (.D 72 6 (.D 83 17 (.S1 61 100 (.S1 72 0 (.S1 83 0 (.S1 90 0
  (.F 37 63 103 (.C [(96,42,52,31,70)] [(9,48),(20,74),(59,85)]) (.S1 48 74 (.S1 59 85 (.E)))))))))))) (.F
  15 77 94 (.F 103 37 52 (.B 31 (.S1 42 96 (.C [(4,55,65,44,83),(22,48,9,35,61)]
  [(6,20),(33,87),(59,80),(46,67),(72,98),(90,100)])) (.B 100 (.S1 35 67 (.C [(96,17,83,4,70)]
  [(6,20),(22,65),(48,80),(33,72),(59,85),(42,63),(44,98),(55,87)])) (.B 20 (.D 85 42 (.S1 85 0 (.C
  [(96,17,83,4,70)] [(9,35),(22,48),(33,72),(44,65),(55,98),(57,67),(80,90),(61,87)]))) (.F 63 9 42 (.F 74
  35 48 (.C [(22,61,87,33,65),(55,4,70,44,98)] [(6,72),(57,96),(17,83),(46,67),(59,85),(80,90)]) (.M
  [(4,55),(6,57),(17,83),(33,59),(44,65),(46,85),(72,98),(70,96)])) (.M
  [(4,70),(55,87),(6,57),(17,83),(22,61),(33,59),(44,65),(46,67),(80,90),(72,98)]))))) (.B 44 (.S1 4 55 (.M
  [(6,72),(57,96),(17,90),(22,48),(33,59),(35,61),(46,67),(74,100)])) (.C
  [(70,4,83,17,96),(90,6,72,46,100)] [(22,48),(33,65),(59,85),(35,74),(61,87),(55,98),(57,67)]))) (.S1 37 0
  (.B 31 (.S1 42 96 (.D 83 44 (.S1 83 0 (.M [(6,90),(20,59),(9,35),(22,48),(33,65),(46,72),(61,100)]))))
  (.F 70 44 96 (.F 17 83 90 (.M [(6,20),(9,35),(22,61),(48,74),(33,65),(59,85),(42,52),(46,72),(57,100)])
  (.M [(9,35),(20,46),(22,61),(48,74),(33,65),(59,85),(42,52)])) (.M
  [(6,85),(20,74),(9,52),(35,61),(22,48),(33,59),(46,72),(90,100)]))))))) (.D 103 37 (.S1 103 0 (.B 69 (.S1
  4 25 (.S1 80 94 (.C [(100,9,63,20,74)] [(6,85),(72,98),(17,31),(22,61),(33,65),(42,96),(44,87)]))) (.F 15
  25 94 (.B 31 (.S1 42 96 (.C [(100,9,48,22,61)] [(4,83),(55,87),(6,20),(33,59),(44,65),(72,98),(80,90)]))
  (.B 87 (.S1 22 65 (.M [(4,70),(6,85),(20,74),(9,63),(17,83),(42,96),(59,80),(72,98),(90,100)])) (.F 61 22
  100 (.C [(9,48,74,20,63),(4,55,65,44,70)] [(6,85),(72,98),(17,83),(33,59),(42,96),(80,90)]) (.M
  [(4,55),(6,20),(17,96),(33,59),(42,63),(44,83),(70,80),(72,98)])))) (.F 61 22 100 (.F 9 48 63 (.M
  [(6,90),(20,59),(17,83),(31,85),(33,72),(42,74),(44,65),(70,96)]) (.M
  [(6,90),(17,83),(33,72),(59,85),(44,65),(70,96)])) (.M
  [(6,20),(17,31),(33,72),(59,85),(42,63),(44,83),(70,96)])))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_2 : verify R2 cert_g2_2 0x9555a9656aae91d46aca5aa250 16 = true := by decide +kernel

private def cert_g2_3 : Cert :=
  .B 88 (.F 13 52 92 (.F 36 35 46 (.D 100 61 (.S1 100 0 (.F 42 63 85 (.F 6 20 72 (.S1 82 103 (.S1 24 25
  (.F 11 65 77 (.F 47 33 48 (.F 76 44 55 (.F 58 19 59 (.C [(80,29,30,40,94)] [(69,70)]) (.E)) (.S1 19 40
  (.E))) (.D 70 44 (.S1 70 0 (.M [(29,30),(40,94)])))) (.S1 47 48 (.F 58 19 59 (.C [(80,29,30,40,94)]
  [(69,70)]) (.E)))))) (.S1 47 48 (.M [(11,25),(24,103),(44,65),(55,69),(70,80),(76,77)]))) (.C
  [(11,25,76,33,65),(82,72,29,30,103)] [(40,94),(44,58),(47,48),(55,69),(70,80)])))) (.S1 6 0 (.S1 42 63
  (.S1 24 103 (.S1 82 0 (.F 11 65 77 (.B 69 (.M [(19,29),(33,76),(40,94),(44,58)]) (.F 48 58 80 (.D 59 33
  (.S1 59 0 (.F 70 19 44 (.D 76 55 (.S1 29 30 (.S1 40 94 (.E)))) (.E)))) (.S1 30 40 (.E)))) (.F 94 40 80
  (.M [(19,70),(29,30),(48,58),(59,69)]) (.E)))))))) (.F 6 72 85 (.F 24 25 63 (.C
  [(11,65,33,76,77),(35,36,46,47,61),(29,55,69,48,80)] [(40,94),(44,70),(58,59)]) (.S1 36 0 (.D 100 61 (.S1
  40 94 (.S1 100 0 (.M [(29,55),(33,65),(47,48),(44,58),(69,70),(59,80)])))))) (.D 36 35 (.S1 36 0 (.D 100
  61 (.S1 47 48 (.S1 100 0 (.M [(11,25),(24,63),(44,65),(55,69),(70,80),(76,77)])))))))) (.B 19 (.S1 6 72
  (.D 82 61 (.S1 82 0 (.F 13 52 67 (.F 42 63 74 (.D 100 46 (.D 89 35 (.S1 89 0 (.S1 100 0 (.F 24 25 78 (.F
  59 69 80 (.F 30 4 44 (.F 94 15 55 (.F 47 37 48 (.C [(87,36,22,76,77)] [(11,65)]) (.E)) (.S1 11 37 (.E)))
  (.S1 11 37 (.S1 15 94 (.E)))) (.D 47 4 (.S1 47 0 (.M [(11,65),(22,36),(44,76),(77,87)])))) (.F 30 44 69
  (.S1 59 80 (.D 94 55 (.D 65 22 (.S1 36 37 (.S1 47 48 (.E)))))) (.S1 22 36 (.E)))))))) (.D 78 46 (.S1 78 0
  (.F 11 25 65 (.M [(4,47),(30,69),(15,36),(22,76),(44,87),(55,94),(59,80)]) (.S1 30 69 (.E)))))) (.D 89 63
  (.D 100 74 (.S1 89 0 (.S1 100 0 (.C [(87,25,4,30,44),(11,37,36,22,65),(47,15,94,80,48)]
  [(55,76),(59,69)]))))))))) (.B 77 (.S1 24 25 (.F 13 52 92 (.F 42 74 85 (.F 6 20 72 (.F 82 9 61 (.D 100 46
  (.D 89 35 (.S1 89 0 (.S1 100 0 (.F 36 22 37 (.F 40 30 94 (.F 29 55 80 (.F 47 33 48 (.D 65 44 (.S1 58 59
  (.S1 65 0 (.S1 69 70 (.E))))) (.E)) (.S1 33 47 (.E))) (.D 65 33 (.S1 47 48 (.S1 58 59 (.E))))) (.S1 33 59
  (.D 70 44 (.S1 70 0 (.M [(29,30),(40,94)]))))))))) (.D 89 46 (.S1 36 37 (.S1 89 0 (.M
  [(33,59),(44,58),(55,65),(69,70),(80,94)]))))) (.D 89 35 (.S1 89 0 (.M
  [(9,48),(22,36),(37,47),(44,65),(55,69),(61,100),(70,80)])))) (.S1 89 0 (.C
  [(9,30,29,61,82),(47,33,72,58,37)] [(22,36),(40,94),(44,65),(55,69),(70,80)]))) (.F 6 72 85 (.C
  [(70,44,58,37,69),(40,61,29,55,94),(59,33,47,48,80)] [(22,65),(35,36),(74,100),(46,89)]) (.D 89 35 (.S1
  89 0 (.M [(22,36),(37,47),(44,65),(48,69),(55,94),(61,100),(70,80)])))))) (.B 46 (.S1 6 0 (.F 11 37 65
  (.F 13 52 92 (.F 24 63 103 (.S1 42 74 (.F 35 9 61 (.S1 82 0 (.F 22 48 76 (.F 33 59 87 (.F 40 30 94 (.C
  [(80,29,15,69,70),(4,55,98,44,58)] []) (.E)) (.D 70 4 (.S1 70 0 (.M [(15,29),(30,40)])))) (.D 70 4 (.S1
  59 98 (.S1 70 0 (.M [(15,29),(30,40)])))))) (.M [(4,55),(15,58),(33,76),(59,69),(44,70),(80,94)]))) (.F
  35 61 74 (.S1 40 94 (.C [(22,48,58,44,76),(4,55,29,80,70)] [(15,69),(33,87),(59,98)])) (.M
  [(4,55),(15,58),(33,76),(59,69),(44,70),(80,94)]))) (.S1 24 63 (.F 35 61 74 (.S1 40 94 (.C
  [(22,48,58,44,76),(4,55,29,80,70)] [(15,69),(33,87),(59,98)])) (.M
  [(4,55),(15,58),(33,76),(59,69),(44,70),(80,94)])))) (.D 70 4 (.S1 24 0 (.S1 59 98 (.S1 70 0 (.M
  [(9,30),(13,52),(15,29),(35,61),(40,94),(42,74),(48,87),(82,92)]))))))) (.B 30 (.S1 70 80 (.F 6 72 85 (.D
  82 61 (.D 100 74 (.S1 82 0 (.S1 100 0 (.F 13 52 67 (.S1 42 63 (.D 89 35 (.D 78 24 (.S1 78 0 (.S1 89 0 (.F
  94 15 55 (.B 33 (.M [(11,25),(22,48),(36,98),(37,58)]) (.F 59 58 98 (.F 47 37 48 (.C [(87,25,76,22,36)]
  [(11,65)]) (.E)) (.S1 11 65 (.S1 22 76 (.E))))) (.S1 11 37 (.S1 22 48 (.E))))))))) (.D 89 63 (.S1 89 0
  (.F 94 15 55 (.C [(11,25,76,22,65),(33,47,37,36,87)] [(48,58),(59,98)]) (.S1 11 37 (.E)))))))))) (.C
  [(13,52,78,24,67),(63,37,36,35,89)] [(11,25),(15,94),(47,48),(22,76),(55,65),(61,87),(74,100)]))) (.B 37
  (.D 89 35 (.S1 89 0 (.F 67 13 24 (.F 70 4 44 (.F 78 52 92 (.F 42 74 85 (.C
  [(6,20,59,33,72),(40,61,29,15,94),(22,48,87,55,65)] [(9,82),(25,98)]) (.S1 9 82 (.M
  [(15,94),(25,87),(22,61),(29,55),(33,65),(40,72)]))) (.C [(94,15,25,87,55)]
  [(6,85),(22,48),(29,61),(33,65),(59,98),(74,100),(40,72)])) (.C [(94,15,29,61,40)]
  [(6,20),(9,52),(33,59),(42,85),(72,82),(74,100),(78,92),(22,48)])) (.C
  [(100,9,48,22,61),(4,55,65,44,70),(15,29,72,40,94)] [(6,85),(20,82),(33,87),(59,98),(42,74)])))) (.F 11
  25 65 (.B 48 (.D 100 61 (.S1 100 0 (.F 40 72 94 (.F 6 20 85 (.F 15 29 36 (.F 4 55 70 (.C
  [(98,44,76,33,59)] [(13,67),(24,63),(35,89),(78,92),(82,103),(42,52)]) (.S1 33 59 (.M
  [(13,67),(24,63),(35,89),(78,92),(82,103),(42,52)]))) (.D 59 33 (.D 70 44 (.S1 59 0 (.S1 70 0 (.S1 76 0
  (.C [(89,63,42,52,103)] [(13,67),(24,78),(82,92)]))))))) (.S1 33 76 (.M
  [(4,36),(13,67),(15,29),(24,103),(78,92),(35,89),(44,70),(55,98)]))) (.D 76 44 (.D 70 4 (.D 36 35 (.S1 36
  0 (.S1 70 0 (.S1 76 0 (.M [(13,52),(20,59),(24,63),(42,85),(78,92),(89,103)])))))))))) (.B 61 (.F 9 52 63
  (.S1 89 103 (.C [(92,13,67,24,78),(42,74,20,6,85),(33,59,58,44,76)]
  [(4,36),(15,69),(55,94),(70,80),(72,98)])) (.S1 67 0 (.S1 74 0 (.S1 92 0 (.C [(98,36,4,58,44)]
  [(6,72),(15,69),(33,76),(59,85),(55,94),(70,80)]))))) (.F 22 36 76 (.F 40 72 94 (.F 6 20 85 (.F 100 9 74
  (.F 42 52 63 (.F 13 67 92 (.S1 82 103 (.S1 24 78 (.S1 35 89 (.B 55 (.M [(15,47),(33,59),(44,58),(70,80)])
  (.F 29 15 80 (.C [(69,59,58,4,70),(33,47,98,44,87)] []) (.S1 4 0 (.S1 33 87 (.S1 44 98 (.E))))))))) (.S1
  89 103 (.B 55 (.M [(15,47),(33,59),(44,58),(70,80)]) (.C [(98,44,58,4,47)]
  [(15,29),(33,87),(59,80),(69,70)])))) (.S1 35 67 (.S1 82 92 (.B 55 (.M [(15,47),(33,59),(44,58),(70,80)])
  (.C [(98,44,58,4,47)] [(15,29),(33,87),(59,80),(69,70)]))))) (.S1 89 103 (.F 13 67 92 (.S1 24 78 (.B 55
  (.M [(15,47),(33,59),(44,58),(70,80)]) (.C [(98,44,58,4,47)] [(15,29),(33,87),(59,80),(69,70)]))) (.B 55
  (.M [(15,47),(33,59),(44,58),(70,80)]) (.C [(98,44,58,4,47)] [(15,29),(33,87),(59,80),(69,70)]))))) (.D
  100 9 (.S1 100 0 (.F 13 67 92 (.C [(103,24,78,35,89),(98,44,58,4,47)] [(15,29),(33,87),(55,69),(70,80)])
  (.S1 89 103 (.C [(98,44,58,4,47)] [(15,29),(33,87),(55,69),(70,80)])))))) (.D 47 4 (.D 87 44 (.S1 47 0
  (.D 70 69 (.S1 70 0 (.S1 87 0 (.C [(85,42,52,20,59)]
  [(9,35),(13,67),(24,63),(74,100),(78,92),(89,103)])))))))) (.S1 47 0 (.C
  [(29,72,40,94,80),(6,20,52,42,85),(13,67,24,78,92),(63,9,82,103,89)] [(58,59),(69,70),(74,100)]))))) (.D
  67 13 (.S1 36 0 (.S1 67 0 (.F 47 48 61 (.F 29 72 80 (.S1 40 94 (.S1 58 59 (.S1 69 70 (.C
  [(6,20,52,42,85),(63,9,82,103,89)] [(74,100),(78,92)])))) (.D 85 42 (.S1 69 0 (.D 92 78 (.S1 85 0 (.S1 92
  0 (.M [(9,52),(20,63),(74,100),(89,103)]))))))) (.D 72 6 (.S1 70 0 (.S1 72 0 (.D 92 78 (.S1 92 0 (.S1 94
  0 (.M [(20,52),(42,63),(59,85),(89,103)])))))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_3 : verify R2 cert_g2_3 0x9453a5756aac91d53a6358aa50 16 = true := by decide +kernel

private def cert_g2_4 : Cert :=
  .F 71 61 72 (.B 37 (.F 7 6 46 (.D 89 35 (.S1 89 0 (.F 13 52 67 (.F 24 25 78 (.F 15 77 94 (.F 42 74 96
  (.D 60 59 (.S1 60 0 (.F 31 30 82 (.C [(83,4,55,65,44)] [(22,48),(49,100),(87,101)]) (.M
  [(22,48),(49,100),(55,65),(87,101)])))) (.S1 49 59 (.M [(4,55),(22,65),(44,83),(87,101)]))) (.C
  [(42,74,31,30,96),(48,22,101,100,49)] [(44,65),(59,60),(82,83)])) (.D 94 55 (.S1 94 0 (.C
  [(42,74,31,30,96),(48,22,101,100,49)] [(44,65),(59,60),(82,83)])))) (.C
  [(15,25,4,55,94),(30,44,83,82,96)] [(22,65),(48,87),(49,59),(60,74),(100,101)])))) (.S1 13 52 (.S1 24 0
  (.S1 35 74 (.S1 42 96 (.S1 59 0 (.C [(15,77,4,55,94),(22,48,87,44,65)] [(30,31),(82,83)]))))))) (.B 88
  (.F 13 27 52 (.F 36 35 46 (.F 42 63 96 (.F 24 25 38 (.S1 100 101 (.S1 47 48 (.F 6 7 60 (.C
  [(11,65,44,76,77),(30,31,82,83,69)] [(55,94),(59,80)]) (.D 94 55 (.S1 94 0 (.C [(77,11,65,44,76)]
  [(30,31),(82,83)])))))) (.S1 47 101 (.S1 60 0 (.M [(7,69),(30,31),(44,65),(55,94),(82,83)])))) (.C
  [(100,38,48,47,101)] [(6,7),(11,25),(44,65),(55,76),(69,83),(59,60),(80,94)])) (.S1 6 38 (.S1 24 63 (.S1
  42 96 (.C [(77,11,65,44,76)] [(30,31),(48,69),(55,94),(59,80),(82,83)]))))) (.D 60 46 (.D 36 35 (.S1 36 0
  (.S1 47 101 (.S1 60 0 (.C [(96,30,44,83,82)] [(7,69),(11,25),(24,63),(55,65),(76,77),(80,94)]))))))) (.B
  48 (.S1 59 60 (.F 6 7 101 (.D 100 46 (.S1 100 0 (.F 13 52 67 (.F 42 63 96 (.D 89 35 (.S1 89 0 (.F 24 25
  78 (.C [(11,65,44,76,77),(15,36,4,55,94)] [(30,31),(82,83)]) (.S1 36 0 (.D 94 55 (.D 65 44 (.S1 30 31
  (.S1 65 0 (.S1 82 83 (.E)))))))))) (.D 78 35 (.S1 78 0 (.M [(4,25),(11,65),(15,36),(44,76),(55,94)]))))
  (.S1 63 89 (.M [(4,25),(11,65),(15,36),(30,96),(44,76),(55,94),(82,83)]))))) (.D 89 63 (.S1 89 0 (.F 13
  52 67 (.S1 42 96 (.F 24 25 78 (.C [(11,65,44,76,77),(15,36,4,55,94)] [(30,31),(82,83)]) (.S1 36 0 (.D 94
  55 (.D 65 44 (.S1 30 31 (.S1 65 0 (.S1 82 83 (.E))))))))) (.M
  [(4,25),(11,65),(15,36),(30,96),(44,76),(55,94),(82,83)])))))) (.B 77 (.S1 24 25 (.F 13 27 52 (.F 42 74
  96 (.C [(89,35,49,100,46),(31,30,44,83,82),(60,6,7,69,59)] [(22,36),(47,101),(55,65),(80,94)]) (.D 89 46
  (.D 36 22 (.S1 36 0 (.S1 47 101 (.S1 89 0 (.M [(6,7),(44,65),(49,59),(55,69),(80,94)]))))))) (.D 49 35
  (.S1 49 0 (.D 74 60 (.S1 74 0 (.M
  [(7,46),(22,36),(30,44),(47,101),(55,65),(69,83),(80,94),(82,96)]))))))) (.F 11 25 65 (.B 101 (.S1 7 46
  (.F 15 36 94 (.F 49 59 63 (.S1 60 74 (.C [(42,52,31,30,96),(4,55,76,44,83),(13,27,78,24,67)] [(38,89)]))
  (.D 67 13 (.S1 52 78 (.S1 67 0 (.S1 74 0 (.M [(4,55),(30,96),(44,76),(82,83)])))))) (.D 76 44 (.S1 76 0
  (.D 83 82 (.S1 83 0 (.C [(96,30,31,52,42),(13,27,78,24,67),(38,59,49,63,89)] [(60,74)]))))))) (.F 22 36
  76 (.F 87 44 55 (.F 94 15 80 (.F 47 4 46 (.F 7 6 69 (.D 83 82 (.S1 83 0 (.F 30 31 96 (.F 60 59 74 (.F 42
  52 63 (.C [(13,27,78,24,67),(35,49,100,38,89)] []) (.S1 27 100 (.E))) (.D 89 63 (.S1 89 0 (.M
  [(13,52),(24,67)])))) (.D 60 59 (.S1 60 0 (.C [(13,27,78,24,67),(35,49,100,38,89)] [])))))) (.D 100 74
  (.S1 100 0 (.M [(13,52),(24,78),(63,89),(31,82),(35,67),(42,96)])))) (.D 69 59 (.S1 69 0 (.M
  [(6,27),(13,52),(24,38),(31,63),(35,49),(42,74),(82,96)])))) (.F 4 30 83 (.F 82 31 96 (.B 89 (.M
  [(6,60),(49,100),(13,52),(24,67),(42,74)]) (.B 78 (.S1 13 67 (.M [(6,38),(42,63),(49,100),(60,74)])) (.C
  [(67,13,27,100,46)] [(6,38),(24,63),(35,49),(42,52),(60,74)]))) (.C [(100,27,6,60,46)]
  [(13,67),(24,78),(38,89),(35,49)])) (.B 89 (.M [(6,60),(49,100),(13,52),(24,67),(42,74)]) (.B 78 (.S1 13
  67 (.M [(6,38),(42,63),(49,100),(60,74)])) (.C [(67,13,27,100,46)]
  [(6,38),(24,63),(35,49),(42,52),(60,74)]))))) (.S1 15 47 (.F 80 7 59 (.F 82 31 96 (.B 89 (.M
  [(6,60),(49,100),(13,52),(24,67),(42,74)]) (.B 78 (.S1 13 67 (.M [(6,38),(42,63),(49,100),(60,74)])) (.C
  [(67,13,27,100,46)] [(6,38),(24,63),(35,49),(42,52),(60,74)]))) (.C [(100,27,6,60,46)]
  [(13,67),(24,78),(38,89),(35,49)])) (.D 100 74 (.S1 100 0 (.M
  [(13,52),(24,78),(63,89),(31,82),(35,67),(42,96)])))))) (.S1 47 0 (.D 94 80 (.S1 94 0 (.F 7 6 69 (.D 83
  82 (.S1 83 0 (.F 30 31 96 (.F 60 59 74 (.F 42 52 63 (.S1 49 100 (.C [(89,27,78,24,38)] [(13,67)])) (.E))
  (.D 89 63 (.S1 89 0 (.M [(13,52),(24,67)])))) (.D 60 59 (.S1 49 100 (.S1 60 0 (.C [(89,27,78,24,38)]
  [(13,67)]))))))) (.D 89 63 (.D 100 74 (.S1 89 0 (.S1 100 0 (.M
  [(13,52),(24,67),(31,82),(42,96)]))))))))))) (.D 67 13 (.S1 36 0 (.S1 47 101 (.S1 67 0 (.D 94 80 (.S1 94
  0 (.F 7 6 69 (.D 83 82 (.S1 83 0 (.F 30 31 96 (.F 60 59 74 (.C [(89,27,78,52,38)] [(42,63),(49,100)])
  (.S1 52 78 (.E))) (.D 78 27 (.D 89 38 (.D 100 49 (.S1 59 60 (.E)))))))) (.D 78 52 (.D 89 63 (.D 100 74
  (.S1 31 82 (.E))))))))))))))))) (.F 96 30 42 (.F 101 69 80 (.F 83 4 44 (.F 36 15 37 (.D 94 55 (.D 65 11
  (.S1 65 0 (.S1 94 0 (.F 25 24 76 (.B 38 (.M [(13,67),(27,78),(31,63),(49,88)]) (.F 59 27 49 (.S1 48 74
  (.F 13 52 67 (.S1 31 63 (.S1 77 78 (.S1 88 89 (.E)))) (.E))) (.D 52 31 (.E)))) (.M
  [(13,27),(31,52),(48,74),(49,59),(88,89)])))))) (.D 59 49 (.S1 48 74 (.S1 31 52 (.S1 13 67 (.S1 24 78
  (.E))))))) (.S1 11 37 (.S1 15 94 (.M [(13,67),(27,59),(24,38),(31,74),(52,78),(48,49),(63,89)])))) (.D 36
  4 (.S1 36 0 (.C [(89,27,13,52,38)] [(11,25),(24,78),(31,74),(44,65),(49,63),(67,88),(76,77)])))) (.D 101
  80 (.S1 83 0 (.S1 101 0 (.F 13 27 67 (.F 36 15 37 (.D 94 55 (.D 65 11 (.S1 65 0 (.S1 94 0 (.F 25 24 76
  (.M [(38,48),(49,59),(77,78),(88,89)]) (.S1 48 49 (.S1 59 0 (.S1 88 89 (.E))))))))) (.S1 24 78 (.S1 48 49
  (.E)))) (.D 36 15 (.S1 36 0 (.S1 38 0 (.S1 49 0 (.D 94 55 (.D 65 11 (.E))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_4 : verify R2 cert_g2_4 0x31438d75aab893d478cb40a8d0 16 = true := by decide +kernel

private def cert_g2_5 : Cert :=
  .B 69 (.F 4 58 77 (.S1 11 65 (.D 98 44 (.S1 98 0 (.F 22 61 76 (.S1 29 80 (.S1 33 87 (.S1 40 94 (.F 27 6
  13 (.F 96 42 82 (.C [(74,31,52,9,35),(38,24,63,49,92)] [(71,103)]) (.S1 24 38 (.E))) (.C
  [(82,9,35,74,31)] [(24,63),(42,96),(71,103)]))))) (.D 96 42 (.D 74 31 (.S1 74 0 (.S1 80 94 (.S1 96 0 (.M
  [(6,27),(9,52),(13,92),(24,38),(49,63)])))))))))) (.S1 24 0 (.S1 33 65 (.S1 22 61 (.S1 29 80 (.S1 40 94
  (.M [(6,27),(9,82),(35,49),(13,52),(31,74),(42,96),(71,92)]))))))) (.B 70 (.S1 6 101 (.S1 18 61 (.F 13 52
  92 (.F 24 63 103 (.S1 42 74 (.D 35 9 (.S1 35 0 (.S1 82 83 (.F 30 29 40 (.F 94 15 55 (.F 98 59 77 (.F 11
  37 65 (.D 58 48 (.S1 22 76 (.S1 33 87 (.E)))) (.E)) (.D 48 22 (.E))) (.S1 11 37 (.S1 22 48 (.E)))) (.F 98
  59 77 (.F 11 37 65 (.D 58 48 (.S1 22 76 (.S1 33 87 (.E)))) (.E)) (.D 48 22 (.E)))))))) (.S1 11 65 (.S1 35
  74 (.M [(15,58),(29,83),(22,48),(33,87),(59,98),(40,94),(55,76)])))) (.S1 24 63 (.S1 35 74 (.C
  [(40,83,29,15,94),(11,37,76,22,65)] [(33,59),(48,58),(55,87),(77,98)])))))) (.B 48 (.S1 6 101 (.S1 35 61
  (.F 13 52 92 (.S1 71 103 (.S1 24 63 (.S1 42 96 (.F 18 4 44 (.F 31 30 82 (.F 37 11 76 (.C
  [(94,15,29,83,40)] [(33,59),(55,65),(77,98)]) (.S1 59 98 (.M [(15,29),(40,83)]))) (.C [(94,15,77,76,55)]
  [(11,37),(33,65),(59,98)])) (.S1 11 37 (.D 29 15 (.S1 29 0 (.S1 31 82 (.S1 33 59 (.E)))))))))) (.S1 24 63
  (.S1 96 0 (.C [(94,15,29,83,40)] [(4,18),(11,37),(33,59),(44,65),(55,76),(77,98)])))))) (.B 30 (.D 71 61
  (.S1 18 80 (.S1 71 0 (.S1 82 83 (.F 13 27 52 (.F 24 38 63 (.S1 42 74 (.F 6 49 101 (.S1 35 0 (.F 22 65 76
  (.F 11 37 77 (.M [(15,94),(58,59),(33,87),(55,98)]) (.S1 33 59 (.E))) (.D 94 15 (.S1 58 59 (.E))))) (.M
  [(11,37),(15,94),(77,98),(33,65),(55,76)]))) (.S1 11 65 (.D 74 35 (.D 98 55 (.D 94 15 (.S1 58 101 (.S1 22
  76 (.E)))))))) (.S1 24 63 (.D 49 35 (.S1 49 0 (.S1 74 0 (.F 11 65 77 (.D 98 55 (.D 94 15 (.S1 58 101 (.S1
  22 76 (.S1 33 87 (.E)))))) (.E))))))))))) (.F 96 42 82 (.F 74 31 35 (.B 77 (.S1 24 0 (.C
  [(9,52,13,92,71),(33,59,58,44,65)] [(6,49),(27,37),(18,61),(22,101),(29,55),(80,94),(40,83)])) (.F 11 37
  65 (.B 59 (.S1 6 101 (.C [(94,15,29,61,40)]
  [(4,18),(9,52),(13,92),(22,76),(24,63),(44,83),(55,87),(71,103)])) (.F 27 6 13 (.F 33 76 87 (.F 22 61 101
  (.F 40 83 94 (.F 15 29 58 (.D 80 18 (.S1 4 55 (.S1 44 98 (.S1 80 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)])))))) (.S1 18 0 (.S1 98 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)]))))) (.S1 18 0 (.S1 58 0 (.S1 98 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)])))))) (.S1 15 94 (.M [(4,55),(9,52),(24,103),(38,92),(44,83),(49,63)])))
  (.S1 98 0 (.F 18 4 80 (.D 58 15 (.S1 29 83 (.S1 40 94 (.S1 58 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)])))))) (.S1 15 0 (.S1 40 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)]))))))) (.C [(9,63,24,103,71),(22,61,18,44,76)]
  [(4,58),(55,98),(15,29),(33,87),(40,83),(80,94)]))) (.S1 24 0 (.D 98 59 (.S1 98 0 (.M
  [(4,18),(6,49),(9,52),(13,92),(15,29),(40,83),(61,71),(87,101)])))))) (.F 6 27 38 (.S1 13 92 (.S1 24 103
  (.S1 71 0 (.F 22 65 76 (.F 11 37 77 (.F 33 59 87 (.F 40 83 94 (.C [(80,18,4,55,29)] [(15,58),(44,98)])
  (.E)) (.D 18 4 (.S1 18 0 (.M [(15,29),(40,83)])))) (.S1 18 44 (.S1 33 59 (.M [(29,55),(40,83)])))) (.D 98
  59 (.S1 87 0 (.S1 98 0 (.C [(58,4,83,29,15)] [(18,80),(40,94)])))))))) (.S1 11 65 (.S1 22 76 (.S1 33 87
  (.S1 71 103 (.M [(4,18),(15,29),(40,83),(44,58),(55,98),(80,94)]))))))) (.S1 13 27 (.S1 24 38 (.S1 40 94
  (.S1 71 0 (.F 6 49 101 (.S1 35 0 (.F 22 65 76 (.C [(80,18,4,55,29),(11,37,58,15,77),(33,59,98,44,87)] [])
  (.D 98 59 (.S1 87 0 (.S1 98 0 (.M [(4,58),(18,80),(15,29)])))))) (.M
  [(4,18),(11,37),(15,29),(33,65),(44,76),(55,98)]))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_5 : verify R2 cert_g2_5 0xa5508d34e2ac93156ae944aa50 16 = true := by decide +kernel

private def cert_g2_6 : Cert :=
  .D 83 82 (.S1 83 0 (.F 18 72 80 (.F 71 70 85 (.F 94 15 55 (.B 38 (.S1 60 74 (.S1 42 63 (.D 49 35 (.D 67
  13 (.S1 27 78 (.S1 49 0 (.S1 67 0 (.F 11 25 65 (.F 58 7 101 (.C [(98,36,87,33,47)] [(22,76)]) (.E)) (.S1
  7 58 (.S1 36 0 (.S1 47 101 (.E)))))))))))) (.B 35 (.S1 24 63 (.D 100 27 (.S1 13 52 (.S1 42 0 (.S1 100 0
  (.F 6 7 60 (.B 33 (.S1 22 48 (.D 58 37 (.S1 11 77 (.E)))) (.C [(59,58,37,47,98),(11,65,22,76,77)]
  [(48,87)])) (.C [(87,48,22,76,77)] [(11,65),(37,47)]))))))) (.F 89 27 63 (.F 13 52 67 (.S1 42 74 (.F 24
  25 78 (.F 60 6 59 (.F 49 48 100 (.B 33 (.M [(11,37),(22,36),(58,101),(77,98)]) (.F 7 58 98 (.F 47 37 101
  (.C [(87,36,22,76,77)] [(11,65)]) (.E)) (.S1 11 65 (.S1 22 76 (.E))))) (.F 7 33 98 (.D 65 11 (.S1 36 37
  (.S1 65 0 (.S1 76 77 (.E))))) (.E))) (.S1 100 0 (.F 47 37 48 (.C [(87,36,22,76,77)] [(11,65)]) (.E))))
  (.F 36 22 37 (.D 65 33 (.S1 65 0 (.F 7 6 58 (.D 60 59 (.S1 60 0 (.C [(101,47,48,49,100)] []))) (.E))))
  (.D 100 49 (.S1 100 0 (.M [(6,7),(33,59)])))))) (.B 48 (.S1 100 101 (.M
  [(6,60),(7,98),(11,65),(25,76),(33,59),(36,37)])) (.F 74 60 100 (.F 49 6 59 (.C
  [(7,33,47,37,58),(11,25,76,22,65)] [(36,98),(87,101)]) (.D 47 37 (.S1 47 0 (.M
  [(11,65),(25,76),(22,36)])))) (.F 58 7 37 (.M [(11,65),(25,76),(22,36),(33,87),(47,98)]) (.E))))) (.S1 52
  0 (.S1 60 74 (.S1 67 0 (.C [(87,25,11,65,33)] [(7,58),(22,76),(36,98),(47,101)]))))))) (.S1 11 37 (.F 7 6
  33 (.F 22 48 101 (.F 60 59 74 (.F 42 52 63 (.M [(13,67),(27,78),(24,38),(35,89),(49,100)]) (.E)) (.D 89
  63 (.S1 89 0 (.M [(13,52),(24,67)])))) (.S1 59 60 (.D 89 63 (.S1 42 52 (.S1 13 67 (.E)))))) (.S1 22 48
  (.D 100 74 (.S1 100 0 (.M [(13,52),(24,78),(35,67),(42,63)]))))))) (.F 13 52 67 (.F 89 35 63 (.F 24 25 78
  (.F 74 48 100 (.F 94 15 55 (.C [(7,33,47,37,58),(11,65,22,76,77)] [(36,98),(87,101)]) (.S1 7 33 (.E)))
  (.M [(7,33),(11,37),(15,94),(36,98),(55,65),(76,77)])) (.D 94 55 (.S1 94 0 (.M
  [(7,33),(22,65),(36,37),(47,101),(48,58),(74,100)])))) (.S1 11 65 (.S1 100 0 (.M
  [(7,58),(33,87),(15,94),(47,98),(22,48),(55,76)])))) (.D 89 63 (.S1 89 0 (.F 74 48 100 (.F 94 15 55 (.C
  [(7,33,47,37,58),(11,25,76,22,65)] [(36,98),(87,101)]) (.S1 7 33 (.E))) (.M
  [(7,33),(11,25),(15,94),(36,98),(37,76),(55,65)])))))) (.D 47 15 (.D 85 42 (.S1 47 0 (.S1 60 74 (.S1 85 0
  (.B 77 (.D 52 13 (.S1 24 25 (.S1 52 0 (.S1 55 65 (.S1 22 36 (.M [(27,89),(35,49)])))))) (.C
  [(11,25,76,22,65),(13,27,78,24,67)] [(35,36),(38,52),(49,100),(63,89),(55,87)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_6 : verify R2 cert_g2_6 0x3442ad75ca9c93847a0b44a8c0 16 = true := by decide +kernel

private def cert_g2_7 : Cert :=
  .D 89 35 (.S1 89 0 (.F 67 13 24 (.F 78 52 92 (.B 72 (.S1 7 0 (.F 15 25 94 (.F 20 59 74 (.C
  [(31,70,96,42,85),(4,55,65,44,83)] [(9,60),(48,87),(22,101),(49,100)]) (.S1 9 0 (.D 96 70 (.S1 96 0 (.M
  [(4,55),(22,65),(44,83),(87,101)]))))) (.D 83 44 (.D 65 22 (.S1 65 0 (.S1 83 0 (.D 101 100 (.S1 101 0 (.F
  9 48 60 (.F 20 59 74 (.S1 49 70 (.S1 31 85 (.S1 42 96 (.E)))) (.E)) (.S1 20 0 (.S1 31 85 (.S1 42 96
  (.E))))))))))))) (.F 18 4 44 (.F 40 83 94 (.F 15 25 29 (.B 6 (.C [(100,9,82,31,74)]
  [(22,48),(33,87),(59,98),(42,96),(55,65),(70,71)]) (.F 7 33 98 (.F 55 65 87 (.F 22 48 101 (.B 70 (.M
  [(9,82),(20,59),(42,85),(74,100)]) (.C [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)])) (.M
  [(20,71),(59,60),(31,70),(42,85),(82,96)])) (.B 70 (.M [(9,82),(20,59),(42,85),(74,100)]) (.C
  [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)]))) (.C
  [(22,48,9,100,101),(60,70,71,20,74),(31,82,96,42,85)] []))) (.F 7 6 33 (.D 65 22 (.S1 65 0 (.D 101 100
  (.S1 101 0 (.B 70 (.M [(9,48),(20,82),(59,85),(42,74)]) (.F 49 48 59 (.C
  [(60,9,71,20,74),(31,82,96,42,85)] []) (.S1 31 82 (.S1 42 96 (.E))))))))) (.S1 22 48 (.M
  [(9,71),(31,70),(42,74),(82,96)])))) (.F 25 87 98 (.F 7 6 33 (.D 65 22 (.S1 65 0 (.D 101 100 (.S1 101 0
  (.F 96 42 70 (.F 31 74 85 (.C [(71,9,60,59,20)] [(48,49)]) (.E)) (.S1 9 48 (.E))))))) (.S1 22 48 (.M
  [(9,71),(31,70),(42,96),(74,100)]))) (.S1 22 65 (.C [(96,42,74,31,70)]
  [(6,20),(9,60),(49,100),(71,85)])))) (.D 29 15 (.S1 29 0 (.S1 40 94 (.F 7 6 33 (.F 22 48 101 (.C
  [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)]) (.D 60 59 (.S1 60 0 (.M
  [(20,71),(31,82),(42,85)])))) (.D 71 9 (.S1 22 48 (.S1 71 0 (.D 100 74 (.S1 31 82 (.E)))))))))))) (.D 96
  70 (.S1 96 0 (.C [(74,48,22,101,100),(85,6,7,33,59),(65,44,18,4,55),(83,29,15,94,40)]
  [(25,87),(72,98)])))) (.F 15 29 94 (.F 40 72 83 (.F 18 4 44 (.B 6 (.C [(100,9,82,31,74)]
  [(22,48),(33,87),(59,98),(42,96),(55,65),(70,71)]) (.F 7 33 98 (.F 55 65 87 (.F 22 48 101 (.B 70 (.M
  [(9,82),(20,59),(42,85),(74,100)]) (.C [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)])) (.M
  [(20,71),(59,60),(31,70),(42,85),(82,96)])) (.B 70 (.M [(9,82),(20,59),(42,85),(74,100)]) (.C
  [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)]))) (.C
  [(22,48,9,100,101),(60,70,71,20,74),(31,82,96,42,85)] []))) (.F 7 6 33 (.F 22 48 101 (.C
  [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)]) (.D 60 59 (.S1 60 0 (.M
  [(20,71),(31,82),(42,85)])))) (.D 71 9 (.S1 22 48 (.S1 71 0 (.D 100 74 (.S1 31 82 (.E)))))))) (.S1 7 0
  (.C [(20,59,49,48,74),(22,65,55,87,101)] [(9,100),(60,70),(31,85),(42,96)]))) (.F 4 18 70 (.F 96 42 82
  (.F 31 74 85 (.F 71 9 20 (.F 60 6 59 (.C [(98,7,33,65,44)] [(22,48),(49,100),(87,101)]) (.S1 100 0 (.M
  [(22,48),(44,65)]))) (.S1 49 0 (.M [(7,33),(22,65),(44,98),(87,101)]))) (.S1 9 0 (.S1 49 0 (.M
  [(7,33),(22,65),(44,98),(87,101)])))) (.S1 71 0 (.F 60 6 59 (.C [(98,7,33,65,44)]
  [(22,48),(49,100),(87,101)]) (.S1 100 0 (.M [(22,48),(44,65)]))))) (.C [(98,7,6,20,59)]
  [(9,82),(48,74),(22,65),(33,87),(42,85),(100,101)])))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_7 : verify R2 cert_g2_7 0x3552ac45ca1893150aa354a2d0 16 = true := by decide +kernel

private def cert_g2_8 : Cert :=
  .S1 100 101 (.F 11 25 65 (.F 96 42 82 (.B 72 (.S1 7 0 (.F 15 36 94 (.C
  [(83,4,55,76,44),(78,24,63,20,52)] [(13,92),(31,85),(35,67),(89,103),(59,60)]) (.D 76 44 (.S1 76 0 (.S1
  83 0 (.C [(67,13,52,78,24),(20,59,85,31,63)] [(60,92),(89,103)])))))) (.F 18 4 44 (.F 40 83 94 (.F 15 29
  36 (.F 55 76 98 (.F 7 6 33 (.B 52 (.M [(24,63),(35,67),(59,60),(71,85)]) (.F 13 67 92 (.M
  [(20,71),(59,60),(24,63),(31,85),(35,78),(89,103)]) (.D 103 89 (.S1 103 0 (.M [(20,59),(31,63)]))))) (.M
  [(13,52),(24,78),(35,67),(71,92),(89,103),(31,63)])) (.B 52 (.M [(6,60),(24,63),(35,67),(71,85)]) (.F 13
  67 92 (.M [(6,60),(20,71),(24,63),(31,85),(35,78),(89,103)]) (.D 103 89 (.S1 103 0 (.M
  [(6,20),(31,63)])))))) (.D 76 33 (.D 7 6 (.S1 7 0 (.S1 76 0 (.F 67 13 24 (.F 78 52 92 (.C
  [(89,63,20,71,103)] [(31,85),(59,60)]) (.S1 59 85 (.E))) (.S1 31 85 (.D 71 20 (.S1 59 60 (.E))))))))))
  (.D 76 33 (.S1 76 0 (.F 7 6 98 (.D 36 35 (.S1 36 0 (.F 67 13 24 (.F 78 52 92 (.C [(89,63,20,71,103)]
  [(31,85),(59,60)]) (.S1 59 85 (.E))) (.S1 31 85 (.D 71 20 (.S1 59 60 (.E))))))) (.M
  [(13,52),(24,78),(35,67),(71,92),(89,103),(31,63)]))))) (.D 29 15 (.S1 29 0 (.S1 40 94 (.F 7 6 33 (.B 52
  (.M [(24,63),(35,67),(59,60),(71,85)]) (.F 13 67 92 (.M
  [(20,71),(59,60),(24,63),(31,85),(35,78),(89,103)]) (.D 103 89 (.S1 103 0 (.M [(20,59),(31,63)]))))) (.M
  [(13,52),(24,78),(35,67),(71,92),(89,103),(31,63)]))))))) (.S1 13 67 (.S1 24 78 (.D 89 35 (.S1 40 94 (.S1
  71 0 (.S1 89 0 (.F 6 7 60 (.C [(55,4,18,44,76)] [(15,29),(33,59),(36,98)]) (.M
  [(4,18),(15,36),(29,55),(44,76)]))))))))) (.D 7 6 (.S1 7 0 (.D 67 13 (.S1 18 72 (.S1 29 83 (.S1 36 0 (.S1
  40 94 (.S1 67 0 (.F 78 52 92 (.F 60 59 103 (.D 89 63 (.S1 89 0 (.C [(96,42,85,31,82)] [(20,71)]))) (.S1
  31 63 (.E))) (.S1 59 85 (.E))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_8 : verify R2 cert_g2_8 0xb5522c518a9890151aa314a8d0 16 = true := by decide +kernel

private def cert_g2_9 : Cert :=
  .F 11 25 65 (.F 22 36 76 (.F 33 47 87 (.F 40 83 94 (.F 80 18 29 (.F 4 55 58 (.S1 15 69 (.S1 44 98 (.F 96
  42 82 (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35 89 (.E)))) (.E)) (.S1 35 67
  (.E))) (.S1 89 103 (.M [(13,67),(24,78)]))) (.S1 13 67 (.S1 24 78 (.S1 35 89 (.E))))))) (.C
  [(96,42,52,9,82),(13,67,24,78,92)] [(31,63),(35,89),(74,100),(71,103)])) (.S1 58 0 (.S1 98 0 (.F 96 42 82
  (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35 89 (.E)))) (.E)) (.S1 35 67 (.E)))
  (.S1 89 103 (.M [(13,67),(24,78)]))) (.S1 13 67 (.S1 24 78 (.S1 35 89 (.E)))))))) (.S1 18 0 (.D 96 42
  (.S1 58 0 (.S1 96 0 (.S1 98 0 (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35 89
  (.E)))) (.E)) (.S1 35 67 (.E))) (.S1 89 103 (.M [(13,67),(24,78)]))))))))) (.S1 58 0 (.F 18 69 80 (.S1 29
  83 (.S1 40 94 (.F 96 42 82 (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35 89
  (.E)))) (.E)) (.S1 35 67 (.E))) (.S1 89 103 (.M [(13,67),(24,78)]))) (.S1 13 67 (.S1 24 78 (.S1 35 89
  (.E))))))) (.S1 40 0 (.F 96 42 82 (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35
  89 (.E)))) (.E)) (.S1 35 67 (.E))) (.S1 89 103 (.M [(13,67),(24,78)]))) (.S1 13 67 (.S1 24 78 (.S1 35 89
  (.E))))))))) (.S1 47 0 (.S1 58 0 (.F 18 69 80 (.S1 29 83 (.S1 40 94 (.F 67 13 24 (.C
  [(78,52,9,71,92),(89,63,31,82,103)] [(42,96),(74,100)]) (.D 71 9 (.S1 71 0 (.D 100 74 (.S1 31 82 (.S1 42
  96 (.E))))))))) (.S1 40 0 (.F 67 13 24 (.C [(78,52,9,71,92),(89,63,31,82,103)] [(42,96),(74,100)]) (.D 71
  9 (.S1 71 0 (.D 100 74 (.S1 31 82 (.S1 42 96 (.E)))))))))))) (.D 67 13 (.S1 36 0 (.S1 47 0 (.S1 58 0 (.S1
  67 0 (.C [(94,40,83,29,80),(78,52,9,71,92),(89,63,31,82,103)] [(18,69),(42,96),(74,100)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_9 : verify R2 cert_g2_9 0x95528d54aa8490951aa344aa10 16 = true := by decide +kernel

private def cert_g2_10 : Cert :=
  .D 67 13 (.D 36 22 (.D 47 33 (.S1 36 0 (.S1 47 0 (.S1 67 0 (.F 65 44 55 (.F 58 7 72 (.F 18 69 80 (.S1 29
  83 (.S1 40 94 (.F 96 42 82 (.F 85 31 71 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9
  60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))) (.D 78 27 (.D 89 38 (.S1
  49 100 (.E))))) (.D 78 27 (.D 89 38 (.S1 49 100 (.E))))))) (.S1 40 0 (.F 96 42 82 (.F 85 31 71 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E))
  (.S1 27 78 (.S1 38 92 (.E))))) (.D 78 27 (.D 89 38 (.S1 49 100 (.E))))) (.D 78 27 (.D 89 38 (.S1 49 100
  (.E))))))) (.D 96 42 (.D 85 31 (.S1 83 0 (.S1 85 0 (.S1 94 0 (.S1 96 0 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E))
  (.S1 27 78 (.S1 38 92 (.E)))))))))))) (.S1 7 80 (.S1 40 72 (.F 96 42 82 (.F 85 31 71 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.C [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)])) (.D 78 27
  (.D 89 38 (.E)))) (.D 78 27 (.D 89 38 (.E))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_10 : verify R2 cert_g2_10 0x91522d45aa94929552a8542280 16 = true := by decide +kernel

private def cert_g2_tail : Cert :=
  .S1 11 65 (.D 96 42 (.S1 96 0 (.F 22 36 76 (.F 85 31 71 (.B 35 (.F 20 52 63 (.F 13 27 92 (.D 100 38 (.S1
  24 103 (.S1 60 0 (.S1 100 0 (.B 55 (.C [(83,40,72,18,44)] [(7,80),(33,47),(15,58)]) (.F 87 33 44 (.B 15
  (.M [(4,18),(7,80),(40,83),(72,98)]) (.F 47 4 98 (.C [(58,7,69,18,72),(29,80,94,40,83)] []) (.S1 29 80
  (.S1 40 94 (.E))))) (.S1 4 0 (.D 69 15 (.S1 29 80 (.S1 40 94 (.E))))))))))) (.S1 24 103 (.B 55 (.M
  [(7,33),(15,47),(18,80),(44,58),(40,72)]) (.F 87 33 44 (.B 15 (.M [(4,18),(7,80),(40,83),(72,98)]) (.C
  [(69,7,58,4,18)] [(29,72),(40,83),(47,98),(80,94)])) (.S1 4 0 (.D 69 15 (.S1 29 80 (.E)))))))) (.S1 27
  100 (.S1 60 92 (.B 55 (.M [(7,33),(15,47),(18,80),(44,58),(40,72)]) (.F 87 33 44 (.B 15 (.M
  [(4,18),(7,80),(40,83),(72,98)]) (.C [(69,7,58,4,18)] [(29,72),(40,83),(47,98),(80,94)])) (.S1 4 0 (.D 69
  15 (.S1 29 80 (.E))))))))) (.F 67 13 24 (.B 55 (.F 15 47 58 (.F 7 33 80 (.F 18 44 72 (.S1 40 83 (.B 52
  (.M [(27,89),(49,63),(60,92),(74,100)]) (.C [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)]))) (.B
  52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.C [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)])))
  (.S1 40 83 (.S1 44 0 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E)))))))) (.S1 18 80 (.S1 40 83 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.C [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)]))))) (.F 87
  33 44 (.B 15 (.F 4 18 83 (.D 80 7 (.S1 40 72 (.S1 80 0 (.S1 98 0 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E))
  (.S1 27 78 (.S1 38 92 (.E))))))))) (.S1 7 98 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.C
  [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)])))) (.F 47 4 98 (.F 58 7 72 (.F 18 69 80 (.S1 29 83
  (.S1 40 94 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))))) (.S1 40 0 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E))
  (.S1 27 78 (.S1 38 92 (.E))))))) (.S1 83 0 (.S1 94 0 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F
  20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E)))))))) (.S1 29
  80 (.S1 40 94 (.S1 69 0 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E)))))))))) (.S1 4 0 (.D 69 15 (.S1 29 80
  (.S1 40 94 (.S1 69 0 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E)))))))))))) (.S1 20 74 (.D 60 9 (.S1 49
  100 (.S1 60 0 (.S1 89 0 (.B 55 (.C [(83,40,72,18,44)] [(7,80),(33,47),(15,58)]) (.F 87 33 44 (.B 15 (.M
  [(4,18),(7,80),(40,83),(72,98)]) (.F 47 4 98 (.C [(58,7,69,18,72),(29,80,94,40,83)] []) (.S1 29 80 (.S1
  40 94 (.E))))) (.S1 4 0 (.D 69 15 (.S1 29 80 (.S1 40 94 (.E)))))))))))))) (.S1 60 0 (.F 13 27 67 (.F 24
  38 78 (.D 89 35 (.S1 49 100 (.S1 89 0 (.F 40 83 94 (.B 7 (.M [(4,18),(15,47),(29,55),(44,87)]) (.F 33 47
  87 (.F 80 18 29 (.C [(69,15,58,4,55)] [(44,98)]) (.E)) (.D 69 18 (.S1 29 80 (.E))))) (.D 58 7 (.S1 18 0
  (.D 87 33 (.S1 47 98 (.E))))))))) (.S1 49 0 (.F 40 83 94 (.B 7 (.M [(4,18),(15,47),(29,55),(44,87)]) (.F
  33 47 87 (.F 80 18 29 (.C [(69,15,58,4,55)] [(44,98)]) (.E)) (.D 69 18 (.S1 29 80 (.E))))) (.D 58 7 (.S1
  18 0 (.D 87 33 (.S1 47 98 (.E)))))))) (.S1 38 0 (.S1 49 0 (.F 40 83 94 (.B 7 (.M
  [(4,18),(15,47),(29,55),(44,87)]) (.F 33 47 87 (.F 80 18 29 (.C [(69,15,58,4,55)] [(44,98)]) (.E)) (.D 69
  18 (.S1 29 80 (.E))))) (.D 58 7 (.S1 18 0 (.D 87 33 (.S1 47 98 (.E))))))))))) (.S1 47 0 (.F 58 7 72 (.F
  18 69 80 (.S1 29 83 (.S1 40 94 (.F 67 13 24 (.F 85 31 71 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)])
  (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))) (.D 78
  27 (.D 89 38 (.S1 49 100 (.E))))) (.S1 49 100 (.S1 89 0 (.C [(85,31,74,20,71)] [(9,60)])))))) (.S1 40 0
  (.F 67 13 24 (.F 85 31 71 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))) (.D 78 27 (.D 89 38 (.S1 49 100
  (.E))))) (.S1 49 100 (.S1 89 0 (.C [(85,31,74,20,71)] [(9,60)])))))) (.D 85 31 (.S1 83 0 (.S1 85 0 (.S1
  94 0 (.F 67 13 24 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))) (.S1 20 74 (.D 60 9 (.S1 49 100
  (.E))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_tail : verify R2 cert_g2_tail 0x9552a955aa9492955aa954aa90 17 = true := by decide +kernel

private lemma P_g2 : P R2 0xfd57ad75eabe97d57aeb5eabf0 17 := by
  have hinv_0 : ∀ x : Fin 105, (0xfd57ad75eabe97d57aeb5eabf0 : ℕ).testBit (invG 2 x).val = (0xfd57ad75eabe97d57aeb5eabf0 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R2 (clrv R2 0xfd57ad75eabe97d57aeb5eabf0 5) 16 := by
    have heq : clrv R2 0xfd57ad75eabe97d57aeb5eabf0 5 = 0xec55ad3562b696c55a6b562b80 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_0
  have hrem_0 : rem2 0xfd57ad75eabe97d57aeb5eabf0 5 (invG 2 ⟨5, by omega⟩).val = 0xbd57ad75eabe97d57aeb5eabd0 := by decide +kernel
  have hinv_1 : ∀ x : Fin 105, (0xbd57ad75eabe97d57aeb5eabd0 : ℕ).testBit (invG 2 x).val = (0xbd57ad75eabe97d57aeb5eabd0 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R2 (clrv R2 0xbd57ad75eabe97d57aeb5eabd0 8) 16 := by
    have heq : clrv R2 0xbd57ad75eabe97d57aeb5eabd0 8 = 0x35472d71aab697547acb1aa850 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_1
  have hrem_1 : rem2 0xbd57ad75eabe97d57aeb5eabd0 8 (invG 2 ⟨8, by omega⟩).val = 0xb557ad75eabe97d57aeb5eaad0 := by decide +kernel
  have hinv_2 : ∀ x : Fin 105, (0xb557ad75eabe97d57aeb5eaad0 : ℕ).testBit (invG 2 x).val = (0xb557ad75eabe97d57aeb5eaad0 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R2 (clrv R2 0xb557ad75eabe97d57aeb5eaad0 50) 16 := by
    have heq : clrv R2 0xb557ad75eabe97d57aeb5eaad0 50 = 0x9555a9656aae91d46aca5aa250 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_2
  have hrem_2 : rem2 0xb557ad75eabe97d57aeb5eaad0 50 (invG 2 ⟨50, by omega⟩).val = 0xb557ad75eabc93d57aeb5eaad0 := by decide +kernel
  have hinv_3 : ∀ x : Fin 105, (0xb557ad75eabc93d57aeb5eaad0 : ℕ).testBit (invG 2 x).val = (0xb557ad75eabc93d57aeb5eaad0 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R2 (clrv R2 0xb557ad75eabc93d57aeb5eaad0 17) 16 := by
    have heq : clrv R2 0xb557ad75eabc93d57aeb5eaad0 17 = 0x9453a5756aac91d53a6358aa50 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_3
  have hrem_3 : rem2 0xb557ad75eabc93d57aeb5eaad0 17 (invG 2 ⟨17, by omega⟩).val = 0xb553ad75eabc93d57aeb5caad0 := by decide +kernel
  have hinv_4 : ∀ x : Fin 105, (0xb553ad75eabc93d57aeb5caad0 : ℕ).testBit (invG 2 x).val = (0xb553ad75eabc93d57aeb5caad0 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R2 (clrv R2 0xb553ad75eabc93d57aeb5caad0 19) 16 := by
    have heq : clrv R2 0xb553ad75eabc93d57aeb5caad0 19 = 0x31438d75aab893d478cb40a8d0 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_4
  have hrem_4 : rem2 0xb553ad75eabc93d57aeb5caad0 19 (invG 2 ⟨19, by omega⟩).val = 0xb552ad75eabc93d57aeb54aad0 := by decide +kernel
  have hinv_5 : ∀ x : Fin 105, (0xb552ad75eabc93d57aeb54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad75eabc93d57aeb54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R2 (clrv R2 0xb552ad75eabc93d57aeb54aad0 46) 16 := by
    have heq : clrv R2 0xb552ad75eabc93d57aeb54aad0 46 = 0xa5508d34e2ac93156ae944aa50 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_5
  have hrem_5 : rem2 0xb552ad75eabc93d57aeb54aad0 46 (invG 2 ⟨46, by omega⟩).val = 0xb552ad75ea9c93957aeb54aad0 := by decide +kernel
  have hinv_6 : ∀ x : Fin 105, (0xb552ad75ea9c93957aeb54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad75ea9c93957aeb54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R2 (clrv R2 0xb552ad75ea9c93957aeb54aad0 30) 16 := by
    have heq : clrv R2 0xb552ad75ea9c93957aeb54aad0 30 = 0x3442ad75ca9c93847a0b44a8c0 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_6
  have hrem_6 : rem2 0xb552ad75ea9c93957aeb54aad0 30 (invG 2 ⟨30, by omega⟩).val = 0xb552ad55ea9c93957aab54aad0 := by decide +kernel
  have hinv_7 : ∀ x : Fin 105, (0xb552ad55ea9c93957aab54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad55ea9c93957aab54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R2 (clrv R2 0xb552ad55ea9c93957aab54aad0 37) 16 := by
    have heq : clrv R2 0xb552ad55ea9c93957aab54aad0 37 = 0x3552ac45ca1893150aa354a2d0 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_7
  have hrem_7 : rem2 0xb552ad55ea9c93957aab54aad0 37 (invG 2 ⟨37, by omega⟩).val = 0xb552ad55aa9c93955aab54aad0 := by decide +kernel
  have hinv_8 : ∀ x : Fin 105, (0xb552ad55aa9c93955aab54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad55aa9c93955aab54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R2 (clrv R2 0xb552ad55aa9c93955aab54aad0 48) 16 := by
    have heq : clrv R2 0xb552ad55aa9c93955aab54aad0 48 = 0xb5522c518a9890151aa314a8d0 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_8
  have hrem_8 : rem2 0xb552ad55aa9c93955aab54aad0 48 (invG 2 ⟨48, by omega⟩).val = 0xb552ad55aa9492955aab54aad0 := by decide +kernel
  have hinv_9 : ∀ x : Fin 105, (0xb552ad55aa9492955aab54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad55aa9492955aab54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R2 (clrv R2 0xb552ad55aa9492955aab54aad0 6) 16 := by
    have heq : clrv R2 0xb552ad55aa9492955aab54aad0 6 = 0x95528d54aa8490951aa344aa10 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_9
  have hrem_9 : rem2 0xb552ad55aa9492955aab54aad0 6 (invG 2 ⟨6, by omega⟩).val = 0x9552ad55aa9492955aab54aa90 := by decide +kernel
  have hinv_10 : ∀ x : Fin 105, (0x9552ad55aa9492955aab54aa90 : ℕ).testBit (invG 2 x).val = (0x9552ad55aa9492955aab54aa90 : ℕ).testBit x.val := by decide +kernel
  have hin_10 : P R2 (clrv R2 0x9552ad55aa9492955aab54aa90 25) 16 := by
    have heq : clrv R2 0x9552ad55aa9492955aab54aa90 25 = 0x91522d45aa94929552a8542280 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_10
  have hrem_10 : rem2 0x9552ad55aa9492955aab54aa90 25 (invG 2 ⟨25, by omega⟩).val = 0x9552a955aa9492955aa954aa90 := by decide +kernel
  have htail : P R2 0x9552a955aa9492955aa954aa90 17 := verify_sound R2_symm R2_irrefl _ _ _ ok_g2_tail
  have hp_10 : P R2 0x9552ad55aa9492955aab54aa90 17 := P_sym_step (by omega) R2_inv2 _ 25 16 (by omega) hinv_10 hin_10 (by rw [hrem_10]; exact htail)
  have hp_9 : P R2 0xb552ad55aa9492955aab54aad0 17 := P_sym_step (by omega) R2_inv2 _ 6 16 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact hp_10)
  have hp_8 : P R2 0xb552ad55aa9c93955aab54aad0 17 := P_sym_step (by omega) R2_inv2 _ 48 16 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R2 0xb552ad55ea9c93957aab54aad0 17 := P_sym_step (by omega) R2_inv2 _ 37 16 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R2 0xb552ad75ea9c93957aeb54aad0 17 := P_sym_step (by omega) R2_inv2 _ 30 16 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R2 0xb552ad75eabc93d57aeb54aad0 17 := P_sym_step (by omega) R2_inv2 _ 46 16 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R2 0xb553ad75eabc93d57aeb5caad0 17 := P_sym_step (by omega) R2_inv2 _ 19 16 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R2 0xb557ad75eabc93d57aeb5eaad0 17 := P_sym_step (by omega) R2_inv2 _ 17 16 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R2 0xb557ad75eabe97d57aeb5eaad0 17 := P_sym_step (by omega) R2_inv2 _ 50 16 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R2 0xbd57ad75eabe97d57aeb5eabd0 17 := P_sym_step (by omega) R2_inv2 _ 8 16 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R2 0xfd57ad75eabe97d57aeb5eabf0 17 := P_sym_step (by omega) R2_inv2 _ 5 16 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Certificates for minimum cyclic gap `g = 3` (`cap = 16`, 16 spine steps). -/

private def cert_g3_0 : Cert :=
  .B 38 (.F 49 47 50 (.F 61 18 22 (.D 102 101 (.S1 102 0 (.F 80 78 90 (.F 27 25 53 (.C
  [(97,31,33,34,96),(68,58,15,16,67),(44,45,99,85,83)] [(20,74),(55,56),(72,86)]) (.S1 16 0 (.M
  [(20,34),(31,33),(44,45),(56,58),(72,86),(83,97)]))) (.S1 15 25 (.D 67 53 (.D 56 55 (.S1 56 0 (.S1 67 0
  (.C [(97,31,33,34,96)] [(20,74),(44,45),(72,86),(83,85)]))))))))) (.D 90 58 (.S1 83 85 (.S1 86 96 (.S1 90
  0 (.M [(15,25),(27,53),(31,74),(33,34),(55,56),(45,99),(67,68)])))))) (.D 22 20 (.S1 22 0 (.S1 25 27 (.D
  80 78 (.S1 80 0 (.S1 102 0 (.M [(16,55),(31,74),(34,44),(53,67),(56,99),(58,72),(83,85),(96,97)]))))))))
  (.B 99 (.D 77 34 (.S1 77 0 (.F 31 70 74 (.B 18 (.S1 40 83 (.M
  [(6,27),(12,22),(25,64),(36,68),(47,49),(53,55),(58,59),(86,96),(90,92)])) (.B 90 (.D 68 25 (.S1 68 0 (.M
  [(12,96),(22,61),(16,55),(27,53),(40,50),(44,83),(49,59),(72,86),(81,102)]))) (.F 28 27 49 (.F 25 64 68
  (.C [(6,16,59,58,72),(44,12,55,81,83),(22,36,50,40,61)] [(47,86),(53,96),(92,102)]) (.D 86 72 (.S1 86 0
  (.M [(12,22),(16,55),(40,61),(44,83),(53,92),(59,80),(81,102)])))) (.S1 16 55 (.S1 64 96 (.D 86 72 (.S1
  80 0 (.S1 86 0 (.M [(12,22),(36,102),(40,61),(44,83),(58,68)]))))))))) (.S1 6 90 (.D 28 18 (.S1 25 0 (.S1
  28 0 (.D 86 47 (.S1 55 81 (.D 83 40 (.D 50 36 (.S1 22 61 (.E))))))))))))) (.B 6 (.D 89 50 (.S1 89 0 (.F
  25 15 64 (.F 28 18 67 (.F 86 47 96 (.B 12 (.S1 31 70 (.S1 53 92 (.M
  [(34,36),(37,58),(40,61),(56,77),(59,80),(81,83)]))) (.F 22 36 61 (.F 37 58 80 (.C [(92,53,55,81,102)]
  [(31,74),(33,59),(34,44),(40,83),(56,70),(77,78)]) (.D 77 34 (.D 33 31 (.S1 33 0 (.D 83 40 (.D 55 53
  (.E))))))) (.D 33 31 (.S1 33 0 (.D 74 53 (.S1 74 0 (.D 92 78 (.D 77 56 (.D 58 44 (.S1 55 81 (.S1 58 0
  (.S1 70 80 (.E))))))))))))) (.S1 22 36 (.S1 31 74 (.M
  [(40,83),(44,58),(55,56),(59,80),(77,78),(81,102)])))) (.S1 40 83 (.D 92 78 (.S1 92 0 (.M
  [(12,74),(22,36),(31,70),(33,34),(37,47),(55,56),(58,59),(86,96)]))))) (.S1 37 80 (.S1 86 0 (.C
  [(22,12,33,59,61)] [(18,28),(31,70),(34,44),(40,83),(53,67),(55,56),(92,102)])))))) (.B 59 (.F 37 36 47
  (.F 22 12 101 (.F 86 72 96 (.F 40 50 83 (.C [(89,68,25,64,90),(15,77,34,55,81)]
  [(18,44),(28,67),(31,97),(53,74),(78,92),(56,70)]) (.M
  [(15,25),(28,67),(31,70),(34,55),(53,74),(56,77),(68,78),(90,92)])) (.S1 31 0 (.S1 44 83 (.S1 50 89 (.M
  [(15,25),(28,67),(55,81),(56,77),(68,78),(90,92)]))))) (.S1 34 77 (.S1 56 70 (.S1 31 97 (.S1 18 72 (.S1
  40 83 (.S1 86 0 (.M [(15,25),(53,92),(67,81),(64,90),(68,89)])))))))) (.S1 25 64 (.S1 89 0 (.M
  [(12,44),(18,28),(31,74),(70,96),(40,72),(53,55),(56,77),(67,81),(78,92),(83,97)])))) (.B 70 (.F 25 15 64
  (.F 89 50 90 (.F 40 61 83 (.C [(81,55,34,77,67),(28,18,20,22,101)]
  [(12,33),(36,37),(45,47),(53,74),(58,97),(78,92),(85,86)]) (.D 86 20 (.S1 86 0 (.M
  [(12,33),(28,101),(67,77),(34,36),(37,58),(45,55),(53,74),(78,92)])))) (.D 61 22 (.S1 37 0 (.S1 61 0 (.D
  97 83 (.S1 97 0 (.M [(12,33),(20,34),(45,55),(53,74),(67,81),(77,78),(85,86)]))))))) (.D 86 20 (.S1 37 0
  (.S1 45 55 (.D 34 33 (.S1 12 22 (.D 101 28 (.S1 34 0 (.D 67 53 (.S1 67 0 (.S1 86 0 (.S1 89 0 (.S1 92 0
  (.S1 101 0 (.M [(18,61),(40,83)]))))))))))))))) (.B 47 (.F 25 27 64 (.F 28 18 67 (.C
  [(80,78,12,55,81),(56,58,44,34,77),(96,53,74,31,97)] [(16,89),(20,22),(36,50),(40,72),(83,85),(92,102)])
  (.S1 40 83 (.D 58 56 (.S1 58 0 (.D 92 78 (.S1 89 0 (.S1 92 0 (.M
  [(12,85),(22,36),(31,74),(34,55)])))))))) (.D 80 18 (.S1 31 97 (.S1 80 0 (.S1 92 102 (.M
  [(12,55),(22,36),(16,67),(20,34),(40,72),(44,58),(56,77)])))))) (.B 18 (.S1 40 83 (.F 49 81 92 (.F 86 85
  96 (.C [(101,22,36,15,58),(56,55,12,78,77)] [(25,68),(27,37),(31,45),(33,34),(53,67),(64,74),(89,90)])
  (.S1 33 0 (.S1 55 56 (.S1 74 0 (.M [(15,25),(22,36),(27,37),(58,101),(68,78),(67,77),(89,90)]))))) (.D 89
  68 (.S1 25 64 (.S1 89 0 (.M [(12,74),(22,101),(31,33),(34,36),(37,58),(45,96),(85,86),(56,77)])))))) (.F
  61 22 40 (.B 58 (.F 25 27 64 (.C [(28,49,92,53,67),(80,78,12,55,81),(33,31,45,77,34)]
  [(16,89),(20,74),(36,50),(83,85),(86,96)]) (.D 86 20 (.S1 49 92 (.D 102 36 (.S1 80 0 (.S1 83 0 (.S1 86 0
  (.S1 102 0 (.M [(12,33),(16,55),(31,45),(34,77)]))))))))) (.F 56 55 77 (.B 64 (.C
  [(97,31,45,44,83),(20,34,33,72,86),(15,16,37,27,81),(49,28,67,53,92)] [(36,102),(68,89),(80,101)]) (.B 27
  (.C [(15,16,67,68,36),(49,50,101,102,92)]
  [(12,33),(20,34),(31,45),(44,83),(72,74),(80,90),(85,86),(96,97)]) (.F 25 15 68 (.B 85 (.S1 20 74 (.S1 33
  72 (.S1 44 45 (.S1 96 97 (.B 90 (.D 37 16 (.S1 37 0 (.S1 67 81 (.S1 49 50 (.E))))) (.M
  [(16,89),(28,49),(36,37),(50,101),(67,81),(78,80),(92,102)])))))) (.B 96 (.S1 20 74 (.S1 31 33 (.S1 44 83
  (.S1 72 0 (.B 90 (.D 37 16 (.S1 37 0 (.S1 67 81 (.S1 49 50 (.E))))) (.M
  [(16,89),(28,49),(36,37),(50,101),(67,81),(78,80),(92,102)])))))) (.F 45 31 44 (.D 97 83 (.S1 97 0 (.C
  [(92,49,28,67,53),(81,80,37,36,102),(34,20,74,12,33)] [(16,78),(50,101),(89,90),(72,86)]))) (.S1 20 86
  (.S1 72 0 (.M [(16,37),(28,101),(49,92),(36,50),(53,67),(78,80),(81,102),(89,90)])))))) (.S1 37 80 (.C
  [(50,49,92,102,101),(20,34,33,12,74)] [(28,90),(31,45),(44,83),(53,85),(72,86),(96,97)]))))) (.S1 44 83
  (.C [(20,74,31,85,86),(25,27,28,90,64)] [(33,72),(36,37),(49,50),(68,89),(80,101),(92,102),(96,97)]))))
  (.F 33 31 34 (.C [(44,45,55,56,58),(74,53,27,25,64),(37,16,15,81,80),(89,68,67,28,90)]
  [(49,92),(77,78),(85,86),(96,97)]) (.S1 56 58 (.S1 86 0 (.M
  [(15,16),(25,27),(28,49),(37,80),(53,67),(64,78),(68,89),(90,92)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_0 : verify R3 cert_g3_0 0x6b166b65592da6b1769a559040 16 = true := by decide +kernel

private def cert_g3_1 : Cert :=
  .B 88 (.F 11 25 50 (.F 60 58 61 (.D 68 47 (.S1 68 0 (.F 8 7 18 (.F 16 30 55 (.C
  [(44,23,96,97,83),(19,20,41,31,33)] [(27,93),(53,63),(71,72),(75,85),(80,101)]) (.S1 27 93 (.S1 63 0 (.S1
  80 101 (.S1 75 85 (.S1 19 33 (.D 72 71 (.E)))))))) (.S1 71 85 (.D 101 75 (.S1 83 93 (.S1 101 0 (.M
  [(23,55),(27,41),(30,31),(53,63)])))))))) (.S1 8 0 (.D 80 41 (.S1 20 30 (.S1 16 55 (.S1 27 53 (.E)))))))
  (.S1 8 47 (.D 80 41 (.S1 80 0 (.M
  [(16,30),(19,20),(31,85),(33,72),(44,58),(53,55),(61,63),(75,96),(83,97)]))))) (.B 20 (.F 8 7 47 (.F 56
  55 58 (.D 72 33 (.S1 72 0 (.C [(15,16,67,68,25),(60,50,49,75,61),(11,90,80,101,102),(23,44,45,31,85)]
  [(27,78),(53,96),(83,97)]))) (.D 102 11 (.S1 25 27 (.D 33 31 (.S1 33 0 (.D 50 49 (.S1 50 0 (.S1 61 75
  (.E))))))))) (.S1 11 25 (.D 56 55 (.S1 56 0 (.S1 60 0 (.S1 72 0 (.M
  [(16,67),(23,44),(27,53),(31,85),(75,96),(83,97)]))))))) (.B 58 (.F 83 85 93 (.F 86 47 96 (.F 30 16 31
  (.C [(33,23,22,8,34),(74,53,63,49,75)] [(11,102),(25,27),(18,50),(41,67),(45,55),(61,71),(78,80)]) (.D 34
  8 (.D 53 27 (.S1 34 0 (.S1 53 0 (.S1 80 0 (.M [(11,102),(22,61),(23,25),(49,75),(50,71)]))))))) (.S1 22 0
  (.D 74 31 (.D 71 50 (.S1 63 102 (.S1 11 25 (.S1 71 0 (.S1 74 0 (.M
  [(16,67),(18,80),(27,78),(41,55)]))))))))) (.D 22 8 (.D 25 11 (.S1 22 0 (.S1 25 0 (.S1 33 47 (.S1 49 63
  (.D 102 18 (.S1 74 0 (.S1 102 0 (.M [(16,30),(41,55),(45,96),(78,80)]))))))))))) (.F 56 30 55 (.B 18 (.C
  [(7,33,23,85,86),(11,25,15,47,90),(34,60,74,53,96),(68,67,41,27,78)]
  [(22,101),(31,63),(45,71),(49,75),(83,93)]) (.B 47 (.S1 19 85 (.S1 22 23 (.F 16 67 78 (.F 25 11 27 (.C
  [(44,34,96,97,83)] [(7,102),(50,60),(31,93),(41,80),(53,63),(74,75),(71,72)]) (.S1 7 80 (.D 63 31 (.S1 63
  0 (.M [(34,44),(60,74),(71,72),(75,96),(83,97)]))))) (.D 25 11 (.S1 25 0 (.M
  [(7,50),(31,63),(34,44),(60,74),(71,72),(75,96),(83,97)])))))) (.F 90 11 80 (.B 85 (.S1 44 45 (.S1 96 97
  (.C [(33,7,8,74,72),(22,61,60,50,101),(93,27,25,68,67)] [(15,41),(16,78),(49,63)]))) (.F 19 33 45 (.B 61
  (.C [(8,34,44,23,74),(15,16,67,68,25)] [(27,78),(31,41),(49,50),(53,96),(72,86),(101,102),(83,97)]) (.B
  74 (.S1 22 101 (.C [(102,7,50,49,63)] [(15,16),(25,27),(34,44),(41,67),(68,78),(71,97),(83,93),(86,96)]))
  (.B 93 (.D 41 15 (.S1 16 78 (.D 68 25 (.S1 41 0 (.S1 68 0 (.S1 71 97 (.C [(102,7,8,22,23)]
  [(34,44),(49,63),(53,96),(60,86),(75,101)]))))))) (.F 72 71 86 (.F 60 34 50 (.F 7 8 102 (.C
  [(22,23,49,75,101),(63,31,41,27,53)] [(15,25),(16,78),(44,83),(96,97),(67,68)]) (.S1 44 83 (.S1 49 75 (.M
  [(15,16),(25,27),(31,41),(53,67),(68,78),(96,97)])))) (.S1 22 23 (.D 102 63 (.S1 75 0 (.S1 83 97 (.S1 31
  41 (.S1 102 0 (.M [(15,16),(25,27),(53,67),(68,78)])))))))) (.D 83 44 (.D 34 8 (.S1 34 0 (.S1 83 0 (.C
  [(102,23,49,75,101),(31,41,27,53,63)] [(15,25),(16,78),(67,68)]))))))))) (.D 86 60 (.D 97 83 (.S1 86 0
  (.S1 97 0 (.C [(8,22,61,75,74),(49,50,101,102,63)] [(15,41),(16,78),(25,68),(27,93),(53,67)]))))))) (.S1
  15 16 (.D 68 67 (.S1 68 0 (.F 27 53 93 (.C
  [(8,22,23,33,34),(19,45,44,83,85),(49,63,31,74,75),(60,61,71,72,86)] [(96,97)]) (.D 75 49 (.D 86 60 (.D
  97 71 (.S1 75 0 (.S1 86 0 (.S1 97 0 (.M [(8,22),(19,45),(33,34),(23,44)])))))))))))))) (.F 15 25 47 (.F
  27 78 93 (.S1 67 68 (.F 83 85 97 (.F 19 18 33 (.C [(90,11,50,7,80),(8,22,61,60,74),(49,63,102,101,75)]
  [(71,72)]) (.S1 11 90 (.S1 22 101 (.D 63 49 (.D 86 60 (.E)))))) (.M
  [(7,8),(11,50),(22,61),(33,72),(49,63),(60,74),(80,90),(101,102)]))) (.D 90 11 (.S1 90 0 (.M
  [(7,8),(18,97),(19,33),(22,101),(49,75),(63,102),(60,74),(71,85)])))) (.S1 22 0 (.S1 63 102 (.S1 67 93
  (.S1 78 80 (.S1 7 50 (.S1 60 74 (.S1 75 85 (.D 19 18 (.S1 19 0 (.D 72 71 (.E)))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_1 : verify R3 cert_g3_1 0x6325694d98b5a6b206cadd8980 16 = true := by decide +kernel

private def cert_g3_2 : Cert :=
  .B 102 (.F 19 33 58 (.F 22 12 61 (.F 25 15 64 (.F 37 47 80 (.S1 86 96 (.C
  [(71,28,67,93,50),(41,31,30,56,55)] [(34,77),(44,83),(52,78),(53,74),(75,89)])) (.C [(71,28,67,93,50)]
  [(30,96),(31,74),(34,77),(44,83),(52,53),(55,56),(75,89)])) (.D 71 28 (.S1 37 80 (.S1 71 0 (.S1 75 89
  (.S1 86 0 (.M [(30,31),(34,44),(52,53),(55,56),(67,93)]))))))) (.S1 34 77 (.D 56 30 (.S1 28 67 (.S1 37 80
  (.D 89 50 (.D 64 25 (.S1 15 41 (.S1 31 52 (.E)))))))))) (.S1 22 61 (.S1 25 64 (.S1 83 93 (.S1 86 96 (.D
  30 28 (.S1 30 0 (.D 71 50 (.S1 71 0 (.D 89 75 (.D 74 53 (.D 55 41 (.S1 52 78 (.S1 55 0 (.S1 67 77
  (.E)))))))))))))))) (.B 23 (.F 11 12 50 (.F 64 63 78 (.F 52 31 53 (.C
  [(75,36,15,47,61),(59,58,19,18,80),(56,30,28,67,88),(40,41,92,93,83)] [(34,48),(71,81),(86,100)]) (.C
  [(100,34,36,75,61)] [(15,81),(47,86),(18,19),(28,71),(40,83),(48,58),(56,88),(59,80)])) (.D 75 36 (.D 59
  58 (.D 56 30 (.S1 56 0 (.S1 59 0 (.S1 75 0 (.M
  [(15,47),(18,19),(28,67),(34,48),(40,41),(83,93),(86,100),(71,81)])))))))) (.D 75 61 (.S1 75 0 (.D 83 81
  (.S1 83 0 (.M [(15,41),(19,58),(28,67),(30,31),(34,100),(47,86),(53,92),(59,80),(56,88)])))))) (.B 88 (.D
  100 61 (.S1 100 0 (.F 25 11 64 (.F 36 50 75 (.D 77 63 (.S1 77 0 (.F 47 33 48 (.C
  [(96,12,55,81,30),(28,18,19,92,71),(40,41,31,93,83)] [(44,58),(52,53),(59,80)]) (.S1 52 53 (.D 96 30 (.S1
  96 0 (.M [(18,28),(40,41),(44,83),(55,81),(71,92)]))))))) (.S1 28 30 (.D 47 33 (.S1 47 0 (.M
  [(12,44),(19,58),(31,63),(41,92),(53,55),(59,80),(81,83)]))))) (.S1 36 75 (.C
  [(47,33,19,58,48),(52,31,30,92,53)] [(18,44),(28,71),(40,41),(83,93),(55,81),(59,80)]))))) (.B 61 (.D 89
  50 (.S1 86 96 (.S1 89 0 (.F 28 30 67 (.C
  [(83,44,12,55,81),(56,58,37,11,77),(19,33,31,41,92),(52,53,74,64,78)] [(15,25),(34,36),(48,80)]) (.S1 52
  78 (.S1 83 0 (.M [(11,12),(15,36),(25,64),(19,33),(34,55),(37,58),(48,74)]))))))) (.B 50 (.D 22 12 (.D 25
  15 (.S1 22 0 (.S1 25 0 (.F 28 30 67 (.F 83 44 81 (.C [(19,33,31,41,92),(78,77,63,37,80)]
  [(34,100),(55,56),(47,86),(53,74),(58,59),(75,96)]) (.D 59 33 (.S1 56 77 (.S1 59 0 (.S1 78 92 (.D 41 31
  (.S1 41 0 (.M [(37,47),(53,63),(74,75),(86,96)])))))))) (.D 55 34 (.D 63 37 (.S1 55 0 (.S1 63 0 (.D 75 74
  (.S1 75 0 (.S1 78 80 (.S1 83 0 (.D 100 86 (.D 47 33 (.E)))))))))))))))) (.F 89 63 75 (.B 81 (.D 28 18
  (.S1 28 0 (.S1 40 41 (.F 25 11 64 (.F 56 58 77 (.D 59 33 (.S1 59 0 (.C
  [(37,36,22,48,47),(44,12,74,100,34)] [(31,93),(52,78),(53,92),(86,96)]))) (.D 36 22 (.S1 36 0 (.M
  [(12,33),(31,52),(47,86),(53,96),(74,100),(92,93)])))) (.S1 56 58 (.D 59 33 (.D 44 34 (.D 36 22 (.S1 36 0
  (.S1 44 0 (.D 48 47 (.S1 48 0 (.S1 59 0 (.S1 86 100 (.M [(31,52),(53,92)]))))))))))))))) (.F 71 28 92 (.B
  34 (.D 22 12 (.S1 22 0 (.D 86 47 (.S1 86 0 (.C [(11,25,15,58,37),(18,19,40,41,80),(64,74,31,52,78)]
  [(30,56),(53,67),(83,93)]))))) (.F 100 74 86 (.B 58 (.S1 18 80 (.D 36 22 (.D 47 33 (.S1 36 0 (.S1 47 0
  (.C [(96,12,11,25,64)] [(30,31),(40,41),(52,78),(53,55),(67,77),(83,93)])))))) (.F 59 33 80 (.F 18 19 44
  (.F 48 22 47 (.F 36 15 37 (.C [(25,11,12,78,64),(52,31,30,96,53)] [(40,41),(55,56),(67,77),(83,93)]) (.M
  [(12,96),(55,56),(30,31),(40,83),(52,53),(64,78),(67,93)])) (.C [(96,30,31,52,53)]
  [(11,25),(40,41),(55,56),(64,78),(67,77),(83,93)])) (.F 22 36 48 (.C [(96,53,52,78,64)]
  [(11,25),(15,41),(31,93),(37,47),(55,56),(67,77)]) (.M
  [(11,25),(31,41),(52,53),(55,56),(64,96),(67,93),(77,78)]))) (.S1 22 36 (.S1 52 53 (.S1 55 56 (.M
  [(11,25),(15,77),(30,40),(44,83),(64,96),(67,93)])))))) (.S1 22 36 (.S1 52 78 (.C
  [(25,11,37,58,15),(33,19,18,80,59)] [(30,40),(41,55),(44,83),(56,77),(67,93)]))))) (.D 52 31 (.S1 40 83
  (.S1 52 0 (.B 34 (.D 22 12 (.S1 22 0 (.D 86 47 (.S1 56 58 (.S1 15 25 (.S1 11 37 (.E))))))) (.F 44 12 58
  (.S1 55 56 (.C [(100,74,48,47,86)] [(11,25),(15,77),(33,59),(37,80),(64,96),(22,36)])) (.E)))))))) (.S1
  11 25 (.S1 22 48 (.S1 52 78 (.C [(86,47,33,34,100),(59,58,15,41,80),(18,19,40,30,28),(67,81,71,92,93)]
  [(44,83),(55,56)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_2 : verify R3 cert_g3_2 0x51334b6c89adb59336d2cc9800 16 = true := by decide +kernel

private def cert_g3_3 : Cert :=
  .B 88 (.F 28 27 30 (.F 25 23 68 (.C [(92,8,47,33,19),(77,63,12,85,75),(20,41,55,16,59)]
  [(31,97),(44,83),(58,72),(53,96),(61,100),(80,81)]) (.S1 12 63 (.S1 16 59 (.S1 53 92 (.S1 8 81 (.S1 19 20
  (.D 80 41 (.S1 31 97 (.E))))))))) (.S1 8 47 (.D 68 58 (.D 72 33 (.S1 19 85 (.S1 68 0 (.S1 72 0 (.S1 80 0
  (.S1 83 97 (.M [(12,55),(23,77),(61,63)])))))))))) (.B 59 (.F 19 81 92 (.F 22 12 23 (.C
  [(78,68,25,15,77),(56,30,31,41,55),(44,34,96,97,83)] [(28,67),(37,47),(53,63),(72,86),(74,75),(90,100)])
  (.D 56 30 (.S1 34 100 (.S1 53 67 (.S1 28 90 (.D 68 47 (.S1 15 41 (.S1 31 97 (.E))))))))) (.S1 28 0 (.S1
  56 77 (.M [(12,22),(23,25),(31,97),(34,44),(37,63),(47,86),(68,100),(72,74),(75,96)])))) (.B 23 (.D 75 61
  (.S1 75 0 (.F 12 63 78 (.F 56 30 58 (.S1 72 86 (.C [(16,15,41,27,100),(20,19,81,8,34)]
  [(28,67),(31,45),(47,68),(53,92),(80,90),(83,97)])) (.D 80 41 (.S1 45 47 (.E)))) (.M
  [(8,34),(15,41),(19,45),(28,30),(47,86),(56,58),(67,81),(83,97),(90,100)])))) (.B 34 (.F 22 12 61 (.D 75
  74 (.S1 75 0 (.F 56 30 58 (.S1 72 86 (.C [(19,45,31,41,92),(63,37,16,67,53)]
  [(15,25),(27,81),(28,90),(47,68),(78,80),(83,97)])) (.S1 25 27 (.S1 45 47 (.E)))))) (.D 86 72 (.S1 86 0
  (.M [(15,16),(19,45),(25,68),(27,28),(30,56),(31,41),(37,58),(53,67),(80,81),(83,97),(90,92)])))) (.B 81
  (.S1 25 68 (.S1 28 90 (.F 56 58 77 (.F 44 12 45 (.C [(97,31,63,53,96)]
  [(16,78),(37,47),(20,22),(33,72),(41,92),(61,75),(74,100),(85,86)]) (.D 37 16 (.S1 37 0 (.S1 53 92 (.D 41
  20 (.E)))))) (.S1 16 100 (.M [(12,96),(20,22),(41,92),(31,33),(47,61),(53,74),(85,86)]))))) (.B 12 (.S1
  83 97 (.C [(8,47,15,41,92),(25,27,28,67,68),(31,30,20,19,45)]
  [(16,37),(56,58),(61,100),(75,77),(72,86),(80,90)])) (.B 47 (.D 22 20 (.S1 22 0 (.S1 25 27 (.C
  [(100,16,30,31,74)] [(19,92),(58,72),(28,67),(41,55),(44,83),(53,63),(56,77),(75,85),(78,80),(96,97)]))))
  (.B 58 (.S1 25 27 (.D 33 31 (.S1 33 0 (.S1 83 85 (.M
  [(8,92),(16,30),(20,22),(41,80),(28,67),(45,55),(53,63),(61,75),(74,100),(77,78),(86,96)]))))) (.B 53
  (.S1 8 22 (.M
  [(15,41),(16,78),(19,20),(25,68),(28,30),(31,33),(37,80),(44,45),(56,77),(61,75),(72,86),(83,97),(90,100)]))
  (.B 31 (.S1 44 83 (.S1 72 86 (.D 96 75 (.S1 96 0 (.M
  [(8,22),(15,16),(19,20),(25,27),(28,67),(37,80),(55,56),(61,100),(68,78),(90,92)]))))) (.F 33 19 72 (.C
  [(97,83,44,30,96),(45,55,16,15,77),(25,27,28,67,68),(37,63,20,41,80),(22,8,74,75,61)]
  [(78,92),(85,86),(90,100)]) (.S1 8 22 (.M
  [(15,16),(25,27),(28,30),(37,63),(41,55),(44,83),(56,77),(61,75),(67,68),(78,80),(90,100),(96,97)]))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_3 : verify R3 cert_g3_3 0x13156b6d18ada0b226dad99100 16 = true := by decide +kernel

private def cert_g3_4 : Cert :=
  .F 72 33 40 (.B 90 (.D 101 75 (.S1 101 0 (.F 7 8 61 (.S1 60 81 (.C
  [(78,12,44,23,77),(15,16,37,27,25),(83,85,53,96,97)] [(31,45),(48,49),(55,56),(67,68)])) (.C
  [(78,12,44,23,77),(15,16,37,27,25),(83,85,53,96,97)] [(31,45),(48,49),(55,56),(67,68)])))) (.B 49 (.D 8 7
  (.S1 8 0 (.S1 60 61 (.D 101 80 (.S1 101 0 (.F 56 55 77 (.B 78 (.D 67 53 (.S1 67 0 (.S1 89 0 (.C
  [(37,11,25,15,36)] [(31,45),(44,83),(96,97)])))) (.C [(11,12,85,64,25),(15,16,67,68,36),(31,45,44,83,97)]
  [(27,37),(53,96)])) (.S1 44 83 (.M [(25,27),(31,85),(36,37),(64,96),(68,89)])))))))) (.B 78 (.D 48 47
  (.S1 48 0 (.D 56 55 (.S1 56 0 (.F 8 7 81 (.F 11 25 37 (.S1 15 36 (.F 60 28 61 (.D 67 53 (.S1 67 0 (.S1
  100 101 (.M [(23,89),(44,83),(31,45),(75,85),(96,97)])))) (.D 89 23 (.S1 89 0 (.M
  [(31,45),(44,83),(53,85),(96,97)]))))) (.D 89 75 (.S1 89 0 (.M
  [(28,67),(60,61),(31,45),(44,83),(53,85),(100,101),(96,97)])))) (.S1 100 101 (.M
  [(11,25),(23,44),(31,45),(36,37),(75,89),(53,85),(96,97)]))))))) (.B 23 (.S1 11 12 (.S1 56 88 (.S1 64 0
  (.F 31 45 97 (.D 83 81 (.S1 83 0 (.B 47 (.D 80 7 (.S1 36 75 (.S1 80 0 (.M
  [(16,67),(27,100),(28,60),(53,92)])))) (.C [(8,7,28,60,92),(15,16,67,68,36)]
  [(27,53),(48,80),(61,75),(100,101)])))) (.C [(92,8,7,28,60),(53,27,48,16,67),(61,75,36,68,100)]
  [(15,81),(80,101)]))))) (.B 27 (.C [(11,12,44,45,77),(31,85,64,96,97),(55,16,15,88,56)]
  [(7,8),(36,75),(47,61),(60,92),(80,101),(67,68)]) (.B 47 (.D 100 16 (.S1 36 75 (.D 89 88 (.S1 89 0 (.S1
  100 0 (.C [(92,53,55,81,60)] [(7,80),(28,67),(11,12),(25,64),(31,85),(44,83),(56,77),(96,97)])))))) (.F
  48 16 80 (.B 75 (.D 64 25 (.S1 64 0 (.D 100 68 (.S1 100 0 (.M
  [(7,8),(11,37),(12,44),(15,81),(28,60),(31,45),(83,97),(53,92),(55,56),(67,88)]))))) (.F 89 68 88 (.F 36
  15 37 (.F 25 11 64 (.C [(56,55,53,67,77),(92,8,7,28,60),(12,44,45,31,85)] [(61,100),(81,83),(96,97)]) (.D
  56 55 (.S1 56 0 (.M [(7,8),(28,101),(60,92),(31,97),(44,45),(53,67),(61,100),(81,83)])))) (.D 56 55 (.S1
  56 0 (.C [(96,12,44,83,97)] [(7,8),(28,101),(60,92),(31,45),(53,67),(61,100),(64,85)])))) (.D 77 11 (.D
  101 28 (.S1 77 0 (.S1 101 0 (.M [(7,8),(12,44),(31,85),(53,92),(55,81),(60,61),(64,96),(83,97)])))))))
  (.S1 8 92 (.S1 28 60 (.S1 61 75 (.S1 36 68 (.M
  [(11,12),(25,64),(31,45),(44,83),(53,85),(56,77),(96,97)])))))))))))) (.S1 44 45 (.D 97 96 (.S1 97 0 (.B
  27 (.S1 60 92 (.M [(11,77),(15,16),(36,68),(49,75),(55,56),(64,85),(67,88),(80,90)])) (.B 90 (.D 37 16
  (.S1 37 0 (.S1 48 49 (.S1 60 81 (.D 101 75 (.D 85 53 (.S1 55 56 (.S1 85 0 (.S1 101 0 (.M
  [(15,25),(67,68),(77,78)])))))))))) (.B 16 (.M
  [(11,25),(28,60),(49,88),(36,68),(53,92),(56,77),(75,101),(64,85),(80,81)]) (.F 48 49 80 (.C
  [(89,68,25,15,88),(11,37,36,75,77),(64,78,92,53,85)] [(28,60),(55,56),(67,81),(100,101)]) (.S1 60 0 (.D
  89 68 (.D 36 15 (.S1 36 0 (.S1 89 0 (.M [(11,25),(53,55),(56,77),(64,85)])))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_4 : verify R3 cert_g3_4 0x33172b691931a3b1329a819980 16 = true := by decide +kernel

private def cert_g3_5 : Cert :=
  .D 56 30 (.S1 56 0 (.F 11 12 90 (.F 64 63 78 (.F 52 31 53 (.B 61 (.D 45 19 (.S1 45 0 (.S1 72 86 (.D 97
  83 (.S1 97 0 (.C [(92,8,81,15,41)] [(16,48),(27,28),(34,36),(67,68),(80,101)])))))) (.F 75 36 101 (.B 81
  (.D 97 18 (.D 28 7 (.S1 28 0 (.S1 97 0 (.M
  [(16,48),(34,100),(40,41),(45,59),(47,68),(72,86),(92,93)]))))) (.B 8 (.S1 19 45 (.C [(97,71,72,93,83)]
  [(15,16),(27,28),(41,67),(48,80),(60,86),(68,100)])) (.B 27 (.S1 34 60 (.C [(86,7,80,18,72)]
  [(15,16),(19,40),(45,47),(67,68),(71,92),(83,97)])) (.B 18 (.S1 7 86 (.M
  [(15,41),(34,48),(40,83),(45,47),(59,60),(67,93),(68,100),(71,92)])) (.F 97 71 83 (.B 16 (.S1 34 60 (.D
  28 7 (.S1 28 0 (.D 80 41 (.D 68 47 (.D 45 19 (.S1 40 72 (.S1 45 0 (.S1 68 0 (.S1 80 0 (.S1 86 0 (.S1 92
  93 (.E))))))))))))) (.C [(15,41,67,68,47),(28,7,80,59,60)] [(19,45),(40,72),(34,48),(86,100),(92,93)]))
  (.S1 19 0 (.M [(7,80),(15,16),(34,48),(41,67),(47,68),(59,60),(86,100)]))))))) (.C
  [(86,7,8,18,72),(48,16,67,41,27),(40,19,92,93,83)] [(45,59),(60,81),(71,97)]))) (.F 83 40 81 (.D 19 18
  (.S1 19 0 (.F 72 71 86 (.B 61 (.S1 8 34 (.S1 28 101 (.D 68 36 (.S1 15 16 (.E))))) (.C
  [(75,36,15,47,101),(28,7,8,34,60)] [(16,48),(59,80),(68,100)])) (.D 68 36 (.S1 15 16 (.S1 68 0 (.S1 75
  101 (.M [(8,34),(48,80)])))))))) (.D 59 16 (.S1 18 28 (.S1 7 86 (.S1 59 0 (.M
  [(34,36),(47,48),(68,100),(75,101)]))))))) (.F 48 34 47 (.C
  [(97,18,8,40,83),(7,28,71,72,86),(19,45,59,60,81)] [(15,41),(36,75),(67,93),(100,101)]) (.S1 7 28 (.S1 59
  0 (.S1 75 0 (.M [(18,19),(40,41),(67,81),(71,72),(83,93)])))))) (.D 68 67 (.S1 68 0 (.D 101 75 (.S1 101 0
  (.F 52 31 53 (.B 61 (.D 45 19 (.S1 45 0 (.S1 72 86 (.D 97 83 (.S1 97 0 (.M
  [(8,34),(15,81),(16,48),(27,41)])))))) (.C [(86,7,8,18,72),(34,48,16,59,60),(15,41,40,19,81)]
  [(27,93),(45,71),(83,97)])) (.K [] [(59,60,61)] []
  [(7,8),(15,16),(18,19),(34,48),(40,83),(72,86),(71,81)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_5 : verify R3 cert_g3_5 0x32344b4999b931a314d80d9980 16 = true := by decide +kernel

private def cert_g3_6 : Cert :=
  .D 52 31 (.S1 52 0 (.B 47 (.S1 7 80 (.C [(11,12,44,34,77),(60,74,72,71,92)]
  [(16,67),(18,19),(22,36),(30,40),(63,64),(75,96),(83,97),(55,56)])) (.F 68 36 67 (.F 15 16 77 (.F 11 12
  90 (.F 56 30 55 (.B 61 (.S1 49 92 (.S1 80 101 (.M [(8,34),(19,33),(44,45),(64,74),(72,86),(83,97)]))) (.F
  22 8 101 (.F 63 49 64 (.F 75 74 96 (.F 80 7 18 (.C [(92,19,33,34,60)] [(40,83),(72,86),(44,45),(71,97)])
  (.S1 34 60 (.S1 40 83 (.E)))) (.S1 71 92 (.M [(7,80),(18,44),(19,33),(40,83)]))) (.C [(80,7,33,19,18)]
  [(34,44),(40,72),(45,71),(60,86),(83,97)])) (.S1 49 63 (.S1 60 86 (.S1 64 96 (.M
  [(19,33),(44,45),(71,72),(83,97)])))))) (.S1 83 97 (.C [(19,18,8,7,33),(49,63,64,74,75)]
  [(22,61),(60,86),(71,72),(80,101)]))) (.D 56 30 (.S1 49 75 (.S1 56 0 (.S1 101 0 (.M
  [(7,8),(18,19),(34,60),(40,61),(45,71),(72,86),(83,97)])))))) (.S1 49 92 (.C [(97,71,61,40,83)]
  [(7,8),(12,44),(22,101),(19,33),(60,74),(64,96),(72,86),(80,90)]))) (.S1 11 12 (.D 101 80 (.S1 101 0 (.C
  [(49,63,61,60,92),(55,45,44,30,56),(64,74,72,86,96),(7,8,18,19,33)] [(40,83),(71,97)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_6 : verify R3 cert_g3_6 0x2314492d99b192b116c04d9980 16 = true := by decide +kernel

private def cert_g3_7 : Cert :=
  .F 7 28 80 (.F 22 12 36 (.F 11 25 77 (.F 56 30 55 (.F 59 16 60 (.C
  [(89,63,31,74,75),(52,53,96,64,78),(67,41,40,72,93),(19,18,97,71,92)] [(34,100),(44,83)]) (.S1 19 40 (.D
  41 31 (.S1 41 0 (.S1 44 83 (.S1 52 53 (.S1 63 64 (.D 93 72 (.S1 71 97 (.E)))))))))) (.D 19 18 (.S1 19 0
  (.S1 52 78 (.S1 59 60 (.S1 67 93 (.D 100 74 (.D 64 63 (.S1 64 0 (.D 72 71 (.S1 72 0 (.S1 75 89
  (.E))))))))))))) (.D 89 16 (.S1 59 60 (.D 100 74 (.S1 89 0 (.S1 100 0 (.C [(55,41,31,52,53)]
  [(18,19),(30,40),(44,83),(71,72),(92,93),(96,97)]))))))) (.D 89 16 (.S1 25 64 (.S1 59 60 (.S1 89 0 (.S1
  100 0 (.C [(92,19,18,72,71)] [(30,31),(40,41),(52,53),(56,77),(67,93),(83,97)]))))))) (.C
  [(19,40,72,93,92),(22,12,44,34,36)]
  [(11,25),(16,55),(31,52),(53,63),(56,77),(64,96),(74,100),(75,89),(83,97)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_7 : verify R3 cert_g3_7 0x1332096d8999b01314d24d1880 16 = true := by decide +kernel

private def cert_g3_8 : Cert :=
  .S1 56 77 (.F 52 31 53 (.F 68 25 36 (.F 11 12 90 (.F 22 8 101 (.C
  [(63,49,75,74,64),(28,7,33,34,60),(44,45,19,40,83),(86,72,71,97,96)] [(41,80),(92,93)]) (.S1 41 0 (.S1 49
  63 (.S1 60 86 (.S1 64 96 (.M [(19,33),(44,45),(71,72),(83,93)])))))) (.D 41 40 (.S1 19 45 (.S1 41 0 (.S1
  49 75 (.S1 101 0 (.M [(7,8),(34,60),(71,97),(72,86),(83,93)]))))))) (.C [(41,40,8,7,80),(19,33,12,44,45)]
  [(28,101),(49,63),(60,74),(71,72),(83,97),(86,96),(92,93)])) (.S1 19 40 (.D 83 44 (.S1 83 0 (.M
  [(7,86),(8,22),(11,12),(36,68),(25,64),(28,49),(34,60),(71,72),(75,101),(80,90)])))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_8 : verify R3 cert_g3_8 0x2334492d919132331692481980 16 = true := by decide +kernel

private def cert_g3_9 : Cert :=
  .D 56 30 (.S1 56 0 (.F 15 25 41 (.F 22 12 101 (.F 11 37 90 (.F 86 7 72 (.C
  [(93,31,52,53,67),(40,19,18,97,83),(28,49,59,45,71)] [(63,64),(68,89),(78,80),(74,75)]) (.S1 19 45 (.D 59
  49 (.S1 59 0 (.S1 75 89 (.S1 83 97 (.M [(31,52),(53,63),(64,78),(67,68)]))))))) (.S1 7 86 (.C
  [(78,52,53,67,68)] [(18,19),(31,45),(40,72),(49,59),(71,97),(74,75),(83,93)]))) (.S1 7 86 (.S1 37 0 (.S1
  49 59 (.S1 64 90 (.D 89 68 (.S1 89 0 (.C [(83,40,19,18,97)] [(31,45),(52,53),(67,93),(71,72)]))))))))
  (.S1 37 63 (.C [(86,7,28,18,72)]
  [(12,78),(22,101),(19,45),(49,59),(52,53),(71,97),(74,75),(83,93),(89,90)]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_9 : verify R3 cert_g3_9 0x2226494d9989322320d24c9880 16 = true := by decide +kernel

private def cert_g3_10 : Cert :=
  .F 48 22 80 (.F 8 40 59 (.F 19 33 45 (.F 44 12 83 (.C [(56,55,41,15,77),(11,25,64,63,37)]
  [(31,97),(52,78),(36,68),(53,96),(72,93),(86,100),(75,89)]) (.D 64 25 (.D 37 36 (.S1 37 0 (.D 53 52 (.S1
  31 41 (.S1 15 77 (.S1 53 0 (.S1 56 0 (.S1 64 0 (.S1 72 86 (.D 100 68 (.E))))))))))))) (.D 41 15 (.S1 41 0
  (.S1 56 0 (.D 93 83 (.S1 86 100 (.S1 93 0 (.S1 97 0 (.M
  [(11,25),(36,37),(52,53),(63,64),(68,78),(75,89)]))))))))) (.D 44 12 (.D 93 31 (.S1 44 0 (.S1 93 0 (.D 97
  96 (.S1 86 100 (.S1 97 0 (.M [(11,25),(15,36),(37,63),(52,53),(55,56),(64,78),(68,89),(75,77)])))))))))
  (.M
  [(11,25),(15,77),(19,33),(31,97),(40,72),(44,45),(83,93),(52,53),(55,56),(63,64),(68,89),(75,96),(86,100)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_10 : verify R3 cert_g3_10 0x132249691189b1333282489900 16 = true := by decide +kernel

private def cert_g3_11 : Cert :=
  .D 37 36 (.S1 37 0 (.S1 48 49 (.F 7 8 86 (.D 60 59 (.S1 60 0 (.F 52 31 53 (.F 30 40 56 (.F 19 18 45 (.C
  [(97,71,72,93,83)] [(15,25),(41,67),(64,90),(68,89),(75,77),(100,101)]) (.S1 83 93 (.M
  [(15,25),(41,67),(64,90),(68,89),(75,101)]))) (.S1 15 25 (.S1 18 97 (.S1 45 71 (.S1 64 90 (.D 93 67 (.S1
  93 0 (.M [(68,89),(75,101)])))))))) (.D 83 40 (.D 19 18 (.S1 19 0 (.S1 56 77 (.S1 15 25 (.S1 64 90 (.S1
  71 72 (.S1 83 0 (.M [(68,89),(75,101)])))))))))))) (.S1 19 45 (.S1 71 97 (.D 101 75 (.S1 83 93 (.S1 101 0
  (.M [(15,25),(30,31),(41,67),(52,53),(56,77),(64,90),(68,89)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_11 : verify R3 cert_g3_11 0x322648299919332330c20c8180 16 = true := by decide +kernel

private def cert_g3_12 : Cert :=
  .S1 71 72 (.C [(44,18,8,40,83),(37,11,25,15,36),(22,48,49,75,101),(53,55,56,77,67)]
  [(7,86),(59,60),(64,78),(68,89),(90,100)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_12 : verify R3 cert_g3_12 0x300648699919a31130024c8980 16 = true := by decide +kernel

private def cert_g3_13 : Cert :=
  .S1 11 25 (.S1 48 49 (.D 89 63 (.S1 64 78 (.S1 52 53 (.S1 89 0 (.D 101 100 (.S1 101 0 (.C
  [(56,30,40,41,55),(60,59,8,7,86),(33,19,45,71,72)] [(18,44),(67,93),(83,97)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_13 : verify R3 cert_g3_13 0x322248418999b33302420c0980 16 = true := by decide +kernel

private def cert_g3_14 : Cert :=
  .D 33 19 (.S1 33 0 (.S1 48 49 (.S1 60 86 (.C [(15,25,68,67,41),(11,37,63,64,90)]
  [(30,56),(44,45),(52,78),(53,55),(71,97),(75,89),(83,93),(100,101)]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_14 : verify R3 cert_g3_14 0x322648489991b3322242088800 16 = true := by decide +kernel

private def cert_g3_15 : Cert :=
  .D 33 7 (.S1 18 97 (.D 56 30 (.S1 33 0 (.S1 56 0 (.S1 60 86 (.M
  [(11,37),(15,25),(22,48),(40,41),(83,93),(49,63),(75,101),(52,53),(64,78),(67,68),(89,90)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_15 : verify R3 cert_g3_15 0x22264848199133032242448880 16 = true := by decide +kernel

private def cert_g3_tail : Cert :=
  .D 37 11 (.S1 37 0 (.S1 71 97 (.C [(7,33,59,60,86),(15,25,68,67,41)]
  [(18,44),(19,40),(22,101),(48,49),(30,56),(83,93),(75,89),(52,78),(53,55),(64,90)])))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_tail : verify R3 cert_g3_tail 0x222648489919b31322424c8880 17 = true := by decide +kernel

private lemma P_g3 : P R3 0x7b376b6dd9bdb7b376dadd9bc0 17 := by
  have hinv_0 : ∀ x : Fin 105, (0x7b376b6dd9bdb7b376dadd9bc0 : ℕ).testBit (invG 3 x).val = (0x7b376b6dd9bdb7b376dadd9bc0 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R3 (clrv R3 0x7b376b6dd9bdb7b376dadd9bc0 9) 16 := by
    have heq : clrv R3 0x7b376b6dd9bdb7b376dadd9bc0 9 = 0x6b166b65592da6b1769a559040 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_0
  have hrem_0 : rem2 0x7b376b6dd9bdb7b376dadd9bc0 9 (invG 3 ⟨9, by omega⟩).val = 0x73376b6dd9bdb7b376dadd99c0 := by decide +kernel
  have hinv_1 : ∀ x : Fin 105, (0x73376b6dd9bdb7b376dadd99c0 : ℕ).testBit (invG 3 x).val = (0x73376b6dd9bdb7b376dadd99c0 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R3 (clrv R3 0x73376b6dd9bdb7b376dadd99c0 38) 16 := by
    have heq : clrv R3 0x73376b6dd9bdb7b376dadd99c0 38 = 0x6325694d98b5a6b206cadd8980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_1
  have hrem_1 : rem2 0x73376b6dd9bdb7b376dadd99c0 38 (invG 3 ⟨38, by omega⟩).val = 0x73376b6d99bdb7b336dadd99c0 := by decide +kernel
  have hinv_2 : ∀ x : Fin 105, (0x73376b6d99bdb7b336dadd99c0 : ℕ).testBit (invG 3 x).val = (0x73376b6d99bdb7b336dadd99c0 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R3 (clrv R3 0x73376b6d99bdb7b336dadd99c0 6) 16 := by
    have heq : clrv R3 0x73376b6d99bdb7b336dadd99c0 6 = 0x51334b6c89adb59336d2cc9800 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_2
  have hrem_2 : rem2 0x73376b6d99bdb7b336dadd99c0 6 (invG 3 ⟨6, by omega⟩).val = 0x33376b6d99bdb7b336dadd9980 := by decide +kernel
  have hinv_3 : ∀ x : Fin 105, (0x33376b6d99bdb7b336dadd9980 : ℕ).testBit (invG 3 x).val = (0x33376b6d99bdb7b336dadd9980 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R3 (clrv R3 0x33376b6d99bdb7b336dadd9980 50) 16 := by
    have heq : clrv R3 0x33376b6d99bdb7b336dadd9980 50 = 0x13156b6d18ada0b226dad99100 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_3
  have hrem_3 : rem2 0x33376b6d99bdb7b336dadd9980 50 (invG 3 ⟨50, by omega⟩).val = 0x33376b6d99b9b3b336dadd9980 := by decide +kernel
  have hinv_4 : ∀ x : Fin 105, (0x33376b6d99b9b3b336dadd9980 : ℕ).testBit (invG 3 x).val = (0x33376b6d99b9b3b336dadd9980 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R3 (clrv R3 0x33376b6d99b9b3b336dadd9980 20) 16 := by
    have heq : clrv R3 0x33376b6d99b9b3b336dadd9980 20 = 0x33172b691931a3b1329a819980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_4
  have hrem_4 : rem2 0x33376b6d99b9b3b336dadd9980 20 (invG 3 ⟨20, by omega⟩).val = 0x33366b6d99b9b3b336dacd9980 := by decide +kernel
  have hinv_5 : ∀ x : Fin 105, (0x33366b6d99b9b3b336dacd9980 : ℕ).testBit (invG 3 x).val = (0x33366b6d99b9b3b336dacd9980 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R3 (clrv R3 0x33366b6d99b9b3b336dacd9980 23) 16 := by
    have heq : clrv R3 0x33366b6d99b9b3b336dacd9980 23 = 0x32344b4999b931a314d80d9980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_5
  have hrem_5 : rem2 0x33366b6d99b9b3b336dacd9980 23 (invG 3 ⟨23, by omega⟩).val = 0x33364b6d99b9b3b336da4d9980 := by decide +kernel
  have hinv_6 : ∀ x : Fin 105, (0x33364b6d99b9b3b336da4d9980 : ℕ).testBit (invG 3 x).val = (0x33364b6d99b9b3b336da4d9980 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R3 (clrv R3 0x33364b6d99b9b3b336da4d9980 27) 16 := by
    have heq : clrv R3 0x33364b6d99b9b3b336da4d9980 27 = 0x2314492d99b192b116c04d9980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_6
  have hrem_6 : rem2 0x33364b6d99b9b3b336da4d9980 27 (invG 3 ⟨27, by omega⟩).val = 0x3336496d99b9b3b336d24d9980 := by decide +kernel
  have hinv_7 : ∀ x : Fin 105, (0x3336496d99b9b3b336d24d9980 : ℕ).testBit (invG 3 x).val = (0x3336496d99b9b3b336d24d9980 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R3 (clrv R3 0x3336496d99b9b3b336d24d9980 47) 16 := by
    have heq : clrv R3 0x3336496d99b9b3b336d24d9980 47 = 0x1332096d8999b01314d24d1880 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_7
  have hrem_7 : rem2 0x3336496d99b9b3b336d24d9980 47 (invG 3 ⟨47, by omega⟩).val = 0x3336496d9999b33336d24d9980 := by decide +kernel
  have hinv_8 : ∀ x : Fin 105, (0x3336496d9999b33336d24d9980 : ℕ).testBit (invG 3 x).val = (0x3336496d9999b33336d24d9980 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R3 (clrv R3 0x3336496d9999b33336d24d9980 16) 16 := by
    have heq : clrv R3 0x3336496d9999b33336d24d9980 16 = 0x2334492d919132331692481980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_8
  have hrem_8 : rem2 0x3336496d9999b33336d24d9980 16 (invG 3 ⟨16, by omega⟩).val = 0x3326496d9999b33336d24c9980 := by decide +kernel
  have hinv_9 : ∀ x : Fin 105, (0x3326496d9999b33336d24c9980 : ℕ).testBit (invG 3 x).val = (0x3326496d9999b33336d24c9980 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R3 (clrv R3 0x3326496d9999b33336d24c9980 34) 16 := by
    have heq : clrv R3 0x3326496d9999b33336d24c9980 34 = 0x2226494d9989322320d24c9880 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_9
  have hrem_9 : rem2 0x3326496d9999b33336d24c9980 34 (invG 3 ⟨34, by omega⟩).val = 0x332649699999b33332d24c9980 := by decide +kernel
  have hinv_10 : ∀ x : Fin 105, (0x332649699999b33332d24c9980 : ℕ).testBit (invG 3 x).val = (0x332649699999b33332d24c9980 : ℕ).testBit x.val := by decide +kernel
  have hin_10 : P R3 (clrv R3 0x332649699999b33332d24c9980 28) 16 := by
    have heq : clrv R3 0x332649699999b33332d24c9980 28 = 0x132249691189b1333282489900 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_10
  have hrem_10 : rem2 0x332649699999b33332d24c9980 28 (invG 3 ⟨28, by omega⟩).val = 0x332648699999b33332c24c9980 := by decide +kernel
  have hinv_11 : ∀ x : Fin 105, (0x332648699999b33332c24c9980 : ℕ).testBit (invG 3 x).val = (0x332648699999b33332c24c9980 : ℕ).testBit x.val := by decide +kernel
  have hin_11 : P R3 (clrv R3 0x332648699999b33332c24c9980 12) 16 := by
    have heq : clrv R3 0x332648699999b33332c24c9980 12 = 0x322648299919332330c20c8180 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_11
  have hrem_11 : rem2 0x332648699999b33332c24c9980 12 (invG 3 ⟨12, by omega⟩).val = 0x322648699999b33332c24c8980 := by decide +kernel
  have hinv_12 : ∀ x : Fin 105, (0x322648699999b33332c24c8980 : ℕ).testBit (invG 3 x).val = (0x322648699999b33332c24c8980 : ℕ).testBit x.val := by decide +kernel
  have hin_12 : P R3 (clrv R3 0x322648699999b33332c24c8980 31) 16 := by
    have heq : clrv R3 0x322648699999b33332c24c8980 31 = 0x300648699919a31130024c8980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_12
  have hrem_12 : rem2 0x322648699999b33332c24c8980 31 (invG 3 ⟨31, by omega⟩).val = 0x322648499999b33332424c8980 := by decide +kernel
  have hinv_13 : ∀ x : Fin 105, (0x322648499999b33332424c8980 : ℕ).testBit (invG 3 x).val = (0x322648499999b33332424c8980 : ℕ).testBit x.val := by decide +kernel
  have hin_13 : P R3 (clrv R3 0x322648499999b33332424c8980 36) 16 := by
    have heq : clrv R3 0x322648499999b33332424c8980 36 = 0x322248418999b33302420c0980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_13
  have hrem_13 : rem2 0x322648499999b33332424c8980 36 (invG 3 ⟨36, by omega⟩).val = 0x322648489999b33322424c8980 := by decide +kernel
  have hinv_14 : ∀ x : Fin 105, (0x322648489999b33322424c8980 : ℕ).testBit (invG 3 x).val = (0x322648489999b33322424c8980 : ℕ).testBit x.val := by decide +kernel
  have hin_14 : P R3 (clrv R3 0x322648489999b33322424c8980 8) 16 := by
    have heq : clrv R3 0x322648489999b33322424c8980 8 = 0x322648489991b3322242088800 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_14
  have hrem_14 : rem2 0x322648489999b33322424c8980 8 (invG 3 ⟨8, by omega⟩).val = 0x222648489999b33322424c8880 := by decide +kernel
  have hinv_15 : ∀ x : Fin 105, (0x222648489999b33322424c8880 : ℕ).testBit (invG 3 x).val = (0x222648489999b33322424c8880 : ℕ).testBit x.val := by decide +kernel
  have hin_15 : P R3 (clrv R3 0x222648489999b33322424c8880 45) 16 := by
    have heq : clrv R3 0x222648489999b33322424c8880 45 = 0x22264848199133032242448880 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_15
  have hrem_15 : rem2 0x222648489999b33322424c8880 45 (invG 3 ⟨45, by omega⟩).val = 0x222648489919b31322424c8880 := by decide +kernel
  have htail : P R3 0x222648489919b31322424c8880 17 := verify_sound R3_symm R3_irrefl _ _ _ ok_g3_tail
  have hp_15 : P R3 0x222648489999b33322424c8880 17 := P_sym_step (by omega) R3_inv3 _ 45 16 (by omega) hinv_15 hin_15 (by rw [hrem_15]; exact htail)
  have hp_14 : P R3 0x322648489999b33322424c8980 17 := P_sym_step (by omega) R3_inv3 _ 8 16 (by omega) hinv_14 hin_14 (by rw [hrem_14]; exact hp_15)
  have hp_13 : P R3 0x322648499999b33332424c8980 17 := P_sym_step (by omega) R3_inv3 _ 36 16 (by omega) hinv_13 hin_13 (by rw [hrem_13]; exact hp_14)
  have hp_12 : P R3 0x322648699999b33332c24c8980 17 := P_sym_step (by omega) R3_inv3 _ 31 16 (by omega) hinv_12 hin_12 (by rw [hrem_12]; exact hp_13)
  have hp_11 : P R3 0x332648699999b33332c24c9980 17 := P_sym_step (by omega) R3_inv3 _ 12 16 (by omega) hinv_11 hin_11 (by rw [hrem_11]; exact hp_12)
  have hp_10 : P R3 0x332649699999b33332d24c9980 17 := P_sym_step (by omega) R3_inv3 _ 28 16 (by omega) hinv_10 hin_10 (by rw [hrem_10]; exact hp_11)
  have hp_9 : P R3 0x3326496d9999b33336d24c9980 17 := P_sym_step (by omega) R3_inv3 _ 34 16 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact hp_10)
  have hp_8 : P R3 0x3336496d9999b33336d24d9980 17 := P_sym_step (by omega) R3_inv3 _ 16 16 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R3 0x3336496d99b9b3b336d24d9980 17 := P_sym_step (by omega) R3_inv3 _ 47 16 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R3 0x33364b6d99b9b3b336da4d9980 17 := P_sym_step (by omega) R3_inv3 _ 27 16 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R3 0x33366b6d99b9b3b336dacd9980 17 := P_sym_step (by omega) R3_inv3 _ 23 16 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R3 0x33376b6d99b9b3b336dadd9980 17 := P_sym_step (by omega) R3_inv3 _ 20 16 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R3 0x33376b6d99bdb7b336dadd9980 17 := P_sym_step (by omega) R3_inv3 _ 50 16 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R3 0x73376b6d99bdb7b336dadd99c0 17 := P_sym_step (by omega) R3_inv3 _ 6 16 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R3 0x73376b6dd9bdb7b376dadd99c0 17 := P_sym_step (by omega) R3_inv3 _ 38 16 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R3 0x7b376b6dd9bdb7b376dadd9bc0 17 := P_sym_step (by omega) R3_inv3 _ 9 16 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Certificates for minimum cyclic gap `g = 4` (`cap = 16`, 10 spine steps). -/

private def cert_g4_0 : Cert :=
  .B 59 (.K [] [(13,64,67),(28,29,31),(86,87,89),(94,96,97)] [(15,17,68,42,81),(65,22,24,34,44)]
  [(37,40),(46,72),(50,101),(53,74),(76,90),(78,92)]) (.B 24 (.B 42 (.S1 53 92 (.M
  [(13,15),(17,20),(29,31),(33,65),(37,69),(46,49),(57,89),(61,64),(72,98),(80,94),(87,101)])) (.K []
  [(13,15,16),(28,29,31)] [(57,89,68,17,96),(20,46,44,76,74),(49,81,80,94,92),(65,33,87,61,64)]
  [(37,40),(53,85),(69,72),(98,101)])) (.B 17 (.B 76 (.D 65 64 (.S1 65 67 (.S1 57 89 (.S1 69 72 (.S1 98 0
  (.M [(13,34),(28,29),(40,42),(45,46),(53,85),(61,87),(80,81),(92,94)])))))) (.F 22 61 65 (.K []
  [(13,64,67),(42,44,45),(78,80,81),(85,86,87)] []
  [(28,29),(33,34),(37,69),(40,50),(46,72),(53,74),(57,89),(92,94),(97,98)]) (.D 98 72 (.D 69 37 (.S1 69 0
  (.S1 98 0 (.K [] [(78,80,81)] [] [(13,92),(34,85),(28,94),(42,74),(45,46),(50,53),(57,89)]))))))) (.B 67
  (.D 56 42 (.S1 56 0 (.F 15 29 94 (.F 49 50 92 (.K [] [(31,33,34),(37,38,40),(85,86,87),(96,97,98)]
  [(89,27,78,76,90)] [(20,22),(44,45),(72,74),(80,101)]) (.S1 27 37 (.S1 80 0 (.K []
  [(31,33,34),(85,86,87),(96,97,98)] [] [(20,22),(44,45),(72,74)])))) (.D 45 44 (.S1 45 0 (.S1 49 0 (.D 78
  76 (.D 74 20 (.S1 22 101 (.S1 74 0 (.S1 78 0 (.D 86 87 (.S1 33 34 (.S1 37 38 (.S1 85 86
  (.E)))))))))))))))) (.B 89 (.F 49 28 81 (.K [] [(31,33,34),(42,44,45),(94,96,97)] [(85,53,56,13,64)]
  [(15,29),(20,74),(22,65),(37,76),(40,61),(69,72),(78,80),(98,101)]) (.K [] [(96,97,98)] []
  [(13,34),(20,22),(33,65),(37,40),(44,45),(53,56),(61,64),(69,72),(74,76)])) (.B 42 (.F 57 31 78 (.C
  [(92,13,15,69,90),(38,37,76,50,64),(34,20,22,65,33)]
  [(27,53),(29,61),(46,49),(87,101),(72,86),(80,94),(97,98)]) (.D 94 15 (.S1 13 86 (.S1 20 22 (.D 38 37
  (.S1 38 0 (.S1 49 50 (.S1 53 0 (.S1 61 87 (.S1 65 0 (.D 90 69 (.E)))))))))))) (.B 64 (.K []
  [(27,28,29),(31,33,34),(44,45,46)] [(98,72,40,94,97)]
  [(15,16),(20,22),(37,76),(49,81),(53,92),(56,57),(86,87),(80,101),(68,69)]) (.B 76 (.D 16 13 (.D 16 15
  (.S1 16 0 (.S1 65 68 (.K [] [(27,28,29),(31,34,85)] []
  [(20,46),(38,40),(45,96),(49,81),(53,92),(56,57),(61,87),(69,72),(80,94),(98,101)]))))) (.B 29 (.K []
  [(37,38,40),(44,45,46),(85,86,87),(94,96,97)] []
  [(13,16),(20,74),(22,65),(33,34),(49,81),(53,56),(57,78),(69,90),(98,101)]) (.B 13 (.K []
  [(37,38,40),(78,80,81)] []
  [(20,22),(28,90),(31,85),(33,65),(44,46),(49,50),(53,74),(57,96),(61,87),(68,94),(69,101),(72,98)]) (.B
  46 (.K [] [(31,33,34),(37,38,40)] []
  [(15,16),(22,61),(27,28),(50,53),(57,96),(65,68),(69,90),(80,81),(86,87),(92,94),(98,101)]) (.F 56 53 57
  (.B 94 (.K [] [(27,78,81),(31,33,34),(85,86,87)] []
  [(16,37),(20,74),(22,61),(44,45),(49,50),(69,72),(98,101)]) (.B 87 (.K [] [(27,78,81),(37,38,40)] []
  [(15,16),(20,34),(22,65),(28,31),(49,50),(68,69),(72,74),(45,96)]) (.F 61 22 40 (.F 50 49 101 (.K []
  [(27,78,81),(31,33,34),(96,97,98)] []
  [(15,16),(20,74),(28,38),(37,80),(69,72),(44,45),(65,68),(90,92),(85,86)]) (.S1 15 16 (.D 38 37 (.S1 27
  78 (.S1 38 0 (.D 68 65 (.S1 68 0 (.S1 90 0 (.K [] [(31,33,34)] []
  [(20,74),(44,45),(72,86),(96,97)]))))))))) (.D 33 31 (.S1 33 34 (.S1 74 0 (.S1 85 86 (.D 97 96 (.D 45 44
  (.S1 45 0 (.S1 97 98 (.K [] [(27,78,81)] [] [(15,16),(28,49),(68,69),(80,90)])))))))))))) (.D 45 44 (.S1
  45 0 (.K [] [(37,38,40)] []
  [(15,16),(20,22),(28,49),(33,34),(61,87),(65,68),(69,90),(72,86),(80,81),(94,97),(98,101)]))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_0 : verify R4 cert_g4_0 0x2756e3553b2b267566b953a000 16 = true := by decide +kernel

private def cert_g4_1 : Cert :=
  .B 50 (.K [] [(17,19,20),(35,37,38),(41,42,44),(78,80,81)] [(98,59,8,74,72)]
  [(22,61),(28,94),(31,63),(33,65),(46,85),(57,96),(68,69),(87,90)]) (.B 59 (.K []
  [(17,68,71),(28,29,31),(40,41,42),(87,89,90),(93,94,96)] []
  [(19,81),(22,65),(24,78),(35,101),(37,76),(44,46),(48,74),(72,82),(53,63)]) (.B 71 (.K []
  [(35,37,38),(40,41,42),(46,48,49),(87,89,90),(93,94,96)] [(8,22,101,80,29)]
  [(19,98),(33,76),(24,78),(31,82),(44,65),(53,63)]) (.B 42 (.S1 53 0 (.D 94 80 (.S1 94 0 (.F 65 22 33 (.K
  [] [(17,19,20),(35,37,38),(46,48,49),(87,89,90)] [(82,31,57,60,61)] [(8,29),(24,78),(69,72),(98,101)])
  (.S1 29 0 (.S1 82 0 (.S1 98 0 (.M [(17,38),(37,69),(46,49),(57,60),(89,90)])))))))) (.B 31 (.S1 53 96 (.K
  [] [(19,20,22),(35,37,38),(46,48,49),(78,80,81),(87,89,90)] []
  [(8,40),(44,76),(65,68),(60,61),(69,101),(72,98)])) (.B 38 (.K [] [(19,20,22),(60,61,63),(93,94,96)] []
  [(8,29),(33,65),(44,98),(46,49),(53,74),(57,78),(68,69),(72,82),(76,90),(80,101),(85,87)]) (.B 80 (.F 24
  22 63 (.K [] [(17,19,20)] []
  [(8,40),(28,49),(33,76),(35,89),(44,98),(46,85),(53,74),(57,60),(61,87),(65,68),(69,72),(93,96)]) (.S1 28
  0 (.S1 40 72 (.D 74 35 (.S1 33 87 (.D 85 46 (.S1 44 98 (.E)))))))) (.B 61 (.K [] [(17,19,20),(46,48,49)]
  [] [(8,81),(24,78),(28,90),(33,65),(37,76),(69,101),(41,44),(53,85),(57,89),(68,94),(72,74),(96,98)]) (.B
  20 (.K [] [(87,89,90)] []
  [(8,29),(24,78),(28,49),(33,76),(35,101),(37,40),(44,65),(48,69),(53,85),(57,96),(60,81),(68,94),(72,98)])
  (.F 41 40 44 (.B 90 (.K [] [(46,48,49)] []
  [(8,22),(19,29),(33,35),(37,63),(53,74),(57,60),(65,68),(72,82),(78,81),(94,96),(98,101)]) (.B 68 (.K []
  [(46,48,49)] []
  [(8,81),(22,76),(19,33),(24,63),(28,60),(35,37),(53,74),(57,96),(72,93),(85,87),(98,101)]) (.B 72 (.M
  [(8,81),(22,65),(17,19),(24,78),(63,89),(28,49),(35,101),(37,76),(48,87),(53,85),(57,60),(94,96)]) (.S2
  93 94 96 (.K [] [(46,48,49)] [(69,37,76,22,101),(17,19,29,28,60),(24,63,89,35,78),(53,74,8,87,85)]
  [(33,65),(81,82)]))))) (.S1 33 35 (.M
  [(17,49),(22,24),(28,29),(48,74),(69,101),(53,63),(57,60),(68,78),(81,82),(89,90),(93,96)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_1 : verify R4 cert_g4_1 0x2566a755b2ba27576ab15a0100 16 = true := by decide +kernel

private def cert_g4_2 : Cert :=
  .B 59 (.K [] [(34,35,37),(41,42,44),(65,67,68),(72,74,75)] []
  [(12,63),(15,81),(17,19),(22,23),(28,31),(46,78),(86,87),(90,92),(94,97)]) (.B 35 (.D 57 31 (.S1 57 0 (.B
  19 (.S1 8 87 (.S1 23 44 (.S1 46 72 (.D 75 65 (.S1 75 0 (.M
  [(12,63),(15,94),(27,28),(41,42),(68,69),(80,90)])))))) (.K [] [(15,16,17),(20,22,23),(41,42,44)] []
  [(8,87),(12,63),(27,28),(46,72),(65,68),(69,90),(75,85),(80,81),(92,94)])))) (.B 42 (.K []
  [(17,19,20),(31,33,34)] [(98,72,75,65,97),(23,22,12,38,37),(15,69,90,80,94)]
  [(8,92),(27,78),(46,67),(61,87)]) (.B 31 (.D 56 46 (.S1 56 0 (.K [] [(19,20,22),(27,78,81),(65,67,68)] []
  [(8,87),(12,15),(16,37),(23,44),(38,92),(61,75),(69,90),(72,86),(80,94)]))) (.B 20 (.D 45 44 (.S1 45 0
  (.S1 56 57 (.K [] [(27,78,81),(65,67,68)] []
  [(8,92),(12,15),(16,37),(28,38),(33,72),(61,75),(69,90),(80,94),(97,98),(85,87)])))) (.B 78 (.D 56 17
  (.S1 56 0 (.K [] [(85,86,87)] []
  [(8,22),(15,41),(19,98),(33,34),(23,37),(28,38),(44,45),(61,63),(65,67),(69,90),(72,74),(94,97)]))) (.F
  57 56 67 (.B 44 (.D 97 94 (.S1 97 0 (.K [] [(15,16,17),(72,74,75)] []
  [(8,22),(19,33),(27,28),(37,38),(61,63),(68,69),(80,81),(85,86),(90,92)]))) (.F 45 19 46 (.F 98 72 97 (.K
  [] [(15,16,17),(38,41,92),(85,86,87)] [(27,28,90,69,37),(34,8,22,12,33)]
  [(23,74),(61,63),(65,75),(68,94),(80,81)]) (.D 68 17 (.S1 68 0 (.K [] [(38,41,92)] []
  [(8,34),(12,22),(15,81),(16,37),(23,85),(27,28),(61,63),(80,90)])))) (.M
  [(8,34),(12,15),(23,37),(27,28),(38,41),(61,63),(65,68),(69,90),(74,75),(80,94),(86,87)]))) (.S1 27 37
  (.K [] [(72,74,75),(85,86,87)] []
  [(8,22),(12,15),(19,45),(33,34),(23,44),(38,92),(61,63),(80,90),(94,97)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_2 : verify R4 cert_g4_2 0x654e34d3aab00766e98db9100 16 = true := by decide +kernel

private def cert_g4_3 : Cert :=
  .B 78 (.K [] [(19,20,22),(37,38,40),(69,71,72),(86,87,89)] []
  [(8,11),(15,94),(23,44),(42,56),(48,49),(53,67),(60,61),(98,101)]) (.B 89 (.K []
  [(19,20,22),(64,65,67),(69,71,72)] []
  [(8,11),(12,15),(24,56),(37,76),(40,94),(42,44),(48,49),(60,61),(80,81),(98,101)]) (.B 22 (.F 11 37 90
  (.K [] [(67,68,69)] []
  [(15,16),(27,53),(35,56),(38,64),(40,42),(44,46),(49,75),(60,81),(71,92),(72,98),(80,94),(86,87)]) (.M
  [(15,81),(42,44),(46,67),(49,75),(53,56),(60,86),(68,94),(71,72)])) (.B 81 (.C [(90,11,12,44,76)]
  [(16,37),(20,23),(24,56),(35,61),(40,94),(72,98),(46,48),(53,92),(64,65),(68,69),(75,101),(86,87)]) (.B
  37 (.K [] [(46,48,49),(64,65,67)] []
  [(8,87),(12,15),(19,92),(20,86),(24,90),(42,44),(53,56),(60,61),(68,71),(72,75),(98,101)]) (.B 67 (.S1 27
  48 (.D 56 42 (.S1 56 0 (.C [(98,19,20,23,44)]
  [(8,11),(12,15),(38,40),(49,75),(60,61),(71,72),(76,86),(80,90),(87,101),(92,94)])))) (.B 92 (.M
  [(11,12),(15,16),(20,23),(24,27),(35,56),(40,42),(44,98),(46,72),(48,69),(61,64),(65,68),(75,76),(86,87),(80,101)])
  (.F 53 27 56 (.B 86 (.K [] [(46,48,49),(68,69,71)] []
  [(8,11),(12,15),(16,42),(19,98),(23,44),(38,40),(61,64),(75,101),(80,90)]) (.F 60 46 61 (.K []
  [(68,69,71)] [(94,15,12,38,40),(8,11,65,44,87),(35,49,48,80,101)]
  [(16,42),(19,20),(23,24),(75,76),(64,90),(72,98)]) (.S1 8 11 (.S1 23 24 (.D 38 12 (.S1 38 0 (.S1 65 68
  (.D 42 16 (.S1 19 98 (.S1 42 0 (.S1 76 90 (.E)))))))))))) (.K [] [(68,69,71)]
  [(16,15,94,40,19),(8,11,12,44,87)]
  [(20,23),(38,64),(49,75),(60,61),(65,86),(72,98),(76,90),(80,101)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_3 : verify R4 cert_g4_3 0x2456c359bb3123556809d99900 16 = true := by decide +kernel

private def cert_g4_4 : Cert :=
  .B 38 (.D 45 42 (.D 45 44 (.S1 45 0 (.S1 49 75 (.K [] [(65,67,68)] [(11,8,29,80,90)]
  [(15,16),(27,53),(33,76),(72,98),(56,57),(60,61),(69,101),(85,87),(94,97)]))))) (.B 67 (.D 56 42 (.S1 56
  0 (.K [] [(87,89,90)] [(92,8,29,15,94)]
  [(11,12),(27,37),(33,76),(40,72),(44,45),(48,49),(75,85),(80,101),(97,98),(60,61)]))) (.B 87 (.S1 64 65
  (.D 98 72 (.S1 98 0 (.K [] [(27,28,29)] [(76,37,35,49,75)]
  [(11,12),(15,16),(24,45),(40,42),(53,56),(57,60),(68,69),(80,81),(92,94)])))) (.B 90 (.K [] [(42,44,45)]
  [(101,35,33,65,75)]
  [(8,29),(12,15),(16,37),(27,48),(40,72),(49,81),(53,85),(56,57),(60,61),(68,94),(97,98)]) (.B 35 (.S1 57
  60 (.K [] [(27,28,29)] []
  [(8,40),(11,65),(12,15),(16,42),(24,75),(72,98),(44,76),(48,69),(53,92),(68,94),(80,81),(64,85)])) (.B 42
  (.M
  [(8,11),(12,15),(24,27),(29,72),(61,64),(33,65),(37,69),(48,49),(53,92),(57,60),(75,89),(76,97),(80,94),(98,101)])
  (.B 75 (.D 33 12 (.S1 33 0 (.S1 64 0 (.K [] [(27,28,29)] []
  [(8,11),(15,16),(37,40),(44,45),(48,69),(53,56),(57,60),(68,94),(80,81),(97,98)])))) (.B 27 (.D 16 15
  (.S1 16 0 (.D 45 44 (.S1 45 0 (.S1 49 92 (.S1 56 57 (.S1 60 61 (.M
  [(8,11),(12,33),(40,72),(64,65),(68,69),(76,97),(80,94),(98,101)])))))))) (.B 94 (.M
  [(8,11),(12,33),(16,89),(37,76),(24,45),(29,61),(44,65),(48,49),(53,56),(57,60),(64,85),(69,72),(98,101)])
  (.C [(24,45,44,65,97),(56,53,92,60,57),(76,33,12,11,37),(89,16,15,29,68)]
  [(8,81),(40,61),(28,49),(48,69),(64,85),(72,98),(80,101)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_4 : verify R4 cert_g4_4 0x2656a3193b3323356a39019900 16 = true := by decide +kernel

private def cert_g4_5 : Cert :=
  .B 35 (.D 23 22 (.S1 23 24 (.K [] [(69,71,72)] []
  [(8,29),(11,12),(15,17),(19,98),(27,53),(46,48),(92,94),(57,60),(64,65),(75,76),(80,82),(87,90)]))) (.B
  22 (.K [] [(69,71,72)] []
  [(11,37),(15,94),(17,90),(27,29),(33,34),(38,64),(46,67),(49,75),(53,92),(57,60),(80,82),(86,87),(97,98)])
  (.B 92 (.S1 57 67 (.M
  [(11,12),(15,17),(23,24),(27,29),(33,34),(37,69),(46,48),(61,64),(65,75),(72,98),(86,87),(76,97),(80,101)]))
  (.F 53 27 67 (.F 57 60 71 (.B 87 (.M
  [(11,12),(15,94),(17,38),(19,29),(23,24),(34,37),(64,65),(46,49),(75,76),(69,72),(80,82)]) (.B 72 (.D 19
  17 (.S1 19 0 (.S1 61 64 (.D 101 80 (.S1 101 0 (.M
  [(8,11),(12,38),(15,94),(23,24),(34,37),(48,49),(65,97),(76,90)])))))) (.K [] [(46,48,49)]
  [(86,24,23,33,65),(34,8,29,80,37),(11,12,15,17,90)] [(19,98),(38,64),(61,82),(75,76),(69,101),(94,97)])))
  (.D 82 80 (.D 94 15 (.S1 82 0 (.S1 94 0 (.M
  [(8,11),(12,33),(19,29),(23,24),(37,38),(48,49),(64,65),(75,76),(87,90),(98,101)])))))) (.D 38 12 (.S1 15
  94 (.S1 38 0 (.M [(8,11),(19,33),(23,49),(34,60),(61,71),(72,75),(76,86),(80,82),(87,90),(97,98)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_5 : verify R4 cert_g4_5 0x2654c519ab3223406e29ca9900 16 = true := by decide +kernel

private def cert_g4_6 : Cert :=
  .B 72 (.S1 27 53 (.S1 56 57 (.K [] [(60,61,63)] []
  [(8,11),(15,16),(19,45),(22,101),(23,44),(34,85),(65,68),(76,90),(80,94),(87,97)]))) (.B 85 (.D 16 15
  (.S1 16 0 (.D 45 44 (.S1 45 0 (.S1 49 63 (.S1 56 57 (.M
  [(8,11),(22,101),(61,93),(27,29),(33,65),(60,74),(68,69),(76,90),(80,94),(97,98)]))))))) (.B 61 (.S1 27
  53 (.D 57 56 (.S1 57 0 (.K [] [(44,45,46)] []
  [(8,34),(11,90),(15,16),(19,33),(23,49),(65,68),(69,101),(74,76),(80,94),(97,98)])))) (.B 65 (.M
  [(8,29),(15,16),(19,45),(23,49),(27,53),(34,60),(46,56),(57,71),(69,90),(74,76),(80,82),(87,101),(93,94)])
  (.F 11 8 90 (.K [] [(44,45,46),(68,69,71),(74,75,76)] [(34,33,87,86,60),(93,27,29,15,94)]
  [(16,19),(22,101),(23,49),(53,63),(56,57),(80,82),(97,98)]) (.S1 27 53 (.D 86 60 (.D 63 49 (.S1 63 0 (.S1
  75 101 (.S1 86 0 (.K [] [(44,45,46)] [] [(15,16),(19,98),(56,57),(68,71),(94,97),(23,33)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_6 : verify R4 cert_g4_6 0x2664e51db2b322700628c98900 16 = true := by decide +kernel

private def cert_g4_7 : Cert :=
  .F 52 49 53 (.F 57 56 60 (.B 90 (.K [] [(34,35,37),(72,74,75)] []
  [(12,15),(23,44),(27,41),(46,48),(61,63),(65,86),(68,82),(94,97)]) (.B 37 (.K [] [(72,74,75)] []
  [(8,87),(12,15),(24,86),(28,101),(41,44),(46,48),(61,64),(65,97),(68,82),(93,94)]) (.B 74 (.S1 11 65 (.M
  [(15,41),(24,27),(28,82),(34,44),(46,97),(61,63),(68,69),(80,101),(86,87),(93,94)])) (.D 64 63 (.F 23 24
  44 (.C [(101,28,27,41,80),(64,61,35,86,65),(75,72,46,97,76)]
  [(8,87),(11,12),(15,69),(34,48),(68,82),(93,94)]) (.S1 8 11 (.D 64 61 (.S1 35 101 (.S1 64 0 (.M
  [(15,69),(28,82),(48,80),(68,94),(72,93)])))))))))) (.M
  [(8,11),(12,15),(23,37),(27,41),(44,87),(48,69),(64,65),(90,93),(68,94),(72,75),(76,97),(80,101)])) (.S1
  57 60 (.C [(101,69,15,41,80)]
  [(8,11),(12,44),(24,34),(37,76),(61,64),(65,68),(72,82),(86,87),(90,93),(94,97)]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_7 : verify R4 cert_g4_7 0x2264c51d33b333522c19809900 16 = true := by decide +kernel

private def cert_g4_8 : Cert :=
  .S1 52 53 (.S1 57 60 (.F 98 44 72 (.K []
  [(15,16,17),(22,23,24),(27,28,29),(63,64,65),(80,81,82),(92,93,94)] [(87,8,11,12,85)]
  [(40,41),(46,48),(68,69),(75,76)]) (.D 11 8 (.S1 11 0 (.D 85 64 (.D 63 24 (.S1 22 48 (.D 16 15 (.S1 16 17
  (.S1 63 0 (.S1 68 94 (.E))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_8 : verify R4 cert_g4_8 0x470a719339231530039c39900 16 = true := by decide +kernel

private def cert_g4_9 : Cert :=
  .S1 57 60 (.F 52 49 53 (.B 82 (.S1 64 65 (.S1 93 94 (.M
  [(8,87),(11,12),(15,29),(17,101),(33,76),(37,69),(40,41),(44,98),(46,48)]))) (.B 15 (.S1 28 101 (.D 68 65
  (.S1 68 0 (.M [(8,11),(33,76),(72,98),(37,40),(44,46),(48,80),(61,64),(85,87),(92,93)])))) (.K []
  [(92,93,94)] [(76,33,12,11,37),(16,17,68,69,48),(28,29,8,87,101)]
  [(40,41),(44,65),(46,85),(61,64),(72,98),(80,81)]))) (.C [(98,44,12,33,72)]
  [(8,11),(15,16),(29,61),(37,76),(40,41),(80,82),(64,65),(68,69),(87,101),(93,94)]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_9 : verify R4 cert_g4_9 0x2470a711333233532230039900 16 = true := by decide +kernel

private def cert_g4_tail : Cert :=
  .D 45 46 (.D 64 63 (.F 45 44 48 (.F 52 49 53 (.F 57 56 60 (.F 64 61 65 (.B 37 (.K [] [(92,93,94)] []
  [(8,22),(12,15),(17,68),(28,29),(33,72),(75,101),(81,82),(86,87),(97,98)]) (.F 11 8 12 (.D 34 33 (.D 23
  22 (.S1 23 0 (.S1 34 0 (.B 94 (.D 41 27 (.S1 29 72 (.S1 41 0 (.S1 69 101 (.D 17 16 (.S1 17 0 (.S1 75 76
  (.S1 81 82 (.S1 86 87 (.E)))))))))) (.K [] [(15,16,17),(27,28,29),(80,81,82)]
  [(40,41,92,93,72),(75,76,86,87,101)] [(68,69),(97,98)])))))) (.S1 23 0 (.M
  [(16,82),(17,101),(27,28),(41,80),(68,69),(72,75),(76,86),(93,94),(97,98)])))) (.S1 12 15 (.S1 23 37 (.D
  34 8 (.S1 16 17 (.S1 34 0 (.S1 76 0 (.M [(27,28),(41,80),(69,72),(92,94),(98,101)])))))))) (.S1 64 65 (.F
  16 15 37 (.F 11 8 12 (.C [(93,27,29,68,94)] [(22,23),(33,87),(40,72),(41,80),(69,101),(75,76),(97,98)])
  (.S1 23 0 (.M [(27,41),(68,69),(72,75),(76,97),(80,94),(98,101)]))) (.S1 68 0 (.D 93 72 (.S1 33 87
  (.E))))))) (.S1 57 60 (.C [(64,61,29,68,65),(93,72,69,15,94),(86,76,22,8,87),(11,12,33,34,37)]
  [(16,82),(40,41),(80,101),(97,98)]))) (.S1 33 72 (.S1 52 53 (.D 86 60 (.D 57 56 (.S1 57 0 (.D 64 61 (.S1
  64 0 (.S1 75 101 (.S1 86 0 (.D 93 92 (.S1 93 94 (.S1 97 0 (.M
  [(8,11),(15,17),(28,29),(37,40),(68,82)])))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_tail : verify R4 cert_g4_tail 0x2670c71933b333732638c39900 17 = true := by decide +kernel

private lemma P_g4 : P R4 0x3776e75dbbbb37776eb9dbbb00 17 := by
  have hinv_0 : ∀ x : Fin 105, (0x3776e75dbbbb37776eb9dbbb00 : ℕ).testBit (invG 4 x).val = (0x3776e75dbbbb37776eb9dbbb00 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R4 (clrv R4 0x3776e75dbbbb37776eb9dbbb00 9) 16 := by
    have heq : clrv R4 0x3776e75dbbbb37776eb9dbbb00 9 = 0x2756e3553b2b267566b953a000 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_0
  have hrem_0 : rem2 0x3776e75dbbbb37776eb9dbbb00 9 (invG 4 ⟨9, by omega⟩).val = 0x2776e75dbbbb37776eb9dbb900 := by decide +kernel
  have hinv_1 : ∀ x : Fin 105, (0x2776e75dbbbb37776eb9dbb900 : ℕ).testBit (invG 4 x).val = (0x2776e75dbbbb37776eb9dbb900 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R4 (clrv R4 0x2776e75dbbbb37776eb9dbb900 13) 16 := by
    have heq : clrv R4 0x2776e75dbbbb37776eb9dbb900 13 = 0x2566a755b2ba27576ab15a0100 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_1
  have hrem_1 : rem2 0x2776e75dbbbb37776eb9dbb900 13 (invG 4 ⟨13, by omega⟩).val = 0x2676e75dbbbb37776eb9db9900 := by decide +kernel
  have hinv_2 : ∀ x : Fin 105, (0x2676e75dbbbb37776eb9db9900 : ℕ).testBit (invG 4 x).val = (0x2676e75dbbbb37776eb9db9900 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R4 (clrv R4 0x2676e75dbbbb37776eb9db9900 50) 16 := by
    have heq : clrv R4 0x2676e75dbbbb37776eb9db9900 50 = 0x654e34d3aab00766e98db9100 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_2
  have hrem_2 : rem2 0x2676e75dbbbb37776eb9db9900 50 (invG 4 ⟨50, by omega⟩).val = 0x2676e75dbbb333776eb9db9900 := by decide +kernel
  have hinv_3 : ∀ x : Fin 105, (0x2676e75dbbb333776eb9db9900 : ℕ).testBit (invG 4 x).val = (0x2676e75dbbb333776eb9db9900 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R4 (clrv R4 0x2676e75dbbb333776eb9db9900 31) 16 := by
    have heq : clrv R4 0x2676e75dbbb333776eb9db9900 31 = 0x2456c359bb3123556809d99900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_3
  have hrem_3 : rem2 0x2676e75dbbb333776eb9db9900 31 (invG 4 ⟨31, by omega⟩).val = 0x2676e71dbbb333776e39db9900 := by decide +kernel
  have hinv_4 : ∀ x : Fin 105, (0x2676e71dbbb333776e39db9900 : ℕ).testBit (invG 4 x).val = (0x2676e71dbbb333776e39db9900 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R4 (clrv R4 0x2676e71dbbb333776e39db9900 20) 16 := by
    have heq : clrv R4 0x2676e71dbbb333776e39db9900 20 = 0x2656a3193b3323356a39019900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_4
  have hrem_4 : rem2 0x2676e71dbbb333776e39db9900 20 (invG 4 ⟨20, by omega⟩).val = 0x2674e71dbbb333776e39cb9900 := by decide +kernel
  have hinv_5 : ∀ x : Fin 105, (0x2674e71dbbb333776e39cb9900 : ℕ).testBit (invG 4 x).val = (0x2674e71dbbb333776e39cb9900 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R4 (clrv R4 0x2674e71dbbb333776e39cb9900 42) 16 := by
    have heq : clrv R4 0x2674e71dbbb333776e39cb9900 42 = 0x2654c519ab3223406e29ca9900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_5
  have hrem_5 : rem2 0x2674e71dbbb333776e39cb9900 42 (invG 4 ⟨42, by omega⟩).val = 0x2674e71db3b333736e39cb9900 := by decide +kernel
  have hinv_6 : ∀ x : Fin 105, (0x2674e71db3b333736e39cb9900 : ℕ).testBit (invG 4 x).val = (0x2674e71db3b333736e39cb9900 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R4 (clrv R4 0x2674e71db3b333736e39cb9900 38) 16 := by
    have heq : clrv R4 0x2674e71db3b333736e39cb9900 38 = 0x2664e51db2b322700628c98900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_6
  have hrem_6 : rem2 0x2674e71db3b333736e39cb9900 38 (invG 4 ⟨38, by omega⟩).val = 0x2674e71d33b333732e39cb9900 := by decide +kernel
  have hinv_7 : ∀ x : Fin 105, (0x2674e71d33b333732e39cb9900 : ℕ).testBit (invG 4 x).val = (0x2674e71d33b333732e39cb9900 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R4 (clrv R4 0x2674e71d33b333732e39cb9900 19) 16 := by
    have heq : clrv R4 0x2674e71d33b333732e39cb9900 19 = 0x2264c51d33b333522c19809900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_7
  have hrem_7 : rem2 0x2674e71d33b333732e39cb9900 19 (invG 4 ⟨19, by omega⟩).val = 0x2670e71d33b333732e39c39900 := by decide +kernel
  have hinv_8 : ∀ x : Fin 105, (0x2670e71d33b333732e39c39900 : ℕ).testBit (invG 4 x).val = (0x2670e71d33b333732e39c39900 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R4 (clrv R4 0x2670e71d33b333732e39c39900 35) 16 := by
    have heq : clrv R4 0x2670e71d33b333732e39c39900 35 = 0x470a719339231530039c39900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_8
  have hrem_8 : rem2 0x2670e71d33b333732e39c39900 35 (invG 4 ⟨35, by omega⟩).val = 0x2670e71933b333732639c39900 := by decide +kernel
  have hinv_9 : ∀ x : Fin 105, (0x2670e71933b333732639c39900 : ℕ).testBit (invG 4 x).val = (0x2670e71933b333732639c39900 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R4 (clrv R4 0x2670e71933b333732639c39900 24) 16 := by
    have heq : clrv R4 0x2670e71933b333732639c39900 24 = 0x2470a711333233532230039900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_9
  have hrem_9 : rem2 0x2670e71933b333732639c39900 24 (invG 4 ⟨24, by omega⟩).val = 0x2670c71933b333732638c39900 := by decide +kernel
  have htail : P R4 0x2670c71933b333732638c39900 17 := verify_sound R4_symm R4_irrefl _ _ _ ok_g4_tail
  have hp_9 : P R4 0x2670e71933b333732639c39900 17 := P_sym_step (by omega) R4_inv4 _ 24 16 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact htail)
  have hp_8 : P R4 0x2670e71d33b333732e39c39900 17 := P_sym_step (by omega) R4_inv4 _ 35 16 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R4 0x2674e71d33b333732e39cb9900 17 := P_sym_step (by omega) R4_inv4 _ 19 16 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R4 0x2674e71db3b333736e39cb9900 17 := P_sym_step (by omega) R4_inv4 _ 38 16 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R4 0x2674e71dbbb333776e39cb9900 17 := P_sym_step (by omega) R4_inv4 _ 42 16 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R4 0x2676e71dbbb333776e39db9900 17 := P_sym_step (by omega) R4_inv4 _ 20 16 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R4 0x2676e75dbbb333776eb9db9900 17 := P_sym_step (by omega) R4_inv4 _ 31 16 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R4 0x2676e75dbbbb37776eb9db9900 17 := P_sym_step (by omega) R4_inv4 _ 50 16 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R4 0x2776e75dbbbb37776eb9dbb900 17 := P_sym_step (by omega) R4_inv4 _ 13 16 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R4 0x3776e75dbbbb37776eb9dbbb00 17 := P_sym_step (by omega) R4_inv4 _ 9 16 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Certificates for minimum cyclic gap `g = 5` (`cap = 16`, 5 spine steps). -/

private def cert_g5_0 : Cert :=
  .K [(25,27,28,29),(57,60,58,61),(68,70,69,72)]
  [(11,12,13),(33,35,36),(38,40,42),(45,47,49),(55,94,98),(75,76,77),(80,81,83),(85,87,88)] []
  [(50,53),(64,65),(90,92)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_0 : verify R5 cert_g5_0 0x655ab397336a6a55a3a003800 16 = true := by decide +kernel

private def cert_g5_1 : Cert :=
  .K [(45,46,47,49),(57,60,58,61),(72,74,75,76),(82,85,83,86)]
  [(13,23,27),(25,29,68),(55,65,69),(93,94,97)] []
  [(11,50),(16,30),(18,80),(22,88),(33,87),(53,63),(98,99)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_1 : verify R5 cert_g5_1 0xe61ed1d32b6a6e0026ac52800 16 = true := by decide +kernel

private def cert_g5_2 : Cert :=
  .K [(57,60,58,61),(82,85,83,86)]
  [(11,12,13),(22,24,25),(27,29,30),(33,34,36),(40,41,42),(55,65,69),(74,76,77),(93,94,97)] []
  [(16,18),(64,68),(98,99)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_2 : verify R5 cert_g5_2 0xe60ed3433368007166b453800 16 = true := by decide +kernel

private def cert_g5_3 : Cert :=
  .B 55 (.K [(82,85,83,86)] [(36,40,50),(60,70,74)] []
  [(13,17),(18,80),(30,33),(42,63),(75,77),(88,92),(93,97)]) (.F 58 60 97 (.K [(80,82,81,83)]
  [(12,13,16),(30,33,34),(36,40,50),(41,42,45),(74,75,77),(85,86,88),(92,93,94)] []
  [(17,18),(52,53),(63,65),(69,70)]) (.D 69 30 (.S1 69 0 (.K [] [(40,41,42)] []
  [(12,16),(33,36),(45,47),(52,53),(75,77),(80,82),(85,88)]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_3 : verify R5 cert_g5_3 0xa716f2c6294b4a71640073000 16 = true := by decide +kernel

private def cert_g5_4 : Cert :=
  .B 55 (.S1 22 88 (.K [] [(13,17,27),(74,75,77)] [] [(28,30),(33,35),(42,63),(68,70),(80,83),(97,99)]))
  (.F 57 58 83 (.B 13 (.K [] [(65,68,69),(77,80,81)] [] [(22,88),(28,30),(33,35),(41,42),(70,74),(94,98)])
  (.B 77 (.K [] [(27,28,30),(65,68,69)] [] [(12,22),(16,17),(33,35),(41,42),(92,94),(97,99),(86,88)]) (.K
  [] [(27,28,30),(33,34,35),(41,42,45),(65,68,69),(86,87,88),(94,97,98)] []
  [(12,63),(16,17),(22,23),(70,74),(80,81)]))) (.K []
  [(12,13,16),(23,74,77),(27,28,30),(33,34,35),(41,42,45)] [] [(22,88),(92,94),(98,99),(63,65)]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_4 : verify R5 cert_g5_4 0xe51cb2c728680260e58c33000 16 = true := by decide +kernel

private def cert_g5_tail : Cert :=
  .K [(27,29,28,30),(33,34,35,36),(74,75,76,77),(80,81,82,83)]
  [(11,12,13),(16,17,18),(22,23,24),(40,41,42),(45,46,47),(52,53,55),(63,64,65),(68,69,70),(86,87,88),(92,93,94),(97,98,99)]
  [] [(57,58)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_tail : verify R5 cert_g5_tail 0xe71cf3c7386b0e71e79c73800 17 = true := by decide +kernel

private lemma P_g5 : P R5 0xe75ef3d73b6b6e75e7bd73800 17 := by
  have hinv_0 : ∀ x : Fin 105, (0xe75ef3d73b6b6e75e7bd73800 : ℕ).testBit (invG 5 x).val = (0xe75ef3d73b6b6e75e7bd73800 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R5 (clrv R5 0xe75ef3d73b6b6e75e7bd73800 20) 16 := by
    have heq : clrv R5 0xe75ef3d73b6b6e75e7bd73800 20 = 0x655ab397336a6a55a3a003800 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_0
  have hrem_0 : rem2 0xe75ef3d73b6b6e75e7bd73800 20 (invG 5 ⟨20, by omega⟩).val = 0xe71ef3d73b6b6e75e7bc73800 := by decide +kernel
  have hinv_1 : ∀ x : Fin 105, (0xe71ef3d73b6b6e75e7bc73800 : ℕ).testBit (invG 5 x).val = (0xe71ef3d73b6b6e75e7bc73800 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R5 (clrv R5 0xe71ef3d73b6b6e75e7bc73800 38) 16 := by
    have heq : clrv R5 0xe71ef3d73b6b6e75e7bc73800 38 = 0xe61ed1d32b6a6e0026ac52800 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_1
  have hrem_1 : rem2 0xe71ef3d73b6b6e75e7bc73800 38 (invG 5 ⟨38, by omega⟩).val = 0xe71ef3c73b6b6e71e7bc73800 := by decide +kernel
  have hinv_2 : ∀ x : Fin 105, (0xe71ef3c73b6b6e71e7bc73800 : ℕ).testBit (invG 5 x).val = (0xe71ef3c73b6b6e71e7bc73800 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R5 (clrv R5 0xe71ef3c73b6b6e71e7bc73800 49) 16 := by
    have heq : clrv R5 0xe71ef3c73b6b6e71e7bc73800 49 = 0xe60ed3433368007166b453800 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_2
  have hrem_2 : rem2 0xe71ef3c73b6b6e71e7bc73800 49 (invG 5 ⟨49, by omega⟩).val = 0xe71ef3c7396b4e71e7bc73800 := by decide +kernel
  have hinv_3 : ∀ x : Fin 105, (0xe71ef3c7396b4e71e7bc73800 : ℕ).testBit (invG 5 x).val = (0xe71ef3c7396b4e71e7bc73800 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R5 (clrv R5 0xe71ef3c7396b4e71e7bc73800 25) 16 := by
    have heq : clrv R5 0xe71ef3c7396b4e71e7bc73800 25 = 0xa716f2c6294b4a71640073000 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_3
  have hrem_3 : rem2 0xe71ef3c7396b4e71e7bc73800 25 (invG 5 ⟨25, by omega⟩).val = 0xe71cf3c7396b4e71e79c73800 := by decide +kernel
  have hinv_4 : ∀ x : Fin 105, (0xe71cf3c7396b4e71e79c73800 : ℕ).testBit (invG 5 x).val = (0xe71cf3c7396b4e71e79c73800 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R5 (clrv R5 0xe71cf3c7396b4e71e79c73800 50) 16 := by
    have heq : clrv R5 0xe71cf3c7396b4e71e79c73800 50 = 0xe51cb2c728680260e58c33000 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_4
  have hrem_4 : rem2 0xe71cf3c7396b4e71e79c73800 50 (invG 5 ⟨50, by omega⟩).val = 0xe71cf3c7386b0e71e79c73800 := by decide +kernel
  have htail : P R5 0xe71cf3c7386b0e71e79c73800 17 := verify_sound R5_symm R5_irrefl _ _ _ ok_g5_tail
  have hp_4 : P R5 0xe71cf3c7396b4e71e79c73800 17 := P_sym_step (by omega) R5_inv5 _ 50 16 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact htail)
  have hp_3 : P R5 0xe71ef3c7396b4e71e7bc73800 17 := P_sym_step (by omega) R5_inv5 _ 25 16 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R5 0xe71ef3c73b6b6e71e7bc73800 17 := P_sym_step (by omega) R5_inv5 _ 49 16 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R5 0xe71ef3d73b6b6e75e7bc73800 17 := P_sym_step (by omega) R5_inv5 _ 38 16 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R5 0xe75ef3d73b6b6e75e7bd73800 17 := P_sym_step (by omega) R5_inv5 _ 20 16 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

private lemma mem_mask2 : ∀ x : Fin 105,
    x ≠ 0 → x ≠ ⟨2, by omega⟩ → (R2 0).testBit x.val = false → (R2 2).testBit x.val = false →
    (0xfd57ad75eabe97d57aeb5eabf0 : ℕ).testBit x.val = true := by decide +kernel

private lemma mem_mask3 : ∀ x : Fin 105,
    x ≠ 0 → x ≠ ⟨3, by omega⟩ → (R3 0).testBit x.val = false → (R3 3).testBit x.val = false →
    (0x7b376b6dd9bdb7b376dadd9bc0 : ℕ).testBit x.val = true := by decide +kernel

private lemma mem_mask4 : ∀ x : Fin 105,
    x ≠ 0 → x ≠ ⟨4, by omega⟩ → (R4 0).testBit x.val = false → (R4 4).testBit x.val = false →
    (0x3776e75dbbbb37776eb9dbbb00 : ℕ).testBit x.val = true := by decide +kernel

private lemma mem_mask5 : ∀ x : Fin 105,
    x ≠ 0 → x ≠ ⟨5, by omega⟩ → (R5 0).testBit x.val = false → (R5 5).testBit x.val = false →
    (0xe75ef3d73b6b6e75e7bd73800 : ℕ).testBit x.val = true := by decide +kernel

/-- Pigeonhole on `ℤ/105ℤ`: any 19-element subset has two distinct vertices at cyclic distance `≤ 5`. -/
private lemma exists_cdist_le_five (s : Finset (Fin 105)) (hs : 19 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ cdist a b ≤ 5 := by
  by_contra! hall
  let ball : Fin 105 → Finset (Fin 105) := fun a =>
    (Finset.range 6).image (fun t => ⟨(a.val + t) % 105, Nat.mod_lt _ (by omega)⟩)
  have hcard : ∀ a : Fin 105, (ball a).card = 6 := by
    intro a
    rw [card_image_of_injOn, card_range]
    intro t1 ht1 t2 ht2 heq
    rw [mem_coe, mem_range] at ht1 ht2
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have ha := a.isLt
    omega
  have hdisj : Set.PairwiseDisjoint (s : Set (Fin 105)) ball := by
    intro a ha b hb hab
    show Disjoint (ball a) (ball b)
    rw [Finset.disjoint_left]
    intro z hza hzb
    obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hza
    obtain ⟨t2, ht2, hzv⟩ := mem_image.mp hzb
    rw [mem_range] at ht1 ht2
    have hv := congrArg Fin.val hzv
    dsimp only at hv
    have hgt := hall a ha b hb hab
    have hle : cdist a b ≤ 5 := by
      simp only [cdist, sub105]
      have ha' := a.isLt; have hb' := b.isLt
      omega
    omega
  have htot := card_biUnion hdisj
  have hle105 : (s.biUnion ball).card ≤ 105 := by
    simpa [Fintype.card_fin] using card_le_univ (s.biUnion ball)
  rw [htot] at hle105
  have hsum : ∑ a ∈ s, (ball a).card = s.card * 6 := by
    simp [hcard, sum_const, smul_eq_mul]
  omega

/-- Main independence bound: every independent set of `G` has size at most 18. -/
private lemma indep_le_18 (s : Finset (Fin 105)) (hind : G.IsIndepSet (s : Set (Fin 105))) :
    s.card ≤ 18 := by
  by_contra! hgt
  have h19 : 19 ≤ s.card := by omega
  obtain ⟨a0, ha0, b0, hb0, hab0, hcd0⟩ := exists_cdist_le_five s h19
  let D := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  have hDne : D.Nonempty := ⟨(a0, b0), mem_filter.mpr ⟨mem_product.mpr ⟨ha0, hb0⟩, hab0⟩⟩
  let g := (D.image (fun p => cdist p.1 p.2)).min' (hDne.image _)
  have hg_mem : g ∈ D.image (fun p => cdist p.1 p.2) := min'_mem _ _
  obtain ⟨⟨a1, b1⟩, h1D, h1g⟩ := mem_image.mp hg_mem
  obtain ⟨h1prod, hab1⟩ := mem_filter.mp h1D
  obtain ⟨ha1, hb1⟩ := mem_product.mp h1prod
  have hg_le : g ≤ 5 :=
    (min'_le _ _ (mem_image.mpr ⟨(a0, b0), mem_filter.mpr ⟨mem_product.mpr ⟨ha0, hb0⟩, hab0⟩, rfl⟩)).trans hcd0
  have hg_min : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g ≤ cdist x y := fun x hx y hy hxy =>
    min'_le _ _ (mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩)
  have hg_pos : 1 ≤ g := by
    rw [← h1g]; simp only [cdist, sub105]
    have hne : a1.val ≠ b1.val := fun h => hab1 (Fin.ext h)
    have ha' := a1.isLt; have hb' := b1.isLt
    omega
  -- Pick oriented pair (a, b) in s with sub105 b.val a.val = g
  have horient : ∃ a ∈ s, ∃ b ∈ s, sub105 b.val a.val = g := by
    have hmin : min (sub105 a1.val b1.val) (sub105 b1.val a1.val) = g := h1g
    rcases min_choice (sub105 a1.val b1.val) (sub105 b1.val a1.val) with h | h
    · exact ⟨b1, hb1, a1, ha1, h.symm.trans hmin⟩
    · exact ⟨a1, ha1, b1, hb1, h.symm.trans hmin⟩
  obtain ⟨a, ha, b, hb, hba⟩ := horient
  let s' := s.image (shift a)
  have hs'_card : s'.card = s.card := card_image_of_injective s (shift_inj a)
  have h0_mem : (0 : Fin 105) ∈ s' := by
    rw [mem_image]; exact ⟨a, ha, Fin.ext (sub105_self a.val a.isLt)⟩
  let gFin : Fin 105 := ⟨g, by omega⟩
  have hg_mem' : gFin ∈ s' := by
    rw [mem_image]; exact ⟨b, hb, Fin.ext hba⟩
  have h0g_ne : (0 : Fin 105) ≠ gFin := fun h => by
    have := congrArg Fin.val h; dsimp [gFin] at this; omega
  have hs'_ind : IndepR R2 s' := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have huv : u ≠ v := fun h => hne (congrArg _ h)
    change t2 (shift a u) (shift a v) = false
    rw [shift_adj]
    exact Bool.eq_false_iff.mpr (hind hu hv huv)
  have hs'_gap : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → g ≤ cdist x y := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    rw [shift_cdist]
    exact hg_min u hu v hv (fun h => hne (congrArg _ h))
  have hg_not1 : g ≠ 1 := by
    intro hg1
    have h0g := hs'_ind 0 h0_mem gFin hg_mem' h0g_ne
    have : gFin = ⟨1, by omega⟩ := Fin.ext hg1
    rw [this] at h0g; change t2 0 ⟨1, by omega⟩ = false at h0g
    rw [adj_of_one] at h0g; cases h0g
  let rem := (s'.erase 0).erase gFin
  have hrem_card : 17 ≤ rem.card := by
    have h1 := card_erase_add_one h0_mem
    have h2 := card_erase_add_one (mem_erase.mpr ⟨h0g_ne.symm, hg_mem'⟩)
    change 17 ≤ ((s'.erase 0).erase gFin).card
    omega
  have hrem_sub : rem ⊆ s' := (erase_subset _ _).trans (erase_subset _ _)
  have hrem_ne0 : ∀ x ∈ rem, x ≠ 0 := fun x hx => (mem_erase.mp (mem_of_mem_erase hx)).1
  have hrem_neg : ∀ x ∈ rem, x ≠ gFin := fun x hx => (mem_erase.mp hx).1
  have hg_cases : g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
  rcases hg_cases with hg2 | hg3 | hg4 | hg5
  · have hgFin : gFin = ⟨2, by omega⟩ := Fin.ext hg2
    have hmem : ∀ x ∈ rem, (0xfd57ad75eabe97d57aeb5eabf0 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask2 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hs'_ind 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hs'_ind gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g2 rem hmem (indepR_mono hrem_sub hs'_ind); omega
  · have hgFin : gFin = ⟨3, by omega⟩ := Fin.ext hg3
    have hind3 : IndepR R3 s' := by
      intro x hx y hy hne
      by_contra! htr
      rcases R3_imp x y (by simpa using htr) with h1 | ⟨_, hcd⟩
      · have := hs'_ind x hx y hy hne; change t2 x y = false at this; rw [h1] at this; cases this
      · have := hs'_gap x hx y hy hne; omega
    have hmem : ∀ x ∈ rem, (0x7b376b6dd9bdb7b376dadd9bc0 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask3 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hind3 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hind3 gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g3 rem hmem (indepR_mono hrem_sub hind3); omega
  · have hgFin : gFin = ⟨4, by omega⟩ := Fin.ext hg4
    have hind4 : IndepR R4 s' := by
      intro x hx y hy hne
      by_contra! htr
      rcases R4_imp x y (by simpa using htr) with h1 | ⟨_, hcd⟩
      · have := hs'_ind x hx y hy hne; change t2 x y = false at this; rw [h1] at this; cases this
      · have := hs'_gap x hx y hy hne; omega
    have hmem : ∀ x ∈ rem, (0x3776e75dbbbb37776eb9dbbb00 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask4 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hind4 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hind4 gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g4 rem hmem (indepR_mono hrem_sub hind4); omega
  · have hgFin : gFin = ⟨5, by omega⟩ := Fin.ext hg5
    have hind5 : IndepR R5 s' := by
      intro x hx y hy hne
      by_contra! htr
      rcases R5_imp x y (by simpa using htr) with h1 | ⟨_, hcd⟩
      · have := hs'_ind x hx y hy hne; change t2 x y = false at this; rw [h1] at this; cases this
      · have := hs'_gap x hx y hy hne; omega
    have hmem : ∀ x ∈ rem, (0xe75ef3d73b6b6e75e7bd73800 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask5 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hind5 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hind5 gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g5 rem hmem (indepR_mono hrem_sub hind5); omega

private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact (hne.csSup_mem hfin) F hF

private theorem H_le_18_of_le_105 {n : ℕ} (hn : n ≤ 105) : Erdos151.H n ≤ 18 := by
  let e := Fin.castLEEmb hn
  let F := G.comap e
  have hF : F.CliqueFree 3 := triangle_free.comap (SimpleGraph.Embedding.comap e G).isContained
  obtain ⟨s, hI⟩ := H_attained F hF
  have hi : G.IsIndepSet ((s.map e : Finset (Fin 105)) : Set (Fin 105)) := by
    intro x hx y hy hne hab
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg e h)) hab
  simpa [hI.card_eq] using indep_le_18 (s.map e) hi

private theorem R319_ge_106 (n : ℕ) (hH : Erdos151.H n = 19) : 106 ≤ n := by
  by_contra hlt
  have hle := H_le_18_of_le_105 (n := n) (by omega)
  omega

end R319Witness


open Finset SimpleGraph
open scoped Classical

/-- Residual lone-edge `K_4`-free graphs at `H(n) = 19` restricted to the 53 finite orders
`106 ≤ n ≤ 158` (both `n ≤ 105` and `n ≥ 159` unconditionally closed), retaining all parent
structural, Folkman, `τ_2`-deletion, KNS `27/7/6`, and Full-Link Peeling hypotheses, together
with the derived lone-edge vertex-cover bound `n - 132 ≤ C.card`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 19 → 106 ≤ n → n ≤ 158 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 19) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < 19) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 19 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      n - 132 ≤ C.card ∧
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) ∧
      (19 ≤ n - C.card →
        let m := n - C.card
        2 * (m - 1) * (m - 18) ≤ 18 * 17 * max (18 * 19 + 2 - 2 * m) (14 ^ 2 / 2))) →
    cliqueTransversalNumber G ≤ n - 19

/-- Residual lone-edge `K_4`-free graphs at `20 ≤ Erdos151.H n`, retaining all parent structural,
Folkman, `τ_2`-deletion, KNS `27/7/6`, and Full-Link Peeling hypotheses. -/
def H2 : Prop :=
  ∀ (n : ℕ), 20 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∃ u v, G.Adj u v ∧ ¬ ∃ z, G.Adj z u ∧ G.Adj z v) →
    (∀ x y, G.Adj x y → ∀ S : Finset (Fin n),
      (∀ u ∈ S, (G.Adj x u ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w u) ∨
                (G.Adj y u ∧ ¬ ∃ w, G.Adj w y ∧ G.Adj w u)) →
      (∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ w, G.Adj w a ∧ G.Adj w b) →
      S.card + (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card < Erdos151.H n) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ C : Finset (Fin n),
      (∀ u v, G.Adj u v → (¬ ∃ z, G.Adj z u ∧ G.Adj z v) → u ∈ C ∨ v ∈ C) →
      (∀ m0 t0, 3 ≤ m0 → m0 ≤ n - C.card →
        (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
        t0 * (n - C.card).choose 3 ≤
          m0.choose 3 * ((G.cliqueFinset 3).filter fun T => Disjoint T C).card) ∧
      (Erdos151.H n ≤ n - C.card →
        let m := n - C.card
        let k := Erdos151.H n - 1
        2 * (m - 1) * (m - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * m) ((k - 4) ^ 2 / 2))) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro hsmall hge20 n hH19 G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov
  by_cases hEq19 : Erdos151.H n = 19
  · rw [hEq19]
    by_cases h159 : 159 ≤ n
    · exact bound_ge159 h159 hEq19 G h4
    · have h106 : 106 ≤ n := R319Witness.R319_ge_106 n hEq19
      exact hsmall n hEq19 h106 (by omega) G h4
        (fun v => by have := hdeg v; omega) hcod hHasLone
        (fun x y hxy S hS hSn => by have := hbip x y hxy S hS hSn; omega)
        hfolk (fun h => htau2 (by omega))
        (fun C hC => by
          obtain ⟨hkns, hpeel⟩ := hcov C hC
          have h132 : n - 132 ≤ C.card := by
            by_contra! hlt
            have hm133 : 133 ≤ n - C.card := by omega
            have hp := hpeel (by omega)
            rw [hEq19] at hp
            change 2 * (n - C.card - 1) * (n - C.card - 18) ≤
              18 * 17 * max (18 * (18 + 1) + 2 - 2 * (n - C.card)) ((18 - 4) ^ 2 / 2) at hp
            have hmax : max (18 * (18 + 1) + 2 - 2 * (n - C.card)) ((18 - 4) ^ 2 / 2) = 98 := by omega
            rw [hmax] at hp
            have hprod : 2 * 132 * 115 ≤ 2 * (n - C.card - 1) * (n - C.card - 18) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
            omega
          refine ⟨h132, fun m0 t0 hm3 hmn ht0 => hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega)), ?_⟩
          intro h19
          have hp := hpeel (by omega)
          simpa [hEq19] using hp)
  · exact hge20 n (by omega) G h4 hdeg hcod hHasLone hbip hfolk htau2 hcov

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
