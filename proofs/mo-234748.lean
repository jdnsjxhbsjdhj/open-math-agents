import OMAStatements.S_mo_234748
import Mathlib.GroupTheory.CoprodI
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity

/-!
The example is a twisted extension of a free product. A sparse, locally
finite kernel and the branching of the quotient force bounded displacement
maps with fixed distortion to follow individual kernel translations.
In the kernel short and long conjugates have very different lengths.
-/

noncomputable section
namespace FCGeo
open scoped Pointwise Classical
open Finset

def scale : ℕ → ℕ
  | 0 => 4
  | i+1 => 2 * (2 ^ scale i) ^ 2

def gap (i : ℕ) := 2 ^ scale i
def deg (i : ℕ) := gap i ^ 2

lemma gap_pos (i : ℕ) : 0 < gap i := by unfold gap; positivity
lemma deg_pos (i : ℕ) : 0 < deg i := by
  have := gap_pos i
  unfold deg
  positivity
lemma scale_lt (i : ℕ) : scale i < gap i := Nat.lt_two_pow_self
lemma scale_next (i : ℕ) : scale (i+1) = 2 * deg i := rfl
lemma scale_mono : StrictMono scale := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [scale_next, deg]
  nlinarith [scale_lt i, gap_pos i]
lemma gap_mono : StrictMono gap := fun _ _ h =>
  Nat.pow_lt_pow_right (by decide : 1 < 2) (scale_mono h)
lemma scale_lb (i : ℕ) : 4 ≤ scale i := scale_mono.monotone (Nat.zero_le i)
lemma gap_lb (i : ℕ) : 16 ≤ gap i := gap_mono.monotone (Nat.zero_le i)

abbrev E (i : ℕ) := GaloisField 2 (deg i)
abbrev V := (i : ℕ) → E i
instance fieldSize (i : ℕ) : Fintype (E i) := Fintype.ofFinite _
lemma ecard (i : ℕ) : Fintype.card (E i) = 2 ^ deg i := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 2 (deg i) (deg_pos i).ne'

def root (i : ℕ) : (E i)ˣ := (IsCyclic.exists_monoid_generator (α := (E i)ˣ)).choose
def wt (i : ℕ) (h : ℤ) : E i := ↑(root i ^ h)
@[simp] lemma wt_zero (i : ℕ) : wt i 0 = 1 := by simp [wt]
lemma wt_add (i : ℕ) (h k : ℤ) : wt i (h+k) = wt i h * wt i k := by
  simp [wt, zpow_add]
@[simp] lemma wt_ne (i : ℕ) (h : ℤ) : wt i h ≠ 0 := Units.ne_zero _
lemma wt_onto {i : ℕ} (v : E i) (hv : v ≠ 0) :
    ∃ k : ℕ, k ≤ 2 ^ deg i ∧ wt i k = v := by
  have hg : ∀ x : (E i)ˣ, x ∈ Submonoid.powers (root i) :=
    (IsCyclic.exists_monoid_generator (α := (E i)ˣ)).choose_spec
  obtain ⟨k, hk⟩ := hg (Units.mk0 v hv)
  refine ⟨k % orderOf (root i), ?_, ?_⟩
  · have h := Nat.mod_lt k (orderOf_pos (root i))
    have h' : orderOf (root i) ≤ Nat.card (E i)ˣ := orderOf_le_card
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ecard] at h'
    omega
  · change root i ^ k = Units.mk0 v hv at hk
    unfold wt
    rw [zpow_natCast, pow_mod_orderOf, hk]
    rfl

-- The cursor moves along rows. Each row keeps its own horizontal offset.
abbrev X := ℤ × ℤ
abbrev Lamp := X →₀ ZMod 2
structure B where
  h : ℤ
  y : ℤ → ℤ
  v : Lamp

lemma B.ext {a b : B} (h : a.h = b.h) (y : a.y = b.y) (v : a.v = b.v) : a = b := by
  cases a; cases b; congr

def move (b : B) : X ≃ X where
  toFun x := (b.h + x.1, b.y (b.h + x.1) + x.2)
  invFun x := (x.1 - b.h, x.2 - b.y x.1)
  left_inv x := by simp
  right_inv x := by simp

def push (a : B) (w : Lamp) := Finsupp.equivMapDomain (move a) w
@[simp] lemma push_zero (a : B) : push a 0 = 0 := Finsupp.equivMapDomain_zero
lemma push_add (a : B) (v w : Lamp) : push a (v+w) = push a v + push a w := by
  ext; simp [push]

instance : One B := ⟨⟨0, 0, 0⟩⟩
instance : Mul B := ⟨fun a b =>
  ⟨a.h+b.h, fun k => a.y k + b.y (k-a.h), a.v + push a b.v⟩⟩
instance : Inv B := ⟨fun a =>
  ⟨-a.h, fun k => -a.y (a.h+k), -Finsupp.equivMapDomain (move a).symm a.v⟩⟩
@[simp] lemma bh (a b : B) : (a*b).h = a.h+b.h := rfl
@[simp] lemma byAt (a b : B) (k : ℤ) : (a*b).y k = a.y k + b.y (k-a.h) := rfl
@[simp] lemma bv (a b : B) : (a*b).v = a.v + push a b.v := rfl
@[simp] lemma b1h : (1 : B).h = 0 := rfl
@[simp] lemma b1y (k : ℤ) : (1 : B).y k = 0 := rfl
@[simp] lemma b1v : (1 : B).v = 0 := rfl
@[simp] lemma push_one (v : Lamp) : push 1 v = v := by
  ext; simp [push, move]

lemma push_mul (a b : B) (v : Lamp) : push (a*b) v = push a (push b v) := by
  ext x
  simp [push, move, sub_add_eq_sub_sub]

instance : Group B where
  mul_assoc a b c := by
    apply B.ext
    · simp [add_assoc]
    · funext k; simp [add_assoc, sub_add_eq_sub_sub]
    · simp [push_mul, push_add, add_assoc]
  one_mul a := by apply B.ext <;> simp [funext_iff]
  mul_one a := by apply B.ext <;> simp [funext_iff]
  inv_mul_cancel a := by
    apply B.ext
    · change -a.h + a.h = 0
      simp
    · funext k
      change -a.y (a.h+k) + a.y (k - -a.h) = 0
      simp [add_comm]
    · ext x
      change (-Finsupp.equivMapDomain (move a).symm a.v + push a⁻¹ a.v) x = 0
      have hm : (move a⁻¹).symm x = move a x := by
        change (x.1 - -a.h, x.2 - -a.y (a.h+x.1)) = (a.h+x.1, a.y (a.h+x.1) + x.2)
        simp [add_comm]
      simp only [Finsupp.add_apply, Finsupp.neg_apply, push, Finsupp.equivMapDomain_apply,
        Equiv.symm_symm, hm, neg_add_cancel]

-- A binary lamp sees another lamp at a prescribed distance behind it.
def back (i : ℕ) (x : X) : X := (x.1, x.2 - gap i)
def emb (i : ℕ) := algebraMap (ZMod 2) (E i)
def pair (i : ℕ) (v w : Lamp) : E i :=
  w.sum fun x c => wt i x.1 * emb i (v (back i x)) * emb i c

@[simp] lemma pair_zero (i : ℕ) (v : Lamp) : pair i v 0 = 0 := by simp [pair]
@[simp] lemma zero_pair (i : ℕ) (v : Lamp) : pair i 0 v = 0 := by simp [pair]
lemma pair_add (i : ℕ) (v w u : Lamp) : pair i v (w+u) = pair i v w + pair i v u := by
  unfold pair
  apply Finsupp.sum_add_index' <;> intros <;> simp [mul_add]
lemma add_pair (i : ℕ) (v w u : Lamp) : pair i (v+w) u = pair i v u + pair i w u := by
  simp [pair, Finsupp.sum, mul_add, add_mul, Finset.sum_add_distrib]
lemma pair_move (i : ℕ) (a : B) (v w : Lamp) :
    pair i (push a v) (push a w) = wt i a.h * pair i v w := by
  have he (x : X) : (move a).symm (back i (move a x)) = back i x := by
    simp [move, back]
    omega
  unfold pair push
  rw [Finsupp.sum_equivMapDomain]
  simp only [Finsupp.equivMapDomain_apply, he]
  unfold Finsupp.sum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change wt i (a.h+x.1) * _ * _ = _
  rw [wt_add]
  ring


abbrev Factors (_ : Bool) := B
abbrev Q := Monoid.CoprodI Factors
def incl (l : Bool) : B →* Q := Monoid.CoprodI.of (M := Factors) (i := l)
def foldQ : Q →* B := Monoid.CoprodI.lift fun _ => MonoidHom.id _
@[simp] lemma fold_incl (l : Bool) (b : B) : foldQ (incl l b) = b :=
  Monoid.CoprodI.lift_of (M := Factors) (i := l) (fun _ => MonoidHom.id B) b

structure W where
  q : Q
  z : V

def pos (a : W) := foldQ a.q

lemma W.ext {a b : W} (q : a.q = b.q) (z : ∀ i, a.z i = b.z i) : a = b := by
  have := funext z
  cases a; cases b; congr

instance : One W := ⟨⟨1,0⟩⟩
instance : Mul W := ⟨fun a b => ⟨a.q * b.q, fun i =>
  a.z i + wt i (pos a).h * b.z i + pair i (pos a).v (push (pos a) (pos b).v)⟩⟩
@[simp] lemma wq (a b : W) : (a*b).q = a.q*b.q := rfl
@[simp] lemma w1q : (1 : W).q = 1 := rfl
@[simp] lemma wpos (a b : W) : pos (a*b) = pos a * pos b := map_mul foldQ _ _
@[simp] lemma w1pos : pos 1 = 1 := map_one foldQ
lemma wz (a b : W) (i : ℕ) : (a*b).z i =
    a.z i + wt i (pos a).h * b.z i + pair i (pos a).v (push (pos a) (pos b).v) := rfl
@[simp] lemma w1z (i : ℕ) : (1 : W).z i = 0 := rfl

instance : Inv W := ⟨fun a => ⟨a.q⁻¹, fun i =>
  -(wt i (pos a)⁻¹.h * a.z i + pair i (pos a)⁻¹.v (push (pos a)⁻¹ (pos a).v))⟩⟩

@[simp] lemma wiq (a : W) : a⁻¹.q = a.q⁻¹ := rfl
@[simp] lemma wipos (a : W) : pos a⁻¹ = (pos a)⁻¹ := map_inv foldQ _
instance : Group W where
  mul_assoc a b c := by
    apply W.ext
    · simp [mul_assoc]
    intro i
    simp only [wz, wpos, bh, bv, push_add, push_mul, pair_add, add_pair,
      pair_move, wt_add]
    ring
  one_mul a := by apply W.ext <;> simp [wz]
  mul_one a := by apply W.ext <;> simp [wz]
  inv_mul_cancel a := by
    apply W.ext
    · simp
    intro i
    rw [wz, wipos, w1z, add_assoc]
    exact neg_add_cancel _

def pureV (v : V) : W := ⟨1,v⟩
@[simp] lemma pvq (v : V) : (pureV v).q = 1 := rfl
@[simp] lemma pvpos (v : V) : pos (pureV v) = 1 := map_one foldQ
@[simp] lemma pvz (v : V) (i : ℕ) : (pureV v).z i = v i := rfl
lemma pv_mul (v w : V) : pureV v * pureV w = pureV (v+w) := by
  apply W.ext <;> simp [wz]
lemma pv_rot (a : W) (v : V) :
    a * pureV v * a⁻¹ = pureV (fun i => wt i (pos a).h * v i) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply W.ext <;> simp [wz, add_comm]

def step (l : Bool) (b : B) : W := ⟨incl l b,0⟩
@[simp] lemma step_q (l : Bool) (b : B) : (step l b).q = incl l b := rfl
@[simp] lemma step_pos (l : Bool) (b : B) : pos (step l b) = b := fold_incl l b
@[simp] lemma step_z (l : Bool) (b : B) (i : ℕ) : (step l b).z i = 0 := rfl
@[simp] lemma step_one (l : Bool) : step l 1 = 1 := by apply W.ext <;> simp

def horiz (d : ℤ) : B := ⟨0, fun k => if k = 0 then d else 0, 0⟩
def vert (d : ℤ) : B := ⟨d,0,0⟩
def bulb (d : ℤ) : B := ⟨0,0,Finsupp.single (0,d) 1⟩

lemma hmul (d e : ℤ) : horiz d * horiz e = horiz (d+e) := by
  apply B.ext <;> simp [horiz, funext_iff]
  intro k; split <;> simp
lemma vmul (d e : ℤ) : vert d * vert e = vert (d+e) := by
  apply B.ext <;> simp [vert, funext_iff]
@[simp] lemma hzero : horiz 0 = 1 := by apply B.ext <;> simp [horiz, funext_iff]
@[simp] lemma vzero : vert 0 = 1 := rfl
lemma addSelf {R : Type} [Field R] [CharP R 2] (x : R) : x+x = 0 := by
  rw [← two_mul, show (2 : R) = 0 by simpa using CharP.cast_eq_zero R 2, zero_mul]
lemma bulb_mul (d e : ℤ) :
    bulb d * bulb e = ⟨0,0,Finsupp.single (0,d) 1 + Finsupp.single (0,e) 1⟩ := by
  apply B.ext <;> simp [bulb, funext_iff, push, move]
lemma bulb_sq (d : ℤ) : bulb d * bulb d = 1 := by
  rw [bulb_mul]
  apply B.ext
  · rfl
  · rfl
  · ext; simp only [b1v, Finsupp.add_apply, addSelf, Finsupp.zero_apply]
lemma pair_bulb (i : ℕ) (a : B) (d : ℤ) :
    pair i a.v (push a (bulb d).v) =
      wt i a.h * emb i (a.v (a.h, a.y a.h + d - gap i)) := by
  simp [pair, push, bulb, Finsupp.sum_single_index, move, back]
lemma pair_two (i : ℕ) (d e : ℤ) :
    pair i (bulb d).v (push (bulb d) (bulb e).v) =
      if d = e - gap i then 1 else 0 := by
  rw [pair_bulb]
  simp [bulb, Finsupp.single_apply, apply_ite]
lemma step_mul {a b : B} (l : Bool)
    (h : ∀ i, pair i a.v (push a b.v) = 0) :
    step l a * step l b = step l (a*b) := by
  apply W.ext <;> simp [wz, h]

lemma step_h (l : Bool) (d e : ℤ) :
    step l (horiz d) * step l (horiz e) = step l (horiz (d+e)) := by
  rw [step_mul, hmul]
  intro; simp [horiz]
lemma step_v (l : Bool) (d e : ℤ) :
    step l (vert d) * step l (vert e) = step l (vert (d+e)) := by
  rw [step_mul, vmul]
  intro; simp [vert]
lemma step_b (l : Bool) :
    step l (bulb 0) * step l (bulb 0) = 1 := by
  rw [step_mul, bulb_sq, step_one]
  intro i
  rw [pair_two, if_neg]
  have := gap_pos i
  omega

lemma bulb_shift (l : Bool) (d : ℤ) :
    step l (horiz d) * step l (bulb 0) * step l (horiz (-d)) = step l (bulb d) := by
  rw [step_mul l (a := horiz d) (b := bulb 0) (by intro; simp [horiz]),
      step_mul l (b := horiz (-d)) (by intro; simp [horiz])]
  congr 1
  apply B.ext
  · simp [horiz, bulb]
  · funext k
    simp [horiz, bulb]
    split <;> simp
  · simp [horiz, bulb, push, move]

def unitV (i : ℕ) : V := fun j => if i = j then 1 else 0
lemma bulb_comm (l : Bool) (i : ℕ) :
    let a := step l (bulb 0)
    let b := step l (bulb (gap i))
    a*b*(b*a)⁻¹ = pureV (unitV i) := by
  dsimp only
  rw [mul_inv_eq_iff_eq_mul]
  apply W.ext
  · simp only [wq, step_q, pvq, one_mul, ← map_mul, bulb_mul, add_comm]
  intro j
  have hi := gap_pos i
  have hj := gap_pos j
  have he : (0 : ℤ) = (gap i : ℤ) - gap j ↔ i = j := by
    rw [eq_comm, sub_eq_zero, Int.natCast_inj, gap_mono.injective.eq_iff]
  simp only [wz, pvpos, pvz, b1h, b1v, wt_zero, step_z, step_pos, zero_pair, pair_two,
    he, if_neg (show (gap i : ℤ) ≠ 0 - (gap j : ℤ) by omega), unitV, mul_zero,
    add_zero, zero_add]


section Balls
variable {U : Type} [Group U] [DecidableEq U] {s : Finset U} {x y : U} {m n : ℕ}

lemma joinPow (a : x ∈ s^m) (b : y ∈ s^n) : x*y ∈ s^(m+n) := by
  rw [pow_add]
  exact mul_mem_mul a b
lemma invPow (hi : ∀ a ∈ s, a⁻¹ ∈ s) (a : x ∈ s^n) : x⁻¹ ∈ s^n := by
  induction n generalizing x with
  | zero => simp at a; simp [a]
  | succ n ih =>
    rw [pow_succ] at a
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_mul.mp a
    rw [mul_inv_rev, pow_succ']
    exact mul_mem_mul (hi _ hv) (ih hu)

def generated (s : Finset U) (hi : ∀ a ∈ s, a⁻¹ ∈ s) : Subgroup U where
  carrier := {x | ∃ n : ℕ, x ∈ s^n}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m+n, joinPow hm hn⟩
  inv_mem' := by rintro _ ⟨n,h⟩; exact ⟨n, invPow hi h⟩

abbrev graph (s : Finset U) := SimpleGraph.mulCayley (s : Set U)
abbrev d (s : Finset U) := (graph s).dist

lemma fromPow (a : x⁻¹*y ∈ s^n) : (graph s).Reachable x y ∧ d s x y ≤ n := by
  induction n generalizing x with
  | zero =>
    have : x = y := inv_mul_eq_one.mp (by simpa using a)
    subst y
    exact ⟨.rfl, by simp [d]⟩
  | succ n ih =>
    rw [pow_succ'] at a
    obtain ⟨u, hu, v, hv, he⟩ := mem_mul.mp a
    have hv' : (x*u)⁻¹*y ∈ s^n := by
      rwa [mul_inv_rev, mul_assoc, ← he, inv_mul_cancel_left]
    obtain ⟨hr, hl⟩ := ih hv'
    by_cases hx : x = x*u
    · rw [← hx] at hr hl
      exact ⟨hr, by omega⟩
    have ha : (graph s).Adj x (x*u) :=
      (SimpleGraph.mulCayley_adj ..).mpr ⟨hx, Or.inl (by simpa using hu)⟩
    refine ⟨ha.reachable.trans hr, ?_⟩
    have ht := ha.reachable.dist_triangle_left y
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr ha] at ht
    exact ht.trans (by rw [add_comm]; exact Nat.add_le_add_right hl 1)

lemma walkPow (hs : ∀ a ∈ s, a⁻¹ ∈ s) (p : (graph s).Walk x y) :
    x⁻¹*y ∈ s^p.length := by
  induction p with
  | nil => simp
  | @cons a b c e p ih =>
    have hab : a⁻¹*b ∈ s := by
      rcases ((SimpleGraph.mulCayley_adj ..).mp e).2 with h|h
      · exact h
      · simpa using hs _ h
    rw [SimpleGraph.Walk.length_cons, pow_succ']
    simpa using mul_mem_mul hab ih

omit [DecidableEq U] in
lemma d_left (hc : (graph s).Connected) (u x y : U) :
    d s (u*x) (u*y) = d s x y := by
  have aux (a b c : U) : d s (a*b) (a*c) ≤ d s b c := by
    obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist b c
    let f : graph s →g graph s :=
      ⟨(a*·), fun {_ _} e => (SimpleGraph.mulCayley_adj_mul_iff_right).2 e⟩
    exact (SimpleGraph.dist_le (p.map f)).trans (by simp [hp, d])
  exact le_antisymm (aux u x y) (by simpa using aux u⁻¹ (u*x) (u*y))
omit [DecidableEq U] in
lemma d_rel (hc : (graph s).Connected) (x y : U) :
    d s 1 (x⁻¹*y) = d s x y := by simpa using d_left hc x⁻¹ x y

lemma finiteLen (hc : (graph s).Connected) (n : ℕ) :
    {x | d s 1 x ≤ n}.Finite := by
  let t := insert 1 (s ∪ s⁻¹)
  have ht : ∀ a ∈ t, a⁻¹ ∈ t := by
    intro a ha
    simp [t, mem_inv'] at ha ⊢
    tauto
  have aux {a b : U} (p : (graph s).Walk a b) : a⁻¹*b ∈ t^p.length := by
    induction p with
    | nil => simp
    | @cons a b c e p ih =>
      have hab : a⁻¹*b ∈ t := by
        rcases ((SimpleGraph.mulCayley_adj ..).mp e).2 with h|h
        · exact mem_insert_of_mem (mem_union_left _ h)
        · simpa using ht (b⁻¹*a) (mem_insert_of_mem (mem_union_left _ h))
      rw [SimpleGraph.Walk.length_cons, pow_succ']
      simpa using mul_mem_mul hab ih
  refine (t^n).finite_toSet.subset ?_
  intro x hx
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist 1 x
  have h := aux p
  rw [inv_one, one_mul, hp] at h
  exact pow_subset_pow_right (mem_insert_self ..) hx h

end Balls


def basic : Finset B := {1, horiz 1, horiz (-1), vert 1, vert (-1), bulb 0}
def letters : Finset W := (univ ×ˢ basic).image fun a : Bool × B => step a.1 a.2
lemma letter {x : W} : x ∈ letters ↔ ∃ l b, b ∈ basic ∧ step l b = x := by
  simp [letters]
lemma basic_mem {b : B} : b ∈ basic ↔
    b = 1 ∨ b = horiz 1 ∨ b = horiz (-1) ∨ b = vert 1 ∨ b = vert (-1) ∨ b = bulb 0 := by
  simp [basic]
lemma letter_one : 1 ∈ letters := letter.mpr ⟨true,1,by simp [basic],step_one _⟩
lemma letter_inv : ∀ a ∈ letters, a⁻¹ ∈ letters := by
  intro a ha
  obtain ⟨l,b,hb,rfl⟩ := letter.mp ha
  rcases basic_mem.mp hb with rfl|rfl|rfl|rfl|rfl|rfl
  · simpa using letter_one
  · exact letter.mpr ⟨l,horiz (-1),by simp [basic],by rw [eq_inv_iff_mul_eq_one, step_h]; simp⟩
  · exact letter.mpr ⟨l,horiz 1,by simp [basic],by rw [eq_inv_iff_mul_eq_one, step_h]; simp⟩
  · exact letter.mpr ⟨l,vert (-1),by simp [basic],by rw [eq_inv_iff_mul_eq_one, step_v]; simp⟩
  · exact letter.mpr ⟨l,vert 1,by simp [basic],by rw [eq_inv_iff_mul_eq_one, step_v]; simp⟩
  · exact letter.mpr ⟨l,bulb 0,by simp [basic],eq_inv_iff_mul_eq_one.mpr (step_b l)⟩

def gen := generated letters letter_inv
abbrev G := ↥gen
def S : Finset G := letters.preimage gen.subtype gen.subtype_injective.injOn
lemma memS (x : G) : x ∈ S ↔ x.val ∈ letters := mem_preimage
lemma S1 : 1 ∈ S := (memS _).mpr letter_one
lemma Sinv : ∀ x ∈ S, x⁻¹ ∈ S := fun _ h => (memS _).mpr (letter_inv _ ((memS _).mp h))
lemma inGen {x : W} {n : ℕ} (h : x ∈ letters ^ n) : x ∈ gen := ⟨n,h⟩
lemma imS : S.image gen.subtype = letters := by
  ext x
  rw [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (memS y).mp hy
  · intro hx
    exact ⟨⟨x,inGen (n := 1) (by simpa using hx)⟩, (memS _).mpr hx, rfl⟩
lemma memSpow {x : G} {n : ℕ} : x ∈ S^n ↔ x.val ∈ letters^n := by
  rw [← imS, ← Finset.image_pow]
  constructor
  · exact fun h => Finset.mem_image_of_mem _ h
  intro h
  obtain ⟨y,hy,he⟩ := mem_image.mp h
  rwa [← gen.subtype_injective (show gen.subtype y = gen.subtype x from he)]

lemma conn : (graph S).Connected := by
  refine SimpleGraph.Connected.mk (fun x y => ?_)
  obtain ⟨n,hn⟩ := (x⁻¹*y).property
  exact (fromPow (s := S) (n := n) (memSpow.mpr hn)).1

abbrev D := d S
lemma ball {x y : G} {n : ℕ} : D x y ≤ n ↔ x⁻¹*y ∈ S^n := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
    exact pow_subset_pow_right S1 (hp.trans_le h) (walkPow Sinv p)
  exact fun h => (fromPow h).2
lemma ball1 {x : G} {n : ℕ} : D 1 x ≤ n ↔ x.val ∈ letters^n := by
  rw [ball, inv_one, one_mul, memSpow]
def pr : G →* Q where
  toFun x := x.val.q
  map_mul' _ _ := rfl
  map_one' := rfl
def coord (x : G) := x.val.z
lemma isPure {x : G} (h : pr x = 1) : x.val = pureV (coord x) :=
  W.ext h fun _ => rfl
lemma pure_inj {x y : G} (hx : pr x = 1) (hy : pr y = 1)
    (hc : ∀ i, coord x i = coord y i) : x = y :=
  Subtype.ext (W.ext (hx.trans hy.symm) hc)


-- Keep a separate travel budget for each row. An increment in coordinate
-- i requires at least gap i units already spent on this particular row.
structure Budget (a : W) (n : ℕ) (c : ℤ → ℕ) : Prop where
  low : -(n : ℤ) ≤ (pos a).h
  high : (pos a).h ≤ n
  cost : ∀ s : Finset ℤ, ∑ k ∈ s, c k ≤ n
  lit : ∀ k x : ℤ, (pos a).v (k,x) ≠ 0 → (pos a).y k - x ≤ c k

def Trace (i : ℕ) (a : W) (n : ℕ) (c : ℤ → ℕ) (u : Finset ℤ) : Prop :=
  a.z i = ∑ k ∈ u, wt i k ∧ ∀ k ∈ u, -(n : ℤ) ≤ k ∧ k ≤ n ∧ gap i ≤ c k

variable {a : W} {n i : ℕ} {c : ℤ → ℕ} {u : Finset ℤ}

lemma Trace.inc {b : W} {c' : ℤ → ℕ} (h : Trace i a n c u)
    (hz : b.z i = a.z i) (hc : ∀ k, c k ≤ c' k) : Trace i b (n+1) c' u := by
  refine ⟨hz.trans h.1, ?_⟩
  intro k hk
  obtain ⟨h1,h2,h3⟩ := h.2 k hk
  exact ⟨by omega, by omega, h3.trans (hc k)⟩

lemma shiftRow (l : Bool) (e : ℤ) (he : e ≤ 1)
    (h : Budget a n c) (t : Trace i a n c u) :
    ∃ c' u', Budget (a * step l (horiz e)) (n+1) c' ∧
      Trace i (a * step l (horiz e)) (n+1) c' u' := by
  let c' (k : ℤ) := c k + if k = (pos a).h then 1 else 0
  refine ⟨c',u,⟨?_,?_,?_,?_⟩, t.inc (by simp [wz, horiz]) (fun k => Nat.le_add_right ..)⟩
  · simp [horiz]; have := h.low; omega
  · simp [horiz]; have := h.high; omega
  · intro s
    unfold c'
    rw [sum_add_distrib, sum_ite_eq']
    have := h.cost s
    split <;> omega
  · intro k x
    simp [horiz, c']
    intro hk
    have := h.lit k x hk
    by_cases heq : k = (pos a).h
    · simp [heq] at this ⊢
      omega
    · simp [heq, sub_eq_zero]
      omega

lemma shiftCol (l : Bool) (e : ℤ) (h1 : -1 ≤ e) (h2 : e ≤ 1)
    (h : Budget a n c) (t : Trace i a n c u) :
    ∃ c' u', Budget (a * step l (vert e)) (n+1) c' ∧
      Trace i (a * step l (vert e)) (n+1) c' u' := by
  refine ⟨c,u,⟨?_,?_,fun s => (h.cost s).trans (by omega),?_⟩,
    t.inc (by simp [wz, vert]) (fun k => le_rfl)⟩
  · simp [vert]; have := h.low; omega
  · simp [vert]; have := h.high; omega
  · simpa [vert] using h.lit


lemma flipLamp (l : Bool) (h : Budget a n c) (t : Trace i a n c u) :
    ∃ c' u', Budget (a * step l (bulb 0)) (n+1) c' ∧
      Trace i (a * step l (bulb 0)) (n+1) c' u' := by
  let k := (pos a).h
  let x := (pos a).y k
  have hb : Budget (a * step l (bulb 0)) (n+1) c := by
    refine ⟨?_,?_,fun s => (h.cost s).trans (by omega),?_⟩
    · simp [bulb]; have := h.low; omega
    · simp [bulb]; have := h.high; omega
    · intro r y hl
      by_cases eq : (k,x) = (r,y)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simp [bulb,x]
      · rw [show (pos (a * step l (bulb 0))).y r = (pos a).y r by simp [bulb]]
        apply h.lit r y
        simpa [bulb, push, move, Finsupp.single_apply, show
          ¬((pos a).h = r ∧ (pos a).y (pos a).h = y) from fun he => eq (Prod.ext he.1 he.2)] using hl
  have hz : (a * step l (bulb 0)).z i =
      a.z i + wt i k * emb i ((pos a).v (k,x-gap i)) := by
    simp [wz,pair_bulb,k,x]
  by_cases hv : (pos a).v (k,x-gap i) = 0
  · exact ⟨c,u,hb,t.inc (by rw [hz,hv]; simp) (fun _ => le_rfl)⟩
  have hc : gap i ≤ c k := by
    have ht : x - (x-gap i) ≤ c k := h.lit _ _ hv
    omega
  have hv1 : (pos a).v (k,x-gap i) = 1 :=
    (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _ hv
  rw [hv1,map_one,mul_one,t.1] at hz
  have hu := (t.inc (b := a) (c' := c) rfl fun _ => le_rfl).2
  by_cases hk : k ∈ u
  · refine ⟨c,u.erase k,hb,?_,fun r hr => hu r (mem_of_mem_erase hr)⟩
    rw [hz, ← Finset.sum_erase_add _ _ hk, add_assoc, addSelf, add_zero]
  · refine ⟨c,insert k u,hb,?_,?_⟩
    · rw [hz,sum_insert hk,add_comm]
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · have hl := h.low
      have hh := h.high
      exact ⟨by omega, by omega, hc⟩
    exact hu r hr


lemma traced (i : ℕ) (ha : a ∈ letters^n) :
    ∃ c u, Budget a n c ∧ Trace i a n c u := by
  induction n generalizing a with
  | zero =>
    simp at ha
    subst a
    refine ⟨0,∅,⟨?_,?_,?_,?_⟩,?_,?_⟩ <;> simp
  | succ n ih =>
    rw [pow_succ] at ha
    obtain ⟨w,hw,b0,hb0,rfl⟩ := mem_mul.mp ha
    obtain ⟨l,b,hb,rfl⟩ := letter.mp hb0
    obtain ⟨c,u,h,t⟩ := ih hw
    rcases basic_mem.mp hb with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [← hzero]
      exact shiftRow l 0 (by decide) h t
    · exact shiftRow l 1 (by decide) h t
    · exact shiftRow l (-1) (by decide) h t
    · exact shiftCol l 1 (by decide) (by decide) h t
    · exact shiftCol l (-1) (by decide) (by decide) h t
    · exact flipLamp l h t

lemma sparse (i : ℕ) (ha : a ∈ letters^n) : ∃ u : Finset ℤ,
    a.z i = ∑ k ∈ u, wt i k ∧ u ⊆ Icc (-(n : ℤ)) n ∧ u.card * gap i ≤ n := by
  obtain ⟨c,u,h,t⟩ := traced i ha
  refine ⟨u,t.1,fun k hk => mem_Icc.mpr ⟨(t.2 k hk).1,(t.2 k hk).2.1⟩,?_⟩
  calc
    _ = ∑ _k ∈ u, gap i := by simp
    _ ≤ ∑ k ∈ u, c k := sum_le_sum fun k hk => (t.2 k hk).2.2
    _ ≤ n := h.cost u

lemma vanish (ha : a ∈ letters^n) (hi : n < gap i) : a.z i = 0 := by
  obtain ⟨u,hu,_,hc⟩ := sparse i ha
  have : u.card < 1 := Nat.lt_of_mul_lt_mul_right (hc.trans_lt (by simpa))
  rw [hu, card_eq_zero.mp (show u.card = 0 by omega), sum_empty]


-- A fibre counting lemma, used both inside the kernel and in the tree.
lemma countBy {U T : Type} [DecidableEq T] (s : Finset U) (f : U → T)
    (b : ℕ) (h : ∀ y, (s.filter fun x => f x = y).card ≤ b) :
    s.card ≤ (s.image f).card * b := by
  calc
    _ = ∑ y ∈ s.image f, (s.filter fun x => f x = y).card := card_eq_sum_card_image f s
    _ ≤ ∑ _y ∈ s.image f, b := sum_le_sum fun y _ => h y
    _ = _ := by simp

lemma lowerCount (i : ℕ) (s : Finset G) (hs : ∀ x ∈ s, pr x = 1)
    (he : ∀ x ∈ s, ∀ y ∈ s, ∀ j, i ≤ j → coord x j = coord y j) :
    s.card ≤ 2 ^ scale i := by
  induction i generalizing s with
  | zero =>
    apply le_trans (b := 1) _ (Nat.one_le_pow _ _ (by decide))
    apply card_le_one.mpr
    exact fun x hx y hy => pure_inj (hs _ hx) (hs _ hy)
      (fun j => he x hx y hy j (Nat.zero_le _))
  | succ i ih =>
    have hf (y : E i) : (s.filter fun x => coord x i = y).card ≤ 2^scale i := by
      apply ih _ (fun x hx => hs x (mem_filter.mp hx).1)
      intro x hx w hw j hj
      obtain ⟨hx,ex⟩ := mem_filter.mp hx
      obtain ⟨hw,ew⟩ := mem_filter.mp hw
      rcases eq_or_lt_of_le hj with rfl|hlt
      · exact ex.trans ew.symm
      exact he x hx w hw j hlt
    apply (countBy s (fun x => coord x i) _ hf).trans
    have hu := card_le_univ (s.image fun x => coord x i)
    rw [ecard] at hu
    apply (Nat.mul_le_mul_right _ hu).trans
    rw [← pow_add, scale_next]
    apply Nat.pow_le_pow_right (by decide)
    unfold deg
    nlinarith [scale_lt i, gap_pos i]

lemma sumWords {T : Type} [AddCommMonoid T] [DecidableEq T] (s : Finset T)
    (f : ℤ → T) (u : Finset ℤ) (h : ∀ k ∈ u, f k ∈ s) :
    ∑ k ∈ u, f k ∈ u.card • s := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert k u hk ih =>
    rw [sum_insert hk, card_insert_of_notMem hk, succ_nsmul, add_comm (f k)]
    exact add_mem_add (ih fun r hr => h _ (mem_insert_of_mem hr)) (h _ (mem_insert_self ..))

lemma topCount (s : Finset G) (hs : ∀ x ∈ s, x.val ∈ letters^n) (i : ℕ) :
    (s.image fun x => coord x i).card ≤ 2 ^ ((3*scale i + 2) * (n / gap i)) := by
  let m := n / gap i
  by_cases h : gap i ^ 3 ≤ n
  · apply (card_le_univ _).trans
    rw [ecard]
    apply Nat.pow_le_pow_right (by decide)
    have h1 : deg i ≤ m := (Nat.le_div_iff_mul_le (gap_pos i)).mpr (by
      rw [deg, ← pow_succ]; exact h)
    exact h1.trans (Nat.le_mul_of_pos_left _ (by omega))
  let t := insert (0 : E i) ((Icc (-(n : ℤ)) n).image (wt i))
  have hsub : (s.image fun x => coord x i) ⊆ m • t := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨u,hv,hu,hc⟩ := sparse i (hs x hx)
    have hm : u.card ≤ m := (Nat.le_div_iff_mul_le (gap_pos i)).mpr hc
    change x.val.z i ∈ _
    rw [hv]
    exact Finset.nsmul_subset_nsmul_right (mem_insert_self ..) hm
      (sumWords t (wt i) u (fun k hk => mem_insert_of_mem (mem_image_of_mem _ (hu hk))))
  apply (card_le_card hsub).trans
  apply Finset.card_nsmul_le.trans
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  have ht : t.card ≤ 2*n+2 := by
    apply (card_insert_le ..).trans
    apply (Nat.add_le_add_right card_image_le _).trans
    rw [Int.card_Icc]
    omega
  apply ht.trans
  rw [pow_add, mul_comm 3, pow_mul, ← show gap i = 2 ^ scale i from rfl]
  omega

lemma selectGap (j n : ℕ) (hj : gap j ≤ n) :
    ∃ i, j ≤ i ∧ gap i ≤ n ∧ n < gap (i+1) := by
  let s := (range (n+1)).filter (fun i => gap i ≤ n)
  have hj' : j ∈ s := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((gap_mono.id_le j).trans hj)),hj⟩
  have hs : s.Nonempty := ⟨j,hj'⟩
  let i := s.max' hs
  refine ⟨i, le_max' _ _ hj', (mem_filter.mp (max'_mem s hs)).2, ?_⟩
  by_contra! h
  have hm : i+1 ∈ s := mem_filter.mpr ⟨mem_range.mpr
    (Nat.lt_succ_of_le ((gap_mono.id_le _).trans h)),h⟩
  exact (Nat.not_succ_le_self i) (le_max' _ _ hm)


lemma sq_pow {p : ℕ} (hp : 4 ≤ p) : p^2 ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2 p]
    nlinarith

lemma kernelCount {K n : ℕ} (hK : 0 < K) (hn : gap (24*K) ≤ n)
    (s : Finset G) (hs : ∀ x ∈ s, pr x = 1 ∧ D 1 x ≤ 2*K*n) : s.card ≤ 2^n := by
  let r := 2*K*n
  obtain ⟨i,hp,hi,hi'⟩ := selectGap (24*K) r
    (hn.trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb (x) (hx : x ∈ s) : x.val ∈ letters^r := ball1.mp (hs x hx).2
  have hf (v : E i) : (s.filter fun x => coord x i = v).card ≤ 2^scale i := by
    apply lowerCount _ _ (fun x hx => (hs x (mem_filter.mp hx).1).1)
    intro x hx y hy j hj
    obtain ⟨hx,ex⟩ := mem_filter.mp hx
    obtain ⟨hy,ey⟩ := mem_filter.mp hy
    rcases eq_or_lt_of_le hj with rfl|hlt
    · exact ex.trans ey.symm
    have hr := hi'.trans_le (gap_mono.monotone hlt)
    exact (vanish (hb _ hx) hr).trans (vanish (hb _ hy) hr).symm
  apply (countBy s (fun x => coord x i) _ hf).trans
  apply (Nat.mul_le_mul_right _ (topCount s hb i)).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  let u := r / gap i
  have hu : 1 ≤ u := (Nat.le_div_iff_mul_le (gap_pos i)).mpr (by simpa using hi)
  have hpi : i ≤ scale i := scale_mono.id_le i
  have hgap : 2*K*(4*scale i+2) ≤ gap i := by
    apply le_trans _ (sq_pow (scale_lb i))
    nlinarith [Nat.mul_le_mul_right (scale i) (hp.trans hpi)]
  have htot : 2*K*((4*scale i+2)*u) ≤ 2*K*n := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right u hgap).trans (Nat.mul_div_le r (gap i))
  have htot' := Nat.le_of_mul_le_mul_left htot (show 0 < 2*K by omega)
  change (3*scale i+2)*u + scale i ≤ n
  nlinarith [Nat.mul_le_mul_left (scale i) hu]


-- Short words for the elementary vectors, and for the earlier coordinates.
lemma basicStep (l : Bool) {b : B} (hb : b ∈ basic) : step l b ∈ letters :=
  letter.mpr ⟨l,b,hb,rfl⟩

lemma horizWord (m : ℕ) : step true (horiz m) ∈ letters^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← step_h, pow_succ]
    exact mul_mem_mul ih (basicStep _ (by simp [basic]))

lemma vertWord (m : ℕ) : step true (vert m) ∈ letters^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, ← step_v, pow_succ]
    exact mul_mem_mul ih (basicStep _ (by simp [basic]))

lemma unitWord (i : ℕ) : pureV (unitV i) ∈ letters^(4*gap i+4) := by
  have ha : step true (bulb 0) ∈ letters := basicStep _ (by simp [basic])
  have hm := horizWord (gap i)
  have hi := invPow letter_inv hm
  have he : step true (horiz (-(gap i : ℤ))) = (step true (horiz (gap i)))⁻¹ := by
    rw [eq_inv_iff_mul_eq_one,step_h]; simp
  have hb : step true (bulb (gap i)) ∈ letters^(gap i+1+gap i) := by
    rw [← bulb_shift, he]
    apply joinPow _ hi
    rw [pow_succ]; exact mul_mem_mul hm ha
  have ha' : step true (bulb 0) ∈ letters^1 := by simpa using ha
  have h := joinPow (joinPow ha' hb) (invPow letter_inv (joinPow hb ha'))
  rw [bulb_comm, show 1 + (gap i+1+gap i) + (gap i+1+gap i+1) = 4*gap i+4 by omega] at h
  exact h

def rot (k : ℤ) (v : V) : V := fun i => wt i k * v i
lemma rotWord (k i : ℕ) :
    pureV (rot k (unitV i)) ∈ letters^(k + (4*gap i+4) + k) := by
  have hk := vertWord k
  have h := joinPow (joinPow hk (unitWord i)) (invPow letter_inv hk)
  rw [pv_rot, step_pos] at h
  exact h

def Below (i : ℕ) (v : V) := ∀ j, i ≤ j → v j = 0

lemma next_large (i : ℕ) : gap i + (2^deg i + (4*gap i+4) + 2^deg i) ≤ gap (i+1) := by
  have h1 : 5*gap i + 4 ≤ deg i := by unfold deg; nlinarith [gap_lb i]
  have h2 : deg i < 2^deg i := Nat.lt_two_pow_self
  have he : gap (i+1) = 2^deg i * 2^deg i := by
    change 2 ^ scale (i+1) = _
    rw [scale_next, two_mul, pow_add]
  rw [he]
  nlinarith

lemma lowerWord (i : ℕ) (v : V) (h : Below i v) : pureV v ∈ letters^gap i := by
  induction i generalizing v with
  | zero =>
    have he : v = 0 := funext fun j => h j (Nat.zero_le _)
    rw [he]
    exact one_mem_pow letter_one
  | succ i ih =>
    by_cases hv : v i = 0
    · apply pow_subset_pow_right letter_one (gap_mono.monotone (Nat.le_succ i))
      apply ih
      intro j hj
      rcases eq_or_lt_of_le hj with rfl|hlt
      · exact hv
      exact h j hlt
    obtain ⟨k,hk,he⟩ := wt_onto _ hv
    let w := rot k (unitV i)
    have hw : Below i (v-w) := by
      intro j hj
      rcases eq_or_lt_of_le hj with rfl|hlt
      · simp [w,rot,unitV,he]
      · simp [w,rot,unitV,hlt.ne,h j hlt]
    have hm := joinPow (ih (v-w) hw) (rotWord k i)
    change pureV (v-w) * pureV w ∈ _ at hm
    rw [pv_mul, sub_add_cancel] at hm
    exact pow_subset_pow_right letter_one (by have := next_large i; omega) hm

def axis (i : ℕ) : G := ⟨_,inGen (unitWord i)⟩
def liftHeight (k : ℕ) : G := ⟨_,inGen (vertWord k)⟩

lemma conj_coord {x : G} (hx : pr x = 1) (a : G) :
    (a*x*a⁻¹).val = pureV (rot (pos a.val).h (coord x)) := by
  change a.val * x.val * a.val⁻¹ = _
  rw [isPure hx, pv_rot]
  rfl

lemma manyFC : {c : ConjClasses G | c.carrier.Finite}.Infinite := by
  let f (i : ℕ) := ConjClasses.mk (axis i)
  have hi : Function.Injective f := by
    intro i j hij
    obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hij)
    have hc := conj_coord (x := axis i) rfl a
    rw [ha] at hc
    have he := congrArg (fun w : W => w.z i) hc
    change unitV j i = wt i (pos a.val).h * unitV i i at he
    by_contra h
    simp [unitV,Ne.symm h] at he
    exact wt_ne _ _ he.symm
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨i,rfl⟩
  change (conjugatesOf (axis i)).Finite
  apply (finiteLen conn (gap (i+1))).subset
  intro y hy
  obtain ⟨a,rfl⟩ := isConj_iff.mp hy
  change D 1 (a * axis i * a⁻¹) ≤ gap (i+1)
  rw [ball1, conj_coord (x := axis i) rfl]
  apply lowerWord
  intro j hj
  change wt j _ * unitV i j = 0
  simp [unitV,show i ≠ j by omega]


lemma rotate_to {x : G} (hx : pr x = 1) {i : ℕ} (h : coord x i ≠ 0)
    (v : E i) (hv : v ≠ 0) : ∃ a : G, coord (a*x*a⁻¹) i = v := by
  obtain ⟨k,_,he⟩ := wt_onto (v / coord x i) (div_ne_zero hv h)
  refine ⟨liftHeight k, ?_⟩
  unfold coord
  rw [conj_coord hx, pvz]
  change wt i (pos (step true (vert k))).h * coord x i = v
  rw [step_pos]
  exact (div_eq_iff h).mp he.symm |>.symm

lemma largeOrbit {x : G} (hx : pr x = 1) {i : ℕ} (h : coord x i ≠ 0)
    {M : ℕ} (hm : ∀ a : G, D 1 (a*x*a⁻¹) ≤ M) : deg i ≤ S.card*M+1 := by
  let t := (S^M).image fun y => coord y i
  have he : (univ : Finset (E i)) ⊆ insert 0 t := by
    intro v _
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨a,ha⟩ := rotate_to hx h v hv
    have hm' := ball.mp (hm a)
    rw [inv_one,one_mul] at hm'
    exact mem_insert_of_mem (mem_image.mpr ⟨_,hm',ha⟩)
  have hu := (card_le_card he).trans (card_insert_le ..)
  rw [card_univ,ecard] at hu
  have ht : t.card ≤ 2^(S.card*M) := by
    apply card_image_le.trans
    apply card_pow_le.trans
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_succ 2 (S.card*M)]
  have hpos : 0 < 2^(S.card*M) := by positivity
  omega

lemma smallOrbit {x : G} (hx : pr x = 1) {i : ℕ} (h : coord x i ≠ 0)
    (hb : Below (i+1) (coord x)) : ∃ a : G, D 1 (a*x*a⁻¹) ≤ 6*gap i := by
  obtain ⟨a,ha⟩ := rotate_to hx h 1 one_ne_zero
  let y := a*x*a⁻¹
  have hy : pr y = 1 := by simp [y,hx]
  have hw : Below i (coord y - unitV i) := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl|hlt
    · simp [y,unitV,ha]
    have he : coord y j = 0 := by
      change (a*x*a⁻¹).val.z j = 0
      rw [conj_coord hx,pvz]
      simp [rot,hb j hlt]
    simp [he, unitV,hlt.ne]
  have ht := joinPow (lowerWord _ _ hw) (unitWord i)
  rw [pv_mul, sub_add_cancel] at ht
  refine ⟨a, ball1.mpr ?_⟩
  rw [isPure hy]
  exact pow_subset_pow_right letter_one (by have := gap_lb i; omega) ht

lemma variationAux (x : G) (hx : pr x = 1) (i : ℕ) (hb : Below i (coord x))
    (M : ℕ) (hm : ∀ a : G, D 1 (a*x*a⁻¹) ≤ M) :
    ∃ a : G, D 1 (a*x*a⁻¹) ^ 2 ≤ 36*(S.card*M+1) := by
  induction i with
  | zero =>
    have he : x = 1 := pure_inj hx rfl fun j => hb j (Nat.zero_le _)
    exact ⟨1,by simp [he,D,d]⟩
  | succ i ih =>
    by_cases hi : coord x i = 0
    · apply ih
      intro j hj
      rcases eq_or_lt_of_le hj with rfl|hlt
      · exact hi
      exact hb j hlt
    obtain ⟨a,ha⟩ := smallOrbit hx hi hb
    refine ⟨a,(Nat.pow_le_pow_left ha 2).trans ?_⟩
    rw [mul_pow]
    exact Nat.mul_le_mul_left 36 (largeOrbit hx hi hm)

lemma below_length (x : G) {n : ℕ} (h : D 1 x ≤ n) : Below (n+1) (coord x) := by
  intro j hj
  exact vanish (ball1.mp h) (lt_of_lt_of_le hj (gap_mono.id_le j))

lemma variation (x : G) (hx : pr x = 1) (M : ℕ) (hm : ∀ a : G, D 1 (a*x*a⁻¹) ≤ M) :
    ∃ a : G, D 1 (a*x*a⁻¹) ^ 2 ≤ 36*(S.card*M+1) :=
  variationAux x hx _ (below_length x le_rfl) M hm


-- Branching in Q. Use the normal form of the inverse, so a step on
-- the right updates only the head. The last index separates branches.
open Monoid.CoprodI
abbrev Symb := Σ l, Factors l
def revQ (q : Q) : List Symb := (Word.equiv q⁻¹).toList
def lab (w : List Symb) := w.getLast?.map Sigma.fst
def first (w : List Symb) := w.head?.map Sigma.fst
@[simp] lemma rev1 : revQ 1 = [] := by
  unfold revQ
  rw [inv_one]
  change ((1 : Q) • (Word.empty : Word Factors)).toList = []
  rw [one_smul]
  rfl
lemma rev_inj : Function.Injective revQ := by
  intro a b h
  exact inv_injective (Word.equiv.injective (Word.ext h))
lemma rev_nil {q : Q} : revQ q = [] ↔ q = 1 :=
  ⟨fun h => rev_inj (h.trans rev1.symm), fun h => h ▸ rev1⟩

lemma rev_step (q : Q) (l : Bool) (b : B) :
    revQ (q * incl l b) = (incl l b⁻¹ • Word.equiv q⁻¹).toList := by
  unfold revQ
  rw [mul_inv_rev, ← map_inv]
  change ((incl l b⁻¹ * q⁻¹) • (Word.empty : Word Factors)).toList = _
  rw [mul_smul]
  rfl

lemma grow (q : Q) (l : Bool) (b : B) (hb : b ≠ 1)
    (hl : first (revQ q) ≠ some l) :
    revQ (q * incl l b) = ⟨l,b⁻¹⟩ :: revQ q := by
  rw [rev_step]
  have h : (Word.equiv q⁻¹).fstIdx ≠ some l := hl
  exact congrArg Word.toList
    (Word.cons_eq_smul (M := Factors) (i := l) (m := b⁻¹)
      (ls := Word.equiv q⁻¹) (h1 := h) (h2 := inv_ne_one.mpr hb)).symm

lemma edgeInfo (q : Q) (l : Bool) (b : B) :
    (revQ (q * incl l b)).length ≤ (revQ q).length + 1 ∧
    (q ≠ 1 → q * incl l b ≠ 1 → lab (revQ (q * incl l b)) = lab (revQ q)) := by
  simp only [ne_eq, ← rev_nil]
  rw [rev_step]
  let w := Word.equiv q⁻¹
  let p := Word.equivPair l w
  have ho : revQ q = (Word.rcons p).toList :=
    congrArg Word.toList ((Word.equivPair l).symm_apply_apply w).symm
  have hn : (incl l b⁻¹ • Word.equiv q⁻¹).toList =
      (Word.rcons {p with head := b⁻¹ * p.head}).toList := rfl
  rw [hn,ho]
  simp only [Word.rcons]
  split_ifs <;> simp only [Word.cons_toList] <;>
    cases ht : p.tail.toList <;> simp [lab]

lemma basic_proj {a : G} (ha : a ∈ S) : ∃ l b, pr a = incl l b := by
  obtain ⟨l,b,_,he⟩ := letter.mp ((memS _).mp ha)
  exact ⟨l,b,congrArg W.q he.symm⟩

def word (x : G) := revQ (pr x)
def side (x : G) := lab (word x)

lemma adjInfo {x y : G} (h : D x y ≤ 1) :
    (word y).length ≤ (word x).length + 1 ∧
    (pr x ≠ 1 → pr y ≠ 1 → side y = side x) := by
  have hs := ball.mp h
  rw [pow_one] at hs
  obtain ⟨l,b,he⟩ := basic_proj hs
  have hy : pr y = pr x * incl l b := by rw [← he,map_mul,map_inv,mul_inv_cancel_left]
  unfold side word
  rw [hy]
  exact edgeInfo _ _ _

lemma depth_le (x : G) : (word x).length ≤ D 1 x := by
  suffices aux : ∀ {a b : G} (p : (graph S).Walk a b),
      (word b).length ≤ (word a).length + p.length by
    obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist 1 x
    have h := aux p
    have h1 : word 1 = [] := by simp [word]
    rwa [h1,List.length_nil,zero_add,hp] at h
  intro a b p
  induction p with
  | nil => simp
  | cons e p ih =>
    have h := (adjInfo (SimpleGraph.dist_eq_one_iff_adj.mpr e).le).1
    rw [SimpleGraph.Walk.length_cons]
    omega

lemma crossing {x y : G} (hne : side x ≠ side y) :
    ∃ u : G, pr u = 1 ∧ D x u ≤ D x y := by
  obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x y
  change ∃ u : G, pr u = 1 ∧ D x u ≤ (graph S).dist x y
  rw [← hp]
  clear hp
  induction p with
  | nil => exact (hne rfl).elim
  | @cons a b c e p ih =>
    have h : D a b ≤ 1 := (SimpleGraph.dist_eq_one_iff_adj.mpr e).le
    rw [SimpleGraph.Walk.length_cons]
    by_cases ha : pr a = 1
    · exact ⟨a,ha,by simp [D,d]⟩
    by_cases hb : pr b = 1
    · exact ⟨b,hb,by omega⟩
    obtain ⟨u,hu,hd⟩ := ih (by rwa [(adjInfo h).2 ha hb])
    refine ⟨u,hu,(conn.dist_triangle (v := b)).trans ?_⟩
    exact (Nat.add_le_add h hd).trans (by omega)


abbrev Choice4 := Bool × Bool
def twig (a : Choice4) : B :=
  let e : ℤ := if a.2 then 1 else -1
  if a.1 then horiz e else vert e
def mark (b : B) := (b.h,b.y 0)
lemma twig_ne (a : Choice4) : twig a ≠ 1 := by
  have h : ∀ r : Choice4, mark (twig r) ≠ mark 1 := by decide
  exact fun he => h a (congrArg mark he)
lemma twig_inj : Function.Injective twig := by
  have h : ∀ r s : Choice4, mark (twig r) = mark (twig s) → r = s := by decide
  exact fun r s he => h r s (congrArg mark he)
lemma twig_mem (l : Bool) (a : Choice4) : step l (twig a) ∈ letters := by
  apply basicStep
  unfold twig
  split_ifs <;> simp [basic]
def twigG (l : Bool) (a : Choice4) : G :=
  ⟨_,inGen (n := 1) (by rw [pow_one]; exact twig_mem l a)⟩
def child (l : Bool) (p : G × Choice4) := p.1 * twigG l p.2
lemma child_dist (l : Bool) (x : G) (a : Choice4) : D x (child l (x,a)) ≤ 1 := by
  rw [ball, pow_one]
  change x⁻¹*(x*twigG l a) ∈ S
  rw [inv_mul_cancel_left]
  exact (memS _).mpr (twig_mem _ _)

lemma child_word {l : Bool} {x : G} (h : first (word x) ≠ some l) (a : Choice4) :
    word (child l (x,a)) = ⟨l,(twig a)⁻¹⟩ :: word x := by
  change revQ (pr (x * twigG l a)) = _
  rw [map_mul]
  exact grow _ _ _ (twig_ne a) h

structure Level (s : Finset G) (n : ℕ) (l : Bool) (z : Option Bool) : Prop where
  dist : ∀ x ∈ s, D 1 x ≤ n
  len : ∀ x ∈ s, (word x).length = n
  next : ∀ x ∈ s, first (word x) ≠ some l
  diff : ∀ x ∈ s, word x = [] → some l ≠ z
  away : ∀ x ∈ s, word x ≠ [] → side x ≠ z

lemma Level.sub {s t : Finset G} {n : ℕ} {l : Bool} {z : Option Bool}
    (h : Level s n l z) (ht : t ⊆ s) : Level t n l z :=
  ⟨fun x hx => h.dist x (ht hx), fun x hx => h.len x (ht hx),
   fun x hx => h.next x (ht hx), fun x hx => h.diff x (ht hx), fun x hx => h.away x (ht hx)⟩

def kids (s : Finset G) (l : Bool) := (s ×ˢ (univ : Finset Choice4)).image (child l)

lemma growLevel {s : Finset G} {n : ℕ} {l : Bool} {z : Option Bool}
    (h : Level s n l z) : Level (kids s l) (n+1) (!l) z ∧
      (kids s l).card = s.card*4 := by
  have mem (y : G) (hy : y ∈ kids s l) : ∃ x ∈ s, ∃ a, y = child l (x,a) := by
    obtain ⟨⟨x,a⟩,hp,rfl⟩ := mem_image.mp hy
    exact ⟨x,(mem_product.mp hp).1,a,rfl⟩
  constructor
  · constructor
    · intro y hy
      obtain ⟨x,hx,a,rfl⟩ := mem y hy
      exact (conn.dist_triangle (v := x)).trans (Nat.add_le_add (h.dist x hx) (child_dist _ _ _))
    · intro y hy
      obtain ⟨x,hx,a,rfl⟩ := mem y hy
      rw [child_word (h.next x hx),List.length_cons,h.len x hx]
    · intro y hy
      obtain ⟨x,hx,a,rfl⟩ := mem y hy
      rw [child_word (h.next x hx)]
      simp [first]
    · intro y hy
      obtain ⟨x,hx,a,rfl⟩ := mem y hy
      rw [child_word (h.next x hx)]
      simp
    · intro y hy _
      obtain ⟨x,hx,a,rfl⟩ := mem y hy
      unfold side
      rw [child_word (h.next x hx)]
      cases he : word x with
      | nil => exact h.diff x hx he
      | cons r w =>
        have ha := h.away x hx (by rw [he]; simp)
        unfold side at ha
        rw [he] at ha
        exact ha
  · unfold kids
    rw [card_image_of_injOn,card_product]
    · simp [Choice4,Fintype.card_prod]
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    have hx' : x ∈ s := (mem_product.mp hx).1
    have hy' : y ∈ s := (mem_product.mp hy).1
    have hw := congrArg word he
    rw [child_word (h.next x hx'),child_word (h.next y hy')] at hw
    have he' := congrArg (fun u : Symb => (u.2 : B)) (List.cons.inj hw).1
    have hab : a = b := twig_inj (inv_injective he')
    subst b
    exact Prod.ext (mul_right_cancel (show x*twigG l a = y*twigG l a from he)) rfl

lemma buildLevel (z : Option Bool) (n : ℕ) :
    ∃ s l, Level s n l z ∧ s.card = 4^n := by
  induction n with
  | zero =>
    obtain ⟨l,hl⟩ : ∃ l : Bool, some l ≠ z := by
      by_cases he : some true = z
      · exact ⟨false, by simp [← he]⟩
      · exact ⟨true,he⟩
    refine ⟨{1},l,⟨?_,?_,?_,?_,?_⟩,?_⟩ <;> simp [D,d,word,first,hl]
  | succ n ih =>
    obtain ⟨s,l,h,hc⟩ := ih
    exact ⟨_,_, (growLevel h).1, by rw [(growLevel h).2,hc,pow_succ]⟩


-- Projected crossings. A map has uniform distortion constants, while its
-- displacement bound m may vary arbitrarily in the family under study.
structure Control (f : G → G) (K J m : ℕ) : Prop where
  lip : ∀ x y n, 0 < n → D x y ≤ n → D (f x) (f y) ≤ K*n
  fibre : ∀ x y, f x = f y → D x y ≤ J
  bound : ∀ x, D x (f x) ≤ m

def Near (x : G) (K : ℕ) := ∃ u : G, pr u = 1 ∧ D x u ≤ K

lemma nearProj {x : G} {K : ℕ} (h : Near x K) : pr x ∈ (S^K).image pr := by
  obtain ⟨u,hu,hd⟩ := h
  refine mem_image.mpr ⟨u⁻¹*x,ball.mp ?_,?_⟩
  · exact (SimpleGraph.dist_comm (G := graph S) (u := u) (v := x)).trans_le hd
  · simp [hu]

lemma dr (x y : G) : D 1 (x⁻¹*y) = D x y := d_rel conn _ _
lemma dflip (x y : G) : D x y = D y x := SimpleGraph.dist_comm
lemma dtri (x y z : G) : D x z ≤ D x y + D y z := conn.dist_triangle
lemma dl (a x y : G) : D (a*x) (a*y) = D x y := d_left conn _ _ _

lemma fibreCount {f : G → G} {K J m : ℕ} (hf : Control f K J m)
    (s : Finset G) (y : G) : (s.filter fun x => f x = y).card ≤ (S^J).card := by
  let t := s.filter fun x => f x = y
  by_cases h : t.Nonempty
  · obtain ⟨a,ha⟩ := h
    have ht : t.image (fun x => a⁻¹*x) ⊆ S^J := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact ball.mp (hf.fibre a x ((mem_filter.mp ha).2.trans (mem_filter.mp hx).2.symm))
    have hc := card_le_card ht
    rwa [card_image_of_injective _ (mul_right_injective _)] at hc
  · change t.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

lemma projCount {K n : ℕ} (hK : 0 < K) (hn : gap (24*K) ≤ n)
    (s : Finset G) (a : G) (hs : ∀ x ∈ s, D a x ≤ K*n)
    (y : Q) : (s.filter fun x => pr x = y).card ≤ 2^n := by
  let t := s.filter fun x => pr x = y
  by_cases h : t.Nonempty
  · obtain ⟨b,hb⟩ := h
    obtain ⟨hb',he⟩ := mem_filter.mp hb
    have ht : (t.image fun x => b⁻¹*x).card ≤ 2^n := by
      apply kernelCount hK hn
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hx',he'⟩ := mem_filter.mp hx
      refine ⟨by simp [he,he'],?_⟩
      rw [dr]
      apply (dtri b a x).trans
      rw [dflip b a]
      exact (Nat.add_le_add (hs b hb') (hs x hx')).trans (by rw [two_mul,add_mul])
    rwa [card_image_of_injective _ (mul_right_injective _)] at ht
  · change t.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp h]

def loss (K J : ℕ) := (S^K).card * (S^J).card

lemma loss_pos (K J : ℕ) : 0 < loss K J := by
  apply Nat.mul_pos <;> exact card_pos.mpr ⟨_,one_mem_pow S1⟩

lemma loseCount {f : G → G} {K J m n : ℕ} (hf : Control f K J m)
    (hK : 0 < K) (hn : gap (24*K) ≤ n)
    (t : Finset G) (ht : ∀ x ∈ t, D 1 x ≤ n ∧ Near (f x) K) :
    t.card ≤ loss K J * 2^n := by
  have hn' := (gap_pos _).trans_le hn
  have hrad : ∀ y ∈ t.image f, D (f 1) y ≤ K*n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hf.lip _ _ _ hn' (ht _ hx).1
  have hsub : (t.image f).image pr ⊆ (S^K).image pr := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact nearProj (ht _ hx).2
  apply (countBy t f _ (fibreCount hf t)).trans
  have hi := (countBy (t.image f) pr _ (projCount hK hn _ _ hrad)).trans
    (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_image_le))
  exact (Nat.mul_le_mul_right _ hi).trans (by unfold loss; rw [mul_right_comm])


lemma survivors {K J m n : ℕ} {f : G → G} (hf : Control f K J m) (hK : 0 < K)
    (hn : gap (24*K) ≤ n)
    {s : Finset G} {l : Bool} (hs : Level s n l (side (f 1)))
    (hc : loss K J * 2^n ≤ s.card)
    (hz : ∀ x ∈ s, side (f x) = side (f 1)) :
    ∃ t r, Level t (n+1) r (side (f 1)) ∧ loss K J * 2^(n+1) ≤ t.card ∧
      ∀ x ∈ t, side (f x) = side (f 1) := by
  let p (x : G) := side (f x) = side (f 1)
  let u := kids s l
  obtain ⟨hu,hu'⟩ := growLevel hs
  have hb : (u.filter fun x => ¬ p x).card ≤ loss K J * 2^(n+1) := by
    apply loseCount hf hK (hn.trans (by omega))
    intro x hx
    obtain ⟨hx,hpx⟩ := mem_filter.mp hx
    refine ⟨hu.dist x hx,?_⟩
    obtain ⟨⟨y,a⟩,hy,rfl⟩ := mem_image.mp hx
    have hne : side (f (child l (y,a))) ≠ side (f y) := by
      rw [hz y (mem_product.mp hy).1]
      exact hpx
    obtain ⟨v,hv,hd⟩ := crossing hne
    refine ⟨v,hv,hd.trans ?_⟩
    have hh := hf.lip y (child l (y,a)) 1 (by decide) (child_dist _ _ _)
    rwa [dflip,mul_one] at hh
  refine ⟨u.filter p,!l,hu.sub (filter_subset ..),?_, fun _ hx => (mem_filter.mp hx).2⟩
  have he : (u.filter p).card + (u.filter fun x => ¬p x).card = s.card*4 :=
    (card_filter_add_card_filter_not p).trans hu'
  rw [pow_succ,← mul_assoc] at hb ⊢
  omega

def startN (K J : ℕ) := gap (24*K) + loss K J
def radius (K J : ℕ) := K * startN K J

lemma near_one {K J m : ℕ} {f : G → G} (hf : Control f K J m) (hK : 0 < K) :
    Near (f 1) (radius K J) := by
  by_contra hbad
  let n₀ := startN K J
  have hn : gap (24*K) ≤ n₀ := Nat.le_add_right .. 
  have hn' : 0 < n₀ := (gap_pos _).trans_le hn
  have hsurv (n : ℕ) (h : n₀ ≤ n) :
      ∃ t r, Level t n r (side (f 1)) ∧ loss K J * 2^n ≤ t.card ∧
        ∀ x ∈ t, side (f x) = side (f 1) := by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨s,l,hs,hc⟩ := buildLevel (side (f 1)) n₀
      refine ⟨s,l,hs,?_,?_⟩
      · have he : loss K J ≤ n₀ := Nat.le_add_left ..
        rw [hc, show 4 = 2 * 2 by decide, mul_pow]
        exact Nat.mul_le_mul_right _ (he.trans Nat.lt_two_pow_self.le)
      intro x hx
      by_contra he
      obtain ⟨u,hu,hd⟩ := crossing (Ne.symm he)
      exact hbad ⟨u,hu,hd.trans (hf.lip _ _ _ hn' (hs.dist x hx))⟩
    | succ n h ih =>
      obtain ⟨s,l,hs,hc,hz⟩ := ih
      exact survivors hf hK (hn.trans h) hs hc hz
  let n := n₀+m+1
  obtain ⟨s,l,hs,hc,hz⟩ := hsurv n (by unfold n; omega)
  have hpos : 0 < s.card := lt_of_lt_of_le (Nat.mul_pos (loss_pos _ _) (by positivity)) hc
  obtain ⟨x,hx⟩ := card_pos.mp hpos
  have hl := hs.len x hx
  have hw : word x ≠ [] := by
    intro he
    rw [he,List.length_nil] at hl
    unfold n at hl; omega
  have hne : side x ≠ side (f x) := by rw [hz x hx]; exact hs.away x hx hw
  obtain ⟨u,hu,hd⟩ := crossing hne
  have hu' : word (u⁻¹*x) = word x := by simp [word,hu]
  have ht := depth_le (u⁻¹*x)
  rw [hu',hl,dr,dflip u] at ht
  exact (show m < n by unfold n; omega).not_ge (ht.trans (hd.trans (hf.bound x)))

lemma near_all {K J m : ℕ} {f : G → G} (hf : Control f K J m) (hK : 0 < K) (x : G) :
    ∃ a : G, pr a = 1 ∧ D (f x) (a*x) ≤ radius K J := by
  let g (y : G) := x⁻¹ * f (x*y)
  have hg : Control g K J m := by
    constructor
    · intro y z n hn h
      unfold g
      rw [dl]
      exact hf.lip _ _ n hn (by rwa [dl])
    · intro y z he
      have h := hf.fibre (x*y) (x*z) (mul_left_cancel he)
      rwa [dl] at h
    · intro y
      have h := hf.bound (x*y)
      rw [← dl x⁻¹, inv_mul_cancel_left] at h
      exact h
  obtain ⟨u,hu,hd⟩ := near_one hg hK
  refine ⟨x*u*x⁻¹,by simp [hu],?_⟩
  unfold g at hd
  rw [mul_one,← dl x, mul_inv_cancel_left] at hd
  rwa [mul_assoc (x*u), inv_mul_cancel, mul_one]


-- Errors on individual edges lie in a fixed finite normal subgroup.
-- Multiplying along walks therefore costs a bounded amount in total.
def Low (i : ℕ) (x : G) := pr x = 1 ∧ Below i (coord x)

lemma low_one (i : ℕ) : Low i 1 := ⟨rfl,fun _ _ => rfl⟩
lemma low_mul {x y : G} (hx : Low i x) (hy : Low i y) : Low i (x*y) := by
  refine ⟨by simp [hx.1,hy.1],?_⟩
  intro j hj
  change (x.val * y.val).z j = 0
  rw [isPure hx.1, isPure hy.1, pv_mul,pvz,Pi.add_apply,hx.2 j hj,hy.2 j hj,add_zero]
lemma low_conj {x : G} (hx : Low i x) (a : G) : Low i (a*x*a⁻¹) := by
  refine ⟨by simp [hx.1],?_⟩
  intro j hj
  unfold coord
  rw [conj_coord hx.1,pvz]
  simp [rot,hx.2 j hj]
lemma low_len {x : G} (hx : Low i x) : D 1 x ≤ gap i := by
  rw [ball1, isPure hx.1]
  exact lowerWord _ _ hx.2

lemma low_path (u : G → G) (hu : ∀ x y, D x y ≤ 1 → Low i ((u x)⁻¹ * u y)) (x : G) :
    Low i ((u 1)⁻¹ * u x) := by
  suffices aux : ∀ {a b}, (graph S).Walk a b → Low i ((u a)⁻¹ * u b) by
    exact aux (conn 1 x).some
  intro a b p
  induction p with
  | nil => rw [inv_mul_cancel]; exact low_one _
  | cons e p ih =>
    have ht := low_mul (hu _ _ (SimpleGraph.dist_eq_one_iff_adj.mpr e).le) ih
    rwa [mul_assoc, mul_inv_cancel_left] at ht

def err (K J : ℕ) := gap (2*radius K J + K + 2) + radius K J
lemma approximate {K J m : ℕ} {f : G → G} (hf : Control f K J m) (hK : 0 < K) :
    ∃ a : G, pr a = 1 ∧ ∀ x, D (a*x) (f x) ≤ err K J := by
  choose u hp hu using near_all hf hK
  let C := radius K J
  let i := 2*C+K+2
  have he (x y : G) (h : D x y ≤ 1) : Low i ((u x)⁻¹ * u y) := by
    let v := (u x)⁻¹ * u y
    have hxy : D (f x) (f y) ≤ K := by simpa using hf.lip x y 1 (by decide) h
    have hd : D (u x*x) (u y*x) ≤ 2*C+K+1 := by
      have hx : D (u x*x) (f x) ≤ C := by rw [dflip]; exact hu x
      have hy : D (f y) (u y*y) ≤ C := hu y
      have he : D (u y*y) (u y*x) ≤ 1 := by rw [dl,dflip]; exact h
      have h1 := dtri (u x*x) (f x) (u y*x)
      have h2 := dtri (f x) (f y) (u y*x)
      have h3 := dtri (f y) (u y*y) (u y*x)
      omega
    have hv : Low i (x⁻¹*v*x) := by
      refine ⟨by simp [v,hp],below_length _ ?_⟩
      rw [← dr (u x*x) (u y*x)] at hd
      rw [show x⁻¹*v*x = (u x*x)⁻¹*(u y*x) by unfold v; group]
      exact hd
    have hh := low_conj hv x
    rw [← mul_assoc x (x⁻¹*v), mul_inv_cancel_left, mul_inv_cancel_right] at hh
    exact hh
  refine ⟨u 1,hp 1,fun x => ?_⟩
  have hx := low_len (low_conj (low_path u he x) x⁻¹)
  rw [inv_inv] at hx
  apply (dtri _ (u x*x) _).trans
  apply Nat.add_le_add _ ((dflip _ _).trans_le (hu x))
  rw [← dr (u 1*x) (u x*x), show (u 1*x)⁻¹*(u x*x) = x⁻¹*((u 1)⁻¹*u x)*x by group]
  exact hx


-- Eliminate the length of a short conjugate to give a uniform bound.
lemma boundNat (R A U L W m : ℕ) (h1 : R ≤ A*m+U) (h2 : m^2 ≤ 36*(L*(A*R+W)+1)) :
    R ≤ 72*A^2*L*A + (72*A^2*(L*W+1)+2*U^2) + 1 := by
  let c := 72*A^2*L*A
  let b := 72*A^2*(L*W+1)+2*U^2
  have h : R^2 ≤ c*R+b := by
    calc
      R^2 ≤ (A*m+U)^2 := Nat.pow_le_pow_left h1 _
      _ ≤ 2*A^2*m^2 + 2*U^2 := by nlinarith only [two_mul_le_add_sq (A*m) U]
      _ ≤ 2*A^2*(36*(L*(A*R+W)+1)) + 2*U^2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
      _ = _ := by unfold c b; ring
  change R ≤ c+b+1
  by_contra! hbig
  nlinarith [Nat.mul_le_mul_right R (show c+1 ≤ R by omega)]

def cap (A b K J : ℕ) :=
  72*A^2*S.card*A + (72*A^2*(S.card*(A*b+b+err K J)+1)+2*(A*err K J+2*b)^2) + 1

lemma noUniform {f : G → G} {K J A b R : ℕ} (hK : 0 < K)
    (hf : Control f K J (A*(R+b)+b))
    (hl : ∀ x, R ≤ A*D x (f x)+2*b) : R ≤ cap A b K J := by
  obtain ⟨v,hv,ha⟩ := approximate hf hK
  have hd (a : G) : D 1 (a*v*a⁻¹) = D a⁻¹ (v*a⁻¹) := by
    rw [← dr a⁻¹, inv_inv, mul_assoc]
  have hm (a : G) : D 1 (a*v*a⁻¹) ≤ A*R+(A*b+b+err K J) := by
    rw [hd]
    apply (dtri _ (f a⁻¹) _).trans
    rw [dflip (f a⁻¹)]
    exact (Nat.add_le_add (hf.bound _) (ha _)).trans (by rw [mul_add]; omega)
  obtain ⟨a,hsmall⟩ := variation v hv _ hm
  apply boundNat R A (A*err K J+2*b) S.card (A*b+b+err K J) _ _ hsmall
  rw [hd]
  apply (hl a⁻¹).trans
  have ht := (dtri a⁻¹ (v*a⁻¹) (f a⁻¹)).trans (Nat.add_le_add_left (ha _) _)
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left A ht) _).trans (by rw [mul_add]; omega)


-- Transport central translations using a choice of coarse preimages.
-- The edge and fibre bounds depend only on the quasi-isometry constants.
open OMA.S_mo_234748

lemma obstruction {H : Type} [Group H] (T : Finset H) (ht : (graph T).Connected)
    (hz : (Subgroup.center H : Set H).Infinite) : ¬ QuasiIsometric (graph S) (graph T) := by
  rintro ⟨q,A,b,_,hq,hdense⟩
  let K := A*A + (A*(3*b)+b) + 1
  let J := A*(2*b)+b
  have hK : 0 < K := Nat.succ_pos _
  have tri (x y z : H) : d T x z ≤ d T x y + d T y z := ht.dist_triangle
  have flip (x y : H) : d T x y = d T y x := SimpleGraph.dist_comm
  have up (x y : G) : d T (q x) (q y) ≤ A*D x y+b := (hq x y).1
  have down (x y : G) : D x y ≤ A*d T (q x) (q y)+b := (hq x y).2
  apply hz
  apply (finiteLen ht (cap A b K J)).subset
  intro z hzc
  let R := d T 1 z
  have hop (x : G) : d T (q x) (z*q x) = R := by
    rw [← Subgroup.mem_center_iff.mp hzc (q x)]
    simpa [R] using d_left ht (q x) 1 z
  choose f he using fun x : G => hdense (z*q x)
  have he' (x : G) : d T (z*q x) (q (f x)) ≤ b := he x
  have back (x : G) : d T (q (f x)) (z*q x) ≤ b := by rw [flip]; exact he' x
  have ctrl : Control f K J (A*(R+b)+b) := by
    constructor
    · intro x y n hn hxy
      have h1 := tri (q (f x)) (z*q x) (q (f y))
      have h2 := tri (z*q x) (z*q y) (q (f y))
      rw [d_left ht] at h2
      have h3 := (up x y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left A hxy) b)
      have h4 : d T (q (f x)) (q (f y)) ≤ A*n+3*b := by
        have := back x
        have := he' y
        omega
      apply (down _ _).trans
      apply (Nat.add_le_add_right (Nat.mul_le_mul_left A h4) b).trans
      unfold K
      nlinarith only [Nat.le_mul_of_pos_right (A*(3*b)+b) hn, hn]
    · intro x y heq
      have hm : d T (q x) (q y) ≤ 2*b := by
        rw [← d_left ht z]
        apply (tri _ (q (f x)) _).trans
        have h := he' x
        rw [heq] at h ⊢
        exact (Nat.add_le_add h (back y)).trans (by omega)
      exact (down x y).trans (Nat.add_le_add_right (Nat.mul_le_mul_left A hm) b)
    · intro x
      have hm : d T (q x) (q (f x)) ≤ R+b :=
        (tri _ (z*q x) _).trans (Nat.add_le_add (hop x).le (he' x))
      exact (down _ _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left A hm) b)
  apply noUniform hK ctrl
  intro x
  rw [← hop x]
  exact (tri _ (q (f x)) _).trans ((Nat.add_le_add (up x (f x)) (back x)).trans (by omega))

end FCGeo

theorem OMA.solution : type_of% @OMA.S_mo_234748.main := by
  refine ⟨GrpCat.of FCGeo.G, FCGeo.S, FCGeo.conn, FCGeo.manyFC, ?_⟩
  intro H T ht hz
  exact FCGeo.obstruction T ht hz
