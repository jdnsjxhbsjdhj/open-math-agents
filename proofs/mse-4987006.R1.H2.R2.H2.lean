import OMAReductions.R_mse_4987006_R1_H2_R2
import Mathlib

/-!
# Girth six at the Moore bound

Credit: @mjkang-estrella. Earlier reduction R1 by @joce.

Original question by Alma Arjuna, https://math.stackexchange.com/questions/4987006.
This proves the Moore-bound branch H2 of the reduction by @para1lel.
The underlying Hamiltonicity theorem for Levi graphs is Theorem 2 of
F. Lazebnik, K. Mellinger and O. Vega, https://arxiv.org/abs/1305.2646.
We use their idea of cycling through the radii of the affine plane,
with a different choice and splicing of the broken cycles.

The graph determines a projective plane by counting two-step paths.
Pick an origin O and a line at infinity I. On ordinary points use two
matchings to ordinary lines, shifting the radial index by 1 and by 2.
Their composition gives a permutation σ shifting the radius by 1.
Mark one ordinary point on each radius, meeting every cycle of σ.
At a mark with index i, divert the incoming edge via infinity point
i+1 and radius i+1 to the mark with index i+1. Every new cycle meets
at least one of the last two radii. Cutting there and joining the ends
using O and I makes a single undirected spanning cycle.
-/

noncomputable section
namespace PlaneTour
open Equiv Equiv.Perm SimpleGraph
open scoped Classical
open scoped Fin.CommRing

variable {r : ℕ} [NeZero r] {X : Type}

/-- Choose a mark on each radius. If two radii select the same cycle then
the successor of the earlier mark is itself marked. -/
theorem choose_marks [Finite X] [Nonempty X]
    (σ : Perm X) (ρ : X → Fin r)
    (step : ∀ x, ρ (σ x) = ρ x + 1)
    (bound : Nat.card {x // ρ x = 0} ≤ r) :
    ∃ y : Fin r → X, (∀ i, ρ (y i) = i) ∧
      (∀ x, ∃ i, σ.SameCycle x (y i)) ∧
      (∀ i, i.val + 1 < r → (∀ j, σ.SameCycle (y i) (y j) → i = j) ∨
        σ (y i) = y (i+1)) := by
  have powers (x : X) (k : ℕ) : ρ ((σ ^ k) x) = ρ x + (Nat.cast k : Fin r) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply, step, ih, Nat.cast_succ, add_assoc]
  let s := SameCycle.setoid σ
  let Q := Quotient s
  let q : X → Q := Quotient.mk s
  have eq (x y : X) : σ.SameCycle x y ↔ q x = q y := ⟨@Quotient.sound X s x y, @Quotient.exact X s x y⟩
  have all (a : Q) : ∃ x, ρ x = 0 ∧ q x = a := by
    let k := (-ρ a.out).val
    refine ⟨(σ ^ k) a.out, ?_, ?_⟩
    · rw [powers, show (Nat.cast k : Fin r) = -ρ a.out from Fin.cast_val_eq_self _, add_neg_cancel]
    · exact ((eq _ _).mp (by simp [SameCycle.refl])).trans (Quotient.out_eq _)
  choose b hb hq using all
  have b_inj : Function.Injective (fun a => (⟨b a, hb a⟩ : {x // ρ x = 0})) := by
    intro i j h
    exact (hq i).symm.trans ((congrArg q (congrArg Subtype.val h)).trans (hq j))
  let : Fintype Q := Fintype.ofFinite _
  let k := Fintype.card Q
  have hk : k ≤ r := by
    simpa only [Nat.card_eq_fintype_card] using (Nat.card_le_card_of_injective _ b_inj).trans bound
  have : Nonempty Q := ⟨q (Classical.arbitrary X)⟩
  have kp : 0 < k := Fintype.card_pos
  let e : Q ≃ Fin k := Fintype.equivFin _
  let idx (i : Fin r) : Fin k := ⟨min i.val (k-1), by omega⟩
  let y (i : Fin r) := (σ ^ i.val) (b (e.symm (idx i)))
  have hy (i : Fin r) : q (y i) = e.symm (idx i) := by
    exact ((eq _ (b (e.symm (idx i)))).mp (by simp [y, SameCycle.refl])).trans (hq _)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro i
    simp [y, powers, hb]
  · intro x
    let i : Fin r := ⟨(e (q x)).val, by omega⟩
    have id_i : idx i = e (q x) := Fin.ext (min_eq_left (by dsimp [i]; omega))
    exact ⟨i, (eq _ _).mpr (by rw [hy, id_i, Equiv.symm_apply_apply])⟩
  · intro i hi
    have hv : (i+1).val = i.val+1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r), Nat.mod_eq_of_lt hi]
    by_cases h : i.val < k - 1
    · left
      intro j hj
      rw [eq, hy, hy, e.symm.injective.eq_iff] at hj
      have w : min i.val (k-1) = min j.val (k-1) := congrArg Fin.val hj
      exact Fin.ext (by omega)
    · right
      have t : idx (i+1) = idx i := Fin.ext (by dsimp [idx]; omega)
      unfold y
      rw [t, hv, pow_succ', mul_apply]

inductive Seat (r : ℕ) (X : Type)
  | pt (x : X)
  | ln (x : X)
  | infPt (i : Fin r)
  | ray (i : Fin r)
  | orig
  | sky
  deriving Fintype

open Seat

structure Tour (r : ℕ) [NeZero r] (X : Type) where
  hr : 3 ≤ r
  σ : Perm X
  ρ : X → Fin r
  step (x : X) : ρ (σ x) = ρ x + 1
  y : Fin r → X
  rad (i : Fin r) : ρ (y i) = i
  cover (x : X) : ∃ i, σ.SameCycle x (y i)
  advance (i : Fin r) : i.val + 1 < r →
    (∀ j, σ.SameCycle (y i) (y j) → i = j) ∨ σ (y i) = y (i+1)

namespace Tour
variable (T : Tour r X)

def marked (x : X) : Prop := x = T.y (T.ρ x)

@[simp] theorem marked_y (i : Fin r) : T.marked (T.y i) := by simp [marked, T.rad]

def succ : Seat r X → Seat r X
  | pt x => ln (T.σ x)
  | ln x => if T.marked x then infPt (T.ρ x + 1) else pt x
  | infPt i => ray i
  | ray i => pt (T.y i)
  | orig => orig
  | sky => sky

def pred : Seat r X → Seat r X
  | ln x => pt (T.σ.symm x)
  | pt x => if T.marked x then ray (T.ρ x) else ln x
  | infPt i => ln (T.y (i-1))
  | ray i => infPt i
  | orig => orig
  | sky => sky

@[simp] theorem pred_succ (v : Seat r X) : T.pred (T.succ v) = v := by
  cases v with
  | ln x =>
    by_cases hx : T.marked x
    · simp only [succ, if_pos hx, pred, add_sub_cancel_right, (show T.y (T.ρ x) = x from hx.symm)]
    · simp [succ, pred, hx]
  | _ => simp [succ, pred, T.rad]

@[simp] theorem succ_pred (v : Seat r X) : T.succ (T.pred v) = v := by
  cases v with
  | pt x =>
    by_cases hx : T.marked x
    · simp only [pred, if_pos hx, succ, (show T.y (T.ρ x) = x from hx.symm)]
    · simp [succ, pred, hx]
  | _ => simp [succ, pred, T.rad]

def π : Perm (Seat r X) := ⟨T.succ, T.pred, T.pred_succ, T.succ_pred⟩

def s : Fin r := ⟨r - 2, by have := T.hr; omega⟩
def t : Fin r := ⟨r - 1, by have := T.hr; omega⟩

theorem st : T.s ≠ T.t := by
  apply Fin.ne_of_val_ne
  have := T.hr
  simp only [s, t]
  omega

def special (i : Fin r) : Prop := i = T.s ∨ i = T.t

theorem small (i : Fin r) (hi : ¬ T.special i) : i.val + 2 < r := by
  simp only [special, ← Fin.val_eq_val, s, t] at hi
  omega

def fwd : Seat r X → Seat r X
  | orig => ray T.s
  | sky => infPt T.s
  | infPt i => if T.special i then sky else ray i
  | v => T.succ v

def bwd : Seat r X → Seat r X
  | orig => ray T.t
  | sky => infPt T.t
  | ray i => if T.special i then orig else infPt i
  | v => T.pred v

theorem hit_fwd (v : Seat r X) : T.fwd (T.fwd v) = v ∨ T.bwd (T.fwd v) = v := by
  cases v with
  | orig => right; simp [fwd, bwd, special]
  | sky => left; simp [fwd, special]
  | infPt i =>
    by_cases h : T.special i
    · rw [fwd, if_pos h, fwd, bwd]
      rcases h with h | h <;> simp [h]
    · right; simp [fwd, bwd, h]
  | pt x => right; simp [fwd, bwd, succ, pred]
  | ray i => right; simp [fwd, bwd, succ, pred, T.rad]
  | ln x =>
    right
    simp only [fwd]
    have hh := T.pred_succ (ln x)
    rw [succ] at hh ⊢
    split <;> simp_all [bwd]

theorem hit_bwd (v : Seat r X) : T.fwd (T.bwd v) = v ∨ T.bwd (T.bwd v) = v := by
  cases v with
  | orig => right; simp [bwd, special]
  | sky => left; simp [fwd, bwd, special]
  | ray i =>
    by_cases h : T.special i
    · rw [bwd, if_pos h, fwd, bwd]
      rcases h with h | h <;> simp [h]
    · left; simp [fwd, bwd, h]
  | ln x => left; simp [fwd, bwd, succ, pred]
  | infPt i => left; simp [fwd, bwd, succ, pred, T.rad]
  | pt x =>
    left
    simp only [bwd]
    have hh := T.succ_pred (pt x)
    rw [pred] at hh ⊢
    split <;> simp_all [fwd]

theorem diff (x : X) : T.σ x ≠ x := by
  intro h
  have eq := T.step x
  rw [h, eq_comm, add_eq_left] at eq
  have hr := T.hr
  have ho := congrArg Fin.val eq
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r), Fin.val_zero] at ho
  omega

theorem distinct (v : Seat r X) : T.fwd v ≠ T.bwd v := by
  cases v with
  | orig | sky => simp [fwd, bwd, T.st]
  | ray i | infPt i => simp [fwd, bwd, succ, pred]; split <;> simp
  | pt x => simp [fwd, bwd, succ, pred]; split <;> simp [T.diff]
  | ln x => simp [fwd, bwd, succ, pred]; split <;> simp [Equiv.eq_symm_apply, T.diff]

def graph : SimpleGraph (Seat r X) where
  Adj v w := T.fwd v = w ∨ T.bwd v = w
  symm := by
    constructor
    intro v w h
    rcases h with rfl | rfl
    · exact T.hit_fwd _
    · exact T.hit_bwd _
  loopless := by
    constructor
    intro v
    cases v <;> simp [fwd, bwd, succ, pred] <;> split <;> simp

theorem cycles : T.graph.IsCycles := by
  intro v _
  have e : T.graph.neighborSet v = {T.fwd v, T.bwd v} := by
    ext w
    simp [mem_neighborSet, graph, eq_comm]
  rw [e, Set.ncard_pair (T.distinct _)]

/-- Follow an ordinary cycle until the first cut. At a cut the walk goes
through the infinity point to the next radial line. -/
theorem follow [Finite X] (P : Seat r X → Prop)
    (back : ∀ v, P (T.succ v) → P v) (x : X)
    (hit : ∀ j, T.σ.SameCycle x (T.y j) → P (ray (j+1))) : P (pt x) := by
  obtain ⟨i,hi⟩ := T.cover x
  obtain ⟨n,hn,_,he⟩ := hi.exists_pow_eq''
  suffices aux : ∀ m : ℕ, P (T.succ (ln ((T.σ ^ (m+1)) x))) → P (pt x) by
    cases n with
    | zero => omega
    | succ n => apply aux n; simpa [succ, he, T.rad] using back (infPt (i+1)) (hit i hi)
  intro m
  induction m with
  | zero =>
    simp only [zero_add, pow_one]
    exact fun h => back (pt x) (back (ln (T.σ x)) h)
  | succ m ih =>
    intro h
    apply ih
    let z := (T.σ ^ (m+1)) x
    by_cases hz : T.marked z
    · have zy : z = T.y (T.ρ z) := hz
      have hc : T.σ.SameCycle x (T.y (T.ρ z)) := by
        rw [← zy]
        simp [z, SameCycle.refl]
      change P (T.succ (ln z))
      rw [succ, if_pos hz]
      exact back _ (hit _ hc)
    · change P (T.succ (ln z))
      rw [succ, if_neg hz]
      rw [pow_succ', mul_apply] at h
      exact back (pt z) (back (ln (T.σ z)) h)

theorem rays [Finite X] (P : Seat r X → Prop)
    (back : ∀ v, P (T.succ v) → P v)
    (base : ∀ i, T.special i → P (ray i)) (i : Fin r) : P (ray i) := by
  suffices ∀ k : ℕ, ∀ j : Fin r, r ≤ j.val+k → P (ray j) from this r i (by omega)
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    by_cases hs : T.special j
    · exact base _ hs
    have hj' := T.small j hs
    have inc (a : Fin r) (ha : a.val + 1 < r) : (a+1).val = a.val+1 := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r), Nat.mod_eq_of_lt ha]
    have h1 := inc j (by omega)
    apply back
    change P (pt (T.y j))
    rcases T.advance j (by omega) with alone | next
    · apply T.follow P back
      intro l hl
      rw [← alone l hl]
      exact ih _ (by omega)
    · have h2 := inc (j+1) (by omega)
      apply back
      rw [succ, next]
      apply back
      simp only [succ, T.marked_y, if_true, T.rad]
      exact back _ (ih (j+1+1) (by omega))

theorem connected [Fintype X] (P : Seat r X → Prop) (ho : P orig)
    (edge : ∀ v w, T.graph.Adj v w → (P v ↔ P w)) (v : Seat r X) : P v := by
  have base (i) (hi : T.special i) : P (ray i) := by
    apply (edge _ _ _).mp ho
    rcases hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have step (w : Seat r X) (h : P w) : P (T.π w) := by
    change P (T.succ w)
    cases w with
    | orig | sky => exact h
    | infPt i =>
      by_cases hi : T.special i
      · exact base i hi
      · exact (edge _ _ (Or.inl (by simp [fwd, hi, succ]))).mp h
    | _ => exact (edge _ _ (Or.inl rfl)).mp h
  have back (w : Seat r X) (h : P (T.succ w)) : P w := by
    have hc : T.π.SameCycle (T.π w) w := by simp [SameCycle.refl]
    obtain ⟨n,hlt,hn⟩ := hc.exists_pow_eq'
    rw [← hn]
    clear hn hlt
    induction n with
    | zero => exact h
    | succ n ih => rw [pow_succ', mul_apply]; exact step _ ih
  have good := T.rays P back base
  have pts (x : X) := T.follow P back x (fun j _ => good _)
  have inf (i) : P (infPt i) := back _ (good i)
  cases v with
  | ray i => exact good i
  | pt x => exact pts x
  | ln x => exact (edge _ _ (Or.inr rfl)).mpr (pts (T.σ.symm x))
  | orig => exact ho
  | infPt i => exact inf i
  | sky => exact (edge _ _ (Or.inl rfl)).mpr (inf T.s)

theorem spanning [Fintype X] {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (e : Seat r X → V) (he : Function.Bijective e)
    (hf : ∀ v, G.Adj (e v) (e (T.fwd v)))
    (hb : ∀ v, G.Adj (e v) (e (T.bwd v))) : G.IsHamiltonian := by
  let φ : T.graph →g G := ⟨e, by
    intro v w h
    change T.fwd v = w ∨ T.bwd v = w at h
    rcases h with rfl | rfl
    · exact hf _
    · exact hb _⟩
  let C := T.graph.connectedComponentMk orig
  have hO : orig ∈ C.supp := (C.mem_supp_iff _).mpr rfl
  have all := T.connected (· ∈ C.supp) hO (fun _ _ => C.mem_supp_congr_adj)
  obtain ⟨p, hp, hv⟩ := T.cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hO
    ⟨ray T.s, Or.inl rfl⟩
  intro _
  refine ⟨_, p.map φ, Walk.IsHamiltonianCycle.map (f := φ) he ?_⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one.mpr ⟨hp, fun v => ?_⟩
  apply List.count_eq_one_of_mem hp.support_nodup
  by_cases h : v = orig
  · rw [h, ← p.support_tail_of_not_nil hp.not_nil]
    exact p.tail.end_mem_support
  · have mem : v ∈ p.support := (p.mem_verts_toSubgraph).mp (by rw [hv]; exact all _)
    rw [← p.cons_tail_support, List.mem_cons] at mem
    exact mem.resolve_left h

end Tour
end PlaneTour
end
noncomputable section
namespace PlaneTour
open SimpleGraph
open scoped Classical

variable {r : ℕ} {V : Type} {G : SimpleGraph V}

structure Plane (G : SimpleGraph V) (r : ℕ) : Prop where
  hr : 3 ≤ r
  cardN (v) : (G.neighborSet v).ncard = r
  girth : G.egirth = 6
  size : Nat.card V ≤ 2*(1+(r-1)+(r-1)^2)

namespace Plane
variable (D : Plane G r)

include D in
theorem no3 {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  have h := ab.ne
  have h' := bc.ne
  have h'' := ca.ne
  have cyc : (Walk.cons ab (.cons bc (.cons ca .nil))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.isPath_def]
    grind
  have e := egirth_le_length cyc
  norm_num [D.girth] at e

include D in
theorem unique {a b c d : V} (ne : a ≠ c) (ab : G.Adj a b)
    (cb : G.Adj c b) (ad : G.Adj a d) (cd : G.Adj c d) : b = d := by
  by_contra bd
  have e1 := ab.ne
  have e2 := cb.ne
  have e3 := ad.ne
  have e4 := cd.ne
  have cyc : (Walk.cons ab (.cons cb.symm (.cons cd (.cons ad.symm .nil)))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.isPath_def]
    grind
  have e := egirth_le_length cyc
  norm_num [D.girth] at e

include D in
theorem no5 {a b c d e : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a) : False := by
  have e1 := ab.ne
  have e2 := bc.ne
  have e3 := cd.ne
  have e4 := de.ne
  have e5 := ea.ne
  have ac : a ≠ c := fun h => D.no3 cd de (h ▸ ea)
  have bd : b ≠ d := fun h => D.no3 de ea (h ▸ ab)
  have ce : c ≠ e := fun h => D.no3 ea ab (h ▸ bc)
  have da : d ≠ a := fun h => D.no3 ab bc (h ▸ cd)
  have eb : e ≠ b := fun h => D.no3 bc cd (h ▸ de)
  have cyc : (Walk.cons ab (.cons bc (.cons cd (.cons de (.cons ea .nil))))).IsCycle := by
    simp [Walk.cons_isCycle_iff, Walk.isPath_def]
    grind
  have h := egirth_le_length cyc
  norm_num [D.girth] at h

def part (G : SimpleGraph V) (u : V) : Set V := {w | ∃ v, G.Adj u v ∧ G.Adj w v}

include D in
theorem refl (u : V) : u ∈ part G u := by
  obtain ⟨v,h⟩ := Set.nonempty_of_ncard_ne_zero (s := G.neighborSet u)
    (by rw [D.cardN]; have := D.hr; omega)
  exact ⟨v,h,h⟩

variable [Fintype V]
include D in
theorem lower (u : V) : 1+(r-1)+(r-1)^2 ≤ (part G u).ncard := by
  let S (v : G.neighborSet u) := G.neighborSet v.val \ {u}
  let f : (Σ v, ↥(S v)) → ↥(part G u \ {u}) :=
    fun ⟨v,w⟩ => ⟨w.val, ⟨v.val, v.property, (show G.Adj v w from w.property.1).symm⟩, w.property.2⟩
  have inj : Function.Injective f := by
    rintro ⟨v,w⟩ ⟨v',w'⟩ h
    have ww : w.val = w'.val := congrArg Subtype.val h
    have uv : G.Adj u v := v.property
    have uv' : G.Adj u v' := v'.property
    have vw : G.Adj v w := w.property.1
    have vw' : G.Adj v' w' := w'.property.1
    have hu : w.val ≠ u := w.property.2
    have hv : v = v' := Subtype.ext (D.unique hu vw.symm uv (ww.symm ▸ vw'.symm) uv')
    subst v'
    rw [show w = w' from Subtype.ext ww]
  have card (v : G.neighborSet u) : Nat.card ↥(S v) = r-1 := by
    have h : G.Adj u v := v.property
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem ((G.mem_neighborSet _ _).mpr h.symm), D.cardN]
  have h := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sigma, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (D.refl u)] at h
  simp only [card, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, D.cardN] at h
  have hr := D.hr
  have e : 1+(r-1)+(r-1)^2 = r*(r-1)+1 := by
    have h1 : r = r-1+1 := by omega
    rw [show r*(r-1) = (r-1+1)*(r-1) by rw [← h1]]
    ring
  have hpos : 0 < (part G u).ncard := (Set.ncard_pos).mpr ⟨u,D.refl u⟩
  omega

include D in
theorem flip {u v : V} (h : G.Adj u v) : part G v = (part G u)ᶜ := by
  refine Set.eq_of_subset_of_ncard_le ?_ ?_
  · rintro z ⟨w,vw,zw⟩ ⟨x,ux,zx⟩
    exact D.no5 h vw zw.symm zx ux.symm
  · have a := D.lower u
    have b := D.lower v
    have c := Set.ncard_add_ncard_compl (part G u)
    have d := D.size
    omega

include D in
theorem same {u v : V} (h : v ∈ part G u) : part G v = part G u := by
  obtain ⟨w,uw,vw⟩ := h
  rw [D.flip vw.symm, D.flip uw.symm]

include D in
theorem opp {u v : V} (h : v ∉ part G u) : part G v = (part G u)ᶜ := by
  obtain ⟨w,uw,_⟩ := D.refl u
  have wv : v ∈ part G w := by rw [D.flip uw]; exact h
  rw [D.same wv, D.flip uw]

include D in
theorem anchor (u : V) : ∃ v, v ∉ part G u ∧ ¬ G.Adj u v := by
  obtain ⟨w,uw,_⟩ := D.refl u
  have h : (G.neighborSet u).ncard < (part G w).ncard := by
    rw [D.cardN]
    apply lt_of_lt_of_le _ (D.lower w)
    have := D.hr
    have h2 : 0 < (r-1)^2 := pow_pos (by omega) _
    omega
  obtain ⟨v,hv,hv'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard h
  rw [D.flip uw] at hv
  exact ⟨v,hv,hv'⟩

end Plane

open Plane

/-- A point and a nonincident line. The radial lines through the point
are indexed by their intersections with the chosen line. -/
structure Frame (G : SimpleGraph V) (r : ℕ) where
  D : Plane G r
  O : V
  I : V
  opp : I ∉ part G O
  apart : ¬ G.Adj O I
  R : Fin r ≃ G.neighborSet O
  A : Fin r ≃ G.neighborSet I
  incident (i) : G.Adj (R i) (A i)

namespace Frame


theorem exists_frame [Fintype V] (D : Plane G r) : Nonempty (Frame G r) := by
  have na : ¬G.IsAcyclic := by rw [← egirth_eq_top, D.girth]; norm_num
  obtain ⟨O,_,_,_⟩ := exists_egirth_eq_length.mpr na
  obtain ⟨I,opp,apart⟩ := D.anchor O
  have card (v : V) : Fintype.card ↥(G.neighborSet v) = r := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, D.cardN]
  let R : Fin r ≃ G.neighborSet O :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card])
  have meet (i : Fin r) : ∃ a : G.neighborSet I, G.Adj (R i) a := by
    have h : I ∈ part G (R i) := by
      rw [D.flip (show G.Adj O (R i) from (R i).property)]
      exact opp
    obtain ⟨a,ha,hia⟩ := h
    exact ⟨⟨a,hia⟩,ha⟩
  choose A ha using meet
  have hinj : Function.Injective A := by
    intro i j h
    have ne : O ≠ (A j).val := by
      intro he
      exact apart (he.symm ▸ (show G.Adj I (A j) from (A j).property).symm)
    refine R.injective (Subtype.ext (D.unique ne (R i).property ?_ (R j).property (ha j).symm))
    exact (h ▸ ha i : G.Adj (R i) (A j)).symm
  have hbij : Function.Bijective A :=
    (Fintype.bijective_iff_injective_and_card A).2 ⟨hinj, by rw [Fintype.card_fin, card]⟩
  exact ⟨D,O,I,opp,apart,R,Equiv.ofBijective A hbij,ha⟩

variable (F : Frame G r)

def dual : Frame G r where
  D := F.D
  O := F.I
  I := F.O
  opp := by
    rintro ⟨w,iw,ow⟩
    exact F.opp ⟨w,ow,iw⟩
  apart := fun h => F.apart h.symm
  R := F.A
  A := F.R
  incident i := (F.incident i).symm

theorem dual_part [Fintype V] : part G F.I = (part G F.O)ᶜ := F.D.opp F.opp

theorem r_adj (i : Fin r) : G.Adj F.O (F.R i) := (F.R i).property
theorem a_adj (i : Fin r) : G.Adj F.I (F.A i) := (F.A i).property

theorem a_part (i : Fin r) : (F.A i).val ∈ part G F.O :=
  ⟨_, F.r_adj i, (F.incident i).symm⟩

theorem a_ne (i : Fin r) : (F.A i).val ≠ F.O := by
  intro e
  exact F.apart (e ▸ (F.a_adj i).symm)

theorem r_ne (i : Fin r) : (F.R i).val ≠ F.I := F.dual.a_ne i

def X := {x : V // x ∈ part G F.O ∧ x ≠ F.O ∧ ¬ G.Adj F.I x}

instance [Fintype V] : Fintype F.X := by unfold X; infer_instance

theorem x_part (x : F.X) : x.val ∈ part G F.O := x.property.1
theorem x_ne (x : F.X) : x.val ≠ F.O := x.property.2.1
theorem x_off (x : F.X) : ¬ G.Adj F.I x.val := x.property.2.2

theorem radius (x : F.X) : ∃ i, G.Adj x.val (F.R i) := by
  obtain ⟨w,ow,xw⟩ := F.x_part x
  obtain ⟨i,hi⟩ := F.R.surjective ⟨w,ow⟩
  exact ⟨i, by rw [hi]; exact xw⟩

def ρ (x : F.X) : Fin r := (F.radius x).choose

theorem on_ray (x : F.X) : G.Adj x.val (F.R (F.ρ x)) := (F.radius x).choose_spec

theorem rad_eq (x : F.X) (i : Fin r) (h : G.Adj x.val (F.R i)) : F.ρ x = i :=
  F.R.injective (Subtype.ext (F.D.unique (F.x_ne x) (F.on_ray x) (F.r_adj _) h (F.r_adj i)))

theorem unique_link (x : F.X) (a b : F.dual.X)
    (xa : G.Adj x.val a.val) (xb : G.Adj x.val b.val)
    (eq : F.dual.ρ a = F.dual.ρ b) : a = b := by
  have ne : x.val ≠ (F.A (F.dual.ρ b)).val := by
    intro h
    apply F.x_off x
    rw [h]
    exact F.a_adj _
  have ha := F.dual.on_ray a
  rw [eq] at ha
  exact Subtype.ext (F.D.unique ne xa ha.symm xb (F.dual.on_ray b).symm)

variable [Fintype V]

theorem link (x : F.X) (i : Fin r) (h : F.ρ x ≠ i) :
    ∃ l : F.dual.X, G.Adj x.val l.val ∧ F.dual.ρ l = i := by
  have p : (F.A i).val ∈ part G x.val := by
    rw [F.D.same (F.x_part x)]
    exact F.a_part i
  obtain ⟨l,xl,al⟩ := p
  have hl : l ∈ part G F.I := ⟨_, F.a_adj i, al.symm⟩
  have ne : l ≠ F.I := fun e => F.x_off x (e ▸ xl.symm)
  have off : ¬G.Adj F.O l := by
    intro ol
    have e := F.D.unique (F.a_ne i) al ol (F.incident i).symm (F.r_adj i)
    exact h (F.rad_eq x i (e ▸ xl))
  let a : F.dual.X := ⟨l,hl,ne,off⟩
  exact ⟨a,xl,F.dual.rad_eq a i al.symm⟩

/-- Shift the direction index by any fixed-point-free permutation.
This pairs the ordinary points bijectively with the ordinary lines. -/
theorem pairing (τ : Equiv.Perm (Fin r)) (hτ : ∀ i, i ≠ τ i) :
    ∃ e : F.X ≃ F.dual.X, (∀ x, G.Adj x.val (e x).val) ∧
      (∀ x, F.dual.ρ (e x) = τ (F.ρ x)) := by
  choose a ha ea using fun x => F.link x _ (hτ _)
  have inj : Function.Injective a := by
    intro x y h
    have eq : F.ρ x = F.ρ y := τ.injective ((ea x).symm.trans (by rw [h, ea]))
    exact F.dual.unique_link (a y) x y (h ▸ (ha x).symm) (ha y).symm eq
  have surj : Function.Surjective a := by
    intro l
    have ne : F.dual.ρ l ≠ τ.symm (F.dual.ρ l) := by
      rw [Ne, Equiv.eq_symm_apply]
      exact (hτ _).symm
    obtain ⟨x,lx,ex⟩ := F.dual.link l _ ne
    exact ⟨x,F.unique_link x _ _ (ha x) lx.symm ((ea x).trans (by
      change F.ρ x = _ at ex
      rw [ex, Equiv.apply_symm_apply]))⟩
  exact ⟨Equiv.ofBijective a ⟨inj,surj⟩, ha, ea⟩

theorem nonempty (i : Fin r) : Nonempty F.X := by
  have few : ({F.O, (F.A i).val} : Set V).ncard < (G.neighborSet (F.R i)).ncard := by
    rw [Set.ncard_pair (F.a_ne i).symm, F.D.cardN]
    exact F.D.hr
  obtain ⟨x,hx,h⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard few
  have rx : G.Adj (F.R i) x := hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  refine ⟨x, ⟨_, F.r_adj i, rx.symm⟩, h.1, fun ix => h.2 ?_⟩
  exact F.D.unique (F.r_ne i) rx ix (F.incident i) (F.a_adj i)

theorem fiber (i : Fin r) : Nat.card {x // F.ρ x = i} ≤ r := by
  let f : {x // F.ρ x = i} → ↥(G.neighborSet (F.R i)) :=
    fun x => ⟨x.val.val, by have hx := (F.on_ray x.val).symm; rw [x.property] at hx; exact hx⟩
  have hinj : Function.Injective f := by
    intro a b h
    have eq := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext eq)
  simpa only [Nat.card_coe_set_eq, F.D.cardN] using Nat.card_le_card_of_injective _ hinj

/-- Locations on one side of the incidence graph. -/
def loc : F.X ⊕ Option (Fin r) → V
  | .inl x => x.val
  | .inr none => F.O
  | .inr (some i) => (F.A i).val

omit [Fintype V] in
theorem loc_inj : Function.Injective F.loc := by
  have xa (x : F.X) (i : Fin r) : x.val ≠ (F.A i).val := by
    intro e
    apply F.x_off x
    rw [e]
    exact F.a_adj i
  rintro (x|_|i) (y|_|j) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact False.elim (F.x_ne x h)
  · exact False.elim (xa x j h)
  · exact False.elim (F.x_ne y h.symm)
  · rfl
  · exact False.elim (F.a_ne j h.symm)
  · exact False.elim (xa y i h.symm)
  · exact False.elim (F.a_ne i h)
  · rw [F.A.injective (Subtype.ext (show (F.A i).val = (F.A j).val from h))]

omit [Fintype V] in
theorem loc_range : Set.range F.loc = part G F.O := by
  ext v
  constructor
  · rintro ⟨(x|_|i),rfl⟩
    · exact F.x_part x
    · exact F.D.refl F.O
    · exact F.a_part i
  · intro h
    by_cases eq : v = F.O
    · exact ⟨.inr none, eq.symm⟩
    by_cases hv : G.Adj F.I v
    · obtain ⟨i,hi⟩ := F.A.surjective ⟨v,hv⟩
      exact ⟨.inr (some i), congrArg Subtype.val hi⟩
    · exact ⟨.inl ⟨v,h,eq,hv⟩,rfl⟩

open Seat

def chart (e : F.X ≃ F.dual.X) : Seat r F.X ≃
    (F.X ⊕ Option (Fin r)) ⊕ (F.dual.X ⊕ Option (Fin r)) where
  toFun
    | pt x => .inl (.inl x)
    | ln x => .inr (.inl (e x))
    | infPt i => .inl (.inr (some i))
    | ray i => .inr (.inr (some i))
    | orig => .inl (.inr none)
    | sky => .inr (.inr none)
  invFun
    | .inl (.inl x) => pt x
    | .inr (.inl x) => ln (e.symm x)
    | .inl (.inr (some i)) => infPt i
    | .inr (.inr (some i)) => ray i
    | .inl (.inr none) => orig
    | .inr (.inr none) => sky
  left_inv := by intro v; cases v <;> simp
  right_inv := by rintro ((x|_|i)|(x|_|i)) <;> simp

def vertex (e : F.X ≃ F.dual.X) : Seat r F.X → V :=
  Sum.elim F.loc F.dual.loc ∘ F.chart e

theorem vertex_bij (e : F.X ≃ F.dual.X) : Function.Bijective (F.vertex e) := by
  apply Function.Bijective.comp _ (F.chart e).bijective
  have both : Set.range F.dual.loc = (Set.range F.loc)ᶜ := by
    rw [F.dual.loc_range, F.loc_range]
    exact F.dual_part
  have ne (x y) : F.loc x ≠ F.dual.loc y := by
    have h : F.dual.loc y ∈ Set.range F.dual.loc := ⟨_,rfl⟩
    rw [both] at h
    exact fun e => h ⟨x,e⟩
  constructor
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (F.loc_inj h)
    · exact False.elim (ne x y h)
    · exact False.elim (ne y x h.symm)
    · exact congrArg Sum.inr (F.dual.loc_inj h)
  · intro v
    by_cases h : v ∈ Set.range F.loc
    · obtain ⟨x,hx⟩ := h
      exact ⟨.inl x, hx⟩
    · obtain ⟨x,hx⟩ := (show v ∈ Set.range F.dual.loc by rw [both]; exact h)
      exact ⟨.inr x, hx⟩

variable [NeZero r] [DecidableEq V]

theorem realize (T : Tour r F.X) (e : F.X ≃ F.dual.X)
    (hr : T.ρ = F.ρ) (ha : ∀ x, G.Adj x.val (e x).val)
    (hd : ∀ x, F.dual.ρ (e x) = F.ρ x + 1)
    (hs : ∀ x, G.Adj x.val (e (T.σ x)).val) : G.IsHamiltonian := by
  have line (x : F.X) : G.Adj (e x).val (F.A (T.ρ x + 1)) := by
    rw [hr, ← hd]
    exact F.dual.on_ray (e x)
  have y (i : Fin r) : G.Adj (T.y i).val (F.R i) := by
    have h := F.on_ray (T.y i)
    rwa [← hr, T.rad] at h
  apply T.spanning _ (F.vertex_bij e)
  · intro v
    cases v with
    | orig => exact F.r_adj T.s
    | sky => exact F.a_adj T.s
    | ray i => exact (y i).symm
    | pt x => exact hs x
    | infPt i =>
      rw [Tour.fwd]
      split
      · exact (F.a_adj i).symm
      · exact (F.incident i).symm
    | ln x =>
      simp only [Tour.fwd, Tour.succ]
      split
      · exact line x
      · exact (ha x).symm
  · intro v
    cases v with
    | orig => exact F.r_adj T.t
    | sky => exact F.a_adj T.t
    | ray i =>
      rw [Tour.bwd]
      split
      · exact (F.r_adj i).symm
      · exact F.incident i
    | infPt i =>
      have h := (line (T.y (i-1))).symm
      rw [T.rad, sub_add_cancel] at h
      exact h
    | pt x =>
      simp only [Tour.bwd, Tour.pred]
      split
      · rw [hr]
        exact F.on_ray x
      · exact ha x
    | ln x =>
      have h := (hs (T.σ.symm x)).symm
      rw [Equiv.apply_symm_apply] at h
      exact h

include F in
theorem hamiltonian : G.IsHamiltonian := by
  have hr := F.D.hr
  have nz : (1 : Fin r) ≠ 0 := by
    apply Fin.ne_of_val_ne
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r), Fin.val_zero]
    omega
  have nz' : (1 : Fin r) + 1 ≠ 0 := by
    apply Fin.ne_of_val_ne
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r),
      Nat.mod_eq_of_lt (by omega : 1+1 < r), Fin.val_zero]
    omega
  obtain ⟨e,he,de⟩ := F.pairing (Equiv.addRight 1) (by
    intro i; change i ≠ i+1; simpa [eq_comm] using nz)
  obtain ⟨d,hd,dd⟩ := F.pairing (Equiv.addRight (1+1)) (by
    intro i; change i ≠ i+(1+1); simpa [eq_comm] using nz')
  let σ : Equiv.Perm F.X := d.trans e.symm
  have hσ (x : F.X) : e (σ x) = d x := e.apply_symm_apply _
  have advance (x : F.X) : F.ρ (σ x) = F.ρ x + 1 := by
    have h := de (σ x)
    rw [hσ, dd] at h
    change F.ρ x + (1+1) = F.ρ (σ x) + 1 at h
    exact add_right_cancel ((add_assoc _ _ _).trans h).symm
  have : Nonempty F.X := F.nonempty 0
  obtain ⟨y, rad, cover, next⟩ := choose_marks σ F.ρ advance (F.fiber 0)
  let T : Tour r F.X := ⟨hr, σ, F.ρ, advance, y, rad, cover, next⟩
  apply F.realize T e rfl he de
  intro x
  change G.Adj x.val (e (σ x)).val
  rw [hσ]
  exact hd x

end Frame

theorem at_bound : ∀ (r m : ℕ), 3 ≤ r → m ≤ 2*(1+(r-1)+(r-1)^2) →
    ∀ G : SimpleGraph (Fin m), G.IsRegularOfDegree r → G.egirth = 6 → G.IsHamiltonian := by
  intro r m hr hm G reg girth
  have nr : NeZero r := ⟨by omega⟩
  have D : Plane G r := by
    refine ⟨hr, fun v => ?_, girth, by simpa using hm⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree, reg v]
  obtain ⟨F⟩ := Frame.exists_frame D
  exact F.hamiltonian

end PlaneTour
end

theorem OMA.solution : OMA.R_mse_4987006_R1_H2_R2.H2 := by
  exact PlaneTour.at_bound
