import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib
/-!
# Excess four: two edges

Proved here: two separate edges between vertices of degree 7 do not occur. A surface is a set `D` of darts with origin
`t`, reversal `r` and rotation `f` of each triangle; `g` is the degree, `A` adjacency. It is flat off `C`, connected,
simply connected, develops onto the triangular lattice with a deficit of six darts, and satisfies the weighted degree
budget. No point of the plane occurs.

Extracted from drdedge/erdos-oler-lean (Claude Code) and adapted by Claude Code (claude-opus-5-6). Source of the mathematics:
G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1 (withdrawn by its authors in version 2,
which cites an earlier Japanese computer-assisted proof). No new result is claimed; this is a formalization.
-/
namespace ErdosOler.Close1
end ErdosOler.Close1
namespace ErdosOler.Disk
end ErdosOler.Disk
namespace ErdosOler.Foundations.F1
end ErdosOler.Foundations.F1
namespace ErdosOler.GlueA
end ErdosOler.GlueA
namespace ErdosOler.GlueB
end ErdosOler.GlueB
namespace ErdosOler.M1
end ErdosOler.M1
namespace ErdosOler.M2
end ErdosOler.M2
namespace ErdosOler.M3
end ErdosOler.M3
namespace ErdosOler.M3.PlaneMap
end ErdosOler.M3.PlaneMap
namespace ErdosOler.M4
end ErdosOler.M4
namespace ErdosOler.M6Struct
end ErdosOler.M6Struct
namespace ErdosOler.Structure
end ErdosOler.Structure
section
namespace ErdosOler.M4
structure Eisenstein where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr
namespace Eisenstein
lemma ext {u v : Eisenstein} (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  cases u; cases v; congr
instance : Zero Eisenstein := ⟨⟨0, 0⟩⟩
instance : One Eisenstein := ⟨⟨1, 0⟩⟩
instance : Add Eisenstein := ⟨fun u v => ⟨u.re + v.re, u.im + v.im⟩⟩
instance : Neg Eisenstein := ⟨fun u => ⟨-u.re, -u.im⟩⟩
instance : Sub Eisenstein := ⟨fun u v => ⟨u.re - v.re, u.im - v.im⟩⟩
instance : Mul Eisenstein :=
  ⟨fun u v => ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re + u.im * v.im⟩⟩
@[simp] lemma zero_re : (0 : Eisenstein).re = 0 := rfl
@[simp] lemma zero_im : (0 : Eisenstein).im = 0 := rfl
@[simp] lemma one_re : (1 : Eisenstein).re = 1 := rfl
@[simp] lemma one_im : (1 : Eisenstein).im = 0 := rfl
@[simp] lemma add_re (u v : Eisenstein) : (u + v).re = u.re + v.re := rfl
@[simp] lemma add_im (u v : Eisenstein) : (u + v).im = u.im + v.im := rfl
@[simp] lemma neg_re (u : Eisenstein) : (-u).re = -u.re := rfl
@[simp] lemma neg_im (u : Eisenstein) : (-u).im = -u.im := rfl
@[simp] lemma sub_re (u v : Eisenstein) : (u - v).re = u.re - v.re := rfl
@[simp] lemma sub_im (u v : Eisenstein) : (u - v).im = u.im - v.im := rfl
@[simp] lemma mul_re (u v : Eisenstein) : (u * v).re = u.re * v.re - u.im * v.im := rfl
@[simp] lemma mul_im (u v : Eisenstein) :
    (u * v).im = u.re * v.im + u.im * v.re + u.im * v.im := rfl
instance : CommRing Eisenstein where
  add_assoc a b c := by apply Eisenstein.ext <;> simp <;> ring
  zero_add a := by apply Eisenstein.ext <;> simp
  add_zero a := by apply Eisenstein.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply Eisenstein.ext <;> simp
  add_comm a b := by apply Eisenstein.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply Eisenstein.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Eisenstein.ext <;> simp <;> ring
  one_mul a := by apply Eisenstein.ext <;> simp
  mul_one a := by apply Eisenstein.ext <;> simp
  left_distrib a b c := by apply Eisenstein.ext <;> simp <;> ring
  right_distrib a b c := by apply Eisenstein.ext <;> simp <;> ring
  zero_mul a := by apply Eisenstein.ext <;> simp
  mul_zero a := by apply Eisenstein.ext <;> simp
  mul_comm a b := by apply Eisenstein.ext <;> simp <;> ring
def rot (k : ZMod 6) : Eisenstein :=
  match k.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 1⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨0, -1⟩
  | _ => ⟨1, -1⟩
@[simp] lemma rot_zero : rot 0 = 1 := rfl
@[simp] lemma rot_two : rot 2 = ⟨-1, 1⟩ := rfl
@[simp] lemma rot_three : rot 3 = -1 := rfl
@[simp] lemma rot_five : rot 5 = ⟨1, -1⟩ := rfl
lemma rot_add (j k : ZMod 6) : rot (j + k) = rot j * rot k := by
  fin_cases j <;> fin_cases k <;> decide
lemma rot_add_three (k : ZMod 6) : rot (k + 3) = -rot k := by
  fin_cases k <;> decide
lemma rot_neg_mul (k : ZMod 6) : rot (-k) * rot k = 1 := by
  rw [← rot_add, neg_add_cancel, rot_zero]
lemma rot_mul_neg (k : ZMod 6) : rot k * rot (-k) = 1 := by
  rw [mul_comm, rot_neg_mul]
lemma rot_triangle_sum (k : ZMod 6) : rot k + rot (k + 2) + rot (k + 4) = 0 := by
  fin_cases k <;> decide
lemma rot_add_two (k : ZMod 6) : rot k + rot (k + 2) = rot (k + 1) := by
  fin_cases k <;> decide
def det (u v : Eisenstein) : ℤ :=
  u.re * v.im - u.im * v.re
@[simp] lemma det_self (u : Eisenstein) : det u u = 0 := by simp [det]; ring
lemma det_add_left (u₁ u₂ v : Eisenstein) : det (u₁ + u₂) v = det u₁ v + det u₂ v := by
  simp [det]; ring
lemma det_add_right (u v₁ v₂ : Eisenstein) : det u (v₁ + v₂) = det u v₁ + det u v₂ := by
  simp [det]; ring
end Eisenstein
end ErdosOler.M4
end
section
namespace ErdosOler.M4
structure DartTriangulation (V : Type*) (D : Type*) where
  tail : D → V
  rev : Equiv.Perm D
  fnext : Equiv.Perm D
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  fnext_cube : ∀ d, fnext (fnext (fnext d)) = d
  fnext_ne : ∀ d, fnext d ≠ d
  tail_fnext : ∀ d, tail (fnext d) = tail (rev d)
  fiber_finite : ∀ v : V, { d : D | tail d = v }.Finite
  vrot_transitive : ∀ d₁ d₂, tail d₁ = tail d₂ →
    ∃ n : ℕ, ((fnext.symm.trans rev) ^[n]) d₁ = d₂
  nonempty_fiber : ∀ v : V, ∃ d : D, tail d = v
namespace DartTriangulation
variable {V D : Type*} (T : DartTriangulation V D)
def head (d : D) : V := T.tail (T.rev d)
def vrot : Equiv.Perm D := T.fnext.symm.trans T.rev
@[simp] lemma vrot_apply (d : D) : T.vrot d = T.rev (T.fnext.symm d) := rfl
@[simp] lemma fnext_symm_eq (d : D) : T.fnext.symm d = T.fnext (T.fnext d) := by
  apply T.fnext.injective
  simp [T.fnext_cube]
@[simp] lemma tail_vrot (d : D) : T.tail (T.vrot d) = T.tail d := by
  have h := T.tail_fnext (T.fnext.symm d)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm
@[simp] lemma tail_vrot_iterate (n : ℕ) (d : D) :
    T.tail ((T.vrot ^[n]) d) = T.tail d := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', T.tail_vrot, ih]
@[simp] lemma head_rev (d : D) : T.head (T.rev d) = T.tail d := by
  simp [head, T.rev_rev]
@[simp] lemma tail_fnext_eq_head (d : D) : T.tail (T.fnext d) = T.head d :=
  T.tail_fnext d
@[simp] lemma head_fnext_sq (d : D) : T.head (T.fnext (T.fnext d)) = T.tail d := by
  rw [← T.tail_fnext_eq_head, T.fnext_cube]
noncomputable def dartFiber (v : V) : Finset D :=
  (T.fiber_finite v).toFinset
@[simp] lemma mem_dartFiber {v : V} {d : D} : d ∈ T.dartFiber v ↔ T.tail d = v := by
  simp [dartFiber]
noncomputable def deg (v : V) : ℕ := (T.dartFiber v).card
lemma deg_pos (v : V) : 0 < T.deg v := by
  rcases T.nonempty_fiber v with ⟨d, hd⟩
  exact Finset.card_pos.mpr ⟨d, (T.mem_dartFiber).mpr hd⟩
noncomputable def defect (v : V) : ℤ := (T.deg v : ℤ) - 6
def Adj (u v : V) : Prop := ∃ d : D, T.tail d = u ∧ T.head d = v
lemma adj_symm {u v : V} (h : T.Adj u v) : T.Adj v u := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨T.rev d, h2, by simp [h1]⟩
def NoLoops : Prop := ∀ d : D, T.tail d ≠ T.head d
def NoParallelEdges : Prop := ∀ d₁ d₂ : D, T.tail d₁ = T.tail d₂ → T.head d₁ = T.head d₂ → d₁ = d₂
def IsSimple : Prop := T.NoLoops ∧ T.NoParallelEdges
def IsFacialTriple (u v w : V) : Prop :=
  ∃ d : D, T.tail d = u ∧ T.tail (T.fnext d) = v ∧ T.tail (T.fnext (T.fnext d)) = w
def AllThreeCyclesFacial : Prop :=
  ∀ u v w : V, T.Adj u v → T.Adj v w → T.Adj w u →
    T.IsFacialTriple u v w ∨ T.IsFacialTriple u w v
noncomputable def posExcessOn (S : Finset V) : ℤ :=
  ∑ v ∈ S, max (T.defect v) 0
noncomputable def negExcessOn (S : Finset V) : ℤ :=
  ∑ v ∈ S, max (-T.defect v) 0
lemma posExcessOn_eq_negExcessOn {S : Finset V} (hsum : ∑ v ∈ S, T.defect v = 0) :
    T.posExcessOn S = T.negExcessOn S := by
  unfold posExcessOn negExcessOn
  have hdiff : ∑ v ∈ S, (max (T.defect v) 0 - max (-T.defect v) 0) = ∑ v ∈ S, T.defect v := by
    apply Finset.sum_congr rfl
    intro v _
    omega
  rw [Finset.sum_sub_distrib] at hdiff
  linarith
end DartTriangulation
def stdRev : Equiv.Perm (Eisenstein × ZMod 6) where
  toFun p := (p.1 + Eisenstein.rot p.2, p.2 + 3)
  invFun p := (p.1 + Eisenstein.rot p.2, p.2 + 3)
  left_inv p := by
    apply Prod.ext
    · dsimp; rw [Eisenstein.rot_add_three]; ring
    · dsimp
      have h33 : (3 : ZMod 6) + 3 = 0 := by decide
      calc p.2 + 3 + 3 = p.2 + (3 + 3) := by ring
        _ = p.2 := by rw [h33, add_zero]
  right_inv p := by
    apply Prod.ext
    · dsimp; rw [Eisenstein.rot_add_three]; ring
    · dsimp
      have h33 : (3 : ZMod 6) + 3 = 0 := by decide
      calc p.2 + 3 + 3 = p.2 + (3 + 3) := by ring
        _ = p.2 := by rw [h33, add_zero]
def stdFnext : Equiv.Perm (Eisenstein × ZMod 6) where
  toFun p := (p.1 + Eisenstein.rot p.2, p.2 + 2)
  invFun p := (p.1 + Eisenstein.rot (p.2 + 1), p.2 + 4)
  left_inv p := by
    dsimp
    have h1 : p.2 + 2 + 1 = p.2 + 3 := by ring
    have h2 : p.2 + 2 + 4 = p.2 := by
      have : (2 : ZMod 6) + 4 = 0 := by decide
      calc p.2 + 2 + 4 = p.2 + (2 + 4) := by ring
        _ = p.2 + 0 := by rw [this]
        _ = p.2 := add_zero _
    apply Prod.ext
    · dsimp; rw [h1, Eisenstein.rot_add_three]; ring
    · exact h2
  right_inv p := by
    dsimp
    have h1 : p.2 + 4 + 2 = p.2 := by
      have : (4 : ZMod 6) + 2 = 0 := by decide
      calc p.2 + 4 + 2 = p.2 + (4 + 2) := by ring
        _ = p.2 + 0 := by rw [this]
        _ = p.2 := add_zero _
    apply Prod.ext
    · dsimp
      rw [add_assoc, show Eisenstein.rot (p.2 + 1) + Eisenstein.rot (p.2 + 4) = 0 by
        have h4 : p.2 + 4 = (p.2 + 1) + 3 := by ring
        rw [h4, Eisenstein.rot_add_three]; ring]
      simp
    · exact h1
lemma stdVrot_eq (p : Eisenstein × ZMod 6) :
    (stdFnext.symm.trans stdRev) p = (p.1, p.2 + 1) := by
  change stdRev (stdFnext.symm p) = (p.1, p.2 + 1)
  dsimp [stdRev, stdFnext]
  have h1 : Eisenstein.rot (p.2 + 1) + Eisenstein.rot (p.2 + 4) = 0 := by
    have h4 : p.2 + 4 = (p.2 + 1) + 3 := by ring
    rw [h4, Eisenstein.rot_add_three]; ring
  have h2 : p.2 + 4 + 3 = p.2 + 1 := by
    have : (4 : ZMod 6) + 3 = 1 := by decide
    calc p.2 + 4 + 3 = p.2 + (4 + 3) := by ring
      _ = p.2 + 1 := by rw [this]
  apply Prod.ext
  · dsimp; rw [add_assoc, h1, add_zero]
  · exact h2
lemma stdVrot_iterate (n : ℕ) (p : Eisenstein × ZMod 6) :
    ((stdFnext.symm.trans stdRev) ^[n]) p = (p.1, p.2 + (n : ZMod 6)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, stdVrot_eq]
    apply Prod.ext
    · rfl
    · dsimp; push_cast; ring
def stdLattice : DartTriangulation Eisenstein (Eisenstein × ZMod 6) where
  tail := Prod.fst
  rev := stdRev
  fnext := stdFnext
  rev_rev p := by
    dsimp [stdRev]
    apply Prod.ext
    · dsimp; rw [Eisenstein.rot_add_three]; ring
    · dsimp
      have : (3 : ZMod 6) + 3 = 0 := by decide
      calc p.2 + 3 + 3 = p.2 + (3 + 3) := by ring
        _ = p.2 := by rw [this, add_zero]
  rev_ne p h := by
    have h2 := congrArg Prod.snd h
    dsimp [stdRev] at h2
    have h3 : (3 : ZMod 6) = 0 := by
      have := add_left_cancel (a := p.2) (by simpa using h2)
      exact this
    exact absurd h3 (by decide)
  fnext_cube p := by
    dsimp [stdFnext]
    apply Prod.ext
    · dsimp
      rw [add_assoc, add_assoc]
      have := Eisenstein.rot_triangle_sum p.2
      have h4 : p.2 + 2 + 2 = p.2 + 4 := by ring
      rw [h4, ← add_assoc (Eisenstein.rot p.2), this, add_zero]
    · dsimp
      have : (2 : ZMod 6) + 2 + 2 = 0 := by decide
      calc p.2 + 2 + 2 + 2 = p.2 + (2 + 2 + 2) := by ring
        _ = p.2 := by rw [this, add_zero]
  fnext_ne p h := by
    have h2 := congrArg Prod.snd h
    dsimp [stdFnext] at h2
    have h3 : (2 : ZMod 6) = 0 := add_left_cancel (a := p.2) (by simpa using h2)
    exact absurd h3 (by decide)
  tail_fnext p := rfl
  fiber_finite v := by
    have hsub : { p : Eisenstein × ZMod 6 | p.1 = v } ⊆ (Finset.univ.image fun k : ZMod 6 => (v, k) : Set _) := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨p.2, Prod.ext hp.symm rfl⟩
    exact (Finset.finite_toSet _).subset hsub
  vrot_transitive p₁ p₂ h := by
    refine ⟨(p₂.2 - p₁.2).val, ?_⟩
    rw [stdVrot_iterate]
    apply Prod.ext
    · exact h
    · dsimp; rw [ZMod.natCast_zmod_val]; ring
  nonempty_fiber v := ⟨(v, 0), rfl⟩
def stdTriangleBoundary (R : ℕ) : Finset (Eisenstein × ZMod 6) :=
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk (i : ℤ) 0, (0 : ZMod 6))) ∪
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk ((R : ℤ) - (i : ℤ)) (i : ℤ), (2 : ZMod 6))) ∪
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk 0 ((R : ℤ) - (i : ℤ)), (4 : ZMod 6)))
structure LatticeExterior {V D : Type*} [DecidableEq V] [DecidableEq D]
    (T : DartTriangulation V D) where
  coreV : Finset V
  regular_outside_core : ∀ v, v ∉ coreV → T.defect v = 0
  sum_defect_zero : ∑ v ∈ coreV, T.defect v = 0
namespace LatticeExterior
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
noncomputable def posExcess (E : LatticeExterior T) : ℤ :=
  T.posExcessOn E.coreV
noncomputable def negExcess (E : LatticeExterior T) : ℤ :=
  T.negExcessOn E.coreV
lemma posExcess_eq_negExcess (E : LatticeExterior T) :
    E.posExcess = E.negExcess :=
  T.posExcessOn_eq_negExcessOn E.sum_defect_zero
end LatticeExterior
structure PlaneTriangulation (V D : Type*) [DecidableEq V] [DecidableEq D] where
  tri : DartTriangulation V D
  ext : LatticeExterior tri
  simple : tri.IsSimple
  min_deg_four : ∀ v : V, 4 ≤ tri.deg v
  all_three_cycles_facial : tri.AllThreeCyclesFacial
end ErdosOler.M4
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
abbrev LDart := Eisenstein × ZMod 6
lemma deg_eq_minimalPeriod {V D : Type*} (T : DartTriangulation V D) (d : D) :
    T.deg (T.tail d) = Function.minimalPeriod T.vrot d := by
  classical
  obtain ⟨m, hm⟩ := T.vrot_transitive (T.vrot d) d (T.tail_vrot d)
  have hper : (T.vrot ^[m + 1]) d = d := by
    rw [Function.iterate_succ_apply]; exact hm
  set n := Function.minimalPeriod T.vrot d
  have hn : 0 < n := Function.IsPeriodicPt.minimalPeriod_pos (Nat.succ_pos m) hper
  have himg : (Finset.range n).image (fun i => (T.vrot ^[i]) d) = T.dartFiber (T.tail d) := by
    ext e
    rw [Finset.mem_image, DartTriangulation.mem_dartFiber]
    constructor
    · rintro ⟨i, _, rfl⟩; exact T.tail_vrot_iterate i d
    · intro he
      obtain ⟨j, hj⟩ := T.vrot_transitive d e he.symm
      refine ⟨j % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
      rw [Function.iterate_mod_minimalPeriod_eq]; exact hj
  rw [DartTriangulation.deg, ← himg, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  exact Function.iterate_injOn_Iio_minimalPeriod
    (by simpa using hi) (by simpa using hj) h
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
def vec6 (a₀ a₁ a₂ a₃ a₄ a₅ : ℤ) (k : ZMod 6) : ℤ := (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → ℤ) k
lemma stdRev_stdRev (p : LDart) : stdRev (stdRev p) = p := stdLattice.rev_rev p
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
def IsConnected {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ u v, Relation.ReflTransGen T.Adj u v
variable {R : ℕ} {Q : LDart → Prop}
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
section Flows
variable {V D : Type*} {T : DartTriangulation V D}
def SStep (T : DartTriangulation V D) (S : Finset D) (u v : V) : Prop :=
  ∃ d ∈ S, T.tail d = u ∧ T.head d = v
variable {V D : Type*} {T : DartTriangulation V D} [DecidableEq V] [DecidableEq D]
lemma exists_flow {A : Type*} [AddCommGroup A] {S : Finset D} (hS : ∀ d ∈ S, T.rev d ∈ S)
    {u v : V} (h : Relation.ReflTransGen (SStep T S) u v) (m : A) :
    ∃ β : D → A, (∀ d, β (T.rev d) = -β d) ∧ (∀ d, d ∉ S → β d = 0) ∧
      ∀ w, ∑ d ∈ T.dartFiber w, β d = (if v = w then m else 0) - (if u = w then m else 0) := by
  induction h with
  | refl => exact ⟨fun _ => 0, fun _ => neg_zero.symm, fun _ _ => rfl, fun w => by simp⟩
  | tail _ h ih =>
    obtain ⟨β, h1, h2, h3⟩ := ih
    obtain ⟨e, he, rfl, rfl⟩ := h
    let γ : D → A := fun d => (if d = T.rev e then m else 0) - (if d = e then m else 0)
    refine ⟨fun d => β d + γ d, fun d => ?_, fun d hd => ?_, fun w => ?_⟩
    · have e1 : (T.rev d = T.rev e) ↔ d = e := T.rev.injective.eq_iff
      have e2 : (T.rev d = e) ↔ d = T.rev e :=
        ⟨fun h => by rw [← h, T.rev_rev], fun h => by rw [h, T.rev_rev]⟩
      simp only [γ, h1, e1, e2]; abel
    · have e1 : d ≠ e := fun h => hd (h ▸ he)
      have e2 : d ≠ T.rev e := fun h => hd (h ▸ hS e he)
      simp only [γ, h2 d hd, if_neg e1, if_neg e2]; abel
    · rw [Finset.sum_add_distrib, h3]
      simp only [γ, Finset.sum_sub_distrib, Finset.sum_ite_eq', DartTriangulation.mem_dartFiber]
      change _ + ((if T.head e = w then m else 0) - _) = _
      abel
lemma exists_flow_sum {A : Type*} [AddCommGroup A] {S : Finset D} (hS : ∀ d ∈ S, T.rev d ∈ S)
    {u : V} {U : Finset V} (h : ∀ v ∈ U, Relation.ReflTransGen (SStep T S) u v) (f : V → A)
    (hf : ∀ v, v ∉ U → f v = 0) (h0 : ∑ v ∈ U, f v = 0) :
    ∃ β : D → A, (∀ d, β (T.rev d) = -β d) ∧ (∀ d, d ∉ S → β d = 0) ∧
      ∀ w, ∑ d ∈ T.dartFiber w, β d = f w := by
  have key : ∀ U' ⊆ U, ∃ β : D → A, (∀ d, β (T.rev d) = -β d) ∧ (∀ d, d ∉ S → β d = 0) ∧
      ∀ w, ∑ d ∈ T.dartFiber w, β d =
        (if w ∈ U' then f w else 0) - (if u = w then ∑ v ∈ U', f v else 0) := by
    intro U'
    induction U' using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 0, fun _ => neg_zero.symm, fun _ _ => rfl, fun w => by simp⟩
    | insert v U' hv ih =>
      intro hU
      obtain ⟨β, h1, h2, h3⟩ := ih fun x hx => hU (Finset.mem_insert_of_mem hx)
      obtain ⟨γ, g1, g2, g3⟩ := exists_flow hS (h v (hU (Finset.mem_insert_self _ _))) (f v)
      refine ⟨fun d => γ d + β d, fun d => by change _ + _ = -(_ + _); rw [h1, g1]; abel,
        fun d hd => by change _ + _ = _; rw [h2 d hd, g2 d hd, add_zero], fun w => ?_⟩
      rw [Finset.sum_add_distrib, h3, g3, Finset.sum_insert hv]
      by_cases e1 : v = w
      · subst e1
        rw [if_pos rfl, if_neg hv, if_pos (Finset.mem_insert_self _ _)]
        by_cases e2 : u = v
        · rw [if_pos e2, if_pos e2, if_pos e2]; abel
        · rw [if_neg e2, if_neg e2, if_neg e2]; abel
      · have : (w ∈ insert v U') ↔ w ∈ U' := by
          rw [Finset.mem_insert]; exact ⟨fun h => h.resolve_left fun h => e1 h.symm, Or.inr⟩
        simp only [this, if_neg e1]
        by_cases e2 : u = w
        · rw [if_pos e2, if_pos e2, if_pos e2]; abel
        · rw [if_neg e2, if_neg e2, if_neg e2]; abel
  obtain ⟨β, h1, h2, h3⟩ := key U subset_rfl
  refine ⟨β, h1, h2, fun w => ?_⟩
  rw [h3, h0]
  split_ifs with h4 <;> simp [hf w, *]
omit [DecidableEq V] in
lemma exists_half (T : DartTriangulation V D) (S : Finset D) :
    ∃ Q ⊆ S, (∀ d ∈ Q, T.rev d ∉ Q) ∧ ∀ d ∈ S, d ∈ Q ∨ T.rev d ∈ Q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a S _ ih =>
    obtain ⟨Q, h1, h2, h3⟩ := ih
    by_cases h : a ∈ Q ∨ T.rev a ∈ Q
    · refine ⟨Q, h1.trans (Finset.subset_insert _ _), h2, fun d hd => ?_⟩
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact h
      · exact h3 d hd
    · push Not at h
      refine ⟨insert a Q, Finset.insert_subset_insert _ h1, fun d hd hr => ?_, fun d hd => ?_⟩
      · rcases Finset.mem_insert.mp hd with rfl | hd <;> rcases Finset.mem_insert.mp hr with hr | hr
        · exact T.rev_ne _ hr
        · exact h.2 hr
        · exact h.2 (by rw [← hr, T.rev_rev]; exact hd)
        · exact h2 d hd hr
      · rcases Finset.mem_insert.mp hd with rfl | hd
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact (h3 d hd).imp (Finset.mem_insert_of_mem) (Finset.mem_insert_of_mem)
omit [DecidableEq D] in
lemma sum_tails {A : Type*} [AddCommGroup A] {S : Finset D} {U : Finset V}
    (hU : ∀ d ∈ S, T.tail d ∈ U) (f : D → A) (hf : ∀ d, d ∉ S → f d = 0) :
    ∑ v ∈ U, ∑ d ∈ T.dartFiber v, f d = ∑ d ∈ S, f d := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hU]
  refine Finset.sum_congr rfl fun v _ => ?_
  refine (Finset.sum_subset_zero_on_sdiff (fun d hd => ?_) (fun d hd => ?_) fun _ _ => rfl).symm
  · exact (DartTriangulation.mem_dartFiber _).mpr (Finset.mem_filter.mp hd).2
  · obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hd
    exact hf d fun h => h2 (Finset.mem_filter.mpr ⟨h, (DartTriangulation.mem_dartFiber _).mp h1⟩)
end Flows
section Glued
def Exact {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ c : D → ℤ, (Function.support c).Finite → (∀ d, c (T.rev d) = -c d) →
    (∀ v, ∑ d ∈ T.dartFiber v, c d = 0) →
    ∃ h : D → ℤ, (Function.support h).Finite ∧ (∀ d, h (T.fnext d) = h d) ∧
      ∀ d, h (T.rev d) = h d + c d
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
section Glued
structure IsDir {V D : Type*} (T : DartTriangulation V D) (β : D → ZMod 6) (k : D → ZMod 6) :
    Prop where
  fnext : ∀ d, k (T.fnext d) = k d + 2
  rev : ∀ d, k (T.rev d) = k d + 3 + β d
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
section Geodesic
variable {V D : Type*} (T : DartTriangulation V D)
lemma head_vrot (d : D) : T.head (T.vrot d) = T.head (T.fnext d) := by
  rw [T.vrot_apply, T.head_rev, T.fnext_symm_eq, T.tail_fnext_eq_head]
variable {T}
def Lip (T : DartTriangulation V D) (f : V → ℕ) : Prop := ∀ d, f (T.tail d) ≤ f (T.head d) + 1
structure Geo (T : DartTriangulation V D) (f : V → ℕ) (n : ℕ) (e : ℕ → D) : Prop where
  lip : Lip T f
  next : ∀ i, i + 1 < n → T.tail (e (i + 1)) = T.head (e i)
  tail : ∀ i, i < n → f (T.tail (e i)) + i = n
  head : ∀ i, i < n → f (T.head (e i)) + i + 1 = n
def pathCount [DecidableEq D] (T : DartTriangulation V D) (n : ℕ) (e : ℕ → D) (d : D) : ℤ :=
  ∑ i ∈ Finset.range n, ((if d = e i then 1 else 0) - (if d = T.rev (e i) then 1 else 0))
structure Course (T : DartTriangulation V D) [DecidableEq D] (f : V → ℕ) (n : ℕ) (e : ℕ → D)
    (ε : D → ℤ) (k : D → ZMod 6) (a : ℕ → ℕ) : Prop where
  geo : Geo T f n e
  dir : IsDir T (fun d => ((pathCount T n e d + ε d : ℤ) : ZMod 6)) k
  anti : ∀ d, ε (T.rev d) = -ε d
  pos : ∀ l, l + 1 < n → 0 < a l
  lt : ∀ l, l + 1 < n → a l < T.deg (T.tail (e (l + 1)))
  angle : ∀ l, l + 1 < n → (T.vrot ^[a l]) (e (l + 1)) = T.rev (e l)
  deg : ∀ l, l + 1 < n → (T.deg (T.tail (e (l + 1))) : ℤ) =
    6 + ∑ d ∈ T.dartFiber (T.tail (e (l + 1))), ε d
def gap (k t : ZMod 6) : Eisenstein := Eisenstein.rot k - Eisenstein.rot (k + t)
namespace Course
variable [DecidableEq V] [DecidableEq D] {f : V → ℕ} {n : ℕ} {e : ℕ → D} {k : D → ZMod 6}
  {a : ℕ → ℕ}
def single (T : DartTriangulation V D) (x : D) (d : D) : ℤ :=
  (if d = x then 1 else 0) - (if d = T.rev x then 1 else 0)
omit [DecidableEq V] [DecidableEq D] in
lemma angle_inj {d : D} {i j : ℕ} (hi : i < T.deg (T.tail d)) (hj : j < T.deg (T.tail d))
    (h : (T.vrot ^[i]) d = (T.vrot ^[j]) d) : i = j := by
  rw [deg_eq_minimalPeriod] at hi hj
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
end Course
end Geodesic
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
def Closes {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ (S : Finset D) (β : D → ZMod 6), (∀ d ∈ S, T.rev d ∉ S) → (∀ d, β (T.rev d) = -β d) →
    (∀ d, d ∉ S → T.rev d ∉ S → β d = 0) →
    (∀ v, (T.deg v : ZMod 6) = ∑ d ∈ T.dartFiber v, β d) →
    ∃ k, IsDir T β k ∧ ∑ d ∈ S, gap (k d) (β d) = 0
section Abstract
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
lemma fiber_single (x : D) (v : V) : ∑ d ∈ T.dartFiber v, Course.single T x d =
    (if T.tail x = v then 1 else 0) - (if T.head x = v then 1 else 0) := by
  unfold Course.single
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [DartTriangulation.mem_dartFiber]
  rfl
omit [DecidableEq V] in
lemma single_rev (x d : D) : Course.single T x (T.rev d) = -Course.single T x d := by
  have h1 : T.rev d = x ↔ d = T.rev x :=
    ⟨fun h => by rw [← h, T.rev_rev], fun h => by rw [h, T.rev_rev]⟩
  have h2 : T.rev d = T.rev x ↔ d = x := T.rev.injective.eq_iff
  unfold Course.single
  simp only [h1, h2]; ring
end Abstract
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
section Forms
variable {V D : Type*} {T : DartTriangulation V D}
lemma finsum_perm (σ : Equiv.Perm D) (g : D → ℤ) : ∑ᶠ d, g (σ d) = ∑ᶠ d, g d :=
  finsum_comp_equiv σ
lemma pairing_zero (hE : Exact T) {c η : D → ℤ} (hc : (Function.support c).Finite)
    (hanti : ∀ d, c (T.rev d) = -c d) (hdiv : ∀ v, ∑ d ∈ T.dartFiber v, c d = 0)
    (hη : ∀ d, η (T.rev d) = -η d)
    (hface : ∀ d, η d + η (T.fnext d) + η (T.fnext (T.fnext d)) = 0) :
    ∑ᶠ d, c d * η d = 0 := by
  obtain ⟨h, hfin, hf, hr⟩ := hE c hc hanti hdiv
  have fin1 : ∀ g : D → ℤ, (Function.support fun d => h d * g d).Finite := fun g =>
    hfin.subset fun d hd => left_ne_zero_of_mul hd
  have h1 : ∑ᶠ d, h d * η d = 0 := by
    have e1 : ∑ᶠ d, h d * η (T.fnext d) = ∑ᶠ d, h d * η d := by
      rw [← finsum_perm T.fnext fun d => h d * η d]
      simp only [hf]
    have e2 : ∑ᶠ d, h d * η (T.fnext (T.fnext d)) = ∑ᶠ d, h d * η d := by
      rw [← e1, ← finsum_perm T.fnext fun d => h d * η (T.fnext d)]
      simp only [hf]
    have e3 : ∑ᶠ d, (h d * η d + h d * η (T.fnext d) + h d * η (T.fnext (T.fnext d))) = 0 := by
      rw [← finsum_zero (α := D)]
      refine finsum_congr fun d => ?_
      rw [← mul_add, ← mul_add, hface, mul_zero]
    have f12 : (Function.support fun d => h d * η d + h d * η (T.fnext d)).Finite :=
      hfin.subset fun d hd h0 => hd (by simp only [h0, zero_mul, add_zero])
    rw [finsum_add_distrib f12 (fin1 fun d => η (T.fnext (T.fnext d))),
      finsum_add_distrib (fin1 η) (fin1 fun d => η (T.fnext d)), e1, e2] at e3
    omega
  have h2 : ∑ᶠ d, h (T.rev d) * η d = 0 := by
    have : ∑ᶠ d, h (T.rev d) * η d = ∑ᶠ d, -(h d * η d) := by
      rw [← finsum_perm T.rev fun d => h (T.rev d) * η d]
      refine finsum_congr fun d => ?_
      rw [T.rev_rev, hη, mul_neg]
    rw [this, finsum_neg_distrib, h1, neg_zero]
  have h3 : ∀ d, h (T.rev d) * η d = h d * η d + c d * η d := fun d => by rw [hr, add_mul]
  rw [finsum_congr h3, finsum_add_distrib (fin1 _) (hc.subset fun d hd => left_ne_zero_of_mul hd),
    h1, zero_add] at h2
  exact h2
inductive Reach [DecidableEq D] (T : DartTriangulation V D) (η : D → ℤ) (v₀ : V) :
    V → ℤ → (D → ℤ) → Prop
  | base : Reach T η v₀ v₀ 0 fun _ => 0
  | step {v : V} {h : ℤ} {c : D → ℤ} (d : D) (hd : T.tail d = v) : Reach T η v₀ v h c →
      Reach T η v₀ (T.head d) (h + η d) fun x => c x + Course.single T d x
lemma single_support [DecidableEq D] (x : D) :
    (Function.support (Course.single T x)).Finite :=
  (Set.toFinite {x, T.rev x}).subset fun d hd => by
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    refine hd ?_
    unfold Course.single
    rw [if_neg h.1, if_neg h.2, sub_zero]
lemma single_pair [DecidableEq D] {η : D → ℤ} (hη : ∀ d, η (T.rev d) = -η d) (x : D) :
    ∑ᶠ d, Course.single T x d * η d = 2 * η x := by
  have h : (Function.support fun d => Course.single T x d * η d) ⊆ (({x, T.rev x} : Finset D) : Set D) :=
    fun d hd => by
      by_contra h
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] at h
      refine hd ?_
      unfold Course.single
      simp only [if_neg h.1, if_neg h.2, sub_zero, zero_mul]
  rw [finsum_eq_sum_of_support_subset _ h, Finset.sum_pair (T.rev_ne x).symm]
  unfold Course.single
  rw [if_pos rfl, if_neg (T.rev_ne x).symm, if_neg (T.rev_ne x), if_pos rfl, hη]
  ring
lemma Reach.facts [DecidableEq V] [DecidableEq D] {η : D → ℤ} (hη : ∀ d, η (T.rev d) = -η d)
    {v₀ v : V} {h : ℤ} {c : D → ℤ} (hR : Reach T η v₀ v h c) :
    (Function.support c).Finite ∧ (∀ d, c (T.rev d) = -c d) ∧
      (∀ w, ∑ d ∈ T.dartFiber w, c d = (if v₀ = w then 1 else 0) - (if v = w then 1 else 0)) ∧
      ∑ᶠ d, c d * η d = 2 * h := by
  induction hR with
  | base => refine ⟨by simp, by simp, fun w => by simp, by simp⟩
  | @step v h c d hd _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    refine ⟨(h1.union (single_support d)).subset (Function.support_add _ _), fun x => ?_,
      fun w => ?_, ?_⟩
    · dsimp only; rw [h2, single_rev]; ring
    · rw [Finset.sum_add_distrib, h3, fiber_single, hd]; ring
    · simp only [add_mul]
      rw [finsum_add_distrib (h1.subset fun d hd => left_ne_zero_of_mul hd)
        ((single_support d).subset fun d hd => left_ne_zero_of_mul hd), h4, single_pair hη]
      ring
theorem exists_height (hE : Exact T) (hc : IsConnected T) {η : D → ℤ}
    (hη : ∀ d, η (T.rev d) = -η d)
    (hface : ∀ d, η d + η (T.fnext d) + η (T.fnext (T.fnext d)) = 0) :
    ∃ H : V → ℤ, ∀ d, H (T.head d) = H (T.tail d) + η d := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · exact ⟨fun _ => 0, fun d => (hV.false (T.tail d)).elim⟩
  have hex : ∀ v, ∃ h c, Reach T η v₀ v h c := fun v => by
    induction hc v₀ v with
    | refl => exact ⟨_, _, Reach.base⟩
    | tail _ h ih =>
      obtain ⟨a, c, ih⟩ := ih
      obtain ⟨d, hd, rfl⟩ := h
      exact ⟨_, _, Reach.step d hd ih⟩
  have huniq : ∀ v h c h' c', Reach T η v₀ v h c → Reach T η v₀ v h' c' → h = h' := by
    intro v h c h' c' h1 h2
    obtain ⟨a1, a2, a3, a4⟩ := h1.facts hη
    obtain ⟨b1, b2, b3, b4⟩ := h2.facts hη
    have h3 := pairing_zero hE (c := fun d => c d - c' d)
      ((a1.union b1).subset (Function.support_sub _ _)) (fun d => by rw [a2, b2]; ring)
      (fun w => by rw [Finset.sum_sub_distrib, a3, b3, sub_self]) hη hface
    simp only [sub_mul] at h3
    rw [finsum_sub_distrib (a1.subset fun d hd => left_ne_zero_of_mul hd)
      (b1.subset fun d hd => left_ne_zero_of_mul hd), a4, b4] at h3
    omega
  choose H c hH using hex
  exact ⟨H, fun d => huniq _ _ _ _ _ (hH _) (Reach.step d rfl (hH _))⟩
def stepH (j : ZMod 6) : ℤ := vec6 0 1 1 0 (-1) (-1) j
end Forms
section Glued
structure Level {V D : Type*} [DecidableEq D] (T : DartTriangulation V D) (x y : D)
    (j : D → ZMod 6) (H : V → ℤ) : Prop where
  dir : IsDir T (fun d => ((Course.single T y d + Course.single T x d : ℤ) : ZMod 6)) j
  jx : j x = 1
  jy : j y = 4
  ne : y ≠ x
  ne' : y ≠ T.rev x
  height : ∀ d, H (T.head d) = H (T.tail d) + stepH (j d)
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
structure Dev {V D : Type*} (T : DartTriangulation V D) (S : Finset D) (φ : D → LDart) :
    Prop where
  fnext : ∀ d, φ (T.fnext d) = stdFnext (φ d)
  rev : ∀ d, d ∉ S → φ (T.rev d) = stdRev (φ d)
  symm : ∀ d ∈ S, T.rev d ∈ S
def Counts {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ (S : Finset D) (φ : D → LDart), Dev T S φ →
    (∀ l, {d | φ d = l}.Finite) ∧ ∃ F₀ : Finset LDart, (∀ l, l ∉ F₀ → {d | φ d = l}.ncard = 1) ∧
      ∀ F : Finset LDart, F₀ ⊆ F → ∑ l ∈ F, {d | φ d = l}.ncard + 6 = F.card
section Glued
def isom (c : ZMod 6) (t : Eisenstein) : LDart ≃ LDart where
  toFun p := (Eisenstein.rot c * p.1 + t, p.2 + c)
  invFun p := (Eisenstein.rot (-c) * (p.1 - t), p.2 - c)
  left_inv p := by
    refine Prod.ext ?_ (add_sub_cancel_right _ _)
    change Eisenstein.rot (-c) * (Eisenstein.rot c * p.1 + t - t) = p.1
    rw [add_sub_cancel_right, ← mul_assoc, Eisenstein.rot_neg_mul, one_mul]
  right_inv p := by
    refine Prod.ext ?_ (sub_add_cancel _ _)
    change Eisenstein.rot c * (Eisenstein.rot (-c) * (p.1 - t)) + t = p.1
    rw [← mul_assoc, Eisenstein.rot_mul_neg, one_mul, sub_add_cancel]
lemma isom_fnext (c : ZMod 6) (t : Eisenstein) (p : LDart) :
    isom c t (stdFnext p) = stdFnext (isom c t p) := by
  refine Prod.ext ?_ ?_
  · change Eisenstein.rot c * (p.1 + Eisenstein.rot p.2) + t =
      Eisenstein.rot c * p.1 + t + Eisenstein.rot (p.2 + c)
    rw [Eisenstein.rot_add]; ring
  · change p.2 + 2 + c = p.2 + c + 2; ring
lemma isom_rev (c : ZMod 6) (t : Eisenstein) (p : LDart) :
    isom c t (stdRev p) = stdRev (isom c t p) := by
  refine Prod.ext ?_ ?_
  · change Eisenstein.rot c * (p.1 + Eisenstein.rot p.2) + t =
      Eisenstein.rot c * p.1 + t + Eisenstein.rot (p.2 + c)
    rw [Eisenstein.rot_add]; ring
  · change p.2 + 3 + c = p.2 + c + 3; ring
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
variable {V D : Type*} {T : DartTriangulation V D}
variable [DecidableEq V] [DecidableEq D]
omit [DecidableEq V] [DecidableEq D] in
lemma sum_fiber_iterate {A : Type*} [AddCommGroup A] (T : DartTriangulation V D) (m : D → A)
    (d : D) : ∑ x ∈ T.dartFiber (T.tail d), m x =
      ∑ i ∈ Finset.range (T.deg (T.tail d)), m ((T.vrot ^[i]) d) := by
  classical
  have hdeg := deg_eq_minimalPeriod T d
  refine (Finset.sum_bij (fun i _ => (T.vrot ^[i]) d) (fun i _ => ?_) (fun i hi j hj h => ?_)
    (fun x hx => ?_) (fun _ _ => rfl)).symm
  · rw [DartTriangulation.mem_dartFiber, T.tail_vrot_iterate]
  · rw [hdeg, Finset.mem_range] at hi hj
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  · rw [DartTriangulation.mem_dartFiber] at hx
    obtain ⟨n, hn⟩ := T.vrot_transitive d x hx.symm
    refine ⟨n % T.deg (T.tail d), Finset.mem_range.mpr (Nat.mod_lt _ (T.deg_pos _)), ?_⟩
    rw [hdeg]
    exact (Function.iterate_mod_minimalPeriod_eq).trans hn
omit [DecidableEq V] [DecidableEq D] in
lemma exists_corner {A : Type*} [AddCommGroup A] (T : DartTriangulation V D) (m : D → A)
    (h1 : ∀ v, ∑ d ∈ T.dartFiber v, m d = 0) :
    ∃ c : D → A, ∀ d, c (T.vrot d) = c d + m d := by
  classical
  choose b hb using T.nonempty_fiber
  have hex : ∀ d, ∃ n : ℕ, (T.vrot ^[n]) (b (T.tail d)) = d := fun d =>
    T.vrot_transitive _ _ (hb _)
  let n : D → ℕ := fun d => Nat.find (hex d)
  have hn : ∀ d, (T.vrot ^[n d]) (b (T.tail d)) = d := fun d => Nat.find_spec (hex d)
  let W : V → ℕ → A := fun v k => ∑ i ∈ Finset.range k, m ((T.vrot ^[i]) (b v))
  have hdeg : ∀ v, T.deg v = Function.minimalPeriod T.vrot (b v) := fun v => by
    rw [← deg_eq_minimalPeriod, hb]
  have hfull : ∀ v, W v (T.deg v) = 0 := fun v => by
    have := sum_fiber_iterate T m (b v)
    rw [hb] at this
    exact this.symm.trans (h1 v)
  have hlt : ∀ d, n d < T.deg (T.tail d) := fun d => by
    refine lt_of_le_of_lt (Nat.find_min' (hex d) (m := n d % T.deg (T.tail d)) ?_)
      (Nat.mod_lt _ (T.deg_pos _))
    rw [hdeg]
    exact (Function.iterate_mod_minimalPeriod_eq).trans (hn d)
  refine ⟨fun d => W (T.tail d) (n d), fun d => ?_⟩
  have hs : (T.vrot ^[n d + 1]) (b (T.tail d)) = T.vrot d := by
    rw [Function.iterate_succ_apply', hn]
  have hW : W (T.tail d) (n d + 1) = W (T.tail d) (n d) + m d := by
    change ∑ i ∈ Finset.range (n d + 1), _ = _
    rw [Finset.sum_range_succ, hn]
  change W (T.tail (T.vrot d)) (n (T.vrot d)) = _
  have ht := T.tail_vrot d
  rw [← hW, ht]
  have hs' := hn (T.vrot d)
  rw [ht] at hs'
  have hl := hlt (T.vrot d)
  rw [ht] at hl
  rcases Nat.lt_or_ge (n d + 1) (T.deg (T.tail d)) with h | h
  · rw [hdeg] at h hl
    rw [Function.iterate_injOn_Iio_minimalPeriod hl h (hs'.trans hs.symm)]
  · have he : n d + 1 = T.deg (T.tail d) := le_antisymm (hlt d) h
    rw [he, hfull]
    have h0 : (T.vrot ^[0]) (b (T.tail d)) = T.vrot d := by
      rw [← hs, he, hdeg, Function.iterate_minimalPeriod]; rfl
    have hp : 0 < Function.minimalPeriod T.vrot (b (T.tail d)) := by
      rw [← hdeg]; exact T.deg_pos _
    rw [hdeg] at hl
    rw [Function.iterate_injOn_Iio_minimalPeriod hl hp (hs'.trans h0.symm)]
    exact Finset.sum_range_zero _
omit [DecidableEq V] [DecidableEq D] in
lemma fnext_rev (T : DartTriangulation V D) (d : D) : T.vrot (T.fnext (T.rev d)) = d := by
  change T.rev (T.fnext.symm (T.fnext (T.rev d))) = d
  rw [Equiv.symm_apply_apply, T.rev_rev]
theorem exists_dev (hC : Closes T) (hE : Exact T) (hc : IsConnected T) {S : Finset D}
    (hS : ∀ d ∈ S, T.rev d ∈ S) {u : V} {U : Finset V}
    (hU : ∀ v ∈ U, Relation.ReflTransGen (SStep T S) u v) (hSU : ∀ d ∈ S, T.tail d ∈ U)
    (hreg : ∀ v, v ∉ U → T.deg v = 6) (hsum : ∑ v ∈ U, ((T.deg v : ℤ) - 6) = 0) :
    ∃ φ, Dev T S φ := by
  classical
  obtain ⟨Q, hQS, hQ1, hQ2⟩ := exists_half T S
  have six : (6 : ZMod 6) = 0 := rfl
  obtain ⟨β, b1, b2, b3⟩ := exists_flow_sum hS hU (fun v => (T.deg v : ZMod 6))
    (fun v hv => by rw [hreg v hv]; rfl) (by
      have := congrArg (Int.cast : ℤ → ZMod 6) hsum
      push_cast at this
      simpa [six] using this)
  obtain ⟨k, hk, hcl⟩ := hC Q β hQ1 b1 (fun d h1 h2 => b2 d fun h => (hQ2 d h).elim h1 h2)
    fun v => (b3 v).symm
  let g : D → Eisenstein := fun d => Eisenstein.rot (k d) + Eisenstein.rot (k (T.rev d))
  have hg : ∀ d, g d = gap (k d) (β d) := fun d => by
    change _ + _ = _ - _
    rw [hk.rev, show k d + 3 + β d = k d + β d + 3 by ring, Eisenstein.rot_add_three]; ring
  have hgr : ∀ d, g (T.rev d) = g d := fun d => by
    change _ + _ = _ + _
    rw [T.rev_rev, add_comm]
  have hg0 : ∀ d, d ∉ S → g d = 0 := fun d hd => by
    rw [hg, b2 d hd]; unfold gap; rw [add_zero, sub_self]
  let δ₀ : D → Eisenstein := fun d => if d ∈ Q then -g d else 0
  have hδ₀ : ∀ d, d ∉ S → δ₀ d = 0 := fun d hd => if_neg fun h => hd (hQS h)
  have hδsum : ∑ d ∈ S, δ₀ d = 0 := by
    rw [← Finset.sum_subset hQS fun d _ h => if_neg h,
      Finset.sum_congr rfl fun d hd => if_pos hd, Finset.sum_neg_distrib,
      Finset.sum_congr rfl fun d _ => hg d, hcl, neg_zero]
  obtain ⟨γ, g1, g2, g3⟩ := exists_flow_sum hS hU (fun v => -∑ d ∈ T.dartFiber v, δ₀ d)
    (fun v hv => by
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun d hd => hδ₀ d fun h => hv ?_
      rw [← (DartTriangulation.mem_dartFiber _).mp hd]; exact hSU d h)
    (by rw [Finset.sum_neg_distrib, sum_tails hSU δ₀ hδ₀, hδsum, neg_zero])
  let δ : D → Eisenstein := fun d => δ₀ d + γ d
  have hδ0 : ∀ d, d ∉ S → δ d = 0 := fun d hd => by
    change _ + _ = _; rw [hδ₀ d hd, g2 d hd, add_zero]
  have hδg : ∀ d, δ d + δ (T.rev d) = -g d := fun d => by
    have h1 : δ₀ d + δ₀ (T.rev d) = -g d := by
      change (if _ then _ else _) + (if _ then _ else _) = _
      by_cases h : d ∈ Q
      · rw [if_pos h, if_neg (hQ1 d h), add_zero]
      · by_cases h' : T.rev d ∈ Q
        · rw [if_neg h, if_pos h', zero_add, hgr]
        · rw [if_neg h, if_neg h', hg0 d fun hd => (hQ2 d hd).elim h h', neg_zero, add_zero]
    change δ₀ d + γ d + (δ₀ (T.rev d) + γ (T.rev d)) = _
    rw [g1, ← h1]; ring
  obtain ⟨p, hp⟩ := exists_corner T (fun d => δ (T.vrot d)) fun v => by
    have : ∑ d ∈ T.dartFiber v, δ (T.vrot d) = ∑ d ∈ T.dartFiber v, δ d := by
      refine Finset.sum_bij (fun d _ => T.vrot d) (fun d hd => ?_) (fun _ _ _ _ h =>
        T.vrot.injective h) (fun d hd => ⟨T.vrot.symm d, ?_, T.vrot.apply_symm_apply d⟩)
        fun _ _ => rfl
      · rw [DartTriangulation.mem_dartFiber] at hd ⊢; rw [T.tail_vrot, hd]
      · rw [DartTriangulation.mem_dartFiber] at hd ⊢
        rw [← T.tail_vrot, T.vrot.apply_symm_apply, hd]
    rw [this]
    change ∑ d ∈ _, (δ₀ d + γ d) = 0
    rw [Finset.sum_add_distrib, g3, add_neg_cancel]
  have hpf : ∀ d, p (T.rev d) = p (T.fnext d) + δ (T.rev d) := fun d => by
    have h := fnext_rev T (T.rev d)
    rw [T.rev_rev] at h
    have := hp (T.fnext d)
    rwa [h] at this
  let η : D → Eisenstein := fun d => Eisenstein.rot (k d) - p (T.fnext d) + p d
  have hη : ∀ d, η (T.rev d) = -η d := fun d => by
    have h1 := hpf d
    have h2 := hpf (T.rev d)
    rw [T.rev_rev] at h2
    have h3 := hδg d
    change Eisenstein.rot (k (T.rev d)) - p (T.fnext (T.rev d)) + p (T.rev d) =
      -(Eisenstein.rot (k d) - p (T.fnext d) + p d)
    change _ = -(Eisenstein.rot (k d) + Eisenstein.rot (k (T.rev d))) at h3
    linear_combination h1 + h2 + h3
  have hface : ∀ d, η d + η (T.fnext d) + η (T.fnext (T.fnext d)) = 0 := fun d => by
    change (_ - _ + _) + (_ - _ + _) + (_ - _ + _) = _
    rw [T.fnext_cube, hk.fnext (T.fnext d), hk.fnext d]
    have := Eisenstein.rot_triangle_sum (k d)
    rw [show k d + 2 + 2 = k d + 4 by ring]
    linear_combination this
  obtain ⟨X, hX⟩ := exists_height hE hc (η := fun d => (η d).re)
    (fun d => by rw [hη]; rfl) fun d => congrArg Eisenstein.re (hface d)
  obtain ⟨Y, hY⟩ := exists_height hE hc (η := fun d => (η d).im)
    (fun d => by rw [hη]; rfl) fun d => congrArg Eisenstein.im (hface d)
  let Z : V → Eisenstein := fun v => ⟨X v, Y v⟩
  have hZ : ∀ d, Z (T.head d) = Z (T.tail d) + η d := fun d => Eisenstein.ext (hX d) (hY d)
  have hf : ∀ d, Z (T.head d) + p (T.fnext d) = Z (T.tail d) + p d + Eisenstein.rot (k d) :=
    fun d => by
      rw [hZ]; change _ + (_ - _ + _) + _ = _; ring
  refine ⟨fun d => (Z (T.tail d) + p d, k d), fun d => ?_, fun d hd => ?_, hS⟩
  · refine Prod.ext ?_ (hk.fnext d)
    change Z (T.tail (T.fnext d)) + _ = _
    rw [T.tail_fnext_eq_head]; exact hf d
  · refine Prod.ext ?_ ?_
    · change Z (T.head d) + p (T.rev d) = _
      rw [hpf, hδ0 _ fun h => hd (by have := hS _ h; rwa [T.rev_rev] at this), add_zero]
      exact hf d
    · change k (T.rev d) = k d + 3
      rw [hk.rev, b2 d hd, add_zero]
omit [DecidableEq V] [DecidableEq D] in
lemma Dev.move {S : Finset D} {φ : D → LDart} (h : Dev T S φ) (d₀ : D) (l : LDart) :
    ∃ φ', Dev T S φ' ∧ φ' d₀ = l := by
  let c := l.2 - (φ d₀).2
  let t := l.1 - Eisenstein.rot c * (φ d₀).1
  refine ⟨fun d => isom c t (φ d), ⟨fun d => ?_, fun d hd => ?_, h.symm⟩, ?_⟩
  · rw [h.fnext, isom_fnext]
  · rw [h.rev d hd, isom_rev]
  · refine Prod.ext ?_ ?_
    · change _ * _ + (_ - _) = _; ring
    · change _ + (_ - _) = _; ring
end ErdosOler.Structure
end
section
namespace ErdosOler.M3
structure PlaneMap (V D : Type*) [DecidableEq V] [DecidableEq D] where
  tail : D → V
  rev : Equiv.Perm D
  fnext : Equiv.Perm D
  rev_rev : ∀ d, rev (rev d) = d
  rev_ne : ∀ d, rev d ≠ d
  fnext_cube : ∀ d, fnext (fnext (fnext d)) = d
  fnext_ne : ∀ d, fnext d ≠ d
  tail_fnext : ∀ d, tail (fnext d) = tail (rev d)
  fiber_finite : ∀ v : V, { d : D | tail d = v }.Finite
  vrot_transitive : ∀ d₁ d₂, tail d₁ = tail d₂ →
    ∃ n : ℕ, ((fnext.symm.trans rev) ^[n]) d₁ = d₂
  nonempty_fiber : ∀ v : V, ∃ d : D, tail d = v
  coreV : Finset V
  regular_outside_core : ∀ v, v ∉ coreV → ((fiber_finite v).toFinset.card : ℤ) - 6 = 0
  sum_defect_zero : ∑ v ∈ coreV, (((fiber_finite v).toFinset.card : ℤ) - 6) = 0
  noLoops : ∀ d, tail d ≠ tail (rev d)
  noParallel : ∀ d₁ d₂, tail d₁ = tail d₂ → tail (rev d₁) = tail (rev d₂) → d₁ = d₂
  min_deg_four : ∀ v : V, 4 ≤ (fiber_finite v).toFinset.card
  all_three_cycles_facial :
    ∀ u v w : V,
      (∃ d, tail d = u ∧ tail (rev d) = v) →
      (∃ d, tail d = v ∧ tail (rev d) = w) →
      (∃ d, tail d = w ∧ tail (rev d) = u) →
      (∃ d, tail d = u ∧ tail (fnext d) = v ∧ tail (fnext (fnext d)) = w) ∨
      (∃ d, tail d = u ∧ tail (fnext d) = w ∧ tail (fnext (fnext d)) = v)
namespace PlaneMap
variable {V D : Type*} [DecidableEq V] [DecidableEq D] (M : PlaneMap V D)
def head (d : D) : V := M.tail (M.rev d)
def opp (d : D) : V := M.tail (M.fnext (M.fnext d))
def vrot : Equiv.Perm D := M.fnext.symm.trans M.rev
noncomputable def dartFiber (v : V) : Finset D := (M.fiber_finite v).toFinset
noncomputable def deg (v : V) : ℕ := (M.dartFiber v).card
noncomputable def defect (v : V) : ℤ := (M.deg v : ℤ) - 6
noncomputable def posExcess : ℤ := ∑ v ∈ M.coreV, max (M.defect v) 0
def Adj (u v : V) : Prop := ∃ d : D, M.tail d = u ∧ M.head d = v
def IsFacialTriple (u v w : V) : Prop :=
  ∃ d : D, M.tail d = u ∧ M.tail (M.fnext d) = v ∧ M.tail (M.fnext (M.fnext d)) = w
def qDart (a : V → ℝ) (d : D) : ℝ :=
  a (M.tail d) + a (M.head d) - 2 * a (M.opp d)
def edgeTest (a : V → ℝ) (d : D) : ℝ :=
  a (M.tail d) + a (M.head d) - a (M.opp d) - a (M.opp (M.rev d))
@[simp] lemma mem_dartFiber {v : V} {d : D} : d ∈ M.dartFiber v ↔ M.tail d = v := by
  simp [dartFiber]
@[simp] lemma head_rev (d : D) : M.head (M.rev d) = M.tail d := by
  simp [head, M.rev_rev]
@[simp] lemma fnext_symm_eq (d : D) : M.fnext.symm d = M.fnext (M.fnext d) := by
  apply M.fnext.injective
  simp [M.fnext_cube]
@[simp] lemma vrot_apply (d : D) : M.vrot d = M.rev (M.fnext.symm d) := rfl
@[simp] lemma tail_vrot (d : D) : M.tail (M.vrot d) = M.tail d := by
  have h := M.tail_fnext (M.fnext.symm d)
  simp only [Equiv.apply_symm_apply] at h
  exact h.symm
@[simp] lemma head_vrot (d : D) : M.head (M.vrot d) = M.opp d := by
  simp [head, vrot, M.rev_rev, opp]
lemma tail_fnext_eq_head (d : D) : M.tail (M.fnext d) = M.head d :=
  M.tail_fnext d
lemma head_fnext (d : D) : M.head (M.fnext d) = M.opp d := by
  rw [← M.tail_fnext_eq_head]; rfl
lemma head_fnext_sq (d : D) : M.head (M.fnext (M.fnext d)) = M.tail d := by
  rw [← M.tail_fnext_eq_head, M.fnext_cube]
lemma noParallel_head {d₁ d₂ : D} (h1 : M.tail d₁ = M.tail d₂) (h2 : M.head d₁ = M.head d₂) :
    d₁ = d₂ :=
  M.noParallel d₁ d₂ h1 h2
lemma adj_symm {u v : V} (h : M.Adj u v) : M.Adj v u := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨M.rev d, h2, by simp [h1]⟩
lemma adj_ne {u v : V} (h : M.Adj u v) : u ≠ v := by
  rcases h with ⟨d, rfl, rfl⟩
  exact M.noLoops d
lemma opp_ne_tail (d : D) : M.opp d ≠ M.tail d := by
  have h : M.tail (M.fnext (M.fnext d)) ≠ M.head (M.fnext (M.fnext d)) :=
    M.noLoops (M.fnext (M.fnext d))
  rw [M.head_fnext_sq] at h
  exact h
lemma adj_tail_opp (d : D) : M.Adj (M.tail d) (M.opp d) :=
  ⟨M.vrot d, M.tail_vrot d, M.head_vrot d⟩
lemma adj_head_opp (d : D) : M.Adj (M.head d) (M.opp d) :=
  ⟨M.fnext d, M.tail_fnext_eq_head d, M.head_fnext d⟩
private lemma sum_sdiff_add_sum_inter_eq {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (A B : Finset α) (f : α → β) :
    ∑ x ∈ A, f x = ∑ x ∈ A ∩ B, f x + ∑ x ∈ A \ B, f x := by
  have hd : Disjoint (A ∩ B) (A \ B) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2
  rw [← Finset.sum_union hd]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  by_cases hB : x ∈ B <;> simp [hB]
lemma vrot_iterate_mod {k : ℕ} {d : D} (hper : (M.vrot ^[k]) d = d) (n : ℕ) :
    (M.vrot ^[n]) d = (M.vrot ^[n % k]) d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hdiv : n = k * (n / k) + n % k := (Nat.div_add_mod n k).symm
    have hmul : ∀ q : ℕ, (M.vrot ^[k * q]) d = d := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    conv_lhs => rw [hdiv, add_comm, Function.iterate_add_apply, hmul]
lemma vrot_period_le_deg {k : ℕ} (hk : 0 < k) {d : D} (hper : (M.vrot ^[k]) d = d) :
    M.deg (M.tail d) ≤ k := by
  have hsub : M.dartFiber (M.tail d) ⊆ (Finset.range k).image (fun r => (M.vrot ^[r]) d) := by
    intro d' hd'
    rw [M.mem_dartFiber] at hd'
    rcases M.vrot_transitive d d' hd'.symm with ⟨n, rfl⟩
    rw [Finset.mem_image]
    refine ⟨n % k, Finset.mem_range.mpr (Nat.mod_lt n hk), ?_⟩
    exact (M.vrot_iterate_mod hper n).symm
  calc M.deg (M.tail d)
      = (M.dartFiber (M.tail d)).card := rfl
    _ ≤ ((Finset.range k).image (fun r => (M.vrot ^[r]) d)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range k).card := Finset.card_image_le
    _ = k := Finset.card_range k
lemma opp_ne_opp_rev (d : D) : M.opp d ≠ M.opp (M.rev d) := by
  intro heq
  have htail : M.tail (M.vrot d) = M.tail (M.fnext (M.rev d)) := by
    rw [M.tail_vrot, M.tail_fnext_eq_head, M.head_rev]
  have hhead : M.head (M.vrot d) = M.head (M.fnext (M.rev d)) := by
    rw [M.head_vrot, M.head_fnext, heq]
  have hvrot_eq : M.vrot d = M.fnext (M.rev d) := M.noParallel_head htail hhead
  have hper : (M.vrot ^[2]) d = d := by
    change M.vrot (M.vrot d) = d
    rw [hvrot_eq]
    simp [vrot, M.rev_rev]
  have hle := M.vrot_period_le_deg (by norm_num : 0 < 2) hper
  have hge := M.min_deg_four (M.tail d)
  change 4 ≤ M.deg (M.tail d) at hge
  omega
lemma third_vertex_of_facial_triple {e : D} {w : V}
    (hf : M.IsFacialTriple (M.tail e) (M.head e) w ∨
          M.IsFacialTriple (M.tail e) w (M.head e)) :
    w = M.opp e ∨ w = M.opp (M.rev e) := by
  rcases hf with ⟨d, h1, h2, h3⟩ | ⟨d, h1, h2, h3⟩
  · have hde : d = e := M.noParallel_head h1 (by rw [← M.tail_fnext_eq_head]; exact h2)
    subst hde
    exact Or.inl h3.symm
  · have hfd : M.fnext (M.fnext d) = M.rev e :=
      M.noParallel_head h3 (by rw [M.head_fnext_sq, h1, M.head_rev])
    have hw : w = M.opp (M.rev e) := by
      rw [← hfd, opp, M.fnext_cube]
      exact h2.symm
    exact Or.inr hw
lemma no_K4_oriented (e : D) (hadj : M.Adj (M.opp e) (M.opp (M.rev e))) : False := by
  set a := M.tail e
  set b := M.head e
  set c := M.opp e
  set d := M.opp (M.rev e)
  have hdb : d ≠ b := by
    have := M.opp_ne_tail (M.rev e)
    simpa [d, b, head] using this
  have hac : M.Adj a c := M.adj_tail_opp e
  have hda : M.Adj d a := M.adj_symm (by
    have := M.adj_head_opp (M.rev e)
    simpa [a, d, head_rev] using this)
  have hfac := M.all_three_cycles_facial a c d hac hadj hda
  have hve_tail : M.tail (M.vrot e) = a := M.tail_vrot e
  have hve_head : M.head (M.vrot e) = c := M.head_vrot e
  have hfac' : M.IsFacialTriple (M.tail (M.vrot e)) (M.head (M.vrot e)) d ∨
      M.IsFacialTriple (M.tail (M.vrot e)) d (M.head (M.vrot e)) := by
    rw [hve_tail, hve_head]
    exact hfac
  have hd_mem := M.third_vertex_of_facial_triple hfac'
  have hopp_rev : M.opp (M.rev (M.vrot e)) = b := by
    simp only [vrot, Equiv.trans_apply, opp, M.rev_rev, M.fnext_symm_eq]
    rw [M.fnext_cube, M.tail_fnext_eq_head]
  have hopp_ve : M.opp (M.vrot e) = d := by
    rcases hd_mem with h | h
    · exact h.symm
    · rw [hopp_rev] at h; exact absurd h hdb
  have htail2 : M.tail (M.vrot (M.vrot e)) = M.tail (M.fnext (M.rev e)) := by
    rw [M.tail_vrot, hve_tail, M.tail_fnext_eq_head, M.head_rev]
  have hhead2 : M.head (M.vrot (M.vrot e)) = M.head (M.fnext (M.rev e)) := by
    rw [M.head_vrot, hopp_ve, M.head_fnext]
  have hv2 : M.vrot (M.vrot e) = M.fnext (M.rev e) := M.noParallel_head htail2 hhead2
  have hper : (M.vrot ^[3]) e = e := by
    change M.vrot (M.vrot (M.vrot e)) = e
    rw [hv2]
    simp [vrot, M.rev_rev]
  have hle := M.vrot_period_le_deg (by norm_num : 0 < 3) hper
  have hge := M.min_deg_four (M.tail e)
  change 4 ≤ M.deg (M.tail e) at hge
  omega
lemma no_adj_opposite_same_edge (e : D) : ¬ M.Adj (M.opp e) (M.opp (M.rev e)) :=
  M.no_K4_oriented e
theorem no_K4 {a b c d : V} (hcd : c ≠ d)
    (hab : M.Adj a b) (hac : M.Adj a c) (had : M.Adj a d)
    (hbc : M.Adj b c) (hbd : M.Adj b d) (hcd_adj : M.Adj c d) : False := by
  rcases hab with ⟨e, rfl, rfl⟩
  have hfc := M.third_vertex_of_facial_triple
    (M.all_three_cycles_facial (M.tail e) (M.head e) c ⟨e, rfl, rfl⟩ hbc (M.adj_symm hac))
  have hfd := M.third_vertex_of_facial_triple
    (M.all_three_cycles_facial (M.tail e) (M.head e) d ⟨e, rfl, rfl⟩ hbd (M.adj_symm had))
  rcases hfc with rfl | rfl <;> rcases hfd with rfl | rfl
  · exact hcd rfl
  · exact M.no_adj_opposite_same_edge e hcd_adj
  · exact M.no_adj_opposite_same_edge e (M.adj_symm hcd_adj)
  · exact hcd rfl
structure WeightBudget (M : PlaneMap V D) where
  sigma_lt_with_failures :
    ∀ (a : V → ℝ) (F : Finset D),
      (∀ d ∈ F, M.rev d ∈ F) →
      (∀ d, M.qDart a d ≤ 2) →
      (∀ d, d ∉ F → M.edgeTest a d ≤ 1) →
      (∀ d, a (M.tail d) - a (M.head d) ≤ 6 / 5) →
      60 * ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) < 200 + 15 * (F.card : ℝ)
lemma rev_inv_card_even {F : Finset D} (hF : ∀ d ∈ F, M.rev d ∈ F) :
    2 ∣ F.card := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hem : F = ∅
    · subst hem
      simp only [Finset.card_empty] at hn
      rw [← hn]
      exact dvd_zero 2
    · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hem
      have hrd : M.rev d ∈ F := hF d hd
      have hne : M.rev d ≠ d := M.rev_ne d
      set F' := (F.erase d).erase (M.rev d)
      have hcard : F.card = F'.card + 2 := by
        have h1 : (F.erase d).card + 1 = F.card := Finset.card_erase_add_one hd
        have hrd' : M.rev d ∈ F.erase d := Finset.mem_erase.mpr ⟨hne, hrd⟩
        have h2 : F'.card + 1 = (F.erase d).card := Finset.card_erase_add_one hrd'
        omega
      have hF' : ∀ x ∈ F', M.rev x ∈ F' := by
        intro x hx
        simp only [F', Finset.mem_erase] at hx ⊢
        refine ⟨fun h => hx.2.1 (by simpa [M.rev_rev] using congrArg M.rev h),
                fun h => hx.1 (by simpa [M.rev_rev] using congrArg M.rev h),
                hF x hx.2.2⟩
      have hdiv := ih F'.card (by omega) hF' rfl
      rw [← hn, hcard]
      exact dvd_add hdiv (dvd_refl 2)
def IsUnsupportedDart (X : V → Prop) (d : D) : Prop :=
  X (M.tail d) ∧ X (M.head d) ∧ ¬ X (M.opp d) ∧ ¬ X (M.opp (M.rev d))
theorem lemma_binary (B : WeightBudget M) (X : V → Prop) [DecidablePred X]
    (U : Finset D)
    (hU_rev : ∀ d ∈ U, M.rev d ∈ U)
    (hU_cover : ∀ d, M.IsUnsupportedDart X d → d ∈ U) :
    2 * ∑ v ∈ M.coreV.filter X, M.defect v - (U.card / 2 : ℤ) ≤ 6 := by
  let a : V → ℝ := fun v => if X v then 1 else 0
  have hq : ∀ d, M.qDart a d ≤ 2 := by
    intro d; unfold qDart a; split_ifs <;> norm_num
  have hwall : ∀ d, a (M.tail d) - a (M.head d) ≤ 6 / 5 := by
    intro d; unfold a; split_ifs <;> norm_num
  have hedge : ∀ d, d ∉ U → M.edgeTest a d ≤ 1 := by
    intro d hd
    unfold edgeTest a
    by_cases h1 : X (M.tail d) <;> by_cases h2 : X (M.head d) <;>
    by_cases h3 : X (M.opp d) <;> by_cases h4 : X (M.opp (M.rev d))
    all_goals try (simp only [h1, h2, h3, h4, ↓reduceIte]; norm_num)
    exact absurd (hU_cover d ⟨h1, h2, h3, h4⟩) hd
  have hsig := B.sigma_lt_with_failures a U hU_rev hq hedge hwall
  have hsum_eq : ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) =
      ((∑ v ∈ M.coreV.filter X, M.defect v : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    unfold a
    split_ifs <;> ring
  rw [hsum_eq] at hsig
  have heven := M.rev_inv_card_even hU_rev
  set S : ℤ := ∑ v ∈ M.coreV.filter X, M.defect v
  set u : ℕ := U.card / 2
  have hu2 : (U.card : ℝ) = 2 * (u : ℝ) := by
    have : U.card = 2 * u := (Nat.mul_div_cancel' heven).symm
    exact_mod_cast this
  rw [hu2] at hsig
  have hint : 30 * (2 * S - (u : ℤ)) < 200 := by
    have hcast : ((30 * (2 * S - (u : ℤ)) : ℤ) : ℝ) < (200 : ℝ) := by
      push_cast; linarith
    exact_mod_cast hcast
  omega
lemma lemma_binary_ge_four (B : WeightBudget M) (X : V → Prop) [DecidablePred X]
    (U : Finset D)
    (hU_rev : ∀ d ∈ U, M.rev d ∈ U)
    (hU_cover : ∀ d, M.IsUnsupportedDart X d → d ∈ U)
    (hge : 4 ≤ ∑ v ∈ M.coreV.filter X, M.defect v) :
    2 ≤ U.card / 2 := by
  have h := M.lemma_binary B X U hU_rev hU_cover
  omega
lemma exists_pos_outside (S : Finset V) (hP : 4 ≤ M.posExcess)
    (hS : ∑ v ∈ S, max (M.defect v) 0 < 4) :
    ∃ w ∈ M.coreV, w ∉ S ∧ 0 < M.defect w := by
  by_contra h
  push Not at h
  have hle : M.posExcess ≤ ∑ v ∈ S, max (M.defect v) 0 := by
    unfold posExcess
    calc ∑ v ∈ M.coreV, max (M.defect v) 0
        = ∑ v ∈ M.coreV ∩ S, max (M.defect v) 0 + ∑ v ∈ M.coreV \ S, max (M.defect v) 0 :=
          sum_sdiff_add_sum_inter_eq M.coreV S (fun v => max (M.defect v) 0)
      _ = ∑ v ∈ M.coreV ∩ S, max (M.defect v) 0 := by
          have h0 : ∑ v ∈ M.coreV \ S, max (M.defect v) 0 = 0 := by
            apply Finset.sum_eq_zero
            intro w hw
            rw [Finset.mem_sdiff] at hw
            have := h w hw.1 hw.2
            omega
          rw [h0, add_zero]
      _ ≤ ∑ v ∈ S, max (M.defect v) 0 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          intro _ _ _; exact le_max_right _ _
  omega
private lemma not_unsupported_of_triangle {a b c : V} {X : V → Prop} {d : D}
    (hab : M.Adj a b) (hbc : M.Adj b c) (hca : M.Adj c a)
    (hXc : X c) (ht : M.tail d = a) (hh : M.head d = b) :
    ¬ M.IsUnsupportedDart X d := by
  intro hunsup
  have hfac := M.all_three_cycles_facial a b c hab hbc hca
  rw [← ht, ← hh] at hfac
  rcases M.third_vertex_of_facial_triple hfac with hc_eq | hc_eq
  · exact hunsup.2.2.1 (hc_eq ▸ hXc)
  · exact hunsup.2.2.2 (hc_eq ▸ hXc)
private lemma binary_contra_single_edge (B : WeightBudget M) (X : V → Prop) [DecidablePred X]
    (hsumX : 4 ≤ ∑ x ∈ M.coreV.filter X, M.defect x)
    (e : D) (hcover : ∀ d, M.IsUnsupportedDart X d →
      (M.tail d = M.tail e ∧ M.head d = M.head e) ∨
      (M.tail d = M.head e ∧ M.head d = M.tail e)) : False := by
  let U : Finset D := {e, M.rev e}
  have hU_rev : ∀ d ∈ U, M.rev d ∈ U := by
    intro d hd
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
    rcases hd with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (M.rev_rev e)
  have hge2 := M.lemma_binary_ge_four B X U hU_rev (by
    intro d hunsup
    simp only [U, Finset.mem_insert, Finset.mem_singleton]
    rcases hcover d hunsup with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (M.noParallel_head h1 h2)
    · exact Or.inr (M.noParallel_head h1 (by rw [M.head_rev]; exact h2))) hsumX
  have : U.card ≤ 2 := Finset.card_le_two
  omega
theorem positive_triangle_free (B : WeightBudget M) (hP : 4 ≤ M.posExcess)
    {v₁ v₂ v₃ : V} (h1 : 0 < M.defect v₁) (h2 : 0 < M.defect v₂) (h3 : 0 < M.defect v₃)
    (h12 : M.Adj v₁ v₂) (h23 : M.Adj v₂ v₃) (h31 : M.Adj v₃ v₁) : False := by
  classical
  have hv₁_core : v₁ ∈ M.coreV := by
    by_contra hc; have := M.regular_outside_core v₁ hc; change M.defect v₁ = 0 at this; omega
  have hv₂_core : v₂ ∈ M.coreV := by
    by_contra hc; have := M.regular_outside_core v₂ hc; change M.defect v₂ = 0 at this; omega
  have hv₃_core : v₃ ∈ M.coreV := by
    by_contra hc; have := M.regular_outside_core v₃ hc; change M.defect v₃ = 0 at this; omega
  have hne12 : v₁ ≠ v₂ := M.adj_ne h12
  have hne23 : v₂ ≠ v₃ := M.adj_ne h23
  have hne31 : v₃ ≠ v₁ := M.adj_ne h31
  by_cases hsum4 : 4 ≤ M.defect v₁ + M.defect v₂ + M.defect v₃
  · let X : V → Prop := fun x => x = v₁ ∨ x = v₂ ∨ x = v₃
    have hbin := M.lemma_binary B X ∅ (by simp) (by
      intro d hunsup
      exfalso
      rcases hunsup.1 with h | h | h <;> rcases hunsup.2.1 with h' | h' | h'
      · exact M.noLoops d (h.trans h'.symm)
      · exact M.not_unsupported_of_triangle h12 h23 h31 (Or.inr (Or.inr rfl)) h h' hunsup
      · exact M.not_unsupported_of_triangle (M.adj_symm h31) (M.adj_symm h23) (M.adj_symm h12)
          (Or.inr (Or.inl rfl)) h h' hunsup
      · exact M.not_unsupported_of_triangle (M.adj_symm h12) (M.adj_symm h31) (M.adj_symm h23)
          (Or.inr (Or.inr rfl)) h h' hunsup
      · exact M.noLoops d (h.trans h'.symm)
      · exact M.not_unsupported_of_triangle h23 h31 h12 (Or.inl rfl) h h' hunsup
      · exact M.not_unsupported_of_triangle h31 h12 h23 (Or.inr (Or.inl rfl)) h h' hunsup
      · exact M.not_unsupported_of_triangle (M.adj_symm h23) (M.adj_symm h12) (M.adj_symm h31)
          (Or.inl rfl) h h' hunsup
      · exact M.noLoops d (h.trans h'.symm))
    have hfilt : M.coreV.filter X = {v₁, v₂, v₃} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, X]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl | rfl)
        · exact ⟨hv₁_core, Or.inl rfl⟩
        · exact ⟨hv₂_core, Or.inr (Or.inl rfl)⟩
        · exact ⟨hv₃_core, Or.inr (Or.inr rfl)⟩
    rw [hfilt, Finset.sum_insert (by simp [hne12, hne31.symm]), Finset.sum_pair hne23] at hbin
    simp only [Finset.card_empty, Nat.cast_zero] at hbin
    omega
  ·
    have hS : ∑ x ∈ ({v₁, v₂, v₃} : Finset V), max (M.defect x) 0 < 4 := by
      rw [Finset.sum_insert (by simp [hne12, hne31.symm]), Finset.sum_pair hne23]
      omega
    obtain ⟨v₄, hv₄_core, hv₄_not, h4⟩ := M.exists_pos_outside {v₁, v₂, v₃} hP hS
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₄_not
    rcases hv₄_not with ⟨hne41, hne42, hne43⟩
    let X : V → Prop := fun x => x = v₁ ∨ x = v₂ ∨ x = v₃ ∨ x = v₄
    have hfilt : M.coreV.filter X = {v₄, v₁, v₂, v₃} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, X]
      constructor
      · rintro ⟨_, h | h | h | h⟩ <;> simp [h]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨hv₄_core, Or.inr (Or.inr (Or.inr rfl))⟩
        · exact ⟨hv₁_core, Or.inl rfl⟩
        · exact ⟨hv₂_core, Or.inr (Or.inl rfl)⟩
        · exact ⟨hv₃_core, Or.inr (Or.inr (Or.inl rfl))⟩
    have hsumX : 4 ≤ ∑ x ∈ M.coreV.filter X, M.defect x := by
      rw [hfilt, Finset.sum_insert (by simp [hne41, hne42, hne43]),
          Finset.sum_insert (by simp [hne12, hne31.symm]), Finset.sum_pair hne23]
      omega
    have hX1 : X v₁ := Or.inl rfl
    have hX2 : X v₂ := Or.inr (Or.inl rfl)
    have hX3 : X v₃ := Or.inr (Or.inr (Or.inl rfl))
    have hinner_sup : ∀ d, M.IsUnsupportedDart X d → M.tail d = v₄ ∨ M.head d = v₄ := by
      intro d hunsup
      rcases hunsup.1 with h | h | h | h <;> rcases hunsup.2.1 with h' | h' | h' | h'
      · exact absurd (h.trans h'.symm) (M.noLoops d)
      · exact absurd hunsup (M.not_unsupported_of_triangle h12 h23 h31 hX3 h h')
      · exact absurd hunsup (M.not_unsupported_of_triangle (M.adj_symm h31) (M.adj_symm h23) (M.adj_symm h12) hX2 h h')
      · exact Or.inr h'
      · exact absurd hunsup (M.not_unsupported_of_triangle (M.adj_symm h12) (M.adj_symm h31) (M.adj_symm h23) hX3 h h')
      · exact absurd (h.trans h'.symm) (M.noLoops d)
      · exact absurd hunsup (M.not_unsupported_of_triangle h23 h31 h12 hX1 h h')
      · exact Or.inr h'
      · exact absurd hunsup (M.not_unsupported_of_triangle h31 h12 h23 hX2 h h')
      · exact absurd hunsup (M.not_unsupported_of_triangle (M.adj_symm h23) (M.adj_symm h12) (M.adj_symm h31) hX1 h h')
      · exact absurd (h.trans h'.symm) (M.noLoops d)
      · exact Or.inr h'
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inl h
      · exact absurd (h.trans h'.symm) (M.noLoops d)
    have htwo_contra : ∀ {a b c : V},
        (∀ x, X x → x = a ∨ x = b ∨ x = c ∨ x = v₄) →
        X a → X b → M.Adj a b → M.Adj v₄ a → M.Adj v₄ b → ¬ M.Adj v₄ c → False := by
      intro a b c hX_eq hXa hXb hab ha hb hnc
      have hge2 := M.lemma_binary_ge_four B X ∅ (by simp) (by
        intro d hunsup
        exfalso
        rcases hinner_sup d hunsup with ht | hh
        · rcases hX_eq _ hunsup.2.1 with h' | h' | h' | h'
          · exact M.not_unsupported_of_triangle ha hab (M.adj_symm hb) hXb ht h' hunsup
          · exact M.not_unsupported_of_triangle hb (M.adj_symm hab) (M.adj_symm ha) hXa ht h' hunsup
          · exact hnc ⟨d, ht, h'⟩
          · exact M.noLoops d (ht.trans h'.symm)
        · rcases hX_eq _ hunsup.1 with h | h | h | h
          · exact M.not_unsupported_of_triangle (M.adj_symm ha) hb (M.adj_symm hab) hXb h hh hunsup
          · exact M.not_unsupported_of_triangle (M.adj_symm hb) ha hab hXa h hh hunsup
          · exact hnc (M.adj_symm ⟨d, h, hh⟩)
          · exact M.noLoops d (h.trans hh.symm)) hsumX
      simp at hge2
    have hone_contra : ∀ {a b c : V},
        (∀ x, X x → x = a ∨ x = b ∨ x = c ∨ x = v₄) →
        M.Adj v₄ a → ¬ M.Adj v₄ b → ¬ M.Adj v₄ c → False := by
      intro a b c hX_eq ha hnb hnc
      rcases ha with ⟨e, he1, he2⟩
      exact M.binary_contra_single_edge B X hsumX e (by
        intro d hunsup
        rcases hinner_sup d hunsup with ht | hh
        · rcases hX_eq _ hunsup.2.1 with h' | h' | h' | h'
          · exact Or.inl ⟨ht.trans he1.symm, h'.trans he2.symm⟩
          · exact False.elim (hnb ⟨d, ht, h'⟩)
          · exact False.elim (hnc ⟨d, ht, h'⟩)
          · exact absurd (ht.trans h'.symm) (M.noLoops d)
        · rcases hX_eq _ hunsup.1 with h | h | h | h
          · exact Or.inr ⟨h.trans he2.symm, hh.trans he1.symm⟩
          · exact False.elim (hnb (M.adj_symm ⟨d, h, hh⟩))
          · exact False.elim (hnc (M.adj_symm ⟨d, h, hh⟩))
          · exact absurd (h.trans hh.symm) (M.noLoops d))
    by_cases ha1 : M.Adj v₄ v₁ <;> by_cases ha2 : M.Adj v₄ v₂ <;> by_cases ha3 : M.Adj v₄ v₃
    · exact M.no_K4 hne43 h12 (M.adj_symm ha1) (M.adj_symm h31) (M.adj_symm ha2) h23 ha3
    · exact htwo_contra (fun _ h => h) hX1 hX2 h12 ha1 ha2 ha3
    · exact htwo_contra (fun _ h => by rcases h with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))) hX1 hX3 (M.adj_symm h31) ha1 ha3 ha2
    · exact hone_contra (fun _ h => h) ha1 ha2 ha3
    · exact htwo_contra (fun _ h => by rcases h with h | h | h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))) hX2 hX3 h23 ha2 ha3 ha1
    · exact hone_contra (fun _ h => by rcases h with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))) ha2 ha1 ha3
    · exact hone_contra (fun _ h => by rcases h with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inl h; exact Or.inr (Or.inr (Or.inr h))) ha3 ha1 ha2
    · have hge2 := M.lemma_binary_ge_four B X ∅ (by simp) (by
        intro d hunsup
        exfalso
        rcases hinner_sup d hunsup with ht | hh
        · rcases hunsup.2.1 with h' | h' | h' | h'
          · exact ha1 ⟨d, ht, h'⟩
          · exact ha2 ⟨d, ht, h'⟩
          · exact ha3 ⟨d, ht, h'⟩
          · exact M.noLoops d (ht.trans h'.symm)
        · rcases hunsup.1 with h | h | h | h
          · exact ha1 (M.adj_symm ⟨d, h, hh⟩)
          · exact ha2 (M.adj_symm ⟨d, h, hh⟩)
          · exact ha3 (M.adj_symm ⟨d, h, hh⟩)
          · exact M.noLoops d (h.trans hh.symm)) hsumX
      simp at hge2
end PlaneMap
end ErdosOler.M3
end
section
namespace ErdosOler.M6Struct
open ErdosOler.M3 ErdosOler.M3.PlaneMap ErdosOler.M4
def toPlaneMap {V D : Type*} [DecidableEq V] [DecidableEq D]
    (P : PlaneTriangulation V D) : PlaneMap V D where
  tail := P.tri.tail
  rev := P.tri.rev
  fnext := P.tri.fnext
  rev_rev := P.tri.rev_rev
  rev_ne := P.tri.rev_ne
  fnext_cube := P.tri.fnext_cube
  fnext_ne := P.tri.fnext_ne
  tail_fnext := P.tri.tail_fnext
  fiber_finite := P.tri.fiber_finite
  vrot_transitive := P.tri.vrot_transitive
  nonempty_fiber := P.tri.nonempty_fiber
  coreV := P.ext.coreV
  regular_outside_core := P.ext.regular_outside_core
  sum_defect_zero := P.ext.sum_defect_zero
  noLoops := P.simple.1
  noParallel := P.simple.2
  min_deg_four := P.min_deg_four
  all_three_cycles_facial := P.all_three_cycles_facial
end ErdosOler.M6Struct
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct ErdosOler.M1
open ErdosOler.GlueA ErdosOler.GlueB ErdosOler.Close1
structure WallBudget {V D : Type*} [DecidableEq V] [DecidableEq D] (M : PlaneMap V D) : Prop where
  lt : ∀ (a : V → ℝ) (F : Finset D), (∀ d ∈ F, M.rev d ∈ F) → (∀ d, M.qDart a d ≤ 2) →
    (∀ d, d ∉ F → M.edgeTest a d ≤ 1) → (∀ d, a (M.tail d) - a (M.head d) ≤ 12 / 5) →
    (∀ d, 2 * a (M.tail d) - a (M.head d) - a (M.head (M.vrot^[3] d)) ≤ 12 / 5) →
    60 * ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) < 200 + 15 * (F.card : ℝ)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
variable {V D : Type*} [DecidableEq V] [DecidableEq D]
structure Surf (P : PlaneTriangulation V D) : Prop where
  closes : Closes P.tri
  exact : Exact P.tri
  conn : IsConnected P.tri
  budget : M3.PlaneMap.WeightBudget (toPlaneMap P)
  wall : WallBudget (toPlaneMap P)
section Rotation
variable {T : DartTriangulation V D}
omit [DecidableEq V] [DecidableEq D] in
lemma exists_iter (T : DartTriangulation V D) {d e : D} (h : T.tail d = T.tail e) :
    ∃ n < T.deg (T.tail d), (T.vrot ^[n]) d = e := by
  obtain ⟨n, hn⟩ := T.vrot_transitive d e h
  have h0 : 0 < T.deg (T.tail d) := T.deg_pos _
  refine ⟨n % T.deg (T.tail d), Nat.mod_lt _ h0, ?_⟩
  rw [deg_eq_minimalPeriod, Function.iterate_mod_minimalPeriod_eq]
  exact hn
omit [DecidableEq V] [DecidableEq D] in
lemma iter_deg (T : DartTriangulation V D) (d : D) : (T.vrot ^[T.deg (T.tail d)]) d = d := by
  rw [deg_eq_minimalPeriod]; exact Function.iterate_minimalPeriod
end Rotation
variable {P : PlaneTriangulation V D}
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
abbrev Word := List (ℕ × ℕ)
variable {V D : Type*} (T : DartTriangulation V D)
def crn (d : D) (k : ℕ) : D := (T.vrot.symm ^[k]) (T.rev d)
def wend : D → Word → D
  | d, [] => d
  | d, s :: w => wend (crn T d s.2) w
def wdarts : D → Word → List D
  | _, [] => []
  | d, s :: w => d :: wdarts (crn T d s.2) w
def wcor : D → Word → List (ℕ × D)
  | _, [] => []
  | d, s :: w => ((List.range s.2).map fun k => (s.1, crn T d (k + 1))) ++ wcor (crn T d s.2) w
def winn : D → Word → List D
  | _, [] => []
  | d, s :: w => ((List.range (s.2 - 1)).map fun k => crn T d (k + 1)) ++ winn (crn T d s.2) w
variable {T}
lemma wend_append (d : D) (w₁ w₂ : Word) : wend T d (w₁ ++ w₂) = wend T (wend T d w₁) w₂ := by
  induction w₁ generalizing d with
  | nil => rfl
  | cons s w ih => exact ih _
lemma wdarts_append (d : D) (w₁ w₂ : Word) :
    wdarts T d (w₁ ++ w₂) = wdarts T d w₁ ++ wdarts T (wend T d w₁) w₂ := by
  induction w₁ generalizing d with
  | nil => rfl
  | cons s w ih => exact congrArg (d :: ·) (ih _)
lemma wcor_append (d : D) (w₁ w₂ : Word) :
    wcor T d (w₁ ++ w₂) = wcor T d w₁ ++ wcor T (wend T d w₁) w₂ := by
  induction w₁ generalizing d with
  | nil => rfl
  | cons s w ih =>
    change _ ++ wcor T _ (w ++ w₂) = (_ ++ _) ++ _
    rw [ih, List.append_assoc]; rfl
lemma winn_append (d : D) (w₁ w₂ : Word) :
    winn T d (w₁ ++ w₂) = winn T d w₁ ++ winn T (wend T d w₁) w₂ := by
  induction w₁ generalizing d with
  | nil => rfl
  | cons s w ih =>
    change _ ++ winn T _ (w ++ w₂) = (_ ++ _) ++ _
    rw [ih, List.append_assoc]; rfl
lemma crn_tail (d : D) (k : ℕ) : T.tail (crn T d k) = T.head d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold crn at ih ⊢
    rw [Function.iterate_succ_apply', ← ih]
    conv_rhs => rw [← T.vrot.apply_symm_apply ((T.vrot.symm ^[k]) (T.rev d))]
    exact (T.tail_vrot _).symm
lemma crn_succ (d : D) (k : ℕ) : crn T d (k + 1) = T.vrot.symm (crn T d k) :=
  Function.iterate_succ_apply' _ _ _
lemma crn_full (e : D) : crn T e (T.deg (T.head e)) = T.rev e := by
  unfold crn
  have h := iter_deg T (T.rev e)
  change (T.vrot ^[T.deg (T.head e)]) _ = _ at h
  conv_lhs => rw [← h]
  exact (Function.LeftInverse.iterate T.vrot.symm_apply_apply _) _
lemma crn_surj (e : D) {c : D} (hc : T.tail c = T.head e) :
    ∃ k < T.deg (T.head e), crn T e (k + 1) = c := by
  obtain ⟨n, hn, h⟩ := exists_iter T (d := c) (e := T.rev e) hc
  rw [hc] at hn
  have hb : crn T e n = c := by
    unfold crn; rw [← h]
    exact (Function.LeftInverse.iterate T.vrot.symm_apply_apply _) _
  have h0 := T.deg_pos (T.head e)
  rcases Nat.eq_zero_or_pos n with rfl | h1
  · refine ⟨T.deg (T.head e) - 1, by omega, ?_⟩
    rw [show T.deg (T.head e) - 1 + 1 = T.deg (T.head e) by omega, crn_full]; exact hb
  · exact ⟨n - 1, by omega, by rw [show n - 1 + 1 = n by omega]; exact hb⟩
lemma crn_inj (e : D) {i k : ℕ} (hi : i < T.deg (T.head e)) (hk : k < T.deg (T.head e))
    (h : crn T e i = crn T e k) : i = k := by
  have key : ∀ i k, i ≤ k → k < T.deg (T.head e) → crn T e i = crn T e k → i = k := by
    intro i k hik hk h
    have h1 := congrArg (T.vrot ^[k]) h
    unfold crn at h1
    rw [(Function.LeftInverse.iterate T.vrot.apply_symm_apply k) _] at h1
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hik
    rw [Nat.add_comm, Function.iterate_add_apply,
      (Function.LeftInverse.iterate T.vrot.apply_symm_apply i) _] at h1
    have := Course.angle_inj (T := T) (d := T.rev e) (i := n) (j := 0)
      (by change n < T.deg (T.head e); omega) (by change 0 < T.deg (T.head e); omega) h1
    omega
  rcases Nat.le_total i k with h1 | h1
  · exact key i k h1 hk h
  · exact (key k i h1 hi h.symm).symm
lemma crn_nodup (e : D) :
    ((List.range (T.deg (T.head e))).map fun k => crn T e (k + 1)).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro i hi k hk h
  rw [List.mem_range] at hi hk
  rw [crn_succ, crn_succ] at h
  exact crn_inj e hi hk (T.vrot.symm.injective h)
lemma wcor_perm (d : D) (w : Word) (h : ∀ s ∈ w, 1 ≤ s.2) :
    (d :: (wcor T d w).map Prod.snd).Perm (winn T d w ++ (wdarts T d w ++ [wend T d w])) := by
  induction w generalizing d with
  | nil => exact List.Perm.refl _
  | cons s w ih =>
    obtain ⟨x, m⟩ := s
    obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by have := h _ List.mem_cons_self; omega⟩
    have h1 := ih (crn T d (m + 1)) fun s hs => h s (List.mem_cons_of_mem _ hs)
    change (d :: List.map Prod.snd (List.map _ (List.range (m + 1)) ++ wcor T (crn T d (m + 1)) w)).Perm
      ((List.map _ (List.range m) ++ winn T (crn T d (m + 1)) w) ++
        ((d :: wdarts T (crn T d (m + 1)) w) ++ [wend T (crn T d (m + 1)) w]))
    rw [List.map_append, List.map_map, List.range_succ, List.map_append, List.append_assoc]
    set P := List.map (fun k => crn T d (k + 1)) (List.range m)
    change (d :: (P ++ (crn T d (m + 1) :: _))).Perm _
    refine (List.Perm.cons d (List.Perm.append_left P h1)).trans ?_
    rw [← List.append_assoc, List.cons_append]
    exact (List.perm_middle (a := d) (l₁ := P ++ winn T (crn T d (m + 1)) w)).symm
structure Contour (T : DartTriangulation V D) (nm : ℕ → V) (d : D) (w : Word) : Prop where
  close : wend T d w = d
  pos : ∀ s ∈ w, 1 ≤ s.2
  lab : ∀ c ∈ wcor T d w, T.tail c.2 = nm c.1
  cover : ∀ c, (∃ s ∈ w, T.tail c = nm s.1) → c ∈ (wcor T d w).map Prod.snd
  nodup : ((wcor T d w).map Prod.snd).Nodup
  symm : ∀ e ∈ wdarts T d w, T.rev e ∈ wdarts T d w
lemma wcor_label {d : D} {w : Word} {c : ℕ × D} (h : c ∈ wcor T d w) : ∃ s ∈ w, s.1 = c.1 := by
  induction w generalizing d with
  | nil => cases h
  | cons s w ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
      exact ⟨s, List.mem_cons_self, rfl⟩
    · obtain ⟨t, h1, h2⟩ := ih h
      exact ⟨t, List.mem_cons_of_mem _ h1, h2⟩
lemma wcor_split {d : D} {w : Word} {c : ℕ × D} (h : c ∈ wcor T d w) :
    ∃ w₁ m w₂ k, w = w₁ ++ (c.1, m) :: w₂ ∧ 1 ≤ k ∧ k ≤ m ∧ c.2 = crn T (wend T d w₁) k := by
  induction w generalizing d with
  | nil => cases h
  | cons s w ih =>
    rcases List.mem_append.mp h with h | h
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
      have := List.mem_range.mp hk
      exact ⟨[], s.2, w, k + 1, rfl, by omega, by omega, rfl⟩
    · obtain ⟨w₁, m, w₂, k, h1, h2, h3, h4⟩ := ih h
      exact ⟨s :: w₁, m, w₂, k, by rw [h1]; rfl, h2, h3, h4⟩
lemma mem_wcor (d : D) (w₁ w₂ : Word) {x m k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ m) :
    (x, crn T (wend T d w₁) k) ∈ wcor T d (w₁ ++ (x, m) :: w₂) := by
  rw [wcor_append]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨k - 1, ?_, ?_⟩))
  · rw [List.mem_range]; change k - 1 < m; omega
  · rw [show k - 1 + 1 = k by omega]
lemma mem_winn (d : D) (w₁ w₂ : Word) {x m k : ℕ} (h1 : 1 ≤ k) (h2 : k < m) :
    crn T (wend T d w₁) k ∈ winn T d (w₁ ++ (x, m) :: w₂) := by
  rw [winn_append]
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨k - 1, ?_, ?_⟩))
  · rw [List.mem_range]; change k - 1 < m - 1; omega
  · rw [show k - 1 + 1 = k by omega]
namespace Contour
variable {nm : ℕ → V} {d : D} {w : Word}
lemma perm (C : Contour T nm d w) :
    ((wcor T d w).map Prod.snd).Perm (winn T d w ++ wdarts T d w) := by
  have h := wcor_perm (T := T) d w C.pos
  rw [C.close, ← List.append_assoc] at h
  have h2 := h.trans (List.perm_append_singleton d _)
  exact h2.cons_inv
lemma nodup' (C : Contour T nm d w) : (winn T d w ++ wdarts T d w).Nodup :=
  C.perm.nodup_iff.mp C.nodup
lemma dart_cor (C : Contour T nm d w) {e : D} (h : e ∈ wdarts T d w) :
    e ∈ (wcor T d w).map Prod.snd := C.perm.mem_iff.mpr (List.mem_append_right _ h)
lemma inner (C : Contour T nm d w) {w₁ w₂ : Word} {x m k : ℕ} (hw : w = w₁ ++ (x, m) :: w₂)
    (h1 : 1 ≤ k) (h2 : k < m) : crn T (wend T d w₁) k ∉ wdarts T d w := by
  have h := mem_winn (T := T) d w₁ w₂ (x := x) h1 h2
  rw [← hw] at h
  exact fun h' => List.disjoint_of_nodup_append C.nodup' h h'
lemma dart_tail (C : Contour T nm d w) {e : D} (h : e ∈ wdarts T d w) :
    ∃ s ∈ w, T.tail e = nm s.1 := by
  obtain ⟨c, h1, rfl⟩ := List.mem_map.mp (C.dart_cor h)
  obtain ⟨s, h2, h3⟩ := wcor_label h1
  exact ⟨s, h2, by rw [C.lab c h1, h3]⟩
lemma base (hs : T.IsSimple) {nm : ℕ → V} {x a : ℕ} {d : D} (h1 : T.tail d = nm x)
    (h2 : T.head d = nm a) :
    Contour T nm d [(a, T.deg (nm a)), (x, T.deg (nm x))] := by
  have e1 : crn T d (T.deg (nm a)) = T.rev d := by rw [← h2]; exact crn_full d
  have e2 : crn T (T.rev d) (T.deg (nm x)) = d := by
    have := crn_full (T := T) (T.rev d)
    rwa [T.rev_rev, T.head_rev, h1] at this
  have hne : nm a ≠ nm x := fun h => hs.1 d (by rw [h1, ← h, ← h2])
  have hcor : wcor T d [(a, T.deg (nm a)), (x, T.deg (nm x))] =
      ((List.range (T.deg (nm a))).map fun k => (a, crn T d (k + 1))) ++
        (((List.range (T.deg (nm x))).map fun k => (x, crn T (T.rev d) (k + 1))) ++ []) := by
    rw [← e1]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change crn T (crn T d _) _ = d
    rw [e1, e2]
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact T.deg_pos _
    · rw [List.mem_singleton.mp hs]; exact T.deg_pos _
  · intro c hc
    rw [hcor, List.append_nil] at hc
    rcases List.mem_append.mp hc with hc | hc <;> obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    · exact (crn_tail _ _).trans h2
    · exact (crn_tail _ _).trans ((T.head_rev d).trans h1)
  · rintro c ⟨s, hs, hc⟩
    rw [hcor, List.append_nil, List.map_append, List.map_map, List.map_map]
    rcases List.mem_cons.mp hs with rfl | hs
    · obtain ⟨k, h3, h4⟩ := crn_surj d (hc.trans h2.symm)
      rw [h2] at h3
      exact List.mem_append_left _ (List.mem_map.mpr ⟨k, List.mem_range.mpr h3, h4⟩)
    · rw [List.mem_singleton.mp hs] at hc
      obtain ⟨k, h3, h4⟩ := crn_surj (T.rev d) (hc.trans (h1.symm.trans (T.head_rev d).symm))
      rw [T.head_rev, h1] at h3
      exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr h3, h4⟩)
  · rw [hcor, List.append_nil, List.map_append, List.map_map, List.map_map, List.nodup_append']
    have i1 := crn_nodup (T := T) d
    have i2 := crn_nodup (T := T) (T.rev d)
    rw [h2] at i1
    rw [T.head_rev, h1] at i2
    refine ⟨i1, i2, fun c hc hc' => ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨k', _, h⟩ := List.mem_map.mp hc'
    have h3 := congrArg T.tail h
    change T.tail (crn T (T.rev d) (k' + 1)) = T.tail (crn T d (k + 1)) at h3
    rw [crn_tail, crn_tail, T.head_rev, h1, h2] at h3
    exact hne h3.symm
  · have : wdarts T d [(a, T.deg (nm a)), (x, T.deg (nm x))] = [d, T.rev d] := by rw [← e1]; rfl
    rw [this]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · simp
    · rw [List.mem_singleton.mp he, T.rev_rev]; simp
theorem grow (C : Contour T nm d w) {w₁ w₂ : Word} {v u m k : ℕ} (hw : w = w₁ ++ (v, m) :: w₂)
    (h1 : 1 ≤ k) (h2 : k < m) (hu : T.head (crn T (wend T d w₁) k) = nm u)
    (hnew : ∀ s ∈ w, nm u ≠ nm s.1) :
    Contour T nm d (w₁ ++ (v, k) :: (u, T.deg (nm u)) :: (v, m - k) :: w₂) := by
  set e := wend T d w₁ with he
  set c := crn T e k with hc
  have hv : T.tail c = nm v := by
    have := mem_wcor (T := T) d w₁ w₂ (x := v) h1 h2.le
    rw [← hw] at this
    exact C.lab _ this
  have s1 : crn T c (T.deg (nm u)) = T.rev c := by rw [← hu]; exact crn_full c
  have s2 : ∀ i, crn T (T.rev c) i = crn T e (k + i) := fun i => by
    change (T.vrot.symm ^[i]) (T.rev (T.rev c)) = (T.vrot.symm ^[k + i]) (T.rev e)
    rw [T.rev_rev, Nat.add_comm, Function.iterate_add_apply]; rfl
  have s3 : crn T (T.rev c) (m - k) = crn T e m := by rw [s2, Nat.add_sub_cancel' h2.le]
  have hwend : wend T d (w₁ ++ (v, k) :: (u, T.deg (nm u)) :: (v, m - k) :: w₂) = wend T d w := by
    rw [hw, wend_append, wend_append]
    change wend T (crn T (crn T c (T.deg (nm u))) (m - k)) w₂ = wend T (crn T e m) w₂
    rw [s1, s3]
  have hdarts : wdarts T d (w₁ ++ (v, k) :: (u, T.deg (nm u)) :: (v, m - k) :: w₂) =
      wdarts T d w₁ ++ e :: c :: T.rev c :: wdarts T (crn T e m) w₂ := by
    rw [wdarts_append]
    change _ ++ e :: c :: crn T c (T.deg (nm u)) ::
      wdarts T (crn T (crn T c (T.deg (nm u))) (m - k)) w₂ = _
    rw [s1, s3]
  have hdarts0 : wdarts T d w = wdarts T d w₁ ++ e :: wdarts T (crn T e m) w₂ := by
    rw [hw, wdarts_append]; rfl
  have hcor : wcor T d (w₁ ++ (v, k) :: (u, T.deg (nm u)) :: (v, m - k) :: w₂) =
      wcor T d w₁ ++ (((List.range k).map fun i => (v, crn T e (i + 1))) ++
        (((List.range (T.deg (nm u))).map fun i => (u, crn T c (i + 1))) ++
          (((List.range (m - k)).map fun i => (v, crn T e (k + (i + 1)))) ++
            wcor T (crn T e m) w₂))) := by
    rw [wcor_append]
    change _ ++ (_ ++ (_ ++ (((List.range (m - k)).map fun i =>
      (v, crn T (crn T c (T.deg (nm u))) (i + 1))) ++
        wcor T (crn T (crn T c (T.deg (nm u))) (m - k)) w₂))) = _
    rw [s1, s3]
    simp only [s2]
    rfl
  have hcor0 : wcor T d w = wcor T d w₁ ++ (((List.range k).map fun i => (v, crn T e (i + 1))) ++
      (((List.range (m - k)).map fun i => (v, crn T e (k + (i + 1)))) ++
        wcor T (crn T e m) w₂)) := by
    rw [hw, wcor_append]
    change _ ++ (((List.range m).map fun i => (v, crn T e (i + 1))) ++ _) = _
    conv_lhs => rw [← Nat.add_sub_cancel' h2.le, List.range_add, List.map_append, List.map_map,
      Nat.add_sub_cancel' h2.le, List.append_assoc]
    rfl
  set L := (List.range (T.deg (nm u))).map fun i => (u, crn T c (i + 1)) with hL
  have hperm : (wcor T d (w₁ ++ (v, k) :: (u, T.deg (nm u)) :: (v, m - k) :: w₂)).Perm
      (L ++ wcor T d w) := by
    rw [hcor, hcor0]
    refine (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)).trans ?_
    exact List.perm_append_comm_assoc _ _ _
  have hLtail : ∀ x ∈ L, x.1 = u ∧ T.tail x.2 = nm u := fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨rfl, (crn_tail _ _).trans hu⟩
  refine ⟨hwend.trans C.close, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hp := C.pos
    rw [hw] at hp
    simp only [List.mem_append, List.mem_cons] at hs hp
    rcases hs with hs | rfl | rfl | rfl | hs
    · exact hp s (Or.inl hs)
    · exact h1
    · exact T.deg_pos _
    · change 1 ≤ m - k; omega
    · exact hp s (Or.inr (Or.inr hs))
  · intro x hx
    rcases List.mem_append.mp (hperm.mem_iff.mp hx) with hx | hx
    · obtain ⟨h3, h4⟩ := hLtail x hx
      rw [h3, h4]
    · exact C.lab x hx
  · rintro b ⟨s, hs, hb⟩
    refine ((hperm.map Prod.snd).mem_iff).mpr ?_
    rw [List.map_append]
    have old : (∃ s ∈ w, T.tail b = nm s.1) → b ∈ L.map Prod.snd ++ (wcor T d w).map Prod.snd :=
      fun h => List.mem_append_right _ (C.cover b h)
    simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with hs | rfl | rfl | rfl | hs
    · exact old ⟨s, by rw [hw]; simp [hs], hb⟩
    · exact old ⟨(v, m), by rw [hw]; simp, hb⟩
    · refine List.mem_append_left _ ?_
      obtain ⟨i, h3, h4⟩ := crn_surj c (hb.trans hu.symm)
      rw [hu] at h3
      rw [hL, List.map_map]
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr h3, h4⟩
    · exact old ⟨(v, m), by rw [hw]; simp, hb⟩
    · exact old ⟨s, by rw [hw]; simp [hs], hb⟩
  · rw [(hperm.map Prod.snd).nodup_iff, List.map_append, List.nodup_append']
    refine ⟨?_, C.nodup, fun b h3 h4 => ?_⟩
    · have := crn_nodup (T := T) c
      rw [hu] at this
      rw [hL, List.map_map]; exact this
    · obtain ⟨x, h5, rfl⟩ := List.mem_map.mp h3
      obtain ⟨y, h6, h7⟩ := List.mem_map.mp h4
      obtain ⟨s, h8, h9⟩ := wcor_label h6
      refine hnew s h8 ?_
      rw [h9, ← C.lab y h6, h7, (hLtail x h5).2]
  · intro b hb
    rw [hdarts] at hb ⊢
    have old : b ∈ wdarts T d w → T.rev b ∈ wdarts T d w₁ ++ e :: c :: T.rev c ::
        wdarts T (crn T e m) w₂ := fun h => by
      have h3 := C.symm b h
      rw [hdarts0] at h3
      simp only [List.mem_append, List.mem_cons] at h3 ⊢
      tauto
    rw [hdarts0] at old
    simp only [List.mem_append, List.mem_cons] at hb old ⊢
    rcases hb with hb | rfl | rfl | rfl | hb
    · exact old (Or.inl hb)
    · exact old (Or.inr (Or.inl rfl))
    · simp
    · rw [T.rev_rev]; simp
    · exact old (Or.inr (Or.inr hb))
lemma exists_split (C : Contour T nm d w) {v u : ℕ} {c : D} (hv : T.tail c = nm v)
    (hu : T.head c = nm u) (hvw : ∀ s ∈ w, nm s.1 = nm v → s.1 = v) (hv' : ∃ s ∈ w, s.1 = v)
    (hnew : ∀ s ∈ w, nm u ≠ nm s.1) :
    ∃ w₁ m w₂ k, w = w₁ ++ (v, m) :: w₂ ∧ 1 ≤ k ∧ k < m ∧ c = crn T (wend T d w₁) k := by
  obtain ⟨s, hs, rfl⟩ := hv'
  obtain ⟨⟨x, c'⟩, h1, rfl⟩ := List.mem_map.mp (C.cover c ⟨s, hs, hv⟩)
  obtain ⟨w₁, m, w₂, k, h2, h3, h4, h5⟩ := wcor_split h1
  have hx : x = s.1 := by
    refine hvw (x, m) (by rw [h2]; simp) ?_
    rw [← hv]; exact (C.lab _ h1).symm
  subst hx
  refine ⟨w₁, m, w₂, k, h2, h3, lt_of_le_of_ne h4 ?_, h5⟩
  rintro rfl
  have h6 : c' ∈ wdarts T d w := by
    have h7 : c' ∈ wdarts T d w ++ [wend T d w] := by
      have h8 : wend T d (w₁ ++ [(s.1, k)]) = c' := by rw [wend_append]; exact h5.symm
      rw [h2, show w₁ ++ (s.1, k) :: w₂ = (w₁ ++ [(s.1, k)]) ++ w₂ by simp, wdarts_append,
        wend_append (T := T) d (w₁ ++ [(s.1, k)]) w₂, h8]
      cases w₂ with
      | nil => simp [wend]
      | cons t w₂ => simp [wdarts]
    rcases List.mem_append.mp h7 with h | h
    · exact h
    · rw [List.mem_singleton.mp h, C.close, h2]
      cases w₁ <;> simp [wdarts]
  obtain ⟨t, h7, h8⟩ := C.dart_tail (C.symm _ h6)
  exact hnew t h7 (hu.symm.trans h8)
end Contour
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
def lcrn (l : LDart) (k : ℕ) : LDart := (l.1 + Eisenstein.rot l.2, l.2 + 3 - k)
def lend : LDart → Word → LDart
  | l, [] => l
  | l, s :: w => lend (lcrn l s.2) w
def ldarts : LDart → Word → List LDart
  | _, [] => []
  | l, s :: w => l :: ldarts (lcrn l s.2) w
def lcor : LDart → Word → List (ℕ × LDart)
  | _, [] => []
  | l, s :: w => ((List.range s.2).map fun k => (s.1, lcrn l (k + 1))) ++ lcor (lcrn l s.2) w
variable {V D : Type*} {T : DartTriangulation V D}
lemma crn_trace {S : Finset D} {φ : D → LDart} (h : Dev T S φ) (e : D) (k : ℕ)
    (hin : ∀ i, 1 ≤ i → i ≤ k → crn T e i ∉ S) : φ (crn T e (k + 1)) = lcrn (φ e) (k + 1) := by
  have hs : ∀ x : D, T.vrot.symm x = T.fnext (T.rev x) := fun x => by
    rw [Equiv.symm_apply_eq]; exact (fnext_rev T x).symm
  have six : (6 : ZMod 6) = 0 := rfl
  induction k with
  | zero =>
    rw [crn_succ, hs]
    change φ (T.fnext (T.rev (T.rev e))) = _
    rw [T.rev_rev, h.fnext]
    refine Prod.ext rfl ?_
    change (φ e).2 + 2 = (φ e).2 + 3 - ((0 + 1 : ℕ) : ZMod 6)
    push_cast; ring
  | succ k ih =>
    rw [crn_succ, hs, h.fnext, h.rev _ (hin (k + 1) (by omega) le_rfl),
      ih fun i h1 h2 => hin i h1 (by omega)]
    refine Prod.ext ?_ ?_
    · change (φ e).1 + _ + Eisenstein.rot ((φ e).2 + 3 - ((k + 1 : ℕ) : ZMod 6)) +
        Eisenstein.rot ((φ e).2 + 3 - ((k + 1 : ℕ) : ZMod 6) + 3) = (φ e).1 + _
      rw [Eisenstein.rot_add_three]; ring
    · change (φ e).2 + 3 - ((k + 1 : ℕ) : ZMod 6) + 3 + 2 =
        (φ e).2 + 3 - ((k + 1 + 1 : ℕ) : ZMod 6)
      push_cast; linear_combination six
lemma trace_walk {S : Finset D} {φ : D → LDart} (h : Dev T S φ) (w : Word) (d : D)
    (hp : ∀ s ∈ w, 1 ≤ s.2) (hin : ∀ x ∈ winn T d w, x ∉ S) :
    φ (wend T d w) = lend (φ d) w ∧ (wdarts T d w).map φ = ldarts (φ d) w ∧
      (wcor T d w).map (fun c => (c.1, φ c.2)) = lcor (φ d) w := by
  induction w generalizing d with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons s w ih =>
    have h1 : ∀ k < s.2, φ (crn T d (k + 1)) = lcrn (φ d) (k + 1) := fun k hk =>
      crn_trace h d k fun i h1 h2 => hin _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨i - 1, List.mem_range.mpr (by omega), by rw [show i - 1 + 1 = i by omega]⟩))
    have h2 : φ (crn T d s.2) = lcrn (φ d) s.2 := by
      have h3 := hp s List.mem_cons_self
      have := h1 (s.2 - 1) (by omega)
      rwa [show s.2 - 1 + 1 = s.2 by omega] at this
    obtain ⟨i1, i2, i3⟩ := ih (crn T d s.2) (fun t ht => hp t (List.mem_cons_of_mem _ ht))
      fun x hx => hin x (List.mem_append_right _ hx)
    rw [h2] at i1 i2 i3
    refine ⟨i1, congrArg (φ d :: ·) i2, ?_⟩
    change List.map _ (List.map _ _ ++ _) = _ ++ _
    rw [List.map_append, i3, List.map_map]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    exact Prod.ext rfl (h1 k (List.mem_range.mp hk))
structure Trace (l : LDart) (w : Word) (N : LDart → ℕ) : Prop where
  close : lend l w = l
  fnext : ∀ p, N (stdFnext p) = N p
  rev : ∀ p, N p + (ldarts l w).count (stdRev p) = N (stdRev p) + (ldarts l w).count p
  le : ∀ p, ((lcor l w).map Prod.snd).count p ≤ N p
  far : ∃ F₀ : Finset LDart, (∀ p, p ∉ F₀ → N p = 1) ∧
    ∀ F : Finset LDart, F₀ ⊆ F → ∑ p ∈ F, N p + 6 = F.card
lemma count_filter_ncard [DecidableEq D] {L : List D} (hL : L.Nodup) (φ : D → LDart) (p : LDart) :
    (L.map φ).count p = (L.toFinset.filter fun x => φ x = p).card := by
  rw [List.count, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hL.filter _), List.toFinset_filter]
  congr 2
  funext x
  simp
theorem Contour.trace [DecidableEq D] {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w)
    (hT : Counts T) {φ : D → LDart} (h : Dev T (wdarts T d w).toFinset φ) :
    Trace (φ d) w (fun p => {x | φ x = p}.ncard) ∧
      (wdarts T d w).map φ = ldarts (φ d) w ∧
      (wcor T d w).map (fun c => (c.1, φ c.2)) = lcor (φ d) w ∧
      ∀ x, ((lcor (φ d) w).map Prod.snd).count (φ x) = {y | φ y = φ x}.ncard →
        x ∈ (wcor T d w).map Prod.snd := by
  classical
  obtain ⟨h1, h2, h3⟩ := trace_walk h w d C.pos fun x hx hx' =>
    List.disjoint_of_nodup_append C.nodup' hx (List.mem_toFinset.mp hx')
  rw [C.close] at h1
  obtain ⟨hfin, F₀, hF, hsum⟩ := hT _ φ h
  set S := (wdarts T d w).toFinset with hS
  have hnd : (wdarts T d w).Nodup := (List.nodup_append'.mp C.nodup').2.1
  have hcount : ∀ p, (ldarts (φ d) w).count p = (S.filter fun x => φ x = p).card := fun p => by
    rw [← h2]; exact count_filter_ncard hnd φ p
  have hsnd : (lcor (φ d) w).map Prod.snd = ((wcor T d w).map Prod.snd).map φ := by
    rw [← h3, List.map_map, List.map_map]; rfl
  have hcc : ∀ p, ((lcor (φ d) w).map Prod.snd).count p =
      (((wcor T d w).map Prod.snd).toFinset.filter fun x => φ x = p).card := fun p => by
    rw [hsnd]; exact count_filter_ncard C.nodup φ p
  have hsub : ∀ p, (((((wcor T d w).map Prod.snd).toFinset.filter fun x => φ x = p) :
      Finset D) : Set D) ⊆ {x | φ x = p} := fun p x hx => (Finset.mem_filter.mp hx).2
  refine ⟨⟨h1.symm, fun p => ?_, fun p => ?_, fun p => ?_, F₀, hF, hsum⟩, h2, h3, fun x hx => ?_⟩
  · refine (Set.ncard_congr (fun x _ => T.fnext x) (fun x hx => ?_)
      (fun _ _ _ _ h => T.fnext.injective h) fun y hy => ?_).symm
    · exact (h.fnext x).trans (congrArg stdFnext hx)
    · refine ⟨T.fnext.symm y, ?_, T.fnext.apply_symm_apply y⟩
      apply stdFnext.injective
      rw [← h.fnext, T.fnext.apply_symm_apply]; exact hy
  ·
    have split : ∀ q, {x | φ x = q}.ncard =
        ({x | φ x = q} \ (S : Set D)).ncard + (ldarts (φ d) w).count q := fun q => by
      rw [hcount, ← Set.ncard_coe_finset, ← Set.ncard_inter_add_ncard_sdiff_eq_ncard _ (S : Set D)
        (hfin q), add_comm]
      congr 2
      ext x
      simp only [Set.mem_inter_iff, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_coe]
      tauto
    have hbij : ({x | φ x = p} \ (S : Set D)).ncard = ({x | φ x = stdRev p} \ (S : Set D)).ncard := by
      have hSr : ∀ x, x ∉ S → T.rev x ∉ S := fun x hx hx' => hx (by
        have := h.symm _ hx'; rwa [T.rev_rev] at this)
      refine Set.ncard_congr (fun x _ => T.rev x) (fun x hx => ⟨?_, hSr x hx.2⟩)
        (fun _ _ _ _ h => T.rev.injective h) fun y hy => ⟨T.rev y, ⟨?_, hSr y hy.2⟩, T.rev_rev y⟩
      · exact (h.rev x hx.2).trans (congrArg stdRev hx.1)
      · refine (h.rev y hy.2).trans ?_
        rw [show φ y = stdRev p from hy.1, stdRev_stdRev]
    rw [split p, split (stdRev p), hbij]; ring
  · rw [hcc, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (hsub p) (hfin p)
  · rw [hcc, ← Set.ncard_coe_finset] at hx
    have := Set.eq_of_subset_of_ncard_le (hsub (φ x)) hx.ge (hfin _)
    have hx' : x ∈ {y | φ y = φ x} := rfl
    rw [← this] at hx'
    exact List.mem_toFinset.mp (Finset.mem_filter.mp hx').1
instance : Infinite LDart := Infinite.of_injective (fun n : ℕ => ((⟨n, 0⟩, 0) : LDart)) fun a b h => by
  have := congrArg (fun p : LDart => p.1.re) h
  exact Int.ofNat.inj this
def larea : LDart → Word → ℤ
  | _, [] => 0
  | l, s :: w => Eisenstein.det l.1 (Eisenstein.rot l.2) + larea (lcrn l s.2) w
lemma larea_eq (l : LDart) (w : Word) :
    larea l w = ((ldarts l w).map fun p => Eisenstein.det p.1 (Eisenstein.rot p.2)).sum := by
  induction w generalizing l with
  | nil => rfl
  | cons s w ih =>
    change _ + _ = (List.map _ (_ :: _)).sum
    rw [List.map_cons, List.sum_cons, ih]
theorem Trace.area {l : LDart} {w : Word} {N : LDart → ℕ} (h : Trace l w N) :
    larea l w = -2 := by
  rw [larea_eq]
  let f : LDart → ℤ := fun p => Eisenstein.det p.1 (Eisenstein.rot p.2)
  let u : LDart → ℤ := fun p => (N p : ℤ) - 1
  let c : LDart → ℤ := fun p => (ldarts l w).count p
  obtain ⟨F₀, hF, hsum⟩ := h.far
  have hu : (Function.support u).Finite := F₀.finite_toSet.subset fun p hp => by
    by_contra h'
    exact hp (by change (N p : ℤ) - 1 = 0; rw [hF p h']; rfl)
  have hc : (Function.support c).Finite := (ldarts l w).toFinset.finite_toSet.subset fun p hp => by
    by_contra h'
    refine hp ?_
    change ((ldarts l w).count p : ℤ) = 0
    rw [List.count_eq_zero_of_not_mem fun h => h' (Finset.mem_coe.mpr (List.mem_toFinset.mpr h))]; rfl
  have fin : ∀ (g : LDart → ℤ) {v : LDart → ℤ}, (Function.support v).Finite →
      (Function.support fun p => g p * v p).Finite := fun g v hv =>
    hv.subset fun p hp => right_ne_zero_of_mul hp
  have finr : ∀ {v : LDart → ℤ} (e : LDart ≃ LDart), (Function.support v).Finite →
      (Function.support fun p => v (e p)).Finite := fun {v} e hv =>
    hv.preimage (f := e) e.injective.injOn
  have hu1 : ∑ᶠ p, u p = -6 := by
    rw [finsum_eq_sum_of_support_subset u (s := F₀) fun p hp => by
      by_contra h'
      exact hp (by change (N p : ℤ) - 1 = 0; rw [hF p h']; rfl)]
    have := hsum F₀ subset_rfl
    change ∑ p ∈ F₀, ((N p : ℤ) - 1) = -6
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast [← this]; ring
  have huf : ∀ p, u (stdFnext p) = u p := fun p => by
    change (N _ : ℤ) - 1 = (N p : ℤ) - 1; rw [h.fnext]
  have hface : ∀ p, f p + f (stdFnext p) + f (stdFnext (stdFnext p)) = 1 := fun p => by
    obtain ⟨z, k⟩ := p
    change Eisenstein.det z (Eisenstein.rot k) + Eisenstein.det (z + Eisenstein.rot k)
      (Eisenstein.rot (k + 2)) + Eisenstein.det (z + Eisenstein.rot k + Eisenstein.rot (k + 2))
        (Eisenstein.rot (k + 2 + 2)) = 1
    simp only [Eisenstein.det_add_left]
    have h1 : Eisenstein.det z (Eisenstein.rot k) + Eisenstein.det z (Eisenstein.rot (k + 2)) +
        Eisenstein.det z (Eisenstein.rot (k + 2 + 2)) = 0 := by
      rw [← Eisenstein.det_add_right, ← Eisenstein.det_add_right,
        show k + 2 + 2 = k + 4 by ring, Eisenstein.rot_triangle_sum]
      simp [Eisenstein.det]
    have h2 : Eisenstein.det (Eisenstein.rot k) (Eisenstein.rot (k + 2)) +
        (Eisenstein.det (Eisenstein.rot k) (Eisenstein.rot (k + 2 + 2)) +
          Eisenstein.det (Eisenstein.rot (k + 2)) (Eisenstein.rot (k + 2 + 2))) = 1 := by
      clear * -; revert k; decide
    linear_combination h1 + h2
  have hA1 : 3 * ∑ᶠ p, f p * u p = -6 := by
    have e1 : ∑ᶠ p, f (stdFnext p) * u p = ∑ᶠ p, f p * u p := by
      rw [← finsum_comp_equiv stdFnext (f := fun p => f p * u p)]
      exact finsum_congr fun p => by rw [huf]
    have e2 : ∑ᶠ p, f (stdFnext (stdFnext p)) * u p = ∑ᶠ p, f p * u p := by
      rw [← e1, ← finsum_comp_equiv stdFnext (f := fun p => f (stdFnext p) * u p)]
      exact finsum_congr fun p => by rw [huf]
    have e3 : ∑ᶠ p, (f p * u p + f (stdFnext p) * u p + f (stdFnext (stdFnext p)) * u p) = -6 := by
      rw [← hu1]
      exact finsum_congr fun p => by linear_combination u p * hface p
    rw [finsum_add_distrib ((fin f hu).union (fin _ hu) |>.subset (Function.support_add _ _))
      (fin _ hu), finsum_add_distrib (fin f hu) (fin _ hu), e1, e2] at e3
    linear_combination e3
  have hfr : ∀ p, f (stdRev p) = -f p := fun p => by
    obtain ⟨z, k⟩ := p
    change Eisenstein.det (z + Eisenstein.rot k) (Eisenstein.rot (k + 3)) =
      -Eisenstein.det z (Eisenstein.rot k)
    rw [Eisenstein.rot_add_three]
    simp [Eisenstein.det]; ring
  have rr : ∀ v : LDart → ℤ, ∑ᶠ p, f p * v (stdRev p) = -∑ᶠ p, f p * v p := fun v => by
    rw [← finsum_neg_distrib, ← finsum_comp_equiv stdRev (f := fun p => -(f p * v p))]
    exact finsum_congr fun p => by rw [hfr]; ring
  have hrel : ∀ p, f p * u p + f p * c (stdRev p) = f p * u (stdRev p) + f p * c p := fun p => by
    have := h.rev p
    have h' : u p + c (stdRev p) = u (stdRev p) + c p := by
      change (N p : ℤ) - 1 + ((ldarts l w).count (stdRev p) : ℤ) =
        (N (stdRev p) : ℤ) - 1 + ((ldarts l w).count p : ℤ)
      omega
    linear_combination f p * h'
  have hB := finsum_congr hrel
  rw [finsum_add_distrib (fin f hu) (fin f (finr stdRev hc)),
    finsum_add_distrib (fin f (finr stdRev hu)) (fin f hc), rr, rr] at hB
  have hlist : ∑ᶠ p, f p * c p = ((ldarts l w).map f).sum := by
    rw [finsum_eq_sum_of_support_subset _ (s := (ldarts l w).toFinset) fun p hp => by
      by_contra h'
      refine right_ne_zero_of_mul hp ?_
      change ((ldarts l w).count p : ℤ) = 0
      rw [List.count_eq_zero_of_not_mem fun h => h' (Finset.mem_coe.mpr (List.mem_toFinset.mpr h))]; rfl]
    rw [Finset.sum_list_map_count]
    exact Finset.sum_congr rfl fun p _ => by
      rw [nsmul_eq_mul, mul_comm]
      refine congrArg (· * f p) (congrArg (Nat.cast : ℕ → ℤ) ?_)
      simp only [List.count_eq_countP]
      exact List.countP_congr fun x _ => by simp
  change ((ldarts l w).map f).sum = -2
  omega
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
def growW (v u g : ℕ) : Word → List Word
  | [] => []
  | s :: w => (bif s.1 == v then (List.range (s.2 - 1)).map fun k =>
      (v, k + 1) :: (u, g) :: (v, s.2 - (k + 1)) :: w else []) ++ (growW v u g w).map (s :: ·)
lemma mem_growW (v u g : ℕ) {m k : ℕ} (h1 : 1 ≤ k) (h2 : k < m) (w₁ w₂ : Word) :
    w₁ ++ (v, k) :: (u, g) :: (v, m - k) :: w₂ ∈ growW v u g (w₁ ++ (v, m) :: w₂) := by
  induction w₁ with
  | nil =>
    refine List.mem_append_left _ ?_
    rw [show ((v, m).1 == v) = true from beq_self_eq_true v]
    refine List.mem_map.mpr ⟨k - 1, List.mem_range.mpr ?_, ?_⟩
    · change k - 1 < m - 1; omega
    · change (v, k - 1 + 1) :: (u, g) :: (v, m - (k - 1 + 1)) :: w₂ = _
      rw [show k - 1 + 1 = k by omega]; rfl
  | cons s w ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih, rfl⟩)
def ux : ℕ → ℤ | 0 => 1 | 1 => 0 | 2 => -1 | 3 => -1 | 4 => 0 | _ => 1
def uy : ℕ → ℤ | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | _ => -1
def fitsAux : ℕ → ℤ → ℤ → ℤ → Word → Bool
  | j, x, y, a, [] => j == 0 && x == 0 && y == 0 && a == -2
  | j, x, y, a, s :: w =>
      fitsAux ((j + 3 + 5 * s.2) % 6) (x + ux j) (y + uy j) (a + (x * uy j - y * ux j)) w
def fits (w : Word) : Bool := fitsAux 0 0 0 0 w
def sharp (bad : ℕ → ℕ → Bool) : Word → Bool
  | p :: s :: w => (match w with | [] => true | q :: _ => !(s.2 == 1 && bad p.1 q.1)) &&
      sharp bad (s :: w)
  | _ => true
def growAll (bad : ℕ → ℕ → Bool) : List (ℕ × ℕ × ℕ) → List Word → List Word
  | [], L => L
  | (v, u, g) :: t, L => growAll bad t ((L.flatMap (growW v u g)).filter (sharp bad))
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
def enc (l : LDart) : ℕ := (l.1.re + 10).toNat + 20 * (l.1.im + 10).toNat + 400 * l.2.val
def bitsOf (L : List ℕ) : ℕ := L.foldr (fun i A => Nat.lor A (2 ^ i)) 0
def upNum (L : List LDart) (z : Eisenstein) : ℤ :=
  L.foldr (fun e n => n + match e.2.val with
    | 0 => if e.1.re = z.re ∧ e.1.im ≤ z.im then 1 else 0
    | 3 => if e.1.re = z.re + 1 ∧ e.1.im ≤ z.im then -1 else 0
    | 5 => if e.1.re = z.re ∧ e.1.im ≤ z.im then 1 else 0
    | 2 => if e.1.re = z.re + 1 ∧ e.1.im < z.im then -1 else 0
    | _ => 0) 1
def lnum (L : List LDart) (p : LDart) : ℤ :=
  let dn : Eisenstein → ℤ := fun z =>
    upNum L z - L.count (z, 0) + L.count (z + 1, 3)
  match p.2.val with
  | 0 => upNum L p.1
  | 2 => upNum L (p.1 + Eisenstein.rot 3)
  | 4 => upNum L (p.1 + Eisenstein.rot 4)
  | 1 => dn (p.1 + Eisenstein.rot 2)
  | 3 => dn (p.1 + Eisenstein.rot 3)
  | _ => dn p.1
def ev {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n
def km (K p k : ℕ) : ℕ :=
  Nat.xor (Nat.mod (Nat.shiftRight K (Nat.mul 16 (Nat.add p (Nat.mul 400 k)))) 65536) 32768
def wd (W p : ℕ) : ℕ := Nat.mod (Nat.add (Nat.mod (Nat.shiftRight W (Nat.mul 12 p)) 4096) 2048) 4096
def wk (U a κ : ℕ) : ℕ := bif Nat.beq κ 15 then a else Nat.mod (Nat.shiftRight U (Nat.mul 12 κ)) 4096
def al4 (m i : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight m i) 15) 0 || ((!(m.testBit i) || f i) &&
    ((!(m.testBit (Nat.add i 1)) || f (Nat.add i 1)) &&
      ((!(m.testBit (Nat.add i 2)) || f (Nat.add i 2)) &&
        (!(m.testBit (Nat.add i 3)) || f (Nat.add i 3)))))
def al (m : ℕ) (f : ℕ → Bool) : Bool :=
  bif Nat.beq m 32768 then f 15 else al4 m 0 f && (al4 m 4 f && (al4 m 8 f && al4 m 12 f))
def tst (K U W B E : ℕ) (k k1 k2 k3 k4 k5 o1 o2 o3 o4 p : ℕ) : Bool :=
  ev (Nat.sub (Nat.add p o1) 20) fun p1 => ev (Nat.sub (Nat.add p o2) 20) fun p2 =>
  ev (Nat.sub (Nat.add p o3) 20) fun p3 => ev (wd W p) fun a => ev (wd W p1) fun b =>
  ev (wd W p2) fun c => ev (wd W p3) fun d => ev (km K p k) fun mt => ev (km K p1 k2) fun mh =>
  ev (km K p2 k4) fun mo => ev (Nat.land mt (km K p k5)) fun mt' =>
  ev (Nat.land mh (km K p1 k3)) fun mh' => ev (km K p3 k1) fun mo' =>
  al mt (fun t => ev (wk U a t) fun wt => al mh fun h => B.testBit (16 * t + h) ||
    ev (wk U b h) fun wh => Nat.ble wt (Nat.add 576 wh) && al mo fun o =>
      Nat.ble (Nat.add wt wh) (Nat.add 480 (Nat.mul 2 (wk U c o))) ||
        B.testBit (16 * t + o) || B.testBit (16 * h + o)) &&
  (Nat.ble 3 k || al mt' fun t => ev (wk U a t) fun wt => al mh' fun h => E.testBit (16 * t + h) ||
    ev (wk U b h) fun wh => al mo fun o => al mo' fun o' =>
      Nat.ble (Nat.add wt wh) (Nat.add 240 (Nat.add (wk U c o) (wk U d o'))) ||
        B.testBit (16 * t + o) || B.testBit (16 * h + o) ||
        B.testBit (16 * t + o') || B.testBit (16 * h + o')) &&
  (Nat.ble 3 k || !(mt.testBit 15) || ev (Nat.sub (Nat.add p o4) 20) fun p4 => ev (wd W p4) fun e =>
    al mh fun h => al (km K p4 k5) fun h' =>
      Nat.ble (Nat.mul 2 a) (Nat.add 576 (Nat.add (wk U b h) (wk U e h'))))
def boxP : List ℕ := (List.range 13).flatMap fun b => (List.range 13).map fun a => a + 4 + 20 * (b + 4)
def boxTest (K U W B E : ℕ) : Bool :=
  boxP.all fun p => ev p fun p =>
    tst K U W B E 0 1 2 3 4 5 21 40 1 19 p && tst K U W B E 1 2 3 4 5 0 40 39 21 0 p &&
    tst K U W B E 2 3 4 5 0 1 39 19 40 1 p && tst K U W B E 3 4 5 0 1 2 19 0 39 21 p &&
    tst K U W B E 4 5 0 1 2 3 0 1 19 40 p && tst K U W B E 5 0 1 2 3 4 1 21 0 39 p
def rimP : List ℕ := ((List.range 17).flatMap fun b => (List.range 17).map fun a =>
  a + 2 + 20 * (b + 2)).filter fun p => !(Nat.ble 5 (p % 20) && Nat.ble (p % 20) 15 &&
    Nat.ble 5 (p / 20) && Nat.ble (p / 20) 15)
def fullC (LC : List (ℕ × LDart)) (LD : List LDart) : List (ℕ × LDart) :=
  LC.filter fun c => decide (lnum LD c.2 ≤ (LC.map Prod.snd).count c.2)
def keyT (LC : List (ℕ × LDart)) (LD : List LDart) : ℕ :=
  bitsOf (LC.map (fun c => 16 * enc c.2 + c.1) ++ (fullC LC LD).map fun c => 16 * enc c.2 + 15)
def badL (L : List (ℕ × ℕ)) : List ℕ :=
  L.map (fun p => 16 * p.1 + p.2) ++ L.map (fun p => 16 * p.2 + p.1) ++
    (List.range 15).map fun x => 16 * x + x
def treeL : ℕ → Word → List ℕ
  | _, [] => []
  | x, s :: w => (16 * x + s.1) :: treeL s.1 w
def lastL (w : Word) : ℕ := (w.getLastD (0, 0)).1
def tabU (U : List ℕ) : ℕ := U.foldr (fun u A => A * 4096 + u) 0
def tabW (W : List (ℕ × ℕ)) : ℕ := W.foldr (fun u A => A + Nat.shiftLeft u.2 (12 * u.1)) 0
def steps : ℕ → LDart → Word → List (ℕ × LDart × ℕ × ℕ)
  | _, _, [] => []
  | x, l, s :: w => (x, l, s.1, s.2) :: steps s.1 (lcrn l s.2) w
def nextS (L : List (ℕ × LDart × ℕ × ℕ)) (y x : ℕ) : List (ℕ × LDart × ℕ × ℕ) :=
  L.filter fun t => t.1 == y && t.2.2.1 == x
def farL (L : List (ℕ × LDart × ℕ × ℕ)) : ℕ → ℕ × LDart × ℕ × ℕ → ℕ → List LDart
  | 0, _, _ => []
  | f + 1, s, n => if n ≤ s.2.2.2 then [lcrn s.2.1 n] else
      (L.filter fun u => u.1 == s.2.2.1 && u.2.1 == lcrn s.2.1 s.2.2.2).flatMap fun u =>
        (nextS L u.2.2.1 s.2.2.1).flatMap fun t => farL L f t (n - s.2.2.2)
def alK (K U W : ℕ) (l : LDart) (f : ℕ → ℕ → Bool) : Bool :=
  ev (enc l) fun c => ev (c % 400) fun p => ev (wd W p) fun a =>
    al (km K p (c / 400)) fun κ => ev (wk U a κ) (f κ)
def treeTest (K U W : ℕ) (L : List (ℕ × LDart × ℕ × ℕ)) : Bool :=
  L.all fun s => (nextS L s.2.2.1 s.1).all fun t =>
    ev (wk U 0 s.1 + wk U 0 s.2.2.1) fun a =>
      alK K U W (stdFnext (stdFnext s.2.1)) fun _ o => alK K U W (stdFnext (stdFnext t.2.1)) fun _ o' =>
        Nat.ble a (240 + o + o')
def ringTest (K U W : ℕ) (L : List (ℕ × LDart × ℕ × ℕ)) : Bool :=
  L.all fun s => ev (2 * wk U 0 s.2.2.1) fun a => (List.range s.2.2.2).all fun k =>
    alK K U W (stdFnext (lcrn s.2.1 (k + 1))) fun _ h => (farL L 4 s (k + 4)).all fun l' =>
      alK K U W (stdFnext l') fun _ h' => Nat.ble a (576 + h + h')
def valTest (U : ℕ) (ds : List (ℕ × ℕ)) : Bool :=
  Nat.ble (800 + (ds.map fun x => x.2 * 2048 + 6 * wk U 0 x.1).sum)
    ((ds.map fun x => x.2 * wk U 0 x.1 + 6 * 2048).sum)
def nearO (LC : List (ℕ × LDart)) : Bool :=
  LC.all fun c => decide (-5 ≤ c.2.1.re ∧ c.2.1.re ≤ 5 ∧ -5 ≤ c.2.1.im ∧ c.2.1.im ≤ 5 ∧ c.1 < 15)
def chkW (bad : List (ℕ × ℕ)) (ds : List (ℕ × ℕ)) (w : Word) (l : LDart) (U : List ℕ)
    (W : List (ℕ × ℕ)) : Bool :=
  let LC := lcor l w
  ev (keyT LC (ldarts l w)) fun K => ev (tabU U) fun U => ev (tabW W) fun W =>
  ev (bitsOf (badL bad)) fun B => ev (bitsOf (badL bad ++ treeL (lastL w) w)) fun E =>
    let L := steps (lastL w) l w
    nearO LC && valTest U ds && (rimP.all fun p => Nat.beq (wd W p) 2048) &&
      treeTest K U W L && ringTest K U W L && boxTest K U W B E
def chkN (w : Word) : Bool :=
  let l : LDart := (0, 0)
  let LC := lcor l w
  let LD := ldarts l w
  LC.any fun c => decide (lnum LD c.2 < (LC.map Prod.snd).count c.2)
def chkB (bad : List (ℕ × ℕ)) (w : Word) : Bool :=
  let l : LDart := (0, 0)
  let LC := lcor l w
  ev (keyT LC (ldarts l w)) fun K => ev (bitsOf (badL bad)) fun B =>
    nearO LC && LC.any fun c => alK K 0 0 (stdFnext c.2) fun κ _ => B.testBit (16 * c.1 + κ)
inductive Cert
  | num
  | adj
  | wt (l : LDart) (U : List ℕ) (W : List (ℕ × ℕ))
def chk (bad ds : List (ℕ × ℕ)) (w : Word) : Cert → Bool
  | .num => chkN w
  | .adj => chkB bad w
  | .wt l U W => chkW bad ds w l U W
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
lemma upNum_eq_one (L : List LDart) :
    ∃ B : ℤ, ∀ z : Eisenstein, z.im < B → upNum L z = 1 := by
  induction L with
  | nil => exact ⟨0, fun _ _ => rfl⟩
  | cons e L ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨min B e.1.im, fun z hz => ?_⟩
    have h1 : ¬ e.1.im ≤ z.im := by omega
    have h2 : ¬ e.1.im < z.im := by omega
    have h3 := hB z (by omega)
    obtain ⟨u, k⟩ := e
    change upNum L z + _ = 1
    rw [h3]
    fin_cases k <;> simp_all [ZMod.val]
lemma upNum_sub (L : List LDart) (z : Eisenstein) :
    upNum L z - upNum L (z + Eisenstein.rot 4) =
      (L.count (z, 0) : ℤ) - L.count (z + 1, 3) + L.count (z, 5) -
        L.count (z + Eisenstein.rot 5, 2) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨⟨a, b⟩, k⟩ := e
    obtain ⟨x, y⟩ := z
    have h4 : (⟨x, y⟩ : Eisenstein) + Eisenstein.rot 4 = ⟨x, y - 1⟩ :=
      Eisenstein.ext (add_zero x) rfl
    have h5 : (⟨x, y⟩ : Eisenstein) + Eisenstein.rot 5 = ⟨x + 1, y - 1⟩ :=
      Eisenstein.ext rfl rfl
    have h1 : (⟨x, y⟩ : Eisenstein) + 1 = ⟨x + 1, y⟩ := Eisenstein.ext rfl (add_zero y)
    rw [h4, h5, h1] at ih ⊢
    simp only [List.count_cons, beq_iff_eq, Prod.mk.injEq, Eisenstein.mk.injEq]
    change (upNum L ⟨x, y⟩ + _) - (upNum L ⟨x, y - 1⟩ + _) = _
    have six : ∀ j : ZMod 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    rcases six k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [show (0 : ZMod 6).val = 0 from rfl, show (1 : ZMod 6).val = 1 from rfl,
        show (2 : ZMod 6).val = 2 from rfl, show (3 : ZMod 6).val = 3 from rfl,
        show (4 : ZMod 6).val = 4 from rfl, show (5 : ZMod 6).val = 5 from rfl,
        show (1 : ZMod 6) ≠ 0 by decide, show (1 : ZMod 6) ≠ 3 by decide,
        show (1 : ZMod 6) ≠ 5 by decide, show (1 : ZMod 6) ≠ 2 by decide,
        show (2 : ZMod 6) ≠ 0 by decide, show (2 : ZMod 6) ≠ 3 by decide,
        show (2 : ZMod 6) ≠ 5 by decide, show (3 : ZMod 6) ≠ 0 by decide,
        show (3 : ZMod 6) ≠ 5 by decide, show (3 : ZMod 6) ≠ 2 by decide,
        show (4 : ZMod 6) ≠ 0 by decide, show (4 : ZMod 6) ≠ 3 by decide,
        show (4 : ZMod 6) ≠ 5 by decide, show (4 : ZMod 6) ≠ 2 by decide,
        show (5 : ZMod 6) ≠ 0 by decide, show (5 : ZMod 6) ≠ 3 by decide,
        show (5 : ZMod 6) ≠ 2 by decide, show (0 : ZMod 6) ≠ 3 by decide,
        show (0 : ZMod 6) ≠ 5 by decide, show (0 : ZMod 6) ≠ 2 by decide,
        and_true, and_false, if_false] <;>
      (try split_ifs) <;> omega
theorem Trace.num {l : LDart} {w : Word} {N : LDart → ℕ} (h : Trace l w N) (p : LDart) :
    (N p : ℤ) = lnum (ldarts l w) p := by
  set L := ldarts l w with hL
  have up2 : ∀ z : Eisenstein, N (z + 1, 2) = N (z, 0) := fun z => h.fnext (z, 0)
  have up4 : ∀ z : Eisenstein, N (z + 1 + Eisenstein.rot 2, 4) = N (z, 0) := fun z =>
    (h.fnext (z + 1, 2)).trans (up2 z)
  have dn1 : ∀ z : Eisenstein, N (z + Eisenstein.rot 5, 1) = N (z, 5) := fun z =>
    h.fnext (z, 5)
  have dn3 : ∀ z : Eisenstein, N (z + Eisenstein.rot 5 + Eisenstein.rot 1, 3) = N (z, 5) :=
    fun z => (h.fnext (z + Eisenstein.rot 5, 1)).trans (dn1 z)
  have e10 : ∀ z : Eisenstein, z + Eisenstein.rot 5 + Eisenstein.rot 1 = z + 1 := fun z =>
    Eisenstein.ext (by change z.re + 1 + 0 = z.re + 1; omega)
      (by change z.im + -1 + 1 = z.im + 0; omega)
  have low : ∀ z : Eisenstein, (N (z, 5) : ℤ) = N (z, 0) - L.count (z, 0) + L.count (z + 1, 3) := by
    intro z
    have h1 := h.rev (z, 0)
    rw [← hL] at h1
    change N (z, 0) + L.count (z + 1, 3) = N (z + 1, 3) + L.count (z, 0) at h1
    have h2 := dn3 z
    rw [e10] at h2
    omega
  have col : ∀ z : Eisenstein, (N (z, 0) : ℤ) - upNum L z =
      N (z + Eisenstein.rot 4, 0) - upNum L (z + Eisenstein.rot 4) := by
    intro z
    have h1 := h.rev (z, 5)
    rw [← hL] at h1
    change N (z, 5) + L.count (z + Eisenstein.rot 5, 2) =
      N (z + Eisenstein.rot 5, 2) + L.count (z, 5) at h1
    have h2 := up2 (z + Eisenstein.rot 4)
    have e : z + Eisenstein.rot 4 + 1 = z + Eisenstein.rot 5 :=
      Eisenstein.ext (by change z.re + 0 + 1 = z.re + 1; omega)
        (by change z.im + -1 + 0 = z.im + -1; omega)
    rw [e] at h2
    have h3 := low z
    have h4 := upNum_sub L z
    omega
  have main : ∀ z : Eisenstein, (N (z, 0) : ℤ) = upNum L z := by
    obtain ⟨F₀, hF, -⟩ := h.far
    obtain ⟨B, hB⟩ := upNum_eq_one L
    obtain ⟨C, hC⟩ := (F₀.image fun q => q.1.im).bddBelow
    have base : ∀ z : Eisenstein, z.im < min B C → (N (z, 0) : ℤ) = upNum L z := fun z hz => by
      have h1 : (z, (0 : ZMod 6)) ∉ F₀ := fun hm => by
        have : C ≤ z.im := hC (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun q => q.1.im) hm))
        omega
      rw [hF _ h1, hB z (by omega), Nat.cast_one]
    have all : ∀ x y : ℤ, (N (⟨x, y⟩, 0) : ℤ) = upNum L ⟨x, y⟩ := by
      intro x y
      rcases lt_or_ge y (min B C) with hy | hy
      · exact base _ hy
      have : ∀ n, min B C - 1 ≤ n → (N (⟨x, n⟩, 0) : ℤ) = upNum L ⟨x, n⟩ := by
        intro n hn
        induction n, hn using Int.leInduction with
        | base => exact base _ (by change min B C - 1 < min B C; omega)
        | succ n _ ih =>
          have h1 := col ⟨x, n + 1⟩
          have e : (⟨x, n + 1⟩ : Eisenstein) + Eisenstein.rot 4 = ⟨x, n⟩ :=
            Eisenstein.ext (add_zero x) (by change n + 1 + -1 = n; omega)
          rw [e] at h1
          omega
      exact this y (by omega)
    exact fun z => all z.re z.im
  have down : ∀ z : Eisenstein,
      (N (z, 5) : ℤ) = upNum L z - L.count (z, 0) + L.count (z + 1, 3) := fun z => by
    rw [low, main]
  obtain ⟨z, k⟩ := p
  have six : ∀ j : ZMod 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases six k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact main z
  · change (N (z, 1) : ℤ) = upNum L (z + Eisenstein.rot 2) -
      L.count (z + Eisenstein.rot 2, 0) + L.count (z + Eisenstein.rot 2 + 1, 3)
    have e : z + Eisenstein.rot 2 + Eisenstein.rot 5 = z :=
      Eisenstein.ext (by change z.re + -1 + 1 = z.re; omega)
        (by change z.im + 1 + -1 = z.im; omega)
    have h1 := dn1 (z + Eisenstein.rot 2)
    rw [e] at h1
    rw [h1, down]
  · change (N (z, 2) : ℤ) = upNum L (z + Eisenstein.rot 3)
    have e : z + Eisenstein.rot 3 + 1 = z :=
      Eisenstein.ext (by change z.re + -1 + 1 = z.re; omega)
        (by change z.im + 0 + 0 = z.im; omega)
    have h1 := up2 (z + Eisenstein.rot 3)
    rw [e] at h1
    rw [h1, main]
  · change (N (z, 3) : ℤ) = upNum L (z + Eisenstein.rot 3) -
      L.count (z + Eisenstein.rot 3, 0) + L.count (z + Eisenstein.rot 3 + 1, 3)
    have e : z + Eisenstein.rot 3 + Eisenstein.rot 5 + Eisenstein.rot 1 = z :=
      Eisenstein.ext (by change z.re + -1 + 1 + 0 = z.re; omega)
        (by change z.im + 0 + -1 + 1 = z.im; omega)
    have h1 := dn3 (z + Eisenstein.rot 3)
    rw [e] at h1
    rw [h1, down]
  · change (N (z, 4) : ℤ) = upNum L (z + Eisenstein.rot 4)
    have e : z + Eisenstein.rot 4 + 1 + Eisenstein.rot 2 = z :=
      Eisenstein.ext (by change z.re + 0 + 1 + -1 = z.re; omega)
        (by change z.im + -1 + 0 + 1 = z.im; omega)
    have h1 := up4 (z + Eisenstein.rot 4)
    rw [e] at h1
    rw [h1, main]
  · exact down z
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
variable {V D : Type*}
def InBox (n : ℤ) (z : Eisenstein) : Prop := -n ≤ z.re ∧ z.re ≤ n ∧ -n ≤ z.im ∧ z.im ≤ n
def posc (z : Eisenstein) : ℕ := (z.re + 10).toNat + 20 * (z.im + 10).toNat
lemma enc_eq (l : LDart) : enc l = posc l.1 + 400 * l.2.val := rfl
structure Keyed (T : DartTriangulation V D) (S : Finset D) (φ : D → LDart) (key ω : V → ℕ)
    (K U W : ℕ) : Prop where
  dev : Dev T S φ
  le : ∀ v, key v ≤ 15
  tree : ∀ d ∈ S, key (T.tail d) ≠ 15
  reg : ∀ v, key v = 15 → T.deg v = 6
  mask : ∀ d, InBox 8 (φ d).1 →
    (km K (posc (φ d).1) (φ d).2.val).testBit (key (T.tail d)) = true
  val : ∀ d, InBox 8 (φ d).1 → ω (T.tail d) = wk U (wd W (posc (φ d).1)) (key (T.tail d))
  lab : ∀ v, key v ≠ 15 → ω v = wk U 0 (key v)
  off : ∀ d, ¬ InBox 5 (φ d).1 → key (T.tail d) = 15
  far : ∀ d, ¬ InBox 5 (φ d).1 → ω (T.tail d) = 2048
noncomputable def real (ω : V → ℕ) (v : V) : ℝ := ((ω v : ℝ) - 2048) / 240
@[simp] lemma ev_eq {α : Type} (n : ℕ) (f : ℕ → α) : ev n f = f n := by
  cases n <;> rfl
lemma al4_spec {m i : ℕ} {f : ℕ → Bool} (h : al4 m i f = true) {j : ℕ} (hj : j < 4)
    (hm : m.testBit (i + j) = true) : f (i + j) = true := by
  have h0 : Nat.beq (Nat.land (Nat.shiftRight m i) 15) 0 = false := by
    rw [Bool.eq_false_iff]
    intro h'
    have h1 : (m >>> i &&& 15).testBit j = false := by
      rw [show m >>> i &&& 15 = 0 from Nat.eq_of_beq_eq_true h', Nat.zero_testBit]
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hm, Bool.true_and] at h1
    interval_cases j <;> exact absurd h1 (by decide)
  simp only [al4, h0, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  interval_cases j
  · rw [Nat.add_zero] at hm ⊢; rwa [hm] at h1
  · rw [show Nat.add i 1 = i + 1 from rfl, hm] at h2; exact h2
  · rw [show Nat.add i 2 = i + 2 from rfl, hm] at h3; exact h3
  · rw [show Nat.add i 3 = i + 3 from rfl, hm] at h4; exact h4
lemma al_spec {m : ℕ} {f : ℕ → Bool} (h : al m f = true) {κ : ℕ} (hκ : κ ≤ 15)
    (hm : m.testBit κ = true) : f κ = true := by
  unfold al at h
  cases hb : Nat.beq m 32768 with
  | true =>
    rw [hb] at h
    obtain rfl := Nat.eq_of_beq_eq_true hb
    have : κ = 15 := by interval_cases κ <;> first | rfl | exact absurd hm (by decide)
    rw [this]; exact h
  | false =>
    rw [hb, cond_false, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rcases (by omega : κ < 4 ∨ (4 ≤ κ ∧ κ < 8) ∨ (8 ≤ κ ∧ κ < 12) ∨ 12 ≤ κ) with
      c | c | c | c
    · simpa using al4_spec h1 c (by simpa using hm)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c.1
      exact al4_spec h2 (by omega) hm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c.1
      exact al4_spec h3 (by omega) hm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
      exact al4_spec h4 (by omega) hm
lemma Keyed.alK {T : DartTriangulation V D} {S : Finset D} {φ : D → LDart} {key ω : V → ℕ}
    {K U W : ℕ} (H : Keyed T S φ key ω K U W) {l : LDart} {f : ℕ → ℕ → Bool}
    (h : alK K U W l f = true) {d : D} (hd : φ d = l) (hl : InBox 8 l.1) :
    f (key (T.tail d)) (ω (T.tail d)) = true := by
  subst hd
  have hp : posc (φ d).1 < 400 := by
    obtain ⟨h1, h2, h3, h4⟩ := hl; unfold posc; omega
  have e1 : enc (φ d) % 400 = posc (φ d).1 := by rw [enc_eq]; omega
  have e2 : enc (φ d) / 400 = (φ d).2.val := by rw [enc_eq]; omega
  simp only [Structure.alK, ev_eq, e1, e2] at h
  rw [H.val d hl]
  exact al_spec h (H.le _) (H.mask d hl)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
lemma sum_core (s : Finset V) (g : V → ℤ) (h : ∀ v, v ∉ s → P.tri.deg v = 6) :
    ∑ v ∈ (toPlaneMap P).coreV, g v * (toPlaneMap P).defect v =
      ∑ v ∈ s, g v * ((P.tri.deg v : ℤ) - 6) := by
  refine (Finset.sum_subset (Finset.subset_union_left (s₂ := s)) (fun v _ hv => ?_)).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := (toPlaneMap P).coreV))
      (fun v _ hv => ?_)).symm
  · have h1 : (P.tri.deg v : ℤ) - 6 = 0 := P.ext.regular_outside_core v hv
    change g v * ((P.tri.deg v : ℤ) - 6) = 0
    rw [h1, mul_zero]
  · change g v * ((P.tri.deg v : ℤ) - 6) = 0
    rw [h v hv]; norm_num
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
lemma wk_eight (U a : ℕ) : wk U a 15 = a := rfl
lemma tst_spec {K U W B E k k1 k2 k3 k4 k5 o1 o2 o3 o4 p p1 p2 p3 p4 : ℕ}
    (hk : tst K U W B E k k1 k2 k3 k4 k5 o1 o2 o3 o4 p = true)
    (e1 : p + o1 - 20 = p1) (e2 : p + o2 - 20 = p2) (e3 : p + o3 - 20 = p3)
    (e4 : p + o4 - 20 = p4) {t h : ℕ} (ht8 : t ≤ 15) (hh8 : h ≤ 15)
    (ht : (km K p k).testBit t = true) (hh : (km K p1 k2).testBit h = true)
    (hth : B.testBit (16 * t + h) = false) :
    (∀ o, o ≤ 15 → (km K p2 k4).testBit o = true → B.testBit (16 * t + o) = false →
      B.testBit (16 * h + o) = false →
      wk U (wd W p) t ≤ 576 + wk U (wd W p1) h ∧
        wk U (wd W p) t + wk U (wd W p1) h ≤ 480 + 2 * wk U (wd W p2) o) ∧
    (k < 3 → E.testBit (16 * t + h) = false → ∀ o o', o ≤ 15 → o' ≤ 15 →
      (km K p k5).testBit t = true → (km K p1 k3).testBit h = true →
      (km K p2 k4).testBit o = true → (km K p3 k1).testBit o' = true →
      B.testBit (16 * t + o) = false → B.testBit (16 * h + o) = false →
      B.testBit (16 * t + o') = false → B.testBit (16 * h + o') = false →
      wk U (wd W p) t + wk U (wd W p1) h ≤
        240 + (wk U (wd W p2) o + wk U (wd W p3) o')) ∧
    (k < 3 → t = 15 → ∀ h', h' ≤ 15 → (km K p4 k5).testBit h' = true →
      2 * wd W p ≤ 576 + (wk U (wd W p1) h + wk U (wd W p4) h')) := by
  simp only [tst, ev_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, e1, e2, e3, e4,
    Bool.and_eq_true] at hk
  obtain ⟨⟨hA, hB⟩, hC⟩ := hk
  refine ⟨fun o ho8 ho hto hho => ?_, fun hk3 hE o o' ho8 ho8' ht' hh' ho ho' b1 b2 b3 b4 => ?_,
    fun hk3 h8 h' hh8' hh' => ?_⟩
  · have A := al_spec (al_spec hA ht8 ht) hh8 hh
    rw [hth, Bool.false_or, Bool.and_eq_true, Nat.ble_eq] at A
    have A2 := al_spec A.2 ho8 ho
    rw [hto, hho, Bool.or_false, Bool.or_false, Nat.ble_eq] at A2
    exact ⟨A.1, A2⟩
  · have h3 : Nat.ble 3 k = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    rw [h3, Bool.false_or] at hB
    have m1 : (Nat.land (km K p k) (km K p k5)).testBit t = true := by
      change (km K p k &&& km K p k5).testBit t = true
      rw [Nat.testBit_and, ht, ht']; rfl
    have m2 : (Nat.land (km K p1 k2) (km K p1 k3)).testBit h = true := by
      change (km K p1 k2 &&& km K p1 k3).testBit h = true
      rw [Nat.testBit_and, hh, hh']; rfl
    have A := al_spec (al_spec hB ht8 m1) hh8 m2
    rw [hE, Bool.false_or] at A
    have A2 := al_spec (al_spec A ho8 ho) ho8' ho'
    rw [b1, b2, b3, b4, Bool.or_false, Bool.or_false, Bool.or_false, Bool.or_false,
      Nat.ble_eq] at A2
    exact A2
  · have h3 : Nat.ble 3 k = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    subst h8
    rw [h3, ht, Bool.false_or, Bool.not_true, Bool.false_or] at hC
    have A := al_spec (al_spec hC hh8 hh) hh8' hh'
    rw [Nat.ble_eq] at A
    exact A
def off (j : ZMod 6) : ℕ := [21, 40, 39, 19, 0, 1].getD j.val 0
lemma posc_step {z : Eisenstein} (hz : InBox 8 z) (j : ZMod 6) :
    posc z + off j - 20 = posc (z + Eisenstein.rot j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨x, y⟩ := z
  dsimp only at h1 h2 h3 h4
  fin_cases j
  · change (x + 10).toNat + 20 * (y + 10).toNat + 21 - 20 =
      (x + 1 + 10).toNat + 20 * (y + 0 + 10).toNat
    omega
  · change (x + 10).toNat + 20 * (y + 10).toNat + 40 - 20 =
      (x + 0 + 10).toNat + 20 * (y + 1 + 10).toNat
    omega
  · change (x + 10).toNat + 20 * (y + 10).toNat + 39 - 20 =
      (x + -1 + 10).toNat + 20 * (y + 1 + 10).toNat
    omega
  · change (x + 10).toNat + 20 * (y + 10).toNat + 19 - 20 =
      (x + -1 + 10).toNat + 20 * (y + 0 + 10).toNat
    omega
  · change (x + 10).toNat + 20 * (y + 10).toNat + 0 - 20 =
      (x + 0 + 10).toNat + 20 * (y + -1 + 10).toNat
    omega
  · change (x + 10).toNat + 20 * (y + 10).toNat + 1 - 20 =
      (x + 1 + 10).toNat + 20 * (y + -1 + 10).toNat
    omega
lemma rot_coord (j : ZMod 6) : -1 ≤ (Eisenstein.rot j).re ∧ (Eisenstein.rot j).re ≤ 1 ∧
    -1 ≤ (Eisenstein.rot j).im ∧ (Eisenstein.rot j).im ≤ 1 := by
  fin_cases j <;> decide
lemma inBox_step {n : ℤ} {z : Eisenstein} (hz : InBox n z) (j : ZMod 6) :
    InBox (n + 1) (z + Eisenstein.rot j) := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨r1, r2, r3, r4⟩ := rot_coord j
  change -(n + 1) ≤ z.re + (Eisenstein.rot j).re ∧ z.re + (Eisenstein.rot j).re ≤ n + 1 ∧
    -(n + 1) ≤ z.im + (Eisenstein.rot j).im ∧ z.im + (Eisenstein.rot j).im ≤ n + 1
  omega
lemma not_inBox_step {z : Eisenstein} (hz : ¬ InBox 6 z) (j : ZMod 6) :
    ¬ InBox 5 (z + Eisenstein.rot j) := by
  intro h
  apply hz
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨r1, r2, r3, r4⟩ := rot_coord j
  change -5 ≤ z.re + (Eisenstein.rot j).re at h1
  change z.re + (Eisenstein.rot j).re ≤ 5 at h2
  change -5 ≤ z.im + (Eisenstein.rot j).im at h3
  change z.im + (Eisenstein.rot j).im ≤ 5 at h4
  unfold InBox
  omega
lemma not_inBox_five {z : Eisenstein} (hz : ¬ InBox 6 z) : ¬ InBox 5 z := by
  intro h
  apply hz
  unfold InBox at h ⊢
  omega
lemma add_three_lt : ∀ k : ZMod 6, ¬ k.val < 3 → (k + 3).val < 3 := by decide
lemma boxTest_spec {K U W B E : ℕ} (h : boxTest K U W B E = true) {z : Eisenstein}
    (hz : InBox 6 z) (k : ZMod 6) :
    tst K U W B E k.val (k + 1).val (k + 2).val (k + 3).val (k + 4).val (k + 5).val
      (off k) (off (k + 1)) (off (k + 5)) (off (k + 3)) (posc z) = true := by
  have hmem : posc z ∈ boxP := by
    obtain ⟨h1, h2, h3, h4⟩ := hz
    refine List.mem_flatMap.mpr ⟨(z.im + 6).toNat, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨(z.re + 6).toNat, List.mem_range.mpr (by omega), ?_⟩⟩
    unfold posc; omega
  have A := List.all_eq_true.mp h _ hmem
  simp only [ev_eq, Bool.and_eq_true] at A
  obtain ⟨⟨⟨⟨⟨A0, A1⟩, A2⟩, A3⟩, A4⟩, A5⟩ := A
  fin_cases k
  exacts [A0, A1, A2, A3, A4, A5]
section Surface
variable {V D : Type*} {T : DartTriangulation V D} {S : Finset D} {φ : D → LDart}
lemma phi_fnext (h : Dev T S φ) {d : D} {z : Eisenstein} {k : ZMod 6} (hd : φ d = (z, k)) :
    φ (T.fnext d) = (z + Eisenstein.rot k, k + 2) := by
  rw [h.fnext, hd]; rfl
lemma phi_fnext_sq (h : Dev T S φ) {d : D} {z : Eisenstein} {k : ZMod 6} (hd : φ d = (z, k)) :
    φ (T.fnext (T.fnext d)) = (z + Eisenstein.rot (k + 1), k + 4) := by
  rw [phi_fnext h (phi_fnext h hd), add_assoc, Eisenstein.rot_add_two, add_assoc,
    show (2 : ZMod 6) + 2 = 4 by decide]
lemma phi_rev (h : Dev T S φ) {d : D} (hS : d ∉ S) {z : Eisenstein} {k : ZMod 6}
    (hd : φ d = (z, k)) : φ (T.rev d) = (z + Eisenstein.rot k, k + 3) := by
  rw [h.rev d hS, hd]; rfl
lemma step_back (z : Eisenstein) (k : ZMod 6) :
    z + Eisenstein.rot k + Eisenstein.rot (k + 3) = z := by
  rw [Eisenstein.rot_add_three, add_neg_cancel_right]
lemma phi_fnext_rev (h : Dev T S φ) {d : D} (hS : d ∉ S) {z : Eisenstein} {k : ZMod 6}
    (hd : φ d = (z, k)) : φ (T.fnext (T.rev d)) = (z, k + 5) := by
  rw [phi_fnext h (phi_rev h hS hd), step_back, add_assoc,
    show (3 : ZMod 6) + 2 = 5 by decide]
lemma phi_fnext_sq_rev (h : Dev T S φ) {d : D} (hS : d ∉ S) {z : Eisenstein} {k : ZMod 6}
    (hd : φ d = (z, k)) :
    φ (T.fnext (T.fnext (T.rev d))) = (z + Eisenstein.rot (k + 5), k + 1) := by
  rw [phi_fnext h (phi_fnext_rev h hS hd), add_assoc,
    show (5 : ZMod 6) + 2 = 1 by decide]
lemma rev_notMem (h : Dev T S φ) {d : D} (hd : d ∉ S) : T.rev d ∉ S := fun h' =>
  hd (by simpa only [T.rev_rev] using h.symm _ h')
variable {key ω : V → ℕ} {K U W : ℕ}
lemma Keyed.at_dart (H : Keyed T S φ key ω K U W) {d : D} {z : Eisenstein} {k : ZMod 6}
    (hd : φ d = (z, k)) (hz : InBox 8 z) :
    (km K (posc z) k.val).testBit (key (T.tail d)) = true ∧
      ω (T.tail d) = wk U (wd W (posc z)) (key (T.tail d)) := by
  have h1 := H.mask d (by rw [hd]; exact hz)
  have h2 := H.val d (by rw [hd]; exact hz)
  rw [hd] at h1 h2
  exact ⟨h1, h2⟩
lemma Keyed.at_far (H : Keyed T S φ key ω K U W) {d : D} {z : Eisenstein} {k : ZMod 6}
    (hd : φ d = (z, k)) (hz : ¬ InBox 5 z) : ω (T.tail d) = 2048 :=
  H.far d (by rw [hd]; exact hz)
lemma Keyed.phi_vrot (H : Keyed T S φ key ω K U W) {d : D} (h8 : key (T.tail d) = 15)
    {z : Eisenstein} {k : ZMod 6} (hd : φ d = (z, k)) : φ (T.vrot d) = (z, k + 1) := by
  have hv : T.vrot d = T.rev (T.fnext (T.fnext d)) := by
    rw [T.vrot_apply, T.fnext_symm_eq]
  have hS : T.fnext (T.fnext d) ∉ S := fun h => by
    have := H.tree _ (H.dev.symm _ h)
    rw [← hv, T.tail_vrot] at this
    exact this h8
  rw [hv, phi_rev H.dev hS (phi_fnext_sq H.dev hd),
    show k + 4 = k + 1 + 3 by rw [add_assoc, show (1 : ZMod 6) + 3 = 4 by decide], step_back,
    add_assoc (k + 1), show (3 : ZMod 6) + 3 = 0 by decide, add_zero]
lemma Keyed.phi_vrot_three (H : Keyed T S φ key ω K U W) {d : D} (h8 : key (T.tail d) = 15)
    {z : Eisenstein} {k : ZMod 6} (hd : φ d = (z, k)) : φ (T.vrot^[3] d) = (z, k + 3) := by
  have a := H.phi_vrot h8 hd
  have b := H.phi_vrot (d := T.vrot d) (by rwa [T.tail_vrot]) a
  have c := H.phi_vrot (d := T.vrot (T.vrot d)) (by rwa [T.tail_vrot, T.tail_vrot]) b
  change φ (T.vrot (T.vrot (T.vrot d))) = _
  rw [c, add_assoc, add_assoc, show (1 : ZMod 6) + (1 + 1) = 3 by decide]
end Surface
section Sound
variable {V D : Type*} [DecidableEq V] [DecidableEq D] (P : PlaneTriangulation V D)
theorem box_sound {S : Finset D} {φ : D → LDart} {key ω : V → ℕ} {K U W B E : ℕ}
    (H : Keyed P.tri S φ key ω K U W) (h : boxTest K U W B E = true)
    (hB : ∀ u v, P.tri.Adj u v → B.testBit (16 * key u + key v) = false)
    (hE : ∀ d, d ∉ S → E.testBit (16 * key (P.tri.tail d) + key (P.tri.head d)) = false) :
    (∀ d, (toPlaneMap P).qDart (real ω) d ≤ 2) ∧
    (∀ d, d ∉ S → (toPlaneMap P).edgeTest (real ω) d ≤ 1) ∧
    (∀ d, real ω (P.tri.tail d) - real ω (P.tri.head d) ≤ 12 / 5) ∧
    (∀ d, key (P.tri.tail d) = 15 →
      2 * real ω (P.tri.tail d) - real ω (P.tri.head d) -
        real ω (P.tri.head (P.tri.vrot^[3] d)) ≤ 12 / 5) := by
  set T := P.tri with hT
  have adj : ∀ d, T.Adj (T.tail d) (T.head d) ∧
      T.Adj (T.tail d) (T.tail (T.fnext (T.fnext d))) ∧
      T.Adj (T.head d) (T.tail (T.fnext (T.fnext d))) := fun d =>
    ⟨⟨d, rfl, rfl⟩, T.adj_symm ⟨T.fnext (T.fnext d), rfl, T.head_fnext_sq d⟩,
      ⟨T.fnext d, T.tail_fnext_eq_head d, (T.tail_fnext_eq_head (T.fnext d)).symm⟩⟩
  have face : ∀ d, ω (T.tail d) ≤ 576 + ω (T.head d) ∧
      ω (T.tail d) + ω (T.head d) ≤ 480 + 2 * ω (T.tail (T.fnext (T.fnext d))) := by
    intro d
    obtain ⟨z, k, hd⟩ : ∃ z k, φ d = (z, k) := ⟨_, _, rfl⟩
    have h1 := phi_fnext H.dev hd
    have h2 := phi_fnext_sq H.dev hd
    rw [← T.tail_fnext_eq_head d]
    by_cases hz : InBox 6 z
    · have z8 : InBox 8 z := by unfold InBox at hz ⊢; omega
      have n1 : InBox 8 (z + Eisenstein.rot k) := by
        have := inBox_step hz k; unfold InBox at this ⊢; omega
      have n2 : InBox 8 (z + Eisenstein.rot (k + 1)) := by
        have := inBox_step hz (k + 1); unfold InBox at this ⊢; omega
      obtain ⟨m0, v0⟩ := H.at_dart hd z8
      obtain ⟨m1, v1⟩ := H.at_dart h1 n1
      obtain ⟨m2, v2⟩ := H.at_dart h2 n2
      obtain ⟨a1, a2, a3⟩ := adj d
      rw [← T.tail_fnext_eq_head d] at a1 a3
      rw [v0, v1, v2]
      exact (tst_spec (boxTest_spec h hz k) (posc_step z8 _) (posc_step z8 _) (posc_step z8 _)
        (posc_step z8 _) (H.le _) (H.le _) m0 m1 (hB _ _ a1)).1 _ (H.le _) m2 (hB _ _ a2)
        (hB _ _ a3)
    · rw [H.at_far hd (not_inBox_five hz), H.at_far h1 (not_inBox_step hz _),
        H.at_far h2 (not_inBox_step hz _)]
      omega
  have edge0 : ∀ d, d ∉ S → ∀ z k, φ d = (z, k) → InBox 6 z → k.val < 3 →
      ω (T.tail d) + ω (T.head d) ≤ 240 + (ω (T.tail (T.fnext (T.fnext d))) +
        ω (T.tail (T.fnext (T.fnext (T.rev d))))) := by
    intro d hS z k hd hz hk
    have h1 := phi_fnext H.dev hd
    have h2 := phi_fnext_sq H.dev hd
    have h3 := phi_rev H.dev hS hd
    have h4 := phi_fnext_rev H.dev hS hd
    have h5 := phi_fnext_sq_rev H.dev hS hd
    have z8 : InBox 8 z := by unfold InBox at hz ⊢; omega
    have n : ∀ j, InBox 8 (z + Eisenstein.rot j) := fun j => by
      have := inBox_step hz j; unfold InBox at this ⊢; omega
    obtain ⟨m0, v0⟩ := H.at_dart hd z8
    obtain ⟨m1, v1⟩ := H.at_dart h1 (n _)
    obtain ⟨m2, v2⟩ := H.at_dart h2 (n _)
    obtain ⟨m3, -⟩ := H.at_dart h3 (n _)
    obtain ⟨m4, -⟩ := H.at_dart h4 z8
    obtain ⟨m5, v5⟩ := H.at_dart h5 (n _)
    have e3 : T.tail (T.rev d) = T.tail (T.fnext d) := (T.tail_fnext_eq_head d).symm
    have e4 : T.tail (T.fnext (T.rev d)) = T.tail d := by
      rw [T.tail_fnext_eq_head, T.head_rev]
    rw [e3] at m3
    rw [e4] at m4
    obtain ⟨a1, a2, a3⟩ := adj d
    obtain ⟨-, b2, b3⟩ := adj (T.rev d)
    rw [T.head_rev] at b3
    rw [show T.tail (T.rev d) = T.head d from rfl] at b2
    have c := hE d hS
    rw [← T.tail_fnext_eq_head d] at a1 a3 b2 c ⊢
    rw [v0, v1, v2, v5]
    exact (tst_spec (boxTest_spec h hz k) (posc_step z8 _) (posc_step z8 _) (posc_step z8 _)
      (posc_step z8 _) (H.le _) (H.le _) m0 m1 (hB _ _ a1)).2.1 hk c _ _ (H.le _) (H.le _)
      m4 m3 m2 m5 (hB _ _ a2) (hB _ _ a3) (hB _ _ b3) (hB _ _ b2)
  have edge : ∀ d, d ∉ S → ω (T.tail d) + ω (T.head d) ≤
      240 + (ω (T.tail (T.fnext (T.fnext d))) +
        ω (T.tail (T.fnext (T.fnext (T.rev d))))) := by
    intro d hS
    obtain ⟨z, k, hd⟩ : ∃ z k, φ d = (z, k) := ⟨_, _, rfl⟩
    by_cases hz : InBox 6 z ∧ InBox 6 (z + Eisenstein.rot k)
    · by_cases hk : k.val < 3
      · exact edge0 d hS z k hd hz.1 hk
      · have hk' : (k + 3).val < 3 := add_three_lt k hk
        have := edge0 (T.rev d) (rev_notMem H.dev hS) _ _ (phi_rev H.dev hS hd) hz.2 hk'
        rw [T.head_rev, T.rev_rev, show T.tail (T.rev d) = T.head d from rfl] at this
        omega
    · have h1 := phi_fnext H.dev hd
      have h2 := phi_fnext_sq H.dev hd
      have h5 := phi_fnext_sq_rev H.dev hS hd
      have far : ¬ InBox 5 z ∧ ¬ InBox 5 (z + Eisenstein.rot k) ∧
          ¬ InBox 5 (z + Eisenstein.rot (k + 1)) ∧ ¬ InBox 5 (z + Eisenstein.rot (k + 5)) := by
        by_cases h6 : InBox 6 z
        · have h7 : ¬ InBox 6 (z + Eisenstein.rot k) := fun h7 => hz ⟨h6, h7⟩
          have e1 : z = z + Eisenstein.rot k + Eisenstein.rot (k + 3) := (step_back z k).symm
          have e2 : z + Eisenstein.rot (k + 1) =
              z + Eisenstein.rot k + Eisenstein.rot (k + 2) := by
            rw [add_assoc, Eisenstein.rot_add_two]
          have e3 : z + Eisenstein.rot (k + 5) =
              z + Eisenstein.rot k + Eisenstein.rot (k + 4) := by
            rw [add_assoc, show k + 4 = k + 5 + 5 by
                rw [add_assoc, show (5 : ZMod 6) + 5 = 4 by decide],
              show Eisenstein.rot k = Eisenstein.rot (k + 5 + 1) by
                rw [add_assoc, show (5 : ZMod 6) + 1 = 0 by decide, add_zero],
              show k + 5 + 5 = k + 5 + 1 + 4 by
                rw [add_assoc (k + 5), show (1 : ZMod 6) + 4 = 5 by decide],
              show Eisenstein.rot (k + 5 + 1) + Eisenstein.rot (k + 5 + 1 + 4) =
                Eisenstein.rot (k + 5) by
                  generalize k + 5 = j; revert j; decide]
          refine ⟨?_, not_inBox_five h7, e2 ▸ not_inBox_step h7 _, e3 ▸ not_inBox_step h7 _⟩
          conv => rw [e1]
          exact not_inBox_step h7 _
        · exact ⟨not_inBox_five h6, not_inBox_step h6 _, not_inBox_step h6 _,
            not_inBox_step h6 _⟩
      rw [← T.tail_fnext_eq_head d, H.at_far hd far.1, H.at_far h1 far.2.1,
        H.at_far h2 far.2.2.1, H.at_far h5 far.2.2.2]
      omega
  have deg6 : ∀ d, key (T.tail d) = 15 → T.vrot^[3] (T.vrot^[3] d) = d := fun d h8 => by
    have := iter_deg T d
    rwa [H.reg _ h8] at this
  have wall0 : ∀ d, key (T.tail d) = 15 → ∀ z k, φ d = (z, k) → InBox 6 z → k.val < 3 →
      2 * ω (T.tail d) ≤ 576 + (ω (T.head d) + ω (T.head (T.vrot^[3] d))) := by
    intro d h8 z k hd hz hk
    have h1 := phi_fnext H.dev hd
    have h4 := phi_fnext H.dev (H.phi_vrot_three h8 hd)
    have z8 : InBox 8 z := by unfold InBox at hz ⊢; omega
    have n : ∀ j, InBox 8 (z + Eisenstein.rot j) := fun j => by
      have := inBox_step hz j; unfold InBox at this ⊢; omega
    obtain ⟨m0, v0⟩ := H.at_dart hd z8
    obtain ⟨m1, v1⟩ := H.at_dart h1 (n _)
    obtain ⟨m4, v4⟩ := H.at_dart h4 (n _)
    rw [show k + 3 + 2 = k + 5 by rw [add_assoc, show (3 : ZMod 6) + 2 = 5 by decide]] at m4
    have a1 := (adj d).1
    rw [← T.tail_fnext_eq_head d] at a1 ⊢
    rw [← T.tail_fnext_eq_head (T.vrot^[3] d), v0, v1, v4, h8]
    rw [h8] at m0
    have c := hB _ _ a1
    rw [h8] at c
    rw [wk_eight]
    exact (tst_spec (boxTest_spec h hz k) (posc_step z8 _) (posc_step z8 _) (posc_step z8 _)
      (posc_step z8 _) le_rfl (H.le _) m0 m1 c).2.2 hk rfl _ (H.le _) m4
  have wall : ∀ d, key (T.tail d) = 15 →
      2 * ω (T.tail d) ≤ 576 + (ω (T.head d) + ω (T.head (T.vrot^[3] d))) := by
    intro d h8
    obtain ⟨z, k, hd⟩ : ∃ z k, φ d = (z, k) := ⟨_, _, rfl⟩
    by_cases hz : InBox 6 z
    · by_cases hk : k.val < 3
      · exact wall0 d h8 z k hd hz hk
      · have hk' : (k + 3).val < 3 := add_three_lt k hk
        have ht : T.tail (T.vrot^[3] d) = T.tail d := T.tail_vrot_iterate _ _
        have := wall0 (T.vrot^[3] d) (by rw [ht]; exact h8) _ _ (H.phi_vrot_three h8 hd) hz hk'
        rw [ht, deg6 d h8] at this
        omega
    · have h1 := phi_fnext H.dev hd
      have h4 := phi_fnext H.dev (H.phi_vrot_three h8 hd)
      rw [← T.tail_fnext_eq_head d, ← T.tail_fnext_eq_head (T.vrot^[3] d),
        H.at_far hd (not_inBox_five hz), H.at_far h1 (not_inBox_step hz _),
        H.at_far h4 (not_inBox_step hz _)]
      omega
  refine ⟨fun d => ?_, fun d hd => ?_, fun d => ?_, fun d h8 => ?_⟩
  · have A : (ω (T.tail d) : ℝ) + ω (T.head d) ≤
        480 + 2 * ω (T.tail (T.fnext (T.fnext d))) := by exact_mod_cast (face d).2
    change real ω (T.tail d) + real ω (T.head d) -
      2 * real ω (T.tail (T.fnext (T.fnext d))) ≤ 2
    unfold real; linarith
  · have A : (ω (T.tail d) : ℝ) + ω (T.head d) ≤
        240 + (ω (T.tail (T.fnext (T.fnext d))) +
          ω (T.tail (T.fnext (T.fnext (T.rev d))))) := by exact_mod_cast edge d hd
    change real ω (T.tail d) + real ω (T.head d) - real ω (T.tail (T.fnext (T.fnext d))) -
      real ω (T.tail (T.fnext (T.fnext (T.rev d)))) ≤ 1
    unfold real; linarith
  · have A : (ω (T.tail d) : ℝ) ≤ 576 + ω (T.head d) := by exact_mod_cast (face d).1
    unfold real; linarith
  · have A : 2 * (ω (T.tail d) : ℝ) ≤
        576 + (ω (T.head d) + ω (T.head (T.vrot^[3] d))) := by exact_mod_cast wall d h8
    unfold real; linarith
end Sound
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
variable {V D : Type*}
lemma getLastD_fst {a b : ℕ × ℕ} (h : a.1 = b.1) (w : Word) :
    (w.getLastD a).1 = (w.getLastD b).1 := by
  cases w with
  | nil => exact h
  | cons s w => simp only [List.getLastD_cons]
lemma mem_steps {x : ℕ} {l : LDart} {w : Word} {s : ℕ × LDart × ℕ × ℕ} :
    s ∈ steps x l w ↔ ∃ w₁ y m w₂, w = w₁ ++ (y, m) :: w₂ ∧
      s = ((w₁.getLastD (x, 0)).1, lend l w₁, y, m) := by
  induction w generalizing x l with
  | nil => simp [steps]
  | cons a w ih =>
    have e : ∀ w₁ : Word, ((a :: w₁).getLastD (x, 0)).1 = (w₁.getLastD (a.1, 0)).1 := fun w₁ => by
      rw [List.getLastD_cons]; exact getLastD_fst (a := a) (b := (a.1, 0)) rfl w₁
    rw [steps, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨w₁, y, m, w₂, h1, h2⟩)
      · exact ⟨[], a.1, a.2, w, rfl, rfl⟩
      · exact ⟨a :: w₁, y, m, w₂, by rw [h1]; rfl, by rw [h2, e]; rfl⟩
    · rintro ⟨w₁, y, m, w₂, h1, h2⟩
      cases w₁ with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        exact Or.inl h2
      | cons b w₁ =>
        obtain ⟨rfl, h3⟩ := List.cons.inj h1
        exact Or.inr ⟨w₁, y, m, w₂, h3, by rw [h2, e]; rfl⟩
lemma mem_wdarts_split {T : DartTriangulation V D} {d e : D} {w : Word} (h : e ∈ wdarts T d w) :
    ∃ w₁ y m w₂, w = w₁ ++ (y, m) :: w₂ ∧ e = wend T d w₁ := by
  induction w generalizing d with
  | nil => cases h
  | cons s w ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨[], s.1, s.2, w, rfl, rfl⟩
    · obtain ⟨w₁, y, m, w₂, h1, h2⟩ := ih h
      exact ⟨s :: w₁, y, m, w₂, by rw [h1]; rfl, h2⟩
lemma Contour.tail_wend {T : DartTriangulation V D} {nm : ℕ → V} {d : D} {w : Word}
    (C : Contour T nm d w) {x : ℕ} (hx : T.tail d = nm x) (w₁ w₂ : Word) (hw : w = w₁ ++ w₂) :
    T.tail (wend T d w₁) = nm (w₁.getLastD (x, 0)).1 := by
  induction w₁ using List.reverseRecOn generalizing w₂ with
  | nil => exact hx
  | append_singleton w₁ a _ =>
    obtain ⟨y, m⟩ := a
    rw [List.append_assoc] at hw
    have hm : 1 ≤ m := C.pos (y, m) (by rw [hw]; simp)
    have h := mem_wcor (T := T) d w₁ w₂ (x := y) hm le_rfl
    rw [List.singleton_append] at hw
    rw [← hw] at h
    rw [wend_append, List.getLastD_concat]
    exact C.lab _ h
lemma inBox_add_rot {n m : ℤ} {z : Eisenstein} (h : InBox n z) (hm : n + 1 ≤ m) (k : ZMod 6) :
    InBox m (z + Eisenstein.rot k) := by
  have hr : ∀ k : ZMod 6, -1 ≤ (Eisenstein.rot k).re ∧ (Eisenstein.rot k).re ≤ 1 ∧
      -1 ≤ (Eisenstein.rot k).im ∧ (Eisenstein.rot k).im ≤ 1 := by decide
  obtain ⟨r1, r2, r3, r4⟩ := hr k
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [show (z + Eisenstein.rot k).re = z.re + (Eisenstein.rot k).re from rfl,
      show (z + Eisenstein.rot k).im = z.im + (Eisenstein.rot k).im from rfl] <;> omega
lemma inBox_mono {n m : ℤ} {z : Eisenstein} (h : InBox n z) (hm : n ≤ m) : InBox m z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by omega, by omega, by omega, by omega⟩
variable [DecidableEq V] [DecidableEq D]
theorem tree_sound {P : PlaneTriangulation V D} {nm : ℕ → V} {d : D} {w : Word}
    (C : Contour P.tri nm d w) {φ : D → LDart} {key ω : V → ℕ} {K U W : ℕ}
    (H : Keyed P.tri (wdarts P.tri d w).toFinset φ key ω K U W)
    (hkey : ∀ s ∈ w, key (nm s.1) = s.1) (hlt : ∀ s ∈ w, s.1 < 15)
    (hon : ∀ v, key v ≠ 15 → ∃ s ∈ w, v = nm s.1)
    (hnear : nearO (lcor (φ d) w) = true)
    (h1 : treeTest K U W (steps (lastL w) (φ d) w) = true)
    (h2 : ringTest K U W (steps (lastL w) (φ d) w) = true) :
    (∀ e ∈ wdarts P.tri d w, (toPlaneMap P).edgeTest (real ω) e ≤ 1) ∧
      (∀ e, key (P.tri.tail e) ≠ 15 →
        2 * real ω (P.tri.tail e) - real ω (P.tri.head e) -
          real ω (P.tri.head (P.tri.vrot^[3] e)) ≤ 12 / 5) := by
  rcases eq_or_ne w [] with hw0 | hw0
  · refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [hw0] at he; cases he
    · obtain ⟨s, hs, -⟩ := hon _ he
      rw [hw0] at hs; cases hs
  set T := P.tri with hT
  set L := steps (lastL w) (φ d) w with hL
  have hd : T.tail d = nm (lastL w) := by
    have h := List.dropLast_append_getLast hw0
    have h' := C.tail_wend (x := (T.tail d, 0).2) (w₁ := w) (w₂ := [])
    have hm : 1 ≤ (w.getLast hw0).2 := C.pos _ (List.getLast_mem hw0)
    have hc := mem_wcor (T := T) d w.dropLast [] (x := (w.getLast hw0).1) hm le_rfl
    rw [show ((w.getLast hw0).1, (w.getLast hw0).2) = w.getLast hw0 from rfl, h] at hc
    have he : crn T (wend T d w.dropLast) (w.getLast hw0).2 = d := by
      conv_rhs => rw [← C.close]
      conv_rhs => arg 3; rw [← h]
      rw [wend_append]; rfl
    have := C.lab _ hc
    rw [he] at this
    rw [this, lastL, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hw0]; rfl
  have hwinn : ∀ x ∈ winn T d w, x ∉ (wdarts T d w).toFinset := fun x hx hx' =>
    List.disjoint_of_nodup_append C.nodup' hx (List.mem_toFinset.mp hx')
  have hcor := (trace_walk H.dev w d C.pos hwinn).2.2
  have near : ∀ c ∈ (wcor T d w).map Prod.snd, InBox 5 (φ c).1 := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hm : (p.1, φ p.2) ∈ lcor (φ d) w := by
      rw [← hcor]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have := of_decide_eq_true (List.all_eq_true.mp hnear _ hm)
    exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  have hlab : ∀ s ∈ w, ω (nm s.1) = wk U 0 s.1 := fun s hs => by
    have h8 := hlt s hs
    rw [H.lab _ (by rw [hkey s hs]; omega), hkey s hs]
  have hlabel : ∀ a, (∃ s ∈ w, s.1 = a) → ω (nm a) = wk U 0 a := by
    rintro _ ⟨s, hs, rfl⟩; exact hlab s hs
  have A : ∀ w₁ y m w₂, w = w₁ ++ (y, m) :: w₂ → ∀ e, e = wend T d w₁ →
      ∀ x, x = (w₁.getLastD (lastL w, 0)).1 →
      e ∈ wdarts T d w ∧ (x, φ e, y, m) ∈ L ∧ T.tail e = nm x ∧ T.head e = nm y ∧
        (∃ s ∈ w, s.1 = x) ∧ (∃ s ∈ w, s.1 = y) ∧ 1 ≤ m ∧
        ∀ k, 1 ≤ k → k ≤ m → φ (crn T e k) = lcrn (φ e) k := by
    intro w₁ y m w₂ hw e he x hx
    have hm : 1 ≤ m := C.pos (y, m) (by rw [hw]; simp)
    have hφ : lend (φ d) w₁ = φ e := by
      rw [he]
      refine ((trace_walk H.dev w₁ d (fun s hs => C.pos s (by rw [hw]; simp [hs]))
        fun c hc => hwinn c ?_).1).symm
      rw [hw, winn_append]; exact List.mem_append_left _ hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ⟨(y, m), by rw [hw]; simp, rfl⟩, hm, fun k hk hkm => ?_⟩
    · have h := wdarts_append (T := T) d w₁ ((y, m) :: w₂)
      rw [← hw] at h
      rw [he, h]
      exact List.mem_append_right _ List.mem_cons_self
    · rw [hL, mem_steps]
      exact ⟨w₁, y, m, w₂, hw, by rw [hφ, hx]⟩
    · rw [he, hx]; exact C.tail_wend hd w₁ _ hw
    · have h := mem_wcor (T := T) d w₁ w₂ (x := y) le_rfl hm
      rw [← hw, ← he] at h
      have := C.lab _ h
      rwa [crn_tail] at this
    · rcases w₁.eq_nil_or_concat with h | ⟨w₀, a, h⟩
      · refine ⟨w.getLast hw0, List.getLast_mem hw0, ?_⟩
        rw [hx, h, List.getLastD_nil, lastL, List.getLastD_eq_getLast?,
          List.getLast?_eq_some_getLast hw0]; rfl
      · refine ⟨a, by rw [hw, h]; simp, ?_⟩
        rw [hx, h, List.concat_eq_append, List.getLastD_concat]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      refine crn_trace H.dev e j fun i hi1 hi2 hi => ?_
      rw [he] at hi
      exact C.inner hw hi1 (by omega) (List.mem_toFinset.mp hi)
  have B : ∀ e ∈ wdarts T d w, ∀ a b, (∃ s ∈ w, s.1 = a) → (∃ s ∈ w, s.1 = b) →
      T.tail e = nm a → T.head e = nm b → ∃ w₁ m w₂, w = w₁ ++ (b, m) :: w₂ ∧
        e = wend T d w₁ ∧ a = (w₁.getLastD (lastL w, 0)).1 := by
    intro e he a b ha hb hta hhb
    obtain ⟨w₁, y, m, w₂, hw, he'⟩ := mem_wdarts_split he
    obtain ⟨-, -, ht, hh, hx, hy, -, -⟩ := A w₁ y m w₂ hw e he' _ rfl
    have inj : ∀ a b, (∃ s ∈ w, s.1 = a) → (∃ s ∈ w, s.1 = b) → nm a = nm b → a = b := by
      rintro _ _ ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ h
      rw [← hkey s hs, ← hkey t ht, h]
    have e1 := inj _ _ hx ha (ht.symm.trans hta)
    obtain rfl := inj _ _ hy hb (hh.symm.trans hhb)
    exact ⟨w₁, m, w₂, hw, he', e1.symm⟩
  have E : ∀ e ∈ wdarts T d w, ∃ a b, (∃ s ∈ w, s.1 = a) ∧ (∃ s ∈ w, s.1 = b) ∧
      T.tail e = nm a ∧ T.head e = nm b := fun e he => by
    obtain ⟨w₁, y, m, w₂, hw, he'⟩ := mem_wdarts_split he
    obtain ⟨-, -, ht, hh, hx, hy, -, -⟩ := A w₁ y m w₂ hw e he' _ rfl
    exact ⟨_, _, hx, hy, ht, hh⟩
  have far : ∀ f n w₁ y m w₂, w = w₁ ++ (y, m) :: w₂ → ∀ e, e = wend T d w₁ →
      ∀ x, x = (w₁.getLastD (lastL w, 0)).1 → 1 ≤ n → n ≤ m + f →
      φ (crn T e n) ∈ farL L (f + 1) (x, φ e, y, m) n := by
    intro f
    induction f with
    | zero =>
      intro n w₁ y m w₂ hw e he x hx hn hnm
      obtain ⟨-, -, -, -, -, -, -, hc⟩ := A w₁ y m w₂ hw e he x hx
      rw [farL, if_pos (show n ≤ m by omega), List.mem_singleton]
      exact hc n hn (by omega)
    | succ f ih =>
      intro n w₁ y m w₂ hw e he x hx hn hnm
      obtain ⟨-, -, -, hhead, -, hy, hm, hc⟩ := A w₁ y m w₂ hw e he x hx
      rw [farL]
      split_ifs with h
      · exact List.mem_singleton.mpr (hc n hn h)
      change ¬ n ≤ m at h
      set u := crn T e m with hu
      have hue : u = wend T d (w₁ ++ [(y, m)]) := by rw [wend_append, ← he]; rfl
      have humem : u ∈ wdarts T d w := by
        rcases w₂ with _ | ⟨⟨z, k⟩, w₂⟩
        · rw [← hw, C.close] at hue
          rw [hue]
          obtain ⟨s, t, h⟩ := List.exists_cons_of_ne_nil hw0
          have h' : wdarts T d w = d :: wdarts T (crn T d s.2) t := congrArg (wdarts T d) h
          rw [h']
          exact List.mem_cons_self
        · exact (A (w₁ ++ [(y, m)]) z k w₂ (by rw [hw, List.append_assoc]; rfl) _ hue _ rfl).1
      have hutail : T.tail u = nm y := (crn_tail _ _).trans hhead
      obtain ⟨a, z, ha, hz, hta, huhead⟩ := E u humem
      have hzu : T.tail (T.rev u) = nm z := huhead
      have hrh : T.head (T.rev u) = nm y := by rw [T.head_rev]; exact hutail
      obtain ⟨v₁, m₁, v₂, hv, hev, hxv⟩ := B u humem y z hy hz hutail huhead
      obtain ⟨t₁, m₂, t₂, ht, het, hxt⟩ := B _ (C.symm u humem) z y hz hy hzu hrh
      obtain ⟨-, hsu, -⟩ := A v₁ z m₁ v₂ hv u hev y hxv
      obtain ⟨-, hst, -, -, -, -, hm₂, -⟩ := A t₁ y m₂ t₂ ht _ het z hxt
      have hφu : φ u = lcrn (φ e) m := hc m hm le_rfl
      have hcrn : ∀ j, crn T (T.rev u) j = crn T e (m + j) := fun j => by
        change (T.vrot.symm ^[j]) (T.rev (T.rev u)) = (T.vrot.symm ^[m + j]) (T.rev e)
        rw [T.rev_rev, Nat.add_comm, Function.iterate_add_apply]; rfl
      have h3 := ih (n - m) t₁ y m₂ t₂ ht _ het z hxt (by omega) (by omega)
      rw [hcrn, show m + (n - m) = n by omega] at h3
      refine List.mem_flatMap.mpr ⟨(y, φ u, z, m₁), List.mem_filter.mpr ⟨hsu, ?_⟩, ?_⟩
      · simp [hφu]
      · exact List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hst, by simp⟩, h3⟩
  have nf : ∀ e, InBox 5 (φ e).1 → InBox 6 (φ (T.fnext e)).1 := fun e h => by
    rw [H.dev.fnext]; exact inBox_add_rot h (by omega) _
  have nff : ∀ e, InBox 5 (φ e).1 → InBox 8 (φ (T.fnext (T.fnext e))).1 := fun e h => by
    rw [H.dev.fnext]
    exact inBox_mono (inBox_add_rot (m := 7) (nf e h) (by omega) _) (by omega)
  have nd : ∀ e ∈ wdarts T d w, InBox 5 (φ e).1 := fun e he => near _ (C.dart_cor he)
  refine ⟨fun e he => ?_, fun e₀ he₀ => ?_⟩
  · obtain ⟨a, b, ha, hb, hta, hhb⟩ := E e he
    have hre := C.symm e he
    have hta' : T.tail (T.rev e) = nm b := hhb
    have hhb' : T.head (T.rev e) = nm a := by rw [T.head_rev]; exact hta
    obtain ⟨w₁, m, w₂, hw, hev, hxv⟩ := B e he a b ha hb hta hhb
    obtain ⟨t₁, m', t₂, ht, het, hxt⟩ := B _ hre b a hb ha hta' hhb'
    obtain ⟨-, hs, -⟩ := A w₁ b m w₂ hw e hev a hxv
    obtain ⟨-, hr, -⟩ := A t₁ a m' t₂ ht _ het b hxt
    have h := List.all_eq_true.mp (List.all_eq_true.mp h1 _ hs) (b, φ (T.rev e), a, m')
      (List.mem_filter.mpr ⟨hr, by simp⟩)
    simp only [ev_eq] at h
    have h := H.alK h (d := T.fnext (T.fnext e)) (by rw [H.dev.fnext, H.dev.fnext])
      (by rw [← H.dev.fnext, ← H.dev.fnext]; exact nff e (nd e he))
    have h := H.alK h (d := T.fnext (T.fnext (T.rev e))) (by rw [H.dev.fnext, H.dev.fnext])
      (by rw [← H.dev.fnext, ← H.dev.fnext]; exact nff _ (nd _ hre))
    have h := Nat.le_of_ble_eq_true h
    rw [← hlabel a ha, ← hlabel b hb, ← hta, ← hhb] at h
    have h' : (ω (T.tail e) : ℝ) + ω (T.head e) ≤
        240 + ω (T.tail (T.fnext (T.fnext e))) + ω (T.tail (T.fnext (T.fnext (T.rev e)))) := by
      exact_mod_cast h
    change real ω (T.tail e) + real ω (T.head e) - real ω (T.tail (T.fnext (T.fnext e))) -
      real ω (T.tail (T.fnext (T.fnext (T.rev e)))) ≤ 1
    unfold real; linarith
  ·
    set c := (T.vrot ^[3]) e₀ with hc
    have hct : T.tail c = T.tail e₀ := T.tail_vrot_iterate _ _
    obtain ⟨s, hs, hsv⟩ := hon _ he₀
    have hcm := C.cover c ⟨s, hs, hct.trans hsv⟩
    obtain ⟨p, hp, hpc⟩ := List.mem_map.mp hcm
    obtain ⟨w₁, m, w₂, k, hw, hk1, hkm, hpe⟩ := wcor_split hp
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    set e := wend T d w₁ with he
    set y := p.1 with hy
    obtain ⟨-, hstep, -, hhead, -, hyw, -, hcor'⟩ := A w₁ y m w₂ hw e he _ rfl
    have hce : c = crn T e (j + 1) := hpc.symm.trans hpe
    have he0 : e₀ = crn T e (j + 4) := by
      have h3 : (T.vrot ^[3]) (crn T e (j + 4)) = crn T e (j + 1) := by
        unfold crn
        rw [show j + 4 = 3 + (j + 1) by omega, Function.iterate_add_apply]
        exact (Function.LeftInverse.iterate T.vrot.apply_symm_apply 3) _
      exact (Function.Injective.iterate T.vrot.injective 3) (hc.symm.trans (hce.trans h3.symm))
    have htail : T.tail e₀ = nm y := by rw [he0, crn_tail]; exact hhead
    have hfar := far 3 (j + 4) w₁ y m w₂ hw e he _ rfl (by omega) (by omega)
    rw [← he0] at hfar
    have h := List.all_eq_true.mp h2 _ hstep
    simp only [ev_eq] at h
    have h := List.all_eq_true.mp h j (List.mem_range.mpr (show j < m by omega))
    have hφc : φ c = lcrn (φ e) (j + 1) := by rw [hce]; exact hcor' _ (by omega) hkm
    have hnc : InBox 5 (φ c).1 := near c hcm
    have hn0 : InBox 5 (φ e₀).1 := near e₀ (C.cover e₀ ⟨s, hs, hsv⟩)
    have h := H.alK h (d := T.fnext c) (by rw [H.dev.fnext, hφc])
      (by rw [← hφc, ← H.dev.fnext]; exact inBox_mono (nf c hnc) (by omega))
    have h := List.all_eq_true.mp h _ hfar
    have h := H.alK h (d := T.fnext e₀) (H.dev.fnext e₀)
      (by rw [← H.dev.fnext]; exact inBox_mono (nf e₀ hn0) (by omega))
    have h := Nat.le_of_ble_eq_true h
    rw [← hlabel y hyw, ← htail, T.tail_fnext_eq_head, T.tail_fnext_eq_head] at h
    have h' : 2 * (ω (T.tail e₀) : ℝ) ≤ 576 + ω (T.head c) + ω (T.head e₀) := by
      exact_mod_cast h
    unfold real; linarith
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
lemma bitsOf_testBit (L : List ℕ) (i : ℕ) : (bitsOf L).testBit i = true ↔ i ∈ L := by
  induction L with
  | nil => simp [bitsOf]
  | cons a L ih =>
    change (bitsOf L ||| 2 ^ a).testBit i = true ↔ i ∈ a :: L
    rw [Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, List.mem_cons,
      decide_eq_true_eq, or_comm, eq_comm]
lemma label_lt {w : Word} {l : LDart} (hp : ∀ s ∈ w, 1 ≤ s.2) (h : nearO (lcor l w) = true) :
    ∀ s ∈ w, s.1 < 15 := by
  induction w generalizing l with
  | nil => simp
  | cons t w ih =>
    unfold nearO at h
    change ((_ ++ lcor (lcrn l t.2) w).all _) = true at h
    rw [List.all_append, Bool.and_eq_true] at h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · have h1 := hp s List.mem_cons_self
      have := List.all_eq_true.mp h.1 (s.1, lcrn l 1)
        (List.mem_map.mpr ⟨0, List.mem_range.mpr h1, rfl⟩)
      exact (of_decide_eq_true this).2.2.2.2
    · exact ih (fun s hs => hp s (List.mem_cons_of_mem _ hs)) h.2 s hs
lemma near_of_mem {LC : List (ℕ × LDart)} (h : nearO LC = true) {c : ℕ × LDart} (hc : c ∈ LC) :
    InBox 5 c.2.1 ∧ c.1 < 15 := by
  have := of_decide_eq_true (List.all_eq_true.mp h c hc)
  exact ⟨⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩, this.2.2.2.2⟩
lemma inBox_weaken {m n : ℤ} (h : m ≤ n) {z : Eisenstein} (hz : InBox m z) : InBox n z := by
  unfold InBox at hz ⊢; omega
lemma inBox_stdFnext {p : LDart} (h : InBox 5 p.1) : InBox 8 (stdFnext p).1 := by
  have hr : ∀ k : ZMod 6, -1 ≤ (Eisenstein.rot k).re ∧ (Eisenstein.rot k).re ≤ 1 ∧
      -1 ≤ (Eisenstein.rot k).im ∧ (Eisenstein.rot k).im ≤ 1 := by decide
  have := hr p.2
  change InBox 8 (p.1 + Eisenstein.rot p.2)
  unfold InBox at h ⊢
  change -8 ≤ p.1.re + (Eisenstein.rot p.2).re ∧ p.1.re + (Eisenstein.rot p.2).re ≤ 8 ∧
    -8 ≤ p.1.im + (Eisenstein.rot p.2).im ∧ p.1.im + (Eisenstein.rot p.2).im ≤ 8
  omega
lemma enc_inj {p q : LDart} (hp : InBox 9 p.1) (hq : InBox 9 q.1) (h : enc p = enc q) : p = q := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  obtain ⟨⟨a', b'⟩, k'⟩ := q
  unfold InBox at hp hq
  simp only at hp hq
  change (a + 10).toNat + 20 * (b + 10).toNat + 400 * k.val =
    (a' + 10).toNat + 20 * (b' + 10).toNat + 400 * k'.val at h
  have hk : k.val < 6 := ZMod.val_lt k
  have hk' : k'.val < 6 := ZMod.val_lt k'
  have e1 : a = a' := by omega
  have e2 : b = b' := by omega
  have e3 : k = k' := ZMod.val_injective 6 (by omega)
  subst e1 e2 e3; rfl
lemma km_testBit_lt (K p k x : ℕ) (hx : x < 15) :
    (km K p k).testBit x = K.testBit (16 * (p + 400 * k) + x) := by
  change (((K >>> (16 * (p + 400 * k))) % 2 ^ 16) ^^^ 2 ^ 15).testBit x = _
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow,
    decide_eq_true (show x < 16 by omega), decide_eq_false (show ¬ 15 = x by omega)]
  simp
lemma km_testBit_eight (K p k : ℕ) :
    (km K p k).testBit 15 = !K.testBit (16 * (p + 400 * k) + 15) := by
  change (((K >>> (16 * (p + 400 * k))) % 2 ^ 16) ^^^ 2 ^ 15).testBit 15 = _
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow]
  simp
lemma wd_zero (p : ℕ) : wd 0 p = 2048 := by
  change ((0 >>> (12 * p)) % 4096 + 2048) % 4096 = 2048
  rw [Nat.zero_shiftRight]
variable {V D : Type*}
def keyOf [DecidableEq V] (nm : ℕ → V) (w : Word) (v : V) : ℕ :=
  ((w.find? fun s => decide (nm s.1 = v)).map Prod.fst).getD 15
section Key
variable [DecidableEq V] {nm : ℕ → V} {w : Word}
lemma keyOf_cases (nm : ℕ → V) (w : Word) (v : V) :
    (∃ s ∈ w, keyOf nm w v = s.1 ∧ nm s.1 = v) ∨ (keyOf nm w v = 15 ∧ ∀ s ∈ w, v ≠ nm s.1) := by
  unfold keyOf
  cases h : w.find? fun s => decide (nm s.1 = v) with
  | none =>
    refine Or.inr ⟨rfl, fun s hs e => ?_⟩
    exact List.find?_eq_none.mp h s hs (decide_eq_true e.symm)
  | some s =>
    have h1 := List.find?_some h
    exact Or.inl ⟨s, List.mem_of_find?_eq_some h, rfl, of_decide_eq_true h1⟩
lemma nm_keyOf {v : V} (h : keyOf nm w v ≠ 15) : nm (keyOf nm w v) = v := by
  rcases keyOf_cases nm w v with ⟨s, _, h1, h2⟩ | ⟨h1, _⟩
  · rw [h1]; exact h2
  · exact absurd h1 h
lemma keyOf_nm (hinj : ∀ s ∈ w, ∀ t ∈ w, nm s.1 = nm t.1 → s.1 = t.1) {x : ℕ}
    (hx : ∃ s ∈ w, s.1 = x) : keyOf nm w (nm x) = x := by
  obtain ⟨t, ht, rfl⟩ := hx
  rcases keyOf_cases nm w (nm t.1) with ⟨s, hs, h1, h2⟩ | ⟨_, h2⟩
  · rw [h1]; exact hinj s hs t ht h2
  · exact absurd rfl (h2 t ht)
lemma keyOf_eq_eight (hlt : ∀ s ∈ w, s.1 < 15) (v : V) :
    keyOf nm w v = 15 ↔ ∀ s ∈ w, v ≠ nm s.1 := by
  rcases keyOf_cases nm w v with ⟨s, hs, h1, h2⟩ | ⟨h1, h2⟩
  · have := hlt s hs
    exact ⟨fun h => by omega, fun h => absurd h2.symm (h s hs)⟩
  · exact ⟨fun _ => h2, fun _ => h1⟩
lemma keyOf_le (hlt : ∀ s ∈ w, s.1 < 15) (v : V) : keyOf nm w v ≤ 15 := by
  rcases keyOf_cases nm w v with ⟨s, hs, h1, _⟩ | ⟨h1, _⟩
  · have := hlt s hs; omega
  · omega
end Key
variable [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
omit [DecidableEq V] [DecidableEq D] in
lemma dev_point {S : Finset D} {φ : D → LDart} (h : Dev T S φ) {e d : D}
    (hoff : ∀ x, T.tail x = T.tail e → x ∉ S) (hd : T.tail e = T.tail d) :
    (φ d).1 = (φ e).1 := by
  have step : ∀ x, T.tail x = T.tail e → (φ (T.vrot x)).1 = (φ x).1 := by
    intro x hx
    have h1 : T.fnext.symm x ∉ S := fun hm => by
      refine hoff (T.vrot x) (by rw [T.tail_vrot, hx]) ?_
      rw [T.vrot_apply]; exact h.symm _ hm
    rw [T.vrot_apply, h.rev _ h1, T.fnext_symm_eq, h.fnext, h.fnext]
    obtain ⟨z, k⟩ := φ x
    change z + Eisenstein.rot k + Eisenstein.rot (k + 2) + Eisenstein.rot (k + 2 + 2) = z
    rw [show k + 2 + 2 = k + 4 by ring, add_assoc, add_assoc, ← add_assoc (Eisenstein.rot k),
      Eisenstein.rot_triangle_sum, add_zero]
  obtain ⟨n, -, hn⟩ := exists_iter T hd
  have : ∀ n, (φ ((T.vrot ^[n]) e)).1 = (φ e).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', step _ (T.tail_vrot_iterate _ _), ih]
  rw [← hn, this]
theorem keyed_of {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w) (hT : Counts T)
    {φ : D → LDart} (hφ : Dev T (wdarts T d w).toFinset φ)
    (hinj : ∀ s ∈ w, ∀ t ∈ w, nm s.1 = nm t.1 → s.1 = t.1)
    (hreg : ∀ v, (∀ s ∈ w, v ≠ nm s.1) → T.deg v = 6)
    (hnear : nearO (lcor (φ d) w) = true) (U W : ℕ)
    (hrim : (rimP.all fun p => Nat.beq (wd W p) 2048) = true) :
    ∃ ω : V → ℕ, Keyed T (wdarts T d w).toFinset φ (keyOf nm w) ω
      (keyT (lcor (φ d) w) (ldarts (φ d) w)) U W := by
  classical
  have hlt := label_lt C.pos hnear
  obtain ⟨htr, -, hcor, hfull⟩ := C.trace hT hφ
  have corner : ∀ e, keyOf nm w (T.tail e) ≠ 15 →
      (keyOf nm w (T.tail e), φ e) ∈ lcor (φ d) w := by
    intro e he
    have h1 : ∃ s ∈ w, T.tail e = nm s.1 := by
      by_contra h
      exact he ((keyOf_eq_eight hlt _).mpr fun s hs h' => h ⟨s, hs, h'⟩)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (C.cover e h1)
    rw [C.lab c hc, keyOf_nm hinj (wcor_label hc), ← hcor]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have offS : ∀ e, keyOf nm w (T.tail e) = 15 → e ∉ (wdarts T d w).toFinset := by
    intro e he hm
    obtain ⟨s, hs, h⟩ := C.dart_tail (List.mem_toFinset.mp hm)
    exact (keyOf_eq_eight hlt _).mp he s hs h
  let e₀ : V → D := fun v => Classical.choose (T.nonempty_fiber v)
  have he₀ : ∀ v, T.tail (e₀ v) = v := fun v => Classical.choose_spec (T.nonempty_fiber v)
  have point : ∀ e, keyOf nm w (T.tail e) = 15 → (φ (e₀ (T.tail e))).1 = (φ e).1 := by
    intro e he
    refine dev_point hφ (fun x hx => offS x ?_) (he₀ _).symm
    rw [hx]; exact he
  let ω : V → ℕ := fun v => if keyOf nm w v = 15 then
    (if InBox 8 (φ (e₀ v)).1 then wd W (posc (φ (e₀ v)).1) else 2048)
    else wk U 0 (keyOf nm w v)
  have ωoff : ∀ e, keyOf nm w (T.tail e) = 15 → ω (T.tail e) =
      if InBox 8 (φ e).1 then wd W (posc (φ e).1) else 2048 := by
    intro e he
    simp only [ω, if_pos he, point e he]
  have far5 : ∀ e, ¬ InBox 5 (φ e).1 → keyOf nm w (T.tail e) = 15 := by
    intro e he
    by_contra h
    exact he (near_of_mem hnear (corner e h)).1
  refine ⟨ω, ⟨hφ, keyOf_le hlt, fun e he h => offS e h he,
    fun v hv => hreg v ((keyOf_eq_eight hlt v).mp hv), ?_, ?_, fun v hv => if_neg hv, far5, ?_⟩⟩
  · intro e he
    have hn : enc (φ e) = posc (φ e).1 + 400 * (φ e).2.val := enc_eq _
    by_cases h8 : keyOf nm w (T.tail e) = 15
    · rw [h8, km_testBit_eight, ← hn, Bool.not_eq_true', Bool.eq_false_iff]
      intro hbit
      rw [keyT, bitsOf_testBit, List.mem_append, List.mem_map, List.mem_map] at hbit
      rcases hbit with ⟨c, hc, h⟩ | ⟨c, hc, h⟩
      · have := (near_of_mem hnear hc).2; omega
      · obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
        have hc3 : c.2 = φ e := enc_inj (inBox_weaken (by omega) (near_of_mem hnear hc1).1)
          (inBox_weaken (by omega) he) (by omega)
        have h1 := of_decide_eq_true hc2
        rw [hc3] at h1
        have h2 := htr.le (φ e)
        have h3 := htr.num (φ e)
        obtain ⟨b, hb, hbe⟩ := List.mem_map.mp (hfull e (by omega))
        obtain ⟨s, hs, hsb⟩ := wcor_label hb
        exact (keyOf_eq_eight hlt _).mp h8 s hs (by rw [← hbe, C.lab b hb, hsb])
    · have h1 := corner e h8
      have h2 := (near_of_mem hnear h1).2
      dsimp only at h2
      rw [km_testBit_lt _ _ _ _ h2, ← hn, keyT, bitsOf_testBit]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, h1, rfl⟩)
  · intro e he
    by_cases h8 : keyOf nm w (T.tail e) = 15
    · rw [ωoff e h8, if_pos he, h8, wk, show Nat.beq 15 15 = true by decide, cond_true]
    · have : Nat.beq (keyOf nm w (T.tail e)) 15 = false := by
        rw [Bool.eq_false_iff]; exact fun h => h8 (Nat.eq_of_beq_eq_true h)
      simp only [ω, if_neg h8, wk, this, cond_false]
  · intro e he
    rw [ωoff e (far5 e he)]
    split_ifs with h
    · refine Nat.eq_of_beq_eq_true (List.all_eq_true.mp hrim _ ?_)
      unfold InBox at h he
      unfold posc rimP
      rw [List.mem_filter, List.mem_flatMap]
      refine ⟨⟨((φ e).1.im + 8).toNat, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨((φ e).1.re + 8).toNat, List.mem_range.mpr (by omega), by omega⟩⟩, ?_⟩
      rw [Bool.not_eq_true', Bool.eq_false_iff]
      intro hb
      simp only [Bool.and_eq_true, Nat.ble_eq] at hb
      omega
    · rfl
omit [DecidableEq V] in
theorem chkN_sound {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w) (hT : Counts T)
    {φ : D → LDart} (hφ : Dev T (wdarts T d w).toFinset φ) (hd : φ d = (0, 0))
    (h : chkN w = true) : False := by
  obtain ⟨htr, -⟩ := C.trace hT hφ
  rw [hd] at htr
  obtain ⟨c, -, hc⟩ := List.any_eq_true.mp h
  have h1 := of_decide_eq_true hc
  have h2 := htr.le c.2
  have h3 := htr.num c.2
  omega
omit [DecidableEq V] in
lemma head_corner {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w) (hT : Counts T)
    {φ : D → LDart} (hφ : Dev T (wdarts T d w).toFinset φ) {c : ℕ × LDart}
    (hc : c ∈ lcor (φ d) w) :
    ∃ b : D, T.tail b = nm c.1 ∧ (∃ s ∈ w, s.1 = c.1) ∧ φ (T.fnext b) = stdFnext c.2 := by
  obtain ⟨-, -, hcor, -⟩ := C.trace hT hφ
  rw [← hcor] at hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  have hl := wcor_label hb
  exact ⟨b.2, C.lab b hb, hl, hφ.fnext _⟩
omit [DecidableEq D] in
theorem testBit_bad {nm : ℕ → V} {w : Word} {bad : List (ℕ × ℕ)}
    (hbad : ∀ p ∈ bad, ¬ T.Adj (nm p.1) (nm p.2)) (hs : T.IsSimple)
    (hblt : ∀ p ∈ bad, p.1 < 15 ∧ p.2 < 15) (hlt : ∀ s ∈ w, s.1 < 15) :
    ∀ u v, T.Adj u v → (bitsOf (badL bad)).testBit (16 * keyOf nm w u + keyOf nm w v) = false := by
  intro u v huv
  rw [Bool.eq_false_iff]
  intro h
  rw [bitsOf_testBit, badL, List.mem_append, List.mem_append, List.mem_map, List.mem_map,
    List.mem_map] at h
  have hu := keyOf_le (nm := nm) hlt u
  have hv := keyOf_le (nm := nm) hlt v
  have back : ∀ (z : V) (k : ℕ), keyOf nm w z = k → k < 15 → nm k = z := fun z k h1 h2 => by
    rw [← h1]; exact nm_keyOf (by omega)
  rcases h with (⟨p, hp, e⟩ | ⟨p, hp, e⟩) | ⟨x, hx, e⟩
  · have := hblt p hp
    refine hbad p hp ?_
    rw [back u p.1 (by omega) this.1, back v p.2 (by omega) this.2]
    exact huv
  · have := hblt p hp
    refine hbad p hp (T.adj_symm ?_)
    rw [back v p.1 (by omega) this.1, back u p.2 (by omega) this.2]
    exact huv
  · have := List.mem_range.mp hx
    obtain ⟨b, h1, h2⟩ := huv
    refine hs.1 b ?_
    rw [h1, h2, ← back u x (by omega) this, ← back v x (by omega) this]
theorem chkB_sound {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w) (hT : Counts T)
    {φ : D → LDart} (hφ : Dev T (wdarts T d w).toFinset φ)
    (hinj : ∀ s ∈ w, ∀ t ∈ w, nm s.1 = nm t.1 → s.1 = t.1)
    (hreg : ∀ v, (∀ s ∈ w, v ≠ nm s.1) → T.deg v = 6) (hd : φ d = (0, 0))
    {bad : List (ℕ × ℕ)} (hbad : ∀ p ∈ bad, ¬ T.Adj (nm p.1) (nm p.2)) (hs : T.IsSimple)
    (hblt : ∀ p ∈ bad, p.1 < 15 ∧ p.2 < 15) (h : chkB bad w = true) : False := by
  simp only [chkB, ev_eq, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hnear, c, hc, hal⟩ := h
  rw [← hd] at hnear hc hal
  have hlt := label_lt C.pos hnear
  obtain ⟨ω, H⟩ := keyed_of C hT hφ hinj hreg hnear 0 0
    (List.all_eq_true.mpr fun p _ => by rw [wd_zero]; rfl)
  obtain ⟨b, hb, hx, hf⟩ := head_corner C hT hφ hc
  have h1 := H.alK hal hf (inBox_stdFnext (near_of_mem hnear hc).1)
  have h2 := testBit_bad hbad hs hblt hlt _ _ ⟨b, rfl, rfl⟩
  rw [hb, keyOf_nm hinj hx, ← T.tail_fnext_eq_head] at h2
  exact Bool.false_ne_true (h2.symm.trans h1)
omit [DecidableEq V] [DecidableEq D] in
lemma treeL_dart {nm : ℕ → V} (w : Word) (d : D) (x : ℕ) (hx : T.tail d = nm x) (hx8 : x < 15)
    (hp : ∀ s ∈ w, 1 ≤ s.2) (hlt : ∀ s ∈ w, s.1 < 15)
    (hlab : ∀ c ∈ wcor T d w, T.tail c.2 = nm c.1) :
    ∀ n ∈ treeL x w, ∃ t ∈ wdarts T d w, ∃ a b, n = 16 * a + b ∧ a < 15 ∧ b < 15 ∧
      T.tail t = nm a ∧ T.head t = nm b := by
  induction w generalizing d x with
  | nil => intro n hn; cases hn
  | cons s w ih =>
    have hhead : T.head d = nm s.1 := by
      have := hlab (s.1, crn T d 1) (List.mem_append_left _ (List.mem_map.mpr
        ⟨0, List.mem_range.mpr (hp s List.mem_cons_self), rfl⟩))
      rwa [crn_tail] at this
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨d, List.mem_cons_self, x, s.1, rfl, hx8, hlt s List.mem_cons_self, hx, hhead⟩
    · obtain ⟨t, ht, h⟩ := ih (crn T d s.2) s.1 (by rw [crn_tail, hhead])
        (hlt s List.mem_cons_self) (fun t ht => hp t (List.mem_cons_of_mem _ ht))
        (fun t ht => hlt t (List.mem_cons_of_mem _ ht))
        (fun c hc => hlab c (List.mem_append_right _ hc)) n hn
      exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
omit [DecidableEq V] [DecidableEq D] in
lemma tail_start {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w) (hw : w ≠ []) :
    T.tail d = nm (lastL w) := by
  obtain ⟨w₀, s, rfl⟩ : ∃ w₀ s, w = w₀ ++ [s] :=
    ⟨_, _, (List.dropLast_append_getLast hw).symm⟩
  have h1 : lastL (w₀ ++ [s]) = s.1 := by simp [lastL]
  have h2 : wend T d (w₀ ++ [s]) = crn T (wend T d w₀) s.2 := by rw [wend_append]; rfl
  have h3 := C.lab (s.1, crn T (wend T d w₀) 1)
    (mem_wcor d w₀ [] le_rfl (C.pos s (by simp)))
  rw [crn_tail] at h3
  rw [h1, ← h3]
  conv_lhs => rw [← C.close, h2, crn_tail]
theorem testBit_tree {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w) {l : LDart}
    (hnear : nearO (lcor l w) = true) {bad : List (ℕ × ℕ)}
    (hbad : ∀ p ∈ bad, ¬ T.Adj (nm p.1) (nm p.2)) (hs : T.IsSimple)
    (hblt : ∀ p ∈ bad, p.1 < 15 ∧ p.2 < 15) :
    ∀ e ∉ (wdarts T d w).toFinset, (bitsOf (badL bad ++ treeL (lastL w) w)).testBit
      (16 * keyOf nm w (T.tail e) + keyOf nm w (T.head e)) = false := by
  intro e he
  have hlt := label_lt C.pos hnear
  rw [Bool.eq_false_iff]
  intro h
  rw [bitsOf_testBit, List.mem_append] at h
  rcases h with h | h
  · have := testBit_bad hbad hs hblt hlt _ _ ⟨e, rfl, rfl⟩
    exact Bool.false_ne_true (this.symm.trans ((bitsOf_testBit _ _).mpr h))
  have hw : w ≠ [] := fun hw => by rw [hw] at h; cases h
  have hlast : lastL w < 15 := by
    have : lastL w = (w.getLast hw).1 := by
      unfold lastL
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hw]; rfl
    rw [this]; exact hlt _ (List.getLast_mem hw)
  obtain ⟨t, ht, a, b, hn, ha, hb, h1, h2⟩ :=
    treeL_dart w d (lastL w) (tail_start C hw) hlast C.pos hlt C.lab _ h
  have hv := keyOf_le (nm := nm) hlt (T.head e)
  have back : ∀ (z : V) (k : ℕ), keyOf nm w z = k → k < 15 → z = nm k := fun z k h3 h4 => by
    rw [← h3]; exact (nm_keyOf (by omega)).symm
  have e1 : T.tail e = T.tail t := by rw [h1]; exact back _ _ (by omega) ha
  have e2 : T.head e = T.head t := by rw [h2]; exact back _ _ (by omega) hb
  have := hs.2 e t e1 e2
  exact he (List.mem_toFinset.mpr (this ▸ ht))
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
variable {V D : Type*} {T : DartTriangulation V D}
def Grows (T : DartTriangulation V D) (nm : ℕ → V) : List ℕ → List (ℕ × ℕ × ℕ) → Prop
  | _, [] => True
  | L, a :: t => a.1 ∈ L ∧ a.2.1 ∉ L ∧ T.Adj (nm a.1) (nm a.2.1) ∧ T.deg (nm a.2.1) = a.2.2 ∧
      Grows T nm (a.2.1 :: L) t
def labs : List ℕ → List (ℕ × ℕ × ℕ) → List ℕ
  | L, [] => L
  | L, a :: t => labs (a.2.1 :: L) t
lemma mem_labs {L : List ℕ} {t : List (ℕ × ℕ × ℕ)} {x : ℕ} (h : x ∈ L) : x ∈ labs L t := by
  induction t generalizing L with
  | nil => exact h
  | cons a t ih => exact ih (List.mem_cons_of_mem _ h)
lemma Contour.sharp_suffix {nm : ℕ → V} {bad : ℕ → ℕ → Bool}
    (hbad : ∀ x y, bad x y = true → ¬ T.Adj (nm x) (nm y)) (w : Word) (d : D)
    (lab : ∀ c ∈ wcor T d w, T.tail c.2 = nm c.1) (pos : ∀ s ∈ w, 1 ≤ s.2) :
    sharp bad w = true := by
  induction w generalizing d with
  | nil => rfl
  | cons p w ih =>
    have ih' := ih (crn T d p.2) (fun c hc => lab c (List.mem_append_right _ hc))
      fun s hs => pos s (List.mem_cons_of_mem _ hs)
    match w, ih', lab, pos with
    | [], _, _, _ => rfl
    | [s], ih', _, _ => exact ih'
    | s :: q :: w, ih', lab, pos =>
      change (!(s.2 == 1 && bad p.1 q.1) && sharp bad (s :: q :: w)) = true
      rw [ih', Bool.and_true, Bool.not_eq_true', Bool.eq_false_iff]
      intro h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      have h1 : s.2 = 1 := eq_of_beq h1
      refine hbad _ _ h2 ?_
      have hp := pos p (by simp)
      have hq := pos q (by simp)
      set e := crn T d p.2 with he
      set f := crn T e 1 with hf
      have a1 : T.tail e = nm p.1 := by
        refine lab (p.1, e) (List.mem_append_left _ (List.mem_map.mpr ⟨p.2 - 1, ?_, ?_⟩))
        · rw [List.mem_range]; omega
        · rw [show p.2 - 1 + 1 = p.2 by omega]
      have a2 : T.head f = nm q.1 := by
        have := lab (q.1, crn T f 1) (List.mem_append_right _ (List.mem_append_right _ ?_))
        · rwa [crn_tail] at this
        · rw [h1]
          exact List.mem_append_left _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hq, rfl⟩)
      refine ⟨T.rev (T.fnext f), ?_, ?_⟩
      · change T.head (T.fnext f) = _
        have : T.vrot f = T.rev e := T.vrot.apply_symm_apply _
        rw [← head_vrot, this, T.head_rev, a1]
      · rw [T.head_rev, T.tail_fnext_eq_head, a2]
theorem exists_word {nm : ℕ → V} {bad : ℕ → ℕ → Bool}
    (hbad : ∀ x y, bad x y = true → ¬ T.Adj (nm x) (nm y)) (adds : List (ℕ × ℕ × ℕ))
    {L : List ℕ} {A : List Word} {d : D} {w : Word} (C : Contour T nm d w) (hw : w ∈ A)
    (hL : ∀ x, x ∈ L ↔ ∃ s ∈ w, s.1 = x) (hG : Grows T nm L adds)
    (hinj : ∀ x ∈ labs L adds, ∀ y ∈ labs L adds, nm x = nm y → x = y) :
    ∃ w', Contour T nm d w' ∧ w' ∈ growAll bad adds A ∧
      ∀ x, x ∈ labs L adds ↔ ∃ s ∈ w', s.1 = x := by
  induction adds generalizing L A w with
  | nil => exact ⟨w, C, hw, hL⟩
  | cons a t ih =>
    obtain ⟨v, u, g⟩ := a
    obtain ⟨hv, hu, ⟨c, c1, c2⟩, hg, hG'⟩ := hG
    have mem : ∀ {x}, x ∈ u :: L → x ∈ labs L ((v, u, g) :: t) := fun h => mem_labs (t := t) h
    have hnew : ∀ s ∈ w, nm u ≠ nm s.1 := fun s hs h => hu <| by
      have hs' := (hL s.1).mpr ⟨s, hs, rfl⟩
      rw [hinj u (mem List.mem_cons_self) s.1 (mem (List.mem_cons_of_mem _ hs')) h]
      exact hs'
    obtain ⟨w₁, m, w₂, k, h1, h2, h3, h4⟩ := C.exists_split c1 c2
      (fun s hs h => hinj _ (mem (List.mem_cons_of_mem _ ((hL s.1).mpr ⟨s, hs, rfl⟩))) _
        (mem (List.mem_cons_of_mem _ hv)) h) ((hL v).mp hv) hnew
    have C' := C.grow h1 h2 h3 (by rw [← h4]; exact c2) hnew
    rw [hg] at C'
    refine ih C' (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨w, hw, ?_⟩,
      Contour.sharp_suffix hbad _ d C'.lab C'.pos⟩) (fun x => ?_) hG' hinj
    · rw [h1]; exact mem_growW v u g h2 h3 w₁ w₂
    · rw [List.mem_cons, hL x, h1]
      simp only [List.mem_append, List.mem_cons]
      constructor
      · rintro (rfl | ⟨s, h | rfl | h, rfl⟩)
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨s, Or.inl h, rfl⟩
        · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨s, Or.inr (Or.inr (Or.inr (Or.inr h))), rfl⟩
      · rintro ⟨s, h | rfl | rfl | rfl | h, rfl⟩
        · exact Or.inr ⟨s, Or.inl h, rfl⟩
        · exact Or.inr ⟨(v, m), Or.inr (Or.inl rfl), rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨(v, m), Or.inr (Or.inl rfl), rfl⟩
        · exact Or.inr ⟨s, Or.inr (Or.inr h), rfl⟩
lemma Contour.reach {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w) {S : Finset D}
    (hS : ∀ e ∈ wdarts T d w, e ∈ S) {s : ℕ × ℕ} (hs : s ∈ w) :
    Relation.ReflTransGen (SStep T S) (T.tail d) (nm s.1) := by
  have key : ∀ (w : Word) (d : D), (∀ e ∈ wdarts T d w, e ∈ S) →
      (∀ c ∈ wcor T d w, T.tail c.2 = nm c.1) → (∀ s ∈ w, 1 ≤ s.2) → ∀ s ∈ w,
      Relation.ReflTransGen (SStep T S) (T.tail d) (nm s.1) := by
    intro w
    induction w with
    | nil => intro _ _ _ _ s h; cases h
    | cons p w ih =>
      intro d hS lab pos s hs
      have hp := pos p List.mem_cons_self
      have h1 : T.head d = nm p.1 := by
        have := lab (p.1, crn T d 1) (List.mem_append_left _
          (List.mem_map.mpr ⟨0, List.mem_range.mpr hp, rfl⟩))
        rwa [crn_tail] at this
      have h2 : Relation.ReflTransGen (SStep T S) (T.tail d) (T.head d) :=
        Relation.ReflTransGen.single ⟨d, hS d List.mem_cons_self, rfl, rfl⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [← h1]; exact h2
      · have := ih (crn T d p.2) (fun e he => hS e (List.mem_cons_of_mem _ he))
          (fun c hc => lab c (List.mem_append_right _ hc))
          (fun s hs => pos s (List.mem_cons_of_mem _ hs)) s hs
        rw [crn_tail] at this
        exact h2.trans this
  exact key w d hS C.lab C.pos s hs
lemma ux_eq (j : ZMod 6) : ux j.val = (Eisenstein.rot j).re := by revert j; decide
lemma uy_eq (j : ZMod 6) : uy j.val = (Eisenstein.rot j).im := by revert j; decide
lemma fitsAux_of (w : Word) (l : LDart) (a : ℤ) (h1 : lend l w = (0, 0))
    (h2 : a + larea l w = -2) : fitsAux l.2.val l.1.re l.1.im a w = true := by
  induction w generalizing l a with
  | nil =>
    change l = (0, 0) at h1
    change a + 0 = -2 at h2
    subst h1
    rw [add_zero] at h2; subst h2; rfl
  | cons s w ih =>
    obtain ⟨⟨x, y⟩, j⟩ := l
    have e1 : ((j.val + 3 + 5 * s.2) % 6 : ℕ) = (j + 3 - (s.2 : ZMod 6)).val := by
      have h5 : ((j.val + 3 + 5 * s.2 : ℕ) : ZMod 6) = j + 3 - (s.2 : ZMod 6) := by
        push_cast
        rw [ZMod.natCast_zmod_val, show (5 : ZMod 6) = -1 from rfl]; ring
      rw [← h5, ZMod.val_natCast]
    have e2 : x + ux j.val = ((⟨x, y⟩ : Eisenstein) + Eisenstein.rot j).re := by
      rw [ux_eq]; rfl
    have e3 : y + uy j.val = ((⟨x, y⟩ : Eisenstein) + Eisenstein.rot j).im := by
      rw [uy_eq]; rfl
    have e4 : x * uy j.val - y * ux j.val = Eisenstein.det ⟨x, y⟩ (Eisenstein.rot j) := by
      rw [ux_eq, uy_eq]; rfl
    change fitsAux ((j.val + 3 + 5 * s.2) % 6) (x + ux j.val) (y + uy j.val)
      (a + (x * uy j.val - y * ux j.val)) w = true
    rw [e1, e2, e3, e4]
    refine ih (lcrn (⟨x, y⟩, j) s.2) _ h1 ?_
    rw [add_assoc]; exact h2
lemma Trace.fits {w : Word} {N : LDart → ℕ} (h : Trace (0, 0) w N) : fits w = true :=
  fitsAux_of w (0, 0) 0 h.close (by rw [zero_add]; exact h.area)
def root (x a gx ga : ℕ) : Word := [(a, ga), (x, gx)]
variable [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
theorem exists_contour (S : Surf P) {nm : ℕ → V} {bad : ℕ → ℕ → Bool}
    (hbad : ∀ x y, bad x y = true → ¬ P.tri.Adj (nm x) (nm y)) (adds : List (ℕ × ℕ × ℕ))
    {x a gx ga : ℕ} (hxa : P.tri.Adj (nm x) (nm a)) (hx : P.tri.deg (nm x) = gx)
    (ha : P.tri.deg (nm a) = ga) (hG : Grows P.tri nm [a, x] adds)
    (hinj : ∀ y ∈ labs [a, x] adds, ∀ z ∈ labs [a, x] adds, nm y = nm z → y = z)
    (hreg : ∀ v, (∀ y ∈ labs [a, x] adds, v ≠ nm y) → P.tri.deg v = 6) :
    ∃ d w, Contour P.tri nm d w ∧ w ∈ growAll bad adds [root x a gx ga] ∧
      (∀ y, y ∈ labs [a, x] adds ↔ ∃ s ∈ w, s.1 = y) ∧
      ∀ l, ∃ φ, Dev P.tri (wdarts P.tri d w).toFinset φ ∧ φ d = l := by
  obtain ⟨d, h1, h2⟩ := hxa
  have C0 := Contour.base P.simple h1 h2
  rw [hx, ha] at C0
  obtain ⟨w, C, h3, h4⟩ := exists_word hbad adds C0 (A := [root x a gx ga])
    (List.mem_singleton.mpr rfl) (L := [a, x]) (fun y => by simp [eq_comm]) hG hinj
  refine ⟨d, w, C, h3, h4, fun l => ?_⟩
  let U : Finset V := (w.map fun s => nm s.1).toFinset
  have hU : ∀ v, v ∈ U ↔ ∃ s ∈ w, nm s.1 = v := fun v => by simp [U]
  have hreg' : ∀ v, v ∉ U → P.tri.deg v = 6 := fun v hv => hreg v fun y hy h => hv <| by
    obtain ⟨s, hs, rfl⟩ := (h4 y).mp hy
    exact (hU v).mpr ⟨s, hs, h.symm⟩
  have hsum : ∑ v ∈ U, ((P.tri.deg v : ℤ) - 6) = 0 := by
    have := sum_core (P := P) U (fun _ => 1) hreg'
    simp only [one_mul] at this
    rw [← this]
    exact P.ext.sum_defect_zero
  obtain ⟨φ, hφ⟩ := exists_dev S.closes S.exact S.conn (S := (wdarts P.tri d w).toFinset)
    (fun e he => List.mem_toFinset.mpr (C.symm e (List.mem_toFinset.mp he))) (u := P.tri.tail d)
    (U := U) (fun v hv => by
      obtain ⟨s, hs, rfl⟩ := (hU v).mp hv
      exact C.reach (fun e he => List.mem_toFinset.mpr he) hs)
    (fun e he => by
      obtain ⟨⟨y, c⟩, hc, rfl⟩ := List.mem_map.mp (C.dart_cor (List.mem_toFinset.mp he))
      obtain ⟨s, hs, h⟩ := wcor_label hc
      exact (hU _).mpr ⟨s, hs, by rw [h]; exact (C.lab _ hc).symm⟩) hreg' hsum
  exact hφ.move d l
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
lemma valTest_spec {U : ℕ} {ds : List (ℕ × ℕ)} (h : valTest U ds = true) :
    (10 / 3 : ℝ) ≤ (ds.map fun x => ((wk U 0 x.1 : ℝ) - 2048) / 240 * ((x.2 : ℝ) - 6)).sum := by
  have h1 := Nat.le_of_ble_eq_true h
  have key : ∀ ds : List (ℕ × ℕ),
      240 * (ds.map fun x => ((wk U 0 x.1 : ℝ) - 2048) / 240 * ((x.2 : ℝ) - 6)).sum =
        (((ds.map fun x => x.2 * wk U 0 x.1 + 6 * 2048).sum : ℕ) : ℝ) -
          (((ds.map fun x => x.2 * 2048 + 6 * wk U 0 x.1).sum : ℕ) : ℝ) := by
    intro ds
    induction ds with
    | nil => simp
    | cons x ds ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
      push_cast; ring
  have h2 : ((800 + (ds.map fun x => x.2 * 2048 + 6 * wk U 0 x.1).sum : ℕ) : ℝ) ≤
      (((ds.map fun x => x.2 * wk U 0 x.1 + 6 * 2048).sum : ℕ) : ℝ) := by exact_mod_cast h1
  have h3 := key ds
  push_cast at h2 h3
  linarith
theorem chk_sound (S : Surf P) (hT : Counts P.tri) {nm : ℕ → V} {d : D} {w : Word}
    (C : Contour P.tri nm d w) (hφ : ∀ l, ∃ φ, Dev P.tri (wdarts P.tri d w).toFinset φ ∧ φ d = l)
    (hinj : ∀ s ∈ w, ∀ t ∈ w, nm s.1 = nm t.1 → s.1 = t.1) (hlt : ∀ s ∈ w, s.1 < 15)
    (hreg : ∀ v, (∀ s ∈ w, v ≠ nm s.1) → P.tri.deg v = 6)
    {bad ds : List (ℕ × ℕ)} (hbad : ∀ p ∈ bad, ¬ P.tri.Adj (nm p.1) (nm p.2))
    (hblt : ∀ p ∈ bad, p.1 < 15 ∧ p.2 < 15) (hnd : (ds.map Prod.fst).Nodup)
    (hds : ∀ x, x ∈ ds.map Prod.fst ↔ ∃ s ∈ w, s.1 = x)
    (hdeg : ∀ p ∈ ds, P.tri.deg (nm p.1) = p.2) {c : Cert} (h : chk bad ds w c = true) :
    False := by
  cases c with
  | num =>
    obtain ⟨φ, h1, h2⟩ := hφ (0, 0)
    exact chkN_sound C hT h1 h2 h
  | adj =>
    obtain ⟨φ, h1, h2⟩ := hφ (0, 0)
    exact chkB_sound C hT h1 hinj hreg h2 hbad P.simple hblt h
  | wt l U₀ W₀ =>
    obtain ⟨φ, h1, rfl⟩ := hφ l
    simp only [chk, chkW, ev_eq, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨near, val⟩, rim⟩, tree⟩, ring⟩, box⟩ := h
    set U := tabU U₀
    set W := tabW W₀
    obtain ⟨ω, H⟩ := keyed_of C hT h1 hinj hreg near U W rim
    have hkey : ∀ s ∈ w, keyOf nm w (nm s.1) = s.1 := fun s hs => keyOf_nm hinj ⟨s, hs, rfl⟩
    obtain ⟨b1, b2, b3, b4⟩ := box_sound (P := P) H box (testBit_bad hbad P.simple hblt hlt)
      (testBit_tree C near hbad P.simple hblt)
    obtain ⟨t1, t2⟩ := tree_sound (P := P) C H hkey hlt (fun v hv => by
      by_contra hn
      push Not at hn
      exact hv ((keyOf_eq_eight hlt v).mpr hn)) near tree ring
    have lt := S.wall.lt (real ω) ∅ (by simp) b1
      (fun e _ => by
        by_cases he : e ∈ (wdarts P.tri d w).toFinset
        · exact t1 e (List.mem_toFinset.mp he)
        · exact b2 e he) b3
      (fun e => by
        by_cases he : keyOf nm w (P.tri.tail e) = 15
        · exact b4 e he
        · exact t2 e he)
    have hnd' : (ds.map fun x => nm x.1).Nodup := by
      rw [show (ds.map fun x => nm x.1) = (ds.map Prod.fst).map nm by simp]
      refine hnd.map_on fun x hx y hy hxy => ?_
      obtain ⟨s, hs, rfl⟩ := (hds x).mp hx
      obtain ⟨t, ht, rfl⟩ := (hds y).mp hy
      exact hinj s hs t ht hxy
    let A : Finset V := (ds.map fun x => nm x.1).toFinset
    have hA : ∀ v, v ∉ A → P.tri.deg v = 6 := fun v hv => hreg v fun s hs hvs => hv <| by
      obtain ⟨p, hp, e⟩ := List.mem_map.mp ((hds s.1).mpr ⟨s, hs, rfl⟩)
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, by rw [hvs, e]⟩)
    have hsum : ∑ v ∈ (toPlaneMap P).coreV, real ω v * ((toPlaneMap P).defect v : ℝ) =
        ∑ v ∈ A, real ω v * ((P.tri.deg v : ℝ) - 6) := by
      have e : ∀ v, ((toPlaneMap P).defect v : ℝ) = (P.tri.deg v : ℝ) - 6 := fun v => by
        change (((P.tri.deg v : ℤ) - 6 : ℤ) : ℝ) = _; push_cast; ring
      simp only [e]
      refine (Finset.sum_subset (Finset.subset_union_left (s₂ := A)) (fun v _ hv => ?_)).trans
        (Finset.sum_subset (Finset.subset_union_right (s₁ := (toPlaneMap P).coreV))
          (fun v _ hv => ?_)).symm
      · have h0 : (P.tri.deg v : ℤ) - 6 = 0 := P.ext.regular_outside_core v hv
        have : (P.tri.deg v : ℝ) - 6 = 0 := by exact_mod_cast h0
        rw [this, mul_zero]
      · rw [hA v hv]; norm_num
    have hval := valTest_spec val
    have e2 : ∑ v ∈ A, real ω v * ((P.tri.deg v : ℝ) - 6) =
        (ds.map fun x => ((wk U 0 x.1 : ℝ) - 2048) / 240 * ((x.2 : ℝ) - 6)).sum := by
      rw [List.sum_toFinset _ hnd', List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
      obtain ⟨s, hs, e⟩ := (hds p.1).mp (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hk : keyOf nm w (nm p.1) = p.1 := by rw [← e]; exact hkey s hs
      have h8 : p.1 ≠ 15 := by rw [← e]; exact (hlt s hs).ne
      change (((ω (nm p.1) : ℝ)) - 2048) / 240 * ((P.tri.deg (nm p.1) : ℝ) - 6) = _
      rw [hdeg p hp, H.lab _ (by rw [hk]; exact h8), hk]
    rw [hsum, e2, Finset.card_empty] at lt
    push_cast at lt
    linarith
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
def famRel (L : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  L.any fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
lemma growAll_append (bad : ℕ → ℕ → Bool) (s t : List (ℕ × ℕ × ℕ)) (L : List Word) :
    growAll bad (s ++ t) L = growAll bad t (growAll bad s L) := by
  induction s generalizing L with
  | nil => rfl
  | cons a s ih => exact ih _
variable {bad : List (ℕ × ℕ)} {t s : List (ℕ × ℕ × ℕ)} {l : ℕ × ℕ × ℕ}
  {Q : Word → Prop}
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
structure PFam where
  degs : List ℕ
  host : List (ℕ × ℕ)
  bad : List (ℕ × ℕ)
  req : List (ℕ × ℕ)
  cut : ℕ
  turn : ℕ
def turnS (v : ℕ) : ℕ → Word → ℕ
  | a, [] => a
  | a, s :: w => bif Nat.beq s.1 v then turnS v (Nat.add a s.2) w else
      bif Nat.ble 20 s.1 then turnS v a w else a
def turnW (v : ℕ) : Word → ℕ
  | [] => 0
  | s :: w => bif Nat.beq s.1 v then turnS v s.2 w else turnW v w
namespace PFam
variable (F : PFam)
def turnOk (u : Word) : Bool := bif Nat.beq F.turn 0 then true else Nat.ble (turnW F.turn u) 3
def units : ℕ := F.degs.sum - 6 * F.degs.length
def dg (v : ℕ) : ℕ := F.degs.getD v 0
def mx (v : ℕ) : ℕ := ((F.host.find? fun p => p.1 == v).map Prod.snd).getD 0
def before (h : ℕ) : List ℕ := (F.host.map Prod.fst).takeWhile fun x => x != h
def clash (x y z : ℕ) : Bool :=
  bif Nat.ble 20 x then !(Nat.ble 20 z) && (F.before y).contains z
  else bif Nat.ble 20 z then (F.before y).contains x
  else x == z || famRel F.bad x z
def ok : Word → Bool
  | x :: y :: w => (match w with | [] => true | z :: _ => !(y.2 == 1 && F.clash x.1 y.1 z.1)) &&
      ok (y :: w)
  | _ => true
end PFam
def blkF (v : ℕ) : ℕ → ℕ → ℕ → List Word
  | 0, _, _ => []
  | f + 1, s, n => (bif n == 0 then [[(v, s)]] else (List.range (s - 1)).flatMap fun a =>
      (blkF v f (s - (a + 1)) (n - 1)).map (fun b => (v, a + 1) :: (25, 5) :: b) ++
      bif Nat.ble 2 n then (blkF v f (s - (a + 1)) (n - 2)).map
        (fun b => (v, a + 1) :: (24, 4) :: b) else [])
def blk (v s n : ℕ) : List Word := blkF v s s n
def blk2 (v g m : ℕ) : List (ℕ × Word × Word) :=
  (List.range (g - 1)).flatMap fun a => (List.range (m + 1)).flatMap fun n₁ =>
    (List.range (m + 1 - n₁)).flatMap fun n₂ => (blk v (a + 1) n₁).flatMap fun u =>
      (blk v (g - (a + 1)) n₂).map fun d => (n₁ + n₂, u, d)
abbrev B64 : ℕ := 18446744073709551616
def ust (T j : ℕ) : ℕ :=
  Nat.mod (Nat.add (Nat.land (Nat.shiftRight T (Nat.mul 4 (Nat.mod j 6))) 15) 18446744073709551615)
    18446744073709551616
def lin (x u y v : ℕ) : ℕ := Nat.mod (Nat.add (Nat.mul x u) (Nat.mul y v)) 18446744073709551616
noncomputable def walk {α : Type} (f : ℕ → ℕ → ℕ → ℕ → α) (w : Word) : ℕ → ℕ → ℕ → ℕ → α :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → α) f
    (fun s _ ih j x y a =>
      ev (ust 0x210012 j) fun u => ev (ust 0x001221 j) fun v =>
      ev (lin x v y (Nat.mul u 18446744073709551615)) fun d =>
      ev (lin x 1 u 1) fun x' => ev (lin y 1 v 1) fun y' => ev (lin a 1 d 1) fun a' =>
      ev (Nat.mod (Nat.add (Nat.add j 3) (Nat.mul 5 s.2)) 6) fun j' => ih j' x' y' a')
    w
def pack (n x y a : ℕ) : ℕ :=
  Nat.mod (Nat.add x (Nat.add (Nat.mul y 1048576) (Nat.add (Nat.mul a 1099511627776)
    (Nat.mul n 1152921504606846976)))) 18446744073709551616
structure RD where
  n : ℕ
  j : ℕ
  x : ℕ
  y : ℕ
  a : ℕ
  w : Word
namespace PFam
variable (F : PFam)
def rcaps (N : ℕ) : ℕ → ℕ → List (ℕ × Word)
  | 0, v => (List.range (min N (F.mx v) + 1)).flatMap fun n =>
      ((blk v (F.dg v) n).filter F.ok).map fun b => (n, b)
  | f + 1, v => (rcaps N f (v + 1)).flatMap fun r =>
      (blk2 v (F.dg v) (min (N - r.1) (F.mx v))).filterMap fun b =>
        let w := b.2.1 ++ (r.2 ++ b.2.2)
        bif F.ok w then some (r.1 + b.1, w) else none
def lcaps (N : ℕ) : ℕ → List (ℕ × Word × Word)
  | 0 => (List.range (min N (F.mx 0) + 1)).flatMap fun n =>
      ((blk 0 (F.dg 0) n).filter F.ok).map fun b => (n, b, [])
  | v + 1 => (lcaps N v).flatMap fun r =>
      (blk2 (v + 1) (F.dg (v + 1)) (min (N - r.1) (F.mx (v + 1)))).filterMap fun b =>
        let q := b.2.2 ++ r.2.1
        let p := r.2.2 ++ b.2.1
        bif F.ok q && F.ok p then some (r.1 + b.1, q, p) else none
noncomputable def rdata (L : List (ℕ × Word)) : List RD :=
  L.foldr (fun r A => walk (fun j x y a => ev (pack r.1 0 0 a) fun a' => ⟨r.1, j, x, y, a', r.2⟩ :: A)
    r.2 0 0 0 0) []
noncomputable def ldata (N : ℕ) (L : List (ℕ × Word × Word)) : List (ℕ × Word × Word) :=
  L.foldr (fun r A => walk (fun j x y a =>
    ev (pack (Nat.sub N r.1) (lin x (ust 0x210012 (Nat.sub 9 j)) y (ust 0x210012 (Nat.sub 10 j)))
      (lin x (ust 0x001221 (Nat.sub 9 j)) y (ust 0x001221 (Nat.sub 10 j)))
      (Nat.sub 36893488147419103230 a)) fun c => (c, r.2) :: A)
    (r.2.1 ++ r.2.2) 0 0 0 0) []
end PFam
def table (L : List (ℕ × Word × Word)) : ℕ :=
  L.foldr (fun r A => Nat.lor A (Nat.shiftLeft 1 (Nat.mod r.1 65521))) 0
noncomputable def sweep (K n : ℕ) (u d : Word) (j ju xu yu au xd yd ad : ℕ) (R : List RD)
    (A : List (ℕ × Word)) : List (ℕ × Word) :=
  ev (lin xd (ust 0x210012 j) yd (ust 0x210012 (Nat.add j 1))) fun x₁ =>
  ev (lin xd (ust 0x001221 j) yd (ust 0x001221 (Nat.add j 1))) fun y₁ =>
  ev (ust 0x210012 ju) fun p => ev (ust 0x001221 ju) fun q =>
  ev (ust 0x210012 (Nat.add ju 1)) fun p' => ev (ust 0x001221 (Nat.add ju 1)) fun q' =>
  ev (lin x₁ p y₁ p') fun x₂ => ev (lin x₁ q y₁ q') fun y₂ =>
  ev (pack n (lin xu 1 x₂ 1) (lin yu 1 y₂ 1) (lin (lin au 1 ad 1) 1
    (lin xu y₂ yu (Nat.mul x₂ 18446744073709551615)) 1)) fun c₀ =>
  ev (pack 0 p q (lin y₁ 1 (lin xu q yu (Nat.mul p 18446744073709551615)) 1)) fun cx =>
  ev (pack 0 p' q' (lin (Nat.mul x₁ 18446744073709551615) 1
    (lin xu q' yu (Nat.mul p' 18446744073709551615)) 1)) fun cy =>
  R.foldr (fun r A => ev (Nat.mod (Nat.add (Nat.add c₀ r.a) (Nat.add (Nat.mul r.x cx)
      (Nat.mul r.y cy))) 18446744073709551616) fun c =>
    bif Nat.beq (Nat.land (Nat.shiftRight K (Nat.mod c 65521)) 1) 1 then
      (c, u ++ (r.w ++ d)) :: A else A) A
def bit (c b : ℕ) : ℕ := Nat.land (Nat.shiftRight c b) 1
def mate : List ℕ → List (ℕ × Word) → List (ℕ × Word × Word) → List Word
  | [], R, L => R.flatMap fun r => (L.filter fun l => Nat.beq r.1 l.1).map fun l =>
      l.2.2 ++ (r.2 ++ l.2.1)
  | b :: B, R, L => match R, L with
    | [], _ => []
    | _, [] => []
    | r :: R, l :: L =>
        mate B ((r :: R).filter fun r => Nat.beq (bit r.1 b) 1)
          ((l :: L).filter fun l => Nat.beq (bit l.1 b) 1) ++
        mate B ((r :: R).filter fun r => Nat.beq (bit r.1 b) 0)
          ((l :: L).filter fun l => Nat.beq (bit l.1 b) 0)
def ofDef (n : ℕ) (R : List RD) : List RD := R.filter fun r => Nat.beq r.n n
def bitsM : List ℕ := [0, 1, 2, 20, 21, 22, 40, 41, 42, 60, 61]
namespace PFam
variable (F : PFam)
def mid : List (ℕ × Word × Word) := blk2 F.cut (F.dg F.cut) (F.mx F.cut)
noncomputable def sweepD (m K : ℕ) (R : List RD) (Q : List (ℕ × Word × Word)) :
    List (ℕ × Word) :=
  Q.foldr (fun b A => bif Nat.ble b.1 m then
      walk (fun ju xu yu au => walk (fun _ xd yd ad => match ofDef (Nat.sub m b.1) R with
        | [] => A
        | r :: R' => sweep K b.1 b.2.1 b.2.2 r.j ju xu yu au xd yd ad (r :: R') A)
      b.2.2 0 0 0 0) b.2.1 0 0 0 0 else A) []
def capE (l : ℕ) : List (ℕ × Word × Word) :=
  (F.lcaps l (F.cut - 1)).filter fun r => Nat.beq r.1 l
noncomputable def candsL (l : ℕ) (Q : List (ℕ × Word × Word)) : List Word :=
  ((ev (table (ldata F.units (F.capE l))) fun K =>
    mate bitsM (sweepD (F.units - l) K
      (rdata (F.rcaps (F.units - l) (F.degs.length - 2 - F.cut) (F.cut + 1))) Q)
      (ldata F.units (F.capE l))).filter fits).filter F.ok
def canon : ℕ → Word → Word
  | _, [] => []
  | n, s :: w => bif Nat.ble 20 s.1 then (n, s.2) :: canon (n + 1) w else s :: canon n w
def leafBad : ℕ → ℕ → Word → List (ℕ × ℕ)
  | _, _, [] => []
  | h, n, s :: w => bif Nat.ble 20 s.1 then
      (F.before h).map (fun x => (n, x)) ++ leafBad h (n + 1) w else leafBad s.1 n w
def leafDs : ℕ → Word → List (ℕ × ℕ)
  | _, [] => []
  | n, s :: w => bif Nat.ble 20 s.1 then (n, s.2) :: leafDs (n + 1) w else leafDs n w
def wordOf (u : Word) : Word := canon F.degs.length u
def badOf (u : Word) : List (ℕ × ℕ) := F.bad ++ F.leafBad 0 F.degs.length u
def dsOf (u : Word) : List (ℕ × ℕ) :=
  (List.range F.degs.length).map (fun i => (i, F.dg i)) ++ leafDs F.degs.length u
def side : Bool :=
  Nat.ble 1 F.cut && Nat.ble (F.cut + 2) F.degs.length &&
    Nat.ble (F.degs.length + F.units) 15 && Nat.ble (6 * F.degs.length) F.degs.sum &&
    (F.degs.all fun g => Nat.ble 4 g) && (F.host.map Prod.fst).all (Nat.blt · F.degs.length) &&
    decide (F.host.map Prod.fst).Nodup &&
    (F.bad ++ F.req).all fun p => Nat.blt p.1 F.degs.length && Nat.blt p.2 F.degs.length
end PFam
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
def ptwo6 : PFam := ⟨[7, 7, 6, 7, 7], [(0, 4), (4, 4), (1, 4), (3, 4)],
  [(0, 3), (0, 4), (1, 3), (1, 4), (2, 4)],
  [(0, 2)], 2, 0⟩
def ptwo5 : PFam := ⟨[7, 7, 5, 7, 7], [(0, 3), (4, 3), (1, 3), (3, 3)],
  [(0, 3), (0, 4), (1, 3), (1, 4)],
  [(0, 2), (2, 4)], 2, 0⟩
def ptwo4 : PFam := ⟨[7, 7, 4, 7, 7], [(0, 2), (4, 2), (1, 2), (3, 2)],
  [(0, 3), (0, 4), (1, 3), (1, 4)],
  [(0, 2), (2, 4)], 2, 0⟩
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
inductive IsBlk (v : ℕ) : ℕ → ℕ → Word → Prop
  | one {s : ℕ} (hs : 0 < s) : IsBlk v s 0 [(v, s)]
  | five {a s n : ℕ} {b : Word} (ha : 0 < a) (hb : IsBlk v s n b) :
      IsBlk v (a + s) (n + 1) ((v, a) :: (25, 5) :: b)
  | four {a s n : ℕ} {b : Word} (ha : 0 < a) (hb : IsBlk v s n b) :
      IsBlk v (a + s) (n + 2) ((v, a) :: (24, 4) :: b)
def Turns {V D : Type*} (T : DartTriangulation V D) (a b c : V) : Prop :=
  ∃ e : D, T.tail e = a ∧ T.head e = b ∧ ∃ t ≤ 3, T.head ((T.vrot.symm ^[t]) (T.rev e)) = c
namespace PFam
variable (F : PFam)
inductive RCap : ℕ → ℕ → ℕ → Word → Prop
  | top {v n : ℕ} {b : Word} (hb : IsBlk v (F.dg v) n b) (hn : n ≤ F.mx v) : RCap v 0 n b
  | step {v f n s₁ s₂ n₁ n₂ : ℕ} {r u d : Word} (hr : RCap (v + 1) f n r) (hu : IsBlk v s₁ n₁ u)
      (hd : IsBlk v s₂ n₂ d) (hs : s₁ + s₂ = F.dg v) (hn : n₁ + n₂ ≤ F.mx v) :
      RCap v (f + 1) (n + (n₁ + n₂)) (u ++ (r ++ d))
def Cap (u : Word) : Prop :=
  ∃ n₀ n₁ r b, F.RCap 1 (F.degs.length - 2) n₁ r ∧ IsBlk 0 (F.dg 0) n₀ b ∧ n₀ ≤ F.mx 0 ∧
    n₀ + n₁ = F.units ∧ u = r ++ b
structure In {V D : Type*} [DecidableEq V] [DecidableEq D] (P : PlaneTriangulation V D) (nm : ℕ → V) : Prop where
  deg : ∀ i < F.degs.length, P.tri.deg (nm i) = F.dg i
  inj : ∀ i < F.degs.length, ∀ j < F.degs.length, nm i = nm j → i = j
  adj : ∀ i, i + 1 < F.degs.length → P.tri.Adj (nm i) (nm (i + 1))
  bad : ∀ p ∈ F.bad, ¬ P.tri.Adj (nm p.1) (nm p.2)
  req : ∀ p ∈ F.req, P.tri.Adj (nm p.1) (nm p.2)
  turn : F.turn ≠ 0 → 2 ≤ F.turn ∧ F.turn + 2 ≤ F.degs.length ∧
    Turns P.tri (nm (F.turn - 1)) (nm F.turn) (nm (F.turn + 1))
  le_six : ∀ v, (∀ i < F.degs.length, v ≠ nm i) → P.tri.deg v ≤ 6
  hang : ∀ v, (∀ i < F.degs.length, v ≠ nm i) → P.tri.deg v < 6 →
    ∃ p ∈ F.host, P.tri.Adj (nm p.1) v
  load : ∀ p ∈ F.host, p.2 < F.units → ∀ N : Finset V,
    (∀ v ∈ N, (∀ i < F.degs.length, v ≠ nm i) ∧ P.tri.deg v < 6 ∧ P.tri.Adj (nm p.1) v ∧
      ∀ h ∈ F.before p.1, ¬ P.tri.Adj (nm h) v) → ∑ v ∈ N, (6 - P.tri.deg v) ≤ p.2
def Refuted : Prop :=
  ∀ {V D : Type} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D} {nm : ℕ → V},
    Surf P → Counts P.tri → F.In P nm → False
end PFam
def TwoFlat : Prop :=
  ∀ {V D : Type} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D},
    Surf P → Counts P.tri → ∀ {A B n n' X Y m m' : V}, [A, B, n, n', X, Y, m, m'].Nodup →
    P.tri.Adj A B → P.tri.Adj A n → P.tri.Adj B n → P.tri.Adj A n' → P.tri.Adj B n' →
    P.tri.Adj X Y → P.tri.Adj X m → P.tri.Adj Y m → P.tri.Adj X m' → P.tri.Adj Y m' →
    P.tri.deg A = 7 → P.tri.deg B = 7 → P.tri.deg X = 7 → P.tri.deg Y = 7 →
    P.tri.deg n = 5 → P.tri.deg n' = 5 → P.tri.deg m = 5 → P.tri.deg m' = 5 →
    (∀ v, v ∉ [A, B, n, n', X, Y, m, m'] → P.tri.deg v = 6) → False
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
def apart (w : Word) (x y : ℕ) : Bool :=
  let l : LDart := (0, 0)
  let LC := lcor l w
  ev (keyT LC (ldarts l w)) fun K => Nat.blt y 15 && (w.any fun s => Nat.beq s.1 x) &&
    nearO LC && LC.all fun c => !(Nat.beq c.1 x) ||
      alK K 0 0 (stdFnext c.2) fun κ _ => !(Nat.beq κ y)
def chkR (req : List (ℕ × ℕ)) (w : Word) : Bool :=
  req.any fun p => apart w p.1 p.2 || apart w p.2 p.1
def chkP (req bad ds : List (ℕ × ℕ)) (w : Word) : Option Cert → Bool
  | none => chkR req w
  | some c => chk bad ds w c
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
theorem apart_sound {nm : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w) (hT : Counts T)
    {φ : D → LDart} (hφ : Dev T (wdarts T d w).toFinset φ)
    (hinj : ∀ s ∈ w, ∀ t ∈ w, nm s.1 = nm t.1 → s.1 = t.1)
    (hreg : ∀ v, (∀ s ∈ w, v ≠ nm s.1) → T.deg v = 6) (hd : φ d = (0, 0))
    {x y : ℕ} (h : apart w x y = true) (hy : ∃ s ∈ w, s.1 = y) : ¬ T.Adj (nm x) (nm y) := by
  rintro ⟨b, hb1, hb2⟩
  simp only [apart, ev_eq, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨-, s, hs, hsx⟩, hnear⟩, hal⟩ := h
  have hsx' : s.1 = x := Nat.eq_of_beq_eq_true hsx
  rw [← hd] at hnear hal
  obtain ⟨ω, H⟩ := keyed_of C hT hφ hinj hreg hnear 0 0
    (List.all_eq_true.mpr fun p _ => by rw [wd_zero]; rfl)
  obtain ⟨-, -, hcor, -⟩ := C.trace hT hφ
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (C.cover b ⟨s, hs, by rw [hb1, hsx']⟩)
  have hcl : (c.1, φ c.2) ∈ lcor (φ d) w := by
    rw [← hcor]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have hx : c.1 = x := by
    obtain ⟨t, ht, e⟩ := wcor_label hc
    rw [← e, ← hsx']
    exact hinj t ht s hs (by rw [e, ← C.lab c hc, hb1, hsx'])
  have h1 := hal _ hcl
  rw [show Nat.beq (c.1, φ c.2).1 x = true from by rw [hx]; exact Nat.beq_refl x] at h1
  have h2 := H.alK h1 (hφ.fnext c.2) (inBox_stdFnext (near_of_mem hnear hcl).1)
  rw [T.tail_fnext_eq_head, hb2, keyOf_nm hinj hy, Nat.beq_refl] at h2
  exact absurd h2 (by decide)
namespace PFam
variable (F : PFam)
def Good : Prop :=
  F.side = true ∧ ∀ u, F.Cap u → F.ok u = true → fits u = true →
    F.turnOk u = true → ∃ c, chkP F.req (F.badOf u) (F.dsOf u) (F.wordOf u) c = true
end PFam
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
def nxt (p k : ℕ) : ℕ :=
  Nat.sub (Nat.add p (Nat.land (Nat.shiftRight 0x010013272815 (Nat.mul 8 k)) 255)) 20
def nearC (p : ℕ) : Bool :=
  Nat.ble 5 (Nat.mod p 20) && (Nat.ble (Nat.mod p 20) 15 && (Nat.ble 105 p && Nat.ble p 319))
def trp (p : ℕ) : ℕ := Nat.add (Nat.mul 20 (Nat.mod p 20)) (Nat.div p 20)
def dig (i : ℕ) : ℕ := Nat.shiftLeft 1 (Nat.mul 8 i)
def dgt (T i : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 8 i)) 255
def colS (T p : ℕ) : ℕ :=
  ev (Nat.mod p 20) fun x => ev (Nat.div p 20) fun y =>
    Nat.mod (Nat.mod (Nat.shiftRight T (Nat.mul 160 x)) (dig (Nat.add y 1))) 255
noncomputable def crnT (q k n : ℕ) : ℕ :=
  Nat.rec 0 (fun j A => Nat.add A (dig (Nat.add q (Nat.mul 400
    (Nat.mod (Nat.add k (Nat.add 2 (Nat.mul 5 j))) 6))))) n
noncomputable def pass (w : Word) (f : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ P M DT CT => f P M DT CT)
    (fun s _ ih p k P M DT CT =>
      ev (nxt p k) fun q => ev (Nat.mod (Nat.add k (Nat.add 3 (Nat.mul 5 s.2))) 6) fun k' =>
      nearC q &&
      ev (bif Nat.beq k 0 || Nat.beq k 5 then Nat.add P (dig (trp p)) else P) fun P' =>
      ev (bif Nat.beq k 3 then Nat.add M (dig (trp (Nat.sub p 1))) else
        bif Nat.beq k 2 then Nat.add M (dig (trp (Nat.add p 19))) else M) fun M' =>
      ev (Nat.add DT (dig (Nat.add p (Nat.mul 400 k)))) fun DT' =>
      ev (Nat.add CT (crnT q k s.2)) fun CT' => ih q k' P' M' DT' CT') w
def numF {α : Type} (P M DT p k : ℕ) (f : ℕ → ℕ → α) : α :=
  bif Nat.beq (Nat.land k 1) 0 then
    ev (bif Nat.beq k 0 then p else bif Nat.beq k 2 then Nat.sub p 1 else Nat.sub p 20) fun z =>
      ev (Nat.add 1 (colS P z)) fun a => ev (colS M z) fun b => f a b
  else
    ev (bif Nat.beq k 1 then Nat.add p 19 else bif Nat.beq k 3 then Nat.sub p 1 else p) fun z =>
      ev (Nat.add (Nat.add 1 (colS P z)) (dgt DT (Nat.add z 1201))) fun a =>
      ev (Nat.add (colS M z) (dgt DT z)) fun b => f a b
def small (w : Word) : Bool := Nat.ble w.length 80 && w.all fun s => Nat.ble s.2 18
def nearL (l : LDart) : Bool :=
  decide (-9 ≤ l.1.re ∧ l.1.re ≤ 9 ∧ -9 ≤ l.1.im ∧ l.1.im ≤ 9)
noncomputable def crnF {α : Type} (g : ℕ → ℕ → ℕ → α → α) (z : α) (w : Word) : ℕ → ℕ → α :=
  List.rec (motive := fun _ => ℕ → ℕ → α) (fun _ _ => z)
    (fun s _ ih p k => ev (nxt p k) fun q =>
      ev (Nat.mod (Nat.add k (Nat.add 3 (Nat.mul 5 s.2))) 6) fun k' =>
      Nat.rec (ih q k') (fun j A =>
        ev (Nat.mod (Nat.add k (Nat.add 2 (Nat.mul 5 j))) 6) fun i => g s.1 q i A) s.2) w
noncomputable def fastN (w : Word) : Bool :=
  small w && pass w (fun P M DT CT => crnF (fun _ q i A => numF P M DT q i (fun a b =>
    Nat.blt a (Nat.add b (dgt CT (Nat.add q (Nat.mul 400 i)))) || A)) false w 210 0) 210 0 0 0 0 0
noncomputable def keysF (P M DT CT : ℕ) (w : Word) (p k : ℕ) (f : ℕ → Bool) : Bool :=
  crnF (α := ℕ → Bool) (fun x q i A K => numF P M DT q i (fun a b =>
    ev (Nat.add q (Nat.mul 400 i)) fun c =>
    ev (Nat.lor K (Nat.shiftLeft (bif Nat.ble a (Nat.add b (dgt CT c)) then
      Nat.lor (Nat.shiftLeft 1 x) 32768 else Nat.shiftLeft 1 x) (Nat.mul 16 c))) fun K' => A K'))
    f w p k 0
def hdF (K q i : ℕ) (f : ℕ → Bool) : Bool :=
  ev (km K (nxt q i) (Nat.mod (Nat.add i 2) 6)) fun m => al m f
noncomputable def withK (w : Word) (p k : ℕ) (f : ℕ → Bool) : Bool :=
  w.all (fun s => Nat.blt s.1 15) && (small w && (nearC p &&
    pass w (fun P M DT CT => keysF P M DT CT w p k f) p k 0 0 0 0))
noncomputable def fastB (bad : List (ℕ × ℕ)) (w : Word) : Bool :=
  ev (bitsOf (badL bad)) fun B => withK w 210 0 fun K =>
    crnF (fun x q i A => hdF K q i (fun κ => B.testBit (Nat.add (Nat.mul 16 x) κ)) ||
      A) false w 210 0
noncomputable def fastA (w : Word) (x y : ℕ) : Bool :=
  Nat.blt y 15 && (w.any (fun s => Nat.beq s.1 x) && withK w 210 0 fun K =>
    crnF (fun z q i A => (!(Nat.beq z x) || hdF K q i fun κ => !(Nat.beq κ y)) && A) true w 210 0)
noncomputable def fastW (bad ds : List (ℕ × ℕ)) (w : Word) (l : LDart) (U : List ℕ)
    (W : List (ℕ × ℕ)) : Bool :=
  nearL l && withK w (enc l % 400) (enc l / 400) fun K => ev (tabU U) fun U => ev (tabW W) fun W =>
    ev (bitsOf (badL bad)) fun B => ev (bitsOf (badL bad ++ treeL (lastL w) w)) fun E =>
      let L := steps (lastL w) l w
      valTest U ds && ((rimP.all fun p => Nat.beq (wd W p) 2048) &&
        (treeTest K U W L && (ringTest K U W L && boxTest K U W B E)))
noncomputable def chkF (req bad ds : List (ℕ × ℕ)) (w : Word) : Option Cert → Bool
  | none => req.any fun p => fastA w p.1 p.2 || fastA w p.2 p.1
  | some .num => fastN w || chkN w
  | some .adj => fastB bad w
  | some (.wt l U W) => fastW bad ds w l U W
namespace PFam
variable (F : PFam)
noncomputable def runs : List Word → List (Option Cert) → Bool
  | [], [] => true
  | u :: us, c :: cs => chkF F.req (F.badOf u) (F.dsOf u) (F.wordOf u) c && runs us cs
  | _, _ => false
noncomputable def piece (l a n : ℕ) (cs : List (Option Cert)) : Bool :=
  F.runs ((F.candsL l ((F.mid.drop a).take n)).filter F.turnOk) cs
end PFam
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
def tot (I : List ℕ) : ℕ := (I.map dig).sum
lemma dig_eq (i : ℕ) : dig i = 256 ^ i := by
  change 1 <<< (8 * i) = 256 ^ i
  rw [Nat.one_shiftLeft, pow_mul]; rfl
@[simp] lemma tot_nil : tot [] = 0 := rfl
lemma tot_append (I J : List ℕ) : tot (I ++ J) = tot I + tot J := by
  simp [tot, List.map_append, List.sum_append]
lemma ofDigits_range (b : ℕ) (f : ℕ → ℕ) (N : ℕ) :
    Nat.ofDigits b ((List.range N).map f) = ∑ i ∈ Finset.range N, f i * b ^ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, ih, Finset.sum_range_succ]
    simp [Nat.ofDigits_singleton, mul_comm]
lemma tot_eq (I : List ℕ) (N : ℕ) (h : ∀ i ∈ I, i < N) :
    tot I = Nat.ofDigits 256 ((List.range N).map fun i => I.count i) := by
  rw [ofDigits_range, tot, Finset.sum_list_map_count]
  simp only [smul_eq_mul, dig_eq]
  refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · exact Finset.mem_range.mpr (h i (List.mem_toFinset.mp hi))
  · rw [List.count_eq_zero_of_not_mem (fun hm => hi (List.mem_toFinset.mpr hm)), zero_mul]
lemma tot_block (I : List ℕ) (hc : ∀ i, I.count i < 256) (a n : ℕ) :
    tot I / 256 ^ a % 256 ^ n =
      Nat.ofDigits 256 ((List.range n).map fun j => I.count (a + j)) := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ i ∈ I, i < a + (n + m) :=
    ⟨I.sum + 1, fun i hi => by have := List.le_sum_of_mem hi; omega⟩
  have hlt : ∀ x ∈ (List.range (a + (n + m))).map fun i => I.count i, x < 256 := fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact hc i
  rw [tot_eq I _ hm, Nat.ofDigits_div_pow_eq_ofDigits_drop a (by omega) _ hlt,
    Nat.ofDigits_mod_pow_eq_ofDigits_take n (by omega) _
      (fun x hx => hlt x (List.mem_of_mem_drop hx))]
  congr 1
  rw [List.range_add, List.map_append, List.drop_left' (by simp), List.range_add, List.map_append,
    List.map_append, List.take_left' (by simp), List.map_map]
  rfl
lemma dgt_tot (I : List ℕ) (hc : ∀ i, I.count i < 256) (i : ℕ) : dgt (tot I) i = I.count i := by
  change (tot I >>> (8 * i)) &&& (2 ^ 8 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
  have := tot_block I hc i 1
  simpa [Nat.ofDigits_singleton] using this
lemma sum_count (I : List ℕ) (a n : ℕ) : ((List.range n).map fun j => I.count (a + j)).sum =
    I.countP fun i => decide (a ≤ i ∧ i < a + n) := by
  induction n with
  | zero =>
    rw [List.range_zero, List.map_nil, List.sum_nil, eq_comm, List.countP_eq_zero]
    intro x _
    rw [decide_eq_true_eq]; omega
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    clear ih
    induction I with
    | nil => rfl
    | cons x I ih =>
      simp only [List.countP_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq]
      split_ifs <;> omega
lemma colS_tot (I : List ℕ) (hl : I.length < 255) (p : ℕ) :
    colS (tot I) p =
      I.countP fun i => decide (20 * (p % 20) ≤ i ∧ i < 20 * (p % 20) + (p / 20 + 1)) := by
  have hc : ∀ i, I.count i < 256 := fun i => lt_of_le_of_lt List.count_le_length (by omega)
  have e : colS (tot I) p =
      (tot I >>> (160 * (p % 20))) % dig (p / 20 + 1) % 255 := by
    unfold colS
    rw [ev_eq, ev_eq]
    rfl
  rw [e, dig_eq, Nat.shiftRight_eq_div_pow,
    show 2 ^ (160 * (p % 20)) = 256 ^ (20 * (p % 20)) by
      rw [show 160 * (p % 20) = 8 * (20 * (p % 20)) by ring, pow_mul]; rfl,
    tot_block I hc, Nat.ofDigits_mod, show 256 % 255 = 1 from rfl, Nat.ofDigits_one, sum_count,
    Nat.mod_eq_of_lt (lt_of_le_of_lt List.countP_le_length hl)]
lemma nxt_posc {z : Eisenstein} (hz : InBox 8 z) (k : ZMod 6) :
    nxt (posc z) k.val = posc (z + Eisenstein.rot k) := by
  have off : Nat.land (Nat.shiftRight 0x010013272815 (Nat.mul 8 k.val)) 255 =
      ((Eisenstein.rot k).re + 20 * (Eisenstein.rot k).im + 20).toNat := by
    revert k; decide
  have hr : ∀ k : ZMod 6, -1 ≤ (Eisenstein.rot k).re ∧ (Eisenstein.rot k).re ≤ 1 ∧
      -1 ≤ (Eisenstein.rot k).im ∧ (Eisenstein.rot k).im ≤ 1 ∧
      -20 ≤ (Eisenstein.rot k).re + 20 * (Eisenstein.rot k).im := by decide
  have := hr k
  unfold nxt
  rw [off]
  unfold InBox at hz
  change posc z + ((Eisenstein.rot k).re + 20 * (Eisenstein.rot k).im + 20).toNat - 20 =
    (z.re + (Eisenstein.rot k).re + 10).toNat + 20 * (z.im + (Eisenstein.rot k).im + 10).toNat
  unfold posc
  omega
lemma nearC_posc {z : Eisenstein} (hz : InBox 9 z) : nearC (posc z) = true ↔ InBox 5 z := by
  unfold nearC
  simp only [Bool.and_eq_true, Nat.ble_eq]
  change 5 ≤ posc z % 20 ∧ posc z % 20 ≤ 15 ∧ 105 ≤ posc z ∧ posc z ≤ 319 ↔ _
  unfold InBox at hz ⊢
  unfold posc
  omega
lemma val_turn (k : ZMod 6) (a s : ℕ) :
    Nat.mod (Nat.add k.val (Nat.add a (Nat.mul 5 s))) 6 = (k + a - s).val := by
  change (k.val + (a + 5 * s)) % 6 = _
  rw [← ZMod.val_natCast]
  congr 1
  have six : (6 : ZMod 6) = 0 := rfl
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id]
  linear_combination (s : ZMod 6) * six
lemma val_next (l : LDart) (s : ℕ) :
    Nat.mod (Nat.add l.2.val (Nat.add 3 (Nat.mul 5 s))) 6 = (lcrn l s).2.val :=
  val_turn l.2 3 s
lemma val_crn (l : LDart) (j : ℕ) :
    Nat.mod (Nat.add l.2.val (Nat.add 2 (Nat.mul 5 j))) 6 = (lcrn l (j + 1)).2.val := by
  rw [val_turn]
  congr 1
  change l.2 + 2 - (j : ZMod 6) = l.2 + 3 - ((j + 1 : ℕ) : ZMod 6)
  push_cast; ring
def dpos (d : LDart) : List ℕ :=
  if d.2.val = 0 ∨ d.2.val = 5 then [trp (posc d.1)] else []
def dneg (d : LDart) : List ℕ :=
  if d.2.val = 3 then [trp (posc d.1 - 1)] else
    if d.2.val = 2 then [trp (posc d.1 + 19)] else []
lemma crnT_eq (l : LDart) (n : ℕ) :
    crnT (posc (l.1 + Eisenstein.rot l.2)) l.2.val n =
      tot ((List.range n).map fun j => enc (lcrn l (j + 1))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, tot_append, ← ih]
    change crnT _ _ n + dig (posc (l.1 + Eisenstein.rot l.2) +
      400 * Nat.mod (Nat.add l.2.val (Nat.add 2 (Nat.mul 5 n))) 6) = _
    rw [val_crn]
    rfl
lemma pass_cons (s : ℕ × ℕ) (w : Word) (f : ℕ → ℕ → ℕ → ℕ → Bool) (p k P M DT CT : ℕ) :
    pass (s :: w) f p k P M DT CT = (nearC (nxt p k) &&
      pass w f (nxt p k) (Nat.mod (Nat.add k (Nat.add 3 (Nat.mul 5 s.2))) 6)
        (bif Nat.beq k 0 || Nat.beq k 5 then Nat.add P (dig (trp p)) else P)
        (bif Nat.beq k 3 then Nat.add M (dig (trp (Nat.sub p 1))) else
          bif Nat.beq k 2 then Nat.add M (dig (trp (Nat.add p 19))) else M)
        (Nat.add DT (dig (Nat.add p (Nat.mul 400 k))))
        (Nat.add CT (crnT (nxt p k) k s.2))) := by
  simp only [pass, ev_eq]
lemma step_pos (d : LDart) (P : ℕ) :
    (bif Nat.beq d.2.val 0 || Nat.beq d.2.val 5 then Nat.add P (dig (trp (posc d.1))) else P) =
      P + tot (dpos d) := by
  obtain ⟨z, k⟩ := d
  fin_cases k <;> rfl
lemma step_neg (d : LDart) (M : ℕ) :
    (bif Nat.beq d.2.val 3 then Nat.add M (dig (trp (Nat.sub (posc d.1) 1))) else
      bif Nat.beq d.2.val 2 then Nat.add M (dig (trp (Nat.add (posc d.1) 19))) else M) =
      M + tot (dneg d) := by
  obtain ⟨z, k⟩ := d
  fin_cases k <;> rfl
lemma pass_spec (f : ℕ → ℕ → ℕ → ℕ → Bool) (w : Word) (l : LDart) (hl : InBox 5 l.1)
    (P M DT CT : ℕ) (h : pass w f (posc l.1) l.2.val P M DT CT = true) :
    (∀ d ∈ ldarts l w, InBox 5 d.1) ∧ (∀ c ∈ lcor l w, InBox 5 c.2.1) ∧
      f (P + tot ((ldarts l w).flatMap dpos)) (M + tot ((ldarts l w).flatMap dneg))
        (DT + tot ((ldarts l w).map enc)) (CT + tot ((lcor l w).map fun c => enc c.2)) = true := by
  induction w generalizing l P M DT CT with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, h⟩
  | cons s w ih =>
    have hq : nxt (posc l.1) l.2.val = posc (lcrn l s.2).1 :=
      nxt_posc (inBox_weaken (by omega) hl) l.2
    rw [pass_cons, Bool.and_eq_true, hq, val_next, step_pos, step_neg] at h
    obtain ⟨hn, h⟩ := h
    have h6 : InBox 9 (lcrn l s.2).1 := by
      have hr : ∀ k : ZMod 6, -1 ≤ (Eisenstein.rot k).re ∧ (Eisenstein.rot k).re ≤ 1 ∧
          -1 ≤ (Eisenstein.rot k).im ∧ (Eisenstein.rot k).im ≤ 1 := by decide
      have := hr l.2
      change InBox 9 (l.1 + Eisenstein.rot l.2)
      unfold InBox at hl ⊢
      change -9 ≤ l.1.re + (Eisenstein.rot l.2).re ∧ l.1.re + (Eisenstein.rot l.2).re ≤ 9 ∧
        -9 ≤ l.1.im + (Eisenstein.rot l.2).im ∧ l.1.im + (Eisenstein.rot l.2).im ≤ 9
      omega
    have h5 := (nearC_posc h6).mp hn
    obtain ⟨i1, i2, i3⟩ := ih (lcrn l s.2) h5 _ _ _ _ h
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hl
      · exact i1 d hd
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
        exact h5
      · exact i2 c hc
    · have e1 : Nat.add DT (dig (Nat.add (posc l.1) (Nat.mul 400 l.2.val))) =
          DT + tot [enc l] := rfl
      have e2 : Nat.add CT (crnT (posc (lcrn l s.2).1) l.2.val s.2) =
          CT + tot ((List.range s.2).map fun j => enc (lcrn l (j + 1))) := by
        rw [← crnT_eq]; rfl
      rw [e1, e2] at i3
      have e3 : ((List.range s.2).map fun k => (s.1, lcrn l (k + 1))).map (fun c => enc c.2) =
          (List.range s.2).map fun j => enc (lcrn l (j + 1)) := by
        rw [List.map_map]; rfl
      rw [ldarts, lcor, List.flatMap_cons, List.flatMap_cons, List.map_cons, List.map_append, e3,
        show enc l :: (ldarts (lcrn l s.2) w).map enc =
          [enc l] ++ (ldarts (lcrn l s.2) w).map enc from rfl,
        tot_append, tot_append, tot_append, tot_append]
      simpa only [add_assoc] using i3
def lcorR : LDart → Word → List (ℕ × LDart)
  | _, [] => []
  | l, s :: w =>
      ((List.range s.2).reverse.map fun k => (s.1, lcrn l (k + 1))) ++ lcorR (lcrn l s.2) w
lemma mem_lcorR (l : LDart) (w : Word) (c : ℕ × LDart) : c ∈ lcorR l w ↔ c ∈ lcor l w := by
  induction w generalizing l with
  | nil => rfl
  | cons s w ih =>
    rw [lcorR, lcor, List.mem_append, List.mem_append, ih, List.map_reverse, List.mem_reverse]
lemma crnF_eq {α : Type} (g : ℕ → ℕ → ℕ → α → α) (z : α) (w : Word) (l : LDart)
    (hl : InBox 8 l.1) (h : ∀ d ∈ ldarts l w, InBox 8 d.1) (hc : ∀ c ∈ lcor l w, InBox 8 c.2.1) :
    crnF g z w (posc l.1) l.2.val =
      (lcorR l w).foldr (fun c A => g c.1 (posc c.2.1) c.2.2.val A) z := by
  induction w generalizing l with
  | nil => rfl
  | cons s w ih =>
    have hq : nxt (posc l.1) l.2.val = posc (lcrn l s.2).1 := nxt_posc hl l.2
    have inner : ∀ (q : ℕ) (A : α) (n : ℕ),
        Nat.rec A (fun j A => ev (Nat.mod (Nat.add l.2.val (Nat.add 2 (Nat.mul 5 j))) 6)
          fun i => g s.1 q i A) n =
        ((List.range n).reverse.map fun k => (s.1, lcrn l (k + 1))).foldr
          (fun c A => g c.1 q c.2.2.val A) A := by
      intro q A n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.range_succ, List.reverse_append, List.map_append, List.foldr_append, ← ih]
        change ev _ _ = g s.1 q (lcrn l (n + 1)).2.val _
        rw [ev_eq, val_crn]
        rfl
    have e : crnF g z (s :: w) (posc l.1) l.2.val =
        Nat.rec (crnF g z w (posc (lcrn l s.2).1) (lcrn l s.2).2.val)
          (fun j A => ev (Nat.mod (Nat.add l.2.val (Nat.add 2 (Nat.mul 5 j))) 6)
            fun i => g s.1 (posc (lcrn l s.2).1) i A) s.2 := by
      simp only [crnF, ev_eq, hq, val_next]
    have rest : crnF g z w (posc (lcrn l s.2).1) (lcrn l s.2).2.val =
        (lcorR (lcrn l s.2) w).foldr (fun c A => g c.1 (posc c.2.1) c.2.2.val A) z := by
      rcases w with _ | ⟨t, w'⟩
      · rfl
      · exact ih (lcrn l s.2) (h _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (fun d hd => h d (List.mem_cons_of_mem _ hd))
          (fun c hc' => hc c (List.mem_append_right _ hc'))
    rw [e, inner, rest, lcorR, List.foldr_append]
    refine List.foldr_ext _ _ _ fun c hc' A => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc'
    rfl
lemma col_posc (z w : Eisenstein) (hz : InBox 9 z) (hw : InBox 9 w) :
    (20 * (posc z % 20) ≤ trp (posc w) ∧
      trp (posc w) < 20 * (posc z % 20) + (posc z / 20 + 1)) ↔ (w.re = z.re ∧ w.im ≤ z.im) := by
  have code : ∀ v : Eisenstein, InBox 9 v →
      posc v % 20 = (v.re + 10).toNat ∧ posc v / 20 = (v.im + 10).toNat := fun v hv => by
    unfold InBox at hv; unfold posc; omega
  have col : ∀ a b c d : ℕ, b < 20 → d < 20 →
      ((20 * c ≤ 20 * a + b ∧ 20 * a + b < 20 * c + (d + 1)) ↔ (a = c ∧ b ≤ d)) := by
    intro a b c d hb hd; omega
  unfold trp
  change (_ ≤ 20 * (posc w % 20) + posc w / 20 ∧ 20 * (posc w % 20) + posc w / 20 < _) ↔ _
  unfold InBox at hz hw
  rw [(code w hw).1, (code w hw).2, (code z hz).1, (code z hz).2, col _ _ _ _ (by omega) (by omega)]
  omega
lemma upNum_tot (L : List LDart) (hL : ∀ d ∈ L, InBox 5 d.1) (z : Eisenstein) (hz : InBox 6 z)
    (hlen : L.length < 255) :
    upNum L z = 1 + (colS (tot (L.flatMap dpos)) (posc z) : ℤ) -
      colS (tot (L.flatMap dneg)) (posc z) := by
  have len : ∀ f : LDart → List ℕ, (∀ d, (f d).length ≤ 1) → (L.flatMap f).length < 255 := by
    intro f hf
    refine lt_of_le_of_lt ?_ hlen
    clear hL hlen
    induction L with
    | nil => simp
    | cons d L ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := hf d
      omega
  rw [colS_tot _ (len _ fun d => by unfold dpos; split_ifs <;> simp),
    colS_tot _ (len _ fun d => by unfold dneg; split_ifs <;> simp)]
  clear len hlen
  induction L with
  | nil => simp [upNum]
  | cons d L ih =>
    have hd := hL d List.mem_cons_self
    specialize ih fun e he => hL e (List.mem_cons_of_mem _ he)
    have step : upNum (d :: L) z = upNum L z + match d.2.val with
        | 0 => if d.1.re = z.re ∧ d.1.im ≤ z.im then 1 else 0
        | 3 => if d.1.re = z.re + 1 ∧ d.1.im ≤ z.im then -1 else 0
        | 5 => if d.1.re = z.re ∧ d.1.im ≤ z.im then 1 else 0
        | 2 => if d.1.re = z.re + 1 ∧ d.1.im < z.im then -1 else 0
        | _ => 0 := rfl
    rw [step, ih, List.flatMap_cons, List.flatMap_cons, List.countP_append, List.countP_append]
    obtain ⟨w, k⟩ := d
    unfold InBox at hd hz
    dsimp only at hd
    have c0 := col_posc z w (by unfold InBox; omega) (by unfold InBox; omega)
    have e3 : posc w - 1 = posc ⟨w.re - 1, w.im⟩ := by
      change posc w - 1 = (w.re - 1 + 10).toNat + 20 * (w.im + 10).toNat
      unfold posc; omega
    have e2 : posc w + 19 = posc ⟨w.re - 1, w.im + 1⟩ := by
      change posc w + 19 = (w.re - 1 + 10).toNat + 20 * (w.im + 1 + 10).toNat
      unfold posc; omega
    have c3 : (20 * (posc z % 20) ≤ trp (posc w - 1) ∧
        trp (posc w - 1) < 20 * (posc z % 20) + (posc z / 20 + 1)) ↔
        (w.re = z.re + 1 ∧ w.im ≤ z.im) := by
      rw [e3, col_posc z _ (by unfold InBox; omega)
        (by unfold InBox; change -9 ≤ w.re - 1 ∧ w.re - 1 ≤ 9 ∧ -9 ≤ w.im ∧ w.im ≤ 9; omega)]
      change w.re - 1 = z.re ∧ w.im ≤ z.im ↔ _
      omega
    have c2 : (20 * (posc z % 20) ≤ trp (posc w + 19) ∧
        trp (posc w + 19) < 20 * (posc z % 20) + (posc z / 20 + 1)) ↔
        (w.re = z.re + 1 ∧ w.im < z.im) := by
      rw [e2, col_posc z _ (by unfold InBox; omega)
        (by unfold InBox; change -9 ≤ w.re - 1 ∧ w.re - 1 ≤ 9 ∧ -9 ≤ w.im + 1 ∧ w.im + 1 ≤ 9
            omega)]
      change w.re - 1 = z.re ∧ w.im + 1 ≤ z.im ↔ _
      omega
    clear step ih
    fin_cases k <;> simp [dpos, dneg, ZMod.val, c0, c2, c3] <;> split_ifs <;> omega
lemma count_map_enc (L : List LDart) (hL : ∀ d ∈ L, InBox 9 d.1) (e : LDart) (he : InBox 9 e.1) :
    (L.map enc).count (enc e) = L.count e := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    have : enc d = enc e ↔ d = e :=
      ⟨enc_inj (hL d List.mem_cons_self) he, fun h => by rw [h]⟩
    rw [List.map_cons, List.count_cons, List.count_cons,
      ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
    simp only [beq_iff_eq, this]
lemma dgt_darts (L : List LDart) (hL : ∀ d ∈ L, InBox 5 d.1) (hlen : L.length < 255)
    (e : LDart) (he : InBox 9 e.1) : dgt (tot (L.map enc)) (enc e) = L.count e := by
  have hc : ∀ i, (L.map enc).count i < 256 := fun i =>
    lt_of_le_of_lt List.count_le_length (by rw [List.length_map]; omega)
  rw [dgt_tot _ hc, count_map_enc L (fun d hd => inBox_weaken (by omega) (hL d hd)) e he]
lemma numF_eq (L : List LDart) (hL : ∀ d ∈ L, InBox 5 d.1) (hlen : L.length < 255)
    (d : LDart) (hd : InBox 5 d.1) :
    ∃ a b : ℕ, (a : ℤ) - b = lnum L d ∧ ∀ {α : Type} (F : ℕ → ℕ → α),
      numF (tot (L.flatMap dpos)) (tot (L.flatMap dneg)) (tot (L.map enc)) (posc d.1) d.2.val F =
        F a b := by
  set P := tot (L.flatMap dpos) with hP
  set M := tot (L.flatMap dneg) with hM
  set DT := tot (L.map enc) with hDT
  have even : ∀ z, InBox 6 z →
      ((1 + colS P (posc z) : ℕ) : ℤ) - (colS M (posc z) : ℕ) = upNum L z := fun z hz => by
    rw [upNum_tot L hL z hz hlen, ← hP, ← hM]; push_cast; ring
  have odd : ∀ z, InBox 6 z →
      ((1 + colS P (posc z) + dgt DT (posc z + 1201) : ℕ) : ℤ) -
        (colS M (posc z) + dgt DT (posc z) : ℕ) =
      upNum L z - L.count (z, 0) + L.count (z + 1, 3) := fun z hz => by
    have h1 : InBox 9 (z + 1) ∧ posc z + 1201 = enc (z + 1, 3) := by
      unfold InBox at hz ⊢
      change (-9 ≤ z.re + 1 ∧ z.re + 1 ≤ 9 ∧ -9 ≤ z.im + 0 ∧ z.im + 0 ≤ 9) ∧
        posc z + 1201 = (z.re + 1 + 10).toNat + 20 * (z.im + 0 + 10).toNat + 400 * 3
      unfold posc; omega
    have h2 : dgt DT (posc z) = L.count (z, 0) :=
      dgt_darts L hL hlen (z, 0) (inBox_weaken (by omega) hz)
    rw [h1.2, h2, hDT, dgt_darts L hL hlen (z + 1, 3) h1.1, ← even z hz]
    push_cast; ring
  have move : ∀ k : ZMod 6, InBox 6 (d.1 + Eisenstein.rot k) := fun k => by
    have hr : ∀ k : ZMod 6, -1 ≤ (Eisenstein.rot k).re ∧ (Eisenstein.rot k).re ≤ 1 ∧
        -1 ≤ (Eisenstein.rot k).im ∧ (Eisenstein.rot k).im ≤ 1 := by decide
    have := hr k
    unfold InBox at hd ⊢
    change -6 ≤ d.1.re + (Eisenstein.rot k).re ∧ d.1.re + (Eisenstein.rot k).re ≤ 6 ∧
      -6 ≤ d.1.im + (Eisenstein.rot k).im ∧ d.1.im + (Eisenstein.rot k).im ≤ 6
    omega
  have here : InBox 6 d.1 := inBox_weaken (by omega) hd
  have at_ : ∀ (k : ZMod 6) (n : ℕ), nxt (posc d.1) k.val = n →
      posc (d.1 + Eisenstein.rot k) = n := fun k n h => by
    rw [← h, nxt_posc (inBox_weaken (by omega) hd)]
  have h2 : posc (d.1 + Eisenstein.rot 2) = posc d.1 + 19 := at_ 2 _ (by
    change posc d.1 + 39 - 20 = _; omega)
  have h3 : posc (d.1 + Eisenstein.rot 3) = posc d.1 - 1 := at_ 3 _ (by
    change posc d.1 + 19 - 20 = _; omega)
  have h4 : posc (d.1 + Eisenstein.rot 4) = posc d.1 - 20 := at_ 4 _ (by
    change posc d.1 + 0 - 20 = _; omega)
  obtain ⟨z, k⟩ := d
  dsimp only at *
  fin_cases k
  · exact ⟨_, _, even z here, fun F => by simp only [numF, ev_eq]; rfl⟩
  · refine ⟨_, _, odd _ (move 2), fun F => ?_⟩
    rw [h2]; simp only [numF, ev_eq]; rfl
  · refine ⟨_, _, even _ (move 3), fun F => ?_⟩
    rw [h3]; simp only [numF, ev_eq]; rfl
  · refine ⟨_, _, odd _ (move 3), fun F => ?_⟩
    rw [h3]; simp only [numF, ev_eq]; rfl
  · refine ⟨_, _, even _ (move 4), fun F => ?_⟩
    rw [h4]; simp only [numF, ev_eq]; rfl
  · exact ⟨_, _, odd z here, fun F => by simp only [numF, ev_eq]; rfl⟩
lemma small_spec {w : Word} (h : small w = true) : w.length ≤ 80 ∧ ∀ s ∈ w, s.2 ≤ 18 := by
  simp only [small, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h
  exact h
lemma count_step (l : LDart) (n : ℕ) (hn : n ≤ 18) (i : ℕ) :
    ((List.range n).map fun j => enc (lcrn l (j + 1))).count i ≤ 3 := by
  refine le_trans (((List.range_sublist.mpr hn).map _).count_le i) ?_
  have key : ∀ k t : ZMod 6, (List.range 18).countP
      (fun j => decide (k + 3 - ((j + 1 : ℕ) : ZMod 6) = t)) ≤ 3 := by decide
  rw [List.count, List.countP_map]
  refine le_trans (List.countP_mono_left fun j _ hj => ?_)
    (key l.2 (((i - posc (l.1 + Eisenstein.rot l.2)) / 400 : ℕ) : ZMod 6))
  have h1 : posc (l.1 + Eisenstein.rot l.2) + 400 * (lcrn l (j + 1)).2.val = i := eq_of_beq hj
  have h2 : (i - posc (l.1 + Eisenstein.rot l.2)) / 400 = (lcrn l (j + 1)).2.val := by omega
  rw [decide_eq_true_eq, h2, ZMod.natCast_val, ZMod.cast_id]
  rfl
lemma count_corners (w : Word) (l : LDart) (h : ∀ s ∈ w, s.2 ≤ 18) (i : ℕ) :
    ((lcor l w).map fun c => enc c.2).count i ≤ 3 * w.length := by
  induction w generalizing l with
  | nil => simp [lcor]
  | cons s w ih =>
    have e : ((List.range s.2).map fun k => (s.1, lcrn l (k + 1))).map (fun c => enc c.2) =
        (List.range s.2).map fun j => enc (lcrn l (j + 1)) := by
      rw [List.map_map]; rfl
    rw [lcor, List.map_append, List.count_append, e, List.length_cons]
    have h1 := count_step l s.2 (h s List.mem_cons_self) i
    have h2 := ih (lcrn l s.2) fun t ht => h t (List.mem_cons_of_mem _ ht)
    omega
lemma dgt_corners (w : Word) (l : LDart) (hs : small w = true)
    (hc : ∀ c ∈ lcor l w, InBox 5 c.2.1) (e : LDart) (he : InBox 9 e.1) :
    dgt (tot ((lcor l w).map fun c => enc c.2)) (enc e) =
      ((lcor l w).map Prod.snd).count e := by
  obtain ⟨h1, h2⟩ := small_spec hs
  have hlt : ∀ i, ((lcor l w).map fun c => enc c.2).count i < 256 := fun i =>
    lt_of_le_of_lt (count_corners w l h2 i) (by omega)
  have e1 : (lcor l w).map (fun c => enc c.2) = ((lcor l w).map Prod.snd).map enc := by
    rw [List.map_map]; rfl
  rw [dgt_tot _ hlt, e1, count_map_enc _ (fun d hd => ?_) e he]
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hd
  exact inBox_weaken (by omega) (hc c hc')
lemma ldarts_length (w : Word) (l : LDart) : (ldarts l w).length = w.length := by
  induction w generalizing l with
  | nil => rfl
  | cons s w ih => rw [ldarts, List.length_cons, ih, List.length_cons]
lemma lcor_label (w : Word) (l : LDart) : ∀ c ∈ lcor l w, ∃ s ∈ w, s.1 = c.1 := by
  induction w generalizing l with
  | nil => exact fun c h => (List.not_mem_nil h).elim
  | cons s w ih =>
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hc
      exact ⟨s, List.mem_cons_self, rfl⟩
    · obtain ⟨t, ht, e⟩ := ih _ c hc
      exact ⟨t, List.mem_cons_of_mem _ ht, e⟩
lemma foldr_lor {β : Type} (m : β → ℕ) (f : ℕ → Bool) (L : List β) (K : ℕ) :
    L.foldr (fun c A K => A (Nat.lor K (m c))) f K =
      f (L.foldl (fun K c => Nat.lor K (m c)) K) := by
  induction L generalizing K with
  | nil => rfl
  | cons c L ih => exact ih _
lemma testBit_foldl {β : Type} (m : β → ℕ) (L : List β) (K i : ℕ) :
    (L.foldl (fun K c => Nat.lor K (m c)) K).testBit i = true ↔
      K.testBit i = true ∨ ∃ c ∈ L, (m c).testBit i = true := by
  induction L generalizing K with
  | nil => simp
  | cons c L ih =>
    rw [List.foldl_cons, ih, show Nat.lor K (m c) = K ||| m c from rfl, Nat.testBit_lor,
      Bool.or_eq_true, List.exists_mem_cons_iff, or_assoc]
lemma testBit_mask (x n i : ℕ) (b : Bool) :
    (Nat.shiftLeft (bif b then Nat.lor (Nat.shiftLeft 1 x) 32768
      else Nat.shiftLeft 1 x) (Nat.mul 16 n)).testBit i = true ↔
      (i = 16 * n + x ∨ b = true ∧ i = 16 * n + 15) := by
  have h1 : Nat.shiftLeft 1 x = 2 ^ x := Nat.one_shiftLeft x
  have h2 : (bif b then Nat.lor (Nat.shiftLeft 1 x) 32768 else Nat.shiftLeft 1 x) =
      bif b then 2 ^ x ||| 2 ^ 15 else 2 ^ x := by
    rw [h1]; rfl
  rw [h2]
  change ((bif b then 2 ^ x ||| 2 ^ 15 else 2 ^ x) <<< (16 * n)).testBit i = true ↔ _
  rw [Nat.testBit_shiftLeft]
  cases b
  · simp only [cond_false, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true, false_and, or_false]
    omega
  · simp only [cond_true, Nat.testBit_lor, Nat.testBit_two_pow, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, true_and]
    omega
lemma keysF_eq (w : Word) (l : LDart) (hs : small w = true) (hl : InBox 5 l.1)
    (hd : ∀ d ∈ ldarts l w, InBox 5 d.1) (hc : ∀ c ∈ lcor l w, InBox 5 c.2.1) (f : ℕ → Bool) :
    keysF (tot ((ldarts l w).flatMap dpos)) (tot ((ldarts l w).flatMap dneg))
      (tot ((ldarts l w).map enc)) (tot ((lcor l w).map fun c => enc c.2)) w (posc l.1) l.2.val f =
      f (keyT (lcor l w) (ldarts l w)) := by
  have hlen : (ldarts l w).length < 255 := by
    rw [ldarts_length]; have := (small_spec hs).1; omega
  set L := ldarts l w with hL
  set C := lcor l w with hC
  let m : ℕ × LDart → ℕ := fun c => Nat.shiftLeft
    (bif decide (lnum L c.2 ≤ (C.map Prod.snd).count c.2) then
      Nat.lor (Nat.shiftLeft 1 c.1) 32768 else Nat.shiftLeft 1 c.1) (Nat.mul 16 (enc c.2))
  unfold keysF
  rw [crnF_eq (α := ℕ → Bool) _ f w l (inBox_weaken (by omega) hl)
    (fun d h => inBox_weaken (by omega) (hd d h)) (fun c h => inBox_weaken (by omega) (hc c h)),
    List.foldr_ext _ (fun c A K => A (Nat.lor K (m c))), foldr_lor]
  · congr 1
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Bool.eq_iff_iff, testBit_foldl, keyT, bitsOf_testBit, List.mem_append, List.mem_map,
      List.mem_map]
    have bit : ∀ c, (m c).testBit i = true ↔ (i = 16 * enc c.2 + c.1 ∨
        lnum L c.2 ≤ (C.map Prod.snd).count c.2 ∧ i = 16 * enc c.2 + 15) := fun c =>
      (testBit_mask c.1 (enc c.2) i _).trans (by rw [decide_eq_true_eq])
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, mem_lcorR, ← hC, bit, fullC,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨c, h, e | ⟨hf, e⟩⟩
      · exact Or.inl ⟨c, h, e.symm⟩
      · exact Or.inr ⟨c, ⟨h, hf⟩, e.symm⟩
    · rintro (⟨c, h, e⟩ | ⟨c, ⟨h, hf⟩, e⟩)
      · exact ⟨c, h, Or.inl e.symm⟩
      · exact ⟨c, h, Or.inr ⟨hf, e.symm⟩⟩
  · intro c hmem A
    funext K
    rw [mem_lcorR] at hmem
    have h5 := hc c hmem
    obtain ⟨a, b, hab, hF⟩ := numF_eq L hd hlen c.2 h5
    rw [hF]
    simp only [ev_eq]
    have e1 : Nat.add (posc c.2.1) (Nat.mul 400 c.2.2.val) = enc c.2 := rfl
    have e2 : dgt (tot (C.map fun c => enc c.2)) (enc c.2) = (C.map Prod.snd).count c.2 :=
      dgt_corners w l hs hc c.2 (inBox_weaken (by omega) h5)
    have e3 : Nat.ble a (Nat.add b ((C.map Prod.snd).count c.2)) =
        decide (lnum L c.2 ≤ (C.map Prod.snd).count c.2) := by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq, ← hab]
      change a ≤ b + _ ↔ _
      omega
    rw [e1, e2, e3]
lemma withK_spec {w : Word} {l : LDart} (hl : InBox 9 l.1) {f : ℕ → Bool}
    (h : withK w (enc l % 400) (enc l / 400) f = true) :
    small w = true ∧ InBox 5 l.1 ∧ (∀ d ∈ ldarts l w, InBox 5 d.1) ∧
      nearO (lcor l w) = true ∧ f (keyT (lcor l w) (ldarts l w)) = true := by
  have hp : posc l.1 < 400 := by unfold InBox at hl; unfold posc; omega
  have e1 : enc l % 400 = posc l.1 := by rw [enc_eq]; omega
  have e2 : enc l / 400 = l.2.val := by rw [enc_eq]; omega
  simp only [withK, e1, e2, Bool.and_eq_true] at h
  obtain ⟨hlab, hs, hn, h⟩ := h
  have h5 := (nearC_posc hl).mp hn
  obtain ⟨hd, hc, h⟩ := pass_spec _ w l h5 0 0 0 0 h
  simp only [zero_add] at h
  rw [keysF_eq w l hs h5 hd hc] at h
  refine ⟨hs, h5, hd, List.all_eq_true.mpr fun c hm => decide_eq_true ?_, h⟩
  have h1 := hc c hm
  obtain ⟨s, hsw, e⟩ := lcor_label w l c hm
  have h2 : s.1 < 15 := by simpa [Nat.blt_eq] using List.all_eq_true.mp hlab s hsw
  unfold InBox at h1
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, by omega⟩
theorem withK_sound {w : Word} {l : LDart} (hl : InBox 9 l.1) {f : ℕ → Bool}
    (h : withK w (enc l % 400) (enc l / 400) f = true) :
    nearO (lcor l w) = true ∧ f (keyT (lcor l w) (ldarts l w)) = true :=
  (withK_spec hl h).2.2.2
lemma hdF_eq (K : ℕ) {d : LDart} (hd : InBox 5 d.1) (g : ℕ → Bool) :
    hdF K (posc d.1) d.2.val g = alK K 0 0 (stdFnext d) fun κ _ => g κ := by
  have hq : nxt (posc d.1) d.2.val = posc (d.1 + Eisenstein.rot d.2) :=
    nxt_posc (inBox_weaken (by omega) hd) d.2
  have hk : Nat.mod (Nat.add d.2.val 2) 6 = (d.2 + 2).val := by
    change _ = (d.2.val + (2 : ZMod 6).val) % 6
    rfl
  have h8 := inBox_stdFnext hd
  have hp : posc (d.1 + Eisenstein.rot d.2) < 400 := by
    change InBox 8 (d.1 + Eisenstein.rot d.2) at h8
    unfold InBox at h8
    unfold posc; omega
  have e1 : enc (stdFnext d) % 400 = posc (d.1 + Eisenstein.rot d.2) := by
    change (posc (d.1 + Eisenstein.rot d.2) + 400 * (d.2 + 2).val) % 400 = _
    omega
  have e2 : enc (stdFnext d) / 400 = (d.2 + 2).val := by
    change (posc (d.1 + Eisenstein.rot d.2) + 400 * (d.2 + 2).val) / 400 = _
    omega
  simp only [hdF, alK, ev_eq, hq, hk, e1, e2]
lemma foldr_or {β : Type} (p : β → Bool) (L : List β) :
    L.foldr (fun c A => p c || A) false = L.any p := by
  induction L with
  | nil => rfl
  | cons c L ih => rw [List.foldr_cons, ih, List.any_cons]
lemma foldr_and {β : Type} (p : β → Bool) (L : List β) :
    L.foldr (fun c A => p c && A) true = L.all p := by
  induction L with
  | nil => rfl
  | cons c L ih => rw [List.foldr_cons, ih, List.all_cons]
lemma crnF_start {α : Type} (g : ℕ → ℕ → ℕ → α → α) (z : α) (w : Word)
    (hd : ∀ d ∈ ldarts (0, 0) w, InBox 5 d.1) (hc : nearO (lcor (0, 0) w) = true) :
    crnF g z w 210 0 =
      (lcorR (0, 0) w).foldr (fun c A => g c.1 (posc c.2.1) c.2.2.val A) z :=
  crnF_eq g z w (0, 0) (by unfold InBox; decide)
    (fun d h => inBox_weaken (by omega) (hd d h))
    (fun _ h => inBox_weaken (by omega) (near_of_mem hc h).1)
lemma withK_start {w : Word} {f : ℕ → Bool} (h : withK w 210 0 f = true) :
    (∀ d ∈ ldarts (0, 0) w, InBox 5 d.1) ∧ nearO (lcor (0, 0) w) = true ∧
      f (keyT (lcor (0, 0) w) (ldarts (0, 0) w)) = true :=
  (withK_spec (w := w) (l := (0, 0)) (by unfold InBox; decide) h).2.2
lemma fastB_sound {bad : List (ℕ × ℕ)} {w : Word} (h : fastB bad w = true) :
    chkB bad w = true := by
  unfold fastB at h
  rw [ev_eq] at h
  obtain ⟨hd, hn, h⟩ := withK_start h
  rw [crnF_start _ _ w hd hn, foldr_or, List.any_eq_true] at h
  obtain ⟨c, hc, h⟩ := h
  rw [mem_lcorR] at hc
  rw [hdF_eq _ (near_of_mem hn hc).1] at h
  simp only [chkB, ev_eq, Bool.and_eq_true, List.any_eq_true]
  exact ⟨hn, c, hc, h⟩
lemma fastA_sound {w : Word} {x y : ℕ} (h : fastA w x y = true) : apart w x y = true := by
  simp only [fastA, Bool.and_eq_true] at h
  obtain ⟨hy, hx, h⟩ := h
  obtain ⟨hd, hn, h⟩ := withK_start h
  rw [crnF_start _ _ w hd hn, foldr_and, List.all_eq_true] at h
  simp only [apart, ev_eq, Bool.and_eq_true]
  refine ⟨⟨⟨hy, hx⟩, hn⟩, List.all_eq_true.mpr fun c hc => ?_⟩
  have h1 := h c ((mem_lcorR _ _ _).mpr hc)
  rwa [hdF_eq _ (near_of_mem hn hc).1] at h1
lemma fastN_sound {w : Word} (h : fastN w = true) : chkN w = true := by
  simp only [fastN, Bool.and_eq_true] at h
  obtain ⟨hs, h⟩ := h
  have h0 : InBox 5 ((0, 0) : LDart).1 := by unfold InBox; decide
  obtain ⟨hd, hc, h⟩ := pass_spec _ w (0, 0) h0 0 0 0 0 h
  simp only [zero_add] at h
  have hlen : (ldarts (0, 0) w).length < 255 := by
    rw [ldarts_length]; have := (small_spec hs).1; omega
  change crnF _ false w (posc ((0, 0) : LDart).1) ((0, 0) : LDart).2.val = true at h
  rw [crnF_eq _ _ w (0, 0) (inBox_weaken (by omega) h0)
    (fun d h => inBox_weaken (by omega) (hd d h)) (fun c h => inBox_weaken (by omega) (hc c h)),
    List.foldr_ext _ (fun c A => decide (lnum (ldarts (0, 0) w) c.2 <
      ((lcor (0, 0) w).map Prod.snd).count c.2) || A), foldr_or, List.any_eq_true] at h
  · obtain ⟨c, hm, h⟩ := h
    exact List.any_eq_true.mpr ⟨c, (mem_lcorR _ _ _).mp hm, h⟩
  · intro c hm A
    rw [mem_lcorR] at hm
    have h5 := hc c hm
    obtain ⟨a, b, hab, hF⟩ := numF_eq _ hd hlen c.2 h5
    rw [hF]
    have e1 : Nat.add (posc c.2.1) (Nat.mul 400 c.2.2.val) = enc c.2 := rfl
    have e2 : dgt (tot ((lcor (0, 0) w).map fun c => enc c.2)) (enc c.2) =
        ((lcor (0, 0) w).map Prod.snd).count c.2 :=
      dgt_corners w (0, 0) hs hc c.2 (inBox_weaken (by omega) h5)
    rw [e1, e2]
    congr 1
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq, ← hab]
    change a < b + _ ↔ _
    omega
lemma fastW_sound {bad ds : List (ℕ × ℕ)} {w : Word} {l : LDart} {U : List ℕ}
    {W : List (ℕ × ℕ)} (h : fastW bad ds w l U W = true) : chkW bad ds w l U W = true := by
  simp only [fastW, Bool.and_eq_true] at h
  obtain ⟨hl, h⟩ := h
  have hl' : InBox 9 l.1 := by
    simp only [nearL, decide_eq_true_eq] at hl
    exact hl
  obtain ⟨hn, h⟩ := withK_sound hl' h
  simp only [ev_eq, Bool.and_eq_true] at h
  simp only [chkW, ev_eq, Bool.and_eq_true]
  obtain ⟨hv, hr, ht, hg, hb⟩ := h
  exact ⟨⟨⟨⟨⟨hn, hv⟩, hr⟩, ht⟩, hg⟩, hb⟩
theorem chkF_sound {req bad ds : List (ℕ × ℕ)} {w : Word} {c : Option Cert}
    (h : chkF req bad ds w c = true) : chkP req bad ds w c = true := by
  match c, h with
  | none, h =>
    obtain ⟨p, hp, h⟩ := List.any_eq_true.mp h
    refine List.any_eq_true.mpr ⟨p, hp, ?_⟩
    rw [Bool.or_eq_true] at h ⊢
    exact h.imp fastA_sound fastA_sound
  | some .num, h => exact (Bool.or_eq_true _ _ ▸ h).elim fastN_sound id
  | some .adj, h => exact fastB_sound h
  | some (.wt l U W), h => exact fastW_sound h
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
private def rx (j : ZMod 6) (x y : ℤ) : ℤ := x * ux j.val + y * ux (j + 1).val
private def ry (j : ZMod 6) (x y : ℤ) : ℤ := x * uy j.val + y * uy (j + 1).val
private lemma rx_zero (x y : ℤ) : rx 0 x y = x := by
  simp [rx, ux, show (0 : ZMod 6).val = 0 from rfl, show (1 : ZMod 6).val = 1 from rfl]
private lemma ry_zero (x y : ℤ) : ry 0 x y = y := by
  simp [ry, uy, show (0 : ZMod 6).val = 0 from rfl, show (1 : ZMod 6).val = 1 from rfl]
private lemma unit_add (i j : ZMod 6) :
    ux (i + j).val = rx i (ux j.val) (uy j.val) ∧
    uy (i + j).val = ry i (ux j.val) (uy j.val) := by
  revert i j
  unfold rx ry
  decide
private lemma rx_add (i j : ZMod 6) (x y : ℤ) : rx (i + j) x y = rx i (rx j x y) (ry j x y) := by
  have h1 := (unit_add i j).1
  have h2 := (unit_add i (j + 1)).1
  rw [← add_assoc] at h2
  unfold rx ry at *
  rw [h1, h2]
  ring
private lemma ry_add (i j : ZMod 6) (x y : ℤ) : ry (i + j) x y = ry i (rx j x y) (ry j x y) := by
  have h1 := (unit_add i j).2
  have h2 := (unit_add i (j + 1)).2
  rw [← add_assoc] at h2
  unfold rx ry at *
  rw [h1, h2]
  ring
private lemma det_one (j : ZMod 6) :
    ux j.val * uy (j + 1).val - uy j.val * ux (j + 1).val = 1 := by
  revert j
  decide
private lemma cross_rot (j : ZMod 6) (x y x' y' : ℤ) :
    rx j x y * ry j x' y' - ry j x y * rx j x' y' = x * y' - y * x' := by
  unfold rx ry
  linear_combination (x * y' - y * x') * det_one j
private lemma rx_lin (j : ZMod 6) (x y x' y' : ℤ) :
    rx j (x + x') (y + y') = rx j x y + rx j x' y' := by
  unfold rx; ring
private lemma ry_lin (j : ZMod 6) (x y x' y' : ℤ) :
    ry j (x + x') (y + y') = ry j x y + ry j x' y' := by
  unfold ry; ring
private structure Walk where
  j : ZMod 6
  x : ℤ
  y : ℤ
  a : ℤ
namespace Walk
lemma ext_iff {g h : Walk} : g = h ↔ g.j = h.j ∧ g.x = h.x ∧ g.y = h.y ∧ g.a = h.a := by
  cases g; cases h; exact Walk.mk.injEq .. ▸ Iff.rfl
private instance : Mul Walk :=
  ⟨fun g h => ⟨g.j + h.j, g.x + rx g.j h.x h.y, g.y + ry g.j h.x h.y,
    g.a + h.a + (g.x * ry g.j h.x h.y - g.y * rx g.j h.x h.y)⟩⟩
private instance : One Walk := ⟨⟨0, 0, 0, 0⟩⟩
private instance : Inv Walk := ⟨fun g => ⟨-g.j, -rx (-g.j) g.x g.y, -ry (-g.j) g.x g.y, -g.a⟩⟩
private lemma mul_def (g h : Walk) : g * h = ⟨g.j + h.j, g.x + rx g.j h.x h.y,
    g.y + ry g.j h.x h.y, g.a + h.a + (g.x * ry g.j h.x h.y - g.y * rx g.j h.x h.y)⟩ := rfl
private lemma one_def : (1 : Walk) = ⟨0, 0, 0, 0⟩ := rfl
private instance : Group Walk :=
  Group.ofLeftAxioms
    (fun g h k => by
      simp only [mul_def, Walk.mk.injEq]
      refine ⟨add_assoc _ _ _, ?_, ?_, ?_⟩
      · rw [rx_add, rx_lin]; ring
      · rw [ry_add, ry_lin]; ring
      · rw [rx_add, ry_add, rx_lin, ry_lin]
        linear_combination (cross_rot g.j h.x h.y (rx h.j k.x k.y) (ry h.j k.x k.y)))
    (fun g => by
      simp [mul_def, one_def, rx_zero, ry_zero])
    (fun g => by
      change (⟨-g.j, -rx (-g.j) g.x g.y, -ry (-g.j) g.x g.y, -g.a⟩ : Walk) * g = 1
      simp only [mul_def, one_def, Walk.mk.injEq]
      refine ⟨neg_add_cancel _, neg_add_cancel _, neg_add_cancel _, ?_⟩
      ring)
end Walk
private def stp (s : ℕ × ℕ) : Walk := ⟨((3 + 5 * s.2 : ℕ) : ZMod 6), 1, 0, 0⟩
def S (w : Word) : Walk := (w.map stp).prod
private def closed : Walk := ⟨0, 0, 0, -2⟩
private lemma S_nil : S [] = 1 := rfl
private lemma S_cons (s : ℕ × ℕ) (w : Word) : S (s :: w) = stp s * S w := by
  simp [S]
private lemma S_append (v w : Word) : S (v ++ w) = S v * S w := by
  simp [S]
private lemma closed_comm (g : Walk) : closed * g = g * closed := by
  simp only [closed, Walk.mul_def, Walk.mk.injEq, rx_zero, ry_zero]
  refine ⟨by simp, by simp [rx], by simp [ry], by simp [rx, ry]; ring⟩
private lemma closed_rotate {v w : Word} (h : S (v ++ w) = closed) : S (w ++ v) = closed := by
  rw [S_append] at h ⊢
  have : S w * S v = (S v)⁻¹ * (S v * S w) * S v := by group
  rw [this, h, mul_assoc, closed_comm, inv_mul_cancel_left]
private lemma mul_stp (g : Walk) (s : ℕ × ℕ) : g * stp s =
    ⟨g.j + ((3 + 5 * s.2 : ℕ) : ZMod 6), g.x + ux g.j.val, g.y + uy g.j.val,
      g.a + (g.x * uy g.j.val - g.y * ux g.j.val)⟩ := by
  simp [stp, Walk.mul_def, rx, ry]
private lemma fitsAux_iff (w : Word) (g : Walk) :
    fitsAux g.j.val g.x g.y g.a w = true ↔ g * S w = closed := by
  induction w generalizing g with
  | nil =>
    have : g.j.val = 0 ↔ g.j = 0 := ZMod.val_eq_zero _
    simp [fitsAux, S_nil, closed, Walk.ext_iff, this, and_assoc]
  | cons s w ih =>
    have hj : (g.j + ((3 + 5 * s.2 : ℕ) : ZMod 6)).val = (g.j.val + 3 + 5 * s.2) % 6 := by
      rw [ZMod.val_add, ZMod.val_natCast]; omega
    rw [S_cons, ← mul_assoc, mul_stp, ← ih, fitsAux, hj]
private lemma S_of_fits {w : Word} (h : fits w = true) : S w = closed := by
  have := (fitsAux_iff w 1).mp h
  rwa [one_mul] at this
private lemma lin_eq (x u y v : ℕ) :
    lin x u y v = ((x : ZMod B64) * u + y * v).val := by
  have : lin x u y v = ((x * u + y * v : ℕ) : ZMod B64).val :=
    (ZMod.val_natCast _ _).symm
  rw [this]; push_cast; rfl
private lemma lin_cast (x u y v : ℕ) :
    (lin x u y v : ZMod B64) = (x : ZMod B64) * u + y * v := by
  rw [lin_eq, ZMod.natCast_zmod_val]
private lemma ust_x (j : ℕ) : (ust 0x210012 j : ZMod B64) = (ux (j % 6) : ZMod B64) := by
  have key : ∀ k < 6, ust 0x210012 k = ((ux k : ℤ) : ZMod B64).val := by decide
  have : ust 0x210012 j = ust 0x210012 (j % 6) := by
    change _ = Nat.mod (Nat.add (Nat.land (Nat.shiftRight _ (Nat.mul 4 ((j % 6) % 6))) 15) _) _
    rw [Nat.mod_mod]; rfl
  rw [this, key _ (Nat.mod_lt _ (by decide)), ZMod.natCast_zmod_val]
private lemma ust_y (j : ℕ) : (ust 0x001221 j : ZMod B64) = (uy (j % 6) : ZMod B64) := by
  have key : ∀ k < 6, ust 0x001221 k = ((uy k : ℤ) : ZMod B64).val := by decide
  have : ust 0x001221 j = ust 0x001221 (j % 6) := by
    change _ = Nat.mod (Nat.add (Nat.land (Nat.shiftRight _ (Nat.mul 4 ((j % 6) % 6))) 15) _) _
    rw [Nat.mod_mod]; rfl
  rw [this, key _ (Nat.mod_lt _ (by decide)), ZMod.natCast_zmod_val]
private lemma neg_one_cast : ((18446744073709551615 : ℕ) : ZMod B64) = -1 := by
  have h : (18446744073709551615 : ℕ) + 1 = B64 := by decide
  have := congrArg (fun n : ℕ => (n : ZMod B64)) h
  simp only [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at this
  exact eq_neg_of_add_eq_zero_left this
private def res (z : ℤ) : ℕ := (z : ZMod B64).val
private lemma res_cast (z : ℤ) : (res z : ZMod B64) = z := ZMod.natCast_zmod_val _
private lemma walk_cons {α : Type} (f : ℕ → ℕ → ℕ → ℕ → α) (s : ℕ × ℕ) (w : Word)
    (j x y a : ℕ) : walk f (s :: w) j x y a =
      walk f w (Nat.mod (Nat.add (Nat.add j 3) (Nat.mul 5 s.2)) 6)
        (lin x 1 (ust 0x210012 j) 1) (lin y 1 (ust 0x001221 j) 1)
        (lin a 1 (lin x (ust 0x001221 j) y (Nat.mul (ust 0x210012 j) 18446744073709551615)) 1) := by
  simp only [walk, ev_eq]
private lemma walk_eq {α : Type} (f : ℕ → ℕ → ℕ → ℕ → α) (w : Word) (g : Walk) :
    walk f w g.j.val (res g.x) (res g.y) (res g.a) =
      f (g * S w).j.val (res (g * S w).x) (res (g * S w).y) (res (g * S w).a) := by
  induction w generalizing g with
  | nil => rw [S_nil, mul_one]; rfl
  | cons s w ih =>
    rw [S_cons, ← mul_assoc, ← ih, walk_cons, mul_stp]
    have hj : Nat.mod (Nat.add (Nat.add g.j.val 3) (Nat.mul 5 s.2)) 6 =
        (g.j + ((3 + 5 * s.2 : ℕ) : ZMod 6)).val := by
      rw [ZMod.val_add, ZMod.val_natCast]
      change (g.j.val + 3 + 5 * s.2) % 6 = _
      omega
    have hu : (ust 0x210012 g.j.val : ZMod B64) = (ux g.j.val : ZMod B64) := by
      rw [ust_x, Nat.mod_eq_of_lt (ZMod.val_lt g.j)]
    have hv : (ust 0x001221 g.j.val : ZMod B64) = (uy g.j.val : ZMod B64) := by
      rw [ust_y, Nat.mod_eq_of_lt (ZMod.val_lt g.j)]
    have hx : lin (res g.x) 1 (ust 0x210012 g.j.val) 1 = res (g.x + ux g.j.val) := by
      rw [lin_eq, res_cast, hu, res, Int.cast_add]; simp
    have hy : lin (res g.y) 1 (ust 0x001221 g.j.val) 1 = res (g.y + uy g.j.val) := by
      rw [lin_eq, res_cast, hv, res, Int.cast_add]; simp
    have ha : lin (res g.a) 1 (lin (res g.x) (ust 0x001221 g.j.val) (res g.y)
          (Nat.mul (ust 0x210012 g.j.val) 18446744073709551615)) 1 =
        res (g.a + (g.x * uy g.j.val - g.y * ux g.j.val)) := by
      rw [lin_eq, lin_cast]
      rw [Nat.mul_eq, Nat.cast_mul, neg_one_cast, hu, hv, res_cast, res_cast, res_cast]
      unfold res
      refine congrArg ZMod.val ?_
      push_cast
      ring
    rw [hj, hx, hy, ha]
private lemma walk_zero {α : Type} (f : ℕ → ℕ → ℕ → ℕ → α) (w : Word) :
    walk f w 0 0 0 0 = f (S w).j.val (res (S w).x) (res (S w).y) (res (S w).a) := by
  have := walk_eq f w 1
  rwa [one_mul] at this
private def pk (n x y a : ZMod B64) : ZMod B64 :=
  x + y * 1048576 + a * 1099511627776 + n * 1152921504606846976
private lemma pack_eq (n x y a : ℕ) : pack n x y a = (pk n x y a).val := by
  have : pack n x y a = ((x + (y * 1048576 + (a * 1099511627776 +
      n * 1152921504606846976)) : ℕ) : ZMod B64).val := (ZMod.val_natCast _ _).symm
  rw [this, pk]
  congr 1
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring
private lemma pack_cast (n x y a : ℕ) : (pack n x y a : ZMod B64) = pk n x y a := by
  rw [pack_eq, ZMod.natCast_zmod_val]
private def code (n : ℕ) (g : Walk) : ℕ := (pk n g.x g.y g.a).val
private def mkR (r : ℕ × Word) : RD :=
  ⟨r.1, (S r.2).j.val, res (S r.2).x, res (S r.2).y, pack r.1 0 0 (res (S r.2).a), r.2⟩
private lemma rdata_eq (L : List (ℕ × Word)) : PFam.rdata L = L.map mkR := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    change walk _ r.2 0 0 0 0 = _
    rw [walk_zero, ev_eq]
    change mkR r :: PFam.rdata L = _
    rw [ih, List.map_cons]
private lemma ldata_mem (N : ℕ) (L : List (ℕ × Word × Word)) {r : ℕ × Word × Word} (hr : r ∈ L)
    {g : Walk} (hg : S (r.2.1 ++ r.2.2) * g = closed) :
    (code (N - r.1) g, r.2) ∈ PFam.ldata N L := by
  have hg' : g = (S (r.2.1 ++ r.2.2))⁻¹ * closed := by rw [← hg, inv_mul_cancel_left]
  induction L with
  | nil => simp at hr
  | cons r' L ih =>
    change _ ∈ walk _ (r'.2.1 ++ r'.2.2) 0 0 0 0
    rw [walk_zero, ev_eq]
    rcases List.mem_cons.mp hr with rfl | h
    · refine List.mem_cons.mpr (.inl (Prod.ext ?_ rfl))
      set h := S (r.2.1 ++ r.2.2) with hh
      have e : g = ⟨-h.j, -rx (-h.j) h.x h.y, -ry (-h.j) h.x h.y, -2 - h.a⟩ := by
        rw [hg']
        change (⟨-h.j, -rx (-h.j) h.x h.y, -ry (-h.j) h.x h.y, -h.a⟩ : Walk) * closed = _
        simp only [closed, Walk.mul_def, Walk.mk.injEq, rx, ry]
        refine ⟨by simp, by ring, by ring, by ring⟩
      change code (N - r.1) g = pack (N - r.1) _ _ _
      have d9 : ∀ j : ZMod 6, (9 - j.val) % 6 = (-j + 3).val ∧
          (10 - j.val) % 6 = (-j + 3 + 1).val := by decide
      have neg : ∀ j : ZMod 6, ux (j + 3).val = -ux j.val ∧ uy (j + 3).val = -uy j.val ∧
          ux (j + 3 + 1).val = -ux (j + 1).val ∧ uy (j + 3 + 1).val = -uy (j + 1).val := by decide
      obtain ⟨n1, n2, n3, n4⟩ := neg (-h.j)
      have ha : ((Nat.sub 36893488147419103230 (res h.a) : ℕ) : ZMod B64) =
          -2 - (h.a : ZMod B64) := by
        have hlt : res h.a < B64 := ZMod.val_lt _
        have e2 : Nat.sub 36893488147419103230 (res h.a) + res h.a + 2 = B64 + B64 := by
          change 36893488147419103230 - res h.a + res h.a + 2 = _
          unfold B64 at hlt ⊢
          omega
        have := congrArg (fun n : ℕ => (n : ZMod B64)) e2
        simp only [Nat.cast_add, res_cast, Nat.cast_ofNat] at this
        have hB : (18446744073709551616 : ZMod B64) = 0 := by decide
        linear_combination this + 2 * hB
      rw [pack_eq, code, e, lin_cast, lin_cast, ha]
      simp only [show Nat.sub 9 h.j.val = 9 - h.j.val from rfl,
        show Nat.sub 10 h.j.val = 10 - h.j.val from rfl, ust_x, ust_y, res_cast, (d9 h.j).1,
        (d9 h.j).2, n1, n2, n3, n4, rx, ry]
      refine congrArg ZMod.val ?_
      unfold pk
      push_cast
      ring
    · exact List.mem_cons_of_mem _ (ih h)
private lemma table_bit (L : List (ℕ × Word × Word)) {r : ℕ × Word × Word} (hr : r ∈ L) :
    (table L).testBit (r.1 % 65521) = true := by
  induction L with
  | nil => simp at hr
  | cons r' L ih =>
    change (table L ||| 1 <<< (r'.1 % 65521)).testBit _ = true
    rw [Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hr with rfl | h
    · right; rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
    · exact .inl (ih h)
private lemma mem_foldr_of {α β : Type*} (f : α → List β → List β) (x : β)
    (hm : ∀ a A, x ∈ A → x ∈ f a A) {l : List α} {a : α} (ha : a ∈ l) (hx : ∀ A, x ∈ f a A)
    (A : List β) : x ∈ l.foldr f A := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · exact hx _
    · exact hm _ _ (ih h)
private lemma mem_cond {α : Type*} (c : Bool) (x : α) {z : α} {B : List α} (h : z ∈ B) :
    z ∈ (bif c then x :: B else B) := by
  cases c
  · exact h
  · exact List.mem_cons_of_mem _ h
private lemma sweep_new (K n : ℕ) (u d : Word) (U D : Walk) (R : List RD) (A : List (ℕ × Word))
    (t : ℕ × Word) (ht : mkR t ∈ R)
    (hK : K.testBit (code (n + t.1) (U * S t.2 * D) % 65521) = true) :
    (code (n + t.1) (U * S t.2 * D), u ++ (t.2 ++ d)) ∈
      sweep K n u d (S t.2).j.val U.j.val (res U.x) (res U.y) (res U.a) (res D.x) (res D.y)
        (res D.a) R A := by
  unfold sweep
  simp only [ev_eq]
  refine mem_foldr_of _ _ (fun r B hB => ?_) ht (fun B => ?_) _
  · exact mem_cond _ _ hB
  set T := S t.2 with hT
  have hj : ∀ j : ZMod 6, j.val % 6 = j.val ∧ (Nat.add j.val 1) % 6 = (j + 1).val := by decide
  have hcode : ∀ c, c = code (n + t.1) (U * T * D) →
      (code (n + t.1) (U * T * D), u ++ (t.2 ++ d)) ∈
        (bif Nat.beq (Nat.land (Nat.shiftRight K (Nat.mod c 65521)) 1) 1 then
          (c, u ++ ((mkR t).w ++ d)) :: B else B) := by
    intro c hc
    have : Nat.land (Nat.shiftRight K (Nat.mod c 65521)) 1 = 1 := by
      change (K >>> (c % 65521)) &&& 1 = 1
      rw [hc, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
      rwa [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hK
    rw [this, show Nat.beq 1 1 = true from rfl, hc]
    exact List.mem_cons_self
  apply hcode
  have key : ∀ (X : ℕ) (Y : ZMod B64), (X : ZMod B64) = Y →
      Nat.mod X 18446744073709551616 = Y.val := by
    rintro X Y rfl
    exact (ZMod.val_natCast B64 X).symm
  refine key _ _ ?_
  simp only [mkR, ← hT, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul,
    pack_cast, lin_cast, ust_x, ust_y, neg_one_cast, res_cast, Nat.cast_zero, (hj T.j).1,
    (hj U.j).1]
  have hj1 : (T.j.val + 1) % 6 = (T.j + 1).val := (hj T.j).2
  have hj2 : (U.j.val + 1) % 6 = (U.j + 1).val := (hj U.j).2
  set x₁ := rx T.j D.x D.y with ex₁
  set y₁ := ry T.j D.x D.y with ey₁
  have px : (U * T * D).x = U.x + rx U.j T.x T.y + rx U.j x₁ y₁ := by
    simp only [Walk.mul_def, rx_add, ← ex₁, ← ey₁]
  have py : (U * T * D).y = U.y + ry U.j T.x T.y + ry U.j x₁ y₁ := by
    simp only [Walk.mul_def, ry_add, ← ex₁, ← ey₁]
  have pa : (U * T * D).a = U.a + T.a + D.a
      + (U.x * ry U.j T.x T.y - U.y * rx U.j T.x T.y)
      + (U.x * ry U.j x₁ y₁ - U.y * rx U.j x₁ y₁) + (T.x * y₁ - T.y * x₁) := by
    simp only [Walk.mul_def, rx_add, ry_add, ← ex₁, ← ey₁]
    linear_combination cross_rot U.j T.x T.y x₁ y₁
  rw [pk, px, py, pa]
  simp only [hj1, hj2, pk, x₁, y₁, rx, ry]
  push_cast
  ring
private lemma foldr_eq_append {α β : Type*} (f : α → List β → List β)
    (hf : ∀ a A, f a A = f a [] ++ A) (l : List α) (A : List β) :
    l.foldr f A = l.foldr f [] ++ A := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons, List.foldr_cons, hf, ih, hf a (l.foldr f []),
      List.append_assoc]
private lemma cond_append {α : Type*} (c : Bool) (x : α) (A : List α) :
    (bif c then x :: A else A) = (bif c then [x] else []) ++ A := by
  cases c <;> rfl
private lemma sweep_append (K n : ℕ) (u d : Word) (j ju xu yu au xd yd ad : ℕ) (R : List RD)
    (A : List (ℕ × Word)) : sweep K n u d j ju xu yu au xd yd ad R A =
      sweep K n u d j ju xu yu au xd yd ad R [] ++ A := by
  unfold sweep
  simp only [ev_eq]
  exact foldr_eq_append _ (fun _ _ => cond_append _ _ _) _ _
private lemma sweepD_cons (m K : ℕ) (R : List RD) (b : ℕ × Word × Word)
    (Q : List (ℕ × Word × Word)) :
    PFam.sweepD m K R (b :: Q) = PFam.sweepD m K R [b] ++ PFam.sweepD m K R Q := by
  simp only [PFam.sweepD, List.foldr_cons, List.foldr_nil]
  cases Nat.ble b.1 m
  · rfl
  simp only [cond_true, walk_zero]
  split
  · rfl
  · exact sweep_append ..
private lemma mem_sweepD (m K : ℕ) (R : List RD) (Q : List (ℕ × Word × Word))
    (z : ℕ × Word) : z ∈ PFam.sweepD m K R Q ↔ ∃ b ∈ Q, z ∈ PFam.sweepD m K R [b] := by
  induction Q with
  | nil => simp [PFam.sweepD]
  | cons b Q ih => rw [sweepD_cons, List.mem_append, ih, List.exists_mem_cons_iff]
private lemma sweepD_mem (m K : ℕ) (R : List (ℕ × Word)) (Q : List (ℕ × Word × Word))
    (hdir : ∀ t ∈ R, ∀ t' ∈ R, t.1 = t'.1 → (S t.2).j = (S t'.2).j)
    {b : ℕ × Word × Word} (hb : b ∈ Q) {t : ℕ × Word} (ht : t ∈ R) (hm : b.1 + t.1 = m)
    (hK : K.testBit (code (b.1 + t.1) (S b.2.1 * S t.2 * S b.2.2) % 65521) = true) :
    (code (b.1 + t.1) (S b.2.1 * S t.2 * S b.2.2), b.2.1 ++ (t.2 ++ b.2.2)) ∈
      PFam.sweepD m K (PFam.rdata R) Q := by
  refine (mem_sweepD ..).mpr ⟨b, hb, ?_⟩
  have htR : mkR t ∈ ofDef t.1 (PFam.rdata R) := by
    refine List.mem_filter.mpr ⟨?_, Nat.beq_refl _⟩
    rw [rdata_eq]
    exact List.mem_map_of_mem ht
  simp only [PFam.sweepD, List.foldr_cons, List.foldr_nil]
  rw [show Nat.ble b.1 m = true from Nat.ble_eq.mpr (by omega), cond_true, walk_zero, walk_zero,
    show Nat.sub m b.1 = t.1 by change m - b.1 = t.1; omega]
  split
  · next h => rw [h] at htR; simp at htR
  · next r R' h =>
    have hr : r ∈ ofDef t.1 (PFam.rdata R) := h ▸ List.mem_cons_self
    obtain ⟨hr1, hr2⟩ := List.mem_filter.mp hr
    rw [rdata_eq] at hr1
    obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hr1
    have e : (mkR t').j = (S t.2).j.val :=
      congrArg ZMod.val (hdir t' ht' t ht (Nat.eq_of_beq_eq_true hr2))
    rw [e, ← h]
    exact sweep_new K b.1 b.2.1 b.2.2 (S b.2.1) (S b.2.2) _ [] t htR hK
private lemma mate_mem (B : List ℕ) (R : List (ℕ × Word)) (L : List (ℕ × Word × Word))
    {c : ℕ} {w q p : Word} (hR : (c, w) ∈ R) (hL : (c, q, p) ∈ L) :
    p ++ (w ++ q) ∈ mate B R L := by
  induction B generalizing R L with
  | nil =>
    refine List.mem_flatMap.mpr ⟨_, hR, List.mem_map.mpr ⟨(c, q, p), ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨hL, Nat.beq_refl _⟩
  | cons b B ih =>
    obtain ⟨r, R', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hR)
    obtain ⟨l, L', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hL)
    have h01 : bit c b = 1 ∨ bit c b = 0 := by
      have : bit c b = (c >>> b) % 2 := Nat.and_one_is_mod _
      omega
    rw [mate]
    rcases h01 with h | h
    · refine List.mem_append_left _ (ih _ _ (List.mem_filter.mpr ⟨hR, ?_⟩)
        (List.mem_filter.mpr ⟨hL, ?_⟩)) <;> simp only [h] <;> rfl
    · refine List.mem_append_right _ (ih _ _ (List.mem_filter.mpr ⟨hR, ?_⟩)
        (List.mem_filter.mpr ⟨hL, ?_⟩)) <;> simp only [h] <;> rfl
private lemma of_mem_mate (B : List ℕ) (R : List (ℕ × Word)) (L : List (ℕ × Word × Word))
    {u : Word} (h : u ∈ mate B R L) :
    ∃ c w q p, (c, w) ∈ R ∧ (c, q, p) ∈ L ∧ u = p ++ (w ++ q) := by
  induction B generalizing R L with
  | nil =>
    obtain ⟨⟨c, w⟩, hr, h⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨c', q, p⟩, hl, rfl⟩ := List.mem_map.mp h
    obtain ⟨hl, hc⟩ := List.mem_filter.mp hl
    obtain rfl : c = c' := Nat.eq_of_beq_eq_true hc
    exact ⟨c, w, q, p, hr, hl, rfl⟩
  | cons b B ih =>
    cases R with
    | nil => simp [mate] at h
    | cons r R =>
      cases L with
      | nil => simp [mate] at h
      | cons l L =>
        rw [mate] at h
        rcases List.mem_append.mp h with h | h <;>
          obtain ⟨c, w, q, p, hr, hl, e⟩ := ih _ _ h <;>
          exact ⟨c, w, q, p, List.mem_of_mem_filter hr, List.mem_of_mem_filter hl, e⟩
private lemma blk_complete {v s n : ℕ} {b : Word} (h : IsBlk v s n b) :
    0 < s ∧ ∀ f, s ≤ f → b ∈ blkF v f s n := by
  induction h with
  | one hs =>
    refine ⟨hs, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp [blkF]
  | @five a s n b ha _ ih =>
    obtain ⟨hs, ih⟩ := ih
    refine ⟨by omega, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [blkF, show (n + 1 == 0) = false from rfl, cond_false]
    refine List.mem_flatMap.mpr ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_append_left _ (List.mem_map.mpr ⟨b, ?_, ?_⟩)
    · rw [show a + s - (a - 1 + 1) = s by omega, Nat.add_sub_cancel]
      exact ih f (by omega)
    · rw [show a - 1 + 1 = a by omega]
  | @four a s n b ha _ ih =>
    obtain ⟨hs, ih⟩ := ih
    refine ⟨by omega, fun f hf => ?_⟩
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [blkF, show (n + 2 == 0) = false from rfl, cond_false]
    refine List.mem_flatMap.mpr ⟨a - 1, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_append_right _ ?_
    rw [show Nat.ble 2 (n + 2) = true from Nat.ble_eq.mpr (by omega), cond_true]
    refine List.mem_map.mpr ⟨b, ?_, ?_⟩
    · rw [show a + s - (a - 1 + 1) = s by omega, Nat.add_sub_cancel]
      exact ih f (by omega)
    · rw [show a - 1 + 1 = a by omega]
private lemma mem_blk {v s n : ℕ} {b : Word} (h : IsBlk v s n b) : b ∈ blk v s n :=
  (blk_complete h).2 s le_rfl
private lemma mem_blk2 {v g m s₁ s₂ n₁ n₂ : ℕ} {u d : Word} (hu : IsBlk v s₁ n₁ u)
    (hd : IsBlk v s₂ n₂ d) (hs : s₁ + s₂ = g) (hn : n₁ + n₂ ≤ m) :
    (n₁ + n₂, u, d) ∈ blk2 v g m := by
  have h1 := (blk_complete hu).1
  have h2 := (blk_complete hd).1
  refine List.mem_flatMap.mpr ⟨s₁ - 1, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨n₁, List.mem_range.mpr (by omega), ?_⟩
  refine List.mem_flatMap.mpr ⟨n₂, List.mem_range.mpr (by omega), ?_⟩
  rw [show s₁ - 1 + 1 = s₁ by omega, show g - s₁ = s₂ by omega]
  exact List.mem_flatMap.mpr ⟨u, mem_blk hu, List.mem_map.mpr ⟨d, mem_blk hd, rfl⟩⟩
def dir (w : Word) : ZMod 6 := (S w).j
private lemma dir_cons (s : ℕ × ℕ) (w : Word) : dir (s :: w) = 3 + 5 * (s.2 : ZMod 6) + dir w := by
  rw [dir, S_cons]
  change ((3 + 5 * s.2 : ℕ) : ZMod 6) + _ = _
  push_cast
  rfl
private lemma dir_nil : dir [] = 0 := rfl
private lemma dir_append (v w : Word) : dir (v ++ w) = dir v + dir w := by
  rw [dir, S_append]; rfl
private lemma dir_blk (v f s n : ℕ) (b : Word) (h : b ∈ blkF v f s n) :
    dir b = 3 + 5 * (s : ZMod 6) + n := by
  have h6 : (6 : ZMod 6) = 0 := by decide
  induction f generalizing s n b with
  | zero => simp [blkF] at h
  | succ f ih =>
    rw [blkF] at h
    cases hn : (n == 0)
    · rw [hn, cond_false] at h
      obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
      rw [List.mem_range] at ha
      have hn0 : n ≠ 0 := by simpa using hn
      have es : ((s - (a + 1) : ℕ) : ZMod 6) = (s : ZMod 6) - ((a : ZMod 6) + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rcases List.mem_append.mp h with h | h
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        have en : ((n - 1 : ℕ) : ZMod 6) = (n : ZMod 6) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [dir_cons, dir_cons, ih _ _ _ hc, es, en]
        push_cast
        linear_combination (5 : ZMod 6) * h6
      · cases h2 : Nat.ble 2 n
        · rw [h2, cond_false] at h; simp at h
        rw [h2, cond_true] at h
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        have en : ((n - 2 : ℕ) : ZMod 6) = (n : ZMod 6) - 2 := by
          rw [Nat.cast_sub (Nat.ble_eq.mp h2)]; push_cast; rfl
        rw [dir_cons, dir_cons, ih _ _ _ hc, es, en]
        push_cast
        linear_combination (4 : ZMod 6) * h6
    · rw [hn, cond_true, List.mem_singleton] at h
      subst h
      have : n = 0 := by simpa using hn
      subst this
      rw [dir_cons, dir_nil]
      simp
private lemma blk2_spec {v g m : ℕ} {b : ℕ × Word × Word} (h : b ∈ blk2 v g m) :
    dir b.2.1 + dir b.2.2 = 5 * (g : ZMod 6) + b.1 := by
  have h6 : (6 : ZMod 6) = 0 := by decide
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
  obtain ⟨n₁, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨n₂, -, h⟩ := List.mem_flatMap.mp h
  obtain ⟨u, hu, h⟩ := List.mem_flatMap.mp h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at ha
  change dir u + dir d = 5 * (g : ZMod 6) + ((n₁ + n₂ : ℕ) : ZMod 6)
  rw [dir_blk _ _ _ _ _ hu, dir_blk _ _ _ _ _ hd, Nat.cast_sub (by omega : a + 1 ≤ g)]
  push_cast
  linear_combination h6
namespace PFam
variable (F : PFam)
private def dsum : ℕ → ℕ → ℕ
  | 0, v => F.dg v
  | f + 1, v => F.dg v + dsum f (v + 1)
private lemma dir_rcaps (N f v : ℕ) (t : ℕ × Word) (h : t ∈ F.rcaps N f v) :
    dir t.2 = 3 + 5 * (F.dsum f v : ZMod 6) + t.1 := by
  induction f generalizing v t with
  | zero =>
    obtain ⟨n, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    exact dir_blk _ _ _ _ _ (List.mem_of_mem_filter hb)
  | succ f ih =>
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
    change (bif F.ok (b.2.1 ++ (r.2 ++ b.2.2))
      then some (r.1 + b.1, b.2.1 ++ (r.2 ++ b.2.2)) else none) = some t at h
    cases hok : F.ok (b.2.1 ++ (r.2 ++ b.2.2))
    · rw [hok] at h; cases h
    · rw [hok] at h
      cases h
      change dir (b.2.1 ++ (r.2 ++ b.2.2)) =
        3 + 5 * ((F.dg v + F.dsum f (v + 1) : ℕ) : ZMod 6) + ((r.1 + b.1 : ℕ) : ZMod 6)
      rw [dir_append, dir_append, ih _ _ hr, add_left_comm, blk2_spec hb]
      push_cast
      ring
private lemma ok_tail (x : ℕ × ℕ) (w : Word) (h : F.ok (x :: w) = true) : F.ok w = true := by
  cases w with
  | nil => rfl
  | cons y w => simp only [ok, Bool.and_eq_true] at h; exact h.2
private lemma ok_right (v w : Word) (h : F.ok (v ++ w) = true) : F.ok w = true := by
  induction v with
  | nil => exact h
  | cons x v ih => exact ih (F.ok_tail x _ h)
private lemma ok_left (v w : Word) (h : F.ok (v ++ w) = true) : F.ok v = true := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    cases v with
    | nil => rfl
    | cons y v =>
      simp only [List.cons_append, ok, Bool.and_eq_true] at h ⊢
      refine ⟨?_, ih h.2⟩
      cases v with
      | nil => rfl
      | cons z v => exact h.1
private lemma mem_rcaps {N f v n : ℕ} {r : Word} (h : F.RCap v f n r) (hn : n ≤ N)
    (ok : F.ok r = true) : (n, r) ∈ F.rcaps N f v := by
  induction h with
  | @top v n b hb hm =>
    refine List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨mem_blk hb, ok⟩, rfl⟩
  | @step v f n s₁ s₂ n₁ n₂ r u d _ hu hd hs hm ih =>
    have okr : F.ok r = true := F.ok_left _ _ (F.ok_right u _ ok)
    refine List.mem_flatMap.mpr ⟨(n, r), ih (by omega) okr, ?_⟩
    refine List.mem_filterMap.mpr ⟨(n₁ + n₂, u, d), mem_blk2 hu hd hs (by omega), ?_⟩
    change (bif F.ok (u ++ (r ++ d)) then _ else _) = _
    rw [ok, cond_true]
private lemma lcaps_bound {N M v : ℕ} {r : ℕ × Word × Word} (h : r ∈ F.lcaps N v)
    (hM : r.1 ≤ M) : r ∈ F.lcaps M v := by
  induction v generalizing r with
  | zero =>
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    change n ≤ M at hM
    rw [List.mem_range] at hn
    exact List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b, hb, rfl⟩⟩
  | succ v ih =>
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
    change (bif F.ok (b.2.2 ++ s.2.1) && F.ok (s.2.2 ++ b.2.1)
      then some (s.1 + b.1, b.2.2 ++ s.2.1, s.2.2 ++ b.2.1) else none) = some r at h
    cases hok : F.ok (b.2.2 ++ s.2.1) && F.ok (s.2.2 ++ b.2.1)
    · rw [hok] at h; cases h
    rw [hok] at h
    cases h
    change s.1 + b.1 ≤ M at hM
    refine List.mem_flatMap.mpr ⟨s, ih hs (by omega), List.mem_filterMap.mpr ⟨b, ?_, ?_⟩⟩
    · obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨n₁, hn₁, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨n₂, hn₂, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨u, hu, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_range] at hn₁ hn₂
      change s.1 + (n₁ + n₂) ≤ M at hM
      refine List.mem_flatMap.mpr ⟨a, ha, List.mem_flatMap.mpr ⟨n₁, List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨n₂, List.mem_range.mpr (by omega),
          List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨d, hd, rfl⟩⟩⟩⟩⟩
    · change (bif F.ok (b.2.2 ++ s.2.1) && F.ok (s.2.2 ++ b.2.1) then _ else _) = _
      rw [hok, cond_true]
lemma split (N n₀ n₁ : ℕ) (r b : Word) (hr : F.RCap 1 (F.degs.length - 2) n₁ r)
    (hb : IsBlk 0 (F.dg 0) n₀ b) (hm : n₀ ≤ F.mx 0) (hN : n₀ + n₁ = N)
    (ok : F.ok (r ++ b) = true) (j : ℕ) (hj : j + 2 ≤ F.degs.length) :
    ∃ nl nr p m q, r ++ b = p ++ (m ++ q) ∧ (nl, q, p) ∈ F.lcaps N j ∧
      F.RCap (j + 1) (F.degs.length - 2 - j) nr m ∧ nl + nr = N := by
  induction j with
  | zero =>
    refine ⟨n₀, n₁, [], r, b, rfl, ?_, hr, hN⟩
    refine List.mem_flatMap.mpr ⟨n₀, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨mem_blk hb, F.ok_right r b ok⟩, rfl⟩
  | succ j ih =>
    obtain ⟨nl, nr, p, m, q, e, hl, hm, hsum⟩ := ih (by omega)
    rw [show F.degs.length - 2 - j = F.degs.length - 2 - (j + 1) + 1 by omega] at hm
    cases hm with
    | @step _ _ n s₁ s₂ m₁ m₂ r' u d hr' hu hd hs hle =>
      have e' : r ++ b = (p ++ u) ++ (r' ++ (d ++ q)) := by
        rw [e]; simp only [List.append_assoc]
      refine ⟨nl + (m₁ + m₂), n, p ++ u, r', d ++ q, e', ?_, hr', by omega⟩
      refine List.mem_flatMap.mpr ⟨_, hl, ?_⟩
      refine List.mem_filterMap.mpr ⟨(m₁ + m₂, u, d), mem_blk2 hu hd hs (by omega), ?_⟩
      rw [e'] at ok
      have okp : F.ok (p ++ u) = true := F.ok_left _ _ ok
      have okq : F.ok (d ++ q) = true := F.ok_right _ _ (F.ok_right _ _ ok)
      change (bif F.ok (d ++ q) && F.ok (p ++ u) then _ else _) = _
      rw [okp, okq]
      rfl
theorem mem_candsL (F : PFam) (hs : F.side = true) {u : Word} (h : F.Cap u) (ok : F.ok u = true)
    (hf : fits u = true) : ∃ l ≤ F.units, u ∈ F.candsL l F.mid := by
  simp only [side, Bool.and_eq_true, Nat.ble_eq] at hs
  have hc1 : 1 ≤ F.cut := hs.1.1.1.1.1.1.1
  have hc2 : F.cut + 2 ≤ F.degs.length := hs.1.1.1.1.1.1.2
  obtain ⟨n₀, n₁, r, b, hr, hb, hm, hN, rfl⟩ := h
  obtain ⟨nl, nr, p, m, q, e, hl, hrm, hsum⟩ :=
    F.split F.units n₀ n₁ r b hr hb hm hN ok (F.cut - 1) (by omega)
  refine ⟨nl, by omega, ?_⟩
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, hf⟩, ok⟩
  rw [show F.cut - 1 + 1 = F.cut by omega,
    show F.degs.length - 2 - (F.cut - 1) = F.degs.length - 2 - F.cut + 1 by omega] at hrm
  cases hrm with
  | @step _ _ n s₁ s₂ m₁ m₂ r' U D hr' hu hd hsd hle =>
    have hmid : (m₁ + m₂, U, D) ∈ F.mid := mem_blk2 hu hd hsd hle
    have okm : F.ok r' = true := by
      rw [e] at ok
      exact F.ok_left _ _ (F.ok_right U _ (F.ok_left _ _ (F.ok_right p _ ok)))
    have hR : (n, r') ∈ F.rcaps (F.units - nl) (F.degs.length - 2 - F.cut) (F.cut + 1) :=
      F.mem_rcaps hr' (by omega) okm
    have hclosed : S (q ++ p) * (S U * S r' * S D) = closed := by
      have h1 := S_of_fits hf
      rw [e, ← List.append_assoc] at h1
      have h2 := closed_rotate h1
      rw [← List.append_assoc, S_append (q ++ p)] at h2
      rwa [S_append U, S_append r', ← mul_assoc (S U)] at h2
    have hE : (nl, q, p) ∈ F.capE nl :=
      List.mem_filter.mpr ⟨F.lcaps_bound hl le_rfl, Nat.beq_refl _⟩
    have hL := ldata_mem F.units (F.capE nl) hE hclosed
    change (code (F.units - nl) (S U * S r' * S D), q, p) ∈
      PFam.ldata F.units (F.capE nl) at hL
    rw [show F.units - nl = m₁ + m₂ + n by omega] at hL
    have hK := table_bit _ hL
    have hsw := sweepD_mem (F.units - nl) (table (PFam.ldata F.units (F.capE nl)))
      (F.rcaps (F.units - nl) (F.degs.length - 2 - F.cut) (F.cut + 1)) F.mid
      (fun t ht t' ht' htt => by
        change dir t.2 = dir t'.2
        rw [F.dir_rcaps _ _ _ _ ht, F.dir_rcaps _ _ _ _ ht', htt])
      (b := (m₁ + m₂, U, D)) hmid (t := (n, r')) hR
      (show m₁ + m₂ + n = F.units - nl by omega) hK
    rw [e, ev_eq]
    exact mate_mem bitsM _ _ hsw hL
theorem candsL_split (F : PFam) {l : ℕ} {u : Word} (h : u ∈ F.candsL l F.mid) :
    ∃ i < F.mid.length, ∀ a n, a ≤ i → i < a + n → u ∈ F.candsL l ((F.mid.drop a).take n) := by
  obtain ⟨h, ok⟩ := List.mem_filter.mp h
  obtain ⟨h, hf⟩ := List.mem_filter.mp h
  rw [ev_eq] at h
  obtain ⟨c, w, q, p, hw, hl, rfl⟩ := of_mem_mate _ _ _ h
  obtain ⟨b, hb, hz⟩ := (mem_sweepD ..).mp hw
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  refine ⟨i, hi, fun a n ha hn => ?_⟩
  refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨?_, hf⟩, ok⟩
  rw [ev_eq]
  refine mate_mem bitsM _ _ ((mem_sweepD ..).mpr ⟨_, ?_, hz⟩) hl
  refine List.mem_iff_getElem.mpr ⟨i - a, ?_, ?_⟩
  · rw [List.length_take, List.length_drop]; omega
  · simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_cancel' ha]
end PFam
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
namespace PathGrow
lemma of_mem_growW {v u g : ℕ} {w w' : Word} (h : w' ∈ growW v u g w) :
    ∃ w₁ m w₂ a, w = w₁ ++ (v, m) :: w₂ ∧ 1 ≤ a ∧ a < m ∧
      w' = w₁ ++ (v, a) :: (u, g) :: (v, m - a) :: w₂ := by
  induction w generalizing w' with
  | nil => cases h
  | cons s w ih =>
    rcases List.mem_append.mp h with h | h
    · cases e : s.1 == v
      · rw [e] at h; cases h
      · rw [e] at h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        have hi := List.mem_range.mp hi
        have e' : s.1 = v := eq_of_beq e
        refine ⟨[], s.2, w, i + 1, ?_, by omega, by omega, rfl⟩
        rw [← e']; rfl
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      obtain ⟨w₁, m, w₂, a, h1, h2, h3, h4⟩ := ih hx
      exact ⟨s :: w₁, m, w₂, a, by rw [h1]; rfl, h2, h3, by rw [h4]; rfl⟩
lemma growW_append {v u g : ℕ} {w₁ w₂ w' : Word} (h : w' ∈ growW v u g (w₁ ++ w₂)) :
    (∃ x ∈ growW v u g w₁, w' = x ++ w₂) ∨ ∃ x ∈ growW v u g w₂, w' = w₁ ++ x := by
  induction w₁ generalizing w' with
  | nil => exact Or.inr ⟨w', h, rfl⟩
  | cons s w ih =>
    rcases List.mem_append.mp h with h | h
    · cases e : s.1 == v
      · rw [e] at h; cases h
      · rw [e] at h
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        refine Or.inl ⟨(v, i + 1) :: (u, g) :: (v, s.2 - (i + 1)) :: w, ?_, rfl⟩
        refine List.mem_append_left _ ?_
        rw [e]
        exact List.mem_map.mpr ⟨i, hi, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      rcases ih hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨s :: y, List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩), rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
lemma not_mem_growW {v u g : ℕ} {w w' : Word} (h : ∀ s ∈ w, s.1 ≠ v) : w' ∉ growW v u g w := by
  intro hw
  obtain ⟨w₁, m, w₂, a, h1, -⟩ := of_mem_growW hw
  exact h (v, m) (by rw [h1]; simp) rfl
lemma growAll_append (bad : ℕ → ℕ → Bool) (t₁ t₂ : List (ℕ × ℕ × ℕ)) (A : List Word) :
    growAll bad (t₁ ++ t₂) A = growAll bad t₂ (growAll bad t₁ A) := by
  induction t₁ generalizing A with
  | nil => rfl
  | cons a t ih => exact ih _
inductive PW (dg : ℕ → ℕ) : ℕ → ℕ → Word → Prop
  | top (v : ℕ) : PW dg v 0 [(v, dg v)]
  | step {v f a : ℕ} {r : Word} (ha : 0 < a) (hb : a < dg v) (hr : PW dg (v + 1) f r) :
      PW dg v (f + 1) ((v, a) :: (r ++ [(v, dg v - a)]))
lemma PW.label {dg : ℕ → ℕ} {v f : ℕ} {w : Word} (h : PW dg v f w) :
    ∀ s ∈ w, v ≤ s.1 ∧ s.1 ≤ v + f := by
  induction h with
  | top v =>
    intro s hs
    rw [List.mem_singleton.mp hs]
    exact ⟨le_rfl, Nat.le_add_right _ _⟩
  | step _ _ _ ih =>
    intro s hs
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | hs | rfl
    · exact ⟨le_rfl, Nat.le_add_right _ _⟩
    · have := ih s hs
      omega
    · exact ⟨le_rfl, Nat.le_add_right _ _⟩
lemma PW.pos {dg : ℕ → ℕ} {v f : ℕ} {w : Word} (h : PW dg v f w)
    (hd : ∀ i ≤ v + f, 0 < dg i) : ∀ s ∈ w, 0 < s.2 := by
  induction h with
  | top v =>
    intro s hs
    rw [List.mem_singleton.mp hs]
    exact hd _ (Nat.le_add_right _ _)
  | step ha hb _ ih =>
    intro s hs
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | hs | rfl
    · exact ha
    · exact ih (fun i hi => hd i (by omega)) s hs
    · exact Nat.sub_pos_of_lt hb
lemma PW.grow {dg : ℕ → ℕ} {v f : ℕ} {w w' : Word} (h : PW dg v f w)
    (hw : w' ∈ growW (v + f) (v + f + 1) (dg (v + f + 1)) w) : PW dg v (f + 1) w' := by
  induction h generalizing w' with
  | top v =>
    obtain ⟨w₁, m, w₂, a, h1, h2, h3, rfl⟩ := of_mem_growW hw
    match w₁, h1 with
    | [], h1 =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨-, rfl⟩, rfl⟩ := h1
      exact PW.step (by omega) h3 (PW.top _)
    | [_], h1 => simp at h1
    | _ :: _ :: _, h1 => simp at h1
  | @step v f a r ha hb hr ih =>
    have e : v + (f + 1) = v + 1 + f := by omega
    rw [e] at hw
    have hne : v ≠ v + 1 + f := by omega
    rw [← List.singleton_append] at hw
    rcases growW_append hw with ⟨x, hx, -⟩ | ⟨x, hx, rfl⟩
    · exact absurd hx (not_mem_growW (by simpa using hne))
    rcases growW_append hx with ⟨y, hy, rfl⟩ | ⟨y, hy, -⟩
    · exact PW.step ha hb (ih hy)
    · exact absurd hy (not_mem_growW (by simpa using hne))
lemma isBlk_grow {v' v g s n : ℕ} {b w' : Word} (h : IsBlk v' s n b) (hv : v < 20)
    (hg : g = 4 ∨ g = 5) (hw : w' ∈ growW v (20 + g) g b) :
    v' = v ∧ IsBlk v' s (n + (6 - g)) w' := by
  have key : ∀ {a s n : ℕ} {b : Word}, 0 < a → IsBlk v s n b →
      IsBlk v (a + s) (n + (6 - g)) ((v, a) :: (20 + g, g) :: b) := by
    intro a s n b ha hb
    rcases hg with rfl | rfl
    · exact IsBlk.four ha hb
    · exact IsBlk.five ha hb
  have split : ∀ {a s n x : ℕ} {b w' : Word}, x = 24 ∨ x = 25 → IsBlk v' s n b →
      (∀ w', w' ∈ growW v (20 + g) g b → v' = v ∧ IsBlk v' s (n + (6 - g)) w') →
      w' ∈ growW v (20 + g) g ((v', a) :: (x, x - 20) :: b) →
      (v' = v ∧ ∃ c, 1 ≤ c ∧ c < a ∧
        w' = (v, c) :: (20 + g, g) :: (v, a - c) :: (x, x - 20) :: b) ∨
      (v' = v ∧ ∃ y, IsBlk v' s (n + (6 - g)) y ∧ w' = (v', a) :: (x, x - 20) :: y) := by
    intro a s n x b w' hx hb ih hw
    rw [← List.singleton_append] at hw
    rcases growW_append hw with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · obtain ⟨w₁, m, w₂, c, h1, h2, h3, rfl⟩ := of_mem_growW hy
      match w₁, h1 with
      | [], h1 =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h1
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
        exact Or.inl ⟨rfl, c, h2, h3, rfl⟩
      | [_], h1 => simp at h1
      | _ :: _ :: _, h1 => simp at h1
    · rw [← List.singleton_append] at hy
      rcases growW_append hy with ⟨z, hz, -⟩ | ⟨z, hz, rfl⟩
      · have hne : x ≠ v := by omega
        exact absurd hz (not_mem_growW (by simpa using hne))
      · exact Or.inr ⟨(ih z hz).1, z, (ih z hz).2, rfl⟩
  induction h generalizing w' with
  | one hs =>
    obtain ⟨w₁, m, w₂, a, h1, h2, h3, rfl⟩ := of_mem_growW hw
    match w₁, h1 with
    | [], h1 =>
      simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      refine ⟨rfl, ?_⟩
      have := key (by omega : 0 < a) (IsBlk.one (v := v') (Nat.sub_pos_of_lt h3))
      rwa [Nat.add_sub_cancel' h3.le] at this
    | [_], h1 => simp at h1
    | _ :: _ :: _, h1 => simp at h1
  | @five a s n b ha hb ih =>
    rcases split (x := 25) (Or.inr rfl) hb (fun w' h => ih h) hw with
      ⟨rfl, c, h1, h2, rfl⟩ | ⟨e, y, hy, rfl⟩
    · refine ⟨rfl, ?_⟩
      have := key (by omega : 0 < c) (IsBlk.five (Nat.sub_pos_of_lt h2) hb)
      rwa [show c + (a - c + s) = a + s by omega] at this
    · refine ⟨e, ?_⟩
      rw [show n + 1 + (6 - g) = n + (6 - g) + 1 by omega]
      exact IsBlk.five ha hy
  | @four a s n b ha hb ih =>
    rcases split (x := 24) (Or.inl rfl) hb (fun w' h => ih h) hw with
      ⟨rfl, c, h1, h2, rfl⟩ | ⟨e, y, hy, rfl⟩
    · refine ⟨rfl, ?_⟩
      have := key (by omega : 0 < c) (IsBlk.four (Nat.sub_pos_of_lt h2) hb)
      rwa [show c + (a - c + s) = a + s by omega] at this
    · refine ⟨e, ?_⟩
      rw [show n + 2 + (6 - g) = n + (6 - g) + 2 by omega]
      exact IsBlk.four ha hy
structure Slot where
  v : ℕ
  s : ℕ
  n : ℕ
  b : Word
def Blocks (L : List Slot) : Prop := ∀ t ∈ L, IsBlk t.v t.s t.n t.b
def wd (L : List Slot) : Word := (L.map Slot.b).flatten
def skel (L : List Slot) : Word := L.map fun t => (t.v, t.s)
def wt (φ : ℕ → ℕ) (L : List Slot) : ℕ := (L.map fun t => φ t.v * t.n).sum
lemma slots_grow {v g : ℕ} (hv : v < 20) (hg : g = 4 ∨ g = 5) (L : List Slot) (hL : Blocks L)
    {w' : Word} (hw : w' ∈ growW v (20 + g) g (wd L)) :
    ∃ L', Blocks L' ∧ wd L' = w' ∧ skel L' = skel L ∧
      ∀ φ, wt φ L' = wt φ L + φ v * (6 - g) := by
  induction L generalizing w' with
  | nil => exact absurd hw (by simp [wd, growW])
  | cons t L ih =>
    have ht := hL t List.mem_cons_self
    have hL' : Blocks L := fun t ht => hL t (List.mem_cons_of_mem _ ht)
    change w' ∈ growW v (20 + g) g (t.b ++ wd L) at hw
    rcases growW_append hw with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · obtain ⟨e, h⟩ := isBlk_grow ht hv hg hx
      refine ⟨⟨t.v, t.s, t.n + (6 - g), x⟩ :: L, ?_, rfl, rfl, fun φ => ?_⟩
      · intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact h
        · exact hL' t' ht'
      · simp only [wt, List.map_cons, List.sum_cons, e, mul_add]
        omega
    · obtain ⟨L', h1, h2, h3, h4⟩ := ih hL' hx
      refine ⟨t :: L', ?_, ?_, ?_, fun φ => ?_⟩
      · intro t' ht'
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact ht
        · exact h1 t' ht'
      · change t.b ++ wd L' = _
        rw [h2]
      · exact congrArg ((t.v, t.s) :: ·) h3
      · have := h4 φ
        simp only [wt, List.map_cons, List.sum_cons] at this ⊢
        omega
def ofWord (w : Word) : List Slot := w.map fun s => ⟨s.1, s.2, 0, [s]⟩
lemma ofWord_spec (w : Word) (h : ∀ s ∈ w, 0 < s.2) :
    Blocks (ofWord w) ∧ wd (ofWord w) = w ∧ skel (ofWord w) = w ∧ ∀ φ, wt φ (ofWord w) = 0 := by
  refine ⟨fun t ht => ?_, ?_, ?_, fun φ => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact IsBlk.one (h s hs)
  · simp only [wd, ofWord, List.map_map]
    exact List.flatMap_singleton' w
  · simp [skel, ofWord, List.map_map, Function.comp_def]
  · simp [wt, ofWord, List.map_map, Function.comp_def]
lemma rcap (F : PFam) {v f : ℕ} {p : Word} (h : PW F.dg v f p) (L : List Slot) (hL : Blocks L)
    (hs : skel L = p) (hm : ∀ x, wt (fun y => if y = x then 1 else 0) L ≤ F.mx x) :
    F.RCap v f (wt (fun _ => 1) L) (wd L) := by
  induction h generalizing L with
  | top v =>
    match L, hs with
    | [t], hs =>
      simp only [skel, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq,
        and_true] at hs
      have ht := hL t List.mem_cons_self
      have := hm v
      rw [hs.1, hs.2] at ht
      simp only [wt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hs.1, if_pos,
        one_mul, add_zero] at this
      have e1 : wt (fun _ => 1) [t] = t.n := by simp [wt]
      have e2 : wd [t] = t.b := by simp [wd]
      rw [e1, e2]
      exact PFam.RCap.top ht this
    | [], hs => simp [skel] at hs
    | _ :: _ :: _, hs => simp [skel] at hs
  | @step v f a r ha hb hr ih =>
    obtain ⟨t₁, L₁, rfl, h1, h2⟩ := List.map_eq_cons_iff.mp hs
    obtain ⟨M, N, rfl, h3, h4⟩ := List.map_eq_append_iff.mp h2
    obtain ⟨t₂, rfl, h5⟩ := List.map_eq_singleton_iff.mp h4
    rw [Prod.mk.injEq] at h1 h5
    have b1 := hL t₁ List.mem_cons_self
    have b2 := hL t₂ (by simp)
    rw [h1.1, h1.2] at b1
    rw [h5.1, h5.2] at b2
    have hw : ∀ φ : ℕ → ℕ, wt φ (t₁ :: (M ++ [t₂])) =
        wt φ M + (φ v * t₁.n + φ v * t₂.n) := fun φ => by
      simp only [wt, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
        List.sum_append, List.sum_nil, h1.1, h5.1]
      omega
    have r' := ih M (fun t ht => hL t (by simp [ht])) h3 fun x => by
      have := hm x
      rw [hw] at this
      omega
    have hv := hm v
    rw [hw] at hv
    simp only [if_pos, one_mul] at hv
    rw [hw, one_mul, one_mul]
    have e : wd (t₁ :: (M ++ [t₂])) = t₁.b ++ (wd M ++ t₂.b) := by simp [wd]
    rw [e]
    exact PFam.RCap.step r' b1 b2 (by omega) (by omega)
variable (k : ℕ)
def hl : ℕ → Word → List (ℕ × ℕ × ℕ)
  | _, [] => []
  | h, s :: w => if k ≤ s.1 then (h, s.1, s.2) :: hl h w else hl s.1 w
def st : ℕ → Word → ℕ
  | h, [] => h
  | h, s :: w => st (if k ≤ s.1 then h else s.1) w
def Gd : ℕ → Word → Prop
  | _, [] => True
  | h, s :: w => if k ≤ s.1 then w.head?.map Prod.fst = some h ∧ Gd h w else Gd s.1 w
lemma hl_append (h : ℕ) (w₁ w₂ : Word) :
    hl k h (w₁ ++ w₂) = hl k h w₁ ++ hl k (st k h w₁) w₂ := by
  induction w₁ generalizing h with
  | nil => rfl
  | cons s w ih =>
    by_cases c : k ≤ s.1
    · simp only [List.cons_append, hl, st, if_pos c, ih]
    · simp only [List.cons_append, hl, st, if_neg c, ih]
lemma Gd.suffix {h : ℕ} {w₁ w₂ : Word} (g : Gd k h (w₁ ++ w₂)) : Gd k (st k h w₁) w₂ := by
  induction w₁ generalizing h with
  | nil => exact g
  | cons s w ih =>
    by_cases c : k ≤ s.1
    · simp only [List.cons_append, Gd, st, if_pos c] at g ⊢
      exact ih g.2
    · simp only [List.cons_append, Gd, st, if_neg c] at g ⊢
      exact ih g
lemma hl_split {v u m a g : ℕ} (hv : v < k) (hu : k ≤ u) (h : ℕ) (w₁ w₂ : Word) :
    (hl k h (w₁ ++ (v, a) :: (u, g) :: (v, m - a) :: w₂)).Perm
      ((v, u, g) :: hl k h (w₁ ++ (v, m) :: w₂)) := by
  have hv' : ¬ k ≤ v := not_le.mpr hv
  induction w₁ generalizing h with
  | nil => simp only [List.nil_append, hl, if_neg hv', if_pos hu]; exact List.Perm.refl _
  | cons s w ih =>
    by_cases c : k ≤ s.1
    · simp only [List.cons_append, hl, if_pos c]
      exact ((ih h).cons _).trans (List.Perm.swap _ _ _)
    · simp only [List.cons_append, hl, if_neg c]
      exact ih _
lemma gd_split {v u m a g : ℕ} (hv : v < k) (hu : k ≤ u) (h : ℕ) (w₁ w₂ : Word)
    (G : Gd k h (w₁ ++ (v, m) :: w₂)) :
    Gd k h (w₁ ++ (v, a) :: (u, g) :: (v, m - a) :: w₂) := by
  have hv' : ¬ k ≤ v := not_le.mpr hv
  induction w₁ generalizing h with
  | nil =>
    simp only [List.nil_append, Gd, if_neg hv', if_pos hu] at G ⊢
    exact ⟨rfl, G⟩
  | cons s w ih =>
    by_cases c : k ≤ s.1
    · simp only [List.cons_append, Gd, if_pos c] at G ⊢
      refine ⟨?_, ih h G.2⟩
      rw [← G.1]
      cases w <;> rfl
    · simp only [List.cons_append, Gd, if_neg c] at G ⊢
      exact ih _ G
lemma hl_path (h : ℕ) (w : Word) (hw : ∀ s ∈ w, s.1 < k) : hl k h w = [] ∧ Gd k h w := by
  induction w generalizing h with
  | nil => exact ⟨rfl, trivial⟩
  | cons s w ih =>
    have c : ¬ k ≤ s.1 := not_le.mpr (hw s List.mem_cons_self)
    simp only [hl, Gd, if_neg c]
    exact ih _ fun s hs => hw s (List.mem_cons_of_mem _ hs)
lemma mem_hl {h : ℕ} {w : Word} {s : ℕ × ℕ} (hs : s ∈ w) (c : k ≤ s.1) :
    ∃ v, (v, s.1, s.2) ∈ hl k h w := by
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hs
  refine ⟨st k h w₁, ?_⟩
  rw [hl_append]
  refine List.mem_append_right _ ?_
  simp [hl, if_pos c]
def lf (s : ℕ × ℕ) : ℕ × ℕ := if k ≤ s.1 then (20 + s.2, s.2) else s
lemma lf_snd (s : ℕ × ℕ) : (lf k s).2 = s.2 := by
  unfold lf; split <;> rfl
lemma lf_path {s : ℕ × ℕ} (h : s.1 < k) : lf k s = s := if_neg (not_le.mpr h)
lemma map_lf_grow {v u g : ℕ} {w w' : Word} (hv : v < k) (hu : k ≤ u)
    (h : w' ∈ growW v u g w) : w'.map (lf k) ∈ growW v (20 + g) g (w.map (lf k)) := by
  obtain ⟨w₁, m, w₂, a, rfl, h1, h2, rfl⟩ := of_mem_growW h
  have e : ∀ x, lf k (v, x) = (v, x) := fun x => lf_path k hv
  have e' : lf k (u, g) = (20 + g, g) := if_pos hu
  simp only [List.map_append, List.map_cons, e, e']
  exact mem_growW v (20 + g) g h1 h2 _ _
lemma leaves (hk : k ≤ 20) (bad : ℕ → ℕ → Bool) (p : Word) (adds done : List (ℕ × ℕ × ℕ))
    (ha : ∀ a ∈ adds, a.1 < k ∧ k ≤ a.2.1 ∧ (a.2.2 = 4 ∨ a.2.2 = 5)) (A : List Word)
    (hA : ∀ w ∈ A, (∃ L, Blocks L ∧ wd L = w.map (lf k) ∧ skel L = p ∧
      ∀ φ, wt φ L = (done.map fun a => φ a.1 * (6 - a.2.2)).sum) ∧
      (hl k 0 w).Perm done ∧ Gd k 0 w)
    {w : Word} (hw : w ∈ growAll bad adds A) :
    (∃ L, Blocks L ∧ wd L = w.map (lf k) ∧ skel L = p ∧
      ∀ φ, wt φ L = ((done ++ adds).map fun a => φ a.1 * (6 - a.2.2)).sum) ∧
      (hl k 0 w).Perm (done ++ adds) ∧ Gd k 0 w := by
  induction adds generalizing A done with
  | nil =>
    rw [List.append_nil]
    exact hA w hw
  | cons a t ih =>
    obtain ⟨v, u, g⟩ := a
    obtain ⟨hv, hu, hg⟩ := ha _ List.mem_cons_self
    change v < k at hv
    change k ≤ u at hu
    change g = 4 ∨ g = 5 at hg
    have := ih (done ++ [(v, u, g)]) (fun a h => ha a (List.mem_cons_of_mem _ h))
      ((A.flatMap (growW v u g)).filter (sharp bad)) (fun x hx => ?_) hw
    · simpa only [List.append_assoc, List.singleton_append] using this
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp (List.mem_filter.mp hx).1
    obtain ⟨⟨L, h1, h2, h3, h4⟩, h5, h6⟩ := hA y hy
    have hx' := map_lf_grow k hv hu hx
    rw [← h2] at hx'
    obtain ⟨L', i1, i2, i3, i4⟩ := slots_grow (lt_of_lt_of_le hv hk) hg L h1 hx'
    obtain ⟨w₁, m, w₂, c, rfl, -, -, rfl⟩ := of_mem_growW hx
    refine ⟨⟨L', i1, i2, i3.trans h3, fun φ => ?_⟩, ?_, gd_split k hv hu 0 w₁ w₂ h6⟩
    · rw [i4, h4]
      simp
    · exact (hl_split k hv hu 0 w₁ w₂).trans
        ((h5.cons _).trans (List.perm_append_singleton _ _).symm)
lemma path (dg : ℕ → ℕ) (bad : ℕ → ℕ → Bool) (j : ℕ) {w : Word}
    (hw : w ∈ growAll bad ((List.range j).map fun i => (i + 1, i + 2, dg (i + 2)))
      [root 0 1 (dg 0) (dg 1)]) :
    ∃ p, w = p ++ [(0, dg 0)] ∧ PW dg 1 j p := by
  induction j generalizing w with
  | zero =>
    rw [List.mem_singleton.mp hw]
    exact ⟨_, rfl, PW.top 1⟩
  | succ j ih =>
    rw [List.range_succ, List.map_append, growAll_append] at hw
    obtain ⟨y, hy, hx⟩ := List.mem_flatMap.mp (List.mem_filter.mp hw).1
    obtain ⟨p, rfl, hp⟩ := ih hy
    rcases growW_append hx with ⟨x, h1, rfl⟩ | ⟨x, h1, -⟩
    · refine ⟨x, rfl, ?_⟩
      have e1 : 1 + j = j + 1 := by omega
      exact hp.grow (by rw [e1]; exact h1)
    · exact absurd h1 (not_mem_growW (by simp))
lemma mem_labs_iff {L : List ℕ} {t : List (ℕ × ℕ × ℕ)} {x : ℕ} :
    x ∈ labs L t ↔ x ∈ L ∨ x ∈ t.map fun a => a.2.1 := by
  induction t generalizing L with
  | nil => simp [labs]
  | cons a t ih =>
    change x ∈ labs (a.2.1 :: L) t ↔ _
    rw [ih, List.mem_cons, List.map_cons, List.mem_cons]
    tauto
section
variable {V D : Type*} {T : DartTriangulation V D} {nm : ℕ → V}
lemma grows_append {L : List ℕ} {t₁ t₂ : List (ℕ × ℕ × ℕ)} (h₁ : Grows T nm L t₁)
    (h₂ : Grows T nm (labs L t₁) t₂) : Grows T nm L (t₁ ++ t₂) := by
  induction t₁ generalizing L with
  | nil => exact h₂
  | cons a t ih =>
    obtain ⟨c1, c2, c3, c4, c5⟩ := h₁
    exact ⟨c1, c2, c3, c4, ih c5 h₂⟩
lemma grows_leaves (L : List ℕ) (t : List (ℕ × ℕ × ℕ))
    (h : ∀ a ∈ t, a.1 ∈ L ∧ a.2.1 ∉ L ∧ T.Adj (nm a.1) (nm a.2.1) ∧ T.deg (nm a.2.1) = a.2.2)
    (hn : (t.map fun a => a.2.1).Nodup) : Grows T nm L t := by
  induction t generalizing L with
  | nil => trivial
  | cons a t ih =>
    obtain ⟨c1, c2, c3, c4⟩ := h a List.mem_cons_self
    rw [List.map_cons, List.nodup_cons] at hn
    refine ⟨c1, c2, c3, c4, ih _ (fun b hb => ?_) hn.2⟩
    obtain ⟨d1, d2, d3, d4⟩ := h b (List.mem_cons_of_mem _ hb)
    refine ⟨List.mem_cons_of_mem _ d1, ?_, d3, d4⟩
    rw [List.mem_cons, not_or]
    exact ⟨fun e => hn.1 (List.mem_map.mpr ⟨b, hb, e⟩), d2⟩
variable (σ : ℕ → ℕ)
def relab (w : Word) : Word := w.map fun s => (σ s.1, s.2)
lemma wend_relab (d : D) (w : Word) : wend T d (relab σ w) = wend T d w := by
  induction w generalizing d with
  | nil => rfl
  | cons s w ih => exact ih _
lemma wdarts_relab (d : D) (w : Word) : wdarts T d (relab σ w) = wdarts T d w := by
  induction w generalizing d with
  | nil => rfl
  | cons s w ih => exact congrArg (d :: ·) (ih _)
lemma wcor_relab (d : D) (w : Word) :
    wcor T d (relab σ w) = (wcor T d w).map fun c => (σ c.1, c.2) := by
  induction w generalizing d with
  | nil => rfl
  | cons s w ih =>
    change _ ++ wcor T (crn T d s.2) (relab σ w) = List.map _ (_ ++ _)
    rw [ih, List.map_append, List.map_map]
    rfl
lemma contour_relab {nm' : ℕ → V} {d : D} {w : Word} (C : Contour T nm d w)
    (h : ∀ s ∈ w, nm' (σ s.1) = nm s.1) : Contour T nm' d (relab σ w) := by
  have e : (wcor T d (relab σ w)).map Prod.snd = (wcor T d w).map Prod.snd := by
    rw [wcor_relab, List.map_map]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wend_relab]; exact C.close
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact C.pos t ht
  · intro c hc
    rw [wcor_relab] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨s, hs, e'⟩ := wcor_label hc'
    change T.tail c'.2 = nm' (σ c'.1)
    rw [← e', h s hs, e']
    exact C.lab c' hc'
  · rintro c ⟨s, hs, hc⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    rw [e]
    exact C.cover c ⟨t, ht, hc.trans (h t ht)⟩
  · rw [e]; exact C.nodup
  · rw [wdarts_relab]; exact C.symm
end
lemma fits_congr (w w' : Word) (h : w.map Prod.snd = w'.map Prod.snd) : fits w = fits w' := by
  have key : ∀ (w w' : Word) j x y a, w.map Prod.snd = w'.map Prod.snd →
      fitsAux j x y a w = fitsAux j x y a w' := by
    intro w
    induction w with
    | nil =>
      intro w' j x y a h
      rw [List.map_nil] at h
      rw [List.map_eq_nil_iff.mp h.symm]
    | cons s w ih =>
      intro w' j x y a h
      cases w' with
      | nil => simp at h
      | cons s' w' =>
        rw [List.map_cons, List.map_cons, List.cons.injEq] at h
        simp only [fitsAux, h.1]
        exact ih _ _ _ _ _ h.2
  exact key w w' 0 0 0 0 h
lemma ok_of (F : PFam) (w : Word)
    (h : ∀ pre x y z post, w = pre ++ x :: y :: z :: post → y.2 = 1 →
      F.clash x.1 y.1 z.1 = false) : F.ok w = true := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have ih := ih fun pre x' y z post e => h (x :: pre) x' y z post (by rw [e]; rfl)
    match w, ih, h with
    | [], _, _ => rfl
    | [y], ih, _ => exact ih
    | y :: z :: w, ih, h =>
      change (!(y.2 == 1 && F.clash x.1 y.1 z.1) && F.ok (y :: z :: w)) = true
      rw [ih, Bool.and_true, Bool.not_eq_true', Bool.and_eq_false_iff]
      by_cases c : y.2 = 1
      · exact Or.inr (h [] x y z w rfl c)
      · exact Or.inl (beq_eq_false_iff_ne.mpr c)
def sg (lv : List ℕ) (x : ℕ) : ℕ := if k ≤ x then k + lv.idxOf x else x
lemma numbered (F : PFam) (hk : k ≤ 20) (lv : List ℕ) (hnd : lv.Nodup) (w : Word) (h i : ℕ)
    (pre : List ℕ) (hi : pre.length = i)
    (hlv : lv = pre ++ (hl k h w).map fun a => a.2.1)
    (hp : ∀ s ∈ w, k ≤ s.1 → s.2 = 4 ∨ s.2 = 5) :
    PFam.canon (k + i) (w.map (lf k)) = relab (sg k lv) w ∧
      F.leafBad h (k + i) (w.map (lf k)) =
        (hl k h w).flatMap (fun a => (F.before a.1).map fun x => (sg k lv a.2.1, x)) ∧
      PFam.leafDs (k + i) (w.map (lf k)) = (hl k h w).map fun a => (sg k lv a.2.1, a.2.2) := by
  induction w generalizing h i pre with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons s w ih =>
    have hp' : ∀ s ∈ w, k ≤ s.1 → s.2 = 4 ∨ s.2 = 5 := fun s hs =>
      hp s (List.mem_cons_of_mem _ hs)
    by_cases c : k ≤ s.1
    · have e : lf k s = (20 + s.2, s.2) := if_pos c
      have b : Nat.ble 20 (20 + s.2) = true := Nat.ble_eq.mpr (Nat.le_add_right _ _)
      simp only [hl, if_pos c, List.map_cons] at hlv
      have hx : sg k lv s.1 = k + i := by
        have hn : s.1 ∉ pre := by
          rw [hlv] at hnd
          exact fun h => List.disjoint_of_nodup_append hnd h List.mem_cons_self
        rw [sg, if_pos c, hlv, List.idxOf_append_of_notMem hn, List.idxOf_cons_self, hi, add_zero]
      obtain ⟨i1, i2, i3⟩ := ih h (i + 1) (pre ++ [s.1]) (by simp [hi]) (by rw [hlv]; simp) hp'
      rw [← add_assoc] at i1 i2 i3
      refine ⟨?_, ?_, ?_⟩
      · change PFam.canon _ (lf k s :: w.map (lf k)) = (sg k lv s.1, s.2) :: relab (sg k lv) w
        rw [e, hx]
        simp only [PFam.canon, b, cond_true, i1]
      · simp only [List.map_cons, e, PFam.leafBad, b, cond_true, hl, if_pos c,
          List.flatMap_cons, hx, i2]
      · simp only [List.map_cons, e, PFam.leafDs, b, cond_true, hl, if_pos c, hx, i3]
    · have e : lf k s = s := if_neg c
      have b : Nat.ble 20 s.1 = false := by
        rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
      simp only [hl, if_neg c] at hlv
      obtain ⟨i1, i2, i3⟩ := ih s.1 i pre hi hlv hp'
      refine ⟨?_, ?_, ?_⟩
      · change PFam.canon _ (lf k s :: w.map (lf k)) = (sg k lv s.1, s.2) :: relab (sg k lv) w
        have hx : sg k lv s.1 = s.1 := if_neg c
        rw [e, hx]
        simp only [PFam.canon, b, cond_false, i1]
      · simp only [List.map_cons, e, PFam.leafBad, b, cond_false, hl, if_neg c, i2]
      · simp only [List.map_cons, e, PFam.leafDs, b, cond_false, hl, if_neg c, i3]
end PathGrow
namespace PFam.In
open PathGrow
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
theorem exists_contour {F : PFam} {nm₀ : ℕ → V} (S : Surf P) (hT : Counts P.tri)
    (hs : F.side = true) (I : F.In P nm₀) :
    ∃ (u : Word) (nm : ℕ → V) (d : D), F.Cap u ∧ F.ok u = true ∧ fits u = true ∧
      Contour P.tri nm d (F.wordOf u) ∧
      (∀ l, ∃ φ, Dev P.tri (wdarts P.tri d (F.wordOf u)).toFinset φ ∧ φ d = l) ∧
      (∀ i < F.degs.length, nm i = nm₀ i) ∧
      (∀ s ∈ F.wordOf u, ∀ t ∈ F.wordOf u, nm s.1 = nm t.1 → s.1 = t.1) ∧
      (∀ s ∈ F.wordOf u, s.1 < F.degs.length + F.units) ∧
      (∀ v, (∀ s ∈ F.wordOf u, v ≠ nm s.1) → P.tri.deg v = 6) ∧
      (∀ p ∈ F.badOf u, ¬ P.tri.Adj (nm p.1) (nm p.2)) ∧
      ((F.dsOf u).map Prod.fst).Nodup ∧
      (∀ x, x ∈ (F.dsOf u).map Prod.fst ↔ ∃ s ∈ F.wordOf u, s.1 = x) ∧
      (∀ p ∈ F.dsOf u, P.tri.deg (nm p.1) = p.2) := by
  classical
  simp only [PFam.side, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩ := hs
  set k := F.degs.length with hk
  have k3 : 3 ≤ k := by omega
  have k20 : k ≤ 20 := by omega
  have dg4 : ∀ i < k, 4 ≤ F.dg i := fun i hi => by
    have hi' : i < F.degs.length := hi
    rw [PFam.dg, List.getD_eq_getElem _ _ hi']
    exact s5 _ (List.getElem_mem hi')
  have host_lt : ∀ h ∈ F.host.map Prod.fst, h < k := fun h hh =>
    Nat.le_of_ble_eq_true (s6 h hh)
  have h4 : ∀ v, 4 ≤ P.tri.deg v := (toPlaneMap P).min_deg_four
  have h0 : 0 < k := by omega
  have h1k : 1 < k := by omega
  let A : Finset V := (Finset.range k).image nm₀
  have hA : ∀ v, v ∉ A ↔ ∀ i < k, v ≠ nm₀ i := fun v => by
    simp only [A, Finset.mem_image, Finset.mem_range, not_exists, not_and, ne_comm]
  let N : Finset V := (toPlaneMap P).coreV.filter fun v => v ∉ A ∧ P.tri.deg v < 6
  have memN : ∀ v, v ∈ N ↔ v ∉ A ∧ P.tri.deg v < 6 := fun v => by
    refine Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra hc
    have : (P.tri.deg v : ℤ) - 6 = 0 := P.ext.regular_outside_core v hc
    have := h.2
    omega
  have hsumN : ∑ v ∈ N, (6 - P.tri.deg v) = F.units := by
    have hdisj : Disjoint A N := Finset.disjoint_left.mpr fun v hv hn => ((memN v).mp hn).1 hv
    have hreg : ∀ v, v ∉ A ∪ N → P.tri.deg v = 6 := fun v hv => by
      rw [Finset.mem_union, not_or] at hv
      have h1 := I.le_six v ((hA v).mp hv.1)
      have h2 : ¬ P.tri.deg v < 6 := fun h => hv.2 ((memN v).mpr ⟨hv.1, h⟩)
      omega
    have h0 : ∑ v ∈ A ∪ N, ((P.tri.deg v : ℤ) - 6) = 0 := by
      have := sum_core (P := P) (A ∪ N) (fun _ => 1) hreg
      simp only [one_mul] at this
      rw [← this]
      exact P.ext.sum_defect_zero
    have hsA : ∑ v ∈ A, ((P.tri.deg v : ℤ) - 6) = (F.degs.sum : ℤ) - 6 * k := by
      rw [Finset.sum_image (fun i hi j hj h =>
        I.inj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h)]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range]
      have e : ∑ i ∈ Finset.range k, P.tri.deg (nm₀ i) = F.degs.sum := by
        rw [Finset.sum_congr rfl fun i hi => I.deg i (Finset.mem_range.mp hi),
          ← Fin.sum_univ_getElem,
          ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ => List.getD_eq_getElem _ _ i.2
      rw [← e]
      push_cast
      ring
    have hsN : ∑ v ∈ N, ((P.tri.deg v : ℤ) - 6) = -((∑ v ∈ N, (6 - P.tri.deg v) : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := ((memN v).mp hv).2
      omega
    rw [Finset.sum_union hdisj, hsA, hsN] at h0
    have : F.units = F.degs.sum - 6 * k := rfl
    omega
  let hostOf : V → ℕ := fun v =>
    ((F.host.find? fun p => decide (P.tri.Adj (nm₀ p.1) v)).map Prod.fst).getD 0
  have host_spec : ∀ v ∈ N, ∃ p ∈ F.host, hostOf v = p.1 ∧ P.tri.Adj (nm₀ p.1) v ∧
      ∀ h ∈ F.before p.1, ¬ P.tri.Adj (nm₀ h) v := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := (memN v).mp hv
    obtain ⟨q, hq, hadj⟩ := I.hang v ((hA v).mp hv1) hv2
    cases e : F.host.find? fun p => decide (P.tri.Adj (nm₀ p.1) v) with
    | none => exact absurd (decide_eq_true hadj) (List.find?_eq_none.mp e q hq)
    | some p =>
      obtain ⟨hp, as, bs, hl', has⟩ := List.find?_eq_some_iff_append.mp e
      refine ⟨p, by rw [hl']; simp, by simp [hostOf, e], of_decide_eq_true hp, fun h hh => ?_⟩
      have hn : p.1 ∉ as.map Prod.fst := by
        have := s7
        rw [hl', List.map_append, List.map_cons] at this
        exact fun h => List.disjoint_of_nodup_append this h List.mem_cons_self
      have hb : F.before p.1 = as.map Prod.fst := by
        rw [PFam.before, hl', List.map_append, List.map_cons, List.takeWhile_append_of_pos,
          List.takeWhile_cons_of_neg (by simp), List.append_nil]
        intro x hx
        exact bne_iff_ne.mpr fun e => hn (e ▸ hx)
      rw [hb] at hh
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hh
      simpa using has q hq
  set ls := N.toList with hls
  set n := ls.length with hn
  have v0 : V := nm₀ 0
  let nm₁ : ℕ → V := fun x => if x < k then nm₀ x else ls.getD (x - k) v0
  have nm₁_path : ∀ x < k, nm₁ x = nm₀ x := fun x hx => if_pos hx
  have nm₁_leaf : ∀ j (hj : j < n), nm₁ (k + j) = ls[j] := fun j hj => by
    simp only [nm₁, if_neg (show ¬ k + j < k by omega), Nat.add_sub_cancel_left]
    exact List.getD_eq_getElem _ _ hj
  have lsN : ∀ j (hj : j < n), ls[j] ∈ N := fun j hj =>
    Finset.mem_toList.mp (List.getElem_mem hj)
  let ladds : List (ℕ × ℕ × ℕ) := (List.range n).map fun j =>
    (hostOf (ls.getD j v0), k + j, P.tri.deg (ls.getD j v0))
  have mem_ladds : ∀ a ∈ ladds, ∃ j, ∃ hj : j < n,
      a = (hostOf ls[j], k + j, P.tri.deg ls[j]) := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hj := List.mem_range.mp hj
    exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]⟩
  have hladds : ∀ a ∈ ladds, a.1 < k ∧ k ≤ a.2.1 ∧ a.2.1 < k + n ∧ (a.2.2 = 4 ∨ a.2.2 = 5) ∧
      P.tri.Adj (nm₁ a.1) (nm₁ a.2.1) ∧ P.tri.deg (nm₁ a.2.1) = a.2.2 ∧
      ∀ h ∈ F.before a.1, h < k ∧ ¬ P.tri.Adj (nm₁ h) (nm₁ a.2.1) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_ladds a ha
    obtain ⟨p, hp, e, hadj, hbef⟩ := host_spec _ (lsN j hj)
    have hp1 : p.1 < k := host_lt _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have d6 := ((memN _).mp (lsN j hj)).2
    have d4 := h4 ls[j]
    have hbk : ∀ h ∈ F.before p.1, h < k := fun h hh =>
      host_lt h ((List.takeWhile_sublist _).subset hh)
    have d45 : P.tri.deg ls[j] = 4 ∨ P.tri.deg ls[j] = 5 := by omega
    refine ⟨by change hostOf ls[j] < k; rw [e]; exact hp1, Nat.le_add_right _ _,
      Nat.add_lt_add_left hj _, d45, ?_, ?_, ?_⟩
    · change P.tri.Adj (nm₁ (hostOf ls[j])) (nm₁ (k + j))
      rw [e, nm₁_path _ hp1, nm₁_leaf j hj]
      exact hadj
    · change P.tri.deg (nm₁ (k + j)) = _
      rw [nm₁_leaf j hj]
    · intro h hh
      change h ∈ F.before (hostOf ls[j]) at hh
      rw [e] at hh
      refine ⟨hbk h hh, ?_⟩
      change ¬ P.tri.Adj (nm₁ h) (nm₁ (k + j))
      rw [nm₁_path _ (hbk h hh), nm₁_leaf j hj]
      exact hbef h hh
  have hladds_lab : (ladds.map fun a => a.2.1) = List.range' k n := by
    rw [List.range'_eq_map_range, List.map_map]
    rfl
  have hladds_sum : ∀ φ : ℕ → ℕ, (ladds.map fun a => φ a.1 * (6 - a.2.2)).sum =
      ∑ v ∈ N, φ (hostOf v) * (6 - P.tri.deg v) := by
    intro φ
    have e : (List.range n).map (fun j => ls.getD j v0) = ls := by
      refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_range]
      exact List.getD_eq_getElem _ _ h2
    rw [← Finset.sum_map_toList, ← hls]
    conv_rhs => rw [← e]
    rw [List.map_map]
    simp only [List.map_map, Function.comp_def]
  have hweight : ∀ x, ∑ v ∈ N, (if hostOf v = x then 1 else 0) * (6 - P.tri.deg v) ≤
      F.mx x := by
    intro x
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    set M := N.filter fun v => hostOf v = x with hM
    rcases M.eq_empty_or_nonempty with e | ⟨w, hw⟩
    · rw [e, Finset.sum_empty]
      exact Nat.zero_le _
    obtain ⟨hwN, hwx⟩ := Finset.mem_filter.mp hw
    obtain ⟨p, hp, e, -, -⟩ := host_spec w hwN
    have hpx : p.1 = x := e.symm.trans hwx
    have hmx : F.mx x = p.2 := by
      cases e' : F.host.find? fun q => q.1 == x with
      | none => exact absurd (beq_iff_eq.mpr hpx) (List.find?_eq_none.mp e' p hp)
      | some q =>
        have hq := List.find?_some e'
        have : q = p := List.inj_on_of_nodup_map s7 (List.mem_of_find?_eq_some e') hp
          ((eq_of_beq hq).trans hpx.symm)
        simp [PFam.mx, e', this]
    rw [hmx]
    by_cases c : p.2 < F.units
    · refine I.load p hp c M fun v hv => ?_
      obtain ⟨hvN, hvx⟩ := Finset.mem_filter.mp hv
      obtain ⟨q, -, e1, e2, e3⟩ := host_spec v hvN
      have hq : q.1 = p.1 := by rw [← e1, hvx, hpx]
      rw [hq] at e2 e3
      obtain ⟨d1, d2⟩ := (memN v).mp hvN
      exact ⟨(hA v).mp d1, d2, e2, e3⟩
    · refine le_trans ?_ (not_lt.mp c)
      rw [← hsumN]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  let padds : ℕ → List (ℕ × ℕ × ℕ) := fun j =>
    (List.range j).map fun i => (i + 1, i + 2, F.dg (i + 2))
  have hpath : ∀ j, j + 2 ≤ k → Grows P.tri nm₁ [1, 0] (padds j) ∧
      ∀ x, x ∈ labs [1, 0] (padds j) ↔ x < j + 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨trivial, fun x => ?_⟩
      change x ∈ [1, 0] ↔ x < 2
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    | succ j ih =>
      intro hj
      obtain ⟨g, m⟩ := ih (by omega)
      have e : padds (j + 1) = padds j ++ [(j + 1, j + 2, F.dg (j + 2))] := by
        simp only [padds, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      have hj2 : j + 2 < k := by omega
      have hj1 : j + 1 < k := by omega
      rw [e]
      refine ⟨grows_append g ⟨(m _).mpr (by omega), fun h => ?_, ?_, ?_, trivial⟩, fun x => ?_⟩
      · exact lt_irrefl _ ((m _).mp h)
      · change P.tri.Adj (nm₁ (j + 1)) (nm₁ (j + 2))
        rw [nm₁_path _ hj1, nm₁_path _ hj2]
        exact I.adj (j + 1) hj2
      · change P.tri.deg (nm₁ (j + 2)) = F.dg (j + 2)
        rw [nm₁_path _ hj2]
        exact I.deg _ hj2
      · rw [mem_labs_iff, List.map_append, List.mem_append, ← or_assoc, ← mem_labs_iff, m]
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        omega
  obtain ⟨j, hj⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨g1, m1⟩ := hpath j (by omega)
  have g2 : Grows P.tri nm₁ (labs [1, 0] (padds j)) ladds := by
    refine grows_leaves _ _ (fun a ha => ?_) (by rw [hladds_lab]; exact List.nodup_range')
    obtain ⟨c1, c2, -, -, c5, c6, -⟩ := hladds a ha
    exact ⟨(m1 _).mpr (by omega), fun h => absurd ((m1 _).mp h) (by omega), c5, c6⟩
  set adds := padds j ++ ladds with hadds
  have hlabs : ∀ y, y ∈ labs [1, 0] adds ↔ y < k + n := by
    intro y
    rw [mem_labs_iff, hadds, List.map_append, List.mem_append, ← or_assoc, ← mem_labs_iff, m1,
      hladds_lab, List.mem_range'_1]
    omega
  have inj₁ : ∀ x < k + n, ∀ y < k + n, nm₁ x = nm₁ y → x = y := by
    have cross : ∀ x < k, ∀ j (hj : j < n), nm₀ x ≠ ls[j] := fun x hx j hj e =>
      ((memN _).mp (lsN j hj)).1 (e ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hx))
    have split : ∀ x < k + n, x < k ∨ ∃ j < n, x = k + j := fun x hx => by
      rcases lt_or_ge x k with h | h
      · exact Or.inl h
      · exact Or.inr ⟨x - k, by omega, by omega⟩
    intro x hx y hy e
    rcases split x hx with cx | ⟨a, ha, rfl⟩ <;> rcases split y hy with cy | ⟨b, hb, rfl⟩
    · rw [nm₁_path x cx, nm₁_path y cy] at e
      exact I.inj x cx y cy e
    · rw [nm₁_path x cx, nm₁_leaf b hb] at e
      exact (cross x cx b hb e).elim
    · rw [nm₁_leaf a ha, nm₁_path y cy] at e
      exact (cross y cy a ha e.symm).elim
    · rw [nm₁_leaf a ha, nm₁_leaf b hb] at e
      rw [(Finset.nodup_toList N).getElem_inj_iff.mp e]
  have hreg₁ : ∀ v, (∀ y < k + n, v ≠ nm₁ y) → P.tri.deg v = 6 := by
    intro v hv
    have hvA : v ∉ A := (hA v).mpr fun i hi => by
      rw [← nm₁_path i hi]
      exact hv i (by omega)
    have h1 := I.le_six v ((hA v).mp hvA)
    by_contra hc
    have hvN : v ∈ N := (memN v).mpr ⟨hvA, by omega⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hvN : v ∈ ls)
    replace hi : i < n := hi
    exact hv (k + i) (by omega) (by rw [nm₁_leaf i hi, e])
  obtain ⟨d, w, C, hw, hlab, hdev⟩ := ErdosOler.Structure.exists_contour S (nm := nm₁)
    (bad := fun _ _ => false) (fun _ _ h => by cases h) adds (x := 0) (a := 1)
    (gx := F.dg 0) (ga := F.dg 1)
    (by rw [nm₁_path _ h0, nm₁_path _ h1k]; exact I.adj 0 h1k)
    (by rw [nm₁_path _ h0]; exact I.deg _ h0)
    (by rw [nm₁_path _ h1k]; exact I.deg _ h1k)
    (grows_append g1 g2)
    (fun y hy z hz => inj₁ y ((hlabs y).mp hy) z ((hlabs z).mp hz))
    (fun v hv => hreg₁ v fun y hy => hv y ((hlabs y).mpr hy))
  have wlab : ∀ y, y < k + n ↔ ∃ s ∈ w, s.1 = y := fun y => (hlabs y).symm.trans (hlab y)
  rw [hadds, growAll_append] at hw
  have hbase : ∀ y ∈ growAll (fun _ _ => false) (padds j) [root 0 1 (F.dg 0) (F.dg 1)],
      ∃ p, y = p ++ [(0, F.dg 0)] ∧ PW F.dg 1 j p := fun y hy =>
    PathGrow.path F.dg _ j hy
  have hpos : ∀ p, PW F.dg 1 j p → (∀ s ∈ p, 0 < s.2) ∧ ∀ s ∈ p, s.1 < k := fun p hp => by
    refine ⟨hp.pos fun i hi => ?_, fun s hs => ?_⟩
    · have := dg4 i (by omega)
      omega
    · have := (hp.label s hs).2
      omega
  obtain ⟨p, ⟨hp, ⟨L, b1, b2, b3, b4⟩, hperm, hgd⟩⟩ : ∃ p, PW F.dg 1 j p ∧
      (∃ L, Blocks L ∧ PathGrow.wd L = w.map (lf k) ∧ skel L = p ++ [(0, F.dg 0)] ∧
        ∀ φ, wt φ L = (ladds.map fun a => φ a.1 * (6 - a.2.2)).sum) ∧
      (hl k 0 w).Perm ladds ∧ Gd k 0 w := by
    have hsplit : ∀ (t : List (ℕ × ℕ × ℕ)) (B : List Word) (y : Word),
        y ∈ growAll (fun _ _ => false) t B →
        ∃ x ∈ B, y ∈ growAll (fun _ _ => false) t [x] := by
      intro t
      induction t with
      | nil => exact fun B y hy => ⟨y, hy, List.mem_singleton.mpr rfl⟩
      | cons a t ih =>
        intro B y hy
        obtain ⟨x, hx, hy⟩ := ih _ y hy
        obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
        obtain ⟨z, hz, hx⟩ := List.mem_flatMap.mp hx
        refine ⟨z, hz, ?_⟩
        have mono : ∀ (t : List (ℕ × ℕ × ℕ)) (B B' : List Word), B ⊆ B' →
            growAll (fun _ _ => false) t B ⊆ growAll (fun _ _ => false) t B' := by
          intro t
          induction t with
          | nil => exact fun B B' h => h
          | cons a t ih =>
            intro B B' h
            refine ih _ _ fun x hx => ?_
            obtain ⟨hx, hs⟩ := List.mem_filter.mp hx
            obtain ⟨z, hz, hx⟩ := List.mem_flatMap.mp hx
            exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨z, h hz, hx⟩, hs⟩
        refine mono t [x] _ (fun x' hx' => ?_) hy
        rw [List.mem_singleton.mp hx']
        exact List.mem_filter.mpr
          ⟨List.mem_flatMap.mpr ⟨z, List.mem_singleton.mpr rfl, hx⟩, hs⟩
    obtain ⟨y, hy, hw'⟩ := hsplit ladds _ w hw
    obtain ⟨p, rfl, hp⟩ := hbase y hy
    refine ⟨p, hp, ?_⟩
    have := leaves k k20 (fun _ _ => false) (p ++ [(0, F.dg 0)]) ladds []
      (fun a ha => by
        obtain ⟨c1, c2, -, c4, -⟩ := hladds a ha
        exact ⟨c1, c2, c4⟩) [p ++ [(0, F.dg 0)]] (fun x hx => ?_) hw'
    · simpa only [List.nil_append] using this
    rw [List.mem_singleton.mp hx]
    have hlt : ∀ s ∈ p ++ [(0, F.dg 0)], s.1 < k := fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact (hpos p hp).2 s hs
      · rw [List.mem_singleton.mp hs]; exact h0
    have hp0 : ∀ s ∈ p ++ [(0, F.dg 0)], 0 < s.2 := fun s hs => by
      rcases List.mem_append.mp hs with hs | hs
      · exact (hpos p hp).1 s hs
      · rw [List.mem_singleton.mp hs]
        have := dg4 0 h0
        change 0 < F.dg 0
        omega
    obtain ⟨o1, o2, o3, o4⟩ := ofWord_spec _ hp0
    obtain ⟨e1, e2⟩ := hl_path k 0 _ hlt
    have e3 : (p ++ [(0, F.dg 0)]).map (lf k) = p ++ [(0, F.dg 0)] :=
      (List.map_congr_left fun s hs => lf_path k (hlt s hs)).trans (List.map_id' _)
    refine ⟨⟨ofWord _, o1, o2.trans e3.symm, o3, fun φ => ?_⟩, by rw [e1], e2⟩
    rw [o4]
    rfl
  set lv := (hl k 0 w).map fun a => a.2.1 with hlv
  have lv_perm : lv.Perm (List.range' k n) := by
    rw [← hladds_lab]
    exact hperm.map _
  have lv_nodup : lv.Nodup := lv_perm.nodup_iff.mpr List.nodup_range'
  have lv_len : lv.length = n := by rw [lv_perm.length_eq, List.length_range']
  have mem_lv : ∀ x, x ∈ lv ↔ k ≤ x ∧ x < k + n := fun x => by
    rw [lv_perm.mem_iff, List.mem_range'_1]
  have angle : ∀ s ∈ w, k ≤ s.1 → s.2 = 4 ∨ s.2 = 5 := fun s hs c => by
    obtain ⟨v, hv⟩ := mem_hl k (h := 0) hs c
    exact (hladds _ (hperm.mem_iff.mp hv)).2.2.2.1
  obtain ⟨num1, num2, num3⟩ := numbered k F k20 lv lv_nodup w 0 0 [] rfl (by simp [hlv]) angle
  rw [add_zero] at num1 num2 num3
  set σ := sg k lv with hσ
  let u := w.map (lf k)
  let nm : ℕ → V := fun i => if i < k then nm₀ i else nm₁ (lv.getD (i - k) 0)
  have hword : F.wordOf u = relab σ w := num1
  have nm_path : ∀ i < k, nm i = nm₀ i := fun i hi => if_pos hi
  have σ_path : ∀ x < k, σ x = x := fun x hx => if_neg (not_le.mpr hx)
  have σ_spec : ∀ x < k + n, σ x < k + n ∧ nm (σ x) = nm₁ x := by
    intro x hx
    rcases lt_or_ge x k with c | c
    · rw [σ_path x c]
      exact ⟨hx, (nm_path x c).trans (nm₁_path x c).symm⟩
    · have hm := (mem_lv x).mpr ⟨c, hx⟩
      have hi := List.idxOf_lt_length_iff.mpr hm
      have e : σ x = k + lv.idxOf x := if_pos c
      refine ⟨by omega, ?_⟩
      simp only [e, nm, if_neg (show ¬ k + lv.idxOf x < k by omega), Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf hi]
  have σ_surj : ∀ y < k + n, ∃ x < k + n, σ x = y := by
    intro y hy
    rcases lt_or_ge y k with c | c
    · exact ⟨y, hy, σ_path y c⟩
    · have hi : y - k < lv.length := by omega
      have hm := (mem_lv _).mp (List.getElem_mem hi)
      refine ⟨lv[y - k], hm.2, ?_⟩
      have e : σ lv[y - k] = k + lv.idxOf lv[y - k] := if_pos hm.1
      rw [e, lv_nodup.idxOf_getElem]
      omega
  have mem_word : ∀ s ∈ F.wordOf u, ∃ t ∈ w, t.1 < k + n ∧ s = (σ t.1, t.2) := fun s hs => by
    rw [hword] at hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact ⟨t, ht, (wlab _).mpr ⟨t, ht, rfl⟩, rfl⟩
  have word_labels : ∀ y, y < k + n ↔ ∃ s ∈ F.wordOf u, s.1 = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := σ_surj y hy
      obtain ⟨s, hs, rfl⟩ := (wlab x).mp hx
      refine ⟨(σ s.1, s.2), ?_, rfl⟩
      rw [hword]
      exact List.mem_map.mpr ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨t, -, ht, rfl⟩ := mem_word s hs
      exact (σ_spec _ ht).1
  have C' : Contour P.tri nm d (F.wordOf u) := by
    rw [hword]
    exact contour_relab σ C fun s hs => (σ_spec _ ((wlab _).mpr ⟨s, hs, rfl⟩)).2
  have hdev' : ∀ l, ∃ φ, Dev P.tri (wdarts P.tri d (F.wordOf u)).toFinset φ ∧ φ d = l := by
    rw [hword, wdarts_relab]
    exact hdev
  have nle : n ≤ F.units := by
    rw [← hsumN, hn, hls, Finset.length_toList, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun v hv => ?_
    have := ((memN v).mp hv).2
    omega
  have hcap : F.Cap u := by
    obtain ⟨Lp, L0, rfl, c1, c2⟩ := List.map_eq_append_iff.mp b3
    obtain ⟨t, rfl, ht⟩ := List.map_eq_singleton_iff.mp c2
    rw [Prod.mk.injEq] at ht
    have hw1 : ∀ φ : ℕ → ℕ, wt φ (Lp ++ [t]) = wt φ Lp + φ 0 * t.n := fun φ => by
      simp [wt, ht.1]
    have hwt : ∀ x, wt (fun y => if y = x then 1 else 0) (Lp ++ [t]) ≤ F.mx x := fun x => by
      rw [b4, hladds_sum fun y => if y = x then 1 else 0]
      exact hweight x
    have r := rcap F hp Lp (fun t ht => b1 t (List.mem_append_left _ ht)) c1 fun x => by
      have := hwt x
      rw [hw1] at this
      omega
    have tot : wt (fun _ => 1) Lp + t.n = F.units := by
      have := b4 fun _ => 1
      rw [hw1, hladds_sum fun _ => 1] at this
      simp only [one_mul] at this
      rw [this, hsumN]
    have t0 : t.n ≤ F.mx 0 := by
      have := hwt 0
      rw [hw1, if_pos rfl, one_mul] at this
      omega
    have bt := b1 t (by simp)
    rw [ht.1, ht.2] at bt
    refine ⟨t.n, wt (fun _ => 1) Lp, PathGrow.wd Lp, t.b, ?_, bt, t0, by omega, ?_⟩
    · have e : F.degs.length - 2 = j := by omega
      rw [e]
      exact r
    · change w.map (lf k) = _
      rw [← b2]
      simp [PathGrow.wd]
  have hsharp := Contour.sharp_suffix (T := P.tri) (nm := nm₁)
    (bad := fun a b => decide (¬ P.tri.Adj (nm₁ a) (nm₁ b)))
    (fun x y h => of_decide_eq_true h)
  have adj3 : ∀ pre x y z post, w = pre ++ x :: y :: z :: post → y.2 = 1 →
      P.tri.Adj (nm₁ x.1) (nm₁ z.1) := by
    intro pre x y z post e hy
    have key : ∀ (bad : ℕ → ℕ → Bool) (pre w' : Word), sharp bad (pre ++ w') = true →
        sharp bad w' = true := by
      intro bad pre w'
      induction pre with
      | nil => exact id
      | cons a pre ih =>
        intro h
        refine ih ?_
        rw [List.cons_append] at h
        match pre ++ w', h with
        | [], _ => rfl
        | [_], _ => rfl
        | b :: c :: r, h => exact (Bool.and_eq_true_iff.mp h).2
    have h := key _ _ _ (e ▸ hsharp w d C.lab C.pos)
    have h := (Bool.and_eq_true_iff.mp h).1
    simp only [hy, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at h
    simpa using h
  have irrefl : ∀ v, ¬ P.tri.Adj v v := fun v ⟨e, h1, h2⟩ => P.simple.1 e (h1.trans h2.symm)
  have hok : F.ok u = true := by
    refine ok_of F u fun pre x y z post e hy => ?_
    obtain ⟨pre', r1, rfl, c1, c2⟩ := List.map_eq_append_iff.mp (show w.map (lf k) = _ from e)
    obtain ⟨x', r2, rfl, cx, c3⟩ := List.map_eq_cons_iff.mp c2
    obtain ⟨y', r3, rfl, cy, c4⟩ := List.map_eq_cons_iff.mp c3
    obtain ⟨z', post', rfl, cz, -⟩ := List.map_eq_cons_iff.mp c4
    subst cx cy cz
    rw [lf_snd] at hy
    have adj := adj3 _ x' y' z' _ rfl hy
    have hyk : y'.1 < k := by
      by_contra c
      have := angle y' (by simp) (not_lt.mp c)
      omega
    rw [lf_path k hyk]
    have wk : ∀ s ∈ pre' ++ x' :: y' :: z' :: post', s.1 < k + n := fun s hs =>
      (wlab _).mpr ⟨s, hs, rfl⟩
    have big : ∀ s : ℕ × ℕ, k ≤ s.1 → Nat.ble 20 (lf k s).1 = true := fun s c => by
      rw [lf, if_pos c]
      exact Nat.ble_eq.mpr (Nat.le_add_right _ _)
    have small : ∀ s : ℕ × ℕ, s.1 < k → Nat.ble 20 (lf k s).1 = false := fun s c => by
      rw [lf_path k c, Bool.eq_false_iff, Ne, Nat.ble_eq]
      omega
    have gx : k ≤ x'.1 → (y'.1, x'.1, x'.2) ∈ ladds := fun c => by
      refine hperm.mem_iff.mp ?_
      have g := Gd.suffix k (w₂ := x' :: y' :: z' :: post') hgd
      simp only [Gd, if_pos c, List.head?_cons, Option.map_some, Option.some.injEq] at g
      rw [hl_append]
      refine List.mem_append_right _ ?_
      simp [hl, if_pos c, g.1]
    have gz : k ≤ z'.1 → (y'.1, z'.1, z'.2) ∈ ladds := fun c => by
      refine hperm.mem_iff.mp ?_
      have e : pre' ++ x' :: y' :: z' :: post' = (pre' ++ [x', y']) ++ z' :: post' := by simp
      have est : st k 0 (pre' ++ [x', y']) = y'.1 := by
        have : ∀ (h : ℕ) (a : Word), st k h (a ++ [x', y']) = y'.1 := by
          intro h a
          induction a generalizing h with
          | nil => simp only [List.nil_append, PathGrow.st, if_neg (not_le.mpr hyk)]
          | cons s a ih => exact ih _
        exact this 0 pre'
      rw [e, hl_append, est]
      refine List.mem_append_right _ ?_
      simp [hl, if_pos c]
    unfold PFam.clash
    rcases lt_or_ge x'.1 k with cx | cx <;> rcases lt_or_ge z'.1 k with cz | cz
    · rw [small x' cx, small z' cz, cond_false, cond_false, lf_path k cx, lf_path k cz,
        Bool.or_eq_false_iff, beq_eq_false_iff_ne, Ne]
      rw [nm₁_path _ cx, nm₁_path _ cz] at adj
      refine ⟨fun e => irrefl _ (e ▸ adj), ?_⟩
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨q, hq, h⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact I.bad q hq (by rw [e1, e2]; exact adj)
      · exact I.bad q hq (by rw [e1, e2]; exact P.tri.adj_symm adj)
    · rw [small x' cx, big z' cz, cond_false, cond_true, lf_path k cx, Bool.eq_false_iff, Ne,
        List.contains_iff_mem]
      intro h
      exact ((hladds _ (gz cz)).2.2.2.2.2.2 _ h).2 adj
    · rw [big x' cx, small z' cz, cond_true, Bool.not_false, Bool.true_and, lf_path k cz,
        Bool.eq_false_iff, Ne, List.contains_iff_mem]
      intro h
      exact ((hladds _ (gx cx)).2.2.2.2.2.2 _ h).2 (P.tri.adj_symm adj)
    · rw [big x' cx, big z' cz, cond_true, Bool.not_true, Bool.false_and]
  have hfits : fits u = true := by
    obtain ⟨φ, hφ, h0⟩ := hdev' (0, 0)
    have := (C'.trace hT hφ).1
    rw [h0] at this
    rw [fits_congr u (F.wordOf u)]
    · exact this.fits
    · rw [hword]
      simp only [u, relab, List.map_map, Function.comp_def, lf_snd]
  have hbadOf : ∀ p ∈ F.badOf u, ¬ P.tri.Adj (nm p.1) (nm p.2) := by
    intro q hq
    change q ∈ F.bad ++ F.leafBad 0 k (w.map (lf k)) at hq
    rw [num2] at hq
    rcases List.mem_append.mp hq with hq | hq
    · have hb : q.1 < k ∧ q.2 < k := by
        have := s8 q (List.mem_append_left _ hq)
        exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
      rw [nm_path _ hb.1, nm_path _ hb.2]
      exact I.bad q hq
    · obtain ⟨a, ha, hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
      obtain ⟨-, -, c3, -, -, -, c7⟩ := hladds a (hperm.mem_iff.mp ha)
      obtain ⟨d1, d2⟩ := c7 x hx
      change ¬ P.tri.Adj (nm (σ a.2.1)) (nm x)
      rw [(σ_spec _ c3).2, nm_path x d1, ← nm₁_path x d1]
      exact fun h => d2 (P.tri.adj_symm h)
  have hds : F.dsOf u = ((List.range k).map fun i => (i, F.dg i)) ++
      (hl k 0 w).map fun a => (σ a.2.1, a.2.2) := by
    change _ ++ PFam.leafDs k (w.map (lf k)) = _
    rw [num3]
  have hdsfst : (F.dsOf u).map Prod.fst = List.range (k + n) := by
    have e : lv.map σ = (List.range n).map (k + ·) := by
      refine List.ext_getElem (by simp [lv_len]) fun i h1 h2 => ?_
      rw [List.length_map] at h1
      have hm := (mem_lv _).mp (List.getElem_mem h1)
      have e : σ lv[i] = k + lv.idxOf lv[i] := if_pos hm.1
      rw [List.getElem_map (f := σ), List.getElem_map (f := fun x => k + x),
        List.getElem_range, e, lv_nodup.idxOf_getElem]
    rw [hds, List.map_append, List.map_map, List.map_map, List.range_add, ← e, hlv,
      List.map_map]
    exact congrArg (· ++ _) (List.map_id' _)
  refine ⟨u, nm, d, hcap, hok, hfits, C', hdev', nm_path, ?_, ?_, ?_, hbadOf, ?_, ?_, ?_⟩
  · intro s hs t ht e
    obtain ⟨s', -, c1, rfl⟩ := mem_word s hs
    obtain ⟨t', -, c2, rfl⟩ := mem_word t ht
    change nm (σ s'.1) = nm (σ t'.1) at e
    rw [(σ_spec _ c1).2, (σ_spec _ c2).2] at e
    exact congrArg σ (inj₁ _ c1 _ c2 e)
  · intro s hs
    have := (word_labels s.1).mpr ⟨s, hs, rfl⟩
    omega
  · intro v hv
    refine hreg₁ v fun y hy => ?_
    obtain ⟨s, hs, e⟩ := (word_labels (σ y)).mp (σ_spec y hy).1
    rw [← (σ_spec y hy).2, ← e]
    exact hv s hs
  · rw [hdsfst]
    exact List.nodup_range
  · intro x
    rw [hdsfst, List.mem_range]
    exact word_labels x
  · intro q hq
    rw [hds] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      have hi := List.mem_range.mp hi
      change P.tri.deg (nm i) = F.dg i
      rw [nm_path i hi]
      exact I.deg i hi
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      obtain ⟨-, -, c3, -, -, c6, -⟩ := hladds a (hperm.mem_iff.mp ha)
      change P.tri.deg (nm (σ a.2.1)) = a.2.2
      rw [(σ_spec _ c3).2]
      exact c6
end PFam.In
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
lemma IsBlk.pos {v s n : ℕ} {b : Word} (h : IsBlk v s n b) : 0 < s := by
  induction h with
  | one hs => exact hs
  | five _ _ ih => omega
  | four _ _ ih => omega
lemma IsBlk.head {v s n : ℕ} {b : Word} (h : IsBlk v s n b) : ∃ c rest, b = (v, c) :: rest := by
  cases h <;> exact ⟨_, _, rfl⟩
lemma IsBlk.last {v s n : ℕ} {b : Word} (h : IsBlk v s n b) : ∃ init c, b = init ++ [(v, c)] := by
  induction h with
  | one hs => exact ⟨[], _, rfl⟩
  | @five a _ _ _ _ _ ih =>
    obtain ⟨init, c, e⟩ := ih
    exact ⟨(v, a) :: (25, 5) :: init, c, by rw [e]; rfl⟩
  | @four a _ _ _ _ _ ih =>
    obtain ⟨init, c, e⟩ := ih
    exact ⟨(v, a) :: (24, 4) :: init, c, by rw [e]; rfl⟩
lemma IsBlk.label {v s n : ℕ} {b : Word} (h : IsBlk v s n b) :
    ∀ x ∈ b, x.1 = v ∨ 20 ≤ x.1 := by
  induction h with
  | one hs =>
    intro x hx
    rw [List.mem_singleton.mp hx]
    exact Or.inl rfl
  | five _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (by change 20 ≤ 25; omega)
    exact ih x hx
  | four _ _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl rfl
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (by change 20 ≤ 24; omega)
    exact ih x hx
lemma PFam.RCap.head {F : PFam} {v f n : ℕ} {w : Word} (h : F.RCap v f n w) :
    ∃ c rest, w = (v, c) :: rest := by
  cases h with
  | top hb _ => exact hb.head
  | step _ hu _ _ _ =>
    obtain ⟨c, rest, e⟩ := hu.head
    exact ⟨c, _, by rw [e]; rfl⟩
lemma PFam.RCap.split {F : PFam} {v f n : ℕ} {w : Word} (h : F.RCap v f n w) {t : ℕ} (ht : t < 20)
    (h1 : v ≤ t) (h2 : t + 1 ≤ v + f) :
    ∃ (pre b post : Word) (s m c : ℕ), w = pre ++ (b ++ (t + 1, c) :: post) ∧ IsBlk t s m b ∧
      s < F.dg t ∧ (∀ x ∈ pre, x.1 ≠ t) ∧
      (v = t ∧ pre = [] ∨ ∃ init a, pre = init ++ [(t - 1, a)]) := by
  induction h with
  | top _ _ => omega
  | @step v f n s₁ s₂ n₁ n₂ r u d hr hu hd hs hn ih =>
    by_cases e : v = t
    · subst e
      obtain ⟨c, rest, hc⟩ := hr.head
      refine ⟨[], u, rest ++ d, s₁, n₁, c, by rw [hc]; rfl, hu, ?_,
        fun _ hx => (List.not_mem_nil hx).elim, Or.inl ⟨rfl, rfl⟩⟩
      have := hd.pos
      omega
    obtain ⟨pre, b, post, s, m, c, hw, hb, hlt, hne, hlast⟩ := ih (by omega) (by omega)
    refine ⟨u ++ pre, b, post ++ d, s, m, c, by rw [hw]; simp [List.append_assoc], hb, hlt,
      fun x hx => ?_, Or.inr ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · rcases hu.label x hx with h | h <;> omega
      · exact hne x hx
    · rcases hlast with ⟨e', hpre⟩ | ⟨init, a, hpre⟩
      · obtain ⟨init, a, hi⟩ := hu.last
        refine ⟨init, a, ?_⟩
        rw [hpre, List.append_nil, hi, show t - 1 = v by omega]
      · exact ⟨u ++ init, a, by rw [hpre, List.append_assoc]⟩
lemma turnW_skip {t : ℕ} {w : Word} (h : ∀ x ∈ w, x.1 ≠ t) (w' : Word) :
    turnW t (w ++ w') = turnW t w' := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have e : Nat.beq s.1 t = false := by
      rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact h s List.mem_cons_self
    change (bif Nat.beq s.1 t then _ else turnW t (w ++ w')) = _
    rw [e, cond_false, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
lemma turnS_blk {t s n : ℕ} {b : Word} (h : IsBlk t s n b) (ht : t < 20) {q c : ℕ} (hq : q ≠ t)
    (hq' : q < 20) (a : ℕ) (w : Word) : turnS t a (b ++ (q, c) :: w) = a + s := by
  have own : Nat.beq t t = true := Nat.beq_eq.mpr rfl
  have other : ∀ x, x ≠ t → Nat.beq x t = false := fun x hx => by
    rw [Bool.eq_false_iff, Ne, Nat.beq_eq]; exact hx
  have leaf : ∀ x, 20 ≤ x → ∀ a y w, turnS t a ((x, y) :: w) = turnS t a w := fun x hx a y w => by
    change (bif Nat.beq x t then _ else bif Nat.ble 20 x then turnS t a w else a) = _
    rw [other x (by omega), Nat.ble_eq.mpr hx]
    rfl
  have own_step : ∀ a y w, turnS t a ((t, y) :: w) = turnS t (a + y) w := fun a y w => by
    change (bif Nat.beq t t then turnS t (a + y) w else _) = _
    rw [own]
    rfl
  induction h generalizing a with
  | one _ =>
    change turnS t a ((t, _) :: (q, c) :: w) = _
    rw [own_step]
    change (bif Nat.beq q t then _ else bif Nat.ble 20 q then _ else _) = _
    have e : Nat.ble 20 q = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
    rw [other q hq, e]
    rfl
  | five _ _ ih =>
    rw [List.cons_append, List.cons_append, own_step, leaf 25 (by omega), ih, add_assoc]
  | four _ _ ih =>
    rw [List.cons_append, List.cons_append, own_step, leaf 24 (by omega), ih, add_assoc]
lemma turnW_blk {t s n : ℕ} {b : Word} (h : IsBlk t s n b) (ht : t < 20) {q c : ℕ} (hq : q ≠ t)
    (hq' : q < 20) (w : Word) : turnW t (b ++ (q, c) :: w) = s := by
  obtain ⟨y, rest, e⟩ := h.head
  have key := turnS_blk h ht hq hq' (c := c) 0 w
  have own : Nat.beq t t = true := Nat.beq_eq.mpr rfl
  rw [Nat.zero_add] at key
  rw [e] at key ⊢
  change (bif Nat.beq t t then turnS t y (rest ++ (q, c) :: w) else _) = _
  change (bif Nat.beq t t then turnS t (0 + y) (rest ++ (q, c) :: w) else _) = _ at key
  rw [own, cond_true] at key ⊢
  rwa [Nat.zero_add] at key
namespace PFam
lemma canon_append (n : ℕ) (w w' : Word) :
    canon n (w ++ w') = canon n w ++ canon (n + (leafDs n w).length) w' := by
  induction w generalizing n with
  | nil => rfl
  | cons s w ih =>
    cases h : Nat.ble 20 s.1
    · simp only [List.cons_append, canon, leafDs, h, cond_false, ih]
    · simp only [List.cons_append, canon, leafDs, h, cond_true, ih, List.length_cons]
      rw [show n + 1 + (leafDs (n + 1) w).length = n + ((leafDs (n + 1) w).length + 1) by omega]
lemma leafDs_append (n : ℕ) (w w' : Word) :
    leafDs n (w ++ w') = leafDs n w ++ leafDs (n + (leafDs n w).length) w' := by
  induction w generalizing n with
  | nil => rfl
  | cons s w ih =>
    cases h : Nat.ble 20 s.1
    · simp only [List.cons_append, leafDs, h, cond_false, ih]
    · simp only [List.cons_append, leafDs, h, cond_true, ih, List.length_cons]
      rw [show n + 1 + (leafDs (n + 1) w).length = n + ((leafDs (n + 1) w).length + 1) by omega]
end PFam
inductive Run (L : ℕ × ℕ → Prop) (v : ℕ) : ℕ → Word → Prop
  | one (a : ℕ) : Run L v a [(v, a)]
  | leaf (a : ℕ) {l : ℕ × ℕ} {s : ℕ} {b : Word} (hl : L l) (hb : Run L v s b) :
      Run L v (a + s) ((v, a) :: l :: b)
lemma Run.mono {L M : ℕ × ℕ → Prop} {v s : ℕ} {b : Word} (h : Run L v s b) (hm : ∀ x, L x → M x) :
    Run M v s b := by
  induction h with
  | one a => exact Run.one a
  | leaf a hl _ ih => exact Run.leaf a (hm _ hl) ih
lemma IsBlk.run {v s n : ℕ} {b : Word} (h : IsBlk v s n b) (hv : v < 20) (i : ℕ) :
    Run (· ∈ PFam.leafDs i b) v s (PFam.canon i b) := by
  have e : Nat.ble 20 v = false := by rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
  have step : ∀ (a s x y : ℕ) (b : Word), 20 ≤ x →
      (∀ i, Run (· ∈ PFam.leafDs i b) v s (PFam.canon i b)) → ∀ i,
      Run (· ∈ PFam.leafDs i ((v, a) :: (x, y) :: b)) v (a + s)
        (PFam.canon i ((v, a) :: (x, y) :: b)) := fun a s x y b hx ih i => by
    have e' : Nat.ble 20 x = true := Nat.ble_eq.mpr hx
    simp only [PFam.canon, PFam.leafDs, e, e', cond_true, cond_false]
    exact Run.leaf a List.mem_cons_self
      ((ih (i + 1)).mono fun _ h => List.mem_cons_of_mem _ h)
  induction h generalizing i with
  | one _ =>
    simp only [PFam.canon, e, cond_false]
    exact Run.one _
  | five _ _ ih => exact step _ _ 25 5 _ (by omega) ih i
  | four _ _ ih => exact step _ _ 24 4 _ (by omega) ih i
variable {V D : Type*} {T : DartTriangulation V D} {nm : ℕ → V} {d : D} {w : Word}
lemma Contour.tail_crn (C : Contour T nm d w) {pre post : Word} {v m k : ℕ}
    (hw : w = pre ++ (v, m) :: post) (h1 : 1 ≤ k) (h2 : k ≤ m) :
    T.tail (crn T (wend T d pre) k) = nm v := by
  have h := mem_wcor (T := T) d pre post (x := v) h1 h2
  rw [← hw] at h
  exact C.lab _ h
lemma Contour.run (C : Contour T nm d w) {t s : ℕ} {b : Word}
    (h : Run (fun l => T.deg (nm l.1) = l.2) t s b) {pre post : Word} {q c : ℕ}
    (hw : w = pre ++ (b ++ (q, c) :: post)) :
    T.head (crn T (wend T d pre) s) = nm q := by
  have pos : ∀ x ∈ b ++ (q, c) :: post, 1 ≤ x.2 := fun x hx =>
    C.pos x (by rw [hw]; exact List.mem_append_right _ hx)
  induction h generalizing pre with
  | one a =>
    have hc : 1 ≤ c := pos (q, c) (by simp)
    have h := C.tail_crn (pre := pre ++ [(t, a)]) (post := post) (v := q) (m := c) (k := 1)
      (by rw [hw, List.append_assoc]) le_rfl hc
    rw [crn_tail, wend_append] at h
    exact h
  | @leaf a l s b hl _ ih =>
    have hl1 : 1 ≤ l.2 := pos l (by simp)
    set e := wend T d pre with he
    have head : T.head (crn T e a) = nm l.1 := by
      have h := C.tail_crn (pre := pre ++ [(t, a)]) (post := b ++ (q, c) :: post) (v := l.1)
        (m := l.2) (k := 1) (by rw [hw, List.append_assoc]; rfl) le_rfl hl1
      rw [crn_tail, wend_append] at h
      exact h
    have back : crn T (crn T e a) l.2 = T.rev (crn T e a) := by
      rw [← hl, ← head]
      exact crn_full _
    have h := ih (pre := pre ++ [(t, a), l]) (by rw [hw, List.append_assoc]; rfl)
      (fun x hx => pos x (List.mem_append.mpr (by
        rcases List.mem_append.mp hx with hx | hx
        · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        · exact Or.inr hx)))
    have next : wend T d (pre ++ [(t, a), l]) = T.rev (crn T e a) := by
      rw [wend_append, ← he]
      exact back
    rw [next] at h
    have turn : crn T (T.rev (crn T e a)) s = crn T e (a + s) := by
      unfold crn
      rw [T.rev_rev, ← Function.iterate_add_apply, Nat.add_comm]
    rwa [turn] at h
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
lemma PFam.In.turnOk_of {F : PFam} {nm₀ nm : ℕ → V} {d : D} {u : Word} (I : F.In P nm₀)
    (hs : F.side = true) (hcap : F.Cap u) (C : Contour P.tri nm d (F.wordOf u))
    (hnm : ∀ i < F.degs.length, nm i = nm₀ i) (hdeg : ∀ p ∈ F.dsOf u, P.tri.deg (nm p.1) = p.2) :
    F.turnOk u = true := by
  unfold PFam.turnOk
  cases h0 : Nat.beq F.turn 0
  swap
  · rfl
  have h0 : F.turn ≠ 0 := fun h => by rw [h] at h0; cases h0
  obtain ⟨t2, tk, e, ea, eb, t', ht', ec⟩ := I.turn h0
  set t := F.turn with ht
  have k20 : F.degs.length ≤ 20 := by
    simp only [PFam.side, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq] at hs
    have := hs.1.1.1.1.1.1.2
    omega
  obtain ⟨n₀, n₁, r, b₀, hr, -, -, -, hu⟩ := hcap
  obtain ⟨pre, b, post, s, m, c, hr', hb, hsd, hne, hlast⟩ :=
    hr.split (t := t) (by omega) (by omega) (by omega)
  obtain ⟨init, a, hpre⟩ : ∃ init a, pre = init ++ [(t - 1, a)] := by
    rcases hlast with ⟨h, -⟩ | h
    · omega
    · exact h
  have eu : u = pre ++ (b ++ (t + 1, c) :: (post ++ b₀)) := by
    rw [hu, hr']
    simp [List.append_assoc]
  have tw : turnW t u = s := by
    rw [eu, turnW_skip hne, turnW_blk hb (by omega) (by omega) (by omega)]
  have low : ∀ x, x < F.degs.length → Nat.ble 20 x = false := fun x hx => by
    rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
  set k := F.degs.length with hk
  set i₁ := k + (PFam.leafDs k init).length with hi₁
  have d₁ : PFam.leafDs i₁ [(t - 1, a)] = [] := by
    simp only [PFam.leafDs, low (t - 1) (by omega), cond_false]
  have c₁ : PFam.canon i₁ [(t - 1, a)] = [(t - 1, a)] := by
    simp only [PFam.canon, low (t - 1) (by omega), cond_false]
  have dpre : PFam.leafDs k pre = PFam.leafDs k init := by
    rw [hpre, PFam.leafDs_append, ← hi₁, d₁, List.append_nil]
  have cpre : PFam.canon k pre = PFam.canon k init ++ [(t - 1, a)] := by
    rw [hpre, PFam.canon_append, ← hi₁, c₁]
  have cnext : ∀ i w', PFam.canon i ((t + 1, c) :: w') = (t + 1, c) :: PFam.canon i w' :=
    fun i w' => by simp only [PFam.canon, low (t + 1) (by omega), cond_false]
  have ew : F.wordOf u = PFam.canon k init ++ (t - 1, a) :: (PFam.canon i₁ b ++
      (t + 1, c) :: PFam.canon (i₁ + (PFam.leafDs i₁ b).length) (post ++ b₀)) := by
    change PFam.canon k u = _
    rw [eu, PFam.canon_append, cpre, dpre, ← hi₁, PFam.canon_append, cnext, List.append_assoc]
    rfl
  have run : Run (fun l => P.tri.deg (nm l.1) = l.2) t s (PFam.canon i₁ b) := by
    refine (hb.run (by omega) i₁).mono fun x hx => hdeg x ?_
    unfold PFam.dsOf
    refine List.mem_append_right _ ?_
    rw [← hk, eu, PFam.leafDs_append, dpre, ← hi₁, PFam.leafDs_append]
    exact List.mem_append_right _ (List.mem_append_left _ hx)
  set e₁ := wend P.tri d (PFam.canon k init ++ [(t - 1, a)]) with he₁
  have walk := C.run run (pre := PFam.canon k init ++ [(t - 1, a)])
    (post := PFam.canon (i₁ + (PFam.leafDs i₁ b).length) (post ++ b₀)) (q := t + 1) (c := c)
    (by rw [ew, List.append_assoc]; rfl)
  rw [← he₁] at walk
  have a1 : 1 ≤ a := C.pos (t - 1, a) (by rw [ew]; simp)
  have tl : P.tri.tail e₁ = nm (t - 1) := by
    have h := C.tail_crn (pre := PFam.canon k init) (v := t - 1) (m := a) (k := a) ew a1 le_rfl
    rw [he₁, wend_append]
    exact h
  have hd : P.tri.head e₁ = nm t := by
    obtain ⟨y, rest, eb'⟩ := hb.head
    have y1 : 1 ≤ y := by
      refine C.pos (t, y) ?_
      rw [ew, eb']
      simp [PFam.canon, low t (by omega)]
    have h := C.tail_crn (pre := PFam.canon k init ++ [(t - 1, a)]) (v := t) (m := y) (k := 1)
      (post := PFam.canon i₁ rest ++
        (t + 1, c) :: PFam.canon (i₁ + (PFam.leafDs i₁ b).length) (post ++ b₀))
      (by
        rw [ew]
        conv_lhs => arg 2; arg 2; arg 1; rw [eb']
        simp [PFam.canon, low t (by omega), List.append_assoc]) le_rfl y1
    rwa [crn_tail, ← he₁] at h
  have same : e = e₁ := by
    refine P.simple.2 e e₁ ?_ ?_
    · rw [ea, tl, hnm _ (by omega)]
    · exact (eb.trans (hnm _ (by omega)).symm).trans hd.symm
  have dt : P.tri.deg (P.tri.head e₁) = F.dg t := by
    rw [hd, hnm _ (by omega)]
    exact I.deg t (by omega)
  have eq : crn P.tri e₁ t' = crn P.tri e₁ s := by
    refine P.simple.2 _ _ (by rw [crn_tail, crn_tail]) ?_
    rw [walk, hnm _ (by omega), ← ec, same]
    rfl
  have h4 := (toPlaneMap P).min_deg_four (P.tri.head e₁)
  change 4 ≤ P.tri.deg (P.tri.head e₁) at h4
  have := crn_inj e₁ (i := t') (k := s) (by omega) (by omega) eq
  change Nat.ble (turnW t u) 3 = true
  rw [tw]
  exact Nat.ble_eq.mpr (by omega)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
private lemma leafBad_mem (F : PFam) {p : ℕ × ℕ} (u : Word) :
    ∀ h n, p ∈ F.leafBad h n u →
      p.1 ∈ (PFam.leafDs n u).map Prod.fst ∧ p.2 ∈ F.host.map Prod.fst := by
  induction u with
  | nil => intro h n hp; cases hp
  | cons s u ih =>
    intro h n hp
    simp only [PFam.leafBad] at hp
    simp only [PFam.leafDs]
    cases hs : Nat.ble 20 s.1 <;> rw [hs] at hp
    · exact ih _ _ hp
    · rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        exact ⟨List.mem_cons_self, (List.takeWhile_sublist _).mem hx⟩
      · obtain ⟨h1, h2⟩ := ih _ _ hp
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩
theorem PFam.Good.refuted {F : PFam} (h : F.Good) : F.Refuted := by
  intro V D _ _ P nm₀ S hT I
  obtain ⟨hs, hc⟩ := h
  obtain ⟨u, nm, d, hcap, hok, hfit, C, hφ, hnm, hinj, hlt, hreg, hbad, hnd, hds, hdeg⟩ :=
    I.exists_contour S hT hs
  obtain ⟨c, hchk⟩ := hc u hcap hok hfit (I.turnOk_of hs hcap C hnm hdeg)
  have hs' := hs
  simp only [PFam.side, Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, List.all_eq_true] at hs'
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, s3⟩, -⟩, -⟩, s6⟩, -⟩, s8⟩ := hs'
  have hlt15 : ∀ s ∈ F.wordOf u, s.1 < 15 := fun s hs => lt_of_lt_of_le (hlt s hs) s3
  have hpath : ∀ i < F.degs.length, ∃ s ∈ F.wordOf u, s.1 = i := fun i hi =>
    (hds i).mp (by
      rw [PFam.dsOf, List.map_append, List.map_map]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  cases c with
  | none =>
    obtain ⟨p, hp, hap⟩ := List.any_eq_true.mp (show chkR F.req (F.wordOf u) = true from hchk)
    have hreq := s8 p (List.mem_append_right _ hp)
    simp only [Nat.blt_eq] at hreq
    have hadj : P.tri.Adj (nm p.1) (nm p.2) := by
      rw [hnm _ hreq.1, hnm _ hreq.2]; exact I.req p hp
    obtain ⟨φ, h1, h2⟩ := hφ (0, 0)
    rcases Bool.or_eq_true_iff.mp hap with hap | hap
    · exact apart_sound C hT h1 hinj hreg h2 hap (hpath _ hreq.2) hadj
    · exact apart_sound C hT h1 hinj hreg h2 hap (hpath _ hreq.1) (P.tri.adj_symm hadj)
  | some c =>
    refine chk_sound S hT C hφ hinj hlt15 hreg hbad (fun p hp => ?_) hnd hds hdeg
      (show chk (F.badOf u) (F.dsOf u) (F.wordOf u) c = true from hchk)
    have hlab : ∀ i < F.degs.length, i < 15 := fun i hi => by omega
    rcases List.mem_append.mp hp with hp | hp
    · have := s8 p (List.mem_append_left _ hp)
      simp only [Nat.blt_eq] at this
      exact ⟨hlab _ this.1, hlab _ this.2⟩
    · obtain ⟨h1, h2⟩ := leafBad_mem F u _ _ hp
      obtain ⟨s, hs, e⟩ := (hds p.1).mp (by
        rw [PFam.dsOf, List.map_append]
        exact List.mem_append_right _ h1)
      have h3 := s6 _ h2
      rw [Nat.blt_eq] at h3
      exact ⟨e ▸ hlt15 s hs, hlab _ h3⟩
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
namespace PFam
variable {F : PFam} {l a n : ℕ}
def Row (F : PFam) (l a : ℕ) : Prop :=
  ∀ i, a ≤ i → i < F.mid.length → ∃ b n, b ≤ i ∧ i < b + n ∧ ∃ cs, F.piece l b n cs = true
theorem Row.last (h : ∃ cs, F.piece l a n cs = true) (hn : F.mid.length ≤ a + n) : F.Row l a :=
  fun i h1 h2 => ⟨a, n, h1, by omega, h⟩
theorem Row.step (h : ∃ cs, F.piece l a n cs = true) (h' : F.Row l (a + n)) : F.Row l a := by
  intro i h1 h2
  by_cases h3 : i < a + n
  · exact ⟨a, n, h1, h3, h⟩
  · exact h' i (by omega) h2
lemma runs_mem {us : List Word} {cs : List (Option Cert)} (h : F.runs us cs = true) {u : Word}
    (hu : u ∈ us) : ∃ c, chkF F.req (F.badOf u) (F.dsOf u) (F.wordOf u) c = true := by
  induction us generalizing cs with
  | nil => cases hu
  | cons v us ih =>
    cases cs with
    | nil => simp [runs] at h
    | cons c cs =>
      rw [runs, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨c, h.1⟩
      · exact ih h.2 hu
theorem good_of_rows (hs : F.side = true) (h : ∀ l ≤ F.units, F.Row l 0) : F.Good := by
  refine ⟨hs, fun u hu ok hf ht => ?_⟩
  obtain ⟨l, hl, h1⟩ := F.mem_candsL hs hu ok hf
  obtain ⟨i, hi, h2⟩ := F.candsL_split h1
  obtain ⟨b, n, h3, h4, cs, h5⟩ := h l hl i (Nat.zero_le _) hi
  obtain ⟨c, hc⟩ := runs_mem h5 (List.mem_filter.mpr ⟨h2 b n h3 h4, ht⟩)
  exact ⟨c, chkF_sound hc⟩
end PFam
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
abbrev nn : Option Cert := some .num
abbrev aa : Option Cert := some .adj
abbrev rr : Option Cert := none
abbrev ww (l : LDart) (U : List ℕ) (W : List (ℕ × ℕ)) : Option Cert := some (.wt l U W)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4
set_option maxRecDepth 100000 in
private lemma nbeq (a b : ℕ) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]
set_option maxRecDepth 100000 in
def bt (N i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight N i) 1) 1
set_option maxRecDepth 100000 in
lemma bt_eq (N i : ℕ) : bt N i = N.testBit i := by
  rw [Bool.eq_iff_iff]
  unfold bt
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  change Nat.beq ((N >>> i) &&& 1) 1 = true ↔ _
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; rfl⟩
set_option maxRecDepth 100000 in
def al4D (m i : ℕ) (f : ℕ → Bool) : Bool :=
  ev (Nat.shiftRight m i) fun x => Nat.beq (Nat.land x 15) 0 ||
    (cond (Nat.beq (Nat.land x 1) 0) true (f i) &&
    (cond (Nat.beq (Nat.land x 2) 0) true (f (Nat.add i 1)) &&
    (cond (Nat.beq (Nat.land x 4) 0) true (f (Nat.add i 2)) &&
    cond (Nat.beq (Nat.land x 8) 0) true (f (Nat.add i 3)))))
set_option maxRecDepth 100000 in
def alD (m : ℕ) (f : ℕ → Bool) : Bool :=
  cond (Nat.beq m 32768) (f 15) (al4D m 0 f && (al4D m 4 f && (al4D m 8 f && al4D m 12 f)))
set_option maxRecDepth 100000 in
private lemma cond_bit (m i j : ℕ) (b : Bool) :
    cond (Nat.beq (Nat.land (Nat.shiftRight m i) (2 ^ j)) 0) true b =
      (!(m.testBit (i + j)) || b) := by
  have e : Nat.land (Nat.shiftRight m i) (2 ^ j) =
      2 ^ j * ((m >>> i).testBit j).toNat := by
    rw [mul_comm]
    exact Nat.and_two_pow (m >>> i) j
  rw [e, Nat.testBit_shiftRight]
  cases m.testBit (i + j)
  · simp
  · have : Nat.beq (2 ^ j) 0 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]
      exact (Nat.two_pow_pos j).ne'
    simp [this]
set_option maxRecDepth 100000 in
lemma al_eq : al = alD := by
  funext m f
  have h : ∀ i, al4 m i f = al4D m i f := fun i => by
    have h0 := cond_bit m i 0 (f i)
    have h1 := cond_bit m i 1 (f (Nat.add i 1))
    have h2 := cond_bit m i 2 (f (Nat.add i 2))
    have h3 := cond_bit m i 3 (f (Nat.add i 3))
    rw [show (2 : ℕ) ^ 0 = 1 from rfl, Nat.add_zero] at h0
    rw [show (2 : ℕ) ^ 1 = 2 from rfl] at h1
    rw [show (2 : ℕ) ^ 2 = 4 from rfl] at h2
    rw [show (2 : ℕ) ^ 3 = 8 from rfl] at h3
    unfold al4 al4D
    rw [ev_eq, h0, h1, h2, h3]
  unfold al alD
  simp only [h]
set_option maxRecDepth 100000 in
def tstD (K U W B E : ℕ) (k k1 k2 k3 k4 k5 o1 o2 o3 o4 p : ℕ) : Bool :=
  ev (Nat.sub (Nat.add p o1) 20) fun p1 => ev (Nat.sub (Nat.add p o2) 20) fun p2 =>
  ev (Nat.sub (Nat.add p o3) 20) fun p3 => ev (wd W p) fun a => ev (wd W p1) fun b =>
  ev (wd W p2) fun c => ev (wd W p3) fun d => ev (km K p k) fun mt => ev (km K p1 k2) fun mh =>
  ev (km K p2 k4) fun mo => ev (Nat.land mt (km K p k5)) fun mt' =>
  ev (Nat.land mh (km K p1 k3)) fun mh' => ev (km K p3 k1) fun mo' =>
  alD mt (fun t => ev (wk U a t) fun wt => ev (Nat.mul 16 t) fun t16 => alD mh fun h =>
    bt B (Nat.add t16 h) ||
    ev (wk U b h) fun wh => Nat.ble wt (Nat.add 576 wh) && alD mo fun o =>
      Nat.ble (Nat.add wt wh) (Nat.add 480 (Nat.mul 2 (wk U c o))) ||
        bt B (Nat.add t16 o) || bt B (Nat.add (Nat.mul 16 h) o)) &&
  (Nat.ble 3 k || alD mt' fun t => ev (wk U a t) fun wt => ev (Nat.mul 16 t) fun t16 =>
    alD mh' fun h => bt E (Nat.add t16 h) ||
    ev (wk U b h) fun wh => alD mo fun o => alD mo' fun o' =>
      Nat.ble (Nat.add wt wh) (Nat.add 240 (Nat.add (wk U c o) (wk U d o'))) ||
        bt B (Nat.add t16 o) || bt B (Nat.add (Nat.mul 16 h) o) ||
        bt B (Nat.add t16 o') || bt B (Nat.add (Nat.mul 16 h) o')) &&
  (Nat.ble 3 k || cond (bt mt 15) (ev (Nat.sub (Nat.add p o4) 20) fun p4 => ev (wd W p4) fun e =>
    alD mh fun h => alD (km K p4 k5) fun h' =>
      Nat.ble (Nat.mul 2 a) (Nat.add 576 (Nat.add (wk U b h) (wk U e h')))) true)
set_option maxRecDepth 100000 in
lemma tstD_eq : tstD = tst := by
  funext K U W B E k k1 k2 k3 k4 k5 o1 o2 o3 o4 p
  unfold tstD tst
  simp only [ev_eq, al_eq, bt_eq, Nat.add_eq, Nat.mul_eq]
  refine congrArg _ ?_
  cases (km K p k).testBit 15 <;> simp
set_option maxRecDepth 100000 in
def InR (U m : ℕ) : Prop := ∀ x < 15, m.testBit x = true → 1808 ≤ wk U 0 x ∧ wk U 0 x ≤ 2288
set_option maxRecDepth 100000 in
lemma al_intro {m : ℕ} {f : ℕ → Bool} (h : ∀ i ≤ 15, m.testBit i = true → f i = true) :
    al m f = true := by
  unfold al
  cases hm : Nat.beq m 32768
  · have h4 : ∀ i ≤ 12, al4 m i f = true := fun i hi => by
      have k : ∀ j ≤ 15, (!(m.testBit j) || f j) = true := fun j hj => by
        cases e : m.testBit j
        · rfl
        · exact h j hj e
      unfold al4
      simp only [Nat.add_eq]
      rw [k i (by omega), k (i + 1) (by omega), k (i + 2) (by omega), k (i + 3) (by omega)]
      simp
    simp [h4]
  · have e := Nat.eq_of_beq_eq_true hm
    subst e
    exact h 15 le_rfl (by decide)
set_option maxRecDepth 100000 in
lemma wk_range {U m x : ℕ} (h : InR U m) (hx : x ≤ 15) (hb : m.testBit x = true) :
    1808 ≤ wk U 2048 x ∧ wk U 2048 x ≤ 2288 := by
  by_cases h15 : x = 15
  · subst h15
    have e : wk U 2048 15 = 2048 := rfl
    omega
  · have hk : Nat.beq x 15 = false := by
      rw [← Bool.not_eq_true]; exact fun e => h15 (Nat.eq_of_beq_eq_true e)
    have := h x (by omega) hb
    unfold wk at this ⊢
    rw [hk] at this ⊢
    exact this
set_option maxRecDepth 100000 in
lemma wk_off {U x : ℕ} (hb : (32768 : ℕ).testBit x = true) : wk U 2048 x = 2048 := by
  rw [show (32768 : ℕ) = 2 ^ 15 from rfl, Nat.testBit_two_pow] at hb
  have : x = 15 := by simpa [eq_comm] using hb
  subst this
  rfl
set_option maxRecDepth 100000 in
def One (m n : ℕ) : Prop := m = 32768 ∨ n = 32768
set_option maxRecDepth 100000 in
lemma tst_triv {K U B E k k1 k2 k3 k4 k5 o1 o2 o3 o4 p : ℕ} (h : ∀ q j, InR U (km K q j))
    (h12 : One (km K p k) (km K (Nat.sub (Nat.add p o1) 20) k2))
    (h13 : One (km K p k) (km K (Nat.sub (Nat.add p o2) 20) k4))
    (h23 : One (km K (Nat.sub (Nat.add p o1) 20) k2) (km K (Nat.sub (Nat.add p o2) 20) k4))
    (h14 : One (km K p k) (km K (Nat.sub (Nat.add p o3) 20) k1))
    (h24 : One (km K (Nat.sub (Nat.add p o1) 20) k2) (km K (Nat.sub (Nat.add p o3) 20) k1))
    (h34 : One (km K (Nat.sub (Nat.add p o2) 20) k4) (km K (Nat.sub (Nat.add p o3) 20) k1)) :
    tst K U 0 B E k k1 k2 k3 k4 k5 o1 o2 o3 o4 p = true := by
  unfold tst
  simp only [ev_eq, wd_zero]
  set p1 := Nat.sub (Nat.add p o1) 20 with hp1
  set p2 := Nat.sub (Nat.add p o2) 20 with hp2
  set p3 := Nat.sub (Nat.add p o3) 20 with hp3
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine al_intro fun t ht bt => al_intro fun x hx bx => ?_
    rw [Bool.or_eq_true]
    refine Or.inr ?_
    have rt := wk_range (h p k) ht bt
    have rx := wk_range (h p1 k2) hx bx
    have c12 : wk U 2048 t = 2048 ∨ wk U 2048 x = 2048 := by
      rcases h12 with e | e
      · exact Or.inl (wk_off (e ▸ bt))
      · exact Or.inr (wk_off (e ▸ bx))
    rw [Bool.and_eq_true, Nat.ble_eq]
    refine ⟨by simp only [Nat.add_eq]; omega, al_intro fun o ho bo => ?_⟩
    have ro := wk_range (h p2 k4) ho bo
    have c13 : wk U 2048 t = 2048 ∨ wk U 2048 o = 2048 := by
      rcases h13 with e | e
      · exact Or.inl (wk_off (e ▸ bt))
      · exact Or.inr (wk_off (e ▸ bo))
    have c23 : wk U 2048 x = 2048 ∨ wk U 2048 o = 2048 := by
      rcases h23 with e | e
      · exact Or.inl (wk_off (e ▸ bx))
      · exact Or.inr (wk_off (e ▸ bo))
    have : Nat.ble (Nat.add (wk U 2048 t) (wk U 2048 x))
        (Nat.add 480 (Nat.mul 2 (wk U 2048 o))) = true := by
      rw [Nat.ble_eq]; simp only [Nat.add_eq, Nat.mul_eq]; omega
    rw [this]; rfl
  · rw [Bool.or_eq_true]
    refine Or.inr (al_intro fun t ht bt => al_intro fun x hx bx => ?_)
    rw [Bool.or_eq_true]
    refine Or.inr (al_intro fun o ho bo => al_intro fun o' ho' bo' => ?_)
    have bt' : (km K p k).testBit t = true := by
      change (km K p k &&& km K p k5).testBit t = true at bt
      rw [Nat.testBit_land, Bool.and_eq_true] at bt
      exact bt.1
    have bx' : (km K p1 k2).testBit x = true := by
      change (km K p1 k2 &&& km K p1 k3).testBit x = true at bx
      rw [Nat.testBit_land, Bool.and_eq_true] at bx
      exact bx.1
    have rt := wk_range (h p k) ht bt'
    have rx := wk_range (h p1 k2) hx bx'
    have ro := wk_range (h p2 k4) ho bo
    have ro' := wk_range (h p3 k1) ho' bo'
    have c12 : wk U 2048 t = 2048 ∨ wk U 2048 x = 2048 := by
      rcases h12 with e | e
      · exact Or.inl (wk_off (e ▸ bt'))
      · exact Or.inr (wk_off (e ▸ bx'))
    have c13 : wk U 2048 t = 2048 ∨ wk U 2048 o = 2048 := by
      rcases h13 with e | e
      · exact Or.inl (wk_off (e ▸ bt'))
      · exact Or.inr (wk_off (e ▸ bo))
    have c23 : wk U 2048 x = 2048 ∨ wk U 2048 o = 2048 := by
      rcases h23 with e | e
      · exact Or.inl (wk_off (e ▸ bx'))
      · exact Or.inr (wk_off (e ▸ bo))
    have c14 : wk U 2048 t = 2048 ∨ wk U 2048 o' = 2048 := by
      rcases h14 with e | e
      · exact Or.inl (wk_off (e ▸ bt'))
      · exact Or.inr (wk_off (e ▸ bo'))
    have c24 : wk U 2048 x = 2048 ∨ wk U 2048 o' = 2048 := by
      rcases h24 with e | e
      · exact Or.inl (wk_off (e ▸ bx'))
      · exact Or.inr (wk_off (e ▸ bo'))
    have c34 : wk U 2048 o = 2048 ∨ wk U 2048 o' = 2048 := by
      rcases h34 with e | e
      · exact Or.inl (wk_off (e ▸ bo))
      · exact Or.inr (wk_off (e ▸ bo'))
    have : Nat.ble (Nat.add (wk U 2048 t) (wk U 2048 x))
        (Nat.add 240 (Nat.add (wk U 2048 o) (wk U 2048 o'))) = true := by
      rw [Nat.ble_eq]; simp only [Nat.add_eq]; omega
    rw [this]; rfl
  · rw [Bool.or_eq_true]
    refine Or.inr (al_intro fun x hx bx => al_intro fun x' hx' bx' => ?_)
    have rx := wk_range (h p1 k2) hx bx
    have rx' := wk_range (h _ k5) hx' bx'
    rw [Nat.ble_eq]; simp only [Nat.add_eq, Nat.mul_eq]; omega
set_option maxRecDepth 100000 in
noncomputable def cornG (w : Word) (p k : ℕ) : ℕ :=
  crnF (α := ℕ → ℕ) (fun _ q i A G => ev (Nat.lor G (Nat.shiftLeft 1 (Nat.add q (Nat.mul 400 i))))
    fun G' => A G') (fun G => G) w p k 0
set_option maxRecDepth 100000 in
def two (a b c d : ℕ) : ℕ :=
  ev a fun a => ev b fun b => ev c fun c => ev d fun d =>
    Nat.lor (Nat.land a b) (Nat.lor (Nat.land c d) (Nat.land (Nat.lor a b) (Nat.lor c d)))
set_option maxRecDepth 100000 in
def brd (H j o : ℕ) : ℕ := Nat.shiftRight H (Nat.sub (Nat.add (Nat.mul 400 (Nat.add j 1)) o) 20)
set_option maxRecDepth 100000 in
def need (H k k1 k2 k4 o1 o2 o3 : ℕ) : ℕ :=
  two (brd H k 20) (brd H k2 o1) (brd H k4 o2) (brd H k1 o3)
set_option maxRecDepth 100000 in
def boxC (K U B E H : ℕ) : Bool :=
  ev (need H 0 1 2 4 21 40 1) fun n0 => ev (need H 1 2 3 5 40 39 21) fun n1 =>
  ev (need H 2 3 4 0 39 19 40) fun n2 => ev (need H 3 4 5 1 19 0 39) fun n3 =>
  ev (need H 4 5 0 2 0 1 19) fun n4 => ev (need H 5 0 1 3 1 21 0) fun n5 =>
  ev (Nat.lor n0 (Nat.lor n1 (Nat.lor n2 (Nat.lor n3 (Nat.lor n4 n5))))) fun n =>
  boxP.all fun p => !(bt n p) || ev p fun p =>
    (!(bt n0 p) || tstD K U 0 B E 0 1 2 3 4 5 21 40 1 19 p) &&
    (!(bt n1 p) || tstD K U 0 B E 1 2 3 4 5 0 40 39 21 0 p) &&
    (!(bt n2 p) || tstD K U 0 B E 2 3 4 5 0 1 39 19 40 1 p) &&
    (!(bt n3 p) || tstD K U 0 B E 3 4 5 0 1 2 19 0 39 21 p) &&
    (!(bt n4 p) || tstD K U 0 B E 4 5 0 1 2 3 0 1 19 40 p) &&
    (!(bt n5 p) || tstD K U 0 B E 5 0 1 2 3 4 1 21 0 39 p)
set_option maxRecDepth 100000 in
lemma bt_two (a b c d p : ℕ) : bt (two a b c d) p = false →
    (bt a p = false ∨ bt b p = false) ∧ (bt a p = false ∨ bt c p = false) ∧
    (bt b p = false ∨ bt c p = false) ∧ (bt a p = false ∨ bt d p = false) ∧
    (bt b p = false ∨ bt d p = false) ∧ (bt c p = false ∨ bt d p = false) := by
  have e : two a b c d = (a &&& b) ||| ((c &&& d) ||| ((a ||| b) &&& (c ||| d))) := by
    simp only [two, ev_eq]; rfl
  simp only [bt_eq, e, Nat.testBit_lor, Nat.testBit_land]
  cases a.testBit p <;> cases b.testBit p <;> cases c.testBit p <;> cases d.testBit p <;> simp
set_option maxRecDepth 100000 in
lemma bt_brd {G j o p : ℕ} (hp : 20 ≤ p + o) :
    bt (brd (Nat.shiftLeft G 400) j o) p = bt G (Nat.sub (Nat.add p o) 20 + 400 * j) := by
  have e : brd (Nat.shiftLeft G 400) j o = (G <<< 400) >>> (400 * (j + 1) + o - 20) := rfl
  rw [bt_eq, bt_eq, e, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
  change (decide (400 ≤ 400 * (j + 1) + o - 20 + p) &&
    G.testBit (400 * (j + 1) + o - 20 + p - 400)) = G.testBit (p + o - 20 + 400 * j)
  rw [decide_eq_true (by omega), Bool.true_and]
  congr 1
  omega
set_option maxRecDepth 100000 in
lemma boxP_range {p : ℕ} (hp : p ∈ boxP) : 84 ≤ p ∧ p ≤ 336 := by
  unfold boxP at hp
  obtain ⟨b, hb, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at ha hb
  omega
set_option maxRecDepth 100000 in
lemma boxC_sound {K U B E G : ℕ} (h : ∀ q j, InR U (km K q j))
    (hG : ∀ q j, q < 400 → bt G (q + 400 * j) = false → km K q j = 32768)
    (hb : boxC K U B E (Nat.shiftLeft G 400) = true) : boxTest K U 0 B E = true := by
  unfold boxC at hb
  simp only [ev_eq, tstD_eq] at hb
  rw [List.all_eq_true] at hb
  unfold boxTest
  refine List.all_eq_true.mpr fun p hp => ?_
  have hr := boxP_range hp
  have key : ∀ k k1 k2 k3 k4 k5 o1 o2 o3 o4 : ℕ, o1 ≤ 40 → o2 ≤ 40 → o3 ≤ 40 →
      (bt (need (Nat.shiftLeft G 400) k k1 k2 k4 o1 o2 o3) p = true →
        tst K U 0 B E k k1 k2 k3 k4 k5 o1 o2 o3 o4 p = true) →
      tst K U 0 B E k k1 k2 k3 k4 k5 o1 o2 o3 o4 p = true := by
    intro k k1 k2 k3 k4 k5 o1 o2 o3 o4 h1 h2 h3 H
    cases hn : bt (need (Nat.shiftLeft G 400) k k1 k2 k4 o1 o2 o3) p
    swap
    · exact H hn
    have off : ∀ j o, o ≤ 40 → 20 ≤ p + o → bt (brd (Nat.shiftLeft G 400) j o) p = false →
        km K (Nat.sub (Nat.add p o) 20) j = 32768 := fun j o ho hpo e => by
      rw [bt_brd hpo] at e
      refine hG _ _ ?_ e
      change p + o - 20 < 400
      omega
    have off0 : bt (brd (Nat.shiftLeft G 400) k 20) p = false → km K p k = 32768 := fun e => by
      have := off k 20 (by omega) (by omega) e
      rwa [show Nat.sub (Nat.add p 20) 20 = p by change p + 20 - 20 = p; omega] at this
    have e1 := off k2 o1 h1 (by omega)
    have e2 := off k4 o2 h2 (by omega)
    have e3 := off k1 o3 h3 (by omega)
    obtain ⟨c12, c13, c23, c14, c24, c34⟩ := bt_two _ _ _ _ _ hn
    exact tst_triv h (c12.imp off0 e1) (c13.imp off0 e2) (c23.imp e1 e2) (c14.imp off0 e3)
      (c24.imp e1 e3) (c34.imp e2 e3)
  have one : ∀ {a t : Bool}, (!a || t) = true → a = true → t = true := by
    intro a t h1 h2; rw [h2] at h1; exact h1
  have hp' := hb p hp
  set n0 := need (Nat.shiftLeft G 400) 0 1 2 4 21 40 1 with e0
  set n1 := need (Nat.shiftLeft G 400) 1 2 3 5 40 39 21 with e1
  set n2 := need (Nat.shiftLeft G 400) 2 3 4 0 39 19 40 with e2
  set n3 := need (Nat.shiftLeft G 400) 3 4 5 1 19 0 39 with e3
  set n4 := need (Nat.shiftLeft G 400) 4 5 0 2 0 1 19 with e4
  set n5 := need (Nat.shiftLeft G 400) 5 0 1 3 1 21 0 with e5
  have all : (bt n0 p = true ∨ bt n1 p = true ∨ bt n2 p = true ∨ bt n3 p = true ∨
      bt n4 p = true ∨ bt n5 p = true) →
      bt (Nat.lor n0 (Nat.lor n1 (Nat.lor n2 (Nat.lor n3 (Nat.lor n4 n5))))) p = true := by
    intro h
    simp only [bt_eq] at h ⊢
    change (n0 ||| (n1 ||| (n2 ||| (n3 ||| (n4 ||| n5))))).testBit p = true
    simpa only [Nat.testBit_lor, Bool.or_eq_true] using h
  have conj : (bt n0 p = true ∨ bt n1 p = true ∨ bt n2 p = true ∨ bt n3 p = true ∨
      bt n4 p = true ∨ bt n5 p = true) →
      ((((( (!bt n0 p || tst K U 0 B E 0 1 2 3 4 5 21 40 1 19 p) = true ∧
        (!bt n1 p || tst K U 0 B E 1 2 3 4 5 0 40 39 21 0 p) = true) ∧
        (!bt n2 p || tst K U 0 B E 2 3 4 5 0 1 39 19 40 1 p) = true) ∧
        (!bt n3 p || tst K U 0 B E 3 4 5 0 1 2 19 0 39 21 p) = true) ∧
        (!bt n4 p || tst K U 0 B E 4 5 0 1 2 3 0 1 19 40 p) = true) ∧
        (!bt n5 p || tst K U 0 B E 5 0 1 2 3 4 1 21 0 39 p) = true) := by
    intro h
    have := one hp' (all h)
    rwa [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.and_eq_true] at this
  rw [ev_eq, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine key 0 1 2 3 4 5 21 40 1 19 (by omega) (by omega) (by omega) fun hn => ?_
    rw [← e0] at hn
    exact one (conj (Or.inl hn)).1.1.1.1.1 hn
  · refine key 1 2 3 4 5 0 40 39 21 0 (by omega) (by omega) (by omega) fun hn => ?_
    rw [← e1] at hn
    exact one (conj (Or.inr (Or.inl hn))).1.1.1.1.2 hn
  · refine key 2 3 4 5 0 1 39 19 40 1 (by omega) (by omega) (by omega) fun hn => ?_
    rw [← e2] at hn
    exact one (conj (Or.inr (Or.inr (Or.inl hn)))).1.1.1.2 hn
  · refine key 3 4 5 0 1 2 19 0 39 21 (by omega) (by omega) (by omega) fun hn => ?_
    rw [← e3] at hn
    exact one (conj (Or.inr (Or.inr (Or.inr (Or.inl hn))))).1.1.2 hn
  · refine key 4 5 0 1 2 3 0 1 19 40 (by omega) (by omega) (by omega) fun hn => ?_
    rw [← e4] at hn
    exact one (conj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn)))))).1.2 hn
  · refine key 5 0 1 2 3 4 1 21 0 39 (by omega) (by omega) (by omega) fun hn => ?_
    rw [← e5] at hn
    exact one (conj (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn)))))).2 hn
set_option maxRecDepth 100000 in
private lemma all_congr' {α : Type} {L : List α} {f g : α → Bool} (h : ∀ x ∈ L, f x = g x) :
    L.all f = L.all g := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun x hx => by rw [h x hx]
set_option maxRecDepth 100000 in
def cl (c n : ℕ) : ℕ :=
  ev (Nat.div c 400) fun k => Nat.add (nxt (Nat.mod c 400) k)
    (Nat.mul 400 (Nat.mod (Nat.add k (Nat.add 3 (Nat.mul 5 n))) 6))
set_option maxRecDepth 100000 in
def cf (c : ℕ) : ℕ :=
  ev (Nat.div c 400) fun k => Nat.add (nxt (Nat.mod c 400) k)
    (Nat.mul 400 (Nat.mod (Nat.add k 2) 6))
set_option maxRecDepth 100000 in
def stepsC : ℕ → ℕ → Word → List (ℕ × ℕ × ℕ × ℕ)
  | _, _, [] => []
  | x, c, s :: w => (x, c, s.1, s.2) :: ev (cl c s.2) fun c' => stepsC s.1 c' w
set_option maxRecDepth 100000 in
def nextC (L : List (ℕ × ℕ × ℕ × ℕ)) (y x : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  L.filter fun t => Nat.beq t.1 y && Nat.beq t.2.2.1 x
set_option maxRecDepth 100000 in
def farC (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → ℕ × ℕ × ℕ × ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, s, n => bif Nat.ble n s.2.2.2 then [cl s.2.1 n] else
      ev (cl s.2.1 s.2.2.2) fun c =>
      (L.filter fun u => Nat.beq u.1 s.2.2.1 && Nat.beq u.2.1 c).flatMap fun u =>
        (nextC L u.2.2.1 s.2.2.1).flatMap fun t => farC L f t (Nat.sub n s.2.2.2)
set_option maxRecDepth 100000 in
def alC (K U c : ℕ) (f : ℕ → Bool) : Bool :=
  ev (cf c) fun c => ev (Nat.mod c 400) fun p =>
    alD (km K p (Nat.div c 400)) fun κ => ev (wk U 2048 κ) f
set_option maxRecDepth 100000 in
def treeC (K U : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  L.all fun s => (nextC L s.2.2.1 s.1).all fun t =>
    ev (Nat.add (wk U 0 s.1) (wk U 0 s.2.2.1)) fun a =>
      alC K U (cf s.2.1) fun o => alC K U (cf t.2.1) fun o' =>
        Nat.ble a (Nat.add (Nat.add 240 o) o')
set_option maxRecDepth 100000 in
def ringC (K U : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  L.all fun s => ev (Nat.mul 2 (wk U 0 s.2.2.1)) fun a => (List.range s.2.2.2).all fun k =>
    alC K U (cl s.2.1 (Nat.add k 1)) fun h => (farC L 4 s (Nat.add k 4)).all fun c' =>
      alC K U c' fun h' => Nat.ble a (Nat.add (Nat.add 576 h) h')
set_option maxRecDepth 100000 in
def codeS (s : ℕ × LDart × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ := (s.1, enc s.2.1, s.2.2.1, s.2.2.2)
set_option maxRecDepth 100000 in
lemma code_split {l : LDart} (hl : InBox 8 l.1) :
    Nat.mod (enc l) 400 = posc l.1 ∧ Nat.div (enc l) 400 = l.2.val := by
  have hp : posc l.1 < 400 := by unfold InBox at hl; unfold posc; omega
  change enc l % 400 = _ ∧ enc l / 400 = _
  rw [enc_eq]
  omega
set_option maxRecDepth 100000 in
lemma cl_enc {l : LDart} (hl : InBox 8 l.1) (n : ℕ) : cl (enc l) n = enc (lcrn l n) := by
  obtain ⟨h1, h2⟩ := code_split hl
  unfold cl
  rw [ev_eq, h1, h2, nxt_posc hl, val_turn]
  rfl
set_option maxRecDepth 100000 in
lemma cf_enc {l : LDart} (hl : InBox 8 l.1) : cf (enc l) = enc (stdFnext l) := by
  obtain ⟨h1, h2⟩ := code_split hl
  have hk : Nat.mod (Nat.add l.2.val 2) 6 = (l.2 + 2).val := by
    change _ = (l.2.val + (2 : ZMod 6).val) % 6
    rfl
  unfold cf
  rw [ev_eq, h1, h2, nxt_posc hl, hk]
  rfl
set_option maxRecDepth 100000 in
lemma inBox_lcrn {m n : ℤ} {l : LDart} (h : InBox m l.1) (hm : m + 1 ≤ n) (s : ℕ) :
    InBox n (lcrn l s).1 := by
  have hr : ∀ k : ZMod 6, -1 ≤ (Eisenstein.rot k).re ∧ (Eisenstein.rot k).re ≤ 1 ∧
      -1 ≤ (Eisenstein.rot k).im ∧ (Eisenstein.rot k).im ≤ 1 := by decide
  have := hr l.2
  change InBox n (l.1 + Eisenstein.rot l.2)
  unfold InBox at h ⊢
  change -n ≤ l.1.re + (Eisenstein.rot l.2).re ∧ l.1.re + (Eisenstein.rot l.2).re ≤ n ∧
    -n ≤ l.1.im + (Eisenstein.rot l.2).im ∧ l.1.im + (Eisenstein.rot l.2).im ≤ n
  omega
set_option maxRecDepth 100000 in
lemma inBox_next {m n : ℤ} {l : LDart} (h : InBox m l.1) (hm : m + 1 ≤ n) :
    InBox n (stdFnext l).1 :=
  inBox_lcrn (l := l) h hm 0
set_option maxRecDepth 100000 in
def Near5 (L : List (ℕ × LDart × ℕ × ℕ)) : Prop := ∀ s ∈ L, InBox 5 s.2.1.1
set_option maxRecDepth 100000 in
lemma near_steps (x : ℕ) (l : LDart) (w : Word) (h : ∀ d ∈ ldarts l w, InBox 5 d.1) :
    Near5 (steps x l w) := by
  induction w generalizing x l with
  | nil => exact fun _ hs => (List.not_mem_nil hs).elim
  | cons s w ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h _ List.mem_cons_self
    · exact ih _ _ (fun d hd => h d (List.mem_cons_of_mem _ hd)) t ht
set_option maxRecDepth 100000 in
lemma stepsC_eq (x : ℕ) (l : LDart) (w : Word) (h : ∀ d ∈ ldarts l w, InBox 5 d.1) :
    stepsC x (enc l) w = (steps x l w).map codeS := by
  induction w generalizing x l with
  | nil => rfl
  | cons s w ih =>
    have hl : InBox 8 l.1 := inBox_weaken (by omega) (h l List.mem_cons_self)
    rw [stepsC, ev_eq, cl_enc hl, ih _ _ fun d hd => h d (List.mem_cons_of_mem _ hd)]
    rfl
set_option maxRecDepth 100000 in
lemma nextC_eq (L : List (ℕ × LDart × ℕ × ℕ)) (y x : ℕ) :
    nextC (L.map codeS) y x = (nextS L y x).map codeS := by
  unfold nextC nextS
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun t _ => ?_)
  simp only [Function.comp_apply, codeS, nbeq]
set_option maxRecDepth 100000 in
lemma farC_eq (L : List (ℕ × LDart × ℕ × ℕ)) (hL : Near5 L) (f : ℕ) (s : ℕ × LDart × ℕ × ℕ)
    (hs : s ∈ L) (n : ℕ) :
    farC (L.map codeS) f (codeS s) n = (farL L f s n).map enc ∧
      ∀ l ∈ farL L f s n, InBox 6 l.1 := by
  induction f generalizing s n with
  | zero => exact ⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩
  | succ f ih =>
    have h8 : InBox 8 s.2.1.1 := inBox_weaken (by omega) (hL s hs)
    have h6 : ∀ m, InBox 6 (lcrn s.2.1 m).1 := fun m => inBox_lcrn (hL s hs) (by omega) m
    rw [farC, farL]
    by_cases hn : n ≤ s.2.2.2
    · have e : Nat.ble n (codeS s).2.2.2 = true := Nat.ble_eq.mpr hn
      rw [e, cond_true, if_pos hn]
      refine ⟨by rw [List.map_cons, List.map_nil, ← cl_enc h8]; rfl, fun l hl => ?_⟩
      rw [List.mem_singleton] at hl
      subst hl
      exact h6 n
    · have e : Nat.ble n (codeS s).2.2.2 = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; exact hn
      rw [e, cond_false, if_neg hn, ev_eq]
      have flt : (L.map codeS).filter (fun u => Nat.beq u.1 (codeS s).2.2.1 &&
          Nat.beq u.2.1 (cl (codeS s).2.1 (codeS s).2.2.2)) =
          (L.filter fun u => u.1 == s.2.2.1 && u.2.1 == lcrn s.2.1 s.2.2.2).map codeS := by
        rw [List.filter_map]
        refine congrArg _ (List.filter_congr fun u hu => ?_)
        simp only [Function.comp_apply, codeS, ← nbeq u.1]
        congr 1
        rw [cl_enc h8, Bool.eq_iff_iff, beq_iff_eq]
        exact ⟨fun e => enc_inj (inBox_weaken (by omega) (hL u hu))
          (inBox_weaken (by omega) (h6 _)) (Nat.eq_of_beq_eq_true e),
          fun e => by rw [e]; exact Nat.beq_refl _⟩
      rw [flt]
      have inner : ∀ u : ℕ × LDart × ℕ × ℕ,
          (nextC (L.map codeS) (codeS u).2.2.1 (codeS s).2.2.1).flatMap
              (fun t => farC (L.map codeS) f t (Nat.sub n (codeS s).2.2.2)) =
            ((nextS L u.2.2.1 s.2.2.1).flatMap fun t => farL L f t (n - s.2.2.2)).map enc ∧
          ∀ l ∈ (nextS L u.2.2.1 s.2.2.1).flatMap fun t => farL L f t (n - s.2.2.2),
            InBox 6 l.1 := by
        intro u
        have hm : ∀ t ∈ nextS L u.2.2.1 s.2.2.1, t ∈ L := fun t ht => List.mem_of_mem_filter ht
        refine ⟨?_, fun l hl => ?_⟩
        · change (nextC (L.map codeS) u.2.2.1 s.2.2.1).flatMap _ = _
          rw [nextC_eq, List.flatMap_map, List.map_flatMap]
          exact List.flatMap_congr fun t ht => (ih t (hm t ht) _).1
        · obtain ⟨t, ht, hl⟩ := List.mem_flatMap.mp hl
          exact (ih t (hm t ht) _).2 l hl
      refine ⟨?_, fun l hl => ?_⟩
      · rw [List.flatMap_map, List.map_flatMap]
        exact List.flatMap_congr fun u _ => (inner u).1
      · obtain ⟨u, -, hl⟩ := List.mem_flatMap.mp hl
        exact (inner u).2 l hl
set_option maxRecDepth 100000 in
lemma alC_eq (K U : ℕ) {l : LDart} (hl : InBox 7 l.1) (g : ℕ → Bool) :
    alC K U (enc l) g = alK K U 0 (stdFnext l) fun _ o => g o := by
  unfold alC alK
  simp only [← al_eq, ev_eq, wd_zero, cf_enc (inBox_weaken (show (7 : ℤ) ≤ 8 by omega) hl)]
  rfl
set_option maxRecDepth 100000 in
lemma treeC_eq (K U : ℕ) (L : List (ℕ × LDart × ℕ × ℕ)) (hL : Near5 L) :
    treeC K U (L.map codeS) = treeTest K U 0 L := by
  unfold treeC treeTest
  rw [List.all_map]
  refine all_congr' fun s hs => ?_
  change (nextC (L.map codeS) s.2.2.1 s.1).all _ = _
  rw [nextC_eq, List.all_map]
  refine all_congr' fun t ht => ?_
  have ht' : t ∈ L := List.mem_of_mem_filter ht
  have nx : ∀ u ∈ L, cf (enc u.2.1) = enc (stdFnext u.2.1) ∧ InBox 7 (stdFnext u.2.1).1 :=
    fun u hu => ⟨cf_enc (inBox_weaken (by omega) (hL u hu)), inBox_next (hL u hu) (by omega)⟩
  change (ev (Nat.add (wk U 0 s.1) (wk U 0 s.2.2.1)) fun a =>
    alC K U (cf (enc s.2.1)) fun o => alC K U (cf (enc t.2.1)) fun o' =>
      Nat.ble a (Nat.add (Nat.add 240 o) o')) = _
  rw [ev_eq, ev_eq, (nx s hs).1, (nx t ht').1, alC_eq K U (nx s hs).2]
  refine congrArg _ (funext fun _ => funext fun o => ?_)
  rw [alC_eq K U (nx t ht').2]
  rfl
set_option maxRecDepth 100000 in
lemma ringC_eq (K U : ℕ) (L : List (ℕ × LDart × ℕ × ℕ)) (hL : Near5 L) :
    ringC K U (L.map codeS) = ringTest K U 0 L := by
  unfold ringC ringTest
  rw [List.all_map]
  refine all_congr' fun s hs => ?_
  change (ev (Nat.mul 2 (wk U 0 s.2.2.1)) fun a => (List.range s.2.2.2).all fun k =>
    alC K U (cl (enc s.2.1) (Nat.add k 1)) fun h =>
      (farC (L.map codeS) 4 (codeS s) (Nat.add k 4)).all fun c' =>
        alC K U c' fun h' => Nat.ble a (Nat.add (Nat.add 576 h) h')) = _
  rw [ev_eq, ev_eq]
  refine all_congr' fun k _ => ?_
  have h8 : InBox 8 s.2.1.1 := inBox_weaken (by omega) (hL s hs)
  rw [cl_enc h8, alC_eq K U (inBox_lcrn (hL s hs) (by omega) _)]
  refine congrArg _ (funext fun _ => funext fun h => ?_)
  obtain ⟨e, h6⟩ := farC_eq L hL 4 s hs (Nat.add k 4)
  rw [e, List.all_map]
  refine all_congr' fun l hl => ?_
  exact alC_eq K U (inBox_weaken (by omega) (h6 l hl)) _
set_option maxRecDepth 100000 in
def rngW (U : ℕ) (w : Word) : Bool :=
  w.all fun s => ev (wk U 0 s.1) fun a => Nat.ble 1808 a && Nat.ble a 2288
set_option maxRecDepth 100000 in
noncomputable def cheapW (bad ds : List (ℕ × ℕ)) (w : Word) (l : LDart) (U : List ℕ) : Bool :=
  nearL l && ev (Nat.mod (enc l) 400) fun p => ev (Nat.div (enc l) 400) fun k =>
    withK w p k fun K => ev (tabU U) fun U =>
    ev (bitsOf (badL bad)) fun B => ev (bitsOf (badL bad ++ treeL (lastL w) w)) fun E =>
      rngW U w && valTest U ds && ev (cl (enc l) 0) fun _ =>
        ev (stepsC (lastL w) (enc l) w).length fun _ =>
          let L := stepsC (lastL w) (enc l) w
          treeC K U L && ringC K U L &&
            ev (cornG w p k) fun G => boxC K U B E (Nat.shiftLeft G 400)
set_option maxRecDepth 100000 in
lemma cornG_spec (w : Word) (l : LDart) (hl : InBox 5 l.1)
    (hd : ∀ d ∈ ldarts l w, InBox 5 d.1) (hc : ∀ c ∈ lcor l w, InBox 5 c.2.1) :
    ∀ c ∈ lcor l w, (cornG w (posc l.1) l.2.val).testBit (enc c.2) = true := by
  intro c hm
  have e : cornG w (posc l.1) l.2.val =
      (lcorR l w).foldl (fun G c => Nat.lor G (Nat.shiftLeft 1 (enc c.2))) 0 := by
    unfold cornG
    rw [crnF_eq (α := ℕ → ℕ) _ _ w l (inBox_weaken (by omega) hl)
      (fun d h => inBox_weaken (by omega) (hd d h)) (fun c h => inBox_weaken (by omega) (hc c h)),
      List.foldr_ext _ (fun c A G => A (Nat.lor G (Nat.shiftLeft 1 (enc c.2))))]
    · generalize (0 : ℕ) = G
      induction lcorR l w generalizing G with
      | nil => rfl
      | cons c L ih => exact ih _
    · intro c _ A
      funext G
      rw [ev_eq]
      rfl
  rw [e, testBit_foldl]
  refine Or.inr ⟨c, (mem_lcorR _ _ _).mpr hm, ?_⟩
  have : Nat.shiftLeft 1 (enc c.2) = 2 ^ enc c.2 := Nat.one_shiftLeft _
  rw [this, Nat.testBit_two_pow_self]
set_option maxRecDepth 100000 in
lemma testBit_km_keyT (LC : List (ℕ × LDart)) (LD : List LDart) (hlt : ∀ c ∈ LC, c.1 < 15)
    {q j x : ℕ} (hx : x < 15) (h : (km (keyT LC LD) q j).testBit x = true) :
    ∃ c ∈ LC, c.1 = x := by
  have e : km (keyT LC LD) q j =
      (keyT LC LD >>> (16 * (q + 400 * j))) % 2 ^ 16 ^^^ 2 ^ 15 := rfl
  rw [e, Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.xor_false,
    Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and, Nat.testBit_shiftRight,
    keyT, bitsOf_testBit, List.mem_append, List.mem_map, List.mem_map] at h
  rcases h with ⟨c, hc, e⟩ | ⟨c, _, e⟩
  · refine ⟨c, hc, ?_⟩
    have := hlt c hc
    omega
  · omega
set_option maxRecDepth 100000 in
lemma km_keyT_off (LC : List (ℕ × LDart)) (LD : List LDart) (hlt : ∀ c ∈ LC, c.1 < 15) (n : ℕ)
    (h : ∀ c ∈ LC, enc c.2 ≠ n) {q j : ℕ} (hn : q + 400 * j = n) :
    km (keyT LC LD) q j = 32768 := by
  have e : km (keyT LC LD) q j =
      (keyT LC LD >>> (16 * (q + 400 * j))) % 2 ^ 16 ^^^ 2 ^ 15 := rfl
  have z : (keyT LC LD >>> (16 * (q + 400 * j))) % 2 ^ 16 = 0 := by
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hn]
    by_cases hi : i < 16
    swap
    · rw [decide_eq_false hi, Bool.false_and]
    rw [decide_eq_true hi, Bool.true_and, ← Bool.not_eq_true, keyT, bitsOf_testBit,
      List.mem_append, List.mem_map, List.mem_map]
    rintro (⟨c, hc, e⟩ | ⟨c, hc, e⟩)
    · have := hlt c hc
      exact h c hc (by omega)
    · exact h c (List.mem_of_mem_filter hc) (by omega)
  rw [e, z, Nat.zero_xor]
  rfl
set_option maxRecDepth 100000 in
lemma pass_intro (f g : ℕ → ℕ → ℕ → ℕ → Bool) (w : Word) (l : LDart) (hl : InBox 5 l.1)
    (P M DT CT : ℕ) (h : pass w f (posc l.1) l.2.val P M DT CT = true)
    (hg : g (P + tot ((ldarts l w).flatMap dpos)) (M + tot ((ldarts l w).flatMap dneg))
      (DT + tot ((ldarts l w).map enc)) (CT + tot ((lcor l w).map fun c => enc c.2)) = true) :
    pass w g (posc l.1) l.2.val P M DT CT = true := by
  induction w generalizing l P M DT CT with
  | nil => simpa [ldarts, lcor, pass] using hg
  | cons s w ih =>
    have hq : nxt (posc l.1) l.2.val = posc (lcrn l s.2).1 :=
      nxt_posc (inBox_weaken (by omega) hl) l.2
    rw [pass_cons, Bool.and_eq_true, hq, val_next, step_pos, step_neg] at h ⊢
    obtain ⟨hn, h⟩ := h
    have h6 : InBox 9 (lcrn l s.2).1 := inBox_lcrn (l := l) hl (by omega) _
    refine ⟨hn, ih (lcrn l s.2) ((nearC_posc h6).mp hn) _ _ _ _ h ?_⟩
    have e1 : Nat.add DT (dig (Nat.add (posc l.1) (Nat.mul 400 l.2.val))) =
        DT + tot [enc l] := rfl
    have e2 : Nat.add CT (crnT (posc (lcrn l s.2).1) l.2.val s.2) =
        CT + tot ((List.range s.2).map fun j => enc (lcrn l (j + 1))) := by
      rw [← crnT_eq]; rfl
    rw [e1, e2]
    have e3 : ((List.range s.2).map fun k => (s.1, lcrn l (k + 1))).map (fun c => enc c.2) =
        (List.range s.2).map fun j => enc (lcrn l (j + 1)) := by
      rw [List.map_map]; rfl
    rw [ldarts, lcor, List.flatMap_cons, List.flatMap_cons, List.map_cons, List.map_append, e3,
      show enc l :: (ldarts (lcrn l s.2) w).map enc =
        [enc l] ++ (ldarts (lcrn l s.2) w).map enc from rfl,
      tot_append, tot_append, tot_append, tot_append] at hg
    simpa only [add_assoc] using hg
set_option maxRecDepth 100000 in
lemma withK_intro {w : Word} {l : LDart} (hl : InBox 9 l.1) {f g : ℕ → Bool}
    (h : withK w (enc l % 400) (enc l / 400) f = true)
    (hg : g (keyT (lcor l w) (ldarts l w)) = true) :
    withK w (enc l % 400) (enc l / 400) g = true := by
  obtain ⟨hs, h5, hd, hn, -⟩ := withK_spec hl h
  have hc : ∀ c ∈ lcor l w, InBox 5 c.2.1 := fun c hc => (near_of_mem hn hc).1
  have hp : posc l.1 < 400 := by unfold InBox at hl; unfold posc; omega
  have e1 : enc l % 400 = posc l.1 := by rw [enc_eq]; omega
  have e2 : enc l / 400 = l.2.val := by rw [enc_eq]; omega
  unfold withK at h ⊢
  rw [e1, e2] at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨a1, a2, a3, pass_intro _ _ w l h5 0 0 0 0 a4 ?_⟩
  simp only [zero_add]
  rw [keysF_eq w l hs h5 hd hc]
  exact hg
set_option maxRecDepth 100000 in
theorem cheapW_sound {bad ds : List (ℕ × ℕ)} {w : Word} {l : LDart} {U : List ℕ}
    (h : cheapW bad ds w l U = true) : fastW bad ds w l U [] = true := by
  simp only [cheapW, ev_eq, Bool.and_eq_true] at h
  obtain ⟨hl, h⟩ := h
  have hl' : InBox 9 l.1 := by
    simp only [nearL, decide_eq_true_eq] at hl
    exact hl
  have hp : posc l.1 < 400 := by unfold InBox at hl'; unfold posc; omega
  have e1 : enc l % 400 = posc l.1 := by rw [enc_eq]; omega
  have e2 : enc l / 400 = l.2.val := by rw [enc_eq]; omega
  rw [show Nat.mod (enc l) 400 = enc l % 400 from rfl,
    show Nat.div (enc l) 400 = enc l / 400 from rfl] at h
  obtain ⟨hsm, h5, hd, hn, h'⟩ := withK_spec hl' h
  simp only [Bool.and_eq_true] at h'
  obtain ⟨⟨hr, hv⟩, ⟨ht, hg⟩, hb⟩ := h'
  have hc : ∀ c ∈ lcor l w, InBox 5 c.2.1 := fun c hc => (near_of_mem hn hc).1
  have hlt : ∀ c ∈ lcor l w, c.1 < 15 := fun c hc => (near_of_mem hn hc).2
  have hS := near_steps (lastL w) l w hd
  rw [stepsC_eq _ _ _ hd, treeC_eq _ _ _ hS] at ht
  rw [stepsC_eq _ _ _ hd, ringC_eq _ _ _ hS] at hg
  have range : ∀ q j, InR (tabU U) (km (keyT (lcor l w) (ldarts l w)) q j) := by
    intro q j x hx hbit
    obtain ⟨c, hcm, rfl⟩ := testBit_km_keyT _ _ hlt hx hbit
    obtain ⟨s, hsw, e⟩ := lcor_label w l c hcm
    have := List.all_eq_true.mp hr s hsw
    rw [ev_eq, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
    rwa [← e]
  have off : ∀ q j, q < 400 → bt (cornG w (enc l % 400) (enc l / 400)) (q + 400 * j) = false →
      km (keyT (lcor l w) (ldarts l w)) q j = 32768 := by
    intro q j _ hbit
    refine km_keyT_off _ _ hlt _ (fun c hcm e => ?_) rfl
    rw [bt_eq, ← e, e1, e2, cornG_spec w l h5 hd hc c hcm] at hbit
    cases hbit
  have hbox := boxC_sound range off hb
  have hrim : (rimP.all fun p => Nat.beq (wd 0 p) 2048) = true :=
    List.all_eq_true.mpr fun p _ => by rw [wd_zero]; rfl
  unfold fastW
  rw [Bool.and_eq_true]
  refine ⟨hl, withK_intro hl' h ?_⟩
  simp only [ev_eq, Bool.and_eq_true]
  exact ⟨hv, hrim, ht, hg, hbox⟩
set_option maxRecDepth 100000 in
def hdD (K q i : ℕ) (f : ℕ → Bool) : Bool :=
  ev (km K (nxt q i) (Nat.mod (Nat.add i 2) 6)) fun m => alD m f
set_option maxRecDepth 100000 in
lemma hdD_eq : hdD = hdF := by
  funext K q i f
  unfold hdD hdF
  rw [al_eq]
set_option maxRecDepth 100000 in
noncomputable def cheapB (bad : List (ℕ × ℕ)) (w : Word) : Bool :=
  ev (bitsOf (badL bad)) fun B => withK w 210 0 fun K =>
    crnF (fun x q i A => hdD K q i (fun κ => bt B (Nat.add (Nat.mul 16 x) κ)) || A) false w 210 0
set_option maxRecDepth 100000 in
lemma cheapB_eq : cheapB = fastB := by
  funext bad w
  unfold cheapB fastB
  simp only [hdD_eq, bt_eq]
set_option maxRecDepth 100000 in
noncomputable def cheapA (w : Word) (x y : ℕ) : Bool :=
  Nat.blt y 15 && (w.any (fun s => Nat.beq s.1 x) && withK w 210 0 fun K =>
    crnF (fun z q i A => (!(Nat.beq z x) || hdD K q i fun κ => !(Nat.beq κ y)) && A) true w 210 0)
set_option maxRecDepth 100000 in
lemma cheapA_eq : cheapA = fastA := by
  funext w x y
  unfold cheapA fastA
  simp only [hdD_eq]
set_option maxRecDepth 100000 in
noncomputable def cheapF (req bad ds : List (ℕ × ℕ)) (w : Word) : Option Cert → Bool
  | some (.wt l U []) =>
    cond (rngW (tabU U) w) (cheapW bad ds w l U) (chkF req bad ds w (some (.wt l U [])))
  | some .adj => cheapB bad w
  | none => req.any fun p => cheapA w p.1 p.2 || cheapA w p.2 p.1
  | c => chkF req bad ds w c
set_option maxRecDepth 100000 in
theorem cheapF_sound {req bad ds : List (ℕ × ℕ)} {w : Word} {c : Option Cert}
    (h : cheapF req bad ds w c = true) : chkF req bad ds w c = true := by
  unfold cheapF at h
  split at h
  · rename_i l U
    cases hr : rngW (tabU U) w
    · rwa [hr] at h
    · rw [hr] at h
      exact cheapW_sound h
  · rw [cheapB_eq] at h; exact h
  · rw [cheapA_eq] at h; exact h
  · exact h
namespace Gen
open PFam
section
universe u v
variable {α : Type} {β : Type}
set_option maxRecDepth 100000 in
noncomputable def app (a b : List α) : List α :=
  List.rec (motive := fun _ => List α) b (fun x _ ih => x :: ih) a
set_option maxRecDepth 100000 in
noncomputable def fltr (p : α → Bool) (a : List α) : List α :=
  List.rec (motive := fun _ => List α) [] (fun x _ ih => cond (p x) (x :: ih) ih) a
set_option maxRecDepth 100000 in
noncomputable def mp (f : α → β) (a : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun x _ ih => f x :: ih) a
set_option maxRecDepth 100000 in
noncomputable def fr (f : α → β → β) (z : β) (a : List α) : β :=
  List.rec (motive := fun _ => β) z (fun x _ ih => f x ih) a
set_option maxRecDepth 100000 in
noncomputable def fm (f : α → List β) (a : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun x _ ih => app (f x) ih) a
set_option maxRecDepth 100000 in
noncomputable def rng (n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih s => s :: ih (Nat.succ s)) n 0
end
set_option maxRecDepth 100000 in
noncomputable def blkR (v : ℕ) (f : ℕ) : ℕ → ℕ → List Word :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List Word) (fun _ _ => [])
    (fun _ ih s n => cond (Nat.beq n 0) [[(v, s)]] (fm (fun a =>
      ev (Nat.sub s (Nat.add a 1)) fun t =>
      app (mp (fun b => (v, Nat.add a 1) :: (25, 5) :: b) (ih t (Nat.sub n 1)))
        (cond (Nat.ble 2 n)
          (mp (fun b => (v, Nat.add a 1) :: (24, 4) :: b) (ih t (Nat.sub n 2))) []))
      (rng (Nat.sub s 1)))) f
set_option maxRecDepth 100000 in
noncomputable def blk2R (v g m : ℕ) : List (ℕ × Word × Word) :=
  fm (fun a => fm (fun n₁ => fm (fun n₂ =>
    ev (Nat.add a 1) fun s => ev (Nat.sub g s) fun t => ev (Nat.add n₁ n₂) fun n =>
    fm (fun u => mp (fun d => (n, u, d)) (blkR v t t n₂)) (blkR v s s n₁))
      (rng (Nat.sub (Nat.add m 1) n₁))) (rng (Nat.add m 1))) (rng (Nat.sub g 1))
set_option maxRecDepth 100000 in
noncomputable def relR (L : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun p _ ih =>
    cond (cond (Nat.beq p.1 a) (Nat.beq p.2 b) false) true
      (cond (cond (Nat.beq p.1 b) (Nat.beq p.2 a) false) true ih)) L
set_option maxRecDepth 100000 in
noncomputable def beforeR (F : PFam) (h : ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun p _ ih => cond (Nat.beq p.1 h) [] (p.1 :: ih)) F.host
set_option maxRecDepth 100000 in
noncomputable def memR (z : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun a _ ih => cond (Nat.beq a z) true ih) L
set_option maxRecDepth 100000 in
noncomputable def clashR (F : PFam) (x y z : ℕ) : Bool :=
  cond (Nat.ble 20 x) (cond (Nat.ble 20 z) false (memR z (beforeR F y)))
    (cond (Nat.ble 20 z) (memR x (beforeR F y)) (cond (Nat.beq x z) true (relR F.bad x z)))
set_option maxRecDepth 100000 in
noncomputable def okR (F : PFam) (w : Word) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x t _ =>
    List.rec (motive := fun _ => Bool) true (fun y t' _ =>
      List.rec (motive := fun _ => ℕ × ℕ → ℕ × ℕ → Bool) (fun _ _ => true)
        (fun z _ ih x y =>
          cond (cond (Nat.beq y.2 1) (clashR F x.1 y.1 z.1) false) false (ih y z)) t' x y) t) w
set_option maxRecDepth 100000 in
noncomputable def mxR (F : PFam) (v : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun p _ ih => cond (Nat.beq p.1 v) p.2 ih) F.host
set_option maxRecDepth 100000 in
noncomputable def dgR (F : PFam) (v : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => List ℕ → ℕ) (fun L =>
    List.rec (motive := fun _ => ℕ) 0 (fun a _ _ => a) L)
    (fun _ ih L => List.rec (motive := fun _ => ℕ) 0 (fun _ t _ => ih t) L) v F.degs
set_option maxRecDepth 100000 in
noncomputable def minR (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
set_option maxRecDepth 100000 in
noncomputable def rcapsR (F : PFam) (N f : ℕ) : ℕ → List (ℕ × Word) :=
  Nat.rec (motive := fun _ => ℕ → List (ℕ × Word))
    (fun v => ev (dgR F v) fun g => fm (fun n =>
        fr (fun b A => cond (okR F b) ((n, b) :: A) A) [] (blkR v g g n))
      (rng (Nat.add (minR N (mxR F v)) 1)))
    (fun _ ih v => ev (dgR F v) fun g => ev (mxR F v) fun m =>
      fm (fun r =>
        fr (fun b A => let w := app b.2.1 (app r.2 b.2.2)
          cond (okR F w) ((Nat.add r.1 b.1, w) :: A) A) [] (blk2R v g (minR (Nat.sub N r.1) m)))
        (ih (Nat.succ v))) f
set_option maxRecDepth 100000 in
noncomputable def lcapsR (F : PFam) (N : ℕ) (v : ℕ) : List (ℕ × Word × Word) :=
  Nat.rec (motive := fun _ => List (ℕ × Word × Word))
    (ev (dgR F 0) fun g => fm (fun n =>
        fr (fun b A => cond (okR F b) ((n, b, []) :: A) A) [] (blkR 0 g g n))
      (rng (Nat.add (minR N (mxR F 0)) 1)))
    (fun v ih => ev (Nat.succ v) fun u => ev (dgR F u) fun g => ev (mxR F u) fun m =>
      fm (fun r => fr (fun b A => let q := app b.2.2 r.2.1
          let p := app r.2.2 b.2.1
          cond (cond (okR F q) (okR F p) false) ((Nat.add r.1 b.1, q, p) :: A) A) []
        (blk2R u g (minR (Nat.sub N r.1) m))) ih) v
set_option maxRecDepth 100000 in
noncomputable def capR (F : PFam) (l : ℕ) : List (ℕ × Word × Word) :=
  fltr (fun r => Nat.beq r.1 l) (lcapsR F l (Nat.sub F.cut 1))
set_option maxRecDepth 100000 in
noncomputable def rdataR (L : List (ℕ × Word)) : List RD :=
  fr (fun r A => walk (fun j x y a => ev (pack r.1 0 0 a) fun a' => ⟨r.1, j, x, y, a', r.2⟩ :: A)
    r.2 0 0 0 0) [] L
set_option maxRecDepth 100000 in
noncomputable def ldataR (N : ℕ) (L : List (ℕ × Word × Word)) : List (ℕ × Word × Word) :=
  fr (fun r A => walk (fun j x y a =>
    ev (pack (Nat.sub N r.1) (lin x (ust 0x210012 (Nat.sub 9 j)) y (ust 0x210012 (Nat.sub 10 j)))
      (lin x (ust 0x001221 (Nat.sub 9 j)) y (ust 0x001221 (Nat.sub 10 j)))
      (Nat.sub 36893488147419103230 a)) fun c => (c, r.2) :: A)
    (app r.2.1 r.2.2) 0 0 0 0) [] L
set_option maxRecDepth 100000 in
noncomputable def tableR (L : List (ℕ × Word × Word)) : ℕ :=
  fr (fun r A => Nat.lor A (Nat.shiftLeft 1 (Nat.mod r.1 65521))) 0 L
set_option maxRecDepth 100000 in
noncomputable def sweepR (K n : ℕ) (u d : Word) (j ju xu yu au xd yd ad : ℕ) (R : List RD)
    (A : List (ℕ × Word)) : List (ℕ × Word) :=
  ev (lin xd (ust 0x210012 j) yd (ust 0x210012 (Nat.add j 1))) fun x₁ =>
  ev (lin xd (ust 0x001221 j) yd (ust 0x001221 (Nat.add j 1))) fun y₁ =>
  ev (ust 0x210012 ju) fun p => ev (ust 0x001221 ju) fun q =>
  ev (ust 0x210012 (Nat.add ju 1)) fun p' => ev (ust 0x001221 (Nat.add ju 1)) fun q' =>
  ev (lin x₁ p y₁ p') fun x₂ => ev (lin x₁ q y₁ q') fun y₂ =>
  ev (pack n (lin xu 1 x₂ 1) (lin yu 1 y₂ 1) (lin (lin au 1 ad 1) 1
    (lin xu y₂ yu (Nat.mul x₂ 18446744073709551615)) 1)) fun c₀ =>
  ev (pack 0 p q (lin y₁ 1 (lin xu q yu (Nat.mul p 18446744073709551615)) 1)) fun cx =>
  ev (pack 0 p' q' (lin (Nat.mul x₁ 18446744073709551615) 1
    (lin xu q' yu (Nat.mul p' 18446744073709551615)) 1)) fun cy =>
  fr (fun r A => ev (Nat.mod (Nat.add (Nat.add c₀ r.a) (Nat.add (Nat.mul r.x cx)
      (Nat.mul r.y cy))) 18446744073709551616) fun c =>
    cond (Nat.beq (Nat.land (Nat.shiftRight K (Nat.mod c 65521)) 1) 1)
      ((c, app u (app r.w d)) :: A) A) A R
set_option maxRecDepth 100000 in
noncomputable def sweepDR (m K : ℕ) (R : List RD) (Q : List (ℕ × Word × Word)) :
    List (ℕ × Word) :=
  fr (fun b A => cond (Nat.ble b.1 m)
      (walk (fun ju xu yu au => walk (fun _ xd yd ad =>
        ev (Nat.sub m b.1) fun n =>
        List.rec (motive := fun _ => List (ℕ × Word)) A
          (fun r R' _ => sweepR K b.1 b.2.1 b.2.2 r.j ju xu yu au xd yd ad (r :: R') A)
          (fltr (fun r => Nat.beq r.n n) R))
      b.2.2 0 0 0 0) b.2.1 0 0 0 0) A) [] Q
set_option maxRecDepth 100000 in
noncomputable def mateR (B : List ℕ) : List (ℕ × Word) → List (ℕ × Word × Word) → List Word :=
  List.rec (motive := fun _ => List (ℕ × Word) → List (ℕ × Word × Word) → List Word)
    (fun R L => fm (fun r => fr (fun l A =>
      cond (Nat.beq r.1 l.1) (app l.2.2 (app r.2 l.2.1) :: A) A) [] L) R)
    (fun b _ ih R L =>
      List.rec (motive := fun _ => List Word) [] (fun _ _ _ =>
        List.rec (motive := fun _ => List Word) [] (fun _ _ _ =>
          app (ih (fltr (fun r => Nat.beq (bit r.1 b) 1) R)
              (fltr (fun l => Nat.beq (bit l.1 b) 1) L))
            (ih (fltr (fun r => Nat.beq (bit r.1 b) 0) R)
              (fltr (fun l => Nat.beq (bit l.1 b) 0) L))) L) R) B
set_option maxRecDepth 100000 in
noncomputable def candsR (F : PFam) (l : ℕ) (Q : List (ℕ × Word × Word)) : List Word :=
  ev (tableR (ldataR F.units (capR F l))) fun K =>
    mateR bitsM (sweepDR (F.units - l) K
      (rdataR (rcapsR F (F.units - l) (F.degs.length - 2 - F.cut) (F.cut + 1))) Q)
      (ldataR F.units (capR F l))
section
universe u v
variable {α : Type} {β : Type}
set_option maxRecDepth 100000 in
lemma app_eq (a b : List α) : app a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih
set_option maxRecDepth 100000 in
lemma fltr_eq (p : α → Bool) (a : List α) : fltr p a = a.filter p := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change cond (p x) (x :: fltr p a) (fltr p a) = _
    rw [ih, List.filter_cons]
    cases p x <;> rfl
set_option maxRecDepth 100000 in
lemma mp_eq (f : α → β) (a : List α) : mp f a = a.map f := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (f x :: ·) ih
set_option maxRecDepth 100000 in
lemma fr_eq (f : α → β → β) (z : β) (a : List α) : fr f z a = a.foldr f z := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (f x) ih
set_option maxRecDepth 100000 in
lemma fm_eq (f : α → List β) (a : List α) : fm f a = a.flatMap f := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change app (f x) (fm f a) = _
    rw [app_eq, ih, List.flatMap_cons]
set_option maxRecDepth 100000 in
lemma rng_eq (n : ℕ) : rng n = List.range n := by
  have h : ∀ n s : ℕ, Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
      (fun _ ih s => s :: ih (Nat.succ s)) n s = List.range' s n := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      rw [List.range'_succ]
      exact congrArg (s :: ·) (ih (s + 1))
  rw [List.range_eq_range']
  exact h n 0
end
set_option maxRecDepth 100000 in
lemma blkR_succ (v f s n : ℕ) : blkR v (f + 1) s n =
    cond (Nat.beq n 0) [[(v, s)]] (fm (fun a => ev (Nat.sub s (Nat.add a 1)) fun t =>
      app (mp (fun b => (v, Nat.add a 1) :: (25, 5) :: b) (blkR v f t (Nat.sub n 1)))
        (cond (Nat.ble 2 n) (mp (fun b => (v, Nat.add a 1) :: (24, 4) :: b)
          (blkR v f t (Nat.sub n 2))) [])) (rng (Nat.sub s 1))) := rfl
set_option maxRecDepth 100000 in
lemma blkR_eq (v f s n : ℕ) : blkR v f s n = blkF v f s n := by
  induction f generalizing s n with
  | zero => rfl
  | succ f ih =>
    have e : Nat.beq n 0 = (n == 0) := nbeq n 0
    have h : ∀ a, ev (Nat.sub s (Nat.add a 1)) (fun t =>
        app (mp (fun b => (v, Nat.add a 1) :: (25, 5) :: b) (blkR v f t (Nat.sub n 1)))
          (cond (Nat.ble 2 n) (mp (fun b => (v, Nat.add a 1) :: (24, 4) :: b)
            (blkR v f t (Nat.sub n 2))) []))
        = (blkF v f (s - (a + 1)) (n - 1)).map (fun b => (v, a + 1) :: (25, 5) :: b) ++
          bif Nat.ble 2 n then (blkF v f (s - (a + 1)) (n - 2)).map
            (fun b => (v, a + 1) :: (24, 4) :: b) else [] := by
      intro a
      rw [ev_eq, app_eq, mp_eq, mp_eq, ih, ih]
      rfl
    rw [blkR_succ, blkF, e, fm_eq, rng_eq, funext h]
    rfl
set_option maxRecDepth 100000 in
lemma blk2R_eq (v g m : ℕ) : blk2R v g m = blk2 v g m := by
  unfold blk2R blk2 blk
  simp only [ev_eq, fm_eq, mp_eq, rng_eq, blkR_eq]
  rfl
set_option maxRecDepth 100000 in
lemma relR_eq (L : List (ℕ × ℕ)) (a b : ℕ) : relR L a b = famRel L a b := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    change cond (cond (Nat.beq p.1 a) (Nat.beq p.2 b) false) true
      (cond (cond (Nat.beq p.1 b) (Nat.beq p.2 a) false) true (relR L a b)) = _
    rw [ih]
    simp only [famRel, List.any_cons, nbeq]
    cases p.1 == a <;> cases p.2 == b <;> cases p.1 == b <;> cases p.2 == a <;> rfl
set_option maxRecDepth 100000 in
lemma beforeR_eq (F : PFam) (h : ℕ) : beforeR F h = F.before h := by
  unfold beforeR before
  induction F.host with
  | nil => rfl
  | cons p L ih =>
    change cond (Nat.beq p.1 h) [] (p.1 :: _) = _
    rw [ih, nbeq, List.map_cons, List.takeWhile_cons]
    unfold bne
    cases p.1 == h <;> rfl
set_option maxRecDepth 100000 in
lemma memR_eq (z : ℕ) (L : List ℕ) : memR z L = L.contains z := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change cond (Nat.beq a z) true (memR z L) = _
    rw [ih, nbeq, List.contains_cons]
    have : (z == a) = (a == z) := BEq.comm
    rw [this]
    cases a == z <;> rfl
set_option maxRecDepth 100000 in
lemma clashR_eq (F : PFam) (x y z : ℕ) : clashR F x y z = F.clash x y z := by
  unfold clashR clash
  simp only [memR_eq, beforeR_eq, relR_eq, nbeq]
  cases Nat.ble 20 x <;> cases Nat.ble 20 z <;> simp
set_option maxRecDepth 100000 in
lemma okR_eq (F : PFam) (w : Word) : okR F w = F.ok w := by
  have h : ∀ (w : Word) (x y : ℕ × ℕ), List.rec (motive := fun _ => ℕ × ℕ → ℕ × ℕ → Bool)
      (fun _ _ => true) (fun z _ ih x y =>
        cond (cond (Nat.beq y.2 1) (clashR F x.1 y.1 z.1) false) false (ih y z)) w x y
      = F.ok (x :: y :: w) := by
    intro w
    induction w with
    | nil => intro x y; rfl
    | cons z w ih =>
      intro x y
      change cond (cond (Nat.beq y.2 1) (clashR F x.1 y.1 z.1) false) false _ =
        (!(y.2 == 1 && F.clash x.1 y.1 z.1) && F.ok (y :: z :: w))
      rw [ih, clashR_eq, nbeq]
      cases y.2 == 1 <;> cases F.clash x.1 y.1 z.1 <;> rfl
  match w with
  | [] => rfl
  | [_] => rfl
  | x :: y :: w => exact h w x y
set_option maxRecDepth 100000 in
lemma mxR_eq (F : PFam) (v : ℕ) : mxR F v = F.mx v := by
  unfold mxR mx
  induction F.host with
  | nil => rfl
  | cons p L ih =>
    change cond (Nat.beq p.1 v) p.2 _ = _
    rw [ih, nbeq, List.find?_cons]
    cases p.1 == v <;> rfl
set_option maxRecDepth 100000 in
lemma dgR_eq (F : PFam) (v : ℕ) : dgR F v = F.dg v := by
  unfold dgR dg
  induction v generalizing F with
  | zero => cases F.degs <;> rfl
  | succ v ih =>
    cases h : F.degs with
    | nil => rfl
    | cons a t => exact ih { F with degs := t }
set_option maxRecDepth 100000 in
lemma minR_eq (a b : ℕ) : minR a b = min a b := by
  unfold minR
  cases h : Nat.ble a b
  · have : ¬a ≤ b := fun hab => by rw [Nat.ble_eq.mpr hab] at h; cases h
    rw [cond_false]; omega
  · have := Nat.ble_eq.mp h
    rw [cond_true]; omega
set_option maxRecDepth 100000 in
lemma fr_filter {α β : Type} (p : α → Bool) (g : α → β) (a : List α) :
    fr (fun b A => cond (p b) (g b :: A) A) [] a = (a.filter p).map g := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change cond (p x) (g x :: fr _ [] a) (fr _ [] a) = _
    rw [ih, List.filter_cons]
    cases p x <;> rfl
set_option maxRecDepth 100000 in
lemma fr_filterMap {α β : Type} (p : α → Bool) (g : α → β) (a : List α) :
    fr (fun b A => cond (p b) (g b :: A) A) [] a
      = a.filterMap fun b => cond (p b) (some (g b)) none := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change cond (p x) (g x :: fr _ [] a) (fr _ [] a) = _
    rw [ih, List.filterMap_cons]
    cases p x <;> rfl
set_option maxRecDepth 100000 in
lemma rcapsR_eq (F : PFam) (N f v : ℕ) : rcapsR F N f v = F.rcaps N f v := by
  have ok : okR F = F.ok := funext (okR_eq F)
  induction f generalizing v with
  | zero =>
    change ev (dgR F v) (fun g => fm (fun n => fr (fun b A => cond (okR F b) ((n, b) :: A) A) []
      (blkR v g g n)) (rng (Nat.add (minR N (mxR F v)) 1))) = _
    simp only [ev_eq, fm_eq, rng_eq, minR_eq, mxR_eq, dgR_eq, blkR_eq, fr_filter, ok, rcaps, blk]
  | succ f ih =>
    change ev (dgR F v) (fun g => ev (mxR F v) fun m => fm (fun r => fr (fun b A =>
      let w := app b.2.1 (app r.2 b.2.2)
      cond (okR F w) ((Nat.add r.1 b.1, w) :: A) A) [] (blk2R v g (minR (Nat.sub N r.1) m)))
      (rcapsR F N f (Nat.succ v))) = _
    simp only [ev_eq, fm_eq, mxR_eq, dgR_eq, minR_eq, blk2R_eq, ih, rcaps]
    congr 1
    funext r
    rw [fr_filterMap (fun b : ℕ × Word × Word => okR F (app b.2.1 (app r.2 b.2.2)))
      (fun b : ℕ × Word × Word => (Nat.add r.1 b.1, app b.2.1 (app r.2 b.2.2)))]
    simp only [app_eq, ok]
    rfl
set_option maxRecDepth 100000 in
lemma lcapsR_eq (F : PFam) (N v : ℕ) : lcapsR F N v = F.lcaps N v := by
  have ok : okR F = F.ok := funext (okR_eq F)
  induction v with
  | zero =>
    change ev (dgR F 0) (fun g => fm (fun n => fr (fun b A =>
      cond (okR F b) ((n, b, []) :: A) A) [] (blkR 0 g g n))
      (rng (Nat.add (minR N (mxR F 0)) 1))) = _
    simp only [ev_eq, fm_eq, rng_eq, minR_eq, mxR_eq, dgR_eq, blkR_eq, fr_filter, ok, lcaps, blk]
  | succ v ih =>
    change ev (Nat.succ v) (fun u => ev (dgR F u) fun g => ev (mxR F u) fun m =>
      fm (fun r => fr (fun b A => let q := app b.2.2 r.2.1
        let p := app r.2.2 b.2.1
        cond (cond (okR F q) (okR F p) false) ((Nat.add r.1 b.1, q, p) :: A) A) []
          (blk2R u g (minR (Nat.sub N r.1) m))) (lcapsR F N v)) = _
    simp only [ev_eq, fm_eq, mxR_eq, dgR_eq, minR_eq, blk2R_eq, ih, lcaps]
    congr 1
    funext r
    rw [fr_filterMap (fun b : ℕ × Word × Word =>
        cond (okR F (app b.2.2 r.2.1)) (okR F (app r.2.2 b.2.1)) false)
      (fun b : ℕ × Word × Word => (Nat.add r.1 b.1, app b.2.2 r.2.1, app r.2.2 b.2.1))]
    simp only [app_eq, ok, Bool.cond_false_right]
    rfl
set_option maxRecDepth 100000 in
lemma capR_eq (F : PFam) (l : ℕ) : capR F l = F.capE l := by
  unfold capR capE
  rw [fltr_eq, lcapsR_eq]
  rfl
set_option maxRecDepth 100000 in
lemma rdataR_eq : rdataR = rdata := by
  funext L
  unfold rdataR rdata
  rw [fr_eq]
set_option maxRecDepth 100000 in
lemma ldataR_eq : ldataR = ldata := by
  funext N L
  unfold ldataR ldata
  simp only [fr_eq, app_eq]
set_option maxRecDepth 100000 in
lemma tableR_eq : tableR = table := by
  funext L
  unfold tableR table
  rw [fr_eq]
set_option maxRecDepth 100000 in
lemma sweepR_eq : sweepR = sweep := by
  funext K n u d j ju xu yu au xd yd ad R A
  unfold sweepR sweep
  simp only [fr_eq, app_eq]
set_option maxRecDepth 100000 in
lemma sweepDR_eq : sweepDR = sweepD := by
  funext m K R Q
  unfold sweepDR sweepD ofDef
  rw [fr_eq]
  congr 1
  funext b A
  refine congrArg (fun x => bif Nat.ble b.1 m then x else A) ?_
  refine congrArg (fun f => walk f b.2.1 0 0 0 0) ?_
  funext ju xu yu au
  refine congrArg (fun f => walk f b.2.2 0 0 0 0) ?_
  funext _ xd yd ad
  rw [ev_eq, fltr_eq, sweepR_eq]
  change _ = match R.filter fun r => Nat.beq r.n (Nat.sub m b.1) with
    | [] => A
    | r :: R' => sweep K b.1 b.2.1 b.2.2 r.j ju xu yu au xd yd ad (r :: R') A
  cases R.filter fun r => Nat.beq r.n (Nat.sub m b.1) <;> rfl
set_option maxRecDepth 100000 in
lemma mateR_eq (B : List ℕ) (R : List (ℕ × Word)) (L : List (ℕ × Word × Word)) :
    mateR B R L = mate B R L := by
  induction B generalizing R L with
  | nil =>
    change fm (fun r => fr (fun l A => cond (Nat.beq r.1 l.1) (app l.2.2 (app r.2 l.2.1) :: A) A)
      [] L) R = _
    rw [fm_eq, mate]
    congr 1
    funext r
    rw [fr_filter (fun l : ℕ × Word × Word => Nat.beq r.1 l.1)
      (fun l : ℕ × Word × Word => app l.2.2 (app r.2 l.2.1))]
    simp only [app_eq]
  | cons b B ih =>
    cases R with
    | nil => rfl
    | cons r R =>
      cases L with
      | nil => rfl
      | cons l L =>
        change app (mateR B (fltr (fun r => Nat.beq (bit r.1 b) 1) (r :: R))
            (fltr (fun l => Nat.beq (bit l.1 b) 1) (l :: L)))
          (mateR B (fltr (fun r => Nat.beq (bit r.1 b) 0) (r :: R))
            (fltr (fun l => Nat.beq (bit l.1 b) 0) (l :: L))) = _
        rw [app_eq, ih, ih, mate]
        simp only [fltr_eq]
end Gen
namespace PFam
variable (F : PFam)
set_option maxRecDepth 100000 in
noncomputable def candsM (l : ℕ) (Q : List (ℕ × Word × Word)) : List Word := Gen.candsR F l Q
set_option maxRecDepth 100000 in
lemma candsL_eq (l : ℕ) (Q : List (ℕ × Word × Word)) :
    F.candsL l Q = ((F.candsM l Q).filter fits).filter F.ok := by
  unfold candsL candsM Gen.candsR
  simp only [ev_eq, Gen.ldataR_eq, Gen.tableR_eq, Gen.capR_eq, Gen.mateR_eq, Gen.sweepDR_eq,
    Gen.rdataR_eq, Gen.rcapsR_eq]
set_option maxRecDepth 100000 in
noncomputable def cheapRuns : List Word → List (Option Cert) → Bool
  | [], cs => cs.isEmpty
  | u :: us, cs => cond (cond (Gen.okR F u) (F.turnOk u) false)
      (match cs with
        | [] => false
        | c :: cs => cheapF F.req (F.badOf u) (F.dsOf u) (F.wordOf u) c && cheapRuns us cs)
      (cheapRuns us cs)
set_option maxRecDepth 100000 in
def Cov (L : List Word) : Prop :=
  ∀ u ∈ L, F.ok u = true → F.turnOk u = true → ∃ c, chkF F.req (F.badOf u) (F.dsOf u) (F.wordOf u) c = true
variable {F}
set_option maxRecDepth 100000 in
theorem cov_of {L : List Word} {cs : List (Option Cert)} (h : F.cheapRuns L cs = true) :
    F.Cov L := by
  induction L generalizing cs with
  | nil => exact fun _ hu => (List.not_mem_nil hu).elim
  | cons v L ih =>
    intro u hu ok turn
    simp only [cheapRuns] at h
    cases hv : cond (Gen.okR F v) (F.turnOk v) false
    · rw [hv, cond_false] at h
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [Gen.okR_eq, ok, cond_true, turn] at hv
        cases hv
      · exact ih h u hu ok turn
    · rw [hv, cond_true] at h
      cases cs with
      | nil => cases h
      | cons c cs =>
        rw [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨c, cheapF_sound h.1⟩
        · exact ih h.2 u hu ok turn
set_option maxRecDepth 100000 in
theorem cov_split {L : List Word} {b c e : ℕ} (h : F.Cov ((L.drop b).take c))
    (h' : F.Cov (L.drop e)) (he : b + c = e) : F.Cov (L.drop b) := by
  intro u hu ok turn
  rw [← List.take_append_drop c (L.drop b), List.mem_append, List.drop_drop, he] at hu
  exact hu.elim (fun hu => h u hu ok turn) fun hu => h' u hu ok turn
set_option maxRecDepth 100000 in
lemma runs_of_forall {L : List Word}
    (h : ∀ u ∈ L, ∃ c, chkF F.req (F.badOf u) (F.dsOf u) (F.wordOf u) c = true) :
    ∃ cs, F.runs L cs = true := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons u L ih =>
    obtain ⟨c, hc⟩ := h u List.mem_cons_self
    obtain ⟨cs, hcs⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    exact ⟨c :: cs, by rw [runs, hc, hcs]; rfl⟩
set_option maxRecDepth 100000 in
theorem piece_of_cov {l a n : ℕ} (h : F.Cov ((F.candsM l ((F.mid.drop a).take n)).drop 0)) :
    ∃ cs, F.piece l a n cs = true := by
  refine runs_of_forall fun u hu => ?_
  obtain ⟨hu, turn⟩ := List.mem_filter.mp hu
  rw [candsL_eq] at hu
  obtain ⟨hu, ok⟩ := List.mem_filter.mp hu
  exact h u (List.mem_of_mem_filter hu) ok turn
set_option maxRecDepth 100000 in
theorem piece_of_cheap {l a n : ℕ} {cs : List (Option Cert)}
    (h : F.cheapRuns (F.candsM l ((F.mid.drop a).take n)) cs = true) :
    ∃ cs, F.piece l a n cs = true :=
  piece_of_cov (cov_of h)
end PFam
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
set_option maxHeartbeats 800000 in
def two6_0_0 : PLift (∃ cs, ptwo6.piece 0 0 5 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_1_0 : PLift (∃ cs, ptwo6.piece 1 0 3 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    aa, aa, aa, nn, aa, nn, nn, aa, ww (⟨-2, 1⟩, 0) [2167, 2286, 2167, 2137, 2197, 2048, 2137,
      1899] [], aa, aa, aa, ww (⟨-2, 1⟩, 0) [2167, 2286, 2167, 2181, 2062, 2048, 2062, 1824, 1958]
      [], aa, aa, nn, aa, nn, aa, nn, aa, nn, aa, nn, nn, nn, aa, nn, rr, rr, rr, rr, rr, rr, ww
      (⟨-3, 1⟩, 0) [2048, 2286, 2048, 2048, 2286, 1810, 2048, 2048, 1958] [], rr, ww (⟨-3, 1⟩, 0)
      [2286, 2048, 2085, 2085, 2249, 1884, 1847, 2085, 2048] [], rr, rr, rr, rr, ww (⟨0, 1⟩, 0)
      [2286, 2286, 2286, 2048, 2093, 1810, 2241, 2048] [], rr, ww (⟨0, 1⟩, 0) [2122, 2286, 2122,
      2122, 2286, 2122, 2048, 1958, 1884] [], aa, aa, aa, aa, aa, aa, aa, aa, rr, aa, nn, aa, aa,
      aa, aa, ww (⟨-1, 1⟩, 0) [2286, 2286, 2196, 2048, 2286, 2048, 1958, 2138] [], aa, nn, aa, aa,
      ww (⟨1, -2⟩, 0) [2286, 2286, 2048, 2097, 2237, 2097, 1859, 2286] [], aa, aa, aa, ww (⟨0, 1⟩,
      0) [2286, 2286, 2048, 2097, 2237, 1859, 2097, 2286] [], aa, aa, rr, rr, aa, aa, rr, rr, rr,
      rr, aa, aa, rr, rr, rr, rr, rr, rr, rr, rr, rr, rr, rr, rr, rr, rr, aa, aa, nn, rr, rr, rr,
      rr, rr, rr, rr, rr, rr, rr, rr, aa, nn, aa, aa, nn, aa, aa, ww (⟨1, -2⟩, 0) [2167, 2286,
      2167, 2167, 2048, 2003, 1810, 2048] [], ww (⟨1, -2⟩, 0) [2167, 2286, 2167, 2181, 2062, 1958,
      1824, 2062, 2048] [], aa, aa, aa, aa, aa, aa, nn, aa, nn, aa, rr, nn, nn, rr, nn, nn, aa,
      nn, nn, aa, nn, nn, aa, nn, aa, rr, rr, rr, rr, rr, rr, rr])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_1_3 : PLift (∃ cs, ptwo6.piece 1 3 2 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    nn, nn, aa, nn, aa, nn, nn, aa, aa, nn, rr, nn, nn, rr, nn, nn, aa, aa, nn, aa, aa, nn, aa,
      aa, aa, nn, aa, aa, nn, nn, aa, nn, aa, ww (⟨0, -2⟩, 0) [2286, 2286, 2196, 2048, 2286, 1958,
      2048, 2138] [], aa, rr, rr, aa, aa, rr, rr, aa, aa, aa, aa, rr, rr, aa, aa, rr, rr, rr, rr,
      rr, nn, nn, aa, aa, aa, aa, ww (⟨0, -1⟩, 0) [2286, 2286, 2286, 2048, 2093, 2241, 1810, 2048]
      [], rr, aa, aa, aa, aa, aa, aa, ww (⟨0, -1⟩, 0) [2204, 2286, 2204, 2204, 2122, 2122, 1884,
      2040, 1966] [], rr, aa, aa, aa, nn, aa, aa, nn, aa, aa, nn, aa, aa, nn, aa, aa, nn, aa, nn,
      nn, nn, aa, nn, aa, rr, rr, rr, rr, rr, rr])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_2_0 : PLift (∃ cs, ptwo6.piece 2 0 1 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_2_1_0 : PLift (ptwo6.Cov
    (((ptwo6.candsM 2 ((ptwo6.mid.drop 1).take 1)).drop 0).take 288)) :=
  ⟨PFam.cov_of (cs := [
    ww (⟨-2, 1⟩, 0) [2286, 2048, 2048, 2196, 2286, 1810, 1958, 2048, 2196] [], rr, aa, rr, nn, rr,
      aa, aa, rr, aa, aa, rr, nn, rr, rr, ww (⟨-3, 1⟩, 0) [2167, 2286, 2167, 2118, 2216, 2048,
      1978, 1909] [], nn, rr, nn, aa, nn, nn, aa, nn, nn, aa, nn, nn, aa, aa, nn, nn, aa, nn, nn,
      aa, aa, nn, aa, ww (⟨-2, 1⟩, 0) [2286, 2286, 2286, 2048, 2286, 2048, 1884, 2286] [], ww
      (⟨-2, 0⟩, 0) [2177, 2265, 2157, 2170, 2279, 2027, 2163, 1870] [], aa, rr, nn, rr, nn, ww
      (⟨0, 1⟩, 0) [2286, 2286, 2286, 2048, 2286, 1810, 2048, 2196, 2048] [], nn, rr, nn, rr, nn,
      rr, nn, nn, aa, aa, aa, nn, nn, nn, rr, rr, rr, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr,
      nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr, nn, nn, aa, aa, aa, nn, nn, nn, aa, aa, aa, nn,
      aa, aa, aa, aa, nn, nn, aa, rr, rr, rr, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr, nn, nn,
      nn, aa, rr, ww (⟨-2, 1⟩, 0) [2285, 2287, 2286, 2286, 2286, 1959, 2286, 2048, 2047] [(208,
      4095), (231, 90)], nn, nn, rr, rr, nn, aa, rr, rr, rr, ww (⟨-2, 1⟩, 0) [2226, 2227, 2167,
      2167, 2286, 1929, 2048, 2167, 1958] [(227, 31), (231, 59)], nn, rr, rr, rr, ww (⟨-1, 1⟩, 0)
      [2206, 2276, 2196, 2118, 2286, 2028, 2048, 2118, 1888] [(227, 80), (231, 10)], aa, rr, rr,
      ww (⟨-3, 1⟩, 0) [2128, 2206, 2128, 2286, 2286, 1888, 2167, 2167, 1880] [(207, 4086), (230,
      80)], ww (⟨-2, 1⟩, 0) [2255, 2227, 2196, 2138, 2286, 1929, 2048, 2138, 1987] [(227, 31),
      (231, 59)], nn, rr, rr, rr, ww (⟨-1, 2⟩, 0) [2206, 2276, 2196, 2118, 2286, 2028, 2118, 2048,
      1888] [(247, 80), (251, 10)], aa, rr, rr, rr])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_2_1_1 : PLift (ptwo6.Cov
    ((ptwo6.candsM 2 ((ptwo6.mid.drop 1).take 1)).drop 288)) :=
  ⟨PFam.cov_of (cs := [
    ww (⟨-2, 1⟩, 0) [2276, 2206, 2196, 2286, 2286, 1888, 2138, 2196, 2028] [(227, 10), (231, 80)],
      nn, rr, rr, rr, ww (⟨0, 1⟩, 0) [2206, 2276, 2196, 2266, 2286, 2028, 2118, 2196, 1888] [(228,
      80), (232, 10)], rr, aa, nn, nn, rr, ww (⟨0, 0⟩, 0) [2286, 2286, 2286, 2048, 2196, 1958,
      2048] [], rr, nn, nn, ww (⟨-3, 1⟩, 0) [2048, 2286, 2048, 2286, 2196, 2196, 1958, 2048, 1810]
      [], nn, aa, rr, aa, rr, rr, rr, aa, nn, aa, aa, ww (⟨-1, 1⟩, 0) [2286, 2122, 2122, 2122,
      2286, 1884, 2122, 1958, 2048] [], aa, rr, aa, aa, ww (⟨-1, 1⟩, 0) [2286, 2196, 2048, 2286,
      2048, 1958, 1810, 2048, 2196] [], aa, rr, aa, nn, rr, aa, rr, ww (⟨-1, 2⟩, 0) [2256, 2286,
      2256, 2078, 2256, 2018, 2018] [], nn, aa, ww (⟨-2, 2⟩, 0) [2226, 2108, 2167, 2226, 2108,
      1898, 1870, 2108, 1988] [], rr, nn, nn, nn, nn, nn, nn, nn, nn, nn, aa, nn, rr, nn, rr, nn,
      nn, nn, nn, nn, nn, rr, aa, rr, nn, aa, nn, nn, nn, nn, aa, nn])
    (by decide +kernel)⟩
def two6_2_1 : PLift (∃ cs, ptwo6.piece 2 1 1 cs = true) :=
  ⟨PFam.piece_of_cov
    (PFam.cov_split two6_2_1_0.down two6_2_1_1.down rfl)⟩
set_option maxHeartbeats 800000 in
def two6_2_2_0 : PLift (ptwo6.Cov
    (((ptwo6.candsM 2 ((ptwo6.mid.drop 2).take 1)).drop 0).take 286)) :=
  ⟨PFam.cov_of (cs := [
    ww (⟨-2, 1⟩, 0) [2175, 2269, 2158, 2158, 2286, 2031, 2031, 2158, 1864] [], rr, ww (⟨-1, 0⟩, 0)
      [2167, 2286, 2167, 2167, 2286, 2167, 2077, 1929] [], rr, rr, aa, nn, rr, aa, nn, rr, aa, ww
      (⟨0, 0⟩, 0) [2286, 2286, 2212, 2122, 2212, 1884, 2286, 2048] [], rr, ww (⟨0, 0⟩, 0) [2167,
      2286, 2167, 2286, 2196, 1958, 2196, 1929, 2048] [], aa, nn, nn, aa, rr, nn, rr, aa, nn, nn,
      aa, rr, nn, rr, aa, rr, ww (⟨0, 0⟩, 0) [2122, 2286, 2122, 2122, 2286, 2122, 1958, 2048,
      1884] [], rr, aa, rr, ww (⟨0, 0⟩, 0) [2122, 2286, 2122, 2212, 2196, 1958, 2122, 2048, 1884]
      [], rr, rr, rr, nn, ww (⟨2, -2⟩, 0) [2167, 2286, 2167, 2167, 2167, 1943, 2048] [], rr, rr,
      rr, nn, rr, nn, aa, rr, ww (⟨2, -1⟩, 0) [2286, 2286, 2286, 2048, 2286, 1884, 2048, 2286] [],
      rr, ww (⟨1, -2⟩, 0) [2177, 2265, 2157, 2170, 2279, 1870, 2163, 2027, 2027] [], ww (⟨-3, 0⟩,
      0) [2117, 2217, 2117, 2184, 2253, 1877, 2150, 2060, 1879] [], rr, ww (⟨1, 0⟩, 0) [2099,
      2286, 2099, 2190, 2241, 2144, 2144, 1861] [], aa, nn, nn, ww (⟨0, -1⟩, 0) [2286, 2286, 2286,
      2048, 2196, 1958, 2048] [], rr, nn, rr, ww (⟨1, -1⟩, 0) [2085, 2249, 2122, 2048, 2286, 2048,
      1884, 2085, 1847] [], aa, nn, nn, ww (⟨0, 1⟩, 0) [2167, 2286, 2167, 2286, 2196, 2196, 1958,
      2048, 1929] [], aa, aa, aa, aa, nn, nn, rr, rr, rr, rr, nn, aa, aa, aa, aa, nn, nn, rr, rr,
      rr, rr, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr,
      rr, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr,
      nn, aa, rr, rr, rr, ww (⟨-2, 1⟩, 0) [2276, 2206, 2196, 2266, 2286, 1888, 2241, 2073, 2028]
      [(227, 10), (231, 80)], nn, rr, rr, rr, ww (⟨0, 1⟩, 0) [2206, 2276, 2196, 2286, 2286, 2028,
      2241, 2093, 1888] [(228, 80), (232, 10)]])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_2_2_1 : PLift (ptwo6.Cov
    (((ptwo6.candsM 2 ((ptwo6.mid.drop 2).take 1)).drop 286).take 78)) :=
  ⟨PFam.cov_of (cs := [
    ww (⟨0, -1⟩, 0) [2207, 2246, 2167, 2167, 2286, 2167, 2048, 1967, 1919] [(189, 50), (193, 40)],
      rr, rr, ww (⟨-3, 1⟩, 0) [2227, 2107, 2048, 2286, 2286, 1839, 2167, 2167, 1929] [(207, 4037),
      (230, 31)], ww (⟨-2, 2⟩, 0) [2276, 2206, 2196, 2118, 2286, 1888, 2048, 2118, 2028] [(247,
      10), (251, 80)], ww (⟨1, -1⟩, 0) [2276, 2206, 2196, 2118, 2286, 2118, 2048, 1888, 2028]
      [(189, 10), (193, 80)], rr, rr, rr, ww (⟨0, 1⟩, 0) [2227, 2107, 2048, 2286, 2286, 1839,
      2167, 2167, 1929] [(232, 31), (248, 4037)], ww (⟨0, -1⟩, 0) [2227, 2255, 2196, 2138, 2286,
      2138, 2048, 1987, 1929] [(189, 59), (193, 31)], rr, ww (⟨-3, 0⟩, 0) [2128, 2206, 2128, 2206,
      2286, 1888, 2087, 2167, 1880] [(187, 4086)], rr, ww (⟨-1, 1⟩, 0) [2276, 2206, 2196, 2118,
      2286, 1888, 2048, 2118, 2028] [(228, 10), (232, 80)], ww (⟨1, -2⟩, 0) [2276, 2206, 2196,
      2118, 2286, 2118, 2048, 1888, 2028] [(169, 10), (173, 80)], rr, rr, rr, ww (⟨0, 1⟩, 0)
      [2206, 2247, 2167, 2167, 2286, 1999, 2048, 2167, 1888] [(228, 80), (232, 10)], ww (⟨0, -1⟩,
      0) [2227, 2255, 2196, 2286, 2286, 2093, 2241, 1987, 1929] [(189, 59), (193, 31)], rr, rr,
      rr, nn, ww (⟨0, -1⟩, 0) [2276, 2206, 2196, 2266, 2286, 2073, 2241, 1888, 2028] [(172, 4016),
      (188, 10)], rr, rr, rr, aa, ww (⟨0, 0⟩, 0) [2263, 2286, 2263, 2071, 2263, 2025, 2003, 2025]
      [], rr, ww (⟨-2, 2⟩, 0) [2167, 2286, 2167, 2153, 2181, 2048, 1943] [], rr, rr, aa, nn, nn,
      rr, ww (⟨1, -1⟩, 0) [2286, 2286, 2286, 2048, 2196, 1958, 2048] [], rr, nn, nn, ww (⟨-3, 1⟩,
      0) [2018, 2256, 2078, 2048, 2286, 1958, 2048, 1988, 1810] [], nn, rr, nn, nn])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_2_2_2 : PLift (ptwo6.Cov
    ((ptwo6.candsM 2 ((ptwo6.mid.drop 2).take 1)).drop 364)) :=
  ⟨PFam.cov_of (cs := [
    rr, nn, rr, aa, rr, ww (⟨1, 0⟩, 0) [2196, 2286, 2196, 2048, 2286, 1958, 2048, 1958, 2048] [],
      ww (⟨-3, 2⟩, 0) [2286, 2048, 2078, 2256, 2018, 1988, 1928, 1840, 2048] [], aa, rr, ww (⟨1,
      0⟩, 0) [2196, 2286, 2048, 2286, 2048, 2048, 1810, 1958, 2196] [], rr, rr, ww (⟨1, 1⟩, 0)
      [2263, 2286, 2263, 2071, 2263, 2003, 2025, 2025] [], aa, rr, rr, nn, aa, rr, rr, nn, aa, rr,
      rr, nn, rr, aa, rr, rr, rr, aa, rr, rr, aa, nn, rr, aa, ww (⟨-1, 2⟩, 0) [2122, 2212, 2196,
      2048, 2286, 1974, 1958, 2048, 1884] [], rr, nn, nn, aa, rr, nn, nn, rr, aa, rr, nn, nn, rr,
      aa, rr, nn, nn, rr, aa, rr, rr, rr, aa, rr, rr, rr])
    (by decide +kernel)⟩
def two6_2_2 : PLift (∃ cs, ptwo6.piece 2 2 1 cs = true) :=
  ⟨PFam.piece_of_cov
    (PFam.cov_split two6_2_2_0.down (PFam.cov_split two6_2_2_1.down two6_2_2_2.down rfl) rfl)⟩
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
set_option maxHeartbeats 800000 in
def two6_2_3_0 : PLift (ptwo6.Cov
    (((ptwo6.candsM 2 ((ptwo6.mid.drop 3).take 1)).drop 0).take 303)) :=
  ⟨PFam.cov_of (cs := [
    aa, nn, rr, nn, rr, ww (⟨0, 0⟩, 0) [2286, 2286, 2286, 2048, 2286, 2048, 1958, 2048, 2048] [],
      aa, nn, rr, aa, nn, rr, aa, nn, rr, nn, ww (⟨0, 0⟩, 0) [2256, 2286, 2256, 2078, 2256, 2018,
      2018] [], aa, nn, nn, aa, rr, nn, rr, aa, aa, rr, rr, ww (⟨0, -2⟩, 0) [2286, 2196, 2196,
      2048, 2286, 1958, 2048, 1958, 2048] [], aa, rr, aa, ww (⟨0, -2⟩, 0) [2286, 2196, 2196, 2138,
      2196, 2048, 1958, 1958, 2048] [], aa, ww (⟨-3, 1⟩, 0) [2196, 2286, 2048, 2286, 2048, 2048,
      1810, 2196, 1958] [], aa, rr, nn, rr, aa, ww (⟨-1, -2⟩, 0) [2286, 2286, 2286, 2048, 2286,
      2003, 2048, 2048] [], ww (⟨0, -2⟩, 0) [2265, 2089, 2069, 2200, 2220, 2134, 2134, 1851] [],
      aa, rr, aa, aa, rr, aa, rr, nn, ww (⟨1, -2⟩, 0) [2212, 2196, 2122, 2286, 2122, 2122, 1884,
      2048, 1958] [], rr, rr, aa, aa, nn, nn, ww (⟨-1, -1⟩, 0) [2286, 2286, 2286, 2048, 2196,
      1958, 2048] [], rr, nn, rr, ww (⟨0, -1⟩, 0) [2078, 2256, 2109, 2074, 2260, 1897, 2048, 2078,
      1840] [], aa, nn, nn, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr, nn, aa, aa, aa, aa, nn,
      nn, rr, rr, rr, aa, nn, aa, aa, aa, nn, nn, nn, aa, aa, aa, nn, nn, aa, aa, aa, aa, nn, nn,
      rr, rr, rr, rr, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr, nn, aa, aa, aa, nn, nn, nn, rr,
      rr, rr, nn, nn, ww (⟨0, -1⟩, 0) [2206, 2276, 2196, 2266, 2286, 2196, 2118, 2028, 1888]
      [(189, 80), (193, 10)], rr, rr, rr, nn, ww (⟨0, -1⟩, 0) [2255, 2227, 2196, 2286, 2286, 2241,
      2093, 1929, 1987] [(172, 4037), (188, 31)], rr, rr, rr, aa, ww (⟨0, -2⟩, 0) [2206, 2276,
      2196, 2118, 2286, 2118, 2048, 2028, 1888] [(169, 80), (192, 4086)], rr])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_2_3_1 : PLift (ptwo6.Cov
    ((ptwo6.candsM 2 ((ptwo6.mid.drop 3).take 1)).drop 303)) :=
  ⟨PFam.cov_of (cs := [
    ww (⟨-3, 1⟩, 0) [2128, 2206, 2128, 2206, 2286, 1888, 2167, 2087, 1880] [(226, 10)], rr, nn, ww
      (⟨0, -1⟩, 0) [2266, 2187, 2167, 2167, 2286, 2048, 2167, 1878, 2008] [(192, 70), (208,
      4076)], rr, rr, rr, aa, ww (⟨-1, -1⟩, 0) [2206, 2276, 2196, 2118, 2286, 2048, 2118, 2028,
      1888] [(169, 4016), (211, 4086)], rr, rr, rr, nn, ww (⟨0, -1⟩, 0) [2246, 2207, 2167, 2167,
      2286, 2167, 2048, 1919, 1967] [(172, 4046), (188, 40)], rr, rr, rr, aa, nn, rr, rr, nn, nn,
      ww (⟨0, -1⟩, 0) [2285, 2287, 2286, 2286, 2286, 2048, 2286, 1959, 2047] [(188, 1), (192,
      90)], rr, aa, nn, nn, rr, rr, rr, nn, aa, nn, nn, nn, rr, nn, rr, rr, aa, rr, nn, nn, nn,
      nn, aa, nn, aa, aa, nn, nn, nn, rr, rr, ww (⟨1, -3⟩, 0) [2167, 2286, 2167, 2118, 2216, 1909,
      1978, 2048] [], rr, nn, aa, nn, nn, aa, nn, nn, aa, nn, aa, nn, nn, nn, aa, aa, nn, aa, nn,
      nn, nn, aa, nn, nn, nn, nn, nn, nn, aa, nn, aa])
    (by decide +kernel)⟩
def two6_2_3 : PLift (∃ cs, ptwo6.piece 2 3 1 cs = true) :=
  ⟨PFam.piece_of_cov
    (PFam.cov_split two6_2_3_0.down two6_2_3_1.down rfl)⟩
set_option maxHeartbeats 800000 in
def two6_2_4 : PLift (∃ cs, ptwo6.piece 2 4 1 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_3_0 : PLift (∃ cs, ptwo6.piece 3 0 2 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    nn, nn, nn, nn, aa, rr, aa, nn, aa, rr, nn, rr, nn, aa, nn, nn, nn, rr, rr, aa, aa, ww (⟨-2,
      2⟩, 0) [2286, 2196, 2196, 2138, 2196, 1958, 2048, 1958, 2048] [], ww (⟨-1, 1⟩, 0) [2286,
      2196, 2196, 2048, 2286, 1958, 2048, 2048] [], ww (⟨-2, 2⟩, 0) [2166, 2256, 2137, 2227, 2107,
      2078, 1869, 1928] [], ww (⟨1, -1⟩, 0) [2267, 2067, 2048, 2177, 2177, 1939, 1939, 2067] [],
      aa, nn, nn, nn, ww (⟨-1, 2⟩, 0) [2241, 2190, 2144, 2190, 2144, 1952, 1906, 2099, 2003] [],
      nn, nn, nn, nn, nn, nn, rr, aa, rr, rr, nn, rr, nn, nn, aa, nn, rr, rr, nn, nn, nn, nn, aa,
      aa, aa, rr, rr, nn, nn, rr, rr, rr, nn, rr, aa, aa, aa, rr, rr, nn, nn, rr, rr, rr, nn, rr,
      ww (⟨0, 1⟩, 0) [2244, 2090, 2090, 2090, 2265, 1894, 1852, 2069] [], nn, nn, nn, nn, aa, rr,
      nn, nn, nn, nn, nn, aa, aa, aa, aa, nn, rr, aa, nn, nn, rr, rr, rr, nn, rr, aa, nn, aa, rr,
      nn, rr, rr, nn, aa, rr, nn, rr, rr, nn, aa, aa, aa, aa, ww (⟨-2, 2⟩, 0) [2276, 2177, 2167,
      2167, 2286, 1939, 2167, 2058] [], nn, aa, aa, aa, nn, rr])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_3_2 : PLift (∃ cs, ptwo6.piece 3 2 1 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    nn, nn, nn, rr, aa, rr, rr, nn, rr, nn, nn, rr, aa, rr, rr, nn, rr, nn, nn, ww (⟨0, -3⟩, 0)
      [2286, 2048, 2241, 2093, 2241, 2048, 2003, 2003, 1810] [], ww (⟨1, -3⟩, 0) [2286, 2122,
      2048, 2286, 2048, 2122, 1810, 1884] [], aa, rr, ww (⟨-3, 0⟩, 0) [2182, 2122, 2018, 2048,
      2286, 1914, 2048, 1854, 2018] [], nn, nn, rr, rr, ww (⟨-3, 1⟩, 0) [2167, 2181, 2048, 2286,
      2048, 1943, 1810, 2062] [], nn, rr, ww (⟨0, -3⟩, 0) [2286, 2048, 2048, 2286, 2048, 2048,
      1810, 1810, 2196] [], ww (⟨1, -3⟩, 0) [2285, 2047, 2048, 2136, 2198, 2046, 1960, 1810] [],
      aa, rr, ww (⟨-3, 0⟩, 0) [2286, 2048, 2122, 2212, 2122, 2048, 1884, 1884, 2048] [], nn, nn,
      rr, rr, ww (⟨-3, 1⟩, 0) [1970, 2202, 2126, 2208, 2126, 2042, 1888, 1886] [], nn, rr, aa, aa,
      ww (⟨-1, 2⟩, 0) [2286, 2048, 2048, 2286, 2048, 1810, 1958, 2048, 2048] [], aa, ww (⟨1, 0⟩,
      0) [2177, 2286, 2048, 2157, 2177, 1939, 1939, 2177] [], nn, ww (⟨0, -1⟩, 0) [2253, 2155,
      2122, 2212, 2122, 1884, 2122, 1917, 2015] [], rr, aa, ww (⟨-3, 1⟩, 0) [2159, 2175, 2122,
      2212, 2122, 2085, 1884, 1974, 1921] [], rr, ww (⟨-2, 2⟩, 0) [2048, 2286, 2048, 2196, 2138,
      2048, 2196, 1810] [], ww (⟨1, -2⟩, 0) [2066, 2267, 2085, 2066, 2267, 2066, 2066, 1865] [],
      rr, rr, ww (⟨-2, 2⟩, 0) [2069, 2265, 2090, 2048, 2286, 2069, 2048, 1873] [], aa, ww (⟨0, 1⟩,
      0) [2286, 2286, 2286, 2286, 2286, 2048, 2048, 2286, 1958] [(228, 90)], aa, ww (⟨-1, 2⟩, 0)
      [2167, 2286, 2167, 2167, 2286, 2048, 2167, 1943] [], rr, rr, aa, ww (⟨0, -1⟩, 0) [2048,
      2286, 2048, 2286, 2048, 2196, 2048, 1810] [], ww (⟨-3, 1⟩, 0) [2212, 2122, 2048, 2286, 2048,
      1884, 2048, 1810, 2122] [], rr, ww (⟨-1, 2⟩, 0) [2085, 2249, 2048, 2085, 2249, 2085, 2085,
      1847] [], ww (⟨0, -1⟩, 0) [2196, 2138, 2048, 2048, 2286, 2048, 1900, 1958] [], ww (⟨0, 0⟩,
      0) [2286, 2286, 2286, 2286, 2286, 2048, 2048, 1958, 2286] [(208, 4006)], ww (⟨0, 0⟩, 0)
      [2167, 2286, 2167, 2167, 2286, 2167, 2048, 1943] [], aa, ww (⟨-2, 2⟩, 0) [2286, 2122, 2122,
      2212, 2122, 1884, 2122, 1884, 2048] [], aa, aa, rr, aa, ww (⟨0, 0⟩, 0) [2286, 2097, 2097,
      2237, 2097, 1859, 1909, 2048, 2097] [], ww (⟨1, -1⟩, 0) [2177, 2286, 2048, 2157, 2177, 1939,
      2177, 1939] [], nn])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_3_3 : PLift (∃ cs, ptwo6.piece 3 3 2 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    rr, nn, aa, nn, rr, nn, aa, rr, nn, aa, nn, ww (⟨0, -2⟩, 0) [2286, 2196, 2196, 2048, 2286,
      2048, 1958, 2048] [], ww (⟨1, -2⟩, 0) [2286, 2196, 2196, 2257, 2077, 1839, 2167, 1958, 2048]
      [], rr, rr, aa, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, aa, ww (⟨-1, 2⟩, 0) [2282, 2052,
      2057, 2165, 2182, 1936, 1945, 2061] [], ww (⟨0, -1⟩, 0) [2267, 2048, 2067, 2157, 2177, 1939,
      1939, 2029] [], nn, nn, nn, nn, ww (⟨1, -1⟩, 0) [2048, 2286, 2048, 2048, 2286, 2048, 2048,
      1810, 1958] [], nn, nn, nn, nn, rr, aa, aa, nn, nn, rr, nn, nn, rr, aa, rr, rr, nn, rr, nn,
      nn, aa, aa, aa, rr, rr, nn, nn, rr, rr, rr, nn, rr, aa, aa, aa, rr, rr, nn, nn, rr, rr, rr,
      nn, rr, aa, aa, aa, ww (⟨0, -1⟩, 0) [2276, 2177, 2167, 2167, 2286, 2167, 1939, 2058] [], aa,
      aa, aa, aa, nn, rr, aa, aa, rr, nn, rr, rr, aa, aa, rr, nn, rr, rr, aa, aa, aa, nn, rr, rr,
      nn, rr, rr, rr, nn, aa, nn, nn, aa, nn, nn, nn, nn, nn, nn, nn, ww (⟨-1, 1⟩, 0) [2212, 2122,
      2122, 2048, 2212, 1884, 1958, 1974] [], nn, nn, nn, aa, nn, aa, nn, rr, nn])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two6_4_0 : PLift (∃ cs, ptwo6.piece 4 0 5 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn])
    (by decide +kernel)⟩
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
lemma two6_len : ptwo6.mid.length = 5 := by decide +kernel
lemma two6_row0 : ptwo6.Row 0 0 := by
  exact PFam.Row.last two6_0_0.down two6_len.le
lemma two6_row1 : ptwo6.Row 1 0 := by
  refine PFam.Row.step two6_1_0.down ?_
  exact PFam.Row.last two6_1_3.down two6_len.le
lemma two6_row2 : ptwo6.Row 2 0 := by
  refine PFam.Row.step two6_2_0.down ?_
  refine PFam.Row.step two6_2_1.down ?_
  refine PFam.Row.step two6_2_2.down ?_
  refine PFam.Row.step two6_2_3.down ?_
  exact PFam.Row.last two6_2_4.down two6_len.le
lemma two6_row3 : ptwo6.Row 3 0 := by
  refine PFam.Row.step two6_3_0.down ?_
  refine PFam.Row.step two6_3_2.down ?_
  exact PFam.Row.last two6_3_3.down two6_len.le
lemma two6_row4 : ptwo6.Row 4 0 := by
  exact PFam.Row.last two6_4_0.down two6_len.le
theorem good_two6 : ptwo6.Good := by
  have hu : ptwo6.units = 4 := by decide +kernel
  refine PFam.good_of_rows (by decide +kernel) fun l hl => ?_
  rw [hu] at hl
  interval_cases l
  · exact two6_row0
  · exact two6_row1
  · exact two6_row2
  · exact two6_row3
  · exact two6_row4
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
set_option maxHeartbeats 800000 in
def two5_0_0 : PLift (∃ cs, ptwo5.piece 0 0 4 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    nn, nn, nn, nn, nn, nn, nn, nn])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two5_1_0 : PLift (∃ cs, ptwo5.piece 1 0 4 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    aa, rr, nn, nn, aa, nn, aa, nn, nn, nn, nn, nn, nn, aa, nn, nn, aa, nn, nn, rr, nn, nn, nn,
      nn, aa, aa, nn, aa, nn, nn, aa, aa, nn, aa, nn, aa, nn, rr, rr, rr, rr, nn, nn, aa, aa, rr,
      aa, aa, aa, rr, nn, aa, nn, aa, nn, aa, nn, nn, nn, rr, aa, rr, aa, nn, aa, aa, nn, nn, nn,
      nn, nn, aa, aa, rr, aa, aa, rr, aa, aa, aa, aa, nn, aa, aa, nn, aa, aa, nn, aa, aa, aa, rr,
      aa, aa, rr, nn, aa, nn, aa, nn, aa, aa, rr, aa, aa, rr, aa, nn, aa, nn, nn, aa, nn, nn, aa,
      nn, aa, aa, aa, aa, rr, aa, aa, rr, aa, nn, nn, nn, nn, nn, aa, rr, rr, rr, rr, rr, rr, rr,
      nn, nn, nn, nn, rr, rr, rr, rr, rr, rr, rr, aa, nn, nn, aa, aa, nn, aa, nn, aa, nn, aa, nn,
      aa, nn, aa, aa, nn, aa, nn, nn, rr, nn, nn, aa, nn, aa, aa, nn, nn, nn, nn, nn, aa, nn, aa,
      nn, aa, aa, rr, nn, nn, nn, rr, aa, aa, aa, nn, aa, aa, nn, aa, aa, nn, aa, aa, rr, aa, aa,
      rr, rr, nn, nn, rr, rr])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two5_2_0 : PLift (∃ cs, ptwo5.piece 2 0 4 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    nn, aa, nn, aa, aa, aa, rr, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, nn, aa, rr, aa, rr, rr,
      rr, aa, aa, nn, rr, aa, rr, aa, nn, aa, aa, nn, aa, nn, nn, nn, aa, rr, rr, aa, rr, aa, rr,
      aa, rr, nn, rr, aa, nn, nn, nn, nn, aa, nn, nn, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, rr,
      nn, aa, aa, aa, aa, nn, nn, aa, rr, rr, rr, nn, aa, aa, aa, aa, nn, nn, rr, rr, rr, aa, nn,
      aa, aa, aa, aa, nn, nn, rr, rr, rr, rr, nn, aa, rr, rr, rr, nn, nn, rr, rr, aa, aa, nn, nn,
      aa, aa, aa, nn, aa, aa, aa, nn, nn, aa, aa, aa, nn, aa, aa, aa, nn, nn, aa, aa, rr, rr, nn,
      nn, rr, rr, rr, aa, rr, nn, nn, nn, aa, nn, nn, nn, nn, nn, rr, aa, rr, aa, nn, nn, nn, nn,
      aa, rr, rr, aa, nn, rr, rr, aa, nn, aa, rr, rr, nn, aa, rr, rr, nn, aa, aa, aa, rr, nn, nn,
      nn, nn, aa, nn, aa, rr, aa, rr, rr, nn, nn, nn, aa, nn, rr, aa, rr, rr, nn, nn, nn, nn, nn,
      nn, nn, nn, nn, aa, nn, aa, aa, rr, rr, aa, nn, aa, aa, rr, nn, nn, rr, aa, rr, nn, nn, rr,
      nn, nn, nn, nn, aa, aa, rr, aa])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two5_3_0 : PLift (∃ cs, ptwo5.piece 3 0 4 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    nn, nn, nn, nn, nn, nn, nn, nn, nn])
    (by decide +kernel)⟩
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
lemma two5_len : ptwo5.mid.length = 4 := by decide +kernel
lemma two5_row0 : ptwo5.Row 0 0 := by
  exact PFam.Row.last two5_0_0.down two5_len.le
lemma two5_row1 : ptwo5.Row 1 0 := by
  exact PFam.Row.last two5_1_0.down two5_len.le
lemma two5_row2 : ptwo5.Row 2 0 := by
  exact PFam.Row.last two5_2_0.down two5_len.le
lemma two5_row3 : ptwo5.Row 3 0 := by
  exact PFam.Row.last two5_3_0.down two5_len.le
theorem good_two5 : ptwo5.Good := by
  have hu : ptwo5.units = 3 := by decide +kernel
  refine PFam.good_of_rows (by decide +kernel) fun l hl => ?_
  rw [hu] at hl
  interval_cases l
  · exact two5_row0
  · exact two5_row1
  · exact two5_row2
  · exact two5_row3
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
set_option maxHeartbeats 800000 in
def two4_0_0 : PLift (∃ cs, ptwo4.piece 0 0 3 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two4_1_0 : PLift (∃ cs, ptwo4.piece 1 0 3 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [
    aa, aa, aa, rr, aa, rr, nn, rr, nn, rr, rr, nn, nn, rr, aa, aa, aa, aa, aa, aa, aa, aa, aa,
      aa, aa, aa, aa, aa, aa, aa, rr, aa, aa, aa, aa, aa, aa, rr, aa, nn, rr, aa, nn, rr, nn, nn,
      rr, rr])
    (by decide +kernel)⟩
set_option maxHeartbeats 800000 in
def two4_2_0 : PLift (∃ cs, ptwo4.piece 2 0 3 cs = true) :=
  ⟨PFam.piece_of_cheap (cs := [])
    (by decide +kernel)⟩
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
lemma two4_len : ptwo4.mid.length = 3 := by decide +kernel
lemma two4_row0 : ptwo4.Row 0 0 := by
  exact PFam.Row.last two4_0_0.down two4_len.le
lemma two4_row1 : ptwo4.Row 1 0 := by
  exact PFam.Row.last two4_1_0.down two4_len.le
lemma two4_row2 : ptwo4.Row 2 0 := by
  exact PFam.Row.last two4_2_0.down two4_len.le
theorem good_two4 : ptwo4.Good := by
  have hu : ptwo4.units = 2 := by decide +kernel
  refine PFam.good_of_rows (by decide +kernel) fun l hl => ?_
  rw [hu] at hl
  interval_cases l
  · exact two4_row0
  · exact two4_row1
  · exact two4_row2
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
lemma lend_translate (w : Word) (z : Eisenstein) (j : ZMod 6) :
    lend (z, j) w = (z + (lend (0, j) w).1, (lend (0, j) w).2) ∧
      larea (z, j) w = Eisenstein.det z (lend (0, j) w).1 + larea (0, j) w := by
  induction w generalizing z j with
  | nil =>
    refine ⟨Prod.ext (add_zero z).symm rfl, ?_⟩
    change (0 : ℤ) = Eisenstein.det z 0 + 0
    simp [Eisenstein.det]
  | cons s w ih =>
    have h0 := ih (0 + Eisenstein.rot j) (j + 3 - (s.2 : ZMod 6))
    have h1 := ih (z + Eisenstein.rot j) (j + 3 - (s.2 : ZMod 6))
    have e0 : (0 : Eisenstein) + Eisenstein.rot j = Eisenstein.rot j := zero_add _
    rw [e0] at h0
    have l0 : lend (0, j) (s :: w) =
        lend (Eisenstein.rot j, j + 3 - (s.2 : ZMod 6)) w := by
      change lend (0 + Eisenstein.rot j, _) w = _
      rw [e0]
    have a0 : larea (0, j) (s :: w) = Eisenstein.det 0 (Eisenstein.rot j) +
        larea (Eisenstein.rot j, j + 3 - (s.2 : ZMod 6)) w := by
      change _ + larea (0 + Eisenstein.rot j, _) w = _
      rw [e0]
    have z0 : Eisenstein.det 0 (Eisenstein.rot j) = 0 := by simp [Eisenstein.det]
    rw [l0, a0, h0.1, h0.2, z0]
    constructor
    · change lend (z + Eisenstein.rot j, j + 3 - (s.2 : ZMod 6)) w = _
      rw [h1.1, add_assoc]
    · change Eisenstein.det z (Eisenstein.rot j) +
        larea (z + Eisenstein.rot j, j + 3 - (s.2 : ZMod 6)) w = _
      rw [h1.2, Eisenstein.det_add_left, Eisenstein.det_add_right]
      ring
def Back (w : Word) : Prop :=
  ∀ l : LDart, lend l w = lcrn l 6 ∧ larea l w = Eisenstein.det l.1 (Eisenstein.rot l.2)
lemma Back.of_origin {w : Word}
    (h : ∀ j : ZMod 6, lend (0, j) w = lcrn (0, j) 6 ∧ larea (0, j) w = 0) : Back w := by
  rintro ⟨z, j⟩
  obtain ⟨h1, h2⟩ := h j
  have t := lend_translate w z j
  rw [h1] at t
  rw [h2, add_zero] at t
  have e : (lcrn (0, j) 6).1 = Eisenstein.rot j := zero_add _
  rw [e] at t
  exact t
lemma back_seven (a b c d e f g : ℕ) {s : ℕ} (h1 : 1 ≤ s) (h2 : s ≤ 4) :
    Back [(a, s), (b, 5), (c, 1), (d, 7), (e, 1), (f, 5), (g, 5 - s)] := by
  refine Back.of_origin ?_
  obtain rfl | rfl | rfl | rfl : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  all_goals
    simp only [lend, larea, lcrn]
    decide
lemma back_five (a b c d e f g : ℕ) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 4) :
    Back [(a, p), (b, 1), (c, 7), (d, 1), (e, 5), (f, 5), (g, 5 - p)] := by
  refine Back.of_origin ?_
  obtain rfl | rfl | rfl | rfl : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  all_goals
    simp only [lend, larea, lcrn]
    decide
lemma back_five' (a b c d e f g : ℕ) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ 4) :
    Back [(a, p), (b, 5), (c, 5), (d, 1), (e, 7), (f, 1), (g, 5 - p)] := by
  refine Back.of_origin ?_
  obtain rfl | rfl | rfl | rfl : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
  all_goals
    simp only [lend, larea, lcrn]
    decide
lemma lend_append (l : LDart) (w₁ w₂ : Word) : lend l (w₁ ++ w₂) = lend (lend l w₁) w₂ := by
  induction w₁ generalizing l with
  | nil => rfl
  | cons s w ih => exact ih _
lemma larea_append (l : LDart) (w₁ w₂ : Word) :
    larea l (w₁ ++ w₂) = larea l w₁ + larea (lend l w₁) w₂ := by
  induction w₁ generalizing l with
  | nil => exact (zero_add _).symm
  | cons s w ih =>
    change _ + larea (lcrn l s.2) (w ++ w₂) = (_ + _) + _
    rw [ih, add_assoc]; rfl
lemma Back.wrap {E : Word} (h : Back E) (a b : ℕ) {s : ℕ} (hs : s ≤ 6) :
    Back ((a, s) :: (E ++ [(b, 6 - s)])) := by
  rintro ⟨z, j⟩
  set l₁ : LDart := lcrn (z, j) s with hl
  obtain ⟨h1, h2⟩ := h l₁
  have hz : l₁.1 = z + Eisenstein.rot j := rfl
  have hj : l₁.2 = j + 3 - (s : ZMod 6) := rfl
  have six : (6 : ZMod 6) = 0 := rfl
  have c6 : ((6 - s : ℕ) : ZMod 6) = -(s : ZMod 6) := by
    rw [Nat.cast_sub hs]; push_cast; rw [six, zero_sub]
  have r : Eisenstein.rot (j + 3 - (s : ZMod 6) + 3 - ((6 : ℕ) : ZMod 6)) =
      Eisenstein.rot (j - s) :=
    congrArg _ (by push_cast; linear_combination (0 : ZMod 6) * six)
  have r' : Eisenstein.rot (j + 3 - (s : ZMod 6)) = Eisenstein.rot (j - s + 3) :=
    congrArg _ (by ring)
  have key : ∀ i : ZMod 6, Eisenstein.det (Eisenstein.rot (i + 3)) (Eisenstein.rot i) = 0 ∧
      Eisenstein.rot (i + 3) + Eisenstein.rot i = 0 := by decide
  have ev : lend l₁ E = (z + Eisenstein.rot j + Eisenstein.rot (j + 3 - (s : ZMod 6)),
      j - (s : ZMod 6)) := by
    rw [h1]
    refine Prod.ext rfl ?_
    change l₁.2 + 3 - ((6 : ℕ) : ZMod 6) = _
    rw [hj]; push_cast; linear_combination (0 : ZMod 6) * six
  constructor
  · change lend l₁ (E ++ [(b, 6 - s)]) = _
    rw [lend_append, ev]
    refine Prod.ext ?_ ?_
    · change z + Eisenstein.rot j + Eisenstein.rot (j + 3 - (s : ZMod 6)) +
        Eisenstein.rot (j - (s : ZMod 6)) = z + Eisenstein.rot j
      rw [r', add_assoc, (key _).2, add_zero]
    · change j - (s : ZMod 6) + 3 - ((6 - s : ℕ) : ZMod 6) = j + 3 - ((6 : ℕ) : ZMod 6)
      rw [c6]; push_cast; linear_combination six
  · change Eisenstein.det z (Eisenstein.rot j) + larea l₁ (E ++ [(b, 6 - s)]) =
      Eisenstein.det z (Eisenstein.rot j)
    rw [larea_append, ev, h2, hz, hj]
    change _ + (_ + (Eisenstein.det (z + Eisenstein.rot j + Eisenstein.rot (j + 3 - (s : ZMod 6)))
      (Eisenstein.rot (j - (s : ZMod 6))) + 0)) = _
    have k1 := (key (j - s)).1
    have k2 := (key (j - s)).2
    rw [r', add_zero, Eisenstein.det_add_left (z + Eisenstein.rot j), k1, add_zero,
      ← Eisenstein.det_add_right, k2]
    simp [Eisenstein.det]
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
def Has (nm : ℕ → V) (w : Word) (y : V) : Prop := ∃ s ∈ w, nm s.1 = y
omit [DecidableEq V] [DecidableEq D] in
lemma vrot_crn (T : DartTriangulation V D) (e : D) (k : ℕ) :
    T.vrot (crn T e (k + 1)) = crn T e k := by
  rw [crn_succ, Equiv.apply_symm_apply]
omit [DecidableEq V] [DecidableEq D] in
lemma crn_rev (T : DartTriangulation V D) (e : D) (k i : ℕ) :
    crn T (T.rev (crn T e k)) i = crn T e (k + i) := by
  change (T.vrot.symm ^[i]) (T.rev (T.rev (crn T e k))) = (T.vrot.symm ^[k + i]) (T.rev e)
  rw [T.rev_rev, Nat.add_comm k, Function.iterate_add_apply]; rfl
lemma nbr_pos {e : D} {y : V} {g : ℕ} (h : P.tri.Adj (P.tri.head e) y)
    (hg : P.tri.deg (P.tri.head e) = g) (hy : y ≠ P.tri.tail e) :
    ∃ k, 1 ≤ k ∧ k < g ∧ P.tri.head (crn P.tri e k) = y := by
  obtain ⟨c, c1, c2⟩ := h
  obtain ⟨k, hk, h⟩ := crn_surj (T := P.tri) e c1
  rw [hg] at hk
  refine ⟨k + 1, by omega, lt_of_le_of_ne hk fun h' => hy ?_, by rw [h]; exact c2⟩
  rw [← c2, ← h, h', ← hg, crn_full, P.tri.head_rev]
lemma head_crn_inj {e : D} {i k g : ℕ} (hg : P.tri.deg (P.tri.head e) = g) (hi : i < g)
    (hk : k < g) (h : P.tri.head (crn P.tri e i) = P.tri.head (crn P.tri e k)) : i = k := by
  refine crn_inj (T := P.tri) e (by omega) (by omega) (P.simple.2 _ _ ?_ h)
  rw [crn_tail, crn_tail]
lemma two_sides {c : D} {y y' : V} (h1 : P.tri.Adj (P.tri.tail c) y)
    (h2 : P.tri.Adj (P.tri.head c) y) (h1' : P.tri.Adj (P.tri.tail c) y')
    (h2' : P.tri.Adj (P.tri.head c) y') (hne : y ≠ y') :
    (P.tri.head (P.tri.vrot c) = y ∧ P.tri.head (P.tri.vrot.symm c) = y') ∨
      (P.tri.head (P.tri.vrot c) = y' ∧ P.tri.head (P.tri.vrot.symm c) = y) := by
  have side : ∀ z, P.tri.Adj (P.tri.tail c) z → P.tri.Adj (P.tri.head c) z →
      z = P.tri.head (P.tri.vrot c) ∨ z = P.tri.head (P.tri.vrot.symm c) := by
    intro z a1 a2
    have hs : P.tri.vrot.symm c = P.tri.fnext (P.tri.rev c) := by
      rw [Equiv.symm_apply_eq]; exact (fnext_rev P.tri c).symm
    have e1 : (toPlaneMap P).opp c = P.tri.head (P.tri.vrot c) :=
      ((toPlaneMap P).head_vrot c).symm
    have e2 : (toPlaneMap P).opp ((toPlaneMap P).rev c) = P.tri.head (P.tri.vrot.symm c) := by
      rw [hs]; exact ((toPlaneMap P).head_fnext _).symm
    rw [← e1, ← e2]
    exact (toPlaneMap P).third_vertex_of_facial_triple
      ((toPlaneMap P).all_three_cycles_facial (P.tri.tail c) (P.tri.head c) z ⟨c, rfl, rfl⟩ a2
        (P.tri.adj_symm a1))
  rcases side y h1 h2 with a | a <;> rcases side y' h1' h2' with b | b
  · exact (hne (a.trans b.symm)).elim
  · exact Or.inl ⟨a.symm, b.symm⟩
  · exact Or.inr ⟨b.symm, a.symm⟩
  · exact (hne (a.trans b.symm)).elim
lemma add_leaf {nm : ℕ → V} {d : D} {w₁ w₂ : Word} {v m k g l : ℕ}
    (C : Contour P.tri nm d (w₁ ++ (v, m) :: w₂)) (h1 : 1 ≤ k) (h2 : k < m)
    (hu : P.tri.head (crn P.tri (wend P.tri d w₁) k) = nm l) (hg : P.tri.deg (nm l) = g)
    (hnew : ¬ Has nm (w₁ ++ (v, m) :: w₂) (nm l)) :
    Contour P.tri nm d (w₁ ++ (v, k) :: (l, g) :: (v, m - k) :: w₂) ∧
      wend P.tri d (w₁ ++ [(v, k), (l, g)]) = P.tri.rev (crn P.tri (wend P.tri d w₁) k) ∧
      ∀ y, Has nm (w₁ ++ (v, k) :: (l, g) :: (v, m - k) :: w₂) y ↔
        Has nm (w₁ ++ (v, m) :: w₂) y ∨ y = nm l := by
  refine ⟨?_, ?_, fun y => ?_⟩
  · have := C.grow (u := l) rfl h1 h2 hu fun s hs h => hnew ⟨s, hs, h.symm⟩
    rwa [hg] at this
  · rw [wend_append]
    change crn P.tri (crn P.tri (wend P.tri d w₁) k) g = _
    rw [← hg, ← hu, crn_full]
  · simp only [Has, List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left,
      eq_comm (a := y)]
    grind
structure Cluster (P : PlaneTriangulation V D) (A B n n' : V) : Prop where
  nodup : [A, B, n, n'].Nodup
  ab : P.tri.Adj A B
  an : P.tri.Adj A n
  bn : P.tri.Adj B n
  an' : P.tri.Adj A n'
  bn' : P.tri.Adj B n'
  dA : P.tri.deg A = 7
  dB : P.tri.deg B = 7
  dn : P.tri.deg n = 5
  dn' : P.tri.deg n' = 5
lemma Cluster.orient {A B n n' a : V} (h : Cluster P A B n n') (ha : a ∈ [A, B, n, n']) :
    ∃ A₁ B₁ n₁ n₂, Cluster P A₁ B₁ n₁ n₂ ∧ (∀ y, y ∈ [A₁, B₁, n₁, n₂] ↔ y ∈ [A, B, n, n']) ∧
      (a = A₁ ∨ a = n₁) := by
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨ab, an, an'⟩, ⟨bn, bn'⟩, nn⟩ := hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, _, h, fun _ => Iff.rfl, Or.inl rfl⟩
  · refine ⟨a, A, n, n', ⟨?_, P.tri.adj_symm h.ab, h.bn, h.an, h.bn', h.an', h.dB, h.dA, h.dn,
      h.dn'⟩, fun y => ?_, Or.inl rfl⟩
    · simp [Ne.symm ab, an, an', bn, bn', nn]
    · simp only [List.mem_cons]; tauto
  · exact ⟨_, _, _, _, h, fun _ => Iff.rfl, Or.inr rfl⟩
  · refine ⟨A, B, a, n, ⟨?_, h.ab, h.an', h.bn', h.an, h.bn, h.dA, h.dB, h.dn', h.dn⟩,
      fun y => ?_, Or.inr rfl⟩
    · simp [ab, an, an', bn, bn', Ne.symm nn]
    · simp only [List.mem_cons]; tauto
lemma has_five {H a b c d : Prop} (h : c → H) :
    ((H ∨ a) ∨ b) ∨ d ↔ H ∨ a ∨ b ∨ c ∨ d := by
  grind
lemma has_five' {H a b c d : Prop} (h : c → H) :
    ((H ∨ a) ∨ d) ∨ b ↔ H ∨ a ∨ b ∨ c ∨ d := by
  grind
set_option maxHeartbeats 800000 in
lemma Cluster.grow {A B n n' : V} (K : Cluster P A B n n') {nm : ℕ → V} {d : D} {w₁ w₂ : Word}
    {v g : ℕ} (C : Contour P.tri nm d (w₁ ++ (v, g) :: w₂))
    (hv : P.tri.head (wend P.tri d w₁) = A ∨ P.tri.head (wend P.tri d w₁) = n)
    (hg : P.tri.deg (P.tri.head (wend P.tri d w₁)) = g)
    (hq : P.tri.tail (wend P.tri d w₁) ∉ [A, B, n, n'])
    (hfresh : ∀ y ∈ [A, B, n, n'], y ≠ P.tri.head (wend P.tri d w₁) →
      ¬ Has nm (w₁ ++ (v, g) :: w₂) y)
    (hlab : ∀ y ∈ [A, B, n, n'], ∃ l, nm l = y) :
    ∃ E, Contour P.tri nm d (w₁ ++ E ++ w₂) ∧ Back E ∧
      ∀ y, Has nm (w₁ ++ E ++ w₂) y ↔
        Has nm (w₁ ++ (v, g) :: w₂) y ∨ y ∈ [A, B, n, n'] := by
  have hnd := K.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨ab, an, an'⟩, ⟨bn, bn'⟩, nn⟩ := hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
  obtain ⟨qA, qB, qn, qn'⟩ := hq
  obtain ⟨lA, hlA⟩ := hlab A (by simp)
  obtain ⟨lB, hlB⟩ := hlab B (by simp)
  obtain ⟨ln, hln⟩ := hlab n (by simp)
  obtain ⟨ln', hln'⟩ := hlab n' (by simp)
  set e := wend P.tri d w₁ with he
  have hself : Has nm (w₁ ++ (v, g) :: w₂) (P.tri.head e) := by
    have h1 : 1 ≤ g := C.pos (v, g) (by simp)
    have := C.lab _ (mem_wcor (T := P.tri) d w₁ w₂ (x := v) (m := g) le_rfl h1)
    rw [crn_tail] at this
    exact ⟨(v, g), by simp, this.symm⟩
  rcases hv with hv | hv
  ·
    have gA : g = 7 := by rw [← hg, hv]; exact K.dA
    subst gA
    obtain ⟨kB, k1, k2, kh⟩ := nbr_pos (e := e) (y := B) (g := 7) (by rw [hv]; exact K.ab) hg
      (Ne.symm qB)
    obtain ⟨s, rfl⟩ : ∃ s, kB = s + 1 := ⟨kB - 1, by omega⟩
    have tc : P.tri.tail (crn P.tri e (s + 1)) = A := by rw [crn_tail, hv]
    have sides := two_sides (P := P) (c := crn P.tri e (s + 1)) (y := n) (y' := n')
      (by rw [tc]; exact K.an) (by rw [kh]; exact K.bn) (by rw [tc]; exact K.an')
      (by rw [kh]; exact K.bn') nn
    rw [vrot_crn, ← crn_succ] at sides
    have full : P.tri.head (crn P.tri e 7) = P.tri.tail e := by
      rw [← hg, crn_full, P.tri.head_rev]
    have zero : P.tri.head (crn P.tri e 0) = P.tri.tail e := P.tri.head_rev e
    have s0 : s ≠ 0 := fun h => by
      subst h
      rw [zero] at sides
      rcases sides with ⟨h, -⟩ | ⟨h, -⟩
      · exact qn h
      · exact qn' h
    have s5 : s ≠ 5 := fun h => by
      subst h
      change _ ∧ P.tri.head (crn P.tri e 7) = _ ∨ _ ∧ P.tri.head (crn P.tri e 7) = _ at sides
      rw [full] at sides
      rcases sides with ⟨-, h⟩ | ⟨-, h⟩
      · exact qn' h
      · exact qn h
    obtain ⟨y₁, y₂, l₁, l₂, e1, e2, h1, h2, d1, d2, m1, m2, y12, cov⟩ :
        ∃ y₁ y₂ : V, ∃ l₁ l₂ : ℕ, nm l₁ = y₁ ∧ nm l₂ = y₂ ∧
          P.tri.head (crn P.tri e s) = y₁ ∧ P.tri.head (crn P.tri e (s + 1 + 1)) = y₂ ∧
          P.tri.deg y₁ = 5 ∧ P.tri.deg y₂ = 5 ∧ y₁ ∈ [A, B, n, n'] ∧ y₂ ∈ [A, B, n, n'] ∧
          (y₁ ≠ A ∧ y₂ ≠ A ∧ y₁ ≠ B ∧ y₂ ≠ B ∧ y₁ ≠ y₂) ∧
          ∀ y, y = y₁ ∨ y = y₂ ↔ y = n ∨ y = n' := by
      rcases sides with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨n, n', ln, ln', hln, hln', h1, h2, K.dn, K.dn', by simp, by simp,
          ⟨Ne.symm an, Ne.symm an', Ne.symm bn, Ne.symm bn', nn⟩, fun _ => Iff.rfl⟩
      · exact ⟨n', n, ln', ln, hln', hln, h1, h2, K.dn', K.dn, by simp, by simp,
          ⟨Ne.symm an', Ne.symm an, Ne.symm bn', Ne.symm bn, Ne.symm nn⟩, fun _ => or_comm⟩
    obtain ⟨y1A, y2A, y1B, y2B, y12⟩ := y12
    obtain ⟨C1, w1, H1⟩ := add_leaf (k := s) (l := l₁) (g := 5) C (by omega) (by omega)
      (by rw [← he, e1]; exact h1) (by rw [e1]; exact d1)
      (by rw [e1]; exact hfresh y₁ m1 (by rw [hv]; exact y1A))
    rw [← he] at w1
    have C1' : Contour P.tri nm d ((w₁ ++ [(v, s), (l₁, 5)]) ++ (v, 7 - s) :: w₂) := by
      simpa using C1
    obtain ⟨C2, w2, H2⟩ := add_leaf (k := 1) (l := lB) (g := 7) C1' le_rfl (by omega)
      (by rw [w1, crn_rev, hlB]; exact kh) (by rw [hlB]; exact K.dB)
      (by
        rw [hlB]
        rw [show (w₁ ++ [(v, s), (l₁, 5)]) ++ (v, 7 - s) :: w₂ =
          w₁ ++ (v, s) :: (l₁, 5) :: (v, 7 - s) :: w₂ by simp, H1, e1, not_or]
        exact ⟨hfresh B (by simp) (by rw [hv]; exact Ne.symm ab), Ne.symm y1B⟩)
    rw [w1, crn_rev] at w2
    have C2' : Contour P.tri nm d
        ((w₁ ++ [(v, s), (l₁, 5), (v, 1), (lB, 7)]) ++ (v, 7 - s - 1) :: w₂) := by
      simpa using C2
    have w2' : wend P.tri d (w₁ ++ [(v, s), (l₁, 5), (v, 1), (lB, 7)]) =
        P.tri.rev (crn P.tri e (s + 1)) := by
      rw [← w2]; simp
    have split1 : (w₁ ++ [(v, s), (l₁, 5), (v, 1), (lB, 7)]) ++ (v, 7 - s - 1) :: w₂ =
        (w₁ ++ [(v, s), (l₁, 5)]) ++ (v, 1) :: (lB, 7) :: (v, 7 - s - 1) :: w₂ := by simp
    have split2 : (w₁ ++ [(v, s), (l₁, 5)]) ++ (v, 7 - s) :: w₂ =
        w₁ ++ (v, s) :: (l₁, 5) :: (v, 7 - s) :: w₂ := by simp
    obtain ⟨C3, -, H3⟩ := add_leaf (k := 1) (l := l₂) (g := 5) C2' le_rfl (by omega)
      (by rw [w2', crn_rev, e2]; exact h2) (by rw [e2]; exact d2)
      (by
        rw [e2, split1, H2, split2, H1, e1, hlB, not_or, not_or]
        exact ⟨⟨hfresh y₂ m2 (by rw [hv]; exact y2A), Ne.symm y12⟩, y2B⟩)
    have out : w₁ ++ [(v, s), (l₁, 5), (v, 1), (lB, 7), (v, 1), (l₂, 5), (v, 5 - s)] ++ w₂ =
        (w₁ ++ [(v, s), (l₁, 5), (v, 1), (lB, 7)]) ++
          (v, 1) :: (l₂, 5) :: (v, 7 - s - 1 - 1) :: w₂ := by
      rw [show 7 - s - 1 - 1 = 5 - s by omega]; simp
    refine ⟨[(v, s), (l₁, 5), (v, 1), (lB, 7), (v, 1), (l₂, 5), (v, 5 - s)], ?_,
      back_seven _ _ _ _ _ _ _ (by omega) (by omega), fun y => ?_⟩
    · rw [out]; exact C3
    · rw [out, H3, split1, H2, split2, H1, e1, e2, hlB]
      have c := cov y
      have hA : y = A → Has nm (w₁ ++ (v, 7) :: w₂) y := fun h => by rw [h, ← hv]; exact hself
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rw [← c]
      constructor
      · rintro (((h | h) | h) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · rintro (h | h | h | h | h)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inl (hA h)))
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr h
  ·
    have gn : g = 5 := by rw [← hg, hv]; exact K.dn
    subst gn
    obtain ⟨p, p1, p2, ph⟩ := nbr_pos (e := e) (y := A) (g := 5)
      (by rw [hv]; exact P.tri.adj_symm K.an) hg (Ne.symm qA)
    obtain ⟨C1, -, H1⟩ := add_leaf (k := p) (l := lA) (g := 7) C p1 p2
      (by rw [← he, hlA]; exact ph) (by rw [hlA]; exact K.dA)
      (by rw [hlA]; exact hfresh A (by simp) (by rw [hv]; exact an))
    set c := crn P.tri e p with hc
    have cn : P.tri.head (P.tri.rev c) = n := by
      rw [P.tri.head_rev, hc, crn_tail, hv]
    have gc : P.tri.deg (P.tri.head c) = 7 := by rw [ph]; exact K.dA
    have we : wend P.tri d (w₁ ++ [(v, p)]) = c := by rw [wend_append]; rfl
    obtain ⟨kB, k1, k2, kh⟩ := nbr_pos (e := c) (y := B) (g := 7) (by rw [ph]; exact K.ab) gc
      (by rw [hc, crn_tail, hv]; exact bn)
    obtain ⟨t, rfl⟩ : ∃ t, kB = t + 1 := ⟨kB - 1, by omega⟩
    have tc : P.tri.tail (crn P.tri c (t + 1)) = A := by rw [crn_tail, ph]
    have sides := two_sides (P := P) (c := crn P.tri c (t + 1)) (y := n) (y' := n')
      (by rw [tc]; exact K.an) (by rw [kh]; exact K.bn) (by rw [tc]; exact K.an')
      (by rw [kh]; exact K.bn') nn
    rw [vrot_crn, ← crn_succ] at sides
    have full : P.tri.head (crn P.tri c 7) = n := by
      rw [← gc, crn_full]; exact cn
    have zero : P.tri.head (crn P.tri c 0) = n := cn
    have C1' : Contour P.tri nm d ((w₁ ++ [(v, p)]) ++ (lA, 7) :: (v, 5 - p) :: w₂) := by
      simpa using C1
    have split1 : (w₁ ++ [(v, p)]) ++ (lA, 7) :: (v, 5 - p) :: w₂ =
        w₁ ++ (v, p) :: (lA, 7) :: (v, 5 - p) :: w₂ := by simp
    have hA : ∀ y, y = n → Has nm (w₁ ++ (v, 5) :: w₂) y := fun y h => by
      rw [h, ← hv]; exact hself
    have freshB : ¬ Has nm (w₁ ++ (v, 5) :: w₂) B :=
      hfresh B (by simp) (by rw [hv]; exact bn)
    have freshn' : ¬ Has nm (w₁ ++ (v, 5) :: w₂) n' :=
      hfresh n' (by simp) (by rw [hv]; exact Ne.symm nn)
    have cases : (t = 0 ∧ P.tri.head (crn P.tri c (0 + 1 + 1)) = n') ∨
        (t = 5 ∧ P.tri.head (crn P.tri c 5) = n') := by
      rcases sides with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : t = 0 := head_crn_inj (P := P) gc (by omega) (by omega) (h1.trans zero.symm)
        exact Or.inl ⟨this, this ▸ h2⟩
      · have : t = 5 := by
          by_contra h
          have := head_crn_inj (P := P) gc (i := t + 1 + 1) (k := 0) (by omega) (by omega)
            (h2.trans zero.symm)
          omega
        exact Or.inr ⟨this, this ▸ h1⟩
    rcases cases with ⟨rfl, h3⟩ | ⟨rfl, h3⟩
    · obtain ⟨C2, w2, H2⟩ := add_leaf (k := 1) (l := lB) (g := 7) C1' le_rfl (by omega)
        (by rw [we, hlB]; exact kh) (by rw [hlB]; exact K.dB)
        (by rw [hlB, split1, H1, hlA, not_or]; exact ⟨freshB, Ne.symm ab⟩)
      rw [we] at w2
      have C2' : Contour P.tri nm d
          ((w₁ ++ [(v, p), (lA, 1), (lB, 7)]) ++ (lA, 6) :: (v, 5 - p) :: w₂) := by
        simpa using C2
      have w2' : wend P.tri d (w₁ ++ [(v, p), (lA, 1), (lB, 7)]) =
          P.tri.rev (crn P.tri c 1) := by
        rw [← w2]; simp
      have split2 : (w₁ ++ [(v, p), (lA, 1), (lB, 7)]) ++ (lA, 6) :: (v, 5 - p) :: w₂ =
          (w₁ ++ [(v, p)]) ++ (lA, 1) :: (lB, 7) :: (lA, 7 - 1) :: (v, 5 - p) :: w₂ := by simp
      obtain ⟨C3, -, H3⟩ := add_leaf (k := 1) (l := ln') (g := 5) C2' le_rfl (by omega)
        (by rw [w2', crn_rev, hln']; exact h3) (by rw [hln']; exact K.dn')
        (by
          rw [hln', split2, H2, split1, H1, hlA, hlB, not_or, not_or]
          exact ⟨⟨freshn', Ne.symm an'⟩, Ne.symm bn'⟩)
      have out : w₁ ++ [(v, p), (lA, 1), (lB, 7), (lA, 1), (ln', 5), (lA, 5), (v, 5 - p)] ++ w₂ =
          (w₁ ++ [(v, p), (lA, 1), (lB, 7)]) ++
            (lA, 1) :: (ln', 5) :: (lA, 6 - 1) :: (v, 5 - p) :: w₂ := by simp
      refine ⟨[(v, p), (lA, 1), (lB, 7), (lA, 1), (ln', 5), (lA, 5), (v, 5 - p)], ?_,
        back_five _ _ _ _ _ _ _ p1 (by omega), fun y => ?_⟩
      · rw [out]; exact C3
      · rw [out, H3, split2, H2, split1, H1, hlA, hlB, hln']
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact has_five (hA y)
    · obtain ⟨C2, w2, H2⟩ := add_leaf (k := 5) (l := ln') (g := 5) C1' (by omega) (by omega)
        (by rw [we, hln']; exact h3) (by rw [hln']; exact K.dn')
        (by rw [hln', split1, H1, hlA, not_or]; exact ⟨freshn', Ne.symm an'⟩)
      rw [we] at w2
      have C2' : Contour P.tri nm d
          ((w₁ ++ [(v, p), (lA, 5), (ln', 5)]) ++ (lA, 2) :: (v, 5 - p) :: w₂) := by
        simpa using C2
      have w2' : wend P.tri d (w₁ ++ [(v, p), (lA, 5), (ln', 5)]) =
          P.tri.rev (crn P.tri c 5) := by
        rw [← w2]; simp
      have split2 : (w₁ ++ [(v, p), (lA, 5), (ln', 5)]) ++ (lA, 2) :: (v, 5 - p) :: w₂ =
          (w₁ ++ [(v, p)]) ++ (lA, 5) :: (ln', 5) :: (lA, 7 - 5) :: (v, 5 - p) :: w₂ := by simp
      obtain ⟨C3, -, H3⟩ := add_leaf (k := 1) (l := lB) (g := 7) C2' le_rfl (by omega)
        (by rw [w2', crn_rev, hlB]; exact kh) (by rw [hlB]; exact K.dB)
        (by
          rw [hlB, split2, H2, split1, H1, hlA, hln', not_or, not_or]
          exact ⟨⟨freshB, Ne.symm ab⟩, bn'⟩)
      have out : w₁ ++ [(v, p), (lA, 5), (ln', 5), (lA, 1), (lB, 7), (lA, 1), (v, 5 - p)] ++ w₂ =
          (w₁ ++ [(v, p), (lA, 5), (ln', 5)]) ++
            (lA, 1) :: (lB, 7) :: (lA, 2 - 1) :: (v, 5 - p) :: w₂ := by simp
      refine ⟨[(v, p), (lA, 5), (ln', 5), (lA, 1), (lB, 7), (lA, 1), (v, 5 - p)], ?_,
        back_five' _ _ _ _ _ _ _ p1 (by omega), fun y => ?_⟩
      · rw [out]; exact C3
      · rw [out, H3, split2, H2, split1, H1, hlA, hlB, hln']
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        exact has_five' (hA y)
lemma Cluster.path {X Y m m' : V} (K : Cluster P X Y m m') {nm : ℕ → V} {d : D} (r : List V)
    (u : V) (w₁ w₂ : Word) (v g : ℕ) (C : Contour P.tri nm d (w₁ ++ (v, g) :: w₂))
    (hu : P.tri.head (wend P.tri d w₁) = u) (hg : P.tri.deg u = g)
    (hq : P.tri.tail (wend P.tri d w₁) ∉ [X, Y, m, m'])
    (hchain : (u :: r).IsChain P.tri.Adj)
    (hnd : (P.tri.tail (wend P.tri d w₁) :: u :: r).Nodup)
    (hmid : ∀ y ∈ (u :: r).dropLast, P.tri.deg y = 6 ∧ y ∉ [X, Y, m, m'])
    (hlast : (u :: r).getLast (List.cons_ne_nil _ _) = X ∨
      (u :: r).getLast (List.cons_ne_nil _ _) = m)
    (hfresh : ∀ y, y ∈ r ∨ y ∈ [X, Y, m, m'] → y ≠ u → ¬ Has nm (w₁ ++ (v, g) :: w₂) y)
    (hlab : ∀ y, y ∈ r ∨ y ∈ [X, Y, m, m'] → ∃ l, nm l = y) :
    ∃ M, Contour P.tri nm d (w₁ ++ M ++ w₂) ∧ Back M ∧
      ∀ y, Has nm (w₁ ++ M ++ w₂) y ↔
        Has nm (w₁ ++ (v, g) :: w₂) y ∨ y ∈ r ∨ y ∈ [X, Y, m, m'] := by
  induction r generalizing u w₁ w₂ v g with
  | nil =>
    change u = X ∨ u = m at hlast
    obtain ⟨E, h1, h2, h3⟩ := K.grow C (by rw [hu]; exact hlast) (by rw [hu]; exact hg) hq
      (fun y hy hne => hfresh y (Or.inr hy) (hu ▸ hne)) (fun y hy => hlab y (Or.inr hy))
    exact ⟨E, h1, h2, fun y => by rw [h3]; simp⟩
  | cons u' r ih =>
    set e := wend P.tri d w₁ with he
    obtain ⟨d6, uX⟩ := hmid u (by simp)
    have g6 : g = 6 := hg.symm.trans d6
    subst g6
    have hnd' := List.nodup_cons.mp hnd
    have hnd'' := List.nodup_cons.mp hnd'.2
    obtain ⟨adj, hchain'⟩ := List.isChain_cons_cons.mp hchain
    obtain ⟨l, hl⟩ := hlab u' (Or.inl (by simp))
    obtain ⟨s, s1, s2, sh⟩ := nbr_pos (e := e) (y := u') (g := 6) (by rw [hu]; exact adj)
      (by rw [hu]; exact d6) (fun h => hnd'.1 (by rw [← h]; simp))
    have u'u : u' ≠ u := fun h => hnd''.1 (by rw [← h]; simp)
    obtain ⟨C1, -, H1⟩ := add_leaf (k := s) (l := l) (g := P.tri.deg u') C s1 s2
      (by rw [← he, hl]; exact sh) (by rw [hl])
      (by rw [hl]; exact hfresh u' (Or.inl (by simp)) u'u)
    have split : (w₁ ++ [(v, s)]) ++ (l, P.tri.deg u') :: (v, 6 - s) :: w₂ =
        w₁ ++ (v, s) :: (l, P.tri.deg u') :: (v, 6 - s) :: w₂ := by simp
    have we : wend P.tri d (w₁ ++ [(v, s)]) = crn P.tri e s := by rw [wend_append]; rfl
    have tl : P.tri.tail (crn P.tri e s) = u := by rw [crn_tail, hu]
    obtain ⟨M, h1, h2, h3⟩ := ih u' (w₁ ++ [(v, s)]) ((v, 6 - s) :: w₂) l (P.tri.deg u')
      (by rw [split]; exact C1) (by rw [we]; exact sh) rfl (by rw [we, tl]; exact uX) hchain'
      (by rw [we, tl]; exact hnd'.2)
      (fun y hy => hmid y (by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
        exact List.mem_cons_of_mem _ hy))
      (by rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hlast)
      (fun y hy hne => by
        rw [split, H1, hl, not_or]
        refine ⟨hfresh y (hy.imp_left (List.mem_cons_of_mem _)) ?_, hne⟩
        rintro rfl
        rcases hy with hy | hy
        · exact hnd''.1 (List.mem_cons_of_mem _ hy)
        · exact uX hy)
      (fun y hy => hlab y (hy.imp_left (List.mem_cons_of_mem _)))
    have out : w₁ ++ ((v, s) :: (M ++ [(v, 6 - s)])) ++ w₂ =
        (w₁ ++ [(v, s)]) ++ M ++ (v, 6 - s) :: w₂ := by simp
    refine ⟨(v, s) :: (M ++ [(v, 6 - s)]), by rw [out]; exact h1, h2.wrap _ _ (by omega),
      fun y => ?_⟩
    rw [out, h3, split, H1, hl, List.mem_cons (a := y) (b := u')]
    tauto
lemma Contour.larea_eq_neg_two (S : Surf P) (hT : Counts P.tri) {nm : ℕ → V} {d : D} {w : Word}
    (C : Contour P.tri nm d w) (hreg : ∀ v, ¬ Has nm w v → P.tri.deg v = 6) :
    lend (0, 0) w = (0, 0) ∧ larea (0, 0) w = -2 := by
  let U : Finset V := (w.map fun s => nm s.1).toFinset
  have hU : ∀ v, v ∈ U ↔ Has nm w v := fun v => by simp [U, Has]
  have hreg' : ∀ v, v ∉ U → P.tri.deg v = 6 := fun v hv => hreg v fun h => hv ((hU v).mpr h)
  have hsum : ∑ v ∈ U, ((P.tri.deg v : ℤ) - 6) = 0 := by
    have := sum_core (P := P) U (fun _ => 1) hreg'
    simp only [one_mul] at this
    rw [← this]
    exact P.ext.sum_defect_zero
  obtain ⟨φ, hφ⟩ := exists_dev S.closes S.exact S.conn (S := (wdarts P.tri d w).toFinset)
    (fun e he => List.mem_toFinset.mpr (C.symm e (List.mem_toFinset.mp he))) (u := P.tri.tail d)
    (U := U) (fun v hv => by
      obtain ⟨s, hs, rfl⟩ := (hU v).mp hv
      exact C.reach (fun e he => List.mem_toFinset.mpr he) hs)
    (fun e he => by
      obtain ⟨⟨y, c⟩, hc, rfl⟩ := List.mem_map.mp (C.dart_cor (List.mem_toFinset.mp he))
      obtain ⟨s, hs, h⟩ := wcor_label hc
      exact (hU _).mpr ⟨s, hs, by rw [h]; exact (C.lab _ hc).symm⟩) hreg' hsum
  obtain ⟨ψ, hψ, h0⟩ := hφ.move d (0, 0)
  have t := (C.trace hT hψ).1
  rw [h0] at t
  exact ⟨t.close, t.area⟩
theorem twoFlat : TwoFlat := by
  intro V D _ _ P S hT A B n n' X Y m m' hnd ab an bn an' bn' xy xm ym xm' ym' dA dB dX dY dn dn'
    dm dm' hreg
  have split : [A, B, n, n', X, Y, m, m'] = [A, B, n, n'] ++ [X, Y, m, m'] := rfl
  rw [split] at hnd
  obtain ⟨nd1, nd2, disj⟩ := List.nodup_append'.mp hnd
  have K1 : Cluster P A B n n' := ⟨nd1, ab, an, bn, an', bn', dA, dB, dn, dn'⟩
  have K2 : Cluster P X Y m m' := ⟨nd2, xy, xm, ym, xm', ym', dX, dY, dm, dm'⟩
  let G : SimpleGraph V :=
    { Adj := P.tri.Adj
      symm := ⟨fun _ _ h => P.tri.adj_symm h⟩
      loopless := ⟨fun v ⟨e, h1, h2⟩ => P.simple.1 e (h1.trans h2.symm)⟩ }
  have reach : ∀ a x, G.Reachable a x := fun a x => by
    rw [SimpleGraph.reachable_iff_reflTransGen]
    exact S.conn a x
  obtain ⟨⟨a, x⟩, hax, hmin⟩ := Finset.exists_min_image
    ([A, B, n, n'].toFinset ×ˢ [X, Y, m, m'].toFinset) (fun q => G.dist q.1 q.2)
    ⟨(A, X), by simp⟩
  rw [Finset.mem_product, List.mem_toFinset, List.mem_toFinset] at hax
  have hmin' : ∀ b y, b ∈ [A, B, n, n'] → y ∈ [X, Y, m, m'] → G.dist a x ≤ G.dist b y :=
    fun b y hb hy => hmin (b, y)
      (Finset.mem_product.mpr ⟨List.mem_toFinset.mpr hb, List.mem_toFinset.mpr hy⟩)
  obtain ⟨p, hp⟩ := (reach a x).exists_walk_length_eq_dist
  have path := p.isPath_of_length_eq_dist hp
  have only1 : ∀ z ∈ p.support, z ∈ [A, B, n, n'] → z = a := by
    intro z hz hz1
    by_contra h
    have h1 := SimpleGraph.dist_le (p.dropUntil z hz)
    have h2 := p.length_dropUntil_lt_length hz h
    have h3 := hmin' z x hz1 hax.2
    omega
  have only2 : ∀ z ∈ p.support, z ∈ [X, Y, m, m'] → z = x := by
    intro z hz hz2
    by_contra h
    have h1 := SimpleGraph.dist_le (p.takeUntil z hz)
    have h2 := p.length_takeUntil_lt_length hz h
    have h3 := hmin' a z hax.1 hz2
    omega
  change a ∈ [A, B, n, n'] ∧ x ∈ [X, Y, m, m'] at hax
  obtain ⟨A₁, B₁, n₁, n₂, L1, set1, ha⟩ := K1.orient hax.1
  obtain ⟨X₁, Y₁, m₁, m₂, L2, set2, hx⟩ := K2.orient hax.2
  change a = A₁ ∨ a = n₁ at ha
  change x = X₁ ∨ x = m₁ at hx
  have a2 : a ∉ [X₁, Y₁, m₁, m₂] := fun h => disj hax.1 ((set2 a).mp h)
  have ax : a ≠ x := fun h => disj hax.1 (h ▸ hax.2)
  obtain ⟨p1, r, hsup⟩ : ∃ p1 r, p.support = a :: p1 :: r := by
    cases p with
    | nil => exact (ax rfl).elim
    | cons h q =>
      exact ⟨_, q.support.tail, by rw [SimpleGraph.Walk.support_cons, q.cons_tail_support]⟩
  have hchain : (a :: p1 :: r).IsChain P.tri.Adj := hsup ▸ p.isChain_adj_support
  have hndp : (a :: p1 :: r).Nodup := hsup ▸ path.support_nodup
  have hlastx : (p1 :: r).getLast (List.cons_ne_nil _ _) = x := by
    have h := p.getLast_support
    simp only [hsup] at h
    rwa [List.getLast_cons (List.cons_ne_nil _ _)] at h
  obtain ⟨adj1, hchain'⟩ := List.isChain_cons_cons.mp hchain
  have hnda := List.nodup_cons.mp hndp
  have insup : ∀ y ∈ p1 :: r, y ∈ p.support ∧ y ≠ a := fun y hy =>
    ⟨by rw [hsup]; exact List.mem_cons_of_mem _ hy, fun h => hnda.1 (h ▸ hy)⟩
  have out1 : ∀ y ∈ p1 :: r, y ∉ [A₁, B₁, n₁, n₂] := fun y hy h =>
    (insup y hy).2 (only1 y (insup y hy).1 ((set1 y).mp h))
  set vs := [A₁, B₁, n₁, n₂] ++ [X₁, Y₁, m₁, m₂] ++ (p1 :: r) with hvs
  let nm : ℕ → V := fun i => vs.getD i A
  have lab : ∀ y ∈ vs, ∃ l, nm l = y := fun y hy => by
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem hy
    exact ⟨i, by simp only [nm, List.getD_eq_getElem _ _ hi, h]⟩
  have lab1 : ∀ y ∈ [A₁, B₁, n₁, n₂], ∃ l, nm l = y := fun y hy =>
    lab y (List.mem_append_left _ (List.mem_append_left _ hy))
  have lab2 : ∀ y ∈ [X₁, Y₁, m₁, m₂], ∃ l, nm l = y := fun y hy =>
    lab y (List.mem_append_left _ (List.mem_append_right _ hy))
  have lab3 : ∀ y ∈ p1 :: r, ∃ l, nm l = y := fun y hy => lab y (List.mem_append_right _ hy)
  have aA : a ∈ [A₁, B₁, n₁, n₂] := by rcases ha with h | h <;> simp [h]
  obtain ⟨la, hla⟩ := lab1 a aA
  obtain ⟨lp, hlp⟩ := lab3 p1 (by simp)
  obtain ⟨d, d1, d2⟩ := P.tri.adj_symm adj1
  have C0 := Contour.base (T := P.tri) P.simple (nm := nm) (x := lp) (a := la) (d := d)
    (by rw [hlp]; exact d1) (by rw [hla]; exact d2)
  rw [hla, hlp] at C0
  have Has0 : ∀ y, Has nm [(la, P.tri.deg a), (lp, P.tri.deg p1)] y ↔ y = a ∨ y = p1 := by
    intro y
    simp [Has, hla, hlp, eq_comm]
  obtain ⟨E, C1, back1, H1⟩ := L1.grow (w₁ := []) (w₂ := [(lp, P.tri.deg p1)]) (v := la)
    (g := P.tri.deg a) C0
    (by change P.tri.head d = A₁ ∨ P.tri.head d = n₁; rwa [d2])
    (by change P.tri.deg (P.tri.head d) = _; rw [d2])
    (by change P.tri.tail d ∉ _; rw [d1]; exact out1 p1 (by simp))
    (fun y hy hne => by
      change y ≠ P.tri.head d at hne
      rw [d2] at hne
      change ¬ Has nm [(la, P.tri.deg a), (lp, P.tri.deg p1)] y
      rw [Has0, not_or]
      exact ⟨hne, fun h => out1 p1 (by simp) (h ▸ hy)⟩) lab1
  simp only [List.nil_append] at C1 H1
  have wE : wend P.tri d E = P.tri.rev d := by
    have h1 : P.tri.head (wend P.tri d E) = p1 := by
      have h0 : 1 ≤ P.tri.deg p1 := C1.pos (lp, P.tri.deg p1) (by simp)
      have := C1.lab _ (mem_wcor (T := P.tri) d E [] (x := lp) (m := P.tri.deg p1) le_rfl h0)
      rw [crn_tail] at this
      exact this.trans hlp
    have h2 := C1.close
    rw [wend_append] at h2
    change crn P.tri (wend P.tri d E) (P.tri.deg p1) = d at h2
    rw [← h1, crn_full] at h2
    conv_rhs => rw [← h2]
    rw [P.tri.rev_rev]
  have twE : P.tri.tail (wend P.tri d E) = a := by rw [wE]; exact d2
  obtain ⟨M, C2, back2, H2⟩ := L2.path (nm := nm) (d := d) r p1 E [] lp (P.tri.deg p1) C1
    (by rw [wE, P.tri.head_rev]; exact d1) rfl (by rw [twE]; exact a2) hchain'
    (by rw [twE]; exact hndp)
    (fun y hy => by
      have hy' := List.mem_of_mem_dropLast hy
      have yx : y ≠ x := by
        intro h
        have h1 := List.dropLast_append_getLast (List.cons_ne_nil p1 r)
        rw [hlastx] at h1
        have h2 := (List.nodup_cons.mp hndp).2
        rw [← h1] at h2
        exact (List.nodup_append'.mp h2).2.2 hy (by rw [h]; simp)
      have y2 : y ∉ [X, Y, m, m'] := fun h => yx (only2 y (insup y hy').1 h)
      refine ⟨hreg y fun h => ?_, fun h => y2 ((set2 y).mp h)⟩
      rcases List.mem_append.mp (split ▸ h) with h | h
      · exact out1 y hy' ((set1 y).mpr h)
      · exact y2 h)
    (by rw [hlastx]; exact hx)
    (fun y hy hne => by
      rw [H1, Has0, not_or, not_or]
      have y1 : y ∉ [A₁, B₁, n₁, n₂] := by
        rcases hy with hy | hy
        · exact out1 y (List.mem_cons_of_mem _ hy)
        · exact fun h => disj ((set1 y).mp h) ((set2 y).mp hy)
      exact ⟨⟨fun h => y1 (h ▸ aA), hne⟩, y1⟩)
    (fun y hy => hy.elim (fun h => lab3 y (List.mem_cons_of_mem _ h)) (lab2 y))
  rw [List.append_nil] at C2 H2
  have all : ∀ y, y ∈ [A, B, n, n', X, Y, m, m'] → Has nm (E ++ M) y := by
    intro y hy
    rw [H2, H1]
    rcases List.mem_append.mp (split ▸ hy) with h | h
    · exact Or.inl (Or.inr ((set1 y).mpr h))
    · exact Or.inr (Or.inr ((set2 y).mpr h))
  have area := (C2.larea_eq_neg_two S hT fun v hv => hreg v fun h => hv (all v h)).2
  rw [larea_append, (back1 _).1, (back1 _).2, (back2 _).2] at area
  revert area
  decide
end ErdosOler.Structure
end
section
namespace ErdosOler.Disk
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
end ErdosOler.Disk
end
section
namespace ErdosOler.Disk
open ErdosOler.M2 ErdosOler.M4 ErdosOler.GlueA ErdosOler.Close1 ErdosOler.Foundations.F1
open ErdosOler.Structure
section
variable (k : ℕ) (ℓ : ℝ)
end
end ErdosOler.Disk
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
omit [DecidableEq V] [DecidableEq D] in
lemma sum_filter_max (s : Finset V) (f : V → ℤ) :
    ∑ v ∈ s, max (f v) 0 = ∑ v ∈ s.filter (fun v => 0 < f v), f v := by
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ => by split_ifs <;> omega
lemma mem_core_pos (v : V) : v ∈ P.ext.coreV.filter (fun v => 0 < P.tri.defect v) ↔
    6 < P.tri.deg v := by
  have h : P.tri.defect v = (P.tri.deg v : ℤ) - 6 := rfl
  rw [Finset.mem_filter]
  refine ⟨fun h' => by omega, fun h' => ⟨?_, by omega⟩⟩
  by_contra hc
  have := P.ext.regular_outside_core v hc
  omega
lemma mem_core_neg (v : V) : v ∈ P.ext.coreV.filter (fun v => 0 < -P.tri.defect v) ↔
    P.tri.deg v < 6 := by
  have h : P.tri.defect v = (P.tri.deg v : ℤ) - 6 := rfl
  rw [Finset.mem_filter]
  refine ⟨fun h' => by omega, fun h' => ⟨?_, by omega⟩⟩
  by_contra hc
  have := P.ext.regular_outside_core v hc
  omega
lemma sum_weight (s : Finset V) (g : V → ℝ) (h : ∀ v, v ∉ s → g v = 0) :
    ∑ v ∈ (toPlaneMap P).coreV, g v * ((toPlaneMap P).defect v : ℝ) =
      ∑ v ∈ s, g v * ((P.tri.deg v : ℝ) - 6) := by
  have e : ∀ v, ((toPlaneMap P).defect v : ℝ) = (P.tri.deg v : ℝ) - 6 := fun v => by
    change (((P.tri.deg v : ℤ) - 6 : ℤ) : ℝ) = _
    push_cast; ring
  simp only [e]
  refine (Finset.sum_subset (Finset.subset_union_left (s₂ := s)) (fun v _ hv => ?_)).trans
    (Finset.sum_subset (Finset.subset_union_right (s₁ := (toPlaneMap P).coreV))
      (fun v _ hv => by rw [h v hv, zero_mul])).symm
  have h1 : (P.tri.deg v : ℤ) - 6 = 0 := P.ext.regular_outside_core v hv
  have h2 : (P.tri.deg v : ℝ) - 6 = 0 := by exact_mod_cast h1
  rw [h2, mul_zero]
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
namespace Star
def R (p q : Fin 10) : Bool :=
  if p.val < 7 then
    if q.val < 7 then decide (q.val = (p.val + 1) % 7 ∨ p.val = (q.val + 1) % 7)
    else decide (q = 7 ∨ q = 9)
  else if q.val < 7 then decide (p = 7 ∨ p = 9)
  else decide (p ≠ 7 ∧ q ≠ 7)
section
variable {V D : Type*} [DecidableEq V] [DecidableEq D] (M : PlaneMap V D) (x : D)
def u (n : ℕ) : V := M.head ((M.vrot ^[n]) x)
variable (I : Finset V)
variable {M x I}
variable (per : (M.vrot ^[7]) x = x)
include per
variable (M x I)
variable {M x I}
variable (inj : ∀ i j : ℕ, i < 7 → j < 7 → u M x i = u M x j → i = j)
  (far : ∀ v ∈ I, v ≠ M.tail x ∧ ¬ M.Adj (M.tail x) v ∧
    ∀ w, M.Adj (M.tail x) w → ¬ M.Adj w v)
end
end Star
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
namespace Far
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
variable {X : V} {I : Finset V} {α β : ℝ}
variable (far : ∀ v ∈ I, v ≠ X ∧ ¬ P.tri.Adj X v ∧ ∀ w, P.tri.Adj X w → ¬ P.tri.Adj w v)
include far
lemma near {v w : V} (hv : v ∈ I) (h : P.tri.Adj v w) : w ≠ X ∧ ¬ P.tri.Adj X w := by
  have h' := (toPlaneMap P).adj_symm h
  exact ⟨fun e => (far v hv).2.1 ((toPlaneMap P).adj_symm (e ▸ h)),
    fun a => (far v hv).2.2 w a h'⟩
end Far
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
namespace LargeFour
variable {V D : Type} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
lemma symm {u v : V} (h : P.tri.Adj u v) : P.tri.Adj v u := (toPlaneMap P).adj_symm h
lemma nsymm {u v : V} (h : ¬ P.tri.Adj u v) : ¬ P.tri.Adj v u := fun a => h (symm a)
lemma ane {u v : V} (h : P.tri.Adj u v) : u ≠ v := (toPlaneMap P).adj_ne h
lemma ne_of_deg {u v : V} {a b : ℕ} (hu : P.tri.deg u = a) (hv : P.tri.deg v = b) (h : a ≠ b) :
    u ≠ v := by
  rintro rfl
  exact h (hu.symm.trans hv)
lemma four_le (v : V) : 4 ≤ P.tri.deg v := P.min_deg_four v
lemma third {d : D} {w : V} (h1 : P.tri.Adj (P.tri.tail d) w) (h2 : P.tri.Adj (P.tri.head d) w) :
    w = (toPlaneMap P).opp d ∨ w = (toPlaneMap P).opp ((toPlaneMap P).rev d) :=
  (toPlaneMap P).third_vertex_of_facial_triple
    ((toPlaneMap P).all_three_cycles_facial (P.tri.tail d) (P.tri.head d) w ⟨d, rfl, rfl⟩ h2
      (symm h1))
lemma opp_adj (d : D) : P.tri.Adj (P.tri.tail d) ((toPlaneMap P).opp d) ∧
    P.tri.Adj (P.tri.head d) ((toPlaneMap P).opp d) :=
  ⟨(toPlaneMap P).adj_tail_opp d, (toPlaneMap P).adj_head_opp d⟩
lemma opp_rev_adj (d : D) : P.tri.Adj (P.tri.tail d) ((toPlaneMap P).opp ((toPlaneMap P).rev d)) ∧
    P.tri.Adj (P.tri.head d) ((toPlaneMap P).opp ((toPlaneMap P).rev d)) := by
  have h := opp_adj (P := P) ((toPlaneMap P).rev d)
  have e : P.tri.head (P.tri.rev d) = P.tri.tail d := (toPlaneMap P).head_rev d
  change P.tri.Adj (P.tri.head d) _ ∧ P.tri.Adj (P.tri.head (P.tri.rev d)) _ at h
  rw [e] at h
  exact ⟨h.2, h.1⟩
lemma sum_core (X : Finset V) :
    ∑ v ∈ (toPlaneMap P).coreV.filter (fun v => v ∈ X), (toPlaneMap P).defect v =
      ∑ v ∈ X, ((P.tri.deg v : ℤ) - 6) := by
  refine Finset.sum_subset (fun v hv => (Finset.mem_filter.mp hv).2) (fun v hv hn => ?_)
  exact (toPlaneMap P).regular_outside_core v fun h => hn (Finset.mem_filter.mpr ⟨h, hv⟩)
lemma darts (E : Finset (Sym2 V)) : ∃ U : Finset D, (∀ d ∈ U, P.tri.rev d ∈ U) ∧
    U.card ≤ 2 * E.card ∧ ∀ d, s(P.tri.tail d, P.tri.head d) ∈ E → d ∈ U := by
  classical
  let f : Sym2 V → Finset D := fun e =>
    if h : ∃ d, s(P.tri.tail d, P.tri.head d) = e then {h.choose, P.tri.rev h.choose} else ∅
  refine ⟨E.biUnion f, fun d hd => ?_, ?_, fun d hd => ?_⟩
  · obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp hd
    refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
    simp only [f] at hde ⊢
    split_ifs at hde ⊢ with h
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hde ⊢
      rcases hde with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (P.tri.rev_rev _)
    · simp at hde
  · rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun e _ => ?_
    simp only [f]
    split_ifs
    · exact Finset.card_le_two
    · simp
  · refine Finset.mem_biUnion.mpr ⟨_, hd, ?_⟩
    have h : ∃ d', s(P.tri.tail d', P.tri.head d') = s(P.tri.tail d, P.tri.head d) := ⟨d, rfl⟩
    simp only [f, dif_pos h, Finset.mem_insert, Finset.mem_singleton]
    have M := toPlaneMap P
    rcases Sym2.eq_iff.mp h.choose_spec with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (P.simple.2 _ _ a.symm b.symm)
    · refine Or.inr (P.simple.2 _ _ b.symm ?_)
      change _ = P.tri.tail (P.tri.rev (P.tri.rev _))
      rw [P.tri.rev_rev]
      exact a.symm
lemma binary (S : Surf P) (X : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ u ∈ X, ∀ v ∈ X, P.tri.Adj u v →
      (∃ w ∈ X, P.tri.Adj u w ∧ P.tri.Adj v w) ∨ s(u, v) ∈ E) :
    2 * ∑ v ∈ X, ((P.tri.deg v : ℤ) - 6) ≤ 6 + E.card := by
  obtain ⟨U, hr, hc, hm⟩ := darts (P := P) E
  let M := toPlaneMap P
  have h := M.lemma_binary S.budget (fun v => v ∈ X) U hr (fun d ⟨h1, h2, h3, h4⟩ => by
    rcases hE _ h1 _ h2 ⟨d, rfl, rfl⟩ with ⟨w, hw, a, b⟩ | h
    swap
    · exact hm d h
    exfalso
    rcases third a b with e | e
    · exact h3 (e ▸ hw)
    · exact h4 (e ▸ hw))
  rw [sum_core] at h
  omega
lemma isolated (S : Surf P) (X : Finset V) (E : Finset (Sym2 V))
    (hE : ∀ u ∈ X, ∀ v ∈ X, P.tri.Adj u v →
      (∃ w ∈ X, P.tri.Adj u w ∧ P.tri.Adj v w) ∨ s(u, v) ∈ E)
    {n : V} (hnX : n ∉ X) (hfar : ∀ x ∈ X, ¬ P.tri.Adj x n) :
    60 * (∑ v ∈ X, ((P.tri.deg v : ℤ) - 6) + (6 - (P.tri.deg n : ℤ))) < 200 + 30 * E.card := by
  obtain ⟨U, hr, hc, hm⟩ := darts (P := P) E
  let M := toPlaneMap P
  let a : V → ℝ := fun v => if v ∈ X then 1 else if v = n then -1 else 0
  have aX : ∀ v ∈ X, a v = 1 := fun v h => if_pos h
  have an : a n = -1 := by simp only [a, if_neg hnX, if_true]
  have a0 : ∀ v, v ∉ X → v ≠ n → a v = 0 := fun v h h' => by simp only [a, if_neg h, if_neg h']
  have le1 : ∀ v, a v ≤ 1 := fun v => by simp only [a]; split_ifs <;> norm_num
  have ge : ∀ v, -1 ≤ a v := fun v => by simp only [a]; split_ifs <;> norm_num
  have ge0 : ∀ v, v ≠ n → 0 ≤ a v := fun v h => by simp only [a, if_neg h]; split_ifs <;> norm_num
  have nb : ∀ v, P.tri.Adj v n → a v = 0 := fun v h =>
    a0 v (fun hv => hfar v hv h) (ane h)
  have hq : ∀ d, M.qDart a d ≤ 2 := fun d => by
    change a (M.tail d) + a (M.head d) - 2 * a (M.opp d) ≤ 2
    by_cases h : M.opp d = n
    · have p := opp_adj (P := P) d
      change P.tri.Adj (M.tail d) (M.opp d) ∧ P.tri.Adj (M.head d) (M.opp d) at p
      rw [h] at p
      rw [h, an, nb _ p.1, nb _ p.2]; norm_num
    · linarith [le1 (M.tail d), le1 (M.head d), ge0 _ h]
  have hdrop : ∀ d, a (M.tail d) - a (M.head d) ≤ 6 / 5 := fun d => by
    have adj : P.tri.Adj (M.tail d) (M.head d) := ⟨d, rfl, rfl⟩
    by_cases h : M.head d = n
    · rw [h] at adj ⊢
      rw [an, nb _ adj]; norm_num
    · linarith [le1 (M.tail d), ge0 _ h]
  have hedge : ∀ d, d ∉ U → M.edgeTest a d ≤ 1 := fun d hd => by
    change a (M.tail d) + a (M.head d) - a (M.opp d) - a (M.opp (M.rev d)) ≤ 1
    have adj : P.tri.Adj (M.tail d) (M.head d) := ⟨d, rfl, rfl⟩
    have p : P.tri.Adj (M.tail d) (M.opp d) ∧ P.tri.Adj (M.head d) (M.opp d) := opp_adj d
    have q : P.tri.Adj (M.tail d) (M.opp (M.rev d)) ∧ P.tri.Adj (M.head d) (M.opp (M.rev d)) :=
      opp_rev_adj d
    have ne : M.opp d ≠ M.opp (M.rev d) := M.opp_ne_opp_rev d
    by_cases h : M.opp d = n ∨ M.opp (M.rev d) = n
    · have t : P.tri.Adj (M.tail d) n ∧ P.tri.Adj (M.head d) n := by
        rcases h with h | h
        · exact h ▸ p
        · exact h ▸ q
      rw [nb _ t.1, nb _ t.2]
      rcases h with h | h
      · have := ge0 (M.opp (M.rev d)) (fun e => ne (h.trans e.symm))
        linarith [ge (M.opp d)]
      · have := ge0 (M.opp d) (fun e => ne (e.trans h.symm))
        linarith [ge (M.opp (M.rev d))]
    rw [not_or] at h
    have o1 := ge0 _ h.1
    have o2 := ge0 _ h.2
    by_cases ht : M.tail d ∈ X
    · by_cases hh : M.head d ∈ X
      · by_cases c : M.opp d ∈ X
        · rw [aX _ ht, aX _ hh, aX _ c]; linarith
        by_cases c' : M.opp (M.rev d) ∈ X
        · rw [aX _ ht, aX _ hh, aX _ c']; linarith
        rcases hE _ ht _ hh adj with ⟨w, hw, x, y⟩ | h
        swap
        · exact (hd (hm d h)).elim
        exfalso
        rcases third x y with e | e
        · exact c (e ▸ hw)
        · exact c' (e ▸ hw)
      have : a (M.head d) ≤ 0 := by
        simp only [a, if_neg hh]; split_ifs <;> norm_num
      linarith [le1 (M.tail d)]
    have : a (M.tail d) ≤ 0 := by
      simp only [a, if_neg ht]; split_ifs <;> norm_num
    linarith [le1 (M.head d)]
  have key := S.budget.sigma_lt_with_failures a U hr hq hedge hdrop
  have e := sum_weight (P := P) (insert n X) a (fun v hv => by
    rw [Finset.mem_insert, not_or] at hv
    exact a0 v hv.2 hv.1)
  have eX : ∑ v ∈ X, a v * ((P.tri.deg v : ℝ) - 6) = ∑ v ∈ X, ((P.tri.deg v : ℝ) - 6) :=
    Finset.sum_congr rfl fun v hv => by rw [aX v hv, one_mul]
  rw [e, Finset.sum_insert hnX, eX, an] at key
  have hc' : (U.card : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hc
  have : (60 : ℝ) * (∑ v ∈ X, ((P.tri.deg v : ℝ) - 6) + (6 - (P.tri.deg n : ℝ))) <
      200 + 30 * E.card := by linarith
  exact_mod_cast this
lemma mkIn (F : PFam) (l : List V) (z : V) (hl : l.map P.tri.deg = F.degs) (hnd : l.Nodup)
    (hch : l.IsChain P.tri.Adj)
    (hbad : ∀ p ∈ F.bad, ¬ P.tri.Adj (l.getD p.1 z) (l.getD p.2 z))
    (hreq : ∀ p ∈ F.req, P.tri.Adj (l.getD p.1 z) (l.getD p.2 z))
    (hpos : ∀ v, 6 < P.tri.deg v → v ∈ l)
    (hang : ∀ v, v ∉ l → P.tri.deg v < 6 → ∃ p ∈ F.host, P.tri.Adj (l.getD p.1 z) v)
    (hload : ∀ p ∈ F.host, p.2 < F.units → ∀ N : Finset V,
      (∀ v ∈ N, v ∉ l ∧ P.tri.deg v < 6 ∧ P.tri.Adj (l.getD p.1 z) v ∧
        ∀ h ∈ F.before p.1, ¬ P.tri.Adj (l.getD h z) v) → ∑ v ∈ N, (6 - P.tri.deg v) ≤ p.2)
    (ht : F.turn = 0 := by rfl) :
    F.In P (fun i => l.getD i z) := by
  have len : F.degs.length = l.length := by rw [← hl, List.length_map]
  have get : ∀ i (h : i < l.length), l.getD i z = l[i] := fun i h => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  have out : ∀ v, (∀ i < F.degs.length, v ≠ l.getD i z) → v ∉ l := fun v h hv => by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hv
    exact h i (len ▸ hi) (by rw [get i hi, e])
  refine ⟨fun i hi => ?_, fun i hi j hj e => ?_, fun i hi => ?_, hbad, hreq,
    fun h => absurd ht h, fun v hv => ?_,
    fun v hv h => hang v (out v hv) h, fun p hp hu N hN => hload p hp hu N fun v hv => ?_⟩
  · have hi' : i < l.length := len ▸ hi
    change P.tri.deg (l.getD i z) = F.degs.getD i 0
    rw [← hl, get i hi', List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi']
    rfl
  · change l.getD i z = l.getD j z at e
    rw [get i (len ▸ hi), get j (len ▸ hj)] at e
    exact (hnd.getElem_inj_iff).mp e
  · rw [get i (by omega), get (i + 1) (by omega)]
    exact hch.getElem i (by omega)
  · by_contra hc
    exact out v hv (hpos v (by omega))
  · obtain ⟨h1, h2⟩ := hN v hv
    exact ⟨out v h1, h2⟩
lemma mkIn' (F : PFam) (l : List V) (z : V) (hl : l.map P.tri.deg = F.degs) (hnd : l.Nodup)
    (hch : l.IsChain P.tri.Adj)
    (hbad : ∀ p ∈ F.bad, ¬ P.tri.Adj (l.getD p.1 z) (l.getD p.2 z))
    (hreq : ∀ p ∈ F.req, P.tri.Adj (l.getD p.1 z) (l.getD p.2 z))
    (hpos : ∀ v, 6 < P.tri.deg v → v ∈ l)
    (hang : ∀ v, v ∉ l → P.tri.deg v < 6 → ∃ p ∈ F.host, P.tri.Adj (l.getD p.1 z) v)
    (hu : ∀ p ∈ F.host, F.units ≤ p.2) (ht : F.turn = 0 := by rfl) :
    F.In P (fun i => l.getD i z) :=
  mkIn F l z hl hnd hch hbad hreq hpos hang (fun p hp h => by
    have := hu p hp
    omega) ht
def nb (P : PlaneTriangulation V D) (g : D) (i : ℕ) : V := P.tri.head ((P.tri.vrot ^[i]) g)
lemma negsum (hP : P.ext.posExcess = 4) (N : Finset V) (hN : ∀ v ∈ N, P.tri.deg v < 6) :
    ∑ v ∈ N, (6 - P.tri.deg v) ≤ 4 := by
  have h : ∑ v ∈ P.ext.coreV.filter (fun v => 0 < -P.tri.defect v), -P.tri.defect v = 4 := by
    rw [← sum_filter_max _ (fun v => -P.tri.defect v)]
    have : P.ext.negExcess = 4 := P.ext.posExcess_eq_negExcess.symm.trans hP
    exact this
  have le : ∑ v ∈ N, -P.tri.defect v ≤ 4 := h ▸ Finset.sum_le_sum_of_subset_of_nonneg
    (fun v hv => (mem_core_neg v).mpr (hN v hv))
    (fun v hv _ => le_of_lt (Finset.mem_filter.mp hv).2)
  have e : ((∑ v ∈ N, (6 - P.tri.deg v) : ℕ) : ℤ) = ∑ v ∈ N, -P.tri.defect v := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := hN v hv
    change _ = -((P.tri.deg v : ℤ) - 6)
    omega
  omega
lemma low (S : Surf P) (hP : P.ext.posExcess = 4) {u v w : V} (hu : 6 < P.tri.deg u)
    (hv : 6 < P.tri.deg v) (a : P.tri.Adj u v) (b : P.tri.Adj u w) (c : P.tri.Adj v w) :
    P.tri.deg w ≤ 6 := by
  by_contra h
  have df : ∀ x, 6 < P.tri.deg x → 0 < (toPlaneMap P).defect x := fun x hx => by
    change 0 < (P.tri.deg x : ℤ) - 6
    omega
  exact (toPlaneMap P).positive_triangle_free S.budget (le_of_eq hP.symm) (df u hu) (df v hv)
    (df w (by omega)) a c (symm b)
lemma two_regular (S : Surf P) (hT : Counts P.tri)
    {A B C E r : V} (hA : P.tri.deg A = 7) (hB : P.tri.deg B = 7) (hC : P.tri.deg C = 7)
    (hE : P.tri.deg E = 7) (nd : [A, B, C, E].Nodup) (ab : P.tri.Adj A B) (ce : P.tri.Adj C E)
    (ac : ¬ P.tri.Adj A C) (ae : ¬ P.tri.Adj A E) (bc : ¬ P.tri.Adj B C)
    (be : ¬ P.tri.Adj B E) (hpos : ∀ v, 6 < P.tri.deg v → v ∈ [A, B, C, E])
    (cov : ∀ v, P.tri.deg v < 6 →
      P.tri.Adj A v ∨ P.tri.Adj B v ∨ P.tri.Adj C v ∨ P.tri.Adj E v)
    (hr : P.tri.deg r = 6) (ra : P.tri.Adj r A) (rb : P.tri.Adj r B) : False := by
  have rA : r ≠ A := ne_of_deg hr hA (by omega)
  have rB : r ≠ B := ne_of_deg hr hB (by omega)
  have rC : r ≠ C := ne_of_deg hr hC (by omega)
  have rE : r ≠ E := ne_of_deg hr hE (by omega)
  have nd5 : [r, A, B, C, E].Nodup := List.nodup_cons.mpr ⟨by simp [rA, rB, rC, rE], nd⟩
  have nd' := nd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd'
  obtain ⟨⟨hAB, hAC, hAE⟩, ⟨hBC, hBE⟩, hCE, -⟩ := nd'
  have one : ∀ (C E : V), P.tri.deg C = 7 → P.tri.deg E = 7 → [r, A, B, C, E].Nodup →
      P.tri.Adj C E → ¬ P.tri.Adj A C → ¬ P.tri.Adj A E → ¬ P.tri.Adj B C → ¬ P.tri.Adj B E →
      (∀ v, 6 < P.tri.deg v → v ∈ [A, B, C, E]) → (∀ v, P.tri.deg v < 6 →
      P.tri.Adj A v ∨ P.tri.Adj B v ∨ P.tri.Adj C v ∨ P.tri.Adj E v) →
      P.tri.Adj r C → ¬ P.tri.Adj r E → False := by
    intro C E hC hE nd ce ac ae bc be hpos cov rc re
    refine good_two6.refuted S hT (mkIn' (P := P) ptwo6 [A, B, r, C, E] A
      (by simp [ptwo6, hA, hB, hC, hE, hr]) ?_ ?_ ?_ ?_ ?_ ?_ (by decide))
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd ⊢
      obtain ⟨⟨x1, x2, x3, x4⟩, ⟨y1, y2, y3⟩, ⟨z1, z2⟩, w, -⟩ := nd
      exact ⟨⟨y1, Ne.symm x1, y2, y3⟩, ⟨Ne.symm x2, z1, z2⟩, ⟨x3, x4⟩, w, not_false,
        List.nodup_nil⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨ab, symm rb, rc, ce⟩
    · simp only [ptwo6, List.forall_mem_cons, List.getD_cons_zero, List.getD_cons_succ,
        List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨ac, ae, bc, be, re⟩
    · simp only [ptwo6, List.forall_mem_cons, List.getD_cons_zero, List.getD_cons_succ,
        List.not_mem_nil, false_implies, implies_true, and_true]
      exact symm ra
    · intro v hv
      have := hpos v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      tauto
    · intro v _ hv
      simp only [ptwo6, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, List.getD_cons_zero, List.getD_cons_succ]
      rcases cov v hv with h | h | h | h <;> simp [h]
  by_cases rc : P.tri.Adj r C <;> by_cases re : P.tri.Adj r E
  · have h := binary S [r, A, B, C, E].toFinset ∅ (by
      intro x hx y hy a
      have := symm ab
      have := symm ce
      have := symm ra
      have := symm rb
      have := symm rc
      have := symm re
      have := nsymm ac
      have := nsymm ae
      have := nsymm bc
      have := nsymm be
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy | hy <;>
        subst x <;> subst y <;>
        first
          | exact (ane a rfl).elim
          | contradiction
          | (refine Or.inl ⟨r, by simp, ?_, ?_⟩ <;> assumption)
          | (refine Or.inl ⟨A, by simp, ?_, ?_⟩ <;> assumption)
          | (refine Or.inl ⟨B, by simp, ?_, ?_⟩ <;> assumption)
          | (refine Or.inl ⟨C, by simp, ?_, ?_⟩ <;> assumption)
          | (refine Or.inl ⟨E, by simp, ?_, ?_⟩ <;> assumption))
    rw [List.sum_toFinset _ nd5] at h
    simp [hr, hA, hB, hC, hE] at h
  · exact one C E hC hE nd5 ce ac ae bc be hpos cov rc re
  · have nd2 : [r, A, B, E, C].Nodup := by
      simp [rA, rB, rC, rE, hAB, hAC, hAE, hBC, hBE, Ne.symm hCE]
    refine one E C hE hC nd2 (symm ce) ae ac be bc (fun v hv => ?_) (fun v hv => ?_) re rc
    · have := hpos v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      tauto
    · rcases cov v hv with h | h | h | h <;> simp [h]
  · have h := binary S [r, A, B, C, E].toFinset {s(C, E)} (by
      intro x hx y hy a
      have := symm ab
      have := symm ra
      have := symm rb
      have := nsymm rc
      have := nsymm re
      have := nsymm ac
      have := nsymm ae
      have := nsymm bc
      have := nsymm be
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy | hy <;>
        subst x <;> subst y <;>
        first
          | exact (ane a rfl).elim
          | contradiction
          | (refine Or.inl ⟨r, by simp, ?_, ?_⟩ <;> assumption)
          | (refine Or.inl ⟨A, by simp, ?_, ?_⟩ <;> assumption)
          | (refine Or.inl ⟨B, by simp, ?_, ?_⟩ <;> assumption)
          | (refine Or.inr ?_; simp))
    rw [List.sum_toFinset _ nd5] at h
    simp [hr, hA, hB, hC, hE] at h
lemma two_case (S : Surf P) (hT : Counts P.tri)
    (hP : P.ext.posExcess = 4) {A B C E : V} (hA : P.tri.deg A = 7) (hB : P.tri.deg B = 7)
    (hC : P.tri.deg C = 7) (hE : P.tri.deg E = 7) (nd : [A, B, C, E].Nodup)
    (ab : P.tri.Adj A B) (ce : P.tri.Adj C E)
    (ac : ¬ P.tri.Adj A C) (ae : ¬ P.tri.Adj A E) (bc : ¬ P.tri.Adj B C)
    (be : ¬ P.tri.Adj B E) (hpos : ∀ v, 6 < P.tri.deg v → v ∈ [A, B, C, E]) : False := by
  have cov : ∀ v, P.tri.deg v < 6 →
      P.tri.Adj A v ∨ P.tri.Adj B v ∨ P.tri.Adj C v ∨ P.tri.Adj E v := by
    intro v hv
    by_contra hf
    simp only [not_or] at hf
    obtain ⟨vA, vB, vC, vE⟩ := hf
    have vX : v ∉ [A, B, C, E] := fun h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h | h | h <;> subst v <;> omega
    have h := isolated S [A, B, C, E].toFinset {s(A, B), s(C, E)} (by
      intro x hx y hy a
      have := nsymm ac
      have := nsymm ae
      have := nsymm bc
      have := nsymm be
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
        Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
        subst x <;> subst y <;>
        first
          | exact (ane a rfl).elim
          | contradiction
          | (refine Or.inr ?_; simp))
      (n := v) (by rwa [List.mem_toFinset]) (by
        intro x hx
        simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
          Finset.mem_singleton] at hx
        rcases hx with hx | hx | hx | hx <;> subst x <;> assumption)
    rw [List.sum_toFinset _ nd] at h
    have c : ({s(A, B), s(C, E)} : Finset (Sym2 V)).card ≤ 2 := Finset.card_le_two
    simp [hA, hB, hC, hE] at h
    omega
  have nd2 : [C, E, A, B].Nodup := (List.rotate_perm [A, B, C, E] 2).nodup_iff.mpr nd
  have r1 : ∀ r, P.tri.deg r = 6 → P.tri.Adj r A → P.tri.Adj r B → False := fun r hr x y =>
    two_regular S hT hA hB hC hE nd ab ce ac ae bc be hpos cov hr x y
  have r2 : ∀ r, P.tri.deg r = 6 → P.tri.Adj r C → P.tri.Adj r E → False := fun r hr x y =>
    two_regular S hT hC hE hA hB nd2 ce ab (nsymm ac) (nsymm bc) (nsymm ae) (nsymm be)
      (fun v hv => (List.rotate_perm [A, B, C, E] 2).mem_iff.mpr (hpos v hv))
      (fun v hv => by rcases cov v hv with h | h | h | h <;> simp [h]) hr x y
  obtain ⟨d, dt, dh⟩ := ab
  obtain ⟨e, et, eh⟩ := ce
  change P.tri.head d = B at dh
  change P.tri.head e = E at eh
  have ab : P.tri.Adj A B := ⟨d, dt, dh⟩
  have ce : P.tri.Adj C E := ⟨e, et, eh⟩
  have neg : ∀ (d : D) (x y : V), P.tri.tail d = x → P.tri.head d = y → 6 < P.tri.deg x →
      6 < P.tri.deg y → (∀ r, P.tri.deg r = 6 → P.tri.Adj r x → P.tri.Adj r y → False) →
      ∃ n n' : V, n ≠ n' ∧ P.tri.deg n < 6 ∧ P.tri.deg n' < 6 ∧ P.tri.Adj x n ∧
        P.tri.Adj y n ∧ P.tri.Adj x n' ∧ P.tri.Adj y n' := by
    intro d x y t hd px py no
    have key : ∀ w, P.tri.Adj x w → P.tri.Adj y w → P.tri.deg w < 6 := fun w a b => by
      have le := low S hP px py ⟨d, t, hd⟩ a b
      have : P.tri.deg w ≠ 6 := fun e => no w e (symm a) (symm b)
      omega
    have p := opp_adj (P := P) d
    have q := opp_rev_adj (P := P) d
    rw [t, hd] at p q
    exact ⟨_, _, (toPlaneMap P).opp_ne_opp_rev d, key _ p.1 p.2, key _ q.1 q.2, p.1, p.2,
      q.1, q.2⟩
  obtain ⟨n, n', nn, ln, ln', an, bn, an', bn'⟩ :=
    neg d A B dt dh (by omega) (by omega) r1
  obtain ⟨m, m', mm, lm, lm', cm, em, cm', em'⟩ :=
    neg e C E et eh (by omega) (by omega) r2
  have common : ∀ w, P.tri.deg w < 6 → P.tri.Adj A w → P.tri.Adj B w → P.tri.Adj C w →
      P.tri.Adj E w → False := by
    intro w lw aw bw cw ew
    have nd' := nd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd'
    obtain ⟨⟨hAB, hAC, hAE⟩, ⟨hBC, hBE⟩, hCE, -⟩ := nd'
    have path : ∀ F : PFam, ∀ k : ℕ, F.degs = [7, 7, P.tri.deg w, 7, 7] →
        F.bad = [(0, 3), (0, 4), (1, 3), (1, 4)] → F.req = [(0, 2), (2, 4)] →
        F.host = [(0, k), (4, k), (1, k), (3, k)] → (∀ p ∈ F.host, F.units ≤ p.2) →
        F.turn = 0 →
        F.In P (fun i => [A, B, w, C, E].getD i A) := by
      intro F k hd hb hr hh hu ht
      have wA : w ≠ A := ne_of_deg rfl hA (by omega)
      have wB : w ≠ B := ne_of_deg rfl hB (by omega)
      have wC : w ≠ C := ne_of_deg rfl hC (by omega)
      have wE : w ≠ E := ne_of_deg rfl hE (by omega)
      refine mkIn' F [A, B, w, C, E] A (by simp [hd, hA, hB, hC, hE]) ?_ ?_ ?_ ?_ ?_ ?_ hu ht
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨⟨hAB, Ne.symm wA, hAC, hAE⟩, ⟨Ne.symm wB, hBC, hBE⟩, ⟨wC, wE⟩, hCE, not_false,
          List.nodup_nil⟩
      · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨ab, bw, symm cw, ce⟩
      · simp only [hb, List.forall_mem_cons, List.getD_cons_zero, List.getD_cons_succ,
          List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨ac, ae, bc, be⟩
      · simp only [hr, List.forall_mem_cons, List.getD_cons_zero, List.getD_cons_succ,
          List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨aw, symm ew⟩
      · intro v hv
        have := hpos v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        tauto
      · intro v _ hv
        simp only [hh, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, List.getD_cons_zero, List.getD_cons_succ]
        rcases cov v hv with h | h | h | h <;> simp [h]
    have l4 := four_le (P := P) w
    have c : P.tri.deg w = 4 ∨ P.tri.deg w = 5 := by omega
    rcases c with c | c
    · exact good_two4.refuted S hT (path ptwo4 2 (by rw [c]; rfl) rfl rfl rfl (by decide) rfl)
    · exact good_two5.refuted S hT (path ptwo5 3 (by rw [c]; rfl) rfl rfl rfl (by decide) rfl)
  have nm : n ≠ m := fun h => common n ln an bn (h ▸ cm) (h ▸ em)
  have nm' : n ≠ m' := fun h => common n ln an bn (h ▸ cm') (h ▸ em')
  have n'm : n' ≠ m := fun h => common n' ln' an' bn' (h ▸ cm) (h ▸ em)
  have n'm' : n' ≠ m' := fun h => common n' ln' an' bn' (h ▸ cm') (h ▸ em')
  have four : ∀ v ∈ ({n, n', m, m'} : Finset V), P.tri.deg v < 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨ln, ln', lm, lm'⟩
  have sum : ∑ v ∈ ({n, n', m, m'} : Finset V), (6 - P.tri.deg v) =
      (6 - P.tri.deg n) + (6 - P.tri.deg n') + (6 - P.tri.deg m) + (6 - P.tri.deg m') := by
    rw [Finset.sum_insert (by simp [nn, nm, nm']), Finset.sum_insert (by simp [n'm, n'm']),
      Finset.sum_pair mm]
    omega
  have le := negsum hP _ four
  rw [sum] at le
  have d5 : P.tri.deg n = 5 ∧ P.tri.deg n' = 5 ∧ P.tri.deg m = 5 ∧ P.tri.deg m' = 5 := by
    omega
  have rest : ∀ v, v ∉ [A, B, n, n', C, E, m, m'] → P.tri.deg v = 6 := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    obtain ⟨vA, vB, vn, vn', vC, vE, vm, vm'⟩ := hv
    have le6 : P.tri.deg v ≤ 6 := by
      by_contra c
      have := hpos v (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h
      exacts [vA h, vB h, vC h, vE h]
    by_contra c
    have := negsum hP (insert v {n, n', m, m'}) (by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · omega
      · exact four x hx)
    rw [Finset.sum_insert (by simp [vn, vn', vm, vm']), sum] at this
    omega
  have nd8 : [A, B, n, n', C, E, m, m'].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd
    obtain ⟨⟨hAB, hAC, hAE⟩, ⟨hBC, hBE⟩, hCE, -⟩ := nd
    have out : ∀ w, P.tri.deg w < 6 → A ≠ w ∧ B ≠ w ∧ C ≠ w ∧ E ≠ w := fun w hw =>
      ⟨ne_of_deg hA rfl (by omega), ne_of_deg hB rfl (by omega), ne_of_deg hC rfl (by omega),
        ne_of_deg hE rfl (by omega)⟩
    obtain ⟨a1, b1, c1, e1⟩ := out n ln
    obtain ⟨a2, b2, c2, e2⟩ := out n' ln'
    obtain ⟨a3, b3, c3, e3⟩ := out m lm
    obtain ⟨a4, b4, c4, e4⟩ := out m' lm'
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hAB, a1, a2, hAC, hAE, a3, a4⟩, ⟨b1, b2, hBC, hBE, b3, b4⟩,
      ⟨nn, Ne.symm c1, Ne.symm e1, nm, nm'⟩, ⟨Ne.symm c2, Ne.symm e2, n'm, n'm'⟩,
      ⟨hCE, c3, c4⟩, ⟨e3, e4⟩, mm, not_false, List.nodup_nil⟩
  exact twoFlat S hT nd8 ab an bn an' bn' ce cm em cm' em' hA hB hC hE d5.1 d5.2.1 d5.2.2.1
    d5.2.2.2 rest
end LargeFour
open LargeFour
end ErdosOler.Structure
end
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
def pairOf : LDart ≃ (ℤ × ℤ) × ZMod 6 where
  toFun l := ((l.1.re, l.1.im), l.2)
  invFun l := (⟨l.1.1, l.1.2⟩, l.2)
  left_inv _ := rfl
  right_inv _ := rfl
def pairHom : Eisenstein →+ ℤ × ℤ where
  toFun u := (u.re, u.im)
  map_zero' := rfl
  map_add' _ _ := rfl
lemma pairHom_inj {u v : Eisenstein} (h : pairHom u = pairHom v) : u = v :=
  Eisenstein.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
lemma pairHom_rot (i : ZMod 6) : pairHom (Eisenstein.rot i) =
    (![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : Fin 6 → ℤ × ℤ) i := by
  change Fin 6 at i
  fin_cases i <;> rfl

open Finset in
theorem surf_of_raw {V D : Type} [DecidableEq V] [DecidableEq D] (t : D → V) (r f : Equiv.Perm D) (C : Finset V) :
 let g := fun v => {d | t d = v}.ncard
 let A := fun x y => ∃ d, t d = x ∧ t (r d) = y
 let m := fun d => t (f (f d))
 let z := fun i : ZMod 6 => (![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : Fin 6 → ℤ × ℤ) i
 (∀ d, r (r d) = d ∧ r d ≠ d ∧ f (f (f d)) = d ∧ f d ≠ d ∧ t (f d) = t (r d) ∧ t d ≠ t (r d)) ∧
 (∀ v, {d | t d = v}.Finite ∧ 4 ≤ g v ∧ (v ∉ C → g v = 6)) ∧ ∑ v ∈ C, ((g v : ℤ) - 6) = 0 ∧
 (∀ d e, t d = t e → (t (r d) = t (r e) → d = e) ∧ ∃ n : ℕ, (r ∘ f.symm)^[n] d = e) ∧
 (∀ x y w, A x y → A y w → A w x → ∃ d, t d = x ∧ (t (f d) = y ∧ m d = w ∨ t (f d) = w ∧ m d = y)) ∧
 (∀ x y, Relation.ReflTransGen A x y) ∧
 (∀ c : D → ℤ, (Function.support c).Finite → (∀ d, c (r d) = -c d) → (∀ v, ∑ᶠ d ∈ {d | t d = v}, c d = 0) →
  ∃ p : D → ℤ, (Function.support p).Finite ∧ ∀ d, p (f d) = p d ∧ p (r d) = p d + c d) ∧
 (∀ (S : Finset D) (b : D → ZMod 6), (∀ d ∈ S, r d ∉ S) → (∀ d, b (r d) = -b d) →
  (∀ d, d ∉ S → r d ∉ S → b d = 0) → (∀ v, (g v : ZMod 6) = ∑ᶠ d ∈ {d | t d = v}, b d) →
  ∃ k : D → ZMod 6, (∀ d, k (f d) = k d + 2 ∧ k (r d) = k d + 3 + b d) ∧
   ∑ d ∈ S, (z (k d) - z (k d + b d)) = 0) ∧
 (∀ (S : Finset D) (p : D → (ℤ × ℤ) × ZMod 6), (∀ d, p (f d) = ((p d).1 + z (p d).2, (p d).2 + 2)) →
  (∀ d, d ∉ S → p (r d) = ((p d).1 + z (p d).2, (p d).2 + 3)) → (∀ d ∈ S, r d ∈ S) →
  (∀ l, {d | p d = l}.Finite) ∧ ∃ F : Finset ((ℤ × ℤ) × ZMod 6), (∀ l, l ∉ F → {d | p d = l}.ncard = 1) ∧
   ∀ G, F ⊆ G → ∑ l ∈ G, {d | p d = l}.ncard + 6 = #G) ∧
 (∀ (a : V → ℝ) (F : Finset D), (∀ d ∈ F, r d ∈ F) → (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, d ∉ F → a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200 + 15 * (#F : ℝ)) →
 ∃ P : PlaneTriangulation V D, Surf P ∧ Counts P.tri ∧ P.ext.coreV = C ∧ (∀ v, P.tri.deg v = g v) ∧ ∀ u v, P.tri.Adj u v ↔ A u v := by
  intro g A m z
  rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h10, h11⟩
  let T : DartTriangulation V D :=
    { tail := t, rev := r, fnext := f, rev_rev := fun d => (h1 d).1, rev_ne := fun d => (h1 d).2.1
      fnext_cube := fun d => (h1 d).2.2.1, fnext_ne := fun d => (h1 d).2.2.2.1
      tail_fnext := fun d => (h1 d).2.2.2.2.1, fiber_finite := fun v => (h2 v).1
      vrot_transitive := fun d e hd => (h4 d e hd).2
      nonempty_fiber := fun v => by
        have h0 : 0 < {d | t d = v}.ncard := lt_of_lt_of_le (by norm_num) (h2 v).2.1
        exact (Set.ncard_pos (h2 v).1).mp h0 }
  have hg : ∀ v, T.deg v = g v := fun v => (Set.ncard_eq_toFinset_card _ (h2 v).1).symm
  have hs : ∀ {M : Type} [AddCommMonoid M] (b : D → M) v, ∑ᶠ d ∈ {d | t d = v}, b d = ∑ d ∈ T.dartFiber v, b d :=
    fun b v => finsum_mem_eq_finite_toFinset_sum b (h2 v).1
  let P : PlaneTriangulation V D :=
    { tri := T
      ext :=
        { coreV := C
          regular_outside_core := fun v hv => by
            change (T.deg v : ℤ) - 6 = 0
            rw [hg, (h2 v).2.2 hv]; rfl
          sum_defect_zero := by
            refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h3
            change (T.deg v : ℤ) - 6 = _
            rw [hg] }
      simple := ⟨fun d => (h1 d).2.2.2.2.2, fun d e hd he => (h4 d e hd).1 he⟩
      min_deg_four := fun v => (hg v).symm ▸ (h2 v).2.1
      all_three_cycles_facial := fun x y w a b c => by
        obtain ⟨d, hd, ⟨p, q⟩ | ⟨p, q⟩⟩ := h5 x y w a b c
        exacts [Or.inl ⟨d, hd, p, q⟩, Or.inr ⟨d, hd, p, q⟩] }
  have hsum : ∀ a : V → ℝ, ∑ v ∈ (toPlaneMap P).coreV, a v * ((toPlaneMap P).defect v : ℝ) =
      ∑ v ∈ C, a v * ((g v : ℝ) - 6) := fun a => Finset.sum_congr rfl fun v _ => by
    change a v * (((T.deg v : ℤ) - 6 : ℤ) : ℝ) = _
    rw [hg]; push_cast; rfl
  refine ⟨P, ⟨?_, ?_, h6, ⟨fun a F hF q1 q2 q3 => ?_⟩, ⟨fun a F hF q1 q2 q3 q4 => ?_⟩⟩, ?_, rfl, hg, fun _ _ => Iff.rfl⟩
  · intro S b b1 b2 b3 b4
    obtain ⟨k, k1, k2⟩ := h8 S b b1 b2 b3 fun v => by rw [hs, ← hg]; exact b4 v
    refine ⟨k, ⟨fun d => (k1 d).1, fun d => (k1 d).2⟩, pairHom_inj ?_⟩
    rw [map_sum, map_zero, ← k2]
    refine Finset.sum_congr rfl fun d _ => ?_
    change pairHom (Eisenstein.rot _ - Eisenstein.rot _) = _
    rw [map_sub, pairHom_rot, pairHom_rot]
  · intro c c1 c2 c3
    obtain ⟨p, p1, p2⟩ := h7 c c1 c2 fun v => by rw [hs]; exact c3 v
    exact ⟨p, p1, fun d => (p2 d).1, fun d => (p2 d).2⟩
  · rw [hsum]; refine h11 a F hF q1 q2 fun d => ⟨(q3 d).trans (by norm_num), ?_⟩
    have e1 := q3 d
    have e2 : a (t (((r ∘ f.symm)^[3]) d)) - a (t (r (((r ∘ f.symm)^[3]) d))) ≤ 6 / 5 := q3 (((r ∘ f.symm)^[3]) d)
    have e3 : t (((r ∘ f.symm)^[3]) d) = t d := T.tail_vrot_iterate 3 d
    rw [e3] at e2
    change a (t d) - a (t (r d)) ≤ 6 / 5 at e1
    linarith
  · rw [hsum]; exact h11 a F hF q1 q2 fun d => ⟨q3 d, q4 d⟩
  · intro S φ hφ
    have ez : ∀ l : LDart, pairOf (stdFnext l) = ((pairOf l).1 + z (pairOf l).2, (pairOf l).2 + 2) := fun l =>
      Prod.ext ((map_add pairHom _ _).trans (congrArg (pairHom l.1 + ·) (pairHom_rot l.2))) rfl
    have er : ∀ l : LDart, pairOf (stdRev l) = ((pairOf l).1 + z (pairOf l).2, (pairOf l).2 + 3) := fun l =>
      Prod.ext ((map_add pairHom _ _).trans (congrArg (pairHom l.1 + ·) (pairHom_rot l.2))) rfl
    have fib : ∀ l, {d | φ d = l} = {d | pairOf (φ d) = pairOf l} := fun l => by
      ext d; exact pairOf.injective.eq_iff.symm
    obtain ⟨c1, F, c2, c3⟩ := h10 S (fun d => pairOf (φ d)) (fun d => by rw [← ez]; exact congrArg _ (hφ.fnext d))
      (fun d hd => by rw [← er]; exact congrArg _ (hφ.rev d hd)) hφ.symm
    refine ⟨fun l => by rw [fib]; exact c1 _, F.map pairOf.symm.toEmbedding, fun l hl => ?_, fun G hG => ?_⟩
    · rw [fib]
      exact c2 _ fun hm => hl (Finset.mem_map.mpr ⟨_, hm, pairOf.symm_apply_apply l⟩)
    · have := c3 (G.map pairOf.toEmbedding) fun l hl => Finset.mem_map.mpr
        ⟨pairOf.symm l, hG (Finset.mem_map_of_mem _ hl), pairOf.apply_symm_apply l⟩
      rw [Finset.sum_map, Finset.card_map] at this
      rw [← this]
      exact congrArg (· + 6) (Finset.sum_congr rfl fun l _ => by rw [fib]; rfl)
end ErdosOler.Structure
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
namespace LargeFour
variable {V D : Type} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
lemma posEx (X : Finset V) (h : ∀ v, 6 < P.tri.deg v ↔ v ∈ X) :
    P.ext.posExcess = ∑ v ∈ X, ((P.tri.deg v : ℤ) - 6) := by
  refine (sum_filter_max _ _).trans (Finset.sum_congr ?_ fun _ _ => rfl)
  ext v
  exact (mem_core_pos v).trans (h v)
lemma posFour {l : List V} (nd : l.Nodup) (hl : l.length = 4) (h7 : ∀ v ∈ l, P.tri.deg v = 7)
    (hpos : ∀ v, 6 < P.tri.deg v → v ∈ l) : P.ext.posExcess = 4 := by
  rw [posEx l.toFinset fun v => ⟨fun h => List.mem_toFinset.mpr (hpos v h), fun h => by
    rw [h7 v (List.mem_toFinset.mp h)]; omega⟩,
    Finset.sum_congr rfl fun v hv => by rw [h7 v (List.mem_toFinset.mp hv)], Finset.sum_const,
    List.toFinset_card_of_nodup nd, hl]
  norm_num
end LargeFour
end ErdosOler.Structure
open Finset ErdosOler.Structure ErdosOler.Structure.LargeFour in
theorem noTwo :
 ¬∃(V D:Type) (t:D→ V) (r f:Equiv.Perm D) (C:Finset V)(a b c d:V),
 let g:=fun v=> {d|t d=v}.ncard
 let A:=fun x y=> ∃d,t d=x∧t (r d)=y
 let m:=fun d=> t (f (f d))
 let z:=fun i:ZMod 6=> (![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]:Fin 6→ℤ×ℤ) i
 [a,b,c,d].Nodup∧(∀v∈[a,b,c,d],g v=7)∧(∀v,6<g v→ v∈[a,b,c,d])∧A a b∧A c d∧¬A a c∧¬A a d∧¬A b c∧¬A b d∧(∀d,r (r d)=d∧
  r d≠d∧f (f (f d))=d∧f d≠d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀v,{d|t d=v}.Finite∧4≤g v∧(v∉C→ g v=6))∧∑v∈C,
  ((g v:ℤ) - 6)=0∧(∀d e,t d=t e→(t (r d)=t (r e)→ d=e)∧∃n:ℕ,(r∘f.symm)^[n] d=e)∧(∀x y w,A x y→ A y w→ A w x→∃d,t d=x∧
  (t (f d)=y∧m d=w∨t (f d)=w∧m d=y))∧(∀x y,Relation.ReflTransGen A x y)∧(∀c:D→ℤ,(Function.support c).Finite→(∀d,
  c (r d)=-c d)→(∀v,∑ᶠd∈{d|t d=v},c d=0)→∃p:D→ℤ,(Function.support p).Finite∧∀d,p (f d)=p d∧p (r d)=p d+c d)∧
  (∀(S:Finset D) (b:D→ ZMod 6),(∀d∈S,r d∉S)→(∀d,b (r d)=-b d)→(∀d,d∉S→ r d∉S→ b d=0)→(∀v,(g v:ZMod 6)=∑ᶠd∈{d|t d=v},
  b d)→∃k:D→ ZMod 6,(∀d,k (f d)=k d+2∧k (r d)=k d+3+b d)∧∑d∈S,(z (k d) - z (k d+b d))=0)∧(∀(S:Finset D) (p:D→
  (ℤ×ℤ)×ZMod 6),(∀d,p (f d)=((p d).1+z (p d).2,(p d).2+2))→(∀d,d∉S→ p (r d)=((p d).1+z (p d).2,(p d).2+3))→(∀d∈S,
  r d∈S)→(∀l,{d|p d=l}.Finite)∧∃F:Finset ((ℤ×ℤ)×ZMod 6),(∀l,l∉F→{d|p d=l}.ncard=1)∧∀G,F⊆G→∑l∈G,{d|p d=l}.ncard+6=#G)∧
  (∀(a:V→ℝ) (F:Finset D),(∀d∈F,r d∈F)→(∀d,a (t d)+a (t (r d)) - 2*a (m d)≤2)→(∀d,d∉F→
  a (t d)+a (t (r d)) - a (m d) - a (m (r d))≤1)→(∀d,a (t d) - a (t (r d))≤12/5∧
  2*a (t d) - a (t (r d)) - a (t (r ((r∘f.symm)^[3] d)))≤12/5)→60*∑v∈C,a v*((g v:ℝ) - 6)<200+15*(#F:ℝ)) := by
  classical
  rintro ⟨V, D, t, r, f, C, a, b, c, d, nd, h7, pos, ab, cd, ac, ad, bc, bd, hs⟩
  obtain ⟨P, S, hT, -, dg, aj⟩ := ErdosOler.Structure.surf_of_raw t r f C hs
  clear hs
  have yes : ∀ {u v : V}, (∃ d, t d = u ∧ t (r d) = v) → P.tri.Adj u v := fun h => (aj _ _).mpr h
  have no : ∀ {u v : V}, (¬ ∃ d, t d = u ∧ t (r d) = v) → ¬ P.tri.Adj u v := fun h h' => h ((aj _ _).mp h')
  replace h7 : ∀ v ∈ [a, b, c, d], P.tri.deg v = 7 := fun v hv => (dg v).trans (h7 v hv)
  replace pos : ∀ v, 6 < P.tri.deg v → v ∈ [a, b, c, d] := fun v hv => pos v (lt_of_lt_of_eq hv (dg v))
  have hP := posFour nd rfl h7 pos
  have ha := h7 a (by simp)
  have hb := h7 b (by simp)
  have hc := h7 c (by simp)
  have hd := h7 d (by simp)
  exact two_case S hT hP ha hb hc hd nd (yes ab) (yes cd) (no ac) (no ad) (no bc) (no bd) pos

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H4 := noTwo
