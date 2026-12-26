import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib
/-!
# Three points of degree 7 on an abstract surface: only the central triangle

From drdedge's Claude Code-assisted formalization based on Wang, Yue and
Zeng, arXiv:2612.21789v1 (withdrawn). The underlying plane geometry comes
from open-math-agents PR #269695. Extraction and transfer by Codex (gpt-6);
split into smaller steps by Claude Code (claude-opus-5-6).
-/
/- Extracted from drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
Adapted by Codex (gpt-6) for the adjacent 7–7–4 case, and from there by Claude Code
(claude-opus-5-6) for the whole 7–7–4 case and then for one point each of degree 9, 5 and 4. -/
/-!
# Erdős–Oler, one circle fewer: one point each of degree 9, 5 and 4

This corresponds to Sections 2.3, 3 to 6 and 9 of
G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1 (14 December 2026);
the arguments of Sections 5 and 6 are replaced by
combinatorial ones.
Version 2 withdraws the paper; its authors write that they found a Japanese computer-assisted proof posted on GitHub on
December 1, 2026, and are therefore withdrawing that version. No new result is claimed; this is a formalization,
prepared with AI assistance.

The basic plane geometry and the definition of a triangulation of a finite point set, with its shoelace formula, are
adapted from the merged proof of wp-erdos-oler-conjecture.R1.H1 in this repository:
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/269695
-- This file is generated from many modules; comments and unused declarations are removed.

/- The surface glued from unit triangles is flat apart from the three exceptional points. Cut it
along a tree joining them and develop it onto the lattice. Along each leg the two sides differ by
the rotation about its end, so the signed area swept by the legs is a multiple of four. The
vacancy of six darts makes the same sum -2, which is absurd.
The weighted inequality is not used. -/

section
namespace ErdosOler.M2
open OMA.S_wp_erdos_oler_conjecture
open scoped BigOperators
abbrev P2 := EuclideanSpace ℝ (Fin 2)
@[simp] lemma vec2_zero (x y : ℝ) : (!₂[x, y] : P2).ofLp 0 = x := rfl
@[simp] lemma vec2_one (x y : ℝ) : (!₂[x, y] : P2).ofLp 1 = y := rfl
@[simp] lemma p2_sub_zero (u v : P2) : (u - v) 0 = u 0 - v 0 := rfl
@[simp] lemma p2_sub_one (u v : P2) : (u - v) 1 = u 1 - v 1 := rfl
@[simp] lemma p2_add_zero (u v : P2) : (u + v) 0 = u 0 + v 0 := rfl
@[simp] lemma p2_add_one (u v : P2) : (u + v) 1 = u 1 + v 1 := rfl
end ErdosOler.M2
end
section
namespace ErdosOler.M4
structure Eisenstein where
  re : ℤ
  im : ℤ
  deriving DecidableEq, Repr
namespace Eisenstein
lemma ext {u v : Eisenstein} (hre : u.re = v.re) (him : u.im = v.im) : u = v := by
  cases u; cases v; congr
def zeta : Eisenstein := ⟨0, 1⟩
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
@[simp] lemma zeta_re : zeta.re = 0 := rfl
@[simp] lemma zeta_im : zeta.im = 1 := rfl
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
@[simp] lemma rot_one : rot 1 = zeta := rfl
@[simp] lemma rot_two : rot 2 = ⟨-1, 1⟩ := rfl
@[simp] lemma rot_three : rot 3 = -1 := rfl
@[simp] lemma rot_four : rot 4 = -zeta := rfl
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
def det (u v : Eisenstein) : ℤ :=
  u.re * v.im - u.im * v.re
@[simp] lemma det_self (u : Eisenstein) : det u u = 0 := by simp [det]; ring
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
def Adj (u v : V) : Prop := ∃ d : D, T.tail d = u ∧ T.head d = v
lemma adj_symm {u v : V} (h : T.Adj u v) : T.Adj v u := by
  rcases h with ⟨d, h1, h2⟩
  exact ⟨T.rev d, h2, by simp [h1]⟩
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
def isStdTriangleDart (R : ℕ) (p : Eisenstein × ZMod 6) : Prop :=
  if p.2 = 0 then 0 ≤ p.1.re ∧ 0 ≤ p.1.im ∧ p.1.re + p.1.im < R
  else if p.2 = 1 then 1 ≤ p.1.re ∧ 0 ≤ p.1.im ∧ p.1.re + p.1.im < R
  else if p.2 = 2 then 1 ≤ p.1.re ∧ 0 ≤ p.1.im ∧ p.1.re + p.1.im ≤ R
  else if p.2 = 3 then 1 ≤ p.1.re ∧ 1 ≤ p.1.im ∧ p.1.re + p.1.im ≤ R
  else if p.2 = 4 then 0 ≤ p.1.re ∧ 1 ≤ p.1.im ∧ p.1.re + p.1.im ≤ R
  else 0 ≤ p.1.re ∧ 1 ≤ p.1.im ∧ p.1.re + p.1.im < R
instance (R : ℕ) : DecidablePred (isStdTriangleDart R) := by
  intro p; unfold isStdTriangleDart; infer_instance
def stdTriangleBoundary (R : ℕ) : Finset (Eisenstein × ZMod 6) :=
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk (i : ℤ) 0, (0 : ZMod 6))) ∪
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk ((R : ℤ) - (i : ℤ)) (i : ℤ), (2 : ZMod 6))) ∪
  ((Finset.range R).image fun i : ℕ => (Eisenstein.mk 0 ((R : ℤ) - (i : ℤ)), (4 : ZMod 6)))
end ErdosOler.M4
end
section
namespace ErdosOler.M2
open scoped BigOperators
open ErdosOler.M4
private lemma stdFnext_cube (p : Eisenstein × ZMod 6) :
    stdFnext (stdFnext (stdFnext p)) = p := stdLattice.fnext_cube p
private lemma stdRev_rev (p : Eisenstein × ZMod 6) :
    stdRev (stdRev p) = p := stdLattice.rev_rev p
def stdTriangleDarts (R : ℕ) : Finset (Eisenstein × ZMod 6) :=
  let coords := (Finset.range (R + 1)).product (Finset.range (R + 1))
  let pts := coords.image (fun ab : ℕ × ℕ => Eisenstein.mk (ab.1 : ℤ) (ab.2 : ℤ))
  (pts.product (Finset.univ : Finset (ZMod 6))).filter (fun p => isStdTriangleDart R p)
structure PhysicalDisk (V_phys D_phys : Type*)
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys] where
  patchDarts : Finset (Eisenstein × ZMod 6)
  patch_fnext : ∀ p ∈ patchDarts, stdFnext p ∈ patchDarts
  threshold : ℕ
  patch_sub_stdTriangle : ∀ R ≥ threshold, patchDarts ⊆ stdTriangleDarts R
  patch_disj_bdy : ∀ R ≥ threshold, ∀ p ∈ stdTriangleBoundary R,
    p ∉ patchDarts ∧ stdRev p ∉ patchDarts
  dart_deficit : Fintype.card D_phys + 6 = patchDarts.card
  tail : D_phys → V_phys
  fnext : Equiv.Perm D_phys
  fnext_cube : ∀ d, fnext (fnext (fnext d)) = d
  fnext_ne : ∀ d, fnext d ≠ d
  isBdy : D_phys → Prop
  [decIsBdy : DecidablePred isBdy]
  intRev : { d : D_phys // ¬ isBdy d } ≃ { d : D_phys // ¬ isBdy d }
  intRev_invol : ∀ d, intRev (intRev d) = d
  intRev_ne : ∀ d, intRev d ≠ d
  tail_fnext_int : ∀ d : { d : D_phys // ¬ isBdy d }, tail (fnext d.1) = tail (intRev d).1
  seamEquiv : { d : D_phys // isBdy d } ≃
    { p : Eisenstein × ZMod 6 // p ∈ patchDarts ∧ stdRev p ∉ patchDarts }
  vMap : V_phys → Option Eisenstein
  seam_tail : ∀ d : { d : D_phys // isBdy d }, vMap (tail d.1) = some (seamEquiv d).1.1
  seam_head : ∀ d : { d : D_phys // isBdy d },
    vMap (tail (fnext d.1)) = some (stdRev (seamEquiv d).1).1
  vMap_ext : ∀ v : V_phys, ∀ z : Eisenstein, vMap v = some z → ∃ dir : ZMod 6, (z, dir) ∉ patchDarts
  nonempty_int_fiber : ∀ v : V_phys, vMap v = none → ∃ d : D_phys, tail d = v
instance {V_phys D_phys : Type*}
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
    (P : PhysicalDisk V_phys D_phys) : DecidablePred P.isBdy := P.decIsBdy
namespace PhysicalDisk
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
abbrev ExtLatV := { z : Eisenstein // ∃ dir : ZMod 6, (z, dir) ∉ P.patchDarts }
abbrev GluedV := { v : V_phys // P.vMap v = none } ⊕ P.ExtLatV
abbrev GluedD := D_phys ⊕ { p : Eisenstein × ZMod 6 // p ∉ P.patchDarts }
def embedV (v : V_phys) : P.GluedV :=
  match h : P.vMap v with
  | none => Sum.inl ⟨v, h⟩
  | some z => Sum.inr ⟨z, P.vMap_ext v z h⟩
def gluedTail : P.GluedD → P.GluedV
  | Sum.inl d => P.embedV (P.tail d)
  | Sum.inr p => Sum.inr ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
def gluedFnext : Equiv.Perm P.GluedD where
  toFun
    | Sum.inl d => Sum.inl (P.fnext d)
    | Sum.inr p => Sum.inr ⟨stdFnext p.1, fun h => p.2 (by
        have h3 := P.patch_fnext _ (P.patch_fnext _ h)
        rwa [stdFnext_cube] at h3)⟩
  invFun
    | Sum.inl d => Sum.inl (P.fnext.symm d)
    | Sum.inr p => Sum.inr ⟨stdFnext.symm p.1, fun h => p.2 (by
        have h1 := P.patch_fnext _ h
        simpa using h1)⟩
  left_inv d := by
    cases d with
    | inl d => simp
    | inr p => apply congrArg Sum.inr; apply Subtype.ext; simp
  right_inv d := by
    cases d with
    | inl d => simp
    | inr p => apply congrArg Sum.inr; apply Subtype.ext; simp
def gluedRevFun (x : P.GluedD) : P.GluedD :=
  match x with
  | Sum.inl d =>
    if h : P.isBdy d then
      Sum.inr ⟨stdRev (P.seamEquiv ⟨d, h⟩).1, (P.seamEquiv ⟨d, h⟩).2.2⟩
    else
      Sum.inl (P.intRev ⟨d, h⟩).1
  | Sum.inr p =>
    if h : stdRev p.1 ∈ P.patchDarts then
      Sum.inl (P.seamEquiv.symm ⟨stdRev p.1, h, by simpa [stdRev_rev] using p.2⟩).1
    else
      Sum.inr ⟨stdRev p.1, h⟩
lemma gluedRevFun_invol (x : P.GluedD) : P.gluedRevFun (P.gluedRevFun x) = x := by
  cases x with
  | inl d =>
    dsimp only [gluedRevFun]
    split_ifs with h1
    · dsimp only
      have hmem : stdRev (stdRev (P.seamEquiv ⟨d, h1⟩).1) ∈ P.patchDarts := by
        simpa [stdRev_rev] using (P.seamEquiv ⟨d, h1⟩).2.1
      rw [dif_pos hmem]
      apply congrArg Sum.inl
      have hsub : (⟨stdRev (stdRev (P.seamEquiv ⟨d, h1⟩).1), hmem,
          by simpa [stdRev_rev] using (P.seamEquiv ⟨d, h1⟩).2.2⟩ :
          { p // p ∈ P.patchDarts ∧ stdRev p ∉ P.patchDarts }) = P.seamEquiv ⟨d, h1⟩ := by
        apply Subtype.ext; exact stdRev_rev _
      rw [hsub, Equiv.symm_apply_apply]
    · dsimp only
      have hnb : ¬ P.isBdy (P.intRev ⟨d, h1⟩).1 := (P.intRev ⟨d, h1⟩).2
      rw [dif_neg hnb]
      apply congrArg Sum.inl
      exact congrArg Subtype.val (P.intRev_invol ⟨d, h1⟩)
  | inr p =>
    dsimp only [gluedRevFun]
    split_ifs with h1
    · dsimp only
      set q : { p // p ∈ P.patchDarts ∧ stdRev p ∉ P.patchDarts } :=
        ⟨stdRev p.1, h1, by simpa [stdRev_rev] using p.2⟩
      have hb : P.isBdy (P.seamEquiv.symm q).1 := (P.seamEquiv.symm q).2
      rw [dif_pos hb]
      apply congrArg Sum.inr
      apply Subtype.ext
      dsimp only
      have hsub : (⟨(P.seamEquiv.symm q).1, hb⟩ : { d // P.isBdy d }) = P.seamEquiv.symm q := rfl
      rw [hsub, Equiv.apply_symm_apply]
      exact stdRev_rev p.1
    · dsimp only
      have hnot : stdRev (stdRev p.1) ∉ P.patchDarts := by
        simpa [stdRev_rev] using p.2
      rw [dif_neg hnot]
      apply congrArg Sum.inr
      apply Subtype.ext
      exact stdRev_rev p.1
def gluedRev : Equiv.Perm P.GluedD where
  toFun := P.gluedRevFun
  invFun := P.gluedRevFun
  left_inv := P.gluedRevFun_invol
  right_inv := P.gluedRevFun_invol
end PhysicalDisk
end ErdosOler.M2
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
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
def IsConnected {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ u v, Relation.ReflTransGen T.Adj u v
variable {R : ℕ} {Q : LDart → Prop}
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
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
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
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
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
structure IsDir {V D : Type*} (T : DartTriangulation V D) (β : D → ZMod 6) (k : D → ZMod 6) :
    Prop where
  fnext : ∀ d, k (T.fnext d) = k d + 2
  rev : ∀ d, k (T.rev d) = k d + 3 + β d
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Geodesic
variable {V D : Type*} (T : DartTriangulation V D)
variable {T}
def gap (k t : ZMod 6) : Eisenstein := Eisenstein.rot k - Eisenstein.rot (k + t)
namespace Course
variable [DecidableEq V] [DecidableEq D] {f : V → ℕ} {n : ℕ} {e : ℕ → D} {k : D → ZMod 6}
  {a : ℕ → ℕ}
def single (T : DartTriangulation V D) (x : D) (d : D) : ℤ :=
  (if d = x then 1 else 0) - (if d = T.rev x then 1 else 0)
end Course
end Geodesic
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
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
open scoped BigOperators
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
end Forms
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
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
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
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
open scoped BigOperators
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
end ErdosOler.Structure
end
/- From drdedge/erdos-oler-lean (Claude Code, claude-opus-5-6).
Specialization to closed connected exact triangulations by Codex (gpt-6). -/
section
namespace ErdosOler.Structure
open ErdosOler.M4
variable {V D : Type*}
lemma exists_iter (T : DartTriangulation V D) {d e : D} (h : T.tail d = T.tail e) :
    ∃ n < T.deg (T.tail d), (T.vrot ^[n]) d = e := by
  obtain ⟨n, hn⟩ := T.vrot_transitive d e h
  have h0 : 0 < T.deg (T.tail d) := T.deg_pos _
  refine ⟨n % T.deg (T.tail d), Nat.mod_lt _ h0, ?_⟩
  rw [deg_eq_minimalPeriod, Function.iterate_mod_minimalPeriod_eq]
  exact hn
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M4
section Flat
variable {V D : Type*} {T : DartTriangulation V D} {S : Finset D} {φ : D → LDart}
/-- Twice the signed area swept out from `O` by a unit dart. -/
def sweep (O : Eisenstein) (p : LDart) : ℤ := Eisenstein.det (p.1 - O) (Eisenstein.rot p.2)
lemma sweep_rev (O : Eisenstein) (p : LDart) : sweep O (stdRev p) = -sweep O p := by
  obtain ⟨z, k⟩ := p
  change Eisenstein.det (z + Eisenstein.rot k - O) (Eisenstein.rot (k + 3)) =
    -Eisenstein.det (z - O) (Eisenstein.rot k)
  rw [Eisenstein.rot_add_three]
  simp only [Eisenstein.det, Eisenstein.add_re, Eisenstein.add_im, Eisenstein.sub_re,
    Eisenstein.sub_im, Eisenstein.neg_re, Eisenstein.neg_im]
  ring
lemma sweep_face (O : Eisenstein) (p : LDart) :
    sweep O p + sweep O (stdFnext p) + sweep O (stdFnext (stdFnext p)) = 1 := by
  obtain ⟨z, k⟩ := p
  change Eisenstein.det (z - O) (Eisenstein.rot k) +
    Eisenstein.det (z + Eisenstein.rot k - O) (Eisenstein.rot (k + 2)) +
    Eisenstein.det (z + Eisenstein.rot k + Eisenstein.rot (k + 2) - O)
      (Eisenstein.rot (k + 2 + 2)) = 1
  have h1 : Eisenstein.rot (k + 2 + 2) = -Eisenstein.rot k - Eisenstein.rot (k + 2) := by
    revert k; decide
  have h2 : Eisenstein.det (Eisenstein.rot k) (Eisenstein.rot (k + 2)) = 1 := by
    revert k; decide
  rw [h1]
  simp only [Eisenstein.det, Eisenstein.add_re, Eisenstein.add_im, Eisenstein.sub_re,
    Eisenstein.sub_im, Eisenstein.neg_re, Eisenstein.neg_im] at h2 ⊢
  linear_combination h2
lemma stdRev_rev (p : LDart) : stdRev (stdRev p) = p := stdLattice.rev_rev p
lemma ncard_perm (φ : D → LDart) (σ : Equiv.Perm D) (l l' : LDart)
    (h : ∀ d, φ (σ d) = l' ↔ φ d = l) : {d | φ d = l'}.ncard = {d | φ d = l}.ncard := by
  rw [← Set.ncard_image_of_injective {d | φ d = l} σ.injective]
  congr 1
  ext d
  constructor
  · intro hd
    exact ⟨σ.symm d, (h _).mp (by rw [σ.apply_symm_apply]; exact hd), σ.apply_symm_apply d⟩
  · rintro ⟨e, he, rfl⟩
    exact (h e).mpr he
/-- The vacancy of six darts, read off along the slit. -/
theorem sum_sweep [DecidableEq D] (h : Dev T S φ) (hC : Counts T) (O : Eisenstein) :
    ∑ d ∈ S, sweep O (φ d) = -2 := by
  classical
  obtain ⟨hfin, F, h1, h2⟩ := hC S φ h
  let m : LDart → ℤ := fun l => ({d | φ d = l}.ncard : ℤ) - 1
  let s : LDart → ℤ := fun l => ((S.filter fun d => φ d = l).card : ℤ)
  have hm : ∀ l, l ∉ F → m l = 0 := fun l hl => by
    change (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 = 0
    rw [h1 l hl]; rfl
  have hs : ∀ l, l ∉ S.image φ → s l = 0 := fun l hl => by
    change ((S.filter fun d => φ d = l).card : ℤ) = 0
    have : (S.filter fun d => φ d = l) = ∅ := Finset.filter_eq_empty_iff.mpr fun d hd e =>
      hl (Finset.mem_image.mpr ⟨d, hd, e⟩)
    rw [this]; rfl
  have msum : ∑ l ∈ F, m l = -6 := by
    have := h2 F subset_rfl
    change ∑ l ∈ F, ((({d | φ d = l}.ncard : ℕ) : ℤ) - 1) = -6
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← this]
    push_cast; ring
  have mf : ∀ l, m (stdFnext l) = m l := fun l => by
    change (({d | φ d = stdFnext l}.ncard : ℕ) : ℤ) - 1 = (({d | φ d = l}.ncard : ℕ) : ℤ) - 1
    rw [ncard_perm φ T.fnext l (stdFnext l) fun d => by
      rw [h.fnext]; exact stdFnext.injective.eq_iff]
  have split : ∀ l, (({d | φ d = l}.ncard : ℕ) : ℤ) = ({d | d ∉ S ∧ φ d = l}.ncard : ℤ) + s l :=
    fun l => by
      have e1 : {d | φ d = l} = {d | d ∉ S ∧ φ d = l} ∪ ↑(S.filter fun d => φ d = l) := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.coe_filter]
        tauto
      have e2 : Disjoint {d | d ∉ S ∧ φ d = l} (↑(S.filter fun d => φ d = l) : Set D) := by
        rw [Set.disjoint_left]
        intro d hd hd'
        exact hd.1 (Finset.mem_filter.mp (Finset.mem_coe.mp hd')).1
      rw [e1, Set.ncard_union_eq e2 ((hfin l).subset fun d hd => hd.2) (Finset.finite_toSet _),
        Set.ncard_coe_finset]
      push_cast; rfl
  have hrS : ∀ d, T.rev d ∈ S ↔ d ∈ S := fun d =>
    ⟨fun hd => by have := h.symm _ hd; rwa [T.rev_rev] at this, h.symm d⟩
  have out : ∀ l, ({d | d ∉ S ∧ φ d = stdRev l}.ncard : ℤ) = ({d | d ∉ S ∧ φ d = l}.ncard : ℤ) :=
    fun l => by
      have e : {d | d ∉ S ∧ φ d = stdRev l} = T.rev '' {d | d ∉ S ∧ φ d = l} := by
        ext d
        constructor
        · rintro ⟨hd, e⟩
          exact ⟨T.rev d, ⟨fun h' => hd ((hrS d).mp h'), by rw [h.rev d hd, e, stdRev_rev]⟩,
            T.rev_rev d⟩
        · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
          exact ⟨fun h' => hx ((hrS x).mp h'), h.rev x hx⟩
      rw [e, Set.ncard_image_of_injective _ T.rev.injective]
  have fin1 : ∀ (g : LDart → ℤ) (G : Finset LDart), (∀ l, l ∉ G → g l = 0) →
      ∀ w : LDart → ℤ, (Function.support fun l => g l * w l).Finite := fun g G hg w =>
    G.finite_toSet.subset fun l hl => by_contra fun h' => hl (by
      change g l * w l = 0; rw [hg l h', zero_mul])
  let W := sweep O
  let A := ∑ᶠ l, m l * W l
  have a1 : ∑ᶠ l, m l * W (stdFnext l) = A := by
    refine Eq.trans ?_ (finsum_comp_equiv stdFnext (f := fun l => m l * W l))
    exact finsum_congr fun l => by rw [mf]
  have a2 : ∑ᶠ l, m l * W (stdFnext (stdFnext l)) = A := by
    refine (Eq.trans ?_ (finsum_comp_equiv stdFnext (f := fun l => m l * W (stdFnext l)))).trans a1
    exact finsum_congr fun l => by rw [mf]
  have a3 : A + A + A = -6 := by
    conv_lhs => rw [show A + A + A = A + ∑ᶠ l, m l * W (stdFnext l) +
      ∑ᶠ l, m l * W (stdFnext (stdFnext l)) by rw [a1, a2]]
    rw [← finsum_add_distrib (fin1 m F hm W) (fin1 m F hm fun l => W (stdFnext l)),
      ← finsum_add_distrib (((fin1 m F hm W).union (fin1 m F hm fun l => W (stdFnext l))).subset
        (Function.support_add _ _)) (fin1 m F hm fun l => W (stdFnext (stdFnext l))), ← msum,
      ← finsum_eq_sum_of_support_subset m fun l hl => by_contra fun h' => hl (hm l h')]
    exact finsum_congr fun l => by
      linear_combination m l * sweep_face O l
  let B := ∑ᶠ l, s l * W l
  have b1 : A - B = -(A - B) := by
    have e : A - B = ∑ᶠ l, (m l * W l - s l * W l) :=
      (finsum_sub_distrib (fin1 m F hm W) (fin1 s _ hs W)).symm
    rw [e]
    conv_lhs => rw [← finsum_comp_equiv stdRev]
    rw [← finsum_neg_distrib]
    refine finsum_congr fun l => ?_
    have e1 : m (stdRev l) - s (stdRev l) = m l - s l := by
      change (({d | φ d = stdRev l}.ncard : ℕ) : ℤ) - 1 - _ =
        (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - _
      rw [split, split, out]; ring
    have e2 : W (stdRev l) = -W l := sweep_rev O l
    rw [e2]
    linear_combination -(W l) * e1
  have b2 : B = ∑ d ∈ S, sweep O (φ d) := by
    rw [Finset.sum_comp (sweep O) φ]
    refine (finsum_eq_sum_of_support_subset _ fun l hl => ?_).trans
      (Finset.sum_congr rfl fun l _ => (nsmul_eq_mul _ _).symm)
    exact by_contra fun h' => hl (by change s l * W l = 0; rw [hs l h', zero_mul])
  rw [← b2]
  omega
/-- The development of `d` from the other side. -/
def back (T : DartTriangulation V D) (φ : D → LDart) (d : D) : LDart := stdRev (φ (T.rev d))
lemma back_vrot (h : Dev T S φ) (d : D) : back T φ (T.vrot d) = ((φ d).1, (φ d).2 + 1) := by
  have h1 := h.fnext (T.fnext.symm d)
  rw [Equiv.apply_symm_apply] at h1
  rw [← stdVrot_eq (φ d), h1]
  change stdRev (φ (T.rev (T.rev (T.fnext.symm d)))) = stdRev (stdFnext.symm (stdFnext _))
  rw [T.rev_rev, Equiv.symm_apply_apply]
lemma back_eq (h : Dev T S φ) {d : D} (hd : d ∉ S) : back T φ d = φ d := by
  rw [back, h.rev d hd, stdRev_rev]
lemma turn (h : Dev T S φ) (d : D) {a : ℕ} (ha : 0 < a)
    (hn : ∀ i, 0 < i → i < a → (T.vrot ^[i]) d ∉ S) :
    back T φ ((T.vrot ^[a]) d) = ((φ d).1, (φ d).2 + (a : ZMod 6)) := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have key : ∀ i, i ≤ b → φ ((T.vrot ^[i]) d) = ((φ d).1, (φ d).2 + (i : ZMod 6)) := fun i => by
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [← back_eq h (hn (i + 1) (by omega) (by omega)), Function.iterate_succ_apply',
        back_vrot h, ih (by omega)]
      push_cast; rw [add_assoc]
  rw [Function.iterate_succ_apply', back_vrot h, key b le_rfl]
  push_cast; rw [add_assoc]
lemma iter_inj (T : DartTriangulation V D) (d : D) {i j : ℕ} (hi : i < T.deg (T.tail d))
    (hj : j < T.deg (T.tail d)) (h : (T.vrot ^[i]) d = (T.vrot ^[j]) d) : i = j := by
  rw [deg_eq_minimalPeriod] at hi hj
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
end Flat
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M4
/-- The degree budget for test functions on the points of a surface. -/
def TBud {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ (a : V → ℝ) (F : Finset D) (U : Finset V), (∀ d ∈ F, T.rev d ∈ F) →
    (∀ v, v ∉ U → T.deg v = 6) →
    (∀ d, a (T.tail d) + a (T.head d) - 2 * a (T.tail (T.fnext (T.fnext d))) ≤ 2) →
    (∀ d, d ∉ F → a (T.tail d) + a (T.head d) - a (T.tail (T.fnext (T.fnext d))) -
      a (T.tail (T.fnext (T.fnext (T.rev d)))) ≤ 1) →
    (∀ d, a (T.tail d) - a (T.head d) ≤ 12 / 5) →
    (∀ d, 2 * a (T.tail d) - a (T.head d) - a (T.head ((T.vrot ^[3]) d)) ≤ 12 / 5) →
    60 * ∑ v ∈ U, a v * ((T.deg v : ℝ) - 6) < 200 + 15 * (F.card : ℝ)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## The boundary walk of a slit tree
A corner `(v, o, a)` stands for the angle of `a` triangles at the point `v`, measured from the dart
`o` steps after the base dart of `v`. The corners of a tree, met along its boundary, are developed
one after the other; this fixes the image of every slit dart. -/
section Tour
abbrev Cn := ℕ × ℕ × ℕ
/-- The next slit dart after an angle `a`. -/
def next (p : LDart) (a : ℕ) : LDart := stdRev (p.1, p.2 + (a : ZMod 6))
def pos (C : List Cn) : ℕ → LDart
  | 0 => (0, 0)
  | i + 1 => next (pos C i) (C.getD i (0, 0, 0)).2.2
def go : List Cn → LDart × ℤ → LDart × ℤ
  | [], x => x
  | c :: l, x => go l (next x.1 c.2.2, x.2 + sweep 0 x.1)
/-- The walk comes back to its start and sweeps out a deficit of two. -/
def shut (C : List Cn) : Bool := decide (go C ((0, 0), 0) = ((0, 0), -2))
/-- The dart after the angle of the corner `x`. -/
def fin (dg : List ℕ) (x : Cn) : ℕ × ℕ := (x.1, (x.2.1 + x.2.2) % dg.getD x.1 0)
def okb (dg : List ℕ) (E : List ((ℕ × ℕ) × ℕ × ℕ)) (C : List Cn) : Bool :=
  (0 < C.length) &&
  C.all (fun x => decide (x.1 < dg.length) && decide (x.2.1 < dg.getD x.1 0) && decide (0 < x.2.2)) &&
  (List.range C.length).all (fun i =>
    let x := fin dg (C.getD i (0, 0, 0))
    let y := C.getD ((i + 1) % C.length) (0, 0, 0)
    E.contains (x, (y.1, y.2.1)) || E.contains ((y.1, y.2.1), x)) &&
  C.all (fun x => C.all fun y => x.1 != y.1 || (List.range x.2.2).all fun j =>
    j == 0 || (x.2.1 + j) % dg.getD x.1 0 != y.2.1) &&
  C.all (fun y => C.any fun x => fin dg x == (y.1, y.2.1)) &&
  (List.range dg.length).all (fun v => C.any fun x => x.1 == v) &&
  decide ((C.map fun x => (x.1, x.2.1)).Nodup) && (dg.sum == 6 * dg.length)
variable {V D : Type*} {T : DartTriangulation V D}
def dart (T : DartTriangulation V D) (L : List D) (d₀ : D) (p : ℕ × ℕ) : D :=
  (T.vrot ^[p.2]) (L.getD p.1 d₀)
lemma vrot_mod (T : DartTriangulation V D) (d : D) (n : ℕ) :
    (T.vrot ^[n % T.deg (T.tail d)]) d = (T.vrot ^[n]) d := by
  rw [deg_eq_minimalPeriod, Function.iterate_mod_minimalPeriod_eq]
lemma Dev.isom {S : Finset D} {φ : D → LDart} (h : Dev T S φ) (c : ZMod 6) (t : Eisenstein) :
    Dev T S fun d => ErdosOler.Structure.isom c t (φ d) :=
  ⟨fun d => by rw [h.fnext, isom_fnext], fun d hd => by rw [h.rev d hd, isom_rev], h.symm⟩
/-- The development along a slit tree is the walk of its corners. -/
theorem tour [DecidableEq V] [DecidableEq D] (hC : Closes T) (hE : Exact T) (hc : IsConnected T)
    (hN : Counts T) (L : List D) (d₀ : D) (dg : List ℕ) (E : List ((ℕ × ℕ) × ℕ × ℕ)) (C : List Cn)
    (hdg : L.map (fun d => T.deg (T.tail d)) = dg) (hnd : (L.map T.tail).Nodup)
    (hreg : ∀ u, u ∉ L.map T.tail → T.deg u = 6)
    (hEd : ∀ e ∈ E, T.rev (dart T L d₀ e.1) = dart T L d₀ e.2) (ok : okb dg E C = true) :
    shut C = true ∧ ∃ (S : Finset D) (φ : D → LDart), Dev T S φ ∧
      (∀ d, d ∈ S ↔ ∃ i < C.length, dart T L d₀ ((C.getD i (0,0,0)).1, (C.getD i (0,0,0)).2.1) = d) ∧
      (∀ i < C.length, φ (dart T L d₀ ((C.getD i (0,0,0)).1, (C.getD i (0,0,0)).2.1)) = pos C i) ∧
      (∀ i < C.length, T.rev (dart T L d₀ (fin dg (C.getD i (0,0,0)))) =
        dart T L d₀ ((C.getD ((i+1) % C.length) (0,0,0)).1, (C.getD ((i+1) % C.length) (0,0,0)).2.1)) := by
  classical
  simp only [okb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
    List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨m0, o1⟩, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩ := ok
  set m := C.length with hm
  let c : ℕ → Cn := fun i => C.getD i (0,0,0)
  let e : ℕ → D := fun i => dart T L d₀ ((c i).1, (c i).2.1)
  have cm : ∀ i < m, c i ∈ C := fun i hi => by
    change C.getD i _ ∈ C
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have cx : ∀ x ∈ C, ∃ i < m, c i = x := fun x hx => by
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem hx
    exact ⟨i, hi, by change C.getD i _ = x; rw [List.getD_eq_getElem _ _ hi]; exact h⟩
  have len : dg.length = L.length := by rw [← hdg, List.length_map]
  have hdeg : ∀ v < dg.length, T.deg (T.tail (L.getD v d₀)) = dg.getD v 0 := fun v hv => by
    have hv' : v < L.length := len ▸ hv
    subst hdg
    rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hv, List.getElem_map]
  have tinj : ∀ v < dg.length, ∀ w < dg.length, T.tail (L.getD v d₀) = T.tail (L.getD w d₀) → v = w := by
    intro v hv w hw h
    have hv' : v < L.length := len ▸ hv
    have hw' : w < L.length := len ▸ hw
    rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hw'] at h
    refine (List.Nodup.getElem_inj_iff hnd (i := v) (hi := by simpa using hv') (j := w)
      (hj := by simpa using hw')).mp ?_
    rw [List.getElem_map, List.getElem_map]; exact h
  have dt : ∀ v o, T.tail (dart T L d₀ (v, o)) = T.tail (L.getD v d₀) := fun v o => T.tail_vrot_iterate _ _
  have dinj : ∀ v < dg.length, ∀ o < dg.getD v 0, ∀ w < dg.length, ∀ o' < dg.getD w 0,
      dart T L d₀ (v, o) = dart T L d₀ (w, o') → v = w ∧ o = o' := by
    intro v hv o ho w hw o' ho' h
    have hvw := tinj v hv w hw (by rw [← dt v o, h, dt])
    subst hvw
    exact ⟨rfl, iter_inj T _ (by rw [hdeg v hv]; exact ho) (by rw [hdeg v hv]; exact ho') h⟩
  have mem : ∀ v < dg.length, T.tail (L.getD v d₀) ∈ L.map T.tail := fun v hv => by
    have hv' : v < L.length := len ▸ hv
    rw [List.getD_eq_getElem _ _ hv']; exact List.mem_map_of_mem (List.getElem_mem hv')
  have rotd : ∀ v < dg.length, ∀ o j, dart T L d₀ (v, (o + j) % dg.getD v 0) =
      (T.vrot ^[j]) (dart T L d₀ (v, o)) := fun v hv o j => by
    change (T.vrot ^[(o + j) % _]) (L.getD v d₀) = (T.vrot ^[j]) ((T.vrot ^[o]) (L.getD v d₀))
    rw [← hdeg v hv, vrot_mod, add_comm, Function.iterate_add_apply]
  -- the dart after a corner
  have ef : ∀ i < m, dart T L d₀ (fin dg (c i)) = (T.vrot ^[(c i).2.2]) (e i) := fun i hi =>
    rotd _ (o1 _ (cm i hi)).1.1 _ _
  have nm : ∀ i, (i + 1) % m < m := fun i => Nat.mod_lt _ m0
  have hrev : ∀ i < m, T.rev (dart T L d₀ (fin dg (c i))) = e ((i + 1) % m) := fun i hi => by
    rcases o2 i hi with h | h
    · exact hEd _ h
    · have := hEd _ h
      change T.rev (e ((i + 1) % m)) = _ at this
      rw [← this, T.rev_rev]
  let S : Finset D := (Finset.range m).image e
  have memS : ∀ d, d ∈ S ↔ ∃ i < m, e i = d := fun d => by simp [S]
  have hfin : ∀ i < m, ∃ k < m, dart T L d₀ (fin dg (c k)) = e i := fun i hi => by
    obtain ⟨x, hx, h⟩ := o4 _ (cm i hi)
    obtain ⟨k, hk, rfl⟩ := cx x hx
    exact ⟨k, hk, by rw [h]⟩
  have hS : ∀ d ∈ S, T.rev d ∈ S := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := (memS d).mp hd
    obtain ⟨k, hk, h⟩ := hfin i hi
    rw [← h, hrev k hk]
    exact (memS _).mpr ⟨_, nm k, rfl⟩
  have fS : ∀ i < m, dart T L d₀ (fin dg (c i)) ∈ S := fun i hi => by
    have := hS _ ((memS _).mpr ⟨_, nm i, rfl⟩ : e ((i + 1) % m) ∈ S)
    rwa [← hrev i hi, T.rev_rev] at this
  have et : ∀ i, T.tail (e i) = T.tail (L.getD (c i).1 d₀) := fun i => dt _ _
  have reach : ∀ i < m, Relation.ReflTransGen (SStep T S) (T.tail (e 0)) (T.tail (e i)) := fun i => by
    induction i with
    | zero => intro _; exact .refl
    | succ i ih =>
      intro hi
      refine (ih (by omega)).tail ⟨_, fS i (by omega), ?_, ?_⟩
      · rw [ef i (by omega), T.tail_vrot_iterate]
      · have := hrev i (by omega)
        rw [Nat.mod_eq_of_lt hi] at this
        rw [← this]; rfl
  obtain ⟨φ₀, h0⟩ := exists_dev hC hE hc hS (u := T.tail (e 0)) (U := (L.map T.tail).toFinset)
    (fun v hv => by
      rw [List.mem_toFinset] at hv
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      obtain ⟨x, hx, h⟩ := o5 j (len ▸ hj)
      obtain ⟨i, hi, rfl⟩ := cx x hx
      have := reach i hi
      rwa [et i, h, List.getD_eq_getElem _ _ hj] at this)
    (fun d hd => by
      obtain ⟨i, hi, rfl⟩ := (memS d).mp hd
      rw [List.mem_toFinset, et]; exact mem _ (o1 _ (cm i hi)).1.1)
    (fun v hv => hreg v fun h => hv (List.mem_toFinset.mpr h))
    (by
      rw [List.sum_toFinset _ hnd, List.map_map]
      have e1 : (L.map ((fun v => (T.deg v : ℤ) - 6) ∘ T.tail)) = dg.map fun x : ℕ => (x : ℤ) - 6 := by
        rw [← hdg, List.map_map]; rfl
      rw [e1]
      have : ∀ l : List ℕ, (l.map fun x : ℕ => (x : ℤ) - 6).sum = (l.sum : ℤ) - 6 * l.length := fun l => by
        induction l with
        | nil => simp
        | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]; push_cast; ring
      rw [this, o7]; push_cast; ring)
  let a := -(φ₀ (e 0)).2
  let φ : D → LDart := fun d => isom a (-(Eisenstein.rot a * (φ₀ (e 0)).1)) (φ₀ d)
  have h : Dev T S φ := h0.isom _ _
  have start : φ (e 0) = (0, 0) := Prod.ext (add_neg_cancel _) (add_neg_cancel _)
  have clean : ∀ i < m, ∀ j, 0 < j → j < (c i).2.2 → (T.vrot ^[j]) (e i) ∉ S := by
    intro i hi j j0 hj hmem
    obtain ⟨k, hk, hk'⟩ := (memS _).mp hmem
    have a1 := o1 _ (cm i hi)
    have a2 := o1 _ (cm k hk)
    have e1 : (T.vrot ^[j]) (e i) = dart T L d₀ ((c i).1, ((c i).2.1 + j) % dg.getD (c i).1 0) := (rotd _ a1.1.1 _ _).symm
    rw [e1] at hk'
    have := dinj _ a2.1.1 _ a2.1.2 _ a1.1.1 _ (Nat.mod_lt _ (by omega)) hk'
    rcases o3 _ (cm i hi) _ (cm k hk) with h | h
    · exact h this.1.symm
    · rcases h j hj with h | h
      · omega
      · exact h this.2.symm
  have step : ∀ i < m, φ (e ((i + 1) % m)) = next (φ (e i)) (c i).2.2 := fun i hi => by
    have h1 := turn h (e i) (o1 _ (cm i hi)).2 (clean i hi)
    rw [← ef i hi] at h1
    rw [← hrev i hi]
    have h2 : φ (T.rev (dart T L d₀ (fin dg (c i)))) = stdRev (back T φ (dart T L d₀ (fin dg (c i)))) := by
      rw [back, stdRev_rev]
    rw [h2, h1]; rfl
  have hp : ∀ i < m, φ (e i) = pos C i := fun i => by
    induction i with
    | zero => intro _; exact start
    | succ i ih =>
      intro hi
      have := step i (by omega)
      rw [Nat.mod_eq_of_lt hi, ih (by omega)] at this
      exact this
  have einj : Set.InjOn e (Finset.range m : Set ℕ) := by
    intro i hi j hj hij
    have hi : i < m := by simpa using hi
    have hj : j < m := by simpa using hj
    have a1 := o1 _ (cm i hi)
    have a2 := o1 _ (cm j hj)
    obtain ⟨h1, h2⟩ := dinj _ a1.1.1 _ a1.1.2 _ a2.1.1 _ a2.1.2 hij
    refine (List.Nodup.getElem_inj_iff o6 (i := i) (hi := by simpa using hi) (j := j)
      (hj := by simpa using hj)).mp ?_
    rw [List.getElem_map, List.getElem_map]
    have g1 : C[i] = c i := (List.getD_eq_getElem _ _ hi).symm
    have g2 : C[j] = c j := (List.getD_eq_getElem _ _ hj).symm
    rw [g1, g2, h1, h2]
  have total : ∑ i ∈ Finset.range m, sweep 0 (φ (e i)) = -2 := by
    rw [← sum_sweep h hN 0]
    exact (Finset.sum_image (f := fun d => sweep 0 (φ d)) einj).symm
  have walk : ∀ n j, j + n = m → go (C.drop j) (φ (e (j % m)), ∑ i ∈ Finset.range j, sweep 0 (φ (e i))) =
      ((0, 0), -2) := fun n => by
    induction n with
    | zero =>
      intro j hj
      obtain rfl : j = m := by omega
      rw [List.drop_of_length_le (by omega), Nat.mod_self, start, total]; rfl
    | succ n ih =>
      intro j hj
      have hj' : j < m := by omega
      rw [List.drop_eq_getElem_cons hj', Nat.mod_eq_of_lt hj']
      have g1 : C[j] = c j := (List.getD_eq_getElem _ _ hj').symm
      rw [g1]
      change go _ (next (φ (e j)) _, _ + sweep 0 (φ (e j))) = _
      rw [← step j hj', ← Finset.sum_range_succ (fun i => sweep 0 (φ (e i)))]
      exact ih (j + 1) (by omega)
  refine ⟨?_, S, φ, h, memS, hp, hrev⟩
  have := walk m 0 (by omega)
  rw [Nat.zero_mod, start, Finset.sum_range_zero, List.drop_zero] at this
  exact decide_eq_true this
end Tour
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## A development covering the lattice at most once, and the budget on it -/
section Sheet
variable {V D : Type*} {T : DartTriangulation V D} {S : Finset D} {φ : D → LDart}
/-- Two functions on the darts of the lattice with the same jumps differ by a constant; here the
number of darts over a lattice dart is found this way. -/
theorem layers [DecidableEq D] (h : Dev T S φ) (hC : Counts T) (g : LDart → ℤ) (F₁ : Finset LDart)
    (g0 : ∀ l, l ∉ F₁ → g l = 0) (g1 : ∀ l, g (stdFnext l) = g l)
    (g2 : ∀ l, g (stdRev l) - ((S.filter fun d => φ d = stdRev l).card : ℤ) =
      g l - ((S.filter fun d => φ d = l).card : ℤ)) (l : LDart) :
    ({d | φ d = l}.ncard : ℤ) = 1 + g l := by
  classical
  obtain ⟨hfin, F, h1, -⟩ := hC S φ h
  let s : LDart → ℤ := fun l => ((S.filter fun d => φ d = l).card : ℤ)
  let k : LDart → ℤ := fun l => ({d | φ d = l}.ncard : ℤ) - 1 - g l
  have k1 : ∀ l, k (stdFnext l) = k l := fun l => by
    change (({d | φ d = stdFnext l}.ncard : ℕ) : ℤ) - 1 - _ = (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - _
    rw [ncard_perm φ T.fnext l (stdFnext l) (fun d => by
      rw [h.fnext]; exact stdFnext.injective.eq_iff), g1]
  have split : ∀ l, (({d | φ d = l}.ncard : ℕ) : ℤ) = ({d | d ∉ S ∧ φ d = l}.ncard : ℤ) + s l :=
    fun l => by
      have e1 : {d | φ d = l} = {d | d ∉ S ∧ φ d = l} ∪ ↑(S.filter fun d => φ d = l) := by
        ext d
        simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.coe_filter]
        tauto
      have e2 : Disjoint {d | d ∉ S ∧ φ d = l} (↑(S.filter fun d => φ d = l) : Set D) := by
        rw [Set.disjoint_left]
        intro d hd hd'
        exact hd.1 (Finset.mem_filter.mp (Finset.mem_coe.mp hd')).1
      rw [e1, Set.ncard_union_eq e2 ((hfin l).subset fun d hd => hd.2) (Finset.finite_toSet _),
        Set.ncard_coe_finset]
      push_cast; rfl
  have hrS : ∀ d, T.rev d ∈ S ↔ d ∈ S := fun d =>
    ⟨fun hd => by have := h.symm _ hd; rwa [T.rev_rev] at this, h.symm d⟩
  have out : ∀ l, ({d | d ∉ S ∧ φ d = stdRev l}.ncard : ℤ) = ({d | d ∉ S ∧ φ d = l}.ncard : ℤ) :=
    fun l => by
      have e : {d | d ∉ S ∧ φ d = stdRev l} = T.rev '' {d | d ∉ S ∧ φ d = l} := by
        ext d
        constructor
        · rintro ⟨hd, e⟩
          exact ⟨T.rev d, ⟨fun h' => hd ((hrS d).mp h'), by rw [h.rev d hd, e, stdRev_rev]⟩,
            T.rev_rev d⟩
        · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
          exact ⟨fun h' => hx ((hrS x).mp h'), h.rev x hx⟩
      rw [e, Set.ncard_image_of_injective _ T.rev.injective]
  have k2 : ∀ l, k (stdRev l) = k l := fun l => by
    have := g2 l
    change (({d | φ d = stdRev l}.ncard : ℕ) : ℤ) - 1 - _ = (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - _
    rw [split, split, out]
    change _ + ((S.filter fun d => φ d = stdRev l).card : ℤ) - 1 - _ =
      _ + ((S.filter fun d => φ d = l).card : ℤ) - 1 - _
    linarith
  have k3 : ∀ z c, k (z, c + 1) = k (z, c) := fun z c => by
    have e : stdRev (stdFnext.symm (z, c)) = (z, c + 1) := stdVrot_eq (z, c)
    rw [← e, k2, ← k1, Equiv.apply_symm_apply]
  have k4 : ∀ z (n : ℕ) c, k (z, c + (n : ZMod 6)) = k (z, c) := fun z n c => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, k3, ih]
  have k5 : ∀ z c c', k (z, c) = k (z, c') := fun z c c' => by
    have := k4 z (c - c').val c'
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  have k6 : ∀ z, k (z + 1, 0) = k (z, 0) := fun z => by
    have : stdFnext (z, 0) = (z + 1, 2) := Prod.ext rfl (zero_add _)
    rw [← k1 (z, 0), this]; exact k5 _ _ _
  have k7 : ∀ z (n : ℕ), k (z + n, 0) = k (z, 0) := fun z n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, k6, ih]
  have kF : ∀ l, l ∉ F ∪ F₁ → k l = 0 := fun l hl => by
    rw [Finset.mem_union, not_or] at hl
    change (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - _ = 0
    rw [h1 l hl.1, g0 l hl.2]; rfl
  have re : ∀ n : ℕ, ((n : Eisenstein)).re = n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, Eisenstein.add_re, ih]; push_cast; rfl
  have k0 : k l = 0 := by
    obtain ⟨z, c⟩ := l
    rw [k5 z c 0]
    have inj : Function.Injective fun n : ℕ => ((z + n, 0) : LDart) := fun a b hab => by
      have := congrArg Eisenstein.re (Prod.mk.inj hab).1
      rw [Eisenstein.add_re, Eisenstein.add_re, re, re] at this
      omega
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset ((F ∪ F₁).preimage _ inj.injOn)
    rw [← k7 z n]
    exact kF _ fun h => hn (Finset.mem_preimage.mpr h)
  have : (({d | φ d = l}.ncard : ℕ) : ℤ) - 1 - g l = 0 := k0
  linarith
end Sheet
section Refute
variable {V D : Type*} {T : DartTriangulation V D}
def rv (N : List (LDart × LDart)) (l : LDart) : LDart := (N.lookup l).getD (stdRev l)
def vr (N : List (LDart × LDart)) (l : LDart) : LDart := rv N (stdFnext (stdFnext l))
def val (G : List (LDart × ℤ)) (l : LDart) : ℤ := (G.lookup l).getD 0
def small (l : LDart) : Bool := decide (l.1.re.natAbs ≤ 3) && decide (l.1.im.natAbs ≤ 3)
def box : List LDart := (List.range 13).flatMap fun x : ℕ => (List.range 13).flatMap fun y : ℕ =>
  (List.range 6).map fun k : ℕ => (⟨(x : ℤ) - 6, (y : ℤ) - 6⟩, (k : ZMod 6))
def idx (C : List Cn) (p : ℕ × ℕ) : ℕ := C.findIdx fun x => (x.1, x.2.1) == p
/-- The budget conditions near the slit. -/
def boxok (I : List LDart) (N : List (LDart × LDart)) (G : List (LDart × ℤ)) (B : List LDart) (q : ℤ) : Bool :=
  box.all (fun l => I.contains l || (
    let a := val G l
    let h := val G (stdFnext l)
    let o := val G (stdFnext (stdFnext l))
    decide (val G (vr N l) = a) && decide (a + h - 2 * o ≤ 2 * q) &&
    (B.contains l || decide (a + h - o - val G (stdFnext (stdFnext (rv N l))) ≤ q)) &&
    decide (5 * (a - h) ≤ 12 * q) &&
    decide (5 * (2 * a - h - val G (stdFnext (vr N (vr N (vr N l))))) ≤ 12 * q)))
/-- The test function given by `G / q`, its exceptional edges `B`, on the complement of the lattice
darts `I`; the pairs `N` say how the slit darts are glued. -/
def rest (dg : List ℕ) (C : List Cn) (I : List LDart) (N : List (LDart × LDart))
    (G : List (LDart × ℤ)) (B : List LDart) (q : ℤ) : Bool :=
  let P := (List.range C.length).map (pos C)
  decide (N = (List.range C.length).map fun i =>
    (pos C (idx C (fin dg (C.getD i (0, 0, 0)))), pos C ((i + 1) % C.length))) &&
  decide P.Nodup && I.all (fun l => I.contains (stdFnext l)) &&
  (I ++ P).all (fun l => decide (((if stdRev l ∈ I then -1 else 0 : ℤ)) - (if stdRev l ∈ P then 1 else 0) =
    (if l ∈ I then -1 else 0) - (if l ∈ P then 1 else 0))) &&
  decide (0 < q) && I.all small && P.all small && (G.map Prod.fst).all small && B.all small &&
  B.all (fun l => B.contains (rv N l)) &&
  (List.range dg.length).all (fun v => decide (idx C (v, 0) < C.length)) &&
  C.all (fun x => decide (idx C (fin dg x) < C.length)) &&
  decide ((200 + 15 * (B.length : ℤ)) * q ≤ 60 * ((List.range dg.length).map fun v =>
    val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6)).sum)
def good (dg : List ℕ) (C : List Cn) (I : List LDart) (N : List (LDart × LDart))
    (G : List (LDart × ℤ)) (B : List LDart) (q : ℤ) : Bool := rest dg C I N G B q && boxok I N G B q
lemma idx_spec {C : List Cn} {p : ℕ × ℕ} (h : idx C p < C.length) :
    ((C.getD (idx C p) (0,0,0)).1, (C.getD (idx C p) (0,0,0)).2.1) = p := by
  have := List.findIdx_getElem (w := h)
  rw [List.getD_eq_getElem _ _ h]
  exact eq_of_beq this
lemma lookup_mem {α β : Type*} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨c, d⟩ := x
    rw [List.lookup_cons] at h
    cases hc : a == c <;> rw [hc] at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [eq_of_beq hc, ← Option.some.inj h]; exact List.mem_cons_self
lemma lookup_none {α β : Type*} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α}
    (h : l.lookup a = none) : ∀ b, (a, b) ∉ l := by
  induction l with
  | nil => intro b hb; cases hb
  | cons x l ih =>
    obtain ⟨c, d⟩ := x
    rw [List.lookup_cons] at h
    cases hc : a == c <;> rw [hc] at h
    · intro b hb
      rcases List.mem_cons.mp hb with e | e
      · rw [beq_iff_eq.mpr (Prod.mk.inj e).1] at hc; cases hc
      · exact ih h b e
    · cases h
def Far (n : ℕ) (l : LDart) : Prop := n < l.1.re.natAbs ∨ n < l.1.im.natAbs
lemma rot_small : ∀ k : ZMod 6, (Eisenstein.rot k).re.natAbs ≤ 1 ∧ (Eisenstein.rot k).im.natAbs ≤ 1 := by
  decide
lemma Far.fnext {n : ℕ} {l : LDart} (h : Far (n + 1) l) : Far n (stdFnext l) := by
  have := rot_small l.2
  have e1 : (stdFnext l).1.re = l.1.re + (Eisenstein.rot l.2).re := rfl
  have e2 : (stdFnext l).1.im = l.1.im + (Eisenstein.rot l.2).im := rfl
  unfold Far at *; rw [e1, e2]; omega
lemma Far.rev {n : ℕ} {l : LDart} (h : Far (n + 1) l) : Far n (stdRev l) := by
  have := rot_small l.2
  have e1 : (stdRev l).1.re = l.1.re + (Eisenstein.rot l.2).re := rfl
  have e2 : (stdRev l).1.im = l.1.im + (Eisenstein.rot l.2).im := rfl
  unfold Far at *; rw [e1, e2]; omega
lemma Far.mono {n k : ℕ} (hk : k ≤ n) {l : LDart} (h : Far n l) : Far k l := by unfold Far at *; omega
lemma far_not_small {l : LDart} (h : Far 3 l) : small l ≠ true := fun h' => by
  simp only [small, Bool.and_eq_true, decide_eq_true_eq] at h'
  unfold Far at h; omega
lemma mem_box {l : LDart} (h : ¬ Far 6 l) : l ∈ box := by
  obtain ⟨⟨x, y⟩, k⟩ := l
  unfold Far at h
  dsimp only at h
  simp only [box, List.mem_flatMap, List.mem_range, List.mem_map]
  refine ⟨(x + 6).toNat, by omega, (y + 6).toNat, by omega, k.val, ZMod.val_lt k, ?_⟩
  refine Prod.ext (Eisenstein.ext ?_ ?_) (ZMod.natCast_zmod_val k)
  · change ((x + 6).toNat : ℤ) - 6 = x; omega
  · change ((y + 6).toNat : ℤ) - 6 = y; omega
/-- A slit tree whose development is a single sheet, with a test function breaking the budget. -/
theorem refute [DecidableEq V] [DecidableEq D] (hC : Closes T) (hE : Exact T) (hc : IsConnected T)
    (hN : Counts T) (bud : TBud T) (L : List D) (d₀ : D) (dg : List ℕ) (E : List ((ℕ × ℕ) × ℕ × ℕ))
    (C : List Cn) (hdg : L.map (fun d => T.deg (T.tail d)) = dg) (hnd : (L.map T.tail).Nodup)
    (hreg : ∀ u, u ∉ L.map T.tail → T.deg u = 6)
    (hEd : ∀ e ∈ E, T.rev (dart T L d₀ e.1) = dart T L d₀ e.2) (ok : okb dg E C = true)
    (I : List LDart) (N : List (LDart × LDart)) (G : List (LDart × ℤ)) (B : List LDart) (q : ℤ)
    (hg : good dg C I N G B q = true) : False := by
  classical
  obtain ⟨-, S, φ, h, memS, hp, hrev⟩ := tour hC hE hc hN L d₀ dg E C hdg hnd hreg hEd ok
  simp only [good, rest, boxok, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nN, nP⟩, gI⟩, gP⟩, q0⟩, sI⟩, sP⟩, sG⟩, sB⟩, rB⟩, gv⟩, gF⟩, ge⟩, gb⟩ := hg
  set m := C.length with hm
  let P := (List.range m).map (pos C)
  let e : ℕ → D := fun i => dart T L d₀ ((C.getD i (0,0,0)).1, (C.getD i (0,0,0)).2.1)
  have memP : ∀ l, l ∈ P ↔ ∃ i < m, pos C i = l := fun l => by simp [P]
  rw [List.all_eq_true] at gI gP sI sP sG sB rB gb gv gF
  have gI' : ∀ l ∈ I, stdFnext l ∈ I := fun l hl => List.contains_iff_mem.mp (gI l hl)
  -- the number of slit darts over a lattice dart
  have cS : ∀ l, ((S.filter fun d => φ d = l).card : ℤ) = if l ∈ P then 1 else 0 := fun l => by
    split_ifs with hl
    · obtain ⟨i, hi, hil⟩ := (memP l).mp hl
      have : S.filter (fun d => φ d = l) = {e i} := by
        ext d
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          obtain ⟨j, hj, rfl⟩ := (memS d).mp h1
          rw [hp j hj, ← hil] at h2
          have : j = i := by
            refine (List.Nodup.getElem_inj_iff nP (i := j) (hi := by simpa using hj) (j := i)
              (hj := by simpa using hi)).mp ?_
            simpa using h2
          rw [this]
        · rintro rfl
          exact ⟨(memS _).mpr ⟨i, hi, rfl⟩, (hp i hi).trans hil⟩
      rw [this]; rfl
    · rw [Finset.card_eq_zero.mpr]; · rfl
      refine Finset.filter_eq_empty_iff.mpr fun d hd hl' => hl ?_
      obtain ⟨j, hj, rfl⟩ := (memS d).mp hd
      exact (memP l).mpr ⟨j, hj, (hp j hj).symm.trans hl'⟩
  have cnt := layers h hN (fun l => if l ∈ I then -1 else 0) I.toFinset
    (fun l hl => if_neg fun h => hl (List.mem_toFinset.mpr h))
    (fun l => by
      have : stdFnext l ∈ I ↔ l ∈ I := ⟨fun h => by
        have := gI' _ (gI' _ h)
        rwa [show stdFnext (stdFnext (stdFnext l)) = l from stdLattice.fnext_cube l] at this, gI' l⟩
      simp only [this])
    (fun l => by
      rw [cS, cS]
      by_cases h1 : l ∈ I ++ P
      · exact of_decide_eq_true (gP l h1)
      by_cases h2 : stdRev l ∈ I ++ P
      · have := of_decide_eq_true (gP _ h2)
        rw [stdRev_rev] at this; exact this.symm
      rw [List.mem_append, not_or] at h1 h2
      rw [if_neg h1.1, if_neg h1.2, if_neg h2.1, if_neg h2.2])
  have ffin := (hN S φ h).1
  have inj : Function.Injective φ := fun d d' hd => by
    have h1 : {x | φ x = φ d'}.ncard ≤ 1 := by
      have := cnt (φ d')
      split_ifs at this <;> omega
    exact (Set.ncard_le_one (ffin _)).mp h1 d hd d' rfl
  have offI : ∀ d, φ d ∉ I := fun d hd => by
    have h1 := cnt (φ d)
    rw [if_pos hd] at h1
    have h2 : {x | φ x = φ d}.ncard = 0 := by omega
    rw [Set.ncard_eq_zero (ffin _)] at h2
    exact (h2 ▸ (rfl : φ d = φ d) : d ∈ (∅ : Set D))
  -- the gluing pairs
  have hidx : ∀ x ∈ C, idx C (fin dg x) < m := fun x hx =>
    of_decide_eq_true (gF x hx)
  have nspec : ∀ l l', (l, l') ∈ N → ∃ d ∈ S, φ d = l ∧ φ (T.rev d) = l' := fun l l' hl => by
    rw [nN] at hl
    obtain ⟨i, hi, hl⟩ := List.mem_map.mp hl
    rw [List.mem_range] at hi
    have hk := hidx (C.getD i (0,0,0)) (by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    have hk' := idx_spec hk
    refine ⟨e (idx C (fin dg (C.getD i (0,0,0)))), (memS _).mpr ⟨_, hk, rfl⟩, ?_, ?_⟩
    · rw [hp _ hk]; exact congrArg Prod.fst hl
    · change φ (T.rev (dart T L d₀ _)) = _
      rw [hk', hrev i hi, hp _ (Nat.mod_lt _ (by omega))]; exact congrArg Prod.snd hl
  have ncov : ∀ d ∈ S, ∃ l', (φ d, l') ∈ N := fun d hd => by
    have h1 := h.symm d hd
    obtain ⟨j, hj, hj'⟩ := (memS _).mp h1
    have hi : (j + m - 1) % m < m := Nat.mod_lt _ (by omega)
    have hij : ((j + m - 1) % m + 1) % m = j := by
      rw [Nat.mod_add_mod, show j + m - 1 + 1 = j + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    have h2 := hrev _ hi
    rw [hij, hj'] at h2
    have h3 := T.rev.injective h2
    have hk := hidx (C.getD ((j + m - 1) % m) (0,0,0)) (by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
    have h4 := hp _ hk
    rw [idx_spec hk, h3] at h4
    refine ⟨pos C j, ?_⟩
    rw [nN, h4]
    refine List.mem_map.mpr ⟨_, List.mem_range.mpr hi, ?_⟩
    rw [hij]
  have hr : ∀ d, φ (T.rev d) = rv N (φ d) := fun d => by
    unfold rv
    rcases hl : N.lookup (φ d) with _ | l'
    · by_cases hd : d ∈ S
      · obtain ⟨l', h1⟩ := ncov d hd
        exact (lookup_none hl l' h1).elim
      · exact h.rev d hd
    · obtain ⟨d', -, h1, h2⟩ := nspec _ _ (lookup_mem hl)
      rw [← inj h1]; exact h2
  have hv : ∀ d, φ (T.vrot d) = vr N (φ d) := fun d => by
    unfold vr
    rw [← h.fnext, ← h.fnext, ← hr, ← T.fnext_symm_eq]; rfl
  -- away from the slit nothing happens
  have Nsmall : ∀ l, Far 3 l → N.lookup l = none := fun l hl => by
    rcases h1 : N.lookup l with _ | l'
    · rfl
    · obtain ⟨d, hd, h2, -⟩ := nspec _ _ (lookup_mem h1)
      obtain ⟨j, hj, rfl⟩ := (memS d).mp hd
      exact (far_not_small hl (sP l ((memP l).mpr ⟨j, hj, (hp j hj).symm.trans h2⟩))).elim
  have rfar : ∀ l, Far 3 l → rv N l = stdRev l := fun l hl => by unfold rv; rw [Nsmall l hl]; rfl
  have gfar : ∀ l, Far 3 l → val G l = 0 := fun l hl => by
    unfold val
    rcases h1 : G.lookup l with _ | b
    · rfl
    · exact (far_not_small hl (sG l (List.mem_map_of_mem (lookup_mem h1)))).elim
  have vfar : ∀ l, Far 6 l → vr N l = (l.1, l.2 + 1) := fun l hl => by
    unfold vr
    rw [rfar _ (Far.mono (by omega) ((hl.fnext (n := 5)).fnext (n := 4)))]
    rw [← stdVrot_eq l]
    exact congrArg stdRev (stdLattice.fnext_symm_eq l).symm
  have vfar' : ∀ l, Far 6 l → Far 6 (vr N l) := fun l hl => by rw [vfar l hl]; exact hl
  let g : D → ℤ := fun d => val G (φ d)
  have chk : ∀ d, g (T.vrot d) = g d ∧ g d + g (T.fnext d) - 2 * g (T.fnext (T.fnext d)) ≤ 2 * q ∧
      (φ d ∉ B → g d + g (T.fnext d) - g (T.fnext (T.fnext d)) - g (T.fnext (T.fnext (T.rev d))) ≤ q) ∧
      5 * (g d - g (T.fnext d)) ≤ 12 * q ∧
      5 * (2 * g d - g (T.fnext d) - g (T.fnext ((T.vrot ^[3]) d))) ≤ 12 * q := fun d => by
    have e3 : φ ((T.vrot ^[3]) d) = vr N (vr N (vr N (φ d))) := by
      change φ (T.vrot (T.vrot (T.vrot d))) = _
      rw [hv, hv, hv]
    simp only [g, h.fnext, hv, hr, e3]
    by_cases hf : Far 6 (φ d)
    · have f1 := hf.fnext (n := 5)
      have f2 := f1.fnext (n := 4)
      have f3 : Far 3 (stdFnext (stdFnext (rv N (φ d)))) := by
        rw [rfar _ (hf.mono (by omega))]; exact ((hf.rev (n := 5)).fnext (n := 4)).fnext (n := 3)
      have f4 := (vfar' _ (vfar' _ (vfar' _ hf))).fnext (n := 5)
      rw [gfar _ (hf.mono (by omega)), gfar _ (f1.mono (by omega)), gfar _ (f2.mono (by omega)), gfar _ f3,
        gfar _ (f4.mono (by omega)), gfar _ ((vfar' _ hf).mono (by omega))]
      refine ⟨rfl, ?_, fun _ => ?_, ?_, ?_⟩ <;> omega
    · have := gb _ (mem_box hf)
      rw [Bool.or_eq_true, List.contains_iff_mem] at this
      rcases this with h1 | h1
      · exact (offI d h1).elim
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h1
      obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h1
      exact ⟨a1, a2, fun hB => a3.resolve_left hB, a4, a5⟩
  have qr : (0 : ℝ) < q := by exact_mod_cast q0
  let a : V → ℝ := fun v => (g (T.nonempty_fiber v).choose : ℝ) / q
  have ga : ∀ d d', T.tail d = T.tail d' → g d = g d' := fun d d' hd => by
    obtain ⟨n, hn⟩ := T.vrot_transitive d d' hd
    have hn : (T.vrot ^[n]) d = d' := hn
    have : ∀ n : ℕ, g ((T.vrot ^[n]) d) = g d := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', (chk _).1, ih]
    rw [← hn, this]
  have at_ : ∀ d, a (T.tail d) = (g d : ℝ) / q := fun d => by
    change (g _ : ℝ) / q = _
    rw [ga _ d (T.nonempty_fiber (T.tail d)).choose_spec]
  have ah : ∀ d, a (T.head d) = (g (T.fnext d) : ℝ) / q := fun d => by
    rw [← T.tail_fnext_eq_head, at_]
  let F : Finset D := B.toFinset.preimage φ inj.injOn
  have memF : ∀ d, d ∈ F ↔ φ d ∈ B := fun d => by rw [Finset.mem_preimage, List.mem_toFinset]
  have key := bud a F (L.map T.tail).toFinset
    (fun d hd => by
      rw [memF] at hd ⊢
      rw [hr]; exact List.contains_iff_mem.mp (rB _ hd))
    (fun v hv => hreg v fun h => hv (List.mem_toFinset.mpr h))
    (fun d => by
      have : ((g d + g (T.fnext d) - 2 * g (T.fnext (T.fnext d)) : ℤ) : ℝ) ≤ (2 * q : ℤ) := by
        exact_mod_cast (chk d).2.1
      push_cast at this
      rw [at_, ah, at_, mul_div_assoc', ← add_div, ← sub_div, div_le_iff₀ qr]; exact this)
    (fun d hd => by
      have : ((g d + g (T.fnext d) - g (T.fnext (T.fnext d)) - g (T.fnext (T.fnext (T.rev d))) : ℤ) : ℝ)
          ≤ (q : ℤ) := by exact_mod_cast (chk d).2.2.1 fun h => hd ((memF d).mpr h)
      push_cast at this
      rw [at_, ah, at_, at_, ← add_div, ← sub_div, ← sub_div, div_le_iff₀ qr]; linarith)
    (fun d => by
      have : ((5 * (g d - g (T.fnext d)) : ℤ) : ℝ) ≤ (12 * q : ℤ) := by exact_mod_cast (chk d).2.2.2.1
      push_cast at this
      rw [at_, ah, ← sub_div, div_le_iff₀ qr]; linarith)
    (fun d => by
      have : ((5 * (2 * g d - g (T.fnext d) - g (T.fnext ((T.vrot ^[3]) d))) : ℤ) : ℝ) ≤ (12 * q : ℤ) := by
        exact_mod_cast (chk d).2.2.2.2
      push_cast at this
      rw [at_, ah, ah, mul_div_assoc', ← sub_div, ← sub_div, div_le_iff₀ qr]; linarith)
  have cF : F.card ≤ B.length :=
    (Finset.card_le_card_of_injOn φ (fun d hd => List.mem_toFinset.mpr ((memF d).mp hd)) inj.injOn).trans
      (List.toFinset_card_le B)
  have hsum : ∑ v ∈ (L.map T.tail).toFinset, a v * ((T.deg v : ℝ) - 6) =
      ((((List.range dg.length).map fun v => val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6)).sum : ℤ) : ℝ)
        / q := by
    have eL : L = (List.range L.length).map fun v => L.getD v d₀ := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h1]
    have len : dg.length = L.length := by rw [← hdg, List.length_map]
    rw [List.sum_toFinset _ hnd, List.map_map, len]
    conv_lhs => rw [eL, List.map_map]
    have at' : ∀ v ∈ List.range L.length, ((fun v => a v * ((T.deg v : ℝ) - 6)) ∘ T.tail) (L.getD v d₀) =
        ((val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6) : ℤ) : ℝ) / q := fun v hv => by
      have hv' := List.mem_range.mp hv
      have hk : idx C (v, 0) < m := of_decide_eq_true (gv v (by rw [len]; exact hv))
      have h4 := hp _ hk
      rw [idx_spec hk] at h4
      have h5 : T.deg (T.tail (L.getD v d₀)) = dg.getD v 0 := by
        rw [← hdg, List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ (by simpa using hv'),
          List.getElem_map]
      change a (T.tail (L.getD v d₀)) * ((T.deg (T.tail (L.getD v d₀)) : ℝ) - 6) = _
      rw [at_, h5]
      change (val G (φ (L.getD v d₀)) : ℝ) / q * _ = _
      rw [show φ (L.getD v d₀) = _ from h4]
      push_cast; ring
    refine (congrArg List.sum (List.map_congr_left (g := fun v =>
      ((val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6) : ℤ) : ℝ) / q) at')).trans ?_
    clear at'
    generalize List.range L.length = l
    induction l with
    | nil => simp
    | cons x l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]; push_cast; ring
  rw [hsum] at key
  have ge' : (((200 + 15 * (B.length : ℤ)) * q : ℤ) : ℝ) ≤ ((60 * ((List.range dg.length).map fun v =>
    val G (pos C (idx C (v, 0))) * ((dg.getD v 0 : ℤ) - 6)).sum : ℤ) : ℝ) := by exact_mod_cast ge
  push_cast at ge'
  have cF' : (F.card : ℝ) ≤ B.length := by exact_mod_cast cF
  rw [mul_div_assoc', div_lt_iff₀ qr] at key
  push_cast at key
  nlinarith
end Refute
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Codes
/-! Lattice darts written as single numbers, so that the tables are looked up quickly. -/
def iota (c : ℕ) : LDart := (⟨((c / 1000 : ℕ) : ℤ) - 16, ((c / 10 % 100 : ℕ) : ℤ) - 16⟩, ((c % 10 : ℕ) : ZMod 6))
def f1 (c : ℕ) : ℕ := match c % 10 with
  | 0 => c + 1002 | 1 => c + 12 | 2 => c - 988 | 3 => c - 998 | 4 => c - 14 | _ => c + 986
def r1 (c : ℕ) : ℕ := match c % 10 with
  | 0 => c + 1003 | 1 => c + 13 | 2 => c - 987 | 3 => c - 1003 | 4 => c - 13 | _ => c + 987
def In (n c : ℕ) : Prop := n ≤ c / 1000 ∧ n ≤ c / 10 % 100 ∧ c / 10 % 100 + n ≤ 99 ∧ c % 10 < 6
instance (n c : ℕ) : Decidable (In n c) := by unfold In; infer_instance
lemma In.mono {n m c : ℕ} (h : In n c) (hm : m ≤ n) : In m c := by unfold In at *; omega
lemma iota_mk (x y : ℤ) (k c : ℕ) (hx : ((c / 1000 : ℕ) : ℤ) = x + 16) (hy : ((c / 10 % 100 : ℕ) : ℤ) = y + 16)
    (hk : c % 10 = k) : iota c = (⟨x, y⟩, (k : ZMod 6)) := by
  unfold iota; rw [hx, hy, hk]
  exact Prod.ext (Eisenstein.ext (add_sub_cancel_right _ _) (add_sub_cancel_right _ _)) rfl
lemma f1_in {n c : ℕ} (h : In (n + 1) c) : In n (f1 c) ∧ iota (f1 c) = stdFnext (iota c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : c = c / 1000 * 1000 + c / 10 % 100 * 10 + c % 10 := by omega
  unfold f1
  rw [show iota c = (⟨((c / 1000 : ℕ) : ℤ) - 16, ((c / 10 % 100 : ℕ) : ℤ) - 16⟩, ((c % 10 : ℕ) : ZMod 6)) from rfl]
  generalize c / 1000 = x at *
  generalize c / 10 % 100 = y at *
  generalize c % 10 = k at *
  subst hc
  interval_cases k
  · have h : In n (x * 1000 + y * 10 + 0 + 1002) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 1) (y - 16 + 0) 2 (x * 1000 + y * 10 + 0 + 1002) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 1 + 12) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 0) (y - 16 + 1) 3 (x * 1000 + y * 10 + 1 + 12) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 2 - 988) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + -1) (y - 16 + 1) 4 (x * 1000 + y * 10 + 2 - 988) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 3 - 998) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + -1) (y - 16 + 0) 5 (x * 1000 + y * 10 + 3 - 998) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 4 - 14) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 0) (y - 16 + -1) 0 (x * 1000 + y * 10 + 4 - 14) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 5 + 986) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 1) (y - 16 + -1) 1 (x * 1000 + y * 10 + 5 + 986) (by omega) (by omega) (by omega)).trans rfl⟩
lemma r1_in {n c : ℕ} (h : In (n + 1) c) : In n (r1 c) ∧ iota (r1 c) = stdRev (iota c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : c = c / 1000 * 1000 + c / 10 % 100 * 10 + c % 10 := by omega
  unfold r1
  rw [show iota c = (⟨((c / 1000 : ℕ) : ℤ) - 16, ((c / 10 % 100 : ℕ) : ℤ) - 16⟩, ((c % 10 : ℕ) : ZMod 6)) from rfl]
  generalize c / 1000 = x at *
  generalize c / 10 % 100 = y at *
  generalize c % 10 = k at *
  subst hc
  interval_cases k
  · have h : In n (x * 1000 + y * 10 + 0 + 1003) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 1) (y - 16 + 0) 3 (x * 1000 + y * 10 + 0 + 1003) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 1 + 13) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 0) (y - 16 + 1) 4 (x * 1000 + y * 10 + 1 + 13) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 2 - 987) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + -1) (y - 16 + 1) 5 (x * 1000 + y * 10 + 2 - 987) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 3 - 1003) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + -1) (y - 16 + 0) 0 (x * 1000 + y * 10 + 3 - 1003) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 4 - 13) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 0) (y - 16 + -1) 1 (x * 1000 + y * 10 + 4 - 13) (by omega) (by omega) (by omega)).trans rfl⟩
  · have h : In n (x * 1000 + y * 10 + 5 + 987) := by unfold In; omega
    exact ⟨h, (iota_mk (x - 16 + 1) (y - 16 + -1) 2 (x * 1000 + y * 10 + 5 + 987) (by omega) (by omega) (by omega)).trans rfl⟩
lemma iota_inj {c d : ℕ} (hc : In 0 c) (hd : In 0 d) (h : iota c = iota d) : c = d := by
  have h1 : ((c / 1000 : ℕ) : ℤ) - 16 = ((d / 1000 : ℕ) : ℤ) - 16 := congrArg (fun l : LDart => l.1.re) h
  have h2 : ((c / 10 % 100 : ℕ) : ℤ) - 16 = ((d / 10 % 100 : ℕ) : ℤ) - 16 := congrArg (fun l : LDart => l.1.im) h
  have h3 : ((c % 10 : ℕ) : ZMod 6).val = ((d % 10 : ℕ) : ZMod 6).val := congrArg (fun l : LDart => l.2.val) h
  unfold In at hc hd
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hc.2.2.2, Nat.mod_eq_of_lt hd.2.2.2] at h3
  omega
lemma lookup_iota {β γ : Type*} (g : β → γ) {c : ℕ} (hc : In 0 c) : ∀ l : List (ℕ × β), (∀ p ∈ l, In 0 p.1) →
    (l.map fun p => (iota p.1, g p.2)).lookup (iota c) = (l.lookup c).map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons p l ih =>
    intro hl
    have h0 := hl p List.mem_cons_self
    rw [List.map_cons, List.lookup_cons, List.lookup_cons, ih fun p hp => hl p (List.mem_cons_of_mem _ hp)]
    by_cases h : c = p.1
    · rw [h, beq_self_eq_true, beq_self_eq_true]; rfl
    · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr fun e => h (iota_inj hc h0 e)]
lemma contains_iota {l : List ℕ} (hl : ∀ p ∈ l, In 0 p) {c : ℕ} (hc : In 0 c) :
    (l.map iota).contains (iota c) = l.contains c := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨d, hd, e⟩ => iota_inj (hl d hd) hc e ▸ hd, fun h => ⟨c, h, rfl⟩⟩
def rv' (N : List (ℕ × ℕ)) (c : ℕ) : ℕ := (N.lookup c).getD (r1 c)
def vr' (N : List (ℕ × ℕ)) (c : ℕ) : ℕ := rv' N (f1 (f1 c))
def val' (G : List (ℕ × ℤ)) (c : ℕ) : ℤ := (G.lookup c).getD 0
def boxc : List ℕ := (List.range 13).flatMap fun x => (List.range 13).flatMap fun y =>
  (List.range 6).map fun k => (x + 10) * 1000 + (y + 10) * 10 + k
def boxok' (I : List ℕ) (N : List (ℕ × ℕ)) (G : List (ℕ × ℤ)) (B : List ℕ) (q : ℤ) : Bool :=
  I.all (fun c => decide (In 0 c)) && N.all (fun p => decide (In 0 p.1 ∧ In 8 p.2)) &&
  G.all (fun p => decide (In 0 p.1)) && B.all (fun c => decide (In 0 c)) &&
  boxc.all fun c => I.contains c || (
    let a := val' G c
    let h := val' G (f1 c)
    let o := val' G (f1 (f1 c))
    decide (val' G (vr' N c) = a) && decide (a + h - 2 * o ≤ 2 * q) &&
    (B.contains c || decide (a + h - o - val' G (f1 (f1 (rv' N c))) ≤ q)) &&
    decide (5 * (a - h) ≤ 12 * q) &&
    decide (5 * (2 * a - h - val' G (f1 (vr' N (vr' N (vr' N c))))) ≤ 12 * q))
lemma boxok_of {I : List ℕ} {N : List (ℕ × ℕ)} {G : List (ℕ × ℤ)} {B : List ℕ} {q : ℤ}
    (h : boxok' I N G B q = true) :
    boxok (I.map iota) (N.map fun p => (iota p.1, iota p.2)) (G.map fun p => (iota p.1, p.2)) (B.map iota) q
      = true := by
  simp only [boxok', Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hI, hN⟩, hG⟩, hB⟩, h⟩ := h
  rw [List.all_eq_true] at hI hN hG hB h
  replace hI := fun c hc => of_decide_eq_true (hI c hc)
  replace hN := fun c hc => of_decide_eq_true (hN c hc)
  replace hG := fun c hc => of_decide_eq_true (hG c hc)
  replace hB := fun c hc => of_decide_eq_true (hB c hc)
  have v : ∀ c, In 0 c → val (G.map fun p => (iota p.1, p.2)) (iota c) = val' G c := fun c hc => by
    exact (congrArg (Option.getD · 0) (lookup_iota id hc G hG)).trans (by rw [Option.map_id]; rfl)
  have r : ∀ n c, n ≤ 8 → In (n + 1) c → In n (rv' N c) ∧
      iota (rv' N c) = rv (N.map fun p => (iota p.1, iota p.2)) (iota c) := fun n c hn hc => by
    unfold rv rv'; rw [lookup_iota iota (hc.mono (Nat.zero_le _)) N fun p hp => (hN p hp).1]
    rcases h1 : N.lookup c with _ | d
    · exact r1_in hc
    · exact ⟨(hN _ (lookup_mem h1)).2.mono hn, rfl⟩
  have w : ∀ n c, n ≤ 8 → In (n + 3) c → In n (vr' N c) ∧
      iota (vr' N c) = vr (N.map fun p => (iota p.1, iota p.2)) (iota c) := fun n c hn hc => by
    have h1 := f1_in hc
    have h2 := f1_in h1.1
    have h3 := r n _ hn h2.1
    unfold vr vr'; exact ⟨h3.1, by rw [h3.2, h2.2, h1.2]⟩
  unfold boxok
  rw [List.all_eq_true]
  intro l hl
  simp only [box, List.mem_flatMap, List.mem_range, List.mem_map] at hl
  obtain ⟨x, hx, y, hy, k, hk, rfl⟩ := hl
  let c := (x + 10) * 1000 + (y + 10) * 10 + k
  have hc : In 10 c := by change In 10 ((x + 10) * 1000 + (y + 10) * 10 + k); unfold In; omega
  have ec : iota c = ((⟨(x : ℤ) - 6, (y : ℤ) - 6⟩, (k : ZMod 6)) : LDart) :=
    iota_mk _ _ k _ (by change (((_ + _ + _) / 1000 : ℕ) : ℤ) = _; omega)
      (by change (((_ + _ + _) / 10 % 100 : ℕ) : ℤ) = _; omega) (by change (_ + _ + _) % 10 = _; omega)
  rw [← ec]
  have h := h c (by
    simp only [boxc, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨x, hx, y, hy, k, hk, rfl⟩)
  have a1 := f1_in (n := 9) hc
  have a2 := f1_in (n := 8) a1.1
  have a3 := r 8 c (by norm_num) (hc.mono (by norm_num))
  have a4 := f1_in (n := 7) a3.1
  have a5 := f1_in (n := 6) a4.1
  have b1 := w 7 c (by norm_num) hc
  have b2 := w 4 _ (by norm_num) b1.1
  have b3 := w 1 _ (by norm_num) b2.1
  have b4 := f1_in (n := 0) b3.1
  have z : ∀ {n c}, In n c → In 0 c := fun h => h.mono (Nat.zero_le _)
  rw [contains_iota hI (z hc), contains_iota hB (z hc), ← a3.2, ← a4.2, ← a5.2, ← a1.2, ← a2.2, ← b1.2, ← b2.2,
    ← b3.2, ← b4.2, v _ (z hc), v _ (z a1.1), v _ (z a2.1), v _ (z a5.1), v _ (z b1.1), v _ (z b4.1)]
  exact h
def Good (dg : List ℕ) (C : List Cn) (I : List ℕ) (N : List (ℕ × ℕ)) (G : List (ℕ × ℤ)) (B : List ℕ)
    (q : ℤ) : Prop := good dg C (I.map iota) (N.map fun p => (iota p.1, iota p.2))
      (G.map fun p => (iota p.1, p.2)) (B.map iota) q = true
lemma good_of {dg C I N G B q} (h : rest dg C (I.map iota) (N.map fun p => (iota p.1, iota p.2))
      (G.map fun p => (iota p.1, p.2)) (B.map iota) q = true) (h' : boxok' I N G B q = true) :
    Good dg C I N G B q := by
  unfold Good good; rw [h, boxok_of h']; rfl
/-- Evaluate a number before it is used. -/
def force {β : Type*} (c : ℕ) (f : ℕ → β) : β := match c with
  | 0 => f 0 | n + 1 => f (n + 1)
lemma force_eq {β : Type*} (c : ℕ) (f : ℕ → β) : force c f = f c := by cases c <;> rfl
lemma nbeq (c d : ℕ) : Nat.beq c d = (c == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq]
  exact ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl c⟩
def look {β : Type*} (d : β) (c : ℕ) : List (ℕ × β) → β
  | [] => d | p :: l => bif Nat.beq c p.1 then p.2 else look d c l
lemma look_eq {β : Type*} (d : β) (c : ℕ) (l : List (ℕ × β)) : look d c l = (l.lookup c).getD d := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    unfold look
    rw [List.lookup_cons, ih, nbeq]
    cases c == p.1 <;> rfl
def memb (c : ℕ) : List ℕ → Bool
  | [] => false | p :: l => Nat.beq c p || memb c l
lemma memb_eq (c : ℕ) (l : List ℕ) : memb c l = l.contains c := by
  induction l with
  | nil => rfl
  | cons p l ih => unfold memb; rw [List.contains_cons, ih, nbeq]
def one' (I : List ℕ) (N : List (ℕ × ℕ)) (G : List (ℕ × ℤ)) (B : List ℕ) (q : ℤ) (c : ℕ) : Bool :=
  memb c I || force (f1 c) fun h' => force (f1 h') fun o' => force (look (r1 o') o' N) fun v =>
    force (look (r1 c) c N) fun t => force (f1 t) fun t => force (f1 t) fun t =>
    force (f1 v) fun w => force (f1 w) fun w => force (look (r1 w) w N) fun w =>
    force (f1 w) fun w => force (f1 w) fun w => force (look (r1 w) w N) fun w => force (f1 w) fun w =>
    let a := look 0 c G
    let h := look 0 h' G
    let o := look 0 o' G
    decide (look 0 v G = a) && decide (a + h - 2 * o ≤ 2 * q) &&
    (memb c B || decide (a + h - o - look 0 t G ≤ q)) &&
    decide (5 * (a - h) ≤ 12 * q) && decide (5 * (2 * a - h - look 0 w G) ≤ 12 * q)
def row (I : List ℕ) (N : List (ℕ × ℕ)) (G : List (ℕ × ℤ)) (B : List ℕ) (q : ℤ) (x : ℕ) : Bool :=
  (List.range 13).all fun y => (List.range 6).all fun k => force ((x + 10) * 1000 + (y + 10) * 10 + k) (one' I N G B q)
lemma good_row {dg C I N G B q} (h : rest dg C (I.map iota) (N.map fun p => (iota p.1, iota p.2))
      (G.map fun p => (iota p.1, p.2)) (B.map iota) q = true)
    (h1 : (I.all (fun c => decide (In 0 c)) && N.all (fun p => decide (In 0 p.1 ∧ In 8 p.2)) &&
      G.all (fun p => decide (In 0 p.1)) && B.all (fun c => decide (In 0 c))) = true)
    (h2 : ∀ x < 13, row I N G B q x = true) : Good dg C I N G B q := by
  refine good_of h ?_
  unfold boxok'
  rw [h1, Bool.true_and, List.all_eq_true]
  intro c hc
  simp only [boxc, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  obtain ⟨x, hx, y, hy, k, hk, rfl⟩ := hc
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp (h2 x hx) y (List.mem_range.mpr hy)) k (List.mem_range.mpr hk)
  rw [force_eq] at h3
  simp only [one', force_eq, look_eq, memb_eq] at h3
  exact h3
end Codes
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## Slit trees grown leaf by leaf -/
/-- The walk again, in integers. -/
def area (k : ℕ) (x y s : ℤ) : ℤ := match k with
  | 0 => s - y | 1 => s + x | 2 => s + (x + y) | 3 => s + y | 4 => s - x | _ => s - (x + y)
def run : List Cn → ℤ → ℤ → ℕ → ℤ → Bool
  | [], x, y, k, s => x == 0 && y == 0 && k == 0 && s == -2
  | c :: l, x, y, k, s =>
    let s' := area k x y s
    match (k + c.2.2) % 6 with
      | 0 => run l (x + 1) y 3 s'
      | 1 => run l x (y + 1) 4 s'
      | 2 => run l (x - 1) (y + 1) 5 s'
      | 3 => run l (x - 1) y 0 s'
      | 4 => run l x (y - 1) 1 s'
      | _ => run l (x + 1) (y - 1) 2 s'
def shut' (C : List Cn) : Bool := run C 0 0 0 0
lemma run_eq : ∀ (C : List Cn) (x y : ℤ) (k : ℕ) (s : ℤ), k < 6 →
    go C ((⟨x, y⟩, (k : ZMod 6)), s) = ((0, 0), -2) → run C x y k s = true := by
  intro C
  induction C with
  | nil =>
    intro x y k s hk h
    have h1 := (Prod.mk.inj h).1
    have h2 : s = -2 := (Prod.mk.inj h).2
    have h3 := congrArg Eisenstein.re (Prod.mk.inj h1).1
    have h4 := congrArg Eisenstein.im (Prod.mk.inj h1).1
    have h5 := congrArg ZMod.val (Prod.mk.inj h1).2
    have h3 : x = 0 := h3
    have h4 : y = 0 := h4
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk] at h5
    have h5 : k = 0 := h5
    subst h2 h3 h4 h5; rfl
  | cons c l ih =>
    intro x y k s hk h
    have e : ((k : ZMod 6) + (c.2.2 : ZMod 6)) = (((k + c.2.2) % 6 : ℕ) : ZMod 6) := by
      rw [ZMod.natCast_mod]; push_cast; rfl
    have hs : s + sweep 0 ((⟨x, y⟩, (k : ZMod 6)) : LDart) = area k x y s := by
      unfold area
      interval_cases k <;> simp [sweep, Eisenstein.det] <;> first | rfl | ring
    unfold run
    change go l (stdRev (⟨x, y⟩, (k : ZMod 6) + (c.2.2 : ZMod 6)), s + sweep 0 _) = _ at h
    rw [hs, e] at h
    have hm : (k + c.2.2) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    generalize (k + c.2.2) % 6 = m at h hm ⊢
    generalize area k x y s = s' at h ⊢
    interval_cases m
    · have q : stdRev (⟨x, y⟩, ((0 : ℕ) : ZMod 6)) = (⟨x + 1, y⟩, ((3 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext rfl (add_zero y)) rfl
      rw [q] at h; exact ih _ _ 3 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((1 : ℕ) : ZMod 6)) = (⟨x, y + 1⟩, ((4 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext (add_zero x) rfl) rfl
      rw [q] at h; exact ih _ _ 4 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((2 : ℕ) : ZMod 6)) = (⟨x - 1, y + 1⟩, ((5 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext rfl rfl) rfl
      rw [q] at h; exact ih _ _ 5 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((3 : ℕ) : ZMod 6)) = (⟨x - 1, y⟩, ((0 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext rfl (add_zero y)) rfl
      rw [q] at h; exact ih _ _ 0 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((4 : ℕ) : ZMod 6)) = (⟨x, y - 1⟩, ((1 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext (add_zero x) rfl) rfl
      rw [q] at h; exact ih _ _ 1 _ (by norm_num) h
    · have q : stdRev (⟨x, y⟩, ((5 : ℕ) : ZMod 6)) = (⟨x + 1, y - 1⟩, ((2 : ℕ) : ZMod 6)) :=
        Prod.ext (Eisenstein.ext rfl rfl) rfl
      rw [q] at h; exact ih _ _ 2 _ (by norm_num) h
lemma fast {C : List Cn} (h : shut C = true) : shut' C = true :=
  run_eq C 0 0 0 0 (by norm_num) (of_decide_eq_true h)
section Enum
abbrev Ed := List ((ℕ × ℕ) × ℕ × ℕ)
/-- Degrees, edges and corners of a growing tree. -/
abbrev St := List ℕ × Ed × List Cn
def cut : List Cn → ℕ → ℕ → ℕ → ℕ → List Cn
  | [], _, _, _, _ => []
  | c :: l, i, o, n, d => bif c.1 == i && Nat.blt c.2.1 o && Nat.blt o (c.2.1 + c.2.2) then
      (i, c.2.1, o - c.2.1) :: (n, 0, d) :: (i, o, c.2.1 + c.2.2 - o) :: l else c :: cut l i o n d
def step (s : St) (i o d : ℕ) : St :=
  (s.1 ++ [d], ((i, o), (s.1.length, 0)) :: s.2.1, cut s.2.2 i o s.1.length d)
def used (E : Ed) (i o : ℕ) : Bool := E.any fun e => e.1 == (i, o) || e.2 == (i, o)
variable {V D : Type*} {T : DartTriangulation V D}
structure Pt (T : DartTriangulation V D) (L : List D) (d₀ : D) (dg : List ℕ) (E : Ed) : Prop where
  deg : L.map (fun d => T.deg (T.tail d)) = dg
  nodup : (L.map T.tail).Nodup
  edge : ∀ e ∈ E, T.rev (dart T L d₀ e.1) = dart T L d₀ e.2
  lt : ∀ e ∈ E, (e.1.1 < dg.length ∧ e.1.2 < dg.getD e.1.1 0) ∧ e.2.1 < dg.length ∧ e.2.2 < dg.getD e.2.1 0
lemma tail_dart (L : List D) (d₀ : D) (p : ℕ × ℕ) : T.tail (dart T L d₀ p) = T.tail (L.getD p.1 d₀) :=
  T.tail_vrot_iterate _ _
namespace Pt
variable {L : List D} {d₀ : D} {dg : List ℕ} {E : Ed}
lemma len (t : Pt T L d₀ dg E) : dg.length = L.length := by rw [← t.deg, List.length_map]
lemma degv (t : Pt T L d₀ dg E) {v : ℕ} (hv : v < dg.length) :
    T.deg (T.tail (L.getD v d₀)) = dg.getD v 0 := by
  have hv' : v < L.length := t.len ▸ hv
  have h := t.deg
  subst h
  rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hv, List.getElem_map]
lemma mem (t : Pt T L d₀ dg E) {v : ℕ} (hv : v < dg.length) : T.tail (L.getD v d₀) ∈ L.map T.tail := by
  have hv' : v < L.length := t.len ▸ hv
  rw [List.getD_eq_getElem _ _ hv']; exact List.mem_map_of_mem (List.getElem_mem hv')
lemma ex (t : Pt T L d₀ dg E) {u : V} (hu : u ∈ L.map T.tail) : ∃ v < dg.length, T.tail (L.getD v d₀) = u := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
  exact ⟨j, t.len ▸ hj, by rw [List.getD_eq_getElem _ _ hj]⟩
lemma tinj (t : Pt T L d₀ dg E) {v w : ℕ} (hv : v < dg.length) (hw : w < dg.length)
    (h : T.tail (L.getD v d₀) = T.tail (L.getD w d₀)) : v = w := by
  have hv' : v < L.length := t.len ▸ hv
  have hw' : w < L.length := t.len ▸ hw
  rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hw'] at h
  refine (List.Nodup.getElem_inj_iff t.nodup (i := v) (hi := by simpa using hv') (j := w)
    (hj := by simpa using hw')).mp ?_
  rw [List.getElem_map, List.getElem_map]; exact h
lemma dinj (t : Pt T L d₀ dg E) {p q : ℕ × ℕ} (hp : p.1 < dg.length ∧ p.2 < dg.getD p.1 0)
    (hq : q.1 < dg.length ∧ q.2 < dg.getD q.1 0) (h : dart T L d₀ p = dart T L d₀ q) : p = q := by
  have hvw := t.tinj hp.1 hq.1 (by rw [← tail_dart L d₀ p, h, tail_dart])
  obtain ⟨v, o⟩ := p
  obtain ⟨w, o'⟩ := q
  dsimp only at hvw hp hq
  subst hvw
  exact Prod.ext rfl (iter_inj T _ (by rw [t.degv hp.1]; exact hp.2) (by rw [t.degv hp.1]; exact hq.2) h)
lemma rot (t : Pt T L d₀ dg E) {v : ℕ} (hv : v < dg.length) (o j : ℕ) :
    dart T L d₀ (v, (o + j) % dg.getD v 0) = (T.vrot ^[j]) (dart T L d₀ (v, o)) := by
  change (T.vrot ^[(o + j) % _]) (L.getD v d₀) = (T.vrot ^[j]) ((T.vrot ^[o]) (L.getD v d₀))
  rw [← t.degv hv, vrot_mod, add_comm, Function.iterate_add_apply]
lemma pos (t : Pt T L d₀ dg E) {v : ℕ} (hv : v < dg.length) : 0 < dg.getD v 0 := by
  rw [← t.degv hv]; exact T.deg_pos _
/-- Hang a new point on an old one. -/
lemma hang (t : Pt T L d₀ dg E) {i o : ℕ} (hi : i < dg.length)
    (hu : T.head (dart T L d₀ (i, o)) ∉ L.map T.tail) (ho : o < dg.getD i 0) :
    Pt T (L ++ [T.rev (dart T L d₀ (i, o))]) d₀ (dg ++ [T.deg (T.head (dart T L d₀ (i, o)))])
      (((i, o), (dg.length, 0)) :: E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.map_append, t.deg]; rfl
  · rw [List.map_append]
    refine List.Nodup.append t.nodup (List.nodup_singleton _) fun v h1 h2 => ?_
    rw [List.mem_singleton.mp h2] at h1
    exact hu h1
  · have low : ∀ p : ℕ × ℕ, p.1 < dg.length → dart T (L ++ [T.rev (dart T L d₀ (i, o))]) d₀ p = dart T L d₀ p :=
      fun p hp => by
        unfold dart
        rw [List.getD_append _ _ _ _ (t.len ▸ hp)]
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · rw [low _ hi]
      change _ = (L ++ [T.rev (dart T L d₀ (i, o))]).getD dg.length d₀
      rw [List.getD_append_right _ _ _ _ (by rw [t.len]), t.len, Nat.sub_self]; rfl
    · rw [low _ (t.lt e he).1.1, low _ (t.lt e he).2.1]; exact t.edge e he
  · have low : ∀ v, v < dg.length → (dg ++ [T.deg (T.head (dart T L d₀ (i, o)))]).getD v 0 = dg.getD v 0 :=
      fun v hv => List.getD_append _ _ _ _ hv
    intro e he
    rw [List.length_append]
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨⟨by dsimp only; omega, by rw [low _ hi]; exact ho⟩, by simp, ?_⟩
      dsimp only
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      exact T.deg_pos _
    · have := t.lt e he
      rw [low _ this.1.1, low _ this.2.1]
      exact ⟨⟨by omega, this.1.2⟩, by omega, this.2.2⟩
lemma unused (t : Pt T L d₀ dg E) {i o : ℕ} (hu : T.head (dart T L d₀ (i, o)) ∉ L.map T.tail) :
    used E i o = false := by
  by_contra h
  rw [Bool.not_eq_false, used, List.any_eq_true] at h
  obtain ⟨e, he, h⟩ := h
  have h4 := t.edge e he
  have h5 := t.lt e he
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  refine hu ?_
  rcases h with h | h
  · rw [← h]
    change T.tail (T.rev _) ∈ _
    rw [h4, tail_dart]; exact t.mem h5.2.1
  · rw [← h, ← h4]
    change T.tail (T.rev (T.rev _)) ∈ _
    rw [T.rev_rev, tail_dart]; exact t.mem h5.1.1
lemma place (t : Pt T L d₀ dg E) {i : ℕ} (hi : i < dg.length) {u : V}
    (ha : T.Adj (T.tail (L.getD i d₀)) u) : ∃ o < dg.getD i 0, T.head (dart T L d₀ (i, o)) = u := by
  obtain ⟨d, h1, h2⟩ := ha
  obtain ⟨o, ho, h3⟩ := exists_iter T h1.symm
  rw [t.degv hi] at ho
  exact ⟨o, ho, by rw [← h2, ← h3]; rfl⟩
end Pt
/-! Further edges, from the triangles at the known ones. -/
def nx (dg : List ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1, (p.2 + 1) % dg.getD p.1 0)
def pv (dg : List ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1, (p.2 + (dg.getD p.1 0 - 1)) % dg.getD p.1 0)
def ins (M : Ed) (p q : ℕ × ℕ) : Ed := bif M.contains (p, q) then M else (p, q) :: (q, p) :: M
def zf (dg : List ℕ) (M A : Ed) (e : (ℕ × ℕ) × ℕ × ℕ) : Ed :=
  match M.lookup (nx dg e.1) with
  | some f => ins A (pv dg e.2) (nx dg f)
  | none => A
def zstep (dg : List ℕ) (M : Ed) : Ed := M.foldl (zf dg M) M
def clos (dg : List ℕ) (E : Ed) : Ed :=
  zstep dg (zstep dg (zstep dg (zstep dg (zstep dg (zstep dg (zstep dg (E ++ E.map Prod.swap)))))))
namespace Pt
variable {L : List D} {d₀ : D} {dg : List ℕ} {E M : Ed}
lemma sym (t : Pt T L d₀ dg E) : Pt T L d₀ dg (E ++ E.map Prod.swap) := by
  refine ⟨t.deg, t.nodup, fun e he => ?_, fun e he => ?_⟩ <;> rcases List.mem_append.mp he with he | he
  · exact t.edge e he
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    change T.rev (dart T L d₀ f.2) = dart T L d₀ f.1
    rw [← t.edge f hf, T.rev_rev]
  · exact t.lt e he
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    exact (t.lt f hf).symm
lemma zip (t : Pt T L d₀ dg M) {e f} (he : e ∈ M) (hf : (nx dg e.1, f) ∈ M) :
    T.rev (dart T L d₀ (pv dg e.2)) = dart T L d₀ (nx dg f) ∧
      ((pv dg e.2).1 < dg.length ∧ (pv dg e.2).2 < dg.getD (pv dg e.2).1 0) ∧
      (nx dg f).1 < dg.length ∧ (nx dg f).2 < dg.getD (nx dg f).1 0 := by
  have a1 := t.lt e he
  have a2 := t.lt _ hf
  refine ⟨?_, ⟨a1.2.1, Nat.mod_lt _ (t.pos a1.2.1)⟩, a2.2.1, Nat.mod_lt _ (t.pos a2.2.1)⟩
  have h1 := t.edge e he
  have h2 := t.edge _ hf
  have r1 := t.rot a1.1.1 e.1.2 1
  have r2 := t.rot a2.2.1 f.2 1
  have r3 := t.rot (v := e.2.1) a1.2.1 (e.2.2 + (dg.getD e.2.1 0 - 1)) 1
  have p0 := t.pos a1.2.1
  change dart T L d₀ (nx dg e.1) = T.vrot (dart T L d₀ e.1) at r1
  change dart T L d₀ (nx dg f) = T.vrot (dart T L d₀ f) at r2
  have r4 : T.vrot (dart T L d₀ (pv dg e.2)) = dart T L d₀ e.2 := by
    have h := t.rot a1.2.1 ((e.2.2 + (dg.getD e.2.1 0 - 1)) % dg.getD e.2.1 0) 1
    refine h.symm.trans ?_
    rw [Nat.mod_add_mod, show e.2.2 + (dg.getD e.2.1 0 - 1) + 1 = e.2.2 + dg.getD e.2.1 0 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt a1.2.2]
  have hx : dart T L d₀ (pv dg e.2) = T.fnext (dart T L d₀ e.1) := by
    have h3 : T.rev (T.fnext.symm (dart T L d₀ (pv dg e.2))) = T.rev (dart T L d₀ e.1) := r4.trans h1.symm
    rw [← T.rev.injective h3, Equiv.apply_symm_apply]
  have hf' : dart T L d₀ f = T.fnext.symm (dart T L d₀ e.1) := by
    rw [← h2]
    change T.rev (dart T L d₀ (nx dg e.1)) = _
    rw [r1, T.vrot_apply, T.rev_rev]
  rw [r2, hf', hx, T.vrot_apply]
  congr 1
  simp [T.fnext_cube]
lemma insert (t : Pt T L d₀ dg M) {p q : ℕ × ℕ} (h : T.rev (dart T L d₀ p) = dart T L d₀ q)
    (hp : p.1 < dg.length ∧ p.2 < dg.getD p.1 0) (hq : q.1 < dg.length ∧ q.2 < dg.getD q.1 0) :
    Pt T L d₀ dg (ins M p q) := by
  unfold ins
  cases M.contains (p, q)
  · refine ⟨t.deg, t.nodup, fun e he => ?_, fun e he => ?_⟩ <;> rcases List.mem_cons.mp he with rfl | he
    · exact h
    · rcases List.mem_cons.mp he with rfl | he
      · rw [← h, T.rev_rev]
      · exact t.edge e he
    · exact ⟨hp, hq⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hq, hp⟩
      · exact t.lt e he
  · exact t
lemma zstep (t : Pt T L d₀ dg M) : Pt T L d₀ dg (zstep dg M) := by
  have key : ∀ (l A : Ed), (∀ e ∈ l, e ∈ M) → Pt T L d₀ dg A → Pt T L d₀ dg (l.foldl (zf dg M) A) := by
    intro l
    induction l with
    | nil => intro A _ h; exact h
    | cons e l ih =>
      intro A hl h
      refine ih _ (fun e he => hl e (List.mem_cons_of_mem _ he)) ?_
      unfold zf
      rcases h1 : M.lookup (nx dg e.1) with _ | f
      · exact h
      · obtain ⟨a, b, c⟩ := t.zip (hl e List.mem_cons_self) (lookup_mem h1)
        exact h.insert a b c
  exact key M M (fun _ h => h) t
lemma clos (t : Pt T L d₀ dg E) : Pt T L d₀ dg (clos dg E) :=
  t.sym.zstep.zstep.zstep.zstep.zstep.zstep.zstep
end Pt
end Enum
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Enum
/-- A contradiction seen on the known edges; `Q` are pairs of points which are no neighbours, `R`
pairs without a common neighbour of small degree. -/
def bad (dg : List ℕ) (M : Ed) (Q R : List (ℕ × ℕ)) : Bool :=
  (M.any fun e => M.any fun f => e.1 == f.1 && e.2 != f.2) ||
  (Q.any fun q => M.any fun e => e.1.1 == q.1 && e.2.1 == q.2) ||
  R.any fun q => M.any fun e => e.1.1 == q.1 && Nat.blt (dg.getD e.2.1 0) 6 &&
    M.any fun f => f.1.1 == q.2 && f.2.1 == e.2.1
/-- The places at the points of the tree with their developed darts. -/
def devs (dg : List ℕ) (C : List Cn) : List ((ℕ × ℕ) × LDart) := (List.range C.length).flatMap fun i =>
  (List.range (C.getD i (0,0,0)).2.2).map fun j =>
    (((C.getD i (0,0,0)).1, ((C.getD i (0,0,0)).2.1 + j) % dg.getD (C.getD i (0,0,0)).1 0),
      ((pos C i).1, (pos C i).2 + (j : ZMod 6)))
/-- The neighbour at the place `(v, o)` is no point of the tree. -/
def ringok (s : St) (v o : ℕ) : Bool :=
  Nat.blt v s.1.length && Nat.blt o (s.1.getD v 0) && s.2.2.all (fun c => (c.1, c.2.1) != (v, o)) &&
  match (devs s.1 s.2.2).lookup (v, o) with
  | none => false
  | some l => (List.range s.1.length).all fun w => (List.range (s.1.getD w 0)).all fun p =>
      (devs s.1 s.2.2).any fun x => x.1 == (w, p) && x.2 != stdRev l
/-- A table: degrees, corners, inner darts, values, exceptional edges, denominator. -/
abbrev Tab := List ℕ × List Cn × List ℕ × List (ℕ × ℤ) × List ℕ × ℤ
def eof (dt : List ℕ) (t : List Cn) : Ed := (List.range t.length).map fun i =>
  (fin dt (t.getD i (0,0,0)), ((t.getD ((i + 1) % t.length) (0,0,0)).1, (t.getD ((i + 1) % t.length) (0,0,0)).2.1))
def TabOk (a : Tab) : Prop := okb a.1 (eof a.1 a.2.1) a.2.1 = true ∧ ∃ N, Good a.1 a.2.1 a.2.2.1 N a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2
def mp (dg : List ℕ) (σ : List (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ × ℕ :=
  ((σ.getD p.1 (0,0)).1, ((σ.getD p.1 (0,0)).2 + p.2) % dg.getD (σ.getD p.1 (0,0)).1 0)
def tabok (dg : List ℕ) (M : Ed) (dt : List ℕ) (t : List Cn) (σ : List (ℕ × ℕ)) : Bool :=
  decide (σ.length = dt.length) && decide ((σ.map Prod.fst).Nodup) &&
  (List.range dt.length).all (fun v => Nat.blt (σ.getD v (0,0)).1 dg.length &&
    dg.getD (σ.getD v (0,0)).1 0 == dt.getD v 0) &&
  (List.range dg.length).all (fun v => dg.getD v 0 == 6 || σ.any fun p => p.1 == v) &&
  (eof dt t).all fun e => M.contains (mp dg σ e.1, mp dg σ e.2)
def wit (tb : ℕ → Tab) (j : ℕ) (σ : List (ℕ × ℕ)) : List (ℕ × ℕ) → St → Bool
  | [], s => tabok s.1 (clos s.1 s.2.1) (tb j).1 (tb j).2.1 σ
  | r :: R, s => okb s.1 s.2.1 s.2.2 && ringok s r.1 r.2 && wit tb j σ R (step s r.1 r.2 6)
inductive Wt
  | cen (x o : ℕ)
  | tab (R : List (ℕ × ℕ)) (j : ℕ) (σ : List (ℕ × ℕ))
def cenb (dg : List ℕ) (M : Ed) (x o : ℕ) : Bool :=
  match M.lookup (x, o), M.lookup (x, (o + 1) % 7), M.lookup (x, (o + 2) % 7) with
  | some y, some z, some d => dg.getD x 0 == 7 && dg.getD y.1 0 == 7 && dg.getD z.1 0 == 7 && dg.getD d.1 0 == 5 &&
    match M.lookup (y.1, (y.2 + 1) % 7), M.lookup (z.1, (z.2 + 2) % 7) with
    | some a, some b => dg.getD a.1 0 == 5 && dg.getD b.1 0 == 5 && a.1 != b.1 && b.1 != d.1 && d.1 != a.1
    | _, _ => false
  | _, _, _ => false
def key (s : St) : List ℕ := s.2.1.map fun e => 8 * e.1.1 + e.1.2
def leaf (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (s : St) : Bool :=
  (bif shut' s.2.2 then
    let M := clos s.1 s.2.1
    bad s.1 M Q R || match Ws.lookup (key s) with
      | none => false
      | some (.cen x o) => cenb s.1 M x o
      | some (.tab R j σ) => wit tb j σ R s
  else true) && okb s.1 s.2.1 s.2.2
/-- Three points of degree 7 around a face, with a point of degree 5 across each side. -/
def Central {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∃ d : D, T.deg (T.tail d) = 7 ∧ T.deg (T.head d) = 7 ∧ T.deg (T.head (T.vrot d)) = 7 ∧
    T.deg (T.head (T.vrot (T.rev d))) = 5 ∧ T.deg (T.head ((T.vrot ^[2]) (T.rev (T.vrot d)))) = 5 ∧
    T.deg (T.head ((T.vrot ^[2]) d)) = 5 ∧
    T.head (T.vrot (T.rev d)) ≠ T.head ((T.vrot ^[2]) (T.rev (T.vrot d))) ∧
    T.head ((T.vrot ^[2]) (T.rev (T.vrot d))) ≠ T.head ((T.vrot ^[2]) d) ∧
    T.head ((T.vrot ^[2]) d) ≠ T.head (T.vrot (T.rev d))
variable {V D : Type*} {T : DartTriangulation V D} {L : List D} {d₀ : D} {dg : List ℕ} {E M : Ed}
structure Fc (T : DartTriangulation V D) (L : List D) (d₀ : D) (Q R : List (ℕ × ℕ)) : Prop where
  q : ∀ q ∈ Q, q.1 < L.length → q.2 < L.length → ¬ T.Adj (T.tail (L.getD q.1 d₀)) (T.tail (L.getD q.2 d₀))
  r : ∀ q ∈ R, q.1 < L.length → q.2 < L.length → ∀ v, T.deg v < 6 → T.Adj (T.tail (L.getD q.1 d₀)) v →
    ¬ T.Adj (T.tail (L.getD q.2 d₀)) v
namespace Pt
lemma adj (t : Pt T L d₀ dg M) {e} (he : e ∈ M) :
    T.Adj (T.tail (L.getD e.1.1 d₀)) (T.tail (L.getD e.2.1 d₀)) :=
  ⟨dart T L d₀ e.1, tail_dart _ _ _, by
    change T.tail (T.rev _) = _
    rw [t.edge e he, tail_dart]⟩
lemma not_bad (t : Pt T L d₀ dg M) {Q R} (f : Fc T L d₀ Q R) : bad dg M Q R = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  simp only [bad, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with (⟨e, he, g, hg, h1, h2⟩ | ⟨q, hq, e, he, h1, h2⟩) | ⟨q, hq, e, he, ⟨h1, h2⟩, g, hg, h3, h4⟩
  · refine h2 (t.dinj (t.lt e he).2 (t.lt g hg).2 ?_)
    rw [← t.edge e he, ← t.edge g hg, h1]
  · have h3 := t.lt e he
    have := t.adj he
    rw [h1, h2] at this
    exact f.q q hq (by rw [← t.len, ← h1]; exact h3.1.1) (by rw [← t.len, ← h2]; exact h3.2.1) this
  · have a1 := t.lt e he
    have a2 := t.lt g hg
    have b1 := t.adj he
    have b2 := t.adj hg
    rw [h1] at b1
    rw [h3, h4] at b2
    refine f.r q hq (by rw [← t.len, ← h1]; exact a1.1.1) (by rw [← t.len, ← h3]; exact a2.1.1) _ ?_ b1 b2
    rw [t.degv a1.2.1]; exact Nat.blt_eq.mp h2
end Pt
section Surface
variable [DecidableEq V] [DecidableEq D] (hC : Closes T) (hE : Exact T) (hc : IsConnected T) (hN : Counts T)
include hC hE hc hN
lemma Pt.ring {s : St} (t : Pt T L d₀ s.1 s.2.1) (hreg : ∀ u, u ∉ L.map T.tail → T.deg u = 6)
    (ok : okb s.1 s.2.1 s.2.2 = true) {v o : ℕ} (h : ringok s v o = true) :
    v < s.1.length ∧ T.head (dart T L d₀ (v, o)) ∉ L.map T.tail := by
  obtain ⟨dg, E, C⟩ := s
  dsimp only at t ok ⊢
  obtain ⟨-, S, φ, hd, memS, hp, -⟩ := tour hC hE hc hN L d₀ dg E C t.deg t.nodup hreg t.edge ok
  simp only [okb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
    List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨m0, o1⟩, -⟩, o3⟩, -⟩, -⟩, -⟩, -⟩ := ok
  have cm : ∀ i < C.length, C.getD i (0,0,0) ∈ C := fun i hi => by
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  have inS : ∀ p : ℕ × ℕ, p.1 < dg.length ∧ p.2 < dg.getD p.1 0 → dart T L d₀ p ∈ S →
      ∃ c ∈ C, (c.1, c.2.1) = p := fun p h1 h2 => by
    obtain ⟨i, hi, h3⟩ := (memS _).mp h2
    exact ⟨_, cm i hi, t.dinj (o1 _ (cm i hi)).1 h1 h3⟩
  -- the developed darts are right
  have dv : ∀ x ∈ devs dg C, φ (dart T L d₀ x.1) = x.2 := by
    intro x hx
    simp only [devs, List.mem_flatMap, List.mem_range, List.mem_map] at hx
    obtain ⟨i, hi, j, hj, rfl⟩ := hx
    have a1 := o1 _ (cm i hi)
    dsimp only
    rw [t.rot a1.1.1]
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · refine (hp i hi).trans (Prod.ext rfl ?_)
      simp
    have clean : ∀ k, 0 < k → k < (C.getD i (0,0,0)).2.2 → (T.vrot ^[k]) (dart T L d₀ ((C.getD i (0,0,0)).1, (C.getD i (0,0,0)).2.1)) ∉ S := by
      intro k k0 hk h1
      rw [← t.rot a1.1.1] at h1
      obtain ⟨c, hc, h2⟩ := inS _ ⟨a1.1.1, Nat.mod_lt _ (t.pos a1.1.1)⟩ h1
      rcases o3 _ (cm i hi) c hc with h | h
      · exact h (Prod.mk.inj h2).1.symm
      · rcases h k hk with h | h
        · omega
        · exact h (Prod.mk.inj h2).2.symm
    have h1 := turn hd (dart T L d₀ ((C.getD i (0,0,0)).1, (C.getD i (0,0,0)).2.1)) j0 fun k k0 hk => clean k k0 (hk.trans hj)
    rw [back_eq hd (clean j j0 hj), hp i hi] at h1
    exact h1
  simp only [ringok, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hv, ho⟩, h1⟩, h2⟩ := h
  have hv : v < dg.length := Nat.blt_eq.mp hv
  have ho : o < dg.getD v 0 := Nat.blt_eq.mp ho
  refine ⟨hv, fun hmem => ?_⟩
  rcases h3 : (devs dg C).lookup (v, o) with _ | l
  · rw [h3] at h2; cases h2
  rw [h3] at h2
  have h4 := dv _ (lookup_mem h3)
  dsimp only at h4
  have nS : dart T L d₀ (v, o) ∉ S := fun h => by
    obtain ⟨c, hc, h5⟩ := inS (v, o) ⟨hv, ho⟩ h
    exact h1 c hc h5
  have h5 := hd.rev _ nS
  obtain ⟨w, hw, h6⟩ := t.ex hmem
  obtain ⟨p, hp', h7⟩ := exists_iter T h6
  rw [t.degv hw] at hp'
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
  obtain ⟨x, hx, h8, h9⟩ := h2 w hw p hp'
  refine h9 ?_
  rw [← dv x hx, h8, ← h4, ← h5]
  exact congrArg φ h7
variable (bud : TBud T) {tb : ℕ → Tab} (htb : ∀ j, TabOk (tb j))
include bud htb
lemma Pt.tabled (t : Pt T L d₀ dg M) (hreg : ∀ u, u ∉ L.map T.tail → T.deg u = 6) {j σ}
    (h : tabok dg M (tb j).1 (tb j).2.1 σ = true) : False := by
  obtain ⟨h0, N, hg⟩ := htb j
  generalize tb j = a at h h0 hg
  obtain ⟨dt, c, I, G, B, q⟩ := a
  dsimp only at h h0 hg
  simp only [tabok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  let L' := σ.map fun p => dart T L d₀ p
  have gL : ∀ v < dt.length, L'.getD v d₀ = dart T L d₀ (σ.getD v (0,0)) := fun v hv => by
    have hv : v < σ.length := h1 ▸ hv
    have hv' : v < L'.length := by simpa [L'] using hv
    rw [List.getD_eq_getElem _ _ hv', List.getD_eq_getElem _ _ hv]
    exact List.getElem_map _
  have hσ : ∀ p ∈ σ, p.1 < dg.length := fun p hp => by
    obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem hp
    have := (h3 v (h1 ▸ hv)).1
    rw [List.getD_eq_getElem _ _ hv] at this
    exact Nat.blt_eq.mp this
  have dm : ∀ p : ℕ × ℕ, p.1 < dt.length → dart T L' d₀ p = dart T L d₀ (mp dg σ p) := fun p hp => by
    have := Nat.blt_eq.mp (h3 p.1 hp).1
    refine Eq.trans ?_ (t.rot this (σ.getD p.1 (0,0)).2 p.2).symm
    change (T.vrot ^[p.2]) (L'.getD p.1 d₀) = _
    rw [gL _ hp]
  have h0' := h0
  simp only [okb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
    List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq, List.contains_iff_mem] at h0'
  obtain ⟨⟨⟨⟨⟨⟨⟨m0, o1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h0'
  have cm : ∀ i < c.length, (c.getD i (0,0,0)).1 < dt.length := fun i hi =>
    (o1 _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)).1.1
  refine refute hC hE hc hN bud L' d₀ dt (eof dt c) c ?_ ?_ ?_ ?_ h0 _ _ _ _ _ hg
  · refine List.ext_getElem (by simpa [L'] using h1) fun v hv hv' => ?_
    have e1 := (h3 v hv').2
    have hv1 : v < L'.length := by simpa using hv
    rw [List.getElem_map, ← List.getD_eq_getElem _ d₀ hv1, gL v hv', tail_dart,
      t.degv (Nat.blt_eq.mp (h3 v hv').1), e1, List.getD_eq_getElem _ _ hv']
  · have : L'.map T.tail = (σ.map Prod.fst).map fun v => T.tail (L.getD v d₀) := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun p _ => tail_dart _ _ _
    rw [this]
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) h2
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
    exact t.tinj (hσ p hp) (hσ r hr) hab
  · intro u hu
    by_cases h : u ∈ L.map T.tail
    · obtain ⟨v, hv, rfl⟩ := t.ex h
      rcases h4 v hv with h | ⟨p, hp, h⟩
      · rw [t.degv hv, h]
      · refine (hu ?_).elim
        rw [List.map_map]
        refine List.mem_map.mpr ⟨p, hp, ?_⟩
        change T.tail (dart T L d₀ p) = _
        rw [tail_dart, h]
    · exact hreg u h
  · intro e he
    have h6 := h5 e he
    simp only [eof, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [dm _ (cm i hi), dm _ (cm _ (Nat.mod_lt _ m0))]
    exact t.edge _ h6
omit bud htb in
lemma Pt.wit_sound (bud : TBud T) (htb : ∀ j, TabOk (tb j)) {j σ} : ∀ (R : List (ℕ × ℕ)) (s : St) (L : List D),
    Pt T L d₀ s.1 s.2.1 → (∀ u, u ∉ L.map T.tail → T.deg u = 6) → wit tb j σ R s = true → False := by
  intro R
  induction R with
  | nil => intro s L t hreg h; exact Pt.tabled hC hE hc hN bud htb t.clos hreg h
  | cons r R ih =>
    intro s L t hreg h
    simp only [wit, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hv, h4⟩ := Pt.ring hC hE hc hN t hreg h1 h2
    have t' := t.hang hv h4 (o := r.2) (by
      simp only [ringok, Bool.and_eq_true] at h2
      exact Nat.blt_eq.mp h2.1.1.2)
    rw [hreg _ h4] at t'
    refine ih _ _ t' (fun u hu => hreg u fun h => hu ?_) h3
    rw [List.map_append]; exact List.mem_append_left _ h
lemma leaf_sound {s : St} (t : Pt T L d₀ s.1 s.2.1) (hreg : ∀ u, u ∉ L.map T.tail → T.deg u = 6)
    {Q R Ws} (f : Fc T L d₀ Q R) (h : leaf tb Q R Ws s = true) : Central T := by
  rw [leaf, Bool.and_eq_true] at h
  obtain ⟨h1, ok⟩ := h
  rw [fast (tour hC hE hc hN L d₀ _ _ _ t.deg t.nodup hreg t.edge ok).1, cond_true] at h1
  have tM := t.clos
  dsimp only at h1
  rw [tM.not_bad f, Bool.false_or] at h1
  generalize clos s.1 s.2.1 = M at tM h1
  rcases h2 : Ws.lookup (key s) with _ | ⟨x, o⟩ | ⟨R', j, σ⟩
  · rw [h2] at h1; cases h1
  swap
  · rw [h2] at h1
    exact (Pt.wit_sound hC hE hc hN bud htb _ _ _ t hreg h1).elim
  rw [h2] at h1
  dsimp only at h1
  unfold cenb at h1
  rcases e1 : M.lookup (x, o) with _ | y
  · rw [e1] at h1; cases h1
  rcases e2 : M.lookup (x, (o + 1) % 7) with _ | z
  · rw [e1, e2] at h1; cases h1
  rcases e3 : M.lookup (x, (o + 2) % 7) with _ | d
  · rw [e1, e2, e3] at h1; cases h1
  rw [e1, e2, e3] at h1
  dsimp only at h1
  rw [Bool.and_eq_true] at h1
  obtain ⟨h1, h3⟩ := h1
  rcases e4 : M.lookup (y.1, (y.2 + 1) % 7) with _ | a
  · rw [e4] at h3; cases h3
  rcases e5 : M.lookup (z.1, (z.2 + 2) % 7) with _ | b
  · rw [e4, e5] at h3; cases h3
  rw [e4, e5] at h3
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1 h3
  obtain ⟨⟨⟨gx, gy⟩, gz⟩, gd⟩ := h1
  obtain ⟨⟨⟨⟨ga, gb⟩, nab⟩, nbd⟩, nda⟩ := h3
  replace e1 := lookup_mem e1
  replace e2 := lookup_mem e2
  replace e3 := lookup_mem e3
  replace e4 := lookup_mem e4
  replace e5 := lookup_mem e5
  have lx := (tM.lt _ e1).1.1
  have ly := (tM.lt _ e1).2.1
  have lz := (tM.lt _ e2).2.1
  have ld := (tM.lt _ e3).2.1
  have la := (tM.lt _ e4).2.1
  have lb := (tM.lt _ e5).2.1
  dsimp only at lx ly lz ld la lb
  have hd : ∀ {p q}, (p, q) ∈ M → T.head (dart T L d₀ p) = T.tail (L.getD q.1 d₀) := fun h => by
    change T.tail (T.rev _) = _
    rw [tM.edge _ h, tail_dart]
  have r1 := tM.rot lx o 1
  have r2 := tM.rot lx o 2
  have r3 := tM.rot ly y.2 1
  have r4 := tM.rot lz z.2 2
  rw [gx] at r1 r2
  rw [gy] at r3
  rw [gz] at r4
  have q1 := tM.edge _ e1
  have q2 := tM.edge _ e2
  dsimp only at q1 q2
  rw [r1] at q2
  have k1 := hd e1
  have k2 := hd e2
  have k3 := hd e3
  have k4 := hd e4
  have k5 := hd e5
  rw [r1] at k2
  rw [r2] at k3
  rw [r3, ← q1] at k4
  rw [r4, ← q2] at k5
  change T.head (T.vrot (dart T L d₀ (x, o))) = _ at k2
  change T.head (T.vrot (T.rev _)) = _ at k4
  change T.head ((T.vrot ^[2]) (T.rev (T.vrot _))) = _ at k5
  refine ⟨dart T L d₀ (x, o), ?_⟩
  rw [k1, k2, k3, k4, k5, tail_dart, tM.degv lx, tM.degv ly, tM.degv lz, tM.degv ld, tM.degv la, tM.degv lb]
  exact ⟨gx, gy, gz, ga, gb, gd, fun h => nab (tM.tinj la lb h), fun h => nbd (tM.tinj lb ld h),
    fun h => nda (tM.tinj ld la h)⟩
end Surface
end Enum
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Enum
/-! ## Loops over places -/
/-- Hang points of the degrees in the list on the points `H`, equal degrees at increasing places. -/
def leaves (F : St → Bool) (H : List ℕ) : List ℕ → ℕ → St → Bool
  | [], _, s => F s
  | d :: ds, last, s => H.all fun i => (List.range (s.1.getD i 0)).all fun o =>
      Nat.ble (8 * i + o) last || used s.2.1 i o ||
        leaves F H ds (match ds with | [] => 0 | e :: _ => bif d == e then 8 * i + o else 0) (step s i o d)
/-- Hang one point of degree `d` on the point `i` at a place allowed by `pl`. -/
def node (i d : ℕ) (pl : ℕ → Bool) (Q R : List (ℕ × ℕ)) (k : St → Bool) (s : St) : Bool :=
  (List.range (s.1.getD i 0)).all fun o => !pl o || used s.2.1 i o ||
    (bad (step s i o d).1 (clos (step s i o d).1 (step s i o d).2.1) Q R || k (step s i o d))
variable {V D : Type*} {T : DartTriangulation V D}
lemma node_sound {L : List D} {d₀ : D} {s : St} (t : Pt T L d₀ s.1 s.2.1) {i d : ℕ} (hi : i < s.1.length)
    {pl Q R k} (h : node i d pl Q R k s = true) {u : V} (hu : u ∉ L.map T.tail) (hd : T.deg u = d)
    (ha : T.Adj (T.tail (L.getD i d₀)) u) (hp : ∀ o < s.1.getD i 0, T.head (dart T L d₀ (i, o)) = u → pl o = true)
    (f : ∀ r : D, T.tail r = u → Fc T (L ++ [r]) d₀ Q R) :
    ∃ (r : D) (s' : St), T.tail r = u ∧ T.head r = T.tail (L.getD i d₀) ∧ Pt T (L ++ [r]) d₀ s'.1 s'.2.1 ∧ s'.1 = s.1 ++ [d] ∧ k s' = true ∧
      ∃ o < s.1.getD i 0, T.head (dart T L d₀ (i, o)) = u ∧ s' = step s i o d := by
  obtain ⟨o, ho, h1⟩ := t.place hi ha
  have hu' := hu
  rw [← h1] at hu'
  have t' := t.hang hi hu' ho
  rw [h1, hd] at t'
  have h2 := List.all_eq_true.mp h o (List.mem_range.mpr ho)
  rw [hp o ho h1, t.unused hu'] at h2
  have t2 : Pt T (L ++ [T.rev (dart T L d₀ (i, o))]) d₀ (step s i o d).1 (step s i o d).2.1 := t'
  rw [t2.clos.not_bad (f _ h1)] at h2
  exact ⟨_, step s i o d, h1, by
    change T.tail (T.rev (T.rev _)) = _
    rw [T.rev_rev, tail_dart], t', rfl, by simpa using h2, o, ho, h1, rfl⟩
lemma fives {F : St → Bool} {H : List ℕ} [DecidableEq V] {d₀ : D} : ∀ (n : ℕ) (P : Finset V) (L : List D) (s : St)
    (last : ℕ), P.card = n → (∀ v ∈ P, T.deg v = 5) → Pt T L d₀ s.1 s.2.1 → (∀ i ∈ H, i < s.1.length) →
    (∀ i ∈ H, s.1.getD i 0 ≤ 8) → (∀ v ∈ P, ∃ i ∈ H, T.Adj (T.tail (L.getD i d₀)) v) → (∀ v ∈ P, v ∉ L.map T.tail) →
    (∀ i ∈ H, ∀ o, T.head (dart T L d₀ (i, o)) ∈ P → last < 8 * i + o) →
    leaves F H (List.replicate n 5) last s = true →
    ∃ (K : List D) (s' : St), Pt T (L ++ K) d₀ s'.1 s'.2.1 ∧ (∀ v, v ∈ K.map T.tail ↔ v ∈ P) ∧ F s' = true := by
  intro n
  induction n with
  | zero =>
    intro P L s last hP h5 t hH h8 ha hu hl h
    exact ⟨[], s, by simpa using t, fun v => by simp [Finset.card_eq_zero.mp hP], h⟩
  | succ n ih =>
    intro P L s last hP h5 t hH h8 ha hu hl h
    classical
    -- the first place that carries a point of `P`
    have ex : ∃ c, ∃ i ∈ H, ∃ o < s.1.getD i 0, c = 8 * i + o ∧ T.head (dart T L d₀ (i, o)) ∈ P := by
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      obtain ⟨i, hi, h1⟩ := ha v hv
      obtain ⟨o, ho, h2⟩ := t.place (hH i hi) h1
      exact ⟨_, i, hi, o, ho, rfl, h2 ▸ hv⟩
    obtain ⟨i, hi, o, ho, hc, hv⟩ := Nat.find_spec ex
    have mn := fun c => Nat.find_min' ex (m := c)
    rw [hc] at mn
    set v := T.head (dart T L d₀ (i, o)) with hvd
    have hu' := hu v hv
    have t' := t.hang (hH i hi) hu' ho
    rw [← hvd, h5 v hv] at t'
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h i hi) o (List.mem_range.mpr ho)
    have b1 : Nat.ble (8 * i + o) last = false := by
      rw [Bool.eq_false_iff]; intro h; have := Nat.le_of_ble_eq_true h; have := hl i hi o hv; omega
    rw [b1, t.unused hu', Bool.false_or, Bool.false_or] at h2
    have low : ∀ p : ℕ × ℕ, p.1 < s.1.length → dart T (L ++ [T.rev (dart T L d₀ (i, o))]) d₀ p = dart T L d₀ p :=
      fun p hp => by
        unfold dart
        rw [List.getD_append _ _ _ _ (t.len ▸ hp)]
    have low' : ∀ j ∈ H, (L ++ [T.rev (dart T L d₀ (i, o))]).getD j d₀ = L.getD j d₀ := fun j hj =>
      List.getD_append _ _ _ _ (t.len ▸ hH j hj)
    have low2 : ∀ j ∈ H, (s.1 ++ [5]).getD j 0 = s.1.getD j 0 := fun j hj => List.getD_append _ _ _ _ (hH j hj)
    obtain ⟨K, s', k1, k2, k3⟩ := ih (P.erase v) (L ++ [T.rev (dart T L d₀ (i, o))]) (step s i o 5)
      (match List.replicate n 5 with | [] => 0 | e :: _ => bif 5 == e then 8 * i + o else 0)
      (by rw [Finset.card_erase_of_mem hv]; omega) (fun w hw => h5 w (Finset.mem_of_mem_erase hw)) t'
      (fun j hj => by change j < (s.1 ++ [5]).length; rw [List.length_append]; exact Nat.lt_add_right _ (hH j hj))
      (fun j hj => by change (s.1 ++ [5]).getD j 0 ≤ 8; rw [low2 j hj]; exact h8 j hj)
      (fun w hw => by
        obtain ⟨j, hj, h⟩ := ha w (Finset.mem_of_mem_erase hw)
        exact ⟨j, hj, by rw [low' j hj]; exact h⟩)
      (fun w hw hw' => by
        rw [List.map_append, List.mem_append] at hw'
        rcases hw' with h | h
        · exact hu w (Finset.mem_of_mem_erase hw) h
        · exact (Finset.mem_erase.mp hw).1 (List.mem_singleton.mp h))
      (fun j hj p hp => by
        rw [low _ (hH j hj)] at hp
        obtain ⟨h3, h4⟩ := Finset.mem_erase.mp hp
        obtain ⟨p', hp', h5'⟩ := t.place (hH j hj) (u := T.head (dart T L d₀ (j, p)))
          ⟨dart T L d₀ (j, p), tail_dart _ _ _, rfl⟩
        rcases n with _ | n
        · have : P.card = 1 := hP
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp this
          rw [hw, Finset.mem_singleton] at h4 hv
          exact (h3 (h4.trans hv.symm)).elim
        change 8 * i + o < 8 * j + p
        have m1 := mn (8 * j + p % s.1.getD j 0) ⟨j, hj, p % s.1.getD j 0, Nat.mod_lt _ (t.pos (hH j hj)), rfl, by
          have := t.rot (hH j hj) 0 p
          rw [Nat.zero_add] at this
          rw [this]; exact h4⟩
        have m2 := Nat.mod_le p (s.1.getD j 0)
        rcases Nat.lt_or_ge (8 * i + o) (8 * j + p) with h | h
        · exact h
        have a1 := h8 i hi
        have a2 := h8 j hj
        have a3 := Nat.mod_lt p (t.pos (hH j hj))
        have e1 : i = j := by omega
        subst e1
        exact (h3 (by rw [hvd]; congr 3; omega)).elim) h2
    refine ⟨T.rev (dart T L d₀ (i, o)) :: K, s', by simpa using k1, fun w => ?_, k3⟩
    rw [List.map_cons, List.mem_cons, k2, Finset.mem_erase]
    change w = v ∨ _ ↔ _
    constructor
    · rintro (rfl | h)
      exacts [hv, h.2]
    · intro h
      by_cases hw : w = v
      exacts [Or.inl hw, Or.inr ⟨hw, h⟩]
end Enum
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Enum
/-! ## The shapes -/
def dl (a b : ℕ) : List ℕ := List.replicate a 4 ++ List.replicate b 5
def base (a b : ℕ) : St := ([a, b], [((0, 0), (1, 0))], [(0, 0, a), (1, 0, b)])
abbrev Wl := List (List ℕ × Wt)
def pA (_ : ℕ) : Bool := true
def pT (w o : ℕ) : Bool := w != 6 || o == 2 || o == 3
def rT (w : ℕ) (R : List (ℕ × ℕ)) : List (ℕ × ℕ) := if w = 6 then R else []
def sAA (tb : ℕ → Tab) (W : Wl) (a b : ℕ) : Bool :=
  node 0 7 pA [] [] (leaves (leaf tb [] [] W) [0, 1, 2] (dl a b) 0) (base 7 7)
def qW : List (ℕ × ℕ) := [(0, 3), (1, 3)]
def sAW (tb : ℕ → Tab) (W : Wl) (w a b : ℕ) : Bool :=
  node 0 w pA qW (rT w qW) (node 2 7 (pT w) qW (rT w qW)
    (leaves (leaf tb qW (rT w qW) W) [0, 1, 3] (dl a b) 0)) (base 7 7)
def qV : List (ℕ × ℕ) := [(0, 2), (0, 4), (2, 4)]
def rV (u w : ℕ) : List (ℕ × ℕ) := if u = 6 then qV else rT w [(0, 4), (2, 4)]
def sWW (tb : ℕ → Tab) (W : Wl) (u w a b : ℕ) : Bool :=
  node 1 7 (pT u) qV (rV u w) (node 0 w pA qV (rV u w) (node 3 7 (pT w) qV (rV u w)
    (leaves (leaf tb qV (rV u w) W) [0, 2, 4] (dl a b) 0))) (base 7 u)
def qH : List (ℕ × ℕ) := [(1, 2), (1, 3), (2, 3)]
def sHU (tb : ℕ → Tab) (W : Wl) (u a b : ℕ) : Bool :=
  node 0 7 pA qH (rT u qH) (node 0 7 pA qH (rT u qH)
    (leaves (leaf tb qH (rT u qH) W) [1, 2, 3] (dl a b) 0)) (base u 7)
def qI : List (ℕ × ℕ) := [(1, 4), (2, 4), (0, 4)]
def rI : List (ℕ × ℕ) := [(1, 4), (2, 4)]
def sIS (tb : ℕ → Tab) (W : Wl) (m a b : ℕ) : Bool :=
  node 0 7 (fun o => o == 1) qI rI (node 0 m pA qI rI (node 3 7 pA qI rI
    (leaves (leaf tb qI rI W) [1, 2, 4] (dl a b) 0))) (base 6 7)
/-- The degrees left when a point of degree `w` is taken away. -/
def Ok1 (w a b : ℕ) : Prop := (w = 6 ∧ (a = 0 ∧ b = 3 ∨ a = 1 ∧ b = 1)) ∨ (w = 5 ∧ (a = 0 ∧ b = 2 ∨ a = 1 ∧ b = 0)) ∨
  (w = 4 ∧ a = 0 ∧ b = 1)
def Ok2 (u w a b : ℕ) : Prop := (u = 6 ∧ Ok1 w a b ∧ w = 6) ∨ (u ≠ 6 ∧ w = 6 ∧ Ok1 u a b) ∨
  (u = 5 ∧ w = 5 ∧ a = 0 ∧ b = 1) ∨ (u = 5 ∧ w = 4 ∧ a = 0 ∧ b = 0) ∨ (u = 4 ∧ w = 5 ∧ a = 0 ∧ b = 0)
structure Checks (tb : ℕ → Tab) : Prop where
  ok : ∀ j, TabOk (tb j)
  aa : ∀ a b, Ok1 6 a b → ∃ W, sAA tb W a b = true
  aw : ∀ w a b, Ok1 w a b → ∃ W, sAW tb W w a b = true
  ww : ∀ u w a b, Ok2 u w a b → ∃ W, sWW tb W u w a b = true
  hu : ∀ u a b, Ok1 u a b → ∃ W, sHU tb W u a b = true
  is : ∀ m a b, Ok1 m a b → ∃ W, sIS tb W m a b = true
variable {V D : Type*} [DecidableEq V] {T : DartTriangulation V D}
structure Prof (T : DartTriangulation V D) (P : Finset V) (a b : ℕ) : Prop where
  d : ∀ v ∈ P, T.deg v = 4 ∨ T.deg v = 5
  c4 : (P.filter fun v => T.deg v = 4).card = a
  c5 : (P.filter fun v => T.deg v = 5).card = b
namespace Prof
variable {P : Finset V} {a b : ℕ}
lemma e5 (h : Prof T P a b) {v : V} (hv : v ∈ P) (h5 : T.deg v = 5) : Prof T (P.erase v) a (b - 1) := by
  refine ⟨fun u hu => h.d u (Finset.mem_of_mem_erase hu), ?_, ?_⟩
  · rw [Finset.filter_erase, Finset.erase_eq_of_notMem, h.c4]
    intro h'; have := (Finset.mem_filter.mp h').2; omega
  · rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, h5⟩), h.c5]
lemma e4 (h : Prof T P a b) {v : V} (hv : v ∈ P) (h4 : T.deg v = 4) : Prof T (P.erase v) (a - 1) b := by
  refine ⟨fun u hu => h.d u (Finset.mem_of_mem_erase hu), ?_, ?_⟩
  · rw [Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hv, h4⟩), h.c4]
  · rw [Finset.filter_erase, Finset.erase_eq_of_notMem, h.c5]
    intro h'; have := (Finset.mem_filter.mp h').2; omega
lemma pos5 (h : Prof T P a b) {v : V} (hv : v ∈ P) (h5 : T.deg v = 5) : 0 < b := by
  rw [← h.c5]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h5⟩⟩
lemma pos4 (h : Prof T P a b) {v : V} (hv : v ∈ P) (h4 : T.deg v = 4) : 0 < a := by
  rw [← h.c4]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h4⟩⟩
lemma fives (h : Prof T P 0 b) : P.card = b ∧ ∀ v ∈ P, T.deg v = 5 := by
  have h5 : ∀ v ∈ P, T.deg v = 5 := fun v hv => (h.d v hv).resolve_left fun h4 => by
    have := h.pos4 hv h4; omega
  refine ⟨?_, h5⟩
  rw [← h.c5, Finset.filter_true_of_mem h5]
/-- Take away one point that is small or has degree 6. -/
lemma conn (h : Prof T P a b) (h0 : Ok1 6 a b) {w : V} (hw : w ∈ P ∨ T.deg w = 6) :
    ∃ a' b', Ok1 (T.deg w) a' b' ∧ Prof T (P.erase w) a' b' := by
  by_cases hP : w ∈ P
  · rcases h.d w hP with h4 | h5
    · have := h.pos4 hP h4
      refine ⟨_, _, ?_, h.e4 hP h4⟩
      unfold Ok1 at *; omega
    · have := h.pos5 hP h5
      refine ⟨_, _, ?_, h.e5 hP h5⟩
      unfold Ok1 at *; omega
  · have h6 := hw.resolve_left hP
    rw [Finset.erase_eq_of_notMem hP, h6]
    exact ⟨a, b, h0, h⟩
end Prof
/-- What is known on the points of the list `l`. -/
structure Fl (T : DartTriangulation V D) (l : List V) (Q R : List (ℕ × ℕ)) : Prop where
  q : ∀ q ∈ Q, ∀ u w, l[q.1]? = some u → l[q.2]? = some w → ¬ T.Adj u w
  r : ∀ q ∈ R, ∀ u w, l[q.1]? = some u → l[q.2]? = some w → ∀ v, T.deg v < 6 → T.Adj u v → ¬ T.Adj w v
omit [DecidableEq V] in
lemma Fl.fc {l : List V} {Q R} (h : Fl T l Q R) {L : List D} (d₀ : D) (hL : L.map T.tail <+: l) : Fc T L d₀ Q R := by
  have key : ∀ i < L.length, l[i]? = some (T.tail (L.getD i d₀)) := fun i hi => by
    obtain ⟨r, rfl⟩ := hL
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getD_eq_getElem _ _ hi,
      List.getElem?_eq_getElem hi]; rfl
  exact ⟨fun q hq h1 h2 => h.q q hq _ _ (key _ h1) (key _ h2), fun q hq h1 h2 => h.r q hq _ _ (key _ h1) (key _ h2)⟩
omit [DecidableEq V] in
lemma Fc.app {L : List D} {d₀ : D} {Q R} (h : Fc T L d₀ Q R) (hQ : ∀ q ∈ Q ++ R, q.1 < L.length ∧ q.2 < L.length)
    (K : List D) : Fc T (L ++ K) d₀ Q R := by
  have e : ∀ i < L.length, (L ++ K).getD i d₀ = L.getD i d₀ := fun i hi => List.getD_append _ _ _ _ hi
  refine ⟨fun q hq _ _ => ?_, fun q hq _ _ => ?_⟩
  · obtain ⟨h1, h2⟩ := hQ q (List.mem_append_left _ hq)
    rw [e _ h1, e _ h2]; exact h.q q hq h1 h2
  · obtain ⟨h1, h2⟩ := hQ q (List.mem_append_right _ hq)
    rw [e _ h1, e _ h2]; exact h.r q hq h1 h2
omit [DecidableEq V] in
lemma base_pt (d : D) (hd : T.tail d ≠ T.head d) {a b : ℕ} (ha : T.deg (T.tail d) = a) (hb : T.deg (T.head d) = b) :
    Pt T [d, T.rev d] d (base a b).1 (base a b).2.1 := by
  subst ha hb
  refine ⟨rfl, ?_, ?_, ?_⟩
  · change [T.tail d, T.head d].Nodup
    simpa using hd
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    rfl
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨⟨by simp [base], T.deg_pos _⟩, by simp [base], T.deg_pos _⟩
section Main
variable [DecidableEq D] (hC : Closes T) (hE : Exact T) (hc : IsConnected T) (hN : Counts T)
  (bud : TBud T) {tb : ℕ → Tab} (ck : Checks tb)
include hC hE hc hN bud ck
lemma finish {L : List D} {d₀ : D} {s : St} {l : List V} {H : List ℕ} {Q R : List (ℕ × ℕ)} {W : Wl} {a b : ℕ}
    {P : Finset V} (t : Pt T L d₀ s.1 s.2.1) (hL : L.map T.tail = l) (hl : s.1.length = l.length)
    (h8 : ∀ i ∈ H, i < l.length ∧ s.1.getD i 0 ≤ 8) (u0 : ((0, 0), (1, 0)) ∈ s.2.1) (ha : a ≤ 1)
    (pr : Prof T P a b) (adj : ∀ v ∈ P, ∃ i ∈ H, ∃ u, l[i]? = some u ∧ T.Adj u v) (nin : ∀ v ∈ P, v ∉ l)
    (reg : ∀ v, v ∉ l → v ∉ P → T.deg v = 6) (f : Fl T l Q R) (hQ : ∀ q ∈ Q ++ R, q.1 < l.length ∧ q.2 < l.length)
    (h : leaves (leaf tb Q R W) H (dl a b) 0 s = true) : Central T := by
  have lenL : L.length = l.length := by rw [← hL, List.length_map]
  have hH : ∀ i ∈ H, i < s.1.length := fun i hi => hl ▸ (h8 i hi).1
  have adj' : ∀ v ∈ P, ∃ i ∈ H, T.Adj (T.tail (L.getD i d₀)) v := fun v hv => by
    obtain ⟨i, hi, u, h1, h2⟩ := adj v hv
    have h3 : i < L.length := lenL ▸ (h8 i hi).1
    refine ⟨i, hi, ?_⟩
    rw [← hL, List.getElem?_map, List.getElem?_eq_getElem h3] at h1
    rw [List.getD_eq_getElem _ _ h3, show T.tail L[i] = u from Option.some.inj h1]
    exact h2
  have f' : Fc T L d₀ Q R := f.fc d₀ (hL ▸ List.prefix_rfl)
  have hQ' : ∀ q ∈ Q ++ R, q.1 < L.length ∧ q.2 < L.length := lenL ▸ hQ
  -- the end, once a point of degree 4 is hung
  have main : ∀ (P' : Finset V) (K₀ : List D) (s' : St), Pt T (L ++ K₀) d₀ s'.1 s'.2.1 → ((0, 0), (1, 0)) ∈ s'.2.1 →
      s'.1.take s.1.length = s.1 → s.1.length ≤ s'.1.length →
      Prof T P' 0 b → (∀ v ∈ P', v ∈ P) → (∀ v ∈ P', v ∉ (L ++ K₀).map T.tail) →
      (∀ v, v ∉ (L ++ K₀).map T.tail → v ∉ P' → T.deg v = 6) →
      leaves (leaf tb Q R W) H (List.replicate b 5) 0 s' = true → Central T := by
    intro P' K₀ s' t' u0' e1 e2 pr' sub nin' reg' h'
    obtain ⟨c1, c2⟩ := pr'.fives
    have g1 : ∀ i ∈ H, s'.1.getD i 0 = s.1.getD i 0 := fun i hi => by
      rw [← e1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (hH i hi)]
    obtain ⟨K, s'', k1, k2, k3⟩ := fives (F := leaf tb Q R W) (H := H) (d₀ := d₀) b P' (L ++ K₀) s' 0 c1 c2 t'
      (fun i hi => (hH i hi).trans_le e2) (fun i hi => g1 i hi ▸ (h8 i hi).2)
      (fun v hv => by
        obtain ⟨i, hi, h1⟩ := adj' v (sub v hv)
        exact ⟨i, hi, by rw [List.getD_append _ _ _ _ (lenL ▸ (h8 i hi).1)]; exact h1⟩) nin'
      (fun i hi o ho => by
        by_contra h0
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ o = 0 := by omega
        have := t'.unused (nin' _ ho)
        rw [used, List.any_eq_false] at this
        exact this _ u0' (by simp)) h'
    refine leaf_sound hC hE hc hN bud ck.ok k1 (fun u hu => ?_) (R := R) (Q := Q)
      (by rw [List.append_assoc]; exact f'.app hQ' _) k3
    rw [List.map_append, List.mem_append, not_or, k2] at hu
    exact reg' u hu.1 hu.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · refine main P [] s (by simpa using t) u0 (List.take_length) le_rfl pr (fun _ h => h) (by simpa [hL] using nin)
      (by simpa [hL] using reg) h
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [pr.c4]; norm_num : 0 < (P.filter fun v => T.deg v = 4).card)
  obtain ⟨hv, v4⟩ := Finset.mem_filter.mp hv
  obtain ⟨i, hi, h1⟩ := adj' v hv
  obtain ⟨o, ho, h2⟩ := t.place (hH i hi) h1
  have nv : v ∉ L.map T.tail := hL ▸ nin v hv
  have t' := t.hang (o := o) (hH i hi) (h2.symm ▸ nv) ho
  rw [h2, v4] at t'
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h i hi) o (List.mem_range.mpr ho)
  have un := t.unused (i := i) (o := o) (h2.symm ▸ nv)
  have b1 : Nat.ble (8 * i + o) 0 = false := by
    rw [Bool.eq_false_iff]; intro h
    have := Nat.le_of_ble_eq_true h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ o = 0 := by omega
    rw [used, List.any_eq_false] at un
    exact un _ u0 (by simp)
  rw [b1, un, Bool.false_or, Bool.false_or] at h3
  have e0 : (match List.replicate 0 4 ++ List.replicate b 5 with | [] => 0 | e :: _ => bif 4 == e then 8 * i + o else 0) = 0 := by
    cases b <;> rfl
  refine main (P.erase v) [T.rev (dart T L d₀ (i, o))] (step s i o 4) t' (List.mem_cons_of_mem _ u0)
    (by change (s.1 ++ [4]).take _ = _; rw [List.take_left]) (by change _ ≤ (s.1 ++ [4]).length; simp) (pr.e4 hv v4)
    (fun _ h => Finset.mem_of_mem_erase h) (fun u hu hu' => ?_) (fun u hu hu' => ?_) ?_
  · rw [List.map_append, List.mem_append, hL] at hu'
    rcases hu' with h | h
    · exact nin u (Finset.mem_of_mem_erase hu) h
    · exact (Finset.mem_erase.mp hu).1 ((List.mem_singleton.mp h).trans h2)
  · rw [List.map_append, List.mem_append, hL, not_or] at hu
    refine reg u hu.1 fun h => hu' (Finset.mem_erase.mpr ⟨fun e => hu.2 ?_, h⟩)
    rw [e]; exact List.mem_singleton.mpr h2.symm
  · exact e0 ▸ h3
end Main
end Enum
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Enum
/-! ## Points of degree 5 one step further out -/
/-- Hang the points one by one, those of degree 5 also on the points `Ms`, or on a new point of
degree 6 next to the first or the second neighbour. -/
def lo (F : St → Bool) (z : ℕ) : List ℕ → List ℕ → St → Bool
  | _, [], s => F s
  | Ms, d :: ds, s =>
    (([0, 1, 2] ++ (bif d == 5 then Ms else [])).all fun i => (List.range (s.1.getD i 0)).all fun o =>
      used s.2.1 i o || lo F z Ms ds (step s i o d)) &&
    (d != 5 || [1, 6, (z + 6) % 7, (z + 1) % 7].all fun p => used s.2.1 0 p || (List.range 6).all fun o =>
      used (step s 0 p 6).2.1 s.1.length o ||
        lo F z (Ms ++ [s.1.length]) ds (step (step s 0 p 6) s.1.length o d))
def qL : List (ℕ × ℕ) := [(4, 0), (4, 1), (4, 2)]
def zp (s : St) : ℕ := (s.2.1.headD ((0, 0), (0, 0))).1.2
def sLO (tb : ℕ → Tab) (W : Wl) (m : ℕ) (ds : List ℕ) : Bool :=
  node 0 7 pA qL [] (fun s => node 0 m (fun o => o == 1 || o == 6) qL [] (node 3 5 pA qL []
    (lo (leaf tb qL [] W) (zp s) [3] ds)) s) (base 7 7)
def LOk (m : ℕ) (ds : List ℕ) : Prop := (m = 6 ∧ (ds = [5, 5] ∨ ds = [4])) ∨ (m = 5 ∧ ds = [5]) ∨ (m = 4 ∧ ds = [])
variable {V D : Type*} {T : DartTriangulation V D}
lemma lo_sound {F : St → Bool} {z : ℕ} (_ : z < 7) {d₀ : D} (B : ℕ → D) :
    ∀ (l : List V) (L : List D) (s : St) (Ms : List ℕ), Pt T L d₀ s.1 s.2.1 → 4 ≤ s.1.length →
    (∀ i < 4, L.getD i d₀ = B i) → s.1.getD 0 0 = 7 → 3 ∈ Ms → (∀ i ∈ Ms, i < s.1.length) →
    (∀ u ∈ L.map T.tail, T.deg u = 6 → ∃ i ∈ Ms, T.tail (L.getD i d₀) = u) →
    l.Nodup → (∀ v ∈ l, v ∉ L.map T.tail) → (∀ v ∈ l, T.deg v < 6) →
    (∀ v ∈ l, (∃ i < 3, T.Adj (T.tail (B i)) v) ∨ T.deg v = 5 ∧ (T.Adj (T.tail (B 3)) v ∨
      ∃ m, T.deg m = 6 ∧ T.Adj m v ∧ ∃ p ∈ [1, 6, (z + 6) % 7, (z + 1) % 7], T.head ((T.vrot ^[p]) (B 0)) = m)) →
    lo F z Ms (l.map T.deg) s = true →
    ∃ (K : List D) (s' : St), Pt T (L ++ K) d₀ s'.1 s'.2.1 ∧ (∀ v ∈ l, v ∈ K.map T.tail) ∧ F s' = true := by
  intro l
  induction l with
  | nil => intro L s Ms t _ _ _ _ _ _ _ _ _ _ h; exact ⟨[], s, by simpa using t, by simp, h⟩
  | cons v l ih =>
    intro L s Ms t h4 hB h7 h3 hM six nd nin sm cov h
    have nv := nin v (by simp)
    have h' := h
    simp only [List.map_cons, lo, Bool.and_eq_true] at h'
    obtain ⟨g1, g2⟩ := h'
    have low : ∀ (K : List D) i, i < s.1.length → (L ++ K).getD i d₀ = L.getD i d₀ := fun K i hi =>
      List.getD_append _ _ _ _ (t.len ▸ hi)
    -- hang on an old point
    have old : ∀ i, i < s.1.length → i ∈ [0, 1, 2] ++ (bif T.deg v == 5 then Ms else []) → T.Adj (T.tail (L.getD i d₀)) v →
        ∃ (K : List D) (s' : St), Pt T (L ++ K) d₀ s'.1 s'.2.1 ∧ (∀ u ∈ v :: l, u ∈ K.map T.tail) ∧ F s' = true := by
      intro i hi him ha
      obtain ⟨o, ho, h1⟩ := t.place hi ha
      have nv' : T.head (dart T L d₀ (i, o)) ∉ L.map T.tail := h1.symm ▸ nv
      have t' := t.hang hi nv' ho
      rw [h1] at t'
      have g := List.all_eq_true.mp (List.all_eq_true.mp g1 i him) o (List.mem_range.mpr ho)
      rw [t.unused nv', Bool.false_or] at g
      have e1 : (L ++ [T.rev (dart T L d₀ (i, o))]).map T.tail = L.map T.tail ++ [v] := by
        rw [List.map_append]; exact congrArg (fun x => L.map T.tail ++ [x]) h1
      obtain ⟨K, s', k1, k2, k3⟩ := ih (L ++ [T.rev (dart T L d₀ (i, o))]) (step s i o (T.deg v)) Ms t'
        (by change 4 ≤ (s.1 ++ [_]).length; simp; omega)
        (fun j hj => (low _ j (by omega)).trans (hB j hj))
        (by change (s.1 ++ [_]).getD 0 0 = 7; rw [List.getD_append _ _ _ _ (by omega)]; exact h7) h3
        (fun j hj => by change j < (s.1 ++ [_]).length; have := hM j hj; simp; omega)
        (fun u hu u6 => by
          rw [e1, List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · obtain ⟨j, hj, h⟩ := six u hu u6
            exact ⟨j, hj, by rw [low _ j (hM j hj)]; exact h⟩
          · have := sm u (by simp); omega)
        (List.nodup_cons.mp nd).2
        (fun u hu => by
          rw [e1, List.mem_append, List.mem_singleton, not_or]
          exact ⟨nin u (List.mem_cons_of_mem _ hu), fun h => (List.nodup_cons.mp nd).1 (h ▸ hu)⟩)
        (fun u hu => sm u (List.mem_cons_of_mem _ hu)) (fun u hu => cov u (List.mem_cons_of_mem _ hu)) g
      refine ⟨_ :: K, s', by simpa using k1, fun u hu => ?_, k3⟩
      rw [List.map_cons, List.mem_cons]
      rcases List.mem_cons.mp hu with rfl | hu
      exacts [Or.inl h1.symm, Or.inr (k2 u hu)]
    rcases cov v (by simp) with ⟨i, hi, ha⟩ | ⟨v5, ha | ⟨m, m6, mv, p, hp, hm⟩⟩
    · refine old i (by omega) (List.mem_append_left _ ?_) (by rw [hB i (by omega)]; exact ha)
      interval_cases i <;> simp
    · exact old 3 (by omega) (List.mem_append_right _ (by rw [v5]; exact h3)) (by rw [hB 3 (by omega)]; exact ha)
    by_cases mt : m ∈ L.map T.tail
    · obtain ⟨j, hj, h⟩ := six m mt m6
      exact old j (hM j hj) (List.mem_append_right _ (by rw [v5]; exact hj)) (by rw [h]; exact mv)
    -- a new point of degree 6
    have p7 : p < 7 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      omega
    have hm : T.head (dart T L d₀ (0, p)) = m := by
      change T.head ((T.vrot ^[p]) (L.getD 0 d₀)) = m
      rw [hB 0 (by omega)]; exact hm
    have nm' : T.head (dart T L d₀ (0, p)) ∉ L.map T.tail := hm.symm ▸ mt
    have t1 := t.hang (by omega) nm' (by rw [h7]; exact p7)
    rw [hm, m6] at t1
    have e1 : (L ++ [T.rev (dart T L d₀ (0, p))]).map T.tail = L.map T.tail ++ [m] := by
      rw [List.map_append]; exact congrArg (fun x => L.map T.tail ++ [x]) hm
    have nv1 : v ∉ (L ++ [T.rev (dart T L d₀ (0, p))]).map T.tail := by
      rw [e1, List.mem_append, List.mem_singleton, not_or]
      exact ⟨nv, fun h => by rw [h] at v5; omega⟩
    have t1' : Pt T (L ++ [T.rev (dart T L d₀ (0, p))]) d₀ (step s 0 p 6).1 (step s 0 p 6).2.1 := t1
    have ln : (step s 0 p 6).1.length = s.1.length + 1 := by change (s.1 ++ [6]).length = _; simp
    have gn : (step s 0 p 6).1.getD s.1.length 0 = 6 := by
      change (s.1 ++ [6]).getD _ 0 = 6
      rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
    have tn : T.tail ((L ++ [T.rev (dart T L d₀ (0, p))]).getD s.1.length d₀) = m := by
      rw [List.getD_append_right _ _ _ _ t.len.ge, t.len, Nat.sub_self]; exact hm
    obtain ⟨o, ho, h1⟩ := t1'.place (i := s.1.length) (by omega) (u := v) (by rw [tn]; exact mv)
    have nv2 := h1.symm ▸ nv1
    have t2 := t1'.hang (by omega) nv2 ho
    rw [h1] at t2
    rw [gn] at ho
    have b5 : (T.deg v != 5) = false := by rw [v5]; rfl
    rw [b5, Bool.false_or] at g2
    have g := List.all_eq_true.mp g2 p hp
    rw [t.unused nm', Bool.false_or] at g
    replace g := List.all_eq_true.mp g o (List.mem_range.mpr ho)
    rw [t1'.unused nv2, Bool.false_or] at g
    set L1 := L ++ [T.rev (dart T L d₀ (0, p))] with hL1
    have e2 : (L1 ++ [T.rev (dart T L1 d₀ (s.1.length, o))]).map T.tail = L.map T.tail ++ [m] ++ [v] := by
      rw [List.map_append, e1]; exact congrArg (fun x => L.map T.tail ++ [m] ++ [x]) h1
    have low2 : ∀ j < s.1.length, (L1 ++ [T.rev (dart T L1 d₀ (s.1.length, o))]).getD j d₀ = L.getD j d₀ := fun j hj => by
      rw [hL1, List.append_assoc]; exact low _ j hj
    have len2 : (step (step s 0 p 6) s.1.length o (T.deg v)).1.length = s.1.length + 2 := by
      change ((s.1 ++ [6]) ++ [_]).length = _; simp
    obtain ⟨K, s', k1, k2, k3⟩ := ih (L1 ++ [T.rev (dart T L1 d₀ (s.1.length, o))])
      (step (step s 0 p 6) s.1.length o (T.deg v)) (Ms ++ [s.1.length]) t2 (by omega)
      (fun j hj => (low2 j (by omega)).trans (hB j hj))
      (by change ((s.1 ++ [6]) ++ [_]).getD 0 0 = 7
          rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]; exact h7)
      (List.mem_append_left _ h3)
      (fun j hj => by
        rcases List.mem_append.mp hj with hj | hj
        · have := hM j hj; omega
        · rw [List.mem_singleton.mp hj]; omega)
      (fun u hu u6 => by
        rw [e2, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton] at hu
        rcases hu with (hu | rfl) | rfl
        · obtain ⟨j, hj, h⟩ := six u hu u6
          exact ⟨j, List.mem_append_left _ hj, by rw [low2 j (hM j hj)]; exact h⟩
        · refine ⟨s.1.length, by simp, ?_⟩
          rw [List.getD_append _ _ _ _ (by rw [← t1'.len]; omega)]; exact tn
        · omega)
      (List.nodup_cons.mp nd).2
      (fun u hu => by
        rw [e2, List.mem_append, List.mem_append, List.mem_singleton, List.mem_singleton, not_or, not_or]
        have := sm u (List.mem_cons_of_mem _ hu)
        exact ⟨⟨nin u (List.mem_cons_of_mem _ hu), fun h => by rw [h] at this; omega⟩,
          fun h => (List.nodup_cons.mp nd).1 (h ▸ hu)⟩)
      (fun u hu => sm u (List.mem_cons_of_mem _ hu)) (fun u hu => cov u (List.mem_cons_of_mem _ hu)) g
    refine ⟨T.rev (dart T L d₀ (0, p)) :: T.rev (dart T L1 d₀ (s.1.length, o)) :: K, s', ?_, fun u hu => ?_, k3⟩
    · rw [hL1] at k1 ⊢; simpa using k1
    rw [List.map_cons, List.mem_cons, List.map_cons, List.mem_cons]
    rcases List.mem_cons.mp hu with rfl | hu
    exacts [Or.inr (Or.inl h1.symm), Or.inr (Or.inr (k2 u hu))]
/-! ## Three points of degree 7 -/
structure Cfg [DecidableEq V] (T : DartTriangulation V D) (X Y Z : V) (P : Finset V) (a b : ℕ) : Prop where
  nl : ∀ {u v}, T.Adj u v → u ≠ v
  par : ∀ {d e : D}, T.tail d = T.tail e → T.head d = T.head e → d = e
  tri : ∀ (d : D) (w : V), T.Adj (T.tail d) w → T.Adj (T.head d) w →
    w = T.head (T.vrot d) ∨ w = T.head (T.vrot.symm d)
  xy : X ≠ Y
  xz : X ≠ Z
  yz : Y ≠ Z
  x7 : T.deg X = 7
  y7 : T.deg Y = 7
  z7 : T.deg Z = 7
  reg : ∀ v, v ≠ X → v ≠ Y → v ≠ Z → v ∉ P → T.deg v = 6
  pr : Prof T P a b
  ok : Ok1 6 a b
/-- The next place, or the one before. -/
lemma Pt.nextTo {L : List D} {d₀ : D} {dg : List ℕ} {E : Ed} (t : Pt T L d₀ dg E)
    (par : ∀ {d e : D}, T.tail d = T.tail e → T.head d = T.head e → d = e)
    (tri : ∀ (d : D) (w : V), T.Adj (T.tail d) w → T.Adj (T.head d) w →
      w = T.head (T.vrot d) ∨ w = T.head (T.vrot.symm d)) {i p o : ℕ} (hi : i < dg.length)
    (hp : p < dg.getD i 0) (ho : o < dg.getD i 0) (h : T.Adj (T.head (dart T L d₀ (i, p))) (T.head (dart T L d₀ (i, o)))) :
    o = (p + 1) % dg.getD i 0 ∨ p = (o + 1) % dg.getD i 0 := by
  have tl : ∀ x, T.tail (dart T L d₀ (i, x)) = T.tail (L.getD i d₀) := fun x => tail_dart _ _ _
  have m : ∀ x, (x + 1) % dg.getD i 0 < dg.getD i 0 := fun x => Nat.mod_lt _ (t.pos hi)
  rcases tri (dart T L d₀ (i, p)) _ ⟨dart T L d₀ (i, o), (tl o).trans (tl p).symm, rfl⟩ h with h | h
  · left
    have h1 := par (((tl o).trans (tl p).symm).trans (T.tail_vrot _).symm) h
    have h2 := t.rot hi p 1
    exact congrArg Prod.snd (t.dinj (p := (i, o)) (q := (i, (p + 1) % dg.getD i 0)) ⟨hi, ho⟩ ⟨hi, m p⟩ (h1.trans h2.symm))
  · right
    have e0 : T.tail (T.vrot.symm (dart T L d₀ (i, p))) = T.tail (dart T L d₀ (i, p)) := by
      have := T.tail_vrot (T.vrot.symm (dart T L d₀ (i, p)))
      rw [Equiv.apply_symm_apply] at this; exact this.symm
    have h1 := par (((tl o).trans (tl p).symm).trans e0.symm) h
    have h2 := t.rot hi o 1
    refine congrArg Prod.snd (t.dinj (p := (i, p)) (q := (i, (o + 1) % dg.getD i 0)) ⟨hi, hp⟩ ⟨hi, m o⟩ (Eq.trans ?_ h2.symm))
    change _ = T.vrot _
    rw [h1, Equiv.apply_symm_apply]
/-- The same place, from the same end. -/
lemma Pt.same {L : List D} {d₀ : D} {dg : List ℕ} {E : Ed} (t : Pt T L d₀ dg E)
    (par : ∀ {d e : D}, T.tail d = T.tail e → T.head d = T.head e → d = e) {i p o : ℕ} (hi : i < dg.length)
    (hp : p < dg.getD i 0) (ho : o < dg.getD i 0) (h : T.head (dart T L d₀ (i, p)) = T.head (dart T L d₀ (i, o))) :
    p = o := by
  have tl : ∀ x, T.tail (dart T L d₀ (i, x)) = T.tail (L.getD i d₀) := fun x => tail_dart _ _ _
  exact congrArg Prod.snd (t.dinj (p := (i, p)) (q := (i, o)) ⟨hi, hp⟩ ⟨hi, ho⟩ (par ((tl p).trans (tl o).symm) h))
lemma grow {L : List D} {d₀ : D} {s : St} {l0 l : List V} (t : Pt T L d₀ s.1 s.2.1) (hL : L.map T.tail = l0)
    {i d : ℕ} {pl Q R k} (h : node i d pl Q R k s = true) {u p : V} (hi : l0[i]? = some p) (hl : l0 ++ [u] <+: l)
    (hu : u ∉ l0) (hd : T.deg u = d) (ha : T.Adj p u)
    (hp : ∀ o < s.1.getD i 0, T.head (dart T L d₀ (i, o)) = u → pl o = true) (f : Fl T l Q R) :
    ∃ (r : D) (s' : St), T.tail r = u ∧ T.head r = p ∧ Pt T (L ++ [r]) d₀ s'.1 s'.2.1 ∧
      (L ++ [r]).map T.tail = l0 ++ [u] ∧ s'.1 = s.1 ++ [d] ∧ k s' = true ∧
      ∃ o < s.1.getD i 0, T.head (dart T L d₀ (i, o)) = u ∧ s' = step s i o d := by
  subst hL
  have hi1 : i < L.length := by
    have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
  have e : T.tail (L.getD i d₀) = p := by
    rw [List.getElem?_map, List.getElem?_eq_getElem hi1] at hi
    rw [List.getD_eq_getElem _ _ hi1]; exact Option.some.inj hi
  have e2 : ∀ r : D, T.tail r = u → (L ++ [r]).map T.tail = L.map T.tail ++ [u] := fun r hr => by
    rw [List.map_append, ← hr]; rfl
  obtain ⟨r, s', a1, a2, a3, a4, a5, a6⟩ := node_sound t (t.len ▸ hi1) h hu hd (e.symm ▸ ha) hp
    fun r hr => f.fc d₀ ((e2 r hr).symm ▸ hl)
  exact ⟨r, s', a1, a2.trans e, a3, e2 r a1, a4, a5, a6⟩
end Enum
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Enum
variable {V D : Type*} [DecidableEq V] {T : DartTriangulation V D} {X Y Z : V} {P : Finset V} {a b : ℕ}
namespace Cfg
lemma perm (c : Cfg T X Y Z P a b) : Cfg T Y Z X P a b :=
  ⟨c.nl, c.par, c.tri, c.yz, c.xy.symm, c.xz.symm, c.y7, c.z7, c.x7, fun v h1 h2 h3 => c.reg v h3 h1 h2, c.pr, c.ok⟩
lemma swap (c : Cfg T X Y Z P a b) : Cfg T Y X Z P a b :=
  ⟨c.nl, c.par, c.tri, c.xy.symm, c.yz, c.xz, c.y7, c.x7, c.z7, fun v h1 h2 h3 => c.reg v h2 h1 h3, c.pr, c.ok⟩
lemma ha (c : Cfg T X Y Z P a b) : a ≤ 1 := by have := c.ok; unfold Ok1 at this; omega
lemma n7 (c : Cfg T X Y Z P a b) {v : V} (hv : v ∈ P) : T.deg v < 6 := by have := c.pr.d v hv; omega
lemma out (c : Cfg T X Y Z P a b) {v : V} (hv : v ∈ P ∨ T.deg v = 6) : v ≠ X ∧ v ≠ Y ∧ v ≠ Z := by
  have h : T.deg v < 7 := by
    rcases hv with h | h
    · have := c.n7 h; omega
    · omega
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := c.x7; omega
  · have := c.y7; omega
  · have := c.z7; omega
lemma or6 (c : Cfg T X Y Z P a b) {v : V} (h1 : v ≠ X) (h2 : v ≠ Y) (h3 : v ≠ Z) : v ∈ P ∨ T.deg v = 6 := by
  by_cases h : v ∈ P
  exacts [Or.inl h, Or.inr (c.reg v h1 h2 h3 h)]
lemma small (c : Cfg T X Y Z P a b) {v : V} (h : T.deg v < 6) : v ∈ P := by
  by_contra h'
  have h1 : v ≠ X := by rintro rfl; have := c.x7; omega
  have h2 : v ≠ Y := by rintro rfl; have := c.y7; omega
  have h3 : v ≠ Z := by rintro rfl; have := c.z7; omega
  have := c.reg v h1 h2 h3 h'; omega
/-- Between two far points: a common neighbour of degree 6 which sees them at two or three places. -/
lemma via (_ : Cfg T X Y Z P a b) {A B w : V} (ne : A ≠ B) (hAB : ¬ T.Adj A B) (h1 : T.Adj A w) (h2 : T.Adj w B)
    (h6 : ∀ w, T.Adj A w → T.Adj w B → T.deg w = 6) :
    ∃ e : D, T.deg (T.tail e) = 6 ∧ T.head e = A ∧
      (T.head ((T.vrot ^[2]) e) = B ∨ T.head ((T.vrot ^[3]) e) = B) := by
  obtain ⟨d, rfl, rfl⟩ := h1
  have w6 : T.deg (T.head d) = 6 := h6 _ ⟨d, rfl, rfl⟩ h2
  have hh : ∀ x : D, T.head (T.rev x) = T.tail x := fun x => by change T.tail (T.rev (T.rev x)) = _; rw [T.rev_rev]
  have hv : ∀ x : D, T.head (T.vrot x) = T.tail (T.fnext (T.fnext x)) := fun x => by
    rw [T.vrot_apply, hh, T.fnext_symm_eq]
  have hf : ∀ x : D, T.head (T.fnext x) = T.head (T.vrot x) := fun x => by
    rw [hv]; exact (T.tail_fnext _).symm
  have nb : ∀ x : D, T.Adj (T.head x) (T.head (T.vrot x)) := fun x => ⟨T.fnext x, T.tail_fnext x, hf x⟩
  have te : T.tail (T.rev d) = T.head d := rfl
  have per : (T.vrot ^[6]) (T.rev d) = T.rev d := by
    have := vrot_mod T (T.rev d) 6
    rw [te, w6] at this; exact this.symm
  obtain ⟨g, g1, g2⟩ := h2
  obtain ⟨o, ho, h3⟩ := exists_iter T (d := T.rev d) (e := g) (te.trans g1.symm)
  rw [te, w6] at ho
  subst h3
  have h0 := hh d
  interval_cases o
  · exact (ne (h0.symm.trans g2)).elim
  · exact (hAB (by have := nb (T.rev d); rw [h0] at this; exact g2 ▸ this)).elim
  · exact ⟨T.rev d, by rw [te, w6], h0, Or.inl g2⟩
  · exact ⟨T.rev d, by rw [te, w6], h0, Or.inr g2⟩
  · set x := (T.vrot ^[4]) (T.rev d) with hx
    have y0 : T.vrot (T.vrot x) = T.rev d := by
      rw [hx, ← Function.iterate_succ_apply' T.vrot, ← Function.iterate_succ_apply' T.vrot]; exact per
    have y1 : T.tail (T.fnext (T.vrot x)) = T.head (T.vrot x) := T.tail_fnext _
    have y2 : T.head (T.fnext (T.vrot x)) = T.tail d := by rw [hf, y0, h0]
    have y3 : T.head ((T.vrot ^[2]) (T.fnext (T.vrot x))) = B := by
      change T.head (T.vrot (T.vrot (T.fnext (T.vrot x)))) = B
      have e1 : T.vrot (T.fnext (T.vrot x)) = T.fnext (T.fnext x) := by
        rw [T.vrot_apply (T.fnext _), Equiv.symm_apply_apply, T.vrot_apply, T.rev_rev, T.fnext_symm_eq]
      rw [e1, hv, T.fnext_cube (T.fnext x)]
      exact (T.tail_fnext x).trans g2
    refine ⟨T.fnext (T.vrot x), h6 _ (T.adj_symm ⟨_, rfl, y2⟩) ⟨_, ?_, y3⟩, y2, Or.inl y3⟩
    exact T.tail_vrot_iterate _ _
  · exfalso
    refine hAB (T.adj_symm ?_)
    have := nb ((T.vrot ^[5]) (T.rev d))
    rw [g2, ← Function.iterate_succ_apply' T.vrot, per, h0] at this
    exact this
end Cfg
/-- No common neighbour of small degree. -/
def NC (T : DartTriangulation V D) (A B : V) : Prop := ∀ v, T.deg v < 6 → T.Adj A v → ¬ T.Adj B v
/-- `w` sees `A` and `B` at two or three places if it has degree 6. -/
def See (T : DartTriangulation V D) (w A B : V) : Prop := T.deg w = 6 → ∃ e : D, T.tail e = w ∧ T.head e = A ∧
  (T.head ((T.vrot ^[2]) e) = B ∨ T.head ((T.vrot ^[3]) e) = B)
omit [DecidableEq V] in
lemma fl_of {l : List V} {Q R : List (ℕ × ℕ)}
    (hq : ∀ q ∈ Q, ∃ u w, l[q.1]? = some u ∧ l[q.2]? = some w ∧ ¬ T.Adj u w)
    (hr : ∀ q ∈ R, ∃ u w, l[q.1]? = some u ∧ l[q.2]? = some w ∧ NC T u w) : Fl T l Q R := by
  refine ⟨fun q h u w h1 h2 => ?_, fun q h u w h1 h2 => ?_⟩
  · obtain ⟨u', w', a1, a2, a3⟩ := hq q h
    rw [a1] at h1; rw [a2] at h2; cases h1; cases h2; exact a3
  · obtain ⟨u', w', a1, a2, a3⟩ := hr q h
    rw [a1] at h1; rw [a2] at h2; cases h1; cases h2; exact a3
omit [DecidableEq V] in
lemma pT_ok {L : List D} {d₀ : D} {dg : List ℕ} {E : Ed} (t : Pt T L d₀ dg E)
    (par : ∀ {d e : D}, T.tail d = T.tail e → T.head d = T.head e → d = e) {i : ℕ} (hi : i < dg.length)
    {w A B : V} (h1 : T.tail (L.getD i d₀) = w) (h2 : T.head (L.getD i d₀) = A) (s : See T w A B) :
    ∀ o < dg.getD i 0, T.head (dart T L d₀ (i, o)) = B → pT (T.deg w) o = true := by
  intro o ho h
  by_cases h6 : T.deg w = 6
  swap
  · simp [pT, h6]
  obtain ⟨e, e1, e2, e3⟩ := s h6
  obtain rfl := par (h1.trans e1.symm) (h2.trans e2.symm)
  have d6 : dg.getD i 0 = 6 := by rw [← t.degv hi, h1, h6]
  rcases e3 with e3 | e3
  · obtain rfl := t.same par hi (p := 2) (by omega) ho (e3.trans h.symm)
    simp [pT]
  · obtain rfl := t.same par hi (p := 3) (by omega) ho (e3.trans h.symm)
    simp [pT]
section Main
variable [DecidableEq D] (hC : Closes T) (hE : Exact T) (hc : IsConnected T) (hN : Counts T)
  (bud : TBud T) {tb : ℕ → Tab} (ck : Checks tb)
include hC hE hc hN bud ck
lemma shape_aa (c : Cfg T X Y Z P a b) (h1 : T.Adj Y X) (h2 : T.Adj Y Z)
    (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) : Central T := by
  obtain ⟨d, rfl, rfl⟩ := h1
  have t := base_pt d (c.nl ⟨d, rfl, rfl⟩) c.y7 c.x7
  obtain ⟨W, hW⟩ := ck.aa a b c.ok
  have f : Fl T [T.tail d, T.head d, Z] [] [] := fl_of (by simp) (by simp)
  obtain ⟨r, s', a1, a2, t1, l1, g1, k1, o, ho, b1, b2⟩ := grow t (l0 := [T.tail d, T.head d]) rfl hW
    (i := 0) (p := T.tail d) (u := Z) rfl ⟨[], rfl⟩ (by simp [c.yz.symm, c.xz.symm]) c.z7 h2 (fun _ _ _ => rfl) f
  refine finish hC hE hc hN bud ck t1 l1 (by rw [g1]; rfl) (fun i hi => ?_)
    (by rw [b2]; exact List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) c.ha c.pr (fun v hv => ?_) (fun v hv => ?_)
    (fun v hv hv' => ?_) f (by simp) k1
  · rw [g1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [base]
  · rcases hg v hv with h | h | h
    exacts [⟨1, by simp, _, rfl, h⟩, ⟨0, by simp, _, rfl, h⟩, ⟨2, by simp, _, rfl, h⟩]
  · have := c.out (Or.inl hv); simp [this.1, this.2.1, this.2.2]
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    exact c.reg v hv.2.1 hv.1 hv.2.2 hv'
lemma core_aw (c : Cfg T X Y Z P a b) (h1 : T.Adj Y X) (n1 : ¬ T.Adj Y Z) (n2 : ¬ T.Adj X Z) {w : V}
    (hw : w ∈ P ∨ T.deg w = 6) (w1 : T.Adj Y w) (w2 : T.Adj w Z)
    (r6 : T.deg w = 6 → NC T Y Z ∧ NC T X Z) (se : See T w Y Z)
    (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) : Central T := by
  obtain ⟨d, rfl, rfl⟩ := h1
  have t := base_pt d (c.nl ⟨d, rfl, rfl⟩) c.y7 c.x7
  obtain ⟨a', b', ok', pr'⟩ := c.pr.conn c.ok hw
  obtain ⟨W, hW⟩ := ck.aw _ a' b' ok'
  have ow := c.out hw
  have f : Fl T [T.tail d, T.head d, w, Z] qW (rT (T.deg w) qW) := by
    refine fl_of (fun q hq => ?_) (fun q hq => ?_)
    · simp only [qW, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [⟨_, _, rfl, rfl, n1⟩, ⟨_, _, rfl, rfl, n2⟩]
    · by_cases h6 : T.deg w = 6
      · rw [rT, if_pos h6] at hq
        simp only [qW, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        exacts [⟨_, _, rfl, rfl, (r6 h6).1⟩, ⟨_, _, rfl, rfl, (r6 h6).2⟩]
      · rw [rT, if_neg h6] at hq; cases hq
  obtain ⟨r, s', a1, a2, t1, l1, g1, k1, o, ho, b1, b2⟩ := grow t (l0 := [T.tail d, T.head d]) rfl hW
    (i := 0) (p := T.tail d) (u := w) rfl ⟨[Z], rfl⟩ (by simp [ow.1, ow.2.1]) rfl w1 (fun _ _ _ => rfl) f
  obtain ⟨r', s2, a1', a2', t2, l2, g2, k2, o', ho', b1', b2'⟩ := grow t1 l1 k1
    (i := 2) (p := w) (u := Z) rfl ⟨[], rfl⟩ (by simp [c.yz.symm, c.xz.symm, ow.2.2.symm]) c.z7 w2
    (pT_ok t1 c.par (by rw [g1]; simp [base]) a1 a2 se) f
  refine finish hC hE hc hN bud ck t2 l2 (by rw [g2, g1]; rfl) (fun i hi => ?_)
    (by rw [b2', b2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    (by unfold Ok1 at ok'; omega) pr' (fun v hv => ?_) (fun v hv => ?_) (fun v hv hv' => ?_) f ?_ k2
  · rw [g2, g1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [base]
  · rcases hg v (Finset.mem_of_mem_erase hv) with h | h | h
    exacts [⟨1, by simp, _, rfl, h⟩, ⟨0, by simp, _, rfl, h⟩, ⟨3, by simp, _, rfl, h⟩]
  · have := c.out (Or.inl (Finset.mem_of_mem_erase hv)); simp [this.1, this.2.1, this.2.2, (Finset.mem_erase.mp hv).1]
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    exact c.reg v hv.2.1 hv.1 hv.2.2.2 fun h => hv' (Finset.mem_erase.mpr ⟨hv.2.2.1, h⟩)
  · intro q hq
    have : q ∈ qW := by
      rcases List.mem_append.mp hq with h | h
      · exact h
      · unfold rT at h; split_ifs at h with h6
        · exact h
        · cases h
    simp only [qW, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl <;> simp
lemma core_hub (c : Cfg T X Y Z P a b) (n1 : ¬ T.Adj X Y) (n2 : ¬ T.Adj X Z) (n3 : ¬ T.Adj Y Z) {u : V}
    (hu : u ∈ P ∨ T.deg u = 6) (u1 : T.Adj u X) (u2 : T.Adj u Y) (u3 : T.Adj u Z)
    (r6 : T.deg u = 6 → NC T X Y ∧ NC T X Z ∧ NC T Y Z)
    (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) : Central T := by
  obtain ⟨d, rfl, rfl⟩ := u1
  have t := base_pt d (c.nl ⟨d, rfl, rfl⟩) rfl c.x7
  obtain ⟨a', b', ok', pr'⟩ := c.pr.conn c.ok hu
  obtain ⟨W, hW⟩ := ck.hu _ a' b' ok'
  have ow := c.out hu
  have f : Fl T [T.tail d, T.head d, Y, Z] qH (rT (T.deg (T.tail d)) qH) := by
    refine fl_of (fun q hq => ?_) (fun q hq => ?_)
    · simp only [qH, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [⟨_, _, rfl, rfl, n1⟩, ⟨_, _, rfl, rfl, n2⟩, ⟨_, _, rfl, rfl, n3⟩]
    · by_cases h6 : T.deg (T.tail d) = 6
      · rw [rT, if_pos h6] at hq
        simp only [qH, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        exacts [⟨_, _, rfl, rfl, (r6 h6).1⟩, ⟨_, _, rfl, rfl, (r6 h6).2.1⟩, ⟨_, _, rfl, rfl, (r6 h6).2.2⟩]
      · rw [rT, if_neg h6] at hq; cases hq
  obtain ⟨r, s', a1, a2, t1, l1, g1, k1, o, ho, b1, b2⟩ := grow t (l0 := [T.tail d, T.head d]) rfl hW
    (i := 0) (p := T.tail d) (u := Y) rfl ⟨[Z], rfl⟩ (by simp [ow.2.1.symm, c.xy.symm]) c.y7 u2 (fun _ _ _ => rfl) f
  obtain ⟨r', s2, a1', a2', t2, l2, g2, k2, o', ho', b1', b2'⟩ := grow t1 l1 k1
    (i := 0) (p := T.tail d) (u := Z) rfl ⟨[], rfl⟩ (by simp [c.yz.symm, c.xz.symm, ow.2.2.symm]) c.z7 u3
    (fun _ _ _ => rfl) f
  refine finish hC hE hc hN bud ck t2 l2 (by rw [g2, g1]; rfl) (fun i hi => ?_)
    (by rw [b2', b2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))
    (by unfold Ok1 at ok'; omega) pr' (fun v hv => ?_) (fun v hv => ?_) (fun v hv hv' => ?_) f ?_ k2
  · rw [g2, g1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [base]
  · rcases hg v (Finset.mem_of_mem_erase hv) with h | h | h
    exacts [⟨1, by simp, _, rfl, h⟩, ⟨2, by simp, _, rfl, h⟩, ⟨3, by simp, _, rfl, h⟩]
  · have := c.out (Or.inl (Finset.mem_of_mem_erase hv)); simp [this.1, this.2.1, this.2.2, (Finset.mem_erase.mp hv).1]
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    exact c.reg v hv.2.1 hv.2.2.1 hv.2.2.2 fun h => hv' (Finset.mem_erase.mpr ⟨hv.1, h⟩)
  · intro q hq
    have : q ∈ qH := by
      rcases List.mem_append.mp hq with h | h
      · exact h
      · unfold rT at h; split_ifs at h with h6
        · exact h
        · cases h
    simp only [qH, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> simp
set_option maxHeartbeats 1200000 in
lemma core_ww (c : Cfg T X Y Z P a b) (n1 : ¬ T.Adj X Y) (n2 : ¬ T.Adj X Z) (n3 : ¬ T.Adj Y Z) {u w : V}
    (hu : u ∈ P ∨ T.deg u = 6) (hw : w ∈ P ∨ T.deg w = 6) (uw : u ≠ w) (u66 : T.deg u = 6 → T.deg w = 6)
    (u1 : T.Adj Y u) (u2 : T.Adj u X) (w1 : T.Adj Y w) (w2 : T.Adj w Z)
    (ru : T.deg u = 6 → NC T Y X) (rw' : T.deg w = 6 → NC T Y Z ∧ NC T X Z) (su : See T u Y X) (sw : See T w Y Z)
    (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) : Central T := by
  obtain ⟨d, rfl, rfl⟩ := u1
  have t := base_pt d (c.nl ⟨d, rfl, rfl⟩) c.y7 rfl
  obtain ⟨a1, b1, ok1, pr1⟩ := c.pr.conn c.ok hu
  have hw' : w ∈ P.erase (T.head d) ∨ T.deg w = 6 := hw.imp_left fun h => Finset.mem_erase.mpr ⟨uw.symm, h⟩
  obtain ⟨a', b', ok2, pr'⟩ : ∃ a' b', Ok2 (T.deg (T.head d)) (T.deg w) a' b' ∧ Prof T ((P.erase (T.head d)).erase w) a' b' := by
    rcases hw' with h | h
    · have hu5 : T.deg (T.head d) ≠ 6 := fun h6 => by
        have := c.n7 (Finset.mem_of_mem_erase h); have := u66 h6; omega
      rcases pr1.d w h with h4 | h5
      · have := pr1.pos4 h h4
        rcases ok1 with ⟨u0, -⟩ | ⟨u0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u0, rfl, rfl⟩
        · exact (hu5 u0).elim
        · omega
        · exact ⟨_, _, Or.inr (Or.inr (Or.inr (Or.inl ⟨u0, h4, rfl, rfl⟩))), pr1.e4 h h4⟩
        · omega
      · have := pr1.pos5 h h5
        rcases ok1 with ⟨u0, -⟩ | ⟨u0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨u0, rfl, rfl⟩
        · exact (hu5 u0).elim
        · exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨u0, h5, rfl, rfl⟩)), pr1.e5 h h5⟩
        · omega
        · exact ⟨_, _, Or.inr (Or.inr (Or.inr (Or.inr ⟨u0, h5, rfl, rfl⟩))), pr1.e5 h h5⟩
    · have hn : w ∉ P.erase (T.head d) := fun h' => by have := c.n7 (Finset.mem_of_mem_erase h'); omega
      refine ⟨a1, b1, ?_, by rw [Finset.erase_eq_of_notMem hn]; exact pr1⟩
      by_cases h6 : T.deg (T.head d) = 6
      · exact Or.inl ⟨h6, by rw [h]; rw [h6] at ok1; exact ok1, h⟩
      · exact Or.inr (Or.inl ⟨h6, h, ok1⟩)
  obtain ⟨W, hW⟩ := ck.ww _ _ a' b' ok2
  have ou := c.out hu
  have ow := c.out hw
  have rsub : ∀ q ∈ rV (T.deg (T.head d)) (T.deg w), q ∈ qV := by
    intro q hq
    unfold rV rT at hq
    split_ifs at hq
    · exact hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> decide
    · cases hq
  have f : Fl T [T.tail d, T.head d, X, w, Z] qV (rV (T.deg (T.head d)) (T.deg w)) := by
    refine fl_of (fun q hq => ?_) (fun q hq => ?_)
    · simp only [qV, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [⟨_, _, rfl, rfl, fun h => n1 (T.adj_symm h)⟩, ⟨_, _, rfl, rfl, n3⟩, ⟨_, _, rfl, rfl, n2⟩]
    · by_cases h6 : T.deg (T.head d) = 6
      · rw [rV, if_pos h6] at hq
        simp only [qV, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        exacts [⟨_, _, rfl, rfl, ru h6⟩, ⟨_, _, rfl, rfl, (rw' (u66 h6)).1⟩, ⟨_, _, rfl, rfl, (rw' (u66 h6)).2⟩]
      rw [rV, if_neg h6] at hq
      by_cases h6 : T.deg w = 6
      · rw [rT, if_pos h6] at hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        exacts [⟨_, _, rfl, rfl, (rw' h6).1⟩, ⟨_, _, rfl, rfl, (rw' h6).2⟩]
      · rw [rT, if_neg h6] at hq; cases hq
  have hh : T.head (T.rev d) = T.tail d := by change T.tail (T.rev (T.rev d)) = _; rw [T.rev_rev]
  obtain ⟨r, s', a1, a2, t1, l1, g1, k1, o, ho, b1, b2⟩ := grow t (l0 := [T.tail d, T.head d]) rfl hW
    (i := 1) (p := T.head d) (u := X) rfl ⟨[w, Z], rfl⟩ (by simp [c.xy, ou.1.symm]) c.x7 u2
    (pT_ok t c.par (by simp [base]) rfl hh su) f
  obtain ⟨r', s2, a1', a2', t2, l2, g2, k2, o', ho', b1', b2'⟩ := grow t1 l1 k1
    (i := 0) (p := T.tail d) (u := w) rfl ⟨[Z], rfl⟩ (by simp [ow.1, ow.2.1, uw.symm]) rfl w1 (fun _ _ _ => rfl) f
  obtain ⟨r3, s3, a13, a23, t3, l3, g3, k3, o3, ho3, b13, b23⟩ := grow t2 l2 k2
    (i := 3) (p := w) (u := Z) rfl ⟨[], rfl⟩ (by simp [c.yz.symm, c.xz.symm, ou.2.2.symm, ow.2.2.symm]) c.z7 w2
    (pT_ok t2 c.par (by rw [g2, g1]; simp [base]) a1' a2' sw) f
  refine finish hC hE hc hN bud ck t3 l3 (by rw [g3, g2, g1]; rfl) (fun i hi => ?_)
    (by rw [b23, b2', b2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))
    (by rcases ok2 with ⟨-, h, -⟩ | ⟨-, -, h⟩ | h | h | h
        · unfold Ok1 at h; omega
        · unfold Ok1 at h; omega
        all_goals omega) pr' (fun v hv => ?_) (fun v hv => ?_) (fun v hv hv' => ?_) f ?_ k3
  · rw [g3, g2, g1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [base]
  · rcases hg v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) with h | h | h
    exacts [⟨2, by simp, _, rfl, h⟩, ⟨0, by simp, _, rfl, h⟩, ⟨4, by simp, _, rfl, h⟩]
  · have := c.out (Or.inl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)))
    simp [this.1, this.2.1, this.2.2, (Finset.mem_erase.mp hv).1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1]
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    exact c.reg v hv.2.2.1 hv.1 hv.2.2.2.2 fun h =>
      hv' (Finset.mem_erase.mpr ⟨hv.2.2.2.1, Finset.mem_erase.mpr ⟨hv.2.1, h⟩⟩)
  · intro q hq
    have : q ∈ qV := (List.mem_append.mp hq).elim id (rsub q)
    simp only [qV, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl <;> simp
/-- `Z` comes right after `Y` around `o`. -/
lemma core_iso (c : Cfg T X Y Z P a b) {d : D} (hy : T.head d = Y) (hz : T.head (T.vrot d) = Z)
    (yz : T.Adj Y Z) (n1 : ¬ T.Adj X Y) (n2 : ¬ T.Adj X Z) (c1 : ∀ v, T.Adj X v → ¬ T.Adj v Y) (c2 : ∀ v, T.Adj X v → ¬ T.Adj v Z)
    (o6 : T.deg (T.tail d) = 6) {m : V} (m1 : T.Adj X m) (m2 : T.Adj m (T.tail d))
    (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) : Central T := by
  subst hy
  have t := base_pt d (c.nl ⟨d, rfl, rfl⟩) o6 c.y7
  have hoz : T.Adj (T.tail d) Z := ⟨T.vrot d, T.tail_vrot d, hz⟩
  have hm : m ∈ P ∨ T.deg m = 6 := c.or6 (c.nl m1).symm (fun h => n1 (h ▸ m1)) (fun h => n2 (h ▸ m1))
  obtain ⟨a', b', ok', pr'⟩ := c.pr.conn c.ok hm
  obtain ⟨W, hW⟩ := ck.is _ a' b' ok'
  have oo := c.out (Or.inr o6)
  have ow := c.out hm
  have ox : ¬ T.Adj (T.tail d) X := fun h => c1 _ (T.adj_symm h) ⟨d, rfl, rfl⟩
  have oP : T.tail d ∉ P := fun h => by have := c.n7 h; omega
  have f : Fl T [T.tail d, T.head d, Z, m, X] qI rI := by
    refine fl_of (fun q hq => ?_) (fun q hq => ?_)
    · simp only [qI, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      exacts [⟨_, _, rfl, rfl, fun h => n1 (T.adj_symm h)⟩, ⟨_, _, rfl, rfl, fun h => n2 (T.adj_symm h)⟩, ⟨_, _, rfl, rfl, ox⟩]
    · simp only [rI, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      exacts [⟨_, _, rfl, rfl, fun v _ h h' => c1 v h' (T.adj_symm h)⟩, ⟨_, _, rfl, rfl, fun v _ h h' => c2 v h' (T.adj_symm h)⟩]
  obtain ⟨r, s', a1, a2, t1, l1, g1, k1, o, ho, b1, b2⟩ := grow t (l0 := [T.tail d, T.head d]) rfl hW
    (i := 0) (p := T.tail d) (u := Z) rfl ⟨[m, X], rfl⟩ (by simp [oo.2.2.symm, c.yz.symm]) c.z7 hoz
    (fun o ho h => by
      obtain rfl := t.same c.par (i := 0) (p := 1) (by simp [base]) (by simp [base]) ho (hz.trans h.symm)
      rfl) f
  obtain ⟨r', s2, a1', a2', t2, l2, g2, k2, o', ho', b1', b2'⟩ := grow t1 l1 k1
    (i := 0) (p := T.tail d) (u := m) rfl ⟨[X], rfl⟩ (by simp [ow.2.1, ow.2.2, c.nl m2]) rfl (T.adj_symm m2) (fun _ _ _ => rfl) f
  obtain ⟨r3, s3, a13, a23, t3, l3, g3, k3, o3, ho3, b13, b23⟩ := grow t2 l2 k2
    (i := 3) (p := m) (u := X) rfl ⟨[], rfl⟩ (by simp [c.xy, c.xz, oo.1.symm, ow.1.symm]) c.x7 (T.adj_symm m1)
    (fun _ _ _ => rfl) f
  refine finish hC hE hc hN bud ck t3 l3 (by rw [g3, g2, g1]; rfl) (fun i hi => ?_)
    (by rw [b23, b2', b2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))
    (by unfold Ok1 at ok'; omega) pr' (fun v hv => ?_) (fun v hv => ?_) (fun v hv hv' => ?_) f ?_ k3
  · rw [g3, g2, g1]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> simp [base]
  · rcases hg v (Finset.mem_of_mem_erase hv) with h | h | h
    exacts [⟨4, by simp, _, rfl, h⟩, ⟨1, by simp, _, rfl, h⟩, ⟨2, by simp, _, rfl, h⟩]
  · have := c.out (Or.inl (Finset.mem_of_mem_erase hv))
    have hvo : v ≠ T.tail d := fun h => oP (h ▸ Finset.mem_of_mem_erase hv)
    simp [this.1, this.2.1, this.2.2, (Finset.mem_erase.mp hv).1, hvo]
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    exact c.reg v hv.2.2.2.2 hv.2.1 hv.2.2.1 fun h => hv' (Finset.mem_erase.mpr ⟨hv.2.2.2.1, h⟩)
  · intro q hq
    simp only [qI, rI, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp
end Main
end Enum
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Enum
variable {V D : Type*} [DecidableEq V] {T : DartTriangulation V D} {X Y Z : V} {P : Finset V} {a b : ℕ}
lemma Prof.lst5 (h : Prof T P 0 b) : P.toList.map T.deg = List.replicate b 5 := by
  obtain ⟨h1, h2⟩ := h.fives
  refine List.eq_replicate_iff.mpr ⟨by rw [List.length_map, Finset.length_toList, h1], fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  exact h2 v (Finset.mem_toList.mp hv)
lemma Prof.lst4 (h : Prof T P a 0) : P.toList.map T.deg = List.replicate a 4 := by
  have h4 : ∀ v ∈ P, T.deg v = 4 := fun v hv => (h.d v hv).resolve_right fun h5 => by
    have := h.pos5 hv h5; omega
  refine List.eq_replicate_iff.mpr ⟨?_, fun x hx => ?_⟩
  · rw [List.length_map, Finset.length_toList, ← h.c4, Finset.filter_true_of_mem h4]
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact h4 v (Finset.mem_toList.mp hv)
lemma Cfg.left (c : Cfg T X Y Z P a b) {A m : V} (hA : A ∈ P) (A5 : T.deg A = 5) (mA : m ≠ A)
    (hm : m ∈ P ∨ T.deg m = 6) : ∃ P2 : Finset V, (∀ v, v ∈ P2 ↔ v ∈ P ∧ v ≠ A ∧ v ≠ m) ∧
      LOk (T.deg m) (P2.toList.map T.deg) ∧ (T.deg m ≠ 6 → P2.card ≤ 1) := by
  have p1 := c.pr.e5 hA A5
  have b0 := c.pr.pos5 hA A5
  have ok : (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 1) := by have := c.ok; unfold Ok1 at this; omega
  rcases hm with hm | hm
  · have hm1 : m ∈ P.erase A := Finset.mem_erase.mpr ⟨mA, hm⟩
    refine ⟨(P.erase A).erase m, fun v => by simp only [Finset.mem_erase]; tauto, ?_⟩
    rcases ok with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have m5 := p1.fives.2 m hm1
      have p2 := p1.e5 hm1 m5
      exact ⟨Or.inr (Or.inl ⟨m5, p2.lst5⟩), fun _ => p2.fives.1.le⟩
    · have m4 := (p1.d m hm1).resolve_right fun h5 => by have := p1.pos5 hm1 h5; omega
      have p2 := p1.e4 hm1 m4
      exact ⟨Or.inr (Or.inr ⟨m4, p2.lst5⟩), fun _ => p2.fives.1.le.trans (by norm_num)⟩
  · refine ⟨P.erase A, fun v => ?_, ?_, fun h => (h hm).elim⟩
    · simp only [Finset.mem_erase]
      refine ⟨fun h => ⟨h.2, h.1, ?_⟩, fun h => ⟨h.2.1, h.1⟩⟩
      rintro rfl; have := c.n7 h.2; omega
    · rcases ok with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hm, Or.inl p1.lst5⟩
      · exact Or.inl ⟨hm, Or.inr p1.lst4⟩
section Main
variable [DecidableEq D] (hC : Closes T) (hE : Exact T) (hc : IsConnected T) (hN : Counts T)
  (bud : TBud T) {tb : ℕ → Tab} (ck : Checks tb) (lk : ∀ m ds, LOk m ds → ∃ W, sLO tb W m ds = true)
include hC hE hc hN bud ck
lemma c_aw (c : Cfg T X Y Z P a b) (h1 : T.Adj Y X) (n1 : ¬ T.Adj Y Z) (n2 : ¬ T.Adj X Z)
    (k : ∃ w, T.Adj Y w ∧ T.Adj w Z) (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) : Central T := by
  by_cases s1 : ∃ w, T.deg w < 6 ∧ T.Adj Y w ∧ T.Adj w Z
  · obtain ⟨w, w6, w1, w2⟩ := s1
    exact core_aw hC hE hc hN bud ck c h1 n1 n2 (Or.inl (c.small w6)) w1 w2 (fun h => by omega) (fun h => by omega) hg
  by_cases s2 : ∃ w, T.deg w < 6 ∧ T.Adj X w ∧ T.Adj w Z
  · obtain ⟨w, w6, w1, w2⟩ := s2
    exact core_aw hC hE hc hN bud ck c.swap (T.adj_symm h1) n2 n1 (Or.inl (c.small w6)) w1 w2 (fun h => by omega)
      (fun h => by omega) (fun v hv => by have := hg v hv; tauto)
  obtain ⟨w, w1, w2⟩ := k
  obtain ⟨e, e6, e2, e3⟩ := c.via c.yz n1 w1 w2 fun w w1 w2 =>
    (c.or6 (fun h => n2 (h ▸ w2)) (c.nl w1).symm (c.nl w2)).resolve_left fun h => s1 ⟨w, c.n7 h, w1, w2⟩
  exact core_aw hC hE hc hN bud ck c h1 n1 n2 (Or.inr e6) (T.adj_symm ⟨e, rfl, e2⟩)
    (e3.elim (fun h => ⟨_, T.tail_vrot_iterate 2 e, h⟩) fun h => ⟨_, T.tail_vrot_iterate 3 e, h⟩)
    (fun _ => ⟨fun v hv a b => s1 ⟨v, hv, a, T.adj_symm b⟩, fun v hv a b => s2 ⟨v, hv, a, T.adj_symm b⟩⟩)
    (fun _ => ⟨e, rfl, e2, e3⟩) hg
lemma c_ww1 (c : Cfg T X Y Z P a b) (n1 : ¬ T.Adj X Y) (n2 : ¬ T.Adj X Z) (n3 : ¬ T.Adj Y Z) {u : V}
    (u6 : T.deg u < 6) (u1 : T.Adj Y u) (u2 : T.Adj u X) (k : ∃ w, T.Adj Y w ∧ T.Adj w Z)
    (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) : Central T := by
  by_cases uz : T.Adj u Z
  · exact core_hub hC hE hc hN bud ck c n1 n2 n3 (Or.inl (c.small u6)) u2 (T.adj_symm u1) uz (fun h => by omega) hg
  by_cases s1 : ∃ w, T.deg w < 6 ∧ T.Adj Y w ∧ T.Adj w Z
  · obtain ⟨w, w6, w1, w2⟩ := s1
    exact core_ww hC hE hc hN bud ck c n1 n2 n3 (Or.inl (c.small u6)) (Or.inl (c.small w6)) (fun h => uz (h ▸ w2))
      (fun h => by omega) u1 u2 w1 w2 (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun h => by omega) hg
  by_cases s2 : ∃ w, T.deg w < 6 ∧ T.Adj X w ∧ T.Adj w Z
  · obtain ⟨w, w6, w1, w2⟩ := s2
    exact core_ww hC hE hc hN bud ck c.swap (fun h => n1 (T.adj_symm h)) n3 n2 (Or.inl (c.small u6)) (Or.inl (c.small w6))
      (fun h => uz (h ▸ w2)) (fun h => by omega) (T.adj_symm u2) (T.adj_symm u1) w1 w2 (fun h => by omega)
      (fun h => by omega) (fun h => by omega) (fun h => by omega) (fun v hv => by have := hg v hv; tauto)
  obtain ⟨w, w1, w2⟩ := k
  obtain ⟨e, e6, e2, e3⟩ := c.via c.yz n3 w1 w2 fun w w1 w2 =>
    (c.or6 (fun h => n2 (h ▸ w2)) (c.nl w1).symm (c.nl w2)).resolve_left fun h => s1 ⟨w, c.n7 h, w1, w2⟩
  exact core_ww hC hE hc hN bud ck c n1 n2 n3 (Or.inl (c.small u6)) (Or.inr e6) (fun h => by rw [h] at u6; omega)
    (fun h => by omega) u1 u2 (T.adj_symm ⟨e, rfl, e2⟩)
    (e3.elim (fun h => ⟨_, T.tail_vrot_iterate 2 e, h⟩) fun h => ⟨_, T.tail_vrot_iterate 3 e, h⟩) (fun h => by omega)
    (fun _ => ⟨fun v hv a b => s1 ⟨v, hv, a, T.adj_symm b⟩, fun v hv a b => s2 ⟨v, hv, a, T.adj_symm b⟩⟩)
    (fun h => by omega) (fun _ => ⟨e, rfl, e2, e3⟩) hg
lemma c_ww (c : Cfg T X Y Z P a b) (n1 : ¬ T.Adj X Y) (n2 : ¬ T.Adj X Z) (n3 : ¬ T.Adj Y Z)
    (k1 : ∃ w, T.Adj Y w ∧ T.Adj w X) (k2 : ∃ w, T.Adj Y w ∧ T.Adj w Z)
    (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) : Central T := by
  have sy : ∀ {u v}, T.Adj u v → T.Adj v u := fun h => T.adj_symm h
  by_cases s1 : ∃ w, T.deg w < 6 ∧ T.Adj Y w ∧ T.Adj w X
  · obtain ⟨w, w6, w1, w2⟩ := s1
    exact c_ww1 hC hE hc hN bud ck c n1 n2 n3 w6 w1 w2 k2 hg
  by_cases s2 : ∃ w, T.deg w < 6 ∧ T.Adj Y w ∧ T.Adj w Z
  · obtain ⟨w, w6, w1, w2⟩ := s2
    exact c_ww1 hC hE hc hN bud ck c.perm.swap (fun h => n3 (sy h)) (fun h => n2 (sy h)) (fun h => n1 (sy h)) w6 w1 w2 k1
      (fun v hv => by have := hg v hv; tauto)
  by_cases s3 : ∃ w, T.deg w < 6 ∧ T.Adj X w ∧ T.Adj w Z
  · obtain ⟨w, w6, w1, w2⟩ := s3
    obtain ⟨e, e1, e2⟩ := k1
    exact c_ww1 hC hE hc hN bud ck c.perm.perm (fun h => n2 (sy h)) (fun h => n3 (sy h)) n1 w6 w1 w2 ⟨e, sy e2, sy e1⟩
      (fun v hv => by have := hg v hv; tauto)
  have nyx : NC T Y X := fun v hv a b => s1 ⟨v, hv, a, sy b⟩
  have nyz : NC T Y Z := fun v hv a b => s2 ⟨v, hv, a, sy b⟩
  have nxz : NC T X Z := fun v hv a b => s3 ⟨v, hv, a, sy b⟩
  have d6 : ∀ w, T.Adj Y w → T.Adj w X → T.deg w = 6 := fun w w1 w2 =>
    (c.or6 (c.nl w2) (c.nl w1).symm (fun h => n3 (h ▸ w1))).resolve_left fun h => s1 ⟨w, c.n7 h, w1, w2⟩
  have d6' : ∀ w, T.Adj Y w → T.Adj w Z → T.deg w = 6 := fun w w1 w2 =>
    (c.or6 (fun h => n2 (h ▸ w2)) (c.nl w1).symm (c.nl w2)).resolve_left fun h => s2 ⟨w, c.n7 h, w1, w2⟩
  by_cases h3 : ∃ w, T.Adj Y w ∧ T.Adj w X ∧ T.Adj w Z
  · obtain ⟨w, w1, w2, w3⟩ := h3
    exact core_hub hC hE hc hN bud ck c n1 n2 n3 (Or.inr (d6 w w1 w2)) w2 (sy w1) w3
      (fun _ => ⟨fun v hv a b => nyx v hv b a, nxz, nyz⟩) hg
  obtain ⟨u, u1, u2⟩ := k1
  obtain ⟨w, w1, w2⟩ := k2
  obtain ⟨e, e6, e2, e3⟩ := c.via c.xy.symm (fun h => n1 (sy h)) u1 u2 d6
  obtain ⟨g, g6, g2, g3⟩ := c.via c.yz n3 w1 w2 d6'
  have ex : T.Adj (T.tail e) X := e3.elim (fun h => ⟨_, T.tail_vrot_iterate 2 e, h⟩) fun h => ⟨_, T.tail_vrot_iterate 3 e, h⟩
  have gz : T.Adj (T.tail g) Z := g3.elim (fun h => ⟨_, T.tail_vrot_iterate 2 g, h⟩) fun h => ⟨_, T.tail_vrot_iterate 3 g, h⟩
  exact core_ww hC hE hc hN bud ck c n1 n2 n3 (Or.inr e6) (Or.inr g6)
    (fun h => h3 ⟨T.tail e, sy ⟨e, rfl, e2⟩, ex, h ▸ gz⟩) (fun _ => g6) (sy ⟨e, rfl, e2⟩) ex (sy ⟨g, rfl, g2⟩) gz
    (fun _ => nyx) (fun _ => ⟨nyz, nxz⟩) (fun _ => ⟨e, rfl, e2, e3⟩) (fun _ => ⟨g, rfl, g2, g3⟩) hg
/-- All points of small degree next to one of the three. -/
lemma c_hung (c : Cfg T X Y Z P a b) (hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v)
    (close : (T.Adj X Y ∨ ∃ m, T.Adj X m ∧ T.Adj m Y) ∧ (T.Adj Y Z ∨ ∃ m, T.Adj Y m ∧ T.Adj m Z) ∨
      T.Adj Y Z ∧ ∃ m o, T.deg o = 6 ∧ T.Adj X m ∧ T.Adj m o ∧ T.Adj o Y ∧ T.Adj o Z) : Central T := by
  have sy : ∀ {u v}, T.Adj u v → T.Adj v u := fun h => T.adj_symm h
  by_cases xy : T.Adj X Y
  · by_cases yz : T.Adj Y Z
    · exact shape_aa hC hE hc hN bud ck c (sy xy) yz hg
    by_cases xz : T.Adj X Z
    · exact shape_aa hC hE hc hN bud ck c.swap xy xz (fun v hv => by have := hg v hv; tauto)
    exact c_aw hC hE hc hN bud ck c (sy xy) yz xz
      (close.elim (fun h => h.2.resolve_left yz) fun h => (yz h.1).elim) hg
  by_cases yz : T.Adj Y Z
  · by_cases xz : T.Adj X Z
    · exact shape_aa hC hE hc hN bud ck c.perm (sy yz) (sy xz) (fun v hv => by have := hg v hv; tauto)
    by_cases k1 : ∃ m, T.Adj X m ∧ T.Adj m Y
    · obtain ⟨m, m1, m2⟩ := k1
      exact c_aw hC hE hc hN bud ck c.perm.swap yz (fun h => xy (sy h)) (fun h => xz (sy h)) ⟨m, sy m2, sy m1⟩
        (fun v hv => by have := hg v hv; tauto)
    by_cases k2 : ∃ m, T.Adj X m ∧ T.Adj m Z
    · obtain ⟨m, m1, m2⟩ := k2
      exact c_aw hC hE hc hN bud ck c.perm (sy yz) (fun h => xz (sy h)) (fun h => xy (sy h)) ⟨m, sy m2, sy m1⟩
        (fun v hv => by have := hg v hv; tauto)
    rcases close with ⟨h, -⟩ | ⟨-, m, o, o6, m1, m2, oy, oz⟩
    · exact (h.elim xy k1).elim
    have q1 : ∀ v, T.Adj X v → ¬ T.Adj v Y := fun v h h' => k1 ⟨v, h, h'⟩
    have q2 : ∀ v, T.Adj X v → ¬ T.Adj v Z := fun v h h' => k2 ⟨v, h, h'⟩
    obtain ⟨d, rfl, hy⟩ := oy
    rcases c.tri d Z oz (hy.symm ▸ yz) with h | h
    · exact core_iso hC hE hc hN bud ck c hy h.symm yz xy xz q1 q2 o6 m1 m2 hg
    · have td : T.tail (T.vrot.symm d) = T.tail d := by
        have := T.tail_vrot (T.vrot.symm d)
        rw [Equiv.apply_symm_apply] at this; exact this.symm
      exact core_iso hC hE hc hN bud ck c.perm.perm.swap h.symm (by rw [Equiv.apply_symm_apply]; exact hy) (sy yz) xz xy q2 q1
        (by rw [td]; exact o6) m1 (by rw [td]; exact m2) (fun v hv => by have := hg v hv; tauto)
  have cl := close.resolve_right fun h => yz h.1
  obtain ⟨m, m1, m2⟩ := cl.1.resolve_left xy
  by_cases xz : T.Adj X Z
  · exact c_aw hC hE hc hN bud ck c.perm.perm xz xy (fun h => yz (sy h)) ⟨m, m1, m2⟩
      (fun v hv => by have := hg v hv; tauto)
  · exact c_ww hC hE hc hN bud ck c xy xz yz ⟨m, sy m2, sy m1⟩ (cl.2.resolve_left yz) hg
include lk
lemma loose_core (c : Cfg T X Y Z P a b) (h1 : T.Adj Y X) (h2 : T.Adj Y Z) {A m : V} (hA : A ∈ P) (A5 : T.deg A = 5)
    (nh : ¬ (T.Adj X A ∨ T.Adj Y A ∨ T.Adj Z A)) (m1 : T.Adj m A) (m2 : T.Adj m Y) (m3 : T.Adj m X)
    (sm : ∀ v ∈ P, (T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) ∨ T.deg v = 5 ∧ ∃ m, T.Adj m v ∧ T.Adj m Y ∧ (T.Adj m X ∨ T.Adj m Z))
    (pref : T.deg m = 6 → ∀ v ∈ P, ¬ (T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) → T.deg v = 5 → ∀ m, T.Adj m v → T.Adj m Y →
      (T.Adj m X ∨ T.Adj m Z) → m ∉ P) : Central T := by
  obtain ⟨d, rfl, rfl⟩ := h1
  simp only [not_or] at nh
  have mZ : m ≠ Z := fun h => nh.2.2 (h ▸ m1)
  have hm := c.or6 (c.nl m3) (c.nl m2) mZ
  obtain ⟨P2, mem2, lok, few⟩ := c.left hA A5 (c.nl m1) hm
  obtain ⟨W, hW⟩ := lk _ _ lok
  have sy : ∀ {u v}, T.Adj u v → T.Adj v u := fun h => T.adj_symm h
  have oA := c.out (Or.inl hA)
  have t := base_pt d (c.nl ⟨d, rfl, rfl⟩) c.y7 c.x7
  have f : Fl T [T.tail d, T.head d, Z, m, A] qL [] := by
    refine fl_of (fun q hq => ?_) (by simp)
    simp only [qL, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    exacts [⟨_, _, rfl, rfl, fun h => nh.2.1 (sy h)⟩, ⟨_, _, rfl, rfl, fun h => nh.1 (sy h)⟩, ⟨_, _, rfl, rfl, fun h => nh.2.2 (sy h)⟩]
  obtain ⟨r, s', a1, a2, t1, l1, g1, k1, o, ho, b1, b2⟩ := grow t (l0 := [T.tail d, T.head d]) rfl hW
    (i := 0) (p := T.tail d) (u := Z) rfl ⟨[m, A], rfl⟩ (by simp [c.yz.symm, c.xz.symm]) c.z7 h2 (fun _ _ _ => rfl) f
  have hz : zp s' = o := by rw [b2]; rfl
  rw [hz] at k1
  have o7 : o < 7 := ho
  have e7 : s'.1.getD 0 0 = 7 := by rw [g1]; rfl
  have n0 : 0 < s'.1.length := by rw [g1]; simp [base]
  obtain ⟨r', s2, a1', a2', t2, l2, g2, k2, o', ho', b1', b2'⟩ := grow t1 l1 k1
    (i := 0) (p := T.tail d) (u := m) rfl ⟨[A], rfl⟩ (by simp [c.nl m2, c.nl m3, mZ]) rfl (sy m2) (fun p hp h => by
      have := t1.nextTo c.par c.tri (i := 0) (p := 0) n0 (by rw [e7]; norm_num) hp (by rw [h]; exact sy m3)
      rw [e7] at this hp
      have : p = 1 ∨ p = 6 := by omega
      rcases this with rfl | rfl <;> rfl) f
  obtain ⟨r3, s3, a13, a23, t3, l3, g3, k3, o3, ho3, b13, b23⟩ := grow t2 l2 k2
    (i := 3) (p := m) (u := A) rfl ⟨[], rfl⟩ (by simp [oA.1, oA.2.1, oA.2.2, (c.nl m1).symm]) A5 m1 (fun _ _ _ => rfl) f
  have g : s3.1 = [7, 7, 7, T.deg m, 5] := by rw [g3, g2, g1]; rfl
  have e7' : s3.1.getD 0 0 = 7 := by rw [g]; rfl
  have n0' : s3.1.length = 5 := by rw [g]; rfl
  obtain ⟨K, s4, q1, q2, q3⟩ := lo_sound (F := leaf tb qL [] W) o7 (fun i => ([d, T.rev d] ++ [r] ++ [r'] ++ [r3]).getD i d)
    P2.toList _ s3 [3] t3 (by omega) (fun _ _ => rfl) e7' (by simp) (by simp [n0']) (fun u hu u6 => by
      rw [l3] at hu
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu
      have x7 := c.x7
      have y7 := c.y7
      have z7 := c.z7
      rcases hu with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · exact ⟨3, by simp, a1'⟩
      · omega) P2.nodup_toList (fun v hv => by
      obtain ⟨v1, v2, v3⟩ := (mem2 v).mp (Finset.mem_toList.mp hv)
      have := c.out (Or.inl v1)
      rw [l3]; simp [this.1, this.2.1, this.2.2, v2, v3]) (fun v hv => c.n7 ((mem2 v).mp (Finset.mem_toList.mp hv)).1)
    (fun v hv => by
      have hv2 := Finset.mem_toList.mp hv
      obtain ⟨v1, v2, v3⟩ := (mem2 v).mp hv2
      by_cases hh : T.Adj (T.head d) v ∨ T.Adj (T.tail d) v ∨ T.Adj Z v
      · left
        rcases hh with h | h | h
        exacts [⟨1, by norm_num, h⟩, ⟨0, by norm_num, h⟩, ⟨2, by norm_num, by
          change T.Adj (T.tail r) v; rw [a1]; exact h⟩]
      right
      obtain ⟨v5, m', e1, e2, e3⟩ := (sm v v1).resolve_left hh
      refine ⟨v5, ?_⟩
      have hm' := c.or6 (v := m') (fun h => hh (Or.inl (h ▸ e1))) (c.nl e2) (fun h => hh (Or.inr (Or.inr (h ▸ e1))))
      by_cases mm : m' = m
      · left; change T.Adj (T.tail r') v; rw [a1', ← mm]; exact e1
      right
      have m6 : T.deg m' = 6 := by
        refine hm'.resolve_left fun hP => ?_
        by_cases h6 : T.deg m = 6
        · exact pref h6 v v1 hh v5 m' e1 e2 e3 hP
        · have hP2 := (mem2 m').mpr ⟨hP, fun h => nh.2.1 (sy (h ▸ e2)), mm⟩
          exact c.nl e1 (Finset.card_le_one.mp (few h6) m' hP2 v hv2)
      refine ⟨m', m6, e1, ?_⟩
      obtain ⟨p, hp, hp1⟩ := t3.place (i := 0) (by omega) (u := m') (sy e2)
      refine ⟨p, ?_, hp1⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rcases e3 with e3 | e3
      · have := t3.nextTo c.par c.tri (i := 0) (p := 0) (by omega) (by omega) hp (by rw [hp1]; exact sy e3)
        rw [e7'] at this hp
        omega
      · have hoz : T.head (dart T ([d, T.rev d] ++ [r] ++ [r'] ++ [r3]) d (0, o)) = Z := b1
        have := t3.nextTo c.par c.tri (i := 0) (p := o) (by omega) (by omega) hp (by rw [hp1, hoz]; exact sy e3)
        rw [e7'] at this hp
        omega) k3
  refine leaf_sound hC hE hc hN bud ck.ok q1 (fun u hu => ?_) (R := []) (Q := qL) ((f.fc d (l3 ▸ List.prefix_rfl)).app ?_ K) q3
  · rw [List.map_append, List.mem_append, not_or, l3] at hu
    obtain ⟨hu, hu'⟩ := hu
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    exact c.reg u hu.2.1 hu.1 hu.2.2.1 fun h => hu' (q2 u (Finset.mem_toList.mpr ((mem2 u).mpr ⟨h, hu.2.2.2.2, hu.2.2.2.1⟩)))
  · intro q hq
    simp only [qL, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> simp
set_option maxHeartbeats 800000 in
theorem c_all (c : Cfg T X Y Z P a b)
    (sm : ∀ v ∈ P, (T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) ∨ T.Adj X Y ∧ T.Adj Y Z ∧ T.deg v = 5 ∧
      ∃ m, T.Adj m v ∧ T.Adj m Y ∧ (T.Adj m X ∨ T.Adj m Z))
    (close : (T.Adj X Y ∨ ∃ m, T.Adj X m ∧ T.Adj m Y) ∧ (T.Adj Y Z ∨ ∃ m, T.Adj Y m ∧ T.Adj m Z) ∨
      T.Adj Y Z ∧ ∃ m o, T.deg o = 6 ∧ T.Adj X m ∧ T.Adj m o ∧ T.Adj o Y ∧ T.Adj o Z) : Central T := by
  by_cases hg : ∀ v ∈ P, T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v
  · exact c_hung hC hE hc hN bud ck c hg close
  push Not at hg
  obtain ⟨A, hA, nA⟩ := hg
  have nA' : ¬ (T.Adj X A ∨ T.Adj Y A ∨ T.Adj Z A) := by simpa only [not_or] using nA
  obtain ⟨xy, yz, A5, m, m1, m2, m3⟩ := (sm A hA).resolve_left nA'
  have sm' : ∀ v ∈ P, (T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) ∨ T.deg v = 5 ∧
      ∃ m, T.Adj m v ∧ T.Adj m Y ∧ (T.Adj m X ∨ T.Adj m Z) := fun v hv => (sm v hv).imp_right fun h => h.2.2
  have sw : ∀ {p q r : Prop}, p ∨ q ∨ r → r ∨ q ∨ p := fun h => by tauto
  have go : ∀ A ∈ P, ¬ (T.Adj X A ∨ T.Adj Y A ∨ T.Adj Z A) → T.deg A = 5 → ∀ m, T.Adj m A → T.Adj m Y →
      (T.Adj m X ∨ T.Adj m Z) → (T.deg m = 6 → ∀ v ∈ P, ¬ (T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) → T.deg v = 5 →
        ∀ m, T.Adj m v → T.Adj m Y → (T.Adj m X ∨ T.Adj m Z) → m ∉ P) → Central T := by
    intro A hA nA A5 m m1 m2 m3 pref
    rcases m3 with m3 | m3
    · exact loose_core hC hE hc hN bud ck lk c (T.adj_symm xy) yz hA A5 nA m1 m2 m3 sm' pref
    · exact loose_core hC hE hc hN bud ck lk c.perm.swap yz (T.adj_symm xy) hA A5 (fun h => nA (sw h)) m1 m2 m3
        (fun v hv => (sm' v hv).imp sw fun ⟨h, m, e1, e2, e3⟩ => ⟨h, m, e1, e2, e3.symm⟩)
        (fun h v hv nv v5 m' e1 e2 e3 => pref h v hv (fun h => nv (sw h)) v5 m' e1 e2 e3.symm)
  by_cases s : ∃ v ∈ P, ¬ (T.Adj X v ∨ T.Adj Y v ∨ T.Adj Z v) ∧ T.deg v = 5 ∧
      ∃ m ∈ P, T.Adj m v ∧ T.Adj m Y ∧ (T.Adj m X ∨ T.Adj m Z)
  · obtain ⟨v, hv, nv, v5, m, hm, e1, e2, e3⟩ := s
    exact go v hv nv v5 m e1 e2 e3 fun h => by have := c.n7 hm; omega
  · exact go A hA nA' A5 m m1 m2 m3 fun _ v hv nv v5 m' e1 e2 e3 hm => s ⟨v, hv, nv, v5, m', hm, e1, e2, e3⟩
end Main
end Enum
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## Slit trees stay slit trees when a leaf is added -/
def Lk (dg : List ℕ) (E : Ed) (x y : Cn) : Prop :=
  (fin dg x, (y.1, y.2.1)) ∈ E ∨ ((y.1, y.2.1), fin dg x) ∈ E
def Dj (x y : Cn) : Prop := x.1 = y.1 → x.2.1 + x.2.2 ≤ y.2.1 ∨ y.2.1 + y.2.2 ≤ x.2.1
structure Slit (s : St) : Prop where
  hd : ∃ a l, s.2.2 = (0, 0, a) :: l
  ch : List.IsChain (Lk s.1 s.2.1) (s.2.2 ++ [(0, 0, 0)])
  rg : ∀ x ∈ s.2.2, 0 < x.2.2 ∧ x.2.1 + x.2.2 ≤ s.1.getD x.1 0
  dj : s.2.2.Pairwise Dj
  cv : ∀ v o, o < s.1.getD v 0 → ∃ x ∈ s.2.2, x.1 = v ∧ x.2.1 ≤ o ∧ o < x.2.1 + x.2.2
  ps : ∀ v < s.1.length, 0 < s.1.getD v 0
lemma getD_lt {l : List ℕ} {v o : ℕ} (h : o < l.getD v 0) : v < l.length := by
  by_contra h'
  rw [List.getD_eq_default _ _ (not_lt.mp h')] at h; omega
lemma Dj.symm {x y : Cn} (h : Dj x y) : Dj y x := fun e => (h e.symm).symm
lemma Slit.dj' {s : St} (h : Slit s) : ∀ {x y : Cn}, x ∈ s.2.2 → y ∈ s.2.2 → x = y ∨ Dj x y := by
  have : ∀ l : List Cn, l.Pairwise Dj → ∀ x ∈ l, ∀ y ∈ l, x = y ∨ Dj x y := fun l => by
    induction l with
    | nil => intro _ x hx; exact absurd hx List.not_mem_nil
    | cons c l ih =>
      intro h x hx y hy
      rw [List.pairwise_cons] at h
      rcases List.mem_cons.mp hx with e | hx' <;> rcases List.mem_cons.mp hy with e' | hy'
      · exact Or.inl (e.trans e'.symm)
      · rw [e]; exact Or.inr (h.1 y hy')
      · rw [e']; exact Or.inr (h.1 x hx').symm
      · exact ih h.2 x hx' y hy'
  exact fun {x y} hx hy => this _ h.dj x hx y hy
lemma Slit.ok {s : St} (h : Slit s) (h6 : s.1.sum = 6 * s.1.length) : okb s.1 s.2.1 s.2.2 = true := by
  obtain ⟨a, l, hl⟩ := h.hd
  have len : 0 < s.2.2.length := by rw [hl]; simp
  have fi : ∀ x ∈ s.2.2, fin s.1 x = (x.1, (x.2.1 + x.2.2) % s.1.getD x.1 0) := fun _ _ => rfl
  simp only [okb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.or_eq_true,
    List.mem_range, bne_iff_ne, ne_eq, beq_iff_eq, List.contains_iff_mem]
  refine ⟨⟨⟨⟨⟨⟨⟨len, fun x hx => ?_⟩, fun i hi => ?_⟩, fun x hx y hy => ?_⟩, fun y hy => ?_⟩, fun v hv => ?_⟩, ?_⟩, h6⟩
  · have := h.rg x hx
    have h1 : x.2.1 < s.1.getD x.1 0 := by omega
    exact ⟨⟨getD_lt h1, h1⟩, this.1⟩
  · have h1 := List.isChain_iff_getElem.mp h.ch i (by simpa using hi)
    rw [List.getElem_append_left hi] at h1
    rw [List.getD_eq_getElem _ _ hi]
    by_cases h2 : i + 1 < s.2.2.length
    · rw [List.getElem_append_left h2] at h1
      rw [Nat.mod_eq_of_lt h2, List.getD_eq_getElem _ _ h2]; exact h1
    · have h3 : i + 1 = s.2.2.length := by omega
      rw [List.getElem_append_right (by omega)] at h1
      rw [h3, Nat.mod_self]
      have h4 : s.2.2.getD 0 (0, 0, 0) = (0, 0, a) := by rw [hl]; rfl
      rw [h4]
      simpa [Lk] using h1
  · by_cases e : x.1 = y.1
    · refine Or.inr fun j hj => ?_
      by_cases j0 : j = 0
      · exact Or.inl j0
      · refine Or.inr fun e' => ?_
        have r1 := h.rg x hx
        have r2 := h.rg y hy
        rw [Nat.mod_eq_of_lt (by omega)] at e'
        rcases h.dj' hx hy with rfl | h3
        · omega
        · rcases h3 e with h3 | h3 <;> omega
    · exact Or.inl e
  · have r2 := h.rg y hy
    obtain ⟨x, hx, e1, e2, e3⟩ := h.cv y.1 (if y.2.1 = 0 then s.1.getD y.1 0 - 1 else y.2.1 - 1) (by split <;> omega)
    refine ⟨x, hx, ?_⟩
    have r1 := h.rg x hx
    change (x.1, (x.2.1 + x.2.2) % s.1.getD x.1 0) = _
    rw [e1] at r1 ⊢
    refine Prod.ext rfl ?_
    change (x.2.1 + x.2.2) % s.1.getD y.1 0 = y.2.1
    split at e2
    · rename_i h0
      rw [if_pos h0] at e3
      have : x.2.1 + x.2.2 = s.1.getD y.1 0 := by omega
      rw [this, Nat.mod_self, h0]
    · rename_i h0
      rw [if_neg h0] at e3
      have : x.2.1 + x.2.2 = y.2.1 := by
        rcases h.dj' hx hy with rfl | h3
        · omega
        · rcases h3 e1 with h3 | h3 <;> omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨x, hx, e1, -⟩ := h.cv v 0 (h.ps v hv)
    exact ⟨x, hx, e1⟩
  · rw [List.Nodup, List.pairwise_map]
    refine (List.Pairwise.imp_of_mem (fun {x y} hx hy (h3 : Dj x y) e => ?_) h.dj)
    have r1 := h.rg x hx
    have r2 := h.rg y hy
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    rcases h3 e1 with h3 | h3 <;> omega
lemma cut_split (i o n d : ℕ) : ∀ C : List Cn, (∃ x ∈ C, x.1 = i ∧ x.2.1 < o ∧ o < x.2.1 + x.2.2) →
    ∃ A B p a, C = A ++ (i, p, a) :: B ∧ p < o ∧ o < p + a ∧
      cut C i o n d = A ++ (i, p, o - p) :: (n, 0, d) :: (i, o, p + a - o) :: B := by
  intro C
  induction C with
  | nil => rintro ⟨x, hx, -⟩; exact absurd hx List.not_mem_nil
  | cons c C ih =>
    rintro ⟨x, hx, h1, h2, h3⟩
    by_cases h : c.1 = i ∧ c.2.1 < o ∧ o < c.2.1 + c.2.2
    · refine ⟨[], C, c.2.1, c.2.2, ?_, h.2.1, h.2.2, ?_⟩
      · rw [List.nil_append, ← h.1]
      · have : (c.1 == i && Nat.blt c.2.1 o && Nat.blt o (c.2.1 + c.2.2)) = true := by
          simp [h.1, h.2.1, h.2.2]
        rw [cut, this]; rfl
    · obtain ⟨A, B, p, a, e, l1, l2, e2⟩ := ih (by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd ⟨h1, h2, h3⟩ h
        · exact ⟨x, hx, h1, h2, h3⟩)
      refine ⟨c :: A, B, p, a, by rw [e]; rfl, l1, l2, ?_⟩
      have : (c.1 == i && Nat.blt c.2.1 o && Nat.blt o (c.2.1 + c.2.2)) = false := by
        rw [Bool.eq_false_iff]; intro h'
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h'
        exact h ⟨h'.1.1, h'.1.2, h'.2⟩
      rw [cut, this, e2]; rfl
lemma Slit.start {s : St} (h : Slit s) {x : Cn} (hx : x ∈ s.2.2) : used s.2.1 x.1 x.2.1 = true := by
  have key : ∀ y : Cn, Lk s.1 s.2.1 y x → used s.2.1 x.1 x.2.1 = true := fun y hy => by
    rw [used, List.any_eq_true]
    rcases hy with hy | hy
    · exact ⟨_, hy, by simp⟩
    · exact ⟨_, hy, by simp⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hc := List.isChain_iff_getElem.mp h.ch
  rcases i with _ | i
  · have h1 := hc (s.2.2.length - 1) (by simp; omega)
    obtain ⟨a, l, hl⟩ := h.hd
    have e : s.2.2.length - 1 + 1 = s.2.2.length := by omega
    have h2 : Lk s.1 s.2.1 ((s.2.2 ++ [(0, 0, 0)])[s.2.2.length - 1]'(by simp)) (s.2.2[0]) := by
      have h4 : s.2.2[0] = (0, 0, a) := by simp [hl]
      rw [h4]
      have h5 : (s.2.2 ++ [((0, 0, 0) : Cn)])[s.2.2.length - 1 + 1]'(by simp; omega) = (0, 0, 0) := by
        simp [e]
      rw [h5] at h1; exact h1
    exact key _ h2
  · have h1 := hc i (by simp; omega)
    rw [List.getElem_append_left hi] at h1
    exact key _ h1
lemma Slit.step {s : St} (h : Slit s) {i o d : ℕ} (ho : o < s.1.getD i 0) (hu : used s.2.1 i o = false) (hd : 0 < d) :
    Slit (step s i o d) := by
  obtain ⟨x, hx, e1, e2, e3⟩ := h.cv i o ho
  have e2' : x.2.1 < o := by
    refine lt_of_le_of_ne e2 fun e => ?_
    have := h.start hx
    rw [e1, e, hu] at this; exact Bool.false_ne_true this
  obtain ⟨A, B, p, a, hC, l1, l2, hc⟩ := cut_split i o s.1.length d _ ⟨x, hx, e1, e2', e3⟩
  have hi := getD_lt ho
  have gl : ∀ v < s.1.length, (s.1 ++ [d]).getD v 0 = s.1.getD v 0 := fun v hv => by
    rw [List.getD_append _ _ _ _ hv]
  have gn : (s.1 ++ [d]).getD s.1.length 0 = d := by
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  have rc := h.rg (i, p, a) (hC ▸ by simp)
  simp only at rc
  have old : ∀ x ∈ s.2.2, x.1 < s.1.length := fun x hx => by
    have := h.rg x hx; exact getD_lt (o := x.2.1) (by omega)
  have fo : ∀ x ∈ s.2.2, fin (s.1 ++ [d]) x = fin s.1 x := fun x hx => by
    unfold fin; rw [gl _ (old x hx)]
  have lk : ∀ x ∈ s.2.2, ∀ y, Lk s.1 s.2.1 x y → Lk (s.1 ++ [d]) (((i, o), (s.1.length, 0)) :: s.2.1) x y :=
    fun x hx y hy => by
      unfold Lk; rw [fo x hx]
      exact hy.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
  have mA : ∀ x ∈ A, x ∈ s.2.2 := fun x hx => hC ▸ List.mem_append_left _ hx
  have mB : ∀ x ∈ B, x ∈ s.2.2 := fun x hx => hC ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hx)
  have mc : (i, p, a) ∈ s.2.2 := hC ▸ List.mem_append_right _ List.mem_cons_self
  have dj := h.dj
  rw [hC, List.pairwise_append, List.pairwise_cons] at dj
  obtain ⟨d1, ⟨d2, d3⟩, d4⟩ := dj
  have ch := h.ch
  rw [hC, List.append_assoc, List.cons_append, List.isChain_split] at ch
  obtain ⟨c1, c2⟩ := ch
  have lift : ∀ l : List Cn, (∀ x ∈ l, x ∈ s.2.2) → ∀ z, List.IsChain (Lk s.1 s.2.1) (l ++ [z]) →
      List.IsChain (Lk (s.1 ++ [d]) (((i, o), (s.1.length, 0)) :: s.2.1)) (l ++ [z]) := fun l => by
    induction l with
    | nil => intro _ z _; exact List.isChain_singleton _
    | cons x l ih =>
      intro hl z hz
      rw [List.cons_append, List.isChain_cons] at hz ⊢
      exact ⟨fun y hy => lk x (hl x List.mem_cons_self) y (hz.1 y hy),
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) z hz.2⟩
  have swap : ∀ (l : List Cn) (R : Cn → Cn → Prop) (z w : Cn), (∀ x, R x z → R x w) →
      List.IsChain R (l ++ [z]) → List.IsChain R (l ++ [w]) := fun l R z w hw hz => by
    rw [List.isChain_append] at hz ⊢
    refine ⟨hz.1, List.isChain_singleton _, fun x hx y hy => ?_⟩
    obtain rfl : w = y := by simpa using hy
    exact hw x (hz.2.2 x hx z (by simp))
  rw [List.isChain_cons] at c2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∃ a l, cut _ _ _ _ _ = _
    rw [hc]
    obtain ⟨a', l, hl⟩ := h.hd
    rcases A with _ | ⟨y, A⟩
    · rw [hC] at hl
      have := (List.cons.inj hl).1
      simp only [Prod.mk.injEq] at this
      exact ⟨o - p, (s.1.length, 0, d) :: (i, o, p + a - o) :: B, by rw [this.1, this.2.1]; rfl⟩
    · rw [hC] at hl
      have := (List.cons.inj hl).1
      exact ⟨a', _, by rw [this]; rfl⟩
  · change List.IsChain (Lk (s.1 ++ [d]) (((i, o), (s.1.length, 0)) :: s.2.1)) (cut _ _ _ _ _ ++ _)
    rw [hc, List.append_assoc, List.cons_append, List.isChain_split]
    refine ⟨swap A _ (i, p, a) _ (fun x hx => hx) (lift A mA _ c1), ?_⟩
    rw [List.cons_append, List.cons_append, List.isChain_cons, List.isChain_cons, List.isChain_cons]
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, lift B mB _ c2.2⟩
    · obtain rfl := Option.mem_some_iff.mp hy
      refine Or.inl ?_
      have : fin (s.1 ++ [d]) (i, p, o - p) = (i, o) := by
        unfold fin; simp only
        rw [gl i hi, Nat.add_sub_cancel' l1.le, Nat.mod_eq_of_lt ho]
      rw [this]; exact List.mem_cons_self
    · obtain rfl := Option.mem_some_iff.mp hy
      refine Or.inr ?_
      have : fin (s.1 ++ [d]) (s.1.length, 0, d) = (s.1.length, 0) := by
        unfold fin; simp only
        rw [gn, Nat.zero_add, Nat.mod_self]
      rw [this]; exact List.mem_cons_self
    · have := lk _ mc y (c2.1 y hy)
      have e : fin (s.1 ++ [d]) (i, o, p + a - o) = fin (s.1 ++ [d]) (i, p, a) := by
        unfold fin; simp only
        rw [Nat.add_sub_cancel' l2.le]
      unfold Lk at this ⊢; rw [e]; exact this
  · change ∀ x ∈ cut _ _ _ _ _, 0 < x.2.2 ∧ x.2.1 + x.2.2 ≤ (s.1 ++ [d]).getD x.1 0
    rw [hc]
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | rfl | rfl | hx
    · rw [gl _ (old x (mA x hx))]; exact h.rg x (mA x hx)
    · simp only; rw [gl i hi]; omega
    · simp only; rw [gn]; omega
    · simp only; rw [gl i hi]; omega
    · rw [gl _ (old x (mB x hx))]; exact h.rg x (mB x hx)
  · change (cut _ _ _ _ _).Pairwise Dj
    rw [hc, List.pairwise_append]
    simp only [List.pairwise_cons, List.mem_cons]
    refine ⟨d1, ⟨?_, ?_, ?_, d3⟩, ?_⟩
    · rintro y (rfl | rfl | hy) e
      · exact absurd e hi.ne
      · simp only; omega
      · have := d2 y hy e; simp only at this ⊢; omega
    · rintro y (rfl | hy) e
      · exact absurd e hi.ne'
      · exact absurd e (old y (mB y hy)).ne'
    · intro y hy e
      have := d2 y hy e; simp only at this ⊢; omega
    · rintro x hx y (rfl | rfl | rfl | hy) e
      · have := d4 x hx (i, p, a) List.mem_cons_self e; simp only at this ⊢; omega
      · exact absurd e (old x (mA x hx)).ne
      · have := d4 x hx (i, p, a) List.mem_cons_self e; simp only at this ⊢; omega
      · exact d4 x hx y (List.mem_cons_of_mem _ hy) e
  · change ∀ v q, q < (s.1 ++ [d]).getD v 0 → ∃ x ∈ cut _ _ _ _ _, _
    rw [hc]
    intro v q hq
    have hv := getD_lt hq
    rw [List.length_append, List.length_singleton] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
    · rw [gl v hv] at hq
      obtain ⟨x, hx, f1, f2, f3⟩ := h.cv v q hq
      rw [hC, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact ⟨x, by simp [hx], f1, f2, f3⟩
      · simp only at f1 f2 f3
        by_cases hq' : q < o
        · exact ⟨(i, p, o - p), by simp, f1, f2, by simp only; omega⟩
        · exact ⟨(i, o, p + a - o), by simp, f1, by simp only; omega, by simp only; omega⟩
      · exact ⟨x, by simp [hx], f1, f2, f3⟩
    · rw [gn] at hq
      exact ⟨(s.1.length, 0, d), by simp, rfl, Nat.zero_le _, by simp only; omega⟩
  · change ∀ v < (s.1 ++ [d]).length, 0 < (s.1 ++ [d]).getD v 0
    intro v hv
    rw [List.length_append, List.length_singleton] at hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
    · rw [gl v hv]; exact h.ps v hv
    · rw [gn]; exact hd
/-! ## Faster evaluation of the checks -/
def fN {β : Type*} : List ℕ → (List ℕ → β) → β
  | [], k => k []
  | a :: l, k => force a fun a => fN l fun l => k (a :: l)
def fE {β : Type*} : Ed → (Ed → β) → β
  | [], k => k []
  | e :: l, k => force e.1.1 fun a => force e.1.2 fun b => force e.2.1 fun c => force e.2.2 fun d =>
    fE l fun l => k (((a, b), c, d) :: l)
def fC {β : Type*} : List Cn → (List Cn → β) → β
  | [], k => k []
  | e :: l, k => force e.1 fun a => force e.2.1 fun b => force e.2.2 fun c => fC l fun l => k ((a, b, c) :: l)
def fS {β : Type*} (s : St) (k : St → β) : β := fN s.1 fun a => fE s.2.1 fun b => fC s.2.2 fun c => k (a, b, c)
lemma fE_eq {β : Type*} : ∀ (l : Ed) (k : Ed → β), fE l k = k l := fun l => by
  induction l with
  | nil => intro k; rfl
  | cons a l ih => intro k; rw [fE, force_eq, force_eq, force_eq, force_eq, ih]
lemma fS_eq {β : Type*} (s : St) (k : St → β) : fS s k = k s := by
  have h1 : ∀ (l : List ℕ) (k : List ℕ → β), fN l k = k l := fun l => by
    induction l with
    | nil => intro k; rfl
    | cons a l ih => intro k; rw [fN, force_eq, ih]
  have h3 : ∀ (l : List Cn) (k : List Cn → β), fC l k = k l := fun l => by
    induction l with
    | nil => intro k; rfl
    | cons a l ih => intro k; rw [fC, force_eq, force_eq, force_eq, ih]
  rw [fS, h1, fE_eq, h3]
def usedF (i o : ℕ) : Ed → Bool
  | [] => false
  | e :: l => (Nat.beq e.1.1 i && Nat.beq e.1.2 o) || (Nat.beq e.2.1 i && Nat.beq e.2.2 o) || usedF i o l
lemma beqN (a b : ℕ) : Nat.beq a b = (a == b) := by rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
lemma usedF_eq (i o : ℕ) (E : Ed) : usedF i o E = used E i o := by
  induction E with
  | nil => rfl
  | cons e l ih => rw [usedF, ih, used, used, List.any_cons, beqN, beqN, beqN, beqN]; rfl
def closF (dg : List ℕ) (E : Ed) : Ed :=
  fE (zstep dg (E ++ E.map Prod.swap)) fun M => fE (zstep dg M) fun M => fE (zstep dg M) fun M =>
  fE (zstep dg M) fun M => fE (zstep dg M) fun M => fE (zstep dg M) fun M => zstep dg M
lemma closF_eq (dg : List ℕ) (E : Ed) : closF dg E = clos dg E := by
  unfold closF clos; simp only [fE_eq]
def leafS (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (s : St) : Bool :=
  fE (closF s.1 s.2.1) fun M => bad s.1 M Q R || match Ws.lookup (key s) with
    | none => false
    | some (.cen x o) => cenb s.1 M x o
    | some (.tab R j σ) => wit tb j σ R s
/-- The end point of the walk alone, as one natural number modulo 10000. -/
def runP : List Cn → ℕ → ℕ → Bool
  | [], p, _ => Nat.beq (Nat.mod p 10000) 0
  | c :: l, p, k => force (Nat.mod (Nat.add k c.2.2) 6) fun m =>
    force (Nat.add p (Nat.mod (Nat.div 990199009999009901000001 (Nat.pow 10000 m)) 10000)) fun p => runP l p (Nat.add m 3)
lemma runP_of : ∀ (C : List Cn) (p k k' : ℕ) (X Y A : ℤ), k % 6 = k' % 6 → (p : ℤ) % 10000 = (X + 100 * Y) % 10000 →
    run C X Y k A = true → runP C p k' = true := by
  intro C
  induction C with
  | nil =>
    intro p k k' X Y A hk hp h
    unfold run at h
    unfold runP
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [Nat.beq_eq]
    change p % 10000 = 0
    omega
  | cons c l ih =>
    intro p k k' X Y A hk hp h
    unfold run at h
    unfold runP
    rw [force_eq, force_eq]
    have e : Nat.mod (Nat.add k' c.2.2) 6 = (k + c.2.2) % 6 := by change (k' + c.2.2) % 6 = _; omega
    rw [e]
    have hm : (k + c.2.2) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    change runP l (p + 990199009999009901000001 / 10000 ^ ((k + c.2.2) % 6) % 10000) ((k + c.2.2) % 6 + 3) = true
    generalize (k + c.2.2) % 6 = m at hm h ⊢
    interval_cases m <;> refine ih _ _ _ _ _ _ (by norm_num) ?_ h <;> push_cast <;> norm_num <;> omega
def cutN (i o n d : ℕ) : List Cn → List Cn
  | [] => []
  | c :: l => bif Nat.beq c.1 i && Nat.blt c.2.1 o && Nat.blt o (Nat.add c.2.1 c.2.2) then
      (i, c.2.1, Nat.sub o c.2.1) :: (n, 0, d) :: (i, o, Nat.sub (Nat.add c.2.1 c.2.2) o) :: l else c :: cutN i o n d l
lemma cutN_eq (i o n d : ℕ) (C : List Cn) : cutN i o n d C = cut C i o n d := by
  induction C with
  | nil => rfl
  | cons c l ih => unfold cutN cut; rw [ih, beqN]; rfl
lemma cut_length (i o n d : ℕ) (C : List Cn) : (cut C i o n d).length ≤ C.length + 2 := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons c l ih =>
    unfold cut
    cases (c.1 == i && Nat.blt c.2.1 o && Nat.blt o (c.2.1 + c.2.2))
    · rw [cond_false, List.length_cons, List.length_cons]; omega
    · rw [cond_true]; simp only [List.length_cons]; omega
def goL (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (s : St) : Bool :=
  bif shut' s.2.2 then fS s (leafS tb Q R Ws) else true
/-- The last leaf: the end point is read before the state is built. -/
def goN (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (s : St) (i o d : ℕ) : Bool :=
  bif runP (cutN i o s.1.length d s.2.2) 0 0 then fS (step s i o d) (goL tb Q R Ws) else true
lemma goN_eq {tb Q R Ws} {s : St} (_ : s.2.2.length ≤ 38) (i o d : ℕ) :
    goN tb Q R Ws s i o d = goL tb Q R Ws (step s i o d) := by
  unfold goN
  rw [cutN_eq, fS_eq]
  cases h : runP (cut s.2.2 i o s.1.length d) 0 0
  · rw [cond_false]
    unfold goL
    change _ = bif shut' (cut s.2.2 i o s.1.length d) then _ else true
    have h1 : shut' (cut s.2.2 i o s.1.length d) = false := by
      by_contra h2
      rw [runP_of _ 0 0 0 0 0 0 rfl rfl (Bool.not_eq_false _ ▸ h2)] at h
      cases h
    rw [h1, cond_false]
  · rfl
def leavesF (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (H : List ℕ) : List ℕ → ℕ → St → Bool
  | [], _, s => goL tb Q R Ws s
  | d :: ds, last, s => H.all fun i => (List.range (s.1.getD i 0)).all fun o =>
      Nat.ble (8 * i + o) last || usedF i o s.2.1 || bif ds.isEmpty then goN tb Q R Ws s i o d else
        fS (step s i o d) (leavesF tb Q R Ws H ds (match ds with | [] => 0 | e :: _ => bif d == e then 8 * i + o else 0))
/-- The degrees of `s` and `ds` have mean 6. -/
def Mean (ds : List ℕ) (s : St) : Prop := s.1.sum + ds.sum = 6 * (s.1.length + ds.length)
lemma Mean.step {d ds} {s : St} (h : Mean (d :: ds) s) (i o : ℕ) : Mean ds (step s i o d) := by
  unfold Mean at h ⊢
  change (s.1 ++ [d]).sum + ds.sum = 6 * ((s.1 ++ [d]).length + ds.length)
  rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton]
  rw [List.sum_cons, List.length_cons] at h
  omega
def leavesT (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (H ds : List ℕ) (l : ℕ) (s : St) : Bool :=
  Nat.beq (s.1.sum + ds.sum) (6 * (s.1.length + ds.length)) && Nat.ble (s.2.2.length + 2 * ds.length) 30 && leavesF tb Q R Ws H ds l s
def nodeF (i d : ℕ) (pl : ℕ → Bool) (Q R : List (ℕ × ℕ)) (k : St → Bool) (s : St) (o : ℕ) : Bool :=
  !pl o || usedF i o s.2.1 || fS (step s i o d) fun s => fE (closF s.1 s.2.1) (fun M => bad s.1 M Q R) || k s
/-- `F` implies `k` on slit trees. -/
def Im (F k : St → Bool) : Prop := ∀ s, Slit s → F s = true → k s = true
lemma goL_im {tb Q R Ws} {s : St} (h : Slit s) (q : Mean [] s) (hF : goL tb Q R Ws s = true) :
    leaf tb Q R Ws s = true := by
  unfold goL at hF
  unfold leaf
  rw [h.ok (by simpa [Mean] using q), Bool.and_true]
  rw [fS_eq] at hF
  unfold leafS at hF
  rw [fE_eq, closF_eq] at hF
  exact hF
lemma leavesF_im {tb Q R Ws} (H : List ℕ) : ∀ (ds : List ℕ), (∀ d ∈ ds, 0 < d) → ∀ last s, Slit s → Mean ds s → s.2.2.length + 2 * ds.length ≤ 40 →
    leavesF tb Q R Ws H ds last s = true → leaves (leaf tb Q R Ws) H ds last s = true := fun ds => by
  induction ds with
  | nil => exact fun _ _ _ hs hq _ hF => goL_im hs hq hF
  | cons d ds ih =>
    intro hd last s hs hq hl hF
    rw [List.length_cons] at hl
    unfold leavesF at hF
    unfold leaves
    rw [List.all_eq_true] at hF ⊢
    intro i hi
    have hF := hF i hi
    rw [List.all_eq_true] at hF ⊢
    intro o ho
    have hF := hF o ho
    rw [usedF_eq] at hF
    rw [Bool.or_eq_true] at hF ⊢
    rcases hF with hF | hF
    · exact Or.inl hF
    · by_cases hu : used s.2.1 i o = true
      · exact Or.inl (by rw [hu, Bool.or_true])
      · refine Or.inr (ih (fun d hd' => hd d (List.mem_cons_of_mem _ hd')) _ _
          (hs.step (List.mem_range.mp ho) (Bool.eq_false_iff.mpr hu) (hd d List.mem_cons_self)) (hq.step i o)
          (by have := cut_length i o s.1.length d s.2.2; change (cut _ _ _ _ _).length + _ ≤ _; omega) ?_)
        cases ds with
        | nil => exact (goN_eq (by omega) i o d).symm.trans hF
        | cons e ds => exact (fS_eq _ _).symm.trans hF
lemma leavesT_im {tb Q R Ws} {H ds : List ℕ} {l : ℕ} (hd : ∀ d ∈ ds, 0 < d) :
    Im (leavesT tb Q R Ws H ds l) (leaves (leaf tb Q R Ws) H ds l) := fun s hs hF => by
  unfold leavesT at hF
  rw [Bool.and_eq_true, Bool.and_eq_true] at hF
  exact leavesF_im H ds hd l s hs (Nat.eq_of_beq_eq_true hF.1.1) ((Nat.le_of_ble_eq_true hF.1.2).trans (by norm_num)) hF.2
lemma nodeF_im {F k : St → Bool} (h : Im F k) {i d pl Q R} (hd : 0 < d) {s : St} (hs : Slit s) (n : ℕ)
    (hn : s.1.getD i 0 = n) (hF : ∀ o < n, nodeF i d pl Q R F s o = true) : node i d pl Q R k s = true := by
  unfold node
  rw [List.all_eq_true]
  intro o ho
  have h1 := hF o (hn ▸ List.mem_range.mp ho)
  unfold nodeF at h1
  rw [usedF_eq, fS_eq, fE_eq, closF_eq] at h1
  rw [Bool.or_eq_true] at h1 ⊢
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · by_cases hu : used s.2.1 i o = true
    · exact Or.inl (by rw [hu, Bool.or_true])
    · refine Or.inr ?_
      rw [Bool.or_eq_true] at h1 ⊢
      exact h1.imp id (h _ (hs.step (List.mem_range.mp ho) (Bool.eq_false_iff.mpr hu) hd))
def nodeG (i d : ℕ) (pl : ℕ → Bool) (Q R : List (ℕ × ℕ)) (k : St → Bool) (s : St) : Bool :=
  (List.range (s.1.getD i 0)).all (nodeF i d pl Q R k s)
lemma nodeG_im {F k : St → Bool} (h : Im F k) {i d pl Q R} (hd : 0 < d) :
    Im (nodeG i d pl Q R F) (node i d pl Q R k) := fun s hs hF =>
  nodeF_im h hd hs _ rfl fun o ho => List.all_eq_true.mp hF o (List.mem_range.mpr ho)
lemma dl_pos (a b : ℕ) : ∀ d ∈ dl a b, 0 < d := fun d hd => by
  unfold dl at hd
  rcases List.mem_append.mp hd with h | h <;> rw [List.eq_of_mem_replicate h] <;> norm_num
lemma base_slit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Slit (base a b) := by
  refine ⟨⟨a, _, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change List.IsChain _ [(0, 0, a), (1, 0, b), (0, 0, 0)]
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    refine ⟨Or.inl ?_, Or.inr ?_, List.isChain_singleton _⟩
    · simp [fin, base]
    · simp [fin, base]
  · intro x hx
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [base, ha, hb]
  · change List.Pairwise Dj [(0, 0, a), (1, 0, b)]
    simp [Dj]
  · intro v o ho
    have hv := getD_lt ho
    change v < 2 at hv
    interval_cases v
    · exact ⟨(0, 0, a), List.mem_cons_self, rfl, Nat.zero_le _, by simpa [base] using ho⟩
    · exact ⟨(1, 0, b), List.mem_cons_of_mem _ List.mem_cons_self, rfl, Nat.zero_le _, by simpa [base] using ho⟩
  · intro v hv
    change v < 2 at hv
    interval_cases v
    · exact ha
    · exact hb
def loF (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (z : ℕ) : List ℕ → List ℕ → St → Bool
  | _, [], s => goL tb Q R Ws s
  | Ms, d :: ds, s =>
    (([0, 1, 2] ++ (bif d == 5 then Ms else [])).all fun i => (List.range (s.1.getD i 0)).all fun o =>
      usedF i o s.2.1 || bif ds.isEmpty then goN tb Q R Ws s i o d else fS (step s i o d) (loF tb Q R Ws z Ms ds)) &&
    (d != 5 || [1, 6, (z + 6) % 7, (z + 1) % 7].all fun p => usedF 0 p s.2.1 || (Nat.blt p (s.1.getD 0 0) &&
      fS (step s 0 p 6) fun s' => (List.range 6).all fun o => usedF s.1.length o s'.2.1 ||
        bif ds.isEmpty then goN tb Q R Ws s' s.1.length o d else
          fS (step s' s.1.length o d) (loF tb Q R Ws z (Ms ++ [s.1.length]) ds)))
/-- The first list has mean 6 with the state, and stays so when a vertex of degree 6 is added. -/
lemma Mean.six {ds} {s : St} (h : Mean ds s) (i o : ℕ) : Mean ds (Structure.step s i o 6) := by
  unfold Mean at h ⊢
  change (s.1 ++ [6]).sum + ds.sum = 6 * ((s.1 ++ [6]).length + ds.length)
  rw [List.sum_append, List.length_append, List.sum_singleton, List.length_singleton]
  omega
lemma loF_im {tb Q R Ws} (z : ℕ) : ∀ (ds : List ℕ), (∀ d ∈ ds, 0 < d) → ∀ Ms s, Slit s → Mean ds s →
    s.2.2.length + 4 * ds.length ≤ 40 → loF tb Q R Ws z Ms ds s = true → lo (leaf tb Q R Ws) z Ms ds s = true := fun ds => by
  induction ds with
  | nil => exact fun _ _ _ hs hq _ hF => goL_im hs hq hF
  | cons d ds ih =>
    intro hd Ms s hs hq hl hF
    rw [List.length_cons] at hl
    have ih := ih fun d hd' => hd d (List.mem_cons_of_mem _ hd')
    have d0 := hd d List.mem_cons_self
    have cl : ∀ (s : St) i o d, (step s i o d).2.2.length ≤ s.2.2.length + 2 := fun s i o d => cut_length i o _ d _
    have nx : ∀ Ms (s : St) i o, s.2.2.length ≤ 38 → (bif ds.isEmpty then goN tb Q R Ws s i o d else
        fS (step s i o d) (loF tb Q R Ws z Ms ds)) = loF tb Q R Ws z Ms ds (step s i o d) := by
      intro Ms s i o hl'
      cases ds with
      | nil => exact goN_eq hl' i o d
      | cons e ds => exact fS_eq _ _
    unfold loF at hF
    unfold lo
    rw [Bool.and_eq_true] at hF ⊢
    refine ⟨?_, ?_⟩
    · have hF := hF.1
      rw [List.all_eq_true] at hF ⊢
      intro i hi
      have hF := hF i hi
      rw [List.all_eq_true] at hF ⊢
      intro o ho
      have hF := hF o ho
      rw [usedF_eq, nx _ _ _ _ (by omega)] at hF
      by_cases hu : used s.2.1 i o = true
      · rw [hu, Bool.true_or]
      · rw [Bool.eq_false_iff.mpr hu, Bool.false_or] at hF ⊢
        exact ih _ _ (hs.step (List.mem_range.mp ho) (Bool.eq_false_iff.mpr hu) d0) (hq.step i o) (by have := cl s i o d; omega) hF
    · have hF := hF.2
      rw [Bool.or_eq_true] at hF ⊢
      refine hF.imp id fun hF => ?_
      rw [List.all_eq_true] at hF ⊢
      intro p hp
      have hF := hF p hp
      rw [usedF_eq] at hF
      by_cases hu : used s.2.1 0 p = true
      · rw [hu, Bool.true_or]
      · rw [Bool.eq_false_iff.mpr hu, Bool.false_or, Bool.and_eq_true, fS_eq] at hF
        rw [Bool.eq_false_iff.mpr hu, Bool.false_or]
        have h1 := hs.step (Nat.blt_eq.mp hF.1) (Bool.eq_false_iff.mpr hu) (d := 6) (by norm_num)
        have hF := hF.2
        rw [List.all_eq_true] at hF ⊢
        intro o ho
        have hF := hF o ho
        rw [usedF_eq, nx _ _ _ _ (by have := cl s 0 p 6; omega)] at hF
        by_cases hu : used (step s 0 p 6).2.1 s.1.length o = true
        · rw [hu, Bool.true_or]
        · rw [Bool.eq_false_iff.mpr hu, Bool.false_or] at hF ⊢
          refine ih _ _ (h1.step ?_ (Bool.eq_false_iff.mpr hu) d0) ((hq.six 0 p).step _ o)
            (by have := cl s 0 p 6; have := cl (step s 0 p 6) s.1.length o d; omega) hF
          change o < (s.1 ++ [6]).getD s.1.length 0
          rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
          exact List.mem_range.mp ho
def loT (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (z : ℕ) (Ms ds : List ℕ) (s : St) : Bool :=
  Nat.beq (s.1.sum + ds.sum) (6 * (s.1.length + ds.length)) && Nat.ble (s.2.2.length + 4 * ds.length) 40 && loF tb Q R Ws z Ms ds s
lemma loT_im {tb Q R Ws z} {Ms ds : List ℕ} (hd : ∀ d ∈ ds, 0 < d) :
    Im (loT tb Q R Ws z Ms ds) (lo (leaf tb Q R Ws) z Ms ds) := fun s hs hF => by
  unfold loT at hF
  rw [Bool.and_eq_true, Bool.and_eq_true] at hF
  refine loF_im z ds hd Ms s hs (Nat.eq_of_beq_eq_true hF.1.1) ?_ hF.2
  have := Nat.le_of_ble_eq_true hF.1.2
  omega
lemma lo_im {tb : ℕ → Tab} {W : Wl} {m : ℕ} {ds : List ℕ} (hm : 0 < m) (hd : ∀ d ∈ ds, 0 < d)
    (hF : ∀ o < 7, nodeF 0 7 pA qL [] (fun s => nodeG 0 m (fun o => o == 1 || o == 6) qL [] (nodeG 3 5 pA qL []
    (loT tb qL [] W (zp s) [3] ds)) s) (base 7 7) o = true) : sLO tb W m ds = true :=
  nodeF_im (k := fun s => node 0 m (fun o => o == 1 || o == 6) qL [] (node 3 5 pA qL []
    (lo (leaf tb qL [] W) (zp s) [3] ds)) s) (fun s hs h => nodeG_im (nodeG_im (loT_im hd)
      (by norm_num)) hm s hs h) (by norm_num) (base_slit (by norm_num) (by norm_num)) 7 rfl hF
lemma nodeG_all {i d pl Q R k s} (n : ℕ) (hn : s.1.getD i 0 = n) (h : ∀ o < n, nodeF i d pl Q R k s o = true) :
    nodeG i d pl Q R k s = true := List.all_eq_true.mpr fun o ho => h o (hn ▸ List.mem_range.mp ho)
lemma nodeF_all {i d pl Q R s o} {K : ℕ → St → Bool} {K' : St → Bool} {n : ℕ} (h0 : 0 < n)
    (h : (∀ a < n, K a (step s i o d) = true) → K' (step s i o d) = true)
    (H : ∀ a < n, nodeF i d pl Q R (K a) s o = true) : nodeF i d pl Q R K' s o = true := by
  unfold nodeF at H ⊢
  simp only [fS_eq] at H ⊢
  generalize (!pl o || usedF i o s.2.1) = b at H ⊢
  generalize (fE _ _ : Bool) = c at H ⊢
  cases b
  · cases c
    · exact h H
    · rfl
  · rfl
lemma nodeF_one {i d pl Q R s o i₂ d₂ pl₂ F} (n : ℕ) (h0 : 0 < n) (hn : (step s i o d).1.getD i₂ 0 = n)
    (H : ∀ a < n, nodeF i d pl Q R (fun s => nodeF i₂ d₂ pl₂ Q R F s a) s o = true) :
    nodeF i d pl Q R (nodeG i₂ d₂ pl₂ Q R F) s o = true :=
  nodeF_all (K := fun a s => nodeF i₂ d₂ pl₂ Q R F s a) h0 (nodeG_all n hn) H
lemma lt4 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ a < 4, P a := fun a ha => by interval_cases a <;> assumption
lemma lt5 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) :
    ∀ a < 5, P a := fun a ha => by interval_cases a <;> assumption
lemma lt6 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ a < 6, P a := fun a ha => by interval_cases a <;> assumption
lemma lt7 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ a < 7, P a := fun a ha => by interval_cases a <;> assumption
lemma lt13 {P : ℕ → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) 
    (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) :
    ∀ a < 13, P a := fun a ha => by interval_cases a <;> assumption
lemma nodeF_sp {F : St → Bool} {K : ℕ → St → Bool} {n : ℕ} (h0 : 0 < n) (h : ∀ s, (∀ c < n, K c s = true) → F s = true)
    {i d pl Q R s o} (H : ∀ c < n, nodeF i d pl Q R (K c) s o = true) : nodeF i d pl Q R F s o = true :=
  nodeF_all h0 (h _) H
/-- The part of the first leaves at the places `o` congruent to `c` modulo 7. -/
def leavesU (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (H : List ℕ) (l : ℕ) (c : ℕ) :
    List ℕ → St → Bool
  | [], s => leavesT tb Q R Ws H [] l s
  | d :: ds, s => (Nat.beq (s.1.sum + (d :: ds).sum) (6 * (s.1.length + (d :: ds).length)) &&
      Nat.ble (s.2.2.length + 2 * (d :: ds).length) 30) && H.all fun i => (List.range (s.1.getD i 0)).all fun o =>
      !Nat.beq (Nat.mod o 7) c || (Nat.ble (8 * i + o) l || usedF i o s.2.1 || bif ds.isEmpty then goN tb Q R Ws s i o d else
        fS (step s i o d) (leavesF tb Q R Ws H ds (match ds with | [] => 0 | e :: _ => bif d == e then 8 * i + o else 0)))
lemma leaves_sp {tb Q R Ws H l ds s} (h : ∀ c < 7, leavesU tb Q R Ws H l c ds s = true) :
    leavesT tb Q R Ws H ds l s = true := by
  cases ds with
  | nil => exact h 0 (by norm_num)
  | cons d ds =>
    unfold leavesU at h
    unfold leavesT leavesF
    rw [Bool.and_eq_true]
    refine ⟨((Bool.and_eq_true _ _).mp (h 0 (by norm_num))).1, ?_⟩
    rw [List.all_eq_true]
    intro i hi
    rw [List.all_eq_true]
    intro o ho
    have h1 := ((Bool.and_eq_true _ _).mp (h (o % 7) (Nat.mod_lt _ (by norm_num)))).2
    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1 i hi) o ho
    rw [show Nat.beq (Nat.mod o 7) (o % 7) = true from Nat.beq_refl _, Bool.not_true, Bool.false_or] at h2
    exact h2
def loU (tb : ℕ → Tab) (Q R : List (ℕ × ℕ)) (Ws : List (List ℕ × Wt)) (z : ℕ) (Ms : List ℕ) (c : ℕ) : List ℕ → St → Bool
  | [], s => loT tb Q R Ws z Ms [] s
  | d :: ds, s => (Nat.beq (s.1.sum + (d :: ds).sum) (6 * (s.1.length + (d :: ds).length)) &&
      Nat.ble (s.2.2.length + 4 * (d :: ds).length) 40) &&
    ((([0, 1, 2] ++ (bif d == 5 then Ms else [])).all fun i => (List.range (s.1.getD i 0)).all fun o =>
      !Nat.beq (Nat.mod o 7) c ||
        (usedF i o s.2.1 || bif ds.isEmpty then goN tb Q R Ws s i o d else fS (step s i o d) (loF tb Q R Ws z Ms ds))) &&
    (d != 5 || [1, 6, (z + 6) % 7, (z + 1) % 7].all fun p => usedF 0 p s.2.1 || (Nat.blt p (s.1.getD 0 0) &&
      fS (step s 0 p 6) fun s' => (List.range 6).all fun o => !Nat.beq (Nat.mod o 7) c || (usedF s.1.length o s'.2.1 ||
        bif ds.isEmpty then goN tb Q R Ws s' s.1.length o d else
          fS (step s' s.1.length o d) (loF tb Q R Ws z (Ms ++ [s.1.length]) ds)))))
lemma lo_sp {tb Q R Ws z Ms ds s} (h : ∀ c < 7, loU tb Q R Ws z Ms c ds s = true) : loT tb Q R Ws z Ms ds s = true := by
  cases ds with
  | nil => exact h 0 (by norm_num)
  | cons d ds =>
    unfold loU at h
    unfold loT loF
    rw [Bool.and_eq_true]
    refine ⟨((Bool.and_eq_true _ _).mp (h 0 (by norm_num))).1, ?_⟩
    have h := fun c hc => (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (h c hc)).2
    rw [Bool.and_eq_true]
    constructor
    · rw [List.all_eq_true]
      intro i hi
      rw [List.all_eq_true]
      intro o ho
      have h2 := List.all_eq_true.mp (List.all_eq_true.mp (h (o % 7) (Nat.mod_lt _ (by norm_num))).1 i hi) o ho
      rw [show Nat.beq (Nat.mod o 7) (o % 7) = true from Nat.beq_refl _, Bool.not_true, Bool.false_or] at h2
      exact h2
    · have h := fun c hc => (h c hc).2
      cases hd : d != 5
      · rw [Bool.false_or, List.all_eq_true]
        intro p hp
        have h := fun c hc => List.all_eq_true.mp (by have := h c hc; rw [hd, Bool.false_or] at this; exact this) p hp
        cases hu : usedF 0 p s.2.1
        · simp only [hu, Bool.false_or, Bool.and_eq_true, fS_eq] at h ⊢
          refine ⟨(h 0 (by norm_num)).1, ?_⟩
          rw [List.all_eq_true]
          intro o ho
          have h2 := List.all_eq_true.mp (h (o % 7) (Nat.mod_lt _ (by norm_num))).2 o ho
          rw [show Nat.beq (Nat.mod o 7) (o % 7) = true from Nat.beq_refl _, Bool.not_true, Bool.false_or] at h2
          exact h2
        · rfl
      · rfl
lemma nodeF_two {i d pl Q R s o i₂ d₂ pl₂ i₃ d₃ pl₃} {F : St → St → Bool} (n m : ℕ) (h0 : 0 < n) (h1 : 0 < m)
    (hn : (step s i o d).1.getD i₂ 0 = n) (hm : ∀ a, (step (step s i o d) i₂ a d₂).1.getD i₃ 0 = m)
    (H : ∀ a < n, ∀ b < m, nodeF i d pl Q R (fun s => nodeF i₂ d₂ pl₂ Q R (fun s' => nodeF i₃ d₃ pl₃ Q R (F s) s' b) s a)
      s o = true) :
    nodeF i d pl Q R (fun s => nodeG i₂ d₂ pl₂ Q R (nodeG i₃ d₃ pl₃ Q R (F s)) s) s o = true :=
  nodeF_all (K := fun a s => nodeF i₂ d₂ pl₂ Q R (nodeG i₃ d₃ pl₃ Q R (F s)) s a) h0 (nodeG_all n hn) fun a ha =>
    nodeF_all (K := fun b s => nodeF i₂ d₂ pl₂ Q R (fun s' => nodeF i₃ d₃ pl₃ Q R (F s) s' b) s a) h1
      (nodeF_all (K := fun b s' => nodeF i₃ d₃ pl₃ Q R (F (step s i o d)) s' b) h1 (nodeG_all m (hm a))) (H a ha)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## Test functions for the closed walks -/
/-- A function on the darts, listed by points. -/
def flat1 (b : ℕ) : ℕ → List ℤ → List (ℕ × ℤ)
  | _, [] => []
  | i, v :: l => (10 * b + i, v) :: flat1 b (i + 1) l
def flat (H : List (ℕ × List ℤ)) : List (ℕ × ℤ) := H.flatMap fun p => flat1 p.1 0 p.2
def nt (d : ℤ) : ℕ → List ℤ → ℤ
  | _, [] => d
  | 0, v :: _ => v
  | n + 1, _ :: l => nt d n l
def lk (c : ℕ) : List (ℕ × List ℤ) → ℤ
  | [] => 0
  | p :: H => bif Nat.beq (c / 10) p.1 then nt (lk c H) (c % 10) p.2 else lk c H
lemma look_flat1 (d : ℤ) (c b : ℕ) : ∀ (l : List ℤ) (i : ℕ), i + l.length ≤ 10 →
    look d c (flat1 b i l) = if c / 10 = b ∧ i ≤ c % 10 then nt d (c % 10 - i) l else d := by
  intro l
  induction l with
  | nil => intro i _; unfold flat1 look nt; split_ifs <;> rfl
  | cons v l ih =>
    intro i hi
    rw [List.length_cons] at hi
    unfold flat1 look
    rw [ih (i + 1) (by omega), nbeq]
    by_cases h : c = 10 * b + i
    · have h1 : c / 10 = b := by omega
      have h2 : c % 10 = i := by omega
      rw [beq_iff_eq.mpr h, cond_true, if_pos ⟨h1, h2.ge⟩, h2, Nat.sub_self]; rfl
    · rw [beq_eq_false_iff_ne.mpr h, cond_false]
      by_cases h1 : c / 10 = b ∧ i ≤ c % 10
      · have h2 : i + 1 ≤ c % 10 := by omega
        rw [if_pos h1, if_pos ⟨h1.1, h2⟩]
        obtain ⟨n, hn⟩ : ∃ n, c % 10 - i = n + 1 := ⟨c % 10 - i - 1, by omega⟩
        rw [hn, show c % 10 - (i + 1) = n by omega]; rfl
      · rw [if_neg h1, if_neg fun h => h1 ⟨h.1, by omega⟩]
lemma look_append (d : ℤ) (c : ℕ) (l m : List (ℕ × ℤ)) : look d c (l ++ m) = look (look d c m) c l := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.cons_append, look, ih, look]
lemma lk_eq (c : ℕ) (H : List (ℕ × List ℤ)) (h : ∀ p ∈ H, p.2.length ≤ 10) : lk c H = look 0 c (flat H) := by
  induction H with
  | nil => rfl
  | cons p H ih =>
    rw [flat, List.flatMap_cons, look_append, look_flat1 _ _ _ _ _ (by have := h p List.mem_cons_self; omega), lk,
      ih fun p hp => h p (List.mem_cons_of_mem _ hp), nbeq]
    by_cases e : c / 10 = p.1
    · rw [if_pos ⟨e, Nat.zero_le _⟩, beq_iff_eq.mpr e]; rfl
    · rw [if_neg fun h => e h.1, beq_eq_false_iff_ne.mpr e]; rfl
def two (I : List ℕ) (N : List (ℕ × ℕ)) (H : List (ℕ × List ℤ)) (B : List ℕ) (q : ℤ) (c : ℕ) : Bool :=
  memb c I || force (f1 c) fun h' => force (f1 h') fun o' => force (look (r1 o') o' N) fun v =>
    force (look (r1 c) c N) fun t => force (f1 t) fun t => force (f1 t) fun t =>
    force (f1 v) fun w => force (f1 w) fun w => force (look (r1 w) w N) fun w =>
    force (f1 w) fun w => force (f1 w) fun w => force (look (r1 w) w N) fun w => force (f1 w) fun w =>
    let a := lk c H
    let h := lk h' H
    let o := lk o' H
    decide (lk v H = a) && decide (a + h - 2 * o ≤ 2 * q) &&
    (memb c B || decide (a + h - o - lk t H ≤ q)) &&
    decide (5 * (a - h) ≤ 12 * q) && decide (5 * (2 * a - h - lk w H) ≤ 12 * q)
def row' (I : List ℕ) (N : List (ℕ × ℕ)) (H : List (ℕ × List ℤ)) (B : List ℕ) (q : ℤ) (x : ℕ) : Bool :=
  (List.range 13).all fun y => (List.range 6).all fun k => force ((x + 10) * 1000 + (y + 10) * 10 + k) (two I N H B q)
lemma row_eq {I N H B q x} (h : ∀ p ∈ H, p.2.length ≤ 10) : row' I N H B q x = row I N (flat H) B q x := by
  have e : two I N H B q = one' I N (flat H) B q := by
    funext c
    unfold two one'
    simp only [lk_eq _ H h]
  unfold row' row; rw [e]
/-- A table with the pairing of its darts, its values listed by points. -/
abbrev TD := List ℕ × List Cn × List ℕ × List (ℕ × ℕ) × List (ℕ × List ℤ) × List ℕ × ℤ
def tab : TD → Tab | (dt, t, I, _, H, B, q) => (dt, t, I, flat H, B, q)
def D0 : TD := ([7, 6, 5, 7, 5, 7, 5], [(0, 0, 1), (1, 0, 3), (2, 0, 5), (1, 3, 2), (3, 0, 5), (4, 0, 5), (3, 5, 2),
  (1, 5, 1), (0, 1, 6), (5, 0, 1), (6, 0, 5), (5, 1, 6)], [14180, 14194, 15182, 15185, 16171, 16183], [(15170, 16174),
  (15180, 16184), (16184, 15180), (16172, 14195), (15183, 14181), (14181, 15183), (14195, 16172), (16174, 15170),
  (16160, 16173), (17163, 16161), (16161, 17163), (16173, 16160)], [(1419, [2, 2, 2, 2, 0, 2]), (1517, [2, 2, 2, 2, 2,
  2]), (1518, [2, 2, 0, 2, 2]), (1616, [2]), (1617, [2, 0, 2, 2, 2, 2]), (1618, [-1, -1, -1, 0, -1, -1]), (1716, [2,
  2, 2, 2, 2, 2])], [], 2)
def D1 : TD := ([7, 4, 7, 7, 5], [(0, 0, 1), (1, 0, 4), (0, 1, 6), (2, 0, 1), (3, 0, 4), (4, 0, 5), (3, 4, 3), (2, 1,
  6)], [15160, 15174, 15175, 16161, 16162, 16173], [(15185, 16174), (16174, 15185), (16160, 16172), (17163, 15170),
  (16163, 15161), (15161, 16163), (15170, 17163), (16172, 16160)], [(1417, [-1, -1, -1, -1, -1, -1]), (1516, [0, -2,
  -2, -2, -2, -2]), (1517, [1, 1, 1, 1]), (1615, [-1, -1, -1, -1, -1, -1]), (1616, [0, 0, 0, 1, 1, 1]), (1617, [-2,
  -2, 0, 0, -2, -2])], [], 2)
def D2 : TD := ([7, 5, 7, 6, 5, 7, 5], [(0, 0, 1), (1, 0, 5), (0, 1, 6), (2, 3, 1), (3, 0, 4), (4, 0, 5), (3, 4, 2),
  (2, 4, 3), (5, 0, 5), (6, 0, 5), (5, 5, 2), (2, 0, 3)], [16165, 17151, 17163, 18160, 18174, 19162], [(15170, 16174),
  (16174, 15170), (16160, 16173), (18163, 16161), (17164, 17152), (17152, 17164), (16161, 18163), (17160, 19163),
  (18161, 18175), (18175, 18161), (19163, 17160), (16173, 16160)], [(1517, [1, 1, 1, 1, 1, 1]), (1616, [1]), (1617,
  [0, 0, 0, 1]), (1715, [-1, 0, -1, -1, -1, -1]), (1716, [1, 1, 1]), (1816, [0, 0, 0, 1, 1, 1]), (1817, [-1, -1, -1,
  -1, 0, -1])], [16160, 16173], 1)
def D3 : TD := ([6, 5, 7, 5, 7, 7, 5], [(0, 0, 2), (1, 0, 5), (0, 2, 3), (2, 0, 5), (3, 0, 5), (2, 5, 2), (0, 5, 1),
  (4, 3, 4), (5, 0, 2), (6, 0, 5), (5, 2, 5), (4, 0, 3)], [15150, 15164, 16152, 17165, 18151, 18163], [(15161, 15175),
  (15175, 15161), (15174, 15151), (15165, 16153), (16153, 15165), (15151, 15174), (16160, 16162), (17160, 17163),
  (18164, 18152), (18152, 18164), (17163, 17160), (16162, 16160)], [(1515, [0, 1, 1, 1, 1, 1]), (1516, [1, 0, 0, 0, 0,
  1]), (1517, [-1, -1, -1, -1, 0, -1]), (1616, [0, 0, 1, 1, 1, 1]), (1716, [1, 1, 1]), (1815, [-1, 0, -1, -1, -1,
  -1])], [15160, 16163], 1)
def D4 : TD := ([7, 5, 5, 6, 7, 6, 7, 5], [(0, 0, 1), (1, 0, 2), (2, 0, 5), (1, 2, 3), (0, 1, 6), (3, 3, 3), (4, 0,
  1), (5, 0, 3), (6, 0, 4), (7, 0, 5), (6, 4, 3), (5, 3, 3), (4, 1, 6), (3, 0, 3)], [15160, 15174, 15175, 16161,
  16162, 16173], [(15195, 16174), (16185, 17173), (17173, 16185), (16174, 15195), (16160, 16182), (17160, 17172),
  (18163, 16170), (17163, 15170), (16163, 15161), (15161, 16163), (15170, 17163), (16170, 18163), (17172, 17160),
  (16182, 16160)], [(1517, [2, 2, 2, 2]), (1616, [0, 0, 0, 2, 2, 2]), (1617, [0, 0, 0, 0, -2, -2]), (1618, [-2, -2,
  -2, -2, -2, -2]), (1716, [-2, -2, -2]), (1717, [-3, -3, 0, -3, -3, -3]), (1817, [-2, -2, -2, -2, -2, -2])], [], 2)
def D5 : TD := ([7, 5, 5, 7, 7, 6, 5], [(0, 0, 1), (1, 0, 4), (2, 0, 5), (1, 4, 1), (0, 1, 6), (3, 3, 4), (4, 0, 1),
  (5, 2, 4), (6, 0, 5), (5, 0, 2), (4, 1, 6), (3, 0, 3)], [15170, 15184, 16165, 16172, 17151, 17163], [(14185, 16174),
  (15171, 15185), (15185, 15171), (16174, 14185), (16160, 15172), (17160, 16173), (18163, 16161), (17164, 17152),
  (17152, 17164), (16161, 18163), (16173, 17160), (15172, 16160)], [(1517, [0, -1]), (1518, [-1, -1, -1, -1, 0, -1]),
  (1617, [-1, -1, 0, 1, -1, -1]), (1715, [-1, 0, -1, -1, -1, -1]), (1816, [1, 1, 1, 1, 1, 1])], [], 1)
def D6 : TD := ([7, 5, 7, 7, 6, 5, 5], [(0, 0, 1), (1, 0, 4), (2, 5, 2), (3, 0, 6), (4, 0, 2), (5, 0, 5), (4, 2, 4),
  (3, 6, 1), (2, 0, 5), (1, 4, 1), (0, 1, 6), (6, 0, 5)], [14185, 15170, 15171, 15183, 15184, 16172], [(17151, 16174),
  (17163, 15185), (16161, 15194), (16173, 15181), (15172, 14180), (14180, 15172), (15181, 16173), (15194, 16161),
  (15185, 17163), (16174, 17151), (16160, 17164), (17164, 16160)], [(1418, [-1, -1, -1, -1, -1]), (1519, [1, 1, 1, 1,
  1, 1]), (1617, [-1, -1, 0, 1, -1, -1]), (1716, [-1, -1, -1, -1, -1, -1])], [], 1)
def D7 : TD := ([7, 4, 7, 7, 5], [(0, 0, 1), (1, 0, 4), (0, 1, 6), (2, 0, 2), (3, 0, 3), (4, 0, 5), (3, 3, 4), (2, 2,
  5)], [16150, 16164, 16165, 17151, 17152, 17163], [(15185, 16174), (16174, 15185), (16160, 16172), (17164, 16161),
  (17153, 16151), (16151, 17153), (16161, 17164), (16172, 16160)], [(1516, [-2, -2, -2, -2, -2, -2]), (1614, [-2, -2,
  -2, -2, -2, -2]), (1615, [0, -3, -3, -3, -3, -3]), (1617, [-2, -2, 0, 0, -2, -2]), (1714, [-2, -2, -2, -2, -2,
  -2])], [], 2)
def D8 : TD := ([7, 7, 4, 7, 5], [(0, 0, 2), (1, 0, 6), (2, 0, 4), (1, 6, 1), (0, 2, 5), (3, 0, 4), (4, 0, 5), (3, 4,
  3)], [17150, 17164, 17165, 18151, 18152, 18163], [(17151, 15175), (17163, 16162), (16162, 17163), (15175, 17151),
  (16160, 18153), (17160, 18164), (18164, 17160), (18153, 16160)], [(1616, [0, 0, -2, -2, -2, -2]), (1717, [-2, -2,
  -2, -2, -2, -2]), (1816, [-3, -3, -3, 0, -3, -3]), (1817, [-2, -2, -2, -2, -2, -2]), (1915, [-2, -2, -2, -2, -2,
  -2])], [], 2)
def D9 : TD := ([7, 6, 7, 5, 5, 7, 5], [(0, 0, 1), (1, 0, 3), (2, 0, 2), (3, 0, 5), (2, 2, 5), (1, 3, 2), (4, 0, 5),
  (1, 5, 1), (0, 1, 6), (5, 0, 1), (6, 0, 5), (5, 1, 6)], [15185, 16171, 16180, 16183, 16194, 17182], [(15170, 16174),
  (16181, 16184), (16195, 17183), (17183, 16195), (16184, 16181), (16172, 15180), (15180, 16172), (16174, 15170),
  (16160, 16173), (17163, 16161), (16161, 17163), (16173, 16160)], [(1518, [-2, -2, -2, -2, -2]), (1616, [0, -2, -2,
  -2, -2, -2]), (1618, [0, 0, 0, 0, 1, 1]), (1619, [1, 1, 1, 1, 0, 1]), (1717, [-1, -1, -1, -1, -1, -1]), (1718, [-2,
  -2, 0, -2, -2, -2]), (1719, [-1, -1, -1, -1, -1, -1])], [], 2)
def D10 : TD := ([7, 6, 7, 5, 7, 5, 5], [(0, 0, 1), (1, 0, 3), (2, 0, 5), (3, 0, 5), (2, 5, 2), (1, 3, 2), (4, 0, 5),
  (5, 0, 5), (4, 5, 2), (1, 5, 1), (0, 1, 6), (6, 0, 5)], [15165, 15185, 16151, 16163, 16171, 16183], [(17151, 16174),
  (16161, 16184), (16172, 15180), (15180, 16172), (16184, 16161), (17163, 15160), (16164, 16152), (16152, 16164),
  (15160, 17163), (16174, 17151), (16160, 17164), (17164, 16160)], [(1517, [-1, -1, -1, -1, -1, -1]), (1518, [-2, -2,
  -2, -2, -2]), (1519, [-1, -1, -1, -1, -1, -1]), (1615, [-2, 0, -2, -2, -2, -2]), (1617, [0, 0, 1, 1]), (1618, [1, 1,
  1, 0, 1, 1]), (1716, [-2, -2, -2, 0, -2, -2])], [], 2)
def D11 : TD := ([7, 5, 7, 5, 7, 5], [(0, 0, 1), (1, 0, 3), (2, 0, 5), (3, 0, 5), (2, 5, 2), (1, 3, 2), (0, 1, 6), (4,
  0, 2), (5, 0, 5), (4, 2, 5)], [15185, 16165, 16171, 16183, 17151, 17163], [(15160, 16174), (16161, 16184), (16172,
  15180), (15180, 16172), (16184, 16161), (16174, 15160), (16160, 16163), (17164, 17152), (17152, 17164), (16163,
  16160)], [(1417, [-2, -2, -2, -2, -2, -2]), (1419, [-2, -2, -2, -2, -2, -2]), (1517, [-3, -3, -3, -3, -3, -3]),
  (1518, [-3, -3, -3, -3, -3]), (1519, [-2, -2, -2, -2, -2, -2]), (1616, [0, -2, -2]), (1617, [-2, 0, 0, 0, -2, -2]),
  (1715, [-2, 0, -2, -2, -2, -2])], [], 2)
def D12 : TD := ([7, 4, 7, 6, 7, 5], [(0, 0, 1), (1, 0, 4), (0, 1, 6), (2, 0, 2), (3, 0, 4), (4, 0, 2), (5, 0, 5), (4,
  2, 5), (3, 4, 2), (2, 2, 5)], [16165, 17140, 17151, 17154, 17163, 18142], [(15185, 16174), (16174, 15185), (16160,
  16172), (17164, 16161), (17155, 17152), (18143, 17141), (17141, 18143), (17152, 17155), (16161, 17164), (16172,
  16160)], [(1615, [-1, -1, -1, -1, -1, -1]), (1617, [-2, -2, 0, 0, -2, -2]), (1714, [0, -2, -2, -2, -2, -2]), (1715,
  [0, 0, 1, 1]), (1813, [-1, -1, -1, -1, -1, -1]), (1814, [1, 1, 0, 1, 1, 1])], [], 2)
def D13 : TD := ([5, 7, 5, 7, 7, 5], [(0, 0, 2), (1, 0, 2), (2, 0, 5), (1, 2, 5), (0, 2, 3), (3, 6, 1), (4, 0, 5), (5,
  0, 5), (4, 5, 2), (3, 0, 6)], [14185, 15165, 15171, 15183, 16151, 16163], [(15172, 15175), (14180, 15184), (15184,
  14180), (15175, 15172), (16160, 16162), (17163, 15160), (16164, 16152), (16152, 16164), (15160, 17163), (16162,
  16160)], [(1419, [-2, -2, -2, -2, -2, -2]), (1517, [0, 0, -2, -2, -2]), (1518, [-3, -3, -3, 0, -3, -3]), (1519, [-2,
  -2, -2, -2, -2, -2]), (1615, [-2, 0, -2, -2, -2, -2]), (1616, [-2, -2]), (1617, [-3, -3, -3, -3, -3, -3]), (1717,
  [-2, -2, -2, -2, -2, -2])], [], 2)
def D14 : TD := ([6, 7, 5, 7, 7, 4], [(0, 0, 2), (1, 0, 5), (2, 0, 5), (1, 5, 2), (0, 2, 4), (3, 5, 2), (4, 0, 6), (5,
  0, 4), (4, 6, 1), (3, 0, 5)], [15160, 15174, 16162, 16165, 17151, 17163], [(17152, 15175), (16163, 15161), (15161,
  16163), (15175, 17152), (16160, 18153), (17164, 19142), (17150, 18155), (18155, 17150), (19142, 17164), (18153,
  16160)], [(1417, [-1, -1, -1, -1, -1, -1]), (1516, [0, -2, -2, -2, -2, -2]), (1517, [1, 1, 1, 1, 0, 1]), (1615, [-1,
  -1, -1, -1, -1, -1]), (1616, [0, 0, 0, 1, 1]), (1815, [-2, -2, -2, 0, 0, -2])], [], 2)
def D15 : TD := ([7, 6, 7, 5, 5, 7, 5], [(0, 0, 1), (1, 0, 3), (2, 0, 5), (3, 0, 5), (2, 5, 2), (1, 3, 3), (0, 1, 6),
  (4, 0, 2), (5, 0, 2), (6, 0, 5), (5, 2, 5), (4, 2, 3)], [15185, 16171, 16183, 17165, 18151, 18163], [(16151, 16174),
  (16161, 16184), (16172, 15180), (15180, 16172), (16184, 16161), (16174, 16151), (16160, 16164), (17160, 17163),
  (18164, 18152), (18152, 18164), (17163, 17160), (16164, 16160)], [(1418, [-2, -2, -2, -2, -2, -2]), (1517, [-2, -2,
  -2, -2, -2, -2]), (1518, [-3, -3, -3, -3, -3]), (1519, [-2, -2, -2, -2, -2, -2]), (1615, [2, 2, 2, 2, 2, 2]), (1616,
  [2]), (1716, [0, 0, 0, 2, 2]), (1816, [2, 2, 2, 0, 2, 2])], [], 2)
def D16 : TD := ([7, 4, 6, 6, 7, 7, 5], [(0, 0, 1), (1, 0, 4), (0, 1, 6), (2, 0, 2), (3, 1, 5), (4, 0, 1), (5, 3, 4),
  (6, 0, 5), (5, 0, 3), (4, 1, 6), (3, 0, 1), (2, 2, 4)], [17150, 17155, 17164, 18141, 18152, 18153], [(15185, 16174),
  (16174, 15185), (16160, 16172), (17165, 16161), (18151, 17163), (18164, 17151), (18154, 18142), (18142, 18154),
  (17151, 18164), (17163, 18151), (16161, 17165), (16172, 16160)], [(1617, [-1, -1, 0, 0, -1, -1]), (1716, [0, 0, 0,
  1]), (1814, [-1, 0, -1, -1, -1, -1]), (1816, [1, 1, 1, 1, 1, 1])], [], 1)
def D17 : TD := ([7, 6, 6, 7, 7, 5, 4], [(0, 0, 1), (1, 0, 4), (2, 5, 1), (3, 0, 6), (4, 0, 3), (5, 0, 5), (4, 3, 4),
  (3, 6, 1), (2, 0, 5), (1, 4, 2), (0, 1, 6), (6, 0, 4)], [14185, 15170, 15171, 15183, 15184, 16172], [(18152, 16174),
  (17163, 15185), (16161, 16183), (16173, 15180), (15172, 14180), (14180, 15172), (15180, 16173), (16183, 16161),
  (15185, 17163), (16174, 18152), (16160, 17165), (17165, 16160)], [(1418, [-1, -1, -1, -1, -1]), (1617, [0, 0, 0,
  1]), (1618, [1, 1, 1, 1, 1, 1]), (1716, [-1, -1, -1, 0, 0, -1])], [], 1)
def D18 : TD := ([7, 5, 6, 5, 7, 7, 5], [(0, 0, 1), (1, 0, 5), (0, 1, 6), (2, 3, 1), (3, 0, 5), (2, 4, 2), (4, 2, 5),
  (5, 0, 2), (6, 0, 5), (5, 2, 5), (4, 0, 2), (2, 0, 3)], [17165, 18151, 18160, 18163, 18174, 19162], [(15170, 16174),
  (16174, 15170), (16160, 16173), (17163, 16161), (16161, 17163), (17160, 18152), (18161, 18164), (18175, 19163),
  (19163, 18175), (18164, 18161), (18152, 17160), (16173, 16160)], [(1616, [0, -1, -1, -1, -1, -1]), (1617, [-1, -1,
  -1, 0, -1, -1]), (1815, [1, 0, 1, 1, 1, 1]), (1816, [0, 1, 1]), (1916, [-1, -1, 0, -1, -1, -1])], [16160, 16173], 1)
def D19 : TD := ([7, 5, 6, 5, 7, 7, 5], [(0, 0, 1), (1, 0, 5), (0, 1, 6), (2, 3, 1), (3, 0, 5), (2, 4, 2), (4, 5, 2),
  (5, 0, 5), (6, 0, 5), (5, 5, 2), (4, 0, 5), (2, 0, 3)], [17165, 18140, 18151, 18154, 18163, 19142], [(15170, 16174),
  (16174, 15170), (16160, 16173), (17163, 16161), (16161, 17163), (17160, 18152), (18164, 18141), (18155, 19143),
  (19143, 18155), (18141, 18164), (18152, 17160), (16173, 16160)], [(1616, [0, -1, -1, -1, -1, -1]), (1617, [-1, -1,
  -1, 0, -1, -1]), (1815, [0, 0, 1, 1]), (1816, [1, 1, 1, 0, 1, 1]), (1914, [-1, -1, 0, -1, -1, -1])], [16160, 16173],
  1)
def D20 : TD := ([7, 5, 6, 7, 5, 7, 5], [(0, 0, 2), (1, 0, 5), (0, 2, 5), (2, 0, 3), (3, 6, 1), (4, 2, 3), (5, 0, 5),
  (6, 0, 5), (5, 5, 2), (4, 0, 2), (3, 0, 6), (2, 3, 3)], [15160, 15174, 16162, 17140, 17154, 18142], [(15161, 15175),
  (15175, 15161), (16160, 16163), (17160, 17163), (18163, 17151), (17164, 17141), (17155, 18143), (18143, 17155),
  (17141, 17164), (17151, 18163), (17163, 17160), (16163, 16160)], [(1417, [-1, -1, -1, -1, -1, -1]), (1516, [0, 1, 1,
  1, 1, 1]), (1517, [-2, -2, -2, -2, 0, -2]), (1616, [1, 1]), (1617, [-1, -1, -1, -1, -1, -1]), (1716, [0, 0, 0, 2]),
  (1814, [-2, -2, 0, -2, -2, -2]), (1816, [2, 2, 2, 2, 2, 2])], [], 2)
def D21 : TD := ([7, 6, 7, 5, 6, 7, 5, 5], [(0, 0, 1), (1, 0, 2), (2, 0, 4), (3, 0, 5), (2, 4, 3), (1, 2, 4), (0, 1,
  6), (4, 0, 2), (5, 6, 1), (6, 2, 3), (7, 0, 5), (6, 0, 2), (5, 0, 6), (4, 2, 4)], [16170, 16184, 16185, 17171,
  17172, 17183], [(15171, 16174), (15180, 17173), (16180, 17184), (17184, 16180), (17173, 15180), (16174, 15171),
  (16160, 15184), (17165, 16183), (18152, 16171), (17163, 16161), (16161, 17163), (16171, 18152), (16183, 17165),
  (15184, 16160)], [(1516, [-2, -2, -2, -2, -2, -2]), (1616, [0, -3, -3, -3, -3, -3]), (1617, [0, -2, -2, -2]), (1618,
  [2, 2, 2]), (1715, [-2, -2, -2, -2, -2, -2]), (1716, [0, 0, 0, -2, -2]), (1717, [2, 0, 0, 2, 2, 2])], [], 2)
def D22 : TD := ([7, 5, 5, 6, 7, 6, 7, 5], [(0, 0, 1), (1, 0, 2), (2, 0, 5), (1, 2, 3), (0, 1, 6), (3, 3, 3), (4, 0,
  1), (5, 2, 4), (6, 0, 3), (7, 0, 5), (6, 3, 4), (5, 0, 2), (4, 1, 6), (3, 0, 3)], [16150, 16164, 16165, 17151,
  17152, 17163], [(15195, 16174), (16185, 17173), (17173, 16185), (16174, 15195), (16160, 16182), (17160, 17172),
  (18163, 16170), (17164, 16161), (17153, 16151), (16151, 17153), (16161, 17164), (16170, 18163), (17172, 17160),
  (16182, 16160)], [(1616, [0, 2, 2, 2]), (1617, [0, 0, 0, 0, -3, -3]), (1618, [-3, -3, -2, -2, -2, -3]), (1619, [-2,
  -2, -2, -2, -2, -2]), (1715, [2, 0, 0, 2, 2, 2]), (1716, [-2, -2, -2]), (1717, [-2, -2, 0, -2, -2, -2])], [], 2)
def D23 : TD := ([6, 7, 5, 6, 7, 5, 7, 5], [(3, 0, 3), (4, 0, 2), (5, 0, 5), (4, 2, 5), (3, 3, 3), (0, 3, 3), (6, 0,
  1), (7, 0, 5), (6, 1, 6), (0, 0, 1), (1, 0, 2), (2, 0, 5), (1, 2, 5), (0, 1, 2)], [14160, 14174, 15162, 17160,
  17174, 18162], [(15163, 15160), (14161, 14175), (14175, 14161), (15160, 15163), (16160, 16163), (17150, 17163),
  (18153, 17151), (17151, 18153), (17163, 17150), (17161, 17164), (17175, 18163), (18163, 17175), (17164, 17161),
  (16163, 16160)], [(1317, [-1, -1, -1, -1, -1, -1]), (1416, [0, 1, 1, 1, 1, 1]), (1417, [-2, -2, -2, -2, 0, -2]),
  (1516, [1, 1]), (1517, [-1, -1, -1, -1, -1, -1]), (1715, [0, -2, -2, -2, -2, -2]), (1716, [0, 0, 0, 0, 2, 2]),
  (1717, [2, 2, 2, 2, 0, 2])], [], 2)
def D24 : TD := ([7, 6, 7, 5, 6, 5, 7, 5], [(0, 0, 1), (1, 0, 2), (2, 0, 5), (3, 0, 5), (2, 5, 2), (1, 2, 4), (0, 1,
  6), (4, 0, 1), (5, 1, 4), (6, 0, 1), (7, 0, 5), (6, 1, 6), (5, 0, 1), (4, 1, 5)], [15175, 16161, 16170, 16173,
  16184, 17172], [(15161, 16174), (15170, 17173), (16171, 16185), (16185, 16171), (17173, 15170), (16174, 15161),
  (16160, 15174), (17164, 16162), (17150, 17163), (18153, 17151), (17151, 18153), (17163, 17150), (16162, 17164),
  (15174, 16160)], [(1615, [-2, -2, -2, -2, -2, -2]), (1616, [0, 0, -2, -2, -2, -2]), (1617, [0, 2, 2]), (1715, [-2,
  -3, -3, -3, -3, -3]), (1717, [2, 2, 0, 2, 2, 2]), (1814, [-2, -2, -2, -2, -2, -2])], [], 2)
def D25 : TD := ([7, 6, 7, 5, 6, 6, 7, 4], [(0, 0, 1), (1, 0, 2), (2, 0, 5), (3, 0, 5), (2, 5, 2), (1, 2, 4), (0, 1,
  6), (4, 0, 1), (5, 2, 4), (6, 0, 1), (7, 0, 4), (6, 1, 6), (5, 0, 2), (4, 1, 5)], [15175, 16161, 16170, 16173,
  16184, 17172], [(15161, 16174), (15170, 17173), (16171, 16185), (16185, 16171), (17173, 15170), (16174, 15161),
  (16160, 15174), (17164, 16162), (17155, 17163), (18142, 17151), (17151, 18142), (17163, 17155), (16162, 17164),
  (15174, 16160)], [(1516, [1, 1, 1, 1, 1, 1]), (1616, [1]), (1617, [0, 1, 1]), (1715, [0, -1, -1, -1, -1]), (1717,
  [1, 1, 0, 1, 1, 1])], [], 1)
def D26 : TD := ([7, 6, 7, 5, 6, 7, 5, 5], [(0, 0, 1), (1, 0, 3), (2, 0, 5), (3, 0, 5), (2, 5, 2), (1, 3, 2), (4, 0,
  3), (5, 0, 5), (6, 0, 5), (5, 5, 2), (4, 3, 3), (1, 5, 1), (0, 1, 6), (7, 0, 5)], [14165, 15151, 15163, 15185,
  16171, 16183], [(17151, 16174), (16161, 16184), (16172, 15180), (15180, 16172), (16184, 16161), (17163, 15160),
  (16163, 14160), (15164, 15152), (15152, 15164), (14160, 16163), (15160, 17163), (16174, 17151), (16160, 17164),
  (17164, 16160)], [(1416, [2, 2, 2, 2, 2]), (1419, [-2, -2, -2, -2, -2, -2]), (1516, [0, 0, 0, 0, 2, 2]), (1517, [-2,
  -2, -2, -2, -2, -2]), (1518, [-3, -3, -3, -3, -3]), (1519, [-2, -2, -2, -2, -2, -2]), (1616, [2]), (1715, [2, 2, 2,
  2, 2, 2])], [], 2)
def D27 : TD := ([7, 6, 7, 5, 5, 6, 7, 5], [(0, 0, 1), (1, 0, 3), (2, 0, 6), (3, 0, 3), (4, 0, 5), (3, 3, 2), (2, 6,
  1), (1, 3, 3), (0, 1, 6), (5, 0, 2), (6, 0, 4), (7, 0, 5), (6, 4, 3), (5, 2, 4)], [17155, 18140, 18141, 18153,
  18154, 19142], [(16150, 16174), (17150, 16184), (18152, 16171), (17163, 16161), (16161, 17163), (16171, 18152),
  (16184, 17150), (16174, 16150), (16160, 17153), (17165, 18142), (18155, 19143), (19143, 18155), (18142, 17165),
  (17153, 16160)], [(1518, [-2, -2, -2, -2, -2, -2]), (1616, [0, -2, -2, -2, -2, -2]), (1617, [-2, -3, -3, -3, -2,
  -2]), (1715, [-2, -2, -2]), (1716, [0, 0, 0, -3, -3]), (1914, [-2, -2, 0, -2, -2, -2])], [], 2)
def D28 : TD := ([6, 5, 6, 7, 5, 7, 7, 5], [(0, 1, 2), (2, 0, 3), (3, 0, 5), (4, 0, 5), (3, 5, 2), (2, 3, 3), (0, 3,
  3), (5, 0, 1), (6, 1, 6), (7, 0, 5), (6, 0, 1), (5, 1, 6), (0, 0, 1), (1, 0, 5)], [14170, 14184, 15172, 16165,
  17151, 17163], [(17152, 15175), (16162, 14185), (15173, 14171), (14171, 15173), (14185, 16162), (15175, 17152),
  (17150, 18142), (18153, 17140), (17155, 18143), (18143, 17155), (17140, 18153), (18142, 17150), (16160, 17164),
  (17164, 16160)], [(1318, [-1, -1, -1, -1, -1, -1]), (1417, [0, -2, -2, -2, -2, -2]), (1418, [1, 1, 1, 1, 0, 1]),
  (1516, [-1, -1, -1, -1, -1, -1]), (1517, [0, 0, 0, 1, 1]), (1716, [-2, -2, -2, 0, -2, -2]), (1814, [-2, -2, 0, -2,
  -2, -2])], [], 2)
def D29 : TD := ([7, 5, 6, 6, 7, 5, 7, 5], [(0, 0, 1), (1, 0, 5), (0, 1, 6), (2, 0, 1), (3, 3, 3), (4, 0, 2), (5, 0,
  5), (4, 2, 5), (3, 0, 3), (2, 1, 2), (6, 0, 2), (7, 0, 5), (6, 2, 5), (2, 3, 3)], [15155, 16141, 16153, 17165,
  18151, 18163], [(15170, 16174), (16174, 15170), (16160, 16173), (16164, 16161), (16154, 16151), (16142, 15150),
  (15150, 16142), (16151, 16154), (16161, 16164), (17160, 17163), (18164, 18152), (18152, 18164), (17163, 17160),
  (16173, 16160)], [(1515, [-2, -2, -2, -2, -2]), (1617, [-2, -2, -2, 0, -2, -2]), (1715, [-1, -1, -1, -1, -1, -1]),
  (1716, [0, 0, 0, 1, 1]), (1815, [-2, 0, -2, -2, -2, -2]), (1816, [1, 1, 1, 0, 1, 1]), (1915, [-1, -1, -1, -1, -1,
  -1])], [], 2)
def D30 : TD := ([7, 5, 6, 5, 7, 6, 7, 5], [(0, 0, 1), (1, 0, 5), (0, 1, 6), (2, 3, 1), (3, 0, 5), (2, 4, 2), (4, 0,
  2), (5, 0, 3), (6, 0, 5), (7, 0, 5), (6, 5, 2), (5, 3, 3), (4, 2, 5), (2, 0, 3)], [17165, 18130, 18144, 18151,
  18163, 19132], [(15170, 16174), (16174, 15170), (16160, 16173), (17163, 16161), (16161, 17163), (17160, 18152),
  (18164, 18141), (18154, 18131), (18145, 19133), (19133, 18145), (18131, 18154), (18141, 18164), (18152, 17160),
  (16173, 16160)], [(1616, [0, -1, -1, -1, -1, -1]), (1617, [-1, -1, -1, 0, -1, -1]), (1813, [0, 1, 1, 1, 1, 1]),
  (1814, [1, 0, 0, 0, 0, 1]), (1815, [0, 0, 1, 1]), (1816, [1, 1, 1, 0, 1, 1])], [16160, 16173], 1)
def D31 : TD := ([7, 5, 6, 5, 7, 6, 7, 5], [(0, 0, 1), (1, 0, 5), (0, 1, 6), (2, 3, 1), (3, 0, 5), (2, 4, 2), (4, 0,
  5), (5, 0, 3), (6, 0, 2), (7, 0, 5), (6, 2, 5), (5, 3, 3), (4, 5, 2), (2, 0, 3)], [17165, 18151, 18163, 18170,
  18184, 19172], [(15170, 16174), (16174, 15170), (16160, 16173), (17163, 16161), (16161, 17163), (17160, 18152),
  (18161, 18164), (18171, 18174), (18185, 19173), (19173, 18185), (18174, 18171), (18164, 18161), (18152, 17160),
  (16173, 16160)], [(1616, [0, -1, -1, -1, -1, -1]), (1617, [-1, -1, -1, 0, -1, -1]), (1815, [1, 0, 1, 1, 1, 1]),
  (1816, [0, 1, 1]), (1817, [0, 0, 0, 0, 1, 1]), (1818, [1, 1, 1, 1, 0, 1])], [16160, 16173], 1)
def D32 : TD := ([7, 6, 6, 7, 4, 6, 7, 5], [(0, 0, 1), (1, 0, 5), (2, 0, 2), (3, 0, 6), (4, 0, 4), (3, 6, 1), (2, 2,
  4), (1, 5, 1), (0, 1, 6), (5, 0, 4), (6, 0, 2), (7, 0, 5), (6, 2, 5), (5, 4, 2)], [16165, 17151, 17160, 17163,
  17174, 18162], [(16150, 16174), (17152, 15170), (16161, 14185), (16173, 15172), (15172, 16173), (14185, 16161),
  (15170, 17152), (16174, 16150), (16160, 17153), (17161, 17164), (17175, 18163), (18163, 17175), (17164, 17161),
  (17153, 16160)], [(1517, [0, 0, -1, -1, -1, -1]), (1615, [1, 1, 1, 1, 1, 1]), (1616, [1]), (1816, [-1, -1, 0, -1,
  -1, -1])], [], 1)
def D33 : TD := ([5, 7, 5, 7, 7, 5], [(0, 0, 2), (1, 0, 2), (2, 0, 5), (1, 2, 5), (0, 2, 3), (3, 3, 4), (4, 0, 2), (5,
  0, 5), (4, 2, 5), (3, 0, 3)], [14185, 15171, 15183, 17165, 18151, 18163], [(15172, 15175), (14180, 15184), (15184,
  14180), (15175, 15172), (16160, 16162), (17160, 17163), (18164, 18152), (18152, 18164), (17163, 17160), (16162,
  16160)], [(1417, [-2, -2, -2, -2, -2, -2]), (1516, [-2, -2, -2, -2, -2, -2]), (1517, [0, 0, -3, -3, -3]), (1518,
  [-2, -2, -2, 0, -2, -2]), (1616, [-3, -3]), (1617, [-3, -3, -3, -3, -3, -3]), (1717, [-2, -2, -2, -2, -2, -2]),
  (1815, [-2, 0, -2, -2, -2, -2])], [], 2)
def D34 : TD := ([5, 7, 5, 7, 7, 5], [(0, 0, 3), (1, 0, 5), (2, 0, 5), (1, 5, 2), (0, 3, 2), (3, 4, 3), (4, 0, 5), (5,
  0, 5), (4, 5, 2), (3, 0, 4)], [15165, 16151, 16163, 18155, 19141, 19153], [(17163, 15160), (16164, 16152), (16152,
  16164), (15160, 17163), (16160, 18152), (17165, 19142), (18150, 19154), (19154, 18150), (19142, 17165), (18152,
  16160)], [(1615, [-2, 0, -2, -2, -2, -2]), (1616, [-2, -2, -2]), (1617, [-1, -1, -1, -1, -1, -1]), (1715, [-2, -2,
  -2, -2, -2, -2]), (1716, [1, 1, 1, -2, -2, 1]), (1814, [-1, -1, -1, -1, -1, -1]), (1815, [0, 0, 1, 1, 1]), (1915,
  [-2, -2, -2, 0, -2, -2])], [], 2)
def D35 : TD := ([7, 6, 7, 7, 5, 5, 5], [(0, 0, 1), (1, 0, 2), (2, 1, 6), (3, 0, 3), (4, 0, 5), (3, 3, 4), (2, 0, 1),
  (1, 2, 4), (0, 1, 5), (5, 0, 5), (0, 6, 1), (6, 0, 5)], [15175, 16161, 16173, 17155, 18141, 18153], [(18142, 16174),
  (17151, 17173), (17163, 16170), (16162, 15170), (15170, 16162), (16170, 17163), (17173, 17151), (16174, 18142),
  (17150, 18154), (18154, 17150), (16160, 17164), (17164, 16160)], [(1517, [-2, -2, -2, -2, -2]), (1716, [-2, -2, -2,
  0, -2, -2]), (1815, [-3, -3, -3, 0, -3, -3]), (1816, [-2, -2, -2, -2, -2, -2]), (1914, [-2, -2, -2, -2, -2, -2])],
  [], 2)
def D36 : TD := ([7, 6, 7, 5, 5, 7, 5], [(0, 0, 1), (1, 0, 3), (2, 5, 2), (3, 0, 5), (2, 0, 5), (1, 3, 3), (0, 1, 3),
  (4, 0, 5), (0, 4, 3), (5, 0, 5), (6, 0, 5), (5, 5, 2)], [16180, 16194, 17160, 17174, 17182, 18162], [(16171, 16174),
  (16181, 16184), (16195, 17183), (17183, 16195), (16184, 16181), (16174, 16171), (17163, 16161), (16161, 17163),
  (16160, 18163), (17161, 17175), (17175, 17161), (18163, 16160)], [(1616, [2]), (1617, [0, 2, 2, 2]), (1716, [0, 0,
  0, 2, 2, 2]), (1717, [-2, -2, -2, -2, 0, -2]), (1718, [-3, -3, 0, -3, -3, -3]), (1719, [-2, -2, -2, -2, -2, -2]),
  (1817, [-2, -2, -2, -2, -2, -2])], [], 2)
def D37 : TD := ([7, 5, 5, 6, 7, 7, 5], [(0, 0, 1), (1, 0, 5), (0, 1, 6), (2, 0, 1), (3, 1, 5), (4, 5, 2), (5, 0, 3),
  (6, 0, 5), (5, 3, 4), (4, 0, 5), (3, 0, 1), (2, 1, 4)], [18150, 18155, 18164, 19141, 19152, 19153], [(15170, 16174),
  (16174, 15170), (16160, 16173), (17165, 16161), (18151, 17163), (18165, 18152), (19154, 19142), (19142, 19154),
  (18152, 18165), (17163, 18151), (16161, 17165), (16173, 16160)], [(1518, [-2, -2, -2, -2, -2, -2]), (1617, [-3, -3,
  -3, -2, -3, -3]), (1716, [-2, -2, -2, 0, 0, -2]), (1717, [-2, -2, -2, -2, -2, -2]), (1815, [0, 0, 2, 2, 2]), (1915,
  [2, 2, 0, 0, 2, 2])], [], 2)
def D38 : TD := ([5, 7, 5, 6, 7, 7, 5], [(0, 0, 1), (1, 0, 6), (2, 0, 5), (1, 6, 1), (0, 1, 4), (3, 0, 1), (4, 2, 5),
  (5, 0, 4), (6, 0, 5), (5, 4, 3), (4, 0, 2), (3, 1, 5)], [17145, 18130, 18131, 18143, 18144, 19132], [(17151, 16174),
  (17163, 16161), (16161, 17163), (16174, 17151), (16160, 18142), (17164, 17140), (17155, 18132), (18145, 19133),
  (19133, 18145), (18132, 17155), (17140, 17164), (18142, 16160)], [(1517, [-2, -2, -2, -2, -2, -2]), (1615, [-2, -2,
  -2, -2, -2, -2]), (1616, [-2, -3, -3, -3, -3, -3]), (1715, [0, -2, -2, -2, -2]), (1813, [0, 0, 2, 2, 2, 2]), (1814,
  [2, 2, 0, 0, 0, 2])], [], 2)
def D39 : TD := ([5, 7, 5, 7, 6, 7, 5], [(1, 0, 2), (2, 0, 5), (1, 2, 5), (0, 2, 3), (3, 0, 4), (4, 0, 3), (5, 0, 2),
  (6, 0, 5), (5, 2, 5), (4, 3, 3), (3, 4, 3), (0, 0, 2)], [15160, 15174, 16162, 17180, 17194, 18182], [(15161, 15175),
  (15175, 15161), (16160, 16163), (17161, 17163), (17171, 17174), (17181, 17184), (17195, 18183), (18183, 17195),
  (17184, 17181), (17174, 17171), (17163, 17161), (16163, 16160)], [(1516, [0, 2, 2, 2, 2, 2]), (1616, [2, 2]), (1716,
  [2, 0, 0, 2, 2, 2]), (1717, [0, 2, 2, 2]), (1718, [0, 0, 0, 0, 1, 1]), (1719, [1, 1, 1, 1, 0, 1]), (1817, [-1, -1,
  -1, -1, -1, -1]), (1818, [-2, -2, 0, -2, -2, -2]), (1819, [-1, -1, -1, -1, -1, -1])], [], 2)
def D40 : TD := ([7, 6, 7, 5, 5, 7, 5], [(0, 0, 3), (1, 0, 3), (2, 0, 5), (3, 0, 5), (2, 5, 2), (1, 3, 3), (0, 3, 4),
  (4, 0, 3), (5, 0, 5), (6, 0, 5), (5, 5, 2), (4, 3, 2)], [14165, 15151, 15163, 16185, 17171, 17183], [(17163, 15160),
  (16163, 14160), (15164, 15152), (15152, 15164), (14160, 16163), (15160, 17163), (16160, 17174), (17161, 17184),
  (17172, 16180), (16180, 17172), (17184, 17161), (17174, 16160)], [(1415, [-1, -1, -1, -1, -1, -1]), (1416, [1, 1, 1,
  1, 1]), (1515, [-2, 0, -2, -2, -2, -2]), (1516, [0, 0, 0, 0, 1, 1]), (1615, [-1, -1, -1, -1, -1, -1]), (1616, [2, 2,
  2]), (1618, [-2, -2, -2, -2, -2]), (1716, [2, 0, 0, 2, 2, 2])], [], 2)
def D41 : TD := ([6, 7, 5, 6, 7, 5, 7, 5], [(0, 0, 1), (1, 0, 4), (2, 0, 5), (1, 4, 3), (0, 1, 3), (3, 0, 3), (4, 0,
  5), (5, 0, 5), (4, 5, 2), (3, 3, 3), (0, 4, 2), (6, 0, 1), (7, 0, 5), (6, 1, 6)], [15140, 15154, 15170, 15184,
  16142, 16172], [(15161, 16174), (15171, 15185), (15185, 15171), (16174, 15161), (15174, 15151), (15164, 15141),
  (15155, 16143), (16143, 15155), (15141, 15164), (15151, 15174), (16160, 16173), (17163, 16161), (16161, 17163),
  (16173, 16160)], [(1514, [0, 2, 2, 2, 2, 2]), (1515, [2, 0, 0, 0, 0, 2]), (1516, [0, -1, -1, -1]), (1517, [0, 0, 0,
  0, -1, -1]), (1518, [-2, -2, -2, -2, 0, -2]), (1616, [-1, -2, -2, -2, -2, -2]), (1617, [0, 0, 0, 1]), (1715, [-1,
  -1, -1, -1, -1, -1]), (1716, [1, 1, 1, 1, 1, 1])], [], 2)
def D42 : TD := ([6, 5, 7, 5, 6, 7, 7, 5], [(1, 0, 5), (0, 1, 2), (2, 0, 2), (3, 0, 5), (2, 2, 5), (0, 3, 3), (4, 2,
  4), (5, 0, 1), (6, 3, 4), (7, 0, 5), (6, 0, 3), (5, 1, 6), (4, 0, 2), (0, 0, 1)], [16145, 16175, 17131, 17143,
  17161, 17173], [(16160, 17152), (17144, 17141), (17132, 16140), (16140, 17132), (17141, 17144), (17162, 17154),
  (16173, 16165), (15170, 17163), (16170, 17174), (17174, 16170), (17163, 15170), (16165, 16173), (17154, 17162),
  (17152, 16160)], [(1613, [-1, -1, -1, -1, -1, -1]), (1614, [-2, -2, -2, -2, -2]), (1615, [-1, -1, -1, -1, -1, -1]),
  (1616, [-2, -2, -2, -2, -2]), (1713, [1, 0, 1, 1, 1, 1]), (1714, [0, 1, 1]), (1717, [-2, -2, -2, 0, -2, -2])], [],
  2)
def D43 : TD := ([5, 7, 5, 6, 7, 6, 7, 5], [(1, 0, 6), (2, 0, 5), (1, 6, 1), (0, 1, 4), (3, 0, 1), (4, 2, 5), (5, 0,
  2), (6, 0, 5), (7, 0, 5), (6, 5, 2), (5, 2, 4), (4, 0, 2), (3, 1, 5), (0, 0, 1)], [17185, 18171, 18180, 18183,
  18194, 19182], [(16175, 17163), (17163, 16175), (16160, 17173), (17162, 17184), (16170, 18172), (17171, 18184),
  (17180, 19183), (18181, 18195), (18195, 18181), (19183, 17180), (18184, 17171), (18172, 16170), (17184, 17162),
  (17173, 16160)], [(1715, [-2, -2, -2, -2, -2, -2]), (1716, [-3, -3, -2, -3, -3, -3]), (1717, [-2, 0, 0, -2, -2,
  -2]), (1816, [-2, -2, -2, -2, -2, -2]), (1818, [0, 2, 2]), (1918, [2, 2, 0, 2, 2, 2])], [], 2)
def D44 : TD := ([7, 6, 6, 6, 7, 4, 7, 5], [(0, 0, 1), (1, 0, 6), (0, 1, 1), (2, 1, 5), (3, 0, 2), (4, 0, 6), (5, 0,
  4), (4, 6, 1), (3, 2, 4), (2, 0, 1), (0, 2, 5), (6, 0, 4), (7, 0, 5), (6, 4, 3)], [17150, 17164, 17165, 18151,
  18152, 18163], [(16161, 16174), (16174, 16161), (17151, 15175), (17163, 15161), (16162, 14160), (15174, 15163),
  (15163, 15174), (14160, 16162), (15161, 17163), (15175, 17151), (16160, 18153), (17160, 18164), (18164, 17160),
  (18153, 16160)], [(1516, [-1, 0, 0, -1, -1, -1]), (1616, [1, 1]), (1715, [0, 1, 1, 1, 1, 1]), (1816, [-1, -1, -1, 0,
  -1, -1])], [], 1)
def D45 : TD := ([7, 6, 6, 7, 4, 6, 7, 5], [(0, 0, 5), (1, 0, 1), (2, 2, 4), (3, 0, 1), (4, 0, 4), (3, 1, 6), (2, 0,
  1), (5, 0, 6), (2, 1, 1), (1, 1, 5), (0, 5, 2), (6, 0, 3), (7, 0, 5), (6, 3, 4)], [16165, 17150, 17151, 17163,
  17164, 18152], [(16154, 17152), (16142, 16150), (15153, 16141), (14150, 15155), (15155, 14150), (16141, 15153),
  (15154, 15141), (15141, 15154), (16150, 16142), (17152, 16154), (16160, 17153), (17165, 18153), (18153, 17165),
  (17153, 16160)], [(1515, [-1, -1, -1, 0, 0, -1]), (1615, [0, 0, 0, 0, 1, 1]), (1616, [1, 1, 1, 1, 1]), (1815, [-1,
  -1, 0, -1, -1, -1])], [], 1)
def D46 : TD := ([7, 6, 7, 5, 5, 6, 6, 7, 5], [(0, 0, 1), (1, 0, 3), (2, 0, 6), (3, 0, 3), (4, 0, 5), (3, 3, 2), (2,
  6, 1), (1, 3, 3), (0, 1, 6), (5, 4, 2), (6, 4, 2), (7, 2, 5), (8, 0, 5), (7, 0, 2), (6, 0, 4), (5, 0, 4)], [17155,
  18130, 18141, 18144, 18153, 19132], [(16150, 16174), (17150, 16184), (18152, 16171), (17163, 16161), (16161, 17163),
  (16171, 18152), (16184, 17150), (16174, 16150), (16160, 17153), (17165, 18142), (18154, 18131), (18145, 19133),
  (19133, 18145), (18131, 18154), (18142, 17165), (17153, 16160)], [(1518, [-2, -2, -2, -2, -2, -2]), (1616, [0, -2,
  -2, -2, -2, -2]), (1617, [-2, -3, -3, -3, -2, -2]), (1715, [-2, -2, -2]), (1716, [0, 0, 0, -3, -3]), (1813, [0, 2,
  2, 2, 2, 2]), (1814, [2, 0, 0, 0, 0, 2])], [], 2)
def D47 : TD := ([7, 6, 6, 7, 5, 6, 7, 5, 5], [(0, 0, 1), (1, 2, 4), (2, 0, 4), (3, 0, 2), (4, 0, 5), (3, 2, 5), (2,
  4, 2), (1, 0, 2), (0, 1, 6), (5, 0, 3), (6, 0, 1), (7, 0, 2), (8, 0, 5), (7, 2, 3), (6, 1, 6), (5, 3, 3)], [13180,
  13194, 14182, 14185, 15171, 15183], [(15161, 16174), (15172, 15185), (14183, 14180), (13181, 13195), (13195, 13181),
  (14180, 14183), (15185, 15172), (16174, 15161), (16160, 15174), (17160, 15184), (18163, 16172), (17163, 16161),
  (16161, 17163), (16172, 18163), (15184, 17160), (15174, 16160)], [(1319, [-2, -2, -2, -2, 0, -2]), (1517, [-2, 0, 0,
  0, -2, -2]), (1616, [0, -2, -2, -2, -2, -2]), (1617, [0, 0, -3, -3]), (1716, [-2, -2, -2, -3, -3, -3]), (1815, [-2,
  -2, -2, -2, -2, -2])], [], 2)
def D48 : TD := ([7, 6, 6, 6, 7, 4, 6, 7, 5], [(0, 0, 1), (1, 0, 6), (0, 1, 1), (2, 1, 5), (3, 0, 2), (4, 0, 6), (5,
  0, 4), (4, 6, 1), (3, 2, 4), (2, 0, 1), (0, 2, 5), (6, 0, 2), (7, 0, 5), (8, 0, 5), (7, 5, 2), (6, 2, 4)], [17150,
  17164, 18152, 18155, 19141, 19153], [(16161, 16174), (16174, 16161), (17151, 15175), (17163, 15161), (16162, 14160),
  (15174, 15163), (15163, 15174), (14160, 16162), (15161, 17163), (15175, 17151), (16160, 18153), (17165, 19142),
  (18150, 19154), (19154, 18150), (19142, 17165), (18153, 16160)], [(1516, [-1, 0, 0, -1, -1, -1]), (1616, [1, 1]),
  (1715, [0, 1, 1, 1, 1, 1]), (1815, [1, 1]), (1914, [1, 0, 1, 1, 1, 1])], [], 1)
def D49 : TD := ([7, 6, 7, 5, 5, 6, 7, 5, 6], [(0, 0, 1), (1, 2, 4), (2, 1, 6), (3, 0, 2), (4, 0, 5), (3, 2, 3), (2,
  0, 1), (1, 0, 2), (0, 1, 6), (5, 0, 3), (6, 0, 4), (7, 0, 5), (6, 4, 3), (5, 3, 1), (8, 0, 6), (5, 4, 2)], [18150,
  18164, 18165, 19151, 19152, 19163], [(17150, 16174), (18151, 15185), (18163, 16172), (17163, 16161), (16161, 17163),
  (16172, 18163), (15185, 18151), (16174, 17150), (16160, 18153), (17160, 19153), (18160, 19164), (19164, 18160),
  (19153, 17160), (17161, 17174), (17174, 17161), (18153, 16160)], [(1517, [-2, -2, -2, -2, -2, -2]), (1616, [0, -2,
  -2, -2, -2, -2]), (1617, [-2, -2, -3, -3, -2, -2]), (1716, [0, 0, 0, -3, -3, -3]), (1815, [0, -2, -2]), (1816, [2,
  2, 2]), (1915, [2, 0, 0, 2, 2, 2])], [], 2)
def D50 : TD := ([7, 6, 6, 7, 5, 6, 7, 5, 5], [(0, 0, 1), (1, 0, 2), (2, 0, 6), (1, 2, 1), (3, 0, 3), (4, 0, 5), (3,
  3, 4), (1, 3, 3), (0, 1, 6), (5, 0, 2), (6, 6, 1), (7, 2, 3), (8, 0, 5), (7, 0, 2), (6, 0, 6), (5, 2, 4)], [15180,
  15194, 15195, 16181, 16182, 16193], [(15171, 16174), (16170, 17173), (17173, 16170), (15181, 16184), (15190, 16194),
  (16194, 15190), (16184, 15181), (16174, 15171), (16160, 15184), (17165, 16183), (18152, 16171), (17163, 16161),
  (16161, 17163), (16171, 18152), (16183, 17165), (15184, 16160)], [(1518, [0, 0, 0, 0, -2, -2]), (1519, [2, 2, 2,
  2]), (1616, [0, -2, -2, -2, -2, -2]), (1617, [0, -3, -3, -3]), (1618, [2, 0, 0, 0, 2, 2]), (1715, [-2, -2, -2, -2,
  -2, -2]), (1716, [-2, -2, -2, -3, -3, -2])], [], 2)
def D51 : TD := ([7, 6, 7, 5, 6, 5, 7, 5], [(0, 0, 2), (1, 0, 4), (2, 0, 2), (3, 0, 5), (2, 2, 5), (1, 4, 2), (0, 2,
  5), (4, 0, 1), (5, 1, 4), (6, 0, 1), (7, 0, 5), (6, 1, 6), (5, 0, 1), (4, 1, 5)], [13170, 13184, 14172, 14175,
  15161, 15173], [(15162, 15175), (14173, 14170), (13171, 13185), (13185, 13171), (14170, 14173), (15175, 15162),
  (16160, 15174), (17164, 16162), (17150, 17163), (18153, 17151), (17151, 18153), (17163, 17150), (16162, 17164),
  (15174, 16160)], [(1318, [-2, -2, -2, -2, 0, -2]), (1517, [0, 0, 0, 0, -2]), (1615, [-2, -2, -2, -2, -2, -2]),
  (1616, [0, 0, -3, -3, -3, -3]), (1715, [-3, -2, -2, -2, -2, -2]), (1716, [-2, -2, -2, 0, -2, -2])], [], 2)
def D52 : TD := ([7, 7, 4, 7, 6, 5], [(0, 0, 2), (1, 0, 2), (2, 0, 4), (1, 2, 5), (0, 2, 5), (3, 0, 1), (4, 3, 3), (5,
  0, 5), (4, 0, 3), (3, 1, 6)], [14180, 14194, 15160, 15174, 15182, 16162], [(14181, 15175), (14195, 15184), (15184,
  14195), (15175, 14181), (16160, 15183), (17163, 15171), (16163, 15161), (15161, 16163), (15171, 17163), (15183,
  16160)], [(1516, [0, -1, -1, -1, -1, -1]), (1518, [-1, -1, 0, 1, -1, -1]), (1716, [1, 1, 1, 1, 1, 1])], [], 1)
def D53 : TD := ([7, 7, 4, 7, 6, 5], [(0, 0, 5), (1, 0, 5), (2, 0, 4), (1, 5, 2), (0, 5, 2), (3, 0, 6), (4, 0, 3), (5,
  0, 5), (4, 3, 3), (3, 6, 1)], [15185, 16165, 16171, 16183, 17151, 17163], [(16184, 17152), (16175, 17164), (17164,
  16175), (17152, 16184), (16160, 17183), (17162, 16180), (16172, 15180), (15180, 16172), (16180, 17162), (17183,
  16160)], [(1518, [-1, -1, -1, -1, -1]), (1716, [-1, -1, 1, 0, -1, -1]), (1718, [1, 1, 1, 1, 1, 1])], [], 1)
def D54 : TD := ([7, 6, 6, 7, 5, 6, 6, 7, 4], [(0, 0, 1), (1, 0, 6), (0, 1, 1), (2, 2, 4), (3, 0, 2), (4, 0, 5), (3,
  2, 5), (2, 0, 2), (0, 2, 5), (5, 0, 1), (6, 2, 4), (7, 0, 1), (8, 0, 4), (7, 1, 6), (6, 0, 2), (5, 1, 5)], [13170,
  13184, 14172, 14175, 15161, 15173], [(16161, 16174), (16174, 16161), (15162, 15175), (14173, 14170), (13171, 13185),
  (13185, 13171), (14170, 14173), (15175, 15162), (16160, 15174), (17164, 16162), (17155, 17163), (18142, 17151),
  (17151, 18142), (17163, 17155), (16162, 17164), (15174, 16160)], [(1317, [0, 1, 1, 1, 1, 1]), (1417, [1, 1]), (1516,
  [1, 0, 1, 1, 1, 1]), (1616, [1, 1]), (1715, [0, -1, -1, -1, -1])], [], 1)
def D55 : TD := ([7, 6, 7, 5, 6, 6, 7, 4, 6], [(0, 0, 2), (1, 0, 4), (2, 0, 2), (3, 0, 5), (2, 2, 5), (1, 4, 2), (0,
  2, 5), (4, 0, 1), (5, 2, 4), (6, 0, 1), (7, 0, 4), (6, 1, 6), (5, 0, 1), (8, 0, 6), (5, 1, 1), (4, 1, 5)], [13170,
  13184, 14172, 14175, 15161, 15173], [(15162, 15175), (14173, 14170), (13171, 13185), (13185, 13171), (14170, 14173),
  (15175, 15162), (16160, 15174), (17164, 16162), (17155, 17163), (18142, 17151), (17151, 18142), (17163, 17155),
  (17150, 18153), (18153, 17150), (16162, 17164), (15174, 16160)], [(1317, [0, 1, 1, 1, 1, 1]), (1417, [1, 1]), (1516,
  [1, 0, 1, 1, 1, 1]), (1616, [1, 1]), (1715, [0, -1, -1, -1, -1])], [], 1)
def tbs : List Tab := [tab D0, tab D1, tab D2, tab D3, tab D4, tab D5, tab D6, tab D7, tab D8, tab D9, tab D10, tab D11, tab D12, tab D13, tab D14, tab D15, tab D16, tab D17, tab D18,
  tab D19, tab D20, tab D21, tab D22, tab D23, tab D24, tab D25, tab D26, tab D27, tab D28, tab D29, tab D30, tab D31, tab D32, tab D33, tab D34, tab D35, tab D36, tab D37, tab D38, tab D39, tab D40,
  tab D41, tab D42, tab D43, tab D44, tab D45, tab D46, tab D47, tab D48, tab D49, tab D50, tab D51, tab D52, tab D53, tab D54, tab D55]
def tbf (j : ℕ) : Tab := tbs.getD j (tab D0)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4

def w_aa_0 : Wl := [([13, 6, 2, 1, 0], .cen 0 0), ([18, 6, 2, 1, 0], .cen 0 0), ([13, 9, 2, 1, 0], .cen 0 0),
  ([18, 9, 2, 1, 0], .cen 0 0), ([22, 13, 6, 1, 0], .cen 0 0), ([22, 18, 6, 1, 0], .cen 0 0), ([22, 13, 9, 1,
  0], .cen 0 0), ([22, 18, 9, 1, 0], .cen 0 0), ([10, 5, 1, 6, 0], .cen 0 6), ([21, 5, 1, 6, 0], .cen 0 6),
  ([17, 10, 1, 6, 0], .cen 0 6), ([21, 17, 1, 6, 0], .cen 0 6), ([14, 10, 5, 6, 0], .cen 0 6), ([21, 14, 5, 6,
  0], .cen 0 6), ([17, 14, 10, 6, 0], .cen 0 6), ([21, 17, 14, 6, 0], .cen 0 6)]
def w_aa_1 : Wl := [([11, 2, 1, 0], .tab [] 1 [(0, 1), (3, 0), (2, 0), (1, 6), (4, 0)]), ([20, 6, 1, 0], .tab
  [] 1 [(1, 0), (3, 3), (0, 0), (2, 0), (4, 0)]), ([20, 9, 1, 0], .tab [] 1 [(1, 0), (3, 0), (0, 0), (2, 0), (4,
  0)]), ([4, 13, 1, 0], .tab [] 1 [(2, 1), (3, 3), (1, 6), (0, 0), (4, 0)]), ([4, 18, 1, 0], .tab [] 1 [(2, 1),
  (3, 0), (1, 6), (0, 0), (4, 0)]), ([11, 22, 1, 0], .tab [] 1 [(0, 1), (3, 3), (2, 0), (1, 6), (4, 0)]), ([12,
  3, 2, 0], .tab [] 8 [(0, 0), (2, 0), (3, 1), (1, 0), (4, 0)]), ([19, 6, 2, 0], .tab [] 7 [(1, 0), (3, 3), (0,
  0), (2, 0), (4, 0)]), ([19, 9, 2, 0], .tab [] 7 [(1, 0), (3, 0), (0, 0), (2, 0), (4, 0)]), ([12, 22, 2, 0],
  .tab [] 8 [(0, 0), (2, 0), (3, 0), (1, 0), (4, 0)]), ([20, 1, 5, 0], .tab [] 8 [(0, 5), (1, 0), (3, 1), (2,
  0), (4, 0)]), ([11, 4, 5, 0], .tab [] 7 [(2, 0), (3, 3), (0, 5), (1, 0), (4, 0)]), ([20, 14, 5, 0], .tab [] 8
  [(0, 5), (1, 0), (3, 0), (2, 0), (4, 0)]), ([11, 17, 5, 0], .tab [] 7 [(2, 0), (3, 0), (0, 5), (1, 0), (4,
  0)]), ([19, 1, 6, 0], .tab [] 1 [(0, 0), (3, 0), (1, 0), (2, 6), (4, 0)]), ([12, 5, 6, 0], .tab [] 1 [(2, 0),
  (3, 3), (0, 6), (1, 0), (4, 0)]), ([3, 10, 6, 0], .tab [] 1 [(1, 1), (3, 0), (2, 6), (0, 6), (4, 0)]), ([19,
  14, 6, 0], .tab [] 1 [(0, 0), (3, 3), (1, 0), (2, 6), (4, 0)]), ([12, 17, 6, 0], .tab [] 1 [(2, 0), (3, 0),
  (0, 6), (1, 0), (4, 0)]), ([3, 21, 6, 0], .tab [] 1 [(1, 1), (3, 3), (2, 6), (0, 6), (4, 0)])]
def w_aw5_0 : Wl := [([26, 5, 19, 1, 0], .tab [] 13 [(2, 1), (3, 0), (5, 0), (1, 0), (0, 0), (4, 0)]), ([29,
  10, 19, 1, 0], .tab [] 11 [(0, 0), (2, 0), (3, 0), (5, 0), (1, 0), (4, 0)]), ([30, 11, 18, 2, 0], .tab [(3,
  1)] 35 [(3, 0), (6, 0), (0, 0), (1, 0), (4, 0), (5, 0), (2, 2)]), ([26, 10, 18, 3, 0], .tab [] 33 [(2, 0), (3,
  0), (5, 0), (0, 0), (1, 0), (4, 0)]), ([30, 12, 18, 3, 0], .tab [(3, 1)] 38 [(2, 1), (3, 0), (5, 0), (6, 1),
  (0, 0), (1, 0), (4, 0)]), ([25, 11, 19, 4, 0], .tab [(3, 6)] 37 [(3, 0), (5, 0), (2, 3), (6, 4), (0, 0), (1,
  0), (4, 0)]), ([29, 13, 19, 4, 0], .tab [] 34 [(2, 0), (3, 0), (5, 0), (0, 0), (1, 0), (4, 0)]), ([25, 12, 19,
  5, 0], .tab [(3, 6)] 36 [(1, 0), (6, 3), (3, 1), (5, 0), (4, 0), (0, 0), (2, 0)]), ([29, 2, 18, 6, 0], .tab []
  11 [(1, 0), (2, 4), (3, 0), (5, 0), (0, 0), (4, 0)]), ([26, 13, 18, 6, 0], .tab [] 13 [(2, 0), (3, 0), (5, 0),
  (0, 0), (1, 0), (4, 0)])]
def w_aw6_0 : Wl := [([26, 6, 2, 19, 1, 0], .tab [] 9 [(0, 0), (2, 0), (3, 0), (6, 0), (4, 1), (1, 0), (5,
  4)]), ([26, 9, 2, 19, 1, 0], .tab [] 9 [(0, 0), (2, 0), (3, 0), (6, 0), (4, 1), (1, 0), (5, 0)]), ([30, 13, 6,
  18, 2, 0], .tab [(3, 1)] 10 [(1, 5), (7, 3), (3, 1), (6, 0), (0, 1), (4, 0), (5, 0)]), ([30, 13, 9, 18, 2, 0],
  .tab [(3, 1)] 10 [(1, 5), (7, 3), (3, 1), (6, 0), (0, 1), (4, 1), (5, 0)]), ([30, 25, 10, 19, 2, 0], .tab []
  18 [(3, 0), (5, 0), (2, 0), (6, 4), (0, 0), (1, 0), (4, 0)]), ([30, 25, 13, 19, 5, 0], .tab [] 19 [(3, 0), (5,
  0), (2, 0), (6, 4), (0, 0), (1, 0), (4, 0)]), ([26, 10, 1, 18, 6, 0], .tab [] 9 [(1, 0), (2, 5), (3, 0), (6,
  0), (5, 1), (0, 0), (4, 0)]), ([26, 14, 10, 18, 6, 0], .tab [] 9 [(1, 0), (2, 5), (3, 0), (6, 0), (4, 1), (0,
  0), (5, 4)]), ([29, 5, 1, 19, 6, 0], .tab [] 10 [(0, 5), (2, 0), (3, 0), (6, 0), (1, 1), (4, 1), (5, 0)]),
  ([29, 14, 5, 19, 6, 0], .tab [] 10 [(0, 5), (2, 0), (3, 0), (6, 0), (1, 1), (5, 0), (4, 0)])]
def w_aw6_1 : Wl := [([11, 30, 19, 2, 0], .tab [(1, 6)] 17 [(3, 6), (2, 3), (6, 5), (0, 1), (1, 0), (5, 0),
  (4, 0)]), ([27, 6, 18, 3, 0], .tab [(0, 2)] 12 [(1, 0), (4, 3), (0, 0), (6, 0), (3, 1), (5, 0)]), ([27, 9, 18,
  3, 0], .tab [(3, 1)] 12 [(1, 0), (4, 0), (0, 0), (6, 2), (3, 1), (5, 0)]), ([12, 30, 19, 3, 0], .tab [(0, 1),
  (6, 5)] 44 [(0, 0), (6, 0), (7, 4), (2, 1), (3, 0), (4, 0), (1, 0), (5, 0)]), ([11, 25, 19, 4, 0], .tab [(3,
  6), (6, 4)] 45 [(0, 0), (7, 4), (2, 3), (3, 0), (4, 0), (6, 5), (1, 0), (5, 0)]), ([29, 1, 18, 5, 0], .tab []
  14 [(2, 0), (3, 0), (5, 0), (0, 0), (1, 0), (4, 1)]), ([29, 14, 18, 5, 0], .tab [] 14 [(2, 0), (3, 0), (5, 0),
  (0, 0), (1, 0), (4, 0)]), ([12, 25, 19, 5, 0], .tab [(1, 1)] 16 [(3, 0), (4, 0), (2, 3), (6, 1), (0, 6), (1,
  4), (5, 0)])]
def w_iso5_0 : Wl := [([34, 12, 26, 3, 1, 0], .tab [(3, 1)] 19 [(4, 1), (6, 0), (7, 2), (3, 1), (2, 1), (1,
  6), (5, 0)]), ([37, 19, 27, 4, 1, 0], .tab [(6, 4)] 18 [(4, 6), (3, 3), (7, 2), (6, 4), (1, 6), (2, 1), (5,
  0)])]
def w_iso6_0 : Wl := [([38, 33, 12, 28, 2, 1, 0], .tab [] 19 [(4, 0), (6, 0), (3, 1), (7, 4), (2, 1), (1, 6),
  (5, 0)]), ([34, 13, 9, 27, 3, 1, 0], .tab [] 23 [(0, 0), (2, 0), (6, 4), (3, 0), (4, 0), (7, 0), (1, 0), (5,
  0)]), ([34, 18, 9, 27, 3, 1, 0], .tab [] 23 [(0, 0), (2, 0), (6, 0), (3, 0), (4, 0), (7, 0), (1, 0), (5, 0)]),
  ([34, 22, 11, 27, 3, 1, 0], .tab [] 42 [(3, 0), (6, 3), (4, 0), (7, 0), (0, 1), (2, 0), (1, 3), (5, 0)]),
  ([37, 20, 9, 27, 4, 1, 0], .tab [] 41 [(0, 0), (2, 0), (6, 0), (3, 0), (4, 0), (7, 0), (1, 0), (5, 0)]), ([37,
  22, 13, 27, 4, 1, 0], .tab [] 28 [(0, 1), (6, 4), (3, 0), (4, 0), (7, 0), (2, 0), (1, 5), (5, 0)]), ([37, 22,
  18, 27, 4, 1, 0], .tab [] 28 [(0, 1), (6, 4), (3, 0), (4, 0), (7, 0), (2, 0), (1, 5), (5, 1)]), ([38, 33, 19,
  26, 5, 1, 0], .tab [] 18 [(4, 0), (6, 0), (3, 5), (7, 4), (1, 6), (2, 1), (5, 0)])]
def w_iso6_1 : Wl := [([37, 13, 27, 2, 1, 0], .tab [] 14 [(3, 1), (4, 0), (6, 0), (2, 1), (1, 6), (5, 0)]),
  ([37, 18, 27, 2, 1, 0], .tab [] 14 [(3, 1), (4, 0), (6, 0), (2, 1), (1, 6), (5, 1)]), ([11, 33, 28, 2, 1, 0],
  .tab [] 16 [(4, 0), (5, 0), (3, 4), (0, 1), (2, 0), (1, 3), (6, 0)]), ([11, 34, 26, 3, 1, 0], .tab [(3, 1)] 16
  [(4, 1), (5, 0), (7, 5), (0, 1), (2, 0), (1, 3), (6, 0)]), ([20, 37, 28, 4, 1, 0], .tab [(5, 3)] 17 [(4, 5),
  (7, 5), (0, 0), (1, 0), (2, 1), (6, 0), (5, 0)]), ([20, 38, 26, 5, 1, 0], .tab [] 17 [(4, 6), (3, 2), (0, 0),
  (1, 0), (2, 1), (6, 0), (5, 0)]), ([34, 13, 27, 5, 1, 0], .tab [] 12 [(2, 1), (5, 3), (1, 6), (3, 5), (4, 0),
  (6, 0)]), ([34, 18, 27, 5, 1, 0], .tab [] 12 [(2, 1), (5, 0), (1, 6), (3, 5), (4, 0), (6, 0)])]
def w_loose6_0 : Wl := [([6, 3, 27, 1, 2, 0], .tab [] 0 [(0, 0), (3, 0), (4, 0), (2, 1), (5, 1), (1, 0), (6,
  4)]), ([9, 3, 27, 1, 2, 0], .tab [] 0 [(0, 0), (3, 0), (4, 0), (2, 1), (5, 1), (1, 0), (6, 0)]), ([3, 6, 27,
  1, 2, 0], .tab [] 0 [(0, 0), (3, 0), (4, 0), (2, 1), (6, 1), (1, 0), (5, 4)]), ([22, 6, 27, 1, 2, 0], .tab []
  0 [(0, 0), (3, 0), (4, 0), (2, 1), (6, 0), (1, 0), (5, 4)]), ([3, 9, 27, 1, 2, 0], .tab [] 0 [(0, 0), (3, 0),
  (4, 0), (2, 1), (6, 1), (1, 0), (5, 0)]), ([22, 9, 27, 1, 2, 0], .tab [] 0 [(0, 0), (3, 0), (4, 0), (2, 1),
  (6, 0), (1, 0), (5, 0)]), ([6, 22, 27, 1, 2, 0], .tab [] 0 [(0, 0), (3, 0), (4, 0), (2, 1), (5, 0), (1, 0),
  (6, 4)]), ([9, 22, 27, 1, 2, 0], .tab [] 0 [(0, 0), (3, 0), (4, 0), (2, 1), (5, 0), (1, 0), (6, 0)]), ([18, 1,
  26, 6, 3, 0], .tab [] 3 [(3, 0), (4, 0), (1, 1), (5, 1), (0, 3), (2, 0), (6, 0)]), ([52, 2, 1, 26, 6, 3, 0],
  .tab [] 3 [(3, 0), (4, 0), (1, 1), (5, 1), (0, 3), (2, 0), (7, 4)]), ([18, 14, 26, 6, 3, 0], .tab [] 3 [(3,
  0), (4, 0), (1, 1), (5, 0), (0, 3), (2, 0), (6, 0)]), ([52, 2, 14, 26, 6, 3, 0], .tab [] 3 [(3, 0), (4, 0),
  (1, 1), (5, 0), (0, 3), (2, 0), (7, 4)]), ([1, 18, 26, 6, 3, 0], .tab [] 3 [(3, 0), (4, 0), (1, 1), (6, 1),
  (0, 3), (2, 0), (5, 0)]), ([14, 18, 26, 6, 3, 0], .tab [] 3 [(3, 0), (4, 0), (1, 1), (6, 0), (0, 3), (2, 0),
  (5, 0)]), ([49, 2, 18, 26, 6, 3, 0], .tab [] 3 [(3, 0), (4, 0), (1, 1), (7, 2), (0, 3), (2, 0), (5, 0)]),
  ([18, 41, 2, 26, 6, 3, 0], .tab [] 3 [(3, 0), (4, 0), (1, 1), (6, 2), (0, 3), (2, 0), (7, 0)]), ([44, 41, 2,
  26, 6, 3, 0], .tab [] 3 [(3, 0), (4, 0), (1, 1), (6, 2), (0, 3), (2, 0), (7, 4)]), ([1, 44, 2, 26, 6, 3, 0],
  .tab [] 3 [(3, 0), (4, 0), (1, 1), (7, 1), (0, 3), (2, 0), (6, 4)]), ([14, 44, 2, 26, 6, 3, 0], .tab [] 3 [(3,
  0), (4, 0), (1, 1), (7, 0), (0, 3), (2, 0), (6, 4)]), ([41, 44, 2, 26, 6, 3, 0], .tab [] 3 [(3, 0), (4, 0),
  (1, 1), (7, 2), (0, 3), (2, 0), (6, 4)]), ([18, 2, 27, 6, 3, 0], .tab [] 5 [(2, 0), (5, 4), (6, 1), (0, 0),
  (1, 0), (3, 3), (4, 0)]), ([18, 17, 27, 6, 3, 0], .tab [] 5 [(2, 0), (5, 0), (6, 1), (0, 0), (1, 0), (3, 3),
  (4, 0)]), ([2, 18, 27, 6, 3, 0], .tab [] 5 [(2, 0), (6, 4), (5, 1), (0, 0), (1, 0), (3, 3), (4, 0)]), ([17,
  18, 27, 6, 3, 0], .tab [] 5 [(2, 0), (6, 0), (5, 1), (0, 0), (1, 0), (3, 3), (4, 0)]), ([53, 1, 18, 27, 6, 3,
  0], .tab [] 5 [(2, 0), (7, 3), (5, 1), (0, 0), (1, 0), (3, 3), (4, 0)]), ([18, 45, 1, 27, 6, 3, 0], .tab [] 5
  [(2, 0), (6, 3), (7, 1), (0, 0), (1, 0), (3, 3), (4, 0)]), ([21, 5, 27, 1, 4, 0], .tab [] 6 [(2, 5), (5, 1),
  (0, 0), (1, 0), (3, 1), (4, 0), (6, 0)]), ([5, 21, 27, 1, 4, 0], .tab [] 6 [(2, 5), (6, 1), (0, 0), (1, 0),
  (3, 1), (4, 0), (5, 0)]), ([22, 21, 27, 1, 4, 0], .tab [] 6 [(2, 5), (6, 0), (0, 0), (1, 0), (3, 1), (4, 0),
  (5, 0)]), ([49, 6, 21, 27, 1, 4, 0], .tab [] 6 [(2, 5), (7, 2), (0, 0), (1, 0), (3, 1), (4, 0), (5, 0)]),
  ([21, 22, 27, 1, 4, 0], .tab [] 6 [(2, 5), (5, 0), (0, 0), (1, 0), (3, 1), (4, 0), (6, 0)]), ([21, 41, 6, 27,
  1, 4, 0], .tab [] 6 [(2, 5), (6, 2), (0, 0), (1, 0), (3, 1), (4, 0), (7, 0)]), ([21, 6, 28, 1, 4, 0], .tab []
  2 [(1, 0), (5, 4), (0, 4), (3, 0), (4, 0), (2, 0), (6, 0)]), ([50, 5, 6, 28, 1, 4, 0], .tab [] 2 [(1, 0), (5,
  4), (0, 4), (3, 0), (4, 0), (2, 0), (7, 1)]), ([21, 9, 28, 1, 4, 0], .tab [] 2 [(1, 0), (5, 0), (0, 4), (3,
  0), (4, 0), (2, 0), (6, 0)]), ([50, 5, 9, 28, 1, 4, 0], .tab [] 2 [(1, 0), (5, 0), (0, 4), (3, 0), (4, 0), (2,
  0), (7, 1)]), ([6, 21, 28, 1, 4, 0], .tab [] 2 [(1, 0), (6, 4), (0, 4), (3, 0), (4, 0), (2, 0), (5, 0)]), ([9,
  21, 28, 1, 4, 0], .tab [] 2 [(1, 0), (6, 0), (0, 4), (3, 0), (4, 0), (2, 0), (5, 0)]), ([53, 5, 21, 28, 1, 4,
  0], .tab [] 2 [(1, 0), (7, 3), (0, 4), (3, 0), (4, 0), (2, 0), (5, 0)]), ([6, 42, 5, 28, 1, 4, 0], .tab [] 2
  [(1, 0), (7, 4), (0, 4), (3, 0), (4, 0), (2, 0), (6, 1)]), ([9, 42, 5, 28, 1, 4, 0], .tab [] 2 [(1, 0), (7,
  0), (0, 4), (3, 0), (4, 0), (2, 0), (6, 1)]), ([45, 42, 5, 28, 1, 4, 0], .tab [] 2 [(1, 0), (7, 3), (0, 4),
  (3, 0), (4, 0), (2, 0), (6, 1)]), ([21, 45, 5, 28, 1, 4, 0], .tab [] 2 [(1, 0), (6, 3), (0, 4), (3, 0), (4,
  0), (2, 0), (7, 0)]), ([42, 45, 5, 28, 1, 4, 0], .tab [] 2 [(1, 0), (6, 3), (0, 4), (3, 0), (4, 0), (2, 0),
  (7, 1)]), ([4, 1, 27, 6, 5, 0], .tab [] 0 [(0, 5), (3, 0), (4, 0), (1, 1), (5, 1), (2, 0), (6, 4)]), ([17, 1,
  27, 6, 5, 0], .tab [] 0 [(0, 5), (3, 0), (4, 0), (1, 1), (5, 1), (2, 0), (6, 0)]), ([1, 4, 27, 6, 5, 0], .tab
  [] 0 [(0, 5), (3, 0), (4, 0), (1, 1), (6, 1), (2, 0), (5, 4)]), ([14, 4, 27, 6, 5, 0], .tab [] 0 [(0, 5), (3,
  0), (4, 0), (1, 1), (6, 0), (2, 0), (5, 4)]), ([4, 14, 27, 6, 5, 0], .tab [] 0 [(0, 5), (3, 0), (4, 0), (1,
  1), (5, 0), (2, 0), (6, 4)]), ([17, 14, 27, 6, 5, 0], .tab [] 0 [(0, 5), (3, 0), (4, 0), (1, 1), (5, 0), (2,
  0), (6, 0)]), ([1, 17, 27, 6, 5, 0], .tab [] 0 [(0, 5), (3, 0), (4, 0), (1, 1), (6, 1), (2, 0), (5, 0)]),
  ([14, 17, 27, 6, 5, 0], .tab [] 0 [(0, 5), (3, 0), (4, 0), (1, 1), (6, 0), (2, 0), (5, 0)])]
def w_loose6_1 : Wl := [([18, 26, 6, 2, 0], .tab [] 52 [(0, 0), (2, 0), (5, 0), (1, 0), (3, 2), (4, 0)]),
  ([21, 28, 1, 5, 0], .tab [] 53 [(0, 0), (2, 0), (5, 0), (1, 0), (3, 1), (4, 0)])]
def w_ww56_0 : Wl := [([35, 5, 27, 1, 10, 0], .tab [(4, 1)] 20 [(4, 1), (6, 0), (7, 0), (2, 0), (1, 0), (0,
  0), (5, 0)]), ([37, 18, 27, 1, 10, 0], .tab [] 15 [(0, 0), (3, 0), (4, 0), (6, 0), (1, 0), (2, 0), (5, 0)]),
  ([37, 22, 26, 4, 10, 0], .tab [(2, 1)] 43 [(1, 1), (2, 0), (5, 0), (7, 1), (0, 4), (3, 0), (4, 0), (6, 0)]),
  ([34, 18, 27, 4, 10, 0], .tab [] 39 [(1, 0), (2, 0), (5, 0), (0, 0), (3, 0), (4, 0), (6, 0)]), ([36, 1, 27, 5,
  10, 0], .tab [(4, 6), (7, 4)] 49 [(0, 5), (8, 2), (2, 0), (1, 2), (5, 1), (3, 0), (4, 0), (6, 0), (7, 5)]),
  ([36, 1, 26, 6, 10, 0], .tab [(4, 6)] 24 [(2, 1), (7, 4), (4, 6), (6, 0), (3, 4), (1, 0), (0, 0), (5, 0)]),
  ([35, 22, 26, 6, 10, 0], .tab [(4, 6)] 21 [(2, 1), (7, 4), (4, 6), (6, 0), (3, 4), (0, 0), (1, 3), (5, 4)]),
  ([36, 6, 26, 2, 11, 0], .tab [(4, 1)] 21 [(0, 1), (3, 0), (4, 0), (6, 0), (7, 2), (2, 0), (1, 1), (5, 4)]),
  ([37, 17, 26, 2, 11, 0], .tab [(3, 1)] 24 [(0, 1), (3, 0), (4, 0), (6, 0), (7, 1), (1, 3), (2, 0), (5, 0)]),
  ([35, 6, 27, 2, 11, 0], .tab [(3, 2), (7, 1)] 50 [(0, 1), (3, 0), (7, 0), (4, 0), (6, 0), (8, 2), (2, 0), (1,
  1), (5, 4)]), ([37, 21, 27, 3, 11, 0], .tab [] 40 [(0, 0), (3, 0), (4, 0), (6, 0), (1, 0), (2, 0), (5, 0)]),
  ([35, 17, 26, 4, 11, 0], .tab [(0, 3), (2, 6)] 51 [(0, 1), (7, 0), (4, 1), (6, 0), (8, 4), (1, 3), (2, 0), (5,
  0)]), ([36, 2, 27, 6, 11, 0], .tab [(4, 6)] 15 [(2, 0), (7, 3), (4, 6), (6, 0), (1, 3), (0, 0), (5, 0)]),
  ([34, 21, 27, 6, 11, 0], .tab [] 20 [(4, 0), (6, 0), (3, 3), (0, 0), (1, 3), (2, 0), (5, 0)])]
def w_ww66_0 : Wl := [([34, 18, 2, 27, 1, 10, 0], .tab [] 29 [(0, 1), (5, 0), (3, 0), (1, 2), (2, 0), (6, 0),
  (4, 0), (7, 0)]), ([38, 20, 2, 27, 1, 10, 0], .tab [] 27 [(0, 0), (3, 0), (4, 0), (7, 0), (5, 2), (1, 0), (2,
  0), (6, 0)]), ([33, 20, 4, 27, 5, 10, 0], .tab [(2, 1)] 22 [(4, 0), (7, 0), (5, 3), (3, 0), (0, 5), (8, 0),
  (2, 1), (6, 0)]), ([37, 22, 4, 27, 5, 10, 0], .tab [(3, 5)] 26 [(0, 4), (3, 0), (4, 0), (7, 0), (8, 0), (2,
  1), (6, 0), (5, 0)]), ([38, 19, 2, 27, 1, 11, 0], .tab [(4, 1)] 4 [(0, 1), (5, 0), (7, 3), (3, 3), (4, 0), (8,
  0), (2, 6), (6, 0)]), ([34, 21, 4, 27, 1, 11, 0], .tab [(3, 2)] 4 [(4, 1), (7, 0), (6, 3), (8, 2), (2, 6), (1,
  3), (0, 0), (5, 0)]), ([36, 17, 6, 27, 1, 11, 0], .tab [] 4 [(2, 0), (6, 0), (5, 3), (1, 0), (0, 0), (3, 0),
  (4, 0), (7, 0)]), ([36, 17, 6, 26, 2, 11, 0], .tab [(4, 1)] 22 [(2, 0), (6, 0), (5, 3), (1, 0), (0, 0), (8,
  0), (4, 1), (7, 0)]), ([38, 21, 6, 26, 2, 11, 0], .tab [(4, 1)] 26 [(0, 6), (1, 0), (2, 0), (6, 0), (8, 3),
  (4, 1), (7, 0), (5, 0)]), ([38, 20, 3, 27, 2, 11, 0], .tab [(2, 6), (8, 4)] 46 [(0, 1), (3, 0), (4, 0), (7,
  0), (5, 2), (9, 0), (8, 0), (2, 4), (6, 0)]), ([35, 17, 6, 27, 2, 11, 0], .tab [(3, 2), (8, 1)] 47 [(0, 0),
  (9, 0), (8, 1), (4, 1), (7, 0), (1, 0), (2, 0), (6, 0), (5, 3)]), ([37, 22, 17, 27, 2, 11, 0], .tab [] 30 [(2,
  0), (5, 0), (1, 0), (6, 4), (0, 0), (3, 0), (4, 0), (7, 0)]), ([38, 33, 18, 27, 2, 11, 0], .tab [] 31 [(4, 0),
  (6, 0), (3, 0), (7, 4), (0, 2), (1, 0), (2, 0), (5, 0)]), ([36, 22, 1, 27, 5, 11, 0], .tab [(4, 6), (8, 4)] 46
  [(0, 6), (1, 0), (2, 0), (6, 0), (5, 2), (9, 0), (8, 0), (4, 4), (7, 0)]), ([33, 19, 4, 27, 5, 11, 0], .tab
  [(1, 2), (8, 1)] 47 [(0, 5), (9, 0), (8, 1), (2, 1), (6, 0), (3, 0), (4, 0), (7, 0), (5, 3)]), ([34, 22, 17,
  27, 5, 11, 0], .tab [] 31 [(2, 0), (5, 0), (1, 0), (6, 4), (0, 0), (3, 0), (4, 0), (7, 0)]), ([38, 33, 21, 27,
  5, 11, 0], .tab [] 30 [(4, 0), (6, 0), (3, 0), (7, 4), (0, 5), (1, 0), (2, 0), (5, 0)]), ([34, 18, 1, 26, 6,
  11, 0], .tab [] 29 [(0, 0), (5, 0), (1, 0), (3, 2), (4, 0), (7, 0), (2, 0), (6, 0)]), ([36, 22, 1, 26, 6, 11,
  0], .tab [] 27 [(0, 6), (1, 0), (2, 0), (6, 0), (5, 2), (3, 0), (4, 0), (7, 0)]), ([35, 22, 1, 27, 6, 11, 0],
  .tab [(4, 6)] 4 [(0, 0), (5, 0), (6, 3), (1, 3), (2, 0), (8, 3), (4, 6), (7, 0)]), ([37, 18, 3, 27, 6, 11, 0],
  .tab [(7, 4)] 4 [(2, 1), (6, 0), (7, 3), (8, 5), (4, 6), (3, 3), (0, 6), (5, 0)]), ([33, 20, 5, 27, 6, 11, 0],
  .tab [] 4 [(4, 0), (7, 0), (5, 3), (3, 0), (0, 6), (1, 0), (2, 0), (6, 0)])]
def w_ww66_1 : Wl := [([19, 38, 27, 1, 10, 0], .tab [(0, 6)] 32 [(0, 6), (1, 0), (3, 1), (4, 0), (5, 0), (7,
  0), (2, 1), (6, 0)]), ([19, 33, 27, 3, 10, 0], .tab [(2, 1), (0, 5), (8, 1)] 54 [(0, 4), (8, 0), (7, 0), (2,
  1), (6, 0), (9, 1), (3, 3), (4, 0), (5, 0)]), ([21, 38, 27, 3, 10, 0], .tab [(0, 1), (7, 5)] 48 [(0, 0), (7,
  0), (8, 4), (3, 1), (4, 0), (5, 0), (1, 0), (2, 0), (6, 0)]), ([21, 33, 27, 5, 10, 0], .tab [(1, 1)] 25 [(0,
  6), (1, 0), (2, 0), (6, 0), (7, 1), (3, 3), (4, 0), (5, 0)]), ([37, 17, 26, 2, 11, 0], .tab [(3, 1)] 25 [(0,
  1), (3, 0), (4, 0), (6, 0), (7, 1), (1, 3), (2, 0), (5, 0)]), ([35, 17, 26, 4, 11, 0], .tab [(0, 3), (1, 4),
  (8, 5)] 55 [(0, 1), (7, 0), (4, 1), (6, 0), (9, 4), (1, 3), (2, 0), (5, 0), (8, 0)]), ([37, 22, 26, 4, 11, 0],
  .tab [(3, 5), (7, 4)] 48 [(0, 4), (7, 5), (8, 4), (1, 1), (2, 0), (5, 0), (3, 0), (4, 0), (6, 0)]), ([35, 22,
  26, 6, 11, 0], .tab [(0, 5)] 32 [(0, 5), (3, 0), (1, 1), (2, 0), (5, 0), (7, 0), (4, 1), (6, 0)])]
set_option maxHeartbeats 100000000 in
def caa03 : sAA tbf w_aa_0 0 3 = true :=
  nodeF_im (leavesT_im (dl_pos _ _)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 7 rfl
    (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_sp (by norm_num) (fun s => leaves_sp) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def caa11 : sAA tbf w_aa_1 1 1 = true :=
  nodeF_im (leavesT_im (dl_pos _ _)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 7 rfl
    (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
set_option maxHeartbeats 100000000 in
def caw603 : sAW tbf w_aw6_0 6 0 3 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 7 rfl
    (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 6 (by norm_num) rfl (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_sp (by norm_num) (fun s => nodeF_sp (by norm_num) (fun s => leaves_sp)) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)))
set_option maxHeartbeats 100000000 in
def chu603 : sHU tbf [] 6 0 3 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 6 (by norm_num) rfl (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_sp (by norm_num) (fun s => nodeF_sp (by norm_num) (fun s => leaves_sp)) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)))
set_option maxHeartbeats 100000000 in
def cis603 : sIS tbf w_iso6_0 6 0 3 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 6 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_sp (by norm_num) (fun s => nodeF_sp (by norm_num) (fun s => nodeF_sp (by norm_num) (fun s => leaves_sp))) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)))
set_option maxHeartbeats 100000000 in
def caw611 : sAW tbf w_aw6_1 6 1 1 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 7 rfl
    (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 6 (by norm_num) rfl (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def chu611 : sHU tbf [] 6 1 1 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 6 (by norm_num) rfl (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cis611 : sIS tbf w_iso6_1 6 1 1 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 6 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def caw502 : sAW tbf w_aw5_0 5 0 2 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 7 rfl
    (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 5 (by norm_num) rfl (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def chu502 : sHU tbf [] 5 0 2 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 5 rfl
    (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 5 (by norm_num) rfl (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cis502 : sIS tbf w_iso5_0 5 0 2 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 6 5 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def caw510 : sAW tbf [] 5 1 0 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 7 rfl
    (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 5 (by norm_num) rfl (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def chu510 : sHU tbf [] 5 1 0 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 5 rfl
    (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 5 (by norm_num) rfl (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cis510 : sIS tbf [] 5 1 0 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 6 5 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def caw401 : sAW tbf [] 4 0 1 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 7 rfl
    (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_one 4 (by norm_num) rfl (by refine lt4 ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def chu401 : sHU tbf [] 4 0 1 = true :=
  nodeF_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 4 rfl
    (by refine lt4 ?_ ?_ ?_ ?_ <;> exact nodeF_one 4 (by norm_num) rfl (by refine lt4 ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cis401 : sIS tbf [] 4 0 1 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 6 4 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt4 ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cww6603 : sWW tbf w_ww66_0 6 6 0 3 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_sp (by norm_num) (fun s => nodeF_sp (by norm_num) (fun s => nodeF_sp (by norm_num) (fun s => leaves_sp))) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)))
set_option maxHeartbeats 100000000 in
def cww6611 : sWW tbf w_ww66_1 6 6 1 1 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 6 rfl
    (by refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cww5602 : sWW tbf w_ww56_0 5 6 0 2 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 5 rfl
    (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cww5610 : sWW tbf [] 5 6 1 0 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 5 rfl
    (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cww4601 : sWW tbf [] 4 6 0 1 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 4 rfl
    (by refine lt4 ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cww5501 : sWW tbf [] 5 5 0 1 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 5 rfl
    (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 5 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cww5400 : sWW tbf [] 5 4 0 0 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 5 rfl
    (by refine lt5 ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 4 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt4 ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def cww4500 : sWW tbf [] 4 5 0 0 = true :=
  nodeF_im (nodeG_im (nodeG_im (leavesT_im (dl_pos _ _)) (by norm_num)) (by norm_num)) (by norm_num) (base_slit (by norm_num) (by norm_num)) 4 rfl
    (by refine lt4 ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 5 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def clo60 : sLO tbf w_loose6_0 6 [5, 5] = true :=
  lo_im (by norm_num) (by simp) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_sp (by norm_num) (fun s => nodeF_sp (by norm_num) (fun s => nodeF_sp (by norm_num) (fun s => lo_sp))) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)))
set_option maxHeartbeats 100000000 in
def clo61 : sLO tbf w_loose6_1 6 [4] = true :=
  lo_im (by norm_num) (by simp) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 6 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt6 ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def clo50 : sLO tbf [] 5 [5] = true :=
  lo_im (by norm_num) (by simp) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 5 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt5 ?_ ?_ ?_ ?_ ?_ <;> decide +kernel))
set_option maxHeartbeats 100000000 in
def clo41 : sLO tbf [] 4 [] = true :=
  lo_im (by norm_num) (by simp) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> exact nodeF_two 7 4 (by norm_num) (by norm_num) rfl (fun _ => rfl) (by refine lt7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine lt4 ?_ ?_ ?_ ?_ <;> decide +kernel))
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
def ck0 : TD → Bool | (dt, t, _) => okb dt (eof dt t) t
def ck1 : TD → Bool
  | (dt, t, I, N, H, B, q) =>
    rest dt t (I.map iota) (N.map fun p => (iota p.1, iota p.2))
      ((flat H).map fun p => (iota p.1, p.2)) (B.map iota) q
def ck2 : TD → Bool
  | (_, _, I, N, H, B, _) =>
    I.all (fun c => decide (In 0 c)) &&
      N.all (fun p => decide (In 0 p.1 ∧ In 8 p.2)) &&
      (flat H).all (fun p => decide (In 0 p.1)) && B.all (fun c => decide (In 0 c))
def ck3 : TD → Bool | (_, _, _, _, H, _) => H.all fun p => Nat.ble p.2.length 10
def ckr (x : ℕ) : TD → Bool | (_, _, I, N, H, B, q) => row' I N H B q x
lemma tab_ok {a : TD} (h0 : ck0 a = true) (h : ck1 a = true) (h1 : ck2 a = true) (h3 : ck3 a = true)
    (h2 : ∀ x < 13, ckr x a = true) : TabOk (tab a) := by
  obtain ⟨dt, t, I, N, H, B, q⟩ := a
  have h3 : ∀ p ∈ H, p.2.length ≤ 10 := fun p hp => Nat.le_of_ble_eq_true (List.all_eq_true.mp h3 p hp)
  exact ⟨h0, N, good_row h h1 fun x hx => (row_eq h3).symm.trans (h2 x hx)⟩
def T0ok : TabOk (tab D0) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T1ok : TabOk (tab D1) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T2ok : TabOk (tab D2) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T3ok : TabOk (tab D3) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T4ok : TabOk (tab D4) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T5ok : TabOk (tab D5) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T6ok : TabOk (tab D6) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T7ok : TabOk (tab D7) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T8ok : TabOk (tab D8) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T9ok : TabOk (tab D9) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T10ok : TabOk (tab D10) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T11ok : TabOk (tab D11) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T12ok : TabOk (tab D12) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T13ok : TabOk (tab D13) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T14ok : TabOk (tab D14) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T15ok : TabOk (tab D15) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T16ok : TabOk (tab D16) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T17ok : TabOk (tab D17) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T18ok : TabOk (tab D18) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T19ok : TabOk (tab D19) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T20ok : TabOk (tab D20) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T21ok : TabOk (tab D21) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T22ok : TabOk (tab D22) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T23ok : TabOk (tab D23) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T24ok : TabOk (tab D24) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T25ok : TabOk (tab D25) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T26ok : TabOk (tab D26) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T27ok : TabOk (tab D27) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T28ok : TabOk (tab D28) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T29ok : TabOk (tab D29) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T30ok : TabOk (tab D30) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T31ok : TabOk (tab D31) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T32ok : TabOk (tab D32) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T33ok : TabOk (tab D33) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T34ok : TabOk (tab D34) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T35ok : TabOk (tab D35) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T36ok : TabOk (tab D36) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T37ok : TabOk (tab D37) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T38ok : TabOk (tab D38) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T39ok : TabOk (tab D39) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T40ok : TabOk (tab D40) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T41ok : TabOk (tab D41) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T42ok : TabOk (tab D42) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T43ok : TabOk (tab D43) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T44ok : TabOk (tab D44) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T45ok : TabOk (tab D45) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T46ok : TabOk (tab D46) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T47ok : TabOk (tab D47) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T48ok : TabOk (tab D48) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T49ok : TabOk (tab D49) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T50ok : TabOk (tab D50) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T51ok : TabOk (tab D51) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T52ok : TabOk (tab D52) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T53ok : TabOk (tab D53) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T54ok : TabOk (tab D54) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
def T55ok : TabOk (tab D55) := tab_ok (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by refine lt13 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel)
lemma tbf_ok (j : ℕ) : TabOk (tbf j) := by
  have h : ∀ a ∈ tbs, TabOk a := by
    simp only [tbs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨T0ok, T1ok, T2ok, T3ok, T4ok, T5ok, T6ok, T7ok, T8ok, T9ok, T10ok, T11ok, T12ok, T13ok, T14ok,
  T15ok, T16ok, T17ok, T18ok, T19ok, T20ok, T21ok, T22ok, T23ok, T24ok, T25ok, T26ok, T27ok, T28ok, T29ok,
  T30ok, T31ok, T32ok, T33ok, T34ok, T35ok, T36ok, T37ok, T38ok, T39ok, T40ok, T41ok, T42ok, T43ok, T44ok,
  T45ok, T46ok, T47ok, T48ok, T49ok, T50ok, T51ok, T52ok, T53ok, T54ok, T55ok⟩
  unfold tbf
  rcases Nat.lt_or_ge j tbs.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]; exact T0ok
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
set_option maxHeartbeats 1000000 in
theorem checks : Checks tbf := by
  refine ⟨tbf_ok, fun a b h => ?_, fun w a b h => ?_, fun u w a b h => ?_, fun u a b h => ?_, fun m a b h => ?_⟩
  · have h : (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 1) := by unfold Ok1 at h; omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, caa03⟩
    · exact ⟨_, caa11⟩
  · have h : (w = 6 ∧ a = 0 ∧ b = 3) ∨ (w = 6 ∧ a = 1 ∧ b = 1) ∨ (w = 5 ∧ a = 0 ∧ b = 2) ∨ (w = 5 ∧ a = 1 ∧ b = 0) ∨ (w = 4 ∧ a = 0 ∧ b = 1) := by unfold Ok1 at h; omega
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, caw603⟩
    · exact ⟨_, caw611⟩
    · exact ⟨_, caw502⟩
    · exact ⟨_, caw510⟩
    · exact ⟨_, caw401⟩
  · rcases h with ⟨rfl, h2, rfl⟩ | ⟨h1, rfl, h3⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · have h : (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 1) := by unfold Ok1 at h2; omega
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨_, cww6603⟩
      · exact ⟨_, cww6611⟩
    · have h : (u = 5 ∧ a = 0 ∧ b = 2) ∨ (u = 5 ∧ a = 1 ∧ b = 0) ∨ (u = 4 ∧ a = 0 ∧ b = 1) := by unfold Ok1 at h3; omega
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact ⟨_, cww5602⟩
      · exact ⟨_, cww5610⟩
      · exact ⟨_, cww4601⟩
    · exact ⟨_, cww5501⟩
    · exact ⟨_, cww5400⟩
    · exact ⟨_, cww4500⟩
  · have h : (u = 6 ∧ a = 0 ∧ b = 3) ∨ (u = 6 ∧ a = 1 ∧ b = 1) ∨ (u = 5 ∧ a = 0 ∧ b = 2) ∨ (u = 5 ∧ a = 1 ∧ b = 0) ∨ (u = 4 ∧ a = 0 ∧ b = 1) := by unfold Ok1 at h; omega
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, chu603⟩
    · exact ⟨_, chu611⟩
    · exact ⟨_, chu502⟩
    · exact ⟨_, chu510⟩
    · exact ⟨_, chu401⟩
  · have h : (m = 6 ∧ a = 0 ∧ b = 3) ∨ (m = 6 ∧ a = 1 ∧ b = 1) ∨ (m = 5 ∧ a = 0 ∧ b = 2) ∨ (m = 5 ∧ a = 1 ∧ b = 0) ∨ (m = 4 ∧ a = 0 ∧ b = 1) := by unfold Ok1 at h; omega
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, cis603⟩
    · exact ⟨_, cis611⟩
    · exact ⟨_, cis502⟩
    · exact ⟨_, cis510⟩
    · exact ⟨_, cis401⟩
lemma lchecks (m : ℕ) (ds : List ℕ) (h : LOk m ds) : ∃ W, sLO tbf W m ds = true := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨_, clo60⟩, ⟨_, clo61⟩, ⟨_, clo50⟩, ⟨_, clo41⟩]
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
/-! ## From the statement to the surface -/
open Finset
/-- Three mutual neighbours: the third comes next to the second around the first. -/
lemma tri_of {V D : Type*} {T : DartTriangulation V D}
    (par : ∀ {d e : D}, T.tail d = T.tail e → T.head d = T.head e → d = e)
    (h3 : ∀ x y w : V, T.Adj x y → T.Adj y w → T.Adj w x → ∃ d : D, T.tail d = x ∧ (T.tail (T.fnext d) = y ∧ T.tail (T.fnext (T.fnext d)) = w ∨ T.tail (T.fnext d) = w ∧ T.tail (T.fnext (T.fnext d)) = y))
    (d : D) (w : V) (h1 : T.Adj (T.tail d) w) (h2 : T.Adj (T.head d) w) :
    w = T.head (T.vrot d) ∨ w = T.head (T.vrot.symm d) := by
  have hv : ∀ x : D, T.head (T.vrot x) = T.tail (T.fnext (T.fnext x)) := fun x => by
    rw [T.vrot_apply, T.fnext_symm_eq]; change T.tail (T.rev (T.rev _)) = _; rw [T.rev_rev]
  have hf : ∀ x : D, T.head x = T.tail (T.fnext x) := fun x => (T.tail_fnext x).symm
  rcases h3 (T.tail d) (T.head d) w ⟨d, rfl, rfl⟩ h2 (T.adj_symm h1) with ⟨e, e1, ⟨e2, e3⟩ | ⟨e2, e3⟩⟩
  · obtain rfl := par e1 ((hf e).trans e2)
    exact Or.inl (e3.symm.trans (hv e).symm)
  · right
    have h := par ((T.tail_vrot e).trans e1) ((hv e).trans e3)
    rw [← h, Equiv.symm_apply_apply, hf]; exact e2.symm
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
theorem search : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  classical
  intro V D t r f C x y u g A m z
  rintro ⟨nd, sev, big, small, pos, h1, h2, h3, h4, h5, h6, h7, h8, h10, h11⟩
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
  have closes : Closes T := by
    intro S b b1 b2 b3 b4
    obtain ⟨k, k1, k2⟩ := h8 S b b1 b2 b3 fun v => by rw [hs, ← hg]; exact b4 v
    refine ⟨k, ⟨fun d => (k1 d).1, fun d => (k1 d).2⟩, pairHom_inj ?_⟩
    rw [map_sum, map_zero, ← k2]
    refine Finset.sum_congr rfl fun d _ => ?_
    change pairHom (Eisenstein.rot _ - Eisenstein.rot _) = _
    rw [map_sub, pairHom_rot, pairHom_rot]
  have exact' : Exact T := by
    intro c c1 c2 c3
    obtain ⟨p, p1, p2⟩ := h7 c c1 c2 fun v => by rw [hs]; exact c3 v
    exact ⟨p, p1, fun d => (p2 d).1, fun d => (p2 d).2⟩
  have counts : Counts T := by
    intro S φ hφ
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
  have bud : TBud T := by
    intro a F U hF hU q1 q2 q3 q4
    have hc : ∑ v ∈ U, a v * ((T.deg v : ℝ) - 6) = ∑ v ∈ C, a v * ((g v : ℝ) - 6) := by
      have e : ∀ W : Finset V, (∀ v, v ∉ W → T.deg v = 6) → ∑ v ∈ W, a v * ((T.deg v : ℝ) - 6) =
          ∑ v ∈ U ∪ C, if v ∈ W then a v * ((T.deg v : ℝ) - 6) else a v * ((T.deg v : ℝ) - 6) := fun W hW => by
        simp only [ite_self]
        have e1 : ∑ v ∈ W, a v * ((T.deg v : ℝ) - 6) = ∑ v ∈ W ∪ (U ∪ C), a v * ((T.deg v : ℝ) - 6) :=
          sum_subset subset_union_left fun v _ hv => by rw [hW v hv]; norm_num
        have e2 : ∑ v ∈ U ∪ C, a v * ((T.deg v : ℝ) - 6) = ∑ v ∈ W ∪ (U ∪ C), a v * ((T.deg v : ℝ) - 6) :=
          sum_subset subset_union_right fun v _ hv => by
            rw [hU v fun h => hv (mem_union_left _ h)]; norm_num
        rw [e1, e2]
      have e3 : ∑ v ∈ C, a v * ((g v : ℝ) - 6) = ∑ v ∈ C, a v * ((T.deg v : ℝ) - 6) :=
        sum_congr rfl fun v _ => by rw [hg]
      rw [e3, e U hU, e C fun v hv => (hg v).trans ((h2 v).2.2 hv)]
      simp only [ite_self]
    rw [hc]
    exact h11 a F hF q1 q2 fun d => ⟨q3 d, q4 d⟩
  have par : ∀ {d e : D}, T.tail d = T.tail e → T.head d = T.head e → d = e := fun {d e} a b => (h4 d e a).1 b
  have three : ∀ x y w : V, T.Adj x y → T.Adj y w → T.Adj w x → ∃ d : D, T.tail d = x ∧ (T.tail (T.fnext d) = y ∧ T.tail (T.fnext (T.fnext d)) = w ∨ T.tail (T.fnext d) = w ∧ T.tail (T.fnext (T.fnext d)) = y) := h5
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true] at nd
  have low : ∀ v, 4 ≤ T.deg v := fun v => by rw [hg]; exact (h2 v).2.1
  have x7 : T.deg x = 7 := (hg x).trans (sev x (by simp))
  have y7 : T.deg y = 7 := (hg y).trans (sev y (by simp))
  have u7 : T.deg u = 7 := (hg u).trans (sev u (by simp))
  have top : ∀ v, 6 < T.deg v → v = x ∨ v = y ∨ v = u := fun v hv => by
    simpa using big v (by rw [← hg]; exact hv)
  have hi : ∀ v, T.deg v ≤ 7 := fun v => by
    by_contra h
    rcases top v (by omega) with rfl | rfl | rfl <;> omega
  have inC : ∀ v, T.deg v ≠ 6 → v ∈ C := fun v hv => by
    by_contra h
    exact hv ((hg v).trans ((h2 v).2.2 h))
  let S : Finset V := C.filter fun v => T.deg v < 6
  have fs : ∀ j < 6, S.filter (fun v => T.deg v = j) = C.filter fun v => T.deg v = j := fun j hj => by
    ext v
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, b⟩
  have cnt : 2 * (S.filter fun v => T.deg v = 4).card + (S.filter fun v => T.deg v = 5).card = 3 := by
    rw [fs 4 (by norm_num), fs 5 (by norm_num)]
    have e7 : (C.filter fun v => T.deg v = 7) = {x, y, u} := by
      ext v
      simp only [mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩; exact top v (by omega)
      · rintro (rfl | rfl | rfl)
        exacts [⟨inC _ (by omega), x7⟩, ⟨inC _ (by omega), y7⟩, ⟨inC _ (by omega), u7⟩]
    have c7 : (C.filter fun v => T.deg v = 7).card = 3 := by
      rw [e7, card_eq_three]; exact ⟨x, y, u, nd.1.1, nd.1.2, nd.2, rfl⟩
    have h : ∑ v ∈ C, ((T.deg v : ℤ) - 6) = ((C.filter fun v => T.deg v = 7).card : ℤ) -
        (2 * ((C.filter fun v => T.deg v = 4).card : ℤ) + ((C.filter fun v => T.deg v = 5).card : ℤ)) := by
      simp_rw [card_eq_sum_ones, sum_filter]
      push_cast
      rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun v _ => ?_
      have := low v
      have := hi v
      split_ifs <;> omega
    have h0 : ∑ v ∈ C, ((T.deg v : ℤ) - 6) = 0 := by
      rw [← h3]; exact sum_congr rfl fun v _ => by rw [hg]
    rw [h0, c7] at h
    omega
  have cfg : Cfg T x y u S (S.filter fun v => T.deg v = 4).card (S.filter fun v => T.deg v = 5).card :=
    { nl := by rintro v _ ⟨d, rfl, rfl⟩; exact (h1 d).2.2.2.2.2
      par := par
      tri := tri_of par three
      xy := nd.1.1, xz := nd.1.2, yz := nd.2
      x7 := x7, y7 := y7, z7 := u7
      reg := fun v a1 a2 a3 a4 => by
        by_contra h
        have a5 : ¬ T.deg v < 6 := fun h' => a4 (mem_filter.mpr ⟨inC v h, h'⟩)
        rcases top v (by omega) with rfl | rfl | rfl
        exacts [a1 rfl, a2 rfl, a3 rfl]
      pr := ⟨fun v hv => by
          have a1 := (mem_filter.mp hv).2
          have := low v; omega, rfl, rfl⟩
      ok := by unfold Ok1; omega }
  obtain ⟨d, d1, d2, d3, d4, d5, d6, n1, n2, n3⟩ := c_all (T := T) closes exact' h6 counts bud checks lchecks cfg
    (fun v hv => by
      have a1 := (mem_filter.mp hv).2
      rcases small v (by rw [← hg]; exact a1) with h | h | h | ⟨a1, a2, a3, a4⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr ⟨a1, a2, (hg v).trans a3, a4⟩)
    (pos.imp id fun ⟨a, m, o, b, c⟩ => ⟨a, m, o, (hg o).trans b, c⟩)
  have hv : ∀ x : D, T.head (T.vrot x) = m x := fun x => by
    rw [T.vrot_apply, T.fnext_symm_eq]; change T.tail (T.rev (T.rev _)) = _; rw [T.rev_rev]
  have e1 : T.vrot (T.rev (T.vrot d)) = r (f d) := by
    rw [T.vrot_apply d, T.rev_rev, T.vrot_apply, T.fnext_symm_eq, T.fnext_symm_eq, T.fnext_cube (T.fnext d)]
  have e2 : T.vrot d = r (f (f d)) := by rw [T.vrot_apply, T.fnext_symm_eq]
  have w1 : T.head (T.vrot (T.rev d)) = m (r d) := hv _
  have w2 : T.head ((T.vrot ^[2]) (T.rev (T.vrot d))) = m (r (f d)) := by
    change T.head (T.vrot (T.vrot _)) = _; rw [e1]; exact hv _
  have w3 : T.head ((T.vrot ^[2]) d) = m (r (f (f d))) := by
    change T.head (T.vrot (T.vrot _)) = _; rw [e2]; exact hv _
  rw [w1, hg] at d4
  rw [w2, hg] at d5
  rw [w3, hg] at d6
  rw [w1, w2] at n1
  rw [w2, w3] at n2
  rw [w3, w1] at n3
  rw [hv, hg] at d3
  have d2 : g (t (f d)) = 7 := by rw [(h1 d).2.2.2.2.1, ← hg]; exact d2
  refine ⟨d, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    exacts [⟨(hg _).symm.trans d1, d4⟩, ⟨d2, d5⟩, ⟨d3, d6⟩]
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨n1, n3.symm⟩, n2⟩
end ErdosOler.Structure
end
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := ErdosOler.Structure.search
