import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib
/-!
# Excess five with an isolated vertex of degree above 6: one of two patterns occurs

Source of the mathematics: G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1
(14 December 2026). Version 2 withdraws it; its authors write that they found a Japanese computer-assisted
proof posted on GitHub on December 1, 2026, and are therefore withdrawing that version. No new result is claimed here;
this is a formalization, prepared with AI assistance.
-/
namespace ErdosOler.Close1
end ErdosOler.Close1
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
namespace ErdosOler.Structure.Star
end ErdosOler.Structure.Star
/-!
# Erdős–Oler, one circle fewer: no configuration has excess 5 and a point of degree above 6
that has no neighbour of degree above 6
This corresponds to Sections 2.3, 3 to 5, 7.1 and 7.2 of
G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1 (14 December 2026);
the argument here differs substantially: the case analysis
of Section 7 is replaced by a different one.
Version 2 withdraws the paper; its authors write that they found a Japanese computer-assisted proof posted on GitHub on
December 1, 2026, and are therefore withdrawing that version. No new result is claimed; this is a formalization,
prepared with AI assistance.
The cases are reduced by proof to finitely many families of small patterns in the triangulation, most of them
trees. For each closed contour word of these families the kernel checks a certificate (decide +kernel, no native code).
The basic plane geometry and the definition of a triangulation of a finite point set, with its shoelace formula, are
adapted from the merged proof of wp-erdos-oler-conjecture.R1.H1 in this repository:
-/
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
lemma rot_add_three (k : ZMod 6) : rot (k + 3) = -rot k := by
  fin_cases k <;> decide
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
structure LatticeExterior {V D : Type*} [DecidableEq V] [DecidableEq D]
    (T : DartTriangulation V D) where
  coreV : Finset V
  regular_outside_core : ∀ v, v ∉ coreV → T.defect v = 0
  sum_defect_zero : ∑ v ∈ coreV, T.defect v = 0
namespace LatticeExterior
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {T : DartTriangulation V D}
noncomputable def posExcess (E : LatticeExterior T) : ℤ :=
  T.posExcessOn E.coreV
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
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
def vec6 (a₀ a₁ a₂ a₃ a₄ a₅ : ℤ) (k : ZMod 6) : ℤ := (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → ℤ) k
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
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
section Forms
variable {V D : Type*} {T : DartTriangulation V D}
def stepH (j : ZMod 6) : ℤ := vec6 0 1 1 0 (-1) (-1) j
end Forms
end ErdosOler.Structure
end
section
namespace ErdosOler.M3
open scoped BigOperators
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
theorem defect_le_three (B : WeightBudget M) (v : V) : M.defect v ≤ 3 := by
  by_cases hv : v ∈ M.coreV
  · have hbin := M.lemma_binary B (fun x => x = v) ∅ (by simp) (by
      intro d ⟨h1, h2, _, _⟩
      exact absurd (h1.trans h2.symm) (M.noLoops d))
    have hfilt : M.coreV.filter (fun x => x = v) = {v} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩
    rw [hfilt, Finset.sum_singleton] at hbin
    simp only [Finset.card_empty, Nat.cast_zero] at hbin
    omega
  · have h0 : M.defect v = 0 := M.regular_outside_core v hv
    omega
theorem two_vertex_defect_le_three (B : WeightBudget M) {u v : V} (huv : u ≠ v) :
    M.defect u + M.defect v ≤ 3 := by
  by_cases hu : u ∈ M.coreV <;> by_cases hv : v ∈ M.coreV
  · classical
    let X : V → Prop := fun x => x = u ∨ x = v
    have hfilt : M.coreV.filter X = {u, v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, X]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hu, Or.inl rfl⟩
        · exact ⟨hv, Or.inr rfl⟩
    by_cases hadj : M.Adj u v
    · rcases hadj with ⟨e, he1, he2⟩
      let U : Finset D := {e, M.rev e}
      have hU_rev : ∀ d ∈ U, M.rev d ∈ U := by
        intro d hd
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
        rcases hd with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (M.rev_rev e)
      have hU_cover : ∀ d, M.IsUnsupportedDart X d → d ∈ U := by
        intro d ⟨h1, h2, _, _⟩
        simp only [U, Finset.mem_insert, Finset.mem_singleton]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (M.noLoops d)
        · exact Or.inl (M.noParallel_head (h1.trans he1.symm) (h2.trans he2.symm))
        · exact Or.inr (M.noParallel_head (h1.trans he2.symm) (by rw [M.head_rev]; exact h2.trans he1.symm))
        · exact absurd (h1.trans h2.symm) (M.noLoops d)
      have hbin := M.lemma_binary B X U hU_rev hU_cover
      have hUcard : U.card = 2 := Finset.card_pair (M.rev_ne e).symm
      rw [hfilt, Finset.sum_pair huv, hUcard] at hbin
      omega
    · have hbin := M.lemma_binary B X ∅ (by simp) (by
        intro d ⟨h1, h2, _, _⟩
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) (M.noLoops d)
        · exact False.elim (hadj ⟨d, h1, h2⟩)
        · exact False.elim (hadj (M.adj_symm ⟨d, h1, h2⟩))
        · exact absurd (h1.trans h2.symm) (M.noLoops d))
      rw [hfilt, Finset.sum_pair huv] at hbin
      simp only [Finset.card_empty, Nat.cast_zero] at hbin
      omega
  · have h0 : M.defect v = 0 := M.regular_outside_core v hv
    have := M.defect_le_three B u
    omega
  · have h0 : M.defect u = 0 := M.regular_outside_core u hu
    have := M.defect_le_three B v
    omega
  · have h1 : M.defect u = 0 := M.regular_outside_core u hu
    have h2 : M.defect v = 0 := M.regular_outside_core v hv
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
theorem no_triple_positive_of_P_ge_four (B : WeightBudget M) (hP : 4 ≤ M.posExcess) (v : V) :
    M.defect v ≤ 2 := by
  have hle3 := M.defect_le_three B v
  by_contra hgt
  have hv3 : M.defect v = 3 := by omega
  have hS : ∑ x ∈ ({v} : Finset V), max (M.defect x) 0 < 4 := by
    rw [Finset.sum_singleton]; omega
  obtain ⟨w, _, hw_ne, hw_pos⟩ := M.exists_pos_outside {v} hP hS
  have hne : v ≠ w := fun h => hw_ne (Finset.mem_singleton.mpr h.symm)
  have htwo := M.two_vertex_defect_le_three B hne
  omega
theorem at_most_one_double_positive (B : WeightBudget M) {u v : V} (huv : u ≠ v)
    (hu : M.defect u = 2) : M.defect v ≠ 2 := by
  have htwo := M.two_vertex_defect_le_three B huv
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
theorem lemma_signed (B : WeightBudget M) (I D_neg : Finset V)
    (hI_pos : ∀ v ∈ I, 0 < M.defect v)
    (hD_neg : ∀ v ∈ D_neg, M.defect v < 0)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ M.Adj u v)
    (hID_noedge : ∀ u ∈ I, ∀ v ∈ D_neg, ¬ M.Adj u v)
    (hD_noopp : ∀ d : D, M.opp d ∈ D_neg → M.opp (M.rev d) ∉ D_neg) :
    ∑ v ∈ I, M.defect v - ∑ v ∈ D_neg, M.defect v ≤ 3 := by
  have hI_sub : I ⊆ M.coreV := by
    intro v hv; by_contra hc
    have h0 : M.defect v = 0 := M.regular_outside_core v hc
    have := hI_pos v hv; omega
  have hD_sub : D_neg ⊆ M.coreV := by
    intro v hv; by_contra hc
    have h0 : M.defect v = 0 := M.regular_outside_core v hc
    have := hD_neg v hv; omega
  have hdisj : Disjoint I D_neg := by
    rw [Finset.disjoint_left]
    intro v hvI hvD
    have := hI_pos v hvI; have := hD_neg v hvD; omega
  let a : V → ℝ := fun v => if v ∈ I then 1 else if v ∈ D_neg then -1 else 0
  have hwall : ∀ d, a (M.tail d) - a (M.head d) ≤ 6 / 5 := by
    intro d
    unfold a
    by_cases h1 : M.tail d ∈ I <;> by_cases h2 : M.head d ∈ I <;>
    by_cases h3 : M.tail d ∈ D_neg <;> by_cases h4 : M.head d ∈ D_neg
    all_goals try (simp only [h1, h2, h3, h4, ↓reduceIte]; norm_num)
    · exact absurd ⟨d, rfl, rfl⟩ (hID_noedge _ h1 _ h4)
    · exact absurd ⟨d, rfl, rfl⟩ (hID_noedge _ h1 _ h4)
  have hq : ∀ d, M.qDart a d ≤ 2 := by
    intro d
    unfold qDart a
    by_cases htI : M.tail d ∈ I <;> by_cases hhI : M.head d ∈ I <;>
    by_cases hoI : M.opp d ∈ I <;> by_cases hoD : M.opp d ∈ D_neg
    all_goals try (
      by_cases htD : M.tail d ∈ D_neg <;> by_cases hhD : M.head d ∈ D_neg <;>
      simp only [htI, hhI, hoI, hoD, htD, hhD, ↓reduceIte] <;> norm_num)
    all_goals first
      | exact absurd ⟨d, rfl, rfl⟩ (hI_indep _ htI _ hhI)
      | exact absurd (M.adj_tail_opp d) (hID_noedge _ htI _ hoD)
      | exact absurd (M.adj_head_opp d) (hID_noedge _ hhI _ hoD)
  have hedge : ∀ d, d ∉ (∅ : Finset D) → M.edgeTest a d ≤ 1 := by
    intro d _
    unfold edgeTest a
    by_cases htI : M.tail d ∈ I
    · have hhI : M.head d ∉ I := fun h => hI_indep _ htI _ h ⟨d, rfl, rfl⟩
      have ho1D : M.opp d ∉ D_neg := fun h => hID_noedge _ htI _ h (M.adj_tail_opp d)
      have ho2D : M.opp (M.rev d) ∉ D_neg := fun h =>
        hID_noedge _ htI _ h (by simpa [head_rev] using M.adj_head_opp (M.rev d))
      simp only [htI, hhI, ho1D, ho2D, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases hhI : M.head d ∈ I
      · have ho1D : M.opp d ∉ D_neg := fun h => hID_noedge _ hhI _ h (M.adj_head_opp d)
        have ho2D : M.opp (M.rev d) ∉ D_neg := fun h =>
          hID_noedge _ hhI _ h (by simpa [head] using M.adj_tail_opp (M.rev d))
        simp only [htI, hhI, ho1D, ho2D, ↓reduceIte]
        split_ifs <;> norm_num
      · simp only [htI, hhI, ↓reduceIte]
        by_cases ho1D : M.opp d ∈ D_neg
        · have ho2D : M.opp (M.rev d) ∉ D_neg := hD_noopp d ho1D
          simp only [ho1D, ho2D, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [ho1D, ↓reduceIte]
          split_ifs <;> norm_num
  have hsig := B.sigma_lt_with_failures a ∅ (by simp) hq hedge hwall
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hsig
  have hsum : ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) =
      ((∑ v ∈ I, M.defect v - ∑ v ∈ D_neg, M.defect v : ℤ) : ℝ) := by
    have hsplit : M.coreV = (I ∪ D_neg) ∪ (M.coreV \ (I ∪ D_neg)) :=
      (Finset.union_sdiff_of_subset (Finset.union_subset hI_sub hD_sub)).symm
    have h1 : ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) =
        ∑ v ∈ I ∪ D_neg, a v * (M.defect v : ℝ) +
        ∑ v ∈ M.coreV \ (I ∪ D_neg), a v * (M.defect v : ℝ) := by
      conv_lhs => rw [hsplit]
      exact Finset.sum_union Finset.disjoint_sdiff
    have hzero : ∑ v ∈ M.coreV \ (I ∪ D_neg), a v * (M.defect v : ℝ) = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hv
      simp [a, hv.2.1, hv.2.2]
    rw [h1, hzero, add_zero, Finset.sum_union hdisj]
    have hI_eq : ∑ v ∈ I, a v * (M.defect v : ℝ) = ∑ v ∈ I, (M.defect v : ℝ) :=
      Finset.sum_congr rfl fun v hv => by simp [a, hv]
    have hD_eq : ∑ v ∈ D_neg, a v * (M.defect v : ℝ) = -∑ v ∈ D_neg, (M.defect v : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      have hvI : v ∉ I := Finset.disjoint_right.mp hdisj hv
      simp [a, hvI, hv]
    rw [hI_eq, hD_eq]
    push_cast
    ring
  rw [hsum] at hsig
  set S : ℤ := ∑ v ∈ I, M.defect v - ∑ v ∈ D_neg, M.defect v
  have hint : 60 * S < 200 := by
    have hcast : ((60 * S : ℤ) : ℝ) < (200 : ℝ) := by push_cast; linarith
    exact_mod_cast hcast
  omega
theorem neg_has_neighbor_in_indep_of_sum_three (B : WeightBudget M) (I : Finset V)
    (hI_pos : ∀ v ∈ I, 0 < M.defect v)
    (hI_indep : ∀ u ∈ I, ∀ v ∈ I, ¬ M.Adj u v)
    (hsum3 : ∑ v ∈ I, M.defect v = 3)
    {w : V} (hw : M.defect w < 0) :
    ∃ u ∈ I, M.Adj u w := by
  by_contra hno
  push Not at hno
  have hle := M.lemma_signed B I {w} hI_pos (by simpa using hw) hI_indep
    (by intro u hu v hv; rw [Finset.mem_singleton.mp hv]; exact hno u hu)
    (by
      intro d h1 h2
      rw [Finset.mem_singleton] at h1 h2
      exact M.opp_ne_opp_rev d (h1.trans h2.symm))
  rw [hsum3, Finset.sum_singleton] at hle
  omega
end PlaneMap
end ErdosOler.M3
end
section
namespace ErdosOler.M6Struct
open scoped BigOperators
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
lemma toPlaneMap_posExcess {V D : Type*} [DecidableEq V] [DecidableEq D]
    (P : PlaneTriangulation V D) :
    (toPlaneMap P).posExcess = P.ext.posExcess := rfl
end ErdosOler.M6Struct
end
section
namespace ErdosOler.Structure
open scoped BigOperators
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
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
variable {V D : Type*} [DecidableEq V] [DecidableEq D]
structure Surf (P : PlaneTriangulation V D) : Prop where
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
variable {V D : Type*} (T : DartTriangulation V D)
def crn (d : D) (k : ℕ) : D := (T.vrot.symm ^[k]) (T.rev d)
variable {T}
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
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
variable {V D : Type*} {T : DartTriangulation V D}
instance : Infinite LDart := Infinite.of_injective (fun n : ℕ => ((⟨n, 0⟩, 0) : LDart)) fun a b h => by
  have := congrArg (fun p : LDart => p.1.re) h
  exact Int.ofNat.inj this
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
def Turns {V D : Type*} (T : DartTriangulation V D) (a b c : V) : Prop :=
  ∃ e : D, T.tail e = a ∧ T.head e = b ∧ ∃ t ≤ 3, T.head ((T.vrot.symm ^[t]) (T.rev e)) = c
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M4 ErdosOler.M6Struct
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
omit [DecidableEq V] [DecidableEq D] in
lemma turns_or {T : DartTriangulation V D} {a b c : V} (hab : T.Adj b a) (hcb : T.Adj b c)
    (ne : a ≠ c) (h7 : T.deg b ≤ 7) : Turns T a b c ∨ Turns T c b a := by
  obtain ⟨e, e1, e2⟩ := T.adj_symm hab
  obtain ⟨g, g1, g2⟩ := hcb
  obtain ⟨k, hk, hg⟩ := crn_surj e (c := g) (g1.trans e2.symm)
  rw [e2] at hk
  have full : crn T e (T.deg b) = T.rev e := by rw [← e2]; exact crn_full e
  have last : k + 1 ≠ T.deg b := fun h => by
    refine ne ?_
    have : g = T.rev e := by rw [← hg, h, full]
    rw [this] at g2
    change T.tail (T.rev (T.rev e)) = c at g2
    rw [T.rev_rev, e1] at g2
    exact g2
  by_cases h3 : k + 1 ≤ 3
  · exact Or.inl ⟨e, e1, e2, k + 1, h3, by change T.head (crn T e (k + 1)) = c; rw [hg]; exact g2⟩
  refine Or.inr ⟨T.rev g, g2, ?_, T.deg b - (k + 1), by omega, ?_⟩
  · change T.tail (T.rev (T.rev g)) = b
    rw [T.rev_rev, g1]
  have back : crn T (T.rev g) (T.deg b - (k + 1)) = T.rev e := by
    rw [← full, ← hg]
    unfold crn
    rw [T.rev_rev, ← Function.iterate_add_apply,
      show T.deg b - (k + 1) + (k + 1) = T.deg b by omega]
  change T.head (crn T (T.rev g) (T.deg b - (k + 1))) = a
  rw [back]
  change T.tail (T.rev (T.rev e)) = a
  rw [T.rev_rev, e1]
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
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
lemma opp_of_triangle {d : D} {w : V} (h1 : P.tri.Adj (P.tri.head d) w)
    (h2 : P.tri.Adj w (P.tri.tail d)) :
    w = (toPlaneMap P).opp d ∨ w = (toPlaneMap P).opp ((toPlaneMap P).rev d) :=
  let M := toPlaneMap P
  M.third_vertex_of_facial_triple
    (M.all_three_cycles_facial (M.tail d) (M.head d) w ⟨d, rfl, rfl⟩ h1 h2)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
namespace Star
def wt : Fin 10 → ℤ := ![-2, -1, 1, 2, 2, 1, -1, 3, 3, 0]
def R (p q : Fin 10) : Bool :=
  if p.val < 7 then
    if q.val < 7 then decide (q.val = (p.val + 1) % 7 ∨ p.val = (q.val + 1) % 7)
    else decide (q = 7 ∨ q = 9)
  else if q.val < 7 then decide (p = 7 ∨ p = 9)
  else decide (p ≠ 7 ∧ q ≠ 7)
lemma q_check : ∀ p q r : Fin 10, R p q → R p r → R q r → wt p + wt q - 2 * wt r ≤ 6 := by
  decide +kernel
set_option synthInstance.maxSize 1000 in
lemma edge_check : ∀ p q r s : Fin 10, R p q → R p r → R q r → R p s → R q s →
    (r.val < 8 → r ≠ s) → (p.val < 7 → q.val < 7 → r = 7 ∨ s = 7) →
    (p = 8 → q = 8 → r = 8 ∨ s = 8) →
    wt p + wt q - wt r - wt s ≤ 3 := by
  decide +kernel
lemma drop_check : ∀ p q : Fin 10, wt p - wt q ≤ 7 := by decide +kernel
lemma wall_check : ∀ p q t : Fin 10, p ≠ 7 → R p q → R p t → 2 * wt p - wt q - wt t ≤ 7 := by
  decide +kernel
lemma wall_center : ∀ q t : Fin 10, q.val < 7 → t.val = (q.val + 3) % 7 →
    2 * wt 7 - wt q - wt t ≤ 7 := by
  decide +kernel
section
variable {V D : Type*} [DecidableEq V] [DecidableEq D] (M : PlaneMap V D) (x : D)
def u (n : ℕ) : V := M.head ((M.vrot ^[n]) x)
variable (I : Finset V)
open Classical in
noncomputable def cls (v : V) : Fin 10 :=
  if v = M.tail x then 7
  else if h : ∃ i : Fin 7, u M x i = v then ⟨h.choose.val, by omega⟩
  else if v ∈ I then 8 else 9
variable {M x I}
lemma tail_iter (n : ℕ) : M.tail ((M.vrot ^[n]) x) = M.tail x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', M.tail_vrot, ih]
lemma adj_u (n : ℕ) : M.Adj (M.tail x) (u M x n) := ⟨_, tail_iter n, rfl⟩
lemma u_ne (n : ℕ) : u M x n ≠ M.tail x := (M.adj_ne (adj_u n)).symm
variable (per : (M.vrot ^[7]) x = x)
include per
lemma iter_mod (n : ℕ) : (M.vrot ^[n % 7]) x = (M.vrot ^[n]) x :=
  (M.vrot_iterate_mod per n).symm
lemma u_mod (n : ℕ) : u M x (n % 7) = u M x n := by unfold u; rw [iter_mod per]
lemma exists_dart {d : D} (h : M.tail d = M.tail x) : ∃ n < 7, (M.vrot ^[n]) x = d := by
  obtain ⟨n, hn⟩ := M.vrot_transitive x d h.symm
  exact ⟨n % 7, Nat.mod_lt _ (by norm_num), (iter_mod per n).trans hn⟩
lemma exists_u {v : V} (h : M.Adj (M.tail x) v) : ∃ i : Fin 7, u M x i = v := by
  obtain ⟨d, h1, h2⟩ := h
  obtain ⟨n, hn, e⟩ := exists_dart per h1
  exact ⟨⟨n, hn⟩, by rw [u, e, h2]⟩
lemma ring_adj (inj : ∀ i j : ℕ, i < 7 → j < 7 → u M x i = u M x j → i = j)
    {i j : ℕ} (hi : i < 7) (hj : j < 7) (h : M.Adj (u M x i) (u M x j)) :
    j = (i + 1) % 7 ∨ i = (j + 1) % 7 := by
  set e := (M.vrot ^[i]) x with he
  have hfac : M.IsFacialTriple (M.tail e) (M.head e) (u M x j) ∨
      M.IsFacialTriple (M.tail e) (u M x j) (M.head e) := by
    rw [show M.tail e = M.tail x from tail_iter i]
    exact M.all_three_cycles_facial _ _ _ (adj_u i) h (M.adj_symm (adj_u j))
  have h7 : (i + 6) % 7 < 7 := Nat.mod_lt _ (by norm_num)
  have h1 : (i + 1) % 7 < 7 := Nat.mod_lt _ (by norm_num)
  rcases M.third_vertex_of_facial_triple hfac with h' | h'
  · have : M.opp e = u M x ((i + 1) % 7) := by
      rw [u_mod per, u, Function.iterate_succ_apply', M.head_vrot]
    exact Or.inl (inj _ _ hj h1 (h'.trans this))
  · have hv : M.vrot ((M.vrot ^[(i + 6) % 7]) x) = e := by
      rw [iter_mod per, ← Function.iterate_succ_apply' M.vrot,
        show (i + 6).succ = i + 7 by omega, Function.iterate_add_apply, per]
    have : M.opp (M.rev e) = u M x ((i + 6) % 7) := by
      rw [← hv, u]
      generalize (M.vrot ^[(i + 6) % 7]) x = f
      simp only [PlaneMap.vrot, Equiv.trans_apply, PlaneMap.opp, M.rev_rev, M.fnext_symm_eq]
      rw [M.fnext_cube, M.tail_fnext_eq_head]
    have := inj _ _ hj h7 (h'.trans this)
    exact Or.inr (by omega)
variable (M x I)
def Kind (v : V) : Prop :=
  (v = M.tail x ∧ cls M x I v = 7) ∨
  (∃ i, i < 7 ∧ v = u M x i ∧ (cls M x I v).val = i) ∨
  (v ∈ I ∧ cls M x I v = 8) ∨
  (v ≠ M.tail x ∧ ¬ M.Adj (M.tail x) v ∧ v ∉ I ∧ cls M x I v = 9)
variable {M x I}
variable (inj : ∀ i j : ℕ, i < 7 → j < 7 → u M x i = u M x j → i = j)
  (far : ∀ v ∈ I, v ≠ M.tail x ∧ ¬ M.Adj (M.tail x) v ∧
    ∀ w, M.Adj (M.tail x) w → ¬ M.Adj w v)
omit per in
lemma cls_X : cls M x I (M.tail x) = 7 := if_pos rfl
include inj in
omit per in
lemma cls_u {i : ℕ} (hi : i < 7) : (cls M x I (u M x i)).val = i := by
  have h : ∃ j : Fin 7, u M x j = u M x i := ⟨⟨i, hi⟩, rfl⟩
  rw [cls, if_neg (u_ne i), dif_pos h]
  exact inj _ _ h.choose.isLt hi h.choose_spec
include inj in
lemma kind (v : V) : Kind M x I v := by
  by_cases h1 : v = M.tail x
  · exact Or.inl ⟨h1, h1 ▸ cls_X⟩
  by_cases h2 : M.Adj (M.tail x) v
  · obtain ⟨i, rfl⟩ := exists_u per h2
    exact Or.inr (Or.inl ⟨i, i.isLt, rfl, cls_u inj i.isLt⟩)
  have h3 : ¬ ∃ i : Fin 7, u M x i = v := fun ⟨i, hi⟩ => h2 (hi ▸ adj_u (i : ℕ))
  by_cases h4 : v ∈ I
  · refine Or.inr (Or.inr (Or.inl ⟨h4, ?_⟩))
    rw [cls, if_neg h1, dif_neg h3, if_pos h4]
  · refine Or.inr (Or.inr (Or.inr ⟨h1, h2, h4, ?_⟩))
    rw [cls, if_neg h1, dif_neg h3, if_neg h4]
include inj far in
lemma rel {v w : V} (h : M.Adj v w) : R (cls M x I v) (cls M x I w) := by
  have h' := M.adj_symm h
  rcases kind (I := I) per inj v with ⟨e, c⟩ | ⟨i, hi, e, c⟩ | ⟨m, c⟩ | ⟨n1, n2, _, c⟩ <;>
  rcases kind (I := I) per inj w with ⟨f, k⟩ | ⟨j, hj, f, k⟩ | ⟨m', k⟩ | ⟨n1', n2', _, k⟩
  · exact (M.adj_ne h (e.trans f.symm)).elim
  · rw [c]; simp [R, k, hj]
  · exact ((far w m').2.1 (e ▸ h)).elim
  · exact (n2' (e ▸ h)).elim
  · rw [k]; simp [R, c, hi]
  · have := ring_adj per inj hi hj (e ▸ f ▸ h)
    simp [R, c, k, hi, hj, this]
  · exact ((far w m').2.2 v (e ▸ adj_u i) h).elim
  · rw [k]; simp [R, c, hi]
  · exact ((far v m).2.1 (f ▸ h')).elim
  · exact ((far v m).2.2 w (f ▸ adj_u j) h').elim
  · rw [c, k]; decide
  · rw [c, k]; decide
  · exact (n2 (f ▸ h')).elim
  · rw [c]; simp [R, k, hj]
  · rw [c, k]; decide
  · rw [c, k]; decide
include inj in
lemma cls_inj {v w : V} (h : (cls M x I v).val < 8) (e : cls M x I v = cls M x I w) : v = w := by
  have e' := congrArg Fin.val e
  rcases kind (I := I) per inj v with ⟨a, c⟩ | ⟨i, hi, a, c⟩ | ⟨_, c⟩ | ⟨_, _, _, c⟩ <;>
  rcases kind (I := I) per inj w with ⟨b, k⟩ | ⟨j, hj, b, k⟩ | ⟨_, k⟩ | ⟨_, _, _, k⟩ <;>
  (try rw [c] at h e') <;> (try rw [k] at e') <;> (try simp at h e') <;> (try omega)
  · rw [a, b]
  · rw [a, b, e']
include inj in
lemma ring_opp (d : D) (ht : (cls M x I (M.tail d)).val < 7)
    (hh : (cls M x I (M.head d)).val < 7) :
    cls M x I (M.opp d) = 7 ∨ cls M x I (M.opp (M.rev d)) = 7 := by
  have key : ∀ v, (cls M x I v).val < 7 → M.Adj (M.tail x) v := by
    intro v hv
    rcases kind (I := I) per inj v with ⟨_, c⟩ | ⟨i, _, a, _⟩ | ⟨_, c⟩ | ⟨_, _, _, c⟩
    · rw [c] at hv; exact absurd hv (by decide)
    · exact a ▸ adj_u i
    · rw [c] at hv; exact absurd hv (by decide)
    · rw [c] at hv; exact absurd hv (by decide)
  have hfac := M.all_three_cycles_facial _ _ _ ⟨d, rfl, rfl⟩
    (M.adj_symm (key _ hh)) (key _ ht)
  rcases M.third_vertex_of_facial_triple (e := d) (w := M.tail x) hfac with h | h
  · exact Or.inl (h ▸ cls_X)
  · exact Or.inr (h ▸ cls_X)
end
end Star
open ErdosOler.Structure.Star in
theorem star_far {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
    (W : WallBudget (toPlaneMap P)) {x : D}
    (h7 : P.tri.deg (P.tri.tail x) = 7) (hA : P.tri.deg (P.tri.head x) = 5)
    (hring : ∀ i, 1 ≤ i → i ≤ 6 → P.tri.deg (P.tri.head (P.tri.vrot^[i] x)) = 6)
    (I : Finset V)
    (hfar : ∀ v ∈ I, v ≠ P.tri.tail x ∧ ¬ P.tri.Adj (P.tri.tail x) v ∧
      ∀ w, P.tri.Adj (P.tri.tail x) w → ¬ P.tri.Adj w v)
    (hsup : ∀ d, P.tri.tail d ∈ I → P.tri.head d ∈ I →
      (toPlaneMap P).opp d ∈ I ∨ (toPlaneMap P).opp ((toPlaneMap P).rev d) ∈ I) :
    ∑ v ∈ I, P.tri.defect v ≤ 1 := by
  let M := toPlaneMap P
  have per : (M.vrot ^[7]) x = x := by
    have := iter_deg P.tri x
    rwa [h7] at this
  have far : ∀ v ∈ I, v ≠ M.tail x ∧ ¬ M.Adj (M.tail x) v ∧
      ∀ w, M.Adj (M.tail x) w → ¬ M.Adj w v := hfar
  have inj : ∀ i j : ℕ, i < 7 → j < 7 → u M x i = u M x j → i = j := by
    intro i j hi hj h
    have e : (P.tri.vrot ^[i]) x = (P.tri.vrot ^[j]) x :=
      M.noParallel_head ((tail_iter i).trans (tail_iter j).symm) h
    exact Course.angle_inj (T := P.tri) (d := x) (by omega) (by omega) e
  let a : V → ℝ := fun v => (wt (cls M x I v) : ℝ) / 3
  have hq : ∀ d, M.qDart a d ≤ 2 := by
    intro d
    have := q_check _ _ _ (rel per inj far ⟨d, rfl, rfl⟩) (rel per inj far (M.adj_tail_opp d))
      (rel per inj far (M.adj_head_opp d))
    have := (Int.cast_le (R := ℝ)).mpr this
    push_cast at this
    simp only [PlaneMap.qDart, a]
    linarith
  have hedge : ∀ d, M.edgeTest a d ≤ 1 := by
    intro d
    have h1 := rel per inj far (M.adj_head_opp (M.rev d))
    have h2 := rel per inj far (M.adj_tail_opp (M.rev d))
    rw [M.head_rev] at h1
    have := edge_check _ _ _ _ (rel per inj far ⟨d, rfl, rfl⟩) (rel per inj far (M.adj_tail_opp d))
      (rel per inj far (M.adj_head_opp d)) h1 h2
      (fun h e => M.opp_ne_opp_rev d (cls_inj per inj h e))
      (ring_opp per inj d)
      (fun ht hh => by
        have mem : ∀ v, cls M x I v = 8 → v ∈ I := fun v hv => by
          rcases kind (I := I) per inj v with ⟨_, c⟩ | ⟨i, hi, _, c⟩ | ⟨m, _⟩ | ⟨_, _, _, c⟩
          · rw [c] at hv; exact absurd hv (by decide)
          · rw [hv] at c; exact absurd (c ▸ hi) (by decide)
          · exact m
          · rw [c] at hv; exact absurd hv (by decide)
        have cl : ∀ v ∈ I, cls M x I v = 8 := fun v hv => by
          rcases kind (I := I) per inj v with ⟨e, _⟩ | ⟨i, _, e, _⟩ | ⟨_, c⟩ | ⟨_, _, n, _⟩
          · exact ((far v hv).1 e).elim
          · exact ((far v hv).2.1 (e ▸ adj_u i)).elim
          · exact c
          · exact (n hv).elim
        exact (hsup d (mem _ ht) (mem _ hh)).imp (cl _) (cl _))
    have := (Int.cast_le (R := ℝ)).mpr this
    push_cast at this
    simp only [PlaneMap.edgeTest, a]
    change _ + (wt (cls M x I (M.head d)) : ℝ) / 3 - _ - _ ≤ 1
    linarith
  have hdrop : ∀ d, a (M.tail d) - a (M.head d) ≤ 12 / 5 := by
    intro d
    have := (Int.cast_le (R := ℝ)).mpr (drop_check (cls M x I (M.tail d)) (cls M x I (M.head d)))
    push_cast at this
    simp only [a]
    linarith
  have hwall : ∀ d, 2 * a (M.tail d) - a (M.head d) - a (M.head (M.vrot^[3] d)) ≤ 12 / 5 := by
    intro d
    have key : 2 * wt (cls M x I (M.tail d)) - wt (cls M x I (M.head d))
        - wt (cls M x I (M.head (M.vrot^[3] d))) ≤ 7 := by
      by_cases h : M.tail d = M.tail x
      · obtain ⟨n, hn, rfl⟩ := exists_dart per h
        have e : M.head (M.vrot^[3] ((M.vrot ^[n]) x)) = u M x ((n + 3) % 7) := by
          rw [u_mod per, u, ← Function.iterate_add_apply, add_comm]
        rw [e, h, cls_X]
        change 2 * wt 7 - wt (cls M x I (u M x n)) - _ ≤ 7
        have c1 := cls_u (I := I) inj hn
        have c2 := cls_u (I := I) inj (Nat.mod_lt (n + 3) (by norm_num : 0 < 7))
        exact wall_center _ _ (by omega) (by omega)
      · have h3 : M.tail (M.vrot^[3] d) = M.tail d := by
          simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, M.tail_vrot]
        refine wall_check _ _ _ (fun c => h (cls_inj per inj (by rw [c]; decide)
          (c.trans cls_X.symm))) (rel per inj far ⟨d, rfl, rfl⟩) (rel per inj far ?_)
        exact ⟨_, h3, rfl⟩
    have := (Int.cast_le (R := ℝ)).mpr key
    push_cast at this
    simp only [a]
    linarith
  have hlt := W.lt a ∅ (by simp) hq (fun d _ => hedge d) hdrop hwall
  have hXA : M.tail x ≠ M.head x := M.noLoops x
  have hAx : M.Adj (M.tail x) (M.head x) := ⟨x, rfl, rfl⟩
  have hXI : M.tail x ∉ I := fun h => (far _ h).1 rfl
  have hAI : M.head x ∉ I := fun h => (far _ h).2.1 hAx
  let s := insert (M.tail x) (insert (M.head x) I)
  have hsum : ∑ v ∈ M.coreV, a v * (M.defect v : ℝ) = ∑ v ∈ s, a v * (M.defect v : ℝ) := by
    refine (Finset.sum_subset (Finset.subset_union_left (s₂ := s)) (fun v _ hv => ?_)).trans
      (Finset.sum_subset (Finset.subset_union_right (s₁ := M.coreV)) (fun v _ hv => ?_)).symm
    · have h0 : M.defect v = 0 := M.regular_outside_core v hv
      rw [h0, Int.cast_zero, mul_zero]
    · simp only [s, Finset.mem_insert, not_or] at hv
      obtain ⟨h1, h2, h3⟩ := hv
      rcases kind (I := I) per inj v with ⟨e, _⟩ | ⟨i, hi, e, _⟩ | ⟨m, _⟩ | ⟨_, _, _, c⟩
      · exact (h1 e).elim
      · have hi0 : i ≠ 0 := fun h => h2 (by rw [e, h]; rfl)
        have h6 : P.tri.deg v = 6 := by
          rw [e]; exact hring i (by omega) (by omega)
        have h0 : M.defect v = 0 := by
          change (P.tri.deg v : ℤ) - 6 = 0
          rw [h6]; rfl
        rw [h0, Int.cast_zero, mul_zero]
      · exact (h3 m).elim
      · simp only [a, c]
        rw [show wt 9 = 0 from rfl, Int.cast_zero, zero_div, zero_mul]
  have aX : a (M.tail x) = 1 := by
    simp only [a, cls_X]
    rw [show wt 7 = 3 from rfl]; norm_num
  have aA : a (M.head x) = -2 / 3 := by
    have h : cls M x I (M.head x) = 0 := Fin.ext (cls_u (I := I) inj (by norm_num : 0 < 7))
    simp only [a, h]
    rw [show wt 0 = -2 from rfl]; norm_num
  have aI : ∑ v ∈ I, a v * (M.defect v : ℝ) = ((∑ v ∈ I, P.tri.defect v : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have c : cls M x I v = 8 := by
      rcases kind (I := I) per inj v with ⟨e, _⟩ | ⟨i, _, e, _⟩ | ⟨_, c⟩ | ⟨_, _, n, _⟩
      · exact ((far v hv).1 e).elim
      · exact ((far v hv).2.1 (e ▸ adj_u i)).elim
      · exact c
      · exact (n hv).elim
    have h1 : a v = 1 := by
      simp only [a, c]
      rw [show wt 8 = 3 from rfl]; norm_num
    rw [h1, one_mul]; rfl
  have dX : M.defect (M.tail x) = 1 := by
    change (P.tri.deg (P.tri.tail x) : ℤ) - 6 = 1
    rw [h7]; rfl
  have dA : M.defect (M.head x) = -1 := by
    change (P.tri.deg (P.tri.head x) : ℤ) - 6 = -1
    rw [hA]; rfl
  rw [hsum, Finset.sum_insert (by simp [hXA, hXI]), Finset.sum_insert hAI, aX, aA, aI, dX, dA,
    Finset.card_empty] at hlt
  have h2 : ((∑ v ∈ I, P.tri.defect v : ℤ) : ℝ) < 2 := by
    push_cast at hlt ⊢; linarith
  have h3 : ∑ v ∈ I, P.tri.defect v < 2 := by exact_mod_cast h2
  omega
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
namespace Far
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
open Classical in
noncomputable def wt (P : PlaneTriangulation V D) (X : V) (I : Finset V) (α β : ℝ) (v : V) : ℝ :=
  if v = X then α else if P.tri.Adj X v then β else if v ∈ I then 1 else 0
variable {X : V} {I : Finset V} {α β : ℝ}
lemma wt_X : wt P X I α β X = α := if_pos rfl
lemma wt_N {v : V} (h : P.tri.Adj X v) : wt P X I α β v = β := by
  have : v ≠ X := ((toPlaneMap P).adj_ne h).symm
  rw [wt, if_neg this, if_pos h]
variable (far : ∀ v ∈ I, v ≠ X ∧ ¬ P.tri.Adj X v ∧ ∀ w, P.tri.Adj X w → ¬ P.tri.Adj w v)
include far
lemma wt_I {v : V} (h : v ∈ I) : wt P X I α β v = 1 := by
  rw [wt, if_neg (far v h).1, if_neg (far v h).2.1, if_pos h]
omit far in
lemma kind (v : V) : (v = X ∧ wt P X I α β v = α) ∨
    (v ≠ X ∧ P.tri.Adj X v ∧ wt P X I α β v = β) ∨
    (v ∈ I ∧ v ≠ X ∧ ¬ P.tri.Adj X v ∧ wt P X I α β v = 1) ∨
    (v ∉ I ∧ v ≠ X ∧ ¬ P.tri.Adj X v ∧ wt P X I α β v = 0) := by
  by_cases h1 : v = X
  · exact Or.inl ⟨h1, if_pos h1⟩
  by_cases h2 : P.tri.Adj X v
  · exact Or.inr (Or.inl ⟨h1, h2, wt_N h2⟩)
  by_cases h3 : v ∈ I
  · exact Or.inr (Or.inr (Or.inl ⟨h3, h1, h2, by rw [wt, if_neg h1, if_neg h2, if_pos h3]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h3, h1, h2, by rw [wt, if_neg h1, if_neg h2, if_neg h3]⟩))
lemma near {v w : V} (hv : v ∈ I) (h : P.tri.Adj v w) : w ≠ X ∧ ¬ P.tri.Adj X w := by
  have h' := (toPlaneMap P).adj_symm h
  exact ⟨fun e => (far v hv).2.1 ((toPlaneMap P).adj_symm (e ▸ h)),
    fun a => (far v hv).2.2 w a h'⟩
omit far in
lemma value (far' : ∀ v ∈ I, v ≠ X ∧ ¬ P.tri.Adj X v) (N : Finset V)
    (hN : ∀ v, v ∈ N ↔ P.tri.Adj X v) (h7 : P.tri.deg X = 7) :
    ∑ v ∈ (toPlaneMap P).coreV, wt P X I α β v * ((toPlaneMap P).defect v : ℝ) =
      α + β * ∑ v ∈ N, ((P.tri.deg v : ℝ) - 6) + ∑ v ∈ I, ((P.tri.deg v : ℝ) - 6) := by
  have hXN : X ∉ N := fun h => (toPlaneMap P).adj_ne ((hN X).mp h) rfl
  have hXI : X ∉ I := fun h => (far' X h).1 rfl
  have hNI : Disjoint N I :=
    Finset.disjoint_left.mpr fun v h h' => (far' v h').2 ((hN v).mp h)
  rw [sum_weight (P := P) (insert X (N ∪ I)) (wt P X I α β) (fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_union, not_or, hN] at hv
      rw [wt, if_neg hv.1, if_neg hv.2.1, if_neg hv.2.2]),
    Finset.sum_insert (by simp [hXN, hXI]), Finset.sum_union hNI, wt_X, h7, Finset.mul_sum,
    ← add_assoc]
  congr 1
  · congr 1
    · push_cast; ring
    · exact Finset.sum_congr rfl fun v hv => by rw [wt_N ((hN v).mp hv)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [wt, if_neg (far' v hv).1, if_neg (far' v hv).2, if_pos hv, one_mul]
lemma regular (W : WallBudget (toPlaneMap P)) (h7 : P.tri.deg X = 7)
    (hreg : ∀ w, P.tri.Adj X w → P.tri.deg w = 6) (F : Finset D)
    (hF : ∀ d ∈ F, (toPlaneMap P).rev d ∈ F)
    (hsup : ∀ d, d ∉ F → P.tri.tail d ∈ I → P.tri.head d ∈ I →
      (toPlaneMap P).opp d ∈ I ∨ (toPlaneMap P).opp ((toPlaneMap P).rev d) ∈ I) :
    60 * (2 + ∑ v ∈ I, ((P.tri.deg v : ℝ) - 6)) < 200 + 15 * (F.card : ℝ) := by
  let M := toPlaneMap P
  let a : V → ℝ := wt P X I 2 1
  have rng : ∀ v, 0 ≤ a v ∧ a v ≤ 2 := fun v => by
    rcases kind (P := P) (X := X) (I := I) (α := 2) (β := 1) v with
      ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> simp only [a, h] <;> norm_num
  have small : ∀ v, v ≠ X → a v ≤ 1 := fun v hv => by
    rcases kind (P := P) (X := X) (I := I) (α := 2) (β := 1) v with
      ⟨e, _⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · exact (hv e).elim
    all_goals (simp only [a, h]; try norm_num)
  have aX : a X = 2 := wt_X
  have aN : ∀ v, P.tri.Adj X v → a v = 1 := fun v h => wt_N h
  have face : ∀ d, M.tail d = X → a (M.head d) = 1 ∧ a (M.opp d) = 1 := fun d h =>
    ⟨aN _ ⟨d, h, rfl⟩, aN _ (h ▸ M.adj_tail_opp d)⟩
  have faceh : ∀ d, M.head d = X → a (M.tail d) = 1 ∧ a (M.opp d) = 1 := fun d h =>
    ⟨aN _ (M.adj_symm ⟨d, rfl, h⟩), aN _ (h ▸ M.adj_head_opp d)⟩
  have faceo : ∀ d, M.opp d = X → a (M.tail d) = 1 ∧ a (M.head d) = 1 := fun d h =>
    ⟨aN _ (M.adj_symm (h ▸ M.adj_tail_opp d)), aN _ (M.adj_symm (h ▸ M.adj_head_opp d))⟩
  have hq : ∀ d, M.qDart a d ≤ 2 := fun d => by
    change a (M.tail d) + a (M.head d) - 2 * a (M.opp d) ≤ 2
    by_cases h1 : M.tail d = X
    · rw [(face d h1).1, (face d h1).2, h1, aX]; norm_num
    by_cases h2 : M.head d = X
    · rw [(faceh d h2).1, (faceh d h2).2, h2, aX]; norm_num
    linarith [small _ h1, small _ h2, (rng (M.opp d)).1]
  have hedge : ∀ d, d ∉ F → M.edgeTest a d ≤ 1 := fun d hd => by
    change a (M.tail d) + a (M.head d) - a (M.opp d) - a (M.opp (M.rev d)) ≤ 1
    have o' : M.head (M.rev d) = M.tail d := M.head_rev d
    have adj : P.tri.Adj (M.tail d) (M.head d) := ⟨d, rfl, rfl⟩
    by_cases h1 : M.tail d = X
    · rw [(face d h1).1, (face d h1).2, (faceh (M.rev d) (o'.trans h1)).2, h1, aX]; norm_num
    by_cases h2 : M.head d = X
    · rw [(faceh d h2).1, (faceh d h2).2, (face (M.rev d) h2).2, h2, aX]; norm_num
    by_cases h3 : M.opp d = X
    · rw [(faceo d h3).1, (faceo d h3).2, h3, aX]
      linarith [(rng (M.opp (M.rev d))).1]
    by_cases h4 : M.opp (M.rev d) = X
    · have h5 := faceo (M.rev d) h4
      rw [o'] at h5
      change a (M.head d) = 1 ∧ _ at h5
      rw [h5.1, h5.2, h4, aX]
      linarith [(rng (M.opp d)).1]
    by_cases ht : M.tail d ∈ I
    · by_cases hh : M.head d ∈ I
      · have one : ∀ v ∈ I, a v = 1 := fun v hv => wt_I far hv
        rw [one _ ht, one _ hh]
        rcases hsup d hd ht hh with h | h <;> rw [one _ h]
        · linarith [(rng (M.opp (M.rev d))).1]
        · linarith [(rng (M.opp d)).1]
      have h0 : a (M.head d) = 0 := by
        have := near far ht adj
        simp only [a, wt, if_neg this.1, if_neg this.2, if_neg hh]
      linarith [small _ h1, (rng (M.opp d)).1, (rng (M.opp (M.rev d))).1]
    by_cases hh : M.head d ∈ I
    · have h0 : a (M.tail d) = 0 := by
        have := near far hh (M.adj_symm adj)
        simp only [a, wt, if_neg this.1, if_neg this.2, if_neg ht]
      linarith [small _ h2, (rng (M.opp d)).1, (rng (M.opp (M.rev d))).1]
    by_cases h5 : P.tri.Adj X (M.tail d) ∧ P.tri.Adj X (M.head d)
    · rcases opp_of_triangle (d := d) (w := X) (M.adj_symm h5.2) h5.1 with e | e
      exacts [(h3 e.symm).elim, (h4 e.symm).elim]
    have : a (M.tail d) + a (M.head d) ≤ 1 := by
      have z : ∀ v, v ≠ X → ¬ P.tri.Adj X v → v ∉ I → a v = 0 := fun v x y w => by
        simp only [a, wt, if_neg x, if_neg y, if_neg w]
      rcases not_and_or.mp h5 with h | h
      · rw [z _ h1 h ht]; linarith [small _ h2]
      · rw [z _ h2 h hh]; linarith [small _ h1]
    linarith [(rng (M.opp d)).1, (rng (M.opp (M.rev d))).1]
  have hdrop : ∀ d, a (M.tail d) - a (M.head d) ≤ 12 / 5 := fun d => by
    linarith [(rng (M.tail d)).2, (rng (M.head d)).1]
  have hwall : ∀ d, 2 * a (M.tail d) - a (M.head d) - a (M.head (M.vrot^[3] d)) ≤ 12 / 5 :=
    fun d => by
    have h3 : M.tail (M.vrot^[3] d) = M.tail d := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, M.tail_vrot]
    by_cases h : M.tail d = X
    · rw [(face d h).1, (face _ (h3.trans h)).1, h, aX]; norm_num
    · linarith [small _ h, (rng (M.head d)).1, (rng (M.head (M.vrot^[3] d))).1]
  have hlt := W.lt a F hF hq hedge hdrop hwall
  let N : Finset V := (M.fiber_finite X).toFinset.image M.head
  have memN : ∀ v, v ∈ N ↔ P.tri.Adj X v := fun v => by
    simp only [N, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rfl
  have zero : ∑ v ∈ N, ((P.tri.deg v : ℝ) - 6) = 0 := Finset.sum_eq_zero fun v hv => by
    rw [hreg v ((memN v).mp hv)]; norm_num
  rw [value (fun v hv => ⟨(far v hv).1, (far v hv).2.1⟩) N memN h7, zero] at hlt
  linarith
lemma irregular (W : WallBudget (toPlaneMap P)) (h7 : P.tri.deg X = 7)
    (N : Finset V) (hN : ∀ v, v ∈ N ↔ P.tri.Adj X v)
    (hsum : ∑ v ∈ N, ((P.tri.deg v : ℝ) - 6) ≤ -2)
    (hsup : ∀ d, P.tri.tail d ∈ I → P.tri.head d ∈ I →
      (toPlaneMap P).opp d ∈ I ∨ (toPlaneMap P).opp ((toPlaneMap P).rev d) ∈ I) :
    60 * (3 / 2 + ∑ v ∈ I, ((P.tri.deg v : ℝ) - 6)) < 200 := by
  let M := toPlaneMap P
  let a : V → ℝ := wt P X I (1 / 2) (-(1 / 2))
  have cases := kind (P := P) (X := X) (I := I) (α := 1 / 2) (β := -(1 / 2))
  have rng : ∀ v, -(1 / 2) ≤ a v ∧ a v ≤ 1 := fun v => by
    rcases cases v with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;>
      simp only [a, h] <;> norm_num
  have half : ∀ v, v ∉ I → a v ≤ 1 / 2 := fun v hv => by
    rcases cases v with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨m, _⟩ | ⟨_, _, _, h⟩
    · exact h.le
    · simp only [a, h]; norm_num
    · exact (hv m).elim
    · simp only [a, h]; norm_num
  have pos : ∀ v, ¬ P.tri.Adj X v → 0 ≤ a v := fun v hv => by
    rcases cases v with ⟨_, h⟩ | ⟨_, x, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · simp only [a, h]; norm_num
    · exact (hv x).elim
    · simp only [a, h]; norm_num
    · simp only [a, h, le_refl]
  have one : ∀ v ∈ I, a v = 1 := fun v hv => wt_I far hv
  have nbr : ∀ v w, v ∈ I → P.tri.Adj v w → 0 ≤ a w := fun v w hv h => pos w (near far hv h).2
  have out : ∀ v w, P.tri.Adj X w → P.tri.Adj v w → v ∉ I := fun v w hw h hv =>
    (near far hv h).2 hw
  have hq : ∀ d, M.qDart a d ≤ 2 := fun d => by
    change a (M.tail d) + a (M.head d) - 2 * a (M.opp d) ≤ 2
    by_cases h : P.tri.Adj X (M.opp d)
    · have h1 := out _ _ h (M.adj_tail_opp d)
      have h2 := out _ _ h (M.adj_head_opp d)
      linarith [half _ h1, half _ h2, (rng (M.opp d)).1]
    by_cases ht : M.tail d ∈ I
    · linarith [(rng (M.tail d)).2, (rng (M.head d)).2, pos _ h]
    · linarith [half _ ht, (rng (M.head d)).2, pos _ h]
  have hedge : ∀ d, M.edgeTest a d ≤ 1 := fun d => by
    change a (M.tail d) + a (M.head d) - a (M.opp d) - a (M.opp (M.rev d)) ≤ 1
    have o' : M.head (M.rev d) = M.tail d := M.head_rev d
    have adj : P.tri.Adj (M.tail d) (M.head d) := ⟨d, rfl, rfl⟩
    have t1 : P.tri.Adj (M.tail d) (M.opp d) := M.adj_tail_opp d
    have t2 : P.tri.Adj (M.tail d) (M.opp (M.rev d)) := by
      have := M.adj_head_opp (M.rev d)
      rwa [o'] at this
    have zero : ∀ v w, v ∈ I → P.tri.Adj v w → w ∉ I → a w = 0 := fun v w hv h hw => by
      have := near far hv h
      simp only [a, wt, if_neg this.1, if_neg this.2, if_neg hw]
    by_cases ht : M.tail d ∈ I
    · have p1 := nbr _ _ ht t1
      have p2 := nbr _ _ ht t2
      by_cases hh : M.head d ∈ I
      · rw [one _ ht, one _ hh]
        rcases hsup d ht hh with h | h <;> rw [one _ h] <;> linarith
      rw [one _ ht, zero _ _ ht adj hh]; linarith
    by_cases hh : M.head d ∈ I
    · have h1 : P.tri.Adj (M.head d) (M.opp d) := M.adj_head_opp d
      have h2 : P.tri.Adj (M.head d) (M.opp (M.rev d)) := M.adj_tail_opp (M.rev d)
      rw [one _ hh, zero _ _ hh (M.adj_symm adj) ht]
      linarith [nbr _ _ hh h1, nbr _ _ hh h2]
    have r1 := (rng (M.opp d)).1
    have r2 := (rng (M.opp (M.rev d))).1
    have aX : a X = 1 / 2 := wt_X
    have aN : ∀ v, P.tri.Adj X v → a v = -(1 / 2) := fun v h => wt_N h
    by_cases h1 : M.tail d = X
    · rw [h1, aX, aN (M.head d) (h1 ▸ adj), aN (M.opp d) (h1 ▸ t1),
        aN (M.opp (M.rev d)) (h1 ▸ t2)]
      norm_num
    by_cases h2 : M.head d = X
    · have h3 : P.tri.Adj X (M.opp d) := h2 ▸ M.adj_head_opp d
      have h4 : P.tri.Adj X (M.opp (M.rev d)) := h2 ▸ M.adj_tail_opp (M.rev d)
      rw [h2, aX, aN (M.tail d) (M.adj_symm (h2 ▸ adj)), aN _ h3, aN _ h4]
      norm_num
    have le0 : ∀ v, v ≠ X → v ∉ I → a v ≤ 0 := fun v x y => by
      rcases cases v with ⟨e, _⟩ | ⟨_, _, h⟩ | ⟨m, _⟩ | ⟨_, _, _, h⟩
      · exact (x e).elim
      · simp only [a, h]; norm_num
      · exact (y m).elim
      · simp only [a, h, le_refl]
    by_cases h5 : P.tri.Adj X (M.tail d) ∧ P.tri.Adj X (M.head d)
    · rcases opp_of_triangle (d := d) (w := X) (M.adj_symm h5.2) h5.1 with e | e
      · rw [aN _ h5.1, aN _ h5.2, ← e, aX]; linarith
      · rw [aN _ h5.1, aN _ h5.2, ← e, aX]; linarith
    linarith [le0 _ h1 ht, le0 _ h2 hh]
  have hdrop : ∀ d, a (M.tail d) - a (M.head d) ≤ 12 / 5 := fun d => by
    linarith [(rng (M.tail d)).2, (rng (M.head d)).1]
  have hwall : ∀ d, 2 * a (M.tail d) - a (M.head d) - a (M.head (M.vrot^[3] d)) ≤ 12 / 5 :=
    fun d => by
    have h3 : M.tail (M.vrot^[3] d) = M.tail d := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, M.tail_vrot]
    by_cases ht : M.tail d ∈ I
    · have p1 := nbr _ (M.head d) ht ⟨d, rfl, rfl⟩
      have p2 := nbr _ (M.head (M.vrot^[3] d)) ht ⟨_, h3, rfl⟩
      linarith [(rng (M.tail d)).2]
    · linarith [half _ ht, (rng (M.head d)).1, (rng (M.head (M.vrot^[3] d))).1]
  have hlt := W.lt a ∅ (by simp) hq (fun d _ => hedge d) hdrop hwall
  rw [value (fun v hv => ⟨(far v hv).1, (far v hv).2.1⟩) N hN h7, Finset.card_empty,
    Nat.cast_zero] at hlt
  linarith
end Far
theorem far_seven {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
    (W : WallBudget (toPlaneMap P)) {X : V} (h7 : P.tri.deg X = 7)
    (hle : ∀ w, P.tri.Adj X w → P.tri.deg w ≤ 6) (I : Finset V)
    (hfar : ∀ v ∈ I, v ≠ X ∧ ¬ P.tri.Adj X v ∧ ∀ w, P.tri.Adj X w → ¬ P.tri.Adj w v)
    (hsup : ∀ d, P.tri.tail d ∈ I → P.tri.head d ∈ I →
      (toPlaneMap P).opp d ∈ I ∨ (toPlaneMap P).opp ((toPlaneMap P).rev d) ∈ I) :
    ∑ v ∈ I, P.tri.defect v ≤ 1 := by
  let M := toPlaneMap P
  let N : Finset V := (M.fiber_finite X).toFinset.image M.head
  have memN : ∀ v, v ∈ N ↔ P.tri.Adj X v := fun v => by
    simp only [N, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rfl
  have cast : ∑ v ∈ I, ((P.tri.deg v : ℝ) - 6) = ((∑ v ∈ I, P.tri.defect v : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change _ = (((P.tri.deg v : ℤ) - 6 : ℤ) : ℝ)
    push_cast; ring
  have finish : ((∑ v ∈ I, P.tri.defect v : ℤ) : ℝ) < 2 → ∑ v ∈ I, P.tri.defect v ≤ 1 :=
    fun h => by
      have : ∑ v ∈ I, P.tri.defect v < 2 := by exact_mod_cast h
      omega
  have nonpos : ∀ v ∈ N, (P.tri.deg v : ℤ) - 6 ≤ 0 := fun v hv => by
    have := hle v ((memN v).mp hv)
    omega
  have hS : ∑ v ∈ N, ((P.tri.deg v : ℤ) - 6) ≤ 0 := Finset.sum_nonpos nonpos
  have three : ∑ v ∈ N, ((P.tri.deg v : ℤ) - 6) = 0 ∨
      ∑ v ∈ N, ((P.tri.deg v : ℤ) - 6) = -1 ∨ ∑ v ∈ N, ((P.tri.deg v : ℤ) - 6) ≤ -2 := by
    omega
  rcases three with h0 | h1 | h2
  · have hreg : ∀ w, P.tri.Adj X w → P.tri.deg w = 6 := fun w hw => by
      have := (Finset.sum_eq_zero_iff_of_nonpos nonpos).mp h0 w ((memN w).mpr hw)
      omega
    have := Far.regular hfar W h7 hreg ∅ (by simp) (fun d _ => hsup d)
    rw [cast, Finset.card_empty, Nat.cast_zero] at this
    exact finish (by linarith)
  · obtain ⟨A, hAN, hA0⟩ : ∃ A ∈ N, (P.tri.deg A : ℤ) - 6 ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by rw [h1]; decide)
    have rest : ∑ v ∈ N.erase A, ((P.tri.deg v : ℤ) - 6) ≤ 0 :=
      Finset.sum_nonpos fun v hv => nonpos v (Finset.mem_of_mem_erase hv)
    have split := Finset.add_sum_erase N (fun v => (P.tri.deg v : ℤ) - 6) hAN
    have hA1 := nonpos A hAN
    have hA5 : P.tri.deg A = 5 := by omega
    have rest0 : ∑ v ∈ N.erase A, ((P.tri.deg v : ℤ) - 6) = 0 := by omega
    have others : ∀ v, P.tri.Adj X v → v ≠ A → P.tri.deg v = 6 := fun v hv hne => by
      have := (Finset.sum_eq_zero_iff_of_nonpos
        (fun u hu => nonpos u (Finset.mem_of_mem_erase hu))).mp rest0 v
        (Finset.mem_erase.mpr ⟨hne, (memN v).mpr hv⟩)
      omega
    obtain ⟨x, hx, hxA⟩ := (memN A).mp hAN
    change M.tail x = X at hx
    change M.head x = A at hxA
    subst hx hxA
    refine star_far W h7 hA5 (fun i hi hi6 => ?_) I hfar hsup
    refine others _ ⟨_, Star.tail_iter (M := M) (x := x) i, rfl⟩ fun e => ?_
    have e' : (P.tri.vrot ^[i]) x = (P.tri.vrot ^[0]) x :=
      M.noParallel_head (Star.tail_iter (M := M) (x := x) i) e
    have := Course.angle_inj (T := P.tri) (d := x) (i := i) (j := 0) (h7 ▸ by omega)
      (h7 ▸ by omega) e'
    omega
  · have h2' : ∑ v ∈ N, ((P.tri.deg v : ℝ) - 6) ≤ -2 := by exact_mod_cast h2
    have := Far.irregular hfar W h7 N memN h2' hsup
    rw [cast] at this
    exact finish (by linarith)
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
namespace Large
def allBits (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => f m
  | d + 1, m => allBits f d (2 * m) && allBits f d (2 * m + 1)
lemma allBits_spec (f : ℕ → Bool) : ∀ d m, allBits f d m = true →
    ∀ k < 2 ^ d, f (m * 2 ^ d + k) = true
  | 0, m, h, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    simpa [allBits] using h
  | d + 1, m, h, k, hk => by
    rw [allBits, Bool.and_eq_true] at h
    rw [pow_succ] at hk ⊢
    by_cases c : k < 2 ^ d
    · have := allBits_spec f d _ h.1 k c
      rwa [show 2 * m * 2 ^ d + k = m * (2 ^ d * 2) + k by ring] at this
    · have := allBits_spec f d _ h.2 (k - 2 ^ d) (by omega)
      rwa [show (2 * m + 1) * 2 ^ d + (k - 2 ^ d) = m * (2 ^ d * 2) + (2 ^ d + (k - 2 ^ d)) by
        ring, Nat.add_sub_cancel' (not_lt.mp c)] at this
lemma allBits_all {f : ℕ → Bool} {d : ℕ} (h : allBits f d 0 = true) {k : ℕ} (hk : k < 2 ^ d) :
    f k = true := by
  simpa using allBits_spec f d 0 h k hk
def perms {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: l => (perms l).flatMap fun o =>
      (List.range (o.length + 1)).map fun i => o.take i ++ a :: o.drop i
lemma perm_of_mem_perms {α : Type*} : ∀ {l o : List α}, o ∈ perms l → o.Perm l
  | [], o, h => by
    rw [perms, List.mem_singleton] at h
    rw [h]
  | a :: l, o, h => by
    rw [perms, List.mem_flatMap] at h
    obtain ⟨p, hp, ho⟩ := h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
    refine List.perm_middle.trans (List.Perm.cons a ?_)
    rw [List.take_append_drop]
    exact perm_of_mem_perms hp
variable {n : ℕ}
def tri (A : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).any fun i => (List.finRange n).any fun j =>
    A i j && (List.finRange n).any fun k => A j k && A k i
def lack (d : Fin n → ℕ) (A : Fin n → Fin n → Bool) (subs : List (List (Fin n))) : Bool :=
  subs.any fun l => decide (12 + (l.map fun i => l.countP (A i)).sum < 4 * (l.map d).sum)
def Dense (d : Fin n → ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ l : List (Fin n), l.Nodup → 4 * (l.map d).sum ≤ 12 + (l.map fun i => l.countP (A i)).sum
structure Graph (A : Fin n → Fin n → Bool) : Prop where
  symm : ∀ i j, A i j = A j i
  irrefl : ∀ i, A i i = false
  free : ∀ i j k, A i j = true → A j k = true → A k i = true → False
lemma Graph.tri_false {A : Fin n → Fin n → Bool} (h : Graph A) : tri A = false := by
  rw [Bool.eq_false_iff]
  intro c
  simp only [tri, List.any_eq_true, Bool.and_eq_true] at c
  obtain ⟨i, -, j, -, a, k, -, b, c⟩ := c
  exact h.free i j k a b c
lemma Dense.lack_false {d : Fin n → ℕ} {A : Fin n → Fin n → Bool} (h : Dense d A)
    (subs : List (List (Fin n))) (hs : ∀ l ∈ subs, l.Nodup) : lack d A subs = false := by
  rw [Bool.eq_false_iff]
  intro c
  simp only [lack, List.any_eq_true, decide_eq_true_eq] at c
  obtain ⟨l, hl, c⟩ := c
  exact absurd (h l (hs l hl)) (not_le.mpr c)
def adjm (idx : Fin n → Fin n → ℕ) (m : ℕ) (i j : Fin n) : Bool :=
  decide (i ≠ j) && m.testBit (idx i j)
def pidx (n : ℕ) (i j : Fin n) : ℕ :=
  let a := min i.val j.val
  let b := max i.val j.val
  a * (2 * n - a - 1) / 2 + (b - a - 1)
lemma encode {b : ℕ} (pr : Fin b → Fin n × Fin n) (idx : Fin n → Fin n → ℕ)
    (h : ∀ i j, i ≠ j → ∃ k : Fin b, idx i j = k ∧ (pr k = (i, j) ∨ pr k = (j, i)))
    {A : Fin n → Fin n → Bool} (g : Graph A) : ∃ m < 2 ^ b, A = adjm idx m := by
  refine ⟨Nat.ofBits fun k => A (pr k).1 (pr k).2, Nat.ofBits_lt_two_pow _, ?_⟩
  funext i j
  by_cases c : i = j
  · subst c
    simp [adjm, g.irrefl]
  · obtain ⟨k, e, hk⟩ := h i j c
    have : (Nat.ofBits fun k => A (pr k).1 (pr k).2).testBit k.val = A i j := by
      rw [Nat.testBit_ofBits, dif_pos k.isLt]
      rcases hk with hk | hk <;> simp [hk, g.symm j i]
    simp [adjm, c, e, this]
def subs5 : List (List (Fin 5)) :=
  List.finRange 5 :: (List.finRange 5).map fun v => (List.finRange 5).erase v
def found5 (A : Fin 5 → Fin 5 → Bool) : Bool :=
  (perms (List.finRange 5)).any fun
    | [a, b, c, d, e] => (A a b && A b c && A c d && A d e && !A a e) ||
        (A a b && A b c && A c d && A d e && A e a) ||
        (!A a b && !A a c && !A a d && !A a e && A b c && A c d && A d e && A e b)
    | _ => false
def pairs5 : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
lemma check5 : allBits (fun m => tri (adjm (pidx 5) m) ||
    lack (fun _ => 1) (adjm (pidx 5) m) subs5 || found5 (adjm (pidx 5) m)) 10 0 = true := by
  decide +kernel
lemma class5 {A : Fin 5 → Fin 5 → Bool} (g : Graph A) (h : Dense (fun _ => 1) A) :
    ∃ a b c d e : Fin 5, [a, b, c, d, e].Nodup ∧
      ((A a b ∧ A b c ∧ A c d ∧ A d e ∧ A a e = false) ∨
      (A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e a) ∨
      (A a b = false ∧ A a c = false ∧ A a d = false ∧ A a e = false ∧
        A b c ∧ A c d ∧ A d e ∧ A e b)) := by
  obtain ⟨m, hm, rfl⟩ := encode pairs5 (pidx 5) (by decide) g
  have := allBits_all check5 hm
  rw [g.tri_false, h.lack_false subs5 (by decide), Bool.false_or, Bool.false_or, found5,
    List.any_eq_true] at this
  obtain ⟨o, ho, this⟩ := this
  have hn := (perm_of_mem_perms ho).nodup_iff.mpr (List.nodup_finRange 5)
  split at this
  · refine ⟨_, _, _, _, _, hn, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with (h1 | h1) | h1
    · exact Or.inl (by tauto)
    · exact Or.inr (Or.inl (by tauto))
    · exact Or.inr (Or.inr (by tauto))
  · simp at this
def subs4 : List (List (Fin 4)) := [List.finRange 4]
def pairs4 : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def found4 (A : Fin 4 → Fin 4 → Bool) (x : Fin 4) : Bool :=
  (perms (List.finRange 4)).any fun
    | [a, b, c, d] => decide (a = x) && A a b && A b c && A c d && A d a
    | _ => false
lemma check4 : ∀ x : Fin 4, allBits (fun m => tri (adjm (pidx 4) m) ||
    lack (fun i => if i = x then 2 else 1) (adjm (pidx 4) m) subs4 ||
    found4 (adjm (pidx 4) m) x) 6 0 = true := by
  decide +kernel
lemma class4 {A : Fin 4 → Fin 4 → Bool} (x : Fin 4) (g : Graph A)
    (h : Dense (fun i => if i = x then 2 else 1) A) :
    ∃ b c d : Fin 4, [x, b, c, d].Nodup ∧ A x b ∧ A b c ∧ A c d ∧ A d x := by
  obtain ⟨m, hm, rfl⟩ := encode pairs4 (pidx 4) (by decide) g
  have := allBits_all (check4 x) hm
  rw [g.tri_false, h.lack_false subs4 (by decide), Bool.false_or, Bool.false_or, found4,
    List.any_eq_true] at this
  obtain ⟨o, ho, this⟩ := this
  have hn := (perm_of_mem_perms ho).nodup_iff.mpr (List.nodup_finRange 4)
  split at this
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩ := this
    exact ⟨_, _, _, hn, h1, h2, h3, h4⟩
  · simp at this
lemma mem_of_nodup {l : List (Fin n)} (h : l.Nodup) (hl : l.length = n) (i : Fin n) : i ∈ l := by
  have := Finset.eq_univ_of_card l.toFinset (by simp [List.toFinset_card_of_nodup h, hl])
  exact List.mem_toFinset.mp (this ▸ Finset.mem_univ i)
variable {V D : Type*} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
lemma symm_adj {u v : V} (h : P.tri.Adj u v) : P.tri.Adj v u := (toPlaneMap P).adj_symm h
lemma ne_of_adj {u v : V} (h : P.tri.Adj u v) : u ≠ v := (toPlaneMap P).adj_ne h
lemma four_le (v : V) : 4 ≤ P.tri.deg v := (toPlaneMap P).min_deg_four v
lemma mem_core {v : V} (h : P.tri.deg v ≠ 6) : v ∈ P.ext.coreV := by
  by_contra c
  have := P.ext.regular_outside_core v c
  have e : P.tri.defect v = (P.tri.deg v : ℤ) - 6 := rfl
  omega
lemma no_tri (S : Surf P) (hP : 4 ≤ P.ext.posExcess) {x y z : V} (hx : 6 < P.tri.deg x)
    (hy : 6 < P.tri.deg y) (hz : 6 < P.tri.deg z) (a : P.tri.Adj x y) (b : P.tri.Adj y z)
    (c : P.tri.Adj z x) : False := by
  have h : ∀ v, 6 < P.tri.deg v → 0 < (toPlaneMap P).defect v := fun v hv => by
    change (0 : ℤ) < (P.tri.deg v : ℤ) - 6
    omega
  exact PlaneMap.positive_triangle_free (toPlaneMap P) S.budget
    (by rw [toPlaneMap_posExcess]; exact hP) (h x hx) (h y hy) (h z hz) a b c
lemma deg_le_eight (S : Surf P) (hP : 4 ≤ P.ext.posExcess) (v : V) : P.tri.deg v ≤ 8 := by
  have := PlaneMap.no_triple_positive_of_P_ge_four (toPlaneMap P) S.budget
    (by rw [toPlaneMap_posExcess]; exact hP) v
  change (P.tri.deg v : ℤ) - 6 ≤ 2 at this
  omega
lemma one_eight (S : Surf P) {u v : V} (h : u ≠ v) (hu : P.tri.deg u = 8) :
    P.tri.deg v ≠ 8 := by
  intro hv
  refine PlaneMap.at_most_one_double_positive (toPlaneMap P) S.budget h ?_ ?_
  · change (P.tri.deg u : ℤ) - 6 = 2
    omega
  · change (P.tri.deg v : ℤ) - 6 = 2
    omega
lemma positives (P : PlaneTriangulation V D) :
    ∃ (k : ℕ) (f : Fin k → V), Function.Injective f ∧ (∀ i, 6 < P.tri.deg (f i)) ∧
      (∀ v, 6 < P.tri.deg v → ∃ i, f i = v) ∧
      (∑ i, (P.tri.deg (f i) - 6) : ℕ) = P.ext.posExcess := by
  set s := P.ext.coreV.filter (fun v => 0 < P.tri.defect v) with hs
  refine ⟨s.card, fun i => (s.equivFin.symm i).1,
    Subtype.val_injective.comp s.equivFin.symm.injective,
    fun i => (mem_core_pos _).mp (s.equivFin.symm i).2,
    fun v hv => ⟨s.equivFin ⟨v, (mem_core_pos v).mpr hv⟩, by simp⟩, ?_⟩
  have h : ∑ v ∈ s, P.tri.defect v = P.ext.posExcess := (sum_filter_max _ _).symm
  rw [Equiv.sum_comp s.equivFin.symm (fun x : s => P.tri.deg x.1 - 6),
    Finset.sum_coe_sort s (fun x => P.tri.deg x - 6), ← h, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have := (mem_core_pos v).mp hv
  change ((P.tri.deg v - 6 : ℕ) : ℤ) = (P.tri.deg v : ℤ) - 6
  omega
lemma edges (S : Surf P) (X : Finset V)
    (hX : ∀ v ∈ X, 6 < P.tri.deg v) (E : Finset (V × V))
    (hE : ∀ d, P.tri.tail d ∈ X → P.tri.head d ∈ X → (P.tri.tail d, P.tri.head d) ∈ E) :
    4 * ∑ v ∈ X, (P.tri.deg v - 6) ≤ 12 + E.card := by
  classical
  let M := toPlaneMap P
  let U : Finset D := (X.biUnion M.dartFiber).filter fun d => M.head d ∈ X
  have memU : ∀ d, d ∈ U ↔ M.tail d ∈ X ∧ M.head d ∈ X := fun d => by
    simp [U]
  have hU : U.card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun d => (M.tail d, M.head d))
      (fun d hd => hE d ((memU d).mp hd).1 ((memU d).mp hd).2) fun a _ b _ e => ?_
    exact M.noParallel_head (Prod.ext_iff.mp e).1 (Prod.ext_iff.mp e).2
  have hrev : ∀ d ∈ U, M.rev d ∈ U := fun d hd => by
    rw [memU] at hd ⊢
    rw [M.head_rev]
    exact ⟨hd.2, hd.1⟩
  have h := M.lemma_binary S.budget (· ∈ X) U hrev fun d hd => (memU d).mpr ⟨hd.1, hd.2.1⟩
  have e : M.coreV.filter (· ∈ X) = X := by
    ext v
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_core (P := P) (by have := hX v h; omega), h⟩⟩
  have e' : ∑ v ∈ X, M.defect v = ((∑ v ∈ X, (P.tri.deg v - 6) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := hX v hv
    change (P.tri.deg v : ℤ) - 6 = ((P.tri.deg v - 6 : ℕ) : ℤ)
    omega
  rw [e, e'] at h
  omega
lemma graph (S : Surf P) (hP : 4 ≤ P.ext.posExcess) {k : ℕ} (f : Fin k → V)
    (hf : Function.Injective f) (hpos : ∀ i, 6 < P.tri.deg (f i)) :
    ∃ A : Fin k → Fin k → Bool, (∀ i j, A i j = true ↔ P.tri.Adj (f i) (f j)) ∧ Graph A ∧
      Dense (fun i => P.tri.deg (f i) - 6) A := by
  classical
  let A : Fin k → Fin k → Bool := fun i j => decide (P.tri.Adj (f i) (f j))
  have hA : ∀ i j, A i j = true ↔ P.tri.Adj (f i) (f j) := fun i j => by simp [A]
  refine ⟨A, hA, ⟨fun i j => ?_, fun i => ?_, fun i j l a b c => ?_⟩, fun l hl => ?_⟩
  · rw [Bool.eq_iff_iff, hA, hA]
    exact ⟨symm_adj, symm_adj⟩
  · rw [Bool.eq_false_iff, Ne, hA]
    exact fun h => ne_of_adj h rfl
  · exact no_tri S hP (hpos i) (hpos j) (hpos l) ((hA _ _).mp a) ((hA _ _).mp b) ((hA _ _).mp c)
  · let s := l.toFinset
    let E := ((s ×ˢ s).filter fun p => A p.1 p.2).image fun p => (f p.1, f p.2)
    have h := edges S (s.image f) (fun v hv => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
      exact hpos i) E (fun d h1 h2 => by
      obtain ⟨i, hi, ei⟩ := Finset.mem_image.mp h1
      obtain ⟨j, hj, ej⟩ := Finset.mem_image.mp h2
      refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
        ⟨Finset.mk_mem_product hi hj, ?_⟩, by rw [ei, ej]⟩
      exact (hA _ _).mpr ⟨d, ei.symm, ej.symm⟩)
    have hE : E.card ≤ (l.map fun i => l.countP (A i)).sum := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      rw [Finset.card_filter, Finset.sum_product, ← List.sum_toFinset _ hl]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.card_filter, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hl.filter _), List.toFinset_filter]
    rw [Finset.sum_image (fun a _ b _ e => hf e), List.sum_toFinset _ hl] at h
    omega
lemma cover (S : Surf P) {a b : V} (I : Finset V) (hI : ∀ v ∈ I, 6 < P.tri.deg v)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ P.tri.Adj u v) (hs : ∑ v ∈ I, (P.tri.deg v - 6) = 3)
    (ha : P.tri.deg a < 6) (hb : b = a) : ∃ u ∈ I, P.tri.Adj u b := by
  subst hb
  refine PlaneMap.neg_has_neighbor_in_indep_of_sum_three (toPlaneMap P) S.budget I
    (fun v hv => ?_) hind ?_ (w := b) ?_
  · have := hI v hv
    change (0 : ℤ) < (P.tri.deg v : ℤ) - 6
    omega
  · have e : ∑ v ∈ I, (toPlaneMap P).defect v = ((∑ v ∈ I, (P.tri.deg v - 6) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have := hI v hv
      change (P.tri.deg v : ℤ) - 6 = ((P.tri.deg v - 6 : ℕ) : ℤ)
      omega
    rw [e, hs]
    rfl
  · change (P.tri.deg b : ℤ) - 6 < 0
    omega
lemma cover3 (S : Surf P) {a b c v : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : 6 < P.tri.deg a) (hb : 6 < P.tri.deg b) (hc : 6 < P.tri.deg c)
    (n1 : ¬ P.tri.Adj a b) (n2 : ¬ P.tri.Adj a c) (n3 : ¬ P.tri.Adj b c)
    (hs : P.tri.deg a - 6 + (P.tri.deg b - 6) + (P.tri.deg c - 6) = 3) (hv : P.tri.deg v < 6) :
    P.tri.Adj a v ∨ P.tri.Adj b v ∨ P.tri.Adj c v := by
  have nr : ∀ w : V, ¬ P.tri.Adj w w := fun w h => ne_of_adj h rfl
  obtain ⟨u, hu, h⟩ := cover S {a, b, c} (by simp [ha, hb, hc])
    (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl)
      all_goals first
        | exact nr _
        | assumption
        | exact fun h => n1 (symm_adj h)
        | exact fun h => n2 (symm_adj h)
        | exact fun h => n3 (symm_adj h))
    (by rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]; omega) hv rfl
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
end Large
end ErdosOler.Structure
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct Large
variable {V D : Type} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
def QuadFree (P : PlaneTriangulation V D) : Prop :=
  ∀ K M X Y Z W : V, [K, X, Y, Z, W].Nodup → (∀ v ∈ [K, X, Y, Z, W], P.tri.deg v = 7) → P.tri.deg M ≤ 6 →
    P.tri.Adj K M → P.tri.Adj M X → P.tri.Adj X Y → P.tri.Adj Y Z → P.tri.Adj Z W → P.tri.Adj W X →
    ¬ P.tri.Adj X Z → ¬ P.tri.Adj Y W → (∀ v ∈ [X, Y, Z, W], ¬ P.tri.Adj K v) →
    (∀ v, 6 < P.tri.deg v → v ∈ [K, X, Y, Z, W]) →
    (∀ v, P.tri.deg v < 6 → P.tri.Adj X v ∨ P.tri.Adj Z v ∨ P.tri.Adj K v) → False
lemma Large.five_quad (R : QuadFree P) (S : Surf P) (hP : P.ext.posExcess = 5) {K m A B C E : V} (hnd : [K, A, B, C, E].Nodup)
    (hd : ∀ v ∈ [K, A, B, C, E], P.tri.deg v = 7)
    (pos : ∀ v, 6 < P.tri.deg v → v ∈ [K, A, B, C, E])
    (a₀ : P.tri.Adj A B) (a₁ : P.tri.Adj B C) (a₂ : P.tri.Adj C E) (a₃ : P.tri.Adj E A)
    (iso : ∀ v ∈ [A, B, C, E], ¬ P.tri.Adj K v) (hm : P.tri.Adj K m) (hmA : P.tri.Adj m A)
    (hm6 : P.tri.deg m ≤ 6) : False := by
  have d₀ : P.tri.deg K = 7 := hd _ (by simp)
  have d₁ : P.tri.deg A = 7 := hd _ (by simp)
  have d₂ : P.tri.deg B = 7 := hd _ (by simp)
  have d₃ : P.tri.deg C = 7 := hd _ (by simp)
  have d₄ : P.tri.deg E = 7 := hd _ (by simp)
  have n02 : ¬ P.tri.Adj A C := fun h =>
    no_tri S (by omega) (by omega) (by omega) (by omega) a₀ a₁ (symm_adj h)
  have n13 : ¬ P.tri.Adj B E := fun h =>
    no_tri S (by omega) (by omega) (by omega) (by omega) a₁ a₂ (symm_adj h)
  have ne : K ≠ A ∧ K ≠ C ∧ A ≠ C := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact ⟨hnd.1.1, hnd.1.2.2.1, hnd.2.1.2.1⟩
  exact R K m A B C E hnd hd hm6 hm hmA a₀ a₁ a₂ a₃ n02 n13 iso pos fun v hv =>
    cover3 S ne.2.2 ne.1.symm ne.2.1.symm (by omega) (by omega) (by omega) n02
      (fun h => iso A (by simp) (symm_adj h)) (fun h => iso C (by simp) (symm_adj h)) (by omega) hv
lemma Large.five_lone (R : QuadFree P) (S : Surf P)
    (hP : P.ext.posExcess = 5) {K A B C E : V} (hnd : [K, A, B, C, E].Nodup)
    (hd : ∀ v ∈ [K, A, B, C, E], P.tri.deg v = 7)
    (pos : ∀ v, 6 < P.tri.deg v → v ∈ [K, A, B, C, E])
    (a₀ : P.tri.Adj A B) (a₁ : P.tri.Adj B C) (a₂ : P.tri.Adj C E) (a₃ : P.tri.Adj E A)
    (iso : ∀ v ∈ [A, B, C, E], ¬ P.tri.Adj K v) : False := by
  have d₀ : P.tri.deg K = 7 := hd _ (by simp)
  have d₁ : P.tri.deg A = 7 := hd _ (by simp)
  have d₂ : P.tri.deg B = 7 := hd _ (by simp)
  have d₃ : P.tri.deg C = 7 := hd _ (by simp)
  have n02 : ¬ P.tri.Adj A C := fun h =>
    no_tri S (by omega) (by omega) (by omega) (by omega) a₀ a₁ (symm_adj h)
  have ne : K ≠ A ∧ K ≠ C ∧ A ≠ C := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact ⟨hnd.1.1, hnd.1.2.2.1, hnd.2.1.2.1⟩
  have deg6 : ∀ w, P.tri.Adj K w → P.tri.deg w ≤ 6 := fun w hw => by
    by_contra c
    have h := pos w (by omega)
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · exact ne_of_adj hw rfl
    · exact iso w h hw
  have near : ∃ v, (v = A ∨ v = C) ∧ ∃ m, P.tri.Adj K m ∧ P.tri.Adj m v := by
    by_contra c
    push Not at c
    have := far_seven S.wall d₀ deg6 {A, C} (fun v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      refine ⟨?_, ?_, fun w hw => c v hv w hw⟩
      · rcases hv with rfl | rfl
        exacts [ne.1.symm, ne.2.1.symm]
      · rcases hv with rfl | rfl
        exacts [iso _ (by simp), iso _ (by simp)]) (fun d h1 h2 => by
      have ad : P.tri.Adj (P.tri.tail d) (P.tri.head d) := ⟨d, rfl, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at ad
      exacts [absurd rfl (ne_of_adj ad), absurd ad n02, absurd (symm_adj ad) n02,
        absurd rfl (ne_of_adj ad)])
    have eA : P.tri.defect A = 1 := by
      change (P.tri.deg A : ℤ) - 6 = 1
      omega
    have eC : P.tri.defect C = 1 := by
      change (P.tri.deg C : ℤ) - 6 = 1
      omega
    rw [Finset.sum_pair ne.2.2, eA, eC] at this
    omega
  obtain ⟨v, hv, m, hm, hmv⟩ := near
  rcases hv with rfl | rfl
  · exact Large.five_quad R S hP hnd hd pos a₀ a₁ a₂ a₃ iso hm hmv (deg6 m hm)
  · have p : [K, v, B, A, E].Perm [K, A, B, v, E] := by
      refine List.Perm.cons _ ?_
      exact ((List.Perm.swap _ _ _).trans
        ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)))
    refine Large.five_quad R S hP (A := v) (B := B) (C := A) (E := E) (p.nodup_iff.mpr hnd)
      (fun w hw => hd w (p.mem_iff.mp hw)) (fun w hw => p.mem_iff.mpr (pos w hw))
      (symm_adj a₁) (symm_adj a₀) (symm_adj a₃) (symm_adj a₂) (fun w hw => iso w ?_) hm hmv
      (deg6 m hm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
    tauto
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
variable {V D : Type} [DecidableEq V] [DecidableEq D] {P : PlaneTriangulation V D}
namespace Large
lemma five_shapes (S : Surf P) (hP : P.ext.posExcess = 5) :
    (∃ a b c d : V, [a, b, c, d].Nodup ∧ P.tri.deg a = 8 ∧ P.tri.deg b = 7 ∧ P.tri.deg c = 7 ∧
      P.tri.deg d = 7 ∧ (∀ v, 6 < P.tri.deg v → v ∈ [a, b, c, d]) ∧ P.tri.Adj a b ∧
      P.tri.Adj b c ∧ P.tri.Adj c d ∧ P.tri.Adj d a) ∨
    ∃ a b c d e : V, [a, b, c, d, e].Nodup ∧ (∀ v ∈ [a, b, c, d, e], P.tri.deg v = 7) ∧
      (∀ v, 6 < P.tri.deg v → v ∈ [a, b, c, d, e]) ∧
      ((P.tri.Adj a b ∧ P.tri.Adj b c ∧ P.tri.Adj c d ∧ P.tri.Adj d e ∧ ¬ P.tri.Adj a e) ∨
        (P.tri.Adj a b ∧ P.tri.Adj b c ∧ P.tri.Adj c d ∧ P.tri.Adj d e ∧ P.tri.Adj e a) ∨
        (¬ P.tri.Adj a b ∧ ¬ P.tri.Adj a c ∧ ¬ P.tri.Adj a d ∧ ¬ P.tri.Adj a e ∧
          P.tri.Adj b c ∧ P.tri.Adj c d ∧ P.tri.Adj d e ∧ P.tri.Adj e b)) := by
  have h4 : 4 ≤ P.ext.posExcess := by omega
  obtain ⟨k, f, hf, hpos, hall, hsum⟩ := positives P
  obtain ⟨A, hA, g, hD⟩ := graph S h4 f hf hpos
  have hsum' : ∑ i, (P.tri.deg (f i) - 6) = 5 := by omega
  have deg78 : ∀ i, P.tri.deg (f i) = 7 ∨ P.tri.deg (f i) = 8 := fun i => by
    have := deg_le_eight S h4 (f i)
    have := hpos i
    omega
  have adj : ∀ i j, A i j = true → P.tri.Adj (f i) (f j) := fun i j => (hA i j).mp
  have nadj : ∀ i j, A i j = false → ¬ P.tri.Adj (f i) (f j) := fun i j h c => by
    rw [(hA i j).mpr c] at h
    exact Bool.noConfusion h
  have lnd : ∀ l : List (Fin k), l.Nodup → (l.map f).Nodup := fun l h => h.map hf
  have memf : ∀ l : List (Fin k), (∀ i, i ∈ l) → ∀ v, 6 < P.tri.deg v → v ∈ l.map f := by
    intro l h v hv
    obtain ⟨i, rfl⟩ := hall v hv
    exact List.mem_map_of_mem (h i)
  by_cases h8 : ∃ x, P.tri.deg (f x) = 8
  · left
    obtain ⟨x, hx⟩ := h8
    have other : ∀ i, i ≠ x → P.tri.deg (f i) = 7 := fun i h => by
      have := one_eight S (u := f x) (v := f i) (fun e => h (hf e).symm) hx
      have := deg78 i
      omega
    have val : (fun i => P.tri.deg (f i) - 6) = fun i => if i = x then 2 else 1 := by
      funext i
      split_ifs with h
      · rw [h, hx]
      · rw [other i h]
    have hk : k = 4 := by
      have : ∑ i : Fin k, (if i = x then 2 else 1) = k + 1 := by
        have e : ∀ i : Fin k, (if i = x then 2 else 1) = 1 + if i = x then 1 else 0 :=
          fun i => by split_ifs <;> rfl
        simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      rw [val] at hsum'
      omega
    subst hk
    rw [val] at hD
    obtain ⟨b, c, d, hnd, h1, h2, h3, h5⟩ := class4 x g hD
    have full : ∀ i, i ∈ [x, b, c, d] := mem_of_nodup hnd rfl
    have ne : b ≠ x ∧ c ≠ x ∧ d ≠ x := by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact ⟨Ne.symm hnd.1.1, Ne.symm hnd.1.2.1, Ne.symm hnd.1.2.2.1⟩
    exact ⟨f x, f b, f c, f d, lnd _ hnd, hx, other b ne.1, other c ne.2.1, other d ne.2.2,
      memf _ full, adj _ _ h1, adj _ _ h2, adj _ _ h3, adj _ _ h5⟩
  · right
    have d7 : ∀ i, P.tri.deg (f i) = 7 := fun i =>
      (deg78 i).resolve_right fun h => h8 ⟨i, h⟩
    have val : (fun i => P.tri.deg (f i) - 6) = fun _ => 1 := by
      funext i
      rw [d7 i]
    have hk : k = 5 := by
      rw [val] at hsum'
      simpa using hsum'
    subst hk
    rw [val] at hD
    obtain ⟨a, b, c, d, e, hnd, H⟩ := class5 g hD
    have full : ∀ i, i ∈ [a, b, c, d, e] := mem_of_nodup hnd rfl
    have deg : ∀ v ∈ [f a, f b, f c, f d, f e], P.tri.deg v = 7 := fun v hv => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp (show v ∈ [a, b, c, d, e].map f from hv)
      exact d7 i
    refine ⟨f a, f b, f c, f d, f e, lnd _ hnd, deg, memf _ full, ?_⟩
    rcases H with ⟨h1, h2, h3, h5, h6⟩ | ⟨h1, h2, h3, h5, h6⟩ | ⟨n1, n2, n3, n5, h1, h2, h3, h5⟩
    · exact Or.inl ⟨adj _ _ h1, adj _ _ h2, adj _ _ h3, adj _ _ h5, nadj _ _ h6⟩
    · exact Or.inr (Or.inl ⟨adj _ _ h1, adj _ _ h2, adj _ _ h3, adj _ _ h5, adj _ _ h6⟩)
    · exact Or.inr (Or.inr ⟨nadj _ _ n1, nadj _ _ n2, nadj _ _ n3, nadj _ _ n5, adj _ _ h1,
        adj _ _ h2, adj _ _ h3, adj _ _ h5⟩)
end Large
open Large
theorem no_five_isolated (R : QuadFree P) (S : Surf P)
    (hP : P.ext.posExcess = 5)
    (iso : ∃ v, 6 < P.tri.deg v ∧ ∀ x, 6 < P.tri.deg x → ¬ P.tri.Adj v x) : False := by
  obtain ⟨v, hv, hiso⟩ := iso
  have no : ∀ u w, v = u → 6 < P.tri.deg w → P.tri.Adj u w → False := fun u w e hw a =>
    hiso w hw (e ▸ a)
  rcases five_shapes S hP with
    ⟨a, b, c, d, -, da, db, dc, dd, pos, a₀, a₁, a₂, a₃⟩ | ⟨a, b, c, d, e, hnd, hd, pos, H⟩
  · have h := pos v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    exacts [no _ b h (by omega) a₀, no _ c h (by omega) a₁, no _ d h (by omega) a₂,
      no _ a h (by omega) a₃]
  have d7 : ∀ x ∈ [a, b, c, d, e], 6 < P.tri.deg x := fun x hx => by
    have := hd x hx
    omega
  have hv' := pos v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv'
  rcases H with ⟨a₀, a₁, a₂, a₃, -⟩ | ⟨a₀, a₁, a₂, a₃, a₄⟩ | ⟨n1, n2, n3, n5, a₀, a₁, a₂, a₃⟩
  · rcases hv' with h | h | h | h | h
    exacts [no _ b h (d7 b (by simp)) a₀, no _ c h (d7 c (by simp)) a₁,
      no _ d h (d7 d (by simp)) a₂, no _ e h (d7 e (by simp)) a₃,
      no _ d h (d7 d (by simp)) (symm_adj a₃)]
  · rcases hv' with h | h | h | h | h
    exacts [no _ b h (d7 b (by simp)) a₀, no _ c h (d7 c (by simp)) a₁,
      no _ d h (d7 d (by simp)) a₂, no _ e h (d7 e (by simp)) a₃,
      no _ a h (d7 a (by simp)) a₄]
  · exact Large.five_lone R S hP hnd hd pos a₀ a₁ a₂ a₃ (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [n1, n2, n3, n5])
end ErdosOler.Structure
end
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
open Finset in
theorem surf_of_raw {V D : Type} [DecidableEq V] [DecidableEq D] (t : D → V) (r f : Equiv.Perm D) (C : Finset V) :
 let g := fun v => {d | t d = v}.ncard
 let A := fun x y => ∃ d, t d = x ∧ t (r d) = y
 let m := fun d => t (f (f d))
 (∀ d, r (r d) = d ∧ r d ≠ d ∧ f (f (f d)) = d ∧ f d ≠ d ∧ t (f d) = t (r d) ∧ t d ≠ t (r d)) ∧
 (∀ v, {d | t d = v}.Finite ∧ 4 ≤ g v ∧ (v ∉ C → g v = 6)) ∧ ∑ v ∈ C, ((g v : ℤ) - 6) = 0 ∧
 (∀ d e, t d = t e → (t (r d) = t (r e) → d = e) ∧ ∃ n : ℕ, (r ∘ f.symm)^[n] d = e) ∧
 (∀ x y w, A x y → A y w → A w x → ∃ d, t d = x ∧ (t (f d) = y ∧ m d = w ∨ t (f d) = w ∧ m d = y)) ∧
 (∀ x y, Relation.ReflTransGen A x y) ∧
 (∀ (a : V → ℝ) (F : Finset D), (∀ d ∈ F, r d ∈ F) → (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, d ∉ F → a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200 + 15 * (#F : ℝ)) →
 ∃ P : PlaneTriangulation V D, Surf P ∧ P.ext.coreV = C ∧ (∀ v, P.tri.deg v = g v) ∧
  ∀ x y, P.tri.Adj x y ↔ A x y := by
  intro g A m
  rintro ⟨h1, h2, h3, h4, h5, h6, h11⟩
  let T : DartTriangulation V D :=
    { tail := t, rev := r, fnext := f, rev_rev := fun d => (h1 d).1, rev_ne := fun d => (h1 d).2.1
      fnext_cube := fun d => (h1 d).2.2.1, fnext_ne := fun d => (h1 d).2.2.2.1
      tail_fnext := fun d => (h1 d).2.2.2.2.1, fiber_finite := fun v => (h2 v).1
      vrot_transitive := fun d e hd => (h4 d e hd).2
      nonempty_fiber := fun v => by
        have h0 : 0 < {d | t d = v}.ncard := lt_of_lt_of_le (by norm_num) (h2 v).2.1
        exact (Set.ncard_pos (h2 v).1).mp h0 }
  have hg : ∀ v, T.deg v = g v := fun v => (Set.ncard_eq_toFinset_card _ (h2 v).1).symm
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
  refine ⟨P, ⟨h6, ⟨fun a F hF q1 q2 q3 => ?_⟩, ⟨fun a F hF q1 q2 q3 q4 => ?_⟩⟩, rfl, hg, fun _ _ => Iff.rfl⟩
  · rw [hsum]; refine h11 a F hF q1 q2 fun d => ⟨(q3 d).trans (by norm_num), ?_⟩
    have e1 := q3 d
    have e2 : a (t (((r ∘ f.symm)^[3]) d)) - a (t (r (((r ∘ f.symm)^[3]) d))) ≤ 6 / 5 := q3 (((r ∘ f.symm)^[3]) d)
    have e3 : t (((r ∘ f.symm)^[3]) d) = t d := T.tail_vrot_iterate 3 d
    rw [e3] at e2
    change a (t d) - a (t (r d)) ≤ 6 / 5 at e1
    linarith
  · rw [hsum]; exact h11 a F hF q1 q2 fun d => ⟨q3 d, q4 d⟩
theorem excess_nat {V D : Type} [DecidableEq V] [DecidableEq D] (P : PlaneTriangulation V D) :
    P.ext.posExcess = ((∑ v ∈ P.ext.coreV, (P.tri.deg v - 6) : ℕ) : ℤ) := by
  change ∑ v ∈ P.ext.coreV, max ((P.tri.deg v : ℤ) - 6) 0 = _
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ => by omega
end ErdosOler.Structure
open Finset in
theorem caseIso : ∀ (V D : Type) (t : D → V) (r f : Equiv.Perm D) (C : Finset V),
 let g := fun v => {d | t d = v}.ncard
 let A := fun x y => ∃ d, t d = x ∧ t (r d) = y
 let m := fun d => t (f (f d))
 ∑ v ∈ C, (g v - 6) = 5 ∧ (∃ v, 6 < g v ∧ ∀ x, 6 < g x → ¬A v x) ∧
 (∀ d, r (r d) = d ∧ r d ≠ d ∧ f (f (f d)) = d ∧ f d ≠ d ∧ t (f d) = t (r d) ∧ t d ≠ t (r d)) ∧
 (∀ v, {d | t d = v}.Finite ∧ 4 ≤ g v ∧ (v ∉ C → g v = 6)) ∧ ∑ v ∈ C, ((g v : ℤ) - 6) = 0 ∧
 (∀ d e, t d = t e → (t (r d) = t (r e) → d = e) ∧ ∃ n : ℕ, (r ∘ f.symm)^[n] d = e) ∧
 (∀ x y w, A x y → A y w → A w x → ∃ d, t d = x ∧ (t (f d) = y ∧ m d = w ∨ t (f d) = w ∧ m d = y)) ∧
 (∀ x y, Relation.ReflTransGen A x y) ∧
 (∀ (a : V → ℝ) (F : Finset D), (∀ d ∈ F, r d ∈ F) → (∀ d, a (t d) + a (t (r d)) - 2 * a (m d) ≤ 2) →
  (∀ d, d ∉ F → a (t d) + a (t (r d)) - a (m d) - a (m (r d)) ≤ 1) →
  (∀ d, a (t d) - a (t (r d)) ≤ 12 / 5 ∧ 2 * a (t d) - a (t (r d)) - a (t (r ((r ∘ f.symm)^[3] d))) ≤ 12 / 5) →
  60 * ∑ v ∈ C, a v * ((g v : ℝ) - 6) < 200 + 15 * (#F : ℝ)) →
 ∃ K M X Y Z W : V,
  [K, X, Y, Z, W].Nodup ∧ (∀ v ∈ [K, X, Y, Z, W], g v = 7) ∧ g M ≤ 6 ∧
 A K M ∧ A M X ∧ A X Y ∧ A Y Z ∧ A Z W ∧ A W X ∧ ¬A X Z ∧ ¬A Y W ∧ (∀ v ∈ [X, Y, Z, W], ¬A K v) ∧
 (∀ v, 6 < g v → v ∈ [K, X, Y, Z, W]) ∧ ∀ v, g v < 6 → A X v ∨ A Z v ∨ A K v := by
  classical
  intro V D t r f C g A m H
  obtain ⟨hx, hi, hs⟩ := H
  obtain ⟨P, S, hC, hd, ha⟩ := ErdosOler.Structure.surf_of_raw t r f C hs
  have hP : P.ext.posExcess = 5 := by
    rw [ErdosOler.Structure.excess_nat P, hC, Finset.sum_congr rfl fun v _ => congrArg (· - 6) (hd v)]
    exact congrArg Nat.cast hx
  have ha' : ∀ x y, P.tri.Adj x y → A x y := fun x y => (ha x y).mp
  have hn : ∀ x y, ¬ P.tri.Adj x y → ¬ A x y := fun x y h k => h ((ha x y).mpr k)
  by_contra no
  refine ErdosOler.Structure.no_five_isolated (P := P) (fun K M X Y Z W q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 => ?_) S hP
    (hi.imp fun v h => ⟨h.1.trans_eq (hd v).symm, fun x hx a => h.2 x (hx.trans_eq (hd x)) (ha' _ _ a)⟩)
  exact no ⟨K, M, X, Y, Z, W, q1, fun v hv => (hd v).symm.trans (q2 v hv), (hd M).symm.trans_le q3, ha' _ _ q4, ha' _ _ q5,
    ha' _ _ q6, ha' _ _ q7, ha' _ _ q8, ha' _ _ q9, hn _ _ q10, hn _ _ q11, fun v hv => hn _ _ (q12 v hv),
    fun v hv => q13 v (lt_of_lt_of_eq hv (hd v).symm),
    fun v hv => (q14 v ((hd v).trans_lt hv)).imp (ha' _ _) (Or.imp (ha' _ _) (ha' _ _))⟩
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := caseIso
