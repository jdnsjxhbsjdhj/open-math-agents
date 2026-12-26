import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
import Mathlib
/-!
# A surface that is the lattice off a finite set, of total curvature zero, is a plane

From drdedge's Claude Code-assisted formalization based on Wang, Yue and Zeng, arXiv:2612.21789v1 (withdrawn).
The plane geometry also uses open-math-agents PR #269695. Prepared with AI assistance (Claude Code).
Used for the step wp-erdos-oler-conjecture.R1.H3.R3.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H2.R1.H1.
-/
namespace ErdosOler.M1
end ErdosOler.M1
namespace ErdosOler.M2
end ErdosOler.M2
namespace ErdosOler.M3
end ErdosOler.M3
namespace ErdosOler.M4
end ErdosOler.M4
namespace ErdosOler.M6Struct
end ErdosOler.M6Struct
namespace ErdosOler.Structure
end ErdosOler.Structure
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
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/269695
-- This file is generated from many modules; comments and unused declarations are removed.
section
namespace ErdosOler.Structure
open scoped BigOperators
def Eig {X : Type*} (σ : Equiv.Perm X) (μ : ℂ) (S : Finset X) : Submodule ℂ (X → ℂ) where
  carrier := {u | (∀ x ∉ S, u x = 0) ∧ ∀ x, u (σ x) = μ * u x}
  add_mem' {u v} hu hv :=
    ⟨fun x hx => by simp [hu.1 x hx, hv.1 x hx], fun x => by simp [hu.2 x, hv.2 x, mul_add]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => by simp⟩
  smul_mem' c u hu :=
    ⟨fun x hx => by simp [hu.1 x hx], fun x => by simp [hu.2 x]; ring⟩
noncomputable def eigProj {Y : Type*} (σ : Equiv.Perm Y) (μ : ℂ) (m : ℕ) :
    (Y → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun u x := (m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x)
  map_add' u v := by
    funext x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
theorem finrank_eig_univ {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Equiv.Perm Y) (μ : ℂ)
    (m : ℕ) (hm : 0 < m) (hper : σ ^ m = 1) (hfree : ∀ x, ∀ i, 0 < i → i < m → (σ ^ i) x ≠ x)
    (hμ : μ ^ m = 1) :
    m * Module.finrank ℂ (Eig σ μ (Finset.univ : Finset Y)) = Fintype.card Y := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hμ0 : μ ≠ 0 := by rintro rfl; rw [zero_pow hm.ne'] at hμ; exact zero_ne_one hμ
  have hproj : LinearMap.IsProj (Eig σ μ (Finset.univ : Finset Y)) (eigProj σ μ m) := by
    constructor
    · intro u
      refine ⟨fun x hx => absurd (Finset.mem_univ x) hx, fun x => ?_⟩
      change (m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) (σ x)) =
        μ * ((m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x))
      have h1 : ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) (σ x)) =
          μ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ (i + 1) * u ((σ ^ (i + 1)) x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ (σ), Equiv.Perm.mul_apply, pow_succ]
        field_simp
      have h2 : ∑ i ∈ Finset.range m, (μ⁻¹) ^ (i + 1) * u ((σ ^ (i + 1)) x) =
          ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x) := by
        have e := Finset.sum_range_succ (fun i => (μ⁻¹) ^ i * u ((σ ^ i) x)) m
        rw [Finset.sum_range_succ'] at e
        simp only [hper, inv_pow, hμ, pow_zero, inv_one] at e
        simp only [inv_pow]
        exact add_right_cancel e
      rw [h1, h2]; ring
    · intro u hu
      have hi : ∀ i x, u ((σ ^ i) x) = μ ^ i * u x := by
        intro i
        induction i with
        | zero => intro x; simp
        | succ i ih => intro x; rw [pow_succ, Equiv.Perm.mul_apply, ih, hu.2, pow_succ]; ring
      funext x
      change (m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x) = u x
      have : ∀ i ∈ Finset.range m, (μ⁻¹) ^ i * u ((σ ^ i) x) = u x := fun i _ => by
        rw [hi, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμ0, one_pow, one_mul]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hm0, one_mul]
  have htr := hproj.trace
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ Y), Matrix.trace] at htr
  have hdiag : ∀ x, (LinearMap.toMatrix (Pi.basisFun ℂ Y) (Pi.basisFun ℂ Y)
      (eigProj σ μ m)).diag x = (m : ℂ)⁻¹ := by
    intro x
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    change (m : ℂ)⁻¹ * ∑ i ∈ Finset.range m, (μ⁻¹) ^ i * (Pi.single x (1 : ℂ) : Y → ℂ) ((σ ^ i) x) = _
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hm)]
    · change (m : ℂ)⁻¹ * ((μ⁻¹) ^ 0 * (Pi.single x (1 : ℂ) : Y → ℂ) x) = _
      rw [Pi.single_eq_same]; simp
    · intro i hi hi0
      rw [Pi.single_eq_of_ne (hfree x i (Nat.pos_of_ne_zero hi0) (Finset.mem_range.mp hi)), mul_zero]
  rw [Finset.sum_congr rfl fun x _ => hdiag x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at htr
  have : ((m * Module.finrank ℂ (Eig σ μ (Finset.univ : Finset Y)) : ℕ) : ℂ) =
      (Fintype.card Y : ℂ) := by
    push_cast
    rw [← htr]; field_simp
  exact_mod_cast this
lemma notMem_of_invariant {X : Type*} [DecidableEq X] {σ : Equiv.Perm X} {S : Finset X}
    (hS : ∀ x ∈ S, σ x ∈ S) {x : X} (hx : x ∉ S) : σ x ∉ S := by
  intro h
  have himg : S.image σ = S :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hS)
      (Finset.card_image_of_injective _ σ.injective).ge
  rw [← himg] at h
  obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h
  exact hx (σ.injective e ▸ hy)
noncomputable def eigEquiv {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (μ : ℂ) (S : Finset X)
    (hS : ∀ x, x ∈ S ↔ σ x ∈ S) :
    Eig σ μ S ≃ₗ[ℂ] Eig (σ.subtypePerm fun x => (hS x).symm) μ (Finset.univ : Finset S) where
  toFun u := ⟨fun x => u.1 x.1, fun x hx => absurd (Finset.mem_univ x) hx, fun x => u.2.2 x.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun x => if h : x ∈ S then v.1 ⟨x, h⟩ else 0, fun x hx => dif_neg hx, fun x => by
    dsimp only
    by_cases h : x ∈ S
    · rw [dif_pos h, dif_pos ((hS x).mp h)]; exact v.2.2 ⟨x, h⟩
    · rw [dif_neg h, dif_neg fun h' => h ((hS x).mpr h'), mul_zero]⟩
  left_inv u := by
    apply Subtype.ext; funext x
    change (if h : x ∈ S then u.1 x else 0) = u.1 x
    split_ifs with h
    · rfl
    · exact (u.2.1 x h).symm
  right_inv v := by
    apply Subtype.ext; funext x
    exact dif_pos x.2
theorem finrank_eig {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (μ : ℂ) (S : Finset X)
    (hS : ∀ x ∈ S, σ x ∈ S) (m : ℕ) (hm : 0 < m) (hper : ∀ x ∈ S, (σ ^[m]) x = x)
    (hfree : ∀ x ∈ S, ∀ i, 0 < i → i < m → (σ ^[i]) x ≠ x) (hμ : μ ^ m = 1) :
    m * Module.finrank ℂ (Eig σ μ S) = S.card := by
  have hS' : ∀ x, x ∈ S ↔ σ x ∈ S :=
    fun x => ⟨hS x, fun h => by_contra fun hx => notMem_of_invariant hS hx h⟩
  have hpow : ∀ (i : ℕ) (x : S),
      (((σ.subtypePerm fun x => (hS' x).symm) ^ i) x).1 = (σ ^[i]) x.1 := by
    intro i
    induction i with
    | zero => intro x; rfl
    | succ i ih => intro x; rw [pow_succ, Equiv.Perm.mul_apply, ih]; rfl
  rw [(eigEquiv σ μ S hS').finrank_eq, finrank_eig_univ _ μ m hm ?_ ?_ hμ, Fintype.card_coe]
  · ext x
    rw [hpow]; exact hper x.1 x.2
  · intro x i h0 h1 h
    exact hfree x.1 x.2 i h0 h1 (by rw [← hpow, h])
instance {X : Type*} [DecidableEq X] (σ : Equiv.Perm X) (μ : ℂ) (S : Finset X) :
    FiniteDimensional ℂ (Eig σ μ S) := by
  let f : Eig σ μ S →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun u x => u.1 x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective f fun u v h => Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ S
  · exact congrFun h ⟨x, hx⟩
  · rw [u.2.1 x hx, v.2.1 x hx]
end ErdosOler.Structure
end
section
end
section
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
lemma fnext_sq_ne (d : D) : T.fnext (T.fnext d) ≠ d := by
  intro h
  have := congrArg T.fnext h
  rw [T.fnext_cube] at this
  exact T.fnext_ne d this.symm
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
noncomputable def defect (v : V) : ℤ := (T.deg v : ℤ) - 6
def Adj (u v : V) : Prop := ∃ d : D, T.tail d = u ∧ T.head d = v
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
namespace ErdosOler.M3
open scoped BigOperators
def H (x : ℝ) : ℝ := 15 * min (x - 1) 1
end ErdosOler.M3
end
section
namespace ErdosOler.M2
open scoped BigOperators
open ErdosOler.M4
private lemma stdFnext_cube (p : Eisenstein × ZMod 6) :
    stdFnext (stdFnext (stdFnext p)) = p := stdLattice.fnext_cube p
private lemma stdRev_rev (p : Eisenstein × ZMod 6) :
    stdRev (stdRev p) = p := stdLattice.rev_rev p
private def sh : ZMod 6 → ℤ × ℤ := ![(0, 0), (1, 0), (1, 0), (1, 1), (0, 1), (0, 1)]
private def par : ZMod 6 → ℕ := ![0, 1, 0, 1, 0, 1]
private lemma sh_nonneg :
    ∀ d : ZMod 6, 0 ≤ (sh d).1 ∧ 0 ≤ (sh d).2 ∧ (sh d).1 ≤ 1 ∧ (sh d).2 ≤ 1 := by decide
private lemma zmod6_cases : ∀ d : ZMod 6,
    d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by decide
private lemma isStd_iff (R : ℕ) (a b : ℤ) (d : ZMod 6) :
    isStdTriangleDart R (⟨a, b⟩, d) ↔
      (sh d).1 ≤ a ∧ (sh d).2 ≤ b ∧ a - (sh d).1 + (b - (sh d).2) < (R : ℤ) - par d := by
  rcases zmod6_cases d with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [isStdTriangleDart, sh, par] <;> omega
def stdTriangleDarts (R : ℕ) : Finset (Eisenstein × ZMod 6) :=
  let coords := (Finset.range (R + 1)).product (Finset.range (R + 1))
  let pts := coords.image (fun ab : ℕ × ℕ => Eisenstein.mk (ab.1 : ℤ) (ab.2 : ℤ))
  (pts.product (Finset.univ : Finset (ZMod 6))).filter (fun p => isStdTriangleDart R p)
lemma mem_stdTriangleDarts {R : ℕ} {p : Eisenstein × ZMod 6} :
    p ∈ stdTriangleDarts R ↔ isStdTriangleDart R p := by
  refine ⟨fun hp => (Finset.mem_filter.mp hp).2, fun hp => ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩, hp⟩
  rcases p with ⟨⟨a, b⟩, d⟩
  rw [isStd_iff] at hp
  have := sh_nonneg d
  refine Finset.mem_image.mpr ⟨(a.toNat, b.toNat),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
  apply Eisenstein.ext <;> dsimp <;> omega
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
lemma gluedRev_ne (x : P.GluedD) : P.gluedRev x ≠ x := by
  cases x with
  | inl d =>
    change P.gluedRevFun (Sum.inl d) ≠ Sum.inl d
    dsimp [gluedRevFun]
    split_ifs with h
    · exact not_false
    · intro heq
      have := Sum.inl.inj heq
      exact P.intRev_ne ⟨d, h⟩ (Subtype.ext this)
  | inr p =>
    change P.gluedRevFun (Sum.inr p) ≠ Sum.inr p
    dsimp [gluedRevFun]
    split_ifs with h
    · exact not_false
    · intro heq
      have := congrArg Subtype.val (Sum.inr.inj heq)
      exact stdLattice.rev_ne p.1 this
lemma gluedTail_fnext (x : P.GluedD) : P.gluedTail (P.gluedFnext x) = P.gluedTail (P.gluedRev x) := by
  cases x with
  | inl d =>
    change P.embedV (P.tail (P.fnext d)) = P.gluedTail (P.gluedRevFun (Sum.inl d))
    dsimp [gluedRevFun]
    split_ifs with h
    · dsimp [gluedTail, embedV]
      have hh := P.seam_head ⟨d, h⟩
      split
      · rename_i hnone; rw [hh] at hnone; cases hnone
      · rename_i z hsome; rw [hh] at hsome
        exact congrArg Sum.inr (Subtype.ext (Option.some.inj hsome).symm)
    · dsimp [gluedTail]
      exact congrArg P.embedV (P.tail_fnext_int ⟨d, h⟩)
  | inr p =>
    change Sum.inr ⟨(stdFnext p.1).1, _⟩ = P.gluedTail (P.gluedRevFun (Sum.inr p))
    dsimp [gluedRevFun]
    split_ifs with h
    · dsimp [gluedTail, embedV]
      set q : { p // p ∈ P.patchDarts ∧ stdRev p ∉ P.patchDarts } :=
        ⟨stdRev p.1, h, by simpa [stdRev_rev] using p.2⟩
      have ht := P.seam_tail (P.seamEquiv.symm q)
      rw [Equiv.apply_symm_apply] at ht
      split
      · rename_i hnone; rw [ht] at hnone; cases hnone
      · rename_i z hsome
        rw [ht] at hsome
        have hz : z = (stdRev p.1).1 := (Option.some.inj hsome).symm
        apply congrArg Sum.inr; apply Subtype.ext
        exact hz.symm
    · apply congrArg Sum.inr; apply Subtype.ext; rfl
lemma gluedFiber_finite (v : P.GluedV) : { x : P.GluedD | P.gluedTail x = v }.Finite := by
  have h1 : (Set.range (Sum.inl : D_phys → P.GluedD)).Finite := Set.finite_range _
  cases v with
  | inl vi =>
    refine h1.subset ?_
    intro x hx
    cases x with
    | inl d => exact ⟨d, rfl⟩
    | inr p => simp [gluedTail] at hx
  | inr z =>
    have hstd_sub : { p : { p : Eisenstein × ZMod 6 // p ∉ P.patchDarts } | p.1.1 = z.1 }.Finite :=
      (stdLattice.fiber_finite z.1).preimage (fun _ _ _ _ h => Subtype.ext h)
    have h2 : (Sum.inr '' { p : { p : Eisenstein × ZMod 6 // p ∉ P.patchDarts } | p.1.1 = z.1 } :
        Set P.GluedD).Finite := hstd_sub.image Sum.inr
    refine (h1.union h2).subset ?_
    intro x hx
    cases x with
    | inl d => exact Or.inl ⟨d, rfl⟩
    | inr p => exact Or.inr ⟨p, congrArg Subtype.val (Sum.inr.inj hx), rfl⟩
def gluedTriangulation
    (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
      ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂) :
    DartTriangulation P.GluedV P.GluedD where
  tail := P.gluedTail
  rev := P.gluedRev
  fnext := P.gluedFnext
  rev_rev := P.gluedRevFun_invol
  rev_ne := P.gluedRev_ne
  fnext_cube x := by
    cases x with
    | inl d => exact congrArg Sum.inl (P.fnext_cube d)
    | inr p => apply congrArg Sum.inr; apply Subtype.ext; exact stdLattice.fnext_cube p.1
  fnext_ne x := by
    cases x with
    | inl d => intro h; exact P.fnext_ne d (Sum.inl.inj h)
    | inr p => intro h; exact stdLattice.fnext_ne p.1 (congrArg Subtype.val (Sum.inr.inj h))
  tail_fnext := P.gluedTail_fnext
  fiber_finite := P.gluedFiber_finite
  vrot_transitive := hvrot
  nonempty_fiber v := by
    cases v with
    | inl vi =>
      rcases P.nonempty_int_fiber vi.1 vi.2 with ⟨d, hd⟩
      refine ⟨Sum.inl d, ?_⟩
      change P.embedV (P.tail d) = Sum.inl vi
      rw [hd]; dsimp [embedV]
      split
      · rename_i h; apply congrArg Sum.inl; exact Subtype.ext rfl
      · rename_i z h; rw [vi.2] at h; cases h
    | inr z =>
      rcases z.2 with ⟨dir, hdir⟩
      exact ⟨Sum.inr ⟨(z.1, dir), hdir⟩, rfl⟩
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
lemma dir_cases (k : ZMod 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  revert k; decide
def vec6 (a₀ a₁ a₂ a₃ a₄ a₅ : ℤ) (k : ZMod 6) : ℤ := (![a₀, a₁, a₂, a₃, a₄, a₅] : Fin 6 → ℤ) k
noncomputable def rect (al ah bl bh : ZMod 6 → ℤ) : Finset LDart :=
  ((Finset.univ : Finset (ZMod 6)).sigma fun k =>
    Finset.Icc (al k) (ah k) ×ˢ Finset.Icc (bl k) (bh k)).image fun s => (⟨s.2.1, s.2.2⟩, s.1)
lemma mem_rect {al ah bl bh : ZMod 6 → ℤ} {a b : ℤ} {k : ZMod 6} :
    ((⟨a, b⟩, k) : LDart) ∈ rect al ah bl bh ↔ (al k ≤ a ∧ a ≤ ah k) ∧ (bl k ≤ b ∧ b ≤ bh k) := by
  unfold rect
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k', a', b'⟩, h, e⟩
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (a' = a ∧ b' = b) ∧ k' = k := by simpa using e
    simpa using h
  · intro h
    exact ⟨⟨k, a, b⟩, by simpa using h, rfl⟩
lemma card_rect (al ah bl bh : ZMod 6 → ℤ) : (rect al ah bl bh).card =
    ∑ k, (ah k + 1 - al k).toNat * (bh k + 1 - bl k).toNat := by
  unfold rect
  rw [Finset.card_image_of_injective, Finset.card_sigma]
  · simp
  · rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (a = a' ∧ b = b') ∧ k = k' := by simpa using e
    rfl
noncomputable def boxM (R : ℕ) : Finset LDart := rect (vec6 (-(R : ℤ) - 1) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ) - 1) (-(R : ℤ) - 1)) (vec6 R (R + 1) (R + 1) (R + 1) R R) (vec6 (-(R : ℤ) - 1) (-(R : ℤ) - 1) (-(R : ℤ) - 1) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ))) (vec6 R R R (R + 1) (R + 1) (R + 1))
noncomputable def boxI (R : ℕ) : Finset LDart := rect (vec6 (-(R : ℤ) - 1) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ) - 1)) (vec6 R R (R + 1) (R + 1) R R) (vec6 (-(R : ℤ)) (-(R : ℤ) - 1) (-(R : ℤ) - 1) (-(R : ℤ)) (-(R : ℤ)) (-(R : ℤ))) (vec6 R R R R (R + 1) (R + 1))
noncomputable def boxN (R : ℕ) : Finset LDart :=
  rect (fun _ => -(R : ℤ)) (fun _ => R) (fun _ => -(R : ℤ)) (fun _ => R)
lemma boxM_card (R : ℕ) : (boxM R).card = 6 * (2 * R + 2) ^ 2 := by
  unfold boxM
  rw [card_rect]
  change ∑ k : Fin 6, _ = _
  simp only [Fin.sum_univ_six]
  change ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat = _
  rw [show ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat = 2 * R + 2 by omega,
    show ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat = 2 * R + 2 by omega]
  ring
lemma boxI_card (R : ℕ) : (boxI R).card = 4 * (2 * R + 2) * (2 * R + 1) + 2 * (2 * R + 2) ^ 2 := by
  unfold boxI
  rw [card_rect]
  change ∑ k : Fin 6, _ = _
  simp only [Fin.sum_univ_six]
  change ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat +
    ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - -(R : ℤ)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat +
    ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat * ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat = _
  rw [show ((R : ℤ) + 1 - (-(R : ℤ) - 1)).toNat = 2 * R + 2 by omega,
    show ((R : ℤ) + 1 + 1 - -(R : ℤ)).toNat = 2 * R + 2 by omega,
    show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
  ring
lemma boxN_card (R : ℕ) : (boxN R).card = 6 * (2 * R + 1) ^ 2 := by
  unfold boxN
  rw [card_rect]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [show ((R : ℤ) + 1 - -(R : ℤ)).toNat = 2 * R + 1 by omega]
  ring
lemma mem_boxN {R : ℕ} {a b : ℤ} {k : ZMod 6} :
    ((⟨a, b⟩, k) : LDart) ∈ boxN R ↔ (-(R : ℤ) ≤ a ∧ a ≤ R) ∧ (-(R : ℤ) ≤ b ∧ b ≤ R) := mem_rect
lemma boxM_dir0 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 0) : LDart) ∈ boxM R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxM_dir1 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 1) : LDart) ∈ boxM R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxM_dir2 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 2) : LDart) ∈ boxM R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxM_dir3 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 3) : LDart) ∈ boxM R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma boxM_dir4 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 4) : LDart) ∈ boxM R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma boxM_dir5 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 5) : LDart) ∈ boxM R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma boxI_dir0 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 0) : LDart) ∈ boxI R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxI_dir1 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 1) : LDart) ∈ boxI R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxI_dir2 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 2) : LDart) ∈ boxI R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxI_dir3 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 3) : LDart) ∈ boxI R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ)) := mem_rect
lemma boxI_dir4 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 4) : LDart) ∈ boxI R ↔
    (-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma boxI_dir5 {R : ℕ} {a b : ℤ} : ((⟨a, b⟩, 5) : LDart) ∈ boxI R ↔
    (-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1) := mem_rect
lemma mem_boxI_iff {R : ℕ} (p : LDart) : p ∈ boxI R ↔ p ∈ boxM R ∧ stdRev p ∈ boxM R := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  change _ ↔ _ ∧ ((⟨a + (Eisenstein.rot k).re, b + (Eisenstein.rot k).im⟩, k + 3) : LDart) ∈ boxM R
  unfold boxI boxM
  rw [mem_rect, mem_rect, mem_rect]
  rcases dir_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ))) ↔ ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ∧ ((-(R : ℤ) ≤ (a + 1) ∧ (a + 1) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ (b + 0) ∧ (b + 0) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ↔ ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ∧ ((-(R : ℤ) - 1 ≤ (a + 0) ∧ (a + 0) ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ (b + 1) ∧ (b + 1) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ↔ ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) ∧ ((-(R : ℤ) - 1 ≤ (a + -1) ∧ (a + -1) ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ (b + 1) ∧ (b + 1) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ))) ↔ ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ∧ ((-(R : ℤ) - 1 ≤ (a + -1) ∧ (a + -1) ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ (b + 0) ∧ (b + 0) ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ↔ ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ∧ ((-(R : ℤ) ≤ (a + 0) ∧ (a + 0) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ (b + -1) ∧ (b + -1) ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ↔ ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) ∧ ((-(R : ℤ) ≤ (a + 1) ∧ (a + 1) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ (b + -1) ∧ (b + -1) ≤ (R : ℤ)))
    omega
lemma boxM_fnext {R : ℕ} (p : LDart) (h : p ∈ boxM R) : stdFnext p ∈ boxM R := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  change ((⟨a + (Eisenstein.rot k).re, b + (Eisenstein.rot k).im⟩, k + 2) : LDart) ∈ boxM R
  unfold boxM at h ⊢
  rw [mem_rect] at h ⊢
  rcases dir_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) at h
    change ((-(R : ℤ) ≤ (a + 1) ∧ (a + 1) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ (b + 0) ∧ (b + 0) ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) at h
    change ((-(R : ℤ) ≤ (a + 0) ∧ (a + 0) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ (b + 1) ∧ (b + 1) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ))) at h
    change ((-(R : ℤ) - 1 ≤ (a + -1) ∧ (a + -1) ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ (b + 1) ∧ (b + 1) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) at h
    change ((-(R : ℤ) - 1 ≤ (a + -1) ∧ (a + -1) ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ (b + 0) ∧ (b + 0) ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) at h
    change ((-(R : ℤ) - 1 ≤ (a + 0) ∧ (a + 0) ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ (b + -1) ∧ (b + -1) ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1)) at h
    change ((-(R : ℤ) ≤ (a + 1) ∧ (a + 1) ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ (b + -1) ∧ (b + -1) ≤ (R : ℤ)))
    omega
lemma boxN_sub_boxI {R : ℕ} (p : LDart) (h : p ∈ boxN R) : p ∈ boxI R := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  rw [mem_boxN] at h
  unfold boxI
  rw [mem_rect]
  rcases dir_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) - 1 ≤ b ∧ b ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ) + 1) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ)))
    omega
  · change ((-(R : ℤ) ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1))
    omega
  · change ((-(R : ℤ) - 1 ≤ a ∧ a ≤ (R : ℤ)) ∧ (-(R : ℤ) ≤ b ∧ b ≤ (R : ℤ) + 1))
    omega
lemma stdRev_stdRev (p : LDart) : stdRev (stdRev p) = p := stdLattice.rev_rev p
lemma boxI_rev {R : ℕ} {p : LDart} (h : p ∈ boxI R) : stdRev p ∈ boxI R := by
  rw [mem_boxI_iff] at h ⊢
  rw [stdRev_stdRev]; exact h.symm
lemma stdTriangle_sub_boxN {R : ℕ} (p : LDart) (h : p ∈ stdTriangleDarts R) : p ∈ boxN R := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  rw [mem_stdTriangleDarts] at h
  rw [mem_boxN]
  unfold isStdTriangleDart at h
  dsimp only at h
  split_ifs at h <;> omega
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
def liftD (S : Finset LDart) : Finset P.GluedD :=
  Finset.univ.image Sum.inl ∪
    ((S \ P.patchDarts).attach.image fun p => Sum.inr ⟨p.1, (Finset.mem_sdiff.mp p.2).2⟩)
variable {P}
lemma inl_mem_liftD {S : Finset LDart} (d : D_phys) : (Sum.inl d : P.GluedD) ∈ liftD P S :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
lemma inr_mem_liftD {S : Finset LDart} {p : LDart} (h : p ∉ P.patchDarts) :
    (Sum.inr ⟨p, h⟩ : P.GluedD) ∈ liftD P S ↔ p ∈ S := by
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with h1 | h1
    · obtain ⟨_, _, e⟩ := Finset.mem_image.mp h1; cases e
    · obtain ⟨q, _, e⟩ := Finset.mem_image.mp h1
      have : q.1 = p := congrArg Subtype.val (Sum.inr.inj e)
      exact this ▸ (Finset.mem_sdiff.mp q.2).1
  · intro hp
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨p, Finset.mem_sdiff.mpr ⟨hp, h⟩⟩, Finset.mem_attach _ _, rfl⟩)
lemma liftD_card {S : Finset LDart} (hS : P.patchDarts ⊆ S) : (liftD P S).card + 6 = S.card := by
  have hdisj : Disjoint (Finset.univ.image (Sum.inl : D_phys → P.GluedD))
      ((S \ P.patchDarts).attach.image fun p => Sum.inr ⟨p.1, (Finset.mem_sdiff.mp p.2).2⟩) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    cases h
  rw [liftD, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
    Finset.card_image_of_injective, Finset.card_attach, Finset.card_sdiff_of_subset hS]
  · have := P.dart_deficit
    have := Finset.card_le_card hS
    omega
  · intro a b h
    have h' := Sum.inr.inj h
    exact Subtype.ext (congrArg (fun x => x.1) h')
lemma patch_boxN : P.patchDarts ⊆ boxN P.threshold := fun p hp =>
  stdTriangle_sub_boxN p (P.patch_sub_stdTriangle _ le_rfl hp)
lemma patch_boxI : P.patchDarts ⊆ boxI P.threshold := fun p hp =>
  boxN_sub_boxI p (patch_boxN hp)
lemma patch_boxM : P.patchDarts ⊆ boxM P.threshold := fun p hp =>
  ((mem_boxI_iff p).mp (patch_boxI hp)).1
lemma gluedRev_inr {p : LDart} (h : p ∉ P.patchDarts) (h' : stdRev p ∉ P.patchDarts) :
    P.gluedRev (Sum.inr ⟨p, h⟩) = Sum.inr ⟨stdRev p, h'⟩ := dif_neg h'
lemma gluedRev_inr_patch {p : LDart} (h : p ∉ P.patchDarts) (h' : stdRev p ∈ P.patchDarts) :
    ∃ d, P.gluedRev (Sum.inr ⟨p, h⟩) = Sum.inl d := ⟨_, dif_pos h'⟩
lemma rev_inl_mem (d : D_phys) : P.gluedRev (Sum.inl d) ∈ liftD P (boxI P.threshold) := by
  rcases e : P.gluedRev (Sum.inl d) with d' | ⟨p, hp⟩
  · exact inl_mem_liftD d'
  · rw [inr_mem_liftD]
    have h1 : P.gluedRev (Sum.inr ⟨p, hp⟩) = Sum.inl d := by
      rw [← e]; exact P.gluedRevFun_invol (Sum.inl d)
    by_cases h : stdRev p ∈ P.patchDarts
    · have := boxI_rev (patch_boxI h)
      rwa [stdRev_stdRev] at this
    · rw [gluedRev_inr hp h] at h1; cases h1
lemma mem_liftI_iff (d : P.GluedD) : d ∈ liftD P (boxI P.threshold) ↔
    d ∈ liftD P (boxM P.threshold) ∧ P.gluedRev d ∈ liftD P (boxM P.threshold) := by
  have hsub : ∀ x : P.GluedD, x ∈ liftD P (boxI P.threshold) → x ∈ liftD P (boxM P.threshold) := by
    rintro (x | ⟨p, hp⟩) hx
    · exact inl_mem_liftD x
    · rw [inr_mem_liftD] at hx ⊢; exact ((mem_boxI_iff p).mp hx).1
  rcases d with d | ⟨p, hp⟩
  · exact ⟨fun _ => ⟨inl_mem_liftD d, hsub _ (rev_inl_mem d)⟩, fun _ => inl_mem_liftD d⟩
  · rw [inr_mem_liftD, inr_mem_liftD, mem_boxI_iff]
    refine and_congr_right fun _ => ?_
    by_cases h : stdRev p ∈ P.patchDarts
    · obtain ⟨e, he⟩ := gluedRev_inr_patch hp h
      rw [he]
      exact ⟨fun _ => inl_mem_liftD e, fun _ => patch_boxM h⟩
    · rw [gluedRev_inr hp h, inr_mem_liftD]
variable (P) (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
lemma liftM_fnext (d : P.GluedD) (h : d ∈ liftD P (boxM P.threshold)) :
    P.gluedFnext d ∈ liftD P (boxM P.threshold) := by
  rcases d with d | ⟨p, hp⟩
  · exact inl_mem_liftD _
  · rw [inr_mem_liftD] at h
    exact (inr_mem_liftD _).mpr (boxM_fnext p h)
end Glued
end ErdosOler.Structure
end
section
namespace ErdosOler.Structure
open scoped BigOperators
open ErdosOler.M2 ErdosOler.M4
def IsConnected {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ u v, Relation.ReflTransGen T.Adj u v
lemma IsConnected.all_darts {V D : Type*} {T : DartTriangulation V D} (hc : IsConnected T)
    {Q : D → Prop} (hv : ∀ d, Q d → Q (T.vrot d)) (hr : ∀ d, Q d → Q (T.rev d)) {d₀ : D}
    (h₀ : Q d₀) (d : D) : Q d := by
  have hall : ∀ d, Q d → ∀ e, T.tail e = T.tail d → Q e := by
    intro d hd e he
    obtain ⟨n, hn⟩ := T.vrot_transitive d e he.symm
    have : ∀ n : ℕ, Q ((T.vrot ^[n]) d) := by
      intro n
      induction n with
      | zero => exact hd
      | succ n ih => rw [Function.iterate_succ_apply']; exact hv _ ih
    exact hn ▸ this n
  have : ∀ v, Relation.ReflTransGen T.Adj (T.tail d₀) v → ∀ e, T.tail e = v → Q e := by
    intro v h
    induction h with
    | refl => exact hall d₀ h₀
    | tail _ hadj ih =>
      obtain ⟨x, hx1, hx2⟩ := hadj
      intro e he
      exact hall _ (hr x (ih x hx1)) e (he.trans hx2.symm)
  exact this _ (hc _ _) d rfl
noncomputable def ind {D : Type*} [DecidableEq D] (d x : D) : ℂ := if x = d then 1 else 0
lemma boxN_dir {R : ℕ} {z : Eisenstein} {k k' : ZMod 6} (h : ((z, k) : LDart) ∈ boxN R) :
    ((z, k') : LDart) ∈ boxN R := by
  obtain ⟨a, b⟩ := z
  rw [mem_boxN] at h ⊢; exact h
structure RingRel (R : ℕ) (Q : LDart → Prop) : Prop where
  fnext : ∀ p, Q p ↔ Q (stdFnext p)
  rev : ∀ p, p ∉ boxN R → p ∈ boxI R → (Q (stdRev p) ↔ Q p)
variable {R : ℕ} {Q : LDart → Prop}
lemma rq_head (hQ : RingRel R Q) {z z' : Eisenstein} {k l : ZMod 6}
    (hz : z' = z + Eisenstein.rot k) (hl : l = k + 2)
    (_ : ((z', 0) : LDart) ∉ boxN R) : Q (z, k) ↔ Q (z', l) := by
  subst hz hl
  exact hQ.fnext (z, k)
lemma rq_rot (hQ : RingRel R Q) {z : Eisenstein} {k l : ZMod 6} (hl : l = k + 1)
    (hf : ((z, 0) : LDart) ∉ boxN R) (hI : ((z, l) : LDart) ∈ boxI R) :
    Q (z, l) ↔ Q (z, k) := by
  subst hl
  have hs : stdFnext (stdRev (z, k + 1)) = (z, k) := by
    have h1 : stdRev (stdFnext.symm (z, k)) = (z, k + 1) := stdVrot_eq (z, k)
    rw [← h1, stdRev_stdRev, Equiv.apply_symm_apply]
  have h2 := hQ.fnext (stdRev (z, k + 1))
  rw [hs] at h2
  rw [← h2]
  exact (hQ.rev _ (fun h => hf (boxN_dir h)) hI).symm
lemma rq_side (hQ : RingRel R Q) {z z' : Eisenstein} {k k₁ k₂ : ZMod 6}
    (hz : z' = z + Eisenstein.rot k) (h₁ : k₁ = k + 1) (h₂ : k₂ = k + 2)
    (hf : ((z', 0) : LDart) ∉ boxN R) (hI₁ : ((z', k₁) : LDart) ∈ boxI R)
    (hI₂ : ((z', k₂) : LDart) ∈ boxI R) : Q (z, k) ↔ Q (z', k) :=
  (rq_head hQ hz h₂ hf).trans
    ((rq_rot hQ (by rw [h₁, h₂]; ring) hf hI₂).trans (rq_rot hQ h₁ hf hI₁))
lemma eis {a b a' b' x y : ℤ} {k : ZMod 6} (h : Eisenstein.rot k = ⟨x, y⟩) (h₁ : a' = a + x)
    (h₂ : b' = b + y) : (⟨a', b'⟩ : Eisenstein) = ⟨a, b⟩ + Eisenstein.rot k := by
  rw [h, h₁, h₂]; rfl
lemma ring_link (hQ : RingRel R Q) (p : LDart) (hp : p ∈ boxM R) (hI : p ∉ boxI R) :
    Q p ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0) := by
  have far : ∀ a b : ℤ, (a < -(R : ℤ) ∨ (R : ℤ) < a ∨ b < -(R : ℤ) ∨ (R : ℤ) < b) →
      (((⟨a, b⟩ : Eisenstein), 0) : LDart) ∉ boxN R := fun a b h h' => by
    rw [mem_boxN] at h'; omega
  have bot : ∀ (n : ℕ) (a : ℤ), n ≤ 2 * R + 1 → a = -(R : ℤ) - 1 + n →
      (Q (⟨a, -(R : ℤ) - 1⟩, 0) ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)) := by
    intro n
    induction n with
    | zero => rintro a - rfl; simp
    | succ n ih =>
      rintro a hn ha
      rw [← ih (a - 1) (by omega) (by omega)]
      exact Iff.symm (rq_side hQ (k₁ := 1) (k₂ := 2) (eis (x := 1) (y := 0) rfl (by omega) (by omega))
        rfl rfl (far _ _ (by omega)) (boxI_dir1.mpr (by omega)) (boxI_dir2.mpr (by omega)))
  have right : ∀ (n : ℕ) (b : ℤ), n ≤ 2 * R + 1 → b = -(R : ℤ) - 1 + n →
      (Q (⟨R + 1, b⟩, 1) ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)) := by
    intro n
    induction n with
    | zero =>
      rintro b - hb
      rw [← bot (2 * R + 1) R (by omega) (by omega)]
      exact ((rq_head hQ (l := 2) (eis (x := 1) (y := 0) rfl (by omega) (by omega)) rfl
        (far _ _ (by omega))).trans
        (rq_rot hQ rfl (far _ _ (by omega)) (boxI_dir2.mpr (by omega)))).symm
    | succ n ih =>
      rintro b hn hb
      rw [← ih (b - 1) (by omega) (by omega)]
      exact Iff.symm (rq_side hQ (k₁ := 2) (k₂ := 3) (eis (x := 0) (y := 1) rfl (by omega) (by omega))
        rfl rfl (far _ _ (by omega)) (boxI_dir2.mpr (by omega)) (boxI_dir3.mpr (by omega)))
  have top : ∀ (n : ℕ) (a : ℤ), n ≤ 2 * R + 1 → a = R + 1 - n →
      (Q (⟨a, R + 1⟩, 3) ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)) := by
    intro n
    induction n with
    | zero =>
      rintro a - ha
      rw [← right (2 * R + 1) R (by omega) (by omega)]
      exact (rq_head hQ (k := 1) (l := 3) (eis (x := 0) (y := 1) rfl (by omega) (by omega)) rfl
        (far _ _ (by omega))).symm
    | succ n ih =>
      rintro a hn ha
      rw [← ih (a + 1) (by omega) (by omega)]
      exact Iff.symm (rq_side hQ (k₁ := 4) (k₂ := 5) (eis (x := -1) (y := 0) rfl (by omega) (by omega))
        rfl rfl (far _ _ (by omega)) (boxI_dir4.mpr (by omega)) (boxI_dir5.mpr (by omega)))
  have left : ∀ (n : ℕ) (b : ℤ), n ≤ 2 * R + 1 → b = R + 1 - n →
      (Q (⟨-(R : ℤ) - 1, b⟩, 4) ↔ Q (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)) := by
    intro n
    induction n with
    | zero =>
      rintro b - hb
      rw [← top (2 * R + 1) (-(R : ℤ)) (by omega) (by omega)]
      exact ((rq_head hQ (l := 5) (eis (x := -1) (y := 0) rfl (by omega) (by omega)) rfl
        (far _ _ (by omega))).trans
        (rq_rot hQ rfl (far _ _ (by omega)) (boxI_dir5.mpr (by omega)))).symm
    | succ n ih =>
      rintro b hn hb
      rw [← ih (b + 1) (by omega) (by omega)]
      exact Iff.symm (rq_side hQ (k₁ := 5) (k₂ := 0) (eis (x := 0) (y := -1) rfl (by omega) (by omega))
        rfl rfl (far _ _ (by omega)) (boxI_dir5.mpr (by omega)) (boxI_dir0.mpr (by omega)))
  obtain ⟨⟨a, b⟩, k⟩ := p
  rcases dir_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [boxM_dir0] at hp; rw [boxI_dir0] at hI
    obtain rfl : b = -(R : ℤ) - 1 := by omega
    exact bot (a + R + 1).toNat a (by omega) (by omega)
  · rw [boxM_dir1] at hp; rw [boxI_dir1] at hI
    obtain rfl : a = R + 1 := by omega
    exact right (b + R + 1).toNat b (by omega) (by omega)
  · rw [boxM_dir2] at hp; rw [boxI_dir2] at hI; omega
  · rw [boxM_dir3] at hp; rw [boxI_dir3] at hI
    obtain rfl : b = R + 1 := by omega
    exact top (R + 1 - a).toNat a (by omega) (by omega)
  · rw [boxM_dir4] at hp; rw [boxI_dir4] at hI
    obtain rfl : a = -(R : ℤ) - 1 := by omega
    exact left (R + 1 - b).toNat b (by omega) (by omega)
  · rw [boxM_dir5] at hp; rw [boxI_dir5] at hI; omega
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  {P : PhysicalDisk V_phys D_phys}
lemma far_patch {z : Eisenstein} {k : ZMod 6} (h : ((z, k) : LDart) ∉ boxN P.threshold)
    (k' : ZMod 6) : ((z, k') : LDart) ∉ P.patchDarts := fun h' => h (boxN_dir (patch_boxN h'))
lemma stdRev_far {p : LDart} (h : p ∉ boxN P.threshold) : stdRev p ∉ P.patchDarts := by
  obtain ⟨z, k⟩ := p
  intro hp
  have h1 : stdFnext (stdRev (z, k)) = (z, k - 1) := by
    have h1 : stdRev (stdFnext.symm (z, k - 1)) = (z, k - 1 + 1) := stdVrot_eq (z, k - 1)
    rw [sub_add_cancel] at h1
    rw [← h1, stdRev_stdRev, Equiv.apply_symm_apply]
  have h2 := P.patch_fnext _ hp
  rw [h1] at h2
  exact far_patch h _ h2
lemma liftN_sub (d : P.GluedD) (h : d ∈ liftD P (boxN P.threshold)) :
    d ∈ liftD P (boxI P.threshold) := by
  rcases d with d | ⟨p, hp⟩
  · exact inl_mem_liftD d
  · rw [inr_mem_liftD] at h ⊢; exact boxN_sub_boxI p h
lemma liftI_rev (d : P.GluedD) (h : d ∈ liftD P (boxI P.threshold)) :
    P.gluedRev d ∈ liftD P (boxI P.threshold) := by
  rw [mem_liftI_iff] at h ⊢
  exact ⟨h.2, by rw [show P.gluedRev (P.gluedRev d) = d from P.gluedRevFun_invol d]; exact h.1⟩
variable (P) (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
lemma vrot_inr {z : Eisenstein} {k : ZMod 6} (h : ((z, k) : LDart) ∉ P.patchDarts)
    (h' : ((z, k + 1) : LDart) ∉ P.patchDarts) :
    ((PhysicalDisk.gluedTriangulation P hvrot)).vrot (Sum.inr ⟨(z, k), h⟩) = Sum.inr ⟨(z, k + 1), h'⟩ := by
  apply ((PhysicalDisk.gluedTriangulation P hvrot)).rev.injective
  have hs : stdRev (z, k + 1) = stdFnext (stdFnext (z, k)) := by
    have h1 : stdRev (stdFnext.symm (z, k)) = (z, k + 1) := stdVrot_eq (z, k)
    rw [← h1, stdRev_stdRev]
    exact stdLattice.fnext_symm_eq (z, k)
  have hn : stdRev (z, k + 1) ∉ P.patchDarts := fun hp => h (by
    have := P.patch_fnext _ hp
    rwa [hs, show stdFnext (stdFnext (stdFnext (z, k))) = (z, k) from
      stdLattice.fnext_cube (z, k)] at this)
  have h1 : ((PhysicalDisk.gluedTriangulation P hvrot)).rev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot (Sum.inr ⟨(z, k), h⟩)) =
      ((PhysicalDisk.gluedTriangulation P hvrot)).fnext (((PhysicalDisk.gluedTriangulation P hvrot)).fnext (Sum.inr ⟨(z, k), h⟩)) := by
    rw [DartTriangulation.vrot_apply, ((PhysicalDisk.gluedTriangulation P hvrot)).rev_rev, ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_symm_eq]
  rw [h1]
  refine Eq.trans ?_ (gluedRev_inr h' hn).symm
  exact congrArg Sum.inr (Subtype.ext hs.symm)
lemma not_liftN {d : P.GluedD} (h : d ∉ liftD P (boxN P.threshold)) :
    ∃ z k, ∃ hp : ((z, k) : LDart) ∉ P.patchDarts,
      d = Sum.inr ⟨(z, k), hp⟩ ∧ ((z, k) : LDart) ∉ boxN P.threshold := by
  rcases d with d | ⟨⟨z, k⟩, hp⟩
  · exact absurd (inl_mem_liftD d) h
  · rw [inr_mem_liftD] at h; exact ⟨z, k, hp, rfl, h⟩
lemma vrot_far {d : P.GluedD} (h : d ∉ liftD P (boxN P.threshold)) :
    ((PhysicalDisk.gluedTriangulation P hvrot)).vrot d ∉ liftD P (boxN P.threshold) := by
  obtain ⟨z, k, hp, rfl, hf⟩ := not_liftN P h
  rw [vrot_inr P hvrot hp (far_patch hf _), inr_mem_liftD]
  exact fun h => hf (boxN_dir h)
lemma vrot_near {d : P.GluedD} (h : d ∈ liftD P (boxN P.threshold)) :
    ((PhysicalDisk.gluedTriangulation P hvrot)).vrot d ∈ liftD P (boxN P.threshold) := by
  by_contra hn
  obtain ⟨z, k, hp, e, hf⟩ := not_liftN P hn
  have h1 : ((PhysicalDisk.gluedTriangulation P hvrot)).vrot (Sum.inr ⟨(z, k - 1), far_patch hf _⟩) = Sum.inr ⟨(z, k), hp⟩ := by
    have := vrot_inr P hvrot (far_patch hf (k - 1)) (far_patch hf (k - 1 + 1))
    simpa only [sub_add_cancel] using this
  have h2 := ((PhysicalDisk.gluedTriangulation P hvrot)).vrot.injective (e.trans h1.symm)
  rw [h2, inr_mem_liftD] at h
  exact hf (boxN_dir h)
lemma far_deg {d : P.GluedD} (h : d ∉ liftD P (boxN P.threshold)) :
    ((PhysicalDisk.gluedTriangulation P hvrot)).deg (((PhysicalDisk.gluedTriangulation P hvrot)).tail d) = 6 := by
  obtain ⟨z, k, hp, rfl, hf⟩ := not_liftN P h
  have hit : ∀ n : ℕ, (((PhysicalDisk.gluedTriangulation P hvrot)).vrot ^[n]) (Sum.inr ⟨(z, k), hp⟩) =
      Sum.inr ⟨(z, k + n), far_patch hf _⟩ := by
    intro n
    induction n with
    | zero => exact congrArg Sum.inr (Subtype.ext (by simp))
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, vrot_inr P hvrot _ (far_patch hf _)]
      exact congrArg Sum.inr (Subtype.ext (by push_cast; rw [add_assoc]))
  rw [deg_eq_minimalPeriod]
  set m := Function.minimalPeriod ((PhysicalDisk.gluedTriangulation P hvrot)).vrot (Sum.inr ⟨(z, k), hp⟩) with hm
  have hz : ∀ n : ℕ, (((PhysicalDisk.gluedTriangulation P hvrot)).vrot ^[n]) (Sum.inr ⟨(z, k), hp⟩) = Sum.inr ⟨(z, k), hp⟩ ↔
      (n : ZMod 6) = 0 := fun n => by
    rw [hit]
    constructor
    · intro e
      have := congrArg (fun x : LDart => x.2) (congrArg Subtype.val (Sum.inr.inj e))
      simpa using this
    · intro e
      exact congrArg Sum.inr (Subtype.ext (by simp [e]))
  have h6 : m ∣ 6 := Function.IsPeriodicPt.minimalPeriod_dvd ((hz 6).mpr (by decide))
  have h0 : 6 ∣ m := (ZMod.natCast_eq_zero_iff m 6).mp ((hz m).mp Function.iterate_minimalPeriod)
  exact Nat.dvd_antisymm h6 h0
variable {P} in
lemma far_edge {d : P.GluedD} (h : d ∉ liftD P (boxI P.threshold)) :
    ∃ p, ∃ hp : p ∉ P.patchDarts, ∃ hr : stdRev p ∉ P.patchDarts, d = Sum.inr ⟨p, hp⟩ ∧
      P.gluedRev d = Sum.inr ⟨stdRev p, hr⟩ ∧ p ∉ boxN P.threshold ∧
      stdRev p ∉ boxN P.threshold := by
  rcases d with d | ⟨p, hp⟩
  · exact absurd (inl_mem_liftD d) h
  · rw [inr_mem_liftD] at h
    have h2 : stdRev p ∉ boxI P.threshold := fun h' => h (by
      have := boxI_rev h'; rwa [stdRev_stdRev] at this)
    have hr : stdRev p ∉ P.patchDarts := fun h' => h2 (patch_boxI h')
    exact ⟨p, hp, hr, rfl, gluedRev_inr hp hr, fun h' => h (boxN_sub_boxI p h'),
      fun h' => h2 (boxN_sub_boxI _ h')⟩
end Glued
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
omit [DecidableEq V] in
lemma exists_connected (hc : IsConnected T) (u : V) (U : Finset V) :
    ∃ E : Finset D, (∀ d ∈ E, T.rev d ∈ E) ∧ ∀ v ∈ U, Relation.ReflTransGen (SStep T E) u v := by
  have mono : ∀ E F : Finset D, E ⊆ F → ∀ a b, Relation.ReflTransGen (SStep T E) a b →
      Relation.ReflTransGen (SStep T F) a b := fun E F h a b hab =>
    Relation.ReflTransGen.mono (fun _ _ ⟨d, hd, e⟩ => ⟨d, h hd, e⟩) a b hab
  have one : ∀ v, ∃ E : Finset D, (∀ d ∈ E, T.rev d ∈ E) ∧
      Relation.ReflTransGen (SStep T E) u v := fun v => by
    induction hc u v with
    | refl => exact ⟨∅, by simp, .refl⟩
    | tail _ h ih =>
      obtain ⟨E, hE, ih⟩ := ih
      obtain ⟨e, rfl, rfl⟩ := h
      refine ⟨{e, T.rev e} ∪ E, fun d hd => ?_,
        (mono _ _ Finset.subset_union_right _ _ ih).tail ⟨e, by simp, rfl, rfl⟩⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with (rfl | rfl) | hd
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl (T.rev_rev _))
      · exact Or.inr (hE d hd)
  choose E hE h using one
  refine ⟨U.biUnion E, fun d hd => ?_, fun v hv =>
    mono _ _ (Finset.subset_biUnion_of_mem E hv) _ _ (h v)⟩
  obtain ⟨v, hv, hd⟩ := Finset.mem_biUnion.mp hd
  exact Finset.mem_biUnion.mpr ⟨v, hv, hE v d hd⟩
end Flows
section Glued
variable {V_phys D_phys : Type*}
  [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
  (P : PhysicalDisk V_phys D_phys)
  (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
    ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
abbrev enlarge (R : ℕ) (hR : P.threshold ≤ R) : PhysicalDisk V_phys D_phys :=
  { P with
    threshold := R
    patch_sub_stdTriangle := fun r hr => P.patch_sub_stdTriangle r (hR.trans hr)
    patch_disj_bdy := fun r hr => P.patch_disj_bdy r (hR.trans hr) }
lemma boxN_mono {R S : ℕ} (h : R ≤ S) {p : LDart} (hp : p ∈ boxN R) : p ∈ boxN S := by
  obtain ⟨⟨a, b⟩, k⟩ := p
  rw [mem_boxN] at hp ⊢; omega
variable {P} in
lemma liftN_mono {R S : ℕ} (h : R ≤ S) {d : P.GluedD} (hd : d ∈ liftD P (boxN R)) :
    d ∈ liftD P (boxN S) := by
  rcases d with d | ⟨p, hp⟩
  · exact inl_mem_liftD d
  · rw [inr_mem_liftD] at hd ⊢; exact boxN_mono h hd
lemma exists_box (S : Finset P.GluedD) :
    ∃ R, P.threshold ≤ R ∧ ∀ d ∈ S, d ∈ liftD P (boxN R) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_, le_rfl, by simp⟩
  | insert d S _ ih =>
    obtain ⟨R, hR, h⟩ := ih
    obtain ⟨R', hd⟩ : ∃ R', d ∈ liftD P (boxN R') := by
      rcases d with d | ⟨⟨⟨a, b⟩, k⟩, hp⟩
      · exact ⟨0, inl_mem_liftD d⟩
      · refine ⟨a.natAbs + b.natAbs, (inr_mem_liftD hp).mpr (mem_boxN.mpr ?_)⟩
        constructor <;> constructor <;> omega
    refine ⟨max R R', hR.trans (le_max_left _ _), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact liftN_mono (le_max_right _ _) hd
    · exact liftN_mono (le_max_left _ _) (h x hx)
noncomputable def nearV : Finset P.GluedV := (liftD P (boxN P.threshold)).image P.gluedTail
include hvrot in
lemma mem_nearV {d : P.GluedD} :
    P.gluedTail d ∈ nearV P ↔ d ∈ liftD P (boxN P.threshold) := by
  refine ⟨fun h => ?_, fun h => Finset.mem_image_of_mem _ h⟩
  obtain ⟨e, he, het⟩ := Finset.mem_image.mp h
  obtain ⟨n, hn⟩ := hvrot e d het
  have : ∀ n : ℕ, ((((PhysicalDisk.gluedTriangulation P hvrot)).vrot) ^[n]) e ∈ liftD P (boxN P.threshold) := by
    intro n
    induction n with
    | zero => exact he
    | succ n ih => rw [Function.iterate_succ_apply']; exact vrot_near P hvrot ih
  exact hn ▸ this n
lemma nearV_card (coreV : Finset P.GluedV) (hreg : ∀ v, v ∉ coreV → ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0)
    (hsum : ∑ v ∈ coreV, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0) :
    6 * (nearV P).card = (liftD P (boxN P.threshold)).card := by
  classical
  have h1 : (liftD P (boxN P.threshold)).card = ∑ v ∈ nearV P, ((PhysicalDisk.gluedTriangulation P hvrot)).deg v := by
    rw [Finset.card_eq_sum_card_image P.gluedTail]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold DartTriangulation.deg
    congr 1
    ext d
    rw [Finset.mem_filter, DartTriangulation.mem_dartFiber]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rename_i hv
      rw [← h] at hv
      exact (mem_nearV P hvrot).mp hv
  have hfar : ∀ v, v ∉ nearV P → ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0 := fun v hv => by
    obtain ⟨d, rfl⟩ := ((PhysicalDisk.gluedTriangulation P hvrot)).nonempty_fiber v
    have := far_deg P hvrot fun h => hv (Finset.mem_image_of_mem _ h)
    unfold DartTriangulation.defect
    omega
  have h2 : ∑ v ∈ nearV P, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0 := by
    rw [← hsum, Finset.sum_subset Finset.subset_union_left fun v _ hv => hfar v hv,
      Finset.sum_subset (Finset.subset_union_right (s₁ := nearV P)) fun v _ hv => hreg v hv]
  have h3 : ∑ v ∈ nearV P, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = (∑ v ∈ nearV P, ((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ℕ) - 6 * (nearV P).card := by
    unfold DartTriangulation.defect
    rw [Finset.sum_sub_distrib]; simp [mul_comm]
  omega
include hvrot in
theorem exact_near (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) (coreV : Finset P.GluedV)
    (hreg : ∀ v, v ∉ coreV → ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0) (hsum : ∑ v ∈ coreV, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0)
    (c : P.GluedD → ℤ) (hbox : ∀ d, c d ≠ 0 → d ∈ liftD P (boxN P.threshold))
    (hanti : ∀ d, c (P.gluedRev d) = -c d) (hdiv : ∀ v, ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c d = 0) :
    ∃ h : P.GluedD → ℤ, (Function.support h).Finite ∧ (∀ d, h (P.gluedFnext d) = h d) ∧
      ∀ d, h (P.gluedRev d) = h d + c d := by
  classical
  have hrr : ∀ d, P.gluedRev (P.gluedRev d) = d := fun d => P.gluedRevFun_invol d
  set N := liftD P (boxN P.threshold) with hN
  set I := liftD P (boxI P.threshold) with hI
  set M := liftD P (boxM P.threshold) with hM
  have hcN : ∀ d, d ∉ I → c d = 0 := fun d hd => by
    by_contra h; exact hd (liftN_sub d (hbox d h))
  let Fc := Eig P.gluedFnext 1 M
  let Ed := Eig P.gluedRev (-1) I
  have irev : ∀ d, d ∉ I → P.gluedRev d ∉ I := fun d hd h => hd (by
    have := liftI_rev _ h; rwa [hrr] at this)
  let δ : Fc →ₗ[ℂ] Ed :=
    { toFun := fun F => ⟨fun d => if d ∈ I then F.1 (P.gluedRev d) - F.1 d else 0,
        fun d hd => if_neg hd, fun d => by
          dsimp only
          by_cases h : d ∈ I
          · rw [if_pos h, if_pos (liftI_rev d h), hrr]; ring
          · rw [if_neg h, if_neg (irev d h), mul_zero]⟩
      map_add' := fun F G => Subtype.ext (funext fun d => by
        simp only [Submodule.coe_add, Pi.add_apply]; split_ifs <;> ring)
      map_smul' := fun r F => Subtype.ext (funext fun d => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring) }
  let ρ : (nearV P → ℂ) →ₗ[ℂ] Module.Dual ℂ Ed :=
    LinearMap.mk₂ ℂ (fun a e => ∑ d ∈ N.attach,
        a ⟨P.gluedTail d.1, Finset.mem_image_of_mem _ d.2⟩ * e.1 d.1)
      (fun a b e => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib])
      (fun r a e => by simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
      (fun a e f => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
      (fun r a e => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])
  let A : (nearV P → ℂ) → P.GluedV → ℂ := fun a v => if h : v ∈ nearV P then a ⟨v, h⟩ else 0
  have ρval : ∀ a (e : Ed), ρ a e = ∑ d ∈ N, A a (P.gluedTail d) * e.1 d := fun a e => by
    change ∑ d ∈ N.attach, _ = _
    rw [← Finset.sum_attach N]
    exact Finset.sum_congr rfl fun d _ => by
      simp only [A, dif_pos (show P.gluedTail d.1 ∈ nearV P from Finset.mem_image_of_mem _ d.2)]
  have htail : ∀ d, P.gluedTail (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = P.gluedTail d := ((PhysicalDisk.gluedTriangulation P hvrot)).tail_vrot
  have hfar : ((⟨-(P.threshold : ℤ) - 3, 0⟩, 0) : LDart) ∉ boxM P.threshold := by
    rw [boxM_dir0]; omega
  let d₀ : P.GluedD := Sum.inr ⟨_, fun h => hfar (patch_boxM h)⟩
  have hd₀M : d₀ ∉ M := by rw [hM, inr_mem_liftD]; exact hfar
  have ext : ∀ F : Fc, (∀ d, d ∉ N → (δ F).1 d = 0) → ∃ (C : ℂ) (G : P.GluedD → ℂ),
      (∀ d, d ∉ M → G d = C) ∧ (∀ d ∈ M, G d = F.1 d) ∧ (∀ d, G (P.gluedFnext d) = G d) ∧
      ∀ d, G (P.gluedRev d) = G d + (δ F).1 d := by
    intro F hF
    have Ff : ∀ d, F.1 (P.gluedFnext d) = F.1 d := fun d => by rw [F.2.2, one_mul]
    have hbase : ((⟨-(P.threshold : ℤ) - 1, -(P.threshold : ℤ) - 1⟩, 0) : LDart) ∉
        boxN P.threshold := by rw [mem_boxN]; omega
    set C : ℂ := F.1 (Sum.inr ⟨_, fun h => hbase (patch_boxN h)⟩) with hC
    have hrel : RingRel P.threshold fun p => ∀ h : p ∉ P.patchDarts,
        F.1 (Sum.inr ⟨p, h⟩) = C := by
      have step : ∀ p : LDart, (∀ h : p ∉ P.patchDarts, F.1 (Sum.inr ⟨p, h⟩) = C) →
          ∀ h : stdFnext p ∉ P.patchDarts, F.1 (Sum.inr ⟨stdFnext p, h⟩) = C := by
        intro p hp h
        have hp' : p ∉ P.patchDarts := fun h' => h (P.patch_fnext p h')
        exact (Ff (Sum.inr ⟨p, hp'⟩)).trans (hp hp')
      refine ⟨fun p => ⟨step p, fun h => ?_⟩, fun p hf hpI => ?_⟩
      · have := step _ (step _ h)
        rwa [show stdFnext (stdFnext (stdFnext p)) = p from stdLattice.fnext_cube p] at this
      · have hp : p ∉ P.patchDarts := fun h => hf (patch_boxN h)
        have hr := stdRev_far hf
        have he := hF (Sum.inr ⟨p, hp⟩) (by rw [hN, inr_mem_liftD]; exact hf)
        change (if _ then _ else _) = _ at he
        rw [if_pos (by rw [hI, inr_mem_liftD]; exact hpI), gluedRev_inr hp hr, sub_eq_zero] at he
        exact ⟨fun h _ => he.symm.trans (h hr), fun h _ => he.trans (h hp)⟩
    let G : P.GluedD → ℂ := fun d => if d ∈ M then F.1 d else C
    have hring : ∀ p (h : p ∉ P.patchDarts), p ∉ boxI P.threshold → G (Sum.inr ⟨p, h⟩) = C := by
      intro p h hpI
      by_cases hm : p ∈ boxM P.threshold
      · exact (if_pos (by rw [hM, inr_mem_liftD]; exact hm)).trans
          ((ring_link hrel p hm hpI).mpr (fun _ => rfl) h)
      · exact if_neg (by rw [hM, inr_mem_liftD]; exact hm)
    refine ⟨C, G, fun d hd => if_neg hd, fun d hd => if_pos hd, fun d => ?_, fun d => ?_⟩
    · by_cases h : d ∈ M
      · exact (if_pos (liftM_fnext P d h)).trans ((Ff d).trans (if_pos h).symm)
      · exact (if_neg (notMem_of_invariant (σ := P.gluedFnext) (liftM_fnext P) h)).trans
          (if_neg h).symm
    · by_cases h : d ∈ I
      · obtain ⟨h1, h2⟩ := (mem_liftI_iff d).mp h
        change (if _ then _ else _) = (if _ then _ else _) + (if _ then _ else _)
        rw [if_pos h1, if_pos h2, if_pos h]; ring
      · obtain ⟨p, hp, hr, rfl, e, -, -⟩ := far_edge h
        rw [inr_mem_liftD] at h
        have h' : stdRev p ∉ boxI P.threshold := fun h' => h (by
          have := boxI_rev h'; rwa [stdRev_stdRev] at this)
        have z : (δ F).1 (Sum.inr ⟨p, hp⟩) = 0 := (δ F).2.1 _ (by rw [inr_mem_liftD]; exact h)
        rw [z, add_zero, e, hring p hp h, hring _ hr h']
  have const : ∀ {Q : P.GluedD → Prop}, (∀ d, Q d → Q (P.gluedFnext d)) →
      (∀ d, Q d → Q (P.gluedRev d)) → Q d₀ → ∀ d, Q d := fun hf hr h0 d =>
    hcon.all_darts (fun d h => by
      rw [DartTriangulation.vrot_apply, DartTriangulation.fnext_symm_eq]
      exact hr _ (hf _ (hf _ h))) hr h0 d
  have hker : Module.finrank ℂ (LinearMap.ker δ) ≤ 1 := by
    let one : Fc := ⟨fun d => if d ∈ M then 1 else 0, fun d hd => if_neg hd, fun d => by
      dsimp only
      by_cases h : d ∈ M
      · rw [if_pos h, if_pos (liftM_fnext P d h), one_mul]
      · rw [if_neg h, if_neg (notMem_of_invariant (σ := P.gluedFnext) (liftM_fnext P) h),
          mul_zero]⟩
    refine (Submodule.finrank_mono (show LinearMap.ker δ ≤ Submodule.span ℂ {one} from
      fun F hF => ?_)).trans ((finrank_span_le_card ({one} : Set Fc)).trans (by simp))
    have h0 : ∀ d, (δ F).1 d = 0 := fun d => by rw [LinearMap.mem_ker.mp hF]; rfl
    obtain ⟨C, G, h1, h2, h3, h4⟩ := ext F fun d _ => h0 d
    have hG : ∀ d, G d = C := const (fun d h => (h3 d).trans h)
      (fun d h => by rw [h4, h0, add_zero, h]) (h1 _ hd₀M)
    refine Submodule.mem_span_singleton.mpr ⟨C, Subtype.ext (funext fun d => ?_)⟩
    change C * (if d ∈ M then (1 : ℂ) else 0) = F.1 d
    by_cases h : d ∈ M
    · rw [if_pos h, mul_one, ← h2 d h, hG]
    · rw [if_neg h, mul_zero, F.2.1 d h]
  have hρ : Function.Injective ρ := by
    refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
    let B : P.GluedD → ℂ := fun d => if d ∈ N then A a (P.gluedTail d) else 0
    have hB : ∀ d, B (P.gluedRev d) = B d := fun d => by
      by_cases h : d ∈ I
      · have he : (fun x => ind (P.gluedRev d) x - ind d x) ∈ Ed := by
          refine ⟨fun x hx => ?_, fun x => ?_⟩
          · have h1 : x ≠ d := fun e => hx (e ▸ h)
            have h2 : x ≠ P.gluedRev d := fun e => hx (e ▸ liftI_rev d h)
            simp only [ind, if_neg h1, if_neg h2, sub_zero]
          · have h1 : P.gluedRev x = d ↔ x = P.gluedRev d :=
              ⟨fun e => by rw [← e, hrr], fun e => by rw [e, hrr]⟩
            simp only [ind, h1, P.gluedRev.injective.eq_iff]; ring
        have h0 : ρ a ⟨_, he⟩ = 0 := by rw [ha]; rfl
        rw [ρval] at h0
        simp only [mul_sub, Finset.sum_sub_distrib, ind, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', sub_eq_zero] at h0
        exact h0
      · have h1 : d ∉ N := fun e => h (liftN_sub d e)
        have h2 : P.gluedRev d ∉ N := fun e => irev d h (liftN_sub _ e)
        exact (if_neg h2).trans (if_neg h1).symm
    have hBv : ∀ d, B (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = B d := fun d => by
      by_cases h : d ∈ N
      · exact (if_pos (vrot_near P hvrot h)).trans
          ((congrArg (A a) (htail d)).trans (if_pos h).symm)
      · exact (if_neg (vrot_far P hvrot h)).trans (if_neg h).symm
    have hB0 : ∀ d, B d = 0 := hcon.all_darts (Q := fun d => B d = 0)
      (fun d h => (hBv d).trans h) (fun d h => (hB d).trans h)
      (d₀ := d₀) (if_neg fun h => hd₀M ((mem_liftI_iff _).mp (liftN_sub _ h)).1)
    funext ⟨v, hv⟩
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    have := hB0 d
    change (if _ then _ else _) = _ at this
    rwa [if_pos hd, show A a (P.gluedTail d) = a ⟨_, hv⟩ from dif_pos hv] at this
  have hρδ : LinearMap.range δ ≤ (LinearMap.range ρ).dualCoannihilator := by
    rintro _ ⟨F, rfl⟩
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨a, rfl⟩
    rw [ρval]
    have h1 : ∀ d ∈ N, A a (P.gluedTail d) * (δ F).1 d =
        A a (P.gluedTail d) * F.1 (P.gluedRev d) - A a (P.gluedTail d) * F.1 d := fun d hd => by
      change _ * (if _ then _ else _) = _
      rw [if_pos (liftN_sub d hd), mul_sub]
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, sub_eq_zero]
    refine (Finset.sum_bij (fun d _ => ((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) (fun d hd => vrot_near P hvrot hd)
      (fun _ _ _ _ h => ((PhysicalDisk.gluedTriangulation P hvrot)).vrot.injective h) (fun d hd => ?_) (fun d _ => ?_)).symm
    · by_contra h
      push Not at h
      have h' := notMem_of_invariant (σ := ((PhysicalDisk.gluedTriangulation P hvrot)).vrot) (S := N)
        (fun x hx => vrot_near P hvrot hx) (x := ((PhysicalDisk.gluedTriangulation P hvrot)).vrot.symm d) (fun hm => h _ hm (by simp))
      rw [Equiv.apply_symm_apply] at h'
      exact h' hd
    · have e : P.gluedRev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = P.gluedFnext (P.gluedFnext d) := by
        change ((PhysicalDisk.gluedTriangulation P hvrot)).rev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = _
        rw [DartTriangulation.vrot_apply, ((PhysicalDisk.gluedTriangulation P hvrot)).rev_rev, ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_symm_eq]; rfl
      rw [htail, e, F.2.2, F.2.2, one_mul, one_mul]
  have hc : (fun d => (c d : ℂ)) ∈ Ed :=
    ⟨fun d hd => by simp only [hcN d hd, Int.cast_zero], fun d => by
      simp only [hanti, Int.cast_neg, neg_one_mul]⟩
  have hcρ : (⟨_, hc⟩ : Ed) ∈ (LinearMap.range ρ).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨a, rfl⟩
    rw [ρval]
    change ∑ d ∈ N, A a (P.gluedTail d) * (c d : ℂ) = 0
    rw [← Finset.sum_fiberwise_of_maps_to (g := P.gluedTail) (t := nearV P)
      (fun d hd => Finset.mem_image_of_mem _ hd)]
    refine Finset.sum_eq_zero fun v _ => ?_
    have h1 : ∑ d ∈ N.filter (fun d => P.gluedTail d = v), (c d : ℂ) = 0 := by
      have h2 : ∑ d ∈ N.filter (fun d => P.gluedTail d = v), c d =
          ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c d := by
        refine Finset.sum_subset (fun d hd => ?_) (fun d h1 h2 => ?_)
        · exact (DartTriangulation.mem_dartFiber _).mpr (Finset.mem_filter.mp hd).2
        · by_contra h
          exact h2 (Finset.mem_filter.mpr ⟨hbox d h, (DartTriangulation.mem_dartFiber _).mp h1⟩)
      rw [← Int.cast_sum, h2, hdiv, Int.cast_zero]
    rw [Finset.sum_congr rfl (g := fun d => A a v * (c d : ℂ)) fun d hd => by
      rw [(Finset.mem_filter.mp hd).2], ← Finset.mul_sum, h1, mul_zero]
  have hrange : LinearMap.range δ = (LinearMap.range ρ).dualCoannihilator := by
    refine Submodule.eq_of_le_of_finrank_le hρδ ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker δ
    have h2 := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range ρ)
    rw [LinearMap.finrank_range_of_inj hρ, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe] at h2
    have h3 := nearV_card P hvrot coreV hreg hsum
    have h4 : 3 * Module.finrank ℂ Fc = M.card :=
      finrank_eig _ _ _ (liftM_fnext P) 3 (by norm_num) (fun d _ => ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_cube d)
        (fun d _ i h0 h1 h => by
          obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
          · exact ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_ne d h
          · exact ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_sq_ne d h)
        (one_pow 3)
    have h5 : 2 * Module.finrank ℂ Ed = I.card :=
      finrank_eig _ _ _ liftI_rev 2 (by norm_num) (fun d _ => hrr d)
        (fun d _ i h0 h1 h => by
          obtain rfl : i = 1 := by omega
          exact P.gluedRev_ne d h) (by norm_num)
    have c1 := liftD_card (P := P) patch_boxN
    have c2 := liftD_card (P := P) patch_boxI
    have c3 := liftD_card (P := P) patch_boxM
    rw [boxN_card] at c1
    rw [boxI_card] at c2
    rw [boxM_card] at c3
    rw [← hN] at c1 h3
    rw [← hI] at c2
    rw [← hM] at c3
    ring_nf at c1 c2 c3
    omega
  obtain ⟨F, hF⟩ := (hrange ▸ hcρ : (⟨_, hc⟩ : Ed) ∈ LinearMap.range δ)
  have hδ : ∀ d, (δ F).1 d = c d := fun d => by rw [hF]
  obtain ⟨C, G, h1, -, h3, h4⟩ := ext F fun d hd => by
    rw [hδ, Int.cast_eq_zero]; by_contra h; exact hd (hbox d h)
  have hint : ∀ d, ∃ n : ℤ, G d = C + n := const
    (fun d ⟨n, h⟩ => ⟨n, (h3 d).trans h⟩)
    (fun d ⟨n, h⟩ => ⟨n + c d, by rw [h4, hδ, h, Int.cast_add, add_assoc]⟩)
    ⟨0, by rw [h1 _ hd₀M, Int.cast_zero, add_zero]⟩
  choose h hh using hint
  have inj : ∀ {a b : ℤ}, C + (a : ℂ) = C + (b : ℂ) → a = b := fun e =>
    Int.cast_injective (add_left_cancel e)
  refine ⟨h, M.finite_toSet.subset fun d hd => ?_,
    fun d => inj (by rw [← hh, ← hh, h3]), fun d => inj ?_⟩
  · by_contra hm
    exact hd (inj (by rw [← hh, h1 d hm, Int.cast_zero, add_zero]))
  · rw [← hh, h4, hh d, hδ, Int.cast_add, add_assoc]
lemma enlarge_tail (R : ℕ) (hR : P.threshold ≤ R) : (enlarge P R hR).gluedTail = P.gluedTail := by
  funext d; rcases d with d | d
  · change (enlarge P R hR).embedV _ = P.embedV _
    unfold PhysicalDisk.embedV; rfl
  · rfl
lemma enlarge_fnext (R : ℕ) (hR : P.threshold ≤ R) : (enlarge P R hR).gluedFnext = P.gluedFnext := by
  refine Equiv.ext fun d => ?_
  rcases d with d | d
  · rfl
  · rfl
lemma enlarge_revFun (R : ℕ) (hR : P.threshold ≤ R) (x : P.GluedD) : (enlarge P R hR).gluedRevFun x = P.gluedRevFun x := by
  rcases x with d | p
  · unfold PhysicalDisk.gluedRevFun
    by_cases h : P.isBdy d
    · have h' : (enlarge P R hR).isBdy d := h
      simp only [dif_pos h]
    · have h' : ¬ (enlarge P R hR).isBdy d := h
      simp only [dif_neg h]
  · unfold PhysicalDisk.gluedRevFun
    by_cases h : stdRev p.1 ∈ P.patchDarts
    · have h' : stdRev p.1 ∈ (enlarge P R hR).patchDarts := h
      simp only [dif_pos h]
    · have h' : ¬ stdRev p.1 ∈ (enlarge P R hR).patchDarts := h
      simp only [dif_neg h]
lemma enlarge_rev (R : ℕ) (hR : P.threshold ≤ R) : (enlarge P R hR).gluedRev = P.gluedRev :=
  Equiv.ext fun d => enlarge_revFun P R hR d
lemma tri_ext {V D : Type*} {T T' : DartTriangulation V D} (h1 : T.tail = T'.tail)
    (h2 : T.rev = T'.rev) (h3 : T.fnext = T'.fnext) : T = T' := by
  cases T; cases T'; cases h1; cases h2; cases h3; rfl
lemma enlarge_tri (R : ℕ) (hR : P.threshold ≤ R) :
    ∃ hv', (enlarge P R hR).gluedTriangulation hv' = ((PhysicalDisk.gluedTriangulation P hvrot)) := by
  have hv' : ∀ d₁ d₂ : (enlarge P R hR).GluedD,
      (enlarge P R hR).gluedTail d₁ = (enlarge P R hR).gluedTail d₂ →
      ∃ n : ℕ, (((enlarge P R hR).gluedFnext.symm.trans (enlarge P R hR).gluedRev) ^[n]) d₁ = d₂ := by
    rw [enlarge_tail, enlarge_fnext, enlarge_rev]; exact hvrot
  exact ⟨hv', tri_ext (enlarge_tail P R hR) (enlarge_rev P R hR) (enlarge_fnext P R hR)⟩
def Exact {V D : Type*} (T : DartTriangulation V D) : Prop :=
  ∀ c : D → ℤ, (Function.support c).Finite → (∀ d, c (T.rev d) = -c d) →
    (∀ v, ∑ d ∈ T.dartFiber v, c d = 0) →
    ∃ h : D → ℤ, (Function.support h).Finite ∧ (∀ d, h (T.fnext d) = h d) ∧
      ∀ d, h (T.rev d) = h d + c d
def ExactAt {V D : Type*} (T : DartTriangulation V D) (c : D → ℤ) : Prop :=
  (∀ d, c (T.rev d) = -c d) → (∀ v, ∑ d ∈ T.dartFiber v, c d = 0) →
    ∃ h : D → ℤ, (Function.support h).Finite ∧ (∀ d, h (T.fnext d) = h d) ∧
      ∀ d, h (T.rev d) = h d + c d
structure Tame {V D : Type*} (T : DartTriangulation V D) (coreV : Finset V) : Prop where
  conn : IsConnected T
  reg : ∀ v, v ∉ coreV → T.defect v = 0
  sum : ∑ v ∈ coreV, T.defect v = 0
theorem exact_glued (coreV : Finset P.GluedV) (hT : Tame ((PhysicalDisk.gluedTriangulation P hvrot)) coreV) : Exact ((PhysicalDisk.gluedTriangulation P hvrot)) := by
  intro c hfin
  change ExactAt ((PhysicalDisk.gluedTriangulation P hvrot)) c
  obtain ⟨R, hR, hbox⟩ := exists_box P hfin.toFinset
  obtain ⟨hv', he⟩ := enlarge_tri P hvrot R hR
  have hT' : Tame ((enlarge P R hR).gluedTriangulation hv') coreV := he ▸ hT
  have h : ExactAt ((enlarge P R hR).gluedTriangulation hv') c := fun h1 h2 =>
    exact_near (enlarge P R hR) hv' hT'.conn coreV hT'.reg hT'.sum c
      (fun d hd => hbox d (hfin.mem_toFinset.mpr hd)) h1 h2
  exact he ▸ h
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
lemma exists_face_dir : ∃ j : P.GluedD → ZMod 6,
    (∀ d, j (P.gluedFnext d) = j d + 2) ∧ ∀ p, j (Sum.inr p) = p.1.2 := by
  classical
  let e : D_phys → ℕ := fun d => Fintype.equivFin D_phys d
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin D_phys).injective
  let j : D_phys → ZMod 6 := fun d =>
    if e d < e (P.fnext d) ∧ e d < e (P.fnext (P.fnext d)) then 0
    else if e (P.fnext (P.fnext d)) < e d ∧ e (P.fnext (P.fnext d)) < e (P.fnext d) then 2
    else 4
  refine ⟨Sum.elim j fun p => p.1.2, fun d => ?_, fun _ => rfl⟩
  rcases d with d | p
  · change j (P.fnext d) = j d + 2
    have h3 : P.fnext (P.fnext (P.fnext d)) = d := P.fnext_cube d
    have n1 : e d ≠ e (P.fnext d) := fun h => P.fnext_ne d (he h).symm
    have n2 : e d ≠ e (P.fnext (P.fnext d)) := fun h => by
      have := congrArg P.fnext (he h)
      rw [h3] at this
      exact P.fnext_ne d this
    have n3 : e (P.fnext d) ≠ e (P.fnext (P.fnext d)) := fun h =>
      P.fnext_ne (P.fnext d) (he h).symm
    simp only [j, h3]
    split_ifs <;> first | omega | rfl
  · rfl
include hvrot in
theorem exists_dir (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) (coreV : Finset P.GluedV)
    (hreg : ∀ v, v ∉ coreV → ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0) (hsum : ∑ v ∈ coreV, ((PhysicalDisk.gluedTriangulation P hvrot)).defect v = 0)
    (α : P.GluedD → ℤ) (hfin : (Function.support α).Finite)
    (hv : ∀ v, (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) =
      ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, ((α d - α (P.gluedRev d) : ℤ) : ZMod 6)) :
    ∃ k, IsDir ((PhysicalDisk.gluedTriangulation P hvrot)) (fun d => ((α d - α (P.gluedRev d) : ℤ) : ZMod 6)) k ∧
      ∃ F : Finset P.GluedD, ∀ p h, Sum.inr ⟨p, h⟩ ∉ F → k (Sum.inr ⟨p, h⟩) = p.2 := by
  classical
  obtain ⟨j, hj, hjr⟩ := exists_face_dir P
  have six : (6 : ZMod 6) = 0 := rfl
  have hrr : ∀ d, P.gluedRev (P.gluedRev d) = d := fun d => P.gluedRevFun_invol d
  set β : P.GluedD → ZMod 6 := fun d => ((α d - α (P.gluedRev d) : ℤ) : ZMod 6) with hβ
  set c : P.GluedD → ZMod 6 := fun d => 3 + β d + j d - j (P.gluedRev d) with hc
  have canti : ∀ d, c (P.gluedRev d) = -c d := fun d => by
    have : β (P.gluedRev d) = -β d := by simp only [hβ, hrr]; push_cast; ring
    simp only [hc, this, hrr]; linear_combination six
  have cfin : (Function.support c).Finite := by
    let F := Set.range (Sum.inl : D_phys → P.GluedD) ∪ Function.support α
    have hF : F.Finite := (Set.finite_range _).union hfin
    refine (hF.union (hF.preimage P.gluedRev.injective.injOn)).subset fun d hd => ?_
    by_contra h
    simp only [F, Set.mem_union, Set.mem_preimage, not_or, Function.mem_support,
      not_not] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rcases d with d | ⟨p, hp⟩
    · exact h1 ⟨d, rfl⟩
    rcases e : P.gluedRev (Sum.inr ⟨p, hp⟩) with x | ⟨q, hq⟩
    · exact h3 ⟨x, e.symm⟩
    have hr : stdRev p ∉ P.patchDarts := fun h' => by
      obtain ⟨y, hy⟩ := gluedRev_inr_patch hp h'
      exact h3 ⟨y, hy.symm⟩
    rw [gluedRev_inr hp hr] at h4
    refine hd ?_
    simp only [hc, hβ, h2, h4, gluedRev_inr hp hr, hjr]
    change 3 + _ + p.2 - (p.2 + 3) = 0
    push_cast; ring
  have cdiv : ∀ v, ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c d = 0 := fun v => by
    have h1 : ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, j (P.gluedRev d) =
        ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, (j d - 2) := by
      refine (Finset.sum_equiv ((PhysicalDisk.gluedTriangulation P hvrot)).vrot (fun d => ?_) fun d _ => ?_).symm
      · rw [DartTriangulation.mem_dartFiber, DartTriangulation.mem_dartFiber, ((PhysicalDisk.gluedTriangulation P hvrot)).tail_vrot]
      · have e : P.gluedRev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = P.gluedFnext (P.gluedFnext d) := by
          change ((PhysicalDisk.gluedTriangulation P hvrot)).rev (((PhysicalDisk.gluedTriangulation P hvrot)).vrot d) = _
          rw [DartTriangulation.vrot_apply, ((PhysicalDisk.gluedTriangulation P hvrot)).rev_rev, ((PhysicalDisk.gluedTriangulation P hvrot)).fnext_symm_eq]; rfl
        rw [e, hj, hj]; linear_combination -six
    simp only [hc, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, Finset.sum_const,
      nsmul_eq_mul, hβ]
    rw [← hv]
    change (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) * 3 + (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) + _ -
      (_ - (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) * 2) = 0
    linear_combination (((PhysicalDisk.gluedTriangulation P hvrot)).deg v : ZMod 6) * six
  obtain ⟨S, hS, hcS⟩ : ∃ S : Finset P.GluedD, (∀ d ∈ S, P.gluedRev d ∈ S) ∧
      ∀ d, c d ≠ 0 → d ∈ S := by
    refine ⟨cfin.toFinset, fun d hd => ?_, fun d hd => cfin.mem_toFinset.mpr hd⟩
    rw [cfin.mem_toFinset, Function.mem_support] at hd ⊢
    rw [canti]; exact neg_ne_zero.mpr hd
  obtain ⟨Q, hQS, hQ1, hQ2⟩ := exists_half ((PhysicalDisk.gluedTriangulation P hvrot)) S
  set c' : P.GluedD → ℤ := fun d => if d ∈ Q then ((c d).val : ℤ)
    else if P.gluedRev d ∈ Q then -((c (P.gluedRev d)).val : ℤ) else 0 with hc'
  have c'anti : ∀ d, c' (P.gluedRev d) = -c' d := fun d => by
    simp only [hc', hrr]
    by_cases h : d ∈ Q
    · have h' : P.gluedRev d ∉ Q := hQ1 d h
      rw [if_neg h', if_pos h, if_pos h]
    · by_cases h' : P.gluedRev d ∈ Q
      · rw [if_pos h', if_neg h, if_pos h', neg_neg]
      · rw [if_neg h', if_neg h, if_neg h, if_neg h', neg_zero]
  have c'cast : ∀ d, (c' d : ZMod 6) = c d := fun d => by
    simp only [hc']
    split_ifs with h h'
    · simp
    · simp [canti]
    · rw [Int.cast_zero]
      by_contra h0
      exact (hQ2 d (hcS d (Ne.symm h0))).elim h h'
  have c'box : ∀ d, c' d ≠ 0 → d ∈ S := fun d hd => by
    simp only [hc'] at hd
    split_ifs at hd with h h'
    · exact hQS h
    · exact hrr d ▸ hS _ (hQS h')
    · exact absurd rfl hd
  have hm : ∀ v, (6 : ℤ) ∣ ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c' d := fun v =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (by
      rw [Int.cast_sum]; simp only [c'cast, cdiv])
  choose m hm using hm
  obtain ⟨u⟩ : Nonempty P.GluedV :=
    ⟨P.gluedTail (Sum.inr ⟨(⟨-(P.threshold : ℤ) - 1, 0⟩, 0), fun h => by
      have := mem_boxN.mp (patch_boxN h); omega⟩)⟩
  obtain ⟨E, hE, hU⟩ := exists_connected (T := (PhysicalDisk.gluedTriangulation P hvrot)) hcon u (S.image ((PhysicalDisk.gluedTriangulation P hvrot)).tail)
  set U := S.image ((PhysicalDisk.gluedTriangulation P hvrot)).tail with hUdef
  have hUS : ∀ d ∈ S, ((PhysicalDisk.gluedTriangulation P hvrot)).tail d ∈ U := fun d hd => Finset.mem_image_of_mem _ hd
  have m0 : ∀ v, v ∉ U → m v = 0 := fun v h => by
    have h0 : ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c' d = 0 := Finset.sum_eq_zero fun d hd => by
      by_contra h0
      exact h ((DartTriangulation.mem_dartFiber _).mp hd ▸ hUS d (c'box d h0))
    have := hm v
    omega
  have msum : ∑ v ∈ U, m v = 0 := by
    have h1 : ∑ v ∈ U, ∑ d ∈ ((PhysicalDisk.gluedTriangulation P hvrot)).dartFiber v, c' d = ∑ d ∈ S, c' d :=
      sum_tails (T := (PhysicalDisk.gluedTriangulation P hvrot)) hUS c' fun d h => by_contra fun h0 => h (c'box d h0)
    have h2 : ∑ d ∈ S, c' d = 0 := by
      have h3 : ∑ d ∈ S, c' d = ∑ d ∈ S, c' (P.gluedRev d) :=
        (Finset.sum_bij (fun d _ => P.gluedRev d) (fun d hd => hS d hd)
          (fun _ _ _ _ h => P.gluedRev.injective h)
          (fun d hd => ⟨_, hS d hd, hrr d⟩) fun d _ => by rw [hrr])
      simp only [c'anti, Finset.sum_neg_distrib] at h3
      omega
    rw [Finset.sum_congr rfl fun v _ => hm v, ← Finset.mul_sum, h2] at h1
    omega
  obtain ⟨γ, γanti, γ0, γsum⟩ := exists_flow_sum hE hU m m0 msum
  have γfin : (Function.support γ).Finite :=
    E.finite_toSet.subset fun d hd => by_contra fun h => hd (γ0 d h)
  have c'fin : (Function.support c').Finite :=
    S.finite_toSet.subset fun d hd => c'box d hd
  obtain ⟨h, hhfin, hhf, hhr⟩ := exact_glued P hvrot coreV ⟨hcon, hreg, hsum⟩
    (fun d => c' d - 6 * γ d)
    ((c'fin.union (γfin.subset (Function.support_mul_subset_right (fun _ => (6 : ℤ)) γ))).subset
      (Function.support_sub _ _))
    (fun d => by
      have : γ (P.gluedRev d) = -γ d := γanti d
      change c' (P.gluedRev d) - 6 * γ (P.gluedRev d) = -(c' d - 6 * γ d)
      rw [c'anti, this]; ring)
    (fun v => by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, γsum, hm, sub_self])
  refine ⟨fun d => j d + h d, ⟨fun d => ?_, fun d => ?_⟩, hhfin.toFinset, fun p hp hF => ?_⟩
  · change j (P.gluedFnext d) + (h (P.gluedFnext d) : ZMod 6) = j d + h d + 2
    rw [hj, show h (P.gluedFnext d) = h d from hhf d]; ring
  · change j (P.gluedRev d) + (h (P.gluedRev d) : ZMod 6) = j d + h d + 3 + β d
    rw [show h (P.gluedRev d) = h d + (c' d - 6 * γ d) from hhr d, Int.cast_add,
      Int.cast_sub, Int.cast_mul, c'cast, show ((6 : ℤ) : ZMod 6) = 0 from rfl]
    simp only [hc]
    ring
  · have : h (Sum.inr ⟨p, hp⟩) = 0 := by
      by_contra h0; exact hF (hhfin.mem_toFinset.mpr h0)
    change j _ + (h _ : ZMod 6) = _
    rw [hjr, this, Int.cast_zero, add_zero]
lemma eis_two {z : Eisenstein} (h : z + z = 0) : z = 0 := by
  have h1 : z.re + z.re = 0 := congrArg Eisenstein.re h
  have h2 : z.im + z.im = 0 := congrArg Eisenstein.im h
  exact Eisenstein.ext (by change z.re = 0; omega) (by change z.im = 0; omega)
lemma eis_three {z : Eisenstein} (h : z + z + z = 0) : z = 0 := by
  have h1 : z.re + z.re + z.re = 0 := congrArg Eisenstein.re h
  have h2 : z.im + z.im + z.im = 0 := congrArg Eisenstein.im h
  exact Eisenstein.ext (by change z.re = 0; omega) (by change z.im = 0; omega)
lemma sum_perm_inv {D M : Type*} [DecidableEq D] [AddCommMonoid M] (σ : Equiv.Perm D)
    {S : Finset D} (hS : ∀ d ∈ S, σ d ∈ S) (g : D → M) : ∑ d ∈ S, g (σ d) = ∑ d ∈ S, g d :=
  Finset.sum_bij (fun d _ => σ d) hS (fun _ _ _ _ h => σ.injective h)
    (fun d hd => ⟨σ.symm d, by
      by_contra h
      have := notMem_of_invariant hS h
      rw [Equiv.apply_symm_apply] at this; exact this hd, by simp⟩) fun _ _ => rfl
lemma sum_faces_zero {V D : Type*} [DecidableEq D] (T : DartTriangulation V D) {M : Finset D}
    (hM : ∀ d ∈ M, T.fnext d ∈ M) {k : D → ZMod 6} (hk : ∀ d, k (T.fnext d) = k d + 2) :
    ∑ d ∈ M, Eisenstein.rot (k d) = 0 := by
  have h1 := sum_perm_inv T.fnext hM fun d => Eisenstein.rot (k d)
  have h2 := sum_perm_inv T.fnext hM fun d => Eisenstein.rot (k (T.fnext d))
  apply eis_three
  rw [show ∑ d ∈ M, Eisenstein.rot (k d) + ∑ d ∈ M, Eisenstein.rot (k d) +
      ∑ d ∈ M, Eisenstein.rot (k d) = ∑ d ∈ M, Eisenstein.rot (k d) +
      ∑ d ∈ M, Eisenstein.rot (k (T.fnext d)) + ∑ d ∈ M, Eisenstein.rot (k (T.fnext (T.fnext d)))
      by rw [h2, h1], ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [hk (T.fnext d), hk, show k d + 2 + 2 = k d + 4 by ring]
  exact Eisenstein.rot_triangle_sum _
include hvrot in
theorem dir_closure {β k : P.GluedD → ZMod 6} (hk : IsDir ((PhysicalDisk.gluedTriangulation P hvrot)) β k)
    (hout : ∀ p (h : p ∉ P.patchDarts), p ∉ boxI P.threshold → k (Sum.inr ⟨p, h⟩) = p.2)
    (S : Finset P.GluedD) (hS : ∀ d ∈ S, P.gluedRev d ∉ S)
    (hβ : ∀ d, β d ≠ 0 → d ∈ S ∨ P.gluedRev d ∈ S)
    (hI : ∀ d ∈ S, d ∈ liftD P (boxI P.threshold)) :
    ∑ d ∈ S, (Eisenstein.rot (k d) - Eisenstein.rot (k d + β d)) = 0 := by
  classical
  have hrr : ∀ d, P.gluedRev (P.gluedRev d) = d := fun d => P.gluedRevFun_invol d
  have hsub : liftD P (boxI P.threshold) ⊆ liftD P (boxM P.threshold) := fun d hd =>
    ((mem_liftI_iff d).mp hd).1
  have hsub' : boxI P.threshold ⊆ boxM P.threshold := fun d hd => ((mem_boxI_iff d).mp hd).1
  have h1 : ∑ p ∈ boxM P.threshold \ boxI P.threshold, Eisenstein.rot p.2 = 0 := by
    have e1 : ∑ p ∈ boxM P.threshold, Eisenstein.rot p.2 = 0 :=
      sum_faces_zero stdLattice boxM_fnext (k := fun p => p.2) fun _ => rfl
    have e2 : ∑ p ∈ boxI P.threshold, Eisenstein.rot p.2 = 0 := by
      apply eis_two
      nth_rewrite 2 [← sum_perm_inv stdLattice.rev (fun p hp => boxI_rev hp)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ => ?_
      change _ + Eisenstein.rot (p.2 + 3) = 0
      rw [Eisenstein.rot_add_three, add_neg_cancel]
    have := Finset.sum_sdiff (f := fun p : LDart => Eisenstein.rot p.2) hsub'
    rw [e1, e2, add_zero] at this
    exact this
  have h2 : ∑ d ∈ liftD P (boxI P.threshold), Eisenstein.rot (k d) = 0 := by
    have e1 := sum_faces_zero ((PhysicalDisk.gluedTriangulation P hvrot)) (liftM_fnext P) hk.fnext
    have e2 : ∑ d ∈ liftD P (boxM P.threshold) \ liftD P (boxI P.threshold),
        Eisenstein.rot (k d) = 0 := by
      rw [← h1]
      symm
      refine Finset.sum_bij (fun p hp => Sum.inr ⟨p, fun h =>
        (Finset.mem_sdiff.mp hp).2 (patch_boxI h)⟩) (fun p hp => ?_)
        (fun a _ b _ e => congrArg Subtype.val (Sum.inr.inj e)) (fun d hd => ?_) (fun p hp => ?_)
      · obtain ⟨a, b⟩ := Finset.mem_sdiff.mp hp
        exact Finset.mem_sdiff.mpr ⟨(inr_mem_liftD _).mpr a, fun h => b ((inr_mem_liftD _).mp h)⟩
      · obtain ⟨a, b⟩ := Finset.mem_sdiff.mp hd
        rcases d with d | ⟨p, hp⟩
        · exact absurd (inl_mem_liftD d) b
        · exact ⟨p, Finset.mem_sdiff.mpr ⟨(inr_mem_liftD _).mp a, fun h =>
            b ((inr_mem_liftD _).mpr h)⟩, rfl⟩
      · rw [hout _ _ (Finset.mem_sdiff.mp hp).2]
    have := Finset.sum_sdiff (f := fun d => Eisenstein.rot (k d)) hsub
    rw [e1, e2, zero_add] at this
    exact this
  let g : P.GluedD → Eisenstein := fun d => Eisenstein.rot (k d) + Eisenstein.rot (k (P.gluedRev d))
  have hgr : ∀ d, g (P.gluedRev d) = g d := fun d => by
    change _ + Eisenstein.rot (k (P.gluedRev (P.gluedRev d))) = _
    rw [hrr, add_comm]
  have hg : ∀ d, g d = Eisenstein.rot (k d) - Eisenstein.rot (k d + β d) := fun d => by
    change _ + Eisenstein.rot (k (P.gluedRev d)) = _
    rw [show k (P.gluedRev d) = k d + β d + 3 by rw [show k (P.gluedRev d) = _ from hk.rev d]; ring,
      Eisenstein.rot_add_three, sub_eq_add_neg]
  have h3 : ∑ d ∈ liftD P (boxI P.threshold), g d = 0 := by
    change ∑ d ∈ _, (_ + _) = _
    rw [Finset.sum_add_distrib, sum_perm_inv P.gluedRev liftI_rev fun d => Eisenstein.rot (k d), h2,
      add_zero]
  have hdisj : Disjoint S (S.image P.gluedRev) := by
    rw [Finset.disjoint_left]
    intro d hd h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    exact hS e he hd
  have h4 : ∑ d ∈ S ∪ S.image P.gluedRev, g d = 0 := by
    rw [← h3]
    refine Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_
    · rcases Finset.mem_union.mp hd with h | h
      · exact hI d h
      · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
        exact liftI_rev e (hI e he)
    · have : β d = 0 := by
        by_contra h
        refine hd (Finset.mem_union.mpr ((hβ d h).imp id fun h => ?_))
        exact Finset.mem_image.mpr ⟨_, h, hrr d⟩
      rw [hg, this, add_zero, sub_self]
  rw [Finset.sum_union hdisj, Finset.sum_image fun _ _ _ _ h => P.gluedRev.injective h] at h4
  simp only [hgr] at h4
  rw [← Finset.sum_congr rfl fun d _ => hg d]
  exact eis_two h4
def SlitProp {V D : Type*} [DecidableEq V] (T : DartTriangulation V D) (S : Finset D) : Prop :=
  IsConnected T → ∀ coreV : Finset V, (∀ v, v ∉ coreV → T.defect v = 0) →
    ∑ v ∈ coreV, T.defect v = 0 → (∀ d ∈ S, T.rev d ∉ S) → ∀ τ β : D → ZMod 6,
    (∀ d ∈ S, β d = τ d) → (∀ d, T.rev d ∈ S → β d = -τ (T.rev d)) →
    (∀ d, d ∉ S → T.rev d ∉ S → β d = 0) →
    (∀ v, (T.deg v : ZMod 6) = ∑ d ∈ T.dartFiber v, β d) →
    ∃ k, IsDir T β k ∧ ∑ d ∈ S, (Eisenstein.rot (k d) - Eisenstein.rot (k d + τ d)) = 0
include hvrot in
theorem slit (S : Finset P.GluedD) : SlitProp ((PhysicalDisk.gluedTriangulation P hvrot)) S := by
  classical
  intro hcon coreV hreg hsum hS τ β hβS hβr hβ0 hv
  let α : P.GluedD → ℤ := fun d => if d ∈ S then ((τ d).val : ℤ) else 0
  have hαβ : (fun d => ((α d - α (P.gluedRev d) : ℤ) : ZMod 6)) = β := by
    funext d
    by_cases h1 : d ∈ S
    · have h2 : P.gluedRev d ∉ S := hS d h1
      simp only [α, if_pos h1, if_neg h2, hβS d h1]; simp
    · by_cases h2 : P.gluedRev d ∈ S
      · have h3 : β d = -τ (P.gluedRev d) := hβr d h2
        simp only [α, if_neg h1, if_pos h2, h3]; simp
      · simp only [α, if_neg h1, if_neg h2, hβ0 d h1 h2]; simp
  obtain ⟨k, hk, F, hout⟩ := exists_dir P hvrot hcon coreV hreg hsum α
    (S.finite_toSet.subset fun d hd => by_contra fun h => hd (if_neg h))
    (fun v => (hv v).trans (Finset.sum_congr rfl fun d _ => (congrFun hαβ d).symm))
  have hk' : IsDir ((PhysicalDisk.gluedTriangulation P hvrot)) β k := hαβ ▸ hk
  refine ⟨k, hk', ?_⟩
  obtain ⟨R, hR, hbox⟩ := exists_box P (F ∪ S)
  obtain ⟨hv', he⟩ := enlarge_tri P hvrot R hR
  have hk'' : IsDir ((enlarge P R hR).gluedTriangulation hv') β k := he.symm ▸ hk'
  have := dir_closure (enlarge P R hR) hv' hk'' (fun p h hp => hout p h fun hF => hp
      (boxN_sub_boxI p ((inr_mem_liftD h).mp (hbox _ (Finset.mem_union_left _ hF))))) S
    (fun d hd => by rw [enlarge_rev]; exact hS d hd)
    (fun d hd => by
      rw [enlarge_rev]
      by_contra h
      push Not at h
      exact hd (hβ0 d h.1 h.2))
    (fun d hd => liftN_sub (P := enlarge P R hR) d (hbox d (Finset.mem_union_right _ hd)))
  rw [← this]
  exact Finset.sum_congr rfl fun d hd => by rw [hβS d hd]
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
theorem closes_glued {V_phys D_phys : Type*}
    [DecidableEq V_phys] [DecidableEq D_phys] [Fintype V_phys] [Fintype D_phys]
    (P : PhysicalDisk V_phys D_phys)
    (hvrot : ∀ d₁ d₂ : P.GluedD, P.gluedTail d₁ = P.gluedTail d₂ →
      ∃ n : ℕ, ((P.gluedFnext.symm.trans P.gluedRev) ^[n]) d₁ = d₂)
    (hcon : IsConnected (P.gluedTriangulation hvrot)) (coreV : Finset P.GluedV)
    (hreg : ∀ v, v ∉ coreV → (P.gluedTriangulation hvrot).defect v = 0)
    (hsum : ∑ v ∈ coreV, (P.gluedTriangulation hvrot).defect v = 0) :
    Closes (P.gluedTriangulation hvrot) := fun S β h1 h2 h3 h4 =>
  slit P hvrot S hcon coreV hreg hsum h1 β β (fun _ _ => rfl)
    (fun d _ => by rw [h2, neg_neg]) h3 h4
end ErdosOler.Structure
end
section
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
lemma dev_far (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) {S : Finset P.GluedD} {φ : P.GluedD → LDart}
    (h : Dev ((PhysicalDisk.gluedTriangulation P hvrot)) S φ) (hS : ∀ d ∈ S, d ∈ liftD P (boxN P.threshold)) :
    ∃ c t, ∀ p (hp : p ∉ P.patchDarts), p ∉ boxI P.threshold →
      φ (Sum.inr ⟨p, hp⟩) = isom c t p := by
  classical
  let R := P.threshold
  let q₀ : LDart := (⟨-(R : ℤ) - 1, -(R : ℤ) - 1⟩, 0)
  have hq₀M : q₀ ∈ boxM R := boxM_dir0.mpr (by omega)
  have hq₀I : q₀ ∉ boxI R := fun h => by have := boxI_dir0.mp h; omega
  have hq₀ : q₀ ∉ P.patchDarts := fun h => hq₀I (patch_boxI h)
  set c := (φ (Sum.inr ⟨q₀, hq₀⟩)).2 with hc
  set t := (φ (Sum.inr ⟨q₀, hq₀⟩)).1 - Eisenstein.rot c * q₀.1 with ht
  let Q : LDart → Prop := fun p => ∀ h : p ∉ P.patchDarts, φ (Sum.inr ⟨p, h⟩) = isom c t p
  have hfn : ∀ d, φ (P.gluedFnext d) = stdFnext (φ d) := h.fnext
  have stepf : ∀ p, Q p → Q (stdFnext p) := fun p hQ hp => by
    have hp' : p ∉ P.patchDarts := fun h' => hp (P.patch_fnext p h')
    refine (hfn (Sum.inr ⟨p, hp'⟩)).trans ?_
    rw [hQ hp', isom_fnext]
  have hrev : ∀ p (hp : p ∉ P.patchDarts) (hr : stdRev p ∉ P.patchDarts), p ∉ boxN R →
      φ (Sum.inr ⟨stdRev p, hr⟩) = stdRev (φ (Sum.inr ⟨p, hp⟩)) := fun p hp hr hf => by
    have := h.rev (Sum.inr ⟨p, hp⟩) fun h' => hf ((inr_mem_liftD hp).mp (hS _ h'))
    rwa [show ((PhysicalDisk.gluedTriangulation P hvrot)).rev (Sum.inr ⟨p, hp⟩) = Sum.inr ⟨stdRev p, hr⟩ from gluedRev_inr hp hr] at this
  have hQ : RingRel R Q := by
    refine ⟨fun p => ⟨stepf p, fun h => ?_⟩, fun p hf hI => ?_⟩
    · have := stepf _ (stepf _ h)
      rwa [show stdFnext (stdFnext (stdFnext p)) = p from stdLattice.fnext_cube p] at this
    · have hp : p ∉ P.patchDarts := fun h => hf (patch_boxN h)
      have hr := stdRev_far hf
      have h1 := hrev p hp hr hf
      constructor
      · intro h _
        have h2 := h hr
        rw [h1, isom_rev] at h2
        exact stdRev.injective h2
      · intro h _
        rw [h1, h hp, isom_rev]
  have hring : ∀ p, p ∈ boxM R → p ∉ boxI R → Q p := fun p hM hI =>
    (ring_link hQ p hM hI).mpr fun _ => Prod.ext
      (by change _ = Eisenstein.rot c * q₀.1 + t; rw [ht]; ring)
      (by change c = 0 + c; ring)
  let G : P.GluedD → LDart := fun d => if d ∈ liftD P (boxM R) then φ d else
    Sum.elim (fun _ => φ d) (fun p => isom c t p.1) d
  have hval : ∀ q (hq : q ∉ P.patchDarts), q ∉ boxI R → G (Sum.inr ⟨q, hq⟩) = isom c t q :=
    fun q hq hI => by
      change (if _ then _ else _) = _
      split_ifs with hm
      · exact hring q ((inr_mem_liftD hq).mp hm) hI hq
      · rfl
  have hGf : ∀ d, G (P.gluedFnext d) = stdFnext (G d) := by
    intro d
    by_cases h : d ∈ liftD P (boxM R)
    · change (if _ then _ else _) = stdFnext (if _ then _ else _)
      rw [if_pos (liftM_fnext P d h), if_pos h]; exact hfn d
    · have h' := notMem_of_invariant (σ := P.gluedFnext) (liftM_fnext P) h
      change (if _ then _ else _) = stdFnext (if _ then _ else _)
      rw [if_neg h', if_neg h]
      rcases d with d | ⟨p, hp⟩
      · exact absurd (inl_mem_liftD d) h
      · exact isom_fnext c t p
  have hagree : ∀ d, G d = φ d := by
    have hr : ∀ d, G d = φ d → G (P.gluedRev d) = φ (P.gluedRev d) := fun d hd => by
      by_cases h' : d ∈ liftD P (boxI R)
      · obtain ⟨-, h2⟩ := (mem_liftI_iff d).mp h'
        exact if_pos h2
      · obtain ⟨p, hp, hr, rfl, e, h1, h2⟩ := far_edge h'
        rw [inr_mem_liftD] at h'
        have h3 : stdRev p ∉ boxI R := fun h3 => h' (by
          have := boxI_rev h3; rwa [stdRev_stdRev] at this)
        rw [e, hval _ hr h3, hrev p hp hr h1, ← hd, hval _ hp h', isom_rev]
    refine hcon.all_darts (Q := fun d => G d = φ d) (fun d hd => ?_) hr
      (d₀ := Sum.inr ⟨q₀, hq₀⟩) (if_pos ((inr_mem_liftD hq₀).mpr hq₀M))
    rw [DartTriangulation.vrot_apply, DartTriangulation.fnext_symm_eq]
    refine hr _ ?_
    change G (P.gluedFnext (P.gluedFnext d)) = φ (P.gluedFnext (P.gluedFnext d))
    rw [hGf, hGf, hd, hfn, hfn]
  exact ⟨c, t, fun p hp hI => (hagree _).symm.trans (hval p hp hI)⟩
lemma counts_near (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) {S : Finset P.GluedD} {φ : P.GluedD → LDart}
    (h : Dev ((PhysicalDisk.gluedTriangulation P hvrot)) S φ) (hS : ∀ d ∈ S, d ∈ liftD P (boxN P.threshold)) :
    (∀ l, {d | φ d = l}.Finite) ∧ ∃ F₀ : Finset LDart, (∀ l, l ∉ F₀ → {d | φ d = l}.ncard = 1) ∧
      ∀ F : Finset LDart, F₀ ⊆ F → ∑ l ∈ F, {d | φ d = l}.ncard + 6 = F.card := by
  classical
  obtain ⟨c, t, hφ⟩ := dev_far P hvrot hcon h hS
  let R := P.threshold
  let g := isom c t
  have far : ∀ d, d ∉ liftD P (boxM R) → ∃ p, ∃ hp : p ∉ P.patchDarts, p ∉ boxM R ∧
      d = Sum.inr ⟨p, hp⟩ ∧ φ d = g p := by
    rintro (d | ⟨p, hp⟩) hd
    · exact absurd (inl_mem_liftD d) hd
    · rw [inr_mem_liftD] at hd
      exact ⟨p, hp, hd, rfl, hφ p hp fun h => hd ((mem_boxI_iff p).mp h).1⟩
  have hF₀ : ∀ l, l ∉ (liftD P (boxM R)).image φ ∪ (boxM R).image g →
      {d | φ d = l}.ncard = 1 := by
    intro l hl
    rw [Finset.mem_union, not_or] at hl
    have hp : g.symm l ∉ boxM R := fun h =>
      hl.2 (Finset.mem_image.mpr ⟨_, h, g.apply_symm_apply l⟩)
    have hp' : g.symm l ∉ P.patchDarts := fun h => hp (patch_boxM h)
    refine Set.ncard_eq_one.mpr ⟨Sum.inr ⟨_, hp'⟩, ?_⟩
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hd
      by_cases hM : d ∈ liftD P (boxM R)
      · exact (hl.1 (Finset.mem_image.mpr ⟨d, hM, hd⟩)).elim
      · obtain ⟨p, h1, -, rfl, h2⟩ := far d hM
        have : p = g.symm l := by rw [← hd, h2, g.symm_apply_apply]
        subst this; rfl
    · rintro rfl
      exact (hφ _ hp' fun h => hp ((mem_boxI_iff _).mp h).1).trans (g.apply_symm_apply l)
  refine ⟨fun l => ?_, _, hF₀, fun F hF => ?_⟩
  · refine ((liftD P (boxM R)).finite_toSet.union (Set.Subsingleton.finite
      (s := {d | φ d = l ∧ d ∉ liftD P (boxM R)}) ?_)).subset fun d hd => ?_
    · rintro d ⟨h1, h2⟩ e ⟨h3, h4⟩
      obtain ⟨p, h5, -, rfl, h6⟩ := far d h2
      obtain ⟨q, h7, -, rfl, h8⟩ := far e h4
      have : p = q := g.injective (by rw [← h6, ← h8, h1, h3])
      subst this; rfl
    · by_cases hM : d ∈ liftD P (boxM R)
      · exact Or.inl hM
      · exact Or.inr ⟨hd, hM⟩
  · let E := F.image g.symm
    have hE : ∀ p, p ∈ E ↔ g p ∈ F := fun p => by
      simp only [E, Finset.mem_image]
      exact ⟨fun ⟨l, h1, h2⟩ => by rwa [← h2, g.apply_symm_apply],
        fun h => ⟨_, h, g.symm_apply_apply p⟩⟩
    have hME : boxM R ⊆ E := fun p hp => (hE p).mpr
      (hF (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    have hmem : ∀ d, d ∈ liftD P E ↔ φ d ∈ F := by
      intro d
      by_cases hM : d ∈ liftD P (boxM R)
      · refine iff_of_true ?_ (hF (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hM)))
        rcases d with d | ⟨p, hp⟩
        · exact inl_mem_liftD d
        · rw [inr_mem_liftD] at hM ⊢; exact hME hM
      · obtain ⟨p, hp, -, rfl, h2⟩ := far d hM
        rw [inr_mem_liftD, hE, h2]
    have h1 := liftD_card (P := P) (S := E) (patch_boxM.trans hME)
    have h2 := Finset.card_eq_sum_card_fiberwise (f := φ) (s := liftD P E) (t := F)
      fun d hd => (hmem d).mp hd
    rw [Finset.card_image_of_injective _ g.symm.injective, h2] at h1
    rw [← h1]
    refine congrArg (· + 6) (Finset.sum_congr rfl fun l hl => ?_)
    rw [← Set.ncard_coe_finset]
    congr 1
    ext d
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    exact ⟨fun h => ⟨(hmem d).mpr (h ▸ hl), h⟩, fun h => h.2⟩
include hvrot in
theorem counts_glued (hcon : IsConnected ((PhysicalDisk.gluedTriangulation P hvrot))) : Counts ((PhysicalDisk.gluedTriangulation P hvrot)) := by
  classical
  intro S φ h
  obtain ⟨R, hR, hbox⟩ := exists_box P S
  obtain ⟨hv', he⟩ := enlarge_tri P hvrot R hR
  have hcon' : IsConnected ((enlarge P R hR).gluedTriangulation hv') := he ▸ hcon
  have h' : Dev ((enlarge P R hR).gluedTriangulation hv') S φ := he ▸ h
  exact counts_near (enlarge P R hR) hv' hcon' h' hbox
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
end
section
end
section
namespace ErdosOler.M1
open Real Set Finset
noncomputable def b : ℝ := 2 / Real.sqrt 3
noncomputable def degToRad (t : ℝ) : ℝ := t * Real.pi / 180
noncomputable def radToDeg (x : ℝ) : ℝ := x * 180 / Real.pi
noncomputable def cosDeg (t : ℝ) : ℝ := Real.cos (degToRad t)
noncomputable def arcsinDeg (u : ℝ) : ℝ := radToDeg (Real.arcsin u)
end ErdosOler.M1
end
section
namespace ErdosOler.M1
open Real Set
noncomputable def H (x : ℝ) : ℝ := 15 * min (x - 1) 1
noncomputable def g (t : ℝ) : ℝ := 115 + t - 100 * b * cosDeg t
noncomputable def gPos (t : ℝ) : ℝ := max 0 (g t)
noncomputable def p (x θ : ℝ) : ℝ :=
  if θ > 90 then -gPos (θ - 90)
  else gPos (min (90 - θ) (arcsinDeg (min 1 (max (x - 2) 0) / 2)))
end ErdosOler.M1
end
section
end
section
end
section
end
section
end
namespace ErdosOler.Structure
open ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct
section Iso
variable {V D V' D' : Type*} {T : DartTriangulation V D} {T' : DartTriangulation V' D'} (F : D ≃ D') (G : V ≃ V')
  (h1 : ∀ d, T'.tail (F d) = G (T.tail d)) (h2 : ∀ d, F (T.rev d) = T'.rev (F d))
  (h3 : ∀ d, F (T.fnext d) = T'.fnext (F d))
include h1
lemma iso_fib {M : Type*} [AddCommMonoid M] (c : D' → M) (v : V) :
    ∑ d ∈ T.dartFiber v, c (F d) = ∑ d ∈ T'.dartFiber (G v), c d :=
  Finset.sum_equiv F (fun d => by
    rw [DartTriangulation.mem_dartFiber, DartTriangulation.mem_dartFiber, h1, G.injective.eq_iff]) fun _ _ => rfl
lemma iso_deg (v : V) : T'.deg (G v) = T.deg v :=
  (Finset.card_equiv F fun d => by
    rw [DartTriangulation.mem_dartFiber, DartTriangulation.mem_dartFiber, h1, G.injective.eq_iff]).symm
include h2
lemma iso_conn (h : IsConnected T') : IsConnected T := by
  intro u v
  have := (h (G u) (G v)).lift G.symm (p := T.Adj) fun x y ⟨d, hd, hd'⟩ => by
    refine ⟨F.symm d, G.injective ?_, G.injective ?_⟩
    · rw [← h1, F.apply_symm_apply, hd, G.apply_symm_apply]
    · change G (T.tail (T.rev _)) = _
      rw [← h1, h2, F.apply_symm_apply, G.apply_symm_apply]; exact hd'
  change Relation.ReflTransGen T.Adj (G.symm (G u)) (G.symm (G v)) at this
  rwa [G.symm_apply_apply, G.symm_apply_apply] at this
include h3
lemma iso_exact (h : Exact T) : Exact T' := by
  intro c c1 c2 c3
  obtain ⟨p, p1, p2, p3⟩ := h (fun d => c (F d)) (c1.preimage F.injective.injOn)
    (fun d => by rw [h2, c2]) (fun v => by rw [iso_fib F G h1 c]; exact c3 _)
  refine ⟨fun d => p (F.symm d), p1.preimage F.symm.injective.injOn, fun d => ?_, fun d => ?_⟩
  · obtain ⟨d, rfl⟩ := F.surjective d
    try dsimp only
    rw [← h3, F.symm_apply_apply, F.symm_apply_apply, p2]
  · obtain ⟨d, rfl⟩ := F.surjective d
    try dsimp only
    rw [← h2, F.symm_apply_apply, F.symm_apply_apply, p3]
lemma iso_closes (h : Closes T) : Closes T' := by
  intro S b b1 b2 b3 b4
  have hm : ∀ d, d ∈ S.map F.symm.toEmbedding ↔ F d ∈ S := fun d => by
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  obtain ⟨k, k1, k2⟩ := h (S.map F.symm.toEmbedding) (fun d => b (F d))
    (fun d hd => by rw [hm] at hd ⊢; rw [h2]; exact b1 _ hd) (fun d => by rw [h2, b2])
    (fun d hd hd' => by rw [hm] at hd hd'; rw [h2] at hd'; exact b3 _ hd hd')
    (fun v => by rw [iso_fib F G h1 b, ← iso_deg F G h1]; exact b4 _)
  refine ⟨fun d => k (F.symm d), ⟨fun d => ?_, fun d => ?_⟩, ?_⟩
  · obtain ⟨d, rfl⟩ := F.surjective d
    try dsimp only
    rw [← h3, F.symm_apply_apply, F.symm_apply_apply]; exact k1.fnext d
  · obtain ⟨d, rfl⟩ := F.surjective d
    try dsimp only
    rw [← h2, F.symm_apply_apply, F.symm_apply_apply]; exact k1.rev d
  · rw [Finset.sum_map] at k2
    simpa using k2
omit h1 in
include h2 h3 in
lemma iso_counts (h : Counts T) : Counts T' := by
  classical
  intro S p hp
  have hm : ∀ d, d ∈ S.map F.symm.toEmbedding ↔ F d ∈ S := fun d => by
    rw [Finset.mem_map_equiv, Equiv.symm_symm]
  have e : ∀ l, {d | p d = l} = F '' {d | p (F d) = l} := fun l => by
    ext d; obtain ⟨d, rfl⟩ := F.surjective d; simp
  obtain ⟨q1, X, q2, q3⟩ := h (S.map F.symm.toEmbedding) (fun d => p (F d))
    ⟨fun d => by rw [h3]; exact hp.fnext _, fun d hd => by rw [hm] at hd; rw [h2]; exact hp.rev _ hd,
      fun d hd => by rw [hm] at hd ⊢; rw [h2]; exact hp.symm _ hd⟩
  have e' : ∀ l, {d | p d = l}.ncard = {d | p (F d) = l}.ncard := fun l => by
    rw [e, Set.ncard_image_of_injective _ F.injective]
  refine ⟨fun l => by rw [e]; exact (q1 l).image _, X, fun l hl => by rw [e']; exact q2 l hl, fun Y hY => ?_⟩
  rw [← q3 Y hY]
  exact congrArg (· + 6) (Finset.sum_congr rfl fun l _ => e' l)
end Iso
/-- A surface that is the lattice off a finite set. -/
structure Raw {V B : Type} (t : B → V) (r f : Equiv.Perm B) (E : Finset B) (Q : Finset LDart) (a : B → LDart) :
    Prop where
  rr : ∀ d, r (r d) = d
  fff : ∀ d, f (f (f d)) = d
  tf : ∀ d, t (f d) = t (r d)
  loop : ∀ d, t d ≠ t (r d)
  rot : ∀ d b, t d = t b → ∃ n : ℕ, (r ∘ f.symm)^[n] d = b
  conn : ∀ x y, Relation.ReflTransGen (fun x y => ∃ d, t d = x ∧ t (r d) = y) x y
  dart : ∀ v, ∃ d, t d = v
  fin : ∀ v, {d | t d = v}.Finite
  card : E.card + 6 = Q.card
  aQ : ∀ d ∉ E, a d ∉ Q
  fE : ∀ d ∉ E, f d ∉ E
  af : ∀ d ∉ E, a (f d) = stdFnext (a d)
  ri : ∀ d ∉ E, r d ∈ E → stdRev (a d) ∈ Q
  ro : ∀ d ∉ E, r d ∉ E → a (r d) = stdRev (a d)
  inj : ∀ d ∉ E, ∀ b ∉ E, a d = a b → d = b
  tl : ∀ d ∉ E, ∀ b ∉ E, (a d).1 = (a b).1 ↔ t d = t b
  surj : ∀ p ∉ Q, ∃ d ∉ E, a d = p
  box : ∀ p ∈ Q, 2 ≤ p.1.re ∧ 2 ≤ p.1.im
namespace Raw
variable {V B : Type} {t : B → V} {r f : Equiv.Perm B} {E : Finset B} {Q : Finset LDart} {a : B → LDart}
  (H : Raw t r f E Q a)
include H
lemma fne (d : B) : f d ≠ d := fun h => H.loop d (by rw [← H.tf, h])
lemma rne (d : B) : r d ≠ d := fun h => H.loop d (by rw [h])
lemma fE' (d : B) (hd : d ∈ E) : f d ∈ E := by
  by_contra h
  exact H.fE _ (H.fE _ h) (by rw [H.fff]; exact hd)
lemma fE'' (d : B) (hd : d ∈ E) : f.symm d ∈ E := by
  by_contra h
  exact H.fE _ h (by rw [f.apply_symm_apply]; exact hd)
lemma patch (p : LDart) (hp : p ∈ Q) : stdFnext p ∈ Q := by
  by_contra h
  obtain ⟨d, hd, e⟩ := H.surj _ h
  have h1 := H.af _ hd
  have h2 := H.af _ (H.fE _ hd)
  rw [h1, e] at h2
  refine H.aQ _ (H.fE _ (H.fE _ hd)) ?_
  rw [h2]
  exact (stdLattice.fnext_cube p).symm ▸ hp
/-- The triangulation itself. -/
def tri : DartTriangulation V B where
  tail := t
  rev := r
  fnext := f
  rev_rev := H.rr
  rev_ne := H.rne
  fnext_cube := H.fff
  fnext_ne := H.fne
  tail_fnext := H.tf
  fiber_finite := H.fin
  vrot_transitive := H.rot
  nonempty_fiber := H.dart
noncomputable def pre (p : LDart) (hp : p ∉ Q) : B := (H.surj p hp).choose
lemma pre_out (p : LDart) (hp : p ∉ Q) : H.pre p hp ∉ E := (H.surj p hp).choose_spec.1
lemma pre_a (p : LDart) (hp : p ∉ Q) : a (H.pre p hp) = p := (H.surj p hp).choose_spec.2
lemma pre_eq (p : LDart) (hp : p ∉ Q) (d : B) (hd : d ∉ E) (e : a d = p) : H.pre p hp = d :=
  H.inj _ (H.pre_out p hp) _ hd ((H.pre_a p hp).trans e.symm)
lemma pre_rev (p : LDart) (hp : p ∉ Q) (h : stdRev p ∈ Q) : r (H.pre p hp) ∈ E := by
  by_contra h'
  have := H.ro _ (H.pre_out p hp) h'
  rw [H.pre_a] at this
  exact H.aQ _ h' (this ▸ h)
lemma seam_mem (d : B) (hd : d ∈ E) (h : r d ∉ E) : stdRev (a (r d)) ∈ Q :=
  H.ri _ h (by rw [H.rr]; exact hd)
end Raw
open Classical in
/-- The lattice point of a vertex that has a dart off the finite set. -/
noncomputable def place {V B : Type} (t : B → V) (E : Finset B) (a : B → LDart) (v : V) : Option Eisenstein :=
  if h : ∃ d, d ∉ E ∧ t d = v then some (a h.choose).1 else none
namespace Raw
variable {V B : Type} {t : B → V} {r f : Equiv.Perm B} {E : Finset B} {Q : Finset LDart} {a : B → LDart}
  (H : Raw t r f E Q a)
include H
lemma place_some (d : B) (hd : d ∉ E) : place t E a (t d) = some (a d).1 := by
  have h : ∃ b, b ∉ E ∧ t b = t d := ⟨d, hd, rfl⟩
  unfold place
  rw [dif_pos h]
  exact congrArg some ((H.tl _ h.choose_spec.1 _ hd).mpr h.choose_spec.2)
omit H in
lemma place_none (d : B) (h : place t E a (t d) = none) : d ∈ E := by
  by_contra hd
  have h' : ∃ b, b ∉ E ∧ t b = t d := ⟨d, hd, rfl⟩
  unfold place at h
  rw [dif_pos h'] at h
  cases h
omit H in
lemma place_ext (v : V) (z : Eisenstein) (h : place t E a v = some z) : ∃ d ∉ E, t d = v ∧ (a d).1 = z := by
  unfold place at h
  split_ifs at h with h'
  exact ⟨_, h'.choose_spec.1, h'.choose_spec.2, Option.some.inj h⟩
variable [DecidableEq V] [DecidableEq B]
/-- The finite part, as a disk. -/
noncomputable def disk (N : ℕ) (hN : ∀ p ∈ Q, p.1.re + p.1.im + 3 ≤ N) :
    PhysicalDisk {v // v ∈ E.image t} {d // d ∈ E} where
  patchDarts := Q
  patch_fnext := H.patch
  threshold := N
  patch_sub_stdTriangle R hR p hp := by
    have h1 := H.box p hp
    have h2 := hN p hp
    rw [mem_stdTriangleDarts]
    unfold isStdTriangleDart
    split_ifs <;> omega
  patch_disj_bdy R hR p hp := by
    have key : ∀ q : LDart, (q.1.re < 2 ∨ q.1.im < 2 ∨ (R : ℤ) ≤ q.1.re + q.1.im) → q ∉ Q := by
      intro q h hq
      have h1 := H.box q hq
      have h2 := hN q hq
      omega
    unfold stdTriangleBoundary at hp
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hp
    rcases hp with (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
    · exact ⟨key _ (Or.inr (Or.inl (by change (0 : ℤ) < 2; omega))),
        key _ (Or.inr (Or.inl (by change (0 : ℤ) + 0 < 2; omega)))⟩
    · exact ⟨key _ (Or.inr (Or.inr (by change (R : ℤ) ≤ R - i + i; omega))),
        key _ (Or.inr (Or.inr (by change (R : ℤ) ≤ R - i + -1 + (i + 1); omega)))⟩
    · exact ⟨key _ (Or.inl (by change (0 : ℤ) < 2; omega)),
        key _ (Or.inl (by change (0 : ℤ) + 0 < 2; omega))⟩
  dart_deficit := by rw [Fintype.card_coe]; exact H.card
  tail d := ⟨t d.1, Finset.mem_image_of_mem t d.2⟩
  fnext := ⟨fun d => ⟨f d.1, H.fE' _ d.2⟩, fun d => ⟨f.symm d.1, H.fE'' _ d.2⟩,
    fun d => Subtype.ext (f.symm_apply_apply _), fun d => Subtype.ext (f.apply_symm_apply _)⟩
  fnext_cube d := Subtype.ext (H.fff d.1)
  fnext_ne d h := H.fne d.1 (congrArg Subtype.val h)
  isBdy d := r d.1 ∉ E
  intRev := ⟨fun d => ⟨⟨r d.1.1, not_not.mp d.2⟩, not_not.mpr (by rw [H.rr]; exact d.1.2)⟩,
    fun d => ⟨⟨r d.1.1, not_not.mp d.2⟩, not_not.mpr (by rw [H.rr]; exact d.1.2)⟩,
    fun d => Subtype.ext (Subtype.ext (H.rr _)), fun d => Subtype.ext (Subtype.ext (H.rr _))⟩
  intRev_invol d := Subtype.ext (Subtype.ext (H.rr _))
  intRev_ne d h := H.rne d.1.1 (congrArg (fun x => x.1.1) h)
  tail_fnext_int d := Subtype.ext (H.tf _)
  seamEquiv :=
    { toFun := fun d => ⟨stdRev (a (r d.1.1)), H.seam_mem _ d.1.2 d.2, by
        rw [show stdRev (stdRev (a (r d.1.1))) = a (r d.1.1) from stdLattice.rev_rev _]; exact H.aQ _ d.2⟩
      invFun := fun p => ⟨⟨r (H.pre (stdRev p.1) p.2.2), H.pre_rev _ _ (by
          rw [show stdRev (stdRev p.1) = p.1 from stdLattice.rev_rev _]; exact p.2.1)⟩, by
        change r (r _) ∉ E
        rw [H.rr]; exact H.pre_out _ _⟩
      left_inv := fun d => by
        apply Subtype.ext; apply Subtype.ext
        exact (congrArg r (H.pre_eq _ _ (r d.1.1) d.2 (stdLattice.rev_rev _).symm)).trans (H.rr _)
      right_inv := fun p => by
        apply Subtype.ext
        exact (congrArg stdRev ((congrArg a (H.rr _)).trans (H.pre_a _ _))).trans (stdLattice.rev_rev _) }
  vMap v := place t E a v.1
  seam_tail d := by
    change place t E a (t d.1.1) = some (stdRev (a (r d.1.1))).1
    have e : t d.1.1 = t (f (r d.1.1)) := by rw [H.tf, H.rr]
    rw [e, H.place_some _ (H.fE _ d.2), H.af _ d.2]; rfl
  seam_head d := by
    change place t E a (t (f d.1.1)) = some (stdRev (stdRev (a (r d.1.1)))).1
    rw [H.tf, H.place_some _ d.2, show stdRev (stdRev (a (r d.1.1))) = a (r d.1.1) from stdLattice.rev_rev _]
  vMap_ext v z h := by
    obtain ⟨d, hd, -, rfl⟩ := place_ext v.1 z h
    exact ⟨(a d).2, H.aQ d hd⟩
  nonempty_int_fiber v _ := by
    obtain ⟨d, hd, e⟩ := Finset.mem_image.mp v.2
    exact ⟨⟨d, hd⟩, Subtype.ext e⟩
variable (N : ℕ) (hN : ∀ p ∈ Q, p.1.re + p.1.im + 3 ≤ N)
noncomputable def dartMap : (H.disk N hN).GluedD → B
  | Sum.inl d => d.1
  | Sum.inr p => H.pre p.1 p.2
lemma dartMap_bij : Function.Bijective (H.dartMap N hN) := by
  constructor
  · rintro (d | p) (d' | p') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd (show H.pre p'.1 p'.2 ∈ E from (show d.1 = H.pre p'.1 p'.2 from h) ▸ d.2) (H.pre_out _ _)
    · exact absurd (show H.pre p.1 p.2 ∈ E from (show H.pre p.1 p.2 = d'.1 from h) ▸ d'.2) (H.pre_out _ _)
    · have := congrArg a (show H.pre p.1 p.2 = H.pre p'.1 p'.2 from h)
      exact congrArg Sum.inr (Subtype.ext ((H.pre_a _ _).symm.trans (this.trans (H.pre_a _ _))))
  · intro b
    by_cases hb : b ∈ E
    · exact ⟨Sum.inl ⟨b, hb⟩, rfl⟩
    · exact ⟨Sum.inr ⟨a b, H.aQ b hb⟩, H.pre_eq _ (H.aQ b hb) b hb rfl⟩
lemma dartMap_inr (p : { p // p ∉ (H.disk N hN).patchDarts }) (d : B) (hd : d ∉ E) (e : a d = p.1) :
    H.dartMap N hN (Sum.inr p) = d := H.pre_eq _ p.2 d hd e
lemma dartMap_a (p : { p // p ∉ (H.disk N hN).patchDarts }) : a (H.dartMap N hN (Sum.inr p)) = p.1 := H.pre_a _ p.2
lemma dartMap_out (p : { p // p ∉ (H.disk N hN).patchDarts }) : H.dartMap N hN (Sum.inr p) ∉ E := H.pre_out _ p.2
lemma dartMap_fnext (x : (H.disk N hN).GluedD) :
    H.dartMap N hN ((H.disk N hN).gluedFnext x) = f (H.dartMap N hN x) := by
  rcases x with d | p
  · rfl
  · exact H.dartMap_inr N hN _ _ (H.fE _ (H.dartMap_out N hN p))
      ((H.af _ (H.dartMap_out N hN p)).trans (congrArg stdFnext (H.dartMap_a N hN p)))
lemma dartMap_rev (x : (H.disk N hN).GluedD) :
    H.dartMap N hN ((H.disk N hN).gluedRev x) = r (H.dartMap N hN x) := by
  rcases x with d | p
  · change H.dartMap N hN ((H.disk N hN).gluedRevFun (Sum.inl d)) = r d.1
    dsimp only [PhysicalDisk.gluedRevFun]
    split_ifs with h
    · exact H.dartMap_inr N hN _ _ h (stdLattice.rev_rev _).symm
    · rfl
  · change H.dartMap N hN ((H.disk N hN).gluedRevFun (Sum.inr p)) = _
    dsimp only [PhysicalDisk.gluedRevFun]
    split_ifs with h
    · exact congrArg r (H.pre_eq _ _ _ (H.dartMap_out N hN p) ((H.dartMap_a N hN p).trans (stdLattice.rev_rev _).symm))
    · have h' : r (H.dartMap N hN (Sum.inr p)) ∉ E := fun h' => h (by
        have := H.ri _ (H.dartMap_out N hN p) h'
        rwa [H.dartMap_a] at this)
      exact H.dartMap_inr N hN _ _ h' ((H.ro _ (H.dartMap_out N hN p) h').trans (congrArg stdRev (H.dartMap_a N hN p)))
noncomputable def vertMap : (H.disk N hN).GluedV → V
  | Sum.inl v => v.1.1
  | Sum.inr z => t (H.pre (z.1, z.2.choose) z.2.choose_spec)
lemma vertMap_inr (z : (H.disk N hN).ExtLatV) : ∃ b ∉ E, H.vertMap N hN (Sum.inr z) = t b ∧ (a b).1 = z.1 :=
  ⟨_, H.pre_out _ z.2.choose_spec, rfl, congrArg Prod.fst (H.pre_a _ z.2.choose_spec)⟩
lemma vertMap_tail (x : (H.disk N hN).GluedD) :
    t (H.dartMap N hN x) = H.vertMap N hN ((H.disk N hN).gluedTail x) := by
  rcases x with d | p
  · change t d.1 = H.vertMap N hN ((H.disk N hN).embedV ((H.disk N hN).tail d))
    unfold PhysicalDisk.embedV
    split
    · rfl
    · rename_i z hz
      obtain ⟨b, hb, e, e'⟩ := place_ext _ z hz
      obtain ⟨b', hb', k, k'⟩ := H.vertMap_inr N hN ⟨z, (H.disk N hN).vMap_ext _ z hz⟩
      exact (show t b = t d.1 from e).symm.trans (((H.tl _ hb _ hb').mp (e'.trans k'.symm)).trans k.symm)
  · obtain ⟨b', hb', k, k'⟩ := H.vertMap_inr N hN ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
    exact ((H.tl _ (H.dartMap_out N hN p) _ hb').mp
      ((congrArg Prod.fst (H.dartMap_a N hN p)).trans k'.symm)).trans k.symm
lemma vertMap_bij : Function.Bijective (H.vertMap N hN) := by
  have no : ∀ (v : { v // (H.disk N hN).vMap v = none }) (p : LDart) (hp : p ∉ Q), v.1.1 ≠ t (H.pre p hp) := by
    intro v p hp h
    have hv : place t E a v.1.1 = none := v.2
    rw [h] at hv
    exact H.pre_out p hp (place_none _ hv)
  constructor
  · rintro (v | z) (v' | z') h
    · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h))
    · exact absurd h (no v _ _)
    · exact absurd h.symm (no v' _ _)
    · obtain ⟨b, hb, k, e⟩ := H.vertMap_inr N hN z
      obtain ⟨b', hb', k', e'⟩ := H.vertMap_inr N hN z'
      exact congrArg Sum.inr (Subtype.ext (e.symm.trans
        (((H.tl _ hb _ hb').mpr (k.symm.trans (h.trans k'))).trans e')))
  · intro v
    obtain ⟨b, rfl⟩ := H.dart v
    obtain ⟨x, rfl⟩ := (H.dartMap_bij N hN).2 b
    exact ⟨_, (H.vertMap_tail N hN x).symm⟩
lemma glued_rot (d₁ d₂ : (H.disk N hN).GluedD)
    (h : (H.disk N hN).gluedTail d₁ = (H.disk N hN).gluedTail d₂) :
    ∃ n : ℕ, (((H.disk N hN).gluedFnext.symm.trans (H.disk N hN).gluedRev) ^[n]) d₁ = d₂ := by
  have semi : Function.Semiconj (H.dartMap N hN)
      ((H.disk N hN).gluedFnext.symm.trans (H.disk N hN).gluedRev) (r ∘ f.symm) := by
    intro x
    obtain ⟨y, rfl⟩ := (H.disk N hN).gluedFnext.surjective x
    rw [Equiv.trans_apply, Equiv.symm_apply_apply, H.dartMap_rev, H.dartMap_fnext]
    simp
  obtain ⟨n, hn⟩ := H.rot (H.dartMap N hN d₁) (H.dartMap N hN d₂) (by
    rw [H.vertMap_tail, H.vertMap_tail, h])
  exact ⟨n, (H.dartMap_bij N hN).1 ((semi.iterate_right n d₁).trans hn)⟩
/-- Such a surface is a plane. -/
theorem plane (C : Finset V) (reg : ∀ v ∉ C, H.tri.defect v = 0) (sum : ∑ v ∈ C, H.tri.defect v = 0) :
    Exact H.tri ∧ Closes H.tri ∧ Counts H.tri := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p ∈ Q, p.1.re + p.1.im + 3 ≤ N := by
    obtain ⟨M, hM⟩ := (Q.image fun p => p.1.re + p.1.im + 3).bddAbove
    exact ⟨M.toNat, fun p hp => (hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))).trans (Int.self_le_toNat M)⟩
  let P := H.disk N hN
  let T := P.gluedTriangulation (H.glued_rot N hN)
  let F : P.GluedD ≃ B := Equiv.ofBijective _ (H.dartMap_bij N hN)
  let G : P.GluedV ≃ V := Equiv.ofBijective _ (H.vertMap_bij N hN)
  have h1 : ∀ d, H.tri.tail (F d) = G (T.tail d) := H.vertMap_tail N hN
  have h2 : ∀ d, F (T.rev d) = H.tri.rev (F d) := H.dartMap_rev N hN
  have h3 : ∀ d, F (T.fnext d) = H.tri.fnext (F d) := H.dartMap_fnext N hN
  have df : ∀ v, T.defect v = H.tri.defect (G v) := fun v => by
    unfold DartTriangulation.defect; rw [iso_deg F G h1]
  have hc : IsConnected T := iso_conn F G h1 h2 H.conn
  let C' := C.map G.symm.toEmbedding
  have hreg : ∀ v, v ∉ C' → T.defect v = 0 := fun v hv => by
    rw [df]; refine reg _ fun h => hv ?_
    rw [Finset.mem_map_equiv, Equiv.symm_symm]; exact h
  have hsum : ∑ v ∈ C', T.defect v = 0 := by
    rw [Finset.sum_map, ← sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [df]; exact congrArg _ (G.apply_symm_apply v)
  exact ⟨iso_exact F G h1 h2 h3 (exact_glued P (H.glued_rot N hN) C' ⟨hc, hreg, hsum⟩),
    iso_closes F G h1 h2 h3 (closes_glued P (H.glued_rot N hN) hc C' hreg hsum),
    iso_counts F h2 h3 (counts_glued P (H.glued_rot N hN) hc)⟩
end Raw
end ErdosOler.Structure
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
lemma pairHom_rot (i : ZMod 6) : pairHom (Eisenstein.rot i) =
    (![(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)] : Fin 6 → ℤ × ℤ) i := by
  change Fin 6 at i
  fin_cases i <;> rfl
/-- Lattice darts as pairs, moved by the same amount in both coordinates. -/
def move (M : ℤ) : (ℤ × ℤ) × ZMod 6 ≃ LDart where
  toFun p := (⟨p.1.1 + M, p.1.2 + M⟩, p.2)
  invFun p := ((p.1.re - M, p.1.im - M), p.2)
  left_inv p := by simp
  right_inv p := by simp
lemma move_add (M : ℤ) (p : (ℤ × ℤ) × ZMod 6) (i : ZMod 6) :
    move M (p.1 + (![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] : Fin 6 → ℤ × ℤ) p.2, i) = ((move M p).1 + Eisenstein.rot p.2, i) := by
  have h := pairHom_rot p.2
  refine Prod.ext (Eisenstein.ext ?_ ?_) rfl
  · change p.1.1 + _ + M = p.1.1 + M + (Eisenstein.rot p.2).re
    rw [← h]; change p.1.1 + (Eisenstein.rot p.2).re + M = _; ring
  · change p.1.2 + _ + M = p.1.2 + M + (Eisenstein.rot p.2).im
    rw [← h]; change p.1.2 + (Eisenstein.rot p.2).im + M = _; ring
end ErdosOler.Structure
open ErdosOler.Structure ErdosOler.M2 ErdosOler.M3 ErdosOler.M4 ErdosOler.M6Struct Finset in
theorem planeRaw : ∀(V B:Type)(t:B→V)(r f:Equiv.Perm B)(C:Finset V)(E:Finset B)(Q:Finset _)(a:B→(ℤ×ℤ)×ZMod 6),let g v:={d|t d=v}.ncard;let A x y:=∃d,t d=x∧t (r d)=y;let z:ZMod 6→ℤ×ℤ:=![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)];(∀v,4≤g v∧(v∉C→ g v=6))∧∑v∈C,(g v-6:ℤ)=0∧(∀d,r (r d)=d∧f (f (f d))=d∧t (f d)=t (r d)∧t d≠t (r d))∧(∀d b,t d=t b→(t (r d)=t (r b)→d=b)∧∃n:ℕ,(r∘f.symm)^[n] d=b)∧(∀x y z,A x y→A y z→A z x→∃d,t d=x∧(t (f d)=y∧t (f (f d))=z∨t (f d)=z∧t (f (f d))=y))∧(∀x y,Relation.ReflTransGen A x y)∧#E+6=#Q∧(∀d∉E,let R:=((a d).1+z (a d).2,(a d).2+3);a d∉Q∧f d∉E∧a (f d)=(R.1,(a d).2+2)∧(r d∈E→R∈Q)∧(r d∉E→a (r d)=R)∧∀b∉E,(a d=a b→d=b)∧((a d).1=(a b).1↔t d=t b))∧(∀p∉Q,∃d∉E,a d=p)→
 (∀ c : B → ℤ, (Function.support c).Finite → (∀ d, c (r d) = -c d) → (∀ v, ∑ᶠ d ∈ {d | t d = v}, c d = 0) →
  ∃ p : B → ℤ, (Function.support p).Finite ∧ ∀ d, p (f d) = p d ∧ p (r d) = p d + c d) ∧
 (∀ (S : Finset B) (b : B → ZMod 6), (∀ d ∈ S, r d ∉ S) → (∀ d, b (r d) = -b d) →
  (∀ d, d ∉ S → r d ∉ S → b d = 0) → (∀ v, (g v : ZMod 6) = ∑ᶠ d ∈ {d | t d = v}, b d) →
  ∃ k : B → ZMod 6, (∀ d, k (f d) = k d + 2 ∧ k (r d) = k d + 3 + b d) ∧
   ∑ d ∈ S, (z (k d) - z (k d + b d)) = 0) ∧
 (∀ (S : Finset B) (p : B → (ℤ × ℤ) × ZMod 6), (∀ d, p (f d) = ((p d).1 + z (p d).2, (p d).2 + 2)) →
  (∀ d, d ∉ S → p (r d) = ((p d).1 + z (p d).2, (p d).2 + 3)) → (∀ d ∈ S, r d ∈ S) →
  (∀ l, {d | p d = l}.Finite) ∧ ∃ F : Finset ((ℤ × ℤ) × ZMod 6), (∀ l, l ∉ F → {d | p d = l}.ncard = 1) ∧
   ∀ G, F ⊆ G → ∑ l ∈ G, {d | p d = l}.ncard + 6 = #G) := by
  classical
  intro V D t r f C E Q a g A z ⟨deg, sum0, h1, h2, h3, h4, h5, h6, h7⟩
  have fin : ∀ v, {d | t d = v}.Finite := fun v =>
    Set.finite_of_ncard_ne_zero (by have := (deg v).1; change 4 ≤ {d | t d = v}.ncard at this; omega)
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ p ∈ Q, 2 ≤ p.1.1 + M ∧ 2 ≤ p.1.2 + M := by
    obtain ⟨M, hM⟩ := (Q.image fun p => max (2 - p.1.1) (2 - p.1.2)).bddAbove
    refine ⟨M, fun p hp => ?_⟩
    have := hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp))
    try dsimp only at this
    omega
  let s := move M
  have hQ : ∀ p, s p ∈ Q.map s.toEmbedding ↔ p ∈ Q := fun p => by simp
  have sn : ∀ p : (ℤ × ℤ) × ZMod 6, s (p.1 + z p.2, p.2 + 2) = stdFnext (s p) := fun p => move_add M p _
  have sr : ∀ p : (ℤ × ℤ) × ZMod 6, s (p.1 + z p.2, p.2 + 3) = stdRev (s p) := fun p => move_add M p _
  have H : Raw t r f E (Q.map s.toEmbedding) (fun d => s (a d)) :=
    { rr := fun d => (h1 d).1
      fff := fun d => (h1 d).2.1
      tf := fun d => (h1 d).2.2.1
      loop := fun d => (h1 d).2.2.2
      rot := fun d b h => (h2 d b h).2
      conn := h4
      dart := fun v => by
        have := (deg v).1
        exact Set.nonempty_of_ncard_ne_zero (s := {d | t d = v}) (by change 4 ≤ {d | t d = v}.ncard at this; omega)
      fin := fin
      card := by rw [card_map]; exact h5
      aQ := fun d hd => by rw [hQ]; exact (h6 d hd).1
      fE := fun d hd => (h6 d hd).2.1
      af := fun d hd => by rw [(h6 d hd).2.2.1]; exact sn _
      ri := fun d hd h => by rw [← sr, hQ]; exact (h6 d hd).2.2.2.1 h
      ro := fun d hd h => by rw [(h6 d hd).2.2.2.2.1 h]; exact sr _
      inj := fun d hd b hb h => ((h6 d hd).2.2.2.2.2 b hb).1 (s.injective h)
      tl := fun d hd b hb => by
        rw [← ((h6 d hd).2.2.2.2.2 b hb).2]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have e1 := congrArg Eisenstein.re h
          have e2 := congrArg Eisenstein.im h
          exact Prod.ext (add_right_cancel e1) (add_right_cancel e2)
        · change Eisenstein.mk ((a d).1.1 + M) ((a d).1.2 + M) = Eisenstein.mk ((a b).1.1 + M) ((a b).1.2 + M)
          rw [h]
      surj := fun p hp => by
        obtain ⟨p, rfl⟩ := s.surjective p
        rw [hQ] at hp
        obtain ⟨d, hd, e⟩ := h7 p hp
        exact ⟨d, hd, congrArg s e⟩
      box := fun p hp => by
        obtain ⟨p, rfl⟩ := s.surjective p
        exact hM p ((hQ p).mp hp) }
  have hg : ∀ v, g v = H.tri.deg v := fun v => Set.ncard_eq_toFinset_card _ (H.tri.fiber_finite v)
  have hs : ∀ {M : Type} [AddCommMonoid M] (b : D → M) v, ∑ᶠ d ∈ {d | t d = v}, b d = ∑ d ∈ H.tri.dartFiber v, b d :=
    fun b v => finsum_mem_eq_finite_toFinset_sum b (H.tri.fiber_finite v)
  obtain ⟨e1, e2, e3⟩ := H.plane C (fun v hv => by
      have := (deg v).2 hv
      rw [hg] at this
      unfold DartTriangulation.defect; omega) (by
      rw [← sum0]
      exact Finset.sum_congr rfl fun v _ => by rw [hg]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · intro c c1 c2 c3
    obtain ⟨p, p1, p2, p3⟩ := e1 c c1 c2 fun v => by rw [← hs]; exact c3 v
    exact ⟨p, p1, fun d => ⟨p2 d, p3 d⟩⟩
  · intro S b b1 b2 b3 b4
    obtain ⟨k, k1, k2⟩ := e2 S b b1 b2 b3 fun v => by rw [← hs, ← hg]; exact b4 v
    refine ⟨k, fun d => ⟨k1.fnext d, k1.rev d⟩, ?_⟩
    have := congrArg pairHom k2
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun d _ => ?_
    change _ = pairHom (Eisenstein.rot _ - Eisenstein.rot _)
    rw [map_sub, pairHom_rot, pairHom_rot]
  · intro S p p1 p2 p3
    have ez : ∀ l : LDart, pairOf (stdFnext l) = ((pairOf l).1 + z (pairOf l).2, (pairOf l).2 + 2) := fun l =>
      Prod.ext ((map_add pairHom _ _).trans (congrArg (pairHom l.1 + ·) (pairHom_rot l.2))) rfl
    have er : ∀ l : LDart, pairOf (stdRev l) = ((pairOf l).1 + z (pairOf l).2, (pairOf l).2 + 3) := fun l =>
      Prod.ext ((map_add pairHom _ _).trans (congrArg (pairHom l.1 + ·) (pairHom_rot l.2))) rfl
    have fib : ∀ l, {d | p d = l} = {d | pairOf.symm (p d) = pairOf.symm l} := fun l => by
      ext d; exact pairOf.symm.injective.eq_iff.symm
    obtain ⟨c1, F, c2, c3⟩ := e3 S (fun d => pairOf.symm (p d))
      ⟨fun d => pairOf.injective (by rw [ez, pairOf.apply_symm_apply, pairOf.apply_symm_apply]; exact p1 d),
        fun d hd => pairOf.injective (by rw [er, pairOf.apply_symm_apply, pairOf.apply_symm_apply]; exact p2 d hd), p3⟩
    refine ⟨fun l => by rw [fib]; exact c1 _, F.map pairOf.toEmbedding, fun l hl => ?_, fun G hG => ?_⟩
    · rw [fib]
      exact c2 _ fun hm => hl (Finset.mem_map.mpr ⟨_, hm, pairOf.apply_symm_apply l⟩)
    · have := c3 (G.map pairOf.symm.toEmbedding) fun l hl => Finset.mem_map.mpr
        ⟨pairOf l, hG (Finset.mem_map_of_mem _ hl), pairOf.symm_apply_apply l⟩
      rw [Finset.sum_map, Finset.card_map] at this
      rw [← this]
      exact congrArg (· + 6) (Finset.sum_congr rfl fun l _ => by rw [fib]; rfl)

theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := planeRaw
