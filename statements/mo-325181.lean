import Mathlib

/-!
# How to see the difference between an n-stack and an (n+1)-stack

Source: https://mathoverflow.net/questions/325181

The post asks for a visual insight into higher stacks, in particular for the geometric difference between a stack and a
2-stack, or between a 4-stack and a 5-stack. This file treats the basic examples, the `n`-stacks `B^n A` of an abelian group `A`,
in which there is locally one point, and only the `n`-fold automorphisms, the group `A`, are nontrivial.

A space `X` is given by a cover with nerve `K`, a set of finite sets of vertices. A section of `B^n A` over `X` is
an `n`-cocycle on `K` (gluing data), an isomorphism of two sections is an `(n-1)`-cochain whose coboundary is the difference, an
isomorphism of isomorphisms is an `(n-2)`-cochain, and so on. So sections up to isomorphism form the group `Hⁿ`, and
the `i`-fold automorphisms of a section, up to higher isomorphisms, form the group `Sect K A n i` which is the cohomology in
degree `n - i`. Here `ball m` is a simplex with `m + 1` vertices, and `sphere m` is the boundary of a simplex with `m + 2`
vertices, a triangulation of the sphere of dimension `m`.

`main` states:
1. Over a ball the `n`-stack `B^n A` has one section up to isomorphism (if `n ≥ 1`), and only its `n`-fold automorphisms `A`.
2. Over the sphere of dimension `m ≥ 1` the group of `i`-fold automorphisms is `A` for `i = n` and for `i = n - m`, and
   trivial otherwise.
3. So, for `A` nontrivial, `B^n A` has sections over the sphere of dimension `m` which are not isomorphic to the
   trivial one if and only if `m = n`. A stack `B A` is seen by circles, a 2-stack `B² A` is not seen by circles but by the
   sphere of dimension two, and a 4-stack and a 5-stack are distinguished by the spheres of dimension 4 and 5.
-/

namespace OMA.S_mo_325181

open Classical in
/-- The sign of the face of `s` opposite to the vertex `i`. -/
noncomputable def sg {N : ℕ} (i : Fin N) (s : Finset (Fin N)) : ℤ := (-1) ^ (s.filter (· < i)).card

/-- Cochains on `K`: functions on the simplices of `K` with `c` vertices, extended by zero. -/
def Coch {N : ℕ} (K : Set (Finset (Fin N))) (A : Type) [AddCommGroup A] (c : ℕ) : AddSubgroup (Finset (Fin N) → A) where
  carrier := {f | ∀ s, ¬ (s ∈ K ∧ s.card = c) → f s = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb s hs => by rw [Pi.add_apply, ha s hs, hb s hs, add_zero]
  neg_mem' := fun ha s hs => by rw [Pi.neg_apply, ha s hs, neg_zero]

open Classical in
/-- The simplicial coboundary. -/
noncomputable def d {N : ℕ} (K : Set (Finset (Fin N))) (A : Type) [AddCommGroup A] :
    (Finset (Fin N) → A) →+ (Finset (Fin N) → A) where
  toFun f s := if s ∈ K then ∑ i ∈ s, sg i s • f (s.erase i) else 0
  map_zero' := by funext s; simp
  map_add' f g := by
    funext s
    by_cases h : s ∈ K
    · simp [h, Finset.sum_add_distrib]
    · simp [h]

/-- Cocycles of degree `k`, that is on simplices with `k + 1` vertices. -/
noncomputable def Z {N : ℕ} (K : Set (Finset (Fin N))) (A : Type) [AddCommGroup A] (k : ℕ) : AddSubgroup (Finset (Fin N) → A) :=
  Coch K A (k + 1) ⊓ (d K A).ker

/-- The cohomology of `K` in degree `k`: cocycles modulo coboundaries of cochains of degree `k - 1`. -/
abbrev Coh {N : ℕ} (K : Set (Finset (Fin N))) (A : Type) [AddCommGroup A] (k : ℕ) : Type :=
  Z K A k ⧸ ((Coch K A k).map (d K A)).addSubgroupOf (Z K A k)

/-- For `i = 0` the sections of `B^n A` up to isomorphism, for `1 ≤ i ≤ n` the `i`-fold automorphisms of a section up to
isomorphism. -/
abbrev Sect {N : ℕ} (K : Set (Finset (Fin N))) (A : Type) [AddCommGroup A] (n i : ℕ) : Type := Coh K A (n - i)

/-- A simplex with `m + 1` vertices. -/
def ball (m : ℕ) : Set (Finset (Fin (m + 1))) := {s | s.Nonempty}

/-- The sphere of dimension `m`, as the boundary of a simplex with `m + 2` vertices. -/
def sphere (m : ℕ) : Set (Finset (Fin (m + 2))) := {s | s.Nonempty ∧ s ≠ Finset.univ}

theorem main : ∀ (A : Type) [AddCommGroup A],
    -- balls
    (∀ m n i : ℕ, i ≤ n → (i = n → Nonempty (Sect (ball m) A n i ≃+ A)) ∧ (i ≠ n → Subsingleton (Sect (ball m) A n i))) ∧
    -- spheres
    (∀ m n i : ℕ, 1 ≤ m → i ≤ n → ((i = n ∨ i + m = n) → Nonempty (Sect (sphere m) A n i ≃+ A)) ∧
      (i ≠ n → i + m ≠ n → Subsingleton (Sect (sphere m) A n i))) ∧
    -- the spheres which see the stack
    (Nontrivial A → ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (Nontrivial (Sect (sphere m) A n 0) ↔ m = n)) := by
  sorry

end OMA.S_mo_325181
