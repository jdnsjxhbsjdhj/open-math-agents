import Mathlib

/-!
# A presentation for the internal tensor product of strict polynomial functors

Source: https://mathoverflow.net/questions/279270 (Darij Grinberg)
Background: H. Krause, arXiv:1203.0311, Proposition 2.4.
See also R. M. Reischuk, The Monoidal Structure on Strict Polynomial
Functors (2016), §6.2, for the Schur algebra picture on projectives.
Credit: @asieke

Fix E free of rank d and put H(U) = Hom(U,X). Take the ordinary
tensor product F(E) ⊗ G(H(E)) and impose only
  F(a) x ⊗ y = x ⊗ G(H(a)) y
for the following finite list of operators a:
* maps of the d letters, acting on every tensor slot,
* their transposes,
* multidegree projectors, selecting the words with specified content.

This is Value below. In ordinary coordinates H(E) is d copies of X.
On a divided-power morphism out of X, act in the second factor by
postcomposition inside G. This commutes with all the relations.
The last part proves this action on generators, including linearity,
identity and composition. The construction uses no division, resolutions or colimits over
categories of functors. It applies in arbitrary characteristic and
to arbitrary functor values, including nonprojective modules.

Coordinate conventions. For free modules the divided-power maps
are word matrices invariant under simultaneous permutations of the
d slots. Indeed tensor products of matrix units form the word-pair
basis. For finitely generated projectives take split presentations
and cut the matrices by the d-fold tensor powers of the idempotents.
One may use all invariant idempotents as below, since functors into
modules extend over these retracts by taking images. This also
handles d = 0.

Verification. The statement allows any contravariant linear H.
In our case, the identification
  Γᵈ Hom(U ⊗ V,X) = Γᵈ Hom(V,H(U))
is ordinary currying in each tensor slot, restricted to invariants.
Thus a family of trilinear maps from these spaces, F(U) and G(V)
that respects composition in U,V is precisely a cocone for the
defining internal product at X. We prove that the explicit quotient
represents all such families. Its universal trilinear map is
normalized by the displayed tensor generators. In particular this
identification is natural, by uniqueness. The key point is factoring
an orbit matrix through the content projector for an encoding of
the distinct ordered pairs of letters occurring in its representative.
-/

namespace OMA.S_mo_279270
open Matrix
open scoped Classical TensorProduct
noncomputable section

variable {k : Type} [CommRing k] {d m n : ℕ}

abbrev Word (d n : ℕ) := Fin d → Fin n

def Invariant (a : Matrix (Word d n) (Word d m) k) :=
  ∀ (u : Word d n) (v : Word d m) (s : Equiv.Perm (Fin d)), a (u ∘ s) (v ∘ s) = a u v

structure Obj (k : Type) [CommRing k] (d : ℕ) where
  rank : ℕ
  e : Matrix (Word d rank) (Word d rank) k
  inv : Invariant e
  idem : e * e = e

def free (k : Type) [CommRing k] (d n : ℕ) : Obj k d where
  rank := n
  e := 1
  inv u v s := by
    have eq : u ∘ s = v ∘ s ↔ u = v := by
      constructor
      · intro h
        funext j
        obtain ⟨t,rfl⟩ := s.surjective j
        exact congrFun h t
      · rintro rfl; rfl
    simp only [one_apply,eq]
  idem := one_mul _

abbrev E (k : Type) [CommRing k] (d : ℕ) := free k d d

def maps (U V : Obj k d) : Submodule k (Matrix (Word d V.rank) (Word d U.rank) k) where
  carrier := {a | Invariant a ∧ V.e * a = a ∧ a * U.e = a}
  zero_mem' := ⟨fun _ _ _ => rfl,Matrix.mul_zero _,Matrix.zero_mul _⟩
  add_mem' := by
    rintro a b ⟨ha,la,ra⟩ ⟨hb,lb,rb⟩
    exact ⟨fun u v s => by simp [ha u v s,hb u v s],
      by rw [Matrix.mul_add,la,lb],by rw [Matrix.add_mul,ra,rb]⟩
  smul_mem' := by
    rintro c a ⟨ha,la,ra⟩
    exact ⟨fun u v s => by simp [ha u v s],
      by rw [Matrix.mul_smul,la],by rw [Matrix.smul_mul,ra]⟩

abbrev Mor (U V : Obj k d) := ↥(maps U V)

def ident (U : Obj k d) : Mor U U := ⟨U.e,U.inv,U.idem,U.idem⟩

def after {U V W : Obj k d} (b : Mor V W) (a : Mor U V) : Mor U W :=
  ⟨b.val * a.val,by
    refine ⟨?_,by rw [← Matrix.mul_assoc,b.property.2.1],
      by rw [Matrix.mul_assoc,a.property.2.2]⟩
    intro u v s
    rw [Matrix.mul_apply,Matrix.mul_apply]
    let p := Equiv.arrowCongr s.symm (Equiv.refl (Fin V.rank))
    refine Fintype.sum_equiv p.symm _ _ fun w => ?_
    obtain ⟨z,rfl⟩ := p.surjective w
    rw [p.symm_apply_apply]
    change b.val (u ∘ s) (z ∘ s) * a.val (z ∘ s) (v ∘ s) = _
    rw [b.property.1 u z s,a.property.1 z v s]⟩

structure Strict (k : Type) [CommRing k] (d : ℕ) where
  val : Obj k d → ModuleCat.{0} k
  act : ∀ {U V}, Mor U V →ₗ[k] (val U →ₗ[k] val V)
  unit : ∀ U x, act (ident U) x = x
  comp : ∀ {U V W} (b : Mor V W) (a : Mor U V) x, act (after b a) x = act b (act a x)

structure Contra (k : Type) [CommRing k] (d : ℕ) where
  val : Obj k d → Obj k d
  act : ∀ {U V}, Mor U V →ₗ[k] Mor (val V) (val U)
  unit : ∀ U, act (ident U) = ident (val U)
  comp : ∀ {U V W} (b : Mor V W) (a : Mor U V), act (after b a) = after (act a) (act b)

def push (k : Type) [CommRing k] (u : Word d n) : Matrix (Word d n) (Word d d) k :=
  Matrix.of fun x t => if u ∘ t = x then 1 else 0

def weight (k : Type) [CommRing k] (t : Word d d) : Matrix (Word d d) (Word d d) k :=
  Matrix.diagonal fun z => if ∃ s : Equiv.Perm (Fin d), t ∘ s = z then 1 else 0

def Generator (a : Mor (E k d) (E k d)) :=
  (∃ u : Word d d, a.val = push k u) ∨
  (∃ v : Word d d, a.val = (push k v)ᵀ) ∨
  (∃ t : Word d d, a.val = weight k t)

variable (F G : Strict k d) (H : Contra k d)

def relations : Submodule k (F.val (E k d) ⊗[k] G.val (H.val (E k d))) :=
  Submodule.span k {t | ∃ a, Generator a ∧ ∃ x y,
    t = (F.act a x ⊗ₜ[k] y) - (x ⊗ₜ[k] G.act (H.act a) y)}

abbrev Value := (F.val (E k d) ⊗[k] G.val (H.val (E k d))) ⧸ relations F G H

abbrev Cone (Y : Type) [AddCommGroup Y] [Module k Y] :=
  ∀ U V, Mor V (H.val U) →ₗ[k] F.val U →ₗ[k] G.val V →ₗ[k] Y

def Natural {Y : Type} [AddCommGroup Y] [Module k Y] (t : Cone F G H Y) :=
  (∀ U U' V (a : Mor U U') (f : Mor V (H.val U')) x y,
    t U' V f (F.act a x) y = t U V (after (H.act a) f) x y) ∧
  (∀ U V V' (a : Mor V V') (f : Mor V' (H.val U)) x y,
    t U V' f x (G.act a y) = t U V (after f a) x y)

def changes (H J : Contra k d) :
    Submodule k (∀ U, Mor (H.val U) (J.val U)) where
  carrier := {t | ∀ U V (a : Mor U V), after (t U) (H.act a) = after (J.act a) (t V)}
  zero_mem' := by
    intro U V a
    exact Subtype.ext ((Matrix.zero_mul _).trans (Matrix.mul_zero _).symm)
  add_mem' := by
    intro s t hs ht U V a
    apply Subtype.ext
    have es := congrArg Subtype.val (hs U V a)
    have et := congrArg Subtype.val (ht U V a)
    change ((s U).val + (t U).val) * _ = _ * ((s V).val + (t V).val)
    rw [Matrix.add_mul,Matrix.mul_add]
    exact congrArg₂ (· + ·) es et
  smul_mem' := by
    intro c s hs U V a
    apply Subtype.ext
    change (c • (s U).val) * _ = _ * (c • (s V).val)
    rw [Matrix.smul_mul,Matrix.mul_smul]
    exact congrArg (c • ·) (congrArg Subtype.val (hs U V a))

def Action (F G : Strict k d) :=
  ∃ T : ∀ H J, changes H J →ₗ[k] (Value F G H →ₗ[k] Value F G J),
    (∀ H J (s : changes H J) x y, T H J s ((relations F G H).mkQ (x ⊗ₜ[k] y)) =
      (relations F G J).mkQ (x ⊗ₜ[k] G.act (s.val (E k d)) y)) ∧
    (∀ H (s : changes H H), (∀ U, s.val U = ident _) → T H H s = LinearMap.id) ∧
    (∀ H J K (s : changes H J) (t : changes J K) (u : changes H K),
      (∀ U, u.val U = after (t.val U) (s.val U)) → T H K u = (T J K t).comp (T H J s))

theorem main : ∀ {k : Type} [CommRing k] {d : ℕ}
    (F G : Strict k d),
    (∀ H : Contra k d, ∃ t : Cone F G H (Value F G H), Natural F G H t ∧
      (∀ x y, t (E k d) (H.val (E k d)) (ident _) x y =
        (relations F G H).mkQ (x ⊗ₜ[k] y)) ∧
      ∀ {Y : Type} [AddCommGroup Y] [Module k Y] (u : Cone F G H Y),
        Natural F G H u →
        ∃! l : Value F G H →ₗ[k] Y, ∀ U V f x y, l (t U V f x y) = u U V f x y) ∧
    Action F G := by
  sorry

end
end OMA.S_mo_279270
