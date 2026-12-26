import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Defs
import Mathlib.CategoryTheory.Limits.IsLimit
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Is an etale cover of a derived affine scheme the same as an etale cover of its underived
# truncation?

Source: https://mathoverflow.net/questions/490993

Let `f : A -> B` be an etale morphism of animated commutative `k`-algebras over a field `k` of
characteristic zero (equivalently, connective differential graded commutative `k`-algebras
localized at quasi-isomorphisms). Is `f` an effective monomorphism — i.e. the homotopy limit of its
associated cosimplicial Cech conerve formed by iterated derived pushouts of `f` with itself — if
and only if its `0`-truncation `pi_0(f) : pi_0(A) -> pi_0(B)` is an effective monomorphism of
ordinary commutative `k`-algebras?

Conventions:
* Over a field `k` of characteristic zero, the infinity-category of animated commutative
  `k`-algebras is presented by connective (`ℤ`-graded homological, trivial in negative degrees)
  commutative differential graded `k`-algebras (`ConnCDGA k`) localized at quasi-isomorphisms
  (`IsQuasiIso`; Hinich, Comm. Algebra 25 (1997); Lurie, Higher Algebra, Prop. 7.1.4.11).
* By the strong etale theorem (Lurie, Higher Algebra, Def. 7.5.0.4 and Thm. 7.5.0.6; Toen-Vezzosi,
  HAG-II, Def. 2.2.2.1), `f : Hom A B` is etale (`IsEtale f`) iff `pi_0(f) : pi_0(A) -> pi_0(B)` is
  etale (`Algebra.Etale`) and the induced map `pi_0(B) ⊗_{pi_0(A)} pi_n(A) -> pi_n(B)` is bijective
  for every `n : ℕ`.
* For a morphism `g : R →ₐ[k] S` of ordinary commutative `k`-algebras, `IsEffectiveMonoCommAlg g`
  states that `R` is the limit in `CommAlgCat.{0} k` of its cosimplicial Amitsur (Cech conerve)
  diagram `[m] ↦ S^{⊗_R (m + 1)}` indexed by `SimplexCategory`.
* For a morphism `f : Hom A B` in `ConnCDGA k`, its derived cosimplicial Cech conerve is computed
  by factoring `f = q ∘ g` through a K-flat morphism `g : Hom A B'` (`IsKFlat g`) followed by a
  quasi-isomorphism `q : Hom B' B` (`IsQuasiIso q`; such factorizations always exist in
  characteristic zero and produce a homotopy-invariant derived conerve `[m] ↦ B'^{⊗_A (m + 1)}`).
  Since the forgetful functor from animated commutative `k`-algebras to connective `k`-module
  spectra is conservative and preserves all small limits (Lurie, Higher Algebra, Cor. 3.2.2.5), `f`
  is an effective monomorphism (`IsEffectiveMono f`) iff the augmentation from `A` to the
  connective truncation of the product totalization `Tot^Π` of the derived Cech conerve induces a
  bijection on `n`-th homology for every `n : ℕ`.
-/

open CategoryTheory

namespace OMA.S_mo_490993

/-- Parity sign `(-1)^p` in a ring `k`. -/
def paritySign (k : Type) [Ring k] (p : ℤ) : k :=
  if p % 2 = 0 then 1 else -1

/-- Koszul sign `(-1)^(p * q)` in a ring `k`. -/
def koszulSign (k : Type) [Ring k] (p q : ℤ) : k :=
  paritySign k (p * q)

/-- Degree-transport `k`-linear map along an equality of `ℤ`-degrees. -/
def degCast (k : Type) [Semiring k] (E : ℤ → Type) [∀ n, AddCommMonoid (E n)]
    [∀ n, Module k (E n)] {m n : ℤ} (h : m = n) : E m →ₗ[k] E n :=
  h ▸ LinearMap.id

/-- A connective commutative differential graded algebra over a field `k` (homological grading,
trivial in negative degrees). -/
structure ConnCDGA (k : Type) [Field k] where
  deg : ℤ → Type
  [grp : ∀ n, AddCommGroup (deg n)]
  [mod : ∀ n, Module k (deg n)]
  connective : ∀ n : ℤ, n < 0 → Subsingleton (deg n)
  d : ∀ n : ℤ, deg n →ₗ[k] deg (n - 1)
  d_sq : ∀ (n : ℤ) (x : deg n), d (n - 1) (d n x) = 0
  one : deg 0
  mul : ∀ p q : ℤ, deg p →ₗ[k] deg q →ₗ[k] deg (p + q)
  one_mul : ∀ (p : ℤ) (x : deg p), degCast k deg (zero_add p) (mul 0 p one x) = x
  mul_one : ∀ (p : ℤ) (x : deg p), degCast k deg (add_zero p) (mul p 0 x one) = x
  mul_assoc : ∀ (p q r : ℤ) (x : deg p) (y : deg q) (z : deg r),
    degCast k deg (add_assoc p q r) (mul (p + q) r (mul p q x y) z) = mul p (q + r) x (mul q r y z)
  mul_comm_graded : ∀ (p q : ℤ) (x : deg p) (y : deg q),
    mul p q x y = koszulSign k p q • degCast k deg (add_comm q p) (mul q p y x)
  d_mul : ∀ (p q : ℤ) (x : deg p) (y : deg q),
    d (p + q) (mul p q x y) =
      degCast k deg (sub_add_eq_add_sub p 1 q) (mul (p - 1) q (d p x) y) +
        paritySign k p • degCast k deg (add_sub_assoc p q 1).symm (mul p (q - 1) x (d q y))

instance {k : Type} [Field k] (A : ConnCDGA k) (n : ℤ) : AddCommGroup (A.deg n) := A.grp n
instance {k : Type} [Field k] (A : ConnCDGA k) (n : ℤ) : Module k (A.deg n) := A.mod n

/-- Boundary differential `deg (n + 1) →ₗ[k] deg n` of a connective cdga. -/
def ConnCDGA.bdry {k : Type} [Field k] (A : ConnCDGA k) (n : ℤ) : A.deg (n + 1) →ₗ[k] A.deg n :=
  (degCast k A.deg (add_sub_cancel_right n 1)).comp (A.d (n + 1))

/-- Morphisms of connective commutative differential graded `k`-algebras. -/
structure Hom {k : Type} [Field k] (A B : ConnCDGA k) where
  f : ∀ n : ℤ, A.deg n →ₗ[k] B.deg n
  map_d : ∀ (n : ℤ) (x : A.deg n), f (n - 1) (A.d n x) = B.d n (f n x)
  map_one : f 0 A.one = B.one
  map_mul : ∀ (p q : ℤ) (x : A.deg p) (y : A.deg q),
    f (p + q) (A.mul p q x y) = B.mul p q (f p x) (f q y)

/-- Composition of morphisms in `ConnCDGA k`. -/
def Hom.comp {k : Type} [Field k] {A B C : ConnCDGA k} (q : Hom B C) (g : Hom A B) : Hom A C where
  f n := (q.f n).comp (g.f n)
  map_d n x := (congrArg (q.f (n - 1)) (g.map_d n x)).trans (q.map_d n (g.f n x))
  map_one := (congrArg (q.f 0) g.map_one).trans q.map_one
  map_mul p r x y :=
    (congrArg (q.f (p + r)) (g.map_mul p r x y)).trans (q.map_mul p r (g.f p x) (g.f r y))

/-- Homology `k`-module `pi_n(A) = ker(d_n) / im(d_{n + 1})` for `n : ℕ`. -/
def pi {k : Type} [Field k] (A : ConnCDGA k) (n : ℕ) : Type :=
  LinearMap.ker (A.d n) ⧸
    (LinearMap.range (A.bdry n)).comap (LinearMap.ker (A.d n)).subtype

noncomputable instance {k : Type} [Field k] (A : ConnCDGA k) (n : ℕ) : AddCommGroup (pi A n) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance {k : Type} [Field k] (A : ConnCDGA k) (n : ℕ) : Module k (pi A n) :=
  Submodule.Quotient.module _

/-- Induced `k`-linear map `pi_n(A) → pi_n(B)` of a morphism `φ : Hom A B`. -/
noncomputable def piMap {k : Type} [Field k] {A B : ConnCDGA k} (φ : Hom A B) (n : ℕ) :
    pi A n →ₗ[k] pi B n :=
  have hcast : ∀ {a b : ℤ} (h : a = b) (u : A.deg a),
      φ.f b (degCast k A.deg h u) = degCast k B.deg h (φ.f a u) :=
    fun h _ => Eq.recOn h rfl
  Submodule.mapQ _ _
    ((φ.f n).restrict fun x hx =>
      LinearMap.mem_ker.mpr
        ((φ.map_d n x).symm.trans
          ((congrArg (φ.f ((n : ℤ) - 1)) (LinearMap.mem_ker.mp hx)).trans (φ.f _).map_zero)))
    fun _ hx =>
      Exists.elim hx fun w hw =>
        ⟨φ.f ((n : ℤ) + 1) w,
          ((hcast (add_sub_cancel_right (n : ℤ) 1) (A.d ((n : ℤ) + 1) w)).trans
            (congrArg (degCast k B.deg (add_sub_cancel_right (n : ℤ) 1))
              (φ.map_d ((n : ℤ) + 1) w))).symm.trans
            (congrArg (φ.f n) hw)⟩

/-- A morphism of connective cdgas is a quasi-isomorphism if it induces bijections on `pi_n` for
all `n : ℕ`. -/
def IsQuasiIso {k : Type} [Field k] {A B : ConnCDGA k} (f : Hom A B) : Prop :=
  ∀ n : ℕ, Function.Bijective (piMap f n)

instance deg0CommRing {k : Type} [Field k] (A : ConnCDGA k) : CommRing (A.deg 0) :=
  { A.grp 0 with
    mul := fun x y => A.mul 0 0 x y
    left_distrib := fun x y z => (A.mul 0 0 x).map_add y z
    right_distrib := fun x y z => LinearMap.congr_fun ((A.mul 0 0).map_add x y) z
    zero_mul := fun x => LinearMap.congr_fun (A.mul 0 0).map_zero x
    mul_zero := fun x => (A.mul 0 0 x).map_zero
    mul_assoc := fun x y z => A.mul_assoc 0 0 0 x y z
    one := A.one
    one_mul := fun x => A.one_mul 0 x
    mul_one := fun x => A.mul_one 0 x
    mul_comm := fun x y => (A.mul_comm_graded 0 0 x y).trans (one_smul k (A.mul 0 0 y x)) }

instance deg0Algebra {k : Type} [Field k] (A : ConnCDGA k) : Algebra k (A.deg 0) :=
  Algebra.ofModule
    (fun c x y => LinearMap.congr_fun ((A.mul 0 0).map_smul c x) y)
    (fun c x y => (A.mul 0 0 x).map_smul c y)

/-- Ideal `im(d_1)` in `A.deg 0`. -/
def bdry0Ideal {k : Type} [Field k] (A : ConnCDGA k) : Ideal (A.deg 0) where
  carrier := LinearMap.range (A.bdry 0)
  add_mem' := Submodule.add_mem (LinearMap.range (A.bdry 0))
  zero_mem' := Submodule.zero_mem (LinearMap.range (A.bdry 0))
  smul_mem' r _ hx :=
    Exists.elim hx fun w hw =>
      have hd0 : A.d 0 r = 0 :=
        @Subsingleton.elim _ (A.connective (-1) (neg_neg_of_pos zero_lt_one)) _ _
      have hz : paritySign k 1 •
          degCast k A.deg (add_sub_assoc 1 0 1).symm (A.mul 1 (0 - 1) w (A.d 0 r)) = 0 :=
        (congrArg (fun u => paritySign k 1 •
          degCast k A.deg (add_sub_assoc 1 0 1).symm (A.mul 1 (0 - 1) w u)) hd0).trans
          ((congrArg (fun u => paritySign k 1 • degCast k A.deg (add_sub_assoc 1 0 1).symm u)
            (A.mul 1 (0 - 1) w).map_zero).trans
            ((congrArg (paritySign k 1 • ·) (degCast k A.deg _).map_zero).trans (smul_zero _)))
      have hbm : A.bdry 0 (A.mul 1 0 w r) = A.mul 0 0 (A.bdry 0 w) r :=
        (A.d_mul 1 0 w r).trans ((congrArg (_ + ·) hz).trans (add_zero _))
      ⟨A.mul 1 0 w r, hbm.trans ((congrArg (fun u => A.mul 0 0 u r) hw).trans (mul_comm _ r))⟩

/-- The `0`-truncation `pi_0(A) = A_0 / im(d_1)` as an ordinary commutative `k`-algebra. -/
def pi0 {k : Type} [Field k] (A : ConnCDGA k) : Type :=
  A.deg 0 ⧸ bdry0Ideal A

noncomputable instance {k : Type} [Field k] (A : ConnCDGA k) : CommRing (pi0 A) :=
  Ideal.Quotient.commRing (bdry0Ideal A)

noncomputable instance {k : Type} [Field k] (A : ConnCDGA k) : Algebra k (pi0 A) :=
  Ideal.Quotient.algebra k

/-- Induced `k`-algebra morphism `pi_0(f) : pi_0(A) →ₐ[k] pi_0(B)`. -/
noncomputable def pi0Map {k : Type} [Field k] {A B : ConnCDGA k} (φ : Hom A B) :
    pi0 A →ₐ[k] pi0 B :=
  Ideal.Quotient.liftₐ (bdry0Ideal A)
    ((Ideal.Quotient.mkₐ k (bdry0Ideal B)).comp
      { toFun := φ.f 0
        map_one' := φ.map_one
        map_mul' := φ.map_mul 0 0
        map_zero' := (φ.f 0).map_zero
        map_add' := (φ.f 0).map_add
        commutes' := fun c =>
          (congrArg (φ.f 0) (Algebra.algebraMap_eq_smul_one c)).trans
            (((φ.f 0).map_smul c A.one).trans
              ((congrArg (c • ·) φ.map_one).trans (Algebra.algebraMap_eq_smul_one c).symm)) })
    fun _ ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Exists.elim ha fun w hw =>
          ⟨φ.f 1 w, (φ.map_d 1 w).symm.trans (congrArg (φ.f 0) hw)⟩)

/-- Degree-`0` left multiplication `A.deg 0 →ₗ[k] A.deg n →ₗ[k] A.deg n`. -/
def act0 {k : Type} [Field k] (A : ConnCDGA k) (n : ℤ) :
    A.deg 0 →ₗ[k] A.deg n →ₗ[k] A.deg n :=
  ((LinearMap.llcomp k (A.deg n) (A.deg (0 + n)) (A.deg n))
    (degCast k A.deg (zero_add n))).comp (A.mul 0 n)

/-- Ring homomorphism `A.deg 0 →+* End_k(pi_n(A))` descending to `pi_0(A)`. -/
noncomputable def piAct0 {k : Type} [Field k] (A : ConnCDGA k) (n : ℕ) :
    A.deg 0 →+* Module.End k (pi A n) :=
  have hcc : ∀ {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (u : A.deg a),
      degCast k A.deg h₂ (degCast k A.deg h₁ u) = degCast k A.deg (h₁.trans h₂) u :=
    fun {a b c} h₁ h₂ _ => match a, b, c, h₁, h₂ with | _, _, _, rfl, rfl => rfl
  have hdc : ∀ {a b : ℤ} (h : a = b) (u : A.deg a),
      A.d b (degCast k A.deg h u) = degCast k A.deg (congrArg (· - 1) h) (A.d a u) :=
    fun h _ => Eq.recOn h rfl
  have hdact : ∀ (m : ℤ) (r : A.deg 0) (x : A.deg m),
      A.d m (act0 A m r x) = act0 A (m - 1) r (A.d m x) := fun m r x =>
    have hd0 : A.d 0 r = 0 :=
      @Subsingleton.elim _ (A.connective (-1) (neg_neg_of_pos zero_lt_one)) _ _
    have hz : degCast k A.deg (sub_add_eq_add_sub 0 1 m) (A.mul (0 - 1) m (A.d 0 r) x) = 0 :=
      (congrArg (fun u => degCast k A.deg (sub_add_eq_add_sub 0 1 m) (A.mul (0 - 1) m u x))
        hd0).trans
        ((congrArg (degCast k A.deg (sub_add_eq_add_sub 0 1 m))
          (LinearMap.congr_fun (A.mul (0 - 1) m).map_zero x)).trans (degCast k A.deg _).map_zero)
    have h2 : A.d (0 + m) (A.mul 0 m r x) =
        degCast k A.deg (add_sub_assoc 0 m 1).symm (A.mul 0 (m - 1) r (A.d m x)) :=
      (A.d_mul 0 m r x).trans ((congrArg (· + _) hz).trans ((zero_add _).trans (one_smul k _)))
    (hdc (zero_add m) (A.mul 0 m r x)).trans
      ((congrArg (degCast k A.deg (congrArg (· - 1) (zero_add m))) h2).trans
        (hcc (add_sub_assoc 0 m 1).symm (congrArg (· - 1) (zero_add m)) _))
  { toFun := fun r =>
      Submodule.mapQ _ _
        ((act0 A n r).restrict fun x hx =>
          LinearMap.mem_ker.mpr
            ((hdact n r x).trans
              ((congrArg (act0 A ((n : ℤ) - 1) r) (LinearMap.mem_ker.mp hx)).trans
                (act0 A _ r).map_zero)))
        fun _ hx =>
          Exists.elim hx fun w hw =>
            let h : (n : ℤ) + 1 - 1 = (n : ℤ) := add_sub_cancel_right (n : ℤ) 1
            have hc : ∀ {a b : ℤ} (hab : a = b) (u : A.deg a),
                act0 A b r (degCast k A.deg hab u) = degCast k A.deg hab (act0 A a r u) :=
              fun hab _ => Eq.recOn hab rfl
            ⟨act0 A ((n : ℤ) + 1) r w,
              ((congrArg (degCast k A.deg h) (hdact ((n : ℤ) + 1) r w)).trans
                (hc h (A.d ((n : ℤ) + 1) w)).symm).trans (congrArg (act0 A n r) hw)⟩
    map_one' :=
      LinearMap.ext fun q =>
        Quotient.inductionOn' q fun x =>
          congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext (A.one_mul n x.1))
    map_mul' := fun r s =>
      LinearMap.ext fun q =>
        Quotient.inductionOn' q fun x =>
          congrArg (Submodule.Quotient.mk (p := _))
            (Subtype.ext
              (have h00 : (0 : ℤ) + (0 + (n : ℤ)) = (n : ℤ) :=
                 (zero_add (0 + (n : ℤ))).trans (zero_add (n : ℤ))
               have h1 : degCast k A.deg h00 (degCast k A.deg (add_assoc 0 0 (n : ℤ))
                   (A.mul (0 + 0) n (A.mul 0 0 r s) x.1)) = act0 A n (r * s) x.1 :=
                 hcc (add_assoc 0 0 (n : ℤ)) h00 _
               have h2g : ∀ {a b : ℤ} (hab : a = b) (u : A.deg a),
                   degCast k A.deg ((congrArg (0 + ·) hab).trans (zero_add b)) (A.mul 0 a r u) =
                     act0 A b r (degCast k A.deg hab u) :=
                 fun hab _ => Eq.recOn hab rfl
               have h2 : degCast k A.deg h00 (A.mul 0 (0 + n) r (A.mul 0 n s x.1)) =
                   act0 A n r (act0 A n s x.1) :=
                 h2g (zero_add (n : ℤ)) (A.mul 0 n s x.1)
               h1.symm.trans
                 ((congrArg (degCast k A.deg h00) (A.mul_assoc 0 0 n r s x.1)).trans h2)))
    map_zero' :=
      LinearMap.ext fun q =>
        Quotient.inductionOn' q fun x =>
          congrArg (Submodule.Quotient.mk (p := _))
            (Subtype.ext (LinearMap.congr_fun (act0 A n).map_zero x.1))
    map_add' := fun r s =>
      LinearMap.ext fun q =>
        Quotient.inductionOn' q fun x =>
          congrArg (Submodule.Quotient.mk (p := _))
            (Subtype.ext (LinearMap.congr_fun ((act0 A n).map_add r s) x.1)) }

/-- Canonical `pi_0(A)`-module structure on `pi_n(A)`. -/
noncomputable instance piModule {k : Type} [Field k] (A : ConnCDGA k) (n : ℕ) :
    Module (pi0 A) (pi A n) :=
  have hcc : ∀ {a b c : ℤ} (h₁ : a = b) (h₂ : b = c) (u : A.deg a),
      degCast k A.deg h₂ (degCast k A.deg h₁ u) = degCast k A.deg (h₁.trans h₂) u :=
    fun {a b c} h₁ h₂ _ => match a, b, c, h₁, h₂ with | _, _, _, rfl, rfl => rfl
  have hdc : ∀ {a b : ℤ} (h : a = b) (u : A.deg a),
      A.d b (degCast k A.deg h u) = degCast k A.deg (congrArg (· - 1) h) (A.d a u) :=
    fun h _ => Eq.recOn h rfl
  Module.compHom (pi A n)
    (Ideal.Quotient.lift (bdry0Ideal A) (piAct0 A n) fun _ hr =>
      Exists.elim hr fun w hw =>
        LinearMap.ext fun q =>
          Quotient.inductionOn' q fun x =>
            (Submodule.Quotient.eq _).mpr
              (let m : ℤ := n
               let h1 : 1 + m = m + 1 := add_comm 1 m
               have hz : paritySign k 1 •
                   degCast k A.deg (add_sub_assoc 1 m 1).symm (A.mul 1 (m - 1) w (A.d m x.1)) = 0 :=
                 (congrArg (fun u => paritySign k 1 •
                   degCast k A.deg (add_sub_assoc 1 m 1).symm (A.mul 1 (m - 1) w u))
                   (LinearMap.mem_ker.mp x.2)).trans
                   ((congrArg (fun u => paritySign k 1 •
                     degCast k A.deg (add_sub_assoc 1 m 1).symm u)
                     (A.mul 1 (m - 1) w).map_zero).trans
                     ((congrArg (paritySign k 1 • ·) (degCast k A.deg _).map_zero).trans
                       (smul_zero _)))
               have hdm : A.d (1 + m) (A.mul 1 m w x.1) =
                   degCast k A.deg (sub_add_eq_add_sub 1 1 m) (A.mul (1 - 1) m (A.d 1 w) x.1) :=
                 (A.d_mul 1 m w x.1).trans ((congrArg (_ + ·) hz).trans (add_zero _))
               have hlhs : A.bdry m (degCast k A.deg h1 (A.mul 1 m w x.1)) =
                   degCast k A.deg ((sub_add_eq_add_sub 1 1 m).trans
                     ((congrArg (· - 1) h1).trans (add_sub_cancel_right m 1)))
                     (A.mul (1 - 1) m (A.d 1 w) x.1) :=
                 (congrArg (degCast k A.deg (add_sub_cancel_right m 1))
                   (hdc h1 (A.mul 1 m w x.1))).trans
                   ((hcc (congrArg (· - 1) h1) (add_sub_cancel_right m 1) _).trans
                     ((congrArg (degCast k A.deg _) hdm).trans
                       (hcc (sub_add_eq_add_sub 1 1 m) _ _)))
               have hrhs : degCast k A.deg ((sub_add_eq_add_sub 1 1 m).trans
                     ((congrArg (· - 1) h1).trans (add_sub_cancel_right m 1)))
                     (A.mul (1 - 1) m (A.d 1 w) x.1) = act0 A m (A.bdry 0 w) x.1 :=
                 have hm0 : ∀ {z : ℤ} (hz : z = 0) (u : A.deg z),
                     degCast k A.deg ((congrArg (· + m) hz).trans (zero_add m)) (A.mul z m u x.1) =
                       act0 A m (degCast k A.deg hz u) x.1 :=
                   fun {z} hz _ => match z, hz with | _, rfl => rfl
                 hm0 (sub_self (1 : ℤ)) (A.d 1 w)
               ⟨degCast k A.deg h1 (A.mul 1 m w x.1),
                 hlhs.trans (hrhs.trans
                   ((congrArg (fun a => act0 A m a x.1) hw).trans (sub_zero _).symm))⟩))

/-- Linearized base-change map `pi_0(B) ⊗_{pi_0(A)} pi_n(A) → pi_n(B)` induced by `f`. -/
noncomputable def piBaseChange {k : Type} [Field k] {A B : ConnCDGA k} (φ : Hom A B) (n : ℕ) :
    letI : Algebra (pi0 A) (pi0 B) := (pi0Map φ).toRingHom.toAlgebra
    TensorProduct (pi0 A) (pi0 B) (pi A n) →+ pi B n :=
  letI : Algebra (pi0 A) (pi0 B) := (pi0Map φ).toRingHom.toAlgebra
  have hcast : ∀ {a b : ℤ} (h : a = b) (u : A.deg a),
      φ.f b (degCast k A.deg h u) = degCast k B.deg h (φ.f a u) :=
    fun h _ => Eq.recOn h rfl
  TensorProduct.liftAddHom
    { toFun := fun b =>
        { toFun := fun z => b • piMap φ n z
          map_zero' := (congrArg (b • ·) (piMap φ n).map_zero).trans (smul_zero b)
          map_add' := fun z₁ z₂ =>
            (congrArg (b • ·) ((piMap φ n).map_add z₁ z₂)).trans (smul_add b _ _) }
      map_zero' := AddMonoidHom.ext fun z => zero_smul (pi0 B) (piMap φ n z)
      map_add' := fun b₁ b₂ => AddMonoidHom.ext fun z => add_smul b₁ b₂ (piMap φ n z) }
    fun r b z =>
      have hsm : piMap φ n (r • z) = pi0Map φ r • piMap φ n z :=
        Quotient.inductionOn₂' r z fun a x =>
          congrArg (Submodule.Quotient.mk (p :=
              (LinearMap.range (B.bdry n)).comap (LinearMap.ker (B.d n)).subtype))
            (Subtype.ext
              ((hcast (zero_add (n : ℤ)) (A.mul 0 n a x.1)).trans
                (congrArg (degCast k B.deg (zero_add (n : ℤ))) (φ.map_mul 0 n a x.1))))
      (congrArg (· • piMap φ n z) (mul_comm (pi0Map φ r) b)).trans
        (((piModule B n).mul_smul b (pi0Map φ r) (piMap φ n z)).trans
          (congrArg (b • ·) hsm.symm))

/-- A morphism `f : Hom A B` of connective cdgas is etale (Lurie, Higher Algebra, Def. 7.5.0.4 and
Thm. 7.5.0.6) if `pi_0(f) : pi_0(A) → pi_0(B)` is etale and `pi_0(B) ⊗_{pi_0(A)} pi_n(A) → pi_n(B)`
is bijective for every `n : ℕ`. -/
def IsEtale {k : Type} [Field k] {A B : ConnCDGA k} (f : Hom A B) : Prop :=
  letI : Algebra (pi0 A) (pi0 B) := (pi0Map f).toRingHom.toAlgebra
  Algebra.Etale (pi0 A) (pi0 B) ∧ ∀ n : ℕ, Function.Bijective (piBaseChange f n)

/-! ### Ordinary cosimplicial Amitsur (Cech conerve) and effective monomorphisms in `CommAlg_k` -/

/-- `(m + 1)`-fold tensor power `S^{⊗_R (m + 1)}` in `CommAlgCat.{0} R` (iterated pushout of
`R → S` with itself). -/
noncomputable def iterTensor (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    ℕ → CommAlgCat.{0} R
  | 0 => CommAlgCat.of R S
  | m + 1 => CommAlgCat.of R (TensorProduct R S (iterTensor R S m))

/-- Universal `R`-algebra morphism out of `S^{⊗_R (m + 1)}` from `m + 1` maps `S →ₐ[R] T`. -/
noncomputable def iterLift {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] :
    ∀ {m : ℕ}, (Fin (m + 1) → (S →ₐ[R] T)) → ((iterTensor R S m : Type) →ₐ[R] T)
  | 0, φ => φ 0
  | _ + 1, φ =>
    Algebra.TensorProduct.lift (φ 0) (iterLift fun j => φ j.succ) fun _ _ => Commute.all _ _

/-- `i`-th factor insertion `S →ₐ[R] S^{⊗_R (m + 1)}`. -/
noncomputable def iterIn (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    ∀ {m : ℕ}, Fin (m + 1) → (S →ₐ[R] (iterTensor R S m : Type))
  | 0, _ => AlgHom.id R S
  | _ + 1, i =>
    @Fin.cases _ (fun _ => S →ₐ[R] TensorProduct R S (iterTensor R S _))
      Algebra.TensorProduct.includeLeft
      (fun j => Algebra.TensorProduct.includeRight.comp (iterIn R S j)) i

/-- Cosimplicial Amitsur (Cech conerve) diagram `SimplexCategory ⥤ CommAlgCat.{0} k` of `g`. -/
noncomputable def amitsurDiagram {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (g : R →ₐ[k] S) : SimplexCategory ⥤ CommAlgCat.{0} k :=
  letI : Algebra R S := g.toRingHom.toAlgebra
  let rec liftIn {T : Type} [CommRing T] [Algebra R T] {m : ℕ}
      (φ : Fin (m + 1) → (S →ₐ[R] T)) (i : Fin (m + 1)) :
      (iterLift φ).comp (iterIn R S i) = φ i :=
    match m with
    | 0 => (AlgHom.comp_id (φ 0)).trans (congrArg φ (Fin.eq_zero i).symm)
    | m' + 1 =>
      @Fin.cases (m' + 1) (fun l => (iterLift φ).comp (iterIn R S l) = φ l)
        (Algebra.TensorProduct.lift_comp_includeLeft (φ 0)
          (iterLift fun j => φ j.succ) fun _ _ => Commute.all _ _)
        (fun j =>
          (AlgHom.comp_assoc (iterLift φ)
            (Algebra.TensorProduct.includeRight : (iterTensor R S m' : Type) →ₐ[R]
              TensorProduct R S (iterTensor R S m'))
            (iterIn R S j)).symm.trans
            ((congrArg (fun u : (iterTensor R S m' : Type) →ₐ[R] T => u.comp (iterIn R S j))
              (Algebra.TensorProduct.lift_comp_includeRight (φ 0)
                (iterLift fun l => φ l.succ) fun _ _ => Commute.all _ _)).trans
              (liftIn (fun l => φ l.succ) j))) i
  let rec homExt {T : Type} [CommRing T] [Algebra R T] {m : ℕ}
      {ψ₁ ψ₂ : (iterTensor R S m : Type) →ₐ[R] T}
      (h : ∀ i : Fin (m + 1), ψ₁.comp (iterIn R S i) = ψ₂.comp (iterIn R S i)) : ψ₁ = ψ₂ :=
    match m with
    | 0 => (AlgHom.comp_id ψ₁).symm.trans ((h 0).trans (AlgHom.comp_id ψ₂))
    | m' + 1 =>
      let incR : (iterTensor R S m' : Type) →ₐ[R] TensorProduct R S (iterTensor R S m') :=
        Algebra.TensorProduct.includeRight
      Algebra.TensorProduct.ext (h 0)
        (homExt fun j =>
          (AlgHom.comp_assoc ψ₁ incR (iterIn R S j)).trans
            ((h j.succ).trans (AlgHom.comp_assoc ψ₂ incR (iterIn R S j)).symm))
  { obj := fun m =>
      letI : Algebra k (iterTensor R S m.len) :=
        ((algebraMap R (iterTensor R S m.len)).comp (algebraMap k R)).toAlgebra
      CommAlgCat.of k (iterTensor R S m.len)
    map := fun {m₁ m₂} θ =>
      letI : Algebra k (iterTensor R S m₁.len) :=
        ((algebraMap R (iterTensor R S m₁.len)).comp (algebraMap k R)).toAlgebra
      letI : Algebra k (iterTensor R S m₂.len) :=
        ((algebraMap R (iterTensor R S m₂.len)).comp (algebraMap k R)).toAlgebra
      letI : IsScalarTower k R (iterTensor R S m₁.len) := IsScalarTower.of_algebraMap_eq' rfl
      letI : IsScalarTower k R (iterTensor R S m₂.len) := IsScalarTower.of_algebraMap_eq' rfl
      CommAlgCat.ofHom
        ((iterLift (fun i => iterIn R S (θ.toOrderHom i))).restrictScalars k)
    map_id := fun m =>
      letI : Algebra k (iterTensor R S m.len) :=
        ((algebraMap R (iterTensor R S m.len)).comp (algebraMap k R)).toAlgebra
      letI : IsScalarTower k R (iterTensor R S m.len) := IsScalarTower.of_algebraMap_eq' rfl
      CommAlgCat.hom_ext
        (AlgHom.ext fun x =>
          AlgHom.congr_fun
            (homExt fun i =>
              (liftIn (fun j => iterIn R S j) i).trans (AlgHom.id_comp (iterIn R S i)).symm) x)
    map_comp := fun {m₁ m₂ m₃} θ₁ θ₂ =>
      letI : Algebra k (iterTensor R S m₁.len) :=
        ((algebraMap R (iterTensor R S m₁.len)).comp (algebraMap k R)).toAlgebra
      letI : Algebra k (iterTensor R S m₂.len) :=
        ((algebraMap R (iterTensor R S m₂.len)).comp (algebraMap k R)).toAlgebra
      letI : Algebra k (iterTensor R S m₃.len) :=
        ((algebraMap R (iterTensor R S m₃.len)).comp (algebraMap k R)).toAlgebra
      letI : IsScalarTower k R (iterTensor R S m₁.len) := IsScalarTower.of_algebraMap_eq' rfl
      letI : IsScalarTower k R (iterTensor R S m₂.len) := IsScalarTower.of_algebraMap_eq' rfl
      letI : IsScalarTower k R (iterTensor R S m₃.len) := IsScalarTower.of_algebraMap_eq' rfl
      CommAlgCat.hom_ext
        (AlgHom.ext fun x =>
          AlgHom.congr_fun
            (homExt fun i =>
              (liftIn _ i).trans
                ((liftIn (fun j => iterIn R S (θ₂.toOrderHom j))
                  (θ₁.toOrderHom i)).symm.trans
                  ((congrArg (AlgHom.comp (iterLift fun j => iterIn R S (θ₂.toOrderHom j)))
                    (liftIn (fun j => iterIn R S (θ₁.toOrderHom j)) i).symm).trans
                    (AlgHom.comp_assoc _ _ _).symm))) x) }

/-- Augmentation cone with apex `R` over `amitsurDiagram g`. -/
noncomputable def amitsurCone {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (g : R →ₐ[k] S) : Limits.Cone (amitsurDiagram g) :=
  letI : Algebra R S := g.toRingHom.toAlgebra
  { pt := CommAlgCat.of k R
    π :=
      { app := fun m =>
          letI : Algebra k (iterTensor R S m.len) :=
            ((algebraMap R (iterTensor R S m.len)).comp (algebraMap k R)).toAlgebra
          letI : IsScalarTower k R (iterTensor R S m.len) := IsScalarTower.of_algebraMap_eq' rfl
          @CommAlgCat.ofHom k _ R (iterTensor R S m.len) _ _ _ _
            (IsScalarTower.toAlgHom k R (iterTensor R S m.len))
        naturality := fun {m₁ m₂} θ =>
          letI : Algebra k (iterTensor R S m₁.len) :=
            ((algebraMap R (iterTensor R S m₁.len)).comp (algebraMap k R)).toAlgebra
          letI : Algebra k (iterTensor R S m₂.len) :=
            ((algebraMap R (iterTensor R S m₂.len)).comp (algebraMap k R)).toAlgebra
          letI : IsScalarTower k R (iterTensor R S m₁.len) := IsScalarTower.of_algebraMap_eq' rfl
          letI : IsScalarTower k R (iterTensor R S m₂.len) := IsScalarTower.of_algebraMap_eq' rfl
          (Category.id_comp _).trans
            (CommAlgCat.hom_ext
              (AlgHom.ext fun r =>
                ((iterLift fun i => iterIn R S (θ.toOrderHom i)).commutes r).symm)) } }

/-- A morphism `g : R →ₐ[k] S` of ordinary commutative `k`-algebras is an effective monomorphism
if `R` is the limit of its cosimplicial Amitsur (Cech conerve) diagram in `CommAlgCat.{0} k`. -/
def IsEffectiveMonoCommAlg {k R S : Type} [Field k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (g : R →ₐ[k] S) : Prop :=
  Nonempty (Limits.IsLimit (amitsurCone g))

/-! ### K-flat resolutions, derived cosimplicial Cech conerve, and `IsEffectiveMono` -/

/-- A differential `ℤ`-graded left module over a connective cdga `A`. -/
structure DGMod {k : Type} [Field k] (A : ConnCDGA k) where
  deg : ℤ → Type
  [grp : ∀ n, AddCommGroup (deg n)]
  [mod : ∀ n, Module k (deg n)]
  d : ∀ n : ℤ, deg n →ₗ[k] deg (n - 1)
  d_sq : ∀ (n : ℤ) (x : deg n), d (n - 1) (d n x) = 0
  smulA : ∀ p q : ℤ, A.deg p →ₗ[k] deg q →ₗ[k] deg (p + q)
  one_smulA : ∀ (q : ℤ) (x : deg q), degCast k deg (zero_add q) (smulA 0 q A.one x) = x
  mul_smulA : ∀ (p q r : ℤ) (a : A.deg p) (b : A.deg q) (x : deg r),
    degCast k deg (add_assoc p q r) (smulA (p + q) r (A.mul p q a b) x) =
      smulA p (q + r) a (smulA q r b x)
  d_smulA : ∀ (p q : ℤ) (a : A.deg p) (x : deg q),
    d (p + q) (smulA p q a x) =
      degCast k deg (sub_add_eq_add_sub p 1 q) (smulA (p - 1) q (A.d p a) x) +
        paritySign k p • degCast k deg (add_sub_assoc p q 1).symm (smulA p (q - 1) a (d q x))

instance {k : Type} [Field k] {A : ConnCDGA k} (M : DGMod A) (n : ℤ) : AddCommGroup (M.deg n) :=
  M.grp n

instance {k : Type} [Field k] {A : ConnCDGA k} (M : DGMod A) (n : ℤ) : Module k (M.deg n) :=
  M.mod n

/-- A dg `A`-module `M` is acyclic if every `n`-cycle is a boundary for all `n : ℤ`. -/
def IsAcyclic {k : Type} [Field k] {A : ConnCDGA k} (M : DGMod A) : Prop :=
  ∀ n : ℤ, ∀ x : M.deg n, M.d n x = 0 →
    ∃ y : M.deg (n + 1), degCast k M.deg (add_sub_cancel_right n 1) (M.d (n + 1) y) = x

/-- Homogeneous generators of `(M ⊗_A B)_n`. -/
structure DGTensorGen {k : Type} [Field k] {A : ConnCDGA k} (M : DGMod A) (B : ConnCDGA k)
    (n : ℤ) where
  p : ℤ
  q : ℤ
  hpq : p + q = n
  m : M.deg p
  b : B.deg q

/-- Relations defining `(M ⊗_A B)_n` as a quotient of `DGTensorGen M B n →₀ k`. -/
noncomputable def dgTensorRel {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B)
    (M : DGMod A) (n : ℤ) : Submodule k (DGTensorGen M B n →₀ k) :=
  Submodule.span k
    { v |
      (∃ (p q : ℤ) (h : p + q = n) (m₁ m₂ : M.deg p) (b : B.deg q),
        v = Finsupp.single ⟨p, q, h, m₁ + m₂, b⟩ 1 -
          Finsupp.single ⟨p, q, h, m₁, b⟩ 1 - Finsupp.single ⟨p, q, h, m₂, b⟩ 1) ∨
      (∃ (p q : ℤ) (h : p + q = n) (c : k) (m : M.deg p) (b : B.deg q),
        v = Finsupp.single ⟨p, q, h, c • m, b⟩ 1 - c • Finsupp.single ⟨p, q, h, m, b⟩ 1) ∨
      (∃ (p q : ℤ) (h : p + q = n) (m : M.deg p) (b₁ b₂ : B.deg q),
        v = Finsupp.single ⟨p, q, h, m, b₁ + b₂⟩ 1 -
          Finsupp.single ⟨p, q, h, m, b₁⟩ 1 - Finsupp.single ⟨p, q, h, m, b₂⟩ 1) ∨
      (∃ (p q : ℤ) (h : p + q = n) (c : k) (m : M.deg p) (b : B.deg q),
        v = Finsupp.single ⟨p, q, h, m, c • b⟩ 1 - c • Finsupp.single ⟨p, q, h, m, b⟩ 1) ∨
      (∃ (r p q : ℤ) (h₁ : (r + p) + q = n) (h₂ : p + (r + q) = n)
          (a : A.deg r) (m : M.deg p) (b : B.deg q),
        v = Finsupp.single ⟨r + p, q, h₁, M.smulA r p a m, b⟩ 1 -
          koszulSign k r p • Finsupp.single ⟨p, r + q, h₂, m, B.mul r q (g.f r a) b⟩ 1) }

/-- Underlying `n`-th `k`-module of `M ⊗_A B`. -/
def DGTensorSpace {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (M : DGMod A) (n : ℤ) :
    Type :=
  (DGTensorGen M B n →₀ k) ⧸ dgTensorRel g M n

noncomputable instance {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (M : DGMod A)
    (n : ℤ) : AddCommGroup (DGTensorSpace g M n) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (M : DGMod A)
    (n : ℤ) : Module k (DGTensorSpace g M n) :=
  Submodule.Quotient.module _

/-- Pre-differential on `DGTensorGen M B n →₀ k`. -/
noncomputable def dgTensorPreD {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B)
    (M : DGMod A) (n : ℤ) : (DGTensorGen M B n →₀ k) →ₗ[k] DGTensorSpace g M (n - 1) :=
  Finsupp.linearCombination k fun x =>
    Submodule.Quotient.mk
      (Finsupp.single
        ⟨x.p - 1, x.q, (sub_add_eq_add_sub x.p 1 x.q).trans (congrArg (· - 1) x.hpq),
          M.d x.p x.m, x.b⟩ 1 +
        paritySign k x.p •
          Finsupp.single
            ⟨x.p, x.q - 1, (add_sub_assoc x.p x.q 1).symm.trans (congrArg (· - 1) x.hpq),
              x.m, B.d x.q x.b⟩ 1)

/-- Acyclicity of the dg tensor product `M ⊗_A B`. -/
def IsDGTensorAcyclic {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (M : DGMod A) : Prop :=
  ∀ (n : ℤ) (z : DGTensorGen M B n →₀ k),
    dgTensorPreD g M n z = 0 →
    ∃ w : DGTensorGen M B (n + 1) →₀ k,
      Submodule.Quotient.mk (p := dgTensorRel g M n) z =
        degCast k (DGTensorSpace g M) (add_sub_cancel_right n 1) (dgTensorPreD g M (n + 1) w)

/-- A morphism `g : Hom A B` of connective cdgas is K-flat if `- ⊗_A B` preserves acyclicity of all
differential graded `A`-modules. -/
def IsKFlat {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) : Prop :=
  ∀ M : DGMod A, IsAcyclic M → IsDGTensorAcyclic g M

/-- Homogeneous generators of the `(m + 1)`-fold tensor power `(B^{⊗_A (m + 1)})_n`. -/
structure CechGen {k : Type} [Field k] (B : ConnCDGA k) (m : ℕ) (n : ℤ) where
  degs : Fin (m + 1) → ℤ
  sum_eq : (∑ j : Fin (m + 1), degs j) = n
  vals : ∀ j : Fin (m + 1), B.deg (degs j)

/-- Sum of degrees strictly preceding slot `i`. -/
def prefDeg {m : ℕ} (degs : Fin (m + 1) → ℤ) (i : Fin (m + 1)) : ℤ :=
  ∑ j ∈ Finset.univ.filter (· < i), degs j

/-- Replace value at slot `i` in a `CechGen`. -/
def CechGen.updVal {k : Type} [Field k] {B : ConnCDGA k} {m : ℕ} {n : ℤ}
    (x : CechGen B m n) (i : Fin (m + 1)) (u : B.deg (x.degs i)) : CechGen B m n where
  degs := x.degs
  sum_eq := x.sum_eq
  vals j := if h : j = i then h ▸ u else x.vals j

/-- Multiply slot `i` on the left by `g.f r a`. -/
def cechActGen {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) {m : ℕ} {n : ℤ}
    (r : ℤ) (a : A.deg r) (d₀ : Fin (m + 1) → ℤ) (hs : r + (∑ j, d₀ j) = n)
    (v : ∀ j, B.deg (d₀ j)) (i : Fin (m + 1)) : CechGen B m n where
  degs j := if j = i then r + d₀ j else d₀ j
  sum_eq :=
    (Finset.sum_congr rfl fun j _ =>
      dite (j = i)
        (fun h => (if_pos h).trans (congrArg (· + d₀ j) (if_pos h).symm))
        (fun h => (if_neg h).trans ((zero_add (d₀ j)).symm.trans
          (congrArg (· + d₀ j) (if_neg h).symm)))).trans
      (Finset.sum_add_distrib.trans
        ((congrArg (· + ∑ j, d₀ j)
          ((Finset.sum_ite_eq' Finset.univ i fun _ => r).trans
            (if_pos (Finset.mem_univ i)))).trans hs))
  vals j :=
    if h : j = i then
      (if_pos h).symm ▸ B.mul r (d₀ j) (g.f r a) (v j)
    else
      (if_neg h).symm ▸ v j

/-- Relations defining `(B^{⊗_A (m + 1)})_n` as a quotient of `CechGen B m n →₀ k`. -/
noncomputable def cechRel {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ) (n : ℤ) :
    Submodule k (CechGen B m n →₀ k) :=
  Submodule.span k
    { w |
      (∃ (x : CechGen B m n) (i : Fin (m + 1)) (u₁ u₂ : B.deg (x.degs i)),
        w = Finsupp.single (x.updVal i (u₁ + u₂)) 1 -
          Finsupp.single (x.updVal i u₁) 1 - Finsupp.single (x.updVal i u₂) 1) ∨
      (∃ (x : CechGen B m n) (i : Fin (m + 1)) (c : k) (u : B.deg (x.degs i)),
        w = Finsupp.single (x.updVal i (c • u)) 1 - c • Finsupp.single (x.updVal i u) 1) ∨
      (∃ (r : ℤ) (a : A.deg r) (d₀ : Fin (m + 1) → ℤ) (hs : r + (∑ j, d₀ j) = n)
          (v : ∀ j, B.deg (d₀ j)) (i : Fin (m + 1)),
        w = Finsupp.single (cechActGen g r a d₀ hs v 0) 1 -
          koszulSign k r (prefDeg d₀ i) • Finsupp.single (cechActGen g r a d₀ hs v i) 1) }

/-- The `k`-module `(B^{⊗_A (m + 1)})_n` of the cosimplicial Cech conerve of `g`. -/
def CechSpace {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ) (n : ℤ) : Type :=
  (CechGen B m n →₀ k) ⧸ cechRel g m n

noncomputable instance {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ) (n : ℤ) :
    AddCommGroup (CechSpace g m n) :=
  Submodule.Quotient.addCommGroup _

noncomputable instance {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ) (n : ℤ) :
    Module k (CechSpace g m n) :=
  Submodule.Quotient.module _

/-- Apply the internal differential `B.d` to slot `i` of a `CechGen`. -/
def CechGen.diffAt {k : Type} [Field k] {B : ConnCDGA k} {m : ℕ} {n : ℤ}
    (x : CechGen B m n) (i : Fin (m + 1)) : CechGen B m (n - 1) where
  degs j := if j = i then x.degs j - 1 else x.degs j
  sum_eq :=
    (Finset.sum_congr rfl fun j _ =>
      dite (j = i)
        (fun h => (if_pos h).trans ((sub_eq_add_neg _ _).trans (congrArg _ (if_pos h).symm)))
        (fun h => (if_neg h).trans ((add_zero _).symm.trans (congrArg _ (if_neg h).symm)))).trans
      (Finset.sum_add_distrib.trans
        ((congrArg (∑ j, x.degs j + ·)
          ((Finset.sum_ite_eq' Finset.univ i fun _ => (-1 : ℤ)).trans
            (if_pos (Finset.mem_univ i)))).trans
          ((sub_eq_add_neg _ _).symm.trans (congrArg (· - 1) x.sum_eq))))
  vals j :=
    if h : j = i then
      (if_pos h).symm ▸ B.d (x.degs j) (x.vals j)
    else
      (if_neg h).symm ▸ x.vals j

/-- Insert `B.one : B.deg 0` at position `l : Fin (m + 2)` (the `l`-th coface on generators). -/
def CechGen.cofaceAt {k : Type} [Field k] {B : ConnCDGA k} {m : ℕ} {n : ℤ}
    (l : Fin (m + 2)) (x : CechGen B m n) : CechGen B (m + 1) n where
  degs := l.insertNth 0 x.degs
  sum_eq :=
    (Fin.sum_univ_succAbove (l.insertNth (0 : ℤ) x.degs) l).trans
      ((congrArg₂ (· + ·) (l.insertNth_apply_same (α := fun _ => ℤ) 0 x.degs)
        (Finset.sum_congr rfl fun j _ =>
          l.insertNth_apply_succAbove (α := fun _ => ℤ) 0 x.degs j)).trans
        ((zero_add _).trans x.sum_eq))
  vals :=
    let d' : Fin (m + 2) → ℤ := l.insertNth (α := fun _ => ℤ) 0 x.degs
    @Fin.insertNth (m + 1) (fun j => B.deg (d' j)) l
      ((show d' l = 0 from l.insertNth_apply_same (α := fun _ => ℤ) 0 x.degs).symm ▸ B.one)
      (fun j =>
        (show d' (l.succAbove j) = x.degs j from
          l.insertNth_apply_succAbove (α := fun _ => ℤ) 0 x.degs j).symm ▸ x.vals j)

/-- Pre-differential on `CechGen B m n →₀ k`. -/
noncomputable def cechPreD {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ) (n : ℤ) :
    (CechGen B m n →₀ k) →ₗ[k] CechSpace g m (n - 1) :=
  Finsupp.linearCombination k fun x =>
    ∑ i : Fin (m + 1),
      paritySign k (prefDeg x.degs i) • Submodule.Quotient.mk (Finsupp.single (x.diffAt i) 1)

/-- `l`-th coface pre-map on `CechGen B m n →₀ k`. -/
noncomputable def cechPreCoface {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ)
    (n : ℤ) (l : Fin (m + 2)) : (CechGen B m n →₀ k) →ₗ[k] CechSpace g (m + 1) n :=
  Finsupp.linearCombination k fun x =>
    Submodule.Quotient.mk (Finsupp.single (x.cofaceAt l) 1)

/-- Induced internal differential `CechSpace g m n →ₗ[k] CechSpace g m (n - 1)` (the unique quotient
lift of `cechPreD g m n`, since `cechRel g m n ≤ ker (cechPreD g m n)` holds unconditionally). -/
noncomputable def cechD {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ) (n : ℤ) :
    CechSpace g m n →ₗ[k] CechSpace g m (n - 1) :=
  open Classical in
  if h : cechRel g m n ≤ LinearMap.ker (cechPreD g m n) then
    Submodule.liftQ (cechRel g m n) (cechPreD g m n) h
  else 0

/-- Induced `l`-th coface map `CechSpace g m n →ₗ[k] CechSpace g (m + 1) n` (the unique quotient
lift of `cechPreCoface g m n l`, since `cechRel g m n ≤ ker (cechPreCoface g m n l)` holds
unconditionally). -/
noncomputable def cechCoface {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ) (n : ℤ)
    (l : Fin (m + 2)) : CechSpace g m n →ₗ[k] CechSpace g (m + 1) n :=
  open Classical in
  if h : cechRel g m n ≤ LinearMap.ker (cechPreCoface g m n l) then
    Submodule.liftQ (cechRel g m n) (cechPreCoface g m n l) h
  else 0

/-- Alternating cosimplicial differential `∑_{l = 0}^{m + 1} (-1)^l δ^l`. -/
noncomputable def cechHoriz {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (m : ℕ) (n : ℤ) :
    CechSpace g m n →ₗ[k] CechSpace g (m + 1) n :=
  ∑ l : Fin (m + 2), paritySign k (l : ℤ) • cechCoface g m n l

/-- Product totalization `Tot^Π_n(C(g)) = ∏_{p : ℕ} (B^{⊗_A (p + 1)})_{n + p}`. -/
def TotSpace {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (n : ℤ) : Type :=
  ∀ p : ℕ, CechSpace g p (n + (p : ℤ))

noncomputable instance {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (n : ℤ) :
    AddCommGroup (TotSpace g n) :=
  Pi.addCommGroup

noncomputable instance {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (n : ℤ) :
    Module k (TotSpace g n) :=
  Pi.module _ _ k

/-- Total differential `Tot^Π_n(C(g)) →ₗ[k] Tot^Π_{n - 1}(C(g))`. -/
noncomputable def totD {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (n : ℤ) :
    TotSpace g n →ₗ[k] TotSpace g (n - 1) :=
  have hs : ∀ r : ℕ, n + ((r + 1 : ℕ) : ℤ) - 1 = n - 1 + ((r + 1 : ℕ) : ℤ) :=
    fun r => add_sub_right_comm n ((r + 1 : ℕ) : ℤ) 1
  have hh : ∀ r : ℕ, n + (r : ℤ) = n - 1 + ((r + 1 : ℕ) : ℤ) := fun r =>
    (congrArg (n + ·) (add_sub_cancel_right (r : ℤ) 1).symm).trans
      ((add_sub_assoc n ((r : ℤ) + 1) 1).symm.trans
        ((add_sub_right_comm n ((r : ℤ) + 1) 1).trans
          (congrArg ((n - 1) + ·) (Nat.cast_succ r).symm)))
  { toFun := fun x p =>
      Nat.casesOn p
        (degCast k (CechSpace g 0) (add_sub_right_comm n (0 : ℤ) 1)
          (cechD g 0 (n + (0 : ℤ)) (x 0)))
        fun r =>
          paritySign k ((r + 1 : ℕ) : ℤ) •
              degCast k (CechSpace g (r + 1)) (hs r)
                (cechD g (r + 1) (n + ((r + 1 : ℕ) : ℤ)) (x (r + 1))) +
            degCast k (CechSpace g (r + 1)) (hh r) (cechHoriz g r (n + (r : ℤ)) (x r))
    map_add' := fun x y =>
      funext fun p =>
        Nat.casesOn p
          (((degCast k (CechSpace g 0) _).comp (cechD g 0 _)).map_add (x 0) (y 0))
          fun r =>
            (congrArg₂ (· + ·)
              ((paritySign k ((r + 1 : ℕ) : ℤ) •
                (degCast k (CechSpace g (r + 1)) (hs r)).comp (cechD g (r + 1) _)).map_add
                (x (r + 1)) (y (r + 1)))
              (((degCast k (CechSpace g (r + 1)) (hh r)).comp (cechHoriz g r _)).map_add
                (x r) (y r))).trans
              (add_add_add_comm _ _ _ _)
    map_smul' := fun c x =>
      funext fun p =>
        Nat.casesOn p
          (((degCast k (CechSpace g 0) _).comp (cechD g 0 _)).map_smul c (x 0))
          fun r =>
            (congrArg₂ (· + ·)
              ((paritySign k ((r + 1 : ℕ) : ℤ) •
                (degCast k (CechSpace g (r + 1)) (hs r)).comp (cechD g (r + 1) _)).map_smul
                c (x (r + 1)))
              (((degCast k (CechSpace g (r + 1)) (hh r)).comp (cechHoriz g r _)).map_smul
                c (x r))).trans
              (smul_add c _ _).symm }

/-- Boundary operator `Tot^Π_{n + 1}(C(g)) →ₗ[k] Tot^Π_n(C(g))`. -/
noncomputable def totBdry {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (n : ℤ) :
    TotSpace g (n + 1) →ₗ[k] TotSpace g n :=
  (degCast k (TotSpace g) (add_sub_cancel_right n 1)).comp (totD g (n + 1))

/-- Augmentation `A_n → Tot^Π_n(C(g))` sending `a` to `(g(a), 0, 0, ...)`. -/
noncomputable def totAug {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) (n : ℤ) :
    A.deg n → TotSpace g n :=
  fun a p =>
    Nat.casesOn p
      (Submodule.Quotient.mk
        (Finsupp.single
          ⟨fun _ => n + (0 : ℤ),
            (Finset.sum_const _).trans (one_nsmul _),
            fun _ => degCast k B.deg (add_zero n).symm (g.f n a)⟩ 1))
      fun _ => 0

/-- The augmentation `A → τ_{≥ 0} Tot^Π(C(g))` induces a bijection on `H_n` for every `n : ℕ`. -/
def IsTotQuasiIso {k : Type} [Field k] {A B : ConnCDGA k} (g : Hom A B) : Prop :=
  ∀ n : ℕ,
    (∀ z : LinearMap.ker (A.d n),
      totAug g n z.1 ∈ LinearMap.range (totBdry g n) → z.1 ∈ LinearMap.range (A.bdry n)) ∧
    (∀ y : LinearMap.ker (totD g n),
      ∃ z : LinearMap.ker (A.d n), y.1 - totAug g n z.1 ∈ LinearMap.range (totBdry g n))

/-- A morphism `f : Hom A B` of connective cdgas over a field `k` of characteristic zero is an
effective monomorphism in the infinity-category of animated commutative `k`-algebras if, for a
K-flat resolution `A → B' → B` of `f`, the augmentation from `A` to the connective homotopy limit
`τ_{≥ 0} Tot^Π` of the derived cosimplicial Cech conerve of `f` is a quasi-isomorphism. -/
def IsEffectiveMono {k : Type} [Field k] {A B : ConnCDGA k} (f : Hom A B) : Prop :=
  ∃ (B' : ConnCDGA k) (g : Hom A B') (q : Hom B' B),
    q.comp g = f ∧ IsQuasiIso q ∧ IsKFlat g ∧ IsTotQuasiIso g

/-- For every field `k` of characteristic zero and every etale morphism `f : A → B` of animated
commutative `k`-algebras (presented by connective differential graded commutative `k`-algebras),
`f` is an effective monomorphism if and only if its `0`-truncation `pi_0(f) : pi_0(A) → pi_0(B)`
is an effective monomorphism of ordinary commutative `k`-algebras. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (A B : ConnCDGA k) (f : Hom A B),
      IsEtale f →
      (IsEffectiveMono f ↔ IsEffectiveMonoCommAlg (pi0Map f)) := by
  sorry

end OMA.S_mo_490993
