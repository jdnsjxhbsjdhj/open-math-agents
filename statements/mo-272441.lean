import Mathlib

/-!
# The base ring of the DG-category of quasi-coherent sheaves on a derived affine scheme

Source: https://mathoverflow.net/questions/272441

The question asks over which base ring the categories `QC(X)` and `Perf(X)` are linear when `X` is a
derived stack: an ordinary commutative ring `k` (so that they are DG-categories over `k`), or a derived
ring.

For a derived affine scheme `X = Spec A`, with `A` a commutative DG-ring, the DG-categories `QC(X)` and
`Perf(X)` are full DG-subcategories of the DG-category of DG-modules over `A` (homotopically projective
modules, respectively perfect ones) which contain `A` itself. `main` proves, for every full
DG-subcategory `P` of DG-modules which contains `A`:

1. for every commutative DG-ring `R`, the `R`-linear structures on `P` are the morphisms of DG-rings
   `R → A`, where `φ : R → A` corresponds to the action `r • x = φ(r) x`; so the base is the derived ring
   `A` itself, and it is universal;
2. for every ordinary commutative ring `k`, the `k`-linear structures on `P` are the ring homomorphisms
   from `k` to the ring of closed elements of degree `0` of `A`.

The third part is an obstruction for the spectral case, valid in all DG-categories, and so for the
DG-categories of quasi-coherent sheaves on all derived stacks in the sense of Toën and Vezzosi:

3. in every DG-category, if `C` is a cone of `n : E → E`, then `n : C → C` is homotopic to zero; the same
   holds for the action of any scalar of a linear structure.

A stable category with an object `E` such that `n` is not zero on `E/n` (as for the sphere spectrum and
`n = 2`) is therefore not a DG-category over any commutative ring.
-/

namespace OMA.S_mo_272441

/-- A (graded) commutative DG-ring, with cohomological grading. -/
structure CDGA where
  C : ℤ → Type
  [grp : ∀ n, AddCommGroup (C n)]
  d : ∀ {m n : ℤ}, m + 1 = n → C m →+ C n
  mul : ∀ {m n p : ℤ}, m + n = p → C m →+ C n →+ C p
  one : C 0
  d_d : ∀ {m n p : ℤ} (h : m + 1 = n) (h' : n + 1 = p) (x : C m), d h' (d h x) = 0
  one_mul : ∀ {n : ℤ} (h : 0 + n = n) (x : C n), mul h one x = x
  mul_one : ∀ {n : ℤ} (h : n + 0 = n) (x : C n), mul h x one = x
  mul_assoc : ∀ {a b c ab bc abc : ℤ} (h₁ : a + b = ab) (h₂ : ab + c = abc) (h₃ : b + c = bc)
    (h₄ : a + bc = abc) (x : C a) (y : C b) (z : C c),
    mul h₂ (mul h₁ x y) z = mul h₄ x (mul h₃ y z)
  leibniz : ∀ {m n p m' n' p' : ℤ} (h : m + n = p) (hm : m + 1 = m') (hn : n + 1 = n') (hp : p + 1 = p')
    (h₁ : m' + n = p') (h₂ : m + n' = p') (x : C m) (y : C n),
    d hp (mul h x y) = mul h₁ (d hm x) y + m.negOnePow • mul h₂ x (d hn y)
  mul_comm : ∀ {m n p : ℤ} (h : m + n = p) (h' : n + m = p) (x : C m) (y : C n),
    mul h x y = (m * n).negOnePow • mul h' y x
  mul_self : ∀ {m p : ℤ} (h : m + m = p), Odd m → ∀ x : C m, mul h x x = 0

instance (A : CDGA) (n : ℤ) : AddCommGroup (A.C n) := A.grp n

/-- A morphism of commutative DG-rings. -/
structure CDGA.Hom (R A : CDGA) where
  map : ∀ n, R.C n →+ A.C n
  map_one : map 0 R.one = A.one
  map_mul : ∀ {m n p : ℤ} (h : m + n = p) (x : R.C m) (y : R.C n),
    map p (R.mul h x y) = A.mul h (map m x) (map n y)
  map_d : ∀ {m n : ℤ} (h : m + 1 = n) (x : R.C m), map n (R.d h x) = A.d h (map m x)

/-- A ring homomorphism from an ordinary commutative ring to the closed elements of degree `0`. -/
structure CDGA.Point (k : Type) [CommRing k] (A : CDGA) where
  map : k →+ A.C 0
  map_one : map 1 = A.one
  map_mul : ∀ x y, map (x * y) = A.mul (add_zero 0) (map x) (map y)
  closed : ∀ {n : ℤ} (h : 0 + 1 = n) (x : k), A.d h (map x) = 0

/-- A DG-module over a commutative DG-ring. -/
structure DGMod (A : CDGA) where
  C : ℤ → Type
  [grp : ∀ n, AddCommGroup (C n)]
  d : ∀ {m n : ℤ}, m + 1 = n → C m →+ C n
  smul : ∀ {m n p : ℤ}, m + n = p → A.C m →+ C n →+ C p
  d_d : ∀ {m n p : ℤ} (h : m + 1 = n) (h' : n + 1 = p) (x : C m), d h' (d h x) = 0
  one_smul : ∀ {n : ℤ} (h : 0 + n = n) (x : C n), smul h A.one x = x
  mul_smul : ∀ {a b c ab bc abc : ℤ} (h₁ : a + b = ab) (h₂ : ab + c = abc) (h₃ : b + c = bc)
    (h₄ : a + bc = abc) (x : A.C a) (y : A.C b) (z : C c),
    smul h₂ (A.mul h₁ x y) z = smul h₄ x (smul h₃ y z)
  leibniz : ∀ {m n p m' n' p' : ℤ} (h : m + n = p) (hm : m + 1 = m') (hn : n + 1 = n') (hp : p + 1 = p')
    (h₁ : m' + n = p') (h₂ : m + n' = p') (x : A.C m) (y : C n),
    d hp (smul h x y) = smul h₁ (A.d hm x) y + m.negOnePow • smul h₂ x (d hn y)

instance {A : CDGA} (M : DGMod A) (n : ℤ) : AddCommGroup (M.C n) := M.grp n

/-- `A` as a DG-module over itself. -/
abbrev CDGA.self (A : CDGA) : DGMod A where
  C := A.C
  d := A.d
  smul := A.mul
  d_d := A.d_d
  one_smul := A.one_mul
  mul_smul := A.mul_assoc
  leibniz := A.leibniz

/-- A DG-category; `comp g f` is the composition of `f : X → Y` and `g : Y → Z`. -/
structure DGCat where
  Obj : Type 1
  Hom : Obj → Obj → ℤ → Type
  [grp : ∀ X Y n, AddCommGroup (Hom X Y n)]
  d : ∀ {X Y : Obj} {m n : ℤ}, m + 1 = n → Hom X Y m →+ Hom X Y n
  comp : ∀ {X Y Z : Obj} {m n p : ℤ}, m + n = p → Hom Y Z m →+ Hom X Y n →+ Hom X Z p
  id : ∀ X, Hom X X 0
  d_d : ∀ {X Y : Obj} {m n p : ℤ} (h : m + 1 = n) (h' : n + 1 = p) (f : Hom X Y m), d h' (d h f) = 0
  id_comp : ∀ {X Y : Obj} {n : ℤ} (h : 0 + n = n) (f : Hom X Y n), comp h (id Y) f = f
  comp_id : ∀ {X Y : Obj} {n : ℤ} (h : n + 0 = n) (f : Hom X Y n), comp h f (id X) = f
  assoc : ∀ {W X Y Z : Obj} {a b c ab bc abc : ℤ} (h₁ : a + b = ab) (h₂ : ab + c = abc)
    (h₃ : b + c = bc) (h₄ : a + bc = abc) (h : Hom Y Z a) (g : Hom X Y b) (f : Hom W X c),
    comp h₂ (comp h₁ h g) f = comp h₄ h (comp h₃ g f)
  leibniz : ∀ {X Y Z : Obj} {m n p m' n' p' : ℤ} (h : m + n = p) (hm : m + 1 = m') (hn : n + 1 = n')
    (hp : p + 1 = p') (h₁ : m' + n = p') (h₂ : m + n' = p') (g : Hom Y Z m) (f : Hom X Y n),
    d hp (comp h g f) = comp h₁ (d hm g) f + m.negOnePow • comp h₂ g (d hn f)

instance (𝒜 : DGCat) (X Y : 𝒜.Obj) (n : ℤ) : AddCommGroup (𝒜.Hom X Y n) := 𝒜.grp X Y n

/-- A linear structure over a commutative DG-ring `R` on a DG-category: a morphism of DG-rings from `R` to
the centre, that is, to the graded natural endomorphisms of the identity. -/
structure DGCat.Linear (R : CDGA) (𝒜 : DGCat) where
  act : ∀ (X : 𝒜.Obj) (n : ℤ), R.C n →+ 𝒜.Hom X X n
  act_one : ∀ X, act X 0 R.one = 𝒜.id X
  act_mul : ∀ X {m n p : ℤ} (h : m + n = p) (r : R.C m) (s : R.C n),
    act X p (R.mul h r s) = 𝒜.comp h (act X m r) (act X n s)
  act_d : ∀ X {m n : ℤ} (h : m + 1 = n) (r : R.C m), act X n (R.d h r) = 𝒜.d h (act X m r)
  natural : ∀ {X Y : 𝒜.Obj} {m n p : ℤ} (h : m + n = p) (h' : n + m = p) (r : R.C m) (f : 𝒜.Hom X Y n),
    𝒜.comp h (act Y m r) f = (m * n).negOnePow • 𝒜.comp h' f (act X m r)

/-- A linear structure over an ordinary commutative ring `k` on a DG-category. -/
structure DGCat.OrdinaryLinear (k : Type) [CommRing k] (𝒜 : DGCat) where
  act : ∀ X : 𝒜.Obj, k →+ 𝒜.Hom X X 0
  act_one : ∀ X, act X 1 = 𝒜.id X
  act_mul : ∀ X (r s : k), act X (r * s) = 𝒜.comp (add_zero 0) (act X r) (act X s)
  closed : ∀ X {n : ℤ} (h : 0 + 1 = n) (r : k), 𝒜.d h (act X r) = 0
  natural : ∀ {X Y : 𝒜.Obj} {n : ℤ} (r : k) (f : 𝒜.Hom X Y n),
    𝒜.comp (zero_add n) (act Y r) f = 𝒜.comp (add_zero n) f (act X r)

/-- `C` is a cone of `f : X → Y`: as a graded object it is the sum of `Y` and the shift of `X`, and the
differentials of the inclusions and of the projections are those of a mapping cone. -/
structure DGCat.Cone (𝒜 : DGCat) {X Y : 𝒜.Obj} (f : 𝒜.Hom X Y 0) (C : 𝒜.Obj) where
  inl : 𝒜.Hom X C (-1)
  inr : 𝒜.Hom Y C 0
  fst : 𝒜.Hom C X 1
  snd : 𝒜.Hom C Y 0
  fst_inl : 𝒜.comp (by norm_num) fst inl = 𝒜.id X
  snd_inr : 𝒜.comp (by norm_num) snd inr = 𝒜.id Y
  fst_inr : 𝒜.comp (add_zero 1) fst inr = 0
  snd_inl : 𝒜.comp (zero_add (-1)) snd inl = 0
  sum : 𝒜.comp (by norm_num) inl fst + 𝒜.comp (by norm_num) inr snd = 𝒜.id C
  d_inl : 𝒜.d (by norm_num) inl = 𝒜.comp (add_zero 0) inr f
  d_inr : 𝒜.d (zero_add 1) inr = 0
  d_fst : 𝒜.d (n := 2) (by norm_num) fst = 0
  d_snd : 𝒜.d (zero_add 1) snd = - 𝒜.comp (zero_add 1) f fst

section Modules

variable {A : CDGA}

/-- The `A`-linear maps of degree `n` from `M` to `N`: families of additive maps `M^i → N^j` for
`i + n = j` which commute with the action of `A` up to the usual sign. -/
def homs (M N : DGMod A) (n : ℤ) :
    AddSubgroup (∀ q : {q : ℤ × ℤ // q.1 + n = q.2}, M.C q.1.1 →+ N.C q.1.2) where
  carrier := {f | ∀ {a i j i' j' : ℤ} (h : i + n = j) (h' : i' + n = j') (ha : a + i = i')
    (hb : a + j = j') (r : A.C a) (x : M.C i),
    f ⟨(i', j'), h'⟩ (M.smul ha r x) = (n * a).negOnePow • N.smul hb r (f ⟨(i, j), h⟩ x)}
  zero_mem' := by intros; simp
  add_mem' := by
    intro f g hf hg a i j i' j' h h' ha hb r x
    simp only [Pi.add_apply, AddMonoidHom.add_apply, map_add, smul_add]
    rw [hf h h' ha hb, hg h h' ha hb]
  neg_mem' := by
    intro f hf a i j i' j' h h' ha hb r x
    simp only [Pi.neg_apply, AddMonoidHom.neg_apply, map_neg, smul_neg]
    rw [hf h h' ha hb]

/-- The component `M^i → N^j` of a map of degree `n`. -/
def homs.app {M N : DGMod A} {n : ℤ} (f : homs M N n) {i j : ℤ} (h : i + n = j) : M.C i →+ N.C j :=
  f.1 ⟨(i, j), h⟩

/-- `𝒜` is the full DG-subcategory of DG-modules over `A` on the class `P`: its objects are the modules
in `P`, its morphisms are the `A`-linear maps of all degrees, with the usual composition and the usual
differential `d f = d ∘ f - (-1)^n f ∘ d`. -/
structure FullSubcategory (P : DGMod A → Prop) (𝒜 : DGCat) where
  obj : {M : DGMod A // P M} ≃ 𝒜.Obj
  hom : ∀ (M N : {M : DGMod A // P M}) (n : ℤ), homs M.1 N.1 n ≃+ 𝒜.Hom (obj M) (obj N) n
  hom_id : ∀ M {i : ℤ} (h : i + 0 = i) (x : M.1.C i), homs.app ((hom M M 0).symm (𝒜.id (obj M))) h x = x
  hom_comp : ∀ (M N K : {M : DGMod A // P M}) {m n p i j l : ℤ} (h : m + n = p) (hi : i + n = j)
    (hj : j + m = l) (hl : i + p = l) (g : homs N.1 K.1 m) (f : homs M.1 N.1 n) (x : M.1.C i),
    homs.app ((hom M K p).symm (𝒜.comp h (hom N K m g) (hom M N n f))) hl x = homs.app g hj (homs.app f hi x)
  hom_d : ∀ (M N : {M : DGMod A // P M}) {n n' i i' j l : ℤ} (h : n + 1 = n') (hi : i + 1 = i')
    (hj : i + n = j) (hl : j + 1 = l) (hl' : i' + n = l) (hl'' : i + n' = l) (f : homs M.1 N.1 n)
    (x : M.1.C i),
    homs.app ((hom M N n').symm (𝒜.d h (hom M N n f))) hl'' x =
      N.1.d hl (homs.app f hj x) - n.negOnePow • homs.app f hl' (M.1.d hi x)

end Modules

theorem main :
    (∀ (A : CDGA) (P : DGMod A → Prop), P A.self →
      ∃ (𝒜 : DGCat) (ι : FullSubcategory P 𝒜),
        (∀ R : CDGA, ∃ e : 𝒜.Linear R ≃ R.Hom A,
          ∀ (L : 𝒜.Linear R) (M : {M : DGMod A // P M}) {n i j : ℤ} (h : i + n = j) (h' : n + i = j)
            (r : R.C n) (x : M.1.C i),
            homs.app ((ι.hom M M n).symm (L.act (ι.obj M) n r)) h x = M.1.smul h' ((e L).map n r) x) ∧
        (∀ (k : Type) [CommRing k], ∃ e : 𝒜.OrdinaryLinear k ≃ A.Point k,
          ∀ (L : 𝒜.OrdinaryLinear k) (M : {M : DGMod A // P M}) {i : ℤ} (h : i + 0 = i) (h' : 0 + i = i)
            (r : k) (x : M.1.C i),
            homs.app ((ι.hom M M 0).symm (L.act (ι.obj M) r)) h x = M.1.smul h' ((e L).map r) x)) ∧
    (∀ (𝒜 : DGCat) (E C : 𝒜.Obj) (n : ℤ), 𝒜.Cone (n • 𝒜.id E) C →
      ∃ h : 𝒜.Hom C C (-1), 𝒜.d (by norm_num) h = n • 𝒜.id C) ∧
    (∀ (𝒜 : DGCat) (R : CDGA) (L : 𝒜.Linear R) (E C : 𝒜.Obj) (r : R.C 0), 𝒜.Cone (L.act E 0 r) C →
      ∃ h : 𝒜.Hom C C (-1), 𝒜.d (by norm_num) h = L.act C 0 r) := by
  sorry

end OMA.S_mo_272441
