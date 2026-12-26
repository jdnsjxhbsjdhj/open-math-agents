import Mathlib

/-!
# Hypercube of chain complexes as a functor from `(Δ¹)ⁿ` to the `∞`-category of chain complexes

Source: https://mathoverflow.net/questions/464259 (Faniel, 2024-02-15; CC BY-SA 4.0).

A hypercube of chain complexes of dimension `n` over a commutative ring `k` (in particular, over
any field `k`) consists of `ℤ`-graded `k`-modules `C ε` for `ε ∈ {0, 1}ⁿ` and `k`-linear maps
`D ε ε' : C ε → C ε'` for `ε ≤ ε'` shifting the `ℤ`-grading by `‖ε' - ε‖₁ - 1` and satisfying
`∑_{ε ≤ δ ≤ ε'} D δ ε' ∘ D ε δ = 0` for every `ε ≤ ε'`.

The question asks whether every hypercube of chain complexes can be regarded as a functor from
the simplicial set `(Δ¹)ⁿ` to the `∞`-category of chain complexes, and in particular whether for
`n = 2` (where a hypercube with appropriate signs corresponds to a homotopy-commutative square of
chain complexes) such a diagram can be regarded as a functor from `Δ¹ × Δ¹` to the `∞`-category
of chain complexes.

Here the `∞`-category of chain complexes is modeled by Lurie's differential graded nerve
`N_dg(Ch_k)` (Higher Algebra, Construction 1.3.1.6). `main` states:
1. Existence of `N_dg(Ch_k)` as a simplicial set `N : SSet.{u + 1}`, and that every realization
   of `N_dg(Ch_k)` satisfies the inner horn-filling condition (`IsQuasicategory N`).
2. For every `n : ℕ`, explicit maps `toFunctor : Hypercube k n → ((Δ¹)ⁿ ⟶ N)` and
   `ofFunctor : ((Δ¹)ⁿ ⟶ N) → Hypercube k n` such that `ofFunctor (toFunctor H) = H` (exact
   faithful recovery of the entire hypercube and all higher homotopies), with `toFunctor H`
   sending each vertex `ε` to `(C ε, D ε ε)` and each unit edge `ε < ε'` (`‖ε' - ε‖₁ = 1`) to
   the signed chain map `signedD H ε ε'`.
3. For `n = 2`, an explicit bijection between `HomotopyCommSquare k` and `Hypercube k 2` via
   signs, together with explicit maps between `HomotopyCommSquare k` and `(Δ¹ ⊗ Δ¹ ⟶ N)` whose
   round-trip recovers the square identically (all four vertices, all four boundary chain maps,
   and the chain homotopy as the difference of the two nondegenerate `2`-simplices).
-/

namespace OMA.S_mo_464259

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory
open scoped DirectSum

/-- Total underlying `k`-module `⨁ i : ℤ, C i` of a `ℤ`-graded `k`-module. -/
abbrev Total (C : ℤ → Type u) [∀ i, AddCommGroup (C i)] : Type u :=
  ⨁ i : ℤ, C i

/-- A `k`-linear map between `ℤ`-graded `k`-modules shifts the grading by `d : ℤ` if every
homogeneous element of degree `i` maps into the `(i + d)`-th summand. -/
def ShiftsDegree {k : Type u} [CommRing k] {A B : ℤ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)]
    (f : Total A →ₗ[k] Total B) (d : ℤ) : Prop :=
  ∀ (i : ℤ) (x : A i),
    f (DirectSum.of A i x) = DirectSum.of B (i + d) (f (DirectSum.of A i x) (i + d))

/-- A `ℤ`-graded chain complex of `k`-modules (homological grading: `d` shifts degree by `-1`). -/
structure ChainComplex (k : Type u) [CommRing k] where
  C : ℤ → Type u
  [instAdd : ∀ i, AddCommGroup (C i)]
  [instMod : ∀ i, Module k (C i)]
  d : Total C →ₗ[k] Total C
  d_shifts : ShiftsDegree d (-1)
  d_comp_d : d.comp d = 0

instance {k : Type u} [CommRing k] (X : ChainComplex k) (i : ℤ) : AddCommGroup (X.C i) :=
  X.instAdd i

instance {k : Type u} [CommRing k] (X : ChainComplex k) (i : ℤ) : Module k (X.C i) :=
  X.instMod i

/-- Cast a homogeneous linear map along equalities of chain complexes. -/
def castHom {k : Type u} [CommRing k] {A B A' B' : ChainComplex k}
    (hA : A = A') (hB : B = B') (g : Total A.C →ₗ[k] Total B.C) :
    Total A'.C →ₗ[k] Total B'.C :=
  Eq.rec (motive := fun X _ => Total X.C →ₗ[k] Total B'.C)
    (Eq.rec (motive := fun Y _ => Total A.C →ₗ[k] Total Y.C) g hB) hA

/-- The internal-hom differential `d_Hom(m, f) = d_B ∘ f - (-1)^m • (f ∘ d_A)` in the dg-category
of chain complexes (homological grading). -/
def dHom {k : Type u} [CommRing k] (A B : ChainComplex k) (m : ℕ)
    (f : Total A.C →ₗ[k] Total B.C) : Total A.C →ₗ[k] Total B.C :=
  B.d.comp f - ((-1 : ℤ) ^ m) • f.comp A.d

/-- Predicate that `a :: (mid ++ [b])` is strictly increasing. -/
abbrev IsStrictChain {α : Type*} [LT α] (a b : α) (mid : List α) : Prop :=
  (a :: (mid ++ [b])).Pairwise (· < ·)

/-- Raw data of an `r`-simplex in Lurie's differential graded nerve of `ChainComplex k`. -/
structure DGNerveRaw (k : Type u) [CommRing k] (r : ℕ) where
  X : Fin (r + 1) → ChainComplex k
  f : ∀ (a b : Fin (r + 1)), List (Fin (r + 1)) → (Total (X a).C →ₗ[k] Total (X b).C)

/-- An `r`-simplex of Lurie's differential graded nerve `N_dg(Ch_k)` (Higher Algebra,
Construction 1.3.1.6). Each strict chain `a < mid_0 < ... < mid_{m-1} < b` carries a degree-`m`
linear map `f a b mid : X a → X b` satisfying the exact dg-nerve differential identity. -/
structure DGNerveSimplex (k : Type u) [CommRing k] (r : ℕ) extends DGNerveRaw k r where
  f_zero_of_not_strict : ∀ a b mid, ¬ IsStrictChain a b mid → f a b mid = 0
  f_shifts : ∀ a b mid, IsStrictChain a b mid → ShiftsDegree (f a b mid) (mid.length : ℤ)
  dg_eq : ∀ a b mid, IsStrictChain a b mid →
    dHom (X a) (X b) mid.length (f a b mid) =
      ∑ j : Fin mid.length,
        ((-1 : ℤ) ^ (mid.length - j.val)) •
          (f a b (mid.eraseIdx j.val) -
            (f (mid.get j) b (mid.drop (j.val + 1))).comp
              (f a (mid.get j) (mid.take j.val)))

/-- Simplicial pullback of raw dg-nerve simplex data along `α : ⦋s⦌ ⟶ ⦋r⦌`. -/
noncomputable abbrev dgNervePullbackRaw {k : Type u} [CommRing k] {r s : ℕ}
    (α : ⦋s⦌ ⟶ ⦋r⦌) (σ : DGNerveRaw k r) : DGNerveRaw k s where
  X i := σ.X (α.toOrderHom i)
  f a b mid :=
    if IsStrictChain a b mid then
      if IsStrictChain (α.toOrderHom a) (α.toOrderHom b) (mid.map α.toOrderHom) then
        σ.f (α.toOrderHom a) (α.toOrderHom b) (mid.map α.toOrderHom)
      else if h : mid = [] ∧ α.toOrderHom a = α.toOrderHom b then
        Eq.rec (motive := fun x _ => Total (σ.X (α.toOrderHom a)).C →ₗ[k] Total (σ.X x).C)
          LinearMap.id h.2
      else 0
    else 0

/-- Specification that a simplicial set `N` is Lurie's differential graded nerve `N_dg(Ch_k)`. -/
def IsDgNerve (k : Type u) [CommRing k] (N : SSet.{u + 1}) : Prop :=
  ∃ e : ∀ r : ℕ, N _⦋r⦌ ≃ DGNerveSimplex k r,
    ∀ {r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (σ : N _⦋r⦌),
      (e s (N.map α.op σ)).toDGNerveRaw = dgNervePullbackRaw α (e r σ).toDGNerveRaw

/-- Universe-polymorphic inner horn-filling condition (`∞`-category / quasicategory). -/
def IsQuasicategory (S : SSet.{u}) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃i : Fin (m + 3)⦄ (σ₀ : (Λ[m + 2, i] : SSet.{u}) ⟶ S),
    0 < i → i < Fin.last (m + 2) →
      ∃ σ : (Δ[m + 2] : SSet.{u}) ⟶ S, σ₀ = Λ[m + 2, i].ι ≫ σ

/-- The `n`-fold Cartesian product simplicial set `(Δ¹)ⁿ`. -/
def cubeSSet (n : ℕ) : SSet.{u} where
  obj m := Fin n → (Δ[1] : SSet.{u}).obj m
  map f := TypeCat.ofHom fun x i => (Δ[1] : SSet.{u}).map f (x i)
  map_id m := ConcreteCategory.ext_apply fun x => funext fun i =>
    ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_id m) (x i)
  map_comp f g := ConcreteCategory.ext_apply fun x => funext fun i =>
    (ConcreteCategory.congr_hom ((Δ[1] : SSet.{u}).map_comp f g) (x i)).trans
      (ConcreteCategory.comp_apply (Δ[1].map f) (Δ[1].map g) (x i))

/-- The `0`-simplex of `(Δ¹)ⁿ` at vertex `ε : Fin n → Fin 2`. -/
def cubeVertex (n : ℕ) (ε : Fin n → Fin 2) : (cubeSSet.{u} n) _⦋0⦌ :=
  fun i => if ε i = 0 then SSet.stdSimplex.objMk₁ (n := 0) 1 else SSet.stdSimplex.objMk₁ (n := 0) 0

/-- The `1`-simplex of `(Δ¹)ⁿ` from `ε` to `ε'` (for `ε ≤ ε'`). -/
def cubeEdge (n : ℕ) (ε ε' : Fin n → Fin 2) : (cubeSSet.{u} n) _⦋1⦌ :=
  fun i =>
    if ε i = 0 then
      if ε' i = 0 then SSet.stdSimplex.objMk₁ (n := 1) 2 else SSet.stdSimplex.objMk₁ (n := 1) 1
    else SSet.stdSimplex.objMk₁ (n := 1) 0

/-- The `L₁`-distance `‖ε' - ε‖₁` between two vertices `ε ≤ ε'` of `{0, 1}ⁿ`. -/
def l1Dist {n : ℕ} (ε ε' : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => ε i < ε' i).card

/-- A hypercube of chain complexes of dimension `n` over `k`, matching the MO 464259 definition:
`ℤ`-graded `k`-modules `C ε` for `ε ∈ {0, 1}ⁿ` and maps `D ε ε' : C ε → C ε'` for `ε ≤ ε'`
shifting gradings by `‖ε' - ε‖₁ - 1` and satisfying `∑_{ε ≤ δ ≤ ε'} D δ ε' ∘ D ε δ = 0`. -/
structure Hypercube (k : Type u) [CommRing k] (n : ℕ) where
  C : (Fin n → Fin 2) → ℤ → Type u
  [instAdd : ∀ ε i, AddCommGroup (C ε i)]
  [instMod : ∀ ε i, Module k (C ε i)]
  D : ∀ (ε ε' : Fin n → Fin 2), ε ≤ ε' → Total (C ε) →ₗ[k] Total (C ε')
  shifts : ∀ ε ε' (h : ε ≤ ε'), ShiftsDegree (D ε ε' h) ((l1Dist ε ε' : ℤ) - 1)
  hypercube_eq : ∀ ε ε', ε ≤ ε' →
    ∑ δ ∈ (Finset.Icc ε ε').attach,
      (D δ.1 ε' (Finset.mem_Icc.mp δ.2).2).comp (D ε δ.1 (Finset.mem_Icc.mp δ.2).1) = 0

instance {k : Type u} [CommRing k] {n : ℕ} (H : Hypercube k n) (ε : Fin n → Fin 2) (i : ℤ) :
    AddCommGroup (H.C ε i) :=
  H.instAdd ε i

instance {k : Type u} [CommRing k] {n : ℕ} (H : Hypercube k n) (ε : Fin n → Fin 2) (i : ℤ) :
    Module k (H.C ε i) :=
  H.instMod ε i

/-- The vertex chain complex `(C ε, D ε ε)` of a hypercube `H` at `ε ∈ {0, 1}ⁿ`. -/
def Hypercube.vertexComplex {k : Type u} [CommRing k] {n : ℕ}
    (H : Hypercube k n) (ε : Fin n → Fin 2) : ChainComplex k where
  C := H.C ε
  instAdd := H.instAdd ε
  instMod := H.instMod ε
  d := H.D ε ε le_rfl
  d_shifts :=
    Eq.rec
      (motive := fun (m : ℕ) _ => ShiftsDegree (H.D ε ε le_rfl) ((m : ℤ) - 1))
      (H.shifts ε ε le_rfl)
      (Finset.card_eq_zero.mpr
        ((Finset.filter_eq_empty_iff (s := Finset.univ)).mpr fun i _ => lt_irrefl (ε i)))
  d_comp_d :=
    (Finset.sum_eq_single
      (⟨ε, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩ : {δ : Fin n → Fin 2 // δ ∈ Finset.Icc ε ε})
      (fun δ _ hne =>
        absurd (Subtype.ext (le_antisymm (Finset.mem_Icc.mp δ.2).2 (Finset.mem_Icc.mp δ.2).1)) hne)
      (fun h => absurd (Finset.mem_attach _ _) h)).symm.trans (H.hypercube_eq ε ε le_rfl)

/-- The grading parity involution `x ↦ (-1)^{|x|} x` on a `ℤ`-graded `k`-module. -/
def parityOp {k : Type u} [CommRing k] (C : ℤ → Type u)
    [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] : Total C →ₗ[k] Total C :=
  DirectSum.toModule k ℤ (Total C) fun i =>
    (if i % 2 = 0 then (1 : ℤ) else -1) • DirectSum.lof k ℤ C i

/-- Standard cubical sign twist `τ(ε, ε') ∈ {±1}` converting the unsigned hypercube relation
into the signed dg-category / permutohedral relation. -/
def tauSign {n : ℕ} (ε ε' : Fin n → Fin 2) : ℤ :=
  (-1 : ℤ) ^
    ((Finset.univ.filter fun p : Fin n × Fin n =>
        ε p.1 = 1 ∧ ε p.2 = 0 ∧ ε' p.2 = 1 ∧ p.2 < p.1).card +
      l1Dist ε ε' * (l1Dist ε ε' - 1) / 2)

/-- The signed structure map `signedD H ε ε' h` associated to a hypercube `H`. -/
def signedD {k : Type u} [CommRing k] {n : ℕ} (H : Hypercube k n)
    (ε ε' : Fin n → Fin 2) (h : ε ≤ ε') : Total (H.C ε) →ₗ[k] Total (H.C ε') :=
  tauSign ε ε' •
    (H.D ε ε' h).comp (if l1Dist ε ε' % 2 = 1 then parityOp (H.C ε) else LinearMap.id)

/-- A homotopy-commutative square of chain complexes (`n = 2`): four chain complexes, four
degree-`0` chain maps `f1, g1, f2, g2`, and a degree-`1` chain homotopy `H` witnessing
`d_Hom(1, H) = g1 ∘ f1 - g2 ∘ f2` (i.e. `d₁₁ ∘ H + H ∘ d₀₀ = g1 ∘ f1 - g2 ∘ f2`). -/
structure HomotopyCommSquare (k : Type u) [CommRing k] where
  C00 : ChainComplex k
  C10 : ChainComplex k
  C01 : ChainComplex k
  C11 : ChainComplex k
  f1 : Total C00.C →ₗ[k] Total C10.C
  g1 : Total C10.C →ₗ[k] Total C11.C
  f2 : Total C00.C →ₗ[k] Total C01.C
  g2 : Total C01.C →ₗ[k] Total C11.C
  H : Total C00.C →ₗ[k] Total C11.C
  f1_shifts : ShiftsDegree f1 0
  g1_shifts : ShiftsDegree g1 0
  f2_shifts : ShiftsDegree f2 0
  g2_shifts : ShiftsDegree g2 0
  H_shifts : ShiftsDegree H 1
  f1_chain : dHom C00 C10 0 f1 = 0
  g1_chain : dHom C10 C11 0 g1 = 0
  f2_chain : dHom C00 C01 0 f2 = 0
  g2_chain : dHom C01 C11 0 g2 = 0
  homotopy_eq : dHom C00 C11 1 H = g1.comp f1 - g2.comp f2

/-- Vertices of `Δ[1] ⊗ Δ[1]` corresponding to `(0,0), (1,0), (0,1), (1,1)`. -/
def sqV00 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
  (SSet.stdSimplex.objMk₁ 1, SSet.stdSimplex.objMk₁ 1)

def sqV10 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
  (SSet.stdSimplex.objMk₁ 0, SSet.stdSimplex.objMk₁ 1)

def sqV01 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
  (SSet.stdSimplex.objMk₁ 1, SSet.stdSimplex.objMk₁ 0)

def sqV11 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌ :=
  (SSet.stdSimplex.objMk₁ 0, SSet.stdSimplex.objMk₁ 0)

/-- The four boundary `1`-simplices of `Δ[1] ⊗ Δ[1]`:
`(0,0)→(1,0)`, `(1,0)→(1,1)`, `(0,0)→(0,1)`, `(0,1)→(1,1)`. -/
def sqE_f1 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  (SSet.stdSimplex.objMk₁ 1, SSet.stdSimplex.objMk₁ 2)

def sqE_g1 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  (SSet.stdSimplex.objMk₁ 0, SSet.stdSimplex.objMk₁ 1)

def sqE_f2 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  (SSet.stdSimplex.objMk₁ 2, SSet.stdSimplex.objMk₁ 1)

def sqE_g2 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  (SSet.stdSimplex.objMk₁ 1, SSet.stdSimplex.objMk₁ 0)

/-- The two nondegenerate `2`-simplices of `Δ[1] ⊗ Δ[1]`:
`sqT1 : (0,0) < (1,0) < (1,1)` and `sqT2 : (0,0) < (0,1) < (1,1)`. -/
def sqT1 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
  (SSet.stdSimplex.objMk₁ 1, SSet.stdSimplex.objMk₁ 2)

def sqT2 : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
  (SSet.stdSimplex.objMk₁ 2, SSet.stdSimplex.objMk₁ 1)

/-- Affirmative resolution of MO 464259 for every dimension `n` and explicitly for `n = 2`. -/
theorem main :
    ∀ (k : Type u) [CommRing k],
      (∃ N : SSet.{u + 1}, IsDgNerve k N) ∧
      (∀ (N : SSet.{u + 1}) (e : ∀ r : ℕ, N _⦋r⦌ ≃ DGNerveSimplex k r),
        (∀ {r s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (σ : N _⦋r⦌),
          (e s (N.map α.op σ)).toDGNerveRaw = dgNervePullbackRaw α (e r σ).toDGNerveRaw) →
        IsQuasicategory N ∧
        (∀ n : ℕ,
          ∃ (toFunctor : Hypercube k n → (cubeSSet.{u + 1} n ⟶ N))
            (ofFunctor : (cubeSSet.{u + 1} n ⟶ N) → Hypercube k n),
            (∀ H : Hypercube k n, ofFunctor (toFunctor H) = H) ∧
            (∀ (H : Hypercube k n) (ε : Fin n → Fin 2),
              (e 0 ((toFunctor H).app (op ⦋0⦌) (cubeVertex n ε))).X 0 =
                H.vertexComplex ε) ∧
            (∀ (H : Hypercube k n) (ε ε' : Fin n → Fin 2) (h : ε ≤ ε'),
              l1Dist ε ε' = 1 →
              ∃ (h0 : (e 1 ((toFunctor H).app (op ⦋1⦌) (cubeEdge n ε ε'))).X 0 =
                  H.vertexComplex ε)
                (h1 : (e 1 ((toFunctor H).app (op ⦋1⦌) (cubeEdge n ε ε'))).X 1 =
                  H.vertexComplex ε'),
                (e 1 ((toFunctor H).app (op ⦋1⦌) (cubeEdge n ε ε'))).f 0 1 [] =
                  castHom h0.symm h1.symm (signedD H ε ε' h))) ∧
        (∃ (sqToHc : HomotopyCommSquare k → Hypercube k 2)
           (hcToSq : Hypercube k 2 → HomotopyCommSquare k),
           (∀ S, hcToSq (sqToHc S) = S) ∧ (∀ H, sqToHc (hcToSq H) = H)) ∧
        (∃ (sqToFun : HomotopyCommSquare k → ((Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ N))
           (funToSq : ((Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶ N) → HomotopyCommSquare k),
           (∀ S : HomotopyCommSquare k, funToSq (sqToFun S) = S) ∧
           (∀ (S : HomotopyCommSquare k),
             let F := sqToFun S
             (e 0 (F.app (op ⦋0⦌) sqV00)).X 0 = S.C00 ∧
             (e 0 (F.app (op ⦋0⦌) sqV10)).X 0 = S.C10 ∧
             (e 0 (F.app (op ⦋0⦌) sqV01)).X 0 = S.C01 ∧
             (e 0 (F.app (op ⦋0⦌) sqV11)).X 0 = S.C11 ∧
             (∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE_f1)).f 0 1 [] = castHom h0 h1 S.f1) ∧
             (∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE_g1)).f 0 1 [] = castHom h0 h1 S.g1) ∧
             (∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE_f2)).f 0 1 [] = castHom h0 h1 S.f2) ∧
             (∃ h0 h1, (e 1 (F.app (op ⦋1⦌) sqE_g2)).f 0 1 [] = castHom h0 h1 S.g2) ∧
             (∃ (h10 : S.C00 = (e 2 (F.app (op ⦋2⦌) sqT1)).X 0)
                (h12 : S.C11 = (e 2 (F.app (op ⦋2⦌) sqT1)).X 2)
                (h20 : S.C00 = (e 2 (F.app (op ⦋2⦌) sqT2)).X 0)
                (h22 : S.C11 = (e 2 (F.app (op ⦋2⦌) sqT2)).X 2),
                castHom h10.symm h12.symm ((e 2 (F.app (op ⦋2⦌) sqT1)).f 0 2 [1]) -
                castHom h20.symm h22.symm ((e 2 (F.app (op ⦋2⦌) sqT2)).f 0 2 [1]) = S.H)))) := by
  sorry

end OMA.S_mo_464259
