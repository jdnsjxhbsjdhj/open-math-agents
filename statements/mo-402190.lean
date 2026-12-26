import Mathlib

/-!
# Reduced excisive functors on finite `n`-truncated pointed spaces are not `(-n-1)`-connected spectra

Source: https://mathoverflow.net/questions/402190

The post asks whether reduced excisive functors from finite `n`-truncated pointed spaces to spaces
are the same as `(-n-1)`-connected spectra, that is spectra `E` with `π_i E = 0` for `i < -n`. The
functor attached to a spectrum `E` is `X ↦ Ω^∞ (E ∧ X)`.

The answer is negative for every `n ≥ 1`. The tori `T^n` and `T^{n+1}` are finite `1`-truncated
spaces, hence objects of the source category. If `E` is `(-n-1)`-connected and `Ω^∞ (E ∧ T^n)` is
contractible, then `Ω^∞ (E ∧ S^n)` is contractible, because `S^n` is a stable summand of `T^n`; so
`E = 0` and the functor of `E` vanishes on all spaces. The theorem exhibits a reduced excisive
functor `F` with `F (T^n)` contractible and `F (T^{n+1})` not contractible. So `F` does not come from
a `(-n-1)`-connected spectrum, although it is the functor of the spectrum `Σ^{-n-1} Hℤ`.

Conventions. Spaces in the source are modelled by simplicial sets. Values of `F` are connective chain
complexes of abelian groups, which model spaces through the Dold-Kan correspondence: homotopy groups
are homology groups. `F X` is the connective cover of the normalized chain complex of `X` shifted down
by `n + 1`, so that `π_k (F X) = H_{k+n+1} (X)`; since only positive degrees matter, reduced and
unreduced homology agree and base points play no role. Every homotopy pushout square is equivalent to
a pushout square of simplicial sets along a monomorphism, and for such squares `IsHomotopyPullback`
says that the comparison map to the homotopy fibre product is an isomorphism on homotopy groups.
-/

namespace OMA.S_mo_402190

open CategoryTheory Limits Simplicial MonoidalCategory

/-- Connective chain complexes of abelian groups, a model for (products of Eilenberg-MacLane)
spaces. -/
abbrev Conn := ChainComplex AddCommGrpCat.{0} ℕ

/-- Degree `k` of the connective cover of the complex `N` shifted down by `c`: all elements of
degree `k + c` if `k > 0`, the cycles of degree `c` if `k = 0`. -/
def part (N : Conn) (c k : ℕ) : AddSubgroup (N.X (k + c)) where
  carrier := {z | k = 0 → N.d (k + c) (k + c - 1) z = 0}
  add_mem' ha hb h := by rw [map_add, ha h, hb h, add_zero]
  zero_mem' _ := map_zero _
  neg_mem' hz h := by rw [map_neg, hz h, neg_zero]

/-- The differential of the shifted complex. -/
def partD (N : Conn) (c k : ℕ) : part N c (k + 1) →+ part N c k where
  toFun z := ⟨N.d (k + 1 + c) (k + c) z.1, fun _ =>
    ConcreteCategory.congr_hom (N.d_comp_d (k + 1 + c) (k + c) (k + c - 1)) z.1⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The connective cover of the complex `N` shifted down by `c`; its homology in degree `k` is the
homology of `N` in degree `k + c`. -/
def shiftObj (c : ℕ) (N : Conn) : Conn :=
  ChainComplex.of (fun k => AddCommGrpCat.of (part N c k))
    (fun k => AddCommGrpCat.ofHom (partD N c k))
    (fun k => by
      ext z
      exact ConcreteCategory.congr_hom (N.d_comp_d (k + 1 + 1 + c) (k + 1 + c) (k + c)) z.1)

/-- The map in degree `k` of the shifted complexes. -/
def partMap (c : ℕ) {N N' : Conn} (f : N ⟶ N') (k : ℕ) : part N c k →+ part N' c k where
  toFun z := ⟨f.f (k + c) z.1, fun h =>
    (ConcreteCategory.congr_hom (f.comm (k + c) (k + c - 1)) z.1).trans
      ((congrArg (f.f (k + c - 1)) (z.2 h)).trans (map_zero _))⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

/-- The connective cover of the shift by `c`, as a functor. -/
def shift (c : ℕ) : Conn ⥤ Conn where
  obj N := shiftObj c N
  map {N N'} f :=
    ChainComplex.ofHom (X := shiftObj c N) (Y := shiftObj c N')
      (fun k => AddCommGrpCat.ofHom (partMap c f k)) (fun k => by
        simp only [shiftObj, ChainComplex.of_d]
        ext z
        exact ConcreteCategory.congr_hom (f.comm (k + 1 + c) (k + c)) z.1)
  map_id N := by
    ext k z
    rfl
  map_comp f g := by
    ext k z
    rfl

/-- The functor `X ↦ Ω^∞ (Σ^{-c} Hℤ ∧ X)` for `c ≥ 1`: the normalized chain complex of `X`, shifted
down by `c` and truncated to a connective complex. -/
noncomputable def F (c : ℕ) : SSet.{0} ⥤ Conn :=
  SSet.normalizedChainComplexFunctorObj (AddCommGrpCat.of ℤ) ⋙ shift c

/-- A connective chain complex is contractible if every cycle is a boundary. -/
def Contractible (K : Conn) : Prop :=
  ∀ (k : ℕ) (z : K.X k), K.d k (k - 1) z = 0 → ∃ w : K.X (k + 1), K.d (k + 1) k w = z

/-- Two maps of connective chain complexes agree on homotopy groups if they send every cycle to
homologous cycles. -/
def SameOnHomotopy {K L : Conn} (f g : K ⟶ L) : Prop :=
  ∀ (k : ℕ) (z : K.X k), K.d k (k - 1) z = 0 →
    ∃ w : L.X (k + 1), L.d (k + 1) k w = f.f k z - g.f k z

/-- A commutative square of connective chain complexes

```
K --p--> L
|q       |f
v        v
M --g--> N
```

is a homotopy pullback. The homotopy fibre product has `k`-cycles the triples `(l, m, n)` of cycles
`l` of `L`, `m` of `M` and an element `n` of degree `k + 1` of `N` with `d n = f l - g m`; the
boundary of `(l', m', n')` is `(d l', d m', f l' - g m' - d n')`. The two conditions say that the map
`z ↦ (p z, q z, 0)` from `K` is injective and surjective on homology in every degree. -/
structure IsHomotopyPullback {K L M N : Conn} (p : K ⟶ L) (q : K ⟶ M) (f : L ⟶ N) (g : M ⟶ N) :
    Prop where
  comm : p ≫ f = q ≫ g
  injective : ∀ (k : ℕ) (z : K.X k), K.d k (k - 1) z = 0 →
    ∀ (l' : L.X (k + 1)) (m' : M.X (k + 1)) (n' : N.X (k + 2)),
      p.f k z = L.d (k + 1) k l' → q.f k z = M.d (k + 1) k m' →
      f.f (k + 1) l' - g.f (k + 1) m' - N.d (k + 2) (k + 1) n' = 0 →
      ∃ w : K.X (k + 1), K.d (k + 1) k w = z
  surjective : ∀ (k : ℕ) (l : L.X k) (m : M.X k) (n : N.X (k + 1)),
    L.d k (k - 1) l = 0 → M.d k (k - 1) m = 0 → N.d (k + 1) k n = f.f k l - g.f k m →
    ∃ (z : K.X k) (l' : L.X (k + 1)) (m' : M.X (k + 1)) (n' : N.X (k + 2)),
      K.d k (k - 1) z = 0 ∧ l = p.f k z + L.d (k + 1) k l' ∧ m = q.f k z + M.d (k + 1) k m' ∧
      n = f.f (k + 1) l' - g.f (k + 1) m' - N.d (k + 2) (k + 1) n'

/-- The simplicial circle `Δ[1] / ∂Δ[1]`. -/
noncomputable def circle : SSet.{0} :=
  pushout (SSet.boundary 1).ι (SSet.stdSimplex.isTerminalObj₀.from (SSet.boundary 1 : SSet.{0}))

/-- The torus `T^m`, a product of `m` circles. -/
noncomputable def torus (m : ℕ) : SSet.{0} :=
  match m with
  | 0 => Δ[0]
  | k + 1 => torus k ⊗ circle

/-- For every `n ≥ 1` the functor `F (n + 1)` is a reduced excisive functor on simplicial sets which
is invariant under simplicial homotopies and vanishes on the finite `1`-truncated space `T^n`, but
not on the finite `1`-truncated space `T^{n+1}`. No functor `X ↦ Ω^∞ (E ∧ X)` with `E` a
`(-n-1)`-connected spectrum has this property. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∀ (X Y : SSet.{0}) (f g : X ⟶ Y), Nonempty (SSet.Homotopy f g) →
        SameOnHomotopy ((F (n + 1)).map f) ((F (n + 1)).map g)) ∧
      Contractible ((F (n + 1)).obj Δ[0]) ∧
      (∀ (A B C D : SSet.{0}) (i : A ⟶ B) (j : A ⟶ C) (u : B ⟶ D) (v : C ⟶ D), Mono i →
        IsPushout i j u v →
        IsHomotopyPullback ((F (n + 1)).map i) ((F (n + 1)).map j) ((F (n + 1)).map u)
          ((F (n + 1)).map v)) ∧
      ((torus n).Finite ∧ Contractible ((F (n + 1)).obj (torus n))) ∧
      ((torus (n + 1)).Finite ∧ ¬ Contractible ((F (n + 1)).obj (torus (n + 1)))) := by
  sorry

end OMA.S_mo_402190
