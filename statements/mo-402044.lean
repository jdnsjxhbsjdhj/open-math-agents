import Mathlib

/-!
# Special and Very Special Γ-Sets: Segal's Commutative Monoid and Group Equivalence

Source: https://mathoverflow.net/questions/402044

In MathOverflow question 402044, the author recalls Segal's `Γ`-spaces (pointed
functors `X : (Γ^op, ⟨0⟩) → (Set_*, *)`, where `Γ^op = Fin_*` is the category
of finite pointed sets `⟨n⟩ = Option (Fin n)` with basepoint `none`), defining:
- *special*: for all `n, m`, the map `X ⟨n + m⟩ → X ⟨n⟩ × X ⟨m⟩` induced by the
  two inert projections `⟨n⟩ ∨ ⟨m⟩ → ⟨n⟩` and `⟨n⟩ ∨ ⟨m⟩ → ⟨m⟩` is an equivalence;
- *very special*: `X` is special and, equivalently, either (a) `π_0(X ⟨1⟩)` is a
  group, or (b) the shear map `X ⟨2⟩ → X ⟨1⟩ × X ⟨1⟩` induced by the fold (total)
  map `⟨2⟩ → ⟨1⟩` and one inert projection `⟨2⟩ → ⟨1⟩` is an equivalence.

This statement formalizes the discrete (`Set_*`-valued, i.e., `π_0`-level) Segal
theorem in full generality:
1. A pointed functor `X : Fin_* → Set_*` is special iff `X ⟨0⟩` is a singleton
   and the Segal map `segal_n : X ⟨n⟩ → (Fin n → X ⟨1⟩)` is bijective for all `n`.
2. For any special `Γ`-set `X`, the fold map `μ : ⟨2⟩ → ⟨1⟩` and the inverse of
   `segal_2` endow `X ⟨1⟩` with a commutative monoid structure with unit `pt 1`
   (explicitly: associativity, commutativity, and left/right identity).
3. For any special `Γ`-set `X`, the shear map `z ↦ (X.map μ z, X.map ρ_{2,0} z)`
   from `X ⟨2⟩` to `X ⟨1⟩ × X ⟨1⟩` is bijective iff every element of `X ⟨1⟩` has
   an inverse under this commutative monoid operation (equivalently, `X ⟨1⟩`
   admits a `CommGroup` structure extending it).

What is not stated: the homotopical (`∞`-categorical / space-valued) version
for general `Γ`-spaces and reduced excisive functors `S^fin_* → S`, and the
question's open-ended question about weakening excision.

Credit: @yhay81
-/

namespace OMA.S_mo_402044

universe u

/-- Pointed morphisms `⟨n⟩ → ⟨m⟩` in Segal's category `Γ^op = Fin_*`. -/
structure FinPtHom (n m : ℕ) where
  toFun : Option (Fin n) → Option (Fin m)
  map_none : toFun none = none

/-- Identity morphism in `Fin_*`. -/
def FinPtHom.id (n : ℕ) : FinPtHom n n := ⟨fun x => x, rfl⟩

/-- Composition in `Fin_*`. -/
def FinPtHom.comp {n m k : ℕ} (g : FinPtHom m k) (f : FinPtHom n m) : FinPtHom n k :=
  ⟨fun x => g.toFun (f.toFun x), by rw [f.map_none, g.map_none]⟩

/-- Inert projection `ρ_{n, i} : ⟨n⟩ → ⟨1⟩` keeping only `some i`. -/
def inertProj (n : ℕ) (i : Fin n) : FinPtHom n 1 where
  toFun
    | none => none
    | some j => if j = i then some 0 else none
  map_none := rfl

/-- Left wedge projection `⟨n + m⟩ → ⟨n⟩`. -/
def wedgeLeft (n m : ℕ) : FinPtHom (n + m) n where
  toFun
    | none => none
    | some k => if h : k.1 < n then some ⟨k.1, h⟩ else none
  map_none := rfl

/-- Right wedge projection `⟨n + m⟩ → ⟨m⟩`. -/
def wedgeRight (n m : ℕ) : FinPtHom (n + m) m where
  toFun
    | none => none
    | some k => if h : n ≤ k.1 then some ⟨k.1 - n, by omega⟩ else none
  map_none := rfl

/-- Total/fold map `μ : ⟨2⟩ → ⟨1⟩` sending both `some 0` and `some 1` to `some 0`. -/
def foldMap : FinPtHom 2 1 where
  toFun
    | none => none
    | some _ => some 0
  map_none := rfl

/-- A pointed functor `X : Fin_* → Set_*` (a discrete `Γ`-space / `Γ`-set). -/
structure GammaSet where
  obj : ℕ → Type u
  pt : ∀ n, obj n
  map : ∀ {n m : ℕ}, FinPtHom n m → obj n → obj m
  map_pt : ∀ {n m : ℕ} (f : FinPtHom n m), map f (pt n) = pt m
  map_id : ∀ (n : ℕ) (x : obj n), map (FinPtHom.id n) x = x
  map_comp : ∀ {n m k : ℕ} (g : FinPtHom m k) (f : FinPtHom n m) (x : obj n),
    map (g.comp f) x = map g (map f x)

/-- Wedge projection map `X ⟨n + m⟩ → X ⟨n⟩ × X ⟨m⟩`. -/
def wedgeMap (X : GammaSet.{u}) (n m : ℕ) (x : X.obj (n + m)) : X.obj n × X.obj m :=
  (X.map (wedgeLeft n m) x, X.map (wedgeRight n m) x)

/-- Segal map `X ⟨n⟩ → (Fin n → X ⟨1⟩)`. -/
def segalMap (X : GammaSet.{u}) (n : ℕ) (x : X.obj n) : Fin n → X.obj 1 :=
  fun i => X.map (inertProj n i) x

/-- A `Γ`-set is special if every wedge projection map is bijective. -/
def IsSpecial (X : GammaSet.{u}) : Prop :=
  ∀ n m : ℕ, Function.Bijective (wedgeMap X n m)

/-- The shear map `X ⟨2⟩ → X ⟨1⟩ × X ⟨1⟩` induced by `μ` and `ρ_{2, 0}`. -/
def shearMap (X : GammaSet.{u}) (z : X.obj 2) : X.obj 1 × X.obj 1 :=
  (X.map foldMap z, X.map (inertProj 2 0) z)

/-- The binary operation on `X ⟨1⟩` induced by `μ` and a special `Γ`-set structure. -/
noncomputable def gammaMul (X : GammaSet.{u}) (hX : ∀ n, Function.Bijective (segalMap X n))
    (x y : X.obj 1) : X.obj 1 :=
  X.map foldMap (Function.surjInv (hX 2).2 ![x, y])

/-- Canonical `Γ`-set associated to an additive commutative monoid `M`. -/
def monoidGammaSet (M : Type u) [AddCommMonoid M] : GammaSet.{u} where
  obj n := Fin n → M
  pt _ := 0
  map f v j := ∑ i ∈ Finset.univ.filter (fun i => f.toFun (some i) = some j), v i
  map_pt _ := by funext _; simp
  map_id n v := by
    funext j
    change ∑ i ∈ Finset.univ.filter (fun i : Fin n => (some i : Option (Fin n)) = some j), v i = v j
    refine Finset.sum_eq_single j (fun i hi hne => ?_) (fun hnot => ?_)
    · exact (hne (Option.some.inj (Finset.mem_filter.mp hi).2)).elim
    · exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)).elim
  map_comp {n m k} g f v := by
    funext j
    have hdisj : Set.PairwiseDisjoint
        ((Finset.univ.filter (fun b : Fin m => g.toFun (some b) = some j)) : Set (Fin m))
        (fun b => Finset.univ.filter (fun a : Fin n => f.toFun (some a) = some b)) := by
      intro b₁ _ b₂ _ hb
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
      exact hb (Option.some.inj (ha₁.symm.trans ha₂))
    have hset : Finset.univ.filter (fun a : Fin n => (g.comp f).toFun (some a) = some j) =
        (Finset.univ.filter (fun b : Fin m => g.toFun (some b) = some j)).biUnion
          (fun b => Finset.univ.filter (fun a : Fin n => f.toFun (some a) = some b)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro h
        change g.toFun (f.toFun (some a)) = some j at h
        cases hfa : f.toFun (some a) with
        | none => rw [hfa, g.map_none] at h; cases h
        | some b => exact ⟨b, by rwa [hfa] at h, rfl⟩
      · rintro ⟨b, hb, hab⟩
        change g.toFun (f.toFun (some a)) = some j
        rw [hab, hb]
    rw [hset, Finset.sum_biUnion hdisj]

theorem main : (∀ (X : GammaSet.{u}), (IsSpecial X ↔ (∀ x y : X.obj 0, x = y) ∧ ∀ n : ℕ, Function.Bijective (segalMap X n)) ∧ ∀ (hseg : ∀ n : ℕ, Function.Bijective (segalMap X n)), (∀ x, gammaMul X hseg (X.pt 1) x = x) ∧ (∀ x, gammaMul X hseg x (X.pt 1) = x) ∧ (∀ x y, gammaMul X hseg x y = gammaMul X hseg y x) ∧ (∀ x y z, gammaMul X hseg (gammaMul X hseg x y) z = gammaMul X hseg x (gammaMul X hseg y z)) ∧ (Function.Bijective (shearMap X) ↔ ∀ x : X.obj 1, ∃ y : X.obj 1, gammaMul X hseg x y = X.pt 1)) ∧ (IsSpecial (monoidGammaSet (ULift.{u} ℕ)) ∧ ¬ Function.Bijective (shearMap (monoidGammaSet (ULift.{u} ℕ)))) ∧ (IsSpecial (monoidGammaSet (ULift.{u} ℤ)) ∧ Function.Bijective (shearMap (monoidGammaSet (ULift.{u} ℤ)))) := by sorry

end OMA.S_mo_402044
