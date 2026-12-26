import Mathlib

/-!
# Strict `n`-types do not embed fully faithfully into weak `n`-types for `n ≥ 4`

Source: https://mathoverflow.net/questions/485246

The post asks how far the functor from strict to weak `n`-categories is from being fully faithful
after inverting equivalences, in particular in the groupoidal case of strict and weak `n`-types, and
how unique a strict model of a weak `n`-category is.

Simply connected strict `∞`-groupoids are the same as chain complexes of abelian groups concentrated
in degrees at least two, hence, by the Dold-Kan correspondence, as simplicial abelian groups with
trivial homotopy groups in degrees zero and one. Strict functors are the homomorphisms; weak functors
are the maps of underlying simplicial sets up to homotopy.

The theorem treats one strict model `X` of the space `K(ℤ, 2) × K(ℤ, 2) × K(ℤ, 4)`, a simply connected
`4`-type. The map `twist : (p, q, r) ↦ (p, q, r + p ∪ q)`, with `∪` the cup product of cocycles, is an
automorphism of the underlying simplicial set, so it is a self-equivalence of the weak `4`-type which
is even strictly invertible. It is not the image of any morphism of the category of strict models
with equivalences inverted: such a morphism is a fraction `X ← A → X` of homomorphisms `w` and `φ`,
where `w` is an equivalence and therefore has a homotopy section `s` on underlying simplicial sets,
and there are no such data with `twist ∘ w` homotopic to `φ`.

So the functor is not full on equivalences for `n ≥ 4`, and strict models of a weak `n`-type are not
unique up to a coherent choice: `X` has a weak self-equivalence which no strict one realises.
-/

namespace OMA.S_mo_485246

open CategoryTheory Opposite

/-- The group of `m`-cocycles with integral coefficients on the simplex with vertices `0, …, n`: the
functions on all `(m+1)`-tuples of vertices whose alternating sum over the faces of every
`(m+2)`-tuple vanishes. As `n` varies this is a simplicial abelian group model of the
Eilenberg-MacLane space `K(ℤ, m)`. -/
def cocycles (m n : ℕ) : AddSubgroup ((Fin (m + 1) → Fin (n + 1)) → ℤ) where
  carrier := {c | ∀ t : Fin (m + 2) → Fin (n + 1),
    ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) * c (t ∘ i.succAbove) = 0}
  add_mem' {a b} ha hb t := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [ha t, hb t, add_zero]
  zero_mem' t := by simp
  neg_mem' {a} ha t := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    rw [ha t, neg_zero]

/-- Restriction of cocycles along a map of vertices. -/
def pull (m : ℕ) {n k : ℕ} (f : Fin (k + 1) → Fin (n + 1)) : cocycles m n →+ cocycles m k where
  toFun c := ⟨fun t => c.1 (f ∘ t), fun t => c.2 (f ∘ t)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The simplicial abelian group `K(ℤ, 2) × K(ℤ, 2) × K(ℤ, 4)`. -/
def X : SimplicialObject AddCommGrpCat.{0} where
  obj n := AddCommGrpCat.of
    (cocycles 2 n.unop.len × cocycles 2 n.unop.len × cocycles 4 n.unop.len)
  map f := AddCommGrpCat.ofHom
    ((pull 2 f.unop.toOrderHom).prodMap
      ((pull 2 f.unop.toOrderHom).prodMap (pull 4 f.unop.toOrderHom)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The underlying simplicial set of a simplicial abelian group, that is the weak type presented by a
strict one. -/
abbrev U : SimplicialObject AddCommGrpCat.{0} ⥤ SSet.{0} :=
  (SimplicialObject.whiskering _ _).obj (forget AddCommGrpCat.{0})

/-- The cup product of two `2`-cocycles. -/
def cup {n : ℕ} (p q : cocycles 2 n) : cocycles 4 n :=
  ⟨fun t => p.1 ![t 0, t 1, t 2] * q.1 ![t 2, t 3, t 4], fun t => by
    have key : ∀ (c : cocycles 2 n) (v₀ v₁ v₂ v₃ : Fin (n + 1)),
        c.1 ![v₁, v₂, v₃] - c.1 ![v₀, v₂, v₃] + c.1 ![v₀, v₁, v₃] - c.1 ![v₀, v₁, v₂] = 0 := by
      intro c v₀ v₁ v₂ v₃
      have h := c.2 ![v₀, v₁, v₂, v₃]
      have e0 : ![v₀, v₁, v₂, v₃] ∘ Fin.succAbove 0 = ![v₁, v₂, v₃] := by
        funext i; fin_cases i <;> rfl
      have e1 : ![v₀, v₁, v₂, v₃] ∘ Fin.succAbove 1 = ![v₀, v₂, v₃] := by
        funext i; fin_cases i <;> rfl
      have e2 : ![v₀, v₁, v₂, v₃] ∘ Fin.succAbove 2 = ![v₀, v₁, v₃] := by
        funext i; fin_cases i <;> rfl
      have e3 : ![v₀, v₁, v₂, v₃] ∘ Fin.succAbove 3 = ![v₀, v₁, v₂] := by
        funext i; fin_cases i <;> rfl
      rw [Fin.sum_univ_four, e0, e1, e2, e3] at h
      norm_num at h
      linarith
    have hp := key p (t 0) (t 1) (t 2) (t 3)
    have hq := key q (t 2) (t 3) (t 4) (t 5)
    rw [Fin.sum_univ_six]
    change (-1 : ℤ) ^ 0 * (p.1 ![t 1, t 2, t 3] * q.1 ![t 3, t 4, t 5]) +
      (-1) ^ 1 * (p.1 ![t 0, t 2, t 3] * q.1 ![t 3, t 4, t 5]) +
      (-1) ^ 2 * (p.1 ![t 0, t 1, t 3] * q.1 ![t 3, t 4, t 5]) +
      (-1) ^ 3 * (p.1 ![t 0, t 1, t 2] * q.1 ![t 2, t 4, t 5]) +
      (-1) ^ 4 * (p.1 ![t 0, t 1, t 2] * q.1 ![t 2, t 3, t 5]) +
      (-1) ^ 5 * (p.1 ![t 0, t 1, t 2] * q.1 ![t 2, t 3, t 4]) = 0
    linear_combination q.1 ![t 3, t 4, t 5] * hp + p.1 ![t 0, t 1, t 2] * hq⟩

/-- The self-map `(p, q, r) ↦ (p, q, r + p ∪ q)` of the underlying simplicial set of `X`. -/
def twist : U.obj X ⟶ U.obj X where
  app n := ↾fun x : cocycles 2 n.unop.len × cocycles 2 n.unop.len × cocycles 4 n.unop.len =>
    (x.1, x.2.1, x.2.2 + cup x.1 x.2.1)
  naturality n k f := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext (funext fun t => ?_)))
    have e : ∀ a b c : Fin 5, f.unop.toOrderHom ∘ ![t a, t b, t c] =
        ![(f.unop.toOrderHom ∘ t) a, (f.unop.toOrderHom ∘ t) b, (f.unop.toOrderHom ∘ t) c] := by
      intro a b c
      funext i
      fin_cases i <;> rfl
    change x.2.2.1 _ + x.1.1 (f.unop.toOrderHom ∘ ![t 0, t 1, t 2]) *
      x.2.1.1 (f.unop.toOrderHom ∘ ![t 2, t 3, t 4]) = _
    rw [e, e]
    rfl

/-- The map `twist` is an automorphism of the simplicial set underlying the strict type `X`, but no
fraction `φ ∘ w⁻¹` of homomorphisms of simplicial abelian groups, with `w` an equivalence, induces the
same map up to homotopy. -/
theorem main :
    IsIso twist ∧
    ∀ (A : SimplicialObject AddCommGrpCat.{0}) (w φ : A ⟶ X) (s : U.obj X ⟶ U.obj A),
      Nonempty (SSet.Homotopy (s ≫ U.map w) (𝟙 (U.obj X))) →
      ¬ Nonempty (SSet.Homotopy (U.map w ≫ twist) (U.map φ)) := by
  sorry

end OMA.S_mo_485246
