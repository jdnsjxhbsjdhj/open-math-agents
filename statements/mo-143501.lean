/-
Jordan-Hölder S-equivalence of semistable sheaves and line-bundle twist invariance

Source: https://mathoverflow.net/questions/143501
The question recalls that closed points of the moduli space M_X of semistable
vector bundles on a smooth projective curve correspond to S-equivalence classes
(isomorphism classes of Jordan-Hölder associated graded objects), and asks
about Maruyama's relative S-equivalence relation for families of semistable
sheaves over a base S, combining (1) twisting by a pullback line bundle f^* L
and (2) Jordan-Hölder filtrations with stable graded quotients.

We formalize the exact categorical and algebraic theorem underlying S-equivalence
(Jordan-Hölder uniqueness in any abelian category of finite length, specialized
via finite-length submodules / composition series of a module M over a ring R,
plus line-bundle twist invariance in the Pic(S)-action setting):
1. Jordan-Hölder uniqueness for composition series:
   For any ring R and R-module M, if two finite filtrations
   0 = F_0 < F_1 < ... < F_m = M and 0 = G_0 < G_1 < ... < G_n = M
   have simple (irreducible / stable) quotients F_{i+1}/F_i and G_{j+1}/G_j,
   then m = n and there exists a bijection sigma : Fin m ≃ Fin n such that
   F_{i+1}/F_i ≃ₗ[R] G_{sigma(i)+1}/G_{sigma(i)} for every i : Fin m.
   In particular, defining S-equivalence on finite-length modules (modeling
   semistable sheaves of fixed slope) by the existence of composition series
   with pairwise isomorphic simple quotients (up to permutation), S-equivalence
   is a genuine equivalence relation (reflexive, symmetric, transitive), and
   any two composition series of the same module yield S-equivalent associated
   graded objects ⨁_i (F_{i+1}/F_i).
2. Twist-and-Jordan-Hölder invariance (Maruyama's relation (1)+(2)):
   For any abelian group P (modeling Pic(S)) acting on a set X of isomorphism
   classes of semistable families via a group action •, and any equivalence
   relation ~_JH (fiberwise S-equivalence) preserved by the P-action
   (a ~_JH b -> L • a ~_JH L • b), the combined relation
   a ~_M b := ∃ L : P, a ~_JH (L • b)
   is an equivalence relation that is strictly coarser than both ~_JH and the
   P-orbit relation, and satisfies (L₁ • a) ~_M (L₂ • b) <-> a ~_M b.

Not formalized: constructing Maruyama's coarse moduli scheme M_{X/S} over a
universally Japanese ring or proving flatness of relative Harder-Narasimhan /
Jordan-Hölder filtrations.

Conventions: Explicit universes u, v; composition series via CompositionSeries
(Submodule R M) and LinearEquiv.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_143501

universe u v

/-- Two modules M and N over R are Jordan-Hölder S-equivalent if they admit
composition series with pairwise R-linearly isomorphic successive quotients
up to a permutation. -/
def JHSeqEquiv (R : Type u) [Ring R] (M N : Type v)
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (s : CompositionSeries (Submodule R M)) (t : CompositionSeries (Submodule R N)) : Prop :=
  ∃ e : Fin s.length ≃ Fin t.length,
    ∀ i : Fin s.length,
      Nonempty ((s i.succ ⧸ Submodule.comap (s i.succ).subtype (s i.castSucc)) ≃ₗ[R]
        (t (e i).succ ⧸ Submodule.comap (t (e i).succ).subtype (t (e i).castSucc)))

/-- Maruyama's combined relation: a ~_M b iff ∃ L ∈ P, a ~_JH (L • b). -/
def MaruyamaEquiv {P : Type u} {X : Type v} [Group P] [MulAction P X]
    (jh : X → X → Prop) (a b : X) : Prop :=
  ∃ L : P, jh a (L • b)

theorem main : (∀ (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M] (s t : CompositionSeries (Submodule R M)), s.head = ⊥ → s.last = ⊤ → t.head = ⊥ → t.last = ⊤ → s.length = t.length ∧ JHSeqEquiv R M M s t) ∧ (∀ (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module R M], (∀ s : CompositionSeries (Submodule R M), JHSeqEquiv R M M s s) ∧ (∀ (N : Type v) [AddCommGroup N] [Module R N] (s : CompositionSeries (Submodule R M)) (t : CompositionSeries (Submodule R N)), JHSeqEquiv R M N s t → JHSeqEquiv R N M t s) ∧ (∀ (N K : Type v) [AddCommGroup N] [Module R N] [AddCommGroup K] [Module R K] (s : CompositionSeries (Submodule R M)) (t : CompositionSeries (Submodule R N)) (u : CompositionSeries (Submodule R K)), JHSeqEquiv R M N s t → JHSeqEquiv R N K t u → JHSeqEquiv R M K s u)) ∧ (∀ (P : Type u) (X : Type v) [Group P] [MulAction P X] (jh : X → X → Prop), Equivalence jh → (∀ (L : P) (a b : X), jh a b → jh (L • a) (L • b)) → Equivalence (MaruyamaEquiv (P := P) jh) ∧ (∀ a b : X, jh a b → MaruyamaEquiv (P := P) jh a b) ∧ (∀ (L : P) (a : X), MaruyamaEquiv (P := P) jh (L • a) a) ∧ (∀ (L₁ L₂ : P) (a b : X), MaruyamaEquiv (P := P) jh (L₁ • a) (L₂ • b) ↔ MaruyamaEquiv (P := P) jh a b)) := by sorry

end OMA.S_mo_143501
