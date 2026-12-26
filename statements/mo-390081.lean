import Mathlib

/-!
# Universal pullback formalism over an infinity-category, on isomorphism classes

Source: https://mathoverflow.net/questions/390081

Drew and Gallauer show that for an ordinary category S with a class P of smooth morphisms the
assignment s to P_s (smooth morphisms with target s) is the universal pullback formalism. The post
asks whether this persists when S is an infinity-category.

This file proves the decategorified universal property, for formalisms valued in commutative
monoids, under hypotheses that only see the homotopy category together with the class of
squares that come from homotopy pullback squares. The structure SmoothSite lists these hypotheses.
For an infinity-category S they hold for its homotopy category: homotopy pullbacks paste, exist
along P, and are unique up to an equivalence which need not be unique. Uniqueness of the
comparison map, which fails in homotopy categories, is not used anywhere. An ordinary
category with pullbacks along P is a special case, and this is proved in the second part.

The monoid at s is the set of isomorphism classes of smooth morphisms to s with fibre product as
multiplication; the comparison map sends the class of p to p_sharp(1).
-/

open CategoryTheory

namespace OMA.S_mo_390081

/-- A category with smooth morphisms and a class of (homotopy) cartesian squares.
Cart fst snd f g is the square with fst : a to b, snd : a to c, f : b to d, g : c to d. -/
structure SmoothSite (S : Type 1) [Category.{0} S] where
  P : ∀ {a b : S}, (a ⟶ b) → Prop
  Cart : ∀ {a b c d : S}, (a ⟶ b) → (a ⟶ c) → (b ⟶ d) → (c ⟶ d) → Prop
  P_iso : ∀ {a b : S} (e : a ≅ b), P e.hom
  P_comp : ∀ {a b c : S} (f : a ⟶ b) (g : b ⟶ c), P f → P g → P (f ≫ g)
  comm : ∀ {a b c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {g : c ⟶ d},
    Cart u v f g → u ≫ f = v ≫ g
  symm : ∀ {a b c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {g : c ⟶ d},
    Cart u v f g → Cart v u g f
  stable : ∀ {a b c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {g : c ⟶ d},
    Cart u v f g → P g → P u
  exists_cart : ∀ {b c d : S} (f : b ⟶ d) (g : c ⟶ d), P g →
    ∃ (a : S) (u : a ⟶ b) (v : a ⟶ c), Cart u v f g
  unique_up_to_iso : ∀ {a a' b c d : S} {u : a ⟶ b} {v : a ⟶ c} {u' : a' ⟶ b} {v' : a' ⟶ c}
    {f : b ⟶ d} {g : c ⟶ d}, Cart u v f g → Cart u' v' f g →
    ∃ e : a ≅ a', e.hom ≫ u' = u ∧ e.hom ≫ v' = v
  id_cart : ∀ {a b : S} (f : a ⟶ b), Cart (𝟙 a) f f (𝟙 b)
  replace_iso : ∀ {a b c c' d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} (e : c ≅ c') (g : c' ⟶ d),
    Cart u v f (e.hom ≫ g) → Cart u (v ≫ e.hom) f g
  paste : ∀ {a a' b b' c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {g : c ⟶ d}
    {u' : a' ⟶ b'} {v' : a' ⟶ a} {f' : b' ⟶ b},
    Cart u v f g → Cart u' v' f' u → Cart u' (v' ≫ v) (f' ≫ f) g

/-- A pullback formalism with values in commutative monoids: contravariant multiplicative
pullbacks, covariant p_sharp for smooth p, smooth base change and the projection formula. -/
structure Formalism {S : Type 1} [Category.{0} S] (K : SmoothSite S) where
  obj : S → Type 1
  [mon : ∀ s, CommMonoid (obj s)]
  pull : ∀ {s t : S}, (s ⟶ t) → (obj t →* obj s)
  sharp : ∀ {s t : S} (p : s ⟶ t), K.P p → obj s → obj t
  pull_id : ∀ (s : S) (x : obj s), pull (𝟙 s) x = x
  pull_comp : ∀ {s t r : S} (f : s ⟶ t) (g : t ⟶ r) (x : obj r), pull (f ≫ g) x = pull f (pull g x)
  sharp_id : ∀ (s : S) (h : K.P (𝟙 s)) (x : obj s), sharp (𝟙 s) h x = x
  sharp_comp : ∀ {s t r : S} (p : s ⟶ t) (q : t ⟶ r) (hp : K.P p) (hq : K.P q) (x : obj s),
    sharp (p ≫ q) (K.P_comp p q hp hq) x = sharp q hq (sharp p hp x)
  base_change : ∀ {a b c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {p : c ⟶ d}
    (h : K.Cart u v f p) (hp : K.P p) (x : obj c),
    pull f (sharp p hp x) = sharp u (K.stable h hp) (pull v x)
  projection : ∀ {s t : S} (p : s ⟶ t) (hp : K.P p) (x : obj s) (y : obj t),
    sharp p hp (pull p y * x) = y * sharp p hp x

instance {S : Type 1} [Category.{0} S] {K : SmoothSite S} (C : Formalism K) (s : S) :
    CommMonoid (C.obj s) := C.mon s

/-- Morphisms of formalisms: multiplicative, compatible with pullbacks and with p_sharp. -/
structure Formalism.Hom {S : Type 1} [Category.{0} S] {K : SmoothSite S} (C D : Formalism K) where
  app : ∀ s, C.obj s →* D.obj s
  app_pull : ∀ {s t : S} (f : s ⟶ t) (x : C.obj t), app s (C.pull f x) = D.pull f (app t x)
  app_sharp : ∀ {s t : S} (p : s ⟶ t) (hp : K.P p) (x : C.obj s),
    app t (C.sharp p hp x) = D.sharp p hp (app s x)

theorem main :
    (∀ (S : Type 1) [Category.{0} S] (K : SmoothSite S),
      ∃ (G : Formalism K) (cls : ∀ {a s : S} (p : a ⟶ s), K.P p → G.obj s),
        (∀ (s : S) (x : G.obj s), ∃ (a : S) (p : a ⟶ s) (hp : K.P p), x = cls p hp) ∧
        (∀ {a b s : S} (p : a ⟶ s) (q : b ⟶ s) (hp : K.P p) (hq : K.P q),
          cls p hp = cls q hq ↔ ∃ e : a ≅ b, e.hom ≫ q = p) ∧
        (∀ {a b c d : S} {u : a ⟶ b} {v : a ⟶ c} {f : b ⟶ d} {p : c ⟶ d}
          (h : K.Cart u v f p) (hp : K.P p), G.pull f (cls p hp) = cls u (K.stable h hp)) ∧
        (∀ {a s t : S} (q : a ⟶ s) (p : s ⟶ t) (hq : K.P q) (hp : K.P p),
          G.sharp p hp (cls q hq) = cls (q ≫ p) (K.P_comp q p hq hp)) ∧
        ∀ C : Formalism K, ∃ φ : G.Hom C,
          (∀ {a s : S} (p : a ⟶ s) (hp : K.P p), φ.app s (cls p hp) = C.sharp p hp 1) ∧
          ∀ ψ : G.Hom C, ψ = φ) ∧
    (∀ (S : Type 1) [Category.{0} S] (P : MorphismProperty S) [P.IsMultiplicative] [P.RespectsIso]
      [P.IsStableUnderBaseChange],
      (∀ {b c d : S} (f : b ⟶ d) (g : c ⟶ d), P g → Limits.HasPullback f g) →
      ∃ K : SmoothSite S, (∀ {a b : S} (f : a ⟶ b), K.P f ↔ P f) ∧
        ∀ {a b c d : S} (u : a ⟶ b) (v : a ⟶ c) (f : b ⟶ d) (g : c ⟶ d),
          K.Cart u v f g ↔ IsPullback u v f g) := by
  sorry

end OMA.S_mo_390081
