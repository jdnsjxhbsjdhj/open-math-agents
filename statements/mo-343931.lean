import Mathlib

/-!
# Equivalence of level-K Hecke eigensheaves over cofiltered compact open subgroups

Source: https://mathoverflow.net/questions/343931
Credit: @Kay0k1

In the proposed formulation of ramified geometric Langlands for GL_n over a curve X, one considers
pairs (K, E) where K ranges over a cofiltered system of compact open subgroups of GL_n(A) and E
is a K-Hecke eigensheaf on GL_n(k(X)) \ GL_n(A) / K. Two pairs (K, E) and (K', E') are called
equivalent if there exists a subgroup K'' <= K cap K' such that the pullbacks of E and E' to
level K'' are isomorphic.

We prove for any cofiltered preorder I (modeling compact open subgroups ordered by inclusion),
any contravariant family of sets/types F : I -> Type with functorial pullback maps
pull : (j <= i) -> F i -> F j (satisfying pull_id and pull_comp), and any family of
equivalence relations R i on F i preserved by pullback:
1. The relation rel (i, e) (j, e') := exists k, exists (h1 : k <= i) (h2 : k <= j),
   R k (pull h1 e) (pull h2 e') is a genuine equivalence relation on Sigma i, F i.
2. Universal property of the filtered colimit: any compatible family of maps
   g : forall i, F i -> Y respecting R i and pullback factors uniquely through the quotient
   Quotient (Setoid.mk rel ...).
3. Fixed-level faithfulness: if every pullback map reflects R (i.e. R j (pull h e1) (pull h e2)
   implies R i e1 e2), then two objects at the same level i are equivalent iff R i e1 e2.
4. Application to automorphic character data (K, chi): for any group G, commutative monoid A,
   and cofiltered family of subgroups of G, restricting characters chi : K ->* A to common
   subgroups K'' <= K cap K' gives an equivalence relation whose quotient carries a well-defined
   germ map into any target invariant under restriction.

Scope: exact categorical/colimit well-definedness of the equivalence relation on level-K objects
and character data proposed in the post. Does not construct Bun_n, l-adic local systems, Hecke
eigensheaves, or prove the ramified geometric Langlands conjecture.
-/

namespace OMA.S_mo_343931

theorem main :
    -- (1)-(3) General cofiltered pullback system of level-K objects
    (∀ (I : Type) [Preorder I] [Nonempty I]
      (hcof : ∀ i j : I, ∃ k : I, k ≤ i ∧ k ≤ j)
      (F : I → Type)
      (pull : ∀ {i j : I}, j ≤ i → F i → F j)
      (hpull_id : ∀ (i : I) (x : F i), pull (le_refl i) x = x)
      (hpull_comp : ∀ {i j k : I} (hkj : k ≤ j) (hji : j ≤ i) (x : F i),
        pull hkj (pull hji x) = pull (hkj.trans hji) x)
      (R : ∀ i : I, F i → F i → Prop)
      (hR_refl : ∀ i x, R i x x)
      (hR_symm : ∀ i {x y}, R i x y → R i y x)
      (hR_trans : ∀ i {x y z}, R i x y → R i y z → R i x z)
      (hR_pull : ∀ {i j : I} (h : j ≤ i) {x y : F i}, R i x y → R j (pull h x) (pull h y)),
      let rel : (Σ i, F i) → (Σ i, F i) → Prop :=
        fun p q => ∃ (k : I) (h1 : k ≤ p.1) (h2 : k ≤ q.1),
          R k (pull h1 p.2) (pull h2 q.2)
      -- (1) Equivalence relation
      Equivalence rel ∧
      -- (2) Universal property of the quotient
      (∀ (Y : Type) (g : ∀ i, F i → Y),
        (∀ i {x y}, R i x y → g i x = g i y) →
        (∀ {i j : I} (h : j ≤ i) (x : F i), g j (pull h x) = g i x) →
        ∃! (g_bar : Quotient ⟨rel, by
            constructor
            · rintro ⟨i, x⟩; exact ⟨i, le_refl i, le_refl i, hR_refl i _⟩
            · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, h1, h2, h⟩; exact ⟨k, h2, h1, hR_symm k h⟩
            · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨l, z⟩ ⟨k1, h1i, h1j, hr1⟩ ⟨k2, h2j, h2l, hr2⟩
              rcases hcof k1 k2 with ⟨k, hk1, hk2⟩
              refine ⟨k, hk1.trans h1i, hk2.trans h2l, ?_⟩
              have ha := hR_pull hk1 hr1
              have hb := hR_pull hk2 hr2
              rw [hpull_comp hk1 h1i, hpull_comp hk1 h1j] at ha
              rw [hpull_comp hk2 h2j, hpull_comp hk2 h2l] at hb
              exact hR_trans k ha hb⟩ → Y),
          ∀ (i : I) (x : F i), g_bar (Quotient.mk _ ⟨i, x⟩) = g i x) ∧
      -- (3) Fixed-level faithfulness under pullback reflection
      ((∀ {i j : I} (h : j ≤ i) {x y : F i}, R j (pull h x) (pull h y) → R i x y) →
        ∀ (i : I) (x y : F i), rel ⟨i, x⟩ ⟨i, y⟩ ↔ R i x y)) ∧
    -- (4) Concrete specialization to subgroup-character pairs (K, chi)
    (∀ (G A : Type) [Group G] [CommMonoid A] (I : Type)
      (K : I → Subgroup G)
      [Nonempty I]
      (hcof : ∀ i j : I, ∃ k : I, K k ≤ K i ∧ K k ≤ K j),
      let charRel : (Σ i : I, (K i →* A)) → (Σ i : I, (K i →* A)) → Prop :=
        fun p q => ∃ (k : I) (h1 : K k ≤ K p.1) (h2 : K k ≤ K q.1),
          p.2.comp (Subgroup.inclusion h1) = q.2.comp (Subgroup.inclusion h2)
      Equivalence charRel) := by
  sorry

end OMA.S_mo_343931
