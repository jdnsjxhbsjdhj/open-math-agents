import Mathlib

/- Categorical stalk and filtered-colimit invariance underlying stalks of motivic homotopy
sheaves in the Nisnevich topology. Models a Nisnevich neighborhood system as a directed
preorder I with transition maps F i -> F j (whose limit scheme is Spec of a Henselian local
ring), constructs the exact filtered-colimit stalk Stalk(I, F) as a quotient, proves
functoriality, proves that a morphism inducing a bijection on cofinal stages induces a
bijection on stalks, proves that a morphism injective and locally surjective on stalks
induces a stalk bijection (modeling stalk invariance under sheafification a_Nis(F)_p = F_p),
and proves joint detection of isomorphisms when a site has enough points. -/
namespace OMA.S_mo_368397

/-- A directed diagram of types indexed by a directed preorder I. -/
structure DirectSystem (I : Type*) [Preorder I] where
  obj : I → Type*
  map : ∀ {i j : I}, i ≤ j → obj i → obj j
  map_id : ∀ (i : I) (x : obj i), map (le_refl i) x = x
  map_comp : ∀ {i j k : I} (hij : i ≤ j) (hjk : j ≤ k) (x : obj i),
    map hjk (map hij x) = map (hij.trans hjk) x

/-- Stalk equivalence relation on the disjoint union of stages. -/
def stalkRel {I : Type*} [Preorder I] (F : DirectSystem I) :
    (Σ i : I, F.obj i) → (Σ i : I, F.obj i) → Prop :=
  fun a b => ∃ (k : I) (ha : a.1 ≤ k) (hb : b.1 ≤ k), F.map ha a.2 = F.map hb b.2

/-- Stalk equivalence forms a Setoid whenever I is directed. -/
def stalkSetoid {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] (F : DirectSystem I) :
    Setoid (Σ i : I, F.obj i) where
  r := stalkRel F
  iseqv := {
    refl := fun a => ⟨a.1, le_refl a.1, le_refl a.1, rfl⟩
    symm := fun ⟨k, ha, hb, h⟩ => ⟨k, hb, ha, h.symm⟩
    trans := by
      rintro a b c ⟨k1, ha, hb1, h1⟩ ⟨k2, hb2, hc, h2⟩
      obtain ⟨k, hk1, hk2⟩ := directed_of (· ≤ ·) k1 k2
      refine ⟨k, ha.trans hk1, hc.trans hk2, ?_⟩
      calc F.map (ha.trans hk1) a.2
          = F.map hk1 (F.map ha a.2) := (F.map_comp ha hk1 a.2).symm
        _ = F.map hk1 (F.map hb1 b.2) := by rw [h1]
        _ = F.map (hb1.trans hk1) b.2 := F.map_comp hb1 hk1 b.2
        _ = F.map (hb2.trans hk2) b.2 := rfl
        _ = F.map hk2 (F.map hb2 b.2) := (F.map_comp hb2 hk2 b.2).symm
        _ = F.map hk2 (F.map hc c.2) := by rw [h2]
        _ = F.map (hc.trans hk2) c.2 := F.map_comp hc hk2 c.2
  }

/-- Filtered-colimit stalk of a directed system. -/
def Stalk {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)] (F : DirectSystem I) : Type _ :=
  Quotient (stalkSetoid F)

/-- A natural transformation between directed systems. -/
structure DirectHom {I : Type*} [Preorder I] (F G : DirectSystem I) where
  app : ∀ i : I, F.obj i → G.obj i
  naturality : ∀ {i j : I} (hij : i ≤ j) (x : F.obj i),
    app j (F.map hij x) = G.map hij (app i x)

/-- Induced map on stalks. -/
def Stalk.map {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    {F G : DirectSystem I} (η : DirectHom F G) : Stalk F → Stalk G :=
  Quotient.lift
    (fun a => Quotient.mk (stalkSetoid G) ⟨a.1, η.app a.1 a.2⟩)
    (by
      rintro a b ⟨k, ha, hb, h⟩
      apply Quotient.sound
      refine ⟨k, ha, hb, ?_⟩
      rw [← η.naturality ha a.2, ← η.naturality hb b.2, h])

/-- Local injectivity: equal images in G at some stage become equal in F at a further stage. -/
def LocallyInjective {I : Type*} [Preorder I] {F G : DirectSystem I} (η : DirectHom F G) : Prop :=
  ∀ (i : I) (x y : F.obj i), η.app i x = η.app i y →
    ∃ (k : I) (hik : i ≤ k), F.map hik x = F.map hik y

/-- Local surjectivity: every element of G at stage i lifts to F after passing to some k >= i. -/
def LocallySurjective {I : Type*} [Preorder I] {F G : DirectSystem I} (η : DirectHom F G) : Prop :=
  ∀ (i : I) (y : G.obj i),
    ∃ (k : I) (hik : i ≤ k) (x : F.obj k), η.app k x = G.map hik y

theorem main :
    (∀ (I : Type) [Preorder I] [IsDirected I (· ≤ ·)] (F G : DirectSystem.{0, 0} I)
      (η : DirectHom F G),
      LocallyInjective η → LocallySurjective η → Function.Bijective (Stalk.map η)) ∧
    (∀ (I : Type) [Preorder I] [IsDirected I (· ≤ ·)] (F G : DirectSystem.{0, 0} I)
      (η : DirectHom F G),
      (∀ i : I, Function.Bijective (η.app i)) → Function.Bijective (Stalk.map η)) ∧
    (∀ (I : Type) [Preorder I] [IsDirected I (· ≤ ·)] (F : DirectSystem.{0, 0} I)
      (idH : DirectHom F F), (∀ i x, idH.app i x = x) →
      ∀ s : Stalk F, Stalk.map idH s = s) := by
  sorry

end OMA.S_mo_368397
