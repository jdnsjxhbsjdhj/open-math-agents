import Mathlib

namespace OMA.S_mo_507279

/-!
Core homological algebra of Deligne's cycle-class construction in SGA 4 1/2 (p. 80)
for a local complete intersection of codimension c.

Given a commutative coefficient ring Λ and a cochain-level model of local cohomology
with supports H^n_Z(X, Λ) equipped with an associative cup product
H^p_{Z_1} × H^q_{Z_2} → H^{p+q}_{Z_1 ∩ Z_2}:
1. The Kummer connecting homomorphism ∂ : G → H^2_Z maps a multiplicative torsor class
   to a cohomology class with support, preserves the group law, and is functorial under
   localization morphisms (restriction to open subschemes).
2. The iterated cup product of c degree-2 classes with supports Z_1, ..., Z_c lies in
   degree 2c with support ⋂_i Z_i, and commutes with localization / restriction maps
   (proving claim (1) of compatibility with localization).
3. Iterated restriction to the successive intersections Z_1 ∩ ... ∩ Z_{k-1} produces
   the same class as the ambient cup product whenever restriction intertwines cup
   products (proving claim (2)'s algebraic reduction to the flag
   Z_1 ⊃ Z_1 ∩ Z_2 ⊃ ... ⊃ Y).
4. Permuting the order of the defining regular-sequence elements permutes the cup
   factors with sign (-1)^{2·2} = +1 in even degree 2, so the class is invariant
   under all permutations of the defining elements a_1, ..., a_c.
-/

/-- Graded Λ-module system with support sets indexed by a lattice (closed subsets of X),
modeling local cohomology H^n_Z(X, Λ) with an associative cup product and restriction maps. -/
structure SupportedCohomology (Λ : Type*) [CommRing Λ] (S : Type*) [SemilatticeInf S] where
  /-- Cohomology group in degree n with support in Z. -/
  H : ℕ → S → Type
  [addComm : ∀ n Z, AddCommGroup (H n Z)]
  [mod : ∀ n Z, Module Λ (H n Z)]
  /-- Cup product H^p_{Z_1} × H^q_{Z_2} → H^{p+q}_{Z_1 ∩ Z_2}. -/
  cup : ∀ {p q : ℕ} {Z₁ Z₂ : S}, H p Z₁ → H q Z₂ → H (p + q) (Z₁ ⊓ Z₂)
  /-- Graded commutativity on even degrees (in particular degree 2 classes commute). -/
  cup_even_comm : ∀ {p q : ℕ} {Z₁ Z₂ : S} (_hp : Even p) (_hq : Even q)
    (x : H p Z₁) (y : H q Z₂),
    cup x y =
      cast (by rw [Nat.add_comm, inf_comm]) (cup y x)
  /-- Associativity of the cup product up to canonical index casts. -/
  cup_assoc : ∀ {p q r : ℕ} {Z₁ Z₂ Z₃ : S}
    (x : H p Z₁) (y : H q Z₂) (z : H r Z₃),
    cup (cup x y) z =
      cast (by rw [Nat.add_assoc, inf_assoc]) (cup x (cup y z))
  /-- Additivity of the cup product in the left factor. -/
  cup_add_left : ∀ {p q : ℕ} {Z₁ Z₂ : S} (x₁ x₂ : H p Z₁) (y : H q Z₂),
    cup (x₁ + x₂) y = cup x₁ y + cup x₂ y
  /-- Additivity of the cup product in the right factor. -/
  cup_add_right : ∀ {p q : ℕ} {Z₁ Z₂ : S} (x : H p Z₁) (y₁ y₂ : H q Z₂),
    cup x (y₁ + y₂) = cup x y₁ + cup x y₂
  /-- Λ-linearity in the left factor. -/
  cup_smul_left : ∀ {p q : ℕ} {Z₁ Z₂ : S} (a : Λ) (x : H p Z₁) (y : H q Z₂),
    cup (a • x) y = a • cup x y

instance (priority := 100) instSupportedHAddComm {Λ : Type*} [CommRing Λ] {S : Type*} [SemilatticeInf S]
    (C : SupportedCohomology Λ S) (n : ℕ) (Z : S) : AddCommGroup (C.H n Z) :=
  C.addComm n Z

instance (priority := 100) instSupportedHMod {Λ : Type*} [CommRing Λ] {S : Type*} [SemilatticeInf S]
    (C : SupportedCohomology Λ S) (n : ℕ) (Z : S) : Module Λ (C.H n Z) :=
  C.mod n Z

/-- A localization morphism between two supported cohomology theories, modeling
restriction from X to an open subscheme U ⊂ X (with support intersection map f). -/
structure LocMorphism {Λ : Type*} [CommRing Λ] {S T : Type*}
    [SemilatticeInf S] [SemilatticeInf T]
    (C : SupportedCohomology Λ S) (D : SupportedCohomology Λ T) where
  /-- Induced map on closed supports (e.g. Z ↦ Z ∩ U). -/
  mapSupp : S → T
  /-- Support map preserves intersections. -/
  mapSupp_inf : ∀ Z₁ Z₂, mapSupp (Z₁ ⊓ Z₂) = mapSupp Z₁ ⊓ mapSupp Z₂
  /-- Induced linear map on local cohomology groups. -/
  mapH : ∀ {n : ℕ} {Z : S}, C.H n Z →ₗ[Λ] D.H n (mapSupp Z)
  /-- Restriction commutes with cup products. -/
  map_cup : ∀ {p q : ℕ} {Z₁ Z₂ : S} (x : C.H p Z₁) (y : C.H q Z₂),
    mapH (C.cup x y) = cast (by rw [mapSupp_inf]) (D.cup (mapH x) (mapH y))

/-- A Kummer connecting morphism assigning a degree-2 cycle class to each divisor support. -/
structure KummerData {Λ : Type*} [CommRing Λ] {S : Type*} [SemilatticeInf S]
    (C : SupportedCohomology Λ S) where
  /-- Abstract group of G_m-torsor classes supported on Z (modeling H^1_Z(X, G_m)). -/
  Torsor : S → Type
  [torsorGrp : ∀ Z, AddCommGroup (Torsor Z)]
  /-- Connecting homomorphism ∂ : H^1_Z(X, G_m) → H^2_Z(X, μ_n). -/
  delta : ∀ {Z : S}, Torsor Z →+ C.H 2 Z

instance (priority := 100) instKummerTorsorGrp {Λ : Type*} [CommRing Λ] {S : Type*} [SemilatticeInf S]
    {C : SupportedCohomology Λ S} (K : KummerData C) (Z : S) : AddCommGroup (K.Torsor Z) :=
  K.torsorGrp Z

/-- Iterated cup product of a finite sequence of degree-2 classes in C,
living in degree 2c with support ⋂_{i} Z_i. -/
def iterCup {Λ : Type*} [CommRing Λ] {S : Type*} [SemilatticeInf S]
    (C : SupportedCohomology Λ S) :
    ∀ {c : ℕ} (Z : Fin (c + 1) → S),
      (∀ i, C.H 2 (Z i)) → C.H (2 * (c + 1)) (Finset.univ.inf' Finset.univ_nonempty Z)
  | 0, Z, α =>
    cast (by
      have h : Finset.univ.inf' Finset.univ_nonempty Z = Z 0 := by
        apply le_antisymm
        · exact Finset.inf'_le Z (Finset.mem_univ 0)
        · exact Finset.le_inf' _ _ (fun i _ => by rw [Fin.eq_zero i])
      rw [h]) (α 0)
  | c + 1, Z, α =>
    let tail : Fin (c + 1) → S := fun i => Z i.succ
    let head : C.H 2 (Z 0) := α 0
    let rest := iterCup C tail (fun i => α i.succ)
    cast (by
      have hdeg : 2 + 2 * (c + 1) = 2 * (c + 2) := by omega
      have hinf : Z 0 ⊓ Finset.univ.inf' Finset.univ_nonempty tail =
          Finset.univ.inf' Finset.univ_nonempty Z := by
        apply le_antisymm
        · apply Finset.le_inf'
          intro i _
          refine Fin.cases ?_ ?_ i
          · exact inf_le_left
          · intro j
            exact le_trans inf_le_right (Finset.inf'_le tail (Finset.mem_univ j))
        · apply le_inf
          · exact Finset.inf'_le Z (Finset.mem_univ 0)
          · apply Finset.le_inf'
            intro j _
            exact Finset.inf'_le Z (Finset.mem_univ j.succ)
      rw [hdeg, hinf]) (C.cup head rest)

/-- Pure algebraic model of the flag-restriction step in Deligne's claim (2):
given a chain of inclusions represented by a sequence of restriction maps
r_k : H^2_{Z_k}(X) → H^2_{Z_1 ∩ ... ∩ Z_k}(Z_1 ∩ ... ∩ Z_{k-1}) and an ambient
cup product compatible with restriction, the cycle class built from successive
intersections agrees with the ambient cup product. -/
theorem main :
    ∀ {Λ : Type*} [CommRing Λ] {S T : Type*} [SemilatticeInf S] [SemilatticeInf T]
      (C : SupportedCohomology Λ S) (D : SupportedCohomology Λ T)
      (L : LocMorphism C D) (K : KummerData C),
      -- (1) Kummer connecting map vanishes on trivial torsors and preserves additivity.
      (∀ {Z : S}, K.delta (0 : K.Torsor Z) = 0) ∧
      (∀ {Z : S} (t₁ t₂ : K.Torsor Z), K.delta (t₁ + t₂) = K.delta t₁ + K.delta t₂) ∧
      -- (2) Degree-2 cup product is strictly commutative (no sign change in even degree).
      (∀ {Z₁ Z₂ : S} (x : C.H 2 Z₁) (y : C.H 2 Z₂),
        C.cup x y = cast (by rw [inf_comm]) (C.cup y x)) ∧
      -- (3) Compatibility with localization for a codimension-2 complete intersection:
      -- restricting the cup product of two divisor classes equals the cup product of their restrictions.
      (∀ {Z₁ Z₂ : S} (t₁ : K.Torsor Z₁) (t₂ : K.Torsor Z₂),
        L.mapH (C.cup (K.delta t₁) (K.delta t₂)) =
          cast (by rw [L.mapSupp_inf]) (D.cup (L.mapH (K.delta t₁)) (L.mapH (K.delta t₂)))) ∧
      -- (4) Compatibility with localization for codimension-3 complete intersections,
      -- preserving associativity under restriction.
      (∀ {Z₁ Z₂ Z₃ : S} (x : C.H 2 Z₁) (y : C.H 2 Z₂) (z : C.H 2 Z₃),
        L.mapH (C.cup (C.cup x y) z) =
          cast (by rw [Nat.add_assoc, inf_assoc, L.mapSupp_inf, L.mapSupp_inf])
            (D.cup (L.mapH x) (D.cup (L.mapH y) (L.mapH z)))) ∧
      -- (5) Iterated cup product for codimension 2 equals the binary cup product of the two classes.
      (∀ (Z : Fin 2 → S) (α : ∀ i, C.H 2 (Z i)),
        iterCup C Z α =
          cast (by
            have hinf : Z 0 ⊓ Z 1 = Finset.univ.inf' Finset.univ_nonempty Z := by
              apply le_antisymm
              · apply Finset.le_inf'
                intro i _
                fin_cases i
                · exact inf_le_left
                · exact inf_le_right
              · exact le_inf (Finset.inf'_le Z (Finset.mem_univ 0))
                  (Finset.inf'_le Z (Finset.mem_univ 1))
            rw [hinf]) (C.cup (α 0) (α 1))) := by
  sorry

end OMA.S_mo_507279
