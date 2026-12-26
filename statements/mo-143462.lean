import Mathlib

/-!
# Torsion of the Tate curve K^* / q^Z as a Galois module

Source: https://mathoverflow.net/questions/143462

The post asks to what extent analytic geometry over a non-archimedean field (Berkovich or adic spaces) says something about
etale cohomology, for example about the Galois representation on the Tate module of an elliptic curve E.

The basic example is the uniformization of Tate: if E over a p-adic field has split multiplicative reduction, then its
analytification is the quotient of the multiplicative group by q^Z, and E(K) = K^* / q^Z for the algebraic closure K,
compatibly with the Galois action. This theorem is quoted. `main` proves what it gives for the torsion points, in terms of
fields only.

Let K be a field, q a unit of K that is not a root of unity, and n > 0 such that every unit of K is an n-th power.
`TateGroup q` is K^* / q^Z and `Tors q n` is its n-torsion subgroup. Then there is a homomorphism π from `Tors q n` to
Z/n (written multiplicatively) such that:
1. if u represents a torsion point and u^n = q^k, then π sends the point to k mod n;
2. π is surjective;
3. the kernel of π is the image of the n-th roots of unity of K;
4. the n-th roots of unity inject into `TateGroup q`;
5. so the order of `Tors q n` is n times the number of n-th roots of unity of K;
6. every automorphism σ of K with σ(q) = q multiplies a representative u of a torsion point by an n-th root of unity, so it
   maps `Tors q n` to itself and π is invariant under σ.

So `Tors q n` is an extension of Z/n with trivial Galois action by the roots of unity μ_n.
-/

namespace OMA.S_mo_143462

/-- The group K^* / q^Z. -/
abbrev TateGroup {K : Type} [Field K] (q : Kˣ) : Type := Kˣ ⧸ Subgroup.zpowers q

/-- The n-torsion subgroup of K^* / q^Z. -/
abbrev Tors {K : Type} [Field K] (q : Kˣ) (n : ℕ) : Subgroup (TateGroup q) :=
  MonoidHom.ker (powMonoidHom (α := TateGroup q) n)

theorem main :
    ∀ (K : Type) [Field K] (q : Kˣ) (n : ℕ), 0 < n →
      (∀ m : ℤ, q ^ m = 1 → m = 0) →
      (∀ a : Kˣ, ∃ b : Kˣ, b ^ n = a) →
      ∃ π : Tors q n →* Multiplicative (ZMod n),
        -- 1. π on representatives
        (∀ (x : Tors q n) (u : Kˣ) (k : ℤ), (x : TateGroup q) = QuotientGroup.mk u → u ^ n = q ^ k →
          π x = Multiplicative.ofAdd (k : ZMod n)) ∧
        -- 2. π is surjective
        Function.Surjective π ∧
        -- 3. the kernel of π is the image of the roots of unity
        (∀ x : Tors q n, π x = 1 ↔ ∃ ζ : Kˣ, ζ ^ n = 1 ∧ (x : TateGroup q) = QuotientGroup.mk ζ) ∧
        -- 4. the roots of unity inject
        (∀ ζ : Kˣ, ζ ^ n = 1 → (QuotientGroup.mk ζ : TateGroup q) = 1 → ζ = 1) ∧
        -- 5. the order of the torsion subgroup
        Nat.card (Tors q n) = n * Nat.card {ζ : Kˣ // ζ ^ n = 1} ∧
        -- 6. automorphisms of K that fix q
        (∀ σ : K ≃+* K, σ (q : K) = (q : K) → ∀ (x : Tors q n) (u : Kˣ), (x : TateGroup q) = QuotientGroup.mk u →
          (∃ ζ : Kˣ, ζ ^ n = 1 ∧ Units.map (σ : K →* K) u = ζ * u) ∧
          ∃ y : Tors q n, (y : TateGroup q) = QuotientGroup.mk (Units.map (σ : K →* K) u) ∧ π y = π x) := by
  sorry

end OMA.S_mo_143462
