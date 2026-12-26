import Mathlib

/-!
# The Krull dimension of Quillen's limit ring is the p-rank

Source: https://mathoverflow.net/questions/489304
Credit: @Kay0k1

The post asks for the notes of Mitchell on the work of Quillen on the Atiyah-Swan conjecture.  The conjecture, proved by
Quillen, says that the Krull dimension of the mod p cohomology ring of a finite group G is the p-rank of G, the largest r
such that G contains an elementary abelian subgroup of order p ^ r.

The proof has two halves.  The topological half compares the cohomology ring with the limit of the rings Sym(E*) over all
elementary abelian p-subgroups E of G, where the maps come from inclusions and conjugations by elements of G.  Here E* is
the group of homomorphisms from E to Z/p.  The algebraic half shows that this limit ring has Krull dimension equal to the
p-rank.  main is the algebraic half.

* DualGroup p E is E*, and SymDual p E is the symmetric algebra of the Z/p-vector space E*.  For p = 2 it is the cohomology ring
  of E.  For odd p it is the cohomology ring of E modulo its nilpotent elements.
* If g E g⁻¹ is contained in E', then restr is the map from Sym(E'*) to Sym(E*) given by conjugation with g.
  For g = 1 it is the restriction from E' to E.
* limitRing p G consists of all families (f E) with f E in Sym(E*) that are compatible with all these maps.

The comparison of the cohomology ring with limitRing is not part of the statement.
-/

namespace OMA.S_mo_489304

/-- A subgroup is elementary abelian for p if it is commutative and each element x satisfies x ^ p = 1. -/
def IsElementaryAbelian (p : ℕ) {G : Type} [Group G] (E : Subgroup G) : Prop :=
  (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ ∀ x ∈ E, x ^ p = 1

/-- The group of homomorphisms from E to Z/p. -/
abbrev DualGroup (p : ℕ) {G : Type} [Group G] (E : Subgroup G) : Type :=
  Additive E →+ ZMod p

/-- The symmetric algebra of the dual group. -/
abbrev SymDual (p : ℕ) {G : Type} [Group G] (E : Subgroup G) : Type :=
  SymmetricAlgebra (ZMod p) (DualGroup p E)

/-- Conjugation by g as a homomorphism from E to E'. -/
def conjHom {G : Type} [Group G] (g : G) (E E' : Subgroup G) (h : ∀ x ∈ E, g * x * g⁻¹ ∈ E') : E →* E' where
  toFun x := ⟨g * x * g⁻¹, h x x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]

/-- The map from E'* to E* given by a homomorphism from E to E'. -/
def dualMap (p : ℕ) {G : Type} [Group G] {E E' : Subgroup G} (φ : E →* E') :
    DualGroup p E' →ₗ[ZMod p] DualGroup p E where
  toFun l := l.comp (MonoidHom.toAdditive φ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The map of symmetric algebras given by conjugation with g. -/
noncomputable def restr (p : ℕ) {G : Type} [Group G] (g : G) (E E' : Subgroup G) (h : ∀ x ∈ E, g * x * g⁻¹ ∈ E') :
    SymDual p E' →ₐ[ZMod p] SymDual p E :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι (ZMod p) (DualGroup p E)).comp (dualMap p (conjHom g E E' h)))

/-- The limit of the symmetric algebras over all elementary abelian p-subgroups. -/
noncomputable def limitRing (p : ℕ) (G : Type) [Group G] :
    Subalgebra (ZMod p) (∀ E : {E : Subgroup G // IsElementaryAbelian p E}, SymDual p E.1) where
  carrier := {f | ∀ (E E' : {E : Subgroup G // IsElementaryAbelian p E}) (g : G) (h : ∀ x ∈ E.1, g * x * g⁻¹ ∈ E'.1),
    restr p g E.1 E'.1 h (f E') = f E}
  mul_mem' {a b} ha hb E E' g h := by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, ha E E' g h, hb E E' g h]
  add_mem' {a b} ha hb E E' g h := by
    rw [Pi.add_apply, Pi.add_apply, map_add, ha E E' g h, hb E E' g h]
  algebraMap_mem' r E E' g h := by
    rw [Pi.algebraMap_apply, Pi.algebraMap_apply, AlgHom.commutes]

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (r : ℕ),
      (∃ E : Subgroup G, IsElementaryAbelian p E ∧ Nat.card E = p ^ r) →
      (∀ (E : Subgroup G) (s : ℕ), IsElementaryAbelian p E → Nat.card E = p ^ s → s ≤ r) →
        ringKrullDim (limitRing p G) = r := by
  sorry

end OMA.S_mo_489304
