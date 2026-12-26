import Mathlib

/-!
# Can a derived equivalence with quiver representations be monoidal?

Source: https://mathoverflow.net/questions/486617

A monoidal equivalence between D^b(Coh X) and D^b(Rep Q) induces a ring isomorphism of
Grothendieck groups. The statement shows that for an acyclic quiver with the vertexwise tensor
product this ring is always reduced: any class map on representations that is additive on short
exact sequences, multiplicative, unital and generates the target, into a torsion free ring, forces
the target to have no nilpotents. The Grothendieck ring of the projective line is Z[ε]/(ε^2), so
no tilting equivalence from the projective line can be monoidal for this structure.
The dimension vector shows that the hypotheses are satisfiable.
-/

open TensorProduct

namespace OMA.S_mo_486617

/-- A finite quiver. -/
structure Quiv where
  ι : Type
  E : Type
  src : E → ι
  tgt : E → ι
  [fin : Fintype ι]
  [dec : DecidableEq ι]

instance (Q : Quiv) : Fintype Q.ι := Q.fin
instance (Q : Quiv) : DecidableEq Q.ι := Q.dec

/-- No oriented cycles: the vertices admit a function increasing along arrows. -/
def Quiv.Acyclic (Q : Quiv) : Prop := ∃ rank : Q.ι → ℕ, ∀ a, rank (Q.src a) < rank (Q.tgt a)

/-- A finite dimensional representation. -/
structure Rep (k : Type) [Field k] (Q : Quiv) where
  V : Q.ι → Type
  [ag : ∀ i, AddCommGroup (V i)]
  [md : ∀ i, Module k (V i)]
  [fd : ∀ i, Module.Finite k (V i)]
  map : ∀ a, V (Q.src a) →ₗ[k] V (Q.tgt a)

instance (k : Type) [Field k] (Q : Quiv) (X : Rep k Q) (i : Q.ι) : AddCommGroup (X.V i) := X.ag i
instance (k : Type) [Field k] (Q : Quiv) (X : Rep k Q) (i : Q.ι) : Module k (X.V i) := X.md i
instance (k : Type) [Field k] (Q : Quiv) (X : Rep k Q) (i : Q.ι) : Module.Finite k (X.V i) := X.fd i

variable {k : Type} [Field k] {Q : Quiv}

/-- A short exact sequence of representations. -/
structure ShortExact (X Y Z : Rep k Q) where
  f : ∀ i, X.V i →ₗ[k] Y.V i
  g : ∀ i, Y.V i →ₗ[k] Z.V i
  f_comm : ∀ a x, f _ (X.map a x) = Y.map a (f _ x)
  g_comm : ∀ a y, g _ (Y.map a y) = Z.map a (g _ y)
  inj : ∀ i, Function.Injective (f i)
  surj : ∀ i, Function.Surjective (g i)
  exact : ∀ i, LinearMap.range (f i) = LinearMap.ker (g i)

/-- Vertexwise tensor product. -/
def tensor (X Y : Rep k Q) : Rep k Q where
  V i := X.V i ⊗[k] Y.V i
  map a := TensorProduct.map (X.map a) (Y.map a)

/-- The unit: the field at every vertex and identity maps. -/
def unit (k : Type) [Field k] (Q : Quiv) : Rep k Q where
  V _ := k
  map _ := LinearMap.id

/-- A class map into a ring, with the properties induced by a monoidal equivalence. -/
structure ClassMap (k : Type) [Field k] (Q : Quiv) (A : Type) [CommRing A] where
  χ : Rep k Q → A
  additive : ∀ X Y Z, ShortExact X Y Z → χ Y = χ X + χ Z
  mul : ∀ X Y, χ (tensor X Y) = χ X * χ Y
  one : χ (unit k Q) = 1
  generates : ∀ a : A, ∃ X Y, a = χ X - χ Y

theorem main :
    (∀ (k : Type) [Field k] (Q : Quiv), Q.Acyclic →
      ∀ (A : Type) [CommRing A] [IsAddTorsionFree A], ClassMap k Q A → IsReduced A) ∧
    (∀ (k : Type) [Field k] (Q : Quiv), Q.Acyclic → IsEmpty (ClassMap k Q (DualNumber ℤ))) ∧
    (∀ (k : Type) [Field k] (Q : Quiv),
      ∃ c : ClassMap k Q (Q.ι → ℤ), ∀ X i, c.χ X i = Module.finrank k (X.V i)) := by
  sorry

end OMA.S_mo_486617
