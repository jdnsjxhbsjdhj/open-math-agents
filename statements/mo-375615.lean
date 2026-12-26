import Mathlib

/-!
# Local stacks at points of a quotient stack by a finite group

Source: https://mathoverflow.net/questions/375615

The question asks whether the residual gerbe of a point x of a stack X can be factored as a closed
immersion into a local stack at x followed by a pro-open immersion, and whether x has a cofinal
family of relatively affine open neighbourhoods. The theorem treats the affine quotient stacks
X = [Spec A / G], where G is any finite group acting on any commutative ring A.
Open substacks of X are the G-stable open subsets of Spec A, points of X are G-orbits of primes,
and the residual gerbe of p is the quotient by G of the reduced orbit of p.

The local stack at p is the quotient by G of Spec of the localization of A at the G-invariant elements
outside p. The theorem shows that the affine open substacks given by invariant functions are cofinal, that
the local stack is exactly the intersection of all open substacks through p (as a set and by its universal
property), that G acts on it, and that the orbit of p is closed in it, being its set of closed points.
-/

namespace OMA.S_mo_375615

variable {A : Type} [CommRing A] (G : Type) [Group G] [MulSemiringAction G A]

/-- The action of a group element on the prime spectrum, by pulling back primes. -/
def act (g : G) (x : PrimeSpectrum A) : PrimeSpectrum A :=
  PrimeSpectrum.comap (MulSemiringAction.toRingHom G A g) x

/-- The orbit of a prime: the underlying set of the residual gerbe, seen on Spec A. -/
def orbit (p : PrimeSpectrum A) : Set (PrimeSpectrum A) := Set.range fun g : G => act G g p

/-- Open substacks of the quotient stack: open subsets of Spec A stable under the group. -/
def InvOpen (U : Set (PrimeSpectrum A)) : Prop :=
  IsOpen U ∧ ∀ (g : G) (x : PrimeSpectrum A), x ∈ U → act G g x ∈ U

/-- The invariant functions which do not vanish at p. -/
def away (p : PrimeSpectrum A) : Submonoid A where
  carrier := {s | (∀ g : G, g • s = s) ∧ s ∉ p.asIdeal}
  one_mem' := ⟨fun g => smul_one g, fun h => p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨fun g => by rw [smul_mul', ha.1 g, hb.1 g], fun h => (p.isPrime.mem_or_mem h).elim ha.2 hb.2⟩

/-- The ring of the local stack at p. -/
abbrev Loc (p : PrimeSpectrum A) : Type := Localization (away G p)

/-- The map from Spec of the local ring to Spec A. -/
def toSpec (p : PrimeSpectrum A) : PrimeSpectrum (Loc G p) → PrimeSpectrum A :=
  PrimeSpectrum.comap (algebraMap A (Loc G p))

theorem main : ∀ (A : Type) [CommRing A] (G : Type) [Group G] [Finite G] [MulSemiringAction G A]
    (p : PrimeSpectrum A),
    -- basic opens of invariant functions are open substacks through p, and they are cofinal
    (∀ f ∈ away G p, InvOpen G (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) ∧
      p ∈ PrimeSpectrum.basicOpen f) ∧
    (∀ U : Set (PrimeSpectrum A), InvOpen G U → p ∈ U →
      ∃ f ∈ away G p, (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) ⊆ U) ∧
    -- the local stack is the intersection of all open substacks through p,
    -- that is, the set of generizations of points of the orbit
    Topology.IsEmbedding (toSpec G p) ∧
    Set.range (toSpec G p) = ⋂₀ {U | InvOpen G U ∧ p ∈ U} ∧
    Set.range (toSpec G p) = {y | ∃ z ∈ orbit G p, y ⤳ z} ∧
    -- the group acts on the local ring
    (∀ g : G, ∃ e : Loc G p ≃+* Loc G p, ∀ a : A,
      e (algebraMap A (Loc G p) a) = algebraMap A (Loc G p) (g • a)) ∧
    -- the orbit lies in the local stack, is closed there, and is its set of closed points
    orbit G p ⊆ Set.range (toSpec G p) ∧
    IsClosed (toSpec G p ⁻¹' orbit G p) ∧
    (∀ y : PrimeSpectrum (Loc G p), IsClosed ({y} : Set (PrimeSpectrum (Loc G p))) ↔
      toSpec G p y ∈ orbit G p) ∧
    -- universal property: maps into Spec A landing in all open substacks through p factor uniquely
    (∀ (B : Type) [CommRing B] (φ : A →+* B),
      (∀ U : Set (PrimeSpectrum A), InvOpen G U → p ∈ U → ∀ y, PrimeSpectrum.comap φ y ∈ U) →
      ∃! ψ : Loc G p →+* B, ψ.comp (algebraMap A (Loc G p)) = φ) := by
  sorry

end OMA.S_mo_375615
