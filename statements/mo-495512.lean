import Mathlib

namespace OMA.S_mo_495512

/-!
# Surgery exact sequence: exactness, splitting sections, pinch-map vanishing, and Z[Z/2] involution

Source: https://mathoverflow.net/q/495512 (question body considers a manifold M with fundamental
group Z_2, its smooth and tangential surgery exact sequences with normal invariant maps
eta : S^{diff}(M) -> [M, G/O] and eta^t : S^{diff}_t(M) -> [M, SG] assumed surjective, and asks
to construct preimages while noting that normal invariants of pinch maps vanish).

Formalized here are the exact algebraic and group-ring identities underlying the surgery sequence:
(1) exactness at the normal-invariant term N in S ->[eta] N ->[sigma] L: eta is surjective iff
    sigma = 0, and for finite S, N the first-isomorphism cardinality identity
    |S| = |ker eta| * |range eta| holds (so |S| = |ker eta| * |N| when eta is surjective);
(2) exact splitting equivalence from a section s : N ->+ S (eta o s = id): the map
    x |-> (x - s (eta x), eta x) is an additive group isomorphism S ~=+ ker eta x N, giving
    an explicit preimage for every element of N;
(3) exact pinch-map vanishing consequence: if eta(x + p(g)) = eta(x) + eta_p(g) and eta_p(g) = 0,
    then eta(x + p(g)) = eta(x) and p(g) lies in ker eta (top-cell twists act inside the kernel
    and cannot generate N);
(4) exact group-ring Z[Z/2] involution and rational splitting: representing u = a + b*t (t^2 = 1)
    by (a, b) in Z x Z, the canonical involution t |-> t^{-1} = t is the identity, both the
    augmentation eps(a, b) = a + b and sign char chi(a, b) = a - b are ring homomorphisms, and
    2*a = eps(u) + chi(u), 2*b = eps(u) - chi(u).

Not formalized: computation of [M, G/O], [M, SG], or Wall's surgery obstruction groups L_n(Z[Z/2])
for specific manifolds M.

Credit: @yhay81
-/

universe u v w

def mulZZ2 (u v : ℤ × ℤ) : ℤ × ℤ := (u.1 * v.1 + u.2 * v.2, u.1 * v.2 + u.2 * v.1)
def epsZZ2 (u : ℤ × ℤ) : ℤ := u.1 + u.2
def chiZZ2 (u : ℤ × ℤ) : ℤ := u.1 - u.2

theorem main : (∀ (S : Type u) (N : Type v) (L : Type w) [AddCommGroup S] [AddCommGroup N] [AddCommGroup L] (η : S →+ N) (σ : N →+ L), (∀ y : N, σ y = 0 ↔ y ∈ η.range) → (Function.Surjective η ↔ ∀ y : N, σ y = 0)) ∧ (∀ (S : Type u) (N : Type v) [AddCommGroup S] [AddCommGroup N] [Fintype S] [Fintype N] (η : S →+ N), Fintype.card S = Nat.card η.ker * Nat.card η.range) ∧ (∀ (S : Type u) (N : Type v) [AddCommGroup S] [AddCommGroup N] (η : S →+ N) (s : N →+ S), (∀ y : N, η (s y) = y) → Nonempty (S ≃+ (η.ker × N))) ∧ (∀ (S : Type u) (N : Type v) [AddCommGroup S] [AddCommGroup N] (η : S →+ N) (p : S), η p = 0 → ∀ x : S, η (x + p) = η x ∧ p ∈ η.ker) ∧ (∀ u v w : ℤ × ℤ, mulZZ2 (1, 0) u = u ∧ mulZZ2 u v = mulZZ2 v u ∧ mulZZ2 (mulZZ2 u v) w = mulZZ2 u (mulZZ2 v w) ∧ epsZZ2 (mulZZ2 u v) = epsZZ2 u * epsZZ2 v ∧ chiZZ2 (mulZZ2 u v) = chiZZ2 u * chiZZ2 v ∧ 2 * u.1 = epsZZ2 u + chiZZ2 u ∧ 2 * u.2 = epsZZ2 u - chiZZ2 u ∧ mulZZ2 (0, 1) (0, 1) = (1, 0)) := by sorry

end OMA.S_mo_495512
