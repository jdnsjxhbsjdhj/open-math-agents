import Mathlib

namespace OMA.S_mo_103620

/-!
# Hodge harmonic strong deformation retract and transferred A_infinity / Massey structure

Source: https://mathoverflow.net/q/103620 (question body describes the Hodge harmonic strong
deformation retract f : Omega^*(M) -> H^*(M), h : H^*(M) -> Omega^*(M) with f h = id and
h f chain-homotopic to id, and the transferred C_infinity structure maps m_2, m_3, ... on H^*(M);
comment [C1] asks about the dependence of the transferred maps on the choice of Riemannian metric
g vs g').

Formalized here over an arbitrary commutative ring R for a super-DGA (A, d, eps) (with eps an
involutive R-algebra automorphism modeling (-1)^{deg} and graded Leibniz rule
d(a * b) = d(a) * b + eps(a) * d(b), d^2 = 0) and a Hodge harmonic SDR (f, h, G) satisfying
f ∘ h = id, id - h ∘ f = d ∘ G + G ∘ d, f ∘ d = 0, and d ∘ h = 0:
(1) harmonic projector P = h ∘ f is idempotent, lands in ker(d), kills im(d), and every cocycle
    a in ker(d) is cohomologous to P(a): a - P(a) = d(G(a));
(2) transferred binary product m2(x, y) = f(h(x) * h(y)): h(x) * h(y) is a cocycle, unitality
    when h(u) = 1, graded commutativity when h(x) * h(y) = s * (h(y) * h(x)), exact chain-level
    associativity defect m2(m2(x, y), z) - m2(x, m2(y, z)) = f(h(x) * d(G(h(y) * h(z))) -
    d(G(h(x) * h(y))) * h(z)), and exact associativity whenever x is homogeneous
    (eps(h(x)) = s * h(x) with s = 1 or s = -1);
(3) metric-change invariance of m2 (addressing comment [C1]): for any second Hodge harmonic SDR
    (f', h', G'), the maps Phi = f' ∘ h and Psi = f ∘ h' are mutually inverse R-linear isomorphisms
    and satisfy Phi(m2(x, y)) = m2'(Phi(x), Phi(y)) for every homogeneous x;
(4) Massey triple product / transferred ternary operation: when m2(x, y) = 0, m2(y, z) = 0, and
    eps(h(x)) = s * h(x) (s = 1 or s = -1), the element
    c = h(x) * G(h(y) * h(z)) - s * (G(h(x) * h(y)) * h(z)) is a cocycle (d c = 0), and shifting
    the bounding primitives by cocycles u, v shifts f(c) by the exact Massey indeterminacy
    m2(x, f(v)) - s * m2(f(u), z).

Not formalized: the full infinite tree-sum C_infinity-algebra structure or Riemannian geometric
invariants recovered from metric-dependent higher operations m_i^g.

Credit: @yhay81
-/

universe u v w

structure HodgeSDR (R : Type u) (A : Type v) (H : Type w)
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup H] [Module R H] where
  d : A →ₗ[R] A
  eps : A →ₐ[R] A
  hd_sq : ∀ a : A, d (d a) = 0
  hleib : ∀ a b : A, d (a * b) = d a * b + eps a * d b
  f : A →ₗ[R] H
  h : H →ₗ[R] A
  G : A →ₗ[R] A
  hfh : ∀ x : H, f (h x) = x
  hsdr : ∀ a : A, a - h (f a) = d (G a) + G (d a)
  hfd : ∀ a : A, f (d a) = 0
  hdh : ∀ x : H, d (h x) = 0

def m2 {R : Type u} {A : Type v} {H : Type w}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup H] [Module R H]
    (S : HodgeSDR R A H) (x y : H) : H :=
  S.f (S.h x * S.h y)

def isHomogSign {R : Type u} {A : Type v} {H : Type w}
    [CommRing R] [Ring A] [Algebra R A] [AddCommGroup H] [Module R H]
    (S : HodgeSDR R A H) (x : H) (s : R) : Prop :=
  (s = 1 ∨ s = -1) ∧ S.eps (S.h x) = s • S.h x

theorem main : ∀ (R : Type u) (A : Type v) (H : Type w) (H' : Type w) [CommRing R] [Ring A] [Algebra R A] [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H'] (S : HodgeSDR R A H), (∀ a : A, S.h (S.f (S.h (S.f a))) = S.h (S.f a) ∧ S.d (S.h (S.f a)) = 0 ∧ S.h (S.f (S.d a)) = 0 ∧ (S.d a = 0 → a - S.h (S.f a) = S.d (S.G a))) ∧ (∀ x y : H, S.d (S.h x * S.h y) = 0 ∧ S.h y * S.h x - S.h (m2 S y x) = S.d (S.G (S.h y * S.h x))) ∧ (∀ u : H, S.h u = 1 → ∀ x : H, m2 S u x = x ∧ m2 S x u = x) ∧ (∀ (x y : H) (s : R), S.h x * S.h y = s • (S.h y * S.h x) → m2 S x y = s • m2 S y x) ∧ (∀ x y z : H, m2 S (m2 S x y) z - m2 S x (m2 S y z) = S.f (S.h x * S.d (S.G (S.h y * S.h z)) - S.d (S.G (S.h x * S.h y)) * S.h z)) ∧ (∀ (x y z : H) (s : R), isHomogSign S x s → m2 S (m2 S x y) z = m2 S x (m2 S y z)) ∧ (∀ (S' : HodgeSDR R A H'), S'.d = S.d → S'.eps = S.eps → (∀ x : H, S.f (S'.h (S'.f (S.h x))) = x) ∧ (∀ y : H', S'.f (S.h (S.f (S'.h y))) = y) ∧ (∀ (x y : H) (s : R), isHomogSign S x s → S'.f (S.h (m2 S x y)) = m2 S' (S'.f (S.h x)) (S'.f (S.h y)))) ∧ (∀ (x y z : H) (s : R), isHomogSign S x s → m2 S x y = 0 → m2 S y z = 0 → S.d (S.h x * S.G (S.h y * S.h z) - s • (S.G (S.h x * S.h y) * S.h z)) = 0 ∧ ∀ (u v : A), S.d u = 0 → S.d v = 0 → S.f (S.h x * (S.G (S.h y * S.h z) + v) - s • ((S.G (S.h x * S.h y) + u) * S.h z)) - S.f (S.h x * S.G (S.h y * S.h z) - s • (S.G (S.h x * S.h y) * S.h z)) = m2 S x (S.f v) - s • m2 S (S.f u) z) := by sorry

end OMA.S_mo_103620
