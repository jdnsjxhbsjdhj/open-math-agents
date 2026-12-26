/-
Mayer-Vietoris pullback squares and K-theory exact sequences

Source: https://mathoverflow.net/questions/202441
For Zariski open subschemes U, V of a smooth projective complex variety X, the
G-theory (equivalently K-theory) space satisfies Zariski Mayer-Vietoris
(a homotopy Cartesian square for G(U union V), G(U), G(V), G(U cap V)). The
question asks whether Mayer-Vietoris also holds for analytic open subsets.

We formalize the exact algebraic Mayer-Vietoris pullback and long-exact-sequence
identities for K_0 and K_1:
1. Commutative pullback square of abelian groups: given f : A ->+ B,
   g : A ->+ C, h : B ->+ D, k : C ->+ D with h . f = k . g, define
   alpha : A ->+ B x C by (f, g) and beta : B x C ->+ D by h - k. Then
   beta . alpha = 0, and A is a categorical pullback of (h, k) if and only if
   alpha is injective and range alpha = ker beta; in that case A is canonically
   additively equivalent to { p : B x C // h p.1 = k p.2 }.
2. Mayer-Vietoris exact sequence rank additivity over a field k (or Q): in an
   exact sequence of finite-dimensional k-vector spaces
     0 -> K1 -> K0UV -> K0U x K0V -> K0cap -> 0
   we have finrank K0UV + finrank K0cap = finrank K1 + finrank K0U + finrank K0V
   (generalizing the naive pullback identity when K1 = 0).
3. Concrete P^1 = A^1 union A^1 (intersection G_m) exact sequence over Z:
   with K_0(P^1) = Z x Z (basis [O], [O(-1)]), K_0(A^1) = Z, K_0(G_m) = Z, and
   connecting term Z = K_1(G_m) / (K_1(A^1) + K_1(A^1)), the sequence
     0 -> Z --delta--> Z x Z --alpha--> Z x Z --beta--> Z -> 0
   with delta(m) = (m, -m), alpha(a, b) = (a + b, a + b), beta(u, v) = u - v
   is exact everywhere, while alpha fails to be injective (so K_0 itself is
   not a naive pullback square without the K_1 connecting term).

Not formalized: homotopy-theoretic Zariski excision (Thomason-Trobaugh) and
definition of algebraic G-theory on non-algebraic analytic open subsets.

Conventions: Abelian groups live in universe u; rank additivity is over a
field k in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_202441

/-- Product map alpha(a) = (f a, g a) associated to a commutative square. -/
def mvAlpha {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C) : A →+ B × C :=
  f.prod g

/-- Difference map beta(b, c) = h b - k c associated to a commutative square. -/
def mvBeta {B C D : Type u} [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    (h : B →+ D) (k : C →+ D) : B × C →+ D :=
  h.comp (AddMonoidHom.fst B C) - k.comp (AddMonoidHom.snd B C)

/-- Connecting map delta(m) = (m, -m) for the P^1 Mayer-Vietoris sequence. -/
def p1Delta : ℤ →+ ℤ × ℤ where
  toFun m := (m, -m)
  map_zero' := Prod.ext rfl rfl
  map_add' a b := Prod.ext rfl (neg_add a b)

/-- Restriction map alpha(a, b) = (a + b, a + b) for P^1 = A^1 union A^1. -/
def p1Alpha : ℤ × ℤ →+ ℤ × ℤ where
  toFun p := (p.1 + p.2, p.1 + p.2)
  map_zero' := Prod.ext rfl rfl
  map_add' a b := Prod.ext (add_add_add_comm a.1 b.1 a.2 b.2) (add_add_add_comm a.1 b.1 a.2 b.2)

/-- Difference map beta(u, v) = u - v on K_0(A^1) x K_0(A^1) -> K_0(G_m). -/
def p1Beta : ℤ × ℤ →+ ℤ where
  toFun p := p.1 - p.2
  map_zero' := rfl
  map_add' a b := (sub_add_sub_comm a.1 a.2 b.1 b.2).symm

theorem main : (∀ (A B C D : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] (f : A →+ B) (g : A →+ C) (h : B →+ D) (k : C →+ D), h.comp f = k.comp g → (mvBeta h k).comp (mvAlpha f g) = 0 ∧ (Function.Injective (mvAlpha f g) ∧ (mvAlpha f g).range = (mvBeta h k).ker → Nonempty (A ≃+ (mvBeta h k).ker))) ∧ (∀ (k : Type u) [Field k] (K1 K0UV K0U K0V K0cap : Type u) [AddCommGroup K1] [Module k K1] [FiniteDimensional k K1] [AddCommGroup K0UV] [Module k K0UV] [FiniteDimensional k K0UV] [AddCommGroup K0U] [Module k K0U] [FiniteDimensional k K0U] [AddCommGroup K0V] [Module k K0V] [FiniteDimensional k K0V] [AddCommGroup K0cap] [Module k K0cap] [FiniteDimensional k K0cap] (δ : K1 →ₗ[k] K0UV) (α : K0UV →ₗ[k] K0U × K0V) (β : K0U × K0V →ₗ[k] K0cap), Function.Injective δ → δ.range = α.ker → α.range = β.ker → Function.Surjective β → Module.finrank k K0UV + Module.finrank k K0cap = Module.finrank k K1 + Module.finrank k K0U + Module.finrank k K0V) ∧ (Function.Injective p1Delta ∧ p1Delta.range = p1Alpha.ker ∧ p1Alpha.range = p1Beta.ker ∧ Function.Surjective p1Beta ∧ ¬ Function.Injective p1Alpha) := by sorry

end OMA.S_mo_202441
