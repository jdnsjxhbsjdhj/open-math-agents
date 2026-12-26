import Mathlib

/-!
# No injective objects for dimension shifting among finite-dimensional Galois-type representations

Source: https://mathoverflow.net/questions/250592

The post asks whether the conjectured surjectivity onto H^1_g could be deduced from the Tate conjecture
if one had enough injective Galois representations to dimension-shift between Ext^0 and Ext^1.
This file proves the obstruction: let G be a group, K a field of characteristic zero (for example Q_l),
and psi a nonzero additive character of G with values in K (for G = G_k such characters exist, for instance
the logarithm of the cyclotomic character, or, for k finitely generated over F_p, the composition of the
restriction to the constant field extension with Zhat to Z_l, which is unramified everywhere).
1. For every finite-dimensional representation M of G, the extension E of M by M on M x M with
   g (x, y) = (g x + psi g g y, g y) has no equivariant retraction E to M unless M = 0
   (a trace argument).
2. Consequently a finite-dimensional representation that is injective in the category of
   finite-dimensional representations of G over K is zero.
-/

namespace OMA.S_mo_250592

theorem main :
    (∀ (G K M : Type) [Group G] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
      [FiniteDimensional K M] (ρ : G →* (M →ₗ[K] M)) (ψ : Additive G →+ K), ψ ≠ 0 →
      ∀ r : M × M →ₗ[K] M, (∀ x, r (x, 0) = x) →
        (∀ (g : G) (x y : M), r (ρ g x + ψ (Additive.ofMul g) • ρ g y, ρ g y) = ρ g (r (x, y))) →
        Subsingleton M) ∧
    (∀ (G K M : Type) [Group G] [Field K] [CharZero K] [AddCommGroup M] [Module K M]
      [FiniteDimensional K M] (ρ : G →* (M →ₗ[K] M)) (ψ : Additive G →+ K), ψ ≠ 0 →
      (∀ (A B : Type) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
        [AddCommGroup B] [Module K B] [FiniteDimensional K B]
        (σ : G →* (A →ₗ[K] A)) (τ : G →* (B →ₗ[K] B)) (f : A →ₗ[K] B),
        Function.Injective f → (∀ g a, f (σ g a) = τ g (f a)) →
        ∀ u : A →ₗ[K] M, (∀ g a, u (σ g a) = ρ g (u a)) →
          ∃ h : B →ₗ[K] M, (∀ g b, h (τ g b) = ρ g (h b)) ∧ ∀ a, h (f a) = u a) →
      Subsingleton M) := by
  sorry

end OMA.S_mo_250592
