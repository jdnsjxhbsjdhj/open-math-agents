import Mathlib

namespace OMA.S_mo_510414

/-!
# Mapping class group fixed sets Fix(f), Fix^+(f) on the curve complex and pseudo-Anosov emptiness

Source: https://mathoverflow.net/q/510414 (question body considers the action of Mod(S) on the
curve complex C(S), compares Fix(f) with the orientation-preserving fixed set Fix^+(f), and
recalls that Fix(f) = empty for pseudo-Anosov mapping classes).

Formalized here are the exact group-action, orientation-character, conjugacy, and metric
positive-translation-length identities:
(1) exact inclusion Fix^+(f) subset Fix(f), conjugacy equivariance Fix(g f g^{-1}) = g . Fix(f),
    and subgroup closure of stabilizers Stab(alpha) = {f : f . alpha = alpha};
(2) exact index-<=2 orientation-preserving subgroup property: given an orientation homomorphism
    sgn : Stab(alpha) ->* ZUnits = {1, -1}, its kernel Stab^+(alpha) is normal, every square
    f^2 lies in Stab^+(alpha) (so alpha in Fix(f) implies alpha in Fix^+(f^2)!), and the index
    [Stab(alpha) : Stab^+(alpha)] divides 2 (hence <= 2!);
(3) exact Fix(f) = empty criterion for positive asymptotic translation length (modeling
    pseudo-Anosov action on the curve complex C(S)): if f is an isometry of a metric space (X, d)
    satisfying c * n <= d(x, f^n x) for some c > 0 and all n >= 1 (for some basepoint x), then
    Fix(f) = empty (and moreover Fix(f^m) = empty for every m >= 1!).

Not formalized: Masur-Minsky hyperbolicity of the curve complex or classification of periodic /
reducible mapping classes with infinite-diameter Fix(f).

Credit: @yhay81
-/

universe u v

theorem main : (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (f g : G), {x : X | (g * f * g⁻¹) • x = x} = (fun y => g • y) '' {x : X | f • x = x}) ∧ (∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] (x : X), (1 : G) • x = x ∧ ∀ a b : G, a • x = x → b • x = x → (a * b) • x = x ∧ a⁻¹ • x = x) ∧ (∀ (G : Type u) [Group G] (sgn : G →* ℤˣ), sgn.ker.Normal ∧ (∀ f : G, f ^ 2 ∈ sgn.ker) ∧ sgn.ker.index ∣ 2) ∧ (∀ (X : Type u) [PseudoMetricSpace X] (f : X → X) (x₀ : X) (c : ℝ), (∀ x y, dist (f x) (f y) = dist x y) → 0 < c → (∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ≤ dist x₀ (f^[n] x₀)) → ∀ m : ℕ, 1 ≤ m → ∀ x : X, f^[m] x ≠ x) := by sorry

end OMA.S_mo_510414
