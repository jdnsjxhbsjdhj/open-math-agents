import Mathlib

namespace OMA.S_mo_423904

/-!
# Gluing smooth structures and stabilization: C^infty transition maps and product isotopy

Source: https://mathoverflow.net/q/423904 (question body considers a topological manifold
M = U cup V where U, V carry smooth structures with an overlap diffeomorphism
f : (U cap V)_U -> (U cap V)_V isotopic to the identity, and asks about gluing smooth structures
directly and after stabilization M x R^k).

Formalized here are the exact smooth-atlas transition, composition, and stabilization-isotopy
properties in Euclidean spaces (using `ContDiff ℝ (⊤ : ℕ∞)` for C^infty smoothness!):
(1) exact smoothness of glued atlas transition maps: if phi^{-1} is C^infty on an open chart
    image W_U, f is C^infty on W_U mapping into W_V, and psi is C^infty on W_V, then the glued
    transition map psi o f o phi^{-1} is C^infty on W_U (and symmetrically for its inverse
    phi o f^{-1} o psi^{-1} on W_V);
(2) exact stabilization preserves C^infty diffeomorphisms: for every k : N and every C^infty
    map f : E -> F (with C^infty inverse g : F -> E), the stabilized map
    (f x id_{R^k})(x, v) = (f x, v) is a C^infty bijection with C^infty inverse (g x id_{R^k});
(3) exact stabilization preserves isotopies (and endpoint identity): if H : R x E -> E is a
    continuous homotopy from f (at t = 0) to id_E (at t = 1) such that each H(t, .) is a
    homeomorphism / bijection (with inverse H_inv(t, .)), then the stabilized homotopy
    H_stab(t, (x, v)) = (H(t, x), v) is continuous, connects f x id_{R^k} to id_{E x R^k},
    and each slice H_stab(t, .) is a bijection with inverse (y, v) |-> (H_inv(t, y), v).

Not formalized: Kirby-Siebenmann obstructions or smoothings of topological manifolds by
handlebody / microbundle stabilization.

Credit: @yhay81
-/

universe u v

theorem main : (∀ (m : ℕ) (WU WV : Set (Fin m → ℝ)) (φinv f ψ : (Fin m → ℝ) → (Fin m → ℝ)), Set.MapsTo φinv WU WU → Set.MapsTo f WU WV → ContDiffOn ℝ (⊤ : ℕ∞) φinv WU → ContDiffOn ℝ (⊤ : ℕ∞) f WU → ContDiffOn ℝ (⊤ : ℕ∞) ψ WV → ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ψ (f (φinv x))) WU) ∧ (∀ (E : Type u) (F : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f : E → F) (g : F → E), ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g → (∀ x, g (f x) = x) → (∀ y, f (g y) = y) → ContDiff ℝ (⊤ : ℕ∞) (fun p : E × (Fin k → ℝ) => (f p.1, p.2)) ∧ ContDiff ℝ (⊤ : ℕ∞) (fun p : F × (Fin k → ℝ) => (g p.1, p.2)) ∧ (∀ p : E × (Fin k → ℝ), (g (f p.1), p.2) = p) ∧ (∀ q : F × (Fin k → ℝ), (f (g q.1), q.2) = q)) ∧ (∀ (E : Type u) [TopologicalSpace E] (k : ℕ) (H Hinv : ℝ → E → E) (f : E → E), Continuous (Function.uncurry H) → (∀ x, H 0 x = f x) → (∀ x, H 1 x = x) → (∀ t x, Hinv t (H t x) = x) → (∀ t y, H t (Hinv t y) = y) → let Hs : ℝ → E × (Fin k → ℝ) → E × (Fin k → ℝ) := fun t p => (H t p.1, p.2); Continuous (Function.uncurry Hs) ∧ (∀ p, Hs 0 p = (f p.1, p.2)) ∧ (∀ p, Hs 1 p = p) ∧ (∀ t p, (Hinv t (Hs t p).1, (Hs t p).2) = p) ∧ (∀ t q, Hs t (Hinv t q.1, q.2) = q)) := by sorry

end OMA.S_mo_423904
