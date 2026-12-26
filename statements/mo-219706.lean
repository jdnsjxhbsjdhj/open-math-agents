import Mathlib

/- Codimension one embedding of parallelizable manifolds, obstruction side and positive side. The three quaternion fields form an orthonormal tangent frame on the three sphere which is odd, hence descends to real projective three space. A finite cyclic group of order above one is never a direct square, which is the algebraic condition violated by the first homology of real projective three space in the Hantzsche theorem. Spinning a set in the open half space around a circle is injective, the inductive step for embedding tori in codimension one. The Hantzsche result itself, smoothness of the quotient and Hirsch Smale immersion theory are not formalized. -/
namespace OMA.S_mo_219706

def frame (x : Fin 4 → ℝ) : Fin 3 → Fin 4 → ℝ :=
  ![![-x 1, x 0, x 3, -x 2], ![-x 2, -x 3, x 0, x 1], ![-x 3, x 2, -x 1, x 0]]

theorem main :
    (∀ x : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 →
      (∀ a, ∑ i, frame x a i * x i = 0) ∧
      (∀ a b, ∑ i, frame x a i * frame x b i = if a = b then 1 else 0) ∧
      (∀ a, frame (-x) a = -frame x a)) ∧
    (∀ p : ℕ, 1 < p → ∀ (G : Type) [AddCommGroup G], IsEmpty (ZMod p ≃+ G × G)) ∧
    (∀ m : ℕ, Function.Injective
      (fun q : {q : (Fin m → ℝ) × ℝ × ℝ × ℝ // 0 < q.2.1 ∧ q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1} =>
        (q.1.1, q.1.2.1 * q.1.2.2.1, q.1.2.1 * q.1.2.2.2))) := by
  sorry

end OMA.S_mo_219706
