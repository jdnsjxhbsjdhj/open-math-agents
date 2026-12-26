import Mathlib

/- Geometric models of the J homomorphism and maps from the unitary group to symmetric groups.
Proved here: every unitary matrix has a unitary k-th root; hence every group homomorphism from U(n)
to a finite group (in particular to any finite symmetric group) is trivial, so no permutation
representation model of U to the disjoint union of classifying spaces of symmetric groups exists at the
level of homomorphisms; and the point-set J homomorphism, U(n) acting on the one point compactification
of complex n space by homeomorphisms fixing the point at infinity and the origin, is a faithful and
jointly continuous action. No statement about group completion or stable homotopy is made. -/
namespace OMA.S_mo_270580

theorem main : ∀ n : ℕ,
    (∀ k : ℕ, 0 < k → ∀ u : Matrix.unitaryGroup (Fin n) ℂ,
        ∃ v : Matrix.unitaryGroup (Fin n) ℂ, v ^ k = u) ∧
    (∀ (m : ℕ) (f : Matrix.unitaryGroup (Fin n) ℂ →* Equiv.Perm (Fin m)), f = 1) ∧
    (∃ J : Matrix.unitaryGroup (Fin n) ℂ →
        (OnePoint (EuclideanSpace ℂ (Fin n)) ≃ₜ OnePoint (EuclideanSpace ℂ (Fin n))),
      (∀ a b x, J (a * b) x = J a (J b x)) ∧ Function.Injective J ∧
      (∀ a, J a OnePoint.infty = OnePoint.infty) ∧
      (∀ a (z : EuclideanSpace ℂ (Fin n)),
        J a (OnePoint.some z) = OnePoint.some (Matrix.toEuclideanLin a.val z)) ∧
      Continuous (fun p : Matrix.unitaryGroup (Fin n) ℂ × OnePoint (EuclideanSpace ℂ (Fin n)) =>
        J p.1 p.2)) := by
  sorry

end OMA.S_mo_270580
