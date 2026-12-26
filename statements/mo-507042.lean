import Mathlib

/- Algebraic core of the q-de Rham prism and global q-integers underlying
q-de Rham, prismatic, and Habiro cohomology (mo-507042).
In the q-de Rham prism (Z_p[[q-1]], ([p]_q)), the distinguished generator is
the q-integer [p]_q = sum_{i=0}^{p-1} q^i = (q^p - 1)/(q - 1).
Over Z[q], define qInt n = sum_{i in range n} X^i.
We prove:
1. (Defining relation) (X - 1) * qInt n = X^n - 1 for all n in N.
2. (Classical de Rham limit) Evaluating at q = 1 gives eval 1 (qInt n) = n.
3. (Cyclotomic / composition identity) For all m, n in N,
   qInt (m * n) = qInt m * (qInt n).comp (X ^ m).
4. (Frobenius lift / delta-ring property) For every prime p and every
   polynomial f in Z[q], f.comp (X ^ p) - f ^ p is divisible by C p in Z[q]
   (so the q-Frobenius lift phi(q) = q^p defines a delta-ring structure on Z[q]).
5. (Distinguishedness in the q-de Rham prism) For every prime p, in ZMod p[q]:
   (qInt p).map (Int.castRingHom (ZMod p)) = (X - 1)^(p - 1).
   Equivalently, qInt p - (X - 1)^(p - 1) is divisible by C p in Z[q].
Does not formalize formal completion Z_p[[q-1]], prismatic cohomology, or
analytic Habiro cohomology. -/
namespace OMA.S_mo_507042

/-- The q-integer [n]_q = 1 + q + ... + q^{n-1} in Z[q]. -/
noncomputable def qInt (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range n, Polynomial.X ^ i

theorem main :
    (∀ n : ℕ, (Polynomial.X - 1) * qInt n = Polynomial.X ^ n - 1) ∧
    (∀ n : ℕ, (qInt n).eval 1 = (n : ℤ)) ∧
    (∀ m n : ℕ, qInt (m * n) = qInt m * (qInt n).comp (Polynomial.X ^ m)) ∧
    (∀ (p : ℕ) (_ : Nat.Prime p) (f : Polynomial ℤ),
      Polynomial.C (p : ℤ) ∣ f.comp (Polynomial.X ^ p) - f ^ p) ∧
    (∀ (p : ℕ) (_ : Nat.Prime p),
      (qInt p).map (Int.castRingHom (ZMod p)) = (Polynomial.X - 1) ^ (p - 1)) := by
  sorry

end OMA.S_mo_507042
