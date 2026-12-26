import Mathlib

/-!
# The noncommutative projective line of Drinfeld as a twisted Proj

Source: https://mathoverflow.net/questions/104842

In the work of Laumon, Rapoport and Stuhler, following Drinfeld, the noncommutative projective
line over a field K with an automorphism s is obtained by gluing the skew polynomial rings
K{tau} and K{1/tau}, where tau a = s(a) tau, along the skew Laurent ring K{tau, 1/tau}.
The question is whether this fits a mainstream theory of noncommutative algebraic geometry.
The statement supplies the computation behind the answer: it is Proj, in the sense of Artin and
Zhang, of the skew polynomial ring in two variables generated in degree one.

The skew Laurent ring is the skew monoid algebra of the integers over K; the automorphism is
the action of the generator. The line bundle O(n) is given by the two chart modules
M0 (support in degrees at least 0) and Minf n (support in degrees at most n), and its
cohomology is the two-chart Cech cohomology. main states

1. the commutation rule tau a = s(a) tau, and that Minf n is Minf 0 times tau^n; the charts
   M0 and Minf 0 contain 1 and are closed under multiplication;
2. dim H^0(O(n)) = max(n+1, 0) and dim H^1(O(n)) = max(-n-1, 0) over K, so the
   Euler characteristic is n+1 as for the commutative projective line;
3. H^0(O(m)) H^0(O(n)) lies in H^0(O(m+n)), H^0(O(1)) = K + K tau, and for n at least 0 every
   element of H^0(O(n+1)) is a sum f + g tau with f, g in H^0(O(n)): the graded ring of all
   sections is generated in degree one, by the sections 1 and tau of O(1);
4. the two charts are recovered as degree zero localizations of that graded ring at the two
   sections: M0 is the union of the H^0(O(n)), and Minf 0 is the union of H^0(O(n)) tau^(-n).

Scope: the automorphism is arbitrary (the case of the original paper is a Frobenius
automorphism of a perfect field). The equivalence of abelian categories between glued modules
and the Artin-Zhang quotient category qgr is not formalized, only the coordinate ring, chart
and cohomology data on which it rests.
-/

namespace OMA.S_mo_104842

/-- The integers, written multiplicatively, whose generator acts by the automorphism. -/
abbrev Z := Multiplicative ℤ

/-- The skew Laurent polynomial ring K{tau, 1/tau}. -/
abbrev Laurent (K : Type) [Field K] [MulSemiringAction Z K] : Type := SkewMonoidAlgebra K Z

/-- The element tau^n. -/
noncomputable def tau (K : Type) [Field K] [MulSemiringAction Z K] (n : ℤ) : Laurent K :=
  SkewMonoidAlgebra.single (Multiplicative.ofAdd n) 1

/-- The constant a, in degree zero. -/
noncomputable def const {K : Type} [Field K] [MulSemiringAction Z K] (a : K) : Laurent K :=
  SkewMonoidAlgebra.single 1 a

/-- Elements supported in a given set of degrees. -/
noncomputable def supp (K : Type) [Field K] [MulSemiringAction Z K] (S : Set ℤ) : Submodule K (Laurent K) where
  carrier := {x | ∀ n : ℤ, n ∉ S → x.coeff (Multiplicative.ofAdd n) = 0}
  zero_mem' := by intro n _; simp
  add_mem' := by intro x y hx hy n hn; simp [hx n hn, hy n hn]
  smul_mem' := by intro c x hx n hn; simp [hx n hn]

/-- The chart module on K{tau}; as a ring this is the skew polynomial ring K{tau}. -/
noncomputable def M0 (K : Type) [Field K] [MulSemiringAction Z K] : Submodule K (Laurent K) :=
  supp K {i | 0 ≤ i}

/-- The chart module of O(n) on K{1/tau}. -/
noncomputable def Minf (K : Type) [Field K] [MulSemiringAction Z K] (n : ℤ) : Submodule K (Laurent K) :=
  supp K {i | i ≤ n}

/-- Global sections of O(n): the kernel of the Cech differential. -/
noncomputable def H0 (K : Type) [Field K] [MulSemiringAction Z K] (n : ℤ) : Submodule K (Laurent K) :=
  M0 K ⊓ Minf K n

/-- First cohomology of O(n): the cokernel of the Cech differential. -/
abbrev H1 (K : Type) [Field K] [MulSemiringAction Z K] (n : ℤ) : Type :=
  Laurent K ⧸ (M0 K ⊔ Minf K n)

theorem main : ∀ (K : Type) [Field K] [MulSemiringAction Z K],
    ((∀ a : K, tau K 1 * const a = const (Multiplicative.ofAdd (1 : ℤ) • a) * tau K 1) ∧
      (∀ m n : ℤ, tau K m * tau K n = tau K (m + n)) ∧ tau K 0 = 1 ∧
      (∀ (n : ℤ) (x : Laurent K), x ∈ Minf K n ↔ ∃ y ∈ Minf K 0, x = y * tau K n) ∧
      (1 ∈ M0 K ∧ ∀ x ∈ M0 K, ∀ y ∈ M0 K, x * y ∈ M0 K) ∧
      (1 ∈ Minf K 0 ∧ ∀ x ∈ Minf K 0, ∀ y ∈ Minf K 0, x * y ∈ Minf K 0)) ∧
    ((∀ n : ℤ, Module.finrank K (H0 K n) = (n + 1).toNat ∧ Module.Finite K (H0 K n)) ∧
      (∀ n : ℤ, Module.finrank K (H1 K n) = (-n - 1).toNat ∧ Module.Finite K (H1 K n)) ∧
      (∀ n : ℤ, (Module.finrank K (H0 K n) : ℤ) - Module.finrank K (H1 K n) = n + 1)) ∧
    ((∀ m n : ℤ, ∀ x ∈ H0 K m, ∀ y ∈ H0 K n, x * y ∈ H0 K (m + n)) ∧
      (∀ x : Laurent K, x ∈ H0 K 1 ↔ ∃ a b : K, x = const a + const b * tau K 1) ∧
      (∀ n : ℤ, 0 ≤ n → ∀ x : Laurent K, x ∈ H0 K (n + 1) ↔
        ∃ f ∈ H0 K n, ∃ g ∈ H0 K n, x = f + g * tau K 1)) ∧
    ((∀ x : Laurent K, x ∈ M0 K ↔ ∃ n : ℕ, x ∈ H0 K n) ∧
      (∀ x : Laurent K, x ∈ Minf K 0 ↔ ∃ n : ℕ, ∃ y ∈ H0 K n, x = y * tau K (-n))) := by
  sorry

end OMA.S_mo_104842
