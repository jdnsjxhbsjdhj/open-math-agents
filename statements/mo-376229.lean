import Mathlib

/-!
# Local acyclicity for l-adic sheaves without finiteness

Source: https://mathoverflow.net/questions/376229

The definition of local acyclicity asks that S_y -> RGamma(Y_{y,t}, S) be an isomorphism, where
Y_{y,t} is a geometric fibre of a map of strict henselizations. The post asks what RGamma means
for a Z_l-sheaf S on a scheme that is so far from finite type, since the groups with coefficients
mod l need not be finite. The usual answer is the derived limit of RGamma(Y_{y,t}, S mod l^n).
This file checks that the answer behaves well with no finiteness assumption.

* EllSystem l: a tower ... -> M 2 -> M 1 -> M 0 = 0 in which M n is killed by l^n and flat over
  Z/l^n, and M (n+1) -> M n is surjective with kernel l^n M (n+1). No finiteness is assumed.
* EllSystem.lim: the inverse limit of the tower.
* EllComplex l: a complex, indexed by all integers, of such towers. Think of the cone of
  S_y -> RGamma(Y_{y,t}, S), represented by flat modules at each level n. Since the transition maps
  are surjective, the derived limit is the limit complex, taken degree by degree.

main states, for every prime l:
1. the limit L of a tower is l-torsion free and l-adically complete, L -> M n is surjective, and its
   kernel is l^n L. So L recovers each M n as L / l^n;
2. for a complex of towers, the limit complex is exact if and only if the complex mod l is exact,
   if and only if the complexes mod l^n are exact for all n. So acyclicity for Z_l-coefficients
   defined by the derived limit is the same as acyclicity mod l in the sense of Deligne;
3. after inverting l this fails: there is a complex whose limit is exact up to powers of l while
   the complex mod l is not exact. So for Q_l-sheaves the condition is weaker than the condition
   mod l on a chosen lattice.

Scope: homological algebra for the first question of the post. Etale sheaves, strict
henselizations and the representation of RGamma by such towers are not formalized, and the second
question (the equivalence with the projection formula map B.1) is not treated.
-/

namespace OMA.S_mo_376229

/-- A tower of flat Z/l^n-modules M n with M (n+1) / l^n = M n. -/
structure EllSystem (l : ℕ) where
  M : ℕ → Type
  [grp : ∀ n, AddCommGroup (M n)]
  π : ∀ n, M (n + 1) →+ M n
  surj : ∀ n, Function.Surjective (π n)
  ker : ∀ n x, π n x = 0 → ∃ y, x = l ^ n • y
  killed : ∀ n (x : M n), l ^ n • x = 0
  flat : ∀ n (x : M (n + 1)), l • x = 0 → ∃ y, x = l ^ n • y

instance {l : ℕ} (S : EllSystem l) (n : ℕ) : AddCommGroup (S.M n) := S.grp n

/-- The inverse limit of a tower. -/
def EllSystem.lim {l : ℕ} (S : EllSystem l) : AddSubgroup (∀ n, S.M n) where
  carrier := {x | ∀ n, S.π n (x (n + 1)) = x n}
  zero_mem' := fun n => map_zero _
  add_mem' := fun ha hb n => by simp only [Pi.add_apply, map_add, ha n, hb n]
  neg_mem' := fun ha n => by simp only [Pi.neg_apply, map_neg, ha n]

/-- A complex of towers. -/
structure EllComplex (l : ℕ) where
  K : ℤ → EllSystem l
  d : ∀ i n, (K i).M n →+ (K (i + 1)).M n
  comm : ∀ i n x, (K (i + 1)).π n (d i (n + 1) x) = d i n ((K i).π n x)
  sq : ∀ i n x, d (i + 1) n (d i n x) = 0

/-- Exactness of the complex at level n, that is mod l^n. -/
def EllComplex.ExactAtLevel {l : ℕ} (C : EllComplex l) (n : ℕ) : Prop :=
  ∀ i (x : (C.K (i + 1)).M n), C.d (i + 1) n x = 0 → ∃ y, C.d i n y = x

/-- Exactness of the limit complex. -/
def EllComplex.LimExact {l : ℕ} (C : EllComplex l) : Prop :=
  ∀ i, ∀ x ∈ (C.K (i + 1)).lim, (∀ n, C.d (i + 1) n (x n) = 0) →
    ∃ y ∈ (C.K i).lim, ∀ n, C.d i n (y n) = x n

/-- Exactness of the limit complex after inverting l. -/
def EllComplex.LimExactRational {l : ℕ} (C : EllComplex l) : Prop :=
  ∀ i, ∀ x ∈ (C.K (i + 1)).lim, (∀ n, C.d (i + 1) n (x n) = 0) →
    ∃ m : ℕ, ∃ y ∈ (C.K i).lim, ∀ n, C.d i n (y n) = l ^ m • x n

theorem main : ∀ l : ℕ, l.Prime →
    (∀ S : EllSystem l, (∀ x : S.lim, l • x = 0 → x = 0) ∧
      IsAdicComplete (Ideal.span {(l : ℤ)}) S.lim ∧
      ∀ n, (∀ m : S.M n, ∃ x : S.lim, x.1 n = m) ∧
        ∀ x : S.lim, x.1 n = 0 ↔ ∃ y : S.lim, x = l ^ n • y) ∧
    (∀ C : EllComplex l, (C.LimExact ↔ C.ExactAtLevel 1) ∧
      (C.LimExact ↔ ∀ n, C.ExactAtLevel n)) ∧
    ∃ C : EllComplex l, C.LimExactRational ∧ ¬ C.ExactAtLevel 1 := by
  sorry

end OMA.S_mo_376229
