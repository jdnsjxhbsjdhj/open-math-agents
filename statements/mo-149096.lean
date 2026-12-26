import Mathlib

/-!
# Kojman's variants of Shelah's Weak Hypothesis and the pp version

Source: https://mathoverflow.net/questions/149096
Credit: @Kay0k1

SWH n (Kojman, Splitting families of sets in ZFC) says: there are no infinite nu and rho with
beth_n(nu) < rho < beth_omega(nu) and a family of rho^+ subsets of rho, each of size rho, with pairwise
intersections of size less than nu.  PPH mu says: for every infinite cardinal kappa, at most mu singular
cardinals lambda < kappa satisfy pp(lambda) >= kappa.  For mu = aleph_0 this is the usual form of SWH.
The post asks whether SWH n, for a fixed n, is equivalent to PPH mu for some mu.

The theorem locates both statements in cardinal arithmetic.
1. (ZFC) A family as in SWH n for nu < rho forces theta^nu > rho for some theta < rho.
2. (ZFC) SWH n implies SWH (n+1).
3. The Singular Cardinal Hypothesis implies SWH n for every n >= 1, and implies that for each infinite
   kappa at most one singular lambda < kappa with 2^cf(lambda) < lambda has pp(lambda) >= kappa.  So
   under SCH a failure of PPH mu can only come from singular lambda <= 2^cf(lambda).
4. GCH implies SWH n for every n and PPH mu for every mu >= 1; in particular the equivalence asked for
   holds under GCH, so ZFC (if consistent) does not refute it.
Scope: the equivalence is not decided in ZFC.

pp(lambda) is the supremum of the true cofinalities of products of cf(lambda) many distinct regular
cardinals below lambda, modulo a proper filter containing all the final segments of these cardinals.
-/

namespace OMA.S_mo_149096

open Cardinal Order

universe u

/-- The well-ordered set of ordinals below c. -/
abbrev T (c : Cardinal.{u}) : Type u := c.ord.ToType

/-- Iterated exponentials: beth n nu. -/
noncomputable def bethFrom (nu : Cardinal.{u}) : ℕ → Cardinal.{u}
  | 0 => nu
  | n + 1 => 2 ^ bethFrom nu n

/-- There are rho^+ subsets of rho of size rho with pairwise intersections of size below nu. -/
def Family (nu rho : Cardinal.{u}) : Prop :=
  ∃ A : T (succ rho) → Set (T rho), (∀ i, #(A i) = rho) ∧
    ∀ i j, i ≠ j → #(A i ∩ A j : Set (T rho)) < nu

/-- Kojman's hypothesis SWH_n. -/
def SWH (n : ℕ) : Prop :=
  ¬ ∃ nu rho : Cardinal.{u}, ℵ₀ ≤ nu ∧ ℵ₀ ≤ rho ∧ bethFrom nu n < rho ∧ rho < (⨆ m, bethFrom nu m) ∧
    Family nu rho

/-- The product of the cardinals c j modulo the filter F has true cofinality t. -/
def HasTcf {J : Type u} (c : J → Cardinal.{u}) (F : Filter J) (t : Cardinal.{u}) : Prop :=
  t.IsRegular ∧ ∃ f : T t → ∀ j, T (c j), (∀ a b, a < b → ∀ᶠ j in F, f a j < f b j) ∧
    ∀ g : ∀ j, T (c j), ∃ a, ∀ᶠ j in F, g j < f a j

/-- The set of true cofinalities defining pp(l). -/
def ppSet (l : Cardinal.{u}) : Set Cardinal.{u} :=
  {t | ∃ (J : Type u) (c : J → Cardinal.{u}) (F : Filter J), #J = l.ord.cof ∧ Function.Injective c ∧
    (∀ j, (c j).IsRegular ∧ c j < l) ∧ F.NeBot ∧ (∀ m < l, ∀ᶠ j in F, m < c j) ∧ HasTcf c F t}

/-- Shelah's pseudopower. -/
noncomputable def pp (l : Cardinal.{u}) : Cardinal.{u} := sSup (ppSet l)

/-- For every infinite kappa, at most mu singular cardinals l below kappa have pp(l) at least kappa. -/
def PPH (mu : Cardinal.{u}) : Prop :=
  ∀ kappa : Cardinal.{u}, ℵ₀ ≤ kappa →
    #{l : Cardinal.{u} // l < kappa ∧ l.IsSingular ∧ kappa ≤ pp l} ≤ Cardinal.lift.{u + 1} mu

/-- The Singular Cardinal Hypothesis. -/
def SCH : Prop := ∀ l : Cardinal.{u}, l.IsSingular → 2 ^ l.ord.cof < l → l ^ l.ord.cof = succ l

/-- The Generalized Continuum Hypothesis. -/
def GCH : Prop := ∀ l : Cardinal.{u}, ℵ₀ ≤ l → 2 ^ l = succ l

theorem main :
    (∀ nu rho : Cardinal.{u}, ℵ₀ ≤ nu → nu < rho → Family nu rho → ∃ theta < rho, rho < theta ^ nu) ∧
    (∀ n, SWH.{u} n → SWH.{u} (n + 1)) ∧
    (SCH.{u} → (∀ n, 1 ≤ n → SWH.{u} n) ∧
      ∀ kappa : Cardinal.{u}, ℵ₀ ≤ kappa →
        {l : Cardinal.{u} | l < kappa ∧ l.IsSingular ∧ 2 ^ l.ord.cof < l ∧ kappa ≤ pp l}.Subsingleton) ∧
    (GCH.{u} → (∀ n, SWH.{u} n) ∧ (∀ mu : Cardinal.{u}, 1 ≤ mu → PPH mu) ∧
      ∀ (n : ℕ) (mu : Cardinal.{u}), 1 ≤ mu → (SWH.{u} n ↔ PPH mu)) := by
  sorry

end OMA.S_mo_149096
