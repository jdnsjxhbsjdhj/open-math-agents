import Mathlib

/-!
# Splitting field criterion, periodic syzygies over K[x]/(x^p), and Hom invariants in KG-modules

Source: https://mathoverflow.net/questions/429460
Credit: @Kay0k1

Given a finite field K = F_q of characteristic p and a finite group G, the post asks about three
fundamental computations for KG-modules (originally framed in GAP):
1. Finding a finite field extension L / K splitting KG and all simple LG-modules.
2. Computing the n-th syzygies Omega^n(S) of simple LG-modules.
3. Computing Hom_{LG}(M, N) between two LG-modules.

We prove the exact algebraic core behind each of the three tasks:
1. Splitting-field exponent criterion: for a prime power q >= 2 and a positive integer e with
   gcd(q, e) = 1, the finite field F_{q^m} has multiplicative group order q^m - 1 divisible by e
   whenever m is a positive multiple of the multiplicative order of q modulo e (and in particular,
   for m = orderOf (q : ZMod e), e divides q^m - 1). By Brauer's theorem, adjoining all e'-th roots
   of unity (where e' is the p'-part of exp(G)) yields a splitting field for KG.
2. Periodic syzygies of the simple module over the cyclic group algebra K[C_p] ≅ K[x]/(x^p) in
   characteristic p >= 2: on the truncated polynomial ring R = K[x]/(x^p), the multiplication maps
   mu_x (multiplication by x) and mu_{x^{p-1}} (multiplication by x^{p-1}) form an exact 2-periodic
   sequence ker(mu_x) = range(mu_{x^{p-1}}) and ker(mu_{x^{p-1}}) = range(mu_x), showing that
   the minimal free resolution of the simple module K = R/(x) is periodic with every syzygy
   1-dimensional (in the sense of ker(mu_x) and ker(mu_{x^{p-1}}) being exact complements).
3. Linear-algebra characterization of Hom_{KG}(M, N): for any ring K, group G, and K[G]-modules
   M and N (represented by K-linear actions rhoM and rhoN), a K-linear map f : M ->ₗ[K] N is
   G-equivariant if and only if f lies in the intersection over g : G of the kernels of the
   K-linear commutator operators f ↦ f ∘ rhoM(g) - rhoN(g) ∘ f.

Scope: exact algebraic theorems underlying all three computational tasks (splitting field root-of-
unity criterion, 2-periodic exact resolution of K over K[x]/(x^p), and kernel characterization of
Hom_{KG}). Does not write or verify GAP program code or prove Brauer's splitting field theorem.
-/

namespace OMA.S_mo_429460

open Polynomial

theorem main :
    -- (1) Splitting-field criterion: e divides q^m - 1 when m = orderOf (q : ZMod e)
    (∀ (q e : ℕ), 2 ≤ q → 1 ≤ e → Nat.Coprime q e →
      let m := orderOf (q : ZMod e)
      1 ≤ m ∧ e ∣ (q ^ m - 1)) ∧
    -- (2) Exact 2-periodic resolution on R = K[x] / (x^p) for p >= 2
    (∀ (K : Type) [Field K] (p : ℕ), 2 ≤ p →
      let R := K[X] ⧸ Ideal.span {(X : K[X]) ^ p}
      let xbar : R := Ideal.Quotient.mk _ X
      let mulX : R →ₗ[K] R := LinearMap.mulLeft K xbar
      let mulXp : R →ₗ[K] R := LinearMap.mulLeft K (xbar ^ (p - 1))
      LinearMap.ker mulX = LinearMap.range mulXp ∧
      LinearMap.ker mulXp = LinearMap.range mulX) ∧
    -- (3) Hom_{KG}(M, N) as an intersection of kernels of commutator operators
    (∀ (K G M N : Type) [CommRing K] [Group G]
      [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
      (ρM : G →* (M →ₗ[K] M)) (ρN : G →* (N →ₗ[K] N))
      (f : M →ₗ[K] N),
      (∀ g : G, ∀ v : M, f (ρM g v) = ρN g (f v)) ↔
      ∀ g : G, f ∈ LinearMap.ker
        ({ toFun := fun h : M →ₗ[K] N => h.comp (ρM g) - (ρN g).comp h
           map_add' := fun h1 h2 => by ext v; simp [sub_eq_add_neg]; abel
           map_smul' := fun c h => by ext v; simp [smul_sub] } :
          (M →ₗ[K] N) →ₗ[K] (M →ₗ[K] N))) := by
  sorry

end OMA.S_mo_429460
