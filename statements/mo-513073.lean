import Mathlib

namespace OMA.S_mo_513073

/-!
On the absence of L-packets in geometric Langlands (MathOverflow 513073).

Faergeman and Raskin explain the absence of L-packets in geometric Langlands
by showing that an enhanced Whittaker coefficient functor, encoding all
Whittaker coefficients together with the reciprocity laws between them, is
conservative: a cuspidal sheaf with vanishing Whittaker coefficients is zero.

We formalize the linear-algebraic core of this conservativity and reciprocity
picture over a commutative ring k:
1. Conservativity equivalence: for a family of coefficient maps
   W : (i : I) -> M ->ₗ[k] N i, the enhanced product map
   W_enh = LinearMap.pi W : M ->ₗ[k] (∀ i, N i) has trivial kernel if and only
   if the intersection of the individual kernels is bottom (i.e., vanishing of
   all Whittaker coefficients implies m = 0).
2. Reciprocity-locus embedding: if a family of reciprocity relations
   R : (α : A) -> (∀ i, N i) ->ₗ[k] Q α holds on the image of W_enh
   (R α (W_enh m) = 0 for all m, α), and W_enh is conservative, then W_enh
   gives an injective linear map from M into the reciprocity equalizer
   subspace ⨅ α, ker (R α).
3. Non-triviality witness: for M = k × k over any nontrivial commutative ring
   k, the three coefficient maps W₀ = fst, W₁ = snd, W₂ = fst + snd satisfy the
   linear reciprocity law W₀ m + W₁ m - W₂ m = 0; no single W_i is conservative
   (each has nonzero kernel), yet the enhanced functor (W₀, W₁, W₂) is
   conservative.

Scope caveat: this formalizes the linear-algebraic conservativity and
reciprocity-equalizer mechanism rather than D-modules on Bun_G, categorical
Whittaker models, or arithmetic L-packets.
-/

def coeffFamily (k : Type) [CommRing k] : Fin 3 → (k × k →ₗ[k] k)
  | 0 => LinearMap.fst k k k
  | 1 => LinearMap.snd k k k
  | 2 => LinearMap.fst k k k + LinearMap.snd k k k

theorem main :
    (∀ (k M I : Type) [CommRing k] [AddCommGroup M] [Module k M]
      (N : I → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
      (W : ∀ i, M →ₗ[k] N i),
      LinearMap.ker (LinearMap.pi W) = ⊥ ↔ ⨅ i, LinearMap.ker (W i) = ⊥) ∧
    (∀ (k M I A : Type) [CommRing k] [AddCommGroup M] [Module k M]
      (N : I → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module k (N i)]
      (Q : A → Type) [∀ α, AddCommGroup (Q α)] [∀ α, Module k (Q α)]
      (W : ∀ i, M →ₗ[k] N i) (R : ∀ α, (∀ i, N i) →ₗ[k] Q α),
      LinearMap.ker (LinearMap.pi W) = ⊥ →
      (∀ α m, R α (LinearMap.pi W m) = 0) →
      ∃ e : M →ₗ[k] ↥(⨅ α, LinearMap.ker (R α)), Function.Injective e) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k],
      (∀ m : k × k,
        coeffFamily k 0 m + coeffFamily k 1 m - coeffFamily k 2 m = 0) ∧
      (∀ i : Fin 3, LinearMap.ker (coeffFamily k i) ≠ ⊥) ∧
      LinearMap.ker (LinearMap.pi (coeffFamily k)) = ⊥) := by
  sorry

end OMA.S_mo_513073
