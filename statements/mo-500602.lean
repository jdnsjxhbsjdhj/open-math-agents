import Mathlib

namespace OMA.S_mo_500602

def IsDualPair {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (ev : N →ₗ[R] M →ₗ[R] R) {n : ℕ} (m : Fin n → M) (w : Fin n → N) : Prop :=
  (∀ x : M, ∑ i, ev (w i) x • m i = x) ∧ (∀ y : N, ∑ i, ev y (m i) • w i = y)

theorem main :
    (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M],
      (∃ (N : Type) (_ : AddCommGroup N) (_ : Module R N) (ev : N →ₗ[R] M →ₗ[R] R) (n : ℕ)
        (m : Fin n → M) (w : Fin n → N), IsDualPair ev m w) ↔ Module.Finite R M ∧ Module.Projective R M) ∧
    (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      (ev : N →ₗ[R] M →ₗ[R] R) (n : ℕ) (m : Fin n → M) (w : Fin n → N),
      IsDualPair ev m w → Function.Bijective ev) ∧
    (∀ (R M N N' : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
      [AddCommGroup N'] [Module R N'] (ev : N →ₗ[R] M →ₗ[R] R) (ev' : N' →ₗ[R] M →ₗ[R] R)
      (n n' : ℕ) (m : Fin n → M) (w : Fin n → N) (m' : Fin n' → M) (w' : Fin n' → N'),
      IsDualPair ev m w → IsDualPair ev' m' w' → ∑ i, ev (w i) (m i) = ∑ j, ev' (w' j) (m' j)) ∧
    (∀ (K M N : Type) [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
      (ev : N →ₗ[K] M →ₗ[K] K) (n : ℕ) (m : Fin n → M) (w : Fin n → N),
      IsDualPair ev m w → ∑ i, ev (w i) (m i) = (Module.finrank K M : K)) ∧
    (∀ (K : Type) [Field K], ¬ ∃ (N : Type) (_ : AddCommGroup N) (_ : Module K N)
      (ev : N →ₗ[K] Polynomial K →ₗ[K] K) (n : ℕ) (m : Fin n → Polynomial K) (w : Fin n → N),
      IsDualPair ev m w) := by
  sorry

end OMA.S_mo_500602
