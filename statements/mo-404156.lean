import Mathlib

/-!
# Base change of Hodge-Witt cohomology along a finite extension of perfect fields

Source: https://mathoverflow.net/questions/404156

For a perfect field k of characteristic p, a finite extension L and X smooth projective over k, the post asks whether
H^j(X, W Omega^i) tensor_{W(k)} W(L) is isomorphic to H^j(X_L, W Omega^i). The answer is yes. The groups are inverse
limits over n of the cohomology of the sheaves W_n Omega^i, and at each finite level the comparison is etale base
change of the de Rham-Witt sheaves followed by flat base change (quoted, not formalized). What remains is algebra,
and `main` proves it: (1) W(L) is a free W(k)-module of rank [L : k]; (2) hence for every tower
... -> M_2 -> M_1 -> M_0 of W(k)-modules the canonical map (lim M_n) tensor W(L) -> lim (M_n tensor W(L)) is a
bijection, so that the tensor product with W(L) passes through the inverse limit.

W(L) is a W(k)-algebra by functoriality of Witt vectors. `towerLim` is the inverse limit of a tower, as a submodule of
the product, and `limTensorMap` is the canonical map into the product of the M_n tensor F.
-/

namespace OMA.S_mo_404156

open TensorProduct

/-- The inverse limit of a tower `... → M 2 → M 1 → M 0`: the families `x` with `f n (x (n + 1)) = x n`. -/
noncomputable def towerLim (R : Type) [CommRing R] (M : ℕ → Type) [∀ n, AddCommGroup (M n)]
    [∀ n, Module R (M n)] (f : ∀ n, M (n + 1) →ₗ[R] M n) : Submodule R (∀ n, M n) :=
  LinearMap.ker (LinearMap.pi (fun n =>
    (f n).comp (LinearMap.proj (R := R) (φ := M) (n + 1)) - LinearMap.proj (R := R) (φ := M) n))

/-- The canonical map from `(lim M n) ⊗ F` to the product of the `M n ⊗ F`: on the factor `n` it is the
projection `lim M → M n` tensored with `F`. -/
noncomputable def limTensorMap (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F]
    (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] (f : ∀ n, M (n + 1) →ₗ[R] M n) :
    (↥(towerLim R M f)) ⊗[R] F →ₗ[R] (∀ n, M n ⊗[R] F) :=
  LinearMap.pi (fun n =>
    ((LinearMap.proj (R := R) (φ := M) n).comp (towerLim R M f).subtype).rTensor F)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k L : Type) [Field k] [Field L] [CharP k p] [CharP L p]
    [PerfectRing k p] [Algebra k L] [FiniteDimensional k L],
    letI : Algebra (WittVector p k) (WittVector p L) := (WittVector.map (algebraMap k L)).toAlgebra
    (Module.Free (WittVector p k) (WittVector p L) ∧
      Module.Finite (WittVector p k) (WittVector p L) ∧
      Module.finrank (WittVector p k) (WittVector p L) = Module.finrank k L) ∧
    ∀ (M : ℕ → Type) [∀ n, AddCommGroup (M n)] [∀ n, Module (WittVector p k) (M n)]
      (f : ∀ n, M (n + 1) →ₗ[WittVector p k] M n),
      Function.Injective (limTensorMap (WittVector p k) (WittVector p L) M f) ∧
      ∀ y : ∀ n, M n ⊗[WittVector p k] WittVector p L,
        y ∈ LinearMap.range (limTensorMap (WittVector p k) (WittVector p L) M f) ↔
          y ∈ towerLim (WittVector p k) (fun n => M n ⊗[WittVector p k] WittVector p L)
            (fun n => (f n).rTensor (WittVector p L)) := by
  sorry

end OMA.S_mo_404156
