import OMAReductions.R_mo_217638_R1_H2_R1
import Mathlib

/-!
Prime-to-p closure and degree-filtering reduction for `mo-217638.R1.H2.R1.H2`.

- `H1`: Prime-to-p closure theorem: any countable field and degree-`d0` form satisfying a
  chain-continuous invariant closed under adjoining roots of irreducible prime-to-p univariate
  polynomials embeds into a countable prime-to-p closed field preserving the invariant.
- `H2`: Prime-to-p degree-filtering lemma: over a prime-to-p closed field, every homogeneous form
  of degree `d ≥ 1` with `¬ p ∣ d` in `n ≥ 2` variables has a nontrivial zero.
- `H3`: Existence of a prime `p` and fixed non-`C_1` pair `(d0, n0)` admitting a chain-continuous
  prime-to-p root-extensible invariant that protects anisotropy and survives single-step killing of
  irreducible anisotropic forms of degree `2 ≤ d ≤ D` with `p ∣ d` over prime-to-p closed fields.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_217638_R1_H2_R1_H2_R1

open MvPolynomial
open scoped Polynomial

/-- Prime-to-`p` closure theorem along countable directed chains of countable fields. -/
def H1 : Prop :=
  ∀ (p d0 n0 : ℕ) (Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop),
    (∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∀ g : K[X], Irreducible g → ¬ p ∣ g.natDegree →
        ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
          (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F)) →
    (∀ (L : Type) [Field L] [Countable L]
      (G : ℕ → Type) [∀ m, Field (G m)] [∀ m, Countable (G m)]
      (s : ∀ m, G m →+* G (m + 1)) (ι : ∀ m, G m →+* L),
      (∀ m, (ι (m + 1)).comp (s m) = ι m) → (∀ x : L, ∃ m y, ι m y = x) →
      ∀ F : ∀ m, MvPolynomial (Fin n0) (G m), (F 0).IsHomogeneous d0 →
      (∀ m, map (s m) (F m) = F (m + 1)) → (∀ m, Good (G m) (F m)) →
      Good L (map (ι 0) (F 0))) →
    ∀ (K : Type) [Field K] [Countable K] (F : MvPolynomial (Fin n0) K),
      F.IsHomogeneous d0 → Good K F →
      ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
        (∀ g : L[X], 1 ≤ g.natDegree → ¬ p ∣ g.natDegree → ∃ r : L, g.eval r = 0) ∧
        Good L (map φ F)

/-- Over a prime-to-`p` closed field, any form of degree `d ≥ 1` with `¬ p ∣ d` in `n ≥ 2`
variables has a nontrivial zero. -/
def H2 : Prop :=
  ∀ (p d n : ℕ), 2 ≤ n → 1 ≤ d → ¬ p ∣ d →
    ∀ (K : Type) [Field K],
      (∀ g : K[X], 1 ≤ g.natDegree → ¬ p ∣ g.natDegree → ∃ r : K, g.eval r = 0) →
      ∀ f : MvPolynomial (Fin n) K, f.IsHomogeneous d →
        ∃ x : Fin n → K, x ≠ 0 ∧ eval x f = 0

/-- Existence of a prime `p` and fixed non-`C_1` pair `(d0, n0)` admitting a prime-to-`p`
extensible invariant for every degree cutoff `D`. -/
def H3 : Prop :=
  ∃ p d0 n0 : ℕ, Nat.Prime p ∧ 1 ≤ d0 ∧ d0 < n0 ∧ ∀ D : ℕ,
  ∃ Good : ∀ (K : Type) [Field K], MvPolynomial (Fin n0) K → Prop,
  (∃ (K0 : Type) (_ : Field K0) (_ : Countable K0) (F0 : MvPolynomial (Fin n0) K0),
    F0.IsHomogeneous d0 ∧ Good K0 F0) ∧
  (∀ (K : Type) [Field K] F, Good K F → ∀ x ≠ 0, eval x F ≠ 0) ∧
  (∀ (K : Type) [Field K] [Countable K] F, F.IsHomogeneous d0 → Good K F →
    ∀ g : K[X], Irreducible g → ¬ p ∣ g.natDegree →
      ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
        (∃ r : L, Polynomial.eval₂ φ r g = 0) ∧ Good L (map φ F)) ∧
  (∀ (L : Type) [Field L] [Countable L]
    (G : ℕ → Type) [∀ m, Field (G m)] [∀ m, Countable (G m)]
    (s : ∀ m, G m →+* G (m + 1)) (ι : ∀ m, G m →+* L),
    (∀ m, (ι (m + 1)).comp (s m) = ι m) → (∀ x : L, ∃ m y, ι m y = x) →
    ∀ F : ∀ m, MvPolynomial (Fin n0) (G m), (F 0).IsHomogeneous d0 →
    (∀ m, map (s m) (F m) = F (m + 1)) → (∀ m, Good (G m) (F m)) →
    Good L (map (ι 0) (F 0))) ∧
  (∀ (K : Type) [Field K] [Countable K] F, F.IsHomogeneous d0 →
    (∀ g : K[X], 1 ≤ g.natDegree → ¬ p ∣ g.natDegree → ∃ r : K, g.eval r = 0) →
    Good K F → ∀ d, 2 ≤ d → d ≤ D → p ∣ d → let N := Nat.sqrt (d ^ 3) + 1
    ∀ f : MvPolynomial (Fin N) K, f.IsHomogeneous d → Irreducible f →
      (∀ x ≠ 0, eval x f ≠ 0) →
      ∃ (L : Type) (_ : Field L) (_ : Countable L) (φ : K →+* L),
        (∃ x : Fin N → L, x ≠ 0 ∧ eval x (map φ f) = 0) ∧ Good L (map φ F))

private lemma eval_map_apply {K L : Type} [CommSemiring K] [CommSemiring L] {n : ℕ}
    (φ : K →+* L) (x : Fin n → K) (f : MvPolynomial (Fin n) K) :
    eval (fun i => φ (x i)) (map φ f) = φ (eval x f) := by
  rw [eval_map]
  exact (hom_eval₂ f (RingHom.id K) φ x).symm

theorem main : H1 → H2 → H3 → OMA.R_mo_217638_R1_H2_R1.H2 := by
  intro h1 h2 h3
  rcases h3 with ⟨p, d0, n0, _hp, hd0, hlt, hfam⟩
  refine ⟨d0, n0, hd0, hlt, fun D => ?_⟩
  rcases hfam D with ⟨Good, ⟨K0, instFK0, instCK0, F0, hF0hom, hF0good⟩,
    haniso, hroot, hchain, hkill⟩
  refine ⟨fun K _ F =>
      (∀ g : K[X], 1 ≤ g.natDegree → ¬ p ∣ g.natDegree → ∃ r : K, g.eval r = 0) ∧
        Good K F, ?_, ?_, ?_⟩
  · rcases h1 p d0 n0 Good hroot hchain K0 F0 hF0hom hF0good with
      ⟨K0', instFK0', instCK0', φ0, hcl0, hgood0⟩
    exact ⟨K0', instFK0', instCK0', map φ0 F0, hF0hom.map φ0, hcl0, hgood0⟩
  · intro K _ F hF
    exact haniso K F hF.2
  · intro K _ _ F hFhom ⟨hclK, hgoodK⟩ d hd2 hdD f hfhom hfirr hfaniso
    have hpdiv : p ∣ d := by
      by_contra hndiv
      have hn2 : 2 ≤ Nat.sqrt (d ^ 3) + 1 := by
        have h1d : 1 ≤ d ^ 3 := Nat.one_le_pow 3 d (by omega)
        have hsq : 1 ≤ Nat.sqrt (d ^ 3) := (Nat.le_sqrt).2 (by simpa using h1d)
        omega
      rcases h2 p d (Nat.sqrt (d ^ 3) + 1) hn2 (by omega) hndiv K hclK f hfhom with
        ⟨x, hxne, hxev⟩
      exact hfaniso x hxne hxev
    rcases hkill K F hFhom hclK hgoodK d hd2 hdD hpdiv f hfhom hfirr hfaniso with
      ⟨L1, instFL1, instCL1, φ1, ⟨x1, hx1ne, hx1ev⟩, hgoodL1⟩
    rcases h1 p d0 n0 Good hroot hchain L1 (map φ1 F) (hFhom.map φ1) hgoodL1 with
      ⟨L2, instFL2, instCL2, φ2, hclL2, hgoodL2⟩
    refine ⟨L2, instFL2, instCL2, φ2.comp φ1, ?_, hclL2, ?_⟩
    · refine ⟨fun i => φ2 (x1 i), ?_, ?_⟩
      · intro h0
        apply hx1ne
        ext i
        have hi : φ2 (x1 i) = φ2 0 := by
          simpa using congr_fun h0 i
        exact φ2.injective hi
      · rw [← map_map, eval_map_apply, hx1ev, map_zero]
    · rwa [← map_map]

end OMA.R_mo_217638_R1_H2_R1_H2_R1
