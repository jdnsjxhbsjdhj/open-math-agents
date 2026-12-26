import Mathlib

/-!
# 2-adic Galois images in $\mathrm{GL}_2(\mathbb{Z}_2)$ for elliptic curves over $\mathbb{Q}$ with full rational 2-torsion (Nakata / Nishioka)

Source: https://mathoverflow.net/questions/168645

When an elliptic curve $E/\mathbb{Q}$ has all of its 2-torsion points defined over $\mathbb{Q}$,
the image of its 2-adic Galois representation $\rho_{E,2} : \mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(\mathbb{Z}_2)$
is a closed subgroup of the principal level-2 congruence subgroup
$\Gamma(2) = \ker(\mathrm{GL}_2(\mathbb{Z}_2) \to \mathrm{GL}_2(\mathbb{Z}/2\mathbb{Z}))$.

We formalize the fundamental structural theorem governing $\Gamma(2) \le \mathrm{GL}_2(\mathbb{Z}_2)$:
1. $[\mathrm{GL}_2(\mathbb{Z}_2) : \Gamma(2)] = 6$.
2. **Level-8 Lifting Theorem**: every closed subgroup $H \le \Gamma(2)$ that surjects onto
   $\Gamma(2)$ modulo $8$ equals the entire group $\Gamma(2)$.
3. **Sharpness of Level 8**: level $4$ is strictly insufficient — there exists a proper closed
   subgroup $K < \Gamma(2)$ that surjects onto $\Gamma(2)$ modulo $4$.
4. **Frattini determinant obstruction mod 8**: every square $A^2$ and every commutator
   $ABA^{-1}B^{-1}$ of elements of $\Gamma(2)$ has determinant $\equiv 1 \pmod 8$.
-/

namespace OMA.S_mo_168645

/-- Reduction modulo $2^k$ on $\mathrm{GL}_2(\mathbb{Z}_2)$. -/
noncomputable def redPow (k : ℕ) : GL (Fin 2) ℤ_[2] →* GL (Fin 2) (ZMod (2 ^ k)) :=
  Units.map (RingHom.mapMatrix (PadicInt.toZModPow k)).toMonoidHom

/-- The principal congruence subgroup $\Gamma(2^k) = \ker(\mathrm{GL}_2(\mathbb{Z}_2) \to \mathrm{GL}_2(\mathbb{Z}/2^k\mathbb{Z}))$. -/
noncomputable def Gamma (k : ℕ) : Subgroup (GL (Fin 2) ℤ_[2]) :=
  (redPow k).ker

theorem main :
    (Gamma 1).index = 6 ∧
    (∀ H : Subgroup (GL (Fin 2) ℤ_[2]),
      H ≤ Gamma 1 →
      IsClosed (H : Set (GL (Fin 2) ℤ_[2])) →
      (∀ g ∈ Gamma 1, ∃ h ∈ H, redPow 3 h = redPow 3 g) →
      H = Gamma 1) ∧
    (∃ K : Subgroup (GL (Fin 2) ℤ_[2]),
      K < Gamma 1 ∧
      IsClosed (K : Set (GL (Fin 2) ℤ_[2])) ∧
      (∀ g ∈ Gamma 1, ∃ k ∈ K, redPow 2 k = redPow 2 g)) ∧
    ((∀ A ∈ Gamma 1, PadicInt.toZModPow 3 (Matrix.det (A ^ 2).val) = 1) ∧
      (∀ A ∈ Gamma 1, ∀ B ∈ Gamma 1,
        PadicInt.toZModPow 3 (Matrix.det (A * B * A⁻¹ * B⁻¹).val) = 1)) := by
  sorry

end OMA.S_mo_168645
