-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2205_05408

/-!
Reduction R1 for arxiv-2205.05408 (Equivariant log-concavity of the coinvariant
ring of the symmetric group S_n).

We unconditionally prove the conjecture for all `n ≤ 2` and every `i ≥ 1`:
- For `n = 0`, no monomial in `Fin 0` has positive total degree, so
  `H 0 (i + 1)` is `Subsingleton`.
- For `n = 1`, `X 0 ∈ I 1` (symmetric with zero constant term), so every
  homogeneous polynomial of degree `i + 1 ≥ 2` lies in `I 1`, hence
  `H 1 (i + 1)` is `Subsingleton`.
- For `n = 2`, `e₁ = X 0 + X 1 ∈ I 2` and `e₂ = X 0 * X 1 ∈ I 2`, so
  `X 0 ^ 2 = X 0 * e₁ - e₂ ∈ I 2`, `X 1 ^ 2 = X 1 * e₁ - e₂ ∈ I 2`, and
  `X 0 * X 1 = e₂ ∈ I 2`. Thus every monomial of degree `≥ 2` lies in `I 2`,
  and `H 2 (i + 1)` is `Subsingleton`.
- Whenever `H n (i + 1)` is `Subsingleton`, the tensor product
  `H n (i - 1) ⊗[ℚ] H n (i + 1)` is `Subsingleton`, so the zero map is
  injective and `S_n`-equivariant.

The remaining `3 ≤ n` cases split into:
- `H1`: degree `i = 1` (`H n 0 ⊗ H n 2 ↪ H n 1 ⊗ H n 1`);
- `H2`: degrees `2 ≤ i`.
-/

namespace OMA.R_arxiv_2205_05408_R1

open scoped TensorProduct

private lemma subsingleton_H_of_homog_le_I {n j : ℕ}
    (h : ∀ p : OMA.S_arxiv_2205_05408.R n,
      p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℚ j →
      p ∈ OMA.S_arxiv_2205_05408.I n) :
    Subsingleton (OMA.S_arxiv_2205_05408.H n j) := by
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : OMA.S_arxiv_2205_05408.H n j, z = 0 := by
    intro z
    rcases z.2 with ⟨p, hp, hpx⟩
    apply Subtype.ext
    change (z : OMA.S_arxiv_2205_05408.Coinv n) = 0
    rw [← hpx]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 (h p hp)
  rw [hzero x, hzero y]

private lemma exists_map_of_subsingleton {n i : ℕ}
    (act : ∀ j : ℕ, Equiv.Perm (Fin n) →
      (OMA.S_arxiv_2205_05408.H n j →ₗ[ℚ] OMA.S_arxiv_2205_05408.H n j))
    (hsub : Subsingleton (OMA.S_arxiv_2205_05408.H n (i + 1))) :
    ∃ f : (OMA.S_arxiv_2205_05408.H n (i - 1) ⊗[ℚ] OMA.S_arxiv_2205_05408.H n (i + 1)) →ₗ[ℚ]
        (OMA.S_arxiv_2205_05408.H n i ⊗[ℚ] OMA.S_arxiv_2205_05408.H n i),
      Function.Injective f ∧
      ∀ σ : Equiv.Perm (Fin n),
        f ∘ₗ TensorProduct.map (act (i - 1) σ) (act (i + 1) σ) =
          TensorProduct.map (act i σ) (act i σ) ∘ₗ f := by
  have htsub : Subsingleton
      (OMA.S_arxiv_2205_05408.H n (i - 1) ⊗[ℚ] OMA.S_arxiv_2205_05408.H n (i + 1)) := by
    refine ⟨fun a b => ?_⟩
    have hzero : ∀ t : OMA.S_arxiv_2205_05408.H n (i - 1) ⊗[ℚ]
        OMA.S_arxiv_2205_05408.H n (i + 1), t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y =>
        rw [Subsingleton.elim y 0, TensorProduct.tmul_zero]
      | add x y hx hy =>
        rw [hx, hy, add_zero]
    rw [hzero a, hzero b]
  refine ⟨0, fun a b _ => Subsingleton.elim a b, fun σ => ?_⟩
  simp

private lemma homog_le_I_zero {j : ℕ} (hj : 1 ≤ j)
    (p : OMA.S_arxiv_2205_05408.R 0)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 0) ℚ j) :
    p ∈ OMA.S_arxiv_2205_05408.I 0 := by
  have hp0 : p = 0 := by
    ext d
    rw [MvPolynomial.coeff_zero]
    by_contra hne
    have hdeg := hp hne
    have hd : d = 0 := Subsingleton.elim d 0
    rw [hd] at hdeg
    simp at hdeg
    omega
  rw [hp0]
  exact Ideal.zero_mem _

private lemma homog_le_I_one {j : ℕ} (hj : 1 ≤ j)
    (p : OMA.S_arxiv_2205_05408.R 1)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 1) ℚ j) :
    p ∈ OMA.S_arxiv_2205_05408.I 1 := by
  have hx0 : (MvPolynomial.X (0 : Fin 1) : OMA.S_arxiv_2205_05408.R 1) ∈
      OMA.S_arxiv_2205_05408.I 1 := by
    apply Ideal.subset_span
    refine ⟨fun σ => ?_, by simp⟩
    rw [MvPolynomial.rename_X]
    congr 1
    exact Subsingleton.elim (σ 0) 0
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro d hd
  have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hdeg : d.sum (fun _ e => e) = j := by
    simpa [Finsupp.weight_apply] using hp hne
  have hd_eq : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) * MvPolynomial.X (0 : Fin 1) ^ (d 0) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    · simp
    · intro i
      simp
  have hd0 : 1 ≤ d 0 := by
    have hsum : d.sum (fun _ e => e) = d 0 := by
      rw [Finsupp.sum_fintype]
      · simp
      · intro i; rfl
    omega
  rw [hd_eq]
  have hpow : (MvPolynomial.X (0 : Fin 1) : OMA.S_arxiv_2205_05408.R 1) ^ (d 0) =
      MvPolynomial.X (0 : Fin 1) ^ (d 0 - 1) * MvPolynomial.X (0 : Fin 1) := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow, ← mul_assoc]
  exact Ideal.mul_mem_left _ _ hx0

private lemma homog_le_I_two {j : ℕ} (hj : 2 ≤ j)
    (p : OMA.S_arxiv_2205_05408.R 2)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) ℚ j) :
    p ∈ OMA.S_arxiv_2205_05408.I 2 := by
  have he1 : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) :
      OMA.S_arxiv_2205_05408.R 2) ∈ OMA.S_arxiv_2205_05408.I 2 := by
    apply Ideal.subset_span
    refine ⟨fun σ => ?_, by simp⟩
    have hsum : (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) :
        OMA.S_arxiv_2205_05408.R 2) = ∑ a : Fin 2, MvPolynomial.X a := by
      rw [Fin.sum_univ_two]
    rw [hsum, map_sum]
    simp_rw [MvPolynomial.rename_X]
    exact Equiv.sum_comp σ (fun a : Fin 2 => (MvPolynomial.X a : OMA.S_arxiv_2205_05408.R 2))
  have he2 : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
      OMA.S_arxiv_2205_05408.R 2) ∈ OMA.S_arxiv_2205_05408.I 2 := by
    apply Ideal.subset_span
    refine ⟨fun σ => ?_, by simp⟩
    have hprod : (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) :
        OMA.S_arxiv_2205_05408.R 2) = ∏ a : Fin 2, MvPolynomial.X a := by
      rw [Fin.prod_univ_two]
    rw [hprod, map_prod]
    simp_rw [MvPolynomial.rename_X]
    exact Equiv.prod_comp σ (fun a : Fin 2 => (MvPolynomial.X a : OMA.S_arxiv_2205_05408.R 2))
  have hx0sq : (MvPolynomial.X (0 : Fin 2) : OMA.S_arxiv_2205_05408.R 2) ^ 2 ∈
      OMA.S_arxiv_2205_05408.I 2 := by
    have h : (MvPolynomial.X (0 : Fin 2) : OMA.S_arxiv_2205_05408.R 2) ^ 2 =
        MvPolynomial.X (0 : Fin 2) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) -
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) := by ring
    rw [h]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ he1) he2
  have hx1sq : (MvPolynomial.X (1 : Fin 2) : OMA.S_arxiv_2205_05408.R 2) ^ 2 ∈
      OMA.S_arxiv_2205_05408.I 2 := by
    have h : (MvPolynomial.X (1 : Fin 2) : OMA.S_arxiv_2205_05408.R 2) ^ 2 =
        MvPolynomial.X (1 : Fin 2) *
          (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2)) -
        MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) := by ring
    rw [h]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ he1) he2
  rw [p.as_sum]
  apply Ideal.sum_mem
  intro d hd
  have hne : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  have hdeg : d.sum (fun _ e => e) = j := by
    simpa [Finsupp.weight_apply] using hp hne
  have hd_eq : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) *
        (MvPolynomial.X (0 : Fin 2) ^ (d 0) * MvPolynomial.X (1 : Fin 2) ^ (d 1)) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]
    · rw [Fin.prod_univ_two]
    · intro i
      simp
  have hsum : d 0 + d 1 = j := by
    have hs : d.sum (fun _ e => e) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype]
      · rw [Fin.sum_univ_two]
      · intro i; rfl
    omega
  rw [hd_eq]
  by_cases h0 : 2 ≤ d 0
  · have hpow : (MvPolynomial.X (0 : Fin 2) : OMA.S_arxiv_2205_05408.R 2) ^ (d 0) =
        MvPolynomial.X (0 : Fin 2) ^ (d 0 - 2) * MvPolynomial.X (0 : Fin 2) ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    have hfac : MvPolynomial.C (p.coeff d) *
        (MvPolynomial.X (0 : Fin 2) ^ (d 0 - 2) * MvPolynomial.X (0 : Fin 2) ^ 2 *
          MvPolynomial.X (1 : Fin 2) ^ (d 1)) =
        (MvPolynomial.C (p.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0 - 2) *
          MvPolynomial.X (1 : Fin 2) ^ (d 1)) * MvPolynomial.X (0 : Fin 2) ^ 2 := by ring
    rw [hfac]
    exact Ideal.mul_mem_left _ _ hx0sq
  · by_cases h1 : 2 ≤ d 1
    · have hpow : (MvPolynomial.X (1 : Fin 2) : OMA.S_arxiv_2205_05408.R 2) ^ (d 1) =
          MvPolynomial.X (1 : Fin 2) ^ (d 1 - 2) * MvPolynomial.X (1 : Fin 2) ^ 2 := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      have hfac : MvPolynomial.C (p.coeff d) *
          (MvPolynomial.X (0 : Fin 2) ^ (d 0) *
            (MvPolynomial.X (1 : Fin 2) ^ (d 1 - 2) * MvPolynomial.X (1 : Fin 2) ^ 2)) =
          (MvPolynomial.C (p.coeff d) * MvPolynomial.X (0 : Fin 2) ^ (d 0) *
            MvPolynomial.X (1 : Fin 2) ^ (d 1 - 2)) * MvPolynomial.X (1 : Fin 2) ^ 2 := by ring
      rw [hfac]
      exact Ideal.mul_mem_left _ _ hx1sq
    · have hd01 : d 0 = 1 ∧ d 1 = 1 := by omega
      rw [hd01.1, hd01.2, pow_one, pow_one]
      exact Ideal.mul_mem_left _ _ he2

def H1 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (act : ∀ j : ℕ, Equiv.Perm (Fin n) →
        (OMA.S_arxiv_2205_05408.H n j →ₗ[ℚ] OMA.S_arxiv_2205_05408.H n j)),
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : OMA.S_arxiv_2205_05408.H n j)
          (p : OMA.S_arxiv_2205_05408.R n),
        p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℚ j →
        Ideal.Quotient.mk (OMA.S_arxiv_2205_05408.I n) p = (x : OMA.S_arxiv_2205_05408.Coinv n) →
        ((act j σ x : OMA.S_arxiv_2205_05408.H n j) : OMA.S_arxiv_2205_05408.Coinv n) =
          Ideal.Quotient.mk (OMA.S_arxiv_2205_05408.I n) (MvPolynomial.rename σ p)) →
      ∃ f : (OMA.S_arxiv_2205_05408.H n 0 ⊗[ℚ] OMA.S_arxiv_2205_05408.H n 2) →ₗ[ℚ]
          (OMA.S_arxiv_2205_05408.H n 1 ⊗[ℚ] OMA.S_arxiv_2205_05408.H n 1),
        Function.Injective f ∧
        ∀ σ : Equiv.Perm (Fin n),
          f ∘ₗ TensorProduct.map (act 0 σ) (act 2 σ) =
            TensorProduct.map (act 1 σ) (act 1 σ) ∘ₗ f

def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n →
    ∀ (act : ∀ j : ℕ, Equiv.Perm (Fin n) →
        (OMA.S_arxiv_2205_05408.H n j →ₗ[ℚ] OMA.S_arxiv_2205_05408.H n j)),
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : OMA.S_arxiv_2205_05408.H n j)
          (p : OMA.S_arxiv_2205_05408.R n),
        p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℚ j →
        Ideal.Quotient.mk (OMA.S_arxiv_2205_05408.I n) p = (x : OMA.S_arxiv_2205_05408.Coinv n) →
        ((act j σ x : OMA.S_arxiv_2205_05408.H n j) : OMA.S_arxiv_2205_05408.Coinv n) =
          Ideal.Quotient.mk (OMA.S_arxiv_2205_05408.I n) (MvPolynomial.rename σ p)) →
      ∀ i : ℕ, 2 ≤ i →
        ∃ f : (OMA.S_arxiv_2205_05408.H n (i - 1) ⊗[ℚ] OMA.S_arxiv_2205_05408.H n (i + 1)) →ₗ[ℚ]
            (OMA.S_arxiv_2205_05408.H n i ⊗[ℚ] OMA.S_arxiv_2205_05408.H n i),
          Function.Injective f ∧
          ∀ σ : Equiv.Perm (Fin n),
            f ∘ₗ TensorProduct.map (act (i - 1) σ) (act (i + 1) σ) =
              TensorProduct.map (act i σ) (act i σ) ∘ₗ f

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2205_05408.main := by
  intro h1 h2 n act hact i hi
  by_cases hn : n ≤ 2
  · interval_cases n
    · exact exists_map_of_subsingleton act
        (subsingleton_H_of_homog_le_I (homog_le_I_zero (by omega)))
    · exact exists_map_of_subsingleton act
        (subsingleton_H_of_homog_le_I (homog_le_I_one (by omega)))
    · exact exists_map_of_subsingleton act
        (subsingleton_H_of_homog_le_I (homog_le_I_two (by omega)))
  · have hn3 : 3 ≤ n := by omega
    by_cases hi1 : i = 1
    · subst hi1
      exact h1 n hn3 act hact
    · exact h2 n hn3 act hact i (by omega)

end OMA.R_arxiv_2205_05408_R1
