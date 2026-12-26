import OMAReductions.R_Erdos945_erdos_945_variants_constant_R3

-- Credit: @longvvy

/-!
# Proof of `Erdos945.erdos_945.variants.constant.R3.H1`

Any positive `(d + 1)`-smooth integer `q ≤ 2 ^ m` is determined by the prime factorization
exponents at primes in `Icc 2 (d + 1)`. There are at most `d` such primes, and each prime `p ≥ 2`
satisfies `2 ^ v_p(q) ≤ p ^ v_p(q) ≤ q ≤ 2 ^ m`, so `v_p(q) ≤ m`. Therefore the image of all
exponent vectors `P → Fin (m + 1)` under `e ↦ ∏ p : P, p ^ e p` covers every such `q` and has
cardinality at most `(m + 1) ^ |P| ≤ (m + 1) ^ d`.
-/

theorem OMA.solution : OMA.R_Erdos945_erdos_945_variants_constant_R3.H1 := by
  intro d m
  let P : Finset ℕ := (Finset.Icc 2 (d + 1)).filter Nat.Prime
  have hPcard : P.card ≤ d := by
    calc P.card ≤ (Finset.Icc 2 (d + 1)).card := Finset.card_filter_le _ _
      _ = d + 1 + 1 - 2 := Nat.card_Icc 2 (d + 1)
      _ = d := by omega
  let f : (P → Fin (m + 1)) → ℕ := fun e => ∏ p : P, (p : ℕ) ^ (e p : ℕ)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · calc (Finset.univ.image f).card
        ≤ (Finset.univ : Finset (P → Fin (m + 1))).card := Finset.card_image_le
      _ = (m + 1) ^ P.card := by simp
      _ ≤ (m + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos m) hPcard
  · intro q hq hqle hsmooth
    have hsub : q.primeFactors ⊆ P := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hp'.two_le, hsmooth p hp⟩, hp'⟩
    have hexp : ∀ p ∈ P, q.factorization p < m + 1 := by
      intro p hp
      have h2le : 2 ≤ p := (Finset.mem_filter.mp hp).2.two_le
      have hpow : 2 ^ q.factorization p ≤ 2 ^ m := calc
        2 ^ q.factorization p ≤ p ^ q.factorization p := Nat.pow_le_pow_left h2le _
        _ ≤ q := Nat.le_of_dvd hq (Nat.ordProj_dvd q p)
        _ ≤ 2 ^ m := hqle
      have hle : q.factorization p ≤ m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow
      omega
    let e : P → Fin (m + 1) := fun p => ⟨q.factorization p.1, hexp p.1 p.2⟩
    refine Finset.mem_image.mpr ⟨e, Finset.mem_univ e, ?_⟩
    dsimp [f, e]
    rw [Finset.prod_attach P (fun p => p ^ q.factorization p)]
    have hprod_eq : ∏ p ∈ P, p ^ q.factorization p = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
      symm
      apply Finset.prod_subset hsub
      intro p _ hpnot
      have hzero : q.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hpnot
      simp [hzero]
    rw [hprod_eq]
    have hfac := Nat.factorization_prod_pow_eq_self hq.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using hfac
