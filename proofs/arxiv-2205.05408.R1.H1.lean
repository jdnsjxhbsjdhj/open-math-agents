-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2205_05408_R1

/-!
Complete proof of hypothesis `H1` of reduction `R1` for arxiv-2205.05408:
for all `n ≥ 3`, there exists an injective `S_n`-equivariant `ℚ`-linear map
`H n 0 ⊗[ℚ] H n 2 →ₗ[ℚ] H n 1 ⊗[ℚ] H n 1`.

Proof overview (completely elementary linear algebra, via the trace-free
doubly-centered Hessian embedding):
1. Construct the standard representation `V n = {v : Fin n → ℚ | ∑ a, v a = 0}`
   together with an `S_n`-equivariant map `ι₁ : V n →ₗ[ℚ] H n 1` and an explicit
   left inverse `psi1 : H n 1 →ₗ[ℚ] V n` (via centered degree-1 coefficients).
   Hence `TensorProduct.map ι₁ ι₁` has explicit left inverse
   `TensorProduct.map psi1 psi1` and is injective.
2. Identify `H n 0 ≃ₗ[ℚ] ℚ` (`S_n`-trivially) via `constantCoeff`, yielding an
   injective `S_n`-equivariant map `e₀ : H n 0 ⊗[ℚ] H n 2 →ₗ[ℚ] H n 2`.
3. Define the symmetric Hessian matrix `Hmat`, doubly-centering operator
   `centerMat`, and trace-free projection `traceFreeMat`, giving
   `T = traceFreeMat ∘ₗ centerMat ∘ₗ Hmat : R n →ₗ[ℚ] (Fin n → Fin n → ℚ)`.
   Show `I n ≤ ker T`, so `T` descends to an `S_n`-equivariant linear map
   `Tbar : H n 2 →ₗ[ℚ] (Fin n → Fin n → ℚ)` whose image consists of matrices
   with all row sums and column sums equal to zero.
4. Show `Tbar` is injective: if `p` is homogeneous of degree `2` with `T p = 0`,
   subtracting a scalar multiple of `∑ a, X a ^ 2 ∈ I n` kills `centerMat`,
   forcing `Hmat p' a b = u a + u b`, whence `p' = (∑ a, C (u a) * X a) * (∑ b, X b) ∈ I n`.
5. Lift `Tbar` into `V n ⊗[ℚ] V n` by `x ↦ ∑ a, projVec a ⊗ₜ rowVec a x`,
   verified injective via the outer-product evaluation map `evalMat` (using
   vanishing column sums) and `S_n`-equivariant by reindexing the sum.
   Composing `(TensorProduct.map ι₁ ι₁) ∘ₗ liftMat ∘ₗ e₀` yields the desired
   injective `S_n`-equivariant embedding.
-/

namespace OMA.Proof_arxiv_2205_05408_R1_H1

open MvPolynomial TensorProduct

private abbrev R (n : ℕ) := OMA.S_arxiv_2205_05408.R n
private noncomputable abbrev I (n : ℕ) := OMA.S_arxiv_2205_05408.I n
private abbrev Coinv (n : ℕ) := OMA.S_arxiv_2205_05408.Coinv n
private noncomputable abbrev H (n j : ℕ) := OMA.S_arxiv_2205_05408.H n j

/-! ### Section 0: Quotient lifting, symmetry, and low-degree product coefficients -/

private lemma nat_cast_ne_zero {n : ℕ} (hn : 3 ≤ n) : (n : ℚ) ≠ 0 := by
  exact_mod_cast (show n ≠ 0 by omega)

private lemma nat_cast_sub_one_ne_zero {n : ℕ} (hn : 3 ≤ n) : (n : ℚ) - 1 ≠ 0 := by
  have h : (1 : ℚ) < (n : ℚ) := by
    exact_mod_cast (show 1 < n by omega)
  linarith

private lemma ker_I_of_mul_symm {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (L : R n →ₗ[ℚ] M)
    (h : ∀ s : R n, s.IsSymmetric → constantCoeff s = 0 → ∀ q : R n, L (q * s) = 0) :
    ∀ p ∈ I n, L p = 0 := by
  let J : Ideal (R n) :=
    { carrier := {x : R n | ∀ q : R n, L (q * x) = 0}
      add_mem' := fun hx hy q => by rw [mul_add, map_add, hx q, hy q, add_zero]
      zero_mem' := fun q => by rw [mul_zero, map_zero]
      smul_mem' := fun r x hx q => by
        change L (q * (r * x)) = 0
        rw [← mul_assoc]
        exact hx (q * r) }
  have hle : I n ≤ J := Ideal.span_le.mpr fun s hs => h s hs.1 hs.2
  intro p hp
  have h1 := hle hp 1
  rwa [one_mul] at h1

private noncomputable def liftCoinv {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (L : R n →ₗ[ℚ] M) (hker : ∀ p ∈ I n, L p = 0) : Coinv n →ₗ[ℚ] M :=
  let g : Coinv n →+ M := QuotientAddGroup.lift (I n).toAddSubgroup L.toAddMonoidHom hker
  { toFun := g
    map_add' := g.map_add
    map_smul' := fun c x => by
      refine Submodule.Quotient.induction_on (I n) x fun p => ?_
      change g (c • (Ideal.Quotient.mkₐ ℚ (I n)) p) = c • g ((Ideal.Quotient.mkₐ ℚ (I n)) p)
      rw [← map_smul (Ideal.Quotient.mkₐ ℚ (I n)) c p]
      exact L.map_smul c p }

private lemma liftCoinv_mk {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (L : R n →ₗ[ℚ] M) (hker : ∀ p ∈ I n, L p = 0) (p : R n) :
    liftCoinv L hker (Ideal.Quotient.mk (I n) p) = L p := rfl

private lemma liftCoinv_mkₐ {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (L : R n →ₗ[ℚ] M) (hker : ∀ p ∈ I n, L p = 0) (p : R n) :
    liftCoinv L hker ((Ideal.Quotient.mkₐ ℚ (I n)).toLinearMap p) = L p := rfl

private lemma mapDomain_perm_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Fin n →₀ ℕ) :
    Finsupp.mapDomain σ (Finsupp.mapDomain σ.symm d) = d := by
  rw [← Finsupp.mapDomain_comp]
  have hid : (⇑σ ∘ ⇑σ.symm : Fin n → Fin n) = id := by
    funext x
    exact σ.apply_symm_apply x
  rw [hid, Finsupp.mapDomain_id]

private lemma coeff_rename_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : R n) (d : Fin n →₀ ℕ) :
    (rename σ p).coeff d = p.coeff (Finsupp.mapDomain σ.symm d) := by
  conv_lhs => rw [← mapDomain_perm_inv_self σ d]
  exact MvPolynomial.coeff_rename_mapDomain σ σ.injective p (Finsupp.mapDomain σ.symm d)

private lemma coeff_rename_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : R n)
    (a : Fin n) (k : ℕ) :
    (rename σ p).coeff (Finsupp.single a k) = p.coeff (Finsupp.single (σ⁻¹ a) k) := by
  rw [coeff_rename_perm, Finsupp.mapDomain_single]
  rfl

private lemma coeff_rename_single_add_single {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : R n)
    (a b : Fin n) :
    (rename σ p).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      p.coeff (Finsupp.single (σ⁻¹ a) 1 + Finsupp.single (σ⁻¹ b) 1) := by
  rw [coeff_rename_perm, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  rfl

private lemma isSymmetric_coeff_single {n : ℕ} {s : R n} (hs : s.IsSymmetric)
    (a b : Fin n) (k : ℕ) :
    s.coeff (Finsupp.single a k) = s.coeff (Finsupp.single b k) := by
  have h := congrArg (fun p : R n => p.coeff (Finsupp.single a k)) (hs (Equiv.swap a b))
  rw [coeff_rename_single] at h
  have hswap : (Equiv.swap a b)⁻¹ a = b := by
    change (Equiv.swap a b).symm a = b
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
  rw [hswap] at h
  exact h.symm

private lemma isSymmetric_coeff_pair {n : ℕ} {s : R n} (hs : s.IsSymmetric)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    s.coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      s.coeff (Finsupp.single c 1 + Finsupp.single d 1) := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap c a
  have hτ₁c : τ₁ c = a := Equiv.swap_apply_left c a
  have hτ₁d_ne : τ₁ d ≠ a := by
    intro heq
    apply hcd
    exact τ₁.injective (hτ₁c.trans heq.symm)
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ d) b
  let σ : Equiv.Perm (Fin n) := τ₂ * τ₁
  have hσc : σ c = a := by
    change τ₂ (τ₁ c) = a
    rw [hτ₁c]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁d_ne.symm hab
  have hσd : σ d = b := by
    change τ₂ (τ₁ d) = b
    exact Equiv.swap_apply_left (τ₁ d) b
  have hσa : σ⁻¹ a = c := by
    change σ.symm a = c
    rw [← hσc, σ.symm_apply_apply]
  have hσb : σ⁻¹ b = d := by
    change σ.symm b = d
    rw [← hσd, σ.symm_apply_apply]
  have h := congrArg
    (fun p : R n => p.coeff (Finsupp.single a 1 + Finsupp.single b 1)) (hs σ)
  rw [coeff_rename_single_add_single, hσa, hσb] at h
  exact h.symm

private lemma antidiagonal_single_one {n : ℕ} (a : Fin n) :
    Finset.HasAntidiagonal.antidiagonal (Finsupp.single a 1) =
      {(0, Finsupp.single a 1), (Finsupp.single a 1, 0)} := by
  ext ⟨d₁, d₂⟩
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · intro h
    have hne : ∀ i : Fin n, i ≠ a → d₁ i = 0 ∧ d₂ i = 0 := by
      intro i hi
      have hi0 : d₁ i + d₂ i = 0 := by
        have := congrArg (fun f : Fin n →₀ ℕ => f i) h
        simpa [Finsupp.single_eq_of_ne hi] using this
      omega
    have ha : d₁ a + d₂ a = 1 := by
      have := congrArg (fun f : Fin n →₀ ℕ => f a) h
      simpa using this
    rcases (show (d₁ a = 0 ∧ d₂ a = 1) ∨ (d₁ a = 1 ∧ d₂ a = 0) by omega) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      constructor
      · ext i
        by_cases hi : i = a
        · subst hi; simp [h1]
        · simp [(hne i hi).1]
      · ext i
        by_cases hi : i = a
        · subst hi; simp [h2]
        · simp [Finsupp.single_eq_of_ne hi, (hne i hi).2]
    · right
      constructor
      · ext i
        by_cases hi : i = a
        · subst hi; simp [h1]
        · simp [Finsupp.single_eq_of_ne hi, (hne i hi).1]
      · ext i
        by_cases hi : i = a
        · subst hi; simp [h2]
        · simp [(hne i hi).2]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

private lemma coeff_mul_single_one {n : ℕ} (q s : R n) (a : Fin n) :
    (q * s).coeff (Finsupp.single a 1) =
      q.coeff 0 * s.coeff (Finsupp.single a 1) +
        q.coeff (Finsupp.single a 1) * s.coeff 0 := by
  rw [MvPolynomial.coeff_mul, antidiagonal_single_one]
  have hne : ((0 : Fin n →₀ ℕ), Finsupp.single a 1) ≠ (Finsupp.single a 1, 0) := by
    intro h
    have h0 := congrArg (fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => p.1 a) h
    simp at h0
  rw [Finset.sum_pair hne]

private lemma antidiagonal_single_two {n : ℕ} (a : Fin n) :
    Finset.HasAntidiagonal.antidiagonal (Finsupp.single a 2) =
      {(0, Finsupp.single a 2), (Finsupp.single a 1, Finsupp.single a 1),
        (Finsupp.single a 2, 0)} := by
  ext ⟨d₁, d₂⟩
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · intro h
    have hne : ∀ i : Fin n, i ≠ a → d₁ i = 0 ∧ d₂ i = 0 := by
      intro i hi
      have hi0 : d₁ i + d₂ i = 0 := by
        have := congrArg (fun f : Fin n →₀ ℕ => f i) h
        simpa [Finsupp.single_eq_of_ne hi] using this
      omega
    have ha : d₁ a + d₂ a = 2 := by
      have := congrArg (fun f : Fin n →₀ ℕ => f a) h
      simpa using this
    rcases (show (d₁ a = 0 ∧ d₂ a = 2) ∨ (d₁ a = 1 ∧ d₂ a = 1) ∨ (d₁ a = 2 ∧ d₂ a = 0) by omega)
      with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      constructor
      · ext i; by_cases hi : i = a
        · subst hi; simp [h1]
        · simp [(hne i hi).1]
      · ext i; by_cases hi : i = a
        · subst hi; simp [h2]
        · simp [Finsupp.single_eq_of_ne hi, (hne i hi).2]
    · right; left
      constructor
      · ext i; by_cases hi : i = a
        · subst hi; simp [h1]
        · simp [Finsupp.single_eq_of_ne hi, (hne i hi).1]
      · ext i; by_cases hi : i = a
        · subst hi; simp [h2]
        · simp [Finsupp.single_eq_of_ne hi, (hne i hi).2]
    · right; right
      constructor
      · ext i; by_cases hi : i = a
        · subst hi; simp [h1]
        · simp [Finsupp.single_eq_of_ne hi, (hne i hi).1]
      · ext i; by_cases hi : i = a
        · subst hi; simp [h2]
        · simp [(hne i hi).2]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · rw [← Finsupp.single_add]
    · simp

private lemma coeff_mul_single_two {n : ℕ} (q s : R n) (a : Fin n) :
    (q * s).coeff (Finsupp.single a 2) =
      q.coeff 0 * s.coeff (Finsupp.single a 2) +
        q.coeff (Finsupp.single a 1) * s.coeff (Finsupp.single a 1) +
        q.coeff (Finsupp.single a 2) * s.coeff 0 := by
  rw [MvPolynomial.coeff_mul, antidiagonal_single_two]
  have h1 : ((0 : Fin n →₀ ℕ), Finsupp.single a 2) ∉
      ({(Finsupp.single a 1, Finsupp.single a 1), (Finsupp.single a 2, 0)} :
        Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f a) h.1
      simp at h0
    · intro h
      have h0 := congrArg (fun f : Fin n →₀ ℕ => f a) h.1
      simp at h0
  have h2 : (Finsupp.single a 1, Finsupp.single a 1) ≠ (Finsupp.single a 2, 0) := by
    intro h
    have h0 := congrArg (fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => p.1 a) h
    simp at h0
  rw [Finset.sum_insert h1, Finset.sum_pair h2]
  ring

private lemma antidiagonal_single_add_single {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Finset.HasAntidiagonal.antidiagonal (Finsupp.single a 1 + Finsupp.single b 1) =
      {(0, Finsupp.single a 1 + Finsupp.single b 1),
        (Finsupp.single a 1, Finsupp.single b 1),
        (Finsupp.single b 1, Finsupp.single a 1),
        (Finsupp.single a 1 + Finsupp.single b 1, 0)} := by
  ext ⟨d₁, d₂⟩
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · intro h
    have hne : ∀ i : Fin n, i ≠ a → i ≠ b → d₁ i = 0 ∧ d₂ i = 0 := by
      intro i hia hib
      have hi0 : d₁ i + d₂ i = 0 := by
        have := congrArg (fun f : Fin n →₀ ℕ => f i) h
        simpa [Finsupp.single_eq_of_ne hia, Finsupp.single_eq_of_ne hib] using this
      omega
    have ha : d₁ a + d₂ a = 1 := by
      have := congrArg (fun f : Fin n →₀ ℕ => f a) h
      simpa [Finsupp.single_eq_of_ne hab] using this
    have hb : d₁ b + d₂ b = 1 := by
      have := congrArg (fun f : Fin n →₀ ℕ => f b) h
      simpa [Finsupp.single_eq_of_ne hab.symm] using this
    rcases (show (d₁ a = 0 ∧ d₂ a = 1) ∨ (d₁ a = 1 ∧ d₂ a = 0) by omega) with
      ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
    rcases (show (d₁ b = 0 ∧ d₂ b = 1) ∨ (d₁ b = 1 ∧ d₂ b = 0) by omega) with
      ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
    · left
      constructor
      · ext i; by_cases hia : i = a
        · subst hia; simp [ha1]
        · by_cases hib : i = b
          · subst hib; simp [hb1]
          · simp [(hne i hia hib).1]
      · ext i; by_cases hia : i = a
        · subst hia; simp [ha2, Finsupp.single_eq_of_ne hab]
        · by_cases hib : i = b
          · subst hib; simp [hb2, Finsupp.single_eq_of_ne hab.symm]
          · simp [Finsupp.single_eq_of_ne hia, Finsupp.single_eq_of_ne hib, (hne i hia hib).2]
    · right; right; left
      constructor
      · ext i; by_cases hia : i = a
        · subst hia; simp [ha1, Finsupp.single_eq_of_ne hab]
        · by_cases hib : i = b
          · subst hib; simp [hb1]
          · simp [Finsupp.single_eq_of_ne hib, (hne i hia hib).1]
      · ext i; by_cases hia : i = a
        · subst hia; simp [ha2]
        · by_cases hib : i = b
          · subst hib; simp [hb2, Finsupp.single_eq_of_ne hab.symm]
          · simp [Finsupp.single_eq_of_ne hia, (hne i hia hib).2]
    · right; left
      constructor
      · ext i; by_cases hia : i = a
        · subst hia; simp [ha1]
        · by_cases hib : i = b
          · subst hib; simp [hb1, Finsupp.single_eq_of_ne hab.symm]
          · simp [Finsupp.single_eq_of_ne hia, (hne i hia hib).1]
      · ext i; by_cases hia : i = a
        · subst hia; simp [ha2, Finsupp.single_eq_of_ne hab]
        · by_cases hib : i = b
          · subst hib; simp [hb2]
          · simp [Finsupp.single_eq_of_ne hib, (hne i hia hib).2]
    · right; right; right
      constructor
      · ext i; by_cases hia : i = a
        · subst hia; simp [ha1, Finsupp.single_eq_of_ne hab]
        · by_cases hib : i = b
          · subst hib; simp [hb1, Finsupp.single_eq_of_ne hab.symm]
          · simp [Finsupp.single_eq_of_ne hia, Finsupp.single_eq_of_ne hib, (hne i hia hib).1]
      · ext i; by_cases hia : i = a
        · subst hia; simp [ha2]
        · by_cases hib : i = b
          · subst hib; simp [hb2]
          · simp [(hne i hia hib).2]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp
    · rfl
    · exact add_comm _ _
    · simp

private lemma coeff_mul_single_add_single {n : ℕ} (q s : R n) {a b : Fin n} (hab : a ≠ b) :
    (q * s).coeff (Finsupp.single a 1 + Finsupp.single b 1) =
      q.coeff 0 * s.coeff (Finsupp.single a 1 + Finsupp.single b 1) +
        q.coeff (Finsupp.single a 1) * s.coeff (Finsupp.single b 1) +
        q.coeff (Finsupp.single b 1) * s.coeff (Finsupp.single a 1) +
        q.coeff (Finsupp.single a 1 + Finsupp.single b 1) * s.coeff 0 := by
  rw [MvPolynomial.coeff_mul, antidiagonal_single_add_single hab]
  have h1 : ((0 : Fin n →₀ ℕ), Finsupp.single a 1 + Finsupp.single b 1) ∉
      ({(Finsupp.single a 1, Finsupp.single b 1),
        (Finsupp.single b 1, Finsupp.single a 1),
        (Finsupp.single a 1 + Finsupp.single b 1, 0)} :
        Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have := congrArg (fun f : Fin n →₀ ℕ => f a) h.1; simp at this
    · intro h; have := congrArg (fun f : Fin n →₀ ℕ => f b) h.1; simp at this
    · intro h
      have := congrArg (fun f : Fin n →₀ ℕ => f a) h.1
      simp [Finsupp.single_eq_of_ne hab] at this
  have h2 : (Finsupp.single a 1, Finsupp.single b 1) ∉
      ({(Finsupp.single b 1, Finsupp.single a 1),
        (Finsupp.single a 1 + Finsupp.single b 1, 0)} :
        Finset ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    constructor
    · intro h
      have := congrArg (fun f : Fin n →₀ ℕ => f a) h.1
      simp [Finsupp.single_eq_of_ne hab] at this
    · intro h
      have := congrArg (fun f : Fin n →₀ ℕ => f b) h.1
      simp [Finsupp.single_eq_of_ne hab.symm] at this
  have h3 : (Finsupp.single b 1, Finsupp.single a 1) ≠
      (Finsupp.single a 1 + Finsupp.single b 1, 0) := by
    intro h
    have := congrArg (fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => p.1 a) h
    simp [Finsupp.single_eq_of_ne hab] at this
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
  ring

/-! ### Section 1: Concrete standard representation `V n` and split injection `ι₁ : V n →ₗ[ℚ] H n 1` -/

private def V (n : ℕ) : Submodule ℚ (Fin n → ℚ) where
  carrier := {v : Fin n → ℚ | ∑ a : Fin n, v a = 0}
  add_mem' := fun {v w} hv hw => by
    change ∑ a : Fin n, (v a + w a) = 0
    rw [Finset.sum_add_distrib, hv, hw, add_zero]
  zero_mem' := by
    change ∑ _ : Fin n, (0 : ℚ) = 0
    simp
  smul_mem' := fun c {v} hv => by
    change ∑ a : Fin n, c * v a = 0
    rw [← Finset.mul_sum, hv, mul_zero]

private def permV (n : ℕ) (σ : Equiv.Perm (Fin n)) : V n →ₗ[ℚ] V n where
  toFun v := ⟨fun a => v.1 (σ⁻¹ a), by
    change ∑ a : Fin n, v.1 (σ⁻¹ a) = 0
    rw [Equiv.sum_comp σ⁻¹ v.1]
    exact v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def projVec (n : ℕ) (hn : 3 ≤ n) (a : Fin n) : V n :=
  ⟨fun i => (if i = a then (1 : ℚ) else 0) - 1 / (n : ℚ), by
    change ∑ i : Fin n, ((if i = a then (1 : ℚ) else 0) - 1 / (n : ℚ)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ a]
    simp [nat_cast_ne_zero hn]⟩

private lemma permV_projVec (n : ℕ) (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    permV n σ (projVec n hn a) = projVec n hn (σ a) := by
  apply Subtype.ext
  ext i
  change (if σ.symm i = a then (1 : ℚ) else 0) - 1 / (n : ℚ) =
    (if i = σ a then (1 : ℚ) else 0) - 1 / (n : ℚ)
  simp [Equiv.symm_apply_eq]

private noncomputable def linPoly (n : ℕ) : V n →ₗ[ℚ] R n where
  toFun v := ∑ a : Fin n, C (v.1 a) * X a
  map_add' v w := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    change C (v.1 a + w.1 a) * X a = C (v.1 a) * X a + C (w.1 a) * X a
    rw [map_add, add_mul]
  map_smul' c v := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    change C (c * v.1 a) * X a = c • (C (v.1 a) * X a)
    rw [map_mul, mul_assoc, MvPolynomial.smul_eq_C_mul]

private lemma linPoly_mem_homog (n : ℕ) (v : V n) :
    linPoly n v ∈ homogeneousSubmodule (Fin n) ℚ 1 := by
  change (∑ a : Fin n, C (v.1 a) * X a) ∈ homogeneousSubmodule (Fin n) ℚ 1
  apply Submodule.sum_mem
  intro a _
  rw [← MvPolynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X ℚ a)

private lemma rename_linPoly (n : ℕ) (σ : Equiv.Perm (Fin n)) (v : V n) :
    rename σ (linPoly n v) = linPoly n (permV n σ v) := by
  change rename σ (∑ a : Fin n, C (v.1 a) * X a) = ∑ a : Fin n, C (v.1 (σ.symm a)) * X a
  rw [map_sum]
  simp_rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X]
  symm
  refine Equiv.sum_comp σ (fun a : Fin n => C (v.1 (σ.symm a)) * X a) |>.symm.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [σ.symm_apply_apply]

private noncomputable def iota1 (n : ℕ) : V n →ₗ[ℚ] H n 1 where
  toFun v := ⟨Ideal.Quotient.mk (I n) (linPoly n v),
    ⟨linPoly n v, linPoly_mem_homog n v, rfl⟩⟩
  map_add' v w := by
    apply Subtype.ext
    change Ideal.Quotient.mk (I n) (linPoly n (v + w)) =
      Ideal.Quotient.mk (I n) (linPoly n v) + Ideal.Quotient.mk (I n) (linPoly n w)
    rw [map_add, map_add]
  map_smul' c v := by
    apply Subtype.ext
    change (Ideal.Quotient.mkₐ ℚ (I n)) (linPoly n (c • v)) =
      c • (Ideal.Quotient.mkₐ ℚ (I n)) (linPoly n v)
    rw [map_smul, map_smul]

private lemma iota1_equivariant {n : ℕ}
    (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j))
    (hact : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
      p ∈ homogeneousSubmodule (Fin n) ℚ j →
      Ideal.Quotient.mk (I n) p = (x : Coinv n) →
      ((act j σ x : H n j) : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p))
    (σ : Equiv.Perm (Fin n)) :
    iota1 n ∘ₗ permV n σ = act 1 σ ∘ₗ iota1 n := by
  ext v
  change Ideal.Quotient.mk (I n) (linPoly n (permV n σ v)) =
    ((act 1 σ (iota1 n v) : H n 1) : Coinv n)
  rw [hact 1 σ (iota1 n v) (linPoly n v) (linPoly_mem_homog n v) rfl, rename_linPoly]

private noncomputable def eval1 (n : ℕ) (hn : 3 ≤ n) : R n →ₗ[ℚ] V n where
  toFun p := ⟨fun a => p.coeff (Finsupp.single a 1) -
      (1 / (n : ℚ)) * ∑ b : Fin n, p.coeff (Finsupp.single b 1), by
    change ∑ a : Fin n, (p.coeff (Finsupp.single a 1) -
      (1 / (n : ℚ)) * ∑ b : Fin n, p.coeff (Finsupp.single b 1)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
    field_simp [hn0]
    ring⟩
  map_add' p q := by
    apply Subtype.ext
    ext a
    change (p + q).coeff (Finsupp.single a 1) -
        (1 / (n : ℚ)) * ∑ b : Fin n, (p + q).coeff (Finsupp.single b 1) =
      (p.coeff (Finsupp.single a 1) -
        (1 / (n : ℚ)) * ∑ b : Fin n, p.coeff (Finsupp.single b 1)) +
      (q.coeff (Finsupp.single a 1) -
        (1 / (n : ℚ)) * ∑ b : Fin n, q.coeff (Finsupp.single b 1))
    simp only [MvPolynomial.coeff_add, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    apply Subtype.ext
    ext a
    change (c • p).coeff (Finsupp.single a 1) -
        (1 / (n : ℚ)) * ∑ b : Fin n, (c • p).coeff (Finsupp.single b 1) =
      c * (p.coeff (Finsupp.single a 1) -
        (1 / (n : ℚ)) * ∑ b : Fin n, p.coeff (Finsupp.single b 1))
    simp only [MvPolynomial.coeff_smul, smul_eq_mul, ← Finset.mul_sum]
    ring

private lemma eval1_mem_I (n : ℕ) (hn : 3 ≤ n) : ∀ p ∈ I n, eval1 n hn p = 0 := by
  refine ker_I_of_mul_symm (eval1 n hn) fun s hs hcs q => ?_
  have hs0 : s.coeff 0 = 0 := by
    rwa [← MvPolynomial.constantCoeff_eq]
  let a0 : Fin n := ⟨0, by omega⟩
  have hconst : ∀ a : Fin n, (q * s).coeff (Finsupp.single a 1) =
      q.coeff 0 * s.coeff (Finsupp.single a0 1) := by
    intro a
    rw [coeff_mul_single_one, hs0, mul_zero, add_zero, isSymmetric_coeff_single hs a a0 1]
  apply Subtype.ext
  ext a
  change (q * s).coeff (Finsupp.single a 1) -
      (1 / (n : ℚ)) * ∑ b : Fin n, (q * s).coeff (Finsupp.single b 1) = 0
  simp_rw [hconst]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
  field_simp [hn0]
  ring

private noncomputable def psi1 (n : ℕ) (hn : 3 ≤ n) : H n 1 →ₗ[ℚ] V n :=
  (liftCoinv (eval1 n hn) (eval1_mem_I n hn)).comp (H n 1).subtype

private lemma coeff_linPoly_single_one {n : ℕ} (v : V n) (a : Fin n) :
    (linPoly n v).coeff (Finsupp.single a 1) = v.1 a := by
  change (∑ b : Fin n, C (v.1 b) * X b).coeff (Finsupp.single a 1) = v.1 a
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ b : Fin n,
      (C (v.1 b) * X b).coeff (Finsupp.single a 1) = if b = a then v.1 b else 0 := by
    intro b
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exfalso
      have := congrArg (fun f : Fin n →₀ ℕ => f b) h1
      simp [Finsupp.single_eq_of_ne h2] at this
    · subst h2; exact (h1 rfl).elim
    · simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp

private lemma psi1_comp_iota1 (n : ℕ) (hn : 3 ≤ n) :
    psi1 n hn ∘ₗ iota1 n = LinearMap.id := by
  ext v a
  change (eval1 n hn (linPoly n v)).1 a = v.1 a
  change (linPoly n v).coeff (Finsupp.single a 1) -
      (1 / (n : ℚ)) * ∑ b : Fin n, (linPoly n v).coeff (Finsupp.single b 1) = v.1 a
  simp_rw [coeff_linPoly_single_one]
  rw [show ∑ b : Fin n, v.1 b = 0 from v.2]
  ring

private lemma map_iota1_injective (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (TensorProduct.map (iota1 n) (iota1 n)) := by
  have hcomp :
      TensorProduct.map (psi1 n hn) (psi1 n hn) ∘ₗ TensorProduct.map (iota1 n) (iota1 n) =
        LinearMap.id := by
    rw [← TensorProduct.map_comp, psi1_comp_iota1 n hn, TensorProduct.map_id]
  exact Function.LeftInverse.injective fun t => by
    have := LinearMap.congr_fun hcomp t
    simpa using this

/-! ### Section 2: Trivial identification `H n 0 ⊗ H n 2 →ₗ[ℚ] H n 2` -/

private noncomputable def c0Lin (n : ℕ) : R n →ₗ[ℚ] ℚ where
  toFun := constantCoeff
  map_add' := map_add constantCoeff
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
      map_mul, MvPolynomial.constantCoeff_C]

private lemma c0Lin_mem_I (n : ℕ) : ∀ p ∈ I n, c0Lin n p = 0 := by
  refine ker_I_of_mul_symm (c0Lin n) fun s _ hcs q => ?_
  change constantCoeff (q * s) = 0
  rw [map_mul, hcs, mul_zero]

private noncomputable def c0 (n : ℕ) : H n 0 →ₗ[ℚ] ℚ :=
  (liftCoinv (c0Lin n) (c0Lin_mem_I n)).comp (H n 0).subtype

private noncomputable def c0Inv (n : ℕ) : ℚ →ₗ[ℚ] H n 0 where
  toFun q := ⟨Ideal.Quotient.mk (I n) (C q),
    ⟨C q, MvPolynomial.isHomogeneous_C (Fin n) q, rfl⟩⟩
  map_add' q₁ q₂ := by
    apply Subtype.ext
    change Ideal.Quotient.mk (I n) (C (q₁ + q₂)) =
      Ideal.Quotient.mk (I n) (C q₁) + Ideal.Quotient.mk (I n) (C q₂)
    rw [map_add, map_add]
  map_smul' a q := by
    apply Subtype.ext
    change (Ideal.Quotient.mkₐ ℚ (I n)) (C (a * q)) =
      a • (Ideal.Quotient.mkₐ ℚ (I n)) (C q)
    rw [map_mul, ← MvPolynomial.smul_eq_C_mul, map_smul]

private lemma homog_zero_eq_C {n : ℕ} {p : R n}
    (hp : p ∈ homogeneousSubmodule (Fin n) ℚ 0) :
    p = C (constantCoeff p) := by
  ext d
  by_cases hd : d = 0
  · subst hd
    simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
  · rw [MvPolynomial.coeff_C, if_neg (Ne.symm hd)]
    by_contra hne
    have hdeg : d.sum (fun _ e => e) = 0 := by
      simpa [Finsupp.weight_apply] using hp hne
    have hsum : d.sum (fun _ e => e) ≠ 0 := by
      intro hz
      apply hd
      ext i
      have h0 : ∀ x ∈ d.support, d x = 0 := Finset.sum_eq_zero_iff.mp hz
      by_cases hi : i ∈ d.support
      · exact h0 i hi
      · exact Finsupp.notMem_support_iff.mp hi
    exact hsum hdeg

private lemma c0Inv_comp_c0 (n : ℕ) : c0Inv n ∘ₗ c0 n = LinearMap.id := by
  ext x
  rcases x.2 with ⟨p, hp, hpx⟩
  change Ideal.Quotient.mk (I n) (C (liftCoinv (c0Lin n) (c0Lin_mem_I n) (x : Coinv n))) =
    (x : Coinv n)
  rw [← hpx, liftCoinv_mkₐ]
  change Ideal.Quotient.mk (I n) (C (constantCoeff p)) = Ideal.Quotient.mk (I n) p
  rw [← homog_zero_eq_C hp]

private lemma c0_act {n : ℕ}
    (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j))
    (hact : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
      p ∈ homogeneousSubmodule (Fin n) ℚ j →
      Ideal.Quotient.mk (I n) p = (x : Coinv n) →
      ((act j σ x : H n j) : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p))
    (σ : Equiv.Perm (Fin n)) (x : H n 0) :
    c0 n (act 0 σ x) = c0 n x := by
  rcases x.2 with ⟨p, hp, hpx⟩
  change liftCoinv (c0Lin n) (c0Lin_mem_I n) ((act 0 σ x : H n 0) : Coinv n) =
    liftCoinv (c0Lin n) (c0Lin_mem_I n) (x : Coinv n)
  rw [hact 0 σ x p hp hpx, ← hpx, liftCoinv_mk, liftCoinv_mkₐ]
  exact MvPolynomial.constantCoeff_rename σ p

private noncomputable def e0 (n : ℕ) : (H n 0 ⊗[ℚ] H n 2) →ₗ[ℚ] H n 2 :=
  (TensorProduct.lid ℚ (H n 2)).toLinearMap ∘ₗ TensorProduct.map (c0 n) LinearMap.id

private lemma e0_injective (n : ℕ) : Function.Injective (e0 n) := by
  let e0Inv : H n 2 →ₗ[ℚ] (H n 0 ⊗[ℚ] H n 2) :=
    TensorProduct.map (c0Inv n) LinearMap.id ∘ₗ (TensorProduct.lid ℚ (H n 2)).symm.toLinearMap
  have hcomp : e0Inv ∘ₗ e0 n = LinearMap.id := by
    apply TensorProduct.ext'
    intro x y
    change e0Inv (c0 n x • y) = x ⊗ₜ[ℚ] y
    rw [map_smul]
    change c0 n x • (c0Inv n 1 ⊗ₜ[ℚ] y) = x ⊗ₜ[ℚ] y
    rw [TensorProduct.smul_tmul', ← map_smul, smul_eq_mul, mul_one]
    have hx : c0Inv n (c0 n x) = x := LinearMap.congr_fun (c0Inv_comp_c0 n) x
    rw [hx]
  exact Function.LeftInverse.injective fun t => by
    have := LinearMap.congr_fun hcomp t
    simpa using this

private lemma e0_equivariant {n : ℕ}
    (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j))
    (hact : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
      p ∈ homogeneousSubmodule (Fin n) ℚ j →
      Ideal.Quotient.mk (I n) p = (x : Coinv n) →
      ((act j σ x : H n j) : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p))
    (σ : Equiv.Perm (Fin n)) :
    e0 n ∘ₗ TensorProduct.map (act 0 σ) (act 2 σ) = act 2 σ ∘ₗ e0 n := by
  apply TensorProduct.ext'
  intro x y
  change c0 n (act 0 σ x) • act 2 σ y = act 2 σ (c0 n x • y)
  rw [c0_act act hact σ x, map_smul]

/-! ### Section 3: Trace-free doubly-centered Hessian `Tbar : H n 2 →ₗ[ℚ] (Fin n → Fin n → ℚ)` -/

private noncomputable def Hmat (n : ℕ) : R n →ₗ[ℚ] (Fin n → Fin n → ℚ) where
  toFun p a b :=
    if a = b then 2 * p.coeff (Finsupp.single a 2)
    else p.coeff (Finsupp.single a 1 + Finsupp.single b 1)
  map_add' p q := by
    ext a b
    dsimp only [Pi.add_apply]
    split_ifs <;> simp [MvPolynomial.coeff_add, mul_add]
  map_smul' c p := by
    ext a b
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [MvPolynomial.coeff_smul, smul_eq_mul, mul_left_comm]

private lemma Hmat_symm {n : ℕ} (p : R n) (a b : Fin n) : Hmat n p a b = Hmat n p b a := by
  change (if a = b then 2 * p.coeff (Finsupp.single a 2)
      else p.coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
    (if b = a then 2 * p.coeff (Finsupp.single b 2)
      else p.coeff (Finsupp.single b 1 + Finsupp.single a 1))
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab, if_neg (Ne.symm hab), add_comm]

private lemma Hmat_rename {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : R n) (a b : Fin n) :
    Hmat n (rename σ p) a b = Hmat n p (σ⁻¹ a) (σ⁻¹ b) := by
  change (if a = b then 2 * (rename σ p).coeff (Finsupp.single a 2)
      else (rename σ p).coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
    (if σ⁻¹ a = σ⁻¹ b then 2 * p.coeff (Finsupp.single (σ⁻¹ a) 2)
      else p.coeff (Finsupp.single (σ⁻¹ a) 1 + Finsupp.single (σ⁻¹ b) 1))
  by_cases hab : a = b
  · subst hab
    simp [coeff_rename_single]
  · have hne : σ⁻¹ a ≠ σ⁻¹ b := fun h => hab (σ⁻¹.injective h)
    rw [if_neg hab, if_neg hne, coeff_rename_single_add_single]

private def centerMat (n : ℕ) : (Fin n → Fin n → ℚ) →ₗ[ℚ] (Fin n → Fin n → ℚ) where
  toFun A a b :=
    A a b - (1 / (n : ℚ)) * ∑ c : Fin n, A a c -
      (1 / (n : ℚ)) * ∑ c : Fin n, A c b +
      (1 / (n : ℚ) ^ 2) * ∑ c : Fin n, ∑ d : Fin n, A c d
  map_add' A B := by
    ext a b
    dsimp only [Pi.add_apply]
    simp only [Finset.sum_add_distrib]
    ring
  map_smul' r A := by
    ext a b
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp only [← Finset.mul_sum]
    ring

private def projMat (n : ℕ) (a b : Fin n) : ℚ :=
  (if a = b then (1 : ℚ) else 0) - 1 / (n : ℚ)

private def traceFreeMat (n : ℕ) : (Fin n → Fin n → ℚ) →ₗ[ℚ] (Fin n → Fin n → ℚ) where
  toFun B a b :=
    B a b - ((∑ c : Fin n, B c c) / ((n : ℚ) - 1)) * projMat n a b
  map_add' A B := by
    ext a b
    dsimp only [Pi.add_apply]
    rw [Finset.sum_add_distrib]
    ring
  map_smul' r B := by
    ext a b
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum]
    ring

private noncomputable def T (n : ℕ) : R n →ₗ[ℚ] (Fin n → Fin n → ℚ) :=
  traceFreeMat n ∘ₗ centerMat n ∘ₗ Hmat n

private lemma centerMat_row_sum (n : ℕ) (hn : 3 ≤ n) (A : Fin n → Fin n → ℚ) (a : Fin n) :
    ∑ b : Fin n, centerMat n A a b = 0 := by
  change ∑ b : Fin n, (A a b - (1 / (n : ℚ)) * ∑ c : Fin n, A a c -
      (1 / (n : ℚ)) * ∑ c : Fin n, A c b +
      (1 / (n : ℚ) ^ 2) * ∑ c : Fin n, ∑ d : Fin n, A c d) = 0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun b c => A c b)]
  have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
  field_simp [hn0]
  ring

private lemma centerMat_col_sum (n : ℕ) (hn : 3 ≤ n) (A : Fin n → Fin n → ℚ) (b : Fin n) :
    ∑ a : Fin n, centerMat n A a b = 0 := by
  change ∑ a : Fin n, (A a b - (1 / (n : ℚ)) * ∑ c : Fin n, A a c -
      (1 / (n : ℚ)) * ∑ c : Fin n, A c b +
      (1 / (n : ℚ) ^ 2) * ∑ c : Fin n, ∑ d : Fin n, A c d) = 0
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
  field_simp [hn0]
  ring

private lemma projMat_row_sum (n : ℕ) (hn : 3 ≤ n) (a : Fin n) :
    ∑ b : Fin n, projMat n a b = 0 := by
  unfold projMat
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq Finset.univ a]
  simp [nat_cast_ne_zero hn]

private lemma projMat_col_sum (n : ℕ) (hn : 3 ≤ n) (b : Fin n) :
    ∑ a : Fin n, projMat n a b = 0 := by
  unfold projMat
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b]
  simp [nat_cast_ne_zero hn]

private lemma projMat_trace (n : ℕ) (hn : 3 ≤ n) :
    ∑ c : Fin n, projMat n c c = (n : ℚ) - 1 := by
  unfold projMat
  simp only [ite_true, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
  field_simp [hn0]

private lemma T_row_sum (n : ℕ) (hn : 3 ≤ n) (p : R n) (a : Fin n) :
    ∑ b : Fin n, T n p a b = 0 := by
  change ∑ b : Fin n, (centerMat n (Hmat n p) a b -
      ((∑ c : Fin n, centerMat n (Hmat n p) c c) / ((n : ℚ) - 1)) * projMat n a b) = 0
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, centerMat_row_sum n hn, projMat_row_sum n hn]
  ring

private lemma T_col_sum (n : ℕ) (hn : 3 ≤ n) (p : R n) (b : Fin n) :
    ∑ a : Fin n, T n p a b = 0 := by
  change ∑ a : Fin n, (centerMat n (Hmat n p) a b -
      ((∑ c : Fin n, centerMat n (Hmat n p) c c) / ((n : ℚ) - 1)) * projMat n a b) = 0
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, centerMat_col_sum n hn, projMat_col_sum n hn]
  ring

private lemma centerMat_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (A : Fin n → Fin n → ℚ)
    (a b : Fin n) :
    centerMat n (fun i j => A (σ⁻¹ i) (σ⁻¹ j)) a b = centerMat n A (σ⁻¹ a) (σ⁻¹ b) := by
  change A (σ⁻¹ a) (σ⁻¹ b) - (1 / (n : ℚ)) * ∑ c : Fin n, A (σ⁻¹ a) (σ⁻¹ c) -
      (1 / (n : ℚ)) * ∑ c : Fin n, A (σ⁻¹ c) (σ⁻¹ b) +
      (1 / (n : ℚ) ^ 2) * ∑ c : Fin n, ∑ d : Fin n, A (σ⁻¹ c) (σ⁻¹ d) =
    A (σ⁻¹ a) (σ⁻¹ b) - (1 / (n : ℚ)) * ∑ c : Fin n, A (σ⁻¹ a) c -
      (1 / (n : ℚ)) * ∑ c : Fin n, A c (σ⁻¹ b) +
      (1 / (n : ℚ) ^ 2) * ∑ c : Fin n, ∑ d : Fin n, A c d
  have h1 : ∑ c : Fin n, A (σ⁻¹ a) (σ⁻¹ c) = ∑ c : Fin n, A (σ⁻¹ a) c :=
    Equiv.sum_comp σ⁻¹ (fun c => A (σ⁻¹ a) c)
  have h2 : ∑ c : Fin n, A (σ⁻¹ c) (σ⁻¹ b) = ∑ c : Fin n, A c (σ⁻¹ b) :=
    Equiv.sum_comp σ⁻¹ (fun c => A c (σ⁻¹ b))
  have h3 : ∑ c : Fin n, ∑ d : Fin n, A (σ⁻¹ c) (σ⁻¹ d) = ∑ c : Fin n, ∑ d : Fin n, A c d := by
    trans ∑ c : Fin n, ∑ d : Fin n, A (σ⁻¹ c) d
    · refine Finset.sum_congr rfl fun c _ => Equiv.sum_comp σ⁻¹ (fun d => A (σ⁻¹ c) d)
    · exact Equiv.sum_comp σ⁻¹ (fun c => ∑ d : Fin n, A c d)
  rw [h1, h2, h3]

private lemma traceFreeMat_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) (B : Fin n → Fin n → ℚ)
    (a b : Fin n) :
    traceFreeMat n (fun i j => B (σ⁻¹ i) (σ⁻¹ j)) a b = traceFreeMat n B (σ⁻¹ a) (σ⁻¹ b) := by
  change B (σ⁻¹ a) (σ⁻¹ b) -
      ((∑ c : Fin n, B (σ⁻¹ c) (σ⁻¹ c)) / ((n : ℚ) - 1)) * projMat n a b =
    B (σ⁻¹ a) (σ⁻¹ b) -
      ((∑ c : Fin n, B c c) / ((n : ℚ) - 1)) * projMat n (σ⁻¹ a) (σ⁻¹ b)
  have htr : ∑ c : Fin n, B (σ⁻¹ c) (σ⁻¹ c) = ∑ c : Fin n, B c c :=
    Equiv.sum_comp σ⁻¹ (fun c => B c c)
  have hproj : projMat n (σ⁻¹ a) (σ⁻¹ b) = projMat n a b := by
    unfold projMat
    simp
  rw [htr, hproj]

private lemma T_rename (n : ℕ) (σ : Equiv.Perm (Fin n)) (p : R n) (a b : Fin n) :
    T n (rename σ p) a b = T n p (σ⁻¹ a) (σ⁻¹ b) := by
  change traceFreeMat n (centerMat n (Hmat n (rename σ p))) a b =
    traceFreeMat n (centerMat n (Hmat n p)) (σ⁻¹ a) (σ⁻¹ b)
  have hH : Hmat n (rename σ p) = fun i j => Hmat n p (σ⁻¹ i) (σ⁻¹ j) := by
    ext i j
    exact Hmat_rename σ p i j
  rw [hH]
  have hC : centerMat n (fun i j => Hmat n p (σ⁻¹ i) (σ⁻¹ j)) =
      fun i j => centerMat n (Hmat n p) (σ⁻¹ i) (σ⁻¹ j) := by
    ext i j
    exact centerMat_perm n σ (Hmat n p) i j
  rw [hC]
  exact traceFreeMat_perm n σ (centerMat n (Hmat n p)) a b

private lemma centerMat_const (n : ℕ) (hn : 3 ≤ n) (c : ℚ) :
    centerMat n (fun _ _ => c) = 0 := by
  ext a b
  change c - (1 / (n : ℚ)) * ∑ _ : Fin n, c -
      (1 / (n : ℚ)) * ∑ _ : Fin n, c +
      (1 / (n : ℚ) ^ 2) * ∑ _ : Fin n, ∑ _ : Fin n, c = 0
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
  field_simp [hn0]
  ring

private lemma centerMat_add_vec (n : ℕ) (hn : 3 ≤ n) (u : Fin n → ℚ) :
    centerMat n (fun a b => u a + u b) = 0 := by
  ext a b
  change (u a + u b) - (1 / (n : ℚ)) * ∑ c : Fin n, (u a + u c) -
      (1 / (n : ℚ)) * ∑ c : Fin n, (u c + u b) +
      (1 / (n : ℚ) ^ 2) * ∑ c : Fin n, ∑ d : Fin n, (u c + u d) = 0
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
  field_simp [hn0]
  ring

private lemma centerMat_idMat (n : ℕ) (hn : 3 ≤ n) :
    centerMat n (fun a b => if a = b then (1 : ℚ) else 0) = projMat n := by
  ext a b
  change (if a = b then (1 : ℚ) else 0) -
      (1 / (n : ℚ)) * ∑ c : Fin n, (if a = c then (1 : ℚ) else 0) -
      (1 / (n : ℚ)) * ∑ c : Fin n, (if c = b then (1 : ℚ) else 0) +
      (1 / (n : ℚ) ^ 2) * ∑ c : Fin n, ∑ d : Fin n, (if c = d then (1 : ℚ) else 0) =
    (if a = b then (1 : ℚ) else 0) - 1 / (n : ℚ)
  rw [Finset.sum_ite_eq Finset.univ a, Finset.sum_ite_eq' Finset.univ b]
  have hdiag : ∑ c : Fin n, ∑ d : Fin n, (if c = d then (1 : ℚ) else 0) = (n : ℚ) := by
    simp only [Finset.sum_ite_eq Finset.univ, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hdiag]
  simp only [Finset.mem_univ, ite_true]
  have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
  field_simp [hn0]
  ring

private lemma traceFreeMat_projMat (n : ℕ) (hn : 3 ≤ n) :
    traceFreeMat n (projMat n) = 0 := by
  ext a b
  change projMat n a b - ((∑ c : Fin n, projMat n c c) / ((n : ℚ) - 1)) * projMat n a b = 0
  rw [projMat_trace n hn]
  have hnm1 : (n : ℚ) - 1 ≠ 0 := nat_cast_sub_one_ne_zero hn
  rw [div_self hnm1, one_mul, sub_self]

private lemma T_mem_I (n : ℕ) (hn : 3 ≤ n) : ∀ p ∈ I n, T n p = 0 := by
  refine ker_I_of_mul_symm (T n) fun s hs hcs q => ?_
  have hs0 : s.coeff 0 = 0 := by
    rwa [← MvPolynomial.constantCoeff_eq]
  let a0 : Fin n := ⟨0, by omega⟩
  let a1 : Fin n := ⟨1, by omega⟩
  have ha01 : a0 ≠ a1 := by
    intro h
    have := congrArg Fin.val h
    simp [a0, a1] at this
  let q0 : ℚ := q.coeff 0
  let α : ℚ := s.coeff (Finsupp.single a0 1)
  let β : ℚ := s.coeff (Finsupp.single a0 2)
  let γ : ℚ := s.coeff (Finsupp.single a0 1 + Finsupp.single a1 1)
  let u : Fin n → ℚ := fun a => α * q.coeff (Finsupp.single a 1)
  have hH : Hmat n (q * s) =
      (q0 * (2 * β - γ)) • (fun a b : Fin n => if a = b then (1 : ℚ) else 0) +
        (fun _ _ : Fin n => q0 * γ) +
        (fun a b : Fin n => u a + u b) := by
    ext a b
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (if a = b then 2 * (q * s).coeff (Finsupp.single a 2)
        else (q * s).coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
      q0 * (2 * β - γ) * (if a = b then 1 else 0) + q0 * γ + (u a + u b)
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, coeff_mul_single_two, hs0, mul_zero, add_zero,
        isSymmetric_coeff_single hs a a0 2, isSymmetric_coeff_single hs a a0 1]
      dsimp only [q0, α, β, γ, u]
      ring
    · rw [if_neg hab, if_neg hab, coeff_mul_single_add_single q s hab, hs0, mul_zero, add_zero,
        isSymmetric_coeff_pair hs hab ha01,
        isSymmetric_coeff_single hs a a0 1, isSymmetric_coeff_single hs b a0 1]
      dsimp only [q0, α, β, γ, u]
      ring
  change traceFreeMat n (centerMat n (Hmat n (q * s))) = 0
  simp only [hH, map_add, map_smul, centerMat_idMat n hn, centerMat_const n hn,
    centerMat_add_vec n hn, traceFreeMat_projMat n hn, add_zero, smul_zero]

private noncomputable def Tbar (n : ℕ) (hn : 3 ≤ n) : H n 2 →ₗ[ℚ] (Fin n → Fin n → ℚ) :=
  (liftCoinv (T n) (T_mem_I n hn)).comp (H n 2).subtype

private lemma Tbar_row_sum (n : ℕ) (hn : 3 ≤ n) (x : H n 2) (a : Fin n) :
    ∑ b : Fin n, Tbar n hn x a b = 0 := by
  rcases x.2 with ⟨p, _, hpx⟩
  have h : Tbar n hn x = T n p := by
    change liftCoinv (T n) (T_mem_I n hn) (x : Coinv n) = T n p
    rw [← hpx, liftCoinv_mkₐ]
  rw [h]
  exact T_row_sum n hn p a

private lemma Tbar_col_sum (n : ℕ) (hn : 3 ≤ n) (x : H n 2) (b : Fin n) :
    ∑ a : Fin n, Tbar n hn x a b = 0 := by
  rcases x.2 with ⟨p, _, hpx⟩
  have h : Tbar n hn x = T n p := by
    change liftCoinv (T n) (T_mem_I n hn) (x : Coinv n) = T n p
    rw [← hpx, liftCoinv_mkₐ]
  rw [h]
  exact T_col_sum n hn p b

private lemma Tbar_act {n : ℕ} (hn : 3 ≤ n)
    (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j))
    (hact : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
      p ∈ homogeneousSubmodule (Fin n) ℚ j →
      Ideal.Quotient.mk (I n) p = (x : Coinv n) →
      ((act j σ x : H n j) : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p))
    (σ : Equiv.Perm (Fin n)) (x : H n 2) (a b : Fin n) :
    Tbar n hn (act 2 σ x) a b = Tbar n hn x (σ⁻¹ a) (σ⁻¹ b) := by
  rcases x.2 with ⟨p, hp, hpx⟩
  have h1 : Tbar n hn (act 2 σ x) = T n (rename σ p) := by
    change liftCoinv (T n) (T_mem_I n hn) ((act 2 σ x : H n 2) : Coinv n) = T n (rename σ p)
    rw [hact 2 σ x p hp hpx, liftCoinv_mk]
  have h2 : Tbar n hn x = T n p := by
    change liftCoinv (T n) (T_mem_I n hn) (x : Coinv n) = T n p
    rw [← hpx, liftCoinv_mkₐ]
  rw [h1, h2]
  exact T_rename n σ p a b

/-! ### Section 4: Injectivity of `Tbar` -/

private lemma finsupp_sum_eq_two {n : ℕ} (d : Fin n →₀ ℕ)
    (hd : d.sum (fun _ e => e) = 2) :
    (∃ a : Fin n, d = Finsupp.single a 2) ∨
      (∃ a b : Fin n, a ≠ b ∧ d = Finsupp.single a 1 + Finsupp.single b 1) := by
  have hne : d.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : d.sum (fun _ e => e) = 0 := by
      simp [Finsupp.sum, hempty]
    omega
  obtain ⟨a, ha⟩ := hne
  have ha_pos : 0 < d a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
  have hsplit : d a + ∑ x ∈ d.support.erase a, d x = 2 := by
    have hs : d.sum (fun _ e => e) = ∑ x ∈ d.support, d x := rfl
    rw [← Finset.add_sum_erase d.support (fun x => d x) ha] at hs
    omega
  rcases (show d a = 2 ∨ d a = 1 by omega) with ha2 | ha1
  · left
    refine ⟨a, ?_⟩
    have hrest : ∑ x ∈ d.support.erase a, d x = 0 := by omega
    have hzero : ∀ x ∈ d.support.erase a, d x = 0 := Finset.sum_eq_zero_iff.mp hrest
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha2]
    · rw [Finsupp.single_eq_of_ne hxa]
      by_contra hdx
      have hmem : x ∈ d.support.erase a :=
        Finset.mem_erase.mpr ⟨hxa, Finsupp.mem_support_iff.mpr hdx⟩
      exact hdx (hzero x hmem)
  · right
    have hrest1 : ∑ x ∈ d.support.erase a, d x = 1 := by omega
    have hne2 : (d.support.erase a).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hrest1
    obtain ⟨b, hb⟩ := hne2
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hb_pos : 0 < d b :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hb).2)
    have hsplit2 : d b + ∑ x ∈ (d.support.erase a).erase b, d x = 1 := by
      rw [Finset.add_sum_erase (d.support.erase a) (fun x => d x) hb]
      exact hrest1
    have hb1 : d b = 1 := by omega
    have hrest0 : ∑ x ∈ (d.support.erase a).erase b, d x = 0 := by omega
    have hzero : ∀ x ∈ (d.support.erase a).erase b, d x = 0 := Finset.sum_eq_zero_iff.mp hrest0
    refine ⟨a, b, hba.symm, ?_⟩
    ext x
    by_cases hxa : x = a
    · subst hxa
      simp [ha1, Finsupp.single_eq_of_ne hba.symm]
    · by_cases hxb : x = b
      · subst hxb
        simp [hb1, Finsupp.single_eq_of_ne hba]
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hxa,
          Finsupp.single_eq_of_ne hxb, add_zero]
        by_contra hdx
        have hmem : x ∈ (d.support.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finsupp.mem_support_iff.mpr hdx⟩⟩
        exact hdx (hzero x hmem)

private lemma eSq_mem_I (n : ℕ) : (∑ a : Fin n, (X a : R n) ^ 2) ∈ I n := by
  apply Ideal.subset_span
  refine ⟨fun σ => ?_, by simp⟩
  rw [map_sum]
  simp_rw [map_pow, MvPolynomial.rename_X]
  exact Equiv.sum_comp σ (fun a : Fin n => (X a : R n) ^ 2)

private lemma eSq_mem_homog (n : ℕ) :
    (∑ a : Fin n, (X a : R n) ^ 2) ∈ homogeneousSubmodule (Fin n) ℚ 2 := by
  apply Submodule.sum_mem
  intro a _
  rw [sq]
  exact (MvPolynomial.isHomogeneous_X ℚ a).mul (MvPolynomial.isHomogeneous_X ℚ a)

private lemma eOne_mem_I (n : ℕ) : (∑ a : Fin n, (X a : R n)) ∈ I n := by
  apply Ideal.subset_span
  refine ⟨fun σ => ?_, by simp⟩
  rw [map_sum]
  simp_rw [MvPolynomial.rename_X]
  exact Equiv.sum_comp σ (fun a : Fin n => (X a : R n))

private lemma eOne_mem_homog (n : ℕ) :
    (∑ a : Fin n, (X a : R n)) ∈ homogeneousSubmodule (Fin n) ℚ 1 := by
  apply Submodule.sum_mem
  intro a _
  exact MvPolynomial.isHomogeneous_X ℚ a

private lemma Hmat_eSq (n : ℕ) :
    Hmat n (∑ k : Fin n, (X k : R n) ^ 2) =
      (2 : ℚ) • (fun a b : Fin n => if a = b then (1 : ℚ) else 0) := by
  have hsq : ∀ k : Fin n, (X k : R n) ^ 2 = MvPolynomial.monomial (Finsupp.single k 2) 1 := by
    intro k
    rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← Finsupp.single_add]
  ext a b
  dsimp only [Pi.smul_apply, smul_eq_mul]
  change (if a = b then 2 * (∑ k : Fin n, (X k : R n) ^ 2).coeff (Finsupp.single a 2)
      else (∑ k : Fin n, (X k : R n) ^ 2).coeff (Finsupp.single a 1 + Finsupp.single b 1)) =
    2 * (if a = b then 1 else 0)
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, if_pos rfl, MvPolynomial.coeff_sum]
    simp_rw [hsq, MvPolynomial.coeff_monomial]
    have hiff : ∀ k : Fin n, (Finsupp.single k 2 = Finsupp.single a 2) ↔ k = a := by
      intro k
      constructor
      · intro h
        by_contra hne
        have := congrArg (fun f : Fin n →₀ ℕ => f k) h
        simp [Finsupp.single_eq_of_ne hne] at this
      · rintro rfl; rfl
    simp_rw [hiff]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simp
  · rw [if_neg hab, if_neg hab, MvPolynomial.coeff_sum]
    simp_rw [hsq, MvPolynomial.coeff_monomial]
    have hzero : ∀ k : Fin n, Finsupp.single k 2 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
      intro k h
      have ha := congrArg (fun f : Fin n →₀ ℕ => f a) h
      simp [Finsupp.single_eq_of_ne hab] at ha
      by_cases hka : k = a
      · subst hka; simp at ha
      · simp [Finsupp.single_eq_of_ne (Ne.symm hka)] at ha
    simp [hzero]

private lemma coeff_of_homog_ne {n j : ℕ} {p : R n}
    (hp : p ∈ homogeneousSubmodule (Fin n) ℚ j) {d : Fin n →₀ ℕ}
    (hd : d.sum (fun _ e => e) ≠ j) :
    p.coeff d = 0 := by
  by_contra hne
  have hdeg : d.sum (fun _ e => e) = j := by
    simpa [Finsupp.weight_apply] using hp hne
  exact hd hdeg

private lemma Tbar_injective (n : ℕ) (hn : 3 ≤ n) : Function.Injective (Tbar n hn) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rcases x.2 with ⟨p, hp, hpx⟩
  have hTp : T n p = 0 := by
    have h1 : Tbar n hn x = T n p := by
      change liftCoinv (T n) (T_mem_I n hn) (x : Coinv n) = T n p
      rw [← hpx, liftCoinv_mkₐ]
    rwa [← h1]
  let M' : Fin n → Fin n → ℚ := centerMat n (Hmat n p)
  let c : ℚ := (∑ a : Fin n, M' a a) / (2 * ((n : ℚ) - 1))
  let eSq : R n := ∑ a : Fin n, (X a : R n) ^ 2
  let p' : R n := p - C c * eSq
  have hp'_homog : p' ∈ homogeneousSubmodule (Fin n) ℚ 2 := by
    refine Submodule.sub_mem _ hp ?_
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ c (eSq_mem_homog n)
  have hM'p' : centerMat n (Hmat n p') = 0 := by
    have hsub : p' = p - c • eSq := by
      dsimp only [p']
      rw [MvPolynomial.smul_eq_C_mul]
    rw [hsub, map_sub, map_smul, map_sub, map_smul, Hmat_eSq n, map_smul, centerMat_idMat n hn]
    ext a b
    have hTpab := congrFun (congrFun hTp a) b
    change M' a b - ((∑ d : Fin n, M' d d) / ((n : ℚ) - 1)) * projMat n a b = 0 at hTpab
    change M' a b - c * (2 * projMat n a b) = 0
    have h2c : c * 2 = (∑ d : Fin n, M' d d) / ((n : ℚ) - 1) := by
      dsimp only [c]
      have hnm1 : (n : ℚ) - 1 ≠ 0 := nat_cast_sub_one_ne_zero hn
      field_simp [hnm1]
    calc
      M' a b - c * (2 * projMat n a b) = M' a b - (c * 2) * projMat n a b := by ring
      _ = M' a b - ((∑ d : Fin n, M' d d) / ((n : ℚ) - 1)) * projMat n a b := by rw [h2c]
      _ = 0 := hTpab
  let A : Fin n → Fin n → ℚ := Hmat n p'
  let u : Fin n → ℚ := fun a =>
    (1 / (n : ℚ)) * ∑ d : Fin n, A a d -
      (1 / (2 * (n : ℚ) ^ 2)) * ∑ d : Fin n, ∑ e : Fin n, A d e
  have hA_eq : ∀ a b : Fin n, A a b = u a + u b := by
    intro a b
    have h0 := congrFun (congrFun hM'p' a) b
    change A a b - (1 / (n : ℚ)) * ∑ d : Fin n, A a d -
        (1 / (n : ℚ)) * ∑ d : Fin n, A d b +
        (1 / (n : ℚ) ^ 2) * ∑ d : Fin n, ∑ e : Fin n, A d e = 0 at h0
    have hcol : ∑ d : Fin n, A d b = ∑ d : Fin n, A b d :=
      Finset.sum_congr rfl fun d _ => Hmat_symm p' d b
    rw [hcol] at h0
    dsimp only [u]
    have hhalf : 1 / (2 * (n : ℚ) ^ 2) + 1 / (2 * (n : ℚ) ^ 2) = 1 / (n : ℚ) ^ 2 := by
      have hn0 : (n : ℚ) ≠ 0 := nat_cast_ne_zero hn
      field_simp [hn0]
      ring
    have hsum : u a + u b = (1 / (n : ℚ)) * ∑ d : Fin n, A a d +
        (1 / (n : ℚ)) * ∑ d : Fin n, A b d -
        (1 / (n : ℚ) ^ 2) * ∑ d : Fin n, ∑ e : Fin n, A d e := by
      dsimp only [u]
      rw [← hhalf]
      ring
    dsimp only [u] at hsum
    linarith
  let qLin : R n := ∑ a : Fin n, C (u a) * X a
  let eOne : R n := ∑ b : Fin n, (X b : R n)
  have hqLin_homog : qLin ∈ homogeneousSubmodule (Fin n) ℚ 1 := by
    apply Submodule.sum_mem
    intro a _
    rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X ℚ a)
  have hprod_homog : qLin * eOne ∈ homogeneousSubmodule (Fin n) ℚ 2 :=
    hqLin_homog.mul (eOne_mem_homog n)
  have hqLin_coeff1 : ∀ a : Fin n, qLin.coeff (Finsupp.single a 1) = u a := by
    intro a
    dsimp only [qLin]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ b : Fin n,
        (C (u b) * X b).coeff (Finsupp.single a 1) = if b = a then u b else 0 := by
      intro b
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      split_ifs with h1 h2 h2
      · exact mul_one _
      · exfalso
        have := congrArg (fun f : Fin n →₀ ℕ => f b) h1
        simp [Finsupp.single_eq_of_ne h2] at this
      · subst h2; exact (h1 rfl).elim
      · simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simp
  have heOne_coeff1 : ∀ a : Fin n, eOne.coeff (Finsupp.single a 1) = 1 := by
    intro a
    dsimp only [eOne]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ b : Fin n,
        (X b : R n).coeff (Finsupp.single a 1) = if b = a then 1 else 0 := by
      intro b
      rw [MvPolynomial.coeff_X]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso
        have := congrArg (fun f : Fin n →₀ ℕ => f b) h1
        simp [Finsupp.single_eq_of_ne h2] at this
      · subst h2; exact (h1 rfl).elim
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simp
  have hqLin_coeff0 : qLin.coeff 0 = 0 :=
    coeff_of_homog_ne hqLin_homog (by simp)
  have heOne_coeff0 : eOne.coeff 0 = 0 :=
    coeff_of_homog_ne (eOne_mem_homog n) (by simp)
  have hp'_eq : p' = qLin * eOne := by
    ext d
    by_cases hdeg : d.sum (fun _ e => e) = 2
    · rcases finsupp_sum_eq_two d hdeg with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
      · rw [coeff_mul_single_two, hqLin_coeff0, heOne_coeff0, zero_mul, mul_zero,
          zero_add, add_zero, hqLin_coeff1 a, heOne_coeff1 a, mul_one]
        have hAa := hA_eq a a
        change (if a = a then 2 * p'.coeff (Finsupp.single a 2)
          else p'.coeff (Finsupp.single a 1 + Finsupp.single a 1)) = u a + u a at hAa
        simp only [ite_true] at hAa
        linarith
      · rw [coeff_mul_single_add_single qLin eOne hab, hqLin_coeff0, heOne_coeff0,
          zero_mul, mul_zero, zero_add, add_zero,
          hqLin_coeff1 a, heOne_coeff1 b, hqLin_coeff1 b, heOne_coeff1 a, mul_one, mul_one]
        have hAab := hA_eq a b
        change (if a = b then 2 * p'.coeff (Finsupp.single a 2)
          else p'.coeff (Finsupp.single a 1 + Finsupp.single b 1)) = u a + u b at hAab
        rwa [if_neg hab] at hAab
    · rw [coeff_of_homog_ne hp'_homog hdeg, coeff_of_homog_ne hprod_homog hdeg]
  have hp_mem : p ∈ I n := by
    have hp'_mem : p' ∈ I n := by
      rw [hp'_eq]
      exact Ideal.mul_mem_left (I n) qLin (eOne_mem_I n)
    have hce_mem : C c * eSq ∈ I n := Ideal.mul_mem_left (I n) (C c) (eSq_mem_I n)
    have hp_add : p = p' + C c * eSq := by
      dsimp only [p']
      ring
    rw [hp_add]
    exact Ideal.add_mem _ hp'_mem hce_mem
  apply Subtype.ext
  change (x : Coinv n) = 0
  rw [← hpx]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem

/-! ### Section 5: Lift `Tbar` into `V n ⊗[ℚ] V n` and compose with `ι₁ ⊗ ι₁` -/

private noncomputable def rowVec (n : ℕ) (hn : 3 ≤ n) (a : Fin n) : H n 2 →ₗ[ℚ] V n where
  toFun x := ⟨fun b => Tbar n hn x a b, Tbar_row_sum n hn x a⟩
  map_add' x y := by
    apply Subtype.ext
    ext b
    change Tbar n hn (x + y) a b = Tbar n hn x a b + Tbar n hn y a b
    rw [map_add]
    rfl
  map_smul' c x := by
    apply Subtype.ext
    ext b
    change Tbar n hn (c • x) a b = c * Tbar n hn x a b
    rw [map_smul]
    rfl

private noncomputable def liftMat (n : ℕ) (hn : 3 ≤ n) : H n 2 →ₗ[ℚ] (V n ⊗[ℚ] V n) :=
  ∑ a : Fin n, (TensorProduct.mk ℚ (V n) (V n) (projVec n hn a)).comp (rowVec n hn a)

private lemma liftMat_apply (n : ℕ) (hn : 3 ≤ n) (x : H n 2) :
    liftMat n hn x = ∑ a : Fin n, projVec n hn a ⊗ₜ[ℚ] rowVec n hn a x := by
  simp [liftMat, LinearMap.sum_apply]

private noncomputable def evalMat (n : ℕ) : (V n ⊗[ℚ] V n) →ₗ[ℚ] (Fin n → Fin n → ℚ) :=
  TensorProduct.lift
    { toFun := fun v =>
        { toFun := fun w i j => v.1 i * w.1 j
          map_add' := fun w₁ w₂ => by ext i j; simp [mul_add]
          map_smul' := fun c w => by
            ext i j
            change v.1 i * (c * w.1 j) = c * (v.1 i * w.1 j)
            ring }
      map_add' := fun v₁ v₂ => by ext w i j; simp [add_mul]
      map_smul' := fun c v => by
        ext w i j
        change (c * v.1 i) * w.1 j = c * (v.1 i * w.1 j)
        ring }

private lemma evalMat_comp_liftMat (n : ℕ) (hn : 3 ≤ n) :
    evalMat n ∘ₗ liftMat n hn = Tbar n hn := by
  ext x i j
  simp only [LinearMap.comp_apply, liftMat_apply]
  rw [map_sum]
  simp only [Finset.sum_apply]
  have hterm : ∀ a : Fin n,
      evalMat n (projVec n hn a ⊗ₜ[ℚ] rowVec n hn a x) i j =
        ((if i = a then (1 : ℚ) else 0) - 1 / (n : ℚ)) * Tbar n hn x a j := fun _ => rfl
  simp_rw [hterm, sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Tbar_col_sum n hn x j, mul_zero, sub_zero]
  have hite : ∀ a : Fin n,
      (if i = a then (1 : ℚ) else 0) * Tbar n hn x a j =
        if a = i then Tbar n hn x a j else 0 := by
    intro a
    by_cases h : a = i
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
  simp_rw [hite]
  rw [Finset.sum_ite_eq' Finset.univ i]
  simp

private lemma liftMat_injective (n : ℕ) (hn : 3 ≤ n) :
    Function.Injective (liftMat n hn) := by
  intro x y hxy
  apply Tbar_injective n hn
  have hx := LinearMap.congr_fun (evalMat_comp_liftMat n hn) x
  have hy := LinearMap.congr_fun (evalMat_comp_liftMat n hn) y
  simp only [LinearMap.comp_apply] at hx hy
  rw [← hx, ← hy, hxy]

private lemma liftMat_equivariant {n : ℕ} (hn : 3 ≤ n)
    (act : ∀ j : ℕ, Equiv.Perm (Fin n) → (H n j →ₗ[ℚ] H n j))
    (hact : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)) (x : H n j) (p : R n),
      p ∈ homogeneousSubmodule (Fin n) ℚ j →
      Ideal.Quotient.mk (I n) p = (x : Coinv n) →
      ((act j σ x : H n j) : Coinv n) = Ideal.Quotient.mk (I n) (rename σ p))
    (σ : Equiv.Perm (Fin n)) :
    liftMat n hn ∘ₗ act 2 σ = TensorProduct.map (permV n σ) (permV n σ) ∘ₗ liftMat n hn := by
  ext x
  simp only [LinearMap.comp_apply, liftMat_apply]
  rw [map_sum]
  simp_rw [TensorProduct.map_tmul]
  have hterm : ∀ a : Fin n,
      projVec n hn a ⊗ₜ[ℚ] rowVec n hn a (act 2 σ x) =
        permV n σ (projVec n hn (σ⁻¹ a)) ⊗ₜ[ℚ] permV n σ (rowVec n hn (σ⁻¹ a) x) := by
    intro a
    have hp : projVec n hn a = permV n σ (projVec n hn (σ⁻¹ a)) := by
      rw [permV_projVec n hn σ (σ⁻¹ a)]
      change projVec n hn a = projVec n hn (σ (σ.symm a))
      rw [σ.apply_symm_apply]
    have hr : rowVec n hn a (act 2 σ x) = permV n σ (rowVec n hn (σ⁻¹ a) x) := by
      apply Subtype.ext
      ext b
      exact Tbar_act hn act hact σ x a b
    rw [hp, hr]
  simp_rw [hterm]
  exact Equiv.sum_comp σ⁻¹
    (fun c : Fin n => permV n σ (projVec n hn c) ⊗ₜ[ℚ] permV n σ (rowVec n hn c x))

private lemma main_H1 : OMA.R_arxiv_2205_05408_R1.H1 := by
  intro n hn act hact
  let f : (H n 0 ⊗[ℚ] H n 2) →ₗ[ℚ] (H n 1 ⊗[ℚ] H n 1) :=
    TensorProduct.map (iota1 n) (iota1 n) ∘ₗ liftMat n hn ∘ₗ e0 n
  refine ⟨f, ?_, ?_⟩
  · exact (map_iota1_injective n hn).comp ((liftMat_injective n hn).comp (e0_injective n))
  · intro σ
    have h1 : e0 n ∘ₗ TensorProduct.map (act 0 σ) (act 2 σ) = act 2 σ ∘ₗ e0 n :=
      e0_equivariant act hact σ
    have h2 : liftMat n hn ∘ₗ act 2 σ =
        TensorProduct.map (permV n σ) (permV n σ) ∘ₗ liftMat n hn :=
      liftMat_equivariant hn act hact σ
    have h3 : TensorProduct.map (iota1 n) (iota1 n) ∘ₗ
          TensorProduct.map (permV n σ) (permV n σ) =
        TensorProduct.map (act 1 σ) (act 1 σ) ∘ₗ TensorProduct.map (iota1 n) (iota1 n) := by
      rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, iota1_equivariant act hact σ]
    dsimp only [f]
    calc
      (TensorProduct.map (iota1 n) (iota1 n) ∘ₗ liftMat n hn ∘ₗ e0 n) ∘ₗ
          TensorProduct.map (act 0 σ) (act 2 σ)
        = TensorProduct.map (iota1 n) (iota1 n) ∘ₗ liftMat n hn ∘ₗ
            (e0 n ∘ₗ TensorProduct.map (act 0 σ) (act 2 σ)) := by
            simp [LinearMap.comp_assoc]
      _ = TensorProduct.map (iota1 n) (iota1 n) ∘ₗ liftMat n hn ∘ₗ (act 2 σ ∘ₗ e0 n) := by
            rw [h1]
      _ = TensorProduct.map (iota1 n) (iota1 n) ∘ₗ (liftMat n hn ∘ₗ act 2 σ) ∘ₗ e0 n := by
            simp [LinearMap.comp_assoc]
      _ = TensorProduct.map (iota1 n) (iota1 n) ∘ₗ
            (TensorProduct.map (permV n σ) (permV n σ) ∘ₗ liftMat n hn) ∘ₗ e0 n := by
            rw [h2]
      _ = (TensorProduct.map (iota1 n) (iota1 n) ∘ₗ
            TensorProduct.map (permV n σ) (permV n σ)) ∘ₗ liftMat n hn ∘ₗ e0 n := by
            simp [LinearMap.comp_assoc]
      _ = (TensorProduct.map (act 1 σ) (act 1 σ) ∘ₗ TensorProduct.map (iota1 n) (iota1 n)) ∘ₗ
            liftMat n hn ∘ₗ e0 n := by
            rw [h3]
      _ = TensorProduct.map (act 1 σ) (act 1 σ) ∘ₗ
            (TensorProduct.map (iota1 n) (iota1 n) ∘ₗ liftMat n hn ∘ₗ e0 n) := by
            simp [LinearMap.comp_assoc]

end OMA.Proof_arxiv_2205_05408_R1_H1

theorem OMA.solution : OMA.R_arxiv_2205_05408_R1.H1 :=
  OMA.Proof_arxiv_2205_05408_R1_H1.main_H1
