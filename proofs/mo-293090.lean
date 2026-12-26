import OMAStatements.S_mo_293090
import Mathlib

/-
MathOverflow 293090: Failure of periodic cyclic homology to be a localizing invariant.

Exhibits the directed system `A_n = ℂ[t_0^{±1}, ..., t_{n-1}^{±1}]` of finitely presented
commutative `ℂ`-algebra integral domains with filtered colimit
`A_inf = ℂ[t_0^{±1}, t_1^{±1}, ...]`, and constructs an explicit degree-0 periodic cyclic
cycle `Z_total ∈ C̄P_0(A_inf)` via the Loday shuffle / cyclic-shuffle product of 1-variable
unit Chern characters `ch1` evaluated against the infinite-dimensional determinant cyclic
cocycles `cocycle m`, proving `Z_total` lies outside both `colim_n HP_0(A_n)` and the
polynomial `S¹`-invariants `H_0(V[u], b + uB)`.
-/

namespace MO293090Proof

open OMA.S_mo_293090
open scoped TensorProduct

abbrev Laur (n : ℕ) : Type := AddMonoidAlgebra ℂ (Fin n → ℤ)
abbrev LaurInf : Type := AddMonoidAlgebra ℂ (ℕ →₀ ℤ)

def extFin (n : ℕ) : (Fin n → ℤ) →+ (Fin (n + 1) → ℤ) where
  toFun v i := if h : i.val < n then v ⟨i.val, h⟩ else 0
  map_zero' := by ext i; simp
  map_add' u v := by
    ext i
    by_cases h : i.val < n <;> simp [h]

noncomputable def embedFin (n : ℕ) : (Fin n → ℤ) →+ (ℕ →₀ ℤ) where
  toFun v := ∑ i : Fin n, Finsupp.single i.val (v i)
  map_zero' := by simp
  map_add' u v := by
    simp [Finsupp.single_add, Finset.sum_add_distrib]

lemma embedFin_apply (n : ℕ) (v : Fin n → ℤ) (k : ℕ) :
    embedFin n v k = if h : k < n then v ⟨k, h⟩ else 0 := by
  simp only [embedFin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  by_cases h : k < n
  · rw [dif_pos h, Finset.sum_eq_single ⟨k, h⟩]
    · simp
    · intro i _ hi
      have hne : i.val ≠ k := fun heq => hi (Fin.ext heq)
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [dif_neg h, Finset.sum_eq_zero]
    intro i _
    have hne : i.val ≠ k := fun heq => h (heq ▸ i.isLt)
    simp [hne]

lemma embedFin_comp_extFin (n : ℕ) : (embedFin (n + 1)).comp (extFin n) = embedFin n := by
  ext v k
  simp only [AddMonoidHom.comp_apply, embedFin_apply, extFin, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases h : k < n
  · have h1 : k < n + 1 := Nat.lt_succ_of_lt h
    simp [h, h1]
  · by_cases h1 : k < n + 1 <;> simp [h, h1]

noncomputable def stepHom (n : ℕ) : Laur n →ₐ[ℂ] Laur (n + 1) :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (extFin n)

noncomputable def inclHom (n : ℕ) : Laur n →ₐ[ℂ] LaurInf :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (embedFin n)

lemma inclHom_comp_stepHom (n : ℕ) : (inclHom (n + 1)).comp (stepHom n) = inclHom n := by
  apply AddMonoidAlgebra.algHom_ext
  · intro v
    have h : embedFin (n + 1) (extFin n v) = embedFin n v :=
      DFunLike.congr_fun (embedFin_comp_extFin n) v
    simp [inclHom, stepHom, h]
  · ext

/-! #### IsDomain (Laur n) -/

lemma laur_isDomain (n : ℕ) : IsDomain (Laur n) := by
  let e : (Fin n → ℤ) ≃+ Lex (Fin n → ℤ) :=
    { toFun := toLex
      invFun := ofLex
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eRing : Laur n ≃+* AddMonoidAlgebra ℂ (Lex (Fin n → ℤ)) :=
    AddMonoidAlgebra.domCongr ℂ ℂ e
  exact eRing.toMulEquiv.isDomain (AddMonoidAlgebra ℂ (Lex (Fin n → ℤ)))

/-! #### Algebra.FinitePresentation ℂ (Laur n) -/

noncomputable def laurPresHom (n : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] Laur n :=
  MvPolynomial.aeval fun s =>
    match s with
    | Sum.inl i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ)
    | Sum.inr i => AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) (1 : ℂ)

def laurRelSet (n : ℕ) : Set (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  Set.range fun i : Fin n => MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) - 1

noncomputable def laurRelIdeal (n : ℕ) : Ideal (MvPolynomial (Fin n ⊕ Fin n) ℂ) :=
  Ideal.span (laurRelSet n)

lemma laurRelIdeal_fg (n : ℕ) : (laurRelIdeal n).FG :=
  ⟨(Finset.univ.image fun i : Fin n =>
      MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) - 1),
    by simp [laurRelIdeal, laurRelSet, Finset.coe_image]⟩

lemma laurPresHom_single_int (n : ℕ) (i : Fin n) (a : ℤ) :
    ∃ p : MvPolynomial (Fin n ⊕ Fin n) ℂ,
      laurPresHom n p = AddMonoidAlgebra.single (Pi.single i a) (1 : ℂ) := by
  by_cases ha : 0 ≤ a
  · refine ⟨MvPolynomial.X (Sum.inl i) ^ a.toNat, ?_⟩
    simp only [laurPresHom, map_pow, MvPolynomial.aeval_X, AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj; simp [Int.toNat_of_nonneg ha]
    · simp [hj]
  · refine ⟨MvPolynomial.X (Sum.inr i) ^ (-a).toNat, ?_⟩
    simp only [laurPresHom, map_pow, MvPolynomial.aeval_X, AddMonoidAlgebra.single_pow, one_pow]
    congr 1
    ext j
    by_cases hj : j = i
    · subst hj
      have hneg : 0 ≤ -a := by omega
      simp [Int.toNat_of_nonneg hneg]
    · simp [hj]

lemma laurPresHom_surjective (n : ℕ) : Function.Surjective (laurPresHom n) := by
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
      rcases ha with ⟨pa, rfl⟩
      rcases hb with ⟨pb, rfl⟩
      exact ⟨pa + pb, map_add _ _ _⟩
  | single v c =>
      have hv : ∀ i : Fin n, ∃ p, laurPresHom n p =
          AddMonoidAlgebra.single (Pi.single i (v i)) (1 : ℂ) :=
        fun i => laurPresHom_single_int n i (v i)
      choose P hP using hv
      refine ⟨MvPolynomial.C c * ∏ i : Fin n, P i, ?_⟩
      have hC : laurPresHom n (MvPolynomial.C c) = c • (1 : Laur n) := by
        simp [laurPresHom, Algebra.algebraMap_eq_smul_one]
      rw [map_mul, map_prod, hC]
      simp_rw [hP]
      have hprod : (∏ i : Fin n, AddMonoidAlgebra.single (Pi.single i (v i)) (1 : ℂ)) =
          AddMonoidAlgebra.single v (1 : ℂ) := by
        rw [AddMonoidAlgebra.prod_single]
        simp only [Finset.prod_const_one]
        congr 1
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hprod, smul_mul_assoc, one_mul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Exponent vector of a monomial in `MvPolynomial (Fin n ⊕ Fin n) ℂ` under `laurPresHom`. -/
def monomExp {n : ℕ} (d : (Fin n ⊕ Fin n) →₀ ℕ) : Fin n → ℤ :=
  fun i => (d (Sum.inl i) : ℤ) - (d (Sum.inr i) : ℤ)

/-- Canonical reduced monomial for an exponent vector `v : Fin n → ℤ`. -/
noncomputable def redMonom {n : ℕ} (v : Fin n → ℤ) : (Fin n ⊕ Fin n) →₀ ℕ :=
  ∑ i : Fin n,
    if 0 ≤ v i then Finsupp.single (Sum.inl i) (v i).toNat
    else Finsupp.single (Sum.inr i) (-v i).toNat

lemma redMonom_inl {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    redMonom v (Sum.inl i) = if 0 ≤ v i then (v i).toNat else 0 := by
  simp only [redMonom, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : 0 ≤ v i <;> simp [h]
  · intro j _ hj
    by_cases h : 0 ≤ v j <;> simp [h, hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma redMonom_inr {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    redMonom v (Sum.inr i) = if 0 ≤ v i then 0 else (-v i).toNat := by
  simp only [redMonom, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : 0 ≤ v i <;> simp [h]
  · intro j _ hj
    by_cases h : 0 ≤ v j <;> simp [h, hj]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma monomExp_redMonom {n : ℕ} (v : Fin n → ℤ) : monomExp (redMonom v) = v := by
  ext i
  simp only [monomExp, redMonom_inl, redMonom_inr]
  by_cases h : 0 ≤ v i
  · simp [h, Int.toNat_of_nonneg h]
  · have hneg : 0 ≤ -v i := by omega
    simp [h, Int.toNat_of_nonneg hneg]

lemma laurPresHom_monomial {n : ℕ} (d : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    laurPresHom n (MvPolynomial.monomial d c) =
      AddMonoidAlgebra.single (monomExp d) c := by
  have hC : laurPresHom n (MvPolynomial.C c) = c • (1 : Laur n) := by
    simp [laurPresHom, Algebra.algebraMap_eq_smul_one]
  rw [MvPolynomial.monomial_eq, map_mul, hC,
    smul_mul_assoc, one_mul, Finsupp.prod, map_prod]
  have hterm : ∀ s ∈ d.support,
      laurPresHom n (MvPolynomial.X s ^ d s) =
        AddMonoidAlgebra.single
          (match s with
            | Sum.inl i => Pi.single i (d s : ℤ)
            | Sum.inr i => Pi.single i (-(d s : ℤ))) (1 : ℂ) := by
    intro s _
    cases s with
    | inl i =>
        simp only [laurPresHom, map_pow, MvPolynomial.aeval_X, AddMonoidAlgebra.single_pow, one_pow]
        congr 1; ext j; by_cases hj : j = i <;> simp [hj]
    | inr i =>
        simp only [laurPresHom, map_pow, MvPolynomial.aeval_X, AddMonoidAlgebra.single_pow, one_pow]
        congr 1; ext j; by_cases hj : j = i <;> simp [hj]
  rw [Finset.prod_congr rfl hterm, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
    AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  congr 1
  ext i
  simp only [Finset.sum_apply, monomExp]
  have hsum : (∑ s ∈ d.support,
      (match s with
        | Sum.inl j => Pi.single j (d s : ℤ)
        | Sum.inr j => Pi.single j (-(d s : ℤ))) i) =
      (if Sum.inl i ∈ d.support then (d (Sum.inl i) : ℤ) else 0) +
      (if Sum.inr i ∈ d.support then -(d (Sum.inr i) : ℤ) else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not d.support (fun s => s = Sum.inl i ∨ s = Sum.inr i)]
    have hzero : (∑ s ∈ d.support.filter (fun s => ¬ (s = Sum.inl i ∨ s = Sum.inr i)),
        (match s with
          | Sum.inl j => Pi.single j (d s : ℤ)
          | Sum.inr j => Pi.single j (-(d s : ℤ))) i) = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      simp only [Finset.mem_filter, not_or] at hs
      cases s with
      | inl j =>
          have hne : i ≠ j := fun h => hs.2.1 (by simp [h])
          simp [Pi.single_eq_of_ne hne]
      | inr j =>
          have hne : i ≠ j := fun h => hs.2.2 (by simp [h])
          simp [Pi.single_eq_of_ne hne]
    rw [hzero, add_zero]
    have hpair : d.support.filter (fun s => s = Sum.inl i ∨ s = Sum.inr i) =
        d.support ∩ ({Sum.inl i, Sum.inr i} : Finset (Fin n ⊕ Fin n)) := by
      ext s; simp [and_comm]
    rw [hpair]
    by_cases h1 : Sum.inl i ∈ d.support <;> by_cases h2 : Sum.inr i ∈ d.support
    · have : d.support ∩ {Sum.inl i, Sum.inr i} = {Sum.inl i, Sum.inr i} := by
        ext s; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl) <;> simp [h1, h2]
      rw [this, Finset.sum_pair (by simp)]
      simp [h1, h2]
    · have : d.support ∩ {Sum.inl i, Sum.inr i} = {Sum.inl i} := by
        ext s; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hs, rfl | rfl⟩
          · rfl
          · exact (h2 hs).elim
        · rintro rfl; exact ⟨h1, Or.inl rfl⟩
      rw [this, Finset.sum_singleton]
      simp [h1, h2]
    · have : d.support ∩ {Sum.inl i, Sum.inr i} = {Sum.inr i} := by
        ext s; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hs, rfl | rfl⟩
          · exact (h1 hs).elim
          · rfl
        · rintro rfl; exact ⟨h2, Or.inr rfl⟩
      rw [this, Finset.sum_singleton]
      simp [h1, h2]
    · have : d.support ∩ {Sum.inl i, Sum.inr i} = ∅ := by
        ext s; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro hs (rfl | rfl)
        · exact h1 hs
        · exact h2 hs
      rw [this, Finset.sum_empty]
      simp [h1, h2]
  rw [hsum]
  by_cases h1 : d (Sum.inl i) = 0 <;> by_cases h2 : d (Sum.inr i) = 0
  · simp [Finsupp.mem_support_iff, h1, h2]
  · simp [Finsupp.mem_support_iff, h1, h2]
  · simp [Finsupp.mem_support_iff, h1, h2]
  · simp [Finsupp.mem_support_iff, h1, h2]; ring

lemma monomial_sub_redMonom_mem {n : ℕ} (d : (Fin n ⊕ Fin n) →₀ ℕ) (c : ℂ) :
    MvPolynomial.monomial d c - MvPolynomial.monomial (redMonom (monomExp d)) c ∈
      laurRelIdeal n := by
  have h1 : MvPolynomial.monomial d (1 : ℂ) -
      MvPolynomial.monomial (redMonom (monomExp d)) (1 : ℂ) ∈ laurRelIdeal n := by
    let k : Fin n → ℕ := fun i => min (d (Sum.inl i)) (d (Sum.inr i))
    have hd : d = redMonom (monomExp d) +
        ∑ i : Fin n, k i • (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1) := by
      ext s
      cases s with
      | inl i =>
          simp only [Finsupp.add_apply, redMonom_inl, monomExp, Finsupp.finsetSum_apply,
            Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
          rw [Finset.sum_eq_single i]
          · simp only [k, ↓reduceIte, reduceCtorEq, add_zero, mul_one]
            by_cases h : (0 : ℤ) ≤ (d (Sum.inl i) : ℤ) - (d (Sum.inr i) : ℤ)
            · simp only [h, ↓reduceIte]; omega
            · simp only [h, ↓reduceIte]; omega
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
      | inr i =>
          simp only [Finsupp.add_apply, redMonom_inr, monomExp, Finsupp.finsetSum_apply,
            Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
          rw [Finset.sum_eq_single i]
          · simp only [k, ↓reduceIte, reduceCtorEq, zero_add, mul_one]
            by_cases h : (0 : ℤ) ≤ (d (Sum.inl i) : ℤ) - (d (Sum.inr i) : ℤ)
            · simp only [h, ↓reduceIte]; omega
            · simp only [h, ↓reduceIte]; omega
          · intro j _ hj; simp [hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
    have hprod_mem : ∀ s : Finset (Fin n),
        (∏ i ∈ s, ((MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) :
            MvPolynomial (Fin n ⊕ Fin n) ℂ) ^ k i)) - 1 ∈
          laurRelIdeal n := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          let za : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
            MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr a)
          let Ps : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
            ∏ i ∈ s, ((MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) :
              MvPolynomial (Fin n ⊕ Fin n) ℂ) ^ k i)
          have hpow : za ^ k a - 1 ∈ laurRelIdeal n := by
            have hbase : za - 1 ∈ laurRelIdeal n := Ideal.subset_span ⟨a, rfl⟩
            have hdvd : za - 1 ∣ za ^ k a - (1 : MvPolynomial (Fin n ⊕ Fin n) ℂ) ^ k a :=
              sub_dvd_pow_sub_pow za 1 (k a)
            rw [one_pow] at hdvd
            rcases hdvd with ⟨q, hq⟩
            rw [hq, mul_comm]
            exact Ideal.mul_mem_left _ _ hbase
          have hsplit : za ^ k a * Ps - 1 = (za ^ k a - 1) * Ps + (Ps - 1) := by ring
          change za ^ k a * Ps - 1 ∈ laurRelIdeal n
          rw [hsplit]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hpow) ih
    have hmon : MvPolynomial.monomial d (1 : ℂ) =
        MvPolynomial.monomial (redMonom (monomExp d)) (1 : ℂ) *
          ∏ i : Fin n, ((MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) :
            MvPolynomial (Fin n ⊕ Fin n) ℂ) ^ k i) := by
      have hterm : ∀ i : Fin n,
          (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i) :
            MvPolynomial (Fin n ⊕ Fin n) ℂ) ^ k i =
          MvPolynomial.monomial
            (k i • (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)) 1 := by
        intro i
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
          MvPolynomial.monomial_pow, one_pow]
      have hprod_mon : ∀ (s : Finset (Fin n)) (e : Fin n → (Fin n ⊕ Fin n) →₀ ℕ),
          (∏ i ∈ s, MvPolynomial.monomial (e i) (1 : ℂ)) =
            MvPolynomial.monomial (∑ i ∈ s, e i) (1 : ℂ) := by
        intro s e
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul,
              mul_one]
      simp_rw [hterm]
      rw [hprod_mon, MvPolynomial.monomial_mul, mul_one, ← hd]
    rw [hmon]
    have hfac : MvPolynomial.monomial (redMonom (monomExp d)) (1 : ℂ) *
        (∏ i : Fin n, (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)) ^ k i) -
        MvPolynomial.monomial (redMonom (monomExp d)) (1 : ℂ) =
        MvPolynomial.monomial (redMonom (monomExp d)) (1 : ℂ) *
          ((∏ i : Fin n, (MvPolynomial.X (Sum.inl i) * MvPolynomial.X (Sum.inr i)) ^ k i) - 1) := by
      ring
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (hprod_mem Finset.univ)
  have hsc : MvPolynomial.monomial d c - MvPolynomial.monomial (redMonom (monomExp d)) c =
      MvPolynomial.C c * (MvPolynomial.monomial d 1 -
        MvPolynomial.monomial (redMonom (monomExp d)) 1) := by
    rw [mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial, mul_one]
  rw [hsc]
  exact Ideal.mul_mem_left _ _ h1

noncomputable def toFinsuppLin (G : Type) : AddMonoidAlgebra ℂ G →ₗ[ℂ] (G →₀ ℂ) where
  toFun := AddMonoidAlgebra.coeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coeff_single_eq {G : Type} (g : G) (c : ℂ) :
    (AddMonoidAlgebra.single g c).coeff = Finsupp.single g c := rfl

lemma ker_laurPresHom (n : ℕ) : RingHom.ker (laurPresHom n) = laurRelIdeal n := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker] at hp
    have hdecomp : p = ∑ d ∈ p.support, MvPolynomial.monomial d (MvPolynomial.coeff d p) :=
      p.as_sum
    have hdiff : p - ∑ d ∈ p.support,
        MvPolynomial.monomial (redMonom (monomExp d)) (MvPolynomial.coeff d p) ∈
        laurRelIdeal n := by
      have hsub : p - ∑ d ∈ p.support,
          MvPolynomial.monomial (redMonom (monomExp d)) (MvPolynomial.coeff d p) =
          ∑ d ∈ p.support, (MvPolynomial.monomial d (MvPolynomial.coeff d p) -
            MvPolynomial.monomial (redMonom (monomExp d)) (MvPolynomial.coeff d p)) := by
        rw [Finset.sum_sub_distrib, ← hdecomp]
      rw [hsub]
      exact Ideal.sum_mem _ fun d _ => monomial_sub_redMonom_mem d _
    have hsum_zero : (∑ d ∈ p.support,
        MvPolynomial.monomial (redMonom (monomExp d)) (MvPolynomial.coeff d p)) = 0 := by
      ext e
      rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      by_cases he : ∃ v : Fin n → ℤ, redMonom v = e
      · rcases he with ⟨v, rfl⟩
        have hcoeff : (toFinsuppLin (Fin n → ℤ) (laurPresHom n p)) v = 0 := by
          rw [hp, map_zero]; rfl
        have hto : ∀ (w : Fin n → ℤ) (c : ℂ),
            toFinsuppLin (Fin n → ℤ) (AddMonoidAlgebra.single w c) = Finsupp.single w c :=
          fun _ _ => rfl
        rw [hdecomp, map_sum, map_sum, Finsupp.finsetSum_apply] at hcoeff
        simp_rw [laurPresHom_monomial, hto, Finsupp.single_apply] at hcoeff
        have hsum_eq : (∑ d ∈ p.support,
            if redMonom (monomExp d) = redMonom v then MvPolynomial.coeff d p else 0) =
            ∑ d ∈ p.support, if monomExp d = v then MvPolynomial.coeff d p else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          have hiff : redMonom (monomExp d) = redMonom v ↔ monomExp d = v := by
            constructor
            · intro h
              have := congrArg monomExp h
              rwa [monomExp_redMonom, monomExp_redMonom] at this
            · intro h; rw [h]
          simp_rw [hiff]
        rw [hsum_eq, hcoeff]
      · apply Finset.sum_eq_zero
        intro d _
        rw [if_neg]
        intro h
        exact he ⟨monomExp d, h⟩
    rw [hsum_zero, sub_zero] at hdiff
    exact hdiff
  · rw [laurRelIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_mul, map_one]
    simp only [laurPresHom, MvPolynomial.aeval_X, AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : Pi.single i (1 : ℤ) + Pi.single i (-1 : ℤ) = (0 : Fin n → ℤ) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [h0, ← AddMonoidAlgebra.one_def, sub_self]

lemma laur_finitePresentation (n : ℕ) : Algebra.FinitePresentation ℂ (Laur n) := by
  let e : MvPolynomial (Fin n ⊕ Fin n) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + n)) ℂ :=
    MvPolynomial.renameEquiv ℂ (finSumFinEquiv (m := n) (n := n))
  let φ : MvPolynomial (Fin (n + n)) ℂ →ₐ[ℂ] Laur n := (laurPresHom n).comp e.symm.toAlgHom
  refine ⟨n + n, φ, (laurPresHom_surjective n).comp e.symm.surjective, ?_⟩
  have hker : RingHom.ker φ.toRingHom = (laurRelIdeal n).map e.toRingHom := by
    ext p
    rw [RingHom.mem_ker, ← ker_laurPresHom]
    constructor
    · intro hp
      have hmem : e.symm p ∈ RingHom.ker (laurPresHom n) := hp
      have hmap : e (e.symm p) ∈ (RingHom.ker (laurPresHom n)).map e.toRingHom :=
        Ideal.mem_map_of_mem e.toRingHom hmem
      simpa using hmap
    · intro hp
      rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.toRingEquiv.surjective] at hp
      rcases hp with ⟨q, hq, rfl⟩
      simpa [φ] using hq
  rw [hker]
  exact (laurRelIdeal_fg n).map e.toRingHom

/-! #### IsDirectedColimitAlg Laur stepHom LaurInf inclHom -/

def truncVec (v : ℕ →₀ ℤ) (n : ℕ) : Fin n → ℤ := fun i => v i.val

def boundOf (v : ℕ →₀ ℤ) : ℕ :=
  if v.support = ∅ then 0 else v.support.sup id + 1

lemma lt_boundOf {v : ℕ →₀ ℤ} {k : ℕ} (hk : v k ≠ 0) : k < boundOf v := by
  have hmem : k ∈ v.support := Finsupp.mem_support_iff.mpr hk
  have hne : v.support ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨k, hmem⟩
  have hle : k ≤ v.support.sup id := Finset.le_sup (f := id) hmem
  simp only [boundOf, hne, ↓reduceIte]
  exact Nat.lt_succ_of_le hle

lemma boundOf_embedFin (n : ℕ) (w : Fin n → ℤ) : boundOf (embedFin n w) ≤ n := by
  unfold boundOf
  split_ifs with h
  · exact Nat.zero_le n
  · have hne : (embedFin n w).support.Nonempty := Finset.nonempty_iff_ne_empty.mpr h
    obtain ⟨k, hk⟩ := hne
    have hlt : ∀ m ∈ (embedFin n w).support, m + 1 ≤ n := by
      intro m hm
      have hnz : embedFin n w m ≠ 0 := Finsupp.mem_support_iff.mp hm
      rw [embedFin_apply] at hnz
      by_cases hmn : m < n
      · omega
      · simp [hmn] at hnz
    have hsup : (embedFin n w).support.sup id < n := by
      have : (embedFin n w).support.sup id ≤ n - 1 := by
        apply Finset.sup_le
        intro m hm
        have := hlt m hm
        dsimp only [id]
        omega
      have hk1 := hlt k hk
      omega
    omega

lemma truncVec_embedFin (n : ℕ) (w : Fin n → ℤ) : truncVec (embedFin n w) n = w := by
  ext i
  simp [truncVec, embedFin_apply, i.isLt]

lemma embedFin_truncVec {v : ℕ →₀ ℤ} {n : ℕ} (hn : boundOf v ≤ n) :
    embedFin n (truncVec v n) = v := by
  ext k
  rw [embedFin_apply]
  by_cases h : k < n
  · simp [h, truncVec]
  · rw [dif_neg h]
    by_contra hne
    have hlt := lt_boundOf (Ne.symm hne)
    omega

lemma extFin_truncVec {v : ℕ →₀ ℤ} {n : ℕ} (hn : boundOf v ≤ n) :
    extFin n (truncVec v n) = truncVec v (n + 1) := by
  ext i
  simp only [extFin, AddMonoidHom.coe_mk, ZeroHom.coe_mk, truncVec]
  by_cases h : i.val < n
  · simp [h]
  · rw [dif_neg h]
    by_contra hne
    have hlt := lt_boundOf (Ne.symm hne)
    omega

lemma compat_apply {B : Type} [CommRing B] [Algebra ℂ B]
    (g : ∀ n, Laur n →ₐ[ℂ] B)
    (hg : ∀ n, (g (n + 1)).comp (stepHom n) = g n)
    (v : ℕ →₀ ℤ) {n m : ℕ} (hn : boundOf v ≤ n) (hnm : n ≤ m) :
    g m (AddMonoidAlgebra.single (truncVec v m) 1) =
      g n (AddMonoidAlgebra.single (truncVec v n) 1) := by
  induction hnm with
  | refl => rfl
  | @step k hnk ih =>
      rw [← ih, ← hg k]
      simp only [AlgHom.comp_apply, stepHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      rw [extFin_truncVec (le_trans hn hnk)]

lemma laur_isDirectedColimit : IsDirectedColimitAlg Laur stepHom LaurInf inclHom := by
  refine ⟨inclHom_comp_stepHom, ?_⟩
  intro B _ _ g hg
  let ψ : Multiplicative (ℕ →₀ ℤ) →* B :=
    { toFun := fun v => g (boundOf (Multiplicative.toAdd v))
        (AddMonoidAlgebra.single (truncVec (Multiplicative.toAdd v)
          (boundOf (Multiplicative.toAdd v))) 1)
      map_one' := by
        have h0 : truncVec (0 : ℕ →₀ ℤ) (boundOf 0) = 0 := by ext i; simp [truncVec]
        simp only [toAdd_one, h0, ← AddMonoidAlgebra.one_def, map_one]
      map_mul' := fun u v => by
        let u' := Multiplicative.toAdd u
        let v' := Multiplicative.toAdd v
        let M := max (max (boundOf u') (boundOf v')) (boundOf (u' + v'))
        have huM : boundOf u' ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
        have hvM : boundOf v' ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
        have huvM : boundOf (u' + v') ≤ M := le_max_right _ _
        simp only [toAdd_mul]
        rw [← compat_apply g hg (u' + v') le_rfl huvM,
            ← compat_apply g hg u' le_rfl huM,
            ← compat_apply g hg v' le_rfl hvM,
            ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]
        congr 2 }
  let h : LaurInf →ₐ[ℂ] B := AddMonoidAlgebra.lift ℂ B (ℕ →₀ ℤ) ψ
  have h_single : ∀ v : ℕ →₀ ℤ, h (AddMonoidAlgebra.single v 1) =
      g (boundOf v) (AddMonoidAlgebra.single (truncVec v (boundOf v)) 1) := by
    intro v
    simp only [h, AddMonoidAlgebra.lift_apply, coeff_single_eq, Finsupp.sum_single_index,
      zero_smul, one_smul, ψ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  refine ⟨h, ?_, ?_⟩
  · intro n
    apply AddMonoidAlgebra.algHom_ext
    · intro w
      simp only [AlgHom.comp_apply, inclHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, h_single]
      rw [← compat_apply g hg (embedFin n w) le_rfl (boundOf_embedFin n w),
        truncVec_embedFin]
    · ext
  · intro h' hh'
    apply AddMonoidAlgebra.algHom_ext
    · intro v
      have hv : AddMonoidAlgebra.single v (1 : ℂ) =
          inclHom (boundOf v) (AddMonoidAlgebra.single (truncVec v (boundOf v)) 1) := by
        simp only [inclHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
          AddMonoidAlgebra.mapDomain_single, embedFin_truncVec le_rfl]
      rw [h_single, hv, ← AlgHom.comp_apply, hh']
    · ext

/-! ### Part 2: Pure Tensors, Monomial Lifting, and Determinant Cyclic Cocycles -/

noncomputable def succEquiv (R : Type) [CommRing R] [Algebra ℂ R] (k : ℕ) :
    TensorPow R k ⊗[ℂ] R ≃ₗ[ℂ] TensorPow R (k + 1) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def zeroEquiv (R : Type) [CommRing R] [Algebra ℂ R] :
    R ≃ₗ[ℂ] TensorPow R 0 where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pureTensor {G : Type} [AddCommMonoid G] :
    (k : ℕ) → (Fin (k + 1) → G) → TensorPow (AddMonoidAlgebra ℂ G) k
  | 0, g => AddMonoidAlgebra.single (g 0) (1 : ℂ)
  | k + 1, g =>
      pureTensor k (fun i => g i.castSucc) ⊗ₜ[ℂ]
        AddMonoidAlgebra.single (g (Fin.last (k + 1))) (1 : ℂ)

noncomputable def liftMonomial {G : Type} [AddCommMonoid G] {M : Type*}
    [AddCommGroup M] [Module ℂ M] :
    (k : ℕ) → ((Fin (k + 1) → G) → M) → (TensorPow (AddMonoidAlgebra ℂ G) k →ₗ[ℂ] M)
  | 0, f =>
      ((Finsupp.linearCombination ℂ fun g0 => f fun _ => g0).comp (toFinsuppLin G)).comp
        (zeroEquiv (AddMonoidAlgebra ℂ G)).symm.toLinearMap
  | k + 1, f =>
      (TensorProduct.lift
        (LinearMap.flip
          ((Finsupp.linearCombination ℂ fun glast =>
            liftMonomial k fun g => f (Fin.snoc g glast)).comp (toFinsuppLin G)))).comp
        (succEquiv (AddMonoidAlgebra ℂ G) k).symm.toLinearMap

lemma liftMonomial_pureTensor {G : Type} [AddCommMonoid G] {M : Type*}
    [AddCommGroup M] [Module ℂ M] :
    ∀ (k : ℕ) (f : (Fin (k + 1) → G) → M) (g : Fin (k + 1) → G),
      liftMonomial k f (pureTensor k g) = f g
  | 0, f, g => by
      change (Finsupp.linearCombination ℂ fun g0 => f fun _ => g0)
        (AddMonoidAlgebra.single (g 0) (1 : ℂ)).coeff = f g
      rw [coeff_single_eq, Finsupp.linearCombination_single, one_smul]
      congr 1
      ext i
      rw [Fin.eq_zero i]
  | k + 1, f, g => by
      change (TensorProduct.lift
        (LinearMap.flip
          ((Finsupp.linearCombination ℂ fun glast =>
            liftMonomial k fun h => f (Fin.snoc h glast)).comp (toFinsuppLin G))))
        (pureTensor k (fun i => g i.castSucc) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single (g (Fin.last (k + 1))) (1 : ℂ)) = f g
      rw [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply]
      change ((Finsupp.linearCombination ℂ fun glast =>
          liftMonomial k fun h => f (Fin.snoc h glast))
        (AddMonoidAlgebra.single (g (Fin.last (k + 1))) (1 : ℂ)).coeff)
        (pureTensor k fun i => g i.castSucc) = f g
      rw [coeff_single_eq, Finsupp.linearCombination_single, one_smul,
        liftMonomial_pureTensor k]
      exact congrArg f (Fin.snoc_init_self g)

lemma linearMap_ext_pureTensor {G : Type} [AddCommMonoid G] {M : Type*}
    [AddCommGroup M] [Module ℂ M] :
    ∀ (k : ℕ) {L₁ L₂ : TensorPow (AddMonoidAlgebra ℂ G) k →ₗ[ℂ] M},
      (∀ g : Fin (k + 1) → G, L₁ (pureTensor k g) = L₂ (pureTensor k g)) → L₁ = L₂
  | 0, L₁, L₂, h => by
      have h0 : L₁.comp (zeroEquiv (AddMonoidAlgebra ℂ G)).toLinearMap =
          L₂.comp (zeroEquiv (AddMonoidAlgebra ℂ G)).toLinearMap := by
        apply LinearMap.ext
        intro x
        induction x using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a b ha hb => simp [map_add, ha, hb]
        | single g c =>
            have hsc : AddMonoidAlgebra.single g c = c • AddMonoidAlgebra.single g (1 : ℂ) := by
              rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [hsc, map_smul, map_smul]
            congr 1
            exact h (fun _ => g)
      ext x
      exact LinearMap.congr_fun h0 x
  | k + 1, L₁, L₂, h => by
      let L₁' := L₁.comp (succEquiv (AddMonoidAlgebra ℂ G) k).toLinearMap
      let L₂' := L₂.comp (succEquiv (AddMonoidAlgebra ℂ G) k).toLinearMap
      have h' : L₁' = L₂' := by
        apply TensorProduct.ext'
        intro t a
        induction a using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add a₁ a₂ ha₁ ha₂ => simp [TensorProduct.tmul_add, map_add, ha₁, ha₂]
        | single glast c =>
            have hsc : t ⊗ₜ[ℂ] AddMonoidAlgebra.single glast c =
                c • (t ⊗ₜ[ℂ] AddMonoidAlgebra.single glast (1 : ℂ)) := by
              rw [← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
            rw [hsc, map_smul, map_smul]
            congr 1
            let M₁ : TensorPow (AddMonoidAlgebra ℂ G) k →ₗ[ℂ] M :=
              L₁'.comp ((TensorProduct.mk ℂ _ _).flip (AddMonoidAlgebra.single glast 1))
            let M₂ : TensorPow (AddMonoidAlgebra ℂ G) k →ₗ[ℂ] M :=
              L₂'.comp ((TensorProduct.mk ℂ _ _).flip (AddMonoidAlgebra.single glast 1))
            have heq : M₁ = M₂ := by
              apply linearMap_ext_pureTensor k
              intro g
              have hg := h (Fin.snoc g glast)
              have hpt : pureTensor (k + 1) (Fin.snoc g glast) =
                  pureTensor k g ⊗ₜ[ℂ] AddMonoidAlgebra.single glast 1 := by
                simp only [pureTensor, Fin.snoc_last]
                congr 1
                congr 1
                ext i
                simp [Fin.snoc_castSucc]
              dsimp only [M₁, M₂, L₁', L₂', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
                succEquiv, LinearMap.flip_apply, TensorProduct.mk_apply, id_eq]
              rw [← hpt]
              exact hg
            exact LinearMap.congr_fun heq t
      ext x
      exact LinearMap.congr_fun h' x

lemma liftMonomial_eq_zero_of_mem_degen {G : Type} [AddCommMonoid G] {M : Type*}
    [AddCommGroup M] [Module ℂ M] :
    ∀ (k : ℕ) (f : (Fin (k + 1) → G) → M),
      (∀ g : Fin (k + 1) → G, (∃ i : Fin k, g i.succ = 0) → f g = 0) →
      ∀ x ∈ degenSubmodule (AddMonoidAlgebra ℂ G) k, liftMonomial k f x = 0
  | 0, f, _, x, hx => by
      simp only [degenSubmodule, Submodule.mem_bot] at hx
      rw [hx, map_zero]
  | k + 1, f, hf, x, hx => by
      let L : TensorPow (AddMonoidAlgebra ℂ G) k ⊗[ℂ] AddMonoidAlgebra ℂ G →ₗ[ℂ] M :=
        (liftMonomial (k + 1) f).comp (succEquiv (AddMonoidAlgebra ℂ G) k).toLinearMap
      have h1 : ∀ z : (degenSubmodule (AddMonoidAlgebra ℂ G) k) ⊗[ℂ] AddMonoidAlgebra ℂ G,
          L (((degenSubmodule (AddMonoidAlgebra ℂ G) k).subtype.rTensor
            (AddMonoidAlgebra ℂ G)) z) = 0 := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | tmul y a =>
            induction a using AddMonoidAlgebra.induction_linear with
            | zero => simp
            | add a₁ a₂ h₁ h₂ =>
                rw [TensorProduct.tmul_add, map_add, map_add, h₁, h₂, add_zero]
            | single glast c =>
                have hsc : ((degenSubmodule (AddMonoidAlgebra ℂ G) k).subtype.rTensor
                    (AddMonoidAlgebra ℂ G)) (y ⊗ₜ[ℂ] AddMonoidAlgebra.single glast c) =
                    c • (y.1 ⊗ₜ[ℂ] AddMonoidAlgebra.single glast 1) := by
                  simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype,
                    ← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single,
                    smul_eq_mul, mul_one]
                rw [hsc, map_smul]
                have hstep : L (y.1 ⊗ₜ[ℂ] AddMonoidAlgebra.single glast 1) =
                    liftMonomial k (fun g => f (Fin.snoc g glast)) y.1 := by
                  change (TensorProduct.lift (LinearMap.flip
                    ((Finsupp.linearCombination ℂ fun glast' =>
                      liftMonomial k fun g => f (Fin.snoc g glast')).comp (toFinsuppLin G))))
                    (y.1 ⊗ₜ[ℂ] AddMonoidAlgebra.single glast 1) = _
                  rw [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply]
                  change ((Finsupp.linearCombination ℂ fun glast' =>
                      liftMonomial k fun g => f (Fin.snoc g glast'))
                    (AddMonoidAlgebra.single glast 1).coeff) y.1 = _
                  rw [coeff_single_eq, Finsupp.linearCombination_single, one_smul]
                rw [hstep]
                have hzero : liftMonomial k (fun g => f (Fin.snoc g glast)) y.1 = 0 := by
                  apply liftMonomial_eq_zero_of_mem_degen k _ _ y.1 y.2
                  rintro g ⟨i, hi⟩
                  apply hf
                  refine ⟨i.castSucc, ?_⟩
                  have hcast : i.castSucc.succ = i.succ.castSucc := rfl
                  rw [hcast, Fin.snoc_castSucc, hi]
                rw [hzero, smul_zero]
      have h2 : ∀ y : TensorPow (AddMonoidAlgebra ℂ G) k,
          L (y ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ G)) = 0 := by
        intro y
        rw [AddMonoidAlgebra.one_def]
        have hstep : L (y ⊗ₜ[ℂ] AddMonoidAlgebra.single 0 1) =
            liftMonomial k (fun g => f (Fin.snoc g 0)) y := by
          change (TensorProduct.lift (LinearMap.flip
            ((Finsupp.linearCombination ℂ fun glast' =>
              liftMonomial k fun g => f (Fin.snoc g glast')).comp (toFinsuppLin G))))
            (y ⊗ₜ[ℂ] AddMonoidAlgebra.single 0 1) = _
          rw [TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.comp_apply]
          change ((Finsupp.linearCombination ℂ fun glast' =>
              liftMonomial k fun g => f (Fin.snoc g glast'))
            (AddMonoidAlgebra.single 0 1).coeff) y = _
          rw [coeff_single_eq, Finsupp.linearCombination_single, one_smul]
        rw [hstep]
        have hzero : liftMonomial k (fun g => f (Fin.snoc g 0)) = 0 := by
          apply linearMap_ext_pureTensor k
          intro g
          rw [liftMonomial_pureTensor, LinearMap.zero_apply]
          apply hf
          exact ⟨Fin.last k, by simp⟩
        rw [hzero, LinearMap.zero_apply]
      have hmem : x ∈ LinearMap.ker (liftMonomial (k + 1) f) := by
        have hle : degenSubmodule (AddMonoidAlgebra ℂ G) (k + 1) ≤
            LinearMap.ker (liftMonomial (k + 1) f) := by
          simp only [degenSubmodule, sup_le_iff]
          constructor
          · rintro _ ⟨z, rfl⟩
            exact h1 z
          · rintro _ ⟨y, rfl⟩
            exact h2 y
        exact hle hx
      exact hmem

lemma mulFront_pureTensor {G : Type} [AddCommMonoid G] :
    ∀ (k : ℕ) (a : G) (g : Fin (k + 1) → G),
      mulFront (AddMonoidAlgebra ℂ G) k
        (AddMonoidAlgebra.single a 1 ⊗ₜ[ℂ] pureTensor k g) =
        pureTensor k (Function.update g 0 (a + g 0))
  | 0, a, g => by
      change (LinearMap.mul' ℂ (AddMonoidAlgebra ℂ G))
        (AddMonoidAlgebra.single a 1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (g 0) 1) = _
      rw [LinearMap.mul'_apply, AddMonoidAlgebra.single_mul_single, mul_one]
      simp [pureTensor]
  | k + 1, a, g => by
      change ((mulFront (AddMonoidAlgebra ℂ G) k).rTensor (AddMonoidAlgebra ℂ G))
        ((TensorProduct.assoc ℂ (AddMonoidAlgebra ℂ G) (TensorPow (AddMonoidAlgebra ℂ G) k)
          (AddMonoidAlgebra ℂ G)).symm
          (AddMonoidAlgebra.single a 1 ⊗ₜ[ℂ]
            ((pureTensor k fun i => g i.castSucc) ⊗ₜ[ℂ]
              AddMonoidAlgebra.single (g (Fin.last (k + 1))) 1))) = _
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, mulFront_pureTensor k]
      simp only [pureTensor]
      apply congrArg₂ (· ⊗ₜ[ℂ] ·)
      · congr 1
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · have hi' : i.castSucc ≠ (0 : Fin (k + 2)) := by
            intro h; apply hi; ext; simpa using congrArg Fin.val h
          simp [hi, hi']
      · have hne : Fin.last (k + 1) ≠ (0 : Fin (k + 2)) := by
          intro h; have := congrArg Fin.val h; simp at this
        simp [hne]

lemma pushFront_pureTensor {G : Type} [AddCommMonoid G] :
    ∀ (k : ℕ) (a : G) (g : Fin (k + 1) → G),
      pushFront (AddMonoidAlgebra ℂ G) k
        (AddMonoidAlgebra.single a 1 ⊗ₜ[ℂ] pureTensor k g) =
        pureTensor (k + 1) (Fin.cons a g)
  | 0, a, g => rfl
  | k + 1, a, g => by
      change ((pushFront (AddMonoidAlgebra ℂ G) k).rTensor (AddMonoidAlgebra ℂ G))
        ((TensorProduct.assoc ℂ (AddMonoidAlgebra ℂ G) (TensorPow (AddMonoidAlgebra ℂ G) k)
          (AddMonoidAlgebra ℂ G)).symm
          (AddMonoidAlgebra.single a 1 ⊗ₜ[ℂ]
            ((pureTensor k fun i => g i.castSucc) ⊗ₜ[ℂ]
              AddMonoidAlgebra.single (g (Fin.last (k + 1))) 1))) = _
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, pushFront_pureTensor k]
      let f1 : Fin (k + 2) → G := Fin.cons a fun i => g i.castSucc
      let f2 : Fin (k + 3) → G := Fin.cons a g
      change pureTensor (k + 1) f1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (g (Fin.last (k + 1))) (1 : ℂ) =
        pureTensor (k + 1) (fun i => f2 i.castSucc) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single (f2 (Fin.last (k + 2))) (1 : ℂ)
      apply congrArg₂ (· ⊗ₜ[ℂ] ·)
      · apply congrArg (pureTensor (k + 1))
        ext i
        cases i using Fin.cases with
        | zero => simp [f1, f2]
        | succ j => simp [f1, f2]
      · simp [f2]

def innerFaceTuple {G : Type} [Add G] {k : ℕ} (i : Fin (k + 1))
    (g : Fin (k + 2) → G) : Fin (k + 1) → G :=
  fun j =>
    if j.val < i.val then g j.castSucc
    else if j.val = i.val then g j.castSucc + g j.succ
    else g j.succ

def lastFaceTuple {G : Type} [Add G] {k : ℕ} (g : Fin (k + 2) → G) : Fin (k + 1) → G :=
  fun j => if j.val = 0 then g (Fin.last (k + 1)) + g 0 else g j.castSucc

def cyclicShiftTuple {G : Type} {k : ℕ} (g : Fin (k + 1) → G) : Fin (k + 1) → G :=
  fun j => if h : j.val = 0 then g (Fin.last k) else g ⟨j.val - 1, by omega⟩

lemma innerFace_pureTensor {G : Type} [AddCommMonoid G] :
    ∀ (k : ℕ) (i : Fin (k + 1)) (g : Fin (k + 2) → G),
      innerFace (AddMonoidAlgebra ℂ G) k i (pureTensor (k + 1) g) =
        pureTensor k (innerFaceTuple i g)
  | 0, i, g => by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      change (LinearMap.mul' ℂ (AddMonoidAlgebra ℂ G))
        (AddMonoidAlgebra.single (g 0) 1 ⊗ₜ[ℂ] AddMonoidAlgebra.single (g 1) 1) = _
      rw [LinearMap.mul'_apply, AddMonoidAlgebra.single_mul_single, mul_one]
      simp [pureTensor, innerFaceTuple]
  | k + 1, i, g => by
      by_cases h : i.val = k + 1
      · have hdef : innerFace (AddMonoidAlgebra ℂ G) (k + 1) i (pureTensor (k + 2) g) =
            ((LinearMap.mul' ℂ (AddMonoidAlgebra ℂ G)).lTensor
              (TensorPow (AddMonoidAlgebra ℂ G) k))
              ((TensorProduct.assoc ℂ (TensorPow (AddMonoidAlgebra ℂ G) k)
                (AddMonoidAlgebra ℂ G) (AddMonoidAlgebra ℂ G))
                (((pureTensor k fun j => g j.castSucc.castSucc) ⊗ₜ[ℂ]
                    AddMonoidAlgebra.single (g (Fin.last (k + 1)).castSucc) 1) ⊗ₜ[ℂ]
                  AddMonoidAlgebra.single (g (Fin.last (k + 2))) 1)) := by
          simp only [innerFace, h, ↓reduceDIte]
          rfl
        rw [hdef, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
          AddMonoidAlgebra.single_mul_single, mul_one]
        simp only [pureTensor]
        apply congrArg₂ (· ⊗ₜ[ℂ] ·)
        · congr 1
          ext j
          simp only [innerFaceTuple, Fin.val_castSucc, h, j.isLt, ↓reduceIte]
        · congr 1
          simp only [innerFaceTuple, Fin.val_last, h, lt_self_iff_false, ↓reduceIte]
          rfl
      · have hdef : innerFace (AddMonoidAlgebra ℂ G) (k + 1) i (pureTensor (k + 2) g) =
            ((innerFace (AddMonoidAlgebra ℂ G) k
              ⟨i.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) h⟩).rTensor
              (AddMonoidAlgebra ℂ G))
              (pureTensor (k + 1) (fun j => g j.castSucc) ⊗ₜ[ℂ]
                AddMonoidAlgebra.single (g (Fin.last (k + 2))) 1) := by
          simp only [innerFace, h, ↓reduceDIte]
          rfl
        rw [hdef, LinearMap.rTensor_tmul, innerFace_pureTensor k]
        change pureTensor k (innerFaceTuple ⟨i.val, _⟩ fun j => g j.castSucc) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single (g (Fin.last (k + 2))) 1 =
          pureTensor k (fun j => innerFaceTuple i g j.castSucc) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single (innerFaceTuple i g (Fin.last (k + 1))) 1
        apply congrArg₂ (· ⊗ₜ[ℂ] ·)
        · apply congrArg (pureTensor k)
          ext j
          simp [innerFaceTuple]
        · have hlt : i.val < k + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) h
          have hnotlt : ¬ (k + 1 < i.val) := by omega
          have hne : k + 1 ≠ i.val := by omega
          simp [innerFaceTuple, hnotlt, hne]

lemma lastFace_pureTensor {G : Type} [AddCommMonoid G] (k : ℕ) (g : Fin (k + 2) → G) :
    lastFace (AddMonoidAlgebra ℂ G) k (pureTensor (k + 1) g) =
      pureTensor k (lastFaceTuple g) := by
  change mulFront (AddMonoidAlgebra ℂ G) k
    ((TensorProduct.comm ℂ (TensorPow (AddMonoidAlgebra ℂ G) k) (AddMonoidAlgebra ℂ G))
      ((pureTensor k fun i => g i.castSucc) ⊗ₜ[ℂ]
        AddMonoidAlgebra.single (g (Fin.last (k + 1))) 1)) = _
  rw [TensorProduct.comm_tmul, mulFront_pureTensor k]
  congr 1
  ext j
  by_cases hj : j = 0
  · subst hj; simp [lastFaceTuple]
  · have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [lastFaceTuple, hj, hjv]

lemma cyclicShift_pureTensor {G : Type} [AddCommMonoid G] :
    ∀ (k : ℕ) (g : Fin (k + 1) → G),
      cyclicShift (AddMonoidAlgebra ℂ G) k (pureTensor k g) =
        pureTensor k (cyclicShiftTuple g)
  | 0, g => by
      change pureTensor 0 g = pureTensor 0 (cyclicShiftTuple g)
      congr 1
      ext j
      rw [Fin.eq_zero j]
      simp [cyclicShiftTuple]
  | k + 1, g => by
      change pushFront (AddMonoidAlgebra ℂ G) k
        ((TensorProduct.comm ℂ (TensorPow (AddMonoidAlgebra ℂ G) k) (AddMonoidAlgebra ℂ G))
          ((pureTensor k fun i => g i.castSucc) ⊗ₜ[ℂ]
            AddMonoidAlgebra.single (g (Fin.last (k + 1))) 1)) = _
      rw [TensorProduct.comm_tmul, pushFront_pureTensor k]
      congr 1
      ext j
      cases j using Fin.cases with
      | zero => simp [cyclicShiftTuple]
      | succ j' =>
          simp only [Fin.cons_succ, cyclicShiftTuple, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
            Nat.add_sub_cancel]
          rfl

lemma cyclicShift_pow_pureTensor {G : Type} [AddCommMonoid G] (k r : ℕ) (g : Fin (k + 1) → G) :
    ((cyclicShift (AddMonoidAlgebra ℂ G) k) ^ r) (pureTensor k g) =
      pureTensor k (cyclicShiftTuple^[r] g) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply, ih, cyclicShift_pureTensor,
        Function.iterate_succ_apply']

lemma insertOne_pureTensor {G : Type} [AddCommMonoid G] (k : ℕ) (g : Fin (k + 1) → G) :
    insertOne (AddMonoidAlgebra ℂ G) k (pureTensor k g) =
      pureTensor (k + 1) (Fin.cons 0 g) := by
  change pushFront (AddMonoidAlgebra ℂ G) k
    ((1 : AddMonoidAlgebra ℂ G) ⊗ₜ[ℂ] pureTensor k g) = _
  rw [AddMonoidAlgebra.one_def]
  exact pushFront_pureTensor k 0 g

lemma algMapTensor_pureTensor {G H : Type} [AddCommMonoid G] [AddCommMonoid H]
    (φ : G →+ H) :
    ∀ (k : ℕ) (g : Fin (k + 1) → G),
      algMapTensor (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ φ) k (pureTensor k g) =
        pureTensor k (φ ∘ g)
  | 0, g => by
      change (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ φ) (AddMonoidAlgebra.single (g 0) 1) = _
      simp [pureTensor]
  | k + 1, g => by
      change TensorProduct.map (algMapTensor (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ φ) k)
        (AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ φ).toLinearMap
        ((pureTensor k fun i => g i.castSucc) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single (g (Fin.last (k + 1))) 1) = _
      rw [TensorProduct.map_tmul, algMapTensor_pureTensor φ k]
      simp only [pureTensor, AlgHom.toLinearMap_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single]
      rfl

/-! #### Determinant Cyclic Cocycle on LaurInf -/

noncomputable def detMatrix (m : ℕ) (g : Fin (2 * m + 1) → (ℕ →₀ ℤ)) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
  fun i j => (g i.succ j.val : ℂ)

noncomputable def cocycleFun (m : ℕ) (g : Fin (2 * m + 1) → (ℕ →₀ ℤ)) : ℂ :=
  if ∑ k : Fin (2 * m + 1), g k = 0 then (detMatrix m g).det else 0

noncomputable def cocycle (m : ℕ) : TensorPow LaurInf (2 * m) →ₗ[ℂ] ℂ :=
  liftMonomial (2 * m) (cocycleFun m)

lemma cocycle_pureTensor (m : ℕ) (g : Fin (2 * m + 1) → (ℕ →₀ ℤ)) :
    cocycle m (pureTensor (2 * m) g) = cocycleFun m g :=
  liftMonomial_pureTensor (2 * m) (cocycleFun m) g

lemma cocycle_eq_zero_of_mem_degen (m : ℕ) (x : TensorPow LaurInf (2 * m))
    (hx : x ∈ degenSubmodule LaurInf (2 * m)) : cocycle m x = 0 := by
  apply liftMonomial_eq_zero_of_mem_degen (2 * m) (cocycleFun m) _ x hx
  rintro g ⟨i, hi⟩
  unfold cocycleFun
  split_ifs
  · apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    simp [detMatrix, hi]
  · rfl

lemma sum_innerFaceTuple {G : Type} [AddCommMonoid G] {k : ℕ} (i : Fin (k + 1))
    (g : Fin (k + 2) → G) :
    ∑ j : Fin (k + 1), innerFaceTuple i g j = ∑ r : Fin (k + 2), g r := by
  have h1 : ∑ j : Fin (k + 1), innerFaceTuple i g j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val), g j.castSucc) +
      (g i.castSucc + g i.succ) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.val < j.val), g j.succ) := by
    have hsplit : ∑ j : Fin (k + 1), innerFaceTuple i g j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val),
          innerFaceTuple i g j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => ¬ j.val < i.val),
          innerFaceTuple i g j) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hA : ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val),
        innerFaceTuple i g j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => j.val < i.val), g j.castSucc := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Finset.mem_filter] at hj
      simp [innerFaceTuple, hj.2]
    have hB : ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => ¬ j.val < i.val),
        innerFaceTuple i g j =
        (g i.castSucc + g i.succ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => i.val < j.val), g j.succ := by
      have hmem : i ∈ Finset.univ.filter (fun j : Fin (k + 1) => ¬ j.val < i.val) := by
        simp
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      · simp [innerFaceTuple]
      · have herase : (Finset.univ.filter (fun j : Fin (k + 1) => ¬ j.val < i.val)).erase i =
            Finset.univ.filter (fun j : Fin (k + 1) => i.val < j.val) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hge⟩
            have hnv : j.val ≠ i.val := fun h => hne (Fin.ext h)
            omega
          · intro hlt
            refine ⟨fun h => by omega, by omega⟩
        rw [herase]
        apply Finset.sum_congr rfl
        intro j hj
        simp only [Finset.mem_filter] at hj
        have h1' : ¬ j.val < i.val := by omega
        have h2' : j.val ≠ i.val := by omega
        simp [innerFaceTuple, h1', h2']
    rw [hA, hB]
    ac_rfl
  rw [h1]
  have h2 : ∑ r : Fin (k + 2), g r =
      (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) => r.val < i.val), g r) +
      (g i.castSucc + g i.succ) +
      (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) => i.val + 1 < r.val), g r) := by
    have hsplit1 : ∑ r : Fin (k + 2), g r =
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) => r.val < i.val), g r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) => ¬ r.val < i.val), g r) := by
      rw [Finset.sum_filter_add_sum_filter_not]
    rw [hsplit1, add_assoc]
    congr 1
    have hmem1 : i.castSucc ∈ Finset.univ.filter (fun r : Fin (k + 2) => ¬ r.val < i.val) := by
      simp
    rw [← Finset.add_sum_erase _ _ hmem1]
    have hmem2 : i.succ ∈
        (Finset.univ.filter (fun r : Fin (k + 2) => ¬ r.val < i.val)).erase i.castSucc := by
      simp [Fin.ext_iff]
    rw [← Finset.add_sum_erase _ _ hmem2, ← add_assoc]
    congr 1
    have herase : ((Finset.univ.filter (fun r : Fin (k + 2) => ¬ r.val < i.val)).erase
        i.castSucc).erase i.succ =
        Finset.univ.filter (fun r : Fin (k + 2) => i.val + 1 < r.val) := by
      ext r
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [herase]
  rw [h2]
  congr 1
  · congr 1
    refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ ?_
    · intro j hj; simpa using hj
    · intro a _ b _ hab; exact Fin.castSucc_injective _ hab
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.val, by omega⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hr
    · intro _ _; rfl
  · refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simp [hj]
    · intro a _ b _ hab; exact Fin.succ_injective _ hab
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.val - 1, by omega⟩, ?_, by ext; simp; omega⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro _ _; rfl

lemma sum_lastFaceTuple {G : Type} [AddCommMonoid G] {k : ℕ} (g : Fin (k + 2) → G) :
    ∑ j : Fin (k + 1), lastFaceTuple g j = ∑ r : Fin (k + 2), g r := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [lastFaceTuple, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero]
  ac_rfl

lemma cocycle_hochschildB (m : ℕ) (x : TensorPow LaurInf (2 * m + 1)) :
    cocycle m (hochschildB LaurInf (2 * m) x) = 0 := by
  have hcomp : (cocycle m).comp (hochschildB LaurInf (2 * m)) = 0 := by
    apply linearMap_ext_pureTensor (2 * m + 1)
    intro g
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, hochschildB, LinearMap.add_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul,
      innerFace_pureTensor, lastFace_pureTensor, cocycle_pureTensor, smul_eq_mul]
    by_cases hsum : ∑ r : Fin (2 * m + 2), g r = 0
    · simp only [cocycleFun, sum_innerFaceTuple, sum_lastFaceTuple, hsum, ↓reduceIte]
      cases m with
      | zero =>
          simp [Matrix.det_isEmpty]
      | succ m' =>
          let skipMat : Fin (2 * (m' + 1) + 1) →
              Matrix (Fin (2 * (m' + 1))) (Fin (2 * (m' + 1))) ℂ :=
            fun r i j => (g (r.succAbove i).succ j.val : ℂ)
          let A : Fin (2 * (m' + 1) + 1) → ℂ := fun r => (skipMat r).det
          have h0 : (detMatrix (m' + 1) (innerFaceTuple 0 g)).det = A 0 := by
            apply congrArg Matrix.det
            ext i j
            simp [detMatrix, skipMat, innerFaceTuple, Fin.succAbove]
          have hlast : (detMatrix (m' + 1) (lastFaceTuple g)).det =
              A (Fin.last (2 * (m' + 1))) := by
            apply congrArg Matrix.det
            ext i j
            simp only [detMatrix, skipMat, lastFaceTuple, Fin.val_succ, Nat.succ_ne_zero,
              ↓reduceIte]
            congr 2
            simp [Fin.succAbove]
          have hmid : ∀ i : Fin (2 * (m' + 1)),
              (detMatrix (m' + 1) (innerFaceTuple i.succ g)).det =
                A i.succ + A i.castSucc := by
            intro i
            let M := detMatrix (m' + 1) (innerFaceTuple i.succ g)
            have hrow : M i = (fun j : Fin (2 * (m' + 1)) => (g i.succ.castSucc j.val : ℂ)) +
                (fun j : Fin (2 * (m' + 1)) => (g i.succ.succ j.val : ℂ)) := by
              ext j
              simp [M, detMatrix, innerFaceTuple]
            have hupd : M = M.updateRow i
                ((fun j : Fin (2 * (m' + 1)) => (g i.succ.castSucc j.val : ℂ)) +
                 (fun j : Fin (2 * (m' + 1)) => (g i.succ.succ j.val : ℂ))) := by
              rw [← hrow, Matrix.updateRow_eq_self]
            rw [show (detMatrix (m' + 1) (innerFaceTuple i.succ g)).det = M.det from rfl,
              hupd, Matrix.det_updateRow_add]
            congr 1
            · congr 1; ext r j
              by_cases hr : r = i
              · subst hr
                simp only [Matrix.updateRow_self, skipMat]
                have hsa : r.succ.succAbove r = r.castSucc := by
                  simp [Fin.succAbove]
                rw [hsa]
                rfl
              · simp only [Matrix.updateRow_ne hr, M, detMatrix, skipMat, innerFaceTuple]
                have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
                by_cases hlt : r.val < i.val
                · have hlt1 : r.val + 1 < i.val + 1 := by omega
                  have hsa : i.succ.succAbove r = r.castSucc := by
                    rw [Fin.succAbove_of_castSucc_lt]
                    exact Fin.castSucc_lt_succ_iff.mpr (Nat.le_of_lt hlt)
                  simp [hlt1, hsa]
                · have hgt : i.val < r.val := by omega
                  have hnotlt : ¬ r.val + 1 < i.val + 1 := by omega
                  have hsa : i.succ.succAbove r = r.succ := by
                    rw [Fin.succAbove_of_le_castSucc]
                    exact Fin.succ_le_castSucc_iff.mpr hgt
                  simp [hnotlt, hne, hsa]
            · congr 1; ext r j
              by_cases hr : r = i
              · subst hr
                simp only [Matrix.updateRow_self, skipMat]
                have hsa : r.castSucc.succAbove r = r.succ := by
                  rw [Fin.succAbove_of_le_castSucc]
                  exact le_rfl
                rw [hsa]
              · simp only [Matrix.updateRow_ne hr, M, detMatrix, skipMat, innerFaceTuple]
                have hne : r.val ≠ i.val := fun h => hr (Fin.ext h)
                by_cases hlt : r.val < i.val
                · have hlt1 : r.val + 1 < i.val + 1 := by omega
                  have hsa : i.castSucc.succAbove r = r.castSucc := by
                    rw [Fin.succAbove_of_castSucc_lt]
                    exact Fin.castSucc_lt_castSucc_iff.mpr hlt
                  simp [hlt1, hsa]
                · have hgt : i.val < r.val := by omega
                  have hnotlt : ¬ r.val + 1 < i.val + 1 := by omega
                  have hsa : i.castSucc.succAbove r = r.succ := by
                    rw [Fin.succAbove_of_le_castSucc]
                    exact Fin.castSucc_le_castSucc_iff.mpr (Nat.le_of_lt hgt)
                  simp [hnotlt, hne, hsa]
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
          rw [h0, hlast]
          simp_rw [hmid, mul_add, Finset.sum_add_distrib]
          have htelescope :
              A 0 + ((∑ x : Fin (2 * (m' + 1)), (-1 : ℂ) ^ (x.val + 1) * A x.succ) +
                (∑ x : Fin (2 * (m' + 1)), (-1 : ℂ) ^ (x.val + 1) * A x.castSucc)) +
              (-1 : ℂ) ^ (2 * (m' + 1) + 1) * A (Fin.last (2 * (m' + 1))) = 0 := by
            have hshift1 : (∑ x : Fin (2 * (m' + 1)), (-1 : ℂ) ^ (x.val + 1) * A x.succ) +
                A 0 = ∑ r : Fin (2 * (m' + 1) + 1), (-1 : ℂ) ^ r.val * A r := by
              rw [Fin.sum_univ_succ]
              simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
              ring
            have hshift2 : (∑ x : Fin (2 * (m' + 1)), (-1 : ℂ) ^ (x.val + 1) * A x.castSucc) +
                (-1 : ℂ) ^ (2 * (m' + 1) + 1) * A (Fin.last (2 * (m' + 1))) =
                - ∑ r : Fin (2 * (m' + 1) + 1), (-1 : ℂ) ^ r.val * A r := by
              rw [Fin.sum_univ_castSucc, neg_add, ← Finset.sum_neg_distrib]
              congr 1
              · apply Finset.sum_congr rfl
                intro x _
                rw [pow_succ, mul_neg_one, neg_mul]
                rfl
              · rw [pow_succ, mul_neg_one, neg_mul]
                simp
            linear_combination hshift1 + hshift2
          exact htelescope
    · simp only [cocycleFun, sum_innerFaceTuple, sum_lastFaceTuple, hsum, ↓reduceIte,
        mul_zero, Finset.sum_const_zero, add_zero]
  exact LinearMap.congr_fun hcomp x

lemma cocycleFun_cons_zero (m : ℕ) (h : Fin (2 * (m + 1)) → (ℕ →₀ ℤ)) :
    cocycleFun (m + 1) (Fin.cons 0 h) = 0 := by
  unfold cocycleFun
  split_ifs with hsum
  · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_add] at hsum
    have hsum' : ∑ i : Fin (2 * (m + 1)), h i = 0 := by
      simpa only [Fin.cons_succ] using hsum
    let M := detMatrix (m + 1) (Fin.cons 0 h)
    have hcolsum : ∀ j : Fin (2 * (m + 1)), ∑ i : Fin (2 * (m + 1)), M i j = 0 := by
      intro j
      have h1 : (∑ i : Fin (2 * (m + 1)), M i j) =
          (((∑ i : Fin (2 * (m + 1)), h i) j.val : ℤ) : ℂ) := by
        simp only [M, detMatrix, Fin.cons_succ, Finsupp.finsetSum_apply, Int.cast_sum]
      rw [h1, hsum']
      simp
    have hdet : M.det = 0 := by
      rw [← Matrix.det_transpose]
      apply Matrix.exists_mulVec_eq_zero_iff.mp
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h0
        have := congrFun h0 0
        simp at this
      · ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply]
        exact hcolsum j
    exact hdet
  · rfl

lemma cocycle_connesB (m : ℕ) (x : TensorPow LaurInf (2 * m + 1)) :
    cocycle (m + 1) (connesB LaurInf (2 * m + 1) x) = 0 := by
  have hcomp : (cocycle (m + 1)).comp (connesB LaurInf (2 * m + 1)) = 0 := by
    apply linearMap_ext_pureTensor (2 * m + 1)
    intro g
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, connesB, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, cyclicShift_pow_pureTensor, insertOne_pureTensor]
    apply Finset.sum_eq_zero
    intro i _
    change (-1 : ℂ) ^ ((2 * m + 1) * i.val) •
      cocycle (m + 1) (pureTensor (2 * (m + 1)) (Fin.cons 0 (cyclicShiftTuple^[i.val] g))) = 0
    rw [cocycle_pureTensor, cocycleFun_cons_zero, smul_zero]
  exact LinearMap.congr_fun hcomp x

lemma cocycle_cp0Boundaries (m : ℕ) (x : CP0 LaurInf) (hx : x ∈ cp0Boundaries LaurInf) :
    cocycle m (x m) = 0 := by
  have hle : cp0Boundaries LaurInf ≤
      LinearMap.ker ((cocycle m).comp (LinearMap.proj m)) := by
    simp only [cp0Boundaries, sup_le_iff]
    constructor
    · rw [LinearMap.range_le_iff_comap]
      ext y
      simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.proj_apply, Submodule.mem_top, iff_true]
      cases m with
      | zero =>
          simp only [cpD1, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
          exact cocycle_hochschildB 0 (y 0)
      | succ m' =>
          simp only [cpD1, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, map_add]
          have h1 : cocycle (m' + 1) (hochschildB LaurInf (2 * (m' + 1)) (y (m' + 1))) = 0 :=
            cocycle_hochschildB (m' + 1) (y (m' + 1))
          have h2 : cocycle (m' + 1) (connesB LaurInf (2 * m' + 1) (y m')) = 0 :=
            cocycle_connesB m' (y m')
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
    · intro z hz
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.proj_apply]
      exact cocycle_eq_zero_of_mem_degen m (z m) (hz m (Set.mem_univ m))
  exact hle hx

lemma cocycle_algMap_eq_zero (n m : ℕ) (hnm : n < 2 * m) (x : TensorPow (Laur n) (2 * m)) :
    cocycle m (algMapTensor (inclHom n) (2 * m) x) = 0 := by
  have hcomp : (cocycle m).comp (algMapTensor (inclHom n) (2 * m)) = 0 := by
    apply linearMap_ext_pureTensor (2 * m)
    intro g
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, inclHom,
      algMapTensor_pureTensor, cocycle_pureTensor, cocycleFun]
    split_ifs
    · apply Matrix.det_eq_zero_of_column_eq_zero ⟨n, hnm⟩
      intro i
      simp [detMatrix, embedFin_apply]
    · rfl
  exact LinearMap.congr_fun hcomp x


abbrev Chain (G : Type) : Type := List G →₀ ℂ

noncomputable def consL {G : Type} (a : G) : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.lmapDomain ℂ ℂ (a :: ·)

noncomputable def snocL {G : Type} (a : G) : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.lmapDomain ℂ ℂ (· ++ [a])

noncomputable def mulHeadL {G : Type} [Add G] (a : G) : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.lmapDomain ℂ ℂ fun l =>
    match l with
    | [] => []
    | x :: xs => (a + x) :: xs

def rotLastList {G : Type} (l : List G) : List G :=
  match l.reverse with
  | [] => []
  | x :: xs => x :: xs.reverse

lemma rotLastList_nil {G : Type} : rotLastList ([] : List G) = [] := rfl

lemma rotLastList_append_singleton {G : Type} (l : List G) (x : G) :
    rotLastList (l ++ [x]) = x :: l := by
  simp [rotLastList]

lemma rotLastList_singleton {G : Type} (x : G) :
    rotLastList [x] = [x] := rfl

lemma rotLastList_length {G : Type} (l : List G) :
    (rotLastList l).length = l.length := by
  cases h : l.reverse with
  | nil =>
      have : l = [] := List.reverse_eq_nil_iff.mp h
      subst this; rfl
  | cons x xs =>
      simp only [rotLastList, h, List.length_cons, List.length_reverse]
      have hl : l.length = l.reverse.length := (List.length_reverse).symm
      rw [hl, h, List.length_cons]

noncomputable def rotLastL {G : Type} : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.lmapDomain ℂ ℂ rotLastList

@[simp] lemma consL_single {G : Type} (a : G) (l : List G) (c : ℂ) :
    consL a (Finsupp.single l c) = Finsupp.single (a :: l) c :=
  Finsupp.mapDomain_single

@[simp] lemma snocL_single {G : Type} (a : G) (l : List G) (c : ℂ) :
    snocL a (Finsupp.single l c) = Finsupp.single (l ++ [a]) c :=
  Finsupp.mapDomain_single

@[simp] lemma mulHeadL_single_cons {G : Type} [Add G] (a x : G) (xs : List G) (c : ℂ) :
    mulHeadL a (Finsupp.single (x :: xs) c) = Finsupp.single ((a + x) :: xs) c :=
  Finsupp.mapDomain_single

@[simp] lemma rotLastL_single {G : Type} (l : List G) (c : ℂ) :
    rotLastL (Finsupp.single l c) = Finsupp.single (rotLastList l) c :=
  Finsupp.mapDomain_single

lemma mulHeadL_consL {G : Type} [Add G] (a x : G) (c : Chain G) :
    mulHeadL a (consL x c) = consL (a + x) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single l r => simp

lemma rotLastL_snocL {G : Type} (x : G) (c : Chain G) :
    rotLastL (snocL x c) = consL x c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single l r => simp [rotLastList_append_singleton]

lemma consL_snocL {G : Type} (a b : G) (c : Chain G) :
    consL a (snocL b c) = snocL b (consL a c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single l r => simp

lemma mulHeadL_zero_of_nonempty {G : Type} [AddMonoid G] {c : Chain G}
    (hc : ∀ l ∈ c.support, l ≠ []) : mulHeadL (0 : G) c = c := by
  have : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [this]
  conv_rhs => rw [this]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  cases l with
  | nil => exact (hc [] hl rfl).elim
  | cons x xs => simp

lemma mulHeadL_add {G : Type} [AddSemigroup G] (a b : G) (c : Chain G) :
    mulHeadL a (mulHeadL b c) = mulHeadL (a + b) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single l r =>
      cases l with
      | nil => simp [mulHeadL, Finsupp.lmapDomain_apply]
      | cons x xs => simp [add_assoc]

/-! ### Inner, Hochschild, and Connes Boundaries on Lists -/

noncomputable def dInner {G : Type} [Add G] : List G → Chain G
  | [] => 0
  | [_] => 0
  | x :: y :: zs => Finsupp.single ((x + y) :: zs) 1 - consL x (dInner (y :: zs))

noncomputable def dInnerL {G : Type} [Add G] : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ dInner

@[simp] lemma dInnerL_single {G : Type} [Add G] (l : List G) (c : ℂ) :
    dInnerL (Finsupp.single l c) = c • dInner l := by
  simp [dInnerL]

lemma dInnerL_consL {G : Type} [Add G] (a : G) {c : Chain G}
    (hc : ∀ l ∈ c.support, l ≠ []) :
    dInnerL (consL a c) = mulHeadL a c - consL a (dInnerL c) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  cases l with
  | nil => exact (hc [] hl rfl).elim
  | cons x xs =>
      simp only [consL_single, dInnerL_single, dInner, smul_sub, mulHeadL_single_cons,
        map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma dInner_append_singleton {G : Type} [Add G] :
    ∀ (l : List G) (z : G),
      dInner (l ++ [z]) =
        snocL z (dInner l) +
          match l.reverse with
          | [] => 0
          | w :: ws => (-1 : ℂ) ^ ws.length • Finsupp.single (ws.reverse ++ [w + z]) 1
  | [], z => by simp [dInner]
  | [x], z => by simp [dInner]
  | x :: y :: zs, z => by
      have ih := dInner_append_singleton (y :: zs) z
      simp only [List.cons_append, dInner]
      rw [← @List.cons_append _ y zs [z], ih, map_add, map_sub, consL_snocL]
      cases h : (y :: zs).reverse with
      | nil =>
          exfalso; exact List.cons_ne_nil y zs (List.reverse_eq_nil_iff.mp h)
      | cons w ws =>
          have hrev : (x :: y :: zs).reverse = w :: (ws ++ [x]) := by
            rw [List.reverse_cons, h, List.cons_append]
          rw [hrev]
          simp only [List.length_append, List.length_singleton, List.reverse_append,
            List.reverse_singleton, List.nil_append, List.cons_append,
            map_smul, consL_single, snocL_single, pow_succ, mul_neg_one, neg_smul]
          abel

def hasZeroTail {G : Type} [Zero G] : List G → Prop
  | [] => False
  | _ :: xs => (0 : G) ∈ xs

noncomputable def degenChain (G : Type) [Zero G] : Submodule ℂ (Chain G) :=
  Submodule.span ℂ { x | ∃ l : List G, hasZeroTail l ∧ x = Finsupp.single l 1 }

lemma single_mem_degenChain {G : Type} [Zero G] {l : List G} (hl : hasZeroTail l) (c : ℂ) :
    Finsupp.single l c ∈ degenChain G := by
  have hsc : Finsupp.single l c = c • Finsupp.single l (1 : ℂ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsc]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)

lemma consL_mem_degenChain {G : Type} [Zero G] (a : G) {c : Chain G} (hc : c ∈ degenChain G) :
    consL a c ∈ degenChain G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨l, hl, rfl⟩
    rw [consL_single]
    apply single_mem_degenChain
    cases l with
    | nil => exact hl.elim
    | cons y ys =>
        simp only [hasZeroTail] at hl ⊢
        exact List.mem_cons_of_mem y hl
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma consL_zero_mem_degenChain {G : Type} [Zero G] (a : G) (l : List G) :
    consL a (Finsupp.single (0 :: l) (1 : ℂ)) ∈ degenChain G := by
  rw [consL_single]
  exact single_mem_degenChain (by simp [hasZeroTail]) 1

noncomputable def bRawList {G : Type} [Add G] : List G → Chain G
  | [] => 0
  | [_] => 0
  | a :: xs =>
      mulHeadL a (Finsupp.single xs 1) - consL a (dInner xs) +
        (-1 : ℂ) ^ xs.length • mulHeadL a (rotLastL (Finsupp.single xs 1))

noncomputable def bRawL {G : Type} [Add G] : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ bRawList

@[simp] lemma bRawL_single {G : Type} [Add G] (l : List G) (c : ℂ) :
    bRawL (Finsupp.single l c) = c • bRawList l := by
  simp [bRawL]

lemma bRawL_consL {G : Type} [Add G] (a : G) {c : Chain G}
    (hc : ∀ l ∈ c.support, l ≠ [])
    {k : ℕ} (hlen : ∀ l ∈ c.support, l.length = k) :
    bRawL (consL a c) =
      mulHeadL a c - consL a (dInnerL c) + (-1 : ℂ) ^ k • mulHeadL a (rotLastL c) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hne := hc l hl
  have hlenl := hlen l hl
  cases l with
  | nil => exact (hne rfl).elim
  | cons x xs =>
      simp only [consL_single, bRawL_single, bRawList, dInnerL_single, rotLastL_single,
        smul_add, smul_sub, map_smul, hlenl]
      rw [smul_comm]
      have h1 : mulHeadL a (Finsupp.single (x :: xs) (c (x :: xs))) =
          c (x :: xs) • mulHeadL a (Finsupp.single (x :: xs) 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      have h2 : mulHeadL a (Finsupp.single (rotLastList (x :: xs)) (c (x :: xs))) =
          c (x :: xs) • mulHeadL a (Finsupp.single (rotLastList (x :: xs)) 1) := by
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, h2]

def cycList {G : Type} (l : List G) (i : ℕ) : List G :=
  rotLastList^[i] l

lemma cycList_eq_drop_append_take {G : Type} :
    ∀ (l : List G) (i : ℕ), i ≤ l.length →
      cycList l i = l.drop (l.length - i) ++ l.take (l.length - i)
  | l, 0, _ => by simp [cycList]
  | l, i + 1, hi => by
      have ih := cycList_eq_drop_append_take l i (Nat.le_of_succ_le hi)
      rw [cycList, Function.iterate_succ_apply', ← cycList, ih]
      set k := l.length - (i + 1) with hk_def
      have hk : k < l.length := by omega
      have hki : l.length - i = k + 1 := by omega
      rw [hki]
      have htake : l.take (k + 1) = l.take k ++ [l[k]] := List.take_succ_eq_append_getElem hk
      have hdrop : l.drop k = l[k] :: l.drop (k + 1) := List.drop_eq_getElem_cons hk
      rw [htake, ← List.append_assoc, rotLastList_append_singleton, hdrop, List.cons_append]

noncomputable def BRawList {G : Type} [Zero G] : List G → Chain G
  | [] => 0
  | a :: xs =>
      ∑ i : Fin (xs.length + 1),
        (-1 : ℂ) ^ (xs.length * i.val) • Finsupp.single (0 :: cycList (a :: xs) i.val) 1

noncomputable def BRawL {G : Type} [Zero G] : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ BRawList

@[simp] lemma BRawL_single {G : Type} [Zero G] (l : List G) (c : ℂ) :
    BRawL (Finsupp.single l c) = c • BRawList l := by
  simp [BRawL]

/-! ### Part 4: 1-Variable Unit Chern Character `ch1` -/

def altList : ℕ → List ℤ
  | 0 => [-1, 1]
  | r + 1 => (-1 : ℤ) :: (1 : ℤ) :: altList r

lemma altList_length (r : ℕ) : (altList r).length = 2 * r + 2 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [altList, ih]; omega

lemma altList_last (r : ℕ) :
    ∃ ys : List ℤ, altList r = ys ++ [1] ∧ ys.length = 2 * r + 1 := by
  induction r with
  | zero => exact ⟨[-1], rfl, rfl⟩
  | succ r ih =>
      rcases ih with ⟨ys, hys, hlen⟩
      refine ⟨(-1 : ℤ) :: (1 : ℤ) :: ys, ?_, ?_⟩
      · simp [altList, hys]
      · simp [hlen]; omega

lemma rotLastList_altList (r : ℕ) :
    rotLastList (altList r) = (1 : ℤ) :: (altList r).take (2 * r + 1) := by
  rcases altList_last r with ⟨ys, hys, hlen⟩
  rw [hys, rotLastList_append_singleton, List.take_left' hlen]

lemma consL_dInner_altList_mem_degen :
    ∀ (r : ℕ) (a : ℤ),
      consL a (dInner (altList r)) ∈ degenChain ℤ ∧
      consL a (dInner ((1 : ℤ) :: altList r)) ∈ degenChain ℤ
  | 0, a => by
      have h1 : (-1 : ℤ) + 1 = 0 := by ring
      have h2 : (1 : ℤ) + (-1) = 0 := by ring
      constructor
      · simp only [altList, dInner, h1, map_zero, sub_zero, consL_single]
        exact single_mem_degenChain (by simp [hasZeroTail]) 1
      · simp only [altList, dInner, h2, h1, map_zero, sub_zero, map_sub, consL_single]
        apply Submodule.sub_mem
        · exact single_mem_degenChain (by simp [hasZeroTail]) 1
        · exact single_mem_degenChain (by simp [hasZeroTail]) 1
  | r + 1, a => by
      have ih := consL_dInner_altList_mem_degen r
      have h1 : (-1 : ℤ) + 1 = 0 := by ring
      have h2 : (1 : ℤ) + (-1) = 0 := by ring
      have hA : consL a (dInner (altList (r + 1))) ∈ degenChain ℤ := by
        simp only [altList, dInner, h1, map_sub, consL_single]
        apply Submodule.sub_mem
        · exact single_mem_degenChain (by simp [hasZeroTail]) 1
        · exact consL_mem_degenChain a (ih (-1)).2
      refine ⟨hA, ?_⟩
      have hB : consL (1 : ℤ) (dInner (altList (r + 1))) ∈ degenChain ℤ := by
        simp only [altList, dInner, h1, map_sub, consL_single]
        apply Submodule.sub_mem
        · exact single_mem_degenChain (by simp [hasZeroTail]) 1
        · exact consL_mem_degenChain 1 (ih (-1)).2
      have hstep : consL a (dInner ((1 : ℤ) :: altList (r + 1))) =
          Finsupp.single (a :: (0 : ℤ) :: (1 : ℤ) :: altList r) 1 -
            consL a (consL (1 : ℤ) (dInner (altList (r + 1)))) := by
        conv_lhs => rw [altList, dInner, h2]
        rw [map_sub, consL_single]
        rfl
      rw [hstep]
      apply Submodule.sub_mem
      · exact single_mem_degenChain (by simp [hasZeroTail]) 1
      · exact consL_mem_degenChain a hB

lemma rotLastList_twice_altList (r : ℕ) :
    rotLastList (rotLastList (altList r)) = altList r := by
  have hlast2 : ∀ k : ℕ, ∃ zs : List ℤ, altList k = zs ++ [-1, 1] := by
    intro k
    induction k with
    | zero => exact ⟨[], rfl⟩
    | succ k ihk =>
        rcases ihk with ⟨zs, hzs⟩
        exact ⟨(-1 : ℤ) :: (1 : ℤ) :: zs, by simp [altList, hzs]⟩
  have heq : ∀ k : ℕ, ∀ zs : List ℤ, altList k = zs ++ [-1, 1] →
      (-1 : ℤ) :: (1 : ℤ) :: zs = altList k := by
    intro k
    induction k with
    | zero =>
        intro zs hzs
        have hz : zs = [] := by
          have := congrArg List.length hzs
          simp [altList] at this
          exact this
        subst hz; rfl
    | succ k ihk =>
        intro zs hzs
        cases zs with
        | nil =>
            have := congrArg List.length hzs
            simp [altList, altList_length] at this
        | cons a zs1 =>
            cases zs1 with
            | nil =>
                have := congrArg List.length hzs
                simp [altList, altList_length] at this
            | cons b zs2 =>
                simp only [altList, List.cons_append, List.cons.injEq] at hzs
                rcases hzs with ⟨rfl, rfl, htail⟩
                simp only [altList, List.cons.injEq, true_and]
                exact ihk zs2 htail
  rcases hlast2 r with ⟨zs, hzs⟩
  have hstep1 : rotLastList (altList r) = (1 : ℤ) :: (zs ++ [-1]) := by
    rw [hzs, show zs ++ [-1, 1] = (zs ++ [-1]) ++ [1] by simp, rotLastList_append_singleton]
  have hstep2 : rotLastList (rotLastList (altList r)) = (-1 : ℤ) :: (1 : ℤ) :: zs := by
    rw [hstep1, show (1 : ℤ) :: (zs ++ [-1]) = ((1 : ℤ) :: zs) ++ [-1] by simp,
      rotLastList_append_singleton]
  rw [hstep2]
  exact heq r zs hzs

lemma cycList_altList (r i : ℕ) :
    cycList (altList r) i = if i % 2 = 0 then altList r else rotLastList (altList r) := by
  induction i with
  | zero => simp [cycList]
  | succ i ih =>
      rw [cycList, Function.iterate_succ_apply', ← cycList, ih]
      by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 ≠ 0 := by omega
        simp [h, h1]
      · have h1 : (i + 1) % 2 = 0 := by omega
        simp [h, h1, rotLastList_twice_altList]

lemma bRawList_altList_succ (r : ℕ) :
    bRawList (altList (r + 1)) -
      (Finsupp.single ((0 : ℤ) :: altList r) 1 -
        Finsupp.single ((0 : ℤ) :: rotLastList (altList r)) 1) ∈ degenChain ℤ := by
  have hlen : ((1 : ℤ) :: altList r).length = 2 * r + 3 := by
    simp [altList_length]
  have hodd : (-1 : ℂ) ^ (2 * r + 3) = -1 := by
    rw [show 2 * r + 3 = 2 * (r + 1) + 1 by omega, pow_succ, pow_mul]
    norm_num
  have h1 : (-1 : ℤ) + 1 = 0 := by ring
  rcases altList_last r with ⟨ys, hys, _⟩
  have hrot : rotLastList ((1 : ℤ) :: altList r) = (1 : ℤ) :: rotLastList (altList r) := by
    rw [hys, show (1 : ℤ) :: (ys ++ [1]) = ((1 : ℤ) :: ys) ++ [1] by simp,
      rotLastList_append_singleton, rotLastList_append_singleton]
  simp only [altList, bRawList, hlen, hodd, neg_one_smul, mulHeadL_single_cons, rotLastL_single,
    hrot, h1]
  have hsub : Finsupp.single ((0 : ℤ) :: altList r) (1 : ℂ) -
      consL (-1) (dInner ((1 : ℤ) :: altList r)) +
      -Finsupp.single ((0 : ℤ) :: rotLastList (altList r)) (1 : ℂ) -
      (Finsupp.single ((0 : ℤ) :: altList r) (1 : ℂ) -
        Finsupp.single ((0 : ℤ) :: rotLastList (altList r)) (1 : ℂ)) =
      -consL (-1) (dInner ((1 : ℤ) :: altList r)) := by abel
  rw [hsub]
  exact Submodule.neg_mem _ (consL_dInner_altList_mem_degen r (-1)).2

lemma BRawList_altList (r : ℕ) :
    BRawList (altList r) =
      (r + 1 : ℂ) • (Finsupp.single ((0 : ℤ) :: altList r) 1 -
        Finsupp.single ((0 : ℤ) :: rotLastList (altList r)) 1) := by
  have hhead : ∃ xs, altList r = (-1 : ℤ) :: xs ∧ xs.length = 2 * r + 1 := by
    cases r with
    | zero => exact ⟨[1], rfl, rfl⟩
    | succ r => exact ⟨(1 : ℤ) :: altList r, rfl, by simp [altList_length]; omega⟩
  rcases hhead with ⟨xs, hxs, hxslen⟩
  rw [hxs]
  simp only [BRawList, hxslen]
  rw [← hxs]
  have hsum : (∑ i : Fin (xs.length + 1),
      (-1 : ℂ) ^ ((2 * r + 1) * i.val) •
        Finsupp.single ((0 : ℤ) :: cycList (altList r) i.val) (1 : ℂ)) =
      ∑ _k : Fin (r + 1),
        (Finsupp.single ((0 : ℤ) :: altList r) (1 : ℂ) -
          Finsupp.single ((0 : ℤ) :: rotLastList (altList r)) (1 : ℂ)) := by
    let e : Fin (r + 1) × Fin 2 ≃ Fin (xs.length + 1) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun p => by
          ext
          · dsimp; omega
          · dsimp; omega
        right_inv := fun i => by ext; dsimp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.sum_univ_two]
    simp only [e, Equiv.coe_fn_mk, Fin.val_zero, add_zero, Fin.val_one]
    have heven : (-1 : ℂ) ^ ((2 * r + 1) * (2 * k.val)) = 1 := by
      rw [show (2 * r + 1) * (2 * k.val) = 2 * ((2 * r + 1) * k.val) by ring, pow_mul]
      norm_num
    have hodd : (-1 : ℂ) ^ ((2 * r + 1) * (2 * k.val + 1)) = -1 := by
      rw [show (2 * r + 1) * (2 * k.val + 1) = 2 * (2 * r * k.val + r + k.val) + 1 by ring,
        pow_succ, pow_mul]
      norm_num
    have hc1 : cycList (altList r) (2 * k.val) = altList r := by
      rw [cycList_altList]; simp
    have hc2 : cycList (altList r) (2 * k.val + 1) = rotLastList (altList r) := by
      rw [cycList_altList]
      simp
    rw [heven, hodd, hc1, hc2, one_smul, neg_one_smul, sub_eq_add_neg]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  rfl

noncomputable def ch1 (r : ℕ) : Chain ℤ :=
  ((-1 : ℂ) ^ r * (Nat.factorial r : ℂ)) • Finsupp.single (altList r) 1

lemma bRawL_ch1_zero : bRawL (ch1 0) = 0 := by
  simp [ch1, altList, bRawList, dInner, rotLastList]

lemma bRawL_add_BRawL_ch1 (r : ℕ) :
    bRawL (ch1 (r + 1)) + BRawL (ch1 r) ∈ degenChain ℤ := by
  simp only [ch1, map_smul, bRawL_single, BRawL_single, smul_smul, BRawList_altList,
    mul_one, one_mul]
  have hcoeff : (-1 : ℂ) ^ (r + 1) * ((r + 1).factorial : ℂ) =
      -(((-1 : ℂ) ^ r * (r.factorial : ℂ)) * (r + 1 : ℂ)) := by
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    ring
  rw [hcoeff]
  have hmem := bRawList_altList_succ r
  have hneg : -(bRawList (altList (r + 1)) -
      (Finsupp.single ((0 : ℤ) :: altList r) 1 -
        Finsupp.single ((0 : ℤ) :: rotLastList (altList r)) 1)) ∈ degenChain ℤ :=
    Submodule.neg_mem _ hmem
  have hsmul := Submodule.smul_mem _ (((-1 : ℂ) ^ r * (r.factorial : ℂ)) * (r + 1 : ℂ)) hneg
  convert hsmul using 1
  simp only [neg_smul, smul_neg, smul_sub]
  abel

/-! ### Part 5A: Shuffle Product `shC` and Exact Leibniz Rule `bRawL_shRawL` -/

noncomputable def shC {G : Type} : List G → List G → Chain G
  | [], ys => Finsupp.single ys 1
  | x :: xs, [] => Finsupp.single (x :: xs) 1
  | x :: xs, y :: ys =>
      consL x (shC xs (y :: ys)) + (-1 : ℂ) ^ (xs.length + 1) • consL y (shC (x :: xs) ys)

lemma shC_nil_left {G : Type} (ys : List G) : shC [] ys = Finsupp.single ys 1 := by
  simp [shC]

lemma shC_nil_right {G : Type} (xs : List G) : shC xs [] = Finsupp.single xs 1 := by
  cases xs <;> simp [shC]

lemma shC_support_length {G : Type} :
    ∀ (xs ys : List G) (l : List G), l ∈ (shC xs ys).support →
      l.length = xs.length + ys.length
  | [], ys, l, hl => by
      classical
      rw [shC_nil_left, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : ys = l
      · subst h; simp
      · simp [h] at hl
  | x :: xs, [], l, hl => by
      classical
      rw [shC_nil_right, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : x :: xs = l
      · subst h; simp
      · simp [h] at hl
  | x :: xs, y :: ys, l, hl => by
      classical
      simp only [shC] at hl
      have hmem := Finsupp.support_add hl
      rcases Finset.mem_union.mp hmem with h1 | h2
      · have h1' := Finsupp.mapDomain_support h1
        rcases Finset.mem_image.mp h1' with ⟨l', hl', rfl⟩
        have ih := shC_support_length xs (y :: ys) l' hl'
        simp [ih]; omega
      · have h2' := Finsupp.support_smul h2
        have h2'' := Finsupp.mapDomain_support h2'
        rcases Finset.mem_image.mp h2'' with ⟨l', hl', rfl⟩
        have ih := shC_support_length (x :: xs) ys l' hl'
        simp [ih]; omega

lemma shC_support_nonempty {G : Type} {xs ys : List G} (h : xs ≠ [] ∨ ys ≠ []) :
    ∀ l ∈ (shC xs ys).support, l ≠ [] := by
  intro l hl hnil
  have hlen := shC_support_length xs ys l hl
  rw [hnil, List.length_nil] at hlen
  rcases h with hx | hy
  · cases xs with
    | nil => exact hx rfl
    | cons _ _ => simp at hlen; omega
  · cases ys with
    | nil => exact hy rfl
    | cons _ _ => simp at hlen

lemma shC_snoc {G : Type} :
    ∀ (xs ys : List G) (a b : G),
      shC (xs ++ [a]) (ys ++ [b]) =
        (-1 : ℂ) ^ (ys.length + 1) • snocL a (shC xs (ys ++ [b])) +
          snocL b (shC (xs ++ [a]) ys)
  | [], [], a, b => by
      simp [shC]
      abel
  | [], y :: ys, a, b => by
      have ih := shC_snoc [] ys a b
      simp only [List.nil_append, List.cons_append, shC, List.length_nil, zero_add, pow_one,
        neg_one_smul, shC_nil_left, List.length_cons] at ih ⊢
      rw [ih]
      simp only [map_add, map_neg, map_smul, consL_snocL, consL_single, snocL_single,
        List.cons_append, pow_succ, mul_neg_one, neg_smul, neg_add, neg_neg]
      abel
  | x :: xs, [], a, b => by
      have ih := shC_snoc xs [] a b
      simp only [List.nil_append, List.cons_append, shC, List.length_nil, zero_add, pow_one,
        neg_one_smul, shC_nil_right, List.length_cons, List.length_append] at ih ⊢
      rw [ih]
      simp only [map_add, map_neg, map_smul, consL_snocL, consL_single, snocL_single,
        List.cons_append, pow_succ, mul_neg_one, neg_smul, neg_add, neg_neg]
      abel
  | x :: xs, y :: ys, a, b => by
      have ih1 := shC_snoc xs (y :: ys) a b
      have ih2 := shC_snoc (x :: xs) ys a b
      simp only [List.cons_append, shC, List.length_cons, List.length_append,
        List.length_nil, zero_add] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp only [map_add, map_smul, consL_snocL, smul_add, smul_smul]
      have hsign : (-1 : ℂ) ^ (xs.length + 1 + 1) * (-1 : ℂ) ^ (ys.length + 1) =
          (-1 : ℂ) ^ (ys.length + 1 + 1) * (-1 : ℂ) ^ (xs.length + 1) := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      rw [hsign]
      abel

noncomputable def shCL {G : Type} : Chain G →ₗ[ℂ] Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ fun xs => Finsupp.linearCombination ℂ fun ys => shC xs ys

@[simp] lemma shCL_single {G : Type} (xs ys : List G) (c₁ c₂ : ℂ) :
    shCL (Finsupp.single xs c₁) (Finsupp.single ys c₂) = (c₁ * c₂) • shC xs ys := by
  simp [shCL, mul_smul]

lemma shCL_single_nil_left {G : Type} (c : Chain G) :
    shCL (Finsupp.single [] 1) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single l r => simp [shC_nil_left]

lemma shCL_single_nil_right {G : Type} (c : Chain G) :
    shCL c (Finsupp.single [] 1) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single l r => simp [shC_nil_right]

lemma shCL_consL_left {G : Type} (a : G) {c : Chain G} {k : ℕ}
    (hlen : ∀ l ∈ c.support, l.length = k) (y : G) (ys : List G) :
    shCL (consL a c) (Finsupp.single (y :: ys) 1) =
      consL a (shCL c (Finsupp.single (y :: ys) 1)) +
        (-1 : ℂ) ^ (k + 1) • consL y (shCL (consL a c) (Finsupp.single ys 1)) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hlenl := hlen l hl
  simp only [consL_single, shCL_single, mul_one, shC, hlenl, map_smul, smul_add]
  rw [smul_comm]

lemma shCL_consL_right {G : Type} (x : G) (xs : List G) (b : G) (c : Chain G) :
    shCL (Finsupp.single (x :: xs) 1) (consL b c) =
      consL x (shCL (Finsupp.single xs 1) (consL b c)) +
        (-1 : ℂ) ^ (xs.length + 1) • consL b (shCL (Finsupp.single (x :: xs) 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
      simp only [map_add, hu, hv, smul_add]
      abel
  | single l r =>
      simp only [consL_single, shCL_single, one_mul, shC, map_smul, smul_add]
      rw [smul_comm]

lemma dInner_support_length {G : Type} [Add G] :
    ∀ (l : List G) (m : List G), m ∈ (dInner l).support → m.length + 1 = l.length
  | [], m, hm => by simp [dInner] at hm
  | [_], m, hm => by simp [dInner] at hm
  | x :: y :: zs, m, hm => by
      classical
      simp only [dInner] at hm
      have hmem := Finsupp.support_sub hm
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h1
        by_cases heq : (x + y) :: zs = m
        · subst heq; simp
        · simp [heq] at h1
      · have h2' := Finsupp.mapDomain_support h2
        rcases Finset.mem_image.mp h2' with ⟨m', hm', rfl⟩
        have ih := dInner_support_length (y :: zs) m' hm'
        simp only [List.length_cons] at ih ⊢
        omega

lemma dInnerL_shC {G : Type} [AddCommMonoid G] :
    ∀ (xs ys : List G),
      dInnerL (shC xs ys) =
        shCL (dInner xs) (Finsupp.single ys 1) +
          (-1 : ℂ) ^ xs.length • shCL (Finsupp.single xs 1) (dInner ys)
  | [], ys => by
      simp [shC_nil_left, dInner, shCL_single_nil_left]
  | x :: xs, [] => by
      simp [shC_nil_right, dInner, shCL_single_nil_right]
  | x :: xs, y :: ys => by
      have ih1 := dInnerL_shC xs (y :: ys)
      have ih2 := dInnerL_shC (x :: xs) ys
      simp only [shC, map_add, map_smul]
      rw [dInnerL_consL x (shC_support_nonempty (Or.inr (List.cons_ne_nil y ys))),
        dInnerL_consL y (shC_support_nonempty (Or.inl (List.cons_ne_nil x xs))),
        ih1, ih2]
      cases xs with
      | nil =>
          cases ys with
          | nil =>
              simp only [List.length_nil, zero_add, pow_one, neg_one_smul, shC_nil_left,
                shC_nil_right, mulHeadL_single_cons, dInner, map_zero, LinearMap.zero_apply,
                add_zero, smul_zero, sub_zero, add_comm x y]
              abel
          | cons y2 ys' =>
              simp only [List.length_nil, zero_add, pow_one, neg_one_smul, pow_zero, one_smul,
                List.length_cons, shC_nil_left, shC, mulHeadL_single_cons, map_add, map_neg,
                map_sub, mulHeadL_consL, dInner, shCL_single, one_mul, map_zero,
                LinearMap.zero_apply, zero_add, shCL_single_nil_left, consL_single]
              rw [shCL_consL_right x [] y (dInner (y2 :: ys')), shCL_single_nil_left]
              simp only [List.length_nil, zero_add, pow_one, neg_one_smul, add_comm y x]
              abel
      | cons x2 xs' =>
          cases ys with
          | nil =>
              have hlen_x : ∀ l ∈ (dInner (x2 :: xs')).support, l.length = xs'.length := by
                intro l hl
                have := dInner_support_length (x2 :: xs') l hl
                simp at this; omega
              simp only [List.length_cons, shC_nil_right, shC, mulHeadL_single_cons,
                map_add, map_smul, map_sub, mulHeadL_consL, dInner, map_zero,
                LinearMap.sub_apply, smul_zero, add_zero, consL_single]
              rw [shCL_consL_left x hlen_x y [], shCL_single_nil_right, shCL_single_nil_right,
                shCL_single, mul_one]
              simp only [shC, pow_succ, mul_neg_one, neg_smul, one_smul, smul_add, smul_sub,
                add_comm y x]
              abel
          | cons y2 ys' =>
              have hlen_x : ∀ l ∈ (dInner (x2 :: xs')).support, l.length = xs'.length := by
                intro l hl
                have := dInner_support_length (x2 :: xs') l hl
                simp at this; omega
              simp only [List.length_cons, shC, map_add, map_smul, map_sub, mulHeadL_consL,
                dInner, LinearMap.sub_apply, shCL_single, mul_one, one_mul, smul_add, smul_sub,
                smul_smul]
              rw [shCL_consL_left x hlen_x y (y2 :: ys'),
                shCL_consL_right x (x2 :: xs') y (dInner (y2 :: ys'))]
              simp only [List.length_cons, smul_add, smul_smul, one_smul, add_comm y x]
              have hc2 : (-1 : ℂ) ^ (xs'.length + 1 + 1) * (-1 : ℂ) ^ (xs'.length + 1 + 1) = 1 := by
                rw [← pow_add, show (xs'.length + 1 + 1) + (xs'.length + 1 + 1) =
                  2 * (xs'.length + 2) by omega, pow_mul]
                norm_num
              have hc3 : (-1 : ℂ) ^ (xs'.length + 1 + 1) * (-1 : ℂ) ^ (xs'.length + 1) = -1 := by
                rw [← pow_add, show (xs'.length + 1 + 1) + (xs'.length + 1) =
                  2 * (xs'.length + 1) + 1 by omega, pow_succ, pow_mul]
                norm_num
              have hc4 : (-1 : ℂ) ^ (xs'.length + 1) * (-1 : ℂ) ^ (xs'.length + 1) = 1 := by
                rw [← pow_add, show (xs'.length + 1) + (xs'.length + 1) =
                  2 * (xs'.length + 1) by omega, pow_mul]
                norm_num
              rw [hc2, hc3, hc4, one_smul, neg_one_smul,
                show (-1 : ℂ) ^ (xs'.length + 1 + 1) = -(-1 : ℂ) ^ (xs'.length + 1) by
                  rw [pow_succ]; ring]
              simp only [neg_smul, one_smul]
              abel

lemma exists_snoc_of_ne_nil {G : Type} :
    ∀ {l : List G}, l ≠ [] → ∃ (init : List G) (last : G), l = init ++ [last]
  | l, hl => by
      cases h : l.reverse with
      | nil => exact (hl (List.reverse_eq_nil_iff.mp h)).elim
      | cons x xs =>
          refine ⟨xs.reverse, x, ?_⟩
          have := congrArg List.reverse h
          simpa using this

noncomputable def shRawList {G : Type} [Add G] : List G → List G → Chain G
  | [], _ => 0
  | _, [] => 0
  | a₀ :: xs, b₀ :: ys => consL (a₀ + b₀) (shC xs ys)

noncomputable def shRawL {G : Type} [Add G] : Chain G →ₗ[ℂ] Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ fun a => Finsupp.linearCombination ℂ fun b => shRawList a b

@[simp] lemma shRawL_single {G : Type} [Add G] (a b : List G) (c₁ c₂ : ℂ) :
    shRawL (Finsupp.single a c₁) (Finsupp.single b c₂) = (c₁ * c₂) • shRawList a b := by
  simp [shRawL, mul_smul]

lemma shRawL_consL_left {G : Type} [Add G] (a₀ : G) (c : Chain G) (b₀ : G) (ys : List G) :
    shRawL (consL a₀ c) (Finsupp.single (b₀ :: ys) 1) =
      consL (a₀ + b₀) (shCL c (Finsupp.single ys 1)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single xs r => simp [shRawList]

lemma shRawL_consL_right {G : Type} [Add G] (a₀ : G) (xs : List G) (b₀ : G) (c : Chain G) :
    shRawL (Finsupp.single (a₀ :: xs) 1) (consL b₀ c) =
      consL (a₀ + b₀) (shCL (Finsupp.single xs 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single ys r => simp [shRawList]

lemma bRawL_shRawList {G : Type} [AddCommMonoid G] (a₀ : G) (xs : List G) (b₀ : G) (ys : List G) :
    bRawL (shRawList (a₀ :: xs) (b₀ :: ys)) =
      shRawL (bRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) +
        (-1 : ℂ) ^ xs.length • shRawL (Finsupp.single (a₀ :: xs) 1) (bRawList (b₀ :: ys)) := by
  cases xs with
  | nil =>
      cases ys with
      | nil =>
          simp [shRawList, shC, bRawList]
      | cons y ys' =>
          obtain ⟨ys_i, y_l, hys_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil y ys')
          have hrot_y : rotLastList (y :: ys') = y_l :: ys_i := by
            rw [hys_eq, rotLastList_append_singleton]
          simp only [List.length_nil, pow_zero, one_smul, shRawList, shC_nil_left, consL_single,
            bRawL_single, bRawList, map_zero, LinearMap.zero_apply, zero_add, map_add, map_sub,
            map_smul, mulHeadL_single_cons, rotLastL_single, hrot_y, shRawL_single, one_mul,
            shRawL_consL_right, shCL_single_nil_left, add_assoc]
  | cons x xs' =>
      cases ys with
      | nil =>
          obtain ⟨xs_i, x_l, hxs_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil x xs')
          have hrot_x : rotLastList (x :: xs') = x_l :: xs_i := by
            rw [hxs_eq, rotLastList_append_singleton]
          simp only [shRawList, shC_nil_right, consL_single, bRawL_single, bRawList, map_zero,
            smul_zero, add_zero, map_add, map_sub, map_smul, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.smul_apply, mulHeadL_single_cons, rotLastL_single,
            hrot_x, shRawL_single, mul_one, one_smul, shRawL_consL_left, shCL_single_nil_right]
          have ha1 : a₀ + b₀ + x = a₀ + x + b₀ := by abel
          have ha2 : a₀ + b₀ + x_l = a₀ + x_l + b₀ := by abel
          rw [ha1, ha2]
      | cons y ys' =>
          rw [shRawList, bRawL_consL (a₀ + b₀)
            (shC_support_nonempty (Or.inl (List.cons_ne_nil x xs')))
            (shC_support_length (x :: xs') (y :: ys'))]
          obtain ⟨xs_i, x_l, hxs_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil x xs')
          obtain ⟨ys_i, y_l, hys_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil y ys')
          have hxs_len : (x :: xs').length = xs_i.length + 1 := by
            rw [hxs_eq]; simp
          have hys_len : (y :: ys').length = ys_i.length + 1 := by
            rw [hys_eq]; simp
          have hhead : mulHeadL (a₀ + b₀) (shC (x :: xs') (y :: ys')) =
              consL ((a₀ + x) + b₀) (shC xs' (y :: ys')) +
                (-1 : ℂ) ^ (x :: xs').length •
                  consL (a₀ + (b₀ + y)) (shC (x :: xs') ys') := by
            simp only [shC, map_add, map_smul, mulHeadL_consL, List.length_cons]
            congr 1
            · congr 1; abel
            · congr 2; abel
          rw [dInnerL_shC, map_add, map_smul]
          have hlast : (-1 : ℂ) ^ ((x :: xs').length + (y :: ys').length) •
              mulHeadL (a₀ + b₀) (rotLastL (shC (x :: xs') (y :: ys'))) =
              (-1 : ℂ) ^ (x :: xs').length • consL ((a₀ + x_l) + b₀) (shC xs_i (y :: ys')) +
                (-1 : ℂ) ^ (x :: xs').length •
                  ((-1 : ℂ) ^ (y :: ys').length •
                    consL (a₀ + (b₀ + y_l)) (shC (x :: xs') ys_i)) := by
            conv_lhs => rw [hxs_eq, hys_eq, shC_snoc]
            rw [map_add, map_smul, rotLastL_snocL, rotLastL_snocL, map_add, map_smul,
              mulHeadL_consL, mulHeadL_consL, ← hxs_eq, ← hys_eq, smul_add, smul_smul,
              hxs_len, hys_len]
            have hs1 : (-1 : ℂ) ^ (xs_i.length + 1 + (ys_i.length + 1)) *
                (-1 : ℂ) ^ (ys_i.length + 1) = (-1 : ℂ) ^ (xs_i.length + 1) := by
              rw [← pow_add, show xs_i.length + 1 + (ys_i.length + 1) + (ys_i.length + 1) =
                (xs_i.length + 1) + 2 * (ys_i.length + 1) by omega, pow_add, pow_mul]
              norm_num
            have hs2 : (-1 : ℂ) ^ (xs_i.length + 1 + (ys_i.length + 1)) =
                (-1 : ℂ) ^ (xs_i.length + 1) * (-1 : ℂ) ^ (ys_i.length + 1) := pow_add _ _ _
            rw [hs1, hs2, mul_smul]
            congr 1
            · congr 2; abel
            · congr 3; abel
          rw [hhead, hlast]
          simp only [bRawList, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, mulHeadL_single_cons, rotLastL_single, shRawL_single,
            mul_one, one_smul, shRawL_consL_left, shRawL_consL_right, shRawList]
          have hrot_x : rotLastList (x :: xs') = x_l :: xs_i := by
            rw [hxs_eq, rotLastList_append_singleton]
          have hrot_y : rotLastList (y :: ys') = y_l :: ys_i := by
            rw [hys_eq, rotLastList_append_singleton]
          rw [hrot_x, hrot_y]
          simp only [mulHeadL_single_cons, shRawL_single, mul_one, one_smul, shRawList,
            smul_add, smul_sub]
          abel

/-! ### Part 5B: Cyclic Shuffle `shBeforeC` and Loday Identity `bRawL_shPrimeRawL` -/

noncomputable def shBeforeC {G : Type} :
    List G → G → List G → List G → G → List G → Chain G
  | [], a₀, u₂, [], b₀, v₂ =>
      consL a₀ (shC u₂ (b₀ :: v₂))
  | [], a₀, u₂, y :: v₁, b₀, v₂ =>
      consL a₀ (shC u₂ (y :: v₁ ++ b₀ :: v₂)) +
        (-1 : ℂ) ^ (u₂.length + 1) • consL y (shBeforeC [] a₀ u₂ v₁ b₀ v₂)
  | x :: u₁, a₀, u₂, [], b₀, v₂ =>
      consL x (shBeforeC u₁ a₀ u₂ [] b₀ v₂)
  | x :: u₁, a₀, u₂, y :: v₁, b₀, v₂ =>
      consL x (shBeforeC u₁ a₀ u₂ (y :: v₁) b₀ v₂) +
        (-1 : ℂ) ^ (u₁.length + u₂.length + 2) •
          consL y (shBeforeC (x :: u₁) a₀ u₂ v₁ b₀ v₂)

lemma shBeforeC_support_length {G : Type} :
    ∀ (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ l : List G),
      l ∈ (shBeforeC u₁ a₀ u₂ v₁ b₀ v₂).support →
        l.length = u₁.length + u₂.length + v₁.length + v₂.length + 2
  | [], a₀, u₂, [], b₀, v₂, l, hl => by
      classical
      simp only [shBeforeC] at hl
      have h1 := Finsupp.mapDomain_support hl
      rcases Finset.mem_image.mp h1 with ⟨l', hl', rfl⟩
      have := shC_support_length u₂ (b₀ :: v₂) l' hl'
      simp [this]; omega
  | [], a₀, u₂, y :: v₁, b₀, v₂, l, hl => by
      classical
      simp only [shBeforeC] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        have := shC_support_length u₂ (y :: v₁ ++ b₀ :: v₂) l' hl'
        simp [this]; omega
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        have := shBeforeC_support_length [] a₀ u₂ v₁ b₀ v₂ l' hl'
        simp [this]; omega
  | x :: u₁, a₀, u₂, [], b₀, v₂, l, hl => by
      classical
      simp only [shBeforeC] at hl
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
      have := shBeforeC_support_length u₁ a₀ u₂ [] b₀ v₂ l' hl'
      simp [this]; omega
  | x :: u₁, a₀, u₂, y :: v₁, b₀, v₂, l, hl => by
      classical
      simp only [shBeforeC] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        have := shBeforeC_support_length u₁ a₀ u₂ (y :: v₁) b₀ v₂ l' hl'
        simp [this]; omega
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        have := shBeforeC_support_length (x :: u₁) a₀ u₂ v₁ b₀ v₂ l' hl'
        simp [this]; omega

lemma shBeforeC_support_nonempty {G : Type}
    (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ : List G) :
    ∀ l ∈ (shBeforeC u₁ a₀ u₂ v₁ b₀ v₂).support, l ≠ [] := by
  intro l hl hnil
  have := shBeforeC_support_length u₁ a₀ u₂ v₁ b₀ v₂ l hl
  rw [hnil, List.length_nil] at this
  omega

lemma shBeforeC_nil_nil {G : Type} :
    ∀ (u₁ : List G) (a₀ : G) (v₁ : List G) (b₀ : G),
      shBeforeC u₁ a₀ [] v₁ b₀ [] = snocL b₀ (shC (u₁ ++ [a₀]) v₁)
  | [], a₀, [], b₀ => by simp [shBeforeC, shC]
  | [], a₀, y :: v₁, b₀ => by
      have ih := shBeforeC_nil_nil [] a₀ v₁ b₀
      simp only [shBeforeC, shC_nil_left, List.length_nil, zero_add, pow_one, neg_one_smul,
        List.nil_append, shC, List.cons_append] at ih ⊢
      rw [ih]
      simp only [map_add, map_neg, consL_snocL, consL_single, snocL_single, List.cons_append]
  | x :: u₁, a₀, [], b₀ => by
      have ih := shBeforeC_nil_nil u₁ a₀ [] b₀
      simp only [shBeforeC, shC_nil_right, List.cons_append] at ih ⊢
      rw [ih, consL_snocL, consL_single, snocL_single, List.cons_append]
  | x :: u₁, a₀, y :: v₁, b₀ => by
      have ih1 := shBeforeC_nil_nil u₁ a₀ (y :: v₁) b₀
      have ih2 := shBeforeC_nil_nil (x :: u₁) a₀ v₁ b₀
      simp only [shBeforeC, List.cons_append, shC, List.length_append, List.length_cons,
        List.length_nil, zero_add] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp only [map_add, map_smul, consL_snocL]

lemma shBeforeC_snoc_nil {G : Type} :
    ∀ (u₁ : List G) (a₀ : G) (u₂ : List G) (z : G) (v₁ : List G) (b₀ : G),
      shBeforeC u₁ a₀ (u₂ ++ [z]) v₁ b₀ [] =
        (-1 : ℂ) ^ (v₁.length + 1) • snocL z (shBeforeC u₁ a₀ u₂ v₁ b₀ []) +
          snocL b₀ (shC (u₁ ++ a₀ :: (u₂ ++ [z])) v₁)
  | [], a₀, u₂, z, [], b₀ => by
      simp only [shBeforeC, List.length_nil, zero_add, pow_one, neg_one_smul, List.nil_append,
        shC_nil_right]
      have h := shC_snoc u₂ [] z b₀
      simp only [List.nil_append, List.length_nil, zero_add, pow_one, neg_one_smul,
        shC_nil_right] at h
      rw [h, map_add, map_neg, consL_snocL, consL_snocL, consL_single, snocL_single,
        List.cons_append]
  | [], a₀, u₂, z, y :: v₁, b₀ => by
      have ih := shBeforeC_snoc_nil [] a₀ u₂ z v₁ b₀
      have h := shC_snoc u₂ (y :: v₁) z b₀
      simp only [List.cons_append, List.length_cons] at h
      simp only [shBeforeC, List.nil_append, List.cons_append, List.length_append,
        List.length_cons, List.length_nil, zero_add] at ih ⊢
      rw [h, ih]
      simp only [shC, List.length_append, List.length_cons, List.length_nil, zero_add,
        map_add, map_smul, consL_snocL, smul_add, smul_smul]
      have hs : (-1 : ℂ) ^ (u₂.length + 1 + 1) * (-1 : ℂ) ^ (v₁.length + 1) =
          (-1 : ℂ) ^ (v₁.length + 1 + 1) * (-1 : ℂ) ^ (u₂.length + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hs]
      abel
  | x :: u₁, a₀, u₂, z, [], b₀ => by
      have ih := shBeforeC_snoc_nil u₁ a₀ u₂ z [] b₀
      simp only [shBeforeC, List.length_nil, zero_add, pow_one, neg_one_smul, List.cons_append,
        shC_nil_right] at ih ⊢
      rw [ih, map_add, map_neg, consL_snocL, consL_snocL, consL_single, snocL_single,
        List.cons_append]
  | x :: u₁, a₀, u₂, z, y :: v₁, b₀ => by
      have ih1 := shBeforeC_snoc_nil u₁ a₀ u₂ z (y :: v₁) b₀
      have ih2 := shBeforeC_snoc_nil (x :: u₁) a₀ u₂ z v₁ b₀
      simp only [shBeforeC, List.cons_append, List.length_append, List.length_cons,
        List.length_nil, zero_add, shC] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp only [map_add, map_smul, consL_snocL, smul_add, smul_smul]
      have hs1 : (-1 : ℂ) ^ (u₁.length + (u₂.length + 1) + 2) * (-1 : ℂ) ^ (v₁.length + 1) =
          (-1 : ℂ) ^ (v₁.length + 1 + 1) * (-1 : ℂ) ^ (u₁.length + u₂.length + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hs2 : u₁.length + (u₂.length + 1) + 2 = u₁.length + (u₂.length + 1 + 1) + 1 := by omega
      rw [hs1, hs2]
      abel

lemma shBeforeC_nil_snoc {G : Type} :
    ∀ (u₁ : List G) (a₀ : G) (v₁ : List G) (b₀ : G) (v₂ : List G) (w : G),
      shBeforeC u₁ a₀ [] v₁ b₀ (v₂ ++ [w]) = snocL w (shBeforeC u₁ a₀ [] v₁ b₀ v₂)
  | [], a₀, [], b₀, v₂, w => by
      simp only [shBeforeC, shC_nil_left, consL_single, snocL_single, List.cons_append]
  | [], a₀, y :: v₁, b₀, v₂, w => by
      have ih := shBeforeC_nil_snoc [] a₀ v₁ b₀ v₂ w
      simp only [shBeforeC, shC_nil_left, List.length_nil, zero_add, pow_one, neg_one_smul,
        List.cons_append] at ih ⊢
      rw [ih]
      simp only [map_add, map_neg, consL_snocL, consL_single, snocL_single, List.cons_append,
        List.append_assoc]
  | x :: u₁, a₀, [], b₀, v₂, w => by
      have ih := shBeforeC_nil_snoc u₁ a₀ [] b₀ v₂ w
      simp only [shBeforeC] at ih ⊢
      rw [ih, consL_snocL]
  | x :: u₁, a₀, y :: v₁, b₀, v₂, w => by
      have ih1 := shBeforeC_nil_snoc u₁ a₀ (y :: v₁) b₀ v₂ w
      have ih2 := shBeforeC_nil_snoc (x :: u₁) a₀ v₁ b₀ v₂ w
      simp only [shBeforeC] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp only [map_add, map_smul, consL_snocL]

lemma shBeforeC_snoc_snoc {G : Type} :
    ∀ (u₁ : List G) (a₀ : G) (u₂ : List G) (z : G) (v₁ : List G) (b₀ : G) (v₂ : List G) (w : G),
      shBeforeC u₁ a₀ (u₂ ++ [z]) v₁ b₀ (v₂ ++ [w]) =
        (-1 : ℂ) ^ (v₁.length + v₂.length + 2) •
          snocL z (shBeforeC u₁ a₀ u₂ v₁ b₀ (v₂ ++ [w])) +
        snocL w (shBeforeC u₁ a₀ (u₂ ++ [z]) v₁ b₀ v₂)
  | [], a₀, u₂, z, [], b₀, v₂, w => by
      simp only [shBeforeC, List.length_nil, zero_add]
      have h := shC_snoc u₂ (b₀ :: v₂) z w
      simp only [List.cons_append, List.length_cons] at h
      rw [h, map_add, map_smul, consL_snocL, consL_snocL]
  | [], a₀, u₂, z, y :: v₁, b₀, v₂, w => by
      have ih := shBeforeC_snoc_snoc [] a₀ u₂ z v₁ b₀ v₂ w
      have h := shC_snoc u₂ (y :: v₁ ++ b₀ :: v₂) z w
      have hcat : y :: v₁ ++ b₀ :: (v₂ ++ [w]) = (y :: v₁ ++ b₀ :: v₂) ++ [w] := by
        simp [List.append_assoc]
      simp only [shBeforeC, hcat, List.length_append, List.length_cons, List.length_nil,
        zero_add] at ih ⊢
      rw [h, ih]
      simp only [map_add, map_smul, consL_snocL, smul_add, smul_smul, List.length_append,
        List.length_cons]
      have hs1 : v₁.length + 1 + (v₂.length + 1) + 1 = v₁.length + 1 + v₂.length + 2 := by omega
      have hs2 : (-1 : ℂ) ^ (u₂.length + 1 + 1) * (-1 : ℂ) ^ (v₁.length + v₂.length + 2) =
          (-1 : ℂ) ^ (v₁.length + 1 + v₂.length + 2) * (-1 : ℂ) ^ (u₂.length + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hs1, hs2]
      abel
  | x :: u₁, a₀, u₂, z, [], b₀, v₂, w => by
      have ih := shBeforeC_snoc_snoc u₁ a₀ u₂ z [] b₀ v₂ w
      simp only [shBeforeC, List.length_nil, zero_add] at ih ⊢
      rw [ih, map_add, map_smul, consL_snocL, consL_snocL]
  | x :: u₁, a₀, u₂, z, y :: v₁, b₀, v₂, w => by
      have ih1 := shBeforeC_snoc_snoc u₁ a₀ u₂ z (y :: v₁) b₀ v₂ w
      have ih2 := shBeforeC_snoc_snoc (x :: u₁) a₀ u₂ z v₁ b₀ v₂ w
      simp only [shBeforeC, List.length_append, List.length_cons, List.length_nil,
        zero_add] at ih1 ih2 ⊢
      rw [ih1, ih2]
      simp only [map_add, map_smul, consL_snocL, smul_add, smul_smul]
      have hs : (-1 : ℂ) ^ (u₁.length + (u₂.length + 1) + 2) *
          (-1 : ℂ) ^ (v₁.length + v₂.length + 2) =
          (-1 : ℂ) ^ (v₁.length + 1 + v₂.length + 2) *
          (-1 : ℂ) ^ (u₁.length + u₂.length + 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hs]
      abel

noncomputable def appendMidL {G : Type} (m : G) : Chain G →ₗ[ℂ] Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ fun l₁ =>
    Finsupp.linearCombination ℂ fun l₂ => Finsupp.single (l₁ ++ m :: l₂) 1

@[simp] lemma appendMidL_single {G : Type} (m : G) (l₁ l₂ : List G) (c₁ c₂ : ℂ) :
    appendMidL m (Finsupp.single l₁ c₁) (Finsupp.single l₂ c₂) =
      Finsupp.single (l₁ ++ m :: l₂) (c₁ * c₂) := by
  simp [appendMidL, Finsupp.smul_single]

lemma appendMidL_consL {G : Type} (m x : G) (c₁ c₂ : Chain G) :
    appendMidL m (consL x c₁) c₂ = consL x (appendMidL m c₁ c₂) := by
  induction c₁ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single l₁ r₁ =>
      induction c₂ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
      | single l₂ r₂ => simp only [consL_single, appendMidL_single, List.cons_append]

lemma appendMidL_nil_left {G : Type} (m : G) (c₂ : Chain G) :
    appendMidL m (Finsupp.single [] 1) c₂ = consL m c₂ := by
  induction c₂ using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single l₂ r₂ => simp only [appendMidL_single, one_mul, List.nil_append, consL_single]

/-! #### Inner boundary of `shBeforeC` -/

noncomputable def shBeforeU1 {G : Type} (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ : List G) :
    Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ fun u₁ => shBeforeC u₁ a₀ u₂ v₁ b₀ v₂

noncomputable def shBeforeU2 {G : Type} (u₁ : List G) (a₀ : G) (v₁ : List G) (b₀ : G)
    (v₂ : List G) : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ fun u₂ => shBeforeC u₁ a₀ u₂ v₁ b₀ v₂

noncomputable def shBeforeV1 {G : Type} (u₁ : List G) (a₀ : G) (u₂ : List G) (b₀ : G)
    (v₂ : List G) : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ fun v₁ => shBeforeC u₁ a₀ u₂ v₁ b₀ v₂

noncomputable def shBeforeV2 {G : Type} (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G) :
    Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ fun v₂ => shBeforeC u₁ a₀ u₂ v₁ b₀ v₂

@[simp] lemma shBeforeU1_single {G : Type} (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ u₁ : List G)
    (c : ℂ) :
    shBeforeU1 a₀ u₂ v₁ b₀ v₂ (Finsupp.single u₁ c) = c • shBeforeC u₁ a₀ u₂ v₁ b₀ v₂ := by
  simp [shBeforeU1]

@[simp] lemma shBeforeU2_single {G : Type} (u₁ : List G) (a₀ : G) (v₁ : List G) (b₀ : G)
    (v₂ u₂ : List G) (c : ℂ) :
    shBeforeU2 u₁ a₀ v₁ b₀ v₂ (Finsupp.single u₂ c) = c • shBeforeC u₁ a₀ u₂ v₁ b₀ v₂ := by
  simp [shBeforeU2]

@[simp] lemma shBeforeV1_single {G : Type} (u₁ : List G) (a₀ : G) (u₂ : List G) (b₀ : G)
    (v₂ v₁ : List G) (c : ℂ) :
    shBeforeV1 u₁ a₀ u₂ b₀ v₂ (Finsupp.single v₁ c) = c • shBeforeC u₁ a₀ u₂ v₁ b₀ v₂ := by
  simp [shBeforeV1]

@[simp] lemma shBeforeV2_single {G : Type} (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G)
    (v₂ : List G) (c : ℂ) :
    shBeforeV2 u₁ a₀ u₂ v₁ b₀ (Finsupp.single v₂ c) = c • shBeforeC u₁ a₀ u₂ v₁ b₀ v₂ := by
  simp [shBeforeV2]

lemma shBeforeU1_consL_nil {G : Type} (x a₀ : G) (u₂ : List G) (b₀ : G) (v₂ : List G)
    (c : Chain G) :
    shBeforeU1 a₀ u₂ [] b₀ v₂ (consL x c) = consL x (shBeforeU1 a₀ u₂ [] b₀ v₂ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single l r => simp [shBeforeC]

lemma shBeforeU1_consL_cons {G : Type} (x a₀ : G) (u₂ : List G) (y : G) (v₁ : List G)
    (b₀ : G) (v₂ : List G) {c : Chain G} {k : ℕ} (hlen : ∀ l ∈ c.support, l.length = k) :
    shBeforeU1 a₀ u₂ (y :: v₁) b₀ v₂ (consL x c) =
      consL x (shBeforeU1 a₀ u₂ (y :: v₁) b₀ v₂ c) +
        (-1 : ℂ) ^ (k + u₂.length + 2) • consL y (shBeforeU1 a₀ u₂ v₁ b₀ v₂ (consL x c)) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hlenl := hlen l hl
  simp only [consL_single, shBeforeU1_single, shBeforeC, hlenl, map_smul, smul_add]
  rw [smul_comm]

lemma shBeforeU2_nil_nil {G : Type} (a₀ b₀ : G) (v₂ : List G) (c : Chain G) :
    shBeforeU2 [] a₀ [] b₀ v₂ c = consL a₀ (shCL c (Finsupp.single (b₀ :: v₂) 1)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single l r => simp [shBeforeC]

lemma shBeforeU2_nil_cons {G : Type} (a₀ y : G) (v₁ : List G) (b₀ : G) (v₂ : List G)
    {c : Chain G} {k : ℕ} (hlen : ∀ l ∈ c.support, l.length = k) :
    shBeforeU2 [] a₀ (y :: v₁) b₀ v₂ c =
      consL a₀ (shCL c (Finsupp.single (y :: v₁ ++ b₀ :: v₂) 1)) +
        (-1 : ℂ) ^ (k + 1) • consL y (shBeforeU2 [] a₀ v₁ b₀ v₂ c) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hlenl := hlen l hl
  simp only [shBeforeU2_single, shCL_single, mul_one, shBeforeC, hlenl, map_smul, smul_add]
  rw [smul_comm]

lemma shBeforeU2_cons_nil {G : Type} (x : G) (u₁ : List G) (a₀ b₀ : G) (v₂ : List G)
    (c : Chain G) :
    shBeforeU2 (x :: u₁) a₀ [] b₀ v₂ c = consL x (shBeforeU2 u₁ a₀ [] b₀ v₂ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single l r => simp [shBeforeC]

lemma shBeforeU2_cons_cons {G : Type} (x : G) (u₁ : List G) (a₀ y : G) (v₁ : List G)
    (b₀ : G) (v₂ : List G) {c : Chain G} {k : ℕ} (hlen : ∀ l ∈ c.support, l.length = k) :
    shBeforeU2 (x :: u₁) a₀ (y :: v₁) b₀ v₂ c =
      consL x (shBeforeU2 u₁ a₀ (y :: v₁) b₀ v₂ c) +
        (-1 : ℂ) ^ (u₁.length + k + 2) • consL y (shBeforeU2 (x :: u₁) a₀ v₁ b₀ v₂ c) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l hl
  have hlenl := hlen l hl
  simp only [shBeforeU2_single, shBeforeC, hlenl, map_smul, smul_add]
  rw [smul_comm]

lemma shBeforeV1_nil_consL {G : Type} (a₀ : G) (u₂ : List G) (y b₀ : G) (v₂ : List G)
    (c : Chain G) :
    shBeforeV1 [] a₀ u₂ b₀ v₂ (consL y c) =
      consL a₀ (shCL (Finsupp.single u₂ 1)
        (consL y (Finsupp.lmapDomain ℂ ℂ (· ++ b₀ :: v₂) c))) +
      (-1 : ℂ) ^ (u₂.length + 1) • consL y (shBeforeV1 [] a₀ u₂ b₀ v₂ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, ha, hb, smul_add]
      abel
  | single l r =>
      simp only [consL_single, shBeforeV1_single, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single,
        shCL_single, one_mul, shBeforeC, map_smul, smul_add, List.cons_append]
      rw [smul_comm]

lemma shBeforeV1_cons_consL {G : Type} (x : G) (u₁ : List G) (a₀ : G) (u₂ : List G)
    (y b₀ : G) (v₂ : List G) (c : Chain G) :
    shBeforeV1 (x :: u₁) a₀ u₂ b₀ v₂ (consL y c) =
      consL x (shBeforeV1 u₁ a₀ u₂ b₀ v₂ (consL y c)) +
      (-1 : ℂ) ^ (u₁.length + u₂.length + 2) • consL y (shBeforeV1 (x :: u₁) a₀ u₂ b₀ v₂ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, ha, hb, smul_add]
      abel
  | single l r =>
      simp only [consL_single, shBeforeV1_single, shBeforeC, map_smul, smul_add]
      rw [smul_comm]

lemma shBeforeV2_nil_nil {G : Type} (a₀ : G) (u₂ : List G) (b₀ : G) (c : Chain G) :
    shBeforeV2 [] a₀ u₂ [] b₀ c = consL a₀ (shCL (Finsupp.single u₂ 1) (consL b₀ c)) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single l r => simp [shBeforeC]

lemma shBeforeV2_nil_cons {G : Type} (a₀ : G) (u₂ : List G) (y : G) (v₁ : List G) (b₀ : G)
    (c : Chain G) :
    shBeforeV2 [] a₀ u₂ (y :: v₁) b₀ c =
      consL a₀ (shCL (Finsupp.single u₂ 1)
        (Finsupp.lmapDomain ℂ ℂ (fun l => y :: v₁ ++ b₀ :: l) c)) +
      (-1 : ℂ) ^ (u₂.length + 1) • consL y (shBeforeV2 [] a₀ u₂ v₁ b₀ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, ha, hb, smul_add]
      abel
  | single l r =>
      simp only [shBeforeV2_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        shCL_single, one_mul, shBeforeC, map_smul, smul_add]
      rw [smul_comm]

lemma shBeforeV2_cons_nil {G : Type} (x : G) (u₁ : List G) (a₀ : G) (u₂ : List G) (b₀ : G)
    (c : Chain G) :
    shBeforeV2 (x :: u₁) a₀ u₂ [] b₀ c = consL x (shBeforeV2 u₁ a₀ u₂ [] b₀ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single l r => simp [shBeforeC]

lemma shBeforeV2_cons_cons {G : Type} (x : G) (u₁ : List G) (a₀ : G) (u₂ : List G)
    (y : G) (v₁ : List G) (b₀ : G) (c : Chain G) :
    shBeforeV2 (x :: u₁) a₀ u₂ (y :: v₁) b₀ c =
      consL x (shBeforeV2 u₁ a₀ u₂ (y :: v₁) b₀ c) +
      (-1 : ℂ) ^ (u₁.length + u₂.length + 2) • consL y (shBeforeV2 (x :: u₁) a₀ u₂ v₁ b₀ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
      simp only [map_add, ha, hb, smul_add]
      abel
  | single l r =>
      simp only [shBeforeV2_single, shBeforeC, map_smul, smul_add]
      rw [smul_comm]

noncomputable def uMerge {G : Type} [Add G]
    (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ : List G) : Chain G :=
  shBeforeU1 a₀ u₂ v₁ b₀ v₂ (dInner u₁) +
    (match u₁.reverse with
     | [] => 0
     | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC ws.reverse (w + a₀) u₂ v₁ b₀ v₂) +
    (match u₂ with
     | [] => 0
     | z :: zs => (-1 : ℂ) ^ u₁.length • shBeforeC u₁ (a₀ + z) zs v₁ b₀ v₂) +
    (-1 : ℂ) ^ (u₁.length + 1) • shBeforeU2 u₁ a₀ v₁ b₀ v₂ (dInner u₂)

noncomputable def vMerge {G : Type} [Add G]
    (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ : List G) : Chain G :=
  shBeforeV1 u₁ a₀ u₂ b₀ v₂ (dInner v₁) +
    (match v₁.reverse with
     | [] => 0
     | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC u₁ a₀ u₂ ws.reverse (w + b₀) v₂) +
    (match v₂ with
     | [] => 0
     | z :: zs => (-1 : ℂ) ^ v₁.length • shBeforeC u₁ a₀ u₂ v₁ (b₀ + z) zs) +
    (-1 : ℂ) ^ (v₁.length + 1) • shBeforeV2 u₁ a₀ u₂ v₁ b₀ (dInner v₂)

lemma dInner_append {G : Type} [Add G] :
    ∀ (u v : List G),
      dInner (u ++ v) =
        Finsupp.lmapDomain ℂ ℂ (· ++ v) (dInner u) +
        (match u.reverse, v with
         | w :: ws, z :: zs =>
             (-1 : ℂ) ^ ws.length • Finsupp.single (ws.reverse ++ (w + z) :: zs) 1
         | _, _ => 0) +
        (-1 : ℂ) ^ u.length • Finsupp.lmapDomain ℂ ℂ (u ++ ·) (dInner v)
  | [], v => by
      simp only [List.nil_append, dInner, map_zero, zero_add, List.reverse_nil, List.length_nil,
        pow_zero, one_smul, Finsupp.lmapDomain_apply]
      change dInner v = Finsupp.mapDomain id (dInner v)
      rw [Finsupp.mapDomain_id]
  | [x], [] => by simp [dInner]
  | [x], y :: ys => by
      simp only [List.singleton_append, dInner, map_zero, zero_add, List.reverse_singleton,
        List.length_nil, pow_zero, one_smul, List.reverse_nil, List.nil_append,
        List.length_singleton,
        pow_one, neg_one_smul, sub_eq_add_neg]
      rfl
  | x :: y :: zs, v => by
      have ih := dInner_append (y :: zs) v
      have hcons_l : ∀ c : Chain G,
          Finsupp.lmapDomain ℂ ℂ (· ++ v) (consL x c) =
            consL x (Finsupp.lmapDomain ℂ ℂ (· ++ v) c) := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
        | single l r => simp [Finsupp.lmapDomain_apply]
      have hcons_r : ∀ c : Chain G,
          Finsupp.lmapDomain ℂ ℂ (fun l => x :: y :: (zs ++ l)) c =
            consL x (Finsupp.lmapDomain ℂ ℂ (fun l => y :: (zs ++ l)) c) := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, ha, hb, ← map_add, ← map_add]
        | single l r => simp [Finsupp.lmapDomain_apply]
      have hsing : Finsupp.lmapDomain ℂ ℂ (· ++ v) (Finsupp.single ((x + y) :: zs) (1 : ℂ)) =
          Finsupp.single ((x + y) :: (zs ++ v)) 1 := by
        simp [Finsupp.lmapDomain_apply]
      simp only [List.cons_append, dInner]
      rw [← @List.cons_append _ y zs v, ih, map_add, map_add, map_smul, map_sub, hcons_l,
        hcons_r, hsing]
      cases h : (y :: zs).reverse with
      | nil => exfalso; exact List.cons_ne_nil y zs (List.reverse_eq_nil_iff.mp h)
      | cons w ws =>
          have hrev : (x :: y :: zs).reverse = w :: (ws ++ [x]) := by
            rw [List.reverse_cons, h, List.cons_append]
          rw [hrev]
          cases v with
          | nil =>
              simp [dInner]
          | cons z zs' =>
              simp only [List.length_append, List.length_nil, zero_add, List.reverse_append,
                List.reverse_singleton, List.nil_append, List.cons_append, List.length_cons,
                map_smul, consL_single, pow_succ, mul_neg_one, neg_smul]
              abel

noncomputable def shHeadOpt {G : Type} [Add G] (a₀ : G) (w : List G) : List G → Chain G
  | [] => 0
  | z :: zs => consL (a₀ + z) (shC zs w)

noncomputable def sbHeadU1 {G : Type} [Add G] (x a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ : List G) :
    List G → Chain G
  | [] => consL (x + a₀) (shC u₂ (v₁ ++ b₀ :: v₂))
  | x₂ :: u₁' => consL (x + x₂) (shBeforeC u₁' a₀ u₂ v₁ b₀ v₂)

noncomputable def sbHeadV1 {G : Type} [Add G] (y : G) (u₁ : List G) (a₀ : G) (u₂ : List G) (b₀ : G)
    (v₂ : List G) : List G → Chain G
  | [] => 0
  | y₂ :: v₁' => consL (y + y₂) (shBeforeC u₁ a₀ u₂ v₁' b₀ v₂)

lemma mulHeadL_shC_right {G : Type} [Add G] (a₀ : G) (u₂ : List G) (y : G) (w : List G) :
    mulHeadL a₀ (shC u₂ (y :: w)) =
      shHeadOpt a₀ (y :: w) u₂ + (-1 : ℂ) ^ u₂.length • consL (a₀ + y) (shC u₂ w) := by
  cases u₂ with
  | nil => simp [shC_nil_left, shHeadOpt]
  | cons z zs => simp [shC, mulHeadL_consL, shHeadOpt]

lemma mulHeadL_shBeforeC_left {G : Type} [Add G] (x : G) (u₁ : List G) (a₀ : G) (u₂ : List G)
    (y : G) (v₁ : List G) (b₀ : G) (v₂ : List G) :
    mulHeadL x (shBeforeC u₁ a₀ u₂ (y :: v₁) b₀ v₂) =
      sbHeadU1 x a₀ u₂ (y :: v₁) b₀ v₂ u₁ +
      (-1 : ℂ) ^ (u₁.length + u₂.length + 1) • consL (x + y) (shBeforeC u₁ a₀ u₂ v₁ b₀ v₂) := by
  cases u₁ with
  | nil => simp [shBeforeC.eq_2, mulHeadL_consL, sbHeadU1]
  | cons x₂ u₁' =>
      simp only [shBeforeC.eq_4, map_add, map_smul, mulHeadL_consL, List.length_cons, sbHeadU1]
      have : u₁'.length + u₂.length + 2 = u₁'.length + 1 + u₂.length + 1 := by omega
      rw [this]

lemma mulHeadL_shBeforeC_right_nil {G : Type} [Add G] (y a₀ : G) (u₂ v₁ : List G) (b₀ : G)
    (v₂ : List G) :
    mulHeadL y (shBeforeC [] a₀ u₂ v₁ b₀ v₂) =
      consL (y + a₀) (shC u₂ (v₁ ++ b₀ :: v₂)) +
      (-1 : ℂ) ^ (u₂.length + 1) • sbHeadV1 y [] a₀ u₂ b₀ v₂ v₁ := by
  cases v₁ with
  | nil => simp [shBeforeC.eq_1, mulHeadL_consL, sbHeadV1]
  | cons y₂ v₁' => simp [shBeforeC.eq_2, mulHeadL_consL, sbHeadV1]

lemma mulHeadL_shBeforeC_right_cons {G : Type} [Add G] (y x : G) (u₁ : List G) (a₀ : G)
    (u₂ v₁ : List G) (b₀ : G) (v₂ : List G) :
    mulHeadL y (shBeforeC (x :: u₁) a₀ u₂ v₁ b₀ v₂) =
      consL (y + x) (shBeforeC u₁ a₀ u₂ v₁ b₀ v₂) +
      (-1 : ℂ) ^ (u₁.length + u₂.length + 2) • sbHeadV1 y (x :: u₁) a₀ u₂ b₀ v₂ v₁ := by
  cases v₁ with
  | nil => simp [shBeforeC.eq_3, mulHeadL_consL, sbHeadV1]
  | cons y₂ v₁' => simp [shBeforeC.eq_4, mulHeadL_consL, sbHeadV1]

lemma shBeforeU2_nil_cons_dInner {G : Type} [Add G] (a₀ y : G) (v₁ : List G) (b₀ : G)
    (v₂ u₂ : List G) :
    shBeforeU2 [] a₀ (y :: v₁) b₀ v₂ (dInner u₂) =
      consL a₀ (shCL (dInner u₂) (Finsupp.single (y :: v₁ ++ b₀ :: v₂) 1)) +
        (-1 : ℂ) ^ u₂.length • consL y (shBeforeU2 [] a₀ v₁ b₀ v₂ (dInner u₂)) := by
  cases u₂ with
  | nil => simp [dInner]
  | cons z zs =>
      have hlen : ∀ l ∈ (dInner (z :: zs)).support, l.length = zs.length := by
        intro l hl
        have := dInner_support_length (z :: zs) l hl
        simp at this; omega
      simpa using shBeforeU2_nil_cons a₀ y v₁ b₀ v₂ hlen

lemma shBeforeU2_cons_cons_dInner {G : Type} [Add G] (x : G) (u₁ : List G) (a₀ y : G)
    (v₁ : List G) (b₀ : G) (v₂ u₂ : List G) :
    shBeforeU2 (x :: u₁) a₀ (y :: v₁) b₀ v₂ (dInner u₂) =
      consL x (shBeforeU2 u₁ a₀ (y :: v₁) b₀ v₂ (dInner u₂)) +
        (-1 : ℂ) ^ (u₁.length + u₂.length + 1) •
          consL y (shBeforeU2 (x :: u₁) a₀ v₁ b₀ v₂ (dInner u₂)) := by
  cases u₂ with
  | nil => simp [dInner]
  | cons z zs =>
      have hlen : ∀ l ∈ (dInner (z :: zs)).support, l.length = zs.length := by
        intro l hl
        have := dInner_support_length (z :: zs) l hl
        simp at this; omega
      have h := shBeforeU2_cons_cons x u₁ a₀ y v₁ b₀ v₂ hlen
      have hexp : u₁.length + zs.length + 2 = u₁.length + (z :: zs).length + 1 := by simp; omega
      rwa [hexp] at h

lemma shBeforeU1_consL_cons_dInner {G : Type} [Add G] (x a₀ : G) (u₂ : List G) (y : G)
    (v₁ : List G) (b₀ : G) (v₂ u₁ : List G) :
    shBeforeU1 a₀ u₂ (y :: v₁) b₀ v₂ (consL x (dInner u₁)) =
      consL x (shBeforeU1 a₀ u₂ (y :: v₁) b₀ v₂ (dInner u₁)) +
        (-1 : ℂ) ^ (u₁.length + u₂.length + 1) •
          consL y (shBeforeU1 a₀ u₂ v₁ b₀ v₂ (consL x (dInner u₁))) := by
  cases u₁ with
  | nil => simp [dInner]
  | cons x₂ u₁' =>
      have hlen : ∀ l ∈ (dInner (x₂ :: u₁')).support, l.length = u₁'.length := by
        intro l hl
        have := dInner_support_length (x₂ :: u₁') l hl
        simp at this; omega
      have h := shBeforeU1_consL_cons x a₀ u₂ y v₁ b₀ v₂ hlen
      have hexp : u₁'.length + u₂.length + 2 = (x₂ :: u₁').length + u₂.length + 1 := by simp; omega
      rwa [hexp] at h

lemma dInnerL_shBeforeC_nil_nil {G : Type} [AddCommMonoid G]
    (a₀ : G) (u₂ : List G) (b₀ : G) (v₂ : List G) :
    dInnerL (shBeforeC [] a₀ u₂ [] b₀ v₂) =
      uMerge [] a₀ u₂ [] b₀ v₂ +
      (-1 : ℂ) ^ (u₂.length + 1) • vMerge [] a₀ u₂ [] b₀ v₂ +
      (-1 : ℂ) ^ u₂.length • appendMidL (a₀ + b₀) (shC [] []) (shC u₂ v₂) := by
  simp only [shBeforeC, uMerge, vMerge, List.length_nil, zero_add, List.reverse_nil, dInner,
    map_zero, shC_nil_left, appendMidL_nil_left, shBeforeU2_nil_nil, shBeforeV2_nil_nil,
    pow_zero, pow_one, one_smul, neg_one_smul]
  rw [dInnerL_consL a₀ (shC_support_nonempty (Or.inr (List.cons_ne_nil b₀ v₂))), dInnerL_shC,
    mulHeadL_shC_right]
  have hdv : dInner (b₀ :: v₂) =
      (match v₂ with | [] => 0 | z :: zs => Finsupp.single ((b₀ + z) :: zs) 1) -
      consL b₀ (dInner v₂) := by
    cases v₂ with
    | nil => simp [dInner]
    | cons z zs => simp [dInner]
  rw [hdv, map_sub, map_add, map_smul, map_sub]
  have hpow : (-1 : ℂ) ^ (u₂.length + 1) = -(-1 : ℂ) ^ u₂.length := by rw [pow_succ]; ring
  rw [hpow]
  cases u₂ with
  | nil =>
      cases v₂ with
      | nil => simp [shC_nil_left, shHeadOpt, dInner]
      | cons z zs =>
          simp only [List.length_nil, pow_zero, one_smul, neg_smul, shC_nil_left, shHeadOpt,
            dInner, map_zero, LinearMap.zero_apply, zero_add, shCL_single_nil_left, consL_single]
          abel
  | cons x xs =>
      cases v₂ with
      | nil =>
          simp only [List.length_cons, shC_nil_right, shHeadOpt, dInner, map_zero,
            smul_zero, neg_zero, add_zero, sub_zero]
          abel
      | cons z zs =>
          simp only [List.length_cons, neg_smul, shHeadOpt, smul_add, smul_sub, smul_neg,
            shCL_single, one_mul, one_smul]
          abel

lemma dInnerL_shBeforeC_cons_nil {G : Type} [AddCommMonoid G]
    (x : G) (u₁ : List G) (a₀ : G) (u₂ : List G) (b₀ : G) (v₂ : List G)
    (ih : dInnerL (shBeforeC u₁ a₀ u₂ [] b₀ v₂) =
      uMerge u₁ a₀ u₂ [] b₀ v₂ +
      (-1 : ℂ) ^ (u₁.length + u₂.length + 1) • vMerge u₁ a₀ u₂ [] b₀ v₂ +
      (-1 : ℂ) ^ (u₁.length + u₂.length) •
        appendMidL (a₀ + b₀) (shC u₁ []) (shC u₂ v₂)) :
    dInnerL (shBeforeC (x :: u₁) a₀ u₂ [] b₀ v₂) =
      uMerge (x :: u₁) a₀ u₂ [] b₀ v₂ +
      (-1 : ℂ) ^ ((x :: u₁).length + u₂.length + 1) • vMerge (x :: u₁) a₀ u₂ [] b₀ v₂ +
      (-1 : ℂ) ^ ((x :: u₁).length + u₂.length) •
        appendMidL (a₀ + b₀) (shC (x :: u₁) []) (shC u₂ v₂) := by
  rw [shBeforeC, dInnerL_consL x (shBeforeC_support_nonempty u₁ a₀ u₂ [] b₀ v₂), ih]
  have hpow1 : (-1 : ℂ) ^ ((x :: u₁).length + u₂.length + 1) =
      -(-1 : ℂ) ^ (u₁.length + u₂.length + 1) := by
    simp only [List.length_cons, show u₁.length + 1 + u₂.length + 1 =
      (u₁.length + u₂.length + 1) + 1 by omega, pow_succ]; ring
  have hpow2 : (-1 : ℂ) ^ ((x :: u₁).length + u₂.length) =
      -(-1 : ℂ) ^ (u₁.length + u₂.length) := by
    simp only [List.length_cons, show u₁.length + 1 + u₂.length =
      (u₁.length + u₂.length) + 1 by omega, pow_succ]; ring
  have hvM : vMerge (x :: u₁) a₀ u₂ [] b₀ v₂ = consL x (vMerge u₁ a₀ u₂ [] b₀ v₂) := by
    simp only [vMerge, dInner, map_zero, List.reverse_nil, zero_add, shBeforeV2_cons_nil]
    cases v₂ with
    | nil => simp
    | cons z zs => simp [shBeforeC.eq_3, map_add]
  have hcross : appendMidL (a₀ + b₀) (shC (x :: u₁) []) (shC u₂ v₂) =
      consL x (appendMidL (a₀ + b₀) (shC u₁ []) (shC u₂ v₂)) := by
    rw [shC_nil_right, shC_nil_right, ← consL_single x u₁ 1, appendMidL_consL]
  have huM : uMerge (x :: u₁) a₀ u₂ [] b₀ v₂ =
      mulHeadL x (shBeforeC u₁ a₀ u₂ [] b₀ v₂) - consL x (uMerge u₁ a₀ u₂ [] b₀ v₂) := by
    unfold uMerge
    have hu2_tail : (-1 : ℂ) ^ ((x :: u₁).length + 1) •
        shBeforeU2 (x :: u₁) a₀ [] b₀ v₂ (dInner u₂) =
        -consL x ((-1 : ℂ) ^ (u₁.length + 1) • shBeforeU2 u₁ a₀ [] b₀ v₂ (dInner u₂)) := by
      rw [shBeforeU2_cons_nil, map_smul, List.length_cons, pow_succ, mul_neg_one, neg_smul]
    have hu2_head : ∀ u₂' : List G, (match u₂' with
        | [] => (0 : Chain G)
        | z :: zs => (-1 : ℂ) ^ (x :: u₁).length • shBeforeC (x :: u₁) (a₀ + z) zs [] b₀ v₂) =
        -consL x (match u₂' with
          | [] => 0
          | z :: zs => (-1 : ℂ) ^ u₁.length • shBeforeC u₁ (a₀ + z) zs [] b₀ v₂) := by
      intro u₂'
      cases u₂' with
      | nil => simp
      | cons z zs =>
          simp only [shBeforeC.eq_3, List.length_cons, pow_succ, mul_neg_one, neg_smul, map_smul]
    rw [hu2_tail, hu2_head u₂]
    cases u₁ with
    | nil =>
        simp only [dInner, map_zero, zero_add, List.reverse_singleton, List.reverse_nil,
          List.length_nil, pow_zero, one_smul, shBeforeC.eq_1, mulHeadL_consL, map_add]
        abel
    | cons x₂ u₁' =>
        cases hr : (x₂ :: u₁').reverse with
        | nil => exfalso; exact List.cons_ne_nil x₂ u₁' (List.reverse_eq_nil_iff.mp hr)
        | cons w ws =>
            have hrev : (x :: x₂ :: u₁').reverse = w :: (ws ++ [x]) := by
              rw [List.reverse_cons, hr, List.cons_append]
            simp only [dInner, map_sub, shBeforeU1_single, one_smul, shBeforeU1_consL_nil,
              hrev, List.length_append, List.length_singleton, List.reverse_append,
              List.reverse_singleton, List.nil_append, List.cons_append, shBeforeC.eq_3,
              mulHeadL_consL, pow_succ, mul_neg_one, neg_smul, map_add, map_smul]
            abel
  rw [hvM, hcross, huM, hpow1, hpow2]
  simp only [map_add, map_smul, neg_smul]
  abel

lemma dInnerL_shBeforeC_nil_cons {G : Type} [AddCommMonoid G]
    (a₀ : G) (u₂ : List G) (y : G) (v₁ : List G) (b₀ : G) (v₂ : List G)
    (ih : dInnerL (shBeforeC [] a₀ u₂ v₁ b₀ v₂) =
      uMerge [] a₀ u₂ v₁ b₀ v₂ +
      (-1 : ℂ) ^ (u₂.length + 1) • vMerge [] a₀ u₂ v₁ b₀ v₂ +
      (-1 : ℂ) ^ (v₁.length + u₂.length + v₁.length * (u₂.length + 1)) •
        appendMidL (a₀ + b₀) (shC [] v₁) (shC u₂ v₂)) :
    dInnerL (shBeforeC [] a₀ u₂ (y :: v₁) b₀ v₂) =
      uMerge [] a₀ u₂ (y :: v₁) b₀ v₂ +
      (-1 : ℂ) ^ (u₂.length + 1) • vMerge [] a₀ u₂ (y :: v₁) b₀ v₂ +
      (-1 : ℂ) ^ ((y :: v₁).length + u₂.length + (y :: v₁).length * (u₂.length + 1)) •
        appendMidL (a₀ + b₀) (shC [] (y :: v₁)) (shC u₂ v₂) := by
  rw [shBeforeC.eq_2, map_add, map_smul,
    dInnerL_consL a₀ (shC_support_nonempty (Or.inr (by simp : y :: v₁ ++ b₀ :: v₂ ≠ []))),
    dInnerL_consL y (shBeforeC_support_nonempty [] a₀ u₂ v₁ b₀ v₂),
    dInnerL_shC, ih, List.cons_append, mulHeadL_shC_right, mulHeadL_shBeforeC_right_nil]
  have hsq : (-1 : ℂ) ^ (u₂.length + 1) * (-1 : ℂ) ^ (u₂.length + 1) = 1 := by
    rw [← pow_add, show (u₂.length + 1) + (u₂.length + 1) = 2 * (u₂.length + 1) by omega, pow_mul]
    norm_num
  have hpow : (-1 : ℂ) ^ (u₂.length + 1) = -(-1 : ℂ) ^ u₂.length := by rw [pow_succ]; ring
  -- Cross term matches!
  have hcross : (-1 : ℂ) ^ ((y :: v₁).length + u₂.length + (y :: v₁).length * (u₂.length + 1)) •
      appendMidL (a₀ + b₀) (shC [] (y :: v₁)) (shC u₂ v₂) =
      -((-1 : ℂ) ^ (u₂.length + 1) • consL y
        ((-1 : ℂ) ^ (v₁.length + u₂.length + v₁.length * (u₂.length + 1)) •
          appendMidL (a₀ + b₀) (shC [] v₁) (shC u₂ v₂))) := by
    rw [shC_nil_left, shC_nil_left, ← consL_single y v₁ 1, appendMidL_consL, map_smul, smul_smul,
      ← neg_smul, ← pow_add]
    congr 1
    have hexp : (y :: v₁).length + u₂.length + (y :: v₁).length * (u₂.length + 1) =
        (u₂.length + 1 + (v₁.length + u₂.length + v₁.length * (u₂.length + 1))) + 1 := by
      simp [Nat.succ_mul]; omega
    rw [hexp, pow_succ, mul_neg_one]
  -- uMerge matches!
  have huM : uMerge [] a₀ u₂ (y :: v₁) b₀ v₂ =
      shHeadOpt a₀ (y :: (v₁ ++ b₀ :: v₂)) u₂ -
      consL a₀ (shCL (dInner u₂) (Finsupp.single (y :: (v₁ ++ b₀ :: v₂)) 1)) -
      (-1 : ℂ) ^ (u₂.length + 1) • consL y (uMerge [] a₀ u₂ v₁ b₀ v₂) := by
    unfold uMerge
    simp only [dInner, map_zero, List.reverse_nil, zero_add, List.length_nil, pow_zero, pow_one,
      one_smul, neg_one_smul, shBeforeU2_nil_cons_dInner, List.cons_append, map_add, map_neg,
      smul_add, smul_neg]
    have hhead : ∀ u₂' : List G, (match u₂' with
        | [] => (0 : Chain G)
        | z :: zs => shBeforeC [] (a₀ + z) zs (y :: v₁) b₀ v₂) =
        shHeadOpt a₀ (y :: (v₁ ++ b₀ :: v₂)) u₂' -
        (-1 : ℂ) ^ (u₂'.length + 1) •
          consL y (match u₂' with | [] => 0 | z :: zs => shBeforeC [] (a₀ + z) zs v₁ b₀ v₂) := by
      intro u₂'
      cases u₂' with
      | nil => simp [shHeadOpt]
      | cons z zs =>
          simp only [shBeforeC.eq_2, shHeadOpt, List.cons_append, List.length_cons, pow_succ,
            mul_neg_one, neg_smul, sub_neg_eq_add]
    rw [hhead u₂, hpow]
    simp only [neg_smul, sub_neg_eq_add]
    abel
  -- vMerge matches!
  have hvM : (-1 : ℂ) ^ (u₂.length + 1) • vMerge [] a₀ u₂ (y :: v₁) b₀ v₂ =
      sbHeadV1 y [] a₀ u₂ b₀ v₂ v₁ -
      (-1 : ℂ) ^ u₂.length • consL a₀
        (shCL (Finsupp.single u₂ 1) (dInner (y :: (v₁ ++ b₀ :: v₂)))) -
      (-1 : ℂ) ^ (u₂.length + 1) • consL y
        ((-1 : ℂ) ^ (u₂.length + 1) • vMerge [] a₀ u₂ v₁ b₀ v₂) := by
    set s : ℂ := (-1 : ℂ) ^ (u₂.length + 1) with hs_def
    have hs_sq : s * s = 1 := hsq
    have hs_prev : (-1 : ℂ) ^ u₂.length = -s := by rw [hpow, neg_neg]
    rw [map_smul, smul_smul, hs_sq, one_smul]
    have hdv := dInner_append (y :: v₁) (b₀ :: v₂)
    rw [show y :: (v₁ ++ b₀ :: v₂) = (y :: v₁) ++ (b₀ :: v₂) from rfl, hdv, hs_prev]
    have hv2_eq : ∀ v₂' : List G, s •
        ((match v₂' with
          | [] => (0 : Chain G)
          | z :: zs => (-1 : ℂ) ^ (y :: v₁).length • shBeforeC [] a₀ u₂ (y :: v₁) (b₀ + z) zs) +
         (-1 : ℂ) ^ ((y :: v₁).length + 1) • shBeforeV2 [] a₀ u₂ (y :: v₁) b₀ (dInner v₂')) =
        -((-s) • consL a₀
          (shCL (Finsupp.single u₂ 1)
            ((-1 : ℂ) ^ (y :: v₁).length •
              Finsupp.lmapDomain ℂ ℂ ((y :: v₁) ++ ·) (dInner (b₀ :: v₂'))))) -
        consL y ((match v₂' with
          | [] => (0 : Chain G)
          | z :: zs => (-1 : ℂ) ^ v₁.length • shBeforeC [] a₀ u₂ v₁ (b₀ + z) zs) +
         (-1 : ℂ) ^ (v₁.length + 1) • shBeforeV2 [] a₀ u₂ v₁ b₀ (dInner v₂')) := by
      intro v₂'
      cases v₂' with
      | nil => simp [dInner]
      | cons z zs =>
          dsimp only
          have hcons_app : Finsupp.lmapDomain ℂ ℂ ((y :: v₁) ++ ·) (consL b₀ (dInner (z :: zs))) =
              Finsupp.lmapDomain ℂ ℂ (fun l => y :: v₁ ++ b₀ :: l) (dInner (z :: zs)) := by
            induction (dInner (z :: zs)) using Finsupp.induction_linear with
            | zero => simp
            | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add]
            | single l r => simp [Finsupp.lmapDomain_apply]
          have hlen1 : (-1 : ℂ) ^ (y :: v₁).length = -(-1 : ℂ) ^ v₁.length := by
            simp only [List.length_cons, pow_succ]; ring
          have hlen2 : (-1 : ℂ) ^ ((y :: v₁).length + 1) = (-1 : ℂ) ^ v₁.length := by
            simp only [List.length_cons, pow_succ]; ring
          have hlen3 : (-1 : ℂ) ^ (v₁.length + 1) = -(-1 : ℂ) ^ v₁.length := by
            rw [pow_succ]; ring
          rw [dInner, map_sub, hcons_app, shBeforeC.eq_2, shBeforeV2_nil_cons,
            ← hs_def, hlen1, hlen2, hlen3]
          have hss : s * (s * (-1 : ℂ) ^ v₁.length) = (-1 : ℂ) ^ v₁.length := by
            rw [← mul_assoc, hs_sq, one_mul]
          have hcomm : (-1 : ℂ) ^ v₁.length * s = s * (-1 : ℂ) ^ v₁.length := mul_comm _ _
          simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, shCL_single,
            mul_one, smul_add, smul_sub, smul_neg, map_add, map_sub, map_neg, map_smul, smul_smul,
            neg_mul, neg_smul, hcomm, hss]
          abel
    have hv1_eq : s •
        (shBeforeV1 [] a₀ u₂ b₀ v₂ (dInner (y :: v₁)) +
         (match (y :: v₁).reverse with
          | [] => (0 : Chain G)
          | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC [] a₀ u₂ ws.reverse (w + b₀) v₂)) =
        sbHeadV1 y [] a₀ u₂ b₀ v₂ v₁ -
        (-s) • consL a₀
          (shCL (Finsupp.single u₂ 1)
            (Finsupp.lmapDomain ℂ ℂ (· ++ b₀ :: v₂) (dInner (y :: v₁)) +
             match (y :: v₁).reverse, b₀ :: v₂ with
             | w :: ws, z :: zs =>
                 (-1 : ℂ) ^ ws.length • Finsupp.single (ws.reverse ++ (w + z) :: zs) 1
             | _, _ => 0)) -
        consL y (shBeforeV1 [] a₀ u₂ b₀ v₂ (dInner v₁) +
          match v₁.reverse with
          | [] => 0
          | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC [] a₀ u₂ ws.reverse (w + b₀) v₂) := by
      cases v₁ with
      | nil =>
          simp only [dInner, map_zero, zero_add, List.reverse_singleton, List.reverse_nil,
            List.length_nil, pow_zero, one_smul, List.nil_append, shBeforeC.eq_1, sbHeadV1,
            shCL_single, one_mul, neg_smul]
          abel
      | cons y₂ v₁' =>
          cases hr : (y₂ :: v₁').reverse with
          | nil => exfalso; exact List.cons_ne_nil y₂ v₁' (List.reverse_eq_nil_iff.mp hr)
          | cons w ws =>
              have hrev : (y :: y₂ :: v₁').reverse = w :: (ws ++ [y]) := by
                rw [List.reverse_cons, hr, List.cons_append]
              have hcons_l : Finsupp.lmapDomain ℂ ℂ (· ++ b₀ :: v₂) (consL y (dInner (y₂ :: v₁'))) =
                  consL y (Finsupp.lmapDomain ℂ ℂ (· ++ b₀ :: v₂) (dInner (y₂ :: v₁'))) := by
                induction (dInner (y₂ :: v₁')) using Finsupp.induction_linear with
                | zero => simp
                | add a b ha hb => rw [map_add, map_add, ha, hb, ← map_add, ← map_add]
                | single l r => simp [Finsupp.lmapDomain_apply]
              rw [hrev]
              dsimp only
              have hws : (-1 : ℂ) ^ (ws ++ [y]).length = -(-1 : ℂ) ^ ws.length := by
                simp only [List.length_append, List.length_singleton, pow_succ]; ring
              have hrev2 : (ws ++ [y]).reverse = y :: ws.reverse := by
                simp [List.reverse_append]
              rw [dInner, map_sub, shBeforeV1_single, one_smul, shBeforeV1_nil_consL,
                hrev2, shBeforeC.eq_2, shBeforeC.eq_2, ← hs_def, hws]
              have hss : s * (s * (-1 : ℂ) ^ ws.length) = (-1 : ℂ) ^ ws.length := by
                rw [← mul_assoc, hs_sq, one_mul]
              have hcomm : (-1 : ℂ) ^ ws.length * s = s * (-1 : ℂ) ^ ws.length := mul_comm _ _
              simp only [List.cons_append, sbHeadV1, Finsupp.lmapDomain_apply,
                Finsupp.mapDomain_single, hcons_l, shCL_single, mul_one, map_add, map_sub,
                map_neg, map_smul, smul_add, smul_sub, smul_neg, smul_smul, hs_sq, one_smul,
                neg_mul, neg_smul, hcomm, hss]
              abel
    have hsplit1 : ∀ A B C D : Chain G, A + B + C + D = (A + B) + (C + D) := fun _ _ _ _ => by abel
    unfold vMerge
    conv_lhs => rw [hsplit1, smul_add, hv1_eq, hv2_eq v₂]
    conv_rhs =>
      rw [hsplit1, map_add (shCL (Finsupp.single u₂ 1)), map_add (consL a₀), smul_add,
        map_add (consL y)]
    abel
  rw [hcross, huM, hvM, add_comm y a₀]
  simp only [map_add, map_smul, smul_add, smul_sub, smul_smul, hsq, one_smul]
  rw [hpow]
  simp only [neg_smul]
  abel

lemma dInnerL_shBeforeC_cons_cons {G : Type} [AddCommMonoid G]
    (x : G) (u₁ : List G) (a₀ : G) (u₂ : List G) (y : G) (v₁ : List G) (b₀ : G) (v₂ : List G)
    (ih1 : dInnerL (shBeforeC u₁ a₀ u₂ (y :: v₁) b₀ v₂) =
      uMerge u₁ a₀ u₂ (y :: v₁) b₀ v₂ +
      (-1 : ℂ) ^ (u₁.length + u₂.length + 1) • vMerge u₁ a₀ u₂ (y :: v₁) b₀ v₂ +
      (-1 : ℂ) ^ (u₁.length + (y :: v₁).length + u₂.length +
        (y :: v₁).length * (u₂.length + 1)) •
        appendMidL (a₀ + b₀) (shC u₁ (y :: v₁)) (shC u₂ v₂))
    (ih2 : dInnerL (shBeforeC (x :: u₁) a₀ u₂ v₁ b₀ v₂) =
      uMerge (x :: u₁) a₀ u₂ v₁ b₀ v₂ +
      (-1 : ℂ) ^ ((x :: u₁).length + u₂.length + 1) • vMerge (x :: u₁) a₀ u₂ v₁ b₀ v₂ +
      (-1 : ℂ) ^ ((x :: u₁).length + v₁.length + u₂.length +
        v₁.length * (u₂.length + 1)) •
        appendMidL (a₀ + b₀) (shC (x :: u₁) v₁) (shC u₂ v₂)) :
    dInnerL (shBeforeC (x :: u₁) a₀ u₂ (y :: v₁) b₀ v₂) =
      uMerge (x :: u₁) a₀ u₂ (y :: v₁) b₀ v₂ +
      (-1 : ℂ) ^ ((x :: u₁).length + u₂.length + 1) • vMerge (x :: u₁) a₀ u₂ (y :: v₁) b₀ v₂ +
      (-1 : ℂ) ^ ((x :: u₁).length + (y :: v₁).length + u₂.length +
        (y :: v₁).length * (u₂.length + 1)) •
        appendMidL (a₀ + b₀) (shC (x :: u₁) (y :: v₁)) (shC u₂ v₂) := by
  rw [shBeforeC, map_add, map_smul,
    dInnerL_consL x (shBeforeC_support_nonempty u₁ a₀ u₂ (y :: v₁) b₀ v₂),
    dInnerL_consL y (shBeforeC_support_nonempty (x :: u₁) a₀ u₂ v₁ b₀ v₂),
    ih1, ih2, mulHeadL_shBeforeC_left, mulHeadL_shBeforeC_right_cons]
  set s : ℂ := (-1 : ℂ) ^ (u₁.length + u₂.length + 2) with hs_def
  have hs_sq : s * s = 1 := by
    rw [hs_def, ← pow_add, show (u₁.length + u₂.length + 2) + (u₁.length + u₂.length + 2) =
      2 * (u₁.length + u₂.length + 2) by omega, pow_mul]; norm_num
  have hs_prev : (-1 : ℂ) ^ (u₁.length + u₂.length + 1) = -s := by
    rw [hs_def, pow_succ]; ring
  have hs_len : (-1 : ℂ) ^ ((x :: u₁).length + u₂.length + 1) = s := by
    rw [hs_def]; congr 1; simp; omega
  -- Cross term:
  have hcross : (-1 : ℂ) ^ ((x :: u₁).length + (y :: v₁).length + u₂.length +
        (y :: v₁).length * (u₂.length + 1)) •
      appendMidL (a₀ + b₀) (shC (x :: u₁) (y :: v₁)) (shC u₂ v₂) =
      -consL x ((-1 : ℂ) ^ (u₁.length + (y :: v₁).length + u₂.length +
          (y :: v₁).length * (u₂.length + 1)) •
        appendMidL (a₀ + b₀) (shC u₁ (y :: v₁)) (shC u₂ v₂)) -
      s • consL y ((-1 : ℂ) ^ ((x :: u₁).length + v₁.length + u₂.length +
          v₁.length * (u₂.length + 1)) •
        appendMidL (a₀ + b₀) (shC (x :: u₁) v₁) (shC u₂ v₂)) := by
    rw [shC, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      appendMidL_consL, appendMidL_consL, smul_add, smul_smul, map_smul, map_smul, smul_smul]
    have he1 : (-1 : ℂ) ^ ((x :: u₁).length + (y :: v₁).length + u₂.length +
        (y :: v₁).length * (u₂.length + 1)) =
        -(-1 : ℂ) ^ (u₁.length + (y :: v₁).length + u₂.length +
          (y :: v₁).length * (u₂.length + 1)) := by
      have : (x :: u₁).length + (y :: v₁).length + u₂.length +
          (y :: v₁).length * (u₂.length + 1) =
          (u₁.length + (y :: v₁).length + u₂.length +
            (y :: v₁).length * (u₂.length + 1)) + 1 := by simp; omega
      rw [this, pow_succ]; ring
    have he2 : (-1 : ℂ) ^ ((x :: u₁).length + (y :: v₁).length + u₂.length +
          (y :: v₁).length * (u₂.length + 1)) * (-1 : ℂ) ^ (u₁.length + 1) =
        -(s * (-1 : ℂ) ^ ((x :: u₁).length + v₁.length + u₂.length +
          v₁.length * (u₂.length + 1))) := by
      rw [hs_def, ← pow_add, ← pow_add]
      have hpar : ((x :: u₁).length + (y :: v₁).length + u₂.length +
            (y :: v₁).length * (u₂.length + 1) + (u₁.length + 1)) =
          ((u₁.length + u₂.length + 2) + ((x :: u₁).length + v₁.length + u₂.length +
            v₁.length * (u₂.length + 1))) + 1 := by
        simp [Nat.succ_mul]; omega
      rw [hpar, pow_succ]; ring
    rw [he2, he1, neg_smul, neg_smul, sub_eq_add_neg]
  -- uMerge:
  have huM : uMerge (x :: u₁) a₀ u₂ (y :: v₁) b₀ v₂ =
      sbHeadU1 x a₀ u₂ (y :: v₁) b₀ v₂ u₁ -
      consL x (uMerge u₁ a₀ u₂ (y :: v₁) b₀ v₂) -
      s • consL y (uMerge (x :: u₁) a₀ u₂ v₁ b₀ v₂) := by
    unfold uMerge
    have hu2_tail : (-1 : ℂ) ^ ((x :: u₁).length + 1) •
        shBeforeU2 (x :: u₁) a₀ (y :: v₁) b₀ v₂ (dInner u₂) =
        -consL x ((-1 : ℂ) ^ (u₁.length + 1) • shBeforeU2 u₁ a₀ (y :: v₁) b₀ v₂ (dInner u₂)) -
        s • consL y ((-1 : ℂ) ^ ((x :: u₁).length + 1) •
          shBeforeU2 (x :: u₁) a₀ v₁ b₀ v₂ (dInner u₂)) := by
      rw [shBeforeU2_cons_cons_dInner, hs_prev, map_smul, map_smul, smul_add, smul_smul, smul_smul]
      have h1 : (-1 : ℂ) ^ ((x :: u₁).length + 1) = -(-1 : ℂ) ^ (u₁.length + 1) := by
        simp only [List.length_cons, pow_succ]; ring
      rw [h1]
      simp only [neg_smul, mul_neg, neg_mul, neg_neg]
      rw [mul_comm]
      abel
    have hu2_head : ∀ u₂' : List G, (match u₂' with
        | [] => (0 : Chain G)
        | z :: zs => (-1 : ℂ) ^ (x :: u₁).length •
            shBeforeC (x :: u₁) (a₀ + z) zs (y :: v₁) b₀ v₂) =
        -consL x (match u₂' with
          | [] => 0
          | z :: zs => (-1 : ℂ) ^ u₁.length • shBeforeC u₁ (a₀ + z) zs (y :: v₁) b₀ v₂) -
        (-1 : ℂ) ^ (u₁.length + u₂'.length + 2) • consL y (match u₂' with
          | [] => 0
          | z :: zs => (-1 : ℂ) ^ (x :: u₁).length • shBeforeC (x :: u₁) (a₀ + z) zs v₁ b₀ v₂) := by
      intro u₂'
      cases u₂' with
      | nil => simp
      | cons z zs =>
          dsimp only
          have hsp : (-1 : ℂ) ^ (u₁.length + (z :: zs).length + 2) =
              -(-1 : ℂ) ^ (u₁.length + zs.length + 2) := by
            simp only [List.length_cons]
            rw [show u₁.length + (zs.length + 1) + 2 = (u₁.length + zs.length + 2) + 1 by omega,
              pow_succ]; ring
          have hl1 : (-1 : ℂ) ^ (x :: u₁).length = -(-1 : ℂ) ^ u₁.length := by
            simp only [List.length_cons, pow_succ]; ring
          have hcomm : (-1 : ℂ) ^ u₁.length * (-1 : ℂ) ^ (u₁.length + zs.length + 2) =
              (-1 : ℂ) ^ (u₁.length + zs.length + 2) * (-1 : ℂ) ^ u₁.length := mul_comm _ _
          rw [shBeforeC.eq_4, hsp, hl1]
          simp only [smul_add, smul_neg, map_smul, map_neg, smul_smul, neg_mul, neg_smul, hcomm]
          abel
    rw [hu2_tail, hu2_head u₂, ← hs_def]
    cases u₁ with
    | nil =>
        have hsp : (-1 : ℂ) ^ (u₂.length + 1) = -s := by simpa using hs_prev
        simp only [dInner, map_zero, zero_add, List.reverse_singleton, List.reverse_nil,
          List.length_nil, pow_zero, one_smul, sbHeadU1, map_add, map_smul, smul_add]
        rw [shBeforeC.eq_2, hsp]
        simp only [neg_smul]
        abel
    | cons x₂ u₁' =>
        cases hr : (x₂ :: u₁').reverse with
        | nil => exfalso; exact List.cons_ne_nil x₂ u₁' (List.reverse_eq_nil_iff.mp hr)
        | cons w ws =>
            have hrev : (x :: x₂ :: u₁').reverse = w :: (ws ++ [x]) := by
              rw [List.reverse_cons, hr, List.cons_append]
            have hlen_ws : ws.length = u₁'.length := by
              have := congrArg List.length hr
              simp at this; omega
            have hsp2 : (-1 : ℂ) ^ (ws.reverse.length + u₂.length + 2) = -s := by
              rw [hs_def, List.length_reverse, hlen_ws]
              simp only [List.length_cons]
              rw [show u₁'.length + 1 + u₂.length + 2 = (u₁'.length + u₂.length + 2) + 1 by omega,
                pow_succ]; ring
            have hsp1 : (-1 : ℂ) ^ (u₁'.length + u₂.length + 2) = -s := by
              rw [hs_def]; simp only [List.length_cons]
              rw [show u₁'.length + 1 + u₂.length + 2 = (u₁'.length + u₂.length + 2) + 1 by omega,
                pow_succ]; ring
            have hrev2 : (ws ++ [x]).reverse = x :: ws.reverse := by
              simp [List.reverse_append]
            rw [hrev]
            dsimp only
            rw [dInner, map_sub, shBeforeU1_single, one_smul, shBeforeU1_consL_cons_dInner,
              hrev2, shBeforeC.eq_4, shBeforeC.eq_4, hsp1, hs_prev]
            have hcomm : (-1 : ℂ) ^ ws.length * s = s * (-1 : ℂ) ^ ws.length := mul_comm _ _
            simp only [List.length_append, List.length_singleton, sbHeadU1, hsp2, shBeforeU1_single,
              one_smul, pow_succ, mul_neg, neg_mul, neg_neg, neg_smul, smul_add, smul_sub,
              smul_neg, map_add, map_sub, map_neg, map_smul, smul_smul, mul_one, hcomm]
            abel
  -- vMerge:
  have hvM : s • vMerge (x :: u₁) a₀ u₂ (y :: v₁) b₀ v₂ =
      sbHeadV1 y (x :: u₁) a₀ u₂ b₀ v₂ v₁ -
      consL x ((-s) • vMerge u₁ a₀ u₂ (y :: v₁) b₀ v₂) -
      s • consL y (s • vMerge (x :: u₁) a₀ u₂ v₁ b₀ v₂) := by
    conv_rhs => rw [map_smul (consL y), smul_smul, hs_sq, one_smul]
    unfold vMerge
    have hv2_part : ∀ v₂' : List G, s •
        ((match v₂' with
          | [] => (0 : Chain G)
          | z :: zs => (-1 : ℂ) ^ (y :: v₁).length •
              shBeforeC (x :: u₁) a₀ u₂ (y :: v₁) (b₀ + z) zs) +
         (-1 : ℂ) ^ ((y :: v₁).length + 1) • shBeforeV2 (x :: u₁) a₀ u₂ (y :: v₁) b₀ (dInner v₂')) =
        -consL x ((-s) • ((match v₂' with
          | [] => 0
          | z :: zs => (-1 : ℂ) ^ (y :: v₁).length • shBeforeC u₁ a₀ u₂ (y :: v₁) (b₀ + z) zs) +
         (-1 : ℂ) ^ ((y :: v₁).length + 1) • shBeforeV2 u₁ a₀ u₂ (y :: v₁) b₀ (dInner v₂'))) -
        consL y ((match v₂' with
          | [] => 0
          | z :: zs => (-1 : ℂ) ^ v₁.length • shBeforeC (x :: u₁) a₀ u₂ v₁ (b₀ + z) zs) +
         (-1 : ℂ) ^ (v₁.length + 1) • shBeforeV2 (x :: u₁) a₀ u₂ v₁ b₀ (dInner v₂')) := by
      intro v₂'
      cases v₂' with
      | nil => simp [dInner]
      | cons z zs =>
          dsimp only
          have hss : s * (s * (-1 : ℂ) ^ v₁.length) = (-1 : ℂ) ^ v₁.length := by
            rw [← mul_assoc, hs_sq, one_mul]
          have hcomm : (-1 : ℂ) ^ v₁.length * s = s * (-1 : ℂ) ^ v₁.length := mul_comm _ _
          simp only [shBeforeC.eq_4, shBeforeV2_cons_cons, ← hs_def, List.length_cons, pow_succ,
            mul_neg, mul_one, neg_mul, neg_neg, neg_smul, smul_add, smul_neg, map_add,
            map_neg, map_smul, smul_smul, hcomm, hss]
          abel
    have hv1_part : s •
        (shBeforeV1 (x :: u₁) a₀ u₂ b₀ v₂ (dInner (y :: v₁)) +
         match (y :: v₁).reverse with
         | [] => (0 : Chain G)
         | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC (x :: u₁) a₀ u₂ ws.reverse (w + b₀) v₂) =
        sbHeadV1 y (x :: u₁) a₀ u₂ b₀ v₂ v₁ -
        consL x ((-s) • (shBeforeV1 u₁ a₀ u₂ b₀ v₂ (dInner (y :: v₁)) +
         match (y :: v₁).reverse with
         | [] => 0
         | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC u₁ a₀ u₂ ws.reverse (w + b₀) v₂)) -
        consL y (shBeforeV1 (x :: u₁) a₀ u₂ b₀ v₂ (dInner v₁) +
         match v₁.reverse with
         | [] => 0
         | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC (x :: u₁) a₀ u₂ ws.reverse (w + b₀) v₂) := by
      cases v₁ with
      | nil =>
          simp only [dInner, map_zero, zero_add, List.reverse_singleton, List.reverse_nil,
            List.length_nil, pow_zero, one_smul, shBeforeC.eq_3, sbHeadV1, map_smul, map_neg,
            neg_smul]
          abel
      | cons y₂ v₁' =>
          cases hr : (y₂ :: v₁').reverse with
          | nil => exfalso; exact List.cons_ne_nil y₂ v₁' (List.reverse_eq_nil_iff.mp hr)
          | cons w ws =>
              have hrev : (y :: y₂ :: v₁').reverse = w :: (ws ++ [y]) := by
                rw [List.reverse_cons, hr, List.cons_append]
              have hss : s * (s * (-1 : ℂ) ^ ws.length) = (-1 : ℂ) ^ ws.length := by
                rw [← mul_assoc, hs_sq, one_mul]
              have hcomm : (-1 : ℂ) ^ ws.length * s = s * (-1 : ℂ) ^ ws.length := mul_comm _ _
              simp only [dInner, map_sub, shBeforeV1_single, one_smul, shBeforeV1_cons_consL,
                hrev, List.length_append, List.length_singleton, List.reverse_append,
                List.reverse_singleton, List.nil_append, List.cons_append, shBeforeC.eq_4,
                sbHeadV1, ← hs_def, pow_succ, mul_neg, neg_mul, neg_neg, neg_smul,
                smul_add, smul_sub, smul_neg, map_add, map_sub, map_neg, map_smul, smul_smul,
                one_mul, mul_one, hs_sq, hcomm, hss]
              abel
    have hsplit1 : ∀ A B C D : Chain G, A + B + C + D = (A + B) + (C + D) := fun _ _ _ _ => by abel
    conv_lhs => rw [hsplit1, smul_add, hv1_part, hv2_part v₂]
    conv_rhs => rw [hsplit1, hsplit1, smul_add, map_add (consL x), map_add (consL y)]
    abel
  rw [hs_len, hs_prev, hcross, huM, hvM, add_comm y x]
  simp only [map_add, map_smul, smul_add, smul_sub, smul_smul, hs_sq, one_smul, neg_smul]
  abel

lemma dInnerL_shBeforeC {G : Type} [AddCommMonoid G] :
    ∀ (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ : List G),
      dInnerL (shBeforeC u₁ a₀ u₂ v₁ b₀ v₂) =
        uMerge u₁ a₀ u₂ v₁ b₀ v₂ +
        (-1 : ℂ) ^ (u₁.length + u₂.length + 1) • vMerge u₁ a₀ u₂ v₁ b₀ v₂ +
        (-1 : ℂ) ^ (u₁.length + v₁.length + u₂.length + v₁.length * (u₂.length + 1)) •
          appendMidL (a₀ + b₀) (shC u₁ v₁) (shC u₂ v₂)
  | [], a₀, u₂, [], b₀, v₂ => by
      simpa using dInnerL_shBeforeC_nil_nil a₀ u₂ b₀ v₂
  | [], a₀, u₂, y :: v₁, b₀, v₂ => by
      simpa using dInnerL_shBeforeC_nil_cons a₀ u₂ y v₁ b₀ v₂
        (by simpa using dInnerL_shBeforeC [] a₀ u₂ v₁ b₀ v₂)
  | x :: u₁, a₀, u₂, [], b₀, v₂ => by
      simpa using dInnerL_shBeforeC_cons_nil x u₁ a₀ u₂ b₀ v₂
        (by simpa using dInnerL_shBeforeC u₁ a₀ u₂ [] b₀ v₂)
  | x :: u₁, a₀, u₂, y :: v₁, b₀, v₂ =>
      dInnerL_shBeforeC_cons_cons x u₁ a₀ u₂ y v₁ b₀ v₂
        (dInnerL_shBeforeC u₁ a₀ u₂ (y :: v₁) b₀ v₂)
        (dInnerL_shBeforeC (x :: u₁) a₀ u₂ v₁ b₀ v₂)


abbrev PairChain (G : Type) : Type := (List G × List G) →₀ ℂ
noncomputable def splitPairL {G : Type} (k : ℕ) : Chain G →ₗ[ℂ] PairChain G :=
  Finsupp.lmapDomain ℂ ℂ fun l => (l.take k, l.drop k)

noncomputable def mapFstConsL {G : Type} (a : G) : PairChain G →ₗ[ℂ] PairChain G :=
  Finsupp.lmapDomain ℂ ℂ fun p => (a :: p.1, p.2)

noncomputable def pairTens {G : Type} : Chain G →ₗ[ℂ] Chain G →ₗ[ℂ] PairChain G :=
  Finsupp.linearCombination ℂ fun l₁ =>
    Finsupp.linearCombination ℂ fun l₂ => Finsupp.single (l₁, l₂) 1

@[simp] lemma splitPairL_single {G : Type} (k : ℕ) (l : List G) (c : ℂ) :
    splitPairL k (Finsupp.single l c) = Finsupp.single (l.take k, l.drop k) c :=
  Finsupp.mapDomain_single

@[simp] lemma mapFstConsL_single {G : Type} (a : G) (p : List G × List G) (c : ℂ) :
    mapFstConsL a (Finsupp.single p c) = Finsupp.single (a :: p.1, p.2) c :=
  Finsupp.mapDomain_single

@[simp] lemma pairTens_single {G : Type} (l₁ l₂ : List G) (c₁ c₂ : ℂ) :
    pairTens (Finsupp.single l₁ c₁) (Finsupp.single l₂ c₂) =
      Finsupp.single (l₁, l₂) (c₁ * c₂) := by
  simp [pairTens, Finsupp.smul_single]

lemma splitPairL_zero {G : Type} (c : Chain G) :
    splitPairL 0 c = pairTens (Finsupp.single [] 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single l r => simp

lemma splitPairL_succ_consL {G : Type} (k : ℕ) (a : G) (c : Chain G) :
    splitPairL (k + 1) (consL a c) = mapFstConsL a (splitPairL k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single l r => simp

lemma mapFstConsL_pairTens {G : Type} (a : G) (c₁ c₂ : Chain G) :
    mapFstConsL a (pairTens c₁ c₂) = pairTens (consL a c₁) c₂ := by
  induction c₁ using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single l₁ r₁ =>
      induction c₂ using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
      | single l₂ r₂ => simp only [pairTens_single, mapFstConsL_single, consL_single]

lemma splitPairL_shC {G : Type} :
    ∀ (k : ℕ) (xs ys : List G), k ≤ xs.length + ys.length →
      splitPairL k (shC xs ys) =
        ∑ i ∈ Finset.range (xs.length + 1),
          if i ≤ k ∧ k - i ≤ ys.length then
            (-1 : ℂ) ^ ((xs.length - i) * (k - i)) •
              pairTens (shC (xs.take i) (ys.take (k - i)))
                (shC (xs.drop i) (ys.drop (k - i)))
          else 0
  | 0, xs, ys, _ => by
      rw [splitPairL_zero, Finset.sum_eq_single 0]
      · simp [shC_nil_left]
      · intro i _ hi
        simp [hi]
      · intro h; simp at h
  | k + 1, [], ys, hk => by
      simp only [shC_nil_left, splitPairL_single, List.length_nil, zero_add, Finset.range_one,
        Finset.sum_singleton, Nat.zero_le, true_and, Nat.sub_zero, Nat.zero_mul, pow_zero, one_smul,
        List.take_nil, List.drop_nil, shC_nil_left, pairTens_single, mul_one] at hk ⊢
      simp [hk]
  | k + 1, x :: xs, [], hk => by
      simp only [shC_nil_right, splitPairL_single, List.length_nil, add_zero,
        List.length_cons] at hk ⊢
      rw [Finset.sum_eq_single (k + 1)]
      · simp [shC_nil_right]
      · intro i hi hne
        rw [if_neg]
        intro ⟨h1, h2⟩
        omega
      · intro h
        exfalso; apply h; rw [Finset.mem_range]; omega
  | k + 1, x :: xs, y :: ys, hk => by
      have ih1 := splitPairL_shC k xs (y :: ys) (by simp at hk ⊢; omega)
      have ih2 := splitPairL_shC k (x :: xs) ys (by simp at hk ⊢; omega)
      rw [shC.eq_3, map_add, map_smul, splitPairL_succ_consL, splitPairL_succ_consL, ih1, ih2]
      simp only [map_sum, Finset.smul_sum]
      -- Shift sum 1 by i ↦ i + 1 over Finset.range (xs.length + 2)
      have hsum1 : (∑ i ∈ Finset.range (xs.length + 1),
          mapFstConsL x (if i ≤ k ∧ k - i ≤ (y :: ys).length then
            (-1 : ℂ) ^ ((xs.length - i) * (k - i)) •
              pairTens (shC (xs.take i) ((y :: ys).take (k - i)))
                (shC (xs.drop i) ((y :: ys).drop (k - i)))
          else 0)) =
          ∑ i ∈ Finset.range ((x :: xs).length + 1),
            if 1 ≤ i ∧ i ≤ k + 1 ∧ (k + 1) - i ≤ (y :: ys).length then
              (-1 : ℂ) ^ (((x :: xs).length - i) * ((k + 1) - i)) •
                pairTens (consL x (shC (xs.take (i - 1)) ((y :: ys).take ((k + 1) - i))))
                  (shC ((x :: xs).drop i) ((y :: ys).drop ((k + 1) - i)))
            else 0 := by
        conv_rhs => rw [List.length_cons, Finset.sum_range_succ']
        rw [if_neg (by omega), add_zero]
        apply Finset.sum_congr rfl
        intro i _
        have hcond : (1 ≤ i + 1 ∧ i + 1 ≤ k + 1 ∧ k + 1 - (i + 1) ≤ (y :: ys).length) ↔
            (i ≤ k ∧ k - i ≤ (y :: ys).length) := by omega
        by_cases hc : i ≤ k ∧ k - i ≤ (y :: ys).length
        · rw [if_pos hc, if_pos (hcond.mpr hc), map_smul, mapFstConsL_pairTens]
          simp only [Nat.succ_sub_succ, Nat.sub_zero, List.drop_succ_cons]
        · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h)), map_zero]
      have hsum2 : (∑ i ∈ Finset.range ((x :: xs).length + 1),
          (-1 : ℂ) ^ (xs.length + 1) • mapFstConsL y
            (if i ≤ k ∧ k - i ≤ ys.length then
              (-1 : ℂ) ^ (((x :: xs).length - i) * (k - i)) •
                pairTens (shC ((x :: xs).take i) (ys.take (k - i)))
                  (shC ((x :: xs).drop i) (ys.drop (k - i)))
            else 0)) =
          ∑ i ∈ Finset.range ((x :: xs).length + 1),
            if i ≤ k ∧ (k + 1) - i ≤ (y :: ys).length then
              (-1 : ℂ) ^ (((x :: xs).length - i) * ((k + 1) - i)) •
                ((-1 : ℂ) ^ i •
                  pairTens (consL y (shC ((x :: xs).take i) (ys.take (k - i))))
                    (shC ((x :: xs).drop i) ((y :: ys).drop ((k + 1) - i))))
            else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        have hcond : (i ≤ k ∧ (k + 1) - i ≤ (y :: ys).length) ↔ (i ≤ k ∧ k - i ≤ ys.length) := by
          simp; omega
        by_cases hc : i ≤ k ∧ k - i ≤ ys.length
        · rw [if_pos hc, if_pos (hcond.mpr hc), map_smul, mapFstConsL_pairTens, smul_smul,
            smul_smul]
          have hdrop : (y :: ys).drop (k + 1 - i) = ys.drop (k - i) := by
            have : k + 1 - i = (k - i) + 1 := by omega
            rw [this, List.drop_succ_cons]
          have hsign : (-1 : ℂ) ^ (xs.length + 1) * (-1 : ℂ) ^ (((x :: xs).length - i) * (k - i)) =
              (-1 : ℂ) ^ (((x :: xs).length - i) * (k + 1 - i)) * (-1 : ℂ) ^ i := by
            rw [← pow_add, ← pow_add]
            congr 1
            have hle : i ≤ (x :: xs).length := by omega
            have h1 : k + 1 - i = (k - i) + 1 := by omega
            rw [h1, mul_add, mul_one]
            simp only [List.length_cons] at hle ⊢
            omega
          rw [hdrop, hsign]
        · rw [if_neg hc, if_neg (fun h => hc (hcond.mp h)), map_zero, smul_zero]
      rw [hsum1, hsum2, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      by_cases hc : i ≤ k + 1 ∧ k + 1 - i ≤ (y :: ys).length
      · rw [if_pos hc]
        by_cases hi0 : i = 0
        · subst hi0
          have hc2 : 0 ≤ k ∧ k + 1 - 0 ≤ (y :: ys).length := ⟨Nat.zero_le k, hc.2⟩
          rw [if_neg (by omega), if_pos hc2, zero_add]
          simp only [pow_zero, one_smul, Nat.sub_zero, List.take_zero, shC_nil_left, consL_single]
          have htake : (y :: ys).take (k + 1) = y :: ys.take k := rfl
          rw [htake]
        · by_cases hik : i = k + 1
          · subst hik
            have hc1 : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 ∧ k + 1 - (k + 1) ≤ (y :: ys).length := by omega
            rw [if_pos hc1, if_neg (by omega), add_zero]
            simp only [Nat.sub_self, List.take_zero, shC_nil_right, consL_single]
            have htake : (x :: xs).take (k + 1) = x :: xs.take k := rfl
            rw [htake, Nat.add_sub_cancel]
          · have hc1 : 1 ≤ i ∧ i ≤ k + 1 ∧ k + 1 - i ≤ (y :: ys).length := by omega
            have hc2 : i ≤ k ∧ k + 1 - i ≤ (y :: ys).length := by omega
            rw [if_pos hc1, if_pos hc2, ← smul_add, ← LinearMap.smul_apply, ← map_smul,
              ← LinearMap.add_apply, ← map_add]
            congr 2
            have htx : (x :: xs).take i = x :: xs.take (i - 1) := by
              cases i with
              | zero => exact (hi0 rfl).elim
              | succ i' => rfl
            have hty : (y :: ys).take (k + 1 - i) = y :: ys.take (k - i) := by
              have : k + 1 - i = (k - i) + 1 := by omega
              rw [this]; rfl
            rw [htx, hty, shC.eq_3]
            have hlen : (xs.take (i - 1)).length + 1 = i := by
              rw [List.length_take]
              simp only [List.length_cons] at hi
              omega
            rw [hlen]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.1, h.2.2⟩),
          if_neg (fun h => hc ⟨by omega, h.2⟩), add_zero]


def mergeAt {G : Type} [Add G] : ℕ → List G → List G
  | 0, x :: y :: zs => (x + y) :: zs
  | k + 1, x :: xs => x :: mergeAt k xs
  | _, l => l

lemma mergeAt_length {G : Type} [Add G] :
    ∀ (k : ℕ) (l : List G), k + 1 < l.length → (mergeAt k l).length + 1 = l.length
  | 0, _ :: _ :: _, _ => by simp [mergeAt]
  | k + 1, _ :: xs, hk => by
      simp only [mergeAt, List.length_cons] at hk ⊢
      have := mergeAt_length k xs (by omega)
      omega
  | 0, [], hk => by simp at hk
  | 0, [_], hk => by simp at hk
  | _ + 1, [], hk => by simp at hk

lemma dInner_eq_sum_mergeAt {G : Type} [Add G] :
    ∀ (l : List G),
      dInner l = ∑ k : Fin (l.length - 1), (-1 : ℂ) ^ k.val • Finsupp.single (mergeAt k.val l) 1
  | [] => by simp [dInner]
  | [_] => by simp [dInner]
  | x :: y :: zs => by
      have ih := dInner_eq_sum_mergeAt (y :: zs)
      simp only [dInner, List.length_cons, Nat.add_one_sub_one] at ih ⊢
      rw [ih, map_sum]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul, mergeAt, Fin.val_succ, pow_succ, mul_neg_one,
        neg_smul, map_smul, consL_single, Finset.sum_neg_distrib, sub_eq_add_neg]

lemma take_mergeAt_of_lt {G : Type} [Add G] :
    ∀ (k t : ℕ) (l : List G), k < t → k + 1 < l.length →
      (mergeAt k l).take t = mergeAt k (l.take (t + 1))
  | 0, t + 1, x :: y :: zs, _, _ => by simp [mergeAt]
  | k + 1, t + 1, x :: xs, hkt, hk => by
      simp only [mergeAt, List.take_succ_cons]
      congr 1
      exact take_mergeAt_of_lt k t xs (by omega) (by simp at hk; omega)
  | 0, 0, _, hkt, _ => by omega
  | _ + 1, 0, _, hkt, _ => by omega
  | 0, _ + 1, [], _, hk => by simp at hk
  | 0, _ + 1, [_], _, hk => by simp at hk
  | _ + 1, _ + 1, [], _, hk => by simp at hk

lemma drop_mergeAt_of_lt {G : Type} [Add G] :
    ∀ (k t : ℕ) (l : List G), k < t → k + 1 < l.length →
      (mergeAt k l).drop t = l.drop (t + 1)
  | 0, t + 1, x :: y :: zs, _, _ => by simp [mergeAt]
  | k + 1, t + 1, x :: xs, hkt, hk => by
      simp only [mergeAt, List.drop_succ_cons]
      exact drop_mergeAt_of_lt k t xs (by omega) (by simp at hk; omega)
  | 0, 0, _, hkt, _ => by omega
  | _ + 1, 0, _, hkt, _ => by omega
  | 0, _ + 1, [], _, hk => by simp at hk
  | 0, _ + 1, [_], _, hk => by simp at hk
  | _ + 1, _ + 1, [], _, hk => by simp at hk

lemma take_mergeAt_of_le {G : Type} [Add G] :
    ∀ (k t : ℕ) (l : List G), t ≤ k → k + 1 < l.length →
      (mergeAt k l).take t = l.take t
  | _, 0, _, _, _ => by simp
  | k + 1, t + 1, x :: xs, htk, hk => by
      simp only [mergeAt, List.take_succ_cons]
      congr 1
      exact take_mergeAt_of_le k t xs (by omega) (by simp at hk; omega)
  | 0, _ + 1, _, htk, _ => by omega
  | _ + 1, _ + 1, [], _, hk => by simp at hk

lemma drop_mergeAt_of_le {G : Type} [Add G] :
    ∀ (k t : ℕ) (l : List G), t ≤ k → k + 1 < l.length →
      (mergeAt k l).drop t = mergeAt (k - t) (l.drop t)
  | k, 0, l, _, _ => by simp
  | k + 1, t + 1, x :: xs, htk, hk => by
      simp only [mergeAt, List.drop_succ_cons, Nat.succ_sub_succ]
      exact drop_mergeAt_of_le k t xs (by omega) (by simp at hk; omega)
  | 0, _ + 1, _, htk, _ => by omega
  | _ + 1, _ + 1, [], _, hk => by simp at hk

def cycU1 {G : Type} (xs : List G) (i : ℕ) : List G := xs.drop (xs.length - i)
def cycU2 {G : Type} (xs : List G) (i : ℕ) : List G := xs.take (xs.length - i)

lemma cycU1_length {G : Type} (xs : List G) {i : ℕ} (hi : i ≤ xs.length) :
    (cycU1 xs i).length = i := by
  simp [cycU1, List.length_drop]; omega

lemma cycU2_length {G : Type} (xs : List G) {i : ℕ} (_hi : i ≤ xs.length) :
    (cycU2 xs i).length = xs.length - i := by
  simp [cycU2, List.length_take]

lemma sum_cyc_merge {G : Type} [AddCommMonoid G] (F : List G → G → List G → Chain G)
    (a₀ : G) (xs : List G) :
    ∑ i : Fin (xs.length + 1), (-1 : ℂ) ^ (xs.length * i.val) •
      (Finsupp.linearCombination ℂ (fun u₁ => F u₁ a₀ (cycU2 xs i.val)) (dInner (cycU1 xs i.val)) +
       (match (cycU1 xs i.val).reverse with
        | [] => 0
        | w :: ws => (-1 : ℂ) ^ ws.length • F ws.reverse (w + a₀) (cycU2 xs i.val)) +
       (match cycU2 xs i.val with
        | [] => 0
        | z :: zs => (-1 : ℂ) ^ i.val • F (cycU1 xs i.val) (a₀ + z) zs) +
       (-1 : ℂ) ^ (i.val + 1) •
         Finsupp.linearCombination ℂ (fun u₂ => F (cycU1 xs i.val) a₀ u₂)
           (dInner (cycU2 xs i.val))) =
    Finsupp.linearCombination ℂ
      (fun l => match l with
        | [] => 0
        | c :: cs => ∑ i' : Fin (cs.length + 1),
            (-1 : ℂ) ^ (cs.length * i'.val) • F (cycU1 cs i'.val) c (cycU2 cs i'.val))
      (bRawList (a₀ :: xs)) := by
  cases xs with
  | nil =>
      simp [bRawList, cycU1, cycU2, dInner]
  | cons x xs' =>
      set p := (x :: xs').length with hp_def
      have hp_pos : 1 ≤ p := by simp [hp_def]
      -- Split LHS into 4 sums: S_u1 + S_last + S_head + S_u2
      simp only [smul_add, Finset.sum_add_distrib]
      -- Expand RHS: bRawList (a₀ :: x :: xs') into head, inner, and last face terms
      have hne : x :: xs' ≠ [] := List.cons_ne_nil x xs'
      have hsnoc : ∃ (xs_i : List G) (x_l : G), x :: xs' = xs_i ++ [x_l] := by
        cases hr : (x :: xs').reverse with
        | nil => exact (hne (List.reverse_eq_nil_iff.mp hr)).elim
        | cons xl xsr =>
            refine ⟨xsr.reverse, xl, ?_⟩
            have := congrArg List.reverse hr
            simpa using this
      rcases hsnoc with ⟨xs_i, x_l, hxs_eq⟩
      have hxsi_len : xs_i.length = xs'.length := by
        have := congrArg List.length hxs_eq
        simp at this; omega
      have hrot : rotLastList (x :: xs') = x_l :: xs_i := by
        rw [hxs_eq, rotLastList_append_singleton]
      -- 1. Head sum matches d_0 term!
      have hS_head : (∑ i : Fin (p + 1), (-1 : ℂ) ^ (p * i.val) •
          match cycU2 (x :: xs') i.val with
          | [] => 0
          | z :: zs => (-1 : ℂ) ^ i.val • F (cycU1 (x :: xs') i.val) (a₀ + z) zs) =
          ∑ i' : Fin (xs'.length + 1),
            (-1 : ℂ) ^ (xs'.length * i'.val) •
              F (cycU1 xs' i'.val) (a₀ + x) (cycU2 xs' i'.val) := by
        rw [Fin.sum_univ_castSucc]
        have hlast0 : cycU2 (x :: xs') (Fin.last p).val = [] := by
          simp [cycU2, hp_def]
        rw [hlast0]
        simp only [smul_zero, add_zero]
        have hlen_p : p = xs'.length + 1 := by simp [hp_def]
        let e : Fin (xs'.length + 1) ≃ Fin p := Fin.castOrderIso hlen_p.symm |>.toEquiv
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl
        intro i' _
        have hiv : (e i').val = i'.val := rfl
        have hi_lt : i'.val < p := by omega
        have htake : cycU2 (x :: xs') i'.val = x :: cycU2 xs' i'.val := by
          simp only [cycU2, ← hp_def]
          have : p - i'.val = (xs'.length - i'.val) + 1 := by omega
          rw [this]; rfl
        have hdrop : cycU1 (x :: xs') i'.val = cycU1 xs' i'.val := by
          simp only [cycU1, ← hp_def]
          have : p - i'.val = (xs'.length - i'.val) + 1 := by omega
          rw [this]; rfl
        simp only [Fin.val_castSucc, hiv, htake, hdrop, smul_smul]
        congr 1
        rw [← pow_add]
        have hpar : p * i'.val + i'.val = xs'.length * i'.val + 2 * i'.val := by
          rw [hlen_p, Nat.succ_mul]; omega
        rw [hpar, pow_add, pow_mul]; norm_num
      -- 2. Last sum matches (-1)^p • d_last term!
      have hS_last : (∑ i : Fin (p + 1), (-1 : ℂ) ^ (p * i.val) •
          match (cycU1 (x :: xs') i.val).reverse with
          | [] => 0
          | w :: ws => (-1 : ℂ) ^ ws.length • F ws.reverse (w + a₀) (cycU2 (x :: xs') i.val)) =
          (-1 : ℂ) ^ p • ∑ i' : Fin (xs_i.length + 1),
            (-1 : ℂ) ^ (xs_i.length * i'.val) •
              F (cycU1 xs_i i'.val) (a₀ + x_l) (cycU2 xs_i i'.val) := by
        rw [Fin.sum_univ_succ]
        have h0 : cycU1 (x :: xs') (0 : Fin (p + 1)).val = [] := by
          simp [cycU1]
        rw [h0]
        simp only [List.reverse_nil, smul_zero, zero_add, Finset.smul_sum]
        have hlen_p : p = xs_i.length + 1 := by simp [hp_def, hxsi_len]
        let e : Fin (xs_i.length + 1) ≃ Fin p := Fin.castOrderIso hlen_p.symm |>.toEquiv
        rw [← Equiv.sum_comp e]
        apply Finset.sum_congr rfl
        intro i' _
        have hiv : (e i').val = i'.val := rfl
        have hdrop : cycU1 (x :: xs') (i'.val + 1) = cycU1 xs_i i'.val ++ [x_l] := by
          simp only [cycU1, hxs_eq, List.length_append, List.length_singleton, Nat.succ_sub_succ]
          exact List.drop_append_of_le_length (by omega)
        have htake : cycU2 (x :: xs') (i'.val + 1) = cycU2 xs_i i'.val := by
          simp only [cycU2, hxs_eq, List.length_append, List.length_singleton, Nat.succ_sub_succ]
          exact List.take_append_of_le_length (by omega)
        have hrev : (cycU1 (x :: xs') (i'.val + 1)).reverse =
            x_l :: (cycU1 xs_i i'.val).reverse := by
          rw [hdrop, List.reverse_append]; simp
        simp only [Fin.val_succ, hiv, hrev, htake, List.reverse_reverse, List.length_reverse,
          cycU1_length xs_i (Nat.lt_succ_iff.mp i'.isLt), smul_smul, add_comm x_l a₀]
        congr 1
        rw [← pow_add, ← pow_add]
        have hpar : p * (i'.val + 1) + i'.val = p + xs_i.length * i'.val + 2 * i'.val := by
          rw [mul_add, mul_one, hlen_p, Nat.succ_mul]; omega
        rw [hpar, pow_add, pow_mul]; norm_num
      -- 3. Inner sum (S_u1 + S_u2) matches -consL a₀ (dInner (x :: xs'))!
      have hS_inner :
          (∑ i : Fin (p + 1), (-1 : ℂ) ^ (p * i.val) •
            Finsupp.linearCombination ℂ (fun u₁ => F u₁ a₀ (cycU2 (x :: xs') i.val))
              (dInner (cycU1 (x :: xs') i.val))) +
          (∑ i : Fin (p + 1), (-1 : ℂ) ^ (p * i.val) •
            ((-1 : ℂ) ^ (i.val + 1) •
              Finsupp.linearCombination ℂ (fun u₂ => F (cycU1 (x :: xs') i.val) a₀ u₂)
                (dInner (cycU2 (x :: xs') i.val)))) =
          -(Finsupp.linearCombination ℂ
            (fun l => match l with
              | [] => 0
              | c :: cs => ∑ i' : Fin (cs.length + 1),
                  (-1 : ℂ) ^ (cs.length * i'.val) • F (cycU1 cs i'.val) c (cycU2 cs i'.val))
            (consL a₀ (dInner (x :: xs')))) := by
        rw [dInner_eq_sum_mergeAt (x :: xs'), map_sum, map_sum, ← Finset.sum_neg_distrib]
        -- Expand RHS sum over k : Fin (p - 1) and i' : Fin p
        have hrhs : (∑ k : Fin (p - 1),
            -(Finsupp.linearCombination ℂ
              (fun l => match l with
                | [] => 0
                | c :: cs => ∑ i' : Fin (cs.length + 1),
                    (-1 : ℂ) ^ (cs.length * i'.val) • F (cycU1 cs i'.val) c (cycU2 cs i'.val))
              (consL a₀ ((-1 : ℂ) ^ k.val • Finsupp.single (mergeAt k.val (x :: xs')) 1)))) =
            ∑ i' : Fin p, ∑ k : Fin (p - 1),
              if k.val < (p - 1) - i'.val then
                (-1 : ℂ) ^ (p * i'.val + i'.val + 1 + k.val) •
                  F (cycU1 (x :: xs') i'.val) a₀ (mergeAt k.val (cycU2 (x :: xs') i'.val))
              else
                (-1 : ℂ) ^ (p * (i'.val + 1) + (k.val - ((p - 1) - i'.val))) •
                  F (mergeAt (k.val - ((p - 1) - i'.val)) (cycU1 (x :: xs') (i'.val + 1))) a₀
                    (cycU2 (x :: xs') (i'.val + 1)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro k _
          have hmlen : (mergeAt k.val (x :: xs')).length = p - 1 := by
            have := mergeAt_length k.val (x :: xs') (by omega)
            omega
          simp only [map_smul, consL_single, Finsupp.linearCombination_single, one_smul,
            ← Finset.sum_neg_distrib, Finset.smul_sum, ← neg_smul]
          let e : Fin p ≃ Fin ((mergeAt k.val (x :: xs')).length + 1) :=
            Fin.castOrderIso (by omega : p = (mergeAt k.val (x :: xs')).length + 1) |>.toEquiv
          rw [← Equiv.sum_comp e]
          apply Finset.sum_congr rfl
          intro i' _
          have hiv : (e i').val = i'.val := rfl
          simp only [hiv, hmlen, smul_smul]
          by_cases hlt : k.val < (p - 1) - i'.val
          · rw [if_pos hlt]
            have hu1 : cycU1 (mergeAt k.val (x :: xs')) i'.val = cycU1 (x :: xs') i'.val := by
              simp only [cycU1, hmlen, ← hp_def]
              rw [drop_mergeAt_of_lt k.val (p - 1 - i'.val) (x :: xs') hlt (by omega)]
              congr 1; omega
            have hu2 : cycU2 (mergeAt k.val (x :: xs')) i'.val =
                mergeAt k.val (cycU2 (x :: xs') i'.val) := by
              simp only [cycU2, hmlen, ← hp_def]
              rw [take_mergeAt_of_lt k.val (p - 1 - i'.val) (x :: xs') hlt (by omega)]
              congr 2; omega
            rw [hu1, hu2]
            congr 1
            rw [neg_mul, ← pow_add]
            have hpar : p * i'.val + i'.val + 1 + k.val =
                (k.val + (p - 1) * i'.val + 2 * i'.val) + 1 := by
              have : p * i'.val = (p - 1) * i'.val + i'.val := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hp_pos]
              omega
            have h2 : (-1 : ℂ) ^ (2 * i'.val) = 1 := by rw [pow_mul]; norm_num
            rw [hpar, pow_succ, mul_neg_one]
            conv_rhs => rw [pow_add, h2, mul_one]
          · rw [if_neg hlt]
            have hle : (p - 1) - i'.val ≤ k.val := Nat.le_of_not_lt hlt
            have hu1 : cycU1 (mergeAt k.val (x :: xs')) i'.val =
                mergeAt (k.val - ((p - 1) - i'.val)) (cycU1 (x :: xs') (i'.val + 1)) := by
              simp only [cycU1, hmlen, ← hp_def]
              rw [drop_mergeAt_of_le k.val (p - 1 - i'.val) (x :: xs') hle (by omega)]
              congr 2; omega
            have hu2 : cycU2 (mergeAt k.val (x :: xs')) i'.val =
                cycU2 (x :: xs') (i'.val + 1) := by
              simp only [cycU2, hmlen, ← hp_def]
              rw [take_mergeAt_of_le k.val (p - 1 - i'.val) (x :: xs') hle (by omega)]
              congr 1; omega
            rw [hu1, hu2]
            congr 1
            rw [neg_mul, ← pow_add]
            have hpar : p * (i'.val + 1) + (k.val - (p - 1 - i'.val)) =
                (k.val + (p - 1) * i'.val + 2 * i'.val) + 1 := by
              have : p * (i'.val + 1) = (p - 1) * i'.val + i'.val + p := by
                rw [mul_add, mul_one, ← Nat.succ_mul, Nat.succ_eq_add_one,
                  Nat.sub_add_cancel hp_pos]
              omega
            have h2 : (-1 : ℂ) ^ (2 * i'.val) = 1 := by rw [pow_mul]; norm_num
            rw [hpar, pow_succ, mul_neg_one]
            conv_rhs => rw [pow_add, h2, mul_one]
        rw [hrhs]
        simp only [Finset.sum_ite, Finset.sum_add_distrib]
        rw [add_comm]
        congr 1
        · -- Match S_u2 (i = 0..p-1) with the k < (p-1) - i' branch!
          rw [Fin.sum_univ_castSucc]
          have hlast : dInner (cycU2 (x :: xs') (Fin.last p).val) = 0 := by
            simp [cycU2, hp_def, dInner]
          rw [hlast, map_zero, smul_zero, smul_zero, add_zero]
          apply Finset.sum_congr rfl
          intro i' _
          simp only [Fin.val_castSucc]
          rw [dInner_eq_sum_mergeAt, map_sum, Finset.smul_sum, Finset.smul_sum]
          have hlen2 : (cycU2 (x :: xs') i'.val).length - 1 = (p - 1) - i'.val := by
            rw [cycU2_length (x :: xs') (by omega)]; omega
          refine Finset.sum_nbij (fun m : Fin ((cycU2 (x :: xs') i'.val).length - 1) =>
            (⟨m.val, by omega⟩ : Fin (p - 1))) ?_ ?_ ?_ ?_
          · intro m _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro a _ b _ hab
            have := congrArg Fin.val hab
            ext; exact this
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨⟨k.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by ext; rfl⟩
          · intro m _
            simp only [map_smul, Finsupp.linearCombination_single, one_smul,
              smul_smul, ← pow_add, add_assoc]
        · -- Match S_u1 (i = 1..p) with the ¬(k < (p-1) - i') branch!
          rw [Fin.sum_univ_succ]
          have h0 : dInner (cycU1 (x :: xs') (0 : Fin (p + 1)).val) = 0 := by
            simp [cycU1, dInner]
          rw [h0, map_zero, smul_zero, zero_add]
          apply Finset.sum_congr rfl
          intro i' _
          simp only [Fin.val_succ]
          rw [dInner_eq_sum_mergeAt, map_sum, Finset.smul_sum]
          have hlen1 : (cycU1 (x :: xs') (i'.val + 1)).length - 1 = i'.val := by
            rw [cycU1_length (x :: xs') (by omega)]; omega
          refine Finset.sum_nbij (fun m : Fin ((cycU1 (x :: xs') (i'.val + 1)).length - 1) =>
            (⟨(p - 1 - i'.val) + m.val, by omega⟩ : Fin (p - 1))) ?_ ?_ ?_ ?_
          · intro m _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro a _ b _ hab
            have := congrArg Fin.val hab
            ext; dsimp at this; omega
          · intro k hk
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            refine ⟨⟨k.val - (p - 1 - i'.val), by omega⟩,
              Finset.mem_coe.mpr (Finset.mem_univ _), by ext; dsimp; omega⟩
          · intro m _
            simp only [map_smul, Finsupp.linearCombination_single, one_smul,
              smul_smul, ← pow_add, Nat.add_sub_cancel_left]
      -- Combine S_head, S_last, S_inner!
      simp only [bRawList, map_add, map_sub, map_smul, mulHeadL_single_cons, rotLastL_single,
        hrot, Finsupp.linearCombination_single, one_smul]
      rw [hS_head, hS_last]
      rw [show (∑ i : Fin (p + 1), (-1 : ℂ) ^ (p * i.val) •
            Finsupp.linearCombination ℂ (fun u₁ => F u₁ a₀ (cycU2 (x :: xs') i.val))
              (dInner (cycU1 (x :: xs') i.val))) +
          ((-1 : ℂ) ^ p • ∑ i' : Fin (xs_i.length + 1),
            (-1 : ℂ) ^ (xs_i.length * i'.val) •
              F (cycU1 xs_i i'.val) (a₀ + x_l) (cycU2 xs_i i'.val)) +
          (∑ i' : Fin (xs'.length + 1),
            (-1 : ℂ) ^ (xs'.length * i'.val) •
              F (cycU1 xs' i'.val) (a₀ + x) (cycU2 xs' i'.val)) +
          (∑ i : Fin (p + 1), (-1 : ℂ) ^ (p * i.val) •
            ((-1 : ℂ) ^ (i.val + 1) •
              Finsupp.linearCombination ℂ (fun u₂ => F (cycU1 (x :: xs') i.val) a₀ u₂)
                (dInner (cycU2 (x :: xs') i.val)))) =
          ((∑ i : Fin (p + 1), (-1 : ℂ) ^ (p * i.val) •
              Finsupp.linearCombination ℂ (fun u₁ => F u₁ a₀ (cycU2 (x :: xs') i.val))
                (dInner (cycU1 (x :: xs') i.val))) +
            (∑ i : Fin (p + 1), (-1 : ℂ) ^ (p * i.val) •
              ((-1 : ℂ) ^ (i.val + 1) •
                Finsupp.linearCombination ℂ (fun u₂ => F (cycU1 (x :: xs') i.val) a₀ u₂)
                  (dInner (cycU2 (x :: xs') i.val))))) +
          (∑ i' : Fin (xs'.length + 1),
            (-1 : ℂ) ^ (xs'.length * i'.val) •
              F (cycU1 xs' i'.val) (a₀ + x) (cycU2 xs' i'.val)) +
          ((-1 : ℂ) ^ p • ∑ i' : Fin (xs_i.length + 1),
            (-1 : ℂ) ^ (xs_i.length * i'.val) •
              F (cycU1 xs_i i'.val) (a₀ + x_l) (cycU2 xs_i i'.val)) by abel,
        hS_inner]
      abel


lemma shC_assoc {G : Type} :
    ∀ (xs ys zs : List G),
      shCL (shC xs ys) (Finsupp.single zs 1) = shCL (Finsupp.single xs 1) (shC ys zs)
  | [], ys, zs => by
      simp [shC_nil_left, shCL_single_nil_left]
  | x :: xs, [], zs => by
      simp [shC_nil_right, shC_nil_left]
  | x :: xs, y :: ys, [] => by
      simp [shC_nil_right, shCL_single_nil_right]
  | x :: xs, y :: ys, z :: zs => by
      have ih1 := shC_assoc xs (y :: ys) (z :: zs)
      have ih2 := shC_assoc (x :: xs) ys (z :: zs)
      have ih3 := shC_assoc (x :: xs) (y :: ys) zs
      conv_lhs => rw [shC]
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        shCL_consL_left x (shC_support_length xs (y :: ys)) z zs,
        shCL_consL_left y (shC_support_length (x :: xs) ys) z zs]
      conv_rhs => rw [shC]
      rw [map_add, map_smul,
        shCL_consL_right x xs y (shC ys (z :: zs)),
        shCL_consL_right x xs z (shC (y :: ys) zs)]
      rw [ih1, ih2]
      have h3 : shCL (consL x (shC xs (y :: ys))) (Finsupp.single zs 1) +
          (-1 : ℂ) ^ (xs.length + 1) • shCL (consL y (shC (x :: xs) ys)) (Finsupp.single zs 1) =
          shCL (Finsupp.single (x :: xs) 1) (shC (y :: ys) zs) := by
        rw [← LinearMap.smul_apply, ← LinearMap.add_apply, ← map_smul, ← map_add]
        have hsh : consL x (shC xs (y :: ys)) +
            (-1 : ℂ) ^ (xs.length + 1) • consL y (shC (x :: xs) ys) =
            shC (x :: xs) (y :: ys) := (shC.eq_3 x xs y ys).symm
        rw [hsh]
        exact ih3
      have hlen1 : xs.length + (ys.length + 1) + 1 = (xs.length + 1) + (ys.length + 1) := by omega
      have hlen2 : xs.length + 1 + ys.length + 1 = (xs.length + 1) + (ys.length + 1) := by omega
      simp only [List.length_cons, smul_add, smul_smul, hlen1, hlen2]
      rw [← h3]
      simp only [map_add, map_smul, smul_add, smul_smul]
      have hc1 : (-1 : ℂ) ^ (ys.length + 1) * (-1 : ℂ) ^ (xs.length + 1) =
          (-1 : ℂ) ^ ((xs.length + 1) + (ys.length + 1)) := by
        rw [← pow_add, add_comm]
      have hc2 : (-1 : ℂ) ^ ((xs.length + 1) + (ys.length + 1)) * (-1 : ℂ) ^ (xs.length + 1) =
          (-1 : ℂ) ^ (xs.length + 1) * (-1 : ℂ) ^ ((xs.length + 1) + (ys.length + 1)) :=
        mul_comm _ _
      rw [hc1, hc2, shC.eq_3 y ys z zs]
      simp only [map_add, map_smul]
      abel

lemma shC_singleton_right {G : Type} :
    ∀ (xs : List G) (y : G),
      shC xs [y] = ∑ i : Fin (xs.length + 1),
        (-1 : ℂ) ^ (xs.length - i.val) • Finsupp.single (xs.take i.val ++ y :: xs.drop i.val) 1
  | [], y => by
      simp [shC_nil_left]
  | x :: xs, y => by
      have ih := shC_singleton_right xs y
      rw [shC, ih, shC_nil_right, map_sum]
      conv_rhs => rw [Fin.sum_univ_succ]
      simp only [List.length_cons, Fin.val_zero, Nat.sub_zero, List.take_zero, List.drop_zero,
        List.nil_append, consL_single, Fin.val_succ, Nat.succ_sub_succ, List.take_succ_cons,
        List.drop_succ_cons, List.cons_append, map_smul]
      rw [add_comm]

noncomputable def detListFun (n : ℕ) (l : List (ℕ →₀ ℤ)) : ℂ :=
  if h : l.length = n then
    (Matrix.of fun (i j : Fin n) => ((l[i.val]'(by omega)) j.val : ℂ)).det
  else 0

noncomputable def detList (n : ℕ) : Chain (ℕ →₀ ℤ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (detListFun n)

@[simp] lemma detList_single (n : ℕ) (l : List (ℕ →₀ ℤ)) (c : ℂ) :
    detList n (Finsupp.single l c) = c * detListFun n l := by
  simp [detList, smul_eq_mul]

lemma detList_shC_singleton (n : ℕ) (xs : List (ℕ →₀ ℤ)) (hlen : xs.length = n)
    (hzero : ∀ v ∈ xs, v n = 0) :
    detList (n + 1) (shC xs [Finsupp.single n (1 : ℤ)]) =
      ((n + 1 : ℕ) : ℂ) * detListFun n xs := by
  rw [shC_singleton_right, map_sum]
  have hterm : ∀ i : Fin (xs.length + 1),
      detList (n + 1) ((-1 : ℂ) ^ (xs.length - i.val) •
        Finsupp.single (xs.take i.val ++ Finsupp.single n (1 : ℤ) :: xs.drop i.val) 1) =
      detListFun n xs := by
    intro i
    rw [map_smul, detList_single, one_mul, smul_eq_mul]
    set l := xs.take i.val ++ Finsupp.single n (1 : ℤ) :: xs.drop i.val with hl_def
    have hli : l.length = n + 1 := by
      simp [l, List.length_take, List.length_drop, hlen]; omega
    simp only [detListFun, hli, hlen, ↓reduceDIte]
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun r j => ((l[r.val]'(by omega)) j.val : ℂ)
    let i' : Fin (n + 1) := ⟨i.val, by omega⟩
    have hl_at_i : l[i'.val]'(by omega) = Finsupp.single n (1 : ℤ) := by
      have htake : (xs.take i.val).length = i.val := by
        simp [List.length_take, Nat.lt_succ_iff.mp i.isLt]
      simp [l, i', List.getElem_append_right, htake]
    have hl_succAbove : ∀ a : Fin n,
        l[(i'.succAbove a).val]'(by omega) = xs[a.val]'(by omega) := by
      intro a
      have htake : (xs.take i.val).length = i.val := by
        simp [List.length_take, Nat.lt_succ_iff.mp i.isLt]
      by_cases ha : a.castSucc < i'
      · have hsa : i'.succAbove a = a.castSucc := Fin.succAbove_of_castSucc_lt i' a ha
        have hlt : a.val < (xs.take i.val).length := by
          rw [htake]; exact ha
        simp only [hsa, Fin.val_castSucc, l, List.getElem_append_left hlt, List.getElem_take]
      · have hle : i' ≤ a.castSucc := le_of_not_gt ha
        have hsa : i'.succAbove a = a.succ := Fin.succAbove_of_le_castSucc i' a hle
        have hge : (xs.take i.val).length ≤ a.val + 1 := by
          rw [htake]; exact Nat.le_succ_of_le hle
        simp only [hsa, Fin.val_succ, l, List.getElem_append_right hge, htake]
        have hpos : a.val + 1 - i.val = (a.val - i.val) + 1 := by
          have : i.val ≤ a.val := hle
          omega
        simp only [hpos, List.getElem_cons_succ, List.getElem_drop]
        congr 1
        have : i.val ≤ a.val := hle
        omega
    have hcol : ∀ r : Fin (n + 1), M r (Fin.last n) = if r = i' then 1 else 0 := by
      intro r
      by_cases hr : r = i'
      · subst hr
        simp [M, hl_at_i]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hr
        have hmem : xs[a.val]'(by omega) ∈ xs := List.getElem_mem _
        simp [M, hr, hl_succAbove, hzero _ hmem]
    have hdet : M.det = (-1 : ℂ) ^ (n + i.val) *
        (Matrix.of fun (a b : Fin n) => ((xs[a.val]'(by omega)) b.val : ℂ)).det := by
      rw [← Matrix.det_transpose, Matrix.det_succ_row M.transpose (Fin.last n)]
      rw [Finset.sum_eq_single i']
      · simp only [Matrix.transpose_apply, hcol i', ↓reduceIte, mul_one, Fin.val_last]
        congr 1
        rw [← Matrix.det_transpose]
        apply congrArg Matrix.det
        ext a b
        simp only [Matrix.transpose_apply, Matrix.submatrix_apply, M, Matrix.of_apply]
        have hlast : (Fin.last n).succAbove b = b.castSucc := by
          rw [Fin.succAbove_of_castSucc_lt]
          exact b.castSucc_lt_last
        rw [hlast, Fin.val_castSucc, hl_succAbove a]
      · intro r _ hr
        simp [Matrix.transpose_apply, hcol r, hr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [show (Matrix.of fun (r j : Fin (n + 1)) => ((l[r.val]'(by omega)) j.val : ℂ)).det =
      M.det from rfl, hdet, ← mul_assoc, ← pow_add]
    have hexp : n - i.val + (n + i.val) = 2 * n := by
      have := Nat.lt_succ_iff.mp i.isLt
      omega
    rw [hexp, pow_mul]
    norm_num
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, hlen]


/-! ### Piece C: `shPrimeRawList`, `shPrimeRawL`, and Loday's Identity `bRawL_shPrimeRawL` -/

noncomputable def shPrimeRawList {G : Type} [Zero G] : List G → List G → Chain G
  | [], _ => 0
  | _, [] => 0
  | a₀ :: xs, b₀ :: ys =>
      ∑ i : Fin (xs.length + 1), ∑ j : Fin (ys.length + 1),
        ((-1 : ℂ) ^ (xs.length + 1) * (-1 : ℂ) ^ (xs.length * i.val) *
          (-1 : ℂ) ^ (ys.length * j.val)) •
        consL (0 : G) (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
          (cycU1 ys j.val) b₀ (cycU2 ys j.val))

noncomputable def shPrimeRawL {G : Type} [Zero G] : Chain G →ₗ[ℂ] Chain G →ₗ[ℂ] Chain G :=
  Finsupp.linearCombination ℂ fun a => Finsupp.linearCombination ℂ fun b => shPrimeRawList a b

@[simp] lemma shPrimeRawL_single {G : Type} [Zero G] (a b : List G) (c₁ c₂ : ℂ) :
    shPrimeRawL (Finsupp.single a c₁) (Finsupp.single b c₂) = (c₁ * c₂) • shPrimeRawList a b := by
  simp [shPrimeRawL, mul_smul]

lemma cycList_cons_eq_cycU {G : Type} (a₀ : G) (xs : List G) (i : ℕ) (hi : i ≤ xs.length) :
    cycList (a₀ :: xs) i = cycU1 xs i ++ a₀ :: cycU2 xs i := by
  rw [cycList_eq_drop_append_take (a₀ :: xs) i (by simp; omega)]
  have h1 : (a₀ :: xs).length - i = (xs.length - i) + 1 := by simp; omega
  rw [h1]
  simp only [cycU1, cycU2, List.drop_succ_cons, List.take_succ_cons]

lemma cycU1_succ {G : Type} (xs : List G) (i : ℕ) (hi : i < xs.length) :
    cycU1 xs (i + 1) = xs[xs.length - 1 - i] :: cycU1 xs i := by
  simp only [cycU1]
  have hlt : xs.length - 1 - i < xs.length := by omega
  have h1 : xs.length - (i + 1) = xs.length - 1 - i := by omega
  have h2 : xs.length - i = (xs.length - 1 - i) + 1 := by omega
  rw [h1, h2]
  exact List.drop_eq_getElem_cons hlt

lemma cycU2_eq_snoc {G : Type} (xs : List G) (i : ℕ) (hi : i < xs.length) :
    cycU2 xs i = cycU2 xs (i + 1) ++ [xs[xs.length - 1 - i]] := by
  simp only [cycU2]
  have hlt : xs.length - 1 - i < xs.length := by omega
  have h1 : xs.length - (i + 1) = xs.length - 1 - i := by omega
  have h2 : xs.length - i = (xs.length - 1 - i) + 1 := by omega
  rw [h1, h2]
  exact List.take_succ_eq_append_getElem hlt

lemma bRawList_support_length {G : Type} [Add G] (a₀ : G) (xs : List G) (l : List G)
    (hl : l ∈ (bRawList (a₀ :: xs)).support) :
    1 ≤ xs.length ∧ l.length = xs.length := by
  classical
  cases xs with
  | nil => simp [bRawList] at hl
  | cons x xs' =>
      refine ⟨by simp, ?_⟩
      simp only [bRawList] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h12 | h3
      · rcases Finset.mem_union.mp (Finsupp.support_sub h12) with h1 | h2
        · simp only [mulHeadL_single_cons, Finsupp.mem_support_iff, Finsupp.single_apply] at h1
          by_cases he : (a₀ + x) :: xs' = l
          · subst he; simp
          · simp [he] at h1
        · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h2) with ⟨l', hl', rfl⟩
          rw [dInner_eq_sum_mergeAt] at hl'
          rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl') with ⟨k, _, hk⟩
          have hk' := Finsupp.support_smul hk
          simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hk'
          by_cases he : mergeAt k.val (x :: xs') = l'
          · subst he
            have := mergeAt_length k.val (x :: xs') (by omega)
            simp at this ⊢; omega
          · simp [he] at hk'
      · have h3' := Finsupp.support_smul h3
        obtain ⟨xs_i, x_l, hxs_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil x xs')
        have hrot : rotLastList (x :: xs') = x_l :: xs_i := by
          rw [hxs_eq, rotLastList_append_singleton]
        simp only [rotLastL_single, hrot, mulHeadL_single_cons, Finsupp.mem_support_iff,
          Finsupp.single_apply] at h3'
        by_cases he : (a₀ + x_l) :: xs_i = l
        · subst he
          have := congrArg List.length hxs_eq
          simp at this ⊢; omega
        · simp [he] at h3'

noncomputable def mapPairToMid {G : Type} [Zero G] (m : G) : PairChain G →ₗ[ℂ] Chain G :=
  Finsupp.lmapDomain ℂ ℂ fun p => (0 : G) :: (p.2 ++ m :: p.1)

@[simp] lemma mapPairToMid_single {G : Type} [Zero G] (m : G) (p : List G × List G) (c : ℂ) :
    mapPairToMid m (Finsupp.single p c) = Finsupp.single ((0 : G) :: (p.2 ++ m :: p.1)) c :=
  Finsupp.mapDomain_single

lemma mapPairToMid_pairTens {G : Type} [Zero G] (m : G) (c₁ c₂ : Chain G) :
    mapPairToMid m (pairTens c₁ c₂) = consL (0 : G) (appendMidL m c₂ c₁) := by
  induction c₁ using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp [map_add, hu, hv]
  | single l₁ r₁ =>
      induction c₂ using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add, map_add, LinearMap.add_apply, map_add, hu, hv]
      | single l₂ r₂ =>
          simp only [pairTens_single, mapPairToMid_single, appendMidL_single, consL_single,
            mul_comm r₁ r₂]

lemma non0_telescoping {G : Type} [AddCommMonoid G]
    (a₀ : G) (xs : List G) (b₀ : G) (ys : List G) :
    let p := xs.length
    let q := ys.length
    let B : ℕ → ℕ → Chain G := fun i j =>
      shBeforeC (cycU1 xs i) a₀ (cycU2 xs i) (cycU1 ys j) b₀ (cycU2 ys j)
    let s : ℕ → ℕ → ℂ := fun i j =>
      (-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i) * (-1 : ℂ) ^ (q * j)
    (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      s i.val j.val • (B i.val j.val + (-1 : ℂ) ^ (p + q + 2) • rotLastL (B i.val j.val))) =
    -shRawL (BRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) -
      (-1 : ℂ) ^ p • shRawL (Finsupp.single (a₀ :: xs) 1) (BRawList (b₀ :: ys)) := by
  intro p q B s
  let X : ℕ → ℕ → Chain G := fun i j =>
    shBeforeC (cycU1 xs i) a₀ (cycU2 xs (i + 1)) (cycU1 ys j) b₀ (cycU2 ys j)
  let Y : ℕ → ℕ → Chain G := fun i j =>
    shBeforeC (cycU1 xs i) a₀ (cycU2 xs i) (cycU1 ys j) b₀ (cycU2 ys (j + 1))
  have hB_exp : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)),
      B i.val j.val =
        (if i.val = 0 then consL a₀ (shC xs (cycList (b₀ :: ys) j.val)) else 0) +
        (if hi : 0 < i.val then consL (xs[p - i.val]'(by omega)) (X (i.val - 1) j.val) else 0) +
        (if hj : 0 < j.val then
          (-1 : ℂ) ^ (p + 1) • consL (ys[q - j.val]'(by omega)) (Y i.val (j.val - 1)) else 0) := by
    intro i j
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · simp only [B, hi0, hj0, cycU1, cycU2, Nat.sub_zero, List.drop_length, List.take_length,
          shBeforeC.eq_1, cycList, Function.iterate_zero_apply, ↓reduceIte,
          lt_self_iff_false, ↓reduceDIte, add_zero]
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hjlt : j' < q := by omega
        have hcy : cycU1 ys (j' + 1) = ys[q - 1 - j'] :: cycU1 ys j' := cycU1_succ ys j' hjlt
        have hcy_list : ys[q - 1 - j'] :: cycU1 ys j' ++ b₀ :: cycU2 ys (j' + 1) =
            cycList (b₀ :: ys) (j' + 1) := by
          rw [← hcy, cycList_cons_eq_cycU b₀ ys (j' + 1) (by omega)]
        simp only [B, Y, hi0, hj', cycU1, cycU2, Nat.sub_zero, List.drop_length, List.take_length,
          ↓reduceIte, lt_self_iff_false, ↓reduceDIte, add_zero, Nat.succ_pos, Nat.succ_sub_one,
          Nat.succ_eq_add_one]
        change shBeforeC [] a₀ xs (cycU1 ys (j' + 1)) b₀ (cycU2 ys (j' + 1)) = _
        rw [hcy, shBeforeC.eq_2, hcy_list]
        have hidx : q - (j' + 1) = q - 1 - j' := by omega
        simp only [hidx, cycU1, cycU2, p]
    · obtain ⟨i', hi'⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hilt : i' < p := by omega
      have hcx : cycU1 xs (i' + 1) = xs[p - 1 - i'] :: cycU1 xs i' := cycU1_succ xs i' hilt
      have hidx_i : p - (i' + 1) = p - 1 - i' := by omega
      by_cases hj0 : j.val = 0
      · simp only [B, X, hi', hj0, Nat.succ_ne_zero, ↓reduceIte, Nat.succ_pos, ↓reduceDIte,
          lt_self_iff_false, zero_add, add_zero, Nat.succ_sub_one, Nat.succ_eq_add_one, hidx_i]
        change shBeforeC (cycU1 xs (i' + 1)) a₀ (cycU2 xs (i' + 1))
          (cycU1 ys 0) b₀ (cycU2 ys 0) = _
        have hy0 : cycU1 ys 0 = [] := by simp [cycU1]
        rw [hcx, hy0, shBeforeC.eq_3]
      · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hjlt : j' < q := by omega
        have hcy : cycU1 ys (j' + 1) = ys[q - 1 - j'] :: cycU1 ys j' := cycU1_succ ys j' hjlt
        have hidx_j : q - (j' + 1) = q - 1 - j' := by omega
        simp only [B, X, Y, hi', hj', Nat.succ_ne_zero, ↓reduceIte, Nat.succ_pos, ↓reduceDIte,
          zero_add, Nat.succ_sub_one, Nat.succ_eq_add_one, hidx_i, hidx_j]
        change shBeforeC (cycU1 xs (i' + 1)) a₀ (cycU2 xs (i' + 1))
          (cycU1 ys (j' + 1)) b₀ (cycU2 ys (j' + 1)) = _
        rw [hcx, hcy, shBeforeC.eq_4]
        have hlen : (cycU1 xs i').length + (cycU2 xs (i' + 1)).length + 2 = p + 1 := by
          rw [cycU1_length xs (by omega), cycU2_length xs (by omega)]; omega
        rw [hlen, ← hcx, ← hcy]
  have hrot_exp : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)),
      rotLastL (B i.val j.val) =
        (if j.val = q then consL b₀ (shC (cycList (a₀ :: xs) i.val) ys) else 0) +
        (if hi : i.val < p then
          (-1 : ℂ) ^ (q + 1) • consL (xs[p - 1 - i.val]'(by omega)) (X i.val j.val)
        else 0) +
        (if hj : j.val < q then consL (ys[q - 1 - j.val]'(by omega)) (Y i.val j.val)
        else 0) := by
    intro i j
    by_cases hi : i.val < p
    · have hcx : cycU2 xs i.val = cycU2 xs (i.val + 1) ++ [xs[p - 1 - i.val]] :=
        cycU2_eq_snoc xs i.val hi
      have hcx_list : cycU1 xs i.val ++ a₀ :: (cycU2 xs (i.val + 1) ++ [xs[p - 1 - i.val]]) =
          cycList (a₀ :: xs) i.val := by
        rw [← hcx, cycList_cons_eq_cycU a₀ xs i.val (by omega)]
      by_cases hj : j.val < q
      · have hcy : cycU2 ys j.val = cycU2 ys (j.val + 1) ++ [ys[q - 1 - j.val]] :=
          cycU2_eq_snoc ys j.val hj
        have hjne : j.val ≠ q := by omega
        simp only [B, X, Y, hjne, ↓reduceIte, hi, hj, ↓reduceDIte, zero_add]
        rw [hcx, hcy, shBeforeC_snoc_snoc, map_add, map_smul, rotLastL_snocL, rotLastL_snocL,
          ← hcx, ← hcy]
        have hlen : (cycU1 ys j.val).length + (cycU2 ys (j.val + 1)).length + 2 = q + 1 := by
          rw [cycU1_length ys (by omega), cycU2_length ys (by omega)]; omega
        rw [hlen]
      · have hjeq : j.val = q := by omega
        have hvy : cycU2 ys q = [] := by simp [cycU2, q]
        have huy : cycU1 ys q = ys := by simp [cycU1, q]
        simp only [B, X, hjeq, ↓reduceIte, hi, lt_self_iff_false, ↓reduceDIte, add_zero]
        rw [hcx, hvy, shBeforeC_snoc_nil, map_add, map_smul, rotLastL_snocL, rotLastL_snocL,
          hcx_list, huy, add_comm]
    · have hieq : i.val = p := by omega
      have hux : cycU2 xs p = [] := by simp [cycU2, p]
      have hux1 : cycU1 xs p = xs := by simp [cycU1, p]
      by_cases hj : j.val < q
      · have hcy : cycU2 ys j.val = cycU2 ys (j.val + 1) ++ [ys[q - 1 - j.val]] :=
          cycU2_eq_snoc ys j.val hj
        have hjne : j.val ≠ q := by omega
        simp only [B, Y, hieq, hjne, ↓reduceIte, lt_self_iff_false, hj, ↓reduceDIte, zero_add]
        rw [hux, hcy, shBeforeC_nil_snoc, rotLastL_snocL]
      · have hjeq : j.val = q := by omega
        have hvy : cycU2 ys q = [] := by simp [cycU2, q]
        have huy : cycU1 ys q = ys := by simp [cycU1, q]
        have hcx_list : xs ++ [a₀] = cycList (a₀ :: xs) p := by
          rw [cycList_cons_eq_cycU a₀ xs p le_rfl]
          simp [cycU1, cycU2, p]
        simp only [B, hjeq, hieq, ↓reduceIte, lt_self_iff_false, ↓reduceDIte, add_zero]
        rw [hux, hvy, shBeforeC_nil_nil, rotLastL_snocL, hux1, huy, hcx_list]
  have hstep : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)),
      B i.val j.val + (-1 : ℂ) ^ (p + q + 2) • rotLastL (B i.val j.val) =
        ((if i.val = 0 then consL a₀ (shC xs (cycList (b₀ :: ys) j.val)) else 0) +
          (if hi : 0 < i.val then consL (xs[p - i.val]'(by omega)) (X (i.val - 1) j.val) else 0) +
          (if hj : 0 < j.val then
            (-1 : ℂ) ^ (p + 1) • consL (ys[q - j.val]'(by omega)) (Y i.val (j.val - 1)) else 0)) +
        (-1 : ℂ) ^ (p + q + 2) •
          ((if j.val = q then consL b₀ (shC (cycList (a₀ :: xs) i.val) ys) else 0) +
          (if hi : i.val < p then
            (-1 : ℂ) ^ (q + 1) • consL (xs[p - 1 - i.val]'(by omega)) (X i.val j.val) else 0) +
          (if hj : j.val < q then consL (ys[q - 1 - j.val]'(by omega)) (Y i.val j.val)
          else 0)) := fun i j => by rw [hrot_exp i j, hB_exp i j]
  simp only [hstep, smul_add, Finset.sum_add_distrib]
  have hSa0 : (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      s i.val j.val • if i.val = 0 then consL a₀ (shC xs (cycList (b₀ :: ys) j.val)) else 0) =
      -((-1 : ℂ) ^ p • shRawL (Finsupp.single (a₀ :: xs) 1) (BRawList (b₀ :: ys))) := by
    rw [Fin.sum_univ_succ]
    have hrest : (∑ i : Fin p, ∑ j : Fin (q + 1),
        s i.succ.val j.val •
          if i.succ.val = 0 then consL a₀ (shC xs (cycList (b₀ :: ys) j.val)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      simp
    rw [hrest, add_zero]
    simp only [BRawList, map_sum, map_smul, shRawL_single, one_mul, shRawList, add_zero,
      Finset.smul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [s, Fin.val_zero, mul_zero, pow_zero, mul_one, ↓reduceIte, smul_smul, ← neg_smul]
    congr 1
    rw [pow_succ, mul_neg_one, neg_mul]
  have hSb0 : (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      s i.val j.val • ((-1 : ℂ) ^ (p + q + 2) •
        if j.val = q then consL b₀ (shC (cycList (a₀ :: xs) i.val) ys) else 0)) =
      -shRawL (BRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) := by
    simp only [BRawList, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      shRawL_single, mul_one, shRawList, zero_add, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fin.sum_univ_castSucc]
    have hrest : (∑ j : Fin q, s i.val j.castSucc.val • ((-1 : ℂ) ^ (p + q + 2) •
        if j.castSucc.val = q then consL b₀ (shC (cycList (a₀ :: xs) i.val) ys) else 0)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      rw [if_neg (by simp; omega), smul_zero, smul_zero]
    rw [hrest, zero_add]
    simp only [s, Fin.val_last, ↓reduceIte, smul_smul, ← neg_smul]
    congr 1
    have hqq : (-1 : ℂ) ^ (q * q + q) = 1 := by
      have hev : Even (q * q + q) := by
        rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk]; exact ⟨2 * k * k + k, by ring⟩
        · rw [hk]; exact ⟨2 * k * k + 3 * k + 1, by ring⟩
      exact hev.neg_one_pow
    rw [← pow_add, ← pow_add, ← pow_add]
    have hexp : p + 1 + p * i.val + q * q + (p + q + 2) =
        (p * i.val + (q * q + q) + 2 * (p + 1)) + 1 := by omega
    rw [hexp, pow_succ, mul_neg_one, pow_add, pow_add, hqq, mul_one, pow_mul]
    norm_num
  have hSx : (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      s i.val j.val • if hi : 0 < i.val then
        consL (xs[p - i.val]'(by omega)) (X (i.val - 1) j.val) else 0) +
      (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      s i.val j.val • ((-1 : ℂ) ^ (p + q + 2) • if hi : i.val < p then
        (-1 : ℂ) ^ (q + 1) • consL (xs[p - 1 - i.val]'(by omega)) (X i.val j.val)
      else 0)) = 0 := by
    conv_lhs =>
      arg 1; rw [Fin.sum_univ_succ]
    conv_lhs =>
      arg 2; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, smul_zero, Finset.sum_const_zero,
      zero_add, Fin.val_last, add_zero, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel,
      Fin.val_castSucc, Fin.isLt]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    simp only [smul_smul]
    have hidx : p - (i.val + 1) = p - 1 - i.val := by omega
    simp only [hidx, ← add_smul]
    convert zero_smul ℂ _
    simp only [s, ← pow_add]
    have hpar : p + 1 + p * i.val + q * j.val + (p + q + 2 + (q + 1)) =
        (p + 1 + p * (i.val + 1) + q * j.val + 2 * (q + 1)) + 1 := by
      rw [mul_add, mul_one]; omega
    have h2 : (-1 : ℂ) ^ (2 * (q + 1)) = 1 := by rw [pow_mul]; norm_num
    rw [hpar, pow_succ, mul_neg_one]
    conv_lhs => arg 2; rw [pow_add, h2, mul_one]
    rw [add_neg_cancel]
  have hSy : (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      s i.val j.val • if hj : 0 < j.val then
        (-1 : ℂ) ^ (p + 1) • consL (ys[q - j.val]'(by omega)) (Y i.val (j.val - 1)) else 0) +
      (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      s i.val j.val • ((-1 : ℂ) ^ (p + q + 2) • if hj : j.val < q then
        consL (ys[q - 1 - j.val]'(by omega)) (Y i.val j.val) else 0)) = 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    conv_lhs =>
      arg 1; rw [Fin.sum_univ_succ]
    conv_lhs =>
      arg 2; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, smul_zero, zero_add,
      Fin.val_last, add_zero, Fin.val_succ, Nat.succ_pos, Nat.add_sub_cancel,
      Fin.val_castSucc, Fin.isLt]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro j _
    simp only [smul_smul]
    have hidx : q - (j.val + 1) = q - 1 - j.val := by omega
    simp only [hidx, ← add_smul]
    convert zero_smul ℂ _
    simp only [s, ← pow_add]
    have hpar : p + 1 + p * i.val + q * j.val + (p + q + 2) =
        (p + 1 + p * i.val + q * (j.val + 1) + (p + 1)) + 1 := by
      rw [mul_add, mul_one]; omega
    rw [hpar, pow_succ, mul_neg_one, add_neg_cancel]
  calc _ = ((∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
          s i.val j.val • ((-1 : ℂ) ^ (p + q + 2) •
            if j.val = q then consL b₀ (shC (cycList (a₀ :: xs) i.val) ys) else 0)) +
        (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
          s i.val j.val • if i.val = 0 then consL a₀ (shC xs (cycList (b₀ :: ys) j.val)) else 0)) +
        ((∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
          s i.val j.val • if hi : 0 < i.val then
            consL (xs[p - i.val]'(by omega)) (X (i.val - 1) j.val) else 0) +
        (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
          s i.val j.val • ((-1 : ℂ) ^ (p + q + 2) • if hi : i.val < p then
            (-1 : ℂ) ^ (q + 1) • consL (xs[p - 1 - i.val]'(by omega)) (X i.val j.val) else 0))) +
        ((∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
          s i.val j.val • if hj : 0 < j.val then
            (-1 : ℂ) ^ (p + 1) • consL (ys[q - j.val]'(by omega)) (Y i.val (j.val - 1)) else 0) +
        (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
          s i.val j.val • ((-1 : ℂ) ^ (p + q + 2) • if hj : j.val < q then
            consL (ys[q - 1 - j.val]'(by omega)) (Y i.val j.val) else 0))) := by abel
    _ = -shRawL (BRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) -
        (-1 : ℂ) ^ p • shRawL (Finsupp.single (a₀ :: xs) 1) (BRawList (b₀ :: ys)) := by
      rw [hSb0, hSa0, hSx, hSy, add_zero, add_zero, sub_eq_add_neg]

lemma cross_total_eq_BRawL_shRawList {G : Type} [AddCommMonoid G]
    (a₀ : G) (xs : List G) (b₀ : G) (ys : List G) :
    let p := xs.length
    let q := ys.length
    (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) •
      (-consL (0 : G)
        ((-1 : ℂ) ^ ((cycU1 xs i.val).length + (cycU1 ys j.val).length +
          (cycU2 xs i.val).length + (cycU1 ys j.val).length * ((cycU2 xs i.val).length + 1)) •
          appendMidL (a₀ + b₀) (shC (cycU1 xs i.val) (cycU1 ys j.val))
            (shC (cycU2 xs i.val) (cycU2 ys j.val))))) =
    BRawL (shRawList (a₀ :: xs) (b₀ :: ys)) := by
  intro p q
  -- Express RHS via splitPairL_shC!
  have hRHS : BRawL (shRawList (a₀ :: xs) (b₀ :: ys)) =
      ∑ k : Fin (p + q + 1),
        (-1 : ℂ) ^ ((p + q) * (p + q - k.val)) •
          mapPairToMid (a₀ + b₀) (splitPairL k.val (shC xs ys)) := by
    have hsum : shC xs ys = ∑ l ∈ (shC xs ys).support, Finsupp.single l (shC xs ys l) :=
      (Finsupp.sum_single _).symm
    rw [shRawList]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    have hlen : l.length = p + q := shC_support_length xs ys l hl
    simp only [consL_single, BRawL_single, BRawList, splitPairL_single, mapPairToMid_single,
      Finset.smul_sum, smul_smul]
    let e : Fin (p + q + 1) ≃ Fin (l.length + 1) :=
      (Fin.castOrderIso (by omega : p + q + 1 = l.length + 1)).toEquiv
    let rev : Fin (p + q + 1) ≃ Fin (p + q + 1) := Fin.revPerm
    rw [← Equiv.sum_comp (rev.trans e)]
    apply Finset.sum_congr rfl
    intro k _
    have hkval : ((rev.trans e) k).val = p + q - k.val := by
      simp [e, rev, Fin.revPerm, Fin.val_rev]
    simp only [hkval, hlen, mul_comm (shC xs ys l)]
    have hcyc : cycList ((a₀ + b₀) :: l) (p + q - k.val) =
        l.drop k.val ++ (a₀ + b₀) :: l.take k.val := by
      rw [cycList_eq_drop_append_take ((a₀ + b₀) :: l) (p + q - k.val) (by simp [hlen]; omega)]
      have hsub : ((a₀ + b₀) :: l).length - (p + q - k.val) = k.val + 1 := by simp [hlen]; omega
      rw [hsub, List.drop_succ_cons, List.take_succ_cons]
    rw [hcyc, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.smul_single, smul_eq_mul]
  rw [hRHS]
  have hRHS2 : (∑ k : Fin (p + q + 1),
      (-1 : ℂ) ^ ((p + q) * (p + q - k.val)) •
        mapPairToMid (a₀ + b₀) (splitPairL k.val (shC xs ys))) =
      ∑ k ∈ Finset.range (p + q + 1), ∑ i' ∈ Finset.range (p + 1),
        if i' ≤ k ∧ k - i' ≤ q then
          (-1 : ℂ) ^ ((p + q) * (p + q - k) + (p - i') * (k - i')) •
            consL (0 : G) (appendMidL (a₀ + b₀)
              (shC (xs.drop i') (ys.drop (k - i')))
              (shC (xs.take i') (ys.take (k - i'))))
        else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [splitPairL_shC k.val xs ys (by omega), map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i' _
    by_cases hc : i' ≤ k.val ∧ k.val - i' ≤ q
    · rw [if_pos hc, if_pos hc, map_smul, mapPairToMid_pairTens, smul_smul, ← pow_add]
    · rw [if_neg hc, if_neg hc, map_zero, smul_zero]
  rw [hRHS2]
  -- Swap sums on RHS to i' ∈ range(p+1) outer, k ∈ range(p+q+1) inner, then re-index!
  conv_rhs => rw [Finset.sum_comm]
  let revP : Fin (p + 1) ≃ Fin (p + 1) := Fin.revPerm
  conv_rhs => rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp revP]
  apply Finset.sum_congr rfl
  intro i _
  have hip : (revP i).val = p - i.val := by simp [revP, Fin.revPerm, Fin.val_rev]
  rw [hip]
  -- On RHS, filter to valid k and biject with j : Fin (q + 1) via k = (p - i) + (q - j)!
  have hinner : (∑ k ∈ Finset.range (p + q + 1),
      if p - i.val ≤ k ∧ k - (p - i.val) ≤ q then
        (-1 : ℂ) ^ ((p + q) * (p + q - k) + (p - (p - i.val)) * (k - (p - i.val))) •
          consL (0 : G) (appendMidL (a₀ + b₀)
            (shC (xs.drop (p - i.val)) (ys.drop (k - (p - i.val))))
            (shC (xs.take (p - i.val)) (ys.take (k - (p - i.val)))))
      else 0) =
      ∑ j : Fin (q + 1),
        (-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val)) •
          consL (0 : G) (appendMidL (a₀ + b₀)
            (shC (cycU1 xs i.val) (cycU1 ys j.val))
            (shC (cycU2 xs i.val) (cycU2 ys j.val))) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (j : Fin (q + 1)) _ => (p - i.val) + (q - j.val))
      ?_ ?_ ?_ ?_
    · intro j _
      rw [Finset.mem_filter, Finset.mem_range]
      omega
    · intro j₁ _ j₂ _ heq
      ext; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      refine ⟨⟨q - (k - (p - i.val)), by omega⟩, Finset.mem_univ _, ?_⟩
      dsimp only; omega
    · intro j _
      have h1 : p + q - (p - i.val + (q - j.val)) = i.val + j.val := by omega
      have h2 : p - (p - i.val) = i.val := by omega
      have h3 : p - i.val + (q - j.val) - (p - i.val) = q - j.val := by omega
      rw [h1, h2, h3]
      rfl
  rw [hinner]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_smul, ← neg_smul, smul_smul]
  congr 1
  rw [cycU1_length xs (by omega), cycU1_length ys (by omega), cycU2_length xs (by omega)]
  have hneg : ∀ (n : ℕ), -((-1 : ℂ) ^ n) = (-1 : ℂ) ^ (n + 1) := by
    intro n; rw [pow_succ, mul_neg_one]
  rw [← pow_add, ← pow_add, mul_neg, ← pow_add, hneg]
  have hev : Even ((p + 1 + p * i.val + q * j.val +
      (i.val + j.val + (p - i.val) + j.val * (p - i.val + 1)) + 1) +
      ((p + q) * (i.val + j.val) + i.val * (q - j.val))) := by
    have hp1 : i.val + (p - i.val) = p := by omega
    have hmul1 : i.val * (q - j.val) + i.val * j.val = i.val * q := by
      rw [← mul_add, Nat.sub_add_cancel (by omega)]
    have hmul2 : j.val * (p - i.val + 1) + j.val * i.val = j.val * (p + 1) := by
      rw [← mul_add]; congr 1; omega
    have hsum : (p + 1 + p * i.val + q * j.val +
        (i.val + j.val + (p - i.val) + j.val * (p - i.val + 1)) + 1) +
        ((p + q) * (i.val + j.val) + i.val * (q - j.val)) +
        2 * (i.val * j.val) =
        2 * (p + 1 + p * i.val + q * j.val + j.val + j.val * p + q * i.val) := by
      have : (p + q) * (i.val + j.val) = p * i.val + p * j.val + q * i.val + q * j.val := by ring
      have : j.val * (p + 1) = j.val * p + j.val := by ring
      have : i.val * j.val = j.val * i.val := mul_comm _ _
      have : i.val * q = q * i.val := mul_comm _ _
      have : p * j.val = j.val * p := mul_comm _ _
      omega
    have hev2 : Even (2 * (p + 1 + p * i.val + q * j.val + j.val + j.val * p + q * i.val)) :=
      ⟨p + 1 + p * i.val + q * j.val + j.val + j.val * p + q * i.val, by ring⟩
    rw [← hsum, Nat.even_add] at hev2
    exact hev2.mpr ⟨i.val * j.val, by ring⟩
  have h1 : (-1 : ℂ) ^ (p + 1 + p * i.val + q * j.val +
      (i.val + j.val + (p - i.val) + j.val * (p - i.val + 1)) + 1) *
      (-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val)) = 1 := by
    rw [← pow_add]
    exact hev.neg_one_pow
  have hsq : (-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val)) *
      (-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val)) = 1 := by
    rw [← pow_add, show ((p + q) * (i.val + j.val) + i.val * (q - j.val)) +
      ((p + q) * (i.val + j.val) + i.val * (q - j.val)) =
      2 * ((p + q) * (i.val + j.val) + i.val * (q - j.val)) by omega, pow_mul]
    norm_num
  calc (-1 : ℂ) ^ (p + 1 + p * i.val + q * j.val +
          (i.val + j.val + (p - i.val) + j.val * (p - i.val + 1)) + 1)
      = (-1 : ℂ) ^ (p + 1 + p * i.val + q * j.val +
          (i.val + j.val + (p - i.val) + j.val * (p - i.val + 1)) + 1) * 1 := (mul_one _).symm
    _ = (-1 : ℂ) ^ (p + 1 + p * i.val + q * j.val +
          (i.val + j.val + (p - i.val) + j.val * (p - i.val + 1)) + 1) *
        ((-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val)) *
          (-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val))) := by rw [hsq]
    _ = ((-1 : ℂ) ^ (p + 1 + p * i.val + q * j.val +
          (i.val + j.val + (p - i.val) + j.val * (p - i.val + 1)) + 1) *
        (-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val))) *
        (-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val)) := by rw [mul_assoc]
    _ = (-1 : ℂ) ^ ((p + q) * (i.val + j.val) + i.val * (q - j.val)) := by rw [h1, one_mul]

lemma bRawL_shPrimeRawList {G : Type} [AddCommMonoid G]
    (a₀ : G) (xs : List G) (b₀ : G) (ys : List G) :
    bRawL (shPrimeRawList (a₀ :: xs) (b₀ :: ys)) =
      BRawL (shRawList (a₀ :: xs) (b₀ :: ys)) -
        shRawL (BRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) -
        (-1 : ℂ) ^ xs.length • shRawL (Finsupp.single (a₀ :: xs) 1) (BRawList (b₀ :: ys)) +
        shPrimeRawL (bRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) +
        (-1 : ℂ) ^ xs.length •
          shPrimeRawL (Finsupp.single (a₀ :: xs) 1) (bRawList (b₀ :: ys)) := by
  set p := xs.length with hp_def
  set q := ys.length with hq_def
  simp only [shPrimeRawList, map_sum, map_smul]
  have hterm : ∀ (i : Fin (p + 1)) (j : Fin (q + 1)),
      bRawL (consL (0 : G) (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
        (cycU1 ys j.val) b₀ (cycU2 ys j.val))) =
      (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val) (cycU1 ys j.val) b₀ (cycU2 ys j.val) +
        (-1 : ℂ) ^ (p + q + 2) •
          rotLastL (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
            (cycU1 ys j.val) b₀ (cycU2 ys j.val))) +
      (-consL (0 : G) (uMerge (cycU1 xs i.val) a₀ (cycU2 xs i.val)
        (cycU1 ys j.val) b₀ (cycU2 ys j.val))) +
      (-((-1 : ℂ) ^ (p + 1) • consL (0 : G) (vMerge (cycU1 xs i.val) a₀ (cycU2 xs i.val)
        (cycU1 ys j.val) b₀ (cycU2 ys j.val)))) +
      (-consL (0 : G)
        ((-1 : ℂ) ^ ((cycU1 xs i.val).length + (cycU1 ys j.val).length +
          (cycU2 xs i.val).length + (cycU1 ys j.val).length * ((cycU2 xs i.val).length + 1)) •
          appendMidL (a₀ + b₀) (shC (cycU1 xs i.val) (cycU1 ys j.val))
            (shC (cycU2 xs i.val) (cycU2 ys j.val)))) := by
    intro i j
    have hlen : ∀ l ∈ (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
        (cycU1 ys j.val) b₀ (cycU2 ys j.val)).support, l.length = p + q + 2 := by
      intro l hl
      have := shBeforeC_support_length _ _ _ _ _ _ l hl
      rw [cycU1_length xs (by omega), cycU2_length xs (by omega),
          cycU1_length ys (by omega), cycU2_length ys (by omega)] at this
      omega
    have hne := shBeforeC_support_nonempty (cycU1 xs i.val) a₀ (cycU2 xs i.val)
      (cycU1 ys j.val) b₀ (cycU2 ys j.val)
    have hrot_ne : ∀ l ∈ (rotLastL (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
        (cycU1 ys j.val) b₀ (cycU2 ys j.val))).support, l ≠ [] := by
      classical
      intro l hl hnil
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
      have h1 := rotLastList_length l'
      have h2 := hlen l' hl'
      rw [hnil, List.length_nil] at h1
      omega
    rw [bRawL_consL (0 : G) hne hlen, mulHeadL_zero_of_nonempty hne,
      mulHeadL_zero_of_nonempty hrot_ne, dInnerL_shBeforeC]
    have hulen : (cycU1 xs i.val).length + (cycU2 xs i.val).length + 1 = p + 1 := by
      rw [cycU1_length xs (by omega), cycU2_length xs (by omega)]; omega
    rw [hulen, map_add, map_add, map_smul]
    abel
  have hterm_sum : (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) •
        bRawL (consL (0 : G) (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
          (cycU1 ys j.val) b₀ (cycU2 ys j.val)))) =
      (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) •
          (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val) (cycU1 ys j.val) b₀ (cycU2 ys j.val) +
            (-1 : ℂ) ^ (p + q + 2) •
              rotLastL (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
                (cycU1 ys j.val) b₀ (cycU2 ys j.val)))) +
      (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) •
          (-consL (0 : G) (uMerge (cycU1 xs i.val) a₀ (cycU2 xs i.val)
            (cycU1 ys j.val) b₀ (cycU2 ys j.val)))) +
      (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) •
          (-((-1 : ℂ) ^ (p + 1) • consL (0 : G) (vMerge (cycU1 xs i.val) a₀ (cycU2 xs i.val)
            (cycU1 ys j.val) b₀ (cycU2 ys j.val))))) +
      (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
        ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) •
          (-consL (0 : G)
            ((-1 : ℂ) ^ ((cycU1 xs i.val).length + (cycU1 ys j.val).length +
              (cycU2 xs i.val).length + (cycU1 ys j.val).length * ((cycU2 xs i.val).length + 1)) •
              appendMidL (a₀ + b₀) (shC (cycU1 xs i.val) (cycU1 ys j.val))
                (shC (cycU2 xs i.val) (cycU2 ys j.val))))) := by
    simp only [← Finset.sum_add_distrib, ← smul_add]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [hterm i j]
  rw [hterm_sum]
  -- Evaluate the 4 pieces!
  have h1 := non0_telescoping a₀ xs b₀ ys
  dsimp only at h1
  have h4 := cross_total_eq_BRawL_shRawList a₀ xs b₀ ys
  dsimp only at h4
  -- Piece 2: uMerge sum via sum_cyc_merge!
  have h2 : (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) •
        (-consL (0 : G) (uMerge (cycU1 xs i.val) a₀ (cycU2 xs i.val)
          (cycU1 ys j.val) b₀ (cycU2 ys j.val)))) =
      shPrimeRawL (bRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) := by
    rw [Finset.sum_comm]
    have hsum_b : bRawList (a₀ :: xs) =
        ∑ l ∈ (bRawList (a₀ :: xs)).support, Finsupp.single l (bRawList (a₀ :: xs) l) :=
      (Finsupp.sum_single _).symm
    have hRHS_u : shPrimeRawL (bRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) =
        ∑ j : Fin (q + 1), ((-1 : ℂ) ^ p * (-1 : ℂ) ^ (q * j.val)) •
          Finsupp.linearCombination ℂ
            (fun l => match l with
              | [] => 0
              | c :: cs => ∑ i' : Fin (cs.length + 1), (-1 : ℂ) ^ (cs.length * i'.val) •
                  consL (0 : G) (shBeforeC (cycU1 cs i'.val) c (cycU2 cs i'.val)
                    (cycU1 ys j.val) b₀ (cycU2 ys j.val)))
            (bRawList (a₀ :: xs)) := by
      conv_lhs => rw [hsum_b]
      conv_rhs =>
        arg 2; ext j; rw [hsum_b]
      simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      obtain ⟨hp1, hllen⟩ := bRawList_support_length a₀ xs l hl
      cases l with
      | nil => simp at hllen; omega
      | cons c cs =>
          have hcslen : cs.length + 1 = p := by simp at hllen; omega
          simp only [shPrimeRawL_single, mul_one, shPrimeRawList, Finsupp.linearCombination_single,
            Finset.smul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro i' _
          simp only [smul_smul, hcslen]
          congr 1; ring
    rw [hRHS_u]
    apply Finset.sum_congr rfl
    intro j _
    let F : List G → G → List G → Chain G := fun u₁ c u₂ =>
      consL (0 : G) (shBeforeC u₁ c u₂ (cycU1 ys j.val) b₀ (cycU2 ys j.val))
    rw [← sum_cyc_merge F a₀ xs, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hF_uM : consL (0 : G) (uMerge (cycU1 xs i.val) a₀ (cycU2 xs i.val)
        (cycU1 ys j.val) b₀ (cycU2 ys j.val)) =
        Finsupp.linearCombination ℂ (fun u₁ => F u₁ a₀ (cycU2 xs i.val))
          (dInner (cycU1 xs i.val)) +
        (match (cycU1 xs i.val).reverse with
         | [] => 0
         | w :: ws => (-1 : ℂ) ^ ws.length • F ws.reverse (w + a₀) (cycU2 xs i.val)) +
        (match cycU2 xs i.val with
         | [] => 0
         | z :: zs => (-1 : ℂ) ^ i.val • F (cycU1 xs i.val) (a₀ + z) zs) +
        (-1 : ℂ) ^ (i.val + 1) •
          Finsupp.linearCombination ℂ (fun u₂ => F (cycU1 xs i.val) a₀ u₂)
            (dInner (cycU2 xs i.val)) := by
      unfold uMerge
      have hilen : (cycU1 xs i.val).length = i.val := cycU1_length xs (by omega)
      simp only [map_add, map_smul, hilen]
      have hl1 : consL (0 : G) (shBeforeU1 a₀ (cycU2 xs i.val) (cycU1 ys j.val) b₀
          (cycU2 ys j.val) (dInner (cycU1 xs i.val))) =
          Finsupp.linearCombination ℂ (fun u₁ => F u₁ a₀ (cycU2 xs i.val))
            (dInner (cycU1 xs i.val)) := by
        induction (dInner (cycU1 xs i.val)) using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | single l r => simp [F, shBeforeU1]
      have hl2 : consL (0 : G) (shBeforeU2 (cycU1 xs i.val) a₀ (cycU1 ys j.val) b₀
          (cycU2 ys j.val) (dInner (cycU2 xs i.val))) =
          Finsupp.linearCombination ℂ (fun u₂ => F (cycU1 xs i.val) a₀ u₂)
            (dInner (cycU2 xs i.val)) := by
        induction (dInner (cycU2 xs i.val)) using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | single l r => simp [F, shBeforeU2]
      have hm1 : consL (0 : G) (match (cycU1 xs i.val).reverse with
          | [] => 0
          | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC ws.reverse (w + a₀) (cycU2 xs i.val)
              (cycU1 ys j.val) b₀ (cycU2 ys j.val)) =
          match (cycU1 xs i.val).reverse with
          | [] => 0
          | w :: ws => (-1 : ℂ) ^ ws.length • F ws.reverse (w + a₀) (cycU2 xs i.val) := by
        cases (cycU1 xs i.val).reverse <;> simp [F]
      rw [hl1, hl2, hm1]
      cases cycU2 xs i.val <;> simp [F]
    rw [hF_uM, smul_neg, ← neg_smul, smul_smul]
    congr 1
    rw [pow_succ, mul_neg_one]; ring
  -- Piece 3: vMerge sum via sum_cyc_merge!
  have h3 : (∑ i : Fin (p + 1), ∑ j : Fin (q + 1),
      ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) •
        (-((-1 : ℂ) ^ (p + 1) • consL (0 : G) (vMerge (cycU1 xs i.val) a₀ (cycU2 xs i.val)
          (cycU1 ys j.val) b₀ (cycU2 ys j.val))))) =
      (-1 : ℂ) ^ p • shPrimeRawL (Finsupp.single (a₀ :: xs) 1) (bRawList (b₀ :: ys)) := by
    have hsum_b : bRawList (b₀ :: ys) =
        ∑ l ∈ (bRawList (b₀ :: ys)).support, Finsupp.single l (bRawList (b₀ :: ys) l) :=
      (Finsupp.sum_single _).symm
    have hRHS_v : (-1 : ℂ) ^ p •
          shPrimeRawL (Finsupp.single (a₀ :: xs) 1) (bRawList (b₀ :: ys)) =
        ∑ i : Fin (p + 1), (-((-1 : ℂ) ^ (p * i.val))) •
          Finsupp.linearCombination ℂ
            (fun l => match l with
              | [] => 0
              | d :: ds => ∑ j' : Fin (ds.length + 1), (-1 : ℂ) ^ (ds.length * j'.val) •
                  consL (0 : G) (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
                    (cycU1 ds j'.val) d (cycU2 ds j'.val)))
            (bRawList (b₀ :: ys)) := by
      conv_lhs => rw [hsum_b]
      conv_rhs =>
        arg 2; ext i; rw [hsum_b]
      simp only [map_sum, Finset.smul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l hl
      obtain ⟨_, hllen⟩ := bRawList_support_length b₀ ys l hl
      cases l with
      | nil => simp at hllen; omega
      | cons d ds =>
          simp only [shPrimeRawL_single, one_mul, shPrimeRawList, Finsupp.linearCombination_single,
            Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j' _
          simp only [smul_smul]
          congr 1
          have hsq : (-1 : ℂ) ^ p * (-1 : ℂ) ^ (p + 1) = -1 := by
            rw [pow_succ, mul_neg_one, mul_neg, ← pow_add,
              show p + p = 2 * p by omega, pow_mul]; norm_num
          calc (-1 : ℂ) ^ p * (bRawList (b₀ :: ys) (d :: ds) *
                ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (ds.length * j'.val)))
              = ((-1 : ℂ) ^ p * (-1 : ℂ) ^ (p + 1)) *
                (bRawList (b₀ :: ys) (d :: ds) * (-1 : ℂ) ^ (p * i.val) *
                  (-1 : ℂ) ^ (ds.length * j'.val)) := by ring
            _ = -(-1 : ℂ) ^ (p * i.val) *
                (bRawList (b₀ :: ys) (d :: ds) * (-1 : ℂ) ^ (ds.length * j'.val)) := by
              rw [hsq]; ring
    rw [hRHS_v]
    apply Finset.sum_congr rfl
    intro i _
    let F : List G → G → List G → Chain G := fun v₁ d v₂ =>
      consL (0 : G) (shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val) v₁ d v₂)
    rw [← sum_cyc_merge F b₀ ys, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hF_vM : consL (0 : G) (vMerge (cycU1 xs i.val) a₀ (cycU2 xs i.val)
        (cycU1 ys j.val) b₀ (cycU2 ys j.val)) =
        Finsupp.linearCombination ℂ (fun v₁ => F v₁ b₀ (cycU2 ys j.val))
          (dInner (cycU1 ys j.val)) +
        (match (cycU1 ys j.val).reverse with
         | [] => 0
         | w :: ws => (-1 : ℂ) ^ ws.length • F ws.reverse (w + b₀) (cycU2 ys j.val)) +
        (match cycU2 ys j.val with
         | [] => 0
         | z :: zs => (-1 : ℂ) ^ j.val • F (cycU1 ys j.val) (b₀ + z) zs) +
        (-1 : ℂ) ^ (j.val + 1) •
          Finsupp.linearCombination ℂ (fun v₂ => F (cycU1 ys j.val) b₀ v₂)
            (dInner (cycU2 ys j.val)) := by
      unfold vMerge
      have hjlen : (cycU1 ys j.val).length = j.val := cycU1_length ys (by omega)
      simp only [map_add, map_smul, hjlen]
      have hl1 : consL (0 : G) (shBeforeV1 (cycU1 xs i.val) a₀ (cycU2 xs i.val) b₀
          (cycU2 ys j.val) (dInner (cycU1 ys j.val))) =
          Finsupp.linearCombination ℂ (fun v₁ => F v₁ b₀ (cycU2 ys j.val))
            (dInner (cycU1 ys j.val)) := by
        induction (dInner (cycU1 ys j.val)) using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | single l r => simp [F, shBeforeV1]
      have hl2 : consL (0 : G) (shBeforeV2 (cycU1 xs i.val) a₀ (cycU2 xs i.val)
          (cycU1 ys j.val) b₀ (dInner (cycU2 ys j.val))) =
          Finsupp.linearCombination ℂ (fun v₂ => F (cycU1 ys j.val) b₀ v₂)
            (dInner (cycU2 ys j.val)) := by
        induction (dInner (cycU2 ys j.val)) using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
        | single l r => simp [F, shBeforeV2]
      have hm1 : consL (0 : G) (match (cycU1 ys j.val).reverse with
          | [] => 0
          | w :: ws => (-1 : ℂ) ^ ws.length • shBeforeC (cycU1 xs i.val) a₀ (cycU2 xs i.val)
              ws.reverse (w + b₀) (cycU2 ys j.val)) =
          match (cycU1 ys j.val).reverse with
          | [] => 0
          | w :: ws => (-1 : ℂ) ^ ws.length • F ws.reverse (w + b₀) (cycU2 ys j.val) := by
        cases (cycU1 ys j.val).reverse <;> simp [F]
      rw [hl1, hl2, hm1]
      cases cycU2 ys j.val <;> simp [F]
    rw [hF_vM, smul_neg, ← neg_smul, smul_smul, smul_smul]
    congr 1
    have hsq : (-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p + 1) = 1 := by
      rw [← pow_add, show p + 1 + (p + 1) = 2 * (p + 1) by omega, pow_mul]; norm_num
    calc -((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val)) *
            (-1 : ℂ) ^ (p + 1)
        = -(((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (p + 1)) *
            ((-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val))) := by ring
      _ = -(-1 : ℂ) ^ (p * i.val) * (-1 : ℂ) ^ (q * j.val) := by rw [hsq]; ring
  rw [h1, h2, h3, h4]
  abel

lemma bRawL_shRawL {G : Type} [AddCommMonoid G] {p : ℕ} {c₁ c₂ : Chain G}
    (hc₁ : ∀ l ∈ c₁.support, l.length = p + 1)
    (hc₂ : ∀ l ∈ c₂.support, l ≠ []) :
    bRawL (shRawL c₁ c₂) =
      shRawL (bRawL c₁) c₂ + (-1 : ℂ) ^ p • shRawL c₁ (bRawL c₂) := by
  have h1 : c₁ = ∑ a ∈ c₁.support, Finsupp.single a (c₁ a) := (Finsupp.sum_single c₁).symm
  have h2 : c₂ = ∑ b ∈ c₂.support, Finsupp.single b (c₂ b) := (Finsupp.sum_single c₂).symm
  conv_lhs => rw [h1, h2]
  conv_rhs => rw [h1, h2]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro b hb
  apply Finset.sum_congr rfl; intro a ha
  have hlena := hc₁ a ha
  have hneb := hc₂ b hb
  cases a with
  | nil => simp at hlena
  | cons a₀ xs =>
      cases b with
      | nil => exact (hneb rfl).elim
      | cons b₀ ys =>
          have hxs : xs.length = p := by simp at hlena; omega
          simp only [shRawL_single, map_smul, bRawL_shRawList, bRawL_single, LinearMap.smul_apply,
            hxs, smul_add, smul_smul]
          have hL : shRawL (bRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) (c₂ (b₀ :: ys))) =
              c₂ (b₀ :: ys) • shRawL (bRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) := by
            rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
          have hR : shRawL (Finsupp.single (a₀ :: xs) (c₁ (a₀ :: xs))) (bRawList (b₀ :: ys)) =
              c₁ (a₀ :: xs) • shRawL (Finsupp.single (a₀ :: xs) 1) (bRawList (b₀ :: ys)) := by
            rw [← LinearMap.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [hL, hR, smul_smul, smul_smul]
          congr 1
          congr 1; ring

lemma bRawL_shPrimeRawL {G : Type} [AddCommMonoid G] {p : ℕ} {c₁ c₂ : Chain G}
    (hc₁ : ∀ l ∈ c₁.support, l.length = p + 1)
    (hc₂ : ∀ l ∈ c₂.support, l ≠ []) :
    bRawL (shPrimeRawL c₁ c₂) =
      BRawL (shRawL c₁ c₂) - shRawL (BRawL c₁) c₂ - (-1 : ℂ) ^ p • shRawL c₁ (BRawL c₂) +
        shPrimeRawL (bRawL c₁) c₂ + (-1 : ℂ) ^ p • shPrimeRawL c₁ (bRawL c₂) := by
  have h1 : c₁ = ∑ a ∈ c₁.support, Finsupp.single a (c₁ a) := (Finsupp.sum_single c₁).symm
  have h2 : c₂ = ∑ b ∈ c₂.support, Finsupp.single b (c₂ b) := (Finsupp.sum_single c₂).symm
  conv_lhs => rw [h1, h2]
  conv_rhs => rw [h1, h2]
  simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b hb
  apply Finset.sum_congr rfl; intro a ha
  have hlena := hc₁ a ha
  have hneb := hc₂ b hb
  cases a with
  | nil => simp at hlena
  | cons a₀ xs =>
      cases b with
      | nil => exact (hneb rfl).elim
      | cons b₀ ys =>
          have hxs : xs.length = p := by simp at hlena; omega
          simp only [shPrimeRawL_single, shRawL_single, map_smul, bRawL_shPrimeRawList,
            BRawL_single, bRawL_single, LinearMap.smul_apply, hxs, smul_add, smul_sub, smul_smul]
          have h1L : shRawL (BRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) (c₂ (b₀ :: ys))) =
              c₂ (b₀ :: ys) • shRawL (BRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) := by
            rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
          have h1R : shRawL (Finsupp.single (a₀ :: xs) (c₁ (a₀ :: xs))) (BRawList (b₀ :: ys)) =
              c₁ (a₀ :: xs) • shRawL (Finsupp.single (a₀ :: xs) 1) (BRawList (b₀ :: ys)) := by
            rw [← LinearMap.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
          have h2L : shPrimeRawL (bRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) (c₂ (b₀ :: ys))) =
              c₂ (b₀ :: ys) • shPrimeRawL (bRawList (a₀ :: xs)) (Finsupp.single (b₀ :: ys) 1) := by
            rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
          have h2R : shPrimeRawL (Finsupp.single (a₀ :: xs) (c₁ (a₀ :: xs))) (bRawList (b₀ :: ys)) =
              c₁ (a₀ :: xs) • shPrimeRawL (Finsupp.single (a₀ :: xs) 1) (bRawList (b₀ :: ys)) := by
            rw [← LinearMap.smul_apply, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [h1L, h1R, h2L, h2R]
          simp only [smul_smul]
          have hc2 : c₁ (a₀ :: xs) * c₂ (b₀ :: ys) * (-1 : ℂ) ^ p =
              (-1 : ℂ) ^ p * c₂ (b₀ :: ys) * c₁ (a₀ :: xs) := by ring
          rw [hc2]


/-! ### Piece A: `degenChain` Preservation, `cpProd`, `Z`, and Determinant Induction -/

lemma hasZeroTail_of_mem_zero {G : Type} [Zero G] (a : G) {xs : List G} (h : (0 : G) ∈ xs) :
    hasZeroTail (a :: xs) := h

lemma mapDomain_mem_degen {G : Type} [Zero G] (f : List G → List G)
    (hf : ∀ l, hasZeroTail (f l)) (c : Chain G) :
    Finsupp.lmapDomain ℂ ℂ f c ∈ degenChain G := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single l r =>
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      exact single_mem_degenChain (hf l) r

lemma snocL_zero_consL_mem_degen {G : Type} [Zero G] (a : G) (c : Chain G) :
    consL a (snocL (0 : G) c) ∈ degenChain G := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  | single l r =>
      simp only [snocL_single, consL_single]
      exact single_mem_degenChain (by simp [hasZeroTail]) r

lemma mem_degenChain_of_support {G : Type} [Zero G] {c : Chain G}
    (hc : ∀ l ∈ c.support, hasZeroTail l) : c ∈ degenChain G := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun l hl => single_mem_degenChain (hc l hl) (c l)

lemma bRawList_mem_degen {G : Type} [AddCommMonoid G] {l : List G} (hl : hasZeroTail l) :
    bRawList l ∈ degenChain G := by
  cases l with
  | nil => exact hl.elim
  | cons a xs =>
      simp only [hasZeroTail] at hl
      rcases List.append_of_mem hl with ⟨l₁, l₂, rfl⟩
      cases l₁ with
      | nil =>
          simp only [List.nil_append]
          cases l₂ with
          | nil =>
              simp [bRawList, rotLastList, dInner]
          | cons x xs' =>
              obtain ⟨xs_i, x_l, hxs_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil x xs')
              have hrot : rotLastList ((0 : G) :: x :: xs') = x_l :: (0 : G) :: xs_i := by
                have : (0 : G) :: x :: xs' = ((0 : G) :: xs_i) ++ [x_l] := by simp [hxs_eq]
                rw [this, rotLastList_append_singleton]
              simp only [bRawList, mulHeadL_single_cons, add_zero, dInner, zero_add, map_sub,
                consL_single, rotLastL_single, hrot]
              have hcancel : Finsupp.single (a :: x :: xs') (1 : ℂ) -
                  (Finsupp.single (a :: x :: xs') 1 - consL a (consL (0 : G) (dInner (x :: xs')))) +
                  (-1 : ℂ) ^ ((0 : G) :: x :: xs').length •
                    Finsupp.single ((a + x_l) :: (0 : G) :: xs_i) 1 =
                  consL a (consL (0 : G) (dInner (x :: xs'))) +
                  (-1 : ℂ) ^ ((0 : G) :: x :: xs').length •
                    Finsupp.single ((a + x_l) :: (0 : G) :: xs_i) 1 := by abel
              rw [hcancel]
              apply Submodule.add_mem
              · have hcomp : consL a (consL (0 : G) (dInner (x :: xs'))) =
                    Finsupp.lmapDomain ℂ ℂ (fun t => a :: (0 : G) :: t) (dInner (x :: xs')) := by
                  induction (dInner (x :: xs')) using Finsupp.induction_linear with
                  | zero => simp
                  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
                  | single t r => simp [Finsupp.lmapDomain_apply]
                rw [hcomp]
                exact mapDomain_mem_degen _ (fun _ => by simp [hasZeroTail]) _
              · exact Submodule.smul_mem _ _ (single_mem_degenChain (by simp [hasZeroTail]) 1)
      | cons y l₁' =>
          cases l₂ with
          | nil =>
              have hrot : rotLastList ((y :: l₁') ++ [0]) = (0 : G) :: y :: l₁' :=
                rotLastList_append_singleton (y :: l₁') 0
              obtain ⟨li, w, hli_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil y l₁')
              have hrev : (y :: l₁').reverse = w :: li.reverse := by
                rw [hli_eq, List.reverse_append]; simp
              have hlen_li : li.length + 1 = (y :: l₁').length := by
                have := congrArg List.length hli_eq
                simp only [List.length_append, List.length_singleton] at this
                exact this.symm
              have hcons_eq : a :: (y :: l₁' ++ [(0 : G)]) = a :: y :: (l₁' ++ [(0 : G)]) := rfl
              rw [hcons_eq, bRawList.eq_3 a _ (List.cons_ne_nil _ _)]
              have hback : y :: (l₁' ++ [(0 : G)]) = (y :: l₁') ++ [(0 : G)] := rfl
              rw [hback]
              simp only [rotLastL_single, hrot, mulHeadL_single_cons, add_zero,
                dInner_append_singleton, hrev, List.reverse_reverse, List.length_reverse,
                map_add, map_smul, consL_single, ← hli_eq]
              have hsign : (-1 : ℂ) ^ ((y :: l₁' ++ [(0 : G)]).length) = (-1 : ℂ) ^ li.length := by
                simp only [List.length_append, List.length_singleton, ← hlen_li, pow_succ]; ring
              rw [hsign, List.cons_append, mulHeadL_single_cons]
              have hcancel : Finsupp.single ((a + y) :: (l₁' ++ [(0 : G)])) (1 : ℂ) -
                  (consL a (snocL (0 : G) (dInner (y :: l₁'))) +
                    (-1 : ℂ) ^ li.length • Finsupp.single (a :: y :: l₁') 1) +
                  (-1 : ℂ) ^ li.length • Finsupp.single (a :: y :: l₁') 1 =
                  Finsupp.single ((a + y) :: (l₁' ++ [(0 : G)])) 1 -
                    consL a (snocL (0 : G) (dInner (y :: l₁'))) := by abel
              rw [hcancel]
              exact Submodule.sub_mem _ (single_mem_degenChain (by simp [hasZeroTail]) 1)
                (snocL_zero_consL_mem_degen a _)
          | cons z zs =>
              obtain ⟨l₂i, wl, hl₂_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil z zs)
              have hrot : rotLastList ((y :: l₁') ++ (0 : G) :: z :: zs) =
                  wl :: ((y :: l₁') ++ (0 : G) :: l₂i) := by
                have : (y :: l₁') ++ (0 : G) :: z :: zs =
                    ((y :: l₁') ++ (0 : G) :: l₂i) ++ [wl] := by
                  rw [hl₂_eq]; simp [List.append_assoc]
                rw [this, rotLastList_append_singleton]
              obtain ⟨li, w, hli_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil y l₁')
              have hrev : (y :: l₁').reverse = w :: li.reverse := by
                rw [hli_eq, List.reverse_append]; simp
              have hlen_li : li.length + 1 = (y :: l₁').length := by
                have := congrArg List.length hli_eq
                simp only [List.length_append, List.length_singleton] at this
                exact this.symm
              have hcons_eq : a :: (y :: l₁' ++ (0 : G) :: z :: zs) =
                  a :: y :: (l₁' ++ (0 : G) :: z :: zs) := rfl
              rw [hcons_eq, bRawList.eq_3 a _ (List.cons_ne_nil _ _)]
              have hback : y :: (l₁' ++ (0 : G) :: z :: zs) = (y :: l₁') ++ (0 : G) :: z :: zs :=
                rfl
              rw [hback]
              simp only [rotLastL_single, hrot, mulHeadL_single_cons,
                dInner_append (y :: l₁') ((0 : G) :: z :: zs), hrev, List.reverse_reverse,
                List.length_reverse, add_zero, dInner, zero_add, map_add, map_sub, map_smul,
                Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, consL_single]
              have hcat1 : li ++ w :: z :: zs = (y :: l₁') ++ z :: zs := by
                rw [hli_eq, List.append_assoc]; rfl
              rw [hcat1]
              have hsign : (-1 : ℂ) ^ (y :: l₁').length = -(-1 : ℂ) ^ li.length := by
                rw [← hlen_li, pow_succ]; ring
              rw [hsign, neg_smul, smul_sub]
              have h1 : Finsupp.single ((a + y) :: (l₁' ++ (0 : G) :: z :: zs)) (1 : ℂ) ∈
                  degenChain G :=
                single_mem_degenChain (by simp [hasZeroTail]) 1
              have h2 : Finsupp.single ((a + wl) :: (y :: l₁' ++ (0 : G) :: l₂i)) (1 : ℂ) ∈
                  degenChain G :=
                single_mem_degenChain (by simp [hasZeroTail]) 1
              have h3 : consL a (Finsupp.lmapDomain ℂ ℂ (· ++ (0 : G) :: z :: zs)
                  (dInner (y :: l₁'))) ∈ degenChain G := by
                have hc : consL a (Finsupp.lmapDomain ℂ ℂ (· ++ (0 : G) :: z :: zs)
                    (dInner (y :: l₁'))) =
                    Finsupp.lmapDomain ℂ ℂ (fun t => a :: (t ++ (0 : G) :: z :: zs))
                      (dInner (y :: l₁')) := by
                  induction (dInner (y :: l₁')) using Finsupp.induction_linear with
                  | zero => simp
                  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
                  | single t r => simp [Finsupp.lmapDomain_apply]
                rw [hc]
                exact mapDomain_mem_degen _ (fun _ => by simp [hasZeroTail]) _
              have h4 : consL a (Finsupp.lmapDomain ℂ ℂ ((y :: l₁') ++ ·)
                  (consL (0 : G) (dInner (z :: zs)))) ∈ degenChain G := by
                have hc : consL a (Finsupp.lmapDomain ℂ ℂ ((y :: l₁') ++ ·)
                    (consL (0 : G) (dInner (z :: zs)))) =
                    Finsupp.lmapDomain ℂ ℂ (fun t => a :: ((y :: l₁') ++ (0 : G) :: t))
                      (dInner (z :: zs)) := by
                  induction (dInner (z :: zs)) using Finsupp.induction_linear with
                  | zero => simp
                  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
                  | single t r => simp [Finsupp.lmapDomain_apply]
                rw [hc]
                exact mapDomain_mem_degen _ (fun _ => by simp [hasZeroTail]) _
              have hcancel : ∀ (T1 T2 T3 T4 X : Chain G) (c : ℂ),
                  T1 - (T3 + X + -(X - T4)) + c • T2 = T1 - T3 - T4 + c • T2 := by
                intro T1 T2 T3 T4 X c; abel
              rw [List.cons_append, mulHeadL_single_cons, hcancel]
              exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h1 h3)
                (Submodule.smul_mem _ _ h4)) (Submodule.smul_mem _ _ h2)

lemma bRawL_mem_degen {G : Type} [AddCommMonoid G] {c : Chain G} (hc : c ∈ degenChain G) :
    bRawL c ∈ degenChain G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨l, hl, rfl⟩; rw [bRawL_single, one_smul]; exact bRawList_mem_degen hl
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma mem_cycList_iff {G : Type} (l : List G) (i : ℕ) (hi : i ≤ l.length) (x : G) :
    x ∈ cycList l i ↔ x ∈ l := by
  rw [cycList_eq_drop_append_take l i hi, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    have hcat : l.take (l.length - i) ++ l.drop (l.length - i) = l := List.take_append_drop _ _
    rw [← hcat, List.mem_append] at h
    exact h.symm

lemma BRawList_mem_degen_of_mem_zero {G : Type} [Zero G] {l : List G} (h0 : (0 : G) ∈ l) :
    BRawList l ∈ degenChain G := by
  cases l with
  | nil => simp [BRawList]
  | cons a xs =>
      unfold BRawList
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
      apply single_mem_degenChain
      simp only [hasZeroTail]
      exact (mem_cycList_iff (a :: xs) i.val (by simp) 0).mpr h0

lemma BRawL_mem_degen {G : Type} [Zero G] {c : Chain G} (hc : c ∈ degenChain G) :
    BRawL c ∈ degenChain G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨l, hl, rfl⟩
    rw [BRawL_single, one_smul]
    apply BRawList_mem_degen_of_mem_zero
    cases l with
    | nil => exact hl.elim
    | cons a xs => exact List.mem_cons_of_mem a hl
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma shC_support_mem_iff {G : Type} :
    ∀ (xs ys l : List G), l ∈ (shC xs ys).support → ∀ v : G, v ∈ l → v ∈ xs ∨ v ∈ ys
  | [], ys, l, hl, v, hv => by
      classical
      rw [shC_nil_left, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : ys = l
      · subst h; exact Or.inr hv
      · simp [h] at hl
  | x :: xs, [], l, hl, v, hv => by
      classical
      rw [shC_nil_right, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : x :: xs = l
      · subst h; exact Or.inl hv
      · simp [h] at hl
  | x :: xs, y :: ys, l, hl, v, hv => by
      classical
      rw [shC.eq_3] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inl List.mem_cons_self
        · rcases shC_support_mem_iff xs (y :: ys) l' hl' v hv' with h | h
          · exact Or.inl (List.mem_cons_of_mem x h)
          · exact Or.inr h
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inr List.mem_cons_self
        · rcases shC_support_mem_iff (x :: xs) ys l' hl' v hv' with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem y h)

lemma shC_support_contains {G : Type} :
    ∀ (xs ys l : List G), l ∈ (shC xs ys).support → ∀ v : G, (v ∈ xs ∨ v ∈ ys) → v ∈ l
  | [], ys, l, hl, v, hv => by
      classical
      rw [shC_nil_left, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : ys = l
      · subst h
        rcases hv with h1 | h2
        · simp at h1
        · exact h2
      · simp [h] at hl
  | x :: xs, [], l, hl, v, hv => by
      classical
      rw [shC_nil_right, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : x :: xs = l
      · subst h
        rcases hv with h1 | h2
        · exact h1
        · simp at h2
      · simp [h] at hl
  | x :: xs, y :: ys, l, hl, v, hv => by
      classical
      rw [shC.eq_3] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        rcases hv with h | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (shC_support_contains xs (y :: ys) l' hl' v (Or.inl h'))
        · exact List.mem_cons_of_mem x (shC_support_contains xs (y :: ys) l' hl' v (Or.inr h))
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        rcases hv with h | h
        · exact List.mem_cons_of_mem y (shC_support_contains (x :: xs) ys l' hl' v (Or.inl h))
        · rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem y (shC_support_contains (x :: xs) ys l' hl' v (Or.inr h'))

lemma shBeforeC_support_contains {G : Type} :
    ∀ (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ l : List G),
      l ∈ (shBeforeC u₁ a₀ u₂ v₁ b₀ v₂).support →
      ∀ g : G, (g ∈ u₁ ∨ g = a₀ ∨ g ∈ u₂ ∨ g ∈ v₁ ∨ g = b₀ ∨ g ∈ v₂) → g ∈ l
  | [], a₀, u₂, [], b₀, v₂, l, hl, g, hg => by
      classical
      rw [shBeforeC.eq_1] at hl
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
      rcases hg with h | rfl | h | h | rfl | h
      · simp at h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a₀ (shC_support_contains u₂ (b₀ :: v₂) l' hl' g (Or.inl h))
      · simp at h
      · exact List.mem_cons_of_mem a₀
          (shC_support_contains u₂ (g :: v₂) l' hl' g (Or.inr List.mem_cons_self))
      · exact List.mem_cons_of_mem a₀
          (shC_support_contains u₂ (b₀ :: v₂) l' hl' g (Or.inr (List.mem_cons_of_mem b₀ h)))
  | [], a₀, u₂, y :: v₁, b₀, v₂, l, hl, g, hg => by
      classical
      rw [shBeforeC.eq_2] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        rcases hg with h | rfl | h | h | rfl | h
        · simp at h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a₀ (shC_support_contains _ _ l' hl' g (Or.inl h))
        · exact List.mem_cons_of_mem a₀
            (shC_support_contains _ _ l' hl' g (Or.inr (List.mem_append_left _ h)))
        · exact List.mem_cons_of_mem a₀
            (shC_support_contains _ _ l' hl' g
              (Or.inr (List.mem_append_right _ List.mem_cons_self)))
        · exact List.mem_cons_of_mem a₀
            (shC_support_contains _ _ l' hl' g
              (Or.inr (List.mem_append_right _ (List.mem_cons_of_mem b₀ h))))
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        rcases hg with h | rfl | h | h | rfl | h
        · simp at h
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains [] g u₂ v₁ b₀ v₂ l' hl' g (Or.inr (Or.inl rfl)))
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains [] a₀ u₂ v₁ b₀ v₂ l' hl' g (Or.inr (Or.inr (Or.inl h))))
        · rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem y
              (shBeforeC_support_contains [] a₀ u₂ v₁ b₀ v₂ l' hl' g
                (Or.inr (Or.inr (Or.inr (Or.inl h')))))
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains [] a₀ u₂ v₁ g v₂ l' hl' g
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains [] a₀ u₂ v₁ b₀ v₂ l' hl' g
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  | x :: u₁, a₀, u₂, [], b₀, v₂, l, hl, g, hg => by
      classical
      rw [shBeforeC.eq_3] at hl
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
      rcases hg with h | rfl | h | h | rfl | h
      · rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x
            (shBeforeC_support_contains u₁ a₀ u₂ [] b₀ v₂ l' hl' g (Or.inl h'))
      · exact List.mem_cons_of_mem x
          (shBeforeC_support_contains u₁ g u₂ [] b₀ v₂ l' hl' g (Or.inr (Or.inl rfl)))
      · exact List.mem_cons_of_mem x
          (shBeforeC_support_contains u₁ a₀ u₂ [] b₀ v₂ l' hl' g (Or.inr (Or.inr (Or.inl h))))
      · simp at h
      · exact List.mem_cons_of_mem x
          (shBeforeC_support_contains u₁ a₀ u₂ [] g v₂ l' hl' g
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact List.mem_cons_of_mem x
          (shBeforeC_support_contains u₁ a₀ u₂ [] b₀ v₂ l' hl' g
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  | x :: u₁, a₀, u₂, y :: v₁, b₀, v₂, l, hl, g, hg => by
      classical
      rw [shBeforeC.eq_4] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        rcases hg with h | rfl | h | h | rfl | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x
              (shBeforeC_support_contains u₁ a₀ u₂ (y :: v₁) b₀ v₂ l' hl' g (Or.inl h'))
        · exact List.mem_cons_of_mem x
            (shBeforeC_support_contains u₁ g u₂ (y :: v₁) b₀ v₂ l' hl' g (Or.inr (Or.inl rfl)))
        · exact List.mem_cons_of_mem x
            (shBeforeC_support_contains u₁ a₀ u₂ (y :: v₁) b₀ v₂ l' hl' g
              (Or.inr (Or.inr (Or.inl h))))
        · exact List.mem_cons_of_mem x
            (shBeforeC_support_contains u₁ a₀ u₂ (y :: v₁) b₀ v₂ l' hl' g
              (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · exact List.mem_cons_of_mem x
            (shBeforeC_support_contains u₁ a₀ u₂ (y :: v₁) g v₂ l' hl' g
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact List.mem_cons_of_mem x
            (shBeforeC_support_contains u₁ a₀ u₂ (y :: v₁) b₀ v₂ l' hl' g
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        rcases hg with h | rfl | h | h | rfl | h
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains (x :: u₁) a₀ u₂ v₁ b₀ v₂ l' hl' g (Or.inl h))
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains (x :: u₁) g u₂ v₁ b₀ v₂ l' hl' g (Or.inr (Or.inl rfl)))
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains (x :: u₁) a₀ u₂ v₁ b₀ v₂ l' hl' g
              (Or.inr (Or.inr (Or.inl h))))
        · rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem y
              (shBeforeC_support_contains (x :: u₁) a₀ u₂ v₁ b₀ v₂ l' hl' g
                (Or.inr (Or.inr (Or.inr (Or.inl h')))))
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains (x :: u₁) a₀ u₂ v₁ g v₂ l' hl' g
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact List.mem_cons_of_mem y
            (shBeforeC_support_contains (x :: u₁) a₀ u₂ v₁ b₀ v₂ l' hl' g
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

lemma shBeforeC_support_mem_iff {G : Type} :
    ∀ (u₁ : List G) (a₀ : G) (u₂ v₁ : List G) (b₀ : G) (v₂ l : List G),
      l ∈ (shBeforeC u₁ a₀ u₂ v₁ b₀ v₂).support →
      ∀ g : G, g ∈ l → (g ∈ u₁ ∨ g = a₀ ∨ g ∈ u₂ ∨ g ∈ v₁ ∨ g = b₀ ∨ g ∈ v₂)
  | [], a₀, u₂, [], b₀, v₂, l, hl, g, hg => by
      classical
      rw [shBeforeC.eq_1] at hl
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact Or.inr (Or.inl rfl)
      · rcases shC_support_mem_iff u₂ (b₀ :: v₂) l' hl' g hg' with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
  | [], a₀, u₂, y :: v₁, b₀, v₂, l, hl, g, hg => by
      classical
      rw [shBeforeC.eq_2] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact Or.inr (Or.inl rfl)
        · rcases shC_support_mem_iff u₂ (y :: v₁ ++ b₀ :: v₂) l' hl' g hg' with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · rcases List.mem_append.mp h with h' | h'
            · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
            · rcases List.mem_cons.mp h' with rfl | h''
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h''))))
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact Or.inr (Or.inr (Or.inr (Or.inl List.mem_cons_self)))
        · rcases shBeforeC_support_mem_iff [] a₀ u₂ v₁ b₀ v₂ l' hl' g hg' with
            h | rfl | h | h | rfl | h
          · simp at h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem y h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  | x :: u₁, a₀, u₂, [], b₀, v₂, l, hl, g, hg => by
      classical
      rw [shBeforeC.eq_3] at hl
      rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact Or.inl List.mem_cons_self
      · rcases shBeforeC_support_mem_iff u₁ a₀ u₂ [] b₀ v₂ l' hl' g hg' with
          h | rfl | h | h | rfl | h
        · exact Or.inl (List.mem_cons_of_mem x h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl h))
        · simp at h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  | x :: u₁, a₀, u₂, y :: v₁, b₀, v₂, l, hl, g, hg => by
      classical
      rw [shBeforeC.eq_4] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact Or.inl List.mem_cons_self
        · rcases shBeforeC_support_mem_iff u₁ a₀ u₂ (y :: v₁) b₀ v₂ l' hl' g hg' with
            h | rfl | h | h | rfl | h
          · exact Or.inl (List.mem_cons_of_mem x h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact Or.inr (Or.inr (Or.inr (Or.inl List.mem_cons_self)))
        · rcases shBeforeC_support_mem_iff (x :: u₁) a₀ u₂ v₁ b₀ v₂ l' hl' g hg' with
            h | rfl | h | h | rfl | h
          · exact Or.inl h
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem y h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

lemma shRawL_mem_degen_left {G : Type} [AddCommMonoid G] {c₁ : Chain G} (hc₁ : c₁ ∈ degenChain G)
    (c₂ : Chain G) : shRawL c₁ c₂ ∈ degenChain G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc₁
  · rintro _ ⟨a, ha, rfl⟩
    induction c₂ using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | single b r =>
        rw [shRawL_single, one_mul]
        apply Submodule.smul_mem
        cases a with
        | nil => exact ha.elim
        | cons a₀ xs =>
            cases b with
            | nil => simp [shRawList]
            | cons b₀ ys =>
                apply mem_degenChain_of_support
                intro l hl
                classical
                rw [shRawList] at hl
                rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
                exact shC_support_contains xs ys l' hl' 0 (Or.inl ha)
  · simp
  · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

lemma shRawL_mem_degen_right {G : Type} [AddCommMonoid G] (c₁ : Chain G) {c₂ : Chain G}
    (hc₂ : c₂ ∈ degenChain G) : shRawL c₁ c₂ ∈ degenChain G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc₂
  · rintro _ ⟨b, hb, rfl⟩
    induction c₁ using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hu hv
    | single a r =>
        rw [shRawL_single, mul_one]
        apply Submodule.smul_mem
        cases a with
        | nil => simp [shRawList]
        | cons a₀ xs =>
            cases b with
            | nil => exact hb.elim
            | cons b₀ ys =>
                apply mem_degenChain_of_support
                intro l hl
                classical
                rw [shRawList] at hl
                rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
                exact shC_support_contains xs ys l' hl' 0 (Or.inr hb)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma shPrimeRawList_mem_degen_of_mem_zero {G : Type} [Zero G] (a b : List G)
    (h0 : (0 : G) ∈ a ∨ (0 : G) ∈ b) : shPrimeRawList a b ∈ degenChain G := by
  cases a with
  | nil => simp [shPrimeRawList]
  | cons a₀ xs =>
      cases b with
      | nil => simp [shPrimeRawList]
      | cons b₀ ys =>
          unfold shPrimeRawList
          refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
            Submodule.smul_mem _ _ ?_
          apply mem_degenChain_of_support
          intro l hl
          classical
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
          apply shBeforeC_support_contains _ _ _ _ _ _ l' hl' 0
          rcases h0 with ha | hb
          · rcases List.mem_cons.mp ha with h0a | h0x
            · exact Or.inr (Or.inl h0a)
            · have hcat : cycU2 xs i.val ++ cycU1 xs i.val = xs := List.take_append_drop _ _
              rw [← hcat, List.mem_append] at h0x
              rcases h0x with h2 | h1
              · exact Or.inr (Or.inr (Or.inl h2))
              · exact Or.inl h1
          · rcases List.mem_cons.mp hb with h0b | h0y
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h0b))))
            · have hcat : cycU2 ys j.val ++ cycU1 ys j.val = ys := List.take_append_drop _ _
              rw [← hcat, List.mem_append] at h0y
              rcases h0y with h2 | h1
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h2))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))

lemma shPrimeRawL_mem_degen_left {G : Type} [Zero G] {c₁ : Chain G} (hc₁ : c₁ ∈ degenChain G)
    (c₂ : Chain G) : shPrimeRawL c₁ c₂ ∈ degenChain G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc₁
  · rintro _ ⟨a, ha, rfl⟩
    induction c₂ using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | single b r =>
        rw [shPrimeRawL_single, one_mul]
        apply Submodule.smul_mem
        apply shPrimeRawList_mem_degen_of_mem_zero
        cases a with
        | nil => exact ha.elim
        | cons a₀ xs => exact Or.inl (List.mem_cons_of_mem a₀ ha)
  · simp
  · intro x y _ _ hx hy; rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r hx

lemma shPrimeRawL_mem_degen_right {G : Type} [Zero G] (c₁ : Chain G) {c₂ : Chain G}
    (hc₂ : c₂ ∈ degenChain G) : shPrimeRawL c₁ c₂ ∈ degenChain G := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc₂
  · rintro _ ⟨b, hb, rfl⟩
    induction c₁ using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hu hv
    | single a r =>
        rw [shPrimeRawL_single, mul_one]
        apply Submodule.smul_mem
        apply shPrimeRawList_mem_degen_of_mem_zero
        cases b with
        | nil => exact hb.elim
        | cons b₀ ys => exact Or.inr (List.mem_cons_of_mem b₀ hb)
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma BRawL_shPrimeRawL_mem_degen {G : Type} [Zero G] (c₁ c₂ : Chain G) :
    BRawL (shPrimeRawL c₁ c₂) ∈ degenChain G := by
  have hzero_head : ∀ a b : List G, ∀ l ∈ (shPrimeRawList a b).support, (0 : G) ∈ l := by
    intro a b l hl
    classical
    cases a with
    | nil => simp [shPrimeRawList] at hl
    | cons a₀ xs =>
        cases b with
        | nil => simp [shPrimeRawList] at hl
        | cons b₀ ys =>
            unfold shPrimeRawList at hl
            rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl) with ⟨i, _, hi⟩
            rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hi) with ⟨j, _, hj⟩
            rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul hj)) with
              ⟨l', _, rfl⟩
            exact List.mem_cons_self
  induction c₁ using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, LinearMap.add_apply, map_add]; exact Submodule.add_mem _ hu hv
  | single a r₁ =>
      induction c₂ using Finsupp.induction_linear with
      | zero => simp
      | add u v hu hv => rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
      | single b r₂ =>
          rw [shPrimeRawL_single, map_smul]
          apply Submodule.smul_mem
          have hsum : shPrimeRawList a b =
              ∑ l ∈ (shPrimeRawList a b).support, Finsupp.single l (shPrimeRawList a b l) :=
            (Finsupp.sum_single _).symm
          rw [hsum, map_sum]
          exact Submodule.sum_mem _ fun l hl => by
            rw [BRawL_single]
            exact Submodule.smul_mem _ _ (BRawList_mem_degen_of_mem_zero (hzero_head a b l hl))

lemma shPrimeRawL_BRawL_left_mem_degen {G : Type} [Zero G] (c₁ c₂ : Chain G) :
    shPrimeRawL (BRawL c₁) c₂ ∈ degenChain G := by
  induction c₁ using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
      rw [map_add, map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hu hv
  | single a r₁ =>
      rw [BRawL_single, map_smul, LinearMap.smul_apply]
      apply Submodule.smul_mem
      cases a with
      | nil => simp [BRawList]
      | cons a₀ xs =>
          unfold BRawList
          rw [map_sum, LinearMap.sum_apply]
          refine Submodule.sum_mem _ fun i _ => ?_
          rw [map_smul, LinearMap.smul_apply]
          apply Submodule.smul_mem
          induction c₂ using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
          | single b r₂ =>
              rw [shPrimeRawL_single, one_mul]
              exact Submodule.smul_mem _ _
                (shPrimeRawList_mem_degen_of_mem_zero _ _ (Or.inl List.mem_cons_self))

lemma shPrimeRawL_BRawL_right_mem_degen {G : Type} [Zero G] (c₁ c₂ : Chain G) :
    shPrimeRawL c₁ (BRawL c₂) ∈ degenChain G := by
  induction c₂ using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add]; exact Submodule.add_mem _ hu hv
  | single b r₂ =>
      rw [BRawL_single, map_smul]
      apply Submodule.smul_mem
      cases b with
      | nil => simp [BRawList]
      | cons b₀ ys =>
          unfold BRawList
          rw [map_sum]
          refine Submodule.sum_mem _ fun j _ => ?_
          rw [map_smul]
          apply Submodule.smul_mem
          induction c₁ using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => rw [map_add, LinearMap.add_apply]; exact Submodule.add_mem _ hu hv
          | single a r₁ =>
              rw [shPrimeRawL_single, mul_one]
              exact Submodule.smul_mem _ _
                (shPrimeRawList_mem_degen_of_mem_zero _ _ (Or.inr List.mem_cons_self))

/-! ### `mapChain`, `unitCh`, `cpProdOddOdd`, `cpProdEvenEven`, `pairCh`, and `Z` -/

noncomputable def mapChain {G H : Type} [AddZeroClass G] [AddZeroClass H] (φ : G →+ H) :
    Chain G →ₗ[ℂ] Chain H :=
  Finsupp.lmapDomain ℂ ℂ (List.map φ)

@[simp] lemma mapChain_single {G H : Type} [AddZeroClass G] [AddZeroClass H] (φ : G →+ H)
    (l : List G) (c : ℂ) :
    mapChain φ (Finsupp.single l c) = Finsupp.single (l.map φ) c :=
  Finsupp.mapDomain_single

lemma mapChain_consL {G H : Type} [AddZeroClass G] [AddZeroClass H] (φ : G →+ H)
    (a : G) (c : Chain G) :
    mapChain φ (consL a c) = consL (φ a) (mapChain φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single l r => simp

lemma mapChain_dInner {G H : Type} [AddZeroClass G] [AddZeroClass H] (φ : G →+ H) :
    ∀ l : List G, mapChain φ (dInner l) = dInner (l.map φ)
  | [] => by simp [dInner]
  | [_] => by simp [dInner]
  | x :: y :: zs => by
      simp only [dInner, List.map_cons, map_sub, mapChain_single, mapChain_consL, map_add]
      rw [mapChain_dInner φ (y :: zs)]
      rfl

lemma rotLastList_map {G H : Type} (f : G → H) (l : List G) :
    (rotLastList l).map f = rotLastList (l.map f) := by
  cases h : l.reverse with
  | nil =>
      have : l = [] := List.reverse_eq_nil_iff.mp h; subst this; rfl
  | cons x xs =>
      have h1 : (l.map f).reverse = f x :: xs.map f := by
        rw [← List.map_reverse, h]; rfl
      simp [rotLastList, h, h1, List.map_reverse]

lemma mapChain_bRawL {G H : Type} [AddZeroClass G] [AddZeroClass H] (φ : G →+ H) (c : Chain G) :
    mapChain φ (bRawL c) = bRawL (mapChain φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single l r =>
      simp only [bRawL_single, mapChain_single, map_smul]
      congr 1
      cases l with
      | nil => simp [bRawList]
      | cons a xs =>
          cases xs with
          | nil => simp [bRawList]
          | cons x xs' =>
              obtain ⟨xs_i, x_l, hxs_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil x xs')
              have hrot : rotLastList (x :: xs') = x_l :: xs_i := by
                rw [hxs_eq, rotLastList_append_singleton]
              have hrotm : rotLastList (φ x :: xs'.map φ) = φ x_l :: xs_i.map φ := by
                have h := rotLastList_map φ (x :: xs')
                rw [hrot] at h; simpa using h.symm
              simp only [bRawList, List.map_cons, List.length_cons, List.length_map,
                mulHeadL_single_cons, rotLastL_single, hrot, hrotm, map_add, map_sub, map_smul,
                mapChain_single, mapChain_consL, mapChain_dInner]

lemma mapChain_BRawL {G H : Type} [AddZeroClass G] [AddZeroClass H] (φ : G →+ H) (c : Chain G) :
    mapChain φ (BRawL c) = BRawL (mapChain φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single l r =>
      simp only [BRawL_single, mapChain_single, map_smul]
      congr 1
      cases l with
      | nil => simp [BRawList]
      | cons a xs =>
          have hcyc : ∀ i : ℕ, (cycList (a :: xs) i).map φ = cycList (φ a :: xs.map φ) i := by
            intro i
            induction i with
            | zero => rfl
            | succ i ih =>
                rw [cycList, Function.iterate_succ_apply', ← cycList, rotLastList_map, ih]
                exact (Function.iterate_succ_apply' rotLastList i (φ a :: xs.map φ)).symm
          simp only [BRawList, List.map_cons, map_sum, map_smul, mapChain_single, map_zero]
          let e : Fin (xs.length + 1) ≃ Fin ((xs.map φ).length + 1) :=
            (Fin.castOrderIso (by simp)).toEquiv
          conv_rhs => rw [← Equiv.sum_comp e]
          apply Finset.sum_congr rfl
          intro i _
          have hiv : (e i).val = i.val := rfl
          simp only [hiv, List.length_map, hcyc i.val]

lemma mapChain_mem_degen {G H : Type} [AddZeroClass G] [AddZeroClass H] (φ : G →+ H)
    {c : Chain G} (hc : c ∈ degenChain G) : mapChain φ c ∈ degenChain H := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨l, hl, rfl⟩
    rw [mapChain_single]
    apply single_mem_degenChain
    cases l with
    | nil => exact hl.elim
    | cons a xs =>
        simp only [List.map_cons, hasZeroTail] at hl ⊢
        rw [← map_zero φ]
        exact List.mem_map_of_mem hl
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

noncomputable def unitCh (k r : ℕ) : Chain (ℕ →₀ ℤ) :=
  mapChain (Finsupp.singleAddHom k) (ch1 r)

lemma unitCh_length (k r : ℕ) (l : List (ℕ →₀ ℤ)) (hl : l ∈ (unitCh k r).support) :
    l.length = 2 * r + 2 := by
  classical
  simp only [unitCh, ch1, map_smul, mapChain_single] at hl
  have hl' := Finsupp.support_smul hl
  simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hl'
  by_cases h : (altList r).map (Finsupp.singleAddHom k) = l
  · subst h; simp [altList_length]
  · simp [h] at hl'

lemma unitCh_coord (k r : ℕ) (l : List (ℕ →₀ ℤ)) (hl : l ∈ (unitCh k r).support)
    (v : ℕ →₀ ℤ) (hv : v ∈ l) (j : ℕ) (hj : j ≠ k) : v j = 0 := by
  classical
  simp only [unitCh, ch1, map_smul, mapChain_single] at hl
  have hl' := Finsupp.support_smul hl
  simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hl'
  by_cases h : (altList r).map (Finsupp.singleAddHom k) = l
  · subst h
    rcases List.mem_map.mp hv with ⟨a, _, rfl⟩
    simp [Finsupp.singleAddHom_apply, hj.symm]
  · simp [h] at hl'

lemma unitCh_cycle (k : ℕ) :
    bRawL (unitCh k 0) ∈ degenChain (ℕ →₀ ℤ) ∧
    ∀ r : ℕ, bRawL (unitCh k (r + 1)) + BRawL (unitCh k r) ∈ degenChain (ℕ →₀ ℤ) := by
  constructor
  · rw [unitCh, ← mapChain_bRawL, bRawL_ch1_zero, map_zero]; exact Submodule.zero_mem _
  · intro r
    rw [unitCh, unitCh, ← mapChain_bRawL, ← mapChain_BRawL, ← map_add]
    exact mapChain_mem_degen _ (bRawL_add_BRawL_ch1 r)

noncomputable def cpProdOddOdd {G : Type} [AddCommMonoid G] (X Y : ℕ → Chain G) (r : ℕ) :
    Chain G :=
  (if 1 ≤ r then ∑ a : Fin r, shRawL (X a.val) (Y (r - 1 - a.val)) else 0) -
  (if 2 ≤ r then ∑ a : Fin (r - 1), shPrimeRawL (X a.val) (Y (r - 2 - a.val)) else 0)

noncomputable def cpProdEvenEven {G : Type} [AddCommMonoid G] (X Y : ℕ → Chain G) (r : ℕ) :
    Chain G :=
  (∑ a : Fin (r + 1), shRawL (X a.val) (Y (r - a.val))) -
  (if 1 ≤ r then ∑ a : Fin r, shPrimeRawL (X a.val) (Y (r - 1 - a.val)) else 0)

lemma shRawL_support_length {G : Type} [Add G] {p q : ℕ} {c₁ c₂ : Chain G}
    (hc₁ : ∀ l ∈ c₁.support, l.length = p + 1)
    (hc₂ : ∀ l ∈ c₂.support, l.length = q + 1)
    (l : List G) (hl : l ∈ (shRawL c₁ c₂).support) :
    l.length = p + q + 1 := by
  classical
  have h1 : c₁ = ∑ a ∈ c₁.support, Finsupp.single a (c₁ a) := (Finsupp.sum_single c₁).symm
  have h2 : c₂ = ∑ b ∈ c₂.support, Finsupp.single b (c₂ b) := (Finsupp.sum_single c₂).symm
  rw [h1, h2] at hl
  simp only [map_sum, LinearMap.sum_apply] at hl
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl) with ⟨b, hb, hlb⟩
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hlb) with ⟨a, ha, hla⟩
  rw [shRawL_single] at hla
  have hla' := Finsupp.support_smul hla
  have hlena := hc₁ a ha
  have hlenb := hc₂ b hb
  cases a with
  | nil => simp at hlena
  | cons a₀ xs =>
      cases b with
      | nil => simp at hlenb
      | cons b₀ ys =>
          rw [shRawList] at hla'
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hla') with ⟨l', hl', rfl⟩
          have := shC_support_length xs ys l' hl'
          simp at hlena hlenb ⊢; omega

lemma shPrimeRawL_support_length {G : Type} [Zero G] {p q : ℕ} {c₁ c₂ : Chain G}
    (hc₁ : ∀ l ∈ c₁.support, l.length = p + 1)
    (hc₂ : ∀ l ∈ c₂.support, l.length = q + 1)
    (l : List G) (hl : l ∈ (shPrimeRawL c₁ c₂).support) :
    l.length = p + q + 3 := by
  classical
  have h1 : c₁ = ∑ a ∈ c₁.support, Finsupp.single a (c₁ a) := (Finsupp.sum_single c₁).symm
  have h2 : c₂ = ∑ b ∈ c₂.support, Finsupp.single b (c₂ b) := (Finsupp.sum_single c₂).symm
  rw [h1, h2] at hl
  simp only [map_sum, LinearMap.sum_apply] at hl
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl) with ⟨b, hb, hlb⟩
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hlb) with ⟨a, ha, hla⟩
  rw [shPrimeRawL_single] at hla
  have hla' := Finsupp.support_smul hla
  have hlena := hc₁ a ha
  have hlenb := hc₂ b hb
  cases a with
  | nil => simp at hlena
  | cons a₀ xs =>
      cases b with
      | nil => simp at hlenb
      | cons b₀ ys =>
          unfold shPrimeRawList at hla'
          rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hla') with ⟨i, _, hi⟩
          rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hi) with ⟨j, _, hj⟩
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul hj)) with
            ⟨l', hl', rfl⟩
          have := shBeforeC_support_length _ _ _ _ _ _ l' hl'
          rw [cycU1_length xs (by omega), cycU2_length xs (by omega),
              cycU1_length ys (by omega), cycU2_length ys (by omega)] at this
          simp at hlena hlenb ⊢; omega

lemma shRawL_support_coord {c₁ c₂ : Chain (ℕ →₀ ℤ)} {k : ℕ}
    (hc₁ : ∀ l ∈ c₁.support, ∀ v ∈ l, v k = 0)
    (hc₂ : ∀ l ∈ c₂.support, ∀ v ∈ l, v k = 0)
    (l : List (ℕ →₀ ℤ)) (hl : l ∈ (shRawL c₁ c₂).support) (v : ℕ →₀ ℤ) (hv : v ∈ l) :
    v k = 0 := by
  classical
  have h1 : c₁ = ∑ a ∈ c₁.support, Finsupp.single a (c₁ a) := (Finsupp.sum_single c₁).symm
  have h2 : c₂ = ∑ b ∈ c₂.support, Finsupp.single b (c₂ b) := (Finsupp.sum_single c₂).symm
  rw [h1, h2] at hl
  simp only [map_sum, LinearMap.sum_apply] at hl
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl) with ⟨b, hb, hlb⟩
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hlb) with ⟨a, ha, hla⟩
  rw [shRawL_single] at hla
  have hla' := Finsupp.support_smul hla
  cases a with
  | nil => simp [shRawList] at hla'
  | cons a₀ xs =>
      cases b with
      | nil => simp [shRawList] at hla'
      | cons b₀ ys =>
          rw [shRawList] at hla'
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support hla') with ⟨l', hl', rfl⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · simp [hc₁ _ ha a₀ List.mem_cons_self, hc₂ _ hb b₀ List.mem_cons_self]
          · rcases shC_support_mem_iff xs ys l' hl' v hv' with h | h
            · exact hc₁ _ ha v (List.mem_cons_of_mem a₀ h)
            · exact hc₂ _ hb v (List.mem_cons_of_mem b₀ h)

lemma shPrimeRawL_support_coord {c₁ c₂ : Chain (ℕ →₀ ℤ)} {k : ℕ}
    (hc₁ : ∀ l ∈ c₁.support, ∀ v ∈ l, v k = 0)
    (hc₂ : ∀ l ∈ c₂.support, ∀ v ∈ l, v k = 0)
    (l : List (ℕ →₀ ℤ)) (hl : l ∈ (shPrimeRawL c₁ c₂).support) (v : ℕ →₀ ℤ) (hv : v ∈ l) :
    v k = 0 := by
  classical
  have h1 : c₁ = ∑ a ∈ c₁.support, Finsupp.single a (c₁ a) := (Finsupp.sum_single c₁).symm
  have h2 : c₂ = ∑ b ∈ c₂.support, Finsupp.single b (c₂ b) := (Finsupp.sum_single c₂).symm
  rw [h1, h2] at hl
  simp only [map_sum, LinearMap.sum_apply] at hl
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl) with ⟨b, hb, hlb⟩
  rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hlb) with ⟨a, ha, hla⟩
  rw [shPrimeRawL_single] at hla
  have hla' := Finsupp.support_smul hla
  cases a with
  | nil => simp [shPrimeRawList] at hla'
  | cons a₀ xs =>
      cases b with
      | nil => simp [shPrimeRawList] at hla'
      | cons b₀ ys =>
          unfold shPrimeRawList at hla'
          rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hla') with ⟨i, _, hi⟩
          rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hi) with ⟨j, _, hj⟩
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul hj)) with
            ⟨l', hl', rfl⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · simp
          · rcases shBeforeC_support_mem_iff _ _ _ _ _ _ l' hl' v hv' with
              h | rfl | h | h | rfl | h
            · exact hc₁ _ ha v (List.mem_cons_of_mem a₀ (List.mem_of_mem_drop h))
            · exact hc₁ _ ha v List.mem_cons_self
            · exact hc₁ _ ha v (List.mem_cons_of_mem a₀ (List.mem_of_mem_take h))
            · exact hc₂ _ hb v (List.mem_cons_of_mem b₀ (List.mem_of_mem_drop h))
            · exact hc₂ _ hb v List.mem_cons_self
            · exact hc₂ _ hb v (List.mem_cons_of_mem b₀ (List.mem_of_mem_take h))

lemma cpProdOddOdd_length {G : Type} [AddCommMonoid G] {X Y : ℕ → Chain G}
    (hX : ∀ a l, l ∈ (X a).support → l.length = 2 * a + 2)
    (hY : ∀ b l, l ∈ (Y b).support → l.length = 2 * b + 2)
    (r : ℕ) (l : List G) (hl : l ∈ (cpProdOddOdd X Y r).support) :
    l.length = 2 * r + 1 := by
  classical
  unfold cpProdOddOdd at hl
  rcases Finset.mem_union.mp (Finsupp.support_sub hl) with h1 | h2
  · split_ifs at h1 with hr
    · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1) with ⟨a, _, ha⟩
      have := shRawL_support_length (hX a.val) (hY (r - 1 - a.val)) l ha
      omega
    · simp at h1
  · split_ifs at h2 with hr
    · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2) with ⟨a, _, ha⟩
      have := shPrimeRawL_support_length (hX a.val) (hY (r - 2 - a.val)) l ha
      omega
    · simp at h2

lemma cpProdEvenEven_length {G : Type} [AddCommMonoid G] {X Y : ℕ → Chain G}
    (hX : ∀ a l, l ∈ (X a).support → l.length = 2 * a + 1)
    (hY : ∀ b l, l ∈ (Y b).support → l.length = 2 * b + 1)
    (r : ℕ) (l : List G) (hl : l ∈ (cpProdEvenEven X Y r).support) :
    l.length = 2 * r + 1 := by
  classical
  unfold cpProdEvenEven at hl
  rcases Finset.mem_union.mp (Finsupp.support_sub hl) with h1 | h2
  · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1) with ⟨a, _, ha⟩
    have := shRawL_support_length (hX a.val) (hY (r - a.val)) l ha
    omega
  · split_ifs at h2 with hr
    · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2) with ⟨a, _, ha⟩
      have := shPrimeRawL_support_length (hX a.val) (hY (r - 1 - a.val)) l ha
      omega
    · simp at h2

lemma shPrimeRawL_bRawL_left_mem_degen {G : Type} [AddCommMonoid G] {X : ℕ → Chain G}
    (hX0 : bRawL (X 0) ∈ degenChain G)
    (hXc : ∀ a, bRawL (X (a + 1)) + BRawL (X a) ∈ degenChain G)
    (a : ℕ) (c : Chain G) : shPrimeRawL (bRawL (X a)) c ∈ degenChain G := by
  cases a with
  | zero => exact shPrimeRawL_mem_degen_left hX0 c
  | succ a' =>
      have hsplit : bRawL (X (a' + 1)) = (bRawL (X (a' + 1)) + BRawL (X a')) - BRawL (X a') := by
        abel
      rw [hsplit, map_sub, LinearMap.sub_apply]
      exact Submodule.sub_mem _ (shPrimeRawL_mem_degen_left (hXc a') c)
        (shPrimeRawL_BRawL_left_mem_degen (X a') c)

lemma shPrimeRawL_bRawL_right_mem_degen {G : Type} [AddCommMonoid G] {Y : ℕ → Chain G}
    (hY0 : bRawL (Y 0) ∈ degenChain G)
    (hYc : ∀ b, bRawL (Y (b + 1)) + BRawL (Y b) ∈ degenChain G)
    (c : Chain G) (b : ℕ) : shPrimeRawL c (bRawL (Y b)) ∈ degenChain G := by
  cases b with
  | zero => exact shPrimeRawL_mem_degen_right c hY0
  | succ b' =>
      have hsplit : bRawL (Y (b' + 1)) = (bRawL (Y (b' + 1)) + BRawL (Y b')) - BRawL (Y b') := by
        abel
      rw [hsplit, map_sub]
      exact Submodule.sub_mem _ (shPrimeRawL_mem_degen_right c (hYc b'))
        (shPrimeRawL_BRawL_right_mem_degen c (Y b'))

lemma cpProdOddOdd_cycle {G : Type} [AddCommMonoid G] {X Y : ℕ → Chain G}
    (hXlen : ∀ a l, l ∈ (X a).support → l.length = 2 * a + 2)
    (hYlen : ∀ b l, l ∈ (Y b).support → l.length = 2 * b + 2)
    (hX0 : bRawL (X 0) ∈ degenChain G)
    (hXc : ∀ a, bRawL (X (a + 1)) + BRawL (X a) ∈ degenChain G)
    (hY0 : bRawL (Y 0) ∈ degenChain G)
    (hYc : ∀ b, bRawL (Y (b + 1)) + BRawL (Y b) ∈ degenChain G) :
    bRawL (cpProdOddOdd X Y 0) ∈ degenChain G ∧
    ∀ r : ℕ, bRawL (cpProdOddOdd X Y (r + 1)) + BRawL (cpProdOddOdd X Y r) ∈ degenChain G := by
  have hYne : ∀ b l, l ∈ (Y b).support → l ≠ [] := fun b l hl h => by
    have := hYlen b l hl; rw [h] at this; simp at this
  have hodd : ∀ a : ℕ, (-1 : ℂ) ^ (2 * a + 1) = -1 := fun a => by
    rw [pow_succ, pow_mul]; norm_num
  constructor
  · simp [cpProdOddOdd]
  · intro r
    cases r with
    | zero =>
        have hP0 : cpProdOddOdd X Y 0 = 0 := by simp [cpProdOddOdd]
        have hP1 : cpProdOddOdd X Y 1 = shRawL (X 0) (Y 0) := by
          simp [cpProdOddOdd]
        rw [hP0, hP1, map_zero, add_zero, bRawL_shRawL (hXlen 0) (hYne 0), hodd 0, neg_one_smul]
        exact Submodule.add_mem _ (shRawL_mem_degen_left hX0 (Y 0))
          (Submodule.neg_mem _ (shRawL_mem_degen_right (X 0) hY0))
    | succ k =>
        have hP2 : cpProdOddOdd X Y (k + 2) =
            (∑ a : Fin (k + 2), shRawL (X a.val) (Y (k + 1 - a.val))) -
            (∑ a : Fin (k + 1), shPrimeRawL (X a.val) (Y (k - a.val))) := by
          simp [cpProdOddOdd]
        have hP1 : cpProdOddOdd X Y (k + 1) =
            (∑ a : Fin (k + 1), shRawL (X a.val) (Y (k - a.val))) -
            (if 1 ≤ k then ∑ a : Fin k, shPrimeRawL (X a.val) (Y (k - 1 - a.val)) else 0) := by
          simp [cpProdOddOdd]
        rw [hP2, hP1, map_sub, map_sub, map_sum, map_sum, map_sum]
        have hbsh : (∑ a : Fin (k + 2), bRawL (shRawL (X a.val) (Y (k + 1 - a.val)))) =
            shRawL (bRawL (X 0)) (Y (k + 1)) - shRawL (X (k + 1)) (bRawL (Y 0)) +
            ∑ a : Fin (k + 1),
              (shRawL (bRawL (X (a.val + 1))) (Y (k - a.val)) -
                shRawL (X a.val) (bRawL (Y (k - a.val + 1)))) := by
          have hstep : ∀ a : Fin (k + 2), bRawL (shRawL (X a.val) (Y (k + 1 - a.val))) =
              shRawL (bRawL (X a.val)) (Y (k + 1 - a.val)) -
                shRawL (X a.val) (bRawL (Y (k + 1 - a.val))) := fun a => by
            rw [bRawL_shRawL (hXlen a.val) (hYne (k + 1 - a.val)), hodd, neg_one_smul,
              sub_eq_add_neg]
          simp only [hstep, Finset.sum_sub_distrib]
          conv_lhs => arg 1; rw [Fin.sum_univ_succ]
          conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ, Fin.val_last,
            Nat.sub_self, Fin.val_castSucc]
          have hsub : ∀ a : Fin (k + 1), k + 1 - a.val = k - a.val + 1 := fun a => by omega
          simp only [hsub]
          abel
        have hbshp : (∑ a : Fin (k + 1), bRawL (shPrimeRawL (X a.val) (Y (k - a.val)))) =
            (∑ a : Fin (k + 1), BRawL (shRawL (X a.val) (Y (k - a.val)))) -
            (∑ a : Fin (k + 1), shRawL (BRawL (X a.val)) (Y (k - a.val))) +
            (∑ a : Fin (k + 1), shRawL (X a.val) (BRawL (Y (k - a.val)))) +
            (∑ a : Fin (k + 1), shPrimeRawL (bRawL (X a.val)) (Y (k - a.val))) -
            (∑ a : Fin (k + 1), shPrimeRawL (X a.val) (bRawL (Y (k - a.val)))) := by
          have hstep : ∀ a : Fin (k + 1), bRawL (shPrimeRawL (X a.val) (Y (k - a.val))) =
              BRawL (shRawL (X a.val) (Y (k - a.val))) -
                shRawL (BRawL (X a.val)) (Y (k - a.val)) +
                shRawL (X a.val) (BRawL (Y (k - a.val))) +
                shPrimeRawL (bRawL (X a.val)) (Y (k - a.val)) -
                shPrimeRawL (X a.val) (bRawL (Y (k - a.val))) := fun a => by
            rw [bRawL_shPrimeRawL (hXlen a.val) (hYne (k - a.val))]
            simp only [hodd, neg_one_smul]
            abel
          simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [hbsh, hbshp]
        have hrearr :
            (shRawL (bRawL (X 0)) (Y (k + 1)) - shRawL (X (k + 1)) (bRawL (Y 0)) +
              ∑ a : Fin (k + 1), (shRawL (bRawL (X (a.val + 1))) (Y (k - a.val)) -
                shRawL (X a.val) (bRawL (Y (k - a.val + 1))))) -
            ((∑ a : Fin (k + 1), BRawL (shRawL (X a.val) (Y (k - a.val)))) -
              (∑ a : Fin (k + 1), shRawL (BRawL (X a.val)) (Y (k - a.val))) +
              (∑ a : Fin (k + 1), shRawL (X a.val) (BRawL (Y (k - a.val)))) +
              (∑ a : Fin (k + 1), shPrimeRawL (bRawL (X a.val)) (Y (k - a.val))) -
              (∑ a : Fin (k + 1), shPrimeRawL (X a.val) (bRawL (Y (k - a.val))))) +
            ((∑ a : Fin (k + 1), BRawL (shRawL (X a.val) (Y (k - a.val)))) -
              BRawL (if 1 ≤ k then ∑ a : Fin k, shPrimeRawL (X a.val) (Y (k - 1 - a.val)) else 0)) =
            shRawL (bRawL (X 0)) (Y (k + 1)) - shRawL (X (k + 1)) (bRawL (Y 0)) +
            (∑ a : Fin (k + 1), shRawL (bRawL (X (a.val + 1)) + BRawL (X a.val)) (Y (k - a.val))) -
            (∑ a : Fin (k + 1),
              shRawL (X a.val) (bRawL (Y (k - a.val + 1)) + BRawL (Y (k - a.val)))) -
            (∑ a : Fin (k + 1), shPrimeRawL (bRawL (X a.val)) (Y (k - a.val))) +
            (∑ a : Fin (k + 1), shPrimeRawL (X a.val) (bRawL (Y (k - a.val)))) -
            BRawL (if 1 ≤ k then
              ∑ a : Fin k, shPrimeRawL (X a.val) (Y (k - 1 - a.val)) else 0) := by
          simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib]
          abel
        rw [hrearr]
        refine Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
          (Submodule.add_mem _ (Submodule.sub_mem _
            (shRawL_mem_degen_left hX0 _) (shRawL_mem_degen_right _ hY0))
            (Submodule.sum_mem _ fun a _ => shRawL_mem_degen_left (hXc a.val) _))
          (Submodule.sum_mem _ fun a _ => shRawL_mem_degen_right _ (hYc (k - a.val))))
          (Submodule.sum_mem _ fun a _ => shPrimeRawL_bRawL_left_mem_degen hX0 hXc a.val _))
          (Submodule.sum_mem _ fun a _ =>
            shPrimeRawL_bRawL_right_mem_degen hY0 hYc _ (k - a.val))) ?_
        split_ifs
        · rw [map_sum]; exact Submodule.sum_mem _ fun a _ => BRawL_shPrimeRawL_mem_degen _ _
        · simp

lemma cpProdEvenEven_cycle {G : Type} [AddCommMonoid G] {X Y : ℕ → Chain G}
    (hXlen : ∀ a l, l ∈ (X a).support → l.length = 2 * a + 1)
    (hYlen : ∀ b l, l ∈ (Y b).support → l.length = 2 * b + 1)
    (hX0 : bRawL (X 0) ∈ degenChain G)
    (hXc : ∀ a, bRawL (X (a + 1)) + BRawL (X a) ∈ degenChain G)
    (hY0 : bRawL (Y 0) ∈ degenChain G)
    (hYc : ∀ b, bRawL (Y (b + 1)) + BRawL (Y b) ∈ degenChain G) :
    bRawL (cpProdEvenEven X Y 0) ∈ degenChain G ∧
    ∀ r : ℕ, bRawL (cpProdEvenEven X Y (r + 1)) + BRawL (cpProdEvenEven X Y r) ∈ degenChain G := by
  have hYne : ∀ b l, l ∈ (Y b).support → l ≠ [] := fun b l hl h => by
    have := hYlen b l hl; rw [h] at this; simp at this
  have hev : ∀ a : ℕ, (-1 : ℂ) ^ (2 * a) = 1 := fun a => by rw [pow_mul]; norm_num
  constructor
  · have hP0 : cpProdEvenEven X Y 0 = shRawL (X 0) (Y 0) := by simp [cpProdEvenEven]
    rw [hP0, bRawL_shRawL (hXlen 0) (hYne 0), hev 0, one_smul]
    exact Submodule.add_mem _ (shRawL_mem_degen_left hX0 (Y 0)) (shRawL_mem_degen_right (X 0) hY0)
  · intro r
    have hP2 : cpProdEvenEven X Y (r + 1) =
        (∑ a : Fin (r + 2), shRawL (X a.val) (Y (r + 1 - a.val))) -
        (∑ a : Fin (r + 1), shPrimeRawL (X a.val) (Y (r - a.val))) := by
      simp [cpProdEvenEven]
    have hP1 : cpProdEvenEven X Y r =
        (∑ a : Fin (r + 1), shRawL (X a.val) (Y (r - a.val))) -
        (if 1 ≤ r then ∑ a : Fin r, shPrimeRawL (X a.val) (Y (r - 1 - a.val)) else 0) := by
      simp [cpProdEvenEven]
    rw [hP2, hP1, map_sub, map_sub, map_sum, map_sum, map_sum]
    have hbsh : (∑ a : Fin (r + 2), bRawL (shRawL (X a.val) (Y (r + 1 - a.val)))) =
        shRawL (bRawL (X 0)) (Y (r + 1)) + shRawL (X (r + 1)) (bRawL (Y 0)) +
        ∑ a : Fin (r + 1),
          (shRawL (bRawL (X (a.val + 1))) (Y (r - a.val)) +
            shRawL (X a.val) (bRawL (Y (r - a.val + 1)))) := by
      have hstep : ∀ a : Fin (r + 2), bRawL (shRawL (X a.val) (Y (r + 1 - a.val))) =
          shRawL (bRawL (X a.val)) (Y (r + 1 - a.val)) +
            shRawL (X a.val) (bRawL (Y (r + 1 - a.val))) := fun a => by
        rw [bRawL_shRawL (hXlen a.val) (hYne (r + 1 - a.val)), hev, one_smul]
      simp only [hstep, Finset.sum_add_distrib]
      conv_lhs => arg 1; rw [Fin.sum_univ_succ]
      conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ, Fin.val_last,
        Nat.sub_self, Fin.val_castSucc]
      have hsub : ∀ a : Fin (r + 1), r + 1 - a.val = r - a.val + 1 := fun a => by omega
      simp only [hsub]
      abel
    have hbshp : (∑ a : Fin (r + 1), bRawL (shPrimeRawL (X a.val) (Y (r - a.val)))) =
        (∑ a : Fin (r + 1), BRawL (shRawL (X a.val) (Y (r - a.val)))) -
        (∑ a : Fin (r + 1), shRawL (BRawL (X a.val)) (Y (r - a.val))) -
        (∑ a : Fin (r + 1), shRawL (X a.val) (BRawL (Y (r - a.val)))) +
        (∑ a : Fin (r + 1), shPrimeRawL (bRawL (X a.val)) (Y (r - a.val))) +
        (∑ a : Fin (r + 1), shPrimeRawL (X a.val) (bRawL (Y (r - a.val)))) := by
      have hstep : ∀ a : Fin (r + 1), bRawL (shPrimeRawL (X a.val) (Y (r - a.val))) =
          BRawL (shRawL (X a.val) (Y (r - a.val))) -
            shRawL (BRawL (X a.val)) (Y (r - a.val)) -
            shRawL (X a.val) (BRawL (Y (r - a.val))) +
            shPrimeRawL (bRawL (X a.val)) (Y (r - a.val)) +
            shPrimeRawL (X a.val) (bRawL (Y (r - a.val))) := fun a => by
        rw [bRawL_shPrimeRawL (hXlen a.val) (hYne (r - a.val))]
        simp only [hev, one_smul]
      simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hbsh, hbshp]
    have hrearr :
        (shRawL (bRawL (X 0)) (Y (r + 1)) + shRawL (X (r + 1)) (bRawL (Y 0)) +
          ∑ a : Fin (r + 1), (shRawL (bRawL (X (a.val + 1))) (Y (r - a.val)) +
            shRawL (X a.val) (bRawL (Y (r - a.val + 1))))) -
        ((∑ a : Fin (r + 1), BRawL (shRawL (X a.val) (Y (r - a.val)))) -
          (∑ a : Fin (r + 1), shRawL (BRawL (X a.val)) (Y (r - a.val))) -
          (∑ a : Fin (r + 1), shRawL (X a.val) (BRawL (Y (r - a.val)))) +
          (∑ a : Fin (r + 1), shPrimeRawL (bRawL (X a.val)) (Y (r - a.val))) +
          (∑ a : Fin (r + 1), shPrimeRawL (X a.val) (bRawL (Y (r - a.val))))) +
        ((∑ a : Fin (r + 1), BRawL (shRawL (X a.val) (Y (r - a.val)))) -
          BRawL (if 1 ≤ r then ∑ a : Fin r, shPrimeRawL (X a.val) (Y (r - 1 - a.val)) else 0)) =
        shRawL (bRawL (X 0)) (Y (r + 1)) + shRawL (X (r + 1)) (bRawL (Y 0)) +
        (∑ a : Fin (r + 1), shRawL (bRawL (X (a.val + 1)) + BRawL (X a.val)) (Y (r - a.val))) +
        (∑ a : Fin (r + 1), shRawL (X a.val) (bRawL (Y (r - a.val + 1)) + BRawL (Y (r - a.val)))) -
        (∑ a : Fin (r + 1), shPrimeRawL (bRawL (X a.val)) (Y (r - a.val))) -
        (∑ a : Fin (r + 1), shPrimeRawL (X a.val) (bRawL (Y (r - a.val)))) -
        BRawL (if 1 ≤ r then ∑ a : Fin r, shPrimeRawL (X a.val) (Y (r - 1 - a.val)) else 0) := by
      simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
      abel
    rw [hrearr]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.add_mem _
        (shRawL_mem_degen_left hX0 _) (shRawL_mem_degen_right _ hY0))
        (Submodule.sum_mem _ fun a _ => shRawL_mem_degen_left (hXc a.val) _))
      (Submodule.sum_mem _ fun a _ => shRawL_mem_degen_right _ (hYc (r - a.val))))
      (Submodule.sum_mem _ fun a _ => shPrimeRawL_bRawL_left_mem_degen hX0 hXc a.val _))
      (Submodule.sum_mem _ fun a _ => shPrimeRawL_bRawL_right_mem_degen hY0 hYc _ (r - a.val))) ?_
    split_ifs
    · rw [map_sum]; exact Submodule.sum_mem _ fun a _ => BRawL_shPrimeRawL_mem_degen _ _
    · simp

noncomputable def pairCh (k₁ k₂ r : ℕ) : Chain (ℕ →₀ ℤ) :=
  cpProdOddOdd (unitCh k₁) (unitCh k₂) r

noncomputable def Z : ℕ → ℕ → Chain (ℕ →₀ ℤ)
  | 0, r => if r = 0 then Finsupp.single [0] 1 else 0
  | m + 1, r => cpProdEvenEven (Z m) (pairCh (2 * m) (2 * m + 1)) r

lemma pairCh_zero (k₁ k₂ : ℕ) : pairCh k₁ k₂ 0 = 0 := by
  simp [pairCh, cpProdOddOdd]

lemma pairCh_one (k₁ k₂ : ℕ) :
    pairCh k₁ k₂ 1 =
      consL (-Finsupp.single k₁ (1 : ℤ) - Finsupp.single k₂ (1 : ℤ))
        (shC [Finsupp.single k₁ (1 : ℤ)] [Finsupp.single k₂ (1 : ℤ)]) := by
  simp only [pairCh, cpProdOddOdd, le_refl, ↓reduceIte, Nat.not_ofNat_le_one, sub_zero,
    Fin.sum_univ_one, Fin.val_zero, Nat.sub_self, unitCh, ch1, pow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, one_smul, altList, map_smul, mapChain_single,
    List.map_cons, List.map_nil, Finsupp.singleAddHom_apply, shRawL_single, shRawList]
  congr 1
  ext i
  simp [Finsupp.single_apply, sub_eq_add_neg]

lemma pairCh_length (k₁ k₂ r : ℕ) (l : List (ℕ →₀ ℤ)) (hl : l ∈ (pairCh k₁ k₂ r).support) :
    l.length = 2 * r + 1 :=
  cpProdOddOdd_length (unitCh_length k₁) (unitCh_length k₂) r l hl

lemma pairCh_coord (k₁ k₂ r : ℕ) (l : List (ℕ →₀ ℤ)) (hl : l ∈ (pairCh k₁ k₂ r).support)
    (v : ℕ →₀ ℤ) (hv : v ∈ l) (j : ℕ) (hj1 : j ≠ k₁) (hj2 : j ≠ k₂) : v j = 0 := by
  classical
  unfold pairCh cpProdOddOdd at hl
  rcases Finset.mem_union.mp (Finsupp.support_sub hl) with h1 | h2
  · split_ifs at h1 with hr
    · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1) with ⟨a, _, ha⟩
      exact shRawL_support_coord
        (fun l' hl' v' hv' => unitCh_coord k₁ a.val l' hl' v' hv' j hj1)
        (fun l' hl' v' hv' => unitCh_coord k₂ (r - 1 - a.val) l' hl' v' hv' j hj2)
        l ha v hv
    · simp at h1
  · split_ifs at h2 with hr
    · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2) with ⟨a, _, ha⟩
      exact shPrimeRawL_support_coord
        (fun l' hl' v' hv' => unitCh_coord k₁ a.val l' hl' v' hv' j hj1)
        (fun l' hl' v' hv' => unitCh_coord k₂ (r - 2 - a.val) l' hl' v' hv' j hj2)
        l ha v hv
    · simp at h2

lemma Z_length : ∀ (m r : ℕ) (l : List (ℕ →₀ ℤ)), l ∈ (Z m r).support → l.length = 2 * r + 1
  | 0, r, l, hl => by
      classical
      simp only [Z] at hl
      split_ifs at hl with hr
      · subst hr
        simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hl
        by_cases h : [0] = l
        · subst h; rfl
        · simp [h] at hl
      · simp at hl
  | m + 1, r, l, hl =>
      cpProdEvenEven_length (Z_length m) (pairCh_length (2 * m) (2 * m + 1)) r l hl

lemma Z_zero_of_lt : ∀ (m r : ℕ), r < m → Z m r = 0
  | 0, _, hr => by omega
  | m + 1, r, hr => by
      simp only [Z, cpProdEvenEven]
      have h1 : (∑ a : Fin (r + 1), shRawL (Z m a.val) (pairCh (2 * m) (2 * m + 1) (r - a.val))) =
          0 := by
        apply Finset.sum_eq_zero; intro a _
        by_cases ha : a.val < m
        · rw [Z_zero_of_lt m a.val ha, map_zero, LinearMap.zero_apply]
        · have hsub : r - a.val = 0 := by omega
          rw [hsub, pairCh_zero, map_zero]
      have h2 : (if 1 ≤ r then
          ∑ a : Fin r, shPrimeRawL (Z m a.val) (pairCh (2 * m) (2 * m + 1) (r - 1 - a.val))
          else 0) = 0 := by
        split_ifs
        · apply Finset.sum_eq_zero; intro a _
          rw [Z_zero_of_lt m a.val (by omega), map_zero, LinearMap.zero_apply]
        · rfl
      rw [h1, h2, sub_zero]

lemma Z_coord_bound :
    ∀ (m r : ℕ) (l : List (ℕ →₀ ℤ)), l ∈ (Z m r).support →
      ∀ v ∈ l, ∀ k : ℕ, 2 * m ≤ k → v k = 0
  | 0, r, l, hl, v, hv, k, _ => by
      classical
      simp only [Z] at hl
      split_ifs at hl with hr
      · simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hl
        by_cases h : [0] = l
        · subst h; simp only [List.mem_singleton] at hv; subst hv; simp
        · simp [h] at hl
      · simp at hl
  | m + 1, r, l, hl, v, hv, k, hk => by
      classical
      simp only [Z, cpProdEvenEven] at hl
      rcases Finset.mem_union.mp (Finsupp.support_sub hl) with h1 | h2
      · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h1) with ⟨a, _, ha⟩
        exact shRawL_support_coord
          (fun l' hl' v' hv' => Z_coord_bound m a.val l' hl' v' hv' k (by omega))
          (fun l' hl' v' hv' => pairCh_coord (2 * m) (2 * m + 1) (r - a.val) l' hl' v' hv' k
            (by omega) (by omega))
          l ha v hv
      · split_ifs at h2 with hr
        · rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum h2) with ⟨a, _, ha⟩
          exact shPrimeRawL_support_coord
            (fun l' hl' v' hv' => Z_coord_bound m a.val l' hl' v' hv' k (by omega))
            (fun l' hl' v' hv' => pairCh_coord (2 * m) (2 * m + 1) (r - 1 - a.val) l' hl' v' hv' k
              (by omega) (by omega))
            l ha v hv
        · simp at h2

lemma Z_cycle : ∀ m : ℕ,
    bRawL (Z m 0) ∈ degenChain (ℕ →₀ ℤ) ∧
    ∀ r : ℕ, bRawL (Z m (r + 1)) + BRawL (Z m r) ∈ degenChain (ℕ →₀ ℤ)
  | 0 => by
      constructor
      · simp [Z, bRawList]
      · intro r
        cases r with
        | zero =>
            simp only [Z, Nat.succ_ne_zero, ↓reduceIte, map_zero, zero_add, BRawL_single, one_smul]
            exact BRawList_mem_degen_of_mem_zero List.mem_cons_self
        | succ r' =>
            simp [Z]
  | m + 1 => by
      have ih := Z_cycle m
      have hp := cpProdOddOdd_cycle (unitCh_length (2 * m)) (unitCh_length (2 * m + 1))
        (unitCh_cycle (2 * m)).1 (unitCh_cycle (2 * m)).2
        (unitCh_cycle (2 * m + 1)).1 (unitCh_cycle (2 * m + 1)).2
      exact cpProdEvenEven_cycle (Z_length m) (pairCh_length (2 * m) (2 * m + 1))
        ih.1 ih.2 hp.1 hp.2

lemma Z_diag_succ (m : ℕ) :
    Z (m + 1) (m + 1) = shRawL (Z m m) (pairCh (2 * m) (2 * m + 1) 1) := by
  simp only [Z, cpProdEvenEven, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
  have h2 : (∑ a : Fin (m + 1),
      shPrimeRawL (Z m a.val) (pairCh (2 * m) (2 * m + 1) (m - a.val))) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    by_cases ha : a.val < m
    · rw [Z_zero_of_lt m a.val ha, map_zero, LinearMap.zero_apply]
    · have hsub : m - a.val = 0 := by omega
      rw [hsub, pairCh_zero, map_zero]
  rw [h2, sub_zero]
  rw [Finset.sum_eq_single ⟨m, by omega⟩]
  · simp
  · intro a _ hne
    have hne' : a.val ≠ m := fun h => hne (Fin.ext h)
    by_cases ha : a.val < m
    · rw [Z_zero_of_lt m a.val ha, map_zero, LinearMap.zero_apply]
    · have hsub : m + 1 - a.val = 0 := by omega
      rw [hsub, pairCh_zero, map_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable def tailL {G : Type} : Chain G →ₗ[ℂ] Chain G :=
  Finsupp.lmapDomain ℂ ℂ List.tail

@[simp] lemma tailL_single {G : Type} (l : List G) (c : ℂ) :
    tailL (Finsupp.single l c) = Finsupp.single l.tail c :=
  Finsupp.mapDomain_single

lemma tailL_consL {G : Type} (a : G) (c : Chain G) : tailL (consL a c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | single l r => simp

lemma tailL_shRawL {G : Type} [Add G] {c₁ c₂ : Chain G}
    (hc₁ : ∀ l ∈ c₁.support, l ≠ []) (hc₂ : ∀ l ∈ c₂.support, l ≠ []) :
    tailL (shRawL c₁ c₂) = shCL (tailL c₁) (tailL c₂) := by
  have h1 : c₁ = ∑ a ∈ c₁.support, Finsupp.single a (c₁ a) := (Finsupp.sum_single c₁).symm
  have h2 : c₂ = ∑ b ∈ c₂.support, Finsupp.single b (c₂ b) := (Finsupp.sum_single c₂).symm
  conv_lhs => rw [h1, h2]
  conv_rhs => rw [h1, h2]
  simp only [map_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl; intro b hb
  apply Finset.sum_congr rfl; intro a ha
  cases a with
  | nil => exact (hc₁ [] ha rfl).elim
  | cons a₀ xs =>
      cases b with
      | nil => exact (hc₂ [] hb rfl).elim
      | cons b₀ ys =>
          simp [shRawList, tailL_consL]

lemma shC_support_sum {G : Type} [AddCommMonoid G] :
    ∀ (xs ys l : List G), l ∈ (shC xs ys).support → l.sum = xs.sum + ys.sum
  | [], ys, l, hl => by
      classical
      rw [shC_nil_left, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : ys = l
      · subst h; simp
      · simp [h] at hl
  | x :: xs, [], l, hl => by
      classical
      rw [shC_nil_right, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : x :: xs = l
      · subst h; simp
      · simp [h] at hl
  | x :: xs, y :: ys, l, hl => by
      classical
      rw [shC.eq_3] at hl
      rcases Finset.mem_union.mp (Finsupp.support_add hl) with h1 | h2
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support h1) with ⟨l', hl', rfl⟩
        have ih := shC_support_sum xs (y :: ys) l' hl'
        simp only [List.sum_cons, ih]; abel
      · rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul h2)) with
          ⟨l', hl', rfl⟩
        have ih := shC_support_sum (x :: xs) ys l' hl'
        simp only [List.sum_cons, ih]; abel

lemma Z_diag_sum_zero : ∀ (m : ℕ) (l : List (ℕ →₀ ℤ)), l ∈ (Z m m).support → l.sum = 0
  | 0, l, hl => by
      classical
      simp only [Z, ↓reduceIte, Finsupp.mem_support_iff, Finsupp.single_apply] at hl
      by_cases h : [0] = l
      · subst h; simp
      · simp [h] at hl
  | m + 1, l, hl => by
      classical
      rw [Z_diag_succ] at hl
      have h1 : Z m m = ∑ a ∈ (Z m m).support, Finsupp.single a (Z m m a) :=
        (Finsupp.sum_single _).symm
      rw [h1, pairCh_one, map_sum, LinearMap.sum_apply] at hl
      rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl) with ⟨a, ha, hla⟩
      have hsum_a := Z_diag_sum_zero m a ha
      have hlen_a := Z_length m m a ha
      cases a with
      | nil => simp at hlen_a
      | cons a₀ xs =>
          have hpair : shRawL (Finsupp.single (a₀ :: xs) (Z m m (a₀ :: xs)))
              (consL (-Finsupp.single (2 * m) (1 : ℤ) - Finsupp.single (2 * m + 1) (1 : ℤ))
                (shC [Finsupp.single (2 * m) (1 : ℤ)] [Finsupp.single (2 * m + 1) (1 : ℤ)])) =
              Z m m (a₀ :: xs) •
                consL (a₀ + (-Finsupp.single (2 * m) (1 : ℤ) - Finsupp.single (2 * m + 1) (1 : ℤ)))
                  (shCL (Finsupp.single xs 1)
                    (shC [Finsupp.single (2 * m) (1 : ℤ)]
                      [Finsupp.single (2 * m + 1) (1 : ℤ)])) := by
            rw [show Finsupp.single (a₀ :: xs) (Z m m (a₀ :: xs)) =
              Z m m (a₀ :: xs) • Finsupp.single (a₀ :: xs) 1 by simp,
              map_smul, LinearMap.smul_apply, shRawL_consL_right]
          rw [hpair] at hla
          rcases Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul hla)) with
            ⟨l', hl', rfl⟩
          rw [← shC_assoc] at hl'
          -- l' ∈ (shCL (shC xs [e_{2m}]) (single [e_{2m+1}] 1)).support
          have hsum_l' : l'.sum =
              xs.sum + Finsupp.single (2 * m) (1 : ℤ) + Finsupp.single (2 * m + 1) (1 : ℤ) := by
            have hs : shC xs [Finsupp.single (2 * m) (1 : ℤ)] =
                ∑ t ∈ (shC xs [Finsupp.single (2 * m) (1 : ℤ)]).support,
                  Finsupp.single t (shC xs [Finsupp.single (2 * m) (1 : ℤ)] t) :=
              (Finsupp.sum_single _).symm
            rw [hs, map_sum, LinearMap.sum_apply] at hl'
            rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl') with ⟨t, ht, hlt⟩
            rw [shCL_single] at hlt
            have h1 := shC_support_sum t [Finsupp.single (2 * m + 1) (1 : ℤ)] l'
              (Finsupp.support_smul hlt)
            have h2 := shC_support_sum xs [Finsupp.single (2 * m) (1 : ℤ)] t ht
            simp only [List.sum_cons, List.sum_nil, add_zero] at h1 h2
            rw [h1, h2]
          simp only [List.sum_cons, hsum_l']
          simp only [List.sum_cons] at hsum_a
          calc a₀ + (-Finsupp.single (2 * m) (1 : ℤ) - Finsupp.single (2 * m + 1) (1 : ℤ)) +
                (xs.sum + Finsupp.single (2 * m) (1 : ℤ) + Finsupp.single (2 * m + 1) (1 : ℤ))
              = a₀ + xs.sum := by abel
            _ = 0 := hsum_a

lemma detList_shCL_singleton (n : ℕ) {c : Chain (ℕ →₀ ℤ)}
    (hlen : ∀ l ∈ c.support, l.length = n)
    (hzero : ∀ l ∈ c.support, ∀ v ∈ l, v n = 0) :
    detList (n + 1) (shCL c (Finsupp.single [Finsupp.single n (1 : ℤ)] 1)) =
      ((n + 1 : ℕ) : ℂ) * detList n c := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  rw [shCL_single, mul_one, map_smul, detList_single, smul_eq_mul,
    detList_shC_singleton n l (hlen l hl) (hzero l hl)]
  ring

lemma detList_Z_diag : ∀ m : ℕ,
    detList (2 * m) (tailL (Z m m)) = ((2 * m).factorial : ℂ)
  | 0 => by
      simp [Z, detListFun]
  | m + 1 => by
      have ih := detList_Z_diag m
      have hZne : ∀ l ∈ (Z m m).support, l ≠ [] := fun l hl h => by
        have := Z_length m m l hl; rw [h] at this; simp at this
      have hPne : ∀ l ∈ (pairCh (2 * m) (2 * m + 1) 1).support, l ≠ [] := fun l hl h => by
        have := pairCh_length (2 * m) (2 * m + 1) 1 l hl; rw [h] at this; simp at this
      rw [Z_diag_succ, tailL_shRawL hZne hPne, pairCh_one, tailL_consL]
      -- Expand tailL (Z m m) over its support and apply shC_assoc + detList_shCL_singleton twice!
      set c := tailL (Z m m) with hc_def
      have hc_len : ∀ l ∈ c.support, l.length = 2 * m := by
        classical
        intro l hl
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
        have := Z_length m m l' hl'
        cases l' with
        | nil => simp at this
        | cons _ xs => simp at this ⊢; omega
      have hc_bound : ∀ l ∈ c.support, ∀ v ∈ l, ∀ k ≥ 2 * m, v k = 0 := by
        classical
        intro l hl v hv k hk
        rcases Finset.mem_image.mp (Finsupp.mapDomain_support hl) with ⟨l', hl', rfl⟩
        cases l' with
        | nil => simp at hv
        | cons a xs => exact Z_coord_bound m m (a :: xs) hl' v (List.mem_cons_of_mem a hv) k hk
      have hassoc : shCL c (shC [Finsupp.single (2 * m) (1 : ℤ)]
          [Finsupp.single (2 * m + 1) (1 : ℤ)]) =
          shCL (shCL c (Finsupp.single [Finsupp.single (2 * m) (1 : ℤ)] 1))
            (Finsupp.single [Finsupp.single (2 * m + 1) (1 : ℤ)] 1) := by
        have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
        conv_lhs => rw [hsum]
        conv_rhs => rw [hsum]
        simp only [map_sum, LinearMap.sum_apply]
        apply Finset.sum_congr rfl; intro l _
        have hsc : Finsupp.single l (c l) = c l • Finsupp.single l (1 : ℂ) := by simp
        rw [hsc]
        simp only [map_smul, LinearMap.smul_apply, shCL_single, one_mul, one_smul, shC_assoc]
      rw [hassoc]
      set c1 := shCL c (Finsupp.single [Finsupp.single (2 * m) (1 : ℤ)] 1)
      have hc1_len : ∀ l ∈ c1.support, l.length = 2 * m + 1 := by
        classical
        intro l hl
        have hsum : c = ∑ t ∈ c.support, Finsupp.single t (c t) := (Finsupp.sum_single c).symm
        change l ∈ (shCL c (Finsupp.single [Finsupp.single (2 * m) (1 : ℤ)] 1)).support at hl
        rw [hsum, map_sum, LinearMap.sum_apply] at hl
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl) with ⟨t, ht, hlt⟩
        rw [shCL_single] at hlt
        have := shC_support_length t [Finsupp.single (2 * m) (1 : ℤ)] l (Finsupp.support_smul hlt)
        rw [hc_len t ht] at this; simpa using this
      have hc1_z : ∀ l ∈ c1.support, ∀ v ∈ l, v (2 * m + 1) = 0 := by
        classical
        intro l hl v hv
        have hsum : c = ∑ t ∈ c.support, Finsupp.single t (c t) := (Finsupp.sum_single c).symm
        change l ∈ (shCL c (Finsupp.single [Finsupp.single (2 * m) (1 : ℤ)] 1)).support at hl
        rw [hsum, map_sum, LinearMap.sum_apply] at hl
        rcases Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl) with ⟨t, ht, hlt⟩
        rw [shCL_single] at hlt
        rcases shC_support_mem_iff t [Finsupp.single (2 * m) (1 : ℤ)] l
          (Finsupp.support_smul hlt) v hv with h | h
        · exact hc_bound t ht v h (2 * m + 1) (by omega)
        · simp only [List.mem_singleton] at h; subst h
          simp
      have hc_z : ∀ l ∈ c.support, ∀ v ∈ l, v (2 * m) = 0 := fun l hl v hv =>
        hc_bound l hl v hv (2 * m) le_rfl
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        detList_shCL_singleton (2 * m + 1) hc1_len hc1_z,
        detList_shCL_singleton (2 * m) hc_len hc_z, ih]
      have hfac : ((2 * m + 1 + 1).factorial : ℂ) =
          ((2 * m + 1 + 1 : ℕ) : ℂ) * (((2 * m + 1 : ℕ) : ℂ) * ((2 * m).factorial : ℂ)) := by
        have h1 : (2 * m + 1 + 1).factorial =
            (2 * m + 1 + 1) * ((2 * m + 1) * (2 * m).factorial) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]
        exact_mod_cast h1
      rw [hfac]

/-! ### Piece B: `evalList`, Cocycle Evaluation, `Z_total`, and `OMA.solution` -/

def listToTuple {G : Type} [Zero G] (k : ℕ) (l : List G) : Fin (k + 1) → G :=
  fun i => if h : i.val < l.length then l[i.val] else 0

lemma listToTuple_cons_zero {G : Type} [Zero G] (k : ℕ) (l : List G) :
    listToTuple (k + 1) ((0 : G) :: l) = Fin.cons (0 : G) (listToTuple k l) := by
  ext i
  cases i using Fin.cases with
  | zero => simp [listToTuple]
  | succ j =>
      simp only [listToTuple, Fin.cons_succ, Fin.val_succ, List.length_cons]
      by_cases h : j.val < l.length
      · have h1 : j.val + 1 < l.length + 1 := by omega
        simp [h, h1]
      · have h1 : ¬ (j.val + 1 < l.length + 1) := by omega
        simp [h, h1]

lemma listToTuple_rotLastList {G : Type} [Zero G] (k : ℕ) (l : List G) (hl : l.length = k + 1) :
    listToTuple k (rotLastList l) = cyclicShiftTuple (listToTuple k l) := by
  have hne : l ≠ [] := by intro h; rw [h] at hl; simp at hl
  obtain ⟨li, xl, hleq⟩ := exists_snoc_of_ne_nil hne
  have hli : li.length = k := by
    have := congrArg List.length hleq; simp [hl] at this; omega
  have hrot : rotLastList l = xl :: li := by rw [hleq, rotLastList_append_singleton]
  ext i
  cases i using Fin.cases with
  | zero =>
      simp only [hrot, listToTuple, cyclicShiftTuple, Fin.val_zero, ↓reduceDIte, List.length_cons,
        Nat.zero_lt_succ, List.getElem_cons_zero, Fin.val_last]
      rw [hleq]
      have h1 : k < (li ++ [xl]).length := by simp [hli]
      simp only [h1, ↓reduceDIte, List.getElem_append_right (by omega : li.length ≤ k), hli,
        Nat.sub_self, List.getElem_singleton]
  | succ j =>
      simp only [hrot, listToTuple, cyclicShiftTuple, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
        Nat.add_sub_cancel, List.length_cons]
      have hj : j.val < li.length := by omega
      have h1 : j.val + 1 < li.length + 1 := by omega
      have h2 : j.val < l.length := by omega
      simp only [h1, h2, ↓reduceDIte, List.getElem_cons_succ]
      simp only [hleq, List.getElem_append_left hj]

lemma listToTuple_cycList {G : Type} [Zero G] (k : ℕ) (l : List G) (hl : l.length = k + 1) :
    ∀ r : ℕ, listToTuple k (cycList l r) = cyclicShiftTuple^[r] (listToTuple k l)
  | 0 => by simp [cycList]
  | r + 1 => by
      rw [cycList, Function.iterate_succ_apply', ← cycList, Function.iterate_succ_apply']
      have hlen : (cycList l r).length = k + 1 := by
        rw [cycList]
        induction r with
        | zero => simp [hl]
        | succ r' ih =>
            rw [Function.iterate_succ_apply', rotLastList_length]
            exact ih
      rw [listToTuple_rotLastList k (cycList l r) hlen, listToTuple_cycList k l hl r]

lemma pureTensor_mem_degenSubmodule {G : Type} [AddCommMonoid G] :
    ∀ (k : ℕ) (g : Fin (k + 1) → G), (∃ j : Fin k, g j.succ = 0) →
      pureTensor k g ∈ degenSubmodule (AddMonoidAlgebra ℂ G) k
  | 0, _, ⟨j, _⟩ => Fin.elim0 j
  | k + 1, g, ⟨j, hj⟩ => by
      change pureTensor k (fun i => g i.castSucc) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single (g (Fin.last (k + 1))) 1 ∈
        LinearMap.range ((degenSubmodule (AddMonoidAlgebra ℂ G) k).subtype.rTensor
          (AddMonoidAlgebra ℂ G)) ⊔
        LinearMap.range ((TensorProduct.mk ℂ (TensorPow (AddMonoidAlgebra ℂ G) k)
          (AddMonoidAlgebra ℂ G)).flip 1)
      cases j using Fin.lastCases with
      | last =>
          apply Submodule.mem_sup_right
          refine ⟨pureTensor k (fun i => g i.castSucc), ?_⟩
          have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [hlast] at hj
          simp only [LinearMap.flip_apply, TensorProduct.mk_apply, hj, AddMonoidAlgebra.one_def]
      | cast j' =>
          apply Submodule.mem_sup_left
          have hmem : pureTensor k (fun i => g i.castSucc) ∈
              degenSubmodule (AddMonoidAlgebra ℂ G) k :=
            pureTensor_mem_degenSubmodule k (fun i => g i.castSucc) ⟨j', hj⟩
          refine ⟨⟨pureTensor k (fun i => g i.castSucc), hmem⟩ ⊗ₜ[ℂ]
            AddMonoidAlgebra.single (g (Fin.last (k + 1))) 1, ?_⟩
          rw [LinearMap.rTensor_tmul]
          rfl

noncomputable def evalListFun {G : Type} [AddCommMonoid G] (k : ℕ) (l : List G) :
    TensorPow (AddMonoidAlgebra ℂ G) k :=
  if l.length = k + 1 then pureTensor k (listToTuple k l) else 0

noncomputable def evalList {G : Type} [AddCommMonoid G] (k : ℕ) :
    Chain G →ₗ[ℂ] TensorPow (AddMonoidAlgebra ℂ G) k :=
  Finsupp.linearCombination ℂ (evalListFun k)

@[simp] lemma evalList_single {G : Type} [AddCommMonoid G] (k : ℕ) (l : List G) (c : ℂ) :
    evalList k (Finsupp.single l c) = c • evalListFun k l := by
  simp [evalList]

lemma evalList_mem_degen {G : Type} [AddCommMonoid G] (k : ℕ) {c : Chain G}
    (hc : c ∈ degenChain G) :
    evalList k c ∈ degenSubmodule (AddMonoidAlgebra ℂ G) k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨l, hl, rfl⟩
    rw [evalList_single, one_smul]
    unfold evalListFun
    split_ifs with hlen
    · cases l with
      | nil => exact hl.elim
      | cons a xs =>
          simp only [hasZeroTail] at hl
          rcases List.mem_iff_getElem.mp hl with ⟨idx, hidx, hval⟩
          have hk : idx < k := by simp at hlen; omega
          apply pureTensor_mem_degenSubmodule
          refine ⟨⟨idx, hk⟩, ?_⟩
          simp only [listToTuple, Fin.val_succ, List.length_cons]
          have h1 : idx + 1 < xs.length + 1 := by omega
          simp [h1, hval]
    · exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro r x _ hx; rw [map_smul]; exact Submodule.smul_mem _ r hx

lemma listToTuple_mergeAt {G : Type} [AddCommMonoid G] :
    ∀ (k : ℕ) (a : G) (xs : List G) (j : Fin k), xs.length = k + 1 →
      listToTuple k (a :: mergeAt j.val xs) = innerFaceTuple j.succ (listToTuple (k + 1) (a :: xs))
  | k, a, xs, j, hlen => by
      have hmerge_get : ∀ (m : ℕ) (l : List G) (idx : ℕ) (hm : m + 1 < l.length)
          (hidx : idx < (mergeAt m l).length),
          (mergeAt m l)[idx]'hidx =
            if h1 : idx < m then l[idx]'(by omega)
            else if h2 : idx = m then l[idx]'(by omega) + l[idx + 1]'(by omega)
            else l[idx + 1]'(by
              have := mergeAt_length m l hm; omega) := by
        intro m
        induction m with
        | zero =>
            intro l idx hm hidx
            cases l with
            | nil => simp at hm
            | cons x l' =>
                cases l' with
                | nil => simp at hm
                | cons y zs =>
                    cases idx with
                    | zero => simp [mergeAt]
                    | succ idx' => simp [mergeAt]
        | succ m' ih =>
            intro l idx hm hidx
            cases l with
            | nil => simp at hm
            | cons x l' =>
                cases idx with
                | zero => simp [mergeAt]
                | succ idx' =>
                    simp only [mergeAt, List.getElem_cons_succ, Nat.succ_lt_succ_iff,
                      Nat.succ.injEq]
                    exact ih l' idx' (by simp at hm; omega) (by simp [mergeAt] at hidx; omega)
      have hmlen : (mergeAt j.val xs).length = k := by
        have := mergeAt_length j.val xs (by omega); omega
      ext i
      cases i using Fin.cases with
      | zero =>
          simp only [listToTuple, innerFaceTuple, Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ,
            ↓reduceIte, ↓reduceDIte, List.length_cons, List.getElem_cons_zero, Fin.castSucc_zero]
      | succ i' =>
          simp only [listToTuple, innerFaceTuple, Fin.val_succ, Fin.val_castSucc,
            List.length_cons, hmlen, hlen, Nat.succ_lt_succ_iff, Nat.succ.injEq]
          have hi1 : i'.val < k := i'.isLt
          have hi2 : i'.val < k + 1 := by omega
          simp only [hi1, hi2, ↓reduceDIte, List.getElem_cons_succ]
          have h := hmerge_get j.val xs i'.val (by omega) (by omega)
          rw [h]
          by_cases h1 : i'.val < j.val
          · simp [h1]
          · by_cases h2 : i'.val = j.val
            · simp [h2]
            · simp [h1, h2]

lemma evalList_bRawList {G : Type} [AddCommMonoid G] (k : ℕ) (l : List G)
    (hl : l.length = k + 2) :
    evalList k (bRawList l) = hochschildB (AddMonoidAlgebra ℂ G) k (evalListFun (k + 1) l) := by
  cases l with
  | nil => simp at hl
  | cons a xs =>
      have hxs : xs.length = k + 1 := by simp at hl; omega
      cases xs with
      | nil => simp at hxs
      | cons x xs' =>
          obtain ⟨xs_i, x_l, hxs_eq⟩ := exists_snoc_of_ne_nil (List.cons_ne_nil x xs')
          have hrot : rotLastList (x :: xs') = x_l :: xs_i := by
            rw [hxs_eq, rotLastList_append_singleton]
          have hxsi : xs_i.length = k := by
            have := congrArg List.length hxs_eq; simp [hxs] at this; omega
          have heval_rhs : evalListFun (k + 1) (a :: x :: xs') =
              pureTensor (k + 1) (listToTuple (k + 1) (a :: x :: xs')) := by
            simp [evalListFun, hl]
          rw [heval_rhs]
          simp only [bRawList, dInner_eq_sum_mergeAt, map_add, map_sub, map_smul, map_sum,
            mulHeadL_single_cons, rotLastL_single, hrot, consL_single, evalList_single, one_smul,
            hxs, hochschildB, LinearMap.add_apply, LinearMap.sum_apply,
            LinearMap.smul_apply, innerFace_pureTensor, lastFace_pureTensor]
          conv_rhs =>
            arg 1; rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one,
            neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
          have hd0 : evalListFun k ((a + x) :: xs') =
              pureTensor k (innerFaceTuple 0 (listToTuple (k + 1) (a :: x :: xs'))) := by
            have hl0 : ((a + x) :: xs').length = k + 1 := by simp at hxs ⊢; omega
            simp only [evalListFun, hl0, ↓reduceIte]
            congr 1; ext i
            cases i using Fin.cases with
            | zero => simp [listToTuple, innerFaceTuple]
            | succ i' =>
                simp only [listToTuple, innerFaceTuple, Fin.val_succ, Fin.val_zero,
                  Nat.not_lt_zero, Nat.succ_ne_zero, ↓reduceIte, List.length_cons]
                have h2 : i'.val + 1 < xs'.length + 1 := by simp at hxs; omega
                have h3 : i'.val + 2 < xs'.length + 2 := by omega
                simp [h2, h3]
          have hdlast : evalListFun k ((a + x_l) :: xs_i) =
              pureTensor k (lastFaceTuple (listToTuple (k + 1) (a :: x :: xs'))) := by
            have hll : ((a + x_l) :: xs_i).length = k + 1 := by simp [hxsi]
            simp only [evalListFun, hll, ↓reduceIte]
            congr 1; ext i
            cases i using Fin.cases with
            | zero =>
                simp only [listToTuple, lastFaceTuple, Fin.val_zero, ↓reduceIte, ↓reduceDIte,
                  List.length_cons, Nat.zero_lt_succ, List.getElem_cons_zero, Fin.val_last,
                  add_comm a x_l, hxs]
                have h1 : k + 1 < k + 2 := by omega
                simp only [h1, ↓reduceDIte, List.getElem_cons_succ]
                simp only [hxs_eq, List.getElem_append_right (by omega : xs_i.length ≤ k), hxsi,
                  Nat.sub_self, List.getElem_singleton]
            | succ i' =>
                simp only [listToTuple, lastFaceTuple, Fin.val_succ, Fin.val_castSucc,
                  Nat.succ_ne_zero, ↓reduceIte, List.length_cons, hxsi, hxs]
                have h2 : i'.val + 1 < k + 1 := by omega
                have h3 : i'.val + 1 < k + 2 := by omega
                simp only [h2, h3, ↓reduceDIte, List.getElem_cons_succ]
                simp only [hxs_eq, List.getElem_append_left (by omega : i'.val < xs_i.length)]
          have hdmid : (∑ j : Fin ((x :: xs').length - 1),
              (-1 : ℂ) ^ j.val • evalListFun k (a :: mergeAt j.val (x :: xs'))) =
              ∑ j : Fin k,
                (-1 : ℂ) ^ j.val •
                  pureTensor k (innerFaceTuple j.succ (listToTuple (k + 1) (a :: x :: xs'))) := by
            have hlen_sub : (x :: xs').length - 1 = k := by omega
            let e : Fin k ≃ Fin ((x :: xs').length - 1) :=
              (Fin.castOrderIso hlen_sub.symm).toEquiv
            rw [← Equiv.sum_comp e]
            apply Finset.sum_congr rfl
            intro j _
            have hjv : (e j).val = j.val := rfl
            have hml : (a :: mergeAt j.val (x :: xs')).length = k + 1 := by
              have := mergeAt_length j.val (x :: xs') (by omega)
              simp; omega
            simp only [hjv, evalListFun, hml, ↓reduceIte, listToTuple_mergeAt k a (x :: xs') j hxs]
          rw [hd0, hdlast, hdmid]

lemma evalList_bRawL {G : Type} [AddCommMonoid G] (k : ℕ) {c : Chain G}
    (hc : ∀ l ∈ c.support, l.length = k + 2) :
    evalList k (bRawL c) = hochschildB (AddMonoidAlgebra ℂ G) k (evalList (k + 1) c) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [bRawL_single, evalList_single, map_smul, evalList_bRawList k l (hc l hl)]

lemma evalList_BRawList {G : Type} [AddCommMonoid G] (k : ℕ) (l : List G)
    (hl : l.length = k + 1) :
    evalList (k + 1) (BRawList l) = connesB (AddMonoidAlgebra ℂ G) k (evalListFun k l) := by
  cases l with
  | nil => simp at hl
  | cons a xs =>
      have hxs : xs.length = k := by simp at hl; omega
      simp only [BRawList, map_sum, map_smul, evalList_single, one_smul, evalListFun, hl,
        ↓reduceIte, connesB, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        cyclicShift_pow_pureTensor, insertOne_pureTensor]
      let e : Fin (k + 1) ≃ Fin (xs.length + 1) :=
        (Fin.castOrderIso (by omega : k + 1 = xs.length + 1)).toEquiv
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro i _
      have hiv : (e i).val = i.val := rfl
      have hclen : ((0 : G) :: cycList (a :: xs) i.val).length = k + 2 := by
        rw [List.length_cons, cycList_eq_drop_append_take (a :: xs) i.val (by simp [hxs])]
        simp [hxs]
      simp only [hiv, hxs, hclen, ↓reduceIte, listToTuple_cons_zero,
        listToTuple_cycList k (a :: xs) hl i.val]

lemma evalList_BRawL {G : Type} [AddCommMonoid G] (k : ℕ) {c : Chain G}
    (hc : ∀ l ∈ c.support, l.length = k + 1) :
    evalList (k + 1) (BRawL c) = connesB (AddMonoidAlgebra ℂ G) k (evalList k c) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  simp only [BRawL_single, evalList_single, map_smul, evalList_BRawList k l (hc l hl)]

lemma cocycle_evalList_eq_detList (m : ℕ) {c : Chain (ℕ →₀ ℤ)}
    (hlen : ∀ l ∈ c.support, l.length = 2 * m + 1)
    (hsum0 : ∀ l ∈ c.support, l.sum = 0) :
    cocycle m (evalList (2 * m) c) = detList (2 * m) (tailL c) := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have hll := hlen l hl
  have hs0 := hsum0 l hl
  cases l with
  | nil => simp at hll
  | cons a xs =>
      have hxs : xs.length = 2 * m := by simp at hll; omega
      simp only [evalList_single, evalListFun, hll, ↓reduceIte, map_smul, cocycle_pureTensor,
        cocycleFun, tailL_single, List.tail_cons, detList_single, detListFun, hxs, ↓reduceDIte,
        smul_eq_mul]
      have htsum : ∑ k : Fin (2 * m + 1), listToTuple (2 * m) (a :: xs) k = 0 := by
        have hlist : ∑ k : Fin (2 * m + 1), listToTuple (2 * m) (a :: xs) k = (a :: xs).sum := by
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_getElem
          · simp [hll]
          · intro idx h1 h2
            simp only [List.getElem_ofFn, listToTuple, h2, ↓reduceDIte]
        rw [hlist, hs0]
      rw [if_pos htsum]
      congr 2
      ext i j
      simp only [detMatrix, Matrix.of_apply, listToTuple, Fin.val_succ, List.length_cons, hxs]
      have hi : i.val + 1 < 2 * m + 1 := by omega
      simp [hi]

lemma cocycle_evalList_zero_of_coord_bound (m k₀ : ℕ) (hk₀ : k₀ < 2 * m)
    {c : Chain (ℕ →₀ ℤ)} (hbound : ∀ l ∈ c.support, ∀ v ∈ l, v k₀ = 0) :
    cocycle m (evalList (2 * m) c) = 0 := by
  have hsum : c = ∑ l ∈ c.support, Finsupp.single l (c l) := (Finsupp.sum_single c).symm
  conv_lhs => rw [hsum]
  simp only [map_sum]
  apply Finset.sum_eq_zero
  intro l hl
  simp only [evalList_single, map_smul, evalListFun]
  split_ifs with hll
  · rw [cocycle_pureTensor, cocycleFun]
    split_ifs
    · rw [Matrix.det_eq_zero_of_column_eq_zero ⟨k₀, hk₀⟩, smul_zero]
      intro i
      simp only [detMatrix, listToTuple, Fin.val_succ]
      have hi : i.val + 1 < l.length := by omega
      simp only [hi, ↓reduceDIte]
      have hmem : l[i.val + 1] ∈ l := List.getElem_mem hi
      simp [hbound l hl _ hmem]
    · simp
  · simp

/-! ### Final Assembly: `Z_total` and `OMA.solution` -/

noncomputable def Z_total : CP0 LaurInf :=
  fun r => ∑ m ∈ Finset.range (r + 1), evalList (2 * r) (Z m r)

lemma Z_total_mem_cp0Cycles : Z_total ∈ cp0Cycles LaurInf := by
  intro r _
  simp only [cpD0, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, Z_total, map_sum]
  rw [Finset.sum_range_succ (fun m => hochschildB LaurInf (2 * r + 1)
    (evalList (2 * (r + 1)) (Z m (r + 1)))) (r + 1)]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro m _
    have hbl : hochschildB LaurInf (2 * r + 1) (evalList (2 * (r + 1)) (Z m (r + 1))) =
        evalList (2 * r + 1) (bRawL (Z m (r + 1))) :=
      (evalList_bRawL (2 * r + 1) (Z_length m (r + 1))).symm
    have hBl : connesB LaurInf (2 * r) (evalList (2 * r) (Z m r)) =
        evalList (2 * r + 1) (BRawL (Z m r)) :=
      (evalList_BRawL (2 * r) (Z_length m r)).symm
    rw [hbl, hBl, ← map_add]
    exact evalList_mem_degen (2 * r + 1) ((Z_cycle m).2 r)
  · have hbl : hochschildB LaurInf (2 * r + 1)
        (evalList (2 * (r + 1)) (Z (r + 1) (r + 1))) =
        evalList (2 * r + 1) (bRawL (Z (r + 1) (r + 1))) :=
      (evalList_bRawL (2 * r + 1) (Z_length (r + 1) (r + 1))).symm
    rw [hbl]
    have h0 : BRawL (Z (r + 1) r) = 0 := by
      rw [Z_zero_of_lt (r + 1) r (by omega), map_zero]
    have hmem : bRawL (Z (r + 1) (r + 1)) ∈ degenChain (ℕ →₀ ℤ) := by
      have := (Z_cycle (r + 1)).2 r
      rwa [h0, add_zero] at this
    exact evalList_mem_degen (2 * r + 1) hmem

lemma cocycle_Z_total (r : ℕ) : cocycle r (Z_total r) = ((2 * r).factorial : ℂ) := by
  simp only [Z_total, map_sum]
  rw [Finset.sum_range_succ]
  have hlt : (∑ m ∈ Finset.range r, cocycle r (evalList (2 * r) (Z m r))) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    have hmr : m < r := Finset.mem_range.mp hm
    exact cocycle_evalList_zero_of_coord_bound r (2 * m) (by omega)
      (fun l hl v hv => Z_coord_bound m r l hl v hv (2 * m) le_rfl)
  rw [hlt, zero_add, cocycle_evalList_eq_detList r (Z_length r r) (Z_diag_sum_zero r),
    detList_Z_diag r]

end MO293090Proof

theorem OMA.solution : type_of% @OMA.S_mo_293090.main := by
  open OMA.S_mo_293090 MO293090Proof in
  refine ⟨Laur, inferInstance, inferInstance, stepHom, LaurInf, inferInstance, inferInstance,
    inclHom, laur_finitePresentation, laur_isDomain, laur_isDirectedColimit,
    Z_total, Z_total_mem_cp0Cycles, ?_, ?_⟩
  · intro n y _ hmem
    have h0 := cocycle_cp0Boundaries (n + 1) (cp0Map (inclHom n) y - Z_total) hmem
    simp only [Pi.sub_apply, map_sub, cp0Map, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, cocycle_algMap_eq_zero n (n + 1) (by omega), cocycle_Z_total,
      zero_sub, neg_eq_zero] at h0
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * (n + 1))) h0
  · intro z ⟨N, hN⟩ _ hmem
    have h0 := cocycle_cp0Boundaries N (z - Z_total) hmem
    simp only [Pi.sub_apply, map_sub, cocycle_eq_zero_of_mem_degen N (z N) (hN N le_rfl),
      cocycle_Z_total, zero_sub, neg_eq_zero] at h0
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * N)) h0
