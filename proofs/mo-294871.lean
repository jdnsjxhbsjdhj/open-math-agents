import OMAStatements.S_mo_294871
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Representation dimension of Aus(K[x]/(x^n))

We prove that for every field `K` and every integer `n ≥ 4`, the representation dimension of the
Auslander algebra `A_n = Aus(K[X]/(X^n))` equals `3`:

1. **Multiplicative basis of `A_n`**: We construct an explicit `K`-basis `eA(i, j, s)`
   (`j ≤ i + s`, `s ≤ j`) of `A_n = End_{R_n}(⨁_{i < n} R_n/(X^{i+1}))^op` with multiplication
   adding shifts `s`.
2. **Upper bound `repDim K A_n ≤ 3`**: We construct `n^2` interval left `A_n`-modules `Q(a, b)`
   (`a, b < n`) containing every indecomposable projective `Q(a, n - 1)` and every indecomposable
   injective `Q(n - 1, b)`, so `M_n = ⨁_{a, b} Q(a, b)` is a finite-dimensional
   generator-cogenerator. Over `Γ_n = End_{A_n}(M_n)^op`, we compute an explicit `K`-basis of
   shifted interval morphisms, construct a functorial Koszul-cube projective resolution of length
   at most `3` for every simple `Γ_n`-module (in every characteristic), and deduce via a radical
   weight filtration that every left `Γ_n`-module has projective dimension at most `3`.
3. **Lower bound `3 ≤ repDim K A_n`**: We prove Auslander's criterion (if
   `gl.dim(End_A(M)^op) ≤ 2` for a finite-dimensional generator-cogenerator `M`, then every
   finite-dimensional `A`-module is a direct summand of `M^r`) and construct for every `m ≥ 1` and
   `n ≥ 4` a `7m`-dimensional left `A_n`-module (supported on the top four vertices) whose
   endomorphism algebra admits a linear functional sending `id` to `1` whose nonvanishing forces
   injectivity, ruling out finite representation type over every field `K`.
-/

namespace MO294871Proof

open CategoryTheory Polynomial OMA.S_mo_294871

universe u

/-! ### Part 1: Explicit multiplicative `K`-basis of `AuslanderAlgebra K n` -/

section ABasis

variable (K : Type u) [Field K] (n : ℕ)

private noncomputable def quotXPowEquiv (m : ℕ) :
    (K[X] ⧸ Ideal.span ({X ^ m} : Set K[X])) ≃ₗ[K] (Fin m → K) :=
  let I : Submodule K K[X] := (Ideal.span ({X ^ m} : Set K[X])).restrictScalars K
  let fwd : K[X] ⧸ Ideal.span ({X ^ m} : Set K[X]) →ₗ[K] (Fin m → K) :=
    Submodule.liftQ I
      { toFun := fun p t => p.coeff t.1
        map_add' := fun p q => by ext t; simp
        map_smul' := fun c p => by ext t; simp }
      (fun p hp => by
        change p ∈ Ideal.span ({X ^ m} : Set K[X]) at hp
        rw [Ideal.mem_span_singleton] at hp
        rcases hp with ⟨q, rfl⟩
        ext t
        simp [Polynomial.coeff_X_pow_mul', show ¬ m ≤ t.1 by omega])
  { toLinearMap := fwd
    invFun := fun v => Ideal.Quotient.mk _ (∑ t : Fin m, C (v t) * X ^ t.1)
    left_inv := fun x => by
      induction x using Quotient.inductionOn' with | h p =>
      change Ideal.Quotient.mk _ (∑ t : Fin m, C (p.coeff t.1) * X ^ t.1) =
        Ideal.Quotient.mk _ p
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      have hdiv : p %ₘ X ^ m + X ^ m * (p /ₘ X ^ m) = p :=
        Polynomial.modByMonic_add_div p (X ^ m)
      have hrem : ∑ t : Fin m, C (p.coeff t.1) * X ^ t.1 = p %ₘ X ^ m := by
        ext k
        rw [finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        by_cases hk : k < m
        · rw [Finset.sum_eq_single ⟨k, hk⟩
            (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm)))
            (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl]
          have hsub : p %ₘ X ^ m = p - X ^ m * (p /ₘ X ^ m) := eq_sub_of_add_eq hdiv
          rw [hsub, coeff_sub, coeff_X_pow_mul', if_neg (by omega), sub_zero]
        · rw [Finset.sum_eq_zero (fun b _ => if_neg (by omega))]
          rcases Nat.eq_zero_or_pos m with rfl | hm
          · simp [modByMonic_one]
          · have hdeg := degree_modByMonic_lt p (monic_X_pow m)
            rw [degree_X_pow] at hdeg
            have hmk : (m : WithBot ℕ) ≤ (k : WithBot ℕ) :=
              Nat.cast_le.mpr (Nat.le_of_not_lt hk)
            exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg hmk)).symm
      refine ⟨-(p /ₘ X ^ m), ?_⟩
      rw [hrem, mul_neg]
      exact eq_neg_of_add_eq_zero_left (by
        calc p %ₘ X ^ m - p + X ^ m * (p /ₘ X ^ m)
            = (p %ₘ X ^ m + X ^ m * (p /ₘ X ^ m)) - p := by ring
          _ = 0 := sub_eq_zero.mpr hdiv)
    right_inv := fun v => by
      ext t
      change (∑ s : Fin m, C (v s) * X ^ s.1).coeff t.1 = v t
      rw [finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single t (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm)))
        (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl] }

private noncomputable def indecEquivQuot (i : Fin n) :
    IndecTruncMod K n i ≃+* (K[X] ⧸ Ideal.span ({X ^ (i.1 + 1)} : Set K[X])) :=
  DoubleQuot.quotQuotEquivQuotOfLE
    ((Ideal.span_singleton_le_span_singleton).mpr (pow_dvd_pow X (by omega)))

private noncomputable def mkIndec (i : Fin n) (p : K[X]) : IndecTruncMod K n i :=
  Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p)

private theorem indecEquivQuot_mk (i : Fin n) (p : K[X]) :
    indecEquivQuot K n i (mkIndec K n i p) = Ideal.Quotient.mk _ p := rfl

private theorem mkIndec_eq_zero_iff (i : Fin n) (p : K[X]) :
    mkIndec K n i p = 0 ↔ X ^ (i.1 + 1) ∣ p := by
  rw [← map_eq_zero_iff (indecEquivQuot K n i) (indecEquivQuot K n i).injective,
    indecEquivQuot_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

private theorem mkIndec_smul (i : Fin n) (q p : K[X]) :
    (Ideal.Quotient.mk _ q : TruncPoly K n) • mkIndec K n i p = mkIndec K n i (q * p) := rfl

private theorem mkIndec_ksmul (i : Fin n) (c : K) (p : K[X]) :
    c • mkIndec K n i p = mkIndec K n i (C c * p) := by
  have h1 : (Ideal.Quotient.mk (Ideal.span ({X ^ n} : Set K[X])) (C c * p)) =
      c • Ideal.Quotient.mk _ p := by
    rw [← Polynomial.smul_eq_C_mul]; rfl
  change c • Submodule.Quotient.mk (p := ((Ideal.span ({X ^ (i.1 + 1)} : Set K[X])).map _))
    (Ideal.Quotient.mk _ p) = Submodule.Quotient.mk (Ideal.Quotient.mk _ (C c * p))
  rw [h1]; rfl

private noncomputable def indecLinearEquiv (i : Fin n) :
    IndecTruncMod K n i ≃ₗ[K] (Fin (i.1 + 1) → K) where
  toFun z := quotXPowEquiv K (i.1 + 1) (indecEquivQuot K n i z)
  map_add' x y := by simp
  map_smul' c x := by
    rcases Quotient.exists_rep x with ⟨r, rfl⟩
    rcases Quotient.exists_rep r with ⟨p, rfl⟩
    change quotXPowEquiv K (i.1 + 1) (indecEquivQuot K n i (c • mkIndec K n i p)) =
      c • quotXPowEquiv K (i.1 + 1) (indecEquivQuot K n i (mkIndec K n i p))
    rw [mkIndec_ksmul, indecEquivQuot_mk, indecEquivQuot_mk]
    have hsm : (Ideal.Quotient.mk (Ideal.span ({X ^ (i.1 + 1)} : Set K[X])) (C c * p)) =
        c • Ideal.Quotient.mk _ p := by rw [← Polynomial.smul_eq_C_mul]; rfl
    rw [hsm, map_smul]
  invFun v := mkIndec K n i (∑ t : Fin (i.1 + 1), C (v t) * X ^ t.1)
  left_inv x := by
    apply (indecEquivQuot K n i).injective
    rw [indecEquivQuot_mk]
    exact (quotXPowEquiv K (i.1 + 1)).left_inv (indecEquivQuot K n i x)
  right_inv v := (quotXPowEquiv K (i.1 + 1)).right_inv v

private theorem indecLinearEquiv_mk (i : Fin n) (p : K[X]) (t : Fin (i.1 + 1)) :
    indecLinearEquiv K n i (mkIndec K n i p) t = p.coeff t.1 := rfl

/-- Basis index type of `A_n`: triples `(i, j, s)` in `Fin n` with `j ≤ i + s` and `s ≤ j`. -/
abbrev ABas : Type :=
  { t : Fin n × Fin n × Fin n // t.2.1.1 ≤ t.1.1 + t.2.2.1 ∧ t.2.2.1 ≤ t.2.1.1 }

variable {n}

private noncomputable def aUnop :
    AuslanderAlgebra K n ≃ₐ[K] (Module.End (TruncPoly K n) (AuslanderGen K n))ᵐᵒᵖ :=
  AlgEquiv.refl

private noncomputable def psiMap (i j : Fin n) (s : ℕ) (hlo : j.1 ≤ i.1 + s) :
    IndecTruncMod K n i →ₗ[TruncPoly K n] IndecTruncMod K n j :=
  Submodule.liftQ _
    (LinearMap.toSpanSingleton (TruncPoly K n) (IndecTruncMod K n j) (mkIndec K n j (X ^ s)))
    (by
      intro r hr
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hr
      rcases hr with ⟨p, hp, rfl⟩
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      change (Ideal.Quotient.mk _ (X ^ (i.1 + 1) * q) : TruncPoly K n) •
        mkIndec K n j (X ^ s) = 0
      rw [mkIndec_smul, mkIndec_eq_zero_iff]
      refine ⟨q * X ^ (i.1 + s - j.1), ?_⟩
      calc X ^ (i.1 + 1) * q * X ^ s = q * X ^ (i.1 + 1 + s) := by ring
        _ = q * (X ^ (j.1 + 1) * X ^ (i.1 + s - j.1)) := by rw [← pow_add]; congr 2; omega
        _ = X ^ (j.1 + 1) * (q * X ^ (i.1 + s - j.1)) := by ring)

private theorem psiMap_mk (i j : Fin n) (s : ℕ) (hlo : j.1 ≤ i.1 + s) (p : K[X]) :
    psiMap K i j s hlo (mkIndec K n i p) = mkIndec K n j (p * X ^ s) := rfl

private noncomputable def psiEndA (b : ABas n) :
    Module.End (TruncPoly K n) (AuslanderGen K n) :=
  (LinearMap.single (R := TruncPoly K n) (φ := IndecTruncMod K n) b.1.2.1).comp
    ((psiMap K b.1.1 b.1.2.1 b.1.2.2.1 b.2.1).comp (LinearMap.proj b.1.1))

private noncomputable def eA (b : ABas n) : AuslanderAlgebra K n :=
  MulOpposite.op (psiEndA K b)

private noncomputable def unopEnd :
    AuslanderAlgebra K n →ₗ[K] Module.End (TruncPoly K n) (AuslanderGen K n) where
  toFun x := MulOpposite.unop x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem unopEnd_eA (b : ABas n) : unopEnd K (eA K b) = psiEndA K b := rfl

private theorem eA_mul (b₁ b₂ : ABas n) :
    eA K b₁ * eA K b₂ =
      if h : b₁.1.2.1 = b₂.1.1 ∧ b₁.1.2.2.1 + b₂.1.2.2.1 ≤ b₂.1.2.1.1 then
        eA K ⟨(b₁.1.1, b₂.1.2.1, ⟨b₁.1.2.2.1 + b₂.1.2.2.1, by have := b₂.1.2.1.2; omega⟩),
          by
            dsimp only
            have := b₁.2.1; have := b₂.2.1
            have : b₁.1.2.1.1 = b₂.1.1.1 := congrArg Fin.val h.1
            omega,
          h.2⟩
      else 0 := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext; intro g; funext k
  rcases Quotient.exists_rep (g b₁.1.1) with ⟨r, hr⟩
  rcases Quotient.exists_rep r with ⟨p, hp⟩
  have hgi : g b₁.1.1 = mkIndec K n b₁.1.1 p := by rw [← hr, ← hp]; rfl
  by_cases hj : b₁.1.2.1 = b₂.1.1
  · by_cases hs : b₁.1.2.2.1 + b₂.1.2.2.1 ≤ b₂.1.2.1.1
    · rw [dif_pos ⟨hj, hs⟩]
      change (psiEndA K b₂ (psiEndA K b₁ g)) k = (psiEndA K _ g) k
      rcases b₁ with ⟨⟨i₁, j₁, s₁⟩, hb₁⟩
      rcases b₂ with ⟨⟨i₂, j₂, s₂⟩, hb₂⟩
      dsimp only at hj hs hgi ⊢
      cases hj
      simp only [psiEndA, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        Pi.single_eq_same, hgi, psiMap_mk, mul_assoc, ← pow_add]
    · rw [dif_neg (fun h => hs h.2)]
      change (psiEndA K b₂ (psiEndA K b₁ g)) k = 0
      rcases b₁ with ⟨⟨i₁, j₁, s₁⟩, hb₁⟩
      rcases b₂ with ⟨⟨i₂, j₂, s₂⟩, hb₂⟩
      dsimp only at hj hs hgi ⊢
      cases hj
      simp only [psiEndA, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        Pi.single_eq_same, hgi, psiMap_mk, mul_assoc, ← pow_add]
      have hz : mkIndec K n j₂ (p * X ^ (s₁.1 + s₂.1)) = 0 :=
        (mkIndec_eq_zero_iff K n j₂ _).mpr (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) p)
      rw [hz, Pi.single_zero, Pi.zero_apply]
  · rw [dif_neg (fun h => hj h.1)]
    change (psiEndA K b₂ (psiEndA K b₁ g)) k = 0
    simp only [psiEndA, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
      Pi.single_eq_of_ne (Ne.symm hj), map_zero, Pi.zero_apply]

private theorem one_eq_sum_eA :
    (1 : AuslanderAlgebra K n) =
      ∑ i : Fin n, eA K ⟨(i, i, ⟨0, Nat.zero_lt_of_lt i.2⟩), by dsimp only; omega,
          by dsimp only; omega⟩ := by
  apply MulOpposite.unop_injective
  change LinearMap.id = unopEnd K (∑ i : Fin n, eA K ⟨(i, i, ⟨0, Nat.zero_lt_of_lt i.2⟩),
      by dsimp only; omega, by dsimp only; omega⟩)
  rw [map_sum]
  apply LinearMap.ext; intro g; funext k
  simp only [LinearMap.id_apply, LinearMap.sum_apply, Finset.sum_apply, unopEnd_eA,
    psiEndA, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
  rw [Finset.sum_eq_single k (fun i _ hi => Pi.single_eq_of_ne hi.symm _)
    (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]
  rcases Quotient.exists_rep (g k) with ⟨r, hr⟩
  rcases Quotient.exists_rep r with ⟨p, hp⟩
  have hgk : g k = mkIndec K n k p := by rw [← hr, ← hp]; rfl
  rw [hgk, psiMap_mk, pow_zero, mul_one]

/-- `{eA K b}` is a `K`-basis of `AuslanderAlgebra K n`. -/
private noncomputable def aBasis : Module.Basis (ABas n) K (AuslanderAlgebra K n) :=
  Module.Basis.mk (v := eA K)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc b
      have h0 : unopEnd K (∑ a : ABas n, c a • eA K a)
          (Pi.single b.1.1 (mkIndec K n b.1.1 1)) b.1.2.1 = 0 := by rw [hc]; rfl
      have h1 := congrFun (congrArg (indecLinearEquiv K n b.1.2.1) h0)
        ⟨b.1.2.2.1, Nat.lt_succ_of_le b.2.2⟩
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply, unopEnd_eA, psiEndA,
        LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply] at h1
      rw [Finset.sum_eq_single b] at h1
      · simp only [Pi.single_eq_same, psiMap_mk, one_mul, indecLinearEquiv_mk,
          coeff_X_pow, if_true, mul_one] at h1
        exact h1
      · intro a _ hab
        rcases a with ⟨⟨ai, aj, as⟩, ha⟩
        rcases b with ⟨⟨bi, bj, bs⟩, hb⟩
        dsimp only at hab ⊢
        by_cases hi : ai = bi
        · cases hi
          by_cases hj : aj = bj
          · cases hj
            have hs : as.1 ≠ bs.1 := fun h =>
              hab (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Fin.ext h))))
            simp [Pi.single_eq_same, psiMap_mk, indecLinearEquiv_mk, coeff_X_pow, hs.symm]
          · simp [Pi.single_eq_of_ne (Ne.symm hj)]
        · rw [Pi.single_eq_of_ne hi, map_zero, Pi.single_zero, Pi.zero_apply, map_zero,
            Pi.zero_apply, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim)
    (by
      intro x _
      let f := unopEnd K x
      let coeff : ABas n → K := fun b =>
        indecLinearEquiv K n b.1.2.1 (f (Pi.single b.1.1 (mkIndec K n b.1.1 1)) b.1.2.1)
          ⟨b.1.2.2.1, Nat.lt_succ_of_le b.2.2⟩
      have hx : x = ∑ b : ABas n, coeff b • eA K b := by
        apply MulOpposite.unop_injective
        change f = unopEnd K (∑ b : ABas n, coeff b • eA K b)
        apply LinearMap.ext; intro g
        rw [← Finset.univ_sum_single g, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases Quotient.exists_rep (g i) with ⟨r, hr⟩
        rcases Quotient.exists_rep r with ⟨p, hp⟩
        have hgi : g i = mkIndec K n i p := by rw [← hr, ← hp]; rfl
        have hsm : Pi.single i (g i) =
            (Ideal.Quotient.mk _ p : TruncPoly K n) • Pi.single i (mkIndec K n i 1) := by
          ext k; by_cases hk : k = i
          · subst hk; simp [hgi, mkIndec_smul]
          · simp [hk]
        rw [hsm, map_smul, map_smul]; congr 1; funext j
        let v := indecLinearEquiv K n j (f (Pi.single i (mkIndec K n i 1)) j)
        have hvan : ∀ t : Fin (j.1 + 1), ¬ j.1 ≤ i.1 + t.1 → v t = 0 := by
          intro t ht
          have hkill : (Ideal.Quotient.mk _ (X ^ (i.1 + 1)) : TruncPoly K n) •
              Pi.single i (mkIndec K n i 1) = 0 := by
            ext k; by_cases hk : k = i
            · subst hk
              simp only [Pi.smul_apply, Pi.single_eq_same, mkIndec_smul, mul_one, Pi.zero_apply]
              exact (mkIndec_eq_zero_iff K n k _).mpr dvd_rfl
            · simp [hk]
          have hfj : (Ideal.Quotient.mk _ (X ^ (i.1 + 1)) : TruncPoly K n) •
              (f (Pi.single i (mkIndec K n i 1)) j) = 0 := by
            have := congrFun (congrArg f hkill) j
            rwa [map_smul, map_zero] at this
          have hrep : f (Pi.single i (mkIndec K n i 1)) j =
              mkIndec K n j (∑ u : Fin (j.1 + 1), C (v u) * X ^ u.1) :=
            ((indecLinearEquiv K n j).left_inv _).symm
          rw [hrep, mkIndec_smul] at hfj
          have hcoeff := congrFun (congrArg (indecLinearEquiv K n j) hfj)
            ⟨i.1 + 1 + t.1, by omega⟩
          rw [indecLinearEquiv_mk, map_zero, Pi.zero_apply, Finset.mul_sum,
            finsetSum_coeff] at hcoeff
          rw [Finset.sum_eq_single t] at hcoeff
          · rw [show X ^ (i.1 + 1) * (C (v t) * X ^ t.1) = C (v t) * X ^ (i.1 + 1 + t.1) by
              rw [pow_add]; ring] at hcoeff
            simpa using hcoeff
          · intro u _ hut
            rw [show X ^ (i.1 + 1) * (C (v u) * X ^ u.1) = C (v u) * X ^ (i.1 + 1 + u.1) by
              rw [pow_add]; ring]
            have hne : i.1 + 1 + t.1 ≠ i.1 + 1 + u.1 := fun h => hut (Fin.ext (by omega))
            simp [coeff_X_pow, show t.1 ≠ u.1 from fun h => hut (Fin.ext h.symm)]
          · intro h; exact (h (Finset.mem_univ _)).elim
        apply (indecLinearEquiv K n j).injective
        ext t
        change v t = _
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, unopEnd_eA, psiEndA, LinearMap.comp_apply,
          LinearMap.proj_apply, LinearMap.single_apply]
        by_cases hlo : j.1 ≤ i.1 + t.1
        · let b₀ : ABas n := ⟨(i, j, ⟨t.1, by omega⟩), hlo, by dsimp only; omega⟩
          rw [Finset.sum_eq_single b₀]
          · simp only [b₀, Pi.single_eq_same, psiMap_mk, one_mul, indecLinearEquiv_mk,
              coeff_X_pow, if_true, mul_one]; rfl
          · intro a _ hab
            rcases a with ⟨⟨ai, aj, as⟩, ha⟩
            dsimp only [b₀] at hab ⊢
            by_cases hi : ai = i
            · cases hi
              by_cases hj : aj = j
              · cases hj
                have hs : t.1 ≠ as.1 := fun h =>
                  hab (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Fin.ext h.symm))))
                simp [Pi.single_eq_same, psiMap_mk, indecLinearEquiv_mk, coeff_X_pow, hs]
              · simp [Pi.single_eq_of_ne (Ne.symm hj)]
            · rw [Pi.single_eq_of_ne hi, map_zero, Pi.single_zero, Pi.zero_apply, map_zero,
                Pi.zero_apply, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [hvan t hlo, Finset.sum_eq_zero]
          intro a _
          rcases a with ⟨⟨ai, aj, as⟩, ha⟩
          dsimp only at ha ⊢
          by_cases hi : ai = i
          · cases hi
            by_cases hj : aj = j
            · cases hj
              have hs : t.1 ≠ as.1 := by omega
              simp [Pi.single_eq_same, psiMap_mk, indecLinearEquiv_mk, coeff_X_pow, hs]
            · simp [Pi.single_eq_of_ne (Ne.symm hj)]
          · rw [Pi.single_eq_of_ne hi, map_zero, Pi.single_zero, Pi.zero_apply, map_zero,
              Pi.zero_apply, mul_zero]
      rw [hx]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))

private theorem aBasis_apply (b : ABas n) : aBasis K b = eA K b := by
  simp [aBasis]

private noncomputable def mkAModule {V : Type u} [AddCommGroup V] [Module K V]
    (act : ABas n → (V →ₗ[K] V))
    (hone : ∑ i : Fin n,
      act ⟨(i, i, ⟨0, Nat.zero_lt_of_lt i.2⟩), by dsimp only; omega, by dsimp only; omega⟩ =
          LinearMap.id)
    (hmul : ∀ b₁ b₂ : ABas n, (act b₁).comp (act b₂) =
      if h : b₁.1.2.1 = b₂.1.1 ∧ b₁.1.2.2.1 + b₂.1.2.2.1 ≤ b₂.1.2.1.1 then
        act ⟨(b₁.1.1, b₂.1.2.1, ⟨b₁.1.2.2.1 + b₂.1.2.2.1, by have := b₂.1.2.1.2; omega⟩),
          by
            dsimp only
            have := b₁.2.1; have := b₂.2.1
            have : b₁.1.2.1.1 = b₂.1.1.1 := congrArg Fin.val h.1; omega, h.2⟩
      else 0) :
    AuslanderAlgebra K n →ₐ[K] Module.End K V := by
  let L : AuslanderAlgebra K n →ₗ[K] Module.End K V := (aBasis K).constr K act
  have hL : ∀ b, L (eA K b) = act b := fun b => by
    simpa only [aBasis_apply] using (aBasis K).constr_basis K act b
  refine AlgHom.ofLinearMap L ?_ ?_
  · rw [one_eq_sum_eA, map_sum]; simp_rw [hL]; exact hone
  · intro x y
    rw [← (aBasis K).sum_repr x, ← (aBasis K).sum_repr y]
    simp only [aBasis_apply, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm,
      map_smul]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    refine congrArg (_ • ·) ?_
    rw [Module.End.mul_eq_comp, hL, hL, hmul, eA_mul]
    split_ifs with h
    · exact hL _
    · exact map_zero L

end ABasis

/-! ### Part 2: Interval modules `Q(a, b)`, generator-cogenerator `M_n`, and `End(M_n)^op` -/

section IntervalModules

variable (K : Type u) [Field K] {n : ℕ}

/-- Basis index type of `Q(a, b)`: pairs `(j, t)` in `Fin n` with `j ≤ b + t` and
`t ≤ min j a`. -/
abbrev QIdx (a b : Fin n) : Type :=
  { p : Fin n × Fin n // p.1.1 ≤ b.1 + p.2.1 ∧ p.2.1 ≤ p.1.1 ∧ p.2.1 ≤ a.1 }

/-- Underlying type of the interval left `A_n`-module `Q(a, b)` (wrapped to carry its own
`Module (AuslanderAlgebra K n)` instance). -/
def QMod (a b : Fin n) : Type u := QIdx a b → K

instance instAddCommGroupQMod (a b : Fin n) : AddCommGroup (QMod K a b) :=
  inferInstanceAs (AddCommGroup (QIdx a b → K))

instance instModuleKQMod (a b : Fin n) : Module K (QMod K a b) :=
  inferInstanceAs (Module K (QIdx a b → K))

instance instFiniteKQMod (a b : Fin n) : Module.Finite K (QMod K a b) :=
  inferInstanceAs (Module.Finite K (QIdx a b → K))

/-- Elementary basis action of `eA K r` on `QMod K a b`: sends `δ(j, t)` to `δ(i, t - s)` if
`r = (i, j, s)`, `s ≤ t`, and `i ≤ b + (t - s)`, and `0` otherwise. -/
private noncomputable def qAct (a b : Fin n) (r : ABas n) : QMod K a b →ₗ[K] QMod K a b where
  toFun v q :=
    if h : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1 then
      v ⟨(r.1.2.1, ⟨q.1.2.1 + r.1.2.2.1, by have := r.1.2.1.2; omega⟩),
        by dsimp only; have := q.2.1; have := r.2.1; have : q.1.1.1 = r.1.1.1 := congrArg Fin.val
             h.1; omega,
        by dsimp only; omega, by dsimp only; omega⟩
    else 0
  map_add' v w := by
    funext q
    by_cases h : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1
    · change (if h : _ then (v + w : QIdx a b → K) _ else 0) =
        (if h : _ then v _ else 0) + (if h : _ then w _ else 0)
      rw [dif_pos h, dif_pos h, dif_pos h]; rfl
    · change (if h : _ then _ else (0 : K)) =
        (if h : _ then _ else 0) + (if h : _ then _ else 0)
      rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' c v := by
    funext q
    by_cases h : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1
    · change (if h : _ then (c • v : QIdx a b → K) _ else 0) = c * (if h : _ then v _ else 0)
      rw [dif_pos h, dif_pos h]; rfl
    · change (if h : _ then _ else (0 : K)) = c * (if h : _ then _ else 0)
      rw [dif_neg h, dif_neg h, mul_zero]

private theorem qAct_single (a b : Fin n) (r : ABas n) (p : QIdx a b) :
    qAct K a b r (Pi.single p (1 : K) : QMod K a b) =
      if h : r.1.2.1 = p.1.1 ∧ r.1.2.2.1 ≤ p.1.2.1 ∧ r.1.1.1 ≤ b.1 + (p.1.2.1 - r.1.2.2.1) then
        (Pi.single ⟨(r.1.1, ⟨p.1.2.1 - r.1.2.2.1, by have := p.1.2.2; omega⟩),
          by dsimp only; exact h.2.2,
          by dsimp only; have := p.2.2.1; have := r.2.1; have : r.1.2.1.1 = p.1.1.1 := congrArg
               Fin.val h.1; omega,
          by dsimp only; have := p.2.2.2; omega⟩ (1 : K) : QMod K a b)
      else 0 := by
  funext q
  by_cases hr : r.1.2.1 = p.1.1 ∧ r.1.2.2.1 ≤ p.1.2.1 ∧ r.1.1.1 ≤ b.1 + (p.1.2.1 - r.1.2.2.1)
  · rw [dif_pos hr]
    let p' : QIdx a b := ⟨(r.1.1, ⟨p.1.2.1 - r.1.2.2.1, by have := p.1.2.2; omega⟩),
      by dsimp only; exact hr.2.2,
      by dsimp only; have := p.2.2.1; have := r.2.1; have : r.1.2.1.1 = p.1.1.1 := congrArg Fin.val
           hr.1; omega,
      by dsimp only; have := p.2.2.2; omega⟩
    change (if hq : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1 then
      (Pi.single p (1 : K) : QIdx a b → K) _ else 0) = (Pi.single p' (1 : K) : QIdx a b → K) q
    by_cases hqp : q = p'
    · have hq : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1 := by
        rw [hqp]; refine ⟨rfl, ?_⟩
        dsimp only [p']; have := p.2.2.1; have := p.2.2.2
        have : r.1.2.1.1 = p.1.1.1 := congrArg Fin.val hr.1; omega
      rw [dif_pos hq, show (Pi.single p' (1 : K) : QIdx a b → K) q = 1 from
          hqp ▸ Pi.single_eq_same p' 1]
      refine (congrArg (Pi.single p (1 : K) : QIdx a b → K) ?_).trans (Pi.single_eq_same p 1)
      have hqt : q.1.2.1 = p.1.2.1 - r.1.2.2.1 := congrArg (fun x : QIdx a b => x.1.2.1) hqp
      apply Subtype.ext; exact Prod.ext hr.1 (Fin.ext (by dsimp only; omega))
    · rw [Pi.single_eq_of_ne hqp]
      split_ifs with hq
      · refine Pi.single_eq_of_ne (M := fun _ : QIdx a b => K) (fun he => ?_) (1 : K)
        apply hqp; apply Subtype.ext; refine Prod.ext hq.1 (Fin.ext ?_)
        have ht : q.1.2.1 + r.1.2.2.1 = p.1.2.1 := congrArg (fun x : QIdx a b => x.1.2.1) he
        dsimp only [p']; omega
      · rfl
  · rw [dif_neg hr]
    change (if hq : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1 then
      (Pi.single p (1 : K) : QIdx a b → K) _ else 0) = 0
    split_ifs with hq
    · refine Pi.single_eq_of_ne (M := fun _ : QIdx a b => K) (fun he => hr ?_) (1 : K)
      have hj : r.1.2.1 = p.1.1 := congrArg (fun x : QIdx a b => x.1.1) he
      have ht : q.1.2.1 + r.1.2.2.1 = p.1.2.1 := congrArg (fun x : QIdx a b => x.1.2.1) he
      have := q.2.1; have : q.1.1.1 = r.1.1.1 := congrArg Fin.val hq.1
      exact ⟨hj, by omega, by omega⟩
    · rfl

private noncomputable def qAlgHom (a b : Fin n) :
    AuslanderAlgebra K n →ₐ[K] Module.End K (QMod K a b) :=
  mkAModule K (qAct K a b)
    (by
      apply LinearMap.ext; intro v; funext q
      rw [LinearMap.sum_apply, LinearMap.id_apply]
      refine (Finset.sum_apply q Finset.univ _).trans ?_
      rw [Finset.sum_eq_single q.1.1]
      · have hq0 : q.1.1 = q.1.1 ∧ q.1.2.1 + 0 ≤ min q.1.1.1 a.1 :=
          ⟨rfl, by have := q.2.2.1; have := q.2.2.2; omega⟩
        change (if h : q.1.1 = q.1.1 ∧ q.1.2.1 + 0 ≤ min q.1.1.1 a.1 then v _ else 0) = v q
        rw [dif_pos hq0]; congr 1
      · intro i _ hi
        change (if h : q.1.1 = i ∧ q.1.2.1 + 0 ≤ min i.1 a.1 then v _ else 0) = 0
        exact dif_neg (fun h => hi h.1.symm)
      · intro h; exact (h (Finset.mem_univ _)).elim)
    (by
      intro r₁ r₂
      apply LinearMap.ext; intro v; funext q
      rcases r₁ with ⟨⟨i₁, j₁, s₁⟩, h1lo, h1hi⟩
      rcases r₂ with ⟨⟨i₂, j₂, s₂⟩, h2lo, h2hi⟩
      dsimp only at h1lo h1hi h2lo h2hi ⊢
      by_cases h12 : j₁ = i₂
      · cases h12
        by_cases hsum : s₁.1 + s₂.1 ≤ j₂.1
        · rw [dif_pos ⟨rfl, hsum⟩]
          change (if h1 : q.1.1 = i₁ ∧ q.1.2.1 + s₁.1 ≤ min j₁.1 a.1 then
              (if h2 : j₁ = j₁ ∧ (q.1.2.1 + s₁.1) + s₂.1 ≤ min j₂.1 a.1 then v _ else 0) else 0) =
            (if h3 : q.1.1 = i₁ ∧ q.1.2.1 + (s₁.1 + s₂.1) ≤ min j₂.1 a.1 then v _ else 0)
          by_cases hq : q.1.1 = i₁ ∧ q.1.2.1 + (s₁.1 + s₂.1) ≤ min j₂.1 a.1
          · have h1 : q.1.1 = i₁ ∧ q.1.2.1 + s₁.1 ≤ min j₁.1 a.1 := ⟨hq.1, by omega⟩
            have h2 : j₁ = j₁ ∧ (q.1.2.1 + s₁.1) + s₂.1 ≤ min j₂.1 a.1 := ⟨rfl, by omega⟩
            rw [dif_pos h1, dif_pos h2, dif_pos hq]
            congr 1; apply Subtype.ext; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
          · rw [dif_neg hq]
            split_ifs with hq1 hq2
            · exact (hq ⟨hq1.1, by omega⟩).elim
            · rfl
            · rfl
        · rw [dif_neg (fun h => hsum h.2)]
          change (if h1 : q.1.1 = i₁ ∧ q.1.2.1 + s₁.1 ≤ min j₁.1 a.1 then
              (if h2 : j₁ = j₁ ∧ (q.1.2.1 + s₁.1) + s₂.1 ≤ min j₂.1 a.1 then v _ else 0) else 0) =
                  0
          split_ifs with hq1 hq2
          · omega
          · rfl
          · rfl
      · rw [dif_neg (fun h => h12 h.1)]
        change (if h1 : q.1.1 = i₁ ∧ q.1.2.1 + s₁.1 ≤ min j₁.1 a.1 then
            (if h2 : j₁ = i₂ ∧ (q.1.2.1 + s₁.1) + s₂.1 ≤ min j₂.1 a.1 then v _ else 0) else 0) = 0
        split_ifs with hq1 hq2
        · exact (h12 hq2.1).elim
        · rfl
        · rfl)

noncomputable instance instModuleAQMod (a b : Fin n) :
    Module (AuslanderAlgebra K n) (QMod K a b) :=
  Module.compHom (QMod K a b) (qAlgHom K a b).toRingHom

instance instIsScalarTowerQMod (a b : Fin n) :
    IsScalarTower K (AuslanderAlgebra K n) (QMod K a b) :=
  ⟨fun c x v => by
    change qAlgHom K a b (c • x) v = c • qAlgHom K a b x v
    rw [map_smul]; rfl⟩

private theorem eA_smul_qMod (a b : Fin n) (r : ABas n) (v : QMod K a b) :
    eA K r • v = qAct K a b r v := by
  have h : (qAlgHom K a b) (eA K r) = qAct K a b r := by
    simpa only [qAlgHom, mkAModule, AlgHom.ofLinearMap_apply, aBasis_apply] using
      (aBasis K).constr_basis K (qAct K a b) r
  exact LinearMap.congr_fun h v

/-- Helper to upgrade a `K`-linear map into an `AuslanderAlgebra K n`-linear map by checking
equivariance on the basis `eA K r`. -/
private noncomputable def mkALinearMap {V W : Type u}
    [AddCommGroup V] [Module K V] [Module (AuslanderAlgebra K n) V]
    [IsScalarTower K (AuslanderAlgebra K n) V]
    [AddCommGroup W] [Module K W] [Module (AuslanderAlgebra K n) W]
    [IsScalarTower K (AuslanderAlgebra K n) W]
    (f : V →ₗ[K] W) (h : ∀ (r : ABas n) (v : V), f (eA K r • v) = eA K r • f v) :
    V →ₗ[AuslanderAlgebra K n] W where
  toFun := f
  map_add' := f.map_add
  map_smul' x v := by
    change f (x • v) = x • f v
    rw [← (aBasis K).sum_repr x]
    simp [aBasis_apply, Finset.sum_smul, smul_assoc, f.map_smul, h]

/-- For `n ≥ 1` and `b_top = n - 1`, the regular left module `A_n` is isomorphic to
`⨁_{a : Fin n} Q(a, n - 1)`. -/
private noncomputable def regEquivProdQ (hn : 0 < n) :
    AuslanderAlgebra K n ≃ₗ[AuslanderAlgebra K n]
      (∀ a : Fin n, QMod K a ⟨n - 1, by omega⟩) := by
  let btop : Fin n := ⟨n - 1, by omega⟩
  let qOf (r : ABas n) : QMod K r.1.2.1 btop :=
    Pi.single ⟨(r.1.1, ⟨r.1.2.1.1 - r.1.2.2.1, by omega⟩),
      by dsimp only [btop]; omega,
      by dsimp only; have := r.2.1; have := r.2.2; omega,
      by dsimp only; omega⟩ (1 : K)
  let toK : AuslanderAlgebra K n →ₗ[K] (∀ a : Fin n, QMod K a btop) :=
    (aBasis K).constr K fun r => Pi.single (M := fun a => QMod K a btop) r.1.2.1 (qOf r)
  have htk : ∀ b : ABas n, toK (eA K b) = Pi.single (M := fun a =>
      QMod K a btop) b.1.2.1 (qOf b) :=
    fun b => by simpa only [toK, aBasis_apply] using (aBasis K).constr_basis K _ b
  let invK : (∀ a : Fin n, QMod K a btop) →ₗ[K] AuslanderAlgebra K n :=
    { toFun := fun f => ∑ b : ABas n,
        f b.1.2.1 ⟨(b.1.1, ⟨b.1.2.1.1 - b.1.2.2.1, by omega⟩),
          by dsimp only [btop]; omega,
          by dsimp only; have := b.2.1; have := b.2.2; omega,
          by dsimp only; omega⟩ • eA K b
      map_add' := fun f g =>
          by simp only [show ∀ (a : Fin n) (x y : QMod K a btop) q,
               (x + y) q = x q + y q from fun _ _ _ _ => rfl, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun c f =>
          by simp only [show ∀ (a : Fin n) (c : K) (x : QMod K a btop) q,
               (c • x) q = c * x q from fun _ _ _ _ => rfl, Pi.smul_apply, mul_smul,
          RingHom.id_apply, Finset.smul_sum] }
  have hlinv : ∀ x, invK (toK x) = x := by
    intro x
    rw [← (aBasis K).sum_repr x]
    simp only [aBasis_apply, map_sum, map_smul]
    refine Finset.sum_congr rfl fun r _ => congrArg ((aBasis K).repr x r • ·) <| by
      rw [htk r]; simp only [invK, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single r]
      · rw [Pi.single_eq_same]; change (Pi.single _ (1 : K) : QIdx _ _ → K) _ • eA K r =
          eA K r; rw [Pi.single_eq_same, one_smul]
      · intro b _ hbr
        by_cases ha : b.1.2.1 = r.1.2.1
        · rcases b with ⟨⟨bi, bj, bs⟩, hb1, hb2⟩; rcases r with ⟨⟨ri, rj, rs⟩, hr1, hr2⟩
          dsimp only at ha hbr hb1 hb2 hr1 hr2 ⊢; cases ha
          rw [Pi.single_eq_same]
          have hne : (⟨(bi, ⟨bj.1 - bs.1, by omega⟩), by dsimp only [btop]; omega,
              by dsimp only; omega, by dsimp only; omega⟩ : QIdx bj btop) ≠
              ⟨(ri, ⟨bj.1 - rs.1, by omega⟩), by dsimp only [btop]; omega, by dsimp only; omega,
                  by dsimp only; omega⟩ := fun h =>
            hbr (Subtype.ext (Prod.ext (congrArg (fun x : QIdx bj btop => x.1.1) h)
              (Prod.ext rfl (Fin.ext (by
                have ht : bj.1 - bs.1 = bj.1 - rs.1 := congrArg (fun x : QIdx bj btop => x.1.2.1) h
                dsimp only; omega)))))
          have hz : qOf ⟨(ri, bj, rs), hr1, hr2⟩ ⟨(bi, ⟨bj.1 - bs.1, by omega⟩),
              by dsimp only [btop]; omega, by dsimp only; omega, by dsimp only; omega⟩ = 0 :=
            Pi.single_eq_of_ne (M := fun _ : QIdx bj btop => K) hne (1 : K)
          rw [hz, zero_smul]
        · rw [Pi.single_eq_of_ne ha]; change (0 : K) • eA K b = 0; exact zero_smul K _
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hrinv : ∀ f, toK (invK f) = f := by
    intro f; funext a q
    have hstep : (toK (invK f)) a q = ∑ b : ABas n, f b.1.2.1 ⟨(b.1.1, ⟨b.1.2.1.1 - b.1.2.2.1,
        by omega⟩), by dsimp only [btop]; omega,
        by dsimp only; have := b.2.1; have := b.2.2; omega,
        by dsimp only; omega⟩ * (Pi.single (M := fun x => QMod K x btop) b.1.2.1 (qOf b) a q) := by
      simp only [invK, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, htk, Finset.sum_apply]
      exact Finset.sum_apply q Finset.univ _
    rw [hstep]
    let b₀ : ABas n := ⟨(q.1.1, a, ⟨a.1 - q.1.2.1, by omega⟩),
      by dsimp only; have := q.2.2.1; have := q.2.2.2; omega, by dsimp only; omega⟩
    rw [Finset.sum_eq_single b₀]
    · rw [Pi.single_eq_same]
      have hq : (⟨(q.1.1, ⟨a.1 - (a.1 - q.1.2.1), by omega⟩),
          by dsimp only [btop]; have := q.1.1.2; omega,
          by dsimp only; have := q.2.2.1; have := q.2.2.2; omega,
          by dsimp only; omega⟩ : QIdx a btop) = q :=
        Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp only; have := q.2.2.2; omega)))
      change f a _ * (Pi.single _ (1 : K) : QMod K a btop) q = f a q
      rw [hq, Pi.single_eq_same, mul_one]
    · intro b _ hb
      by_cases ha : a = b.1.2.1
      · rcases b with ⟨⟨bi, bj, bs⟩, hb1, hb2⟩; dsimp only at ha hb hb1 hb2 ⊢; cases ha
        rw [Pi.single_eq_same]
        have hne : q ≠ ⟨(bi, ⟨a.1 - bs.1, by omega⟩), by dsimp only [btop]; have := bi.2; omega,
            by dsimp only; omega, by dsimp only; omega⟩ := by
          intro h; apply hb; apply Subtype.ext
          have h1 : q.1.1 = bi := congrArg (fun x : QIdx a btop => x.1.1) h
          have h2 : q.1.2.1 = a.1 - bs.1 := congrArg (fun x : QIdx a btop => x.1.2.1) h
          exact Prod.ext h1.symm (Prod.ext rfl (Fin.ext (by dsimp only [b₀]; omega)))
        have hz : qOf ⟨(bi, a, bs), hb1, hb2⟩ q = 0 :=
          Pi.single_eq_of_ne (M := fun _ : QIdx a btop => K) hne (1 : K)
        rw [hz, mul_zero]
      · rw [Pi.single_eq_of_ne ha]; change _ * (0 : K) = 0; rw [mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmap : ∀ (r : ABas n) (x : AuslanderAlgebra K n), toK (eA K r * x) = eA K r • toK x := by
    intro r x
    rw [← (aBasis K).sum_repr x]
    simp only [aBasis_apply, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r' _ => by
      rw [smul_comm (eA K r) ((aBasis K).repr x r')]
      refine congrArg ((aBasis K).repr x r' • ·) ?_
      rw [eA_mul]
      funext a
      change (toK _) a = eA K r • (toK (eA K r') a)
      rw [eA_smul_qMod, htk r']
      by_cases ha : a = r'.1.2.1
      · subst ha
        have htr' := r'.2.2
        rw [Pi.single_eq_same, qAct_single]
        by_cases h : r.1.2.1 = r'.1.1 ∧ r.1.2.2.1 + r'.1.2.2.1 ≤ r'.1.2.1.1
        · rw [dif_pos h, htk, Pi.single_eq_same,
            dif_pos ⟨h.1, by dsimp only; omega, by dsimp only [btop]; have := r.1.1.2; omega⟩]
          dsimp only [qOf]; exact congrArg (fun idx : QIdx r'.1.2.1 btop =>
              (Pi.single idx (1 : K) : QMod K r'.1.2.1 btop)) (Subtype.ext (Prod.ext rfl (Fin.ext
              (by dsimp only; omega))))
        · rw [dif_neg h, map_zero, Pi.zero_apply]
          symm; refine dif_neg ?_
          rintro ⟨h1', h2', _⟩
          exact h ⟨h1', by dsimp only at h2'; omega⟩
      · rw [Pi.single_eq_of_ne ha, map_zero]
        split_ifs with h
        · rw [htk, Pi.single_eq_of_ne ha]
        · rw [map_zero, Pi.zero_apply]
  exact LinearEquiv.ofBijective (mkALinearMap K toK hmap)
    ⟨Function.LeftInverse.injective hlinv, Function.RightInverse.surjective hrinv⟩

/-- Every finite-dimensional left `A_n`-module (for `n ≥ 1`) embeds `A_n`-linearly into a finite
direct sum of copies of `⨁_{b : Fin n} Q(n - 1, b)` (the `K`-linear dual `D(A_n)`). -/
private theorem embed_into_dualQ (hn : 0 < n) (X : Type u)
    [AddCommGroup X] [Module K X] [Module (AuslanderAlgebra K n) X]
    [IsScalarTower K (AuslanderAlgebra K n) X] [Module.Finite K X] :
    ∃ (k : ℕ) (ι : X →ₗ[AuslanderAlgebra K n]
        Fin k → ∀ b : Fin n, QMod K ⟨n - 1, by omega⟩ b),
      Function.Injective ι := by
  let atop : Fin n := ⟨n - 1, by omega⟩
  let bx := Module.finBasis K X
  let m := Module.finrank K X
  let toK : X →ₗ[K] (Fin m → ∀ b : Fin n, QMod K atop b) :=
    { toFun := fun x l b q =>
        bx.repr (eA K ⟨(b, q.1.1, q.1.2), q.2.1, q.2.2.1⟩ • x) l
      map_add' := fun x y =>
          by funext l b q; change bx.repr _ l = bx.repr _ l + bx.repr _ l; simp [smul_add]
      map_smul' := fun c x =>
          by funext l b q; change bx.repr _ l = c * bx.repr _ l; simp [smul_comm (eA K _) c x] }
  refine ⟨m, mkALinearMap K toK ?_, ?_⟩
  · intro r x; funext l b q
    change bx.repr (eA K ⟨(b, q.1.1, q.1.2), q.2.1, q.2.2.1⟩ • (eA K r • x)) l =
      (eA K r • (toK x l b)) q
    rw [← mul_smul, eA_mul, eA_smul_qMod]
    change _ = (if h : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 atop.1 then
      bx.repr (eA K _ • x) l else 0)
    have hmin : min r.1.2.1.1 atop.1 = r.1.2.1.1 := by dsimp [atop]; have := r.1.2.1.2; omega
    by_cases h : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ r.1.2.1.1
    · rw [dif_pos h, dif_pos ⟨h.1, by omega⟩]
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.1, by omega⟩), zero_smul, map_zero,
        Finsupp.zero_apply]
  · intro x y hxy
    have hsub : toK (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact hxy
    refine sub_eq_zero.mp (bx.repr.injective ?_)
    rw [map_zero]; ext l
    have h1 : (x - y) = ∑ b : Fin n, eA K ⟨(b, b, ⟨0, Nat.zero_lt_of_lt b.2⟩),
        by dsimp only; omega, by dsimp only; omega⟩ • (x - y) := by
      rw [← Finset.sum_smul, ← one_eq_sum_eA, one_smul]
    rw [h1, map_sum, Finsupp.finsetSum_apply, Finsupp.zero_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    exact congrFun (congrFun (congrFun hsub l) b)
      ⟨(b, ⟨0, hn⟩), by dsimp only; omega, by dsimp only; omega, by dsimp only [atop]; omega⟩

/-- The explicit finite-dimensional generator-cogenerator `M_n = ⨁_{a, b} Q(a, b)` for `A_n`. -/
abbrev GenCogen (n : ℕ) : Type u :=
  ∀ p : Fin n × Fin n, QMod K p.1 p.2

private noncomputable def genCogenProjTop (hn : 0 < n) :
    GenCogen K n →ₗ[AuslanderAlgebra K n] (∀ a : Fin n, QMod K a ⟨n - 1, by omega⟩) where
  toFun g a := g (a, ⟨n - 1, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem isGeneratorCogenerator_genCogen (hn : 0 < n) :
    IsGeneratorCogenerator K (AuslanderAlgebra K n) (GenCogen K n) := by
  let top : Fin n := ⟨n - 1, by omega⟩
  have hfin : Module.Finite K (GenCogen K n) := inferInstance
  refine ⟨hfin, fun X hX1 hX2 hX3 hX4 hXfin => ?_⟩
  let := hX1; let := hX2; let := hX3; have := hX4; have := hXfin
  refine ⟨?_, ?_⟩
  · let bx := Module.finBasis K X
    let m := Module.finrank K X
    let projReg : GenCogen K n →ₗ[AuslanderAlgebra K n] AuslanderAlgebra K n :=
      (regEquivProdQ K hn).symm.toLinearMap.comp (genCogenProjTop K hn)
    have hproj_surj : Function.Surjective projReg := by
      intro a
      dsimp only [projReg, LinearMap.comp_apply, genCogenProjTop, LinearMap.coe_mk, AddHom.coe_mk]
      generalize regEquivProdQ K hn = rE
      let castB {u v w : Fin n} (h : v = w) : QMod K u v → QMod K u w := fun z => h ▸ z
      let g : GenCogen K n := fun p => if h : p.2 = top then castB h.symm (rE a p.1) else 0
      refine ⟨g, ?_⟩
      have hg : (fun i : Fin n => g (i, top)) = rE a := by
        funext i; dsimp only [g, castB]; rw [dif_pos rfl]
      exact (congrArg rE.symm hg).trans (rE.symm_apply_apply a)
    refine ⟨m,
      { toFun := fun u => ∑ l : Fin m, projReg (u l) • bx l
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a u => by simp [Finset.smul_sum, mul_smul] },
      fun x => ?_⟩
    choose g hg using fun l : Fin m =>
      hproj_surj (algebraMap K (AuslanderAlgebra K n) (bx.repr x l))
    refine ⟨g, ?_⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hg, algebraMap_smul]
    exact bx.sum_repr x
  · rcases embed_into_dualQ K hn X with ⟨m, ι, hι⟩
    let castQ {u v b : Fin n} (h : u = v) :
        QMod K u b →ₗ[AuslanderAlgebra K n] QMod K v b :=
      { toFun := fun x => h ▸ x
        map_add' := fun _ _ => by cases h; rfl
        map_smul' := fun _ _ => by cases h; rfl }
    let inclDual : (∀ b : Fin n, QMod K top b) →ₗ[AuslanderAlgebra K n] GenCogen K n :=
      { toFun := fun f p => if h : p.1 = top then castQ h.symm (f p.2) else 0
        map_add' := fun f g => by funext p; by_cases h : p.1 = top <;> simp [h]
        map_smul' := fun a f => by funext p; by_cases h : p.1 = top <;> simp [h] }
    have hincl : Function.Injective inclDual := by
      intro f g hfg; funext b
      simpa [inclDual, castQ] using congrFun hfg (top, b)
    refine ⟨m,
      { toFun := fun x l => inclDual (ι x l)
        map_add' := fun x y => by funext l; simp
        map_smul' := fun a x => by funext l; simp },
      fun x y hxy => hι (funext fun l => hincl (congrFun hxy l))⟩

/-! #### Explicit `K`-basis of `Γ_n = (End_{A_n}(M_n))^op` -/

/-- Valid shift predicate for basis morphisms `φ_s : Q(a', b') → Q(a, b)`. -/
def GCond (a b a' b' : Fin n) (s : ℕ) : Prop :=
  a'.1 ≤ a.1 + s ∧ b.1 ≤ b'.1 + s ∧ s ≤ a'.1 ∧ s ≤ b.1

instance instDecidableGCond (a b a' b' : Fin n) (s : ℕ) : Decidable (GCond a b a' b' s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Elementary `A_n`-linear map `φ_s : Q(a', b') → Q(a, b)`. -/
private noncomputable def phiHom {a b a' b' : Fin n} (s : ℕ) (hs : GCond a b a' b' s) :
    QMod K a' b' →ₗ[AuslanderAlgebra K n] QMod K a b :=
  mkALinearMap K
    { toFun := fun v q =>
        if h : q.1.2.1 + s ≤ min q.1.1.1 a'.1 then
          v ⟨(q.1.1, ⟨q.1.2.1 + s, by have := q.1.1.2; omega⟩),
            by dsimp only; have := q.2.1; have := hs.2.1; omega, by dsimp only; omega,
                by dsimp only; omega⟩
        else 0
      map_add' := fun v w => by
        funext q
        by_cases h : q.1.2.1 + s ≤ min q.1.1.1 a'.1
        · change (if h : _ then (v + w : QIdx a' b' → K) _ else 0) =
            (if h : _ then v _ else 0) + (if h : _ then w _ else 0)
          rw [dif_pos h, dif_pos h, dif_pos h]; rfl
        · change (if h : _ then _ else (0 : K)) =
            (if h : _ then _ else 0) + (if h : _ then _ else 0)
          rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      map_smul' := fun c v => by
        funext q
        by_cases h : q.1.2.1 + s ≤ min q.1.1.1 a'.1
        · change (if h : _ then (c • v : QIdx a' b' → K) _ else 0) = c * (if h : _ then v _ else 0)
          rw [dif_pos h, dif_pos h]; rfl
        · change (if h : _ then _ else (0 : K)) = c * (if h : _ then _ else 0)
          rw [dif_neg h, dif_neg h, mul_zero] }
    (by
      intro r v; funext q
      simp only [eA_smul_qMod]
      rcases hs with ⟨hs1, hs2, hs3, hs4⟩
      change (if h1 : q.1.2.1 + s ≤ min q.1.1.1 a'.1 then
          (if h2 : q.1.1 = r.1.1 ∧ (q.1.2.1 + s) + r.1.2.2.1 ≤ min r.1.2.1.1 a'.1 then v _ else
              0) else 0) =
        (if h3 : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1 then
          (if h4 : (q.1.2.1 + r.1.2.2.1) + s ≤ min r.1.2.1.1 a'.1 then v _ else 0) else 0)
      by_cases htot : q.1.1 = r.1.1 ∧ q.1.2.1 + s + r.1.2.2.1 ≤ min r.1.2.1.1 a'.1
      · have hL1 : q.1.2.1 + s ≤ min q.1.1.1 a'.1 := by
          have := r.2.1; have : q.1.1.1 = r.1.1.1 := congrArg Fin.val htot.1; omega
        have hR1 : q.1.1 = r.1.1 ∧ q.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1 := ⟨htot.1, by omega⟩
        rw [dif_pos hL1, dif_pos ⟨htot.1, htot.2⟩, dif_pos hR1, dif_pos (by omega)]
        congr 1; apply Subtype.ext; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
      · by_cases h1 : q.1.2.1 + s ≤ min q.1.1.1 a'.1
        · rw [dif_pos h1]
          have hn2 : ¬ (q.1.1 = r.1.1 ∧ (q.1.2.1 + s) + r.1.2.2.1 ≤ min r.1.2.1.1 a'.1) :=
            fun h2 => htot ⟨h2.1, by omega⟩
          rw [dif_neg hn2]; symm; split_ifs with h3 h4
          · exact (htot ⟨h3.1, by omega⟩).elim
          · rfl
          · rfl
        · rw [dif_neg h1]; symm; split_ifs with h3 h4
          · exact (htot ⟨h3.1, by omega⟩).elim
          · rfl
          · rfl)

private theorem phiHom_apply {a b a' b' : Fin n} (s : ℕ) (hs : GCond a b a' b' s)
    (v : QMod K a' b') (q : QIdx a b) :
    phiHom K s hs v q =
      if h : q.1.2.1 + s ≤ min q.1.1.1 a'.1 then
        v ⟨(q.1.1, ⟨q.1.2.1 + s, by have := q.1.1.2; omega⟩),
          by dsimp only; have := q.2.1; have := hs.2.1; omega,
          by dsimp only; omega, by dsimp only; omega⟩
      else 0 := rfl

private theorem phiHom_comp {a b a' b' a'' b'' : Fin n} {s s' : ℕ}
    (hs : GCond a b a' b' s) (hs' : GCond a' b' a'' b'' s') :
    (phiHom K s hs).comp (phiHom K s' hs') =
      if h : s + s' ≤ a''.1 ∧ s + s' ≤ b.1 then
        phiHom K (s + s') ⟨by have := hs.1; have := hs'.1; omega,
          by have := hs.2.1; have := hs'.2.1; omega, h.1, h.2⟩
      else 0 := by
  apply LinearMap.ext; intro v; funext q
  have ⟨hs1, hs2, hs3, hs4⟩ := hs
  have ⟨hs1', hs2', hs3', hs4'⟩ := hs'
  by_cases h : s + s' ≤ a''.1 ∧ s + s' ≤ b.1
  · rw [dif_pos h, LinearMap.comp_apply]
    have hL := phiHom_apply K s hs (phiHom K s' hs' v) q
    have hR := phiHom_apply K (s + s') ⟨by omega, by omega, h.1, h.2⟩ v q
    rw [hL, hR]
    by_cases h3 : q.1.2.1 + (s + s') ≤ min q.1.1.1 a''.1
    · have h1 : q.1.2.1 + s ≤ min q.1.1.1 a'.1 := by omega
      rw [dif_pos h3, dif_pos h1, phiHom_apply K s' hs' v _, dif_pos (by dsimp only; omega)]
      congr 1; apply Subtype.ext; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · rw [dif_neg h3]
      split_ifs with h1
      · rw [phiHom_apply K s' hs' v _]; exact dif_neg (by dsimp only; omega)
      · rfl
  · rw [dif_neg h, LinearMap.comp_apply, phiHom_apply K s hs (phiHom K s' hs' v) q]
    change _ = (0 : K)
    split_ifs with h1
    · rw [phiHom_apply K s' hs' v _]; exact dif_neg (by dsimp only; have := q.2.1; omega)
    · rfl

private theorem qHom_basis_decomp (a b a' b' : Fin n)
    (f : QMod K a' b' →ₗ[AuslanderAlgebra K n] QMod K a b) :
    ∃! c : { s : Fin n // GCond a b a' b' s.1 } → K,
      f = ∑ s, c s • phiHom K s.1.1 s.2 := by
  let qS (p : QIdx a' b') : QMod K a' b' := Pi.single p (1 : K)
  let ptop : QIdx a' b' := ⟨(a', a'), by dsimp only; omega, le_rfl, le_rfl⟩
  let w : QMod K a b := f (qS ptop)
  let mkPt (s : { s : Fin n // GCond a b a' b' s.1 }) : QIdx a b :=
    ⟨(a', ⟨a'.1 - s.1.1, by have := s.2.2.2.1; have := a'.2; omega⟩),
      by dsimp only; have := s.2.2.2.1; have := s.2.2.2.2; omega,
      by dsimp only; omega,
      by dsimp only; have := s.2.1; have := s.2.2.2.1; omega⟩
  let c₀ : { s : Fin n // GCond a b a' b' s.1 } → K := fun s => w (mkPt s)
  have hvan : ∀ q : QIdx a b, q.1.1 = a' → ¬ b.1 ≤ b'.1 + (a'.1 - q.1.2.1) → w q = 0 := by
    intro q hqa hnb
    have hq2 := q.2.2.1
    have hqa' : q.1.1.1 = a'.1 := congrArg Fin.val hqa
    let s : ℕ := a'.1 - q.1.2.1
    have hs_lt : b'.1 + s < b.1 := by omega
    let iv : ℕ := min (b'.1 + 1 + a'.1) (n - 1)
    let rv : ℕ := a'.1 - (iv - b'.1 - 1)
    have hiv : iv < n := by have := b.2; omega
    have hrv : rv < n := by have := a'.2; omega
    let r : ABas n := ⟨(⟨iv, hiv⟩, a', ⟨rv, hrv⟩), by dsimp only; omega, by dsimp only; omega⟩
    have hkill : eA K r • qS ptop = 0 := by
      rw [eA_smul_qMod]; exact (qAct_single K a' b' r ptop).trans (dif_neg (fun h =>
          by dsimp only [r, ptop] at h; omega))
    have hfw : eA K r • w = 0 := by
      change eA K r • f (qS ptop) = 0
      rw [← f.map_smul, hkill, map_zero]
    let q' : QIdx a b := ⟨(⟨iv, hiv⟩, ⟨q.1.2.1 - rv, by have := q.1.2.2; omega⟩),
      by dsimp only; have := b.2; omega, by dsimp only; omega,
          by dsimp only; have := q.2.2.2; omega⟩
    have hq' : (eA K r • w) q' = 0 := congrFun hfw q'
    rw [eA_smul_qMod] at hq'
    change (if h : _ then w _ else 0) = 0 at hq'
    have hcond : q'.1.1 = r.1.1 ∧ q'.1.2.1 + r.1.2.2.1 ≤ min r.1.2.1.1 a.1 := by
      refine ⟨rfl, ?_⟩
      dsimp [q', r]; have := q.2.2.2; have := b.2; omega
    rw [dif_pos hcond] at hq'
    convert hq' using 2
    apply Subtype.ext
    refine Prod.ext hqa (Fin.ext ?_)
    dsimp [q', r]; have := b.2; omega
  have heq : f = ∑ s : { s : Fin n // GCond a b a' b' s.1 }, c₀ s • phiHom K s.1.1 s.2 := by
    have htop : f (qS ptop) =
        (∑ s : { s : Fin n // GCond a b a' b' s.1 }, c₀ s • phiHom K s.1.1 s.2)
          (qS ptop) := by
      funext q
      rw [LinearMap.sum_apply,
        show (∑ d : { s : Fin n // GCond a b a' b' s.1 },
            (c₀ d • phiHom K d.1.1 d.2) (qS ptop)) q =
          ∑ d : { s : Fin n // GCond a b a' b' s.1 }, c₀ d * phiHom K d.1.1 d.2 (qS ptop) q from
          Finset.sum_apply q Finset.univ _]
      by_cases hqa : q.1.1 = a'
      · have hqa' : q.1.1.1 = a'.1 := congrArg Fin.val hqa
        by_cases hgb : b.1 ≤ b'.1 + (a'.1 - q.1.2.1)
        · have hgc : GCond a b a' b' (a'.1 - q.1.2.1) := by
            have := q.2.1; have := q.2.2.1; have := q.2.2.2
            exact ⟨by omega, hgb, by omega, by omega⟩
          let s₀ : { s : Fin n // GCond a b a' b' s.1 } :=
            ⟨⟨a'.1 - q.1.2.1, by have := a'.2; omega⟩, hgc⟩
          rw [Finset.sum_eq_single s₀]
          · have hqa' : q.1.1.1 = a'.1 := congrArg Fin.val hqa
            have hphi : phiHom K s₀.1.1 s₀.2 (qS ptop) q = 1 := by
              rw [phiHom_apply, dif_pos (show q.1.2.1 +
                  s₀.1.1 ≤ min q.1.1.1 a'.1 by dsimp only [s₀]; have := q.2.2.1; omega)]
              exact (congrArg (Pi.single ptop (1 : K) : QIdx a' b' → K) (Subtype.ext (Prod.ext hqa
                (Fin.ext (by dsimp only [s₀, ptop]; have := q.2.2.1; omega))))).trans
                    (Pi.single_eq_same ptop 1)
            change w q = c₀ s₀ * phiHom K s₀.1.1 s₀.2 (qS ptop) q
            rw [hphi, mul_one]
            change w q = w _
            congr 1; apply Subtype.ext
            exact Prod.ext hqa (Fin.ext (by dsimp only [s₀, mkPt]; have := q.2.2.1; omega))
          · intro s _ hss
            have hphi : phiHom K s.1.1 s.2 (qS ptop) q = 0 := by
              rw [phiHom_apply]
              split_ifs with h
              · refine Pi.single_eq_of_ne (M := fun _ : QIdx a' b' => K) (fun he => hss ?_) (1 : K)
                apply Subtype.ext; apply Fin.ext
                have ht : q.1.2.1 + s.1.1 = a'.1 := congrArg (fun x : QIdx a' b' => x.1.2.1) he
                dsimp only [s₀]; omega
              · rfl
            change c₀ s * phiHom K s.1.1 s.2 (qS ptop) q = 0
            rw [hphi, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [show f (qS ptop) q = 0 from hvan q hqa hgb]; symm
          refine Finset.sum_eq_zero fun s _ => ?_
          have hphi : phiHom K s.1.1 s.2 (qS ptop) q = 0 := by
            rw [phiHom_apply]
            split_ifs with h
            · refine Pi.single_eq_of_ne (M := fun _ : QIdx a' b' => K) (fun he => hgb ?_) (1 : K)
              have ht : q.1.2.1 + s.1.1 = a'.1 := congrArg (fun x : QIdx a' b' => x.1.2.1) he
              have := s.2.2.1; omega
            · rfl
          change c₀ s * phiHom K s.1.1 s.2 (qS ptop) q = 0
          rw [hphi, mul_zero]
      · have hw0 : f (qS ptop) q = 0 := by
          let e₀ : ABas n := ⟨(a', a', ⟨0, Nat.zero_lt_of_lt a'.2⟩), by dsimp only; omega,
              by dsimp only; omega⟩
          have hfix : eA K e₀ • qS ptop = qS ptop := by
            rw [eA_smul_qMod]; exact (qAct_single K a' b' e₀ ptop).trans (dif_pos ⟨rfl,
                by dsimp only [e₀, ptop]; omega, by dsimp only [e₀, ptop]; omega⟩)
          rw [← hfix, f.map_smul, eA_smul_qMod]
          change (if h : q.1.1 = a' ∧ _ then _ else 0) = 0
          exact dif_neg (fun h => hqa h.1)
        rw [hw0]; symm
        refine Finset.sum_eq_zero fun s _ => ?_
        have hphi : phiHom K s.1.1 s.2 (qS ptop) q = 0 := by
          rw [phiHom_apply]
          split_ifs with h
          · exact Pi.single_eq_of_ne (M := fun _ : QIdx a' b' => K)
              (fun he => hqa (congrArg (fun x : QIdx a' b' => x.1.1) he)) (1 : K)
          · rfl
        change c₀ s * phiHom K s.1.1 s.2 (qS ptop) q = 0
        rw [hphi, mul_zero]
    let rhs := ∑ s : { s : Fin n // GCond a b a' b' s.1 }, c₀ s • phiHom K s.1.1 s.2
    apply LinearMap.ext; intro v
    have hv : v = ∑ p : QIdx a' b', (v p : K) • qS p := by
      funext q
      have hs : (∑ p : QIdx a' b', (v p : K) • qS p) q = ∑ p : QIdx a' b',
          v p * (Pi.single p (1 : K) : QIdx a' b' → K) q := by
        change (∑ p : QIdx a' b', (v p : K) • (Pi.single p (1 : K) : QIdx a' b' → K)) q = _
        simp [Finset.sum_apply]
      rw [hs, Finset.sum_eq_single q (fun p _ hp =>
          by rw [Pi.single_eq_of_ne hp.symm, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim),
          Pi.single_eq_same, mul_one]
    rw [hv, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hsm : ∀ (g : QMod K a' b' →ₗ[AuslanderAlgebra K n] QMod K a b) (x : K) (u : QMod K a' b'),
        g (x • u) = x • g u := fun g x u => by
      rw [← algebraMap_smul (AuslanderAlgebra K n) x u, g.map_smul, algebraMap_smul]
    rw [hsm f, hsm rhs]; congr 1
    let rp : ABas n := ⟨(p.1.1, a', ⟨a'.1 - p.1.2.1, by have := a'.2; omega⟩),
      by dsimp only; have := p.2.2.1; have := p.2.2.2; omega, by dsimp only; omega⟩
    have hgen : eA K rp • qS ptop = qS p := by
      have hp1 := p.2.1; have hp3 := p.2.2.2
      rw [eA_smul_qMod]; refine (qAct_single K a' b' rp ptop).trans ?_
      rw [dif_pos ⟨rfl, by dsimp only [rp, ptop]; omega, by dsimp only [rp, ptop]; omega⟩]
      exact congrArg (fun idx : QIdx a' b' => (Pi.single idx (1 : K) : QMod K a' b'))
        (Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp only [rp, ptop]; omega))))
    rw [← hgen, f.map_smul, rhs.map_smul, htop]
  refine ⟨c₀, heq, fun c hc => ?_⟩
  funext s
  have hval := congrFun (congrArg (fun g : QMod K a' b' →ₗ[AuslanderAlgebra K n] QMod K a b =>
    g (qS ptop)) (hc.symm.trans heq))
    (mkPt s)
  have heval : ∀ d : { s : Fin n // GCond a b a' b' s.1 } → K,
      (∑ u, d u • phiHom K u.1.1 u.2) (qS ptop)
        (mkPt s) = d s := by
    intro d
    rw [LinearMap.sum_apply,
      show (∑ x : { s : Fin n // GCond a b a' b' s.1 }, (d x • phiHom K x.1.1 x.2) (qS ptop))
          (mkPt s) =
        ∑ x : { s : Fin n // GCond a b a' b' s.1 }, d x * phiHom K x.1.1 x.2 (qS ptop) (mkPt s)
        from Finset.sum_apply (mkPt s) Finset.univ _]
    rw [Finset.sum_eq_single s]
    · have hp : phiHom K s.1.1 s.2 (qS ptop) (mkPt s) = 1 := by
        have hs3 := s.2.2.2.1
        rw [phiHom_apply, dif_pos (by dsimp only [mkPt]; omega)]
        have hpeq : (⟨((mkPt s).1.1, ⟨(mkPt s).1.2.1 + s.1.1,
            by dsimp only [mkPt]; have := a'.2; omega⟩),
            by dsimp only [mkPt]; have := s.2.2.1; have := b'.2; omega,
            by dsimp only [mkPt]; omega, by dsimp only [mkPt]; omega⟩ : QIdx a' b') = ptop :=
          Subtype.ext (Prod.ext rfl (Fin.ext (show a'.1 - s.1.1 + s.1.1 = a'.1 by omega)))
        exact (congrArg (Pi.single ptop (1 : K) : QIdx a' b' → K) hpeq).trans
          (Pi.single_eq_same ptop 1)
      change d s * phiHom K s.1.1 s.2 (qS ptop) (mkPt s) = d s
      rw [hp, mul_one]
    · intro u _ hus
      have hp : phiHom K u.1.1 u.2 (qS ptop) (mkPt s) = 0 := by
        rw [phiHom_apply]
        split_ifs with h
        · refine Pi.single_eq_of_ne (M := fun _ : QIdx a' b' => K) (fun he => hus ?_) (1 : K)
          apply Subtype.ext; apply Fin.ext
          have ht : a'.1 - s.1.1 + u.1.1 = a'.1 := congrArg (fun x : QIdx a' b' => x.1.2.1) he
          have := s.2.2.2.1; omega
        · rfl
      change d u * phiHom K u.1.1 u.2 (qS ptop) (mkPt s) = 0
      rw [hp, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rwa [heval c, heval c₀] at hval

end IntervalModules

/-! ### Part 3: `[1, 3, 3, 1]` Koszul cube resolutions and `repDim K (AuslanderAlgebra K n) ≤ 3` -/

section UpperBound

variable (K : Type u) [Field K] {n : ℕ}

/-- Concrete elementary presentation of projection dimension `≤ m` via syzygies (implies
`HasProjectiveDimensionLE` and is manifestly closed under arbitrary direct sums). -/
private inductive HasElemProjDimLE (Λ : Type u) [Ring Λ] :
    ℕ → ∀ (X : Type u) [AddCommGroup X] [Module Λ X], Prop
  | zero (X : Type u) [AddCommGroup X] [Module Λ X] [Module.Projective Λ X] :
      HasElemProjDimLE Λ 0 X
  | succ {m : ℕ} {P X : Type u} [AddCommGroup P] [Module Λ P] [Module.Projective Λ P]
      [AddCommGroup X] [Module Λ X] (f : P →ₗ[Λ] X) (hf : Function.Surjective f)
      (hker : HasElemProjDimLE Λ m (LinearMap.ker f)) :
      HasElemProjDimLE Λ (m + 1) X

private theorem shortExact_of_surj {Λ : Type u} [Ring Λ]
    {K₀ P X : Type u} [AddCommGroup K₀] [Module Λ K₀]
    [AddCommGroup P] [Module Λ P] [AddCommGroup X] [Module Λ X]
    (i : K₀ →ₗ[Λ] P) (p : P →ₗ[Λ] X)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ x : P, p x = 0 ↔ ∃ y : K₀, i y = x) :
    (ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p)
      (by ext y; exact (hex (i y)).mpr ⟨y, rfl⟩)).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr hi
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hp
  exact := (ShortComplex.moduleCat_exact_iff _).mpr fun x hx => (hex x).mp hx

private theorem hasProjDimLE_of_elem {Λ : Type u} [Ring Λ] {m : ℕ} {X : Type u}
    [AddCommGroup X] [Module Λ X] (h : HasElemProjDimLE Λ m X) :
    HasProjectiveDimensionLE (ModuleCat.of Λ X) m := by
  induction h with
  | zero Y =>
    have : Projective (ModuleCat.of Λ Y) := inferInstance
    infer_instance
  | @succ k P Y _ _ _ _ _ f hf _ ih =>
    have : Projective (ModuleCat.of Λ P) := inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of Λ (LinearMap.ker f)) k := ih
    have hse := shortExact_of_surj (LinearMap.ker f).subtype f Subtype.val_injective hf
      (fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.2⟩)
    change HasProjectiveDimensionLT (ModuleCat.of Λ Y) (k + 2)
    exact hse.hasProjectiveDimensionLT_X₃ (k + 1) inferInstance inferInstance

private theorem hasElemProjDimLE_of_equiv {Λ : Type u} [Ring Λ] {m : ℕ} {U V : Type u}
    [AddCommGroup U] [Module Λ U] [AddCommGroup V] [Module Λ V]
    (e : U ≃ₗ[Λ] V) (h : HasElemProjDimLE Λ m U) :
    HasElemProjDimLE Λ m V := by
  induction h generalizing V with
  | zero W =>
    have : Module.Projective Λ V := Module.Projective.of_equiv e
    exact .zero V
  | @succ k P W _ _ _ _ _ f hf _ ih =>
    exact .succ (e.toLinearMap.comp f) (e.surjective.comp hf)
      (ih (LinearEquiv.ofEq _ _ (by ext q; simp)))

private theorem hasElemProjDimLE_directSum {Λ : Type u} [Ring Λ] {ι : Type u}
    [DecidableEq ι] :
    ∀ (m : ℕ) (N : ι → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module Λ (N i)],
      (∀ i, HasElemProjDimLE Λ m (N i)) → HasElemProjDimLE Λ m (DirectSum ι N)
  | 0, N, _, _, h => by
      have : ∀ i, Module.Projective Λ (N i) := fun i => by cases h i; assumption
      exact .zero (DirectSum ι N)
  | m + 1, N, _, _, h => by
      have hex : ∀ i, ∃ (c : Σ (P : Type u) (_ : AddCommGroup P) (_ : Module Λ P),
          letI := ‹AddCommGroup P›; letI := ‹Module Λ P›; P →ₗ[Λ] N i),
          letI := c.2.1; letI := c.2.2.1
          Module.Projective Λ c.1 ∧ Function.Surjective c.2.2.2 ∧
          HasElemProjDimLE Λ m (LinearMap.ker c.2.2.2) := fun i => by
        cases h i with
        | @succ _ Pi _ h1 h2 hp _ _ fi hfi hki =>
          exact ⟨⟨Pi, h1, h2, fi⟩, hp, hfi, hki⟩
      choose c hPp hfsurj hker using hex
      let P (i : ι) : Type u := (c i).1
      let : ∀ i, AddCommGroup (P i) := fun i => (c i).2.1
      let : ∀ i, Module Λ (P i) := fun i => (c i).2.2.1
      have : ∀ i, Module.Projective Λ (P i) := hPp
      let f (i : ι) : P i →ₗ[Λ] N i := (c i).2.2.2
      let F : DirectSum ι P →ₗ[Λ] DirectSum ι N :=
        DirectSum.toModule Λ ι (DirectSum ι N) fun i => (DirectSum.lof Λ ι N i).comp (f i)
      have hF_apply : ∀ (x : DirectSum ι P) (i : ι), F x i = f i (x i) := by
        intro x
        induction x using DirectSum.induction_on with
        | zero => intro i; simp
        | of j p =>
          intro i
          have hFl : F (DirectSum.of P j p) = DirectSum.of N j (f j p) := by
            rw [← DirectSum.lof_eq_of Λ, DirectSum.toModule_lof, LinearMap.comp_apply,
              DirectSum.lof_eq_of]
          rw [hFl]
          by_cases hij : i = j
          · subst hij; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne j i _ hij, DirectSum.of_eq_of_ne j i _ hij, map_zero]
        | add x y hx hy => intro i; simp [hx i, hy i]
      have hFsurj : Function.Surjective F := by
        intro y
        induction y using DirectSum.induction_on with
        | zero => exact ⟨0, map_zero F⟩
        | of i x =>
          rcases hfsurj i x with ⟨p, rfl⟩
          exact ⟨DirectSum.lof Λ ι P i p,
            DirectSum.toModule_lof (M := P) Λ i p⟩
        | add y₁ y₂ h₁ h₂ =>
          rcases h₁ with ⟨x₁, rfl⟩; rcases h₂ with ⟨x₂, rfl⟩
          exact ⟨x₁ + x₂, map_add F x₁ x₂⟩
      let Kmod (i : ι) : Type u := LinearMap.ker (f i)
      let kerComp (i : ι) : Kmod i →ₗ[Λ] LinearMap.ker F :=
        { toFun := fun z => ⟨DirectSum.lof Λ ι P i z.1, LinearMap.mem_ker.mpr (by
            ext j; rw [hF_apply, DirectSum.zero_apply, DirectSum.lof_eq_of]
            by_cases hij : j = i
            · subst hij; rw [DirectSum.of_eq_same]; exact z.2
            · rw [DirectSum.of_eq_of_ne i j _ hij, map_zero])⟩
          map_add' := fun a b => Subtype.ext (map_add (DirectSum.lof Λ ι P i) a.1 b.1)
          map_smul' := fun r a => Subtype.ext (map_smul (DirectSum.lof Λ ι P i) r a.1) }
      let kerMap : DirectSum ι Kmod →ₗ[Λ] LinearMap.ker F :=
        DirectSum.toModule Λ ι (LinearMap.ker F) kerComp
      have hkerComp : ∀ (w : DirectSum ι Kmod) (j : ι), (kerMap w).1 j = (w j).1 := by
        intro w
        induction w using DirectSum.induction_on with
        | zero => intro j; simp
        | of i z =>
          intro j
          have hkl : (kerMap (DirectSum.of Kmod i z)).1 = DirectSum.of P i z.1 := by
            rw [← DirectSum.lof_eq_of Λ, DirectSum.toModule_lof]
            rfl
          rw [hkl]
          by_cases hij : j = i
          · subst hij; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
          · rw [DirectSum.of_eq_of_ne i j _ hij, DirectSum.of_eq_of_ne i j _ hij]; rfl
        | add u v hu hv => intro j; simp [hu j, hv j]
      have : ∀ (i : ι) (x : P i), Decidable (x ≠ 0) := fun _ x => Classical.dec (x ≠ 0)
      let kerEquiv : DirectSum ι Kmod ≃ₗ[Λ] LinearMap.ker F :=
        LinearEquiv.ofBijective kerMap
          ⟨fun a b hab => by
            ext i : 2
            have := hkerComp (a - b) i
            rw [map_sub, hab, sub_self] at this
            simpa [sub_eq_zero] using this.symm,
           fun ⟨x, hx⟩ => by
            have hxi : ∀ i, f i (x i) = 0 := fun i => by
              rw [← hF_apply x i, LinearMap.mem_ker.mp hx]; rfl
            refine ⟨∑ i ∈ DFinsupp.support x, DirectSum.lof Λ ι Kmod i ⟨x i, hxi i⟩,
                Subtype.ext ?_⟩
            ext j
            rw [show (kerMap (∑ i ∈ DFinsupp.support x, DirectSum.lof Λ ι Kmod i ⟨x i,
                hxi i⟩)).1 j =
                ∑ i ∈ DFinsupp.support x, (DirectSum.of P i (x i)) j by
              rw [map_sum, Submodule.coe_sum]
              have hkc : ∀ i ∈ DFinsupp.support x,
                  (kerMap (DirectSum.lof Λ ι Kmod i ⟨x i, hxi i⟩)).1 = DirectSum.of P i (x i) :=
                fun i _ => congrArg Subtype.val (DirectSum.toModule_lof (M := Kmod) Λ i _)
              rw [Finset.sum_congr rfl hkc]
              exact map_sum (DFinsupp.evalAddMonoidHom j) _ _]
            by_cases hj : j ∈ DFinsupp.support x
            · rw [Finset.sum_eq_single j
                (fun i _ hij => DirectSum.of_eq_of_ne i j _ (Ne.symm hij))
                (fun h => (h hj).elim), DirectSum.of_eq_same]
            · rw [Finset.sum_eq_zero fun i hi =>
                DirectSum.of_eq_of_ne i j _ (fun h => hj (h ▸ hi))]
              symm; simpa [DFinsupp.mem_support_toFun] using hj⟩
      exact .succ F hFsurj
        (hasElemProjDimLE_of_equiv kerEquiv (hasElemProjDimLE_directSum m Kmod hker))

private theorem hasElemProjDimLE_three_of_res {Λ : Type u} [Ring Λ]
    {P₃ P₂ P₁ P₀ S : Type u}
    [AddCommGroup P₃] [Module Λ P₃] [Module.Projective Λ P₃]
    [AddCommGroup P₂] [Module Λ P₂] [Module.Projective Λ P₂]
    [AddCommGroup P₁] [Module Λ P₁] [Module.Projective Λ P₁]
    [AddCommGroup P₀] [Module Λ P₀] [Module.Projective Λ P₀]
    [AddCommGroup S] [Module Λ S]
    (d₃ : P₃ →ₗ[Λ] P₂) (d₂ : P₂ →ₗ[Λ] P₁) (d₁ : P₁ →ₗ[Λ] P₀) (d₀ : P₀ →ₗ[Λ] S)
    (h0 : Function.Surjective d₀)
    (h1 : LinearMap.ker d₀ = LinearMap.range d₁)
    (h2 : LinearMap.ker d₂ = LinearMap.range d₃)
    (h12 : LinearMap.ker d₁ = LinearMap.range d₂)
    (h3 : Function.Injective d₃) :
    HasElemProjDimLE Λ 3 S := by
  let f₁ := d₁.codRestrict (LinearMap.ker d₀) (fun x => h1 ▸ LinearMap.mem_range_self d₁ x)
  have hk1 : LinearMap.ker f₁ = LinearMap.ker d₁ := by ext x; simp [f₁]
  let f₂ := d₂.codRestrict (LinearMap.ker f₁)
    (fun x => by rw [hk1, h12]; exact LinearMap.mem_range_self d₂ x)
  have hk2 : LinearMap.ker f₂ = LinearMap.ker d₂ := by ext x; simp [f₂]
  have heq : P₃ ≃ₗ[Λ] LinearMap.ker f₂ :=
    LinearEquiv.ofBijective
      (d₃.codRestrict _ (fun z => by rw [hk2, h2]; exact LinearMap.mem_range_self d₃ z))
      ⟨fun a b hab => h3 (congrArg Subtype.val hab),
       fun ⟨y, hy⟩ => by rw [hk2, h2] at hy; rcases hy with ⟨z, rfl⟩; exact ⟨z, rfl⟩⟩
  refine .succ d₀ h0 (.succ f₁
    (fun ⟨y, hy⟩ => by rw [h1] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩)
    (.succ f₂
      (fun ⟨y, hy⟩ => by rw [hk1, h12] at hy; rcases hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩)
      (hasElemProjDimLE_of_equiv heq (.zero P₃))))

/-- Opposite endomorphism algebra `Γ_n = (End_{A_n}(M_n))^op` and its basis `eG`. -/
abbrev Gam (n : ℕ) : Type u :=
  (Module.End (AuslanderAlgebra K n) (GenCogen K n))ᵐᵒᵖ

abbrev GBas (n : ℕ) : Type :=
  { t : (Fin n × Fin n) × (Fin n × Fin n) × Fin n //
    GCond t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 }

private noncomputable def phiEndG (p p' : Fin n × Fin n) (s : ℕ)
    (hs : GCond p.1 p.2 p'.1 p'.2 s) :
    Module.End (AuslanderAlgebra K n) (GenCogen K n) :=
  (LinearMap.single (R := AuslanderAlgebra K n)
    (φ := fun q : Fin n × Fin n => QMod K q.1 q.2) p).comp
    ((phiHom K s hs).comp (LinearMap.proj p'))

private noncomputable def eG (g : GBas n) : Gam K n :=
  MulOpposite.op (phiEndG K g.1.1 g.1.2.1 g.1.2.2.1 g.2)

private theorem eG_mul (g₁ g₂ : GBas n) :
    eG K g₁ * eG K g₂ =
      if h : g₁.1.1 = g₂.1.2.1 ∧ g₁.1.2.2.1 + g₂.1.2.2.1 ≤ g₁.1.2.1.1.1 ∧
          g₁.1.2.2.1 + g₂.1.2.2.1 ≤ g₂.1.1.2.1 then
        eG K ⟨(g₂.1.1, g₁.1.2.1, ⟨g₁.1.2.2.1 + g₂.1.2.2.1, by have := g₁.1.2.1.1.2; omega⟩),
          by
            have h1 := g₁.2; have h2 := g₂.2
            dsimp only [GCond] at h1 h2 ⊢
            have ha : g₁.1.1.1.1 = g₂.1.2.1.1.1 := congrArg (fun x => x.1.1) h.1
            have hb : g₁.1.1.2.1 = g₂.1.2.1.2.1 := congrArg (fun x => x.2.1) h.1
            exact ⟨by omega, by omega, h.2.1, h.2.2⟩⟩
      else 0 := by
  apply MulOpposite.unop_injective
  apply LinearMap.ext; intro u; funext r
  rcases g₁ with ⟨⟨p₁, p₁', s₁⟩, hg₁⟩
  rcases g₂ with ⟨⟨p₂, p₂', s₂⟩, hg₂⟩
  dsimp only
  by_cases hp : p₁ = p₂'
  · cases hp
    by_cases hs : s₁.1 + s₂.1 ≤ p₁'.1.1 ∧ s₁.1 + s₂.1 ≤ p₂.2.1
    · rw [dif_pos ⟨rfl, hs⟩]
      change (phiEndG K p₂ p₁ s₂.1 hg₂ (phiEndG K p₁ p₁' s₁.1 hg₁ u)) r =
        (phiEndG K p₂ p₁' (s₁.1 + s₂.1) _ u) r
      simp only [phiEndG, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        Pi.single_eq_same]
      have hc := LinearMap.congr_fun (phiHom_comp K hg₂ hg₁) (u p₁')
      have hs' : s₂.1 + s₁.1 ≤ p₁'.1.1 ∧ s₂.1 + s₁.1 ≤ p₂.2.1 :=
          ⟨(Nat.add_comm s₂.1 s₁.1).trans_le hs.1, (Nat.add_comm s₂.1 s₁.1).trans_le hs.2⟩
      rw [dif_pos hs', LinearMap.comp_apply] at hc
      rw [hc]
      congr 1; funext q
      simp only [phiHom_apply, Nat.add_comm s₂.1 s₁.1]
    · rw [dif_neg (fun h => hs h.2)]
      change (phiEndG K p₂ p₁ s₂.1 hg₂ (phiEndG K p₁ p₁' s₁.1 hg₁ u)) r = 0
      simp only [phiEndG, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
        Pi.single_eq_same]
      have hc := LinearMap.congr_fun (phiHom_comp K hg₂ hg₁) (u p₁')
      have hns' : ¬ (s₂.1 + s₁.1 ≤ p₁'.1.1 ∧ s₂.1 + s₁.1 ≤ p₂.2.1) := fun h =>
          hs ⟨(Nat.add_comm s₁.1 s₂.1).trans_le h.1, (Nat.add_comm s₁.1 s₂.1).trans_le h.2⟩
      rw [dif_neg hns', LinearMap.comp_apply,
        LinearMap.zero_apply] at hc
      rw [hc, Pi.single_zero, Pi.zero_apply]
  · rw [dif_neg (fun h => hp h.1)]
    change (phiEndG K p₂ p₂' s₂.1 hg₂ (phiEndG K p₁ p₁' s₁.1 hg₁ u)) r = 0
    simp only [phiEndG, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply,
      Pi.single_eq_of_ne (Ne.symm hp), map_zero, Pi.zero_apply]

private noncomputable def idemG (hn : 0 < n) (p : Fin n × Fin n) : Gam K n :=
  eG K ⟨(p, p, ⟨0, hn⟩), ⟨Nat.le_add_right p.1.1 0, Nat.le_add_right p.2.1 0, Nat.zero_le p.1.1,
      Nat.zero_le p.2.1⟩⟩

private theorem idemG_mul_idemG (hn : 0 < n) (p q : Fin n × Fin n) :
    idemG K hn p * idemG K hn q = if p = q then idemG K hn p else 0 := by
  simp only [idemG, eG_mul]
  by_cases h : p = q
  · subst h; rw [if_pos rfl, dif_pos ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩]
  · rw [if_neg h, dif_neg (fun h' => h h'.1)]

private theorem unop_finset_sum {ι : Type*} (S : Finset ι) (f : ι → Gam K n) :
    MulOpposite.unop (∑ i ∈ S, f i) = ∑ i ∈ S, MulOpposite.unop (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, MulOpposite.unop_add, ih]

private theorem one_eq_sum_idemG (hn : 0 < n) :
    (1 : Gam K n) = ∑ p : Fin n × Fin n, idemG K hn p := by
  apply MulOpposite.unop_injective
  change LinearMap.id = MulOpposite.unop (∑ p : Fin n × Fin n, idemG K hn p)
  rw [unop_finset_sum K]
  apply LinearMap.ext; intro u; funext r
  simp only [LinearMap.id_apply, LinearMap.sum_apply, Finset.sum_apply, idemG, eG,
    MulOpposite.unop_op, phiEndG, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.single_apply]
  rw [Finset.sum_eq_single r (fun p _ hp => Pi.single_eq_of_ne (Ne.symm hp) _)
    (fun h => (h (Finset.mem_univ _)).elim), Pi.single_eq_same]
  symm; funext q
  rw [phiHom_apply, dif_pos (by have := q.2.2.1; have := q.2.2.2; omega)]
  congr 1

private noncomputable def gBasis : Module.Basis (GBas n) K (Gam K n) :=
  Module.Basis.mk (v := eG K)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc g
      rcases g with ⟨⟨p, p', s₀⟩, hg⟩
      let S := { s : Fin n // GCond p.1 p.2 p'.1 p'.2 s.1 }
      have hzero : ∑ s : S, c ⟨(p, p', s.1), s.2⟩ • phiHom K s.1.1 s.2 = 0 := by
        apply LinearMap.ext; intro v
        have h0 : (MulOpposite.unop (∑ x : GBas n, c x • eG K x))
            (Pi.single p' v) p = 0 := by rw [hc]; rfl
        change _ = (0 : QMod K p.1 p.2)
        have hun_sm : ∀ (a : K) (y : Gam K n), MulOpposite.unop (a • y) = a • MulOpposite.unop y :=
            fun _ _ => rfl
        rw [← h0, unop_finset_sum K Finset.univ (fun x : GBas n => c x • eG K x)]
        simp only [hun_sm, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
          eG, MulOpposite.unop_op, phiEndG, LinearMap.comp_apply,
          LinearMap.proj_apply, LinearMap.single_apply]
        let emb : S → GBas n := fun s => ⟨(p, p', s.1), s.2⟩
        have hinj : Function.Injective emb := fun a b h =>
          Subtype.ext (congrArg (fun x : GBas n => x.1.2.2) h)
        simp only [Pi.smul_apply]
        let term : GBas n → QMod K p.1 p.2 := fun x =>
          c x • (Pi.single (M := fun q : Fin n × Fin n => QMod K q.1 q.2) x.1.1
            (phiHom K x.1.2.2.1 x.2
              (Pi.single (M := fun q : Fin n × Fin n => QMod K q.1 q.2) p' v x.1.2.1)) p)
        have hsub : (∑ x ∈ Finset.univ.image emb, term x) = ∑ x : GBas n, term x :=
          Finset.sum_subset (Finset.subset_univ _) fun x _ hx => by
            by_cases h1 : x.1.1 = p
            · by_cases h2 : x.1.2.1 = p'
              · exfalso; apply hx; rw [Finset.mem_image]
                rcases x with ⟨⟨xp, xp', xs⟩, hxs⟩
                dsimp only at h1 h2; cases h1; cases h2
                exact ⟨⟨xs, hxs⟩, Finset.mem_univ _, rfl⟩
              · dsimp only [term]
                rw [Pi.single_eq_of_ne (M := fun q : Fin n × Fin n => QMod K q.1 q.2) h2,
                  map_zero, Pi.single_zero, Pi.zero_apply, smul_zero]
            · simp [term, Pi.single_eq_of_ne (Ne.symm h1)]
        have himg : (∑ x ∈ Finset.univ.image emb, term x) = ∑ s : S, term (emb s) :=
          Finset.sum_image fun a _ b _ h => hinj h
        have hcong : (∑ s : S, c ⟨(p, p', s.1), s.2⟩ • phiHom K s.1.1 s.2 v) =
            ∑ s : S, term (emb s) := Finset.sum_congr rfl fun s _ => by simp [term, emb]
        exact hcong.trans (himg.symm.trans hsub)
      have huniq := (qHom_basis_decomp K p.1 p.2 p'.1 p'.2 0).unique
        (y₁ := fun s => c ⟨(p, p', s.1), s.2⟩) (y₂ := fun _ => 0) hzero.symm (by simp)
      exact congrFun huniq ⟨s₀, hg⟩)
    (by
      intro x _
      let f := MulOpposite.unop x
      have hblk : ∀ p p' : Fin n × Fin n,
          ∃ c : { s : Fin n // GCond p.1 p.2 p'.1 p'.2 s.1 } → K,
            (LinearMap.proj p).comp (f.comp (LinearMap.single
              (R := AuslanderAlgebra K n)
              (φ := fun q : Fin n × Fin n => QMod K q.1 q.2) p')) =
              ∑ s, c s • phiHom K s.1.1 s.2 :=
        fun p p' => ⟨_, (qHom_basis_decomp K p.1 p.2 p'.1 p'.2 _).choose_spec.1⟩
      choose c hc using hblk
      have hx : x = ∑ g : GBas n, c g.1.1 g.1.2.1 ⟨g.1.2.2, g.2⟩ • eG K g := by
        apply MulOpposite.unop_injective
        change f = MulOpposite.unop _; rw [unop_finset_sum K Finset.univ (fun g : GBas n =>
            c g.1.1 g.1.2.1 ⟨g.1.2.2, g.2⟩ • eG K g)]
        apply LinearMap.ext; intro u; funext p
        have hu : f u p = ∑ p' : Fin n × Fin n, f (Pi.single p' (u p')) p := by
          conv_lhs => rw [← Finset.univ_sum_single u, map_sum, Finset.sum_apply]
        rw [hu]
        have hstep : ∀ p' : Fin n × Fin n, f (Pi.single p' (u p')) p =
            ∑ s : { s : Fin n // GCond p.1 p.2 p'.1 p'.2 s.1 },
              c p p' s • phiHom K s.1.1 s.2 (u p') := fun p' => by
          have := LinearMap.congr_fun (hc p p') (u p')
          simpa [LinearMap.sum_apply, LinearMap.smul_apply] using this
        simp_rw [hstep]
        have hun_sm : ∀ (a : K) (y : Gam K n), MulOpposite.unop (a • y) = a • MulOpposite.unop y :=
            fun _ _ => rfl
        simp only [hun_sm, LinearMap.sum_apply, Finset.sum_apply,
          LinearMap.smul_apply, Pi.smul_apply, eG, MulOpposite.unop_op, phiEndG,
          LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
        let Sig := Σ p' : Fin n × Fin n, { s : Fin n // GCond p.1 p.2 p'.1 p'.2 s.1 }
        have hsig : (∑ p' : Fin n × Fin n, ∑ s : { s : Fin n // GCond p.1 p.2 p'.1 p'.2 s.1 },
            c p p' s • phiHom K s.1.1 s.2 (u p')) =
            ∑ z : Sig, c p z.1 z.2 • phiHom K z.2.1.1 z.2.2 (u z.1) :=
          (Fintype.sum_sigma (f := fun z : Sig =>
              c p z.1 z.2 • phiHom K z.2.1.1 z.2.2 (u z.1))).symm
        rw [hsig]
        let emb : (Σ p' : Fin n × Fin n, { s : Fin n // GCond p.1 p.2 p'.1 p'.2 s.1 }) → GBas n :=
          fun z => ⟨(p, z.1, z.2.1), z.2.2⟩
        have hinj : Function.Injective emb := by
          rintro ⟨p₁, s₁, h₁⟩ ⟨p₂, s₂, h₂⟩ h
          have hp' : p₁ = p₂ := congrArg (fun x : GBas n => x.1.2.1) h
          cases hp'
          have hs' : s₁ = s₂ := congrArg (fun x : GBas n => x.1.2.2) h
          cases hs'; rfl
        symm
        refine (Finset.sum_subset (s₁ :=
            Finset.univ.image emb) (Finset.subset_univ _) ?_).symm.trans ?_
        · intro g _ hg
          by_cases hgp : g.1.1 = p
          · exfalso; apply hg; rw [Finset.mem_image]
            rcases g with ⟨⟨gp, gp', gs⟩, hgs⟩; dsimp only at hgp; cases hgp
            exact ⟨⟨gp', ⟨gs, hgs⟩⟩, Finset.mem_univ _, rfl⟩
          · simp [Pi.single_eq_of_ne (Ne.symm hgp)]
        · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp [emb]
      rw [hx]
      exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩))

private theorem gBasis_apply (g : GBas n) : gBasis K g = eG K g := by simp [gBasis]

/-! #### Indecomposable projectives `PMod p`, simples `SMod p`, and `[1, 3, 3, 1]` Koszul cube -/

/-- Indecomposable projective left `Γ_n`-module `P(p) = Γ_n · idemG p`. -/
abbrev PMod (hn : 0 < n) (p : Fin n × Fin n) : Type u :=
  LinearMap.range (LinearMap.mulRight (Gam K n) (idemG K hn p))

private instance instProjectivePMod (hn : 0 < n) (p : Fin n × Fin n) :
    Module.Projective (Gam K n) (PMod K hn p) := by
  refine Module.Projective.of_split (LinearMap.range (LinearMap.mulRight (Gam K n) (idemG K hn
      p))).subtype
    { toFun := fun x => ⟨x * idemG K hn p, ⟨x, rfl⟩⟩
      map_add' := fun x y => by apply Subtype.ext; exact add_mul x y _
      map_smul' := fun r x => by apply Subtype.ext; exact mul_assoc r x _ } ?_
  ext ⟨y, x, rfl⟩
  change x * idemG K hn p * idemG K hn p = x * idemG K hn p
  rw [mul_assoc, idemG_mul_idemG, if_pos rfl]

/-- Basis index type for `PMod p`: pairs `(p', s)` with `GCond p.1 p.2 p'.1 p'.2 s`. -/
abbrev PBas (p : Fin n × Fin n) : Type :=
  { t : (Fin n × Fin n) × Fin n // GCond p.1 p.2 t.1.1 t.1.2 t.2.1 }

private theorem eG_mul_idemG (hn : 0 < n) (g : GBas n) (p : Fin n × Fin n) :
    eG K g * idemG K hn p = if g.1.1 = p then eG K g else 0 := by
  simp only [idemG, eG_mul]
  by_cases h : g.1.1 = p
  · subst h
    rw [if_pos rfl, dif_pos ⟨rfl, by have := g.2.2.2.1; omega, by have := g.2.2.2.2; omega⟩]
    apply congrArg (eG K); apply Subtype.ext; exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by
        dsimp only; omega)))
  · rw [if_neg h, dif_neg (fun h' => h h'.1)]

private noncomputable def pCoord (hn : 0 < n) (p : Fin n × Fin n) (x : PMod K hn p)
    (t : PBas p) : K :=
  (gBasis K).repr x.1 ⟨(p, t.1.1, t.1.2), t.2⟩

private noncomputable def pMk (hn : 0 < n) (p : Fin n × Fin n) (c : PBas p → K) :
    PMod K hn p :=
  ⟨∑ t : PBas p, c t • eG K ⟨(p, t.1.1, t.1.2), t.2⟩,
    ⟨∑ t : PBas p, c t • eG K ⟨(p, t.1.1, t.1.2), t.2⟩, by
      change (∑ t : PBas p, c t • eG K ⟨(p, t.1.1, t.1.2), t.2⟩) * idemG K hn p = _
      simp [Finset.sum_mul, eG_mul_idemG]⟩⟩

private theorem pCoord_pMk (hn : 0 < n) (p : Fin n × Fin n) (c : PBas p → K) (t : PBas p) :
    pCoord K hn p (pMk K hn p c) t = c t := by
  simp only [pCoord, pMk, map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    smul_eq_mul, ← gBasis_apply, Module.Basis.repr_self]
  rw [Finset.sum_eq_single t]
  · simp
  · intro u _ hut
    have hne : (⟨(p, u.1.1, u.1.2), u.2⟩ : GBas n) ≠ ⟨(p, t.1.1, t.1.2), t.2⟩ := fun h =>
      hut (Subtype.ext (Prod.ext (congrArg (fun z => z.1.2.1) h) (congrArg (fun z => z.1.2.2) h)))
    rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem pMk_pCoord (hn : 0 < n) (p : Fin n × Fin n) (x : PMod K hn p) :
    pMk K hn p (pCoord K hn p x) = x := by
  apply Subtype.ext
  rcases x with ⟨_, z, rfl⟩
  have hyp : (z * idemG K hn p) * idemG K hn p = z * idemG K hn p := by
    rw [mul_assoc, idemG_mul_idemG, if_pos rfl]
  have hsupp : ∀ g : GBas n, g.1.1 ≠ p → (gBasis K).repr (z * idemG K hn p) g = 0 := by
    intro g hgp
    set w := z * idemG K hn p
    have hw : w = ∑ q : GBas n, (gBasis K).repr w q • eG K q := by
      simpa only [gBasis_apply] using ((gBasis K).sum_repr w).symm
    have hmul : w * idemG K hn p = ∑ q : GBas n,
        (if q.1.1 = p then (gBasis K).repr w q else 0) • eG K q := by
      conv_lhs => rw [hw]
      simp only [Finset.sum_mul, smul_mul_assoc, eG_mul_idemG]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [show w * idemG K hn p = w from hyp] at hmul
    have := congrArg (fun u => (gBasis K).repr u g) hmul
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
      ← gBasis_apply, Module.Basis.repr_self, Finsupp.single_apply] at this
    rwa [Finset.sum_eq_single g (fun q _ hqg => by simp [hqg])
      (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, mul_one, if_neg hgp] at this
  set w := z * idemG K hn p
  change ∑ t : PBas p, (gBasis K).repr w ⟨(p, t.1.1, t.1.2), t.2⟩ • eG K ⟨(p, t.1.1, t.1.2), t.2⟩ =
      w
  conv_rhs => rw [← (gBasis K).sum_repr w]
  simp only [gBasis_apply]
  let emb : PBas p → GBas n := fun t => ⟨(p, t.1.1, t.1.2), t.2⟩
  have hinj : Function.Injective emb := fun a b h =>
    Subtype.ext (Prod.ext (congrArg (fun x => x.1.2.1) h) (congrArg (fun x => x.1.2.2) h))
  rw [← Finset.sum_image (f := fun g : GBas n => (gBasis K).repr w g • eG K g)
    (s := Finset.univ) (fun a _ b _ h => hinj h)]
  refine Finset.sum_subset (Finset.subset_univ _) fun g _ hg => ?_
  by_cases hgp : g.1.1 = p
  · exfalso; apply hg; rw [Finset.mem_image]
    rcases g with ⟨⟨gp, gp', gs⟩, hgs⟩; dsimp only at hgp; cases hgp
    exact ⟨⟨(gp', gs), hgs⟩, Finset.mem_univ _, rfl⟩
  · rw [hsupp g hgp, zero_smul]

private theorem pMod_ext_iff (hn : 0 < n) (p : Fin n × Fin n) (x y : PMod K hn p) :
    x = y ↔ ∀ t : PBas p, pCoord K hn p x t = pCoord K hn p y t :=
  ⟨fun h _ => h ▸ rfl, fun h => by
    rw [← pMk_pCoord K hn p x, ← pMk_pCoord K hn p y]; congr 1; exact funext h⟩

/-- Left `Γ_n`-linear map `PMod q → PMod p` given by right multiplication by `eG(p, q, ds)`. -/
private noncomputable def postG (hn : 0 < n) {p q : Fin n × Fin n} (ds : Fin n)
    (hd : GCond p.1 p.2 q.1 q.2 ds.1) :
    PMod K hn q →ₗ[Gam K n] PMod K hn p where
  toFun x := ⟨x.1 * eG K ⟨(p, q, ds), hd⟩,
    ⟨x.1 * eG K ⟨(p, q, ds), hd⟩, by
      change x.1 * eG K ⟨(p, q, ds), hd⟩ * idemG K hn p = x.1 * eG K ⟨(p, q, ds), hd⟩
      rw [mul_assoc, eG_mul_idemG, if_pos rfl]⟩⟩
  map_add' x y := by apply Subtype.ext; exact add_mul x.1 y.1 _
  map_smul' r x := by apply Subtype.ext; exact mul_assoc r x.1 _

private theorem pCoord_postG (hn : 0 < n) {p q : Fin n × Fin n} (ds : Fin n)
    (hd : GCond p.1 p.2 q.1 q.2 ds.1) (x : PMod K hn q) (t : PBas p) :
    pCoord K hn p (postG K hn ds hd x) t =
      if h : ds.1 ≤ t.1.2.1 ∧ GCond q.1 q.2 t.1.1.1 t.1.1.2 (t.1.2.1 - ds.1) then
        pCoord K hn q x ⟨(t.1.1, ⟨t.1.2.1 - ds.1, by omega⟩), h.2⟩
      else 0 := by
  conv_lhs => rw [← pMk_pCoord K hn q x]
  change (gBasis K).repr
    ((∑ u : PBas q, pCoord K hn q x u • eG K ⟨(q, u.1.1, u.1.2), u.2⟩) *
      eG K ⟨(p, q, ds), hd⟩) ⟨(p, t.1.1, t.1.2), t.2⟩ = _
  simp only [Finset.sum_mul, smul_mul_assoc, eG_mul, map_sum, map_smul,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : ds.1 ≤ t.1.2.1 ∧ GCond q.1 q.2 t.1.1.1 t.1.1.2 (t.1.2.1 - ds.1)
  · let u₀ : PBas q := ⟨(t.1.1, ⟨t.1.2.1 - ds.1, by omega⟩), h.2⟩
    rw [dif_pos h, Finset.sum_eq_single u₀]
    · have hsub_eq : u₀.1.2.1 + ds.1 = t.1.2.1 := Nat.sub_add_cancel h.1
      have hok : u₀.1.2.1 + ds.1 ≤ u₀.1.1.1.1 ∧ u₀.1.2.1 + ds.1 ≤ p.2.1 :=
        ⟨hsub_eq.symm ▸ t.2.2.2.1, hsub_eq.symm ▸ t.2.2.2.2⟩
      rw [dif_pos ⟨by trivial, hok⟩, ← gBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
      rw [if_pos (by apply Subtype.ext; exact Prod.ext rfl (Prod.ext rfl (Fin.ext hsub_eq))),
          mul_one]
    · intro u _ hu
      split_ifs with hok
      · rw [← gBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne, mul_zero]
        intro he; apply hu; apply Subtype.ext
        have h1 : u.1.1 = t.1.1 := (congrArg (fun z : GBas n => z.1.2.1) he).symm
        have h2 : u.1.2.1 + ds.1 = t.1.2.1 := (congrArg (fun z : GBas n => z.1.2.2.1) he).symm
        exact Prod.ext h1 (Fin.ext (by dsimp only [u₀]; omega))
      · simp
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · rw [dif_neg h, Finset.sum_eq_zero]
    intro u _
    split_ifs with hok
    · rw [← gBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne, mul_zero]
      intro he; apply h
      have h1 : u.1.1 = t.1.1 := (congrArg (fun z : GBas n => z.1.2.1) he).symm
      have h2 : u.1.2.1 + ds.1 = t.1.2.1 := (congrArg (fun z : GBas n => z.1.2.2.1) he).symm
      refine ⟨by omega, ?_⟩
      rw [show t.1.2.1 - ds.1 = u.1.2.1 by omega, ← h1]; exact u.2
    · simp

/-- Optional guarded projective summand: `PMod (pf h)` if `cond`, else `PUnit`. -/
def OptP (hn : 0 < n) (cond : Prop) [Decidable cond] (pf : cond → Fin n × Fin n) : Type u :=
  if h : cond then PMod K hn (pf h) else PUnit.{u + 1}

noncomputable instance instAddCommGroupOptP (hn : 0 < n) (cond : Prop) [d : Decidable cond]
    (pf : cond → Fin n × Fin n) : AddCommGroup (OptP K hn cond pf) :=
  match d with
  | isTrue h => inferInstanceAs (AddCommGroup (PMod K hn (pf h)))
  | isFalse _ => inferInstanceAs (AddCommGroup PUnit.{u + 1})

noncomputable instance instModuleOptP (hn : 0 < n) (cond : Prop) [d : Decidable cond]
    (pf : cond → Fin n × Fin n) : Module (Gam K n) (OptP K hn cond pf) :=
  match d with
  | isTrue h => inferInstanceAs (Module (Gam K n) (PMod K hn (pf h)))
  | isFalse _ => inferInstanceAs (Module (Gam K n) PUnit.{u + 1})

private instance instProjectiveOptP (hn : 0 < n) (cond : Prop) [d : Decidable cond]
    (pf : cond → Fin n × Fin n) : Module.Projective (Gam K n) (OptP K hn cond pf) :=
  match d with
  | isTrue h => instProjectivePMod K hn (pf h)
  | isFalse _ => inferInstanceAs (Module.Projective (Gam K n) PUnit.{u + 1})

/-- Uniform fiber coordinate of `x : OptP cond pf` at `(p', s)` (shifted by `sh`): equals
`pCoord x (p', s - sh)` when `cond ∧ sh ≤ s ∧ GCond (pf h) p' (s - sh)`, and `0` otherwise. -/
private noncomputable def optVal (hn : 0 < n) {cond : Prop} [d : Decidable cond]
    {pf : cond → Fin n × Fin n} (sh : ℕ) (x : OptP K hn cond pf)
    (p' : Fin n × Fin n) (s : ℕ) : K :=
  match d, x with
  | isTrue h, x =>
    if hs : sh ≤ s ∧ s - sh < n ∧ GCond (pf h).1 (pf h).2 p'.1 p'.2 (s - sh) then
      pCoord K hn (pf h) x ⟨(p', ⟨s - sh, hs.2.1⟩), hs.2.2⟩
    else 0
  | isFalse _, _ => 0

private noncomputable def optMk (hn : 0 < n) {cond : Prop} [d : Decidable cond]
    {pf : cond → Fin n × Fin n} (sh : ℕ) (f : Fin n × Fin n → ℕ → K) :
    OptP K hn cond pf :=
  match d with
  | isTrue h => pMk K hn (pf h) fun t => f t.1.1 (t.1.2.1 + sh)
  | isFalse _ => PUnit.unit

private theorem optVal_optMk (hn : 0 < n) {cond : Prop} [d : Decidable cond]
    {pf : cond → Fin n × Fin n} (sh : ℕ) (f : Fin n × Fin n → ℕ → K)
    (p' : Fin n × Fin n) (s : ℕ) :
    optVal K hn sh (optMk K hn (cond := cond) (pf := pf) sh f) p' s =
      if h : cond then
        dite (sh ≤ s ∧ s - sh < n ∧ GCond (pf h).1 (pf h).2 p'.1 p'.2 (s - sh))
          (fun _ => f p' s) (fun _ => 0)
      else 0 := by
  cases d with
  | isFalse h => simp [optVal, dif_neg h]
  | isTrue h =>
    simp only [optVal, optMk, dif_pos h]
    split_ifs with hs
    · rw [pCoord_pMk]; congr 1; dsimp only; omega
    · rfl

private theorem optVal_zero (hn : 0 < n) {cond : Prop} [d : Decidable cond]
    {pf : cond → Fin n × Fin n} (sh : ℕ) (p' : Fin n × Fin n) (s : ℕ) :
    optVal K hn sh (0 : OptP K hn cond pf) p' s = 0 := by
  cases d with
  | isFalse _ => rfl
  | isTrue h =>
    change (if hs : _ then pCoord K hn (pf h) 0 _ else 0) = 0
    split_ifs with hs
    · simp [pCoord]
    · rfl

private theorem optVal_eq_zero_of_not (hn : 0 < n) {cond : Prop} [d : Decidable cond]
    {pf : cond → Fin n × Fin n} (sh : ℕ) (x : OptP K hn cond pf)
    (p' : Fin n × Fin n) (s : ℕ)
    (hnot : ¬ ∃ h : cond, sh ≤ s ∧ GCond (pf h).1 (pf h).2 p'.1 p'.2 (s - sh)) :
    optVal K hn sh x p' s = 0 := by
  cases d with
  | isFalse _ => rfl
  | isTrue h =>
    simp only [optVal]
    split_ifs with hs
    · exact (hnot ⟨h, hs.1, hs.2.2⟩).elim
    · rfl

private theorem optP_ext (hn : 0 < n) {cond : Prop} [d : Decidable cond]
    {pf : cond → Fin n × Fin n} (sh : ℕ) (x y : OptP K hn cond pf)
    (hxy : ∀ (p' : Fin n × Fin n) (s : ℕ), optVal K hn sh x p' s = optVal K hn sh y p' s) :
    x = y := by
  cases d with
  | isFalse _ => cases x; cases y; rfl
  | isTrue h =>
    refine (pMod_ext_iff K hn (pf h) x y).mpr fun t => ?_
    have ht := hxy t.1.1 (t.1.2.1 + sh)
    have hs : sh ≤ t.1.2.1 + sh ∧ t.1.2.1 + sh - sh < n ∧
        GCond (pf h).1 (pf h).2 t.1.1.1 t.1.1.2 (t.1.2.1 + sh - sh) :=
      ⟨by omega, by simp, by simpa using t.2⟩
    dsimp only [optVal] at ht
    rw [dif_pos hs, dif_pos hs] at ht
    convert ht using 2 <;> (apply Subtype.ext; exact Prod.ext rfl (Fin.ext (by dsimp only; omega)))

private noncomputable def optHom (hn : 0 < n)
    {c₁ : Prop} [d₁ : Decidable c₁] {pf₁ : c₁ → Fin n × Fin n}
    {c₂ : Prop} [d₂ : Decidable c₂] {pf₂ : c₂ → Fin n × Fin n}
    (ds : Fin n)
    (hd : ∀ (h₁ : c₁) (h₂ : c₂), GCond (pf₂ h₂).1 (pf₂ h₂).2 (pf₁ h₁).1 (pf₁ h₁).2 ds.1) :
    OptP K hn c₁ pf₁ →ₗ[Gam K n] OptP K hn c₂ pf₂ :=
  match d₁, d₂ with
  | isTrue h₁, isTrue h₂ => postG K hn ds (hd h₁ h₂)
  | isTrue _, isFalse _ => 0
  | isFalse _, isTrue _ => 0
  | isFalse _, isFalse _ => 0

private theorem optVal_optHom (hn : 0 < n)
    {c₁ : Prop} [d₁ : Decidable c₁] {pf₁ : c₁ → Fin n × Fin n}
    {c₂ : Prop} [d₂ : Decidable c₂] {pf₂ : c₂ → Fin n × Fin n}
    (sh₁ sh₂ : ℕ) (ds : Fin n) (hsh : sh₂ + ds.1 = sh₁)
    (hd : ∀ (h₁ : c₁) (h₂ : c₂), GCond (pf₂ h₂).1 (pf₂ h₂).2 (pf₁ h₁).1 (pf₁ h₁).2 ds.1)
    (x : OptP K hn c₁ pf₁) (p' : Fin n × Fin n) (s : ℕ) :
    optVal K hn sh₂ (optHom K hn ds hd x) p' s =
      if h₂ : c₂ then
        dite (sh₂ ≤ s ∧ s - sh₂ < n ∧ GCond (pf₂ h₂).1 (pf₂ h₂).2 p'.1 p'.2 (s - sh₂))
          (fun _ => optVal K hn sh₁ x p' s) (fun _ => 0)
      else 0 := by
  cases d₂ with
  | isFalse h₂ => simp [optVal, dif_neg h₂]
  | isTrue h₂ =>
    cases d₁ with
    | isTrue h₁ =>
      simp only [optHom, optVal, dif_pos h₂]
      split_ifs with hs₂ hs₁
      · have hds0 : ds.1 ≤ s - sh₂ := by omega
        have hsd : s - sh₂ - ds.1 = s - sh₁ := by omega
        refine (pCoord_postG K hn ds (hd h₁ h₂) x _).trans ?_
        rw [dif_pos ⟨hds0, hsd.symm ▸ hs₁.2.2⟩]
        congr 1; apply Subtype.ext; exact Prod.ext rfl (Fin.ext hsd)
      · refine (pCoord_postG K hn ds (hd h₁ h₂) x _).trans (dif_neg ?_)
        rintro ⟨hds, hgc⟩
        have hds' : ds.1 ≤ s - sh₂ := hds
        have hsd : s - sh₁ = s - sh₂ - ds.1 := by omega
        exact hs₁ ⟨by omega, by have := hgc.2.2.1; have := p'.1.2; omega, hsd.symm ▸ hgc⟩
      · rfl
    | isFalse _ =>
      simp only [optHom, optVal, dif_pos h₂]
      split_ifs with hs₂
      · change pCoord K hn (pf₂ h₂) 0 _ = 0; simp [pCoord]
      · rfl

private theorem optVal_add (hn : 0 < n) {c : Prop} [d : Decidable c] {pf : c → Fin n × Fin n}
    (sh : ℕ) (x y : OptP K hn c pf) (p' : Fin n × Fin n) (s : ℕ) :
    optVal K hn sh (x + y) p' s = optVal K hn sh x p' s + optVal K hn sh y p' s := by
  cases d with
  | isFalse _ => simp [optVal]
  | isTrue h =>
    change (if hs : _ then pCoord K hn (pf h) (x + y) _ else 0) =
      (if hs : _ then pCoord K hn (pf h) x _ else 0) +
      (if hs : _ then pCoord K hn (pf h) y _ else 0)
    split_ifs with hs
    · change (gBasis K).repr (x.1 + y.1) _ = _; simp [pCoord]
    · simp

private theorem optVal_neg (hn : 0 < n) {c : Prop} [d : Decidable c] {pf : c → Fin n × Fin n}
    (sh : ℕ) (x : OptP K hn c pf) (p' : Fin n × Fin n) (s : ℕ) :
    optVal K hn sh (-x) p' s = - optVal K hn sh x p' s := by
  cases d with
  | isFalse _ => simp [optVal]
  | isTrue h =>
    change (if hs : _ then pCoord K hn (pf h) (-x) _ else 0) =
      - (if hs : _ then pCoord K hn (pf h) x _ else 0)
    split_ifs with hs
    · change (gBasis K).repr (-x.1) _ = _; simp [pCoord]
    · simp

private theorem optVal_sub (hn : 0 < n) {c : Prop} [d : Decidable c] {pf : c → Fin n × Fin n}
    (sh : ℕ) (x y : OptP K hn c pf) (p' : Fin n × Fin n) (s : ℕ) :
    optVal K hn sh (x - y) p' s = optVal K hn sh x p' s - optVal K hn sh y p' s := by
  rw [sub_eq_add_neg, optVal_add, optVal_neg, sub_eq_add_neg]

/-- Weight function on `GBas n`: `wt g = 0` iff `g` is a vertex idempotent `(p, p, 0)`. -/
private def gWt (g : GBas n) : ℕ :=
  g.1.2.2.1 + (g.1.1.1.1 + g.1.2.2.1 - g.1.2.1.1.1) + (g.1.2.1.2.1 + g.1.2.2.1 - g.1.1.2.1)

private theorem gWt_eq_zero_iff (g : GBas n) :
    gWt g = 0 ↔ g.1.1 = g.1.2.1 ∧ g.1.2.2.1 = 0 := by
  refine ⟨fun h => ?_, fun ⟨hp, hs⟩ => by simp [gWt, hp, hs]⟩
  have h1 := g.2.1; have h2 := g.2.2.1
  unfold gWt at h
  refine ⟨Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)), by omega⟩

private theorem gWt_le (g : GBas n) : gWt g ≤ 5 * n := by
  unfold gWt
  have := g.1.2.2.2; have := g.1.1.1.2; have := g.1.2.1.2.2
  omega

/-- Simple left `Γ_n`-module `S(p)` at vertex `p : Fin n × Fin n`. -/
def SMod (_p : Fin n × Fin n) : Type u := K

instance instAddCommGroupSMod (p : Fin n × Fin n) : AddCommGroup (SMod K p) :=
  inferInstanceAs (AddCommGroup K)

instance instModuleKSMod (p : Fin n × Fin n) : Module K (SMod K p) :=
  inferInstanceAs (Module K K)

private noncomputable def sAlgHom (hn : 0 < n) (p : Fin n × Fin n) :
    Gam K n →ₐ[K] Module.End K (SMod K p) := by
  let act : GBas n → Module.End K (SMod K p) := fun g =>
    if g.1.1 = p ∧ g.1.2.1 = p ∧ g.1.2.2.1 = 0 then LinearMap.id else 0
  let L : Gam K n →ₗ[K] Module.End K (SMod K p) := (gBasis K).constr K act
  have hL : ∀ g, L (eG K g) = act g := fun g => by
    simpa only [gBasis_apply] using (gBasis K).constr_basis K act g
  refine AlgHom.ofLinearMap L ?_ ?_
  · rw [one_eq_sum_idemG K hn, map_sum]
    rw [Finset.sum_eq_single p
      (fun q _ hq => by rw [idemG, hL]; exact if_neg (fun h => hq h.1))
      (fun h => (h (Finset.mem_univ _)).elim), idemG, hL]
    exact if_pos ⟨rfl, rfl, rfl⟩
  · intro x y
    rw [← (gBasis K).sum_repr x, ← (gBasis K).sum_repr y]
    simp only [gBasis_apply, Finset.mul_sum, Finset.sum_mul, map_sum, smul_mul_smul_comm, map_smul]
    refine Finset.sum_congr rfl fun g₂ _ => Finset.sum_congr rfl fun g₁ _ => ?_
    exact congrArg (((gBasis K).repr x g₁ * (gBasis K).repr y g₂) • ·) (by
        rw [Module.End.mul_eq_comp, hL, hL, eG_mul]
        by_cases h1 : g₁.1.1 = p ∧ g₁.1.2.1 = p ∧ g₁.1.2.2.1 = 0
        · by_cases h2 : g₂.1.1 = p ∧ g₂.1.2.1 = p ∧ g₂.1.2.2.1 = 0
          · rw [dif_pos ⟨h1.1.trans h2.2.1.symm, by rw [h1.2.2, h2.2.2]; exact Nat.zero_le _,
              by rw [h1.2.2, h2.2.2]; exact Nat.zero_le _⟩, hL]
            simp [act, h1, h2]
          · simp only [act, if_pos h1, if_neg h2, LinearMap.comp_zero]
            split_ifs with hm
            · rw [hL]; exact if_neg fun h3 => h2 ⟨h3.1, hm.1.symm.trans h1.1,
                by have h3s := h3.2.2; dsimp only at h3s; omega⟩
            · exact map_zero L
        · simp only [act, if_neg h1, LinearMap.zero_comp]
          split_ifs with hm
          · rw [hL]; refine if_neg fun h3 => h1 ?_
            have hs1 : g₁.1.2.2.1 = 0 := by have h3s := h3.2.2; dsimp only at h3s; omega
            have hg1 := g₁.2; have hg2 := g₂.2
            have : g₁.1.1.1.1 = g₂.1.2.1.1.1 := congrArg (fun z => z.1.1) hm.1
            have : g₁.1.1.2.1 = g₂.1.2.1.2.1 := congrArg (fun z => z.2.1) hm.1
            have : g₁.1.2.1.1.1 = p.1.1 := congrArg (fun z => z.1.1) h3.2.1
            have : g₁.1.2.1.2.1 = p.2.1 := congrArg (fun z => z.2.1) h3.2.1
            have : g₂.1.1.1.1 = p.1.1 := congrArg (fun z => z.1.1) h3.1
            have : g₂.1.1.2.1 = p.2.1 := congrArg (fun z => z.2.1) h3.1
            dsimp only [GCond] at hg1 hg2
            have hs2 : g₂.1.2.2.1 = 0 := by have h3s := h3.2.2; dsimp only at h3s; omega
            exact ⟨Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)), h3.2.1, hs1⟩
          · exact map_zero L)

private noncomputable abbrev instModuleGamSMod (hn : 0 < n) (p : Fin n × Fin n) :
    Module (Gam K n) (SMod K p) :=
  Module.compHom (SMod K p) (sAlgHom K hn p).toRingHom

/-- The `[1, 3, 3, 1]` Koszul cube projective resolution proves `HasElemProjDimLE 3 (SMod K p)`
for every `p = (a, b) : Fin n × Fin n` (whenever `n ≥ 2`). -/
private theorem hasElemProjDimLE_sMod (hn2 : 2 ≤ n) (p : Fin n × Fin n) :
    letI := instModuleGamSMod K (by omega : 0 < n) p
    HasElemProjDimLE (Gam K n) 3 (SMod K p) := by
  have hn : 0 < n := by omega
  let := instModuleGamSMod K hn p
  rcases p with ⟨a, b⟩
  let f0 : Fin n := ⟨0, hn⟩
  let f1 : Fin n := ⟨1, hn2⟩
  let ap : Fin n := ⟨min (a.1 + 1) (n - 1), by omega⟩
  -- Summand guards and vertex pairs
  let c0 : Prop := True
  let p0 : c0 → Fin n × Fin n := fun _ => (a, b)
  let c11 : Prop := 0 < a.1
  let p11 : c11 → Fin n × Fin n := fun h => (⟨a.1 - 1, by omega⟩, b)
  let c12 : Prop := b.1 + 1 < n
  let p12 : c12 → Fin n × Fin n := fun h => (a, ⟨b.1 + 1, h⟩)
  let c13 : Prop := 0 < b.1
  let p13 : c13 → Fin n × Fin n := fun h => (ap, ⟨b.1 - 1, by omega⟩)
  let c21 : Prop := 0 < a.1 ∧ b.1 + 1 < n
  let p21 : c21 → Fin n × Fin n := fun h => (⟨a.1 - 1, by omega⟩, ⟨b.1 + 1, h.2⟩)
  let c22 : Prop := 0 < b.1
  let p22 : c22 → Fin n × Fin n := fun h => (a, ⟨b.1 - 1, by omega⟩)
  let c23 : Prop := b.1 + 1 < n
  let p23 : c23 → Fin n × Fin n := fun _ => (ap, b)
  let c3 : Prop := b.1 + 1 < n
  let p3 : c3 → Fin n × Fin n := fun _ => (a, b)
  -- Projective modules P₀, P₁, P₂, P₃
  let P₀ := OptP K hn c0 p0
  let P₁ := OptP K hn c11 p11 × OptP K hn c12 p12 × OptP K hn c13 p13
  let P₂ := OptP K hn c21 p21 × OptP K hn c22 p22 × OptP K hn c23 p23
  let P₃ := OptP K hn c3 p3
  -- Augmentation d₀ : P₀ → SMod K (a, b)
  let d₀ : P₀ →ₗ[Gam K n] SMod K (a, b) :=
    { toFun := fun x => optVal K hn 0 x (a, b) 0
      map_add' := fun x y => optVal_add K hn 0 x y (a, b) 0
      map_smul' := fun r x => by
        have hval : ∀ w : P₀, optVal K hn 0 w (a, b) 0 =
            (gBasis K).repr (show PMod K hn (a, b) from w).1
              ⟨((a, b), (a, b), f0), by dsimp only [GCond, f0]; omega⟩ := fun w => by
          change (if hs : 0 ≤ 0 ∧ 0 - 0 < n ∧ GCond a b a b (0 - 0) then pCoord K hn (a,
              b) w _ else 0) = _
          rw [dif_pos ⟨le_rfl, hn, by simp only [GCond]; omega⟩]; rfl
        change optVal K hn 0 (r • x) (a, b) 0 = sAlgHom K hn (a, b) r (optVal K hn 0 x (a, b) 0)
        rw [hval (r • x), hval x]
        set xm : PMod K hn (a, b) := x
        change (gBasis K).repr (r * xm.1) _ = sAlgHom K hn (a, b) r ((gBasis K).repr xm.1 _)
        rw [← (gBasis K).sum_repr r, ← pMk_pCoord K hn (a, b) xm]
        change (gBasis K).repr
          ((∑ g, (gBasis K).repr r g • gBasis K g) *
            (∑ t : PBas (a, b), pCoord K hn (a, b) xm t • eG K ⟨((a, b), t.1.1, t.1.2), t.2⟩)) _ =
          sAlgHom K hn (a, b) (∑ g, (gBasis K).repr r g • gBasis K g)
            (pCoord K hn (a, b) (pMk K hn (a, b) (pCoord K hn (a, b) xm))
              ⟨((a, b), f0), by dsimp [GCond, f0]; omega⟩)
        rw [pCoord_pMk]
        simp only [gBasis_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum,
          map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        have hrhs_app : ∀ (F : GBas n → Module.End K (SMod K (a, b))) (c : GBas n → K)
            (v : SMod K (a, b)),
            (show K from (∑ g : GBas n, c g • F g) v) =
              ∑ g : GBas n, c g * (show K from F g v) := fun F c v => by
          rw [LinearMap.sum_apply]; rfl
        refine Eq.trans ?_
          (hrhs_app (fun g => sAlgHom K hn (a, b) (eG K g)) (fun g => (gBasis K).repr r g) _).symm
        refine Finset.sum_congr rfl fun g _ => ?_
        have hpull : ∀ (f : PBas (a, b) → K),
            (∑ t : PBas (a, b), (gBasis K).repr r g * pCoord K hn (a, b) xm t * f t) =
              (gBasis K).repr r g * ∑ t : PBas (a, b), pCoord K hn (a, b) xm t * f t := fun f => by
          simp_rw [mul_assoc, ← Finset.mul_sum]
        rw [hpull]; congr 1
        have hact : sAlgHom K hn (a, b) (eG K g) =
            if g.1.1 = (a, b) ∧ g.1.2.1 = (a, b) ∧ g.1.2.2.1 = 0 then LinearMap.id else 0 := by
          rw [sAlgHom, AlgHom.ofLinearMap_apply, ← gBasis_apply]
          exact (gBasis K).constr_basis K _ g
        rw [hact]
        let t₀ : PBas (a, b) := ⟨((a, b), f0), by dsimp [GCond, f0]; omega⟩
        by_cases hg : g.1.1 = (a, b) ∧ g.1.2.1 = (a, b) ∧ g.1.2.2.1 = 0
        · rw [if_pos hg]; change _ = pCoord K hn (a, b) xm t₀; rw [Finset.sum_eq_single t₀]
          · have hgs0 : g.1.2.2.1 = 0 := hg.2.2
            have hm0 : g.1.1 = (a, b) ∧ g.1.2.2.1 + 0 ≤ g.1.2.1.1.1 ∧ g.1.2.2.1 + 0 ≤ b.1 :=
              ⟨hg.1, by omega, by omega⟩
            rw [eG_mul, dif_pos hm0, ← gBasis_apply, Module.Basis.repr_self, Finsupp.single_apply]
            rw [if_pos (by
                apply Subtype.ext; exact Prod.ext rfl (Prod.ext hg.2.1 (Fin.ext hg.2.2))),
              mul_one]
          · intro t _ hne
            rw [eG_mul]; split_ifs with hm
            · rw [← gBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne, mul_zero]
              intro he; apply hne; apply Subtype.ext
              have h2 : g.1.2.2.1 + t.1.2.1 = 0 :=
                (congrArg (fun z : GBas n => z.1.2.2.1) he).symm
              have ht0 : t.1.2.1 = 0 := Nat.eq_zero_of_add_eq_zero_left h2
              exact Prod.ext (hm.1.symm.trans hg.1) (Fin.ext ht0)
            · simp
          · intro h; exact (h (Finset.mem_univ _)).elim
        · rw [if_neg hg]; change _ = (0 : K)
          refine Finset.sum_eq_zero fun t _ => ?_; rw [eG_mul]; split_ifs with hm
          · rw [← gBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne, mul_zero]
            intro he; apply hg
            have h21 : g.1.2.1 = (a, b) := (congrArg (fun z : GBas n => z.1.2.1) he).symm
            have hsum : g.1.2.2.1 + t.1.2.1 = 0 :=
              (congrArg (fun z : GBas n => z.1.2.2.1) he).symm
            have hsum' : g.1.2.2.1 + t.1.2.1 = 0 := hsum
            have hgs : g.1.2.2.1 = 0 := Nat.eq_zero_of_add_eq_zero_right hsum'
            have hts : t.1.2.1 = 0 := Nat.eq_zero_of_add_eq_zero_left hsum'
            have h1a : g.1.2.1.1.1 ≤ g.1.1.1.1 + g.1.2.2.1 := g.2.1
            have h1b : g.1.1.2.1 ≤ g.1.2.1.2.1 + g.1.2.2.1 := g.2.2.1
            have h2a : t.1.1.1.1 ≤ a.1 + t.1.2.1 := t.2.1
            have h2b : b.1 ≤ t.1.1.2.1 + t.1.2.1 := t.2.2.1
            have ha1 : g.1.1.1.1 = t.1.1.1.1 := congrArg (fun z => z.1.1) hm.1
            have hb1 : g.1.1.2.1 = t.1.1.2.1 := congrArg (fun z => z.2.1) hm.1
            have ha2 : g.1.2.1.1.1 = a.1 := congrArg (fun z => z.1.1) h21
            have hb2 : g.1.2.1.2.1 = b.1 := congrArg (fun z => z.2.1) h21
            have hfa : g.1.1.1 = a := Fin.ext (by omega)
            have hfb : g.1.1.2 = b := Fin.ext (by omega)
            exact ⟨Prod.ext hfa hfb, h21, hgs⟩
          · simp }
  -- Koszul differentials d₁, d₂, d₃
  let m1_1 := optHom K hn (pf₁ := p11) (pf₂ := p0) f0 (fun _ _ =>
      by dsimp [GCond, p11, p0, f0]; omega)
  let m1_2 := optHom K hn (pf₁ := p12) (pf₂ := p0) f0 (fun _ _ =>
      by dsimp [GCond, p12, p0, f0]; omega)
  let m1_3 := optHom K hn (pf₁ := p13) (pf₂ := p0) f1 (fun _ _ =>
      by dsimp [GCond, p13, p0, ap, f1]; omega)
  let d₁ : P₁ →ₗ[Gam K n] P₀ :=
    m1_1.comp (LinearMap.fst _ _ _) +
      m1_2.comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)) +
      m1_3.comp ((LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _))
  let m2_11 := optHom K hn (pf₁ := p21) (pf₂ := p11) f0 (fun _ _ =>
      by dsimp [GCond, p21, p11, f0]; omega)
  let m2_21 := optHom K hn (pf₁ := p21) (pf₂ := p12) f0 (fun _ _ =>
      by dsimp [GCond, p21, p12, f0]; omega)
  let m2_12 := optHom K hn (pf₁ := p22) (pf₂ := p11) f1 (fun _ _ =>
      by dsimp [GCond, p22, p11, f1]; omega)
  let m2_32 := optHom K hn (pf₁ := p22) (pf₂ := p13) f0 (fun _ _ =>
      by dsimp [GCond, p22, p13, ap, f0]; omega)
  let m2_23 := optHom K hn (pf₁ := p23) (pf₂ := p12) f1 (fun _ _ =>
      by dsimp [GCond, p23, p12, ap, f1]; omega)
  let m2_33 := optHom K hn (pf₁ := p23) (pf₂ := p13) f0 (fun _ _ =>
      by dsimp [GCond, p23, p13, ap, f0]; omega)
  let pr1 : P₂ →ₗ[Gam K n] OptP K hn c21 p21 := LinearMap.fst _ _ _
  let pr2 : P₂ →ₗ[Gam K n] OptP K hn c22 p22 := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
  let pr3 : P₂ →ₗ[Gam K n] OptP K hn c23 p23 := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)
  let d₂ : P₂ →ₗ[Gam K n] P₁ :=
    (-m2_11.comp pr1 - m2_12.comp pr2).prod
      ((m2_21.comp pr1 - m2_23.comp pr3).prod (m2_32.comp pr2 + m2_33.comp pr3))
  let m3_1 := optHom K hn (pf₁ := p3) (pf₂ := p21) f1 (fun _ _ =>
      by dsimp [GCond, p3, p21, f1]; omega)
  let m3_2 := optHom K hn (pf₁ := p3) (pf₂ := p22) f0 (fun _ _ =>
      by dsimp [GCond, p3, p22, f0]; omega)
  let m3_3 := optHom K hn (pf₁ := p3) (pf₂ := p23) f0 (fun _ _ =>
      by dsimp [GCond, p3, p23, ap, f0]; omega)
  let d₃ : P₃ →ₗ[Gam K n] P₂ := m3_1.prod ((-m3_2).prod m3_3)
  -- Helper: active fiber predicates
  let E0 (q : Fin n × Fin n) (s : ℕ) : Prop := s < n ∧ GCond a b q.1 q.2 s
  let E11 (q : Fin n × Fin n) (s : ℕ) : Prop := ∃ h : c11, s < n ∧
      GCond (p11 h).1 (p11 h).2 q.1 q.2 s
  let E12 (q : Fin n × Fin n) (s : ℕ) : Prop := ∃ h : c12, s < n ∧
      GCond (p12 h).1 (p12 h).2 q.1 q.2 s
  let E13 (q : Fin n × Fin n) (s : ℕ) : Prop := ∃ h : c13, 1 ≤ s ∧ s - 1 < n ∧
      GCond (p13 h).1 (p13 h).2 q.1 q.2 (s - 1)
  let E21 (q : Fin n × Fin n) (s : ℕ) : Prop := ∃ h : c21, s < n ∧
      GCond (p21 h).1 (p21 h).2 q.1 q.2 s
  let E22 (q : Fin n × Fin n) (s : ℕ) : Prop := ∃ h : c22, 1 ≤ s ∧ s - 1 < n ∧
      GCond (p22 h).1 (p22 h).2 q.1 q.2 (s - 1)
  let E23 (q : Fin n × Fin n) (s : ℕ) : Prop := ∃ h : c23, 1 ≤ s ∧ s - 1 < n ∧
      GCond (p23 h).1 (p23 h).2 q.1 q.2 (s - 1)
  let E3 (q : Fin n × Fin n) (s : ℕ) : Prop := ∃ h : c3, 1 ≤ s ∧ s - 1 < n ∧
      GCond (p3 h).1 (p3 h).2 q.1 q.2 (s - 1)
  have hlt_of_gc : ∀ {x y u v : Fin n} {t : ℕ}, GCond x y u v t → t < n :=
    fun h => lt_of_le_of_lt h.2.2.1 (Fin.is_lt _)
  have : Module.Projective (Gam K n) P₀ := inferInstance
  have : Module.Projective (Gam K n) P₁ := inferInstance
  have : Module.Projective (Gam K n) P₂ := inferInstance
  have : Module.Projective (Gam K n) P₃ := inferInstance
  refine hasElemProjDimLE_three_of_res d₃ d₂ d₁ d₀ ?_ ?_ ?_ ?_ ?_
  · -- 1. d₀ surjective
    intro c
    refine ⟨optMk K hn (cond := c0) (pf := p0) 0 (fun _ _ => c), ?_⟩
    change optVal K hn 0 (optMk K hn (cond := c0) (pf := p0) 0 (fun _ _ => c)) (a, b) 0 = c
    have hv := optVal_optMk K hn (cond := c0) (pf := p0) 0 (fun _ _ => c) (a, b) 0
    simp only [c0, p0, dif_pos trivial] at hv
    have h0 : 0 ≤ 0 ∧ 0 - 0 < n ∧ GCond a b a b (0 - 0) :=
      ⟨le_rfl, hn, by dsimp [GCond]; omega⟩
    exact hv.trans (if_pos h0)
  · -- 2. ker d₀ = range d₁
    ext x
    refine ⟨fun hx => ?_, fun ⟨u, hu⟩ => ?_⟩
    · change optVal K hn 0 x (a, b) 0 = 0 at hx
      let v0 := optVal K hn 0 x
      let u1 : OptP K hn c11 p11 := optMk K hn 0 fun q s =>
        if s = 0 ∧ q.1.1 < a.1 then v0 q s else 0
      let u2 : OptP K hn c12 p12 := optMk K hn 0 fun q s =>
        if s = 0 ∧ ¬ q.1.1 < a.1 then v0 q s else 0
      let u3 : OptP K hn c13 p13 := optMk K hn 1 fun q s => v0 q s
      refine ⟨(u1, u2, u3), optP_ext K hn 0 _ _ fun q s => ?_⟩
      change optVal K hn 0 (m1_1 u1 + m1_2 u2 + m1_3 u3) q s = v0 q s
      simp only [optVal_add, m1_1, m1_2, m1_3,
        optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl, optVal_optHom K hn (sh₁ := 1) (sh₂ :=
            0) f1 rfl,
        u1, u2, u3, optVal_optMk, c0, p0, dif_pos trivial]
      by_cases he0 : 0 ≤ s ∧ s - 0 < n ∧ GCond a b q.1 q.2 (s - 0)
      · rw [dif_pos he0, dif_pos he0, dif_pos he0]
        have hgc : GCond a b q.1 q.2 s := by simpa using he0.2.2
        rcases Nat.eq_zero_or_pos s with rfl | hspos
        · have h3z : (if h : c13 then
              dite (1 ≤ 0 ∧ 0 - 1 < n ∧ GCond (p13 h).1 (p13 h).2 q.1 q.2 (0 - 1))
                (fun _ => v0 q 0) (fun _ => 0) else 0) = 0 := by
            split_ifs
            · omega
            · rfl
            · rfl
          rw [h3z, add_zero]
          by_cases hqa : q.1.1 < a.1
          · rw [dif_pos (show c11 by omega),
              dif_pos ⟨le_rfl, hn, by dsimp [GCond, p11] at hgc ⊢; omega⟩,
              if_pos ⟨rfl, hqa⟩]
            have h2z : (if h : c12 then
                dite (0 ≤ 0 ∧ 0 - 0 < n ∧ GCond (p12 h).1 (p12 h).2 q.1 q.2 (0 - 0))
                  (fun _ => if 0 = 0 ∧ ¬ q.1.1 < a.1 then v0 q 0 else 0) (fun _ => 0)
                else 0) = 0 := by
              split_ifs <;> simp_all
            rw [h2z, add_zero]
          · have h1z : (if h : c11 then
                dite (0 ≤ 0 ∧ 0 - 0 < n ∧ GCond (p11 h).1 (p11 h).2 q.1 q.2 (0 - 0))
                  (fun _ => if 0 = 0 ∧ q.1.1 < a.1 then v0 q 0 else 0) (fun _ => 0)
                else 0) = 0 := by
              split_ifs <;> simp_all
            rw [h1z, zero_add]
            have hqa_eq : q.1 = a := Fin.ext (by dsimp [GCond] at hgc; omega)
            by_cases hqb : b.1 < q.2.1
            · rw [dif_pos (show c12 by have := q.2.2; omega),
                dif_pos ⟨le_rfl, hn, by dsimp [GCond, p12] at hgc ⊢; omega⟩,
                if_pos ⟨rfl, hqa⟩]
            · have hqb_eq : q.2 = b := Fin.ext (by dsimp [GCond] at hgc; omega)
              have hq : q = (a, b) := Prod.ext hqa_eq hqb_eq
              rw [hq, show v0 (a, b) 0 = 0 from hx]
              split_ifs <;> rfl
        · have h1z : (if h : c11 then
              dite (0 ≤ s ∧ s - 0 < n ∧ GCond (p11 h).1 (p11 h).2 q.1 q.2 (s - 0))
                (fun _ => if s = 0 ∧ q.1.1 < a.1 then v0 q s else 0) (fun _ => 0)
              else 0) = 0 := by
            split_ifs <;> first | omega | rfl
          have h2z : (if h : c12 then
              dite (0 ≤ s ∧ s - 0 < n ∧ GCond (p12 h).1 (p12 h).2 q.1 q.2 (s - 0))
                (fun _ => if s = 0 ∧ ¬ q.1.1 < a.1 then v0 q s else 0) (fun _ => 0)
              else 0) = 0 := by
            split_ifs <;> first | omega | rfl
          rw [h1z, h2z, add_zero, zero_add, dif_pos (show c13 by dsimp [GCond] at hgc; omega),
            dif_pos ⟨by omega, by have := he0.2.1; omega,
              by dsimp [GCond, p13, ap] at hgc ⊢; have := q.1.2; omega⟩]
      · rw [dif_neg he0, dif_neg he0, dif_neg he0, add_zero, add_zero]
        symm; refine optVal_eq_zero_of_not K hn 0 x q s ?_
        rintro ⟨_, _, hgc⟩; exact he0 ⟨by omega, hlt_of_gc hgc, hgc⟩
    · rw [← hu]; change optVal K hn 0 (m1_1 u.1 + m1_2 u.2.1 + m1_3 u.2.2) (a, b) 0 = 0
      simp only [optVal_add, m1_1, m1_2, m1_3,
        optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl, optVal_optHom K hn (sh₁ := 1) (sh₂ :=
            0) f1 rfl]
      have z1 : optVal K hn 0 u.1 (a, b) 0 = 0 := optVal_eq_zero_of_not K hn 0 u.1 (a, b) 0
        (by rintro ⟨h, _, hgc⟩; dsimp [GCond, p11] at hgc; omega)
      have z2 : optVal K hn 0 u.2.1 (a, b) 0 = 0 := optVal_eq_zero_of_not K hn 0 u.2.1 (a, b) 0
        (by rintro ⟨h, _, hgc⟩; dsimp [GCond, p12] at hgc; omega)
      have z3 : optVal K hn 1 u.2.2 (a, b) 0 = 0 := optVal_eq_zero_of_not K hn 1 u.2.2 (a, b) 0
        (by rintro ⟨_, hs, _⟩; omega)
      rw [z1, z2, z3]; split_ifs <;> simp
  · -- 3. ker d₂ = range d₃
    ext y
    refine ⟨fun hy => ?_, fun ⟨z, hz⟩ => ?_⟩
    · have hy1 : ∀ q s, optVal K hn 0 (-m2_11 y.1 - m2_12 y.2.1) q s = 0 := fun q s => by
        rw [show -m2_11 y.1 - m2_12 y.2.1 = (d₂ y).1 from rfl,
          LinearMap.mem_ker.mp hy]; exact optVal_zero K hn 0 q s
      have hy2 : ∀ q s, optVal K hn 0 (m2_21 y.1 - m2_23 y.2.2) q s = 0 := fun q s => by
        rw [show m2_21 y.1 - m2_23 y.2.2 = (d₂ y).2.1 from rfl,
          LinearMap.mem_ker.mp hy]; exact optVal_zero K hn 0 q s
      have hy3 : ∀ q s, optVal K hn 1 (m2_32 y.2.1 + m2_33 y.2.2) q s = 0 := fun q s => by
        rw [show m2_32 y.2.1 + m2_33 y.2.2 = (d₂ y).2.2 from rfl,
          LinearMap.mem_ker.mp hy]; exact optVal_zero K hn 1 q s
      let w21 := optVal K hn 0 y.1
      let w22 := optVal K hn 1 y.2.1
      let w23 := optVal K hn 1 y.2.2
      let z : P₃ := optMk K hn 1 fun q s => w23 q s
      have heq21 : ∀ q s, w21 q s = if 0 < a.1 ∧ b.1 + 1 < n ∧ s ≤ q.1.1 ∧
          q.1.1 + 1 ≤ a.1 + s ∧ b.1 + 1 ≤ q.2.1 + s ∧ s ≤ b.1 + 1 then w23 q s else 0 := by
        intro q s
        by_cases hc : 0 < a.1 ∧ b.1 + 1 < n ∧ s ≤ q.1.1 ∧
            q.1.1 + 1 ≤ a.1 + s ∧ b.1 + 1 ≤ q.2.1 + s ∧ s ≤ b.1 + 1
        · rw [if_pos hc]
          have h := hy2 q s
          simp only [optVal_sub, m2_21, m2_23, optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl,
            optVal_optHom K hn (sh₁ := 1) (sh₂ := 0) f1 rfl] at h
          have hs_lt : s < n := lt_of_le_of_lt hc.2.2.1 q.1.2
          rw [dif_pos (show c12 from hc.2.1),
            dif_pos ⟨by omega, hs_lt, by dsimp [GCond, p12]; omega⟩,
            dif_pos (show c12 from hc.2.1),
            dif_pos ⟨by omega, hs_lt, by dsimp [GCond, p12]; omega⟩] at h
          exact sub_eq_zero.mp h
        · rw [if_neg hc]
          refine optVal_eq_zero_of_not K hn 0 y.1 q s ?_
          rintro ⟨⟨ha, hb⟩, _, hgc⟩; apply hc; dsimp [GCond, p21] at hgc; omega
      have heq22 : ∀ q s, w22 q s = - if b.1 + 1 < n ∧ 0 < b.1 ∧ 1 ≤ s ∧
          GCond a ⟨b.1 - 1, by omega⟩ q.1 q.2 (s - 1) then w23 q s else 0 := by
        intro q s
        have h := hy3 q s
        simp only [optVal_add, m2_32, m2_33, optVal_optHom K hn (sh₁ := 1) (sh₂ := 1) f0 rfl] at h
        by_cases hb : 0 < b.1
        · by_cases hgc : 1 ≤ s ∧ GCond a ⟨b.1 - 1, by omega⟩ q.1 q.2 (s - 1)
          · have h13 : 1 ≤ s ∧ s - 1 < n ∧ GCond ap ⟨b.1 - 1, by omega⟩ q.1 q.2 (s - 1) := by
              refine ⟨hgc.1, hlt_of_gc hgc.2, ?_⟩
              dsimp [GCond, ap] at hgc ⊢; have := q.1.2; omega
            rw [dif_pos hb, dif_pos h13, dif_pos hb, dif_pos h13] at h
            have hw : w22 q s = - w23 q s := eq_neg_of_add_eq_zero_left h
            by_cases hbn : b.1 + 1 < n
            · rw [if_pos ⟨hbn, hb, hgc.1, hgc.2⟩, hw]
            · rw [if_neg (fun h' => hbn h'.1), neg_zero, hw]
              have : w23 q s = 0 := optVal_eq_zero_of_not K hn 1 y.2.2 q s
                (fun ⟨h', _, _⟩ => hbn h')
              rw [this, neg_zero]
          · rw [if_neg (fun h' => hgc ⟨h'.2.2.1, h'.2.2.2⟩), neg_zero]
            exact optVal_eq_zero_of_not K hn 1 y.2.1 q s (fun ⟨_, h1, h2⟩ => hgc ⟨h1, h2⟩)
        · rw [if_neg (fun h' => hb h'.2.1), neg_zero]
          exact optVal_eq_zero_of_not K hn 1 y.2.1 q s (fun ⟨h', _, _⟩ => hb h')
      have hw23_supp : ∀ q s, ¬ (b.1 + 1 < n ∧ 1 ≤ s ∧ GCond a b q.1 q.2 (s - 1)) →
          w23 q s = 0 := by
        intro q s hnot
        by_cases h23 : b.1 + 1 < n ∧ 1 ≤ s ∧ GCond ap b q.1 q.2 (s - 1)
        · -- Then q.1.1 > a.1 + (s - 1), so s ≤ q.1.1 (since a ≥ 0), hence E12 holds & E21 fails!
          have hgc := h23.2.2; dsimp [GCond, ap] at hgc
          have hqa : a.1 + (s - 1) < q.1.1 := by
            by_contra hle; apply hnot
            exact ⟨h23.1, h23.2.1, by dsimp [GCond]; omega⟩
          have h := hy2 q s
          simp only [optVal_sub, m2_21, m2_23, optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl,
            optVal_optHom K hn (sh₁ := 1) (sh₂ := 0) f1 rfl] at h
          have hs_le : s ≤ q.1.1 := by omega
          have hs_lt : s < n := lt_of_le_of_lt hs_le q.1.2
          have h12 : 0 ≤ s ∧ s - 0 < n ∧ GCond a ⟨b.1 + 1, h23.1⟩ q.1 q.2 (s - 0) :=
            ⟨by omega, hs_lt, by dsimp [GCond]; omega⟩
          rw [dif_pos h23.1, dif_pos h12, dif_pos h23.1, dif_pos h12] at h
          have hz21 : w21 q s = 0 := optVal_eq_zero_of_not K hn 0 y.1 q s
            (by rintro ⟨⟨ha, _⟩, _, hg⟩; dsimp [GCond, p21] at hg; omega)
          change w21 q s - w23 q s = 0 at h
          rw [hz21, zero_sub, neg_eq_zero] at h; exact h
        · exact optVal_eq_zero_of_not K hn 1 y.2.2 q s (fun ⟨h1, h2, h3⟩ => h23 ⟨h1, h2, h3⟩)
      refine ⟨z, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · refine optP_ext K hn 0 _ _ fun q s => ?_
        change optVal K hn 0 (m3_1 z) q s = w21 q s
        simp only [m3_1, optVal_optHom K hn (sh₁ := 1) (sh₂ := 0) f1 rfl, z, optVal_optMk]
        rw [heq21 q s]
        by_cases hc : 0 < a.1 ∧ b.1 + 1 < n ∧ s ≤ q.1.1 ∧
            q.1.1 + 1 ≤ a.1 + s ∧ b.1 + 1 ≤ q.2.1 + s ∧ s ≤ b.1 + 1
        · rw [if_pos hc, dif_pos (show c21 from ⟨hc.1, hc.2.1⟩),
            dif_pos ⟨by omega, lt_of_le_of_lt hc.2.2.1 q.1.2, by dsimp only [GCond, p21]; omega⟩,
            dif_pos (show c3 from hc.2.1)]
          rcases Nat.eq_zero_or_pos s with rfl | hs1
          · rw [dif_neg (by omega)]
            symm; exact optVal_eq_zero_of_not K hn 1 y.2.2 q 0 (by rintro ⟨_, h, _⟩; omega)
          · rw [dif_pos ⟨hs1, by have := q.1.2; omega, by dsimp only [GCond, p3]; omega⟩]
        · rw [if_neg hc]
          by_cases h1 : c21
          · rw [dif_pos h1]
            by_cases h2 : 0 ≤ s ∧ s - 0 < n ∧ GCond (p21 h1).1 (p21 h1).2 q.1 q.2 (s - 0)
            · rw [dif_pos h2, dif_pos h1.2]
              by_cases h3 : 1 ≤ s ∧ s - 1 < n ∧ GCond (p3 h1.2).1 (p3 h1.2).2 q.1 q.2 (s - 1)
              · exfalso; apply hc; dsimp [c21, GCond, p21, p3] at h1 h2 h3; omega
              · exact dif_neg h3
            · exact dif_neg h2
          · exact dif_neg h1
      · refine optP_ext K hn 1 _ _ fun q s => ?_
        change optVal K hn 1 (-m3_2 z) q s = w22 q s
        simp only [optVal_neg, m3_2, optVal_optHom K hn (sh₁ := 1) (sh₂ := 1) f0 rfl, z,
            optVal_optMk]
        rw [heq22 q s]; congr 1
        by_cases hc : b.1 + 1 < n ∧ 0 < b.1 ∧ 1 ≤ s ∧
            GCond a ⟨b.1 - 1, by omega⟩ q.1 q.2 (s - 1)
        · rw [if_pos hc, dif_pos hc.2.1,
            dif_pos ⟨hc.2.2.1, hlt_of_gc hc.2.2.2, hc.2.2.2⟩,
            dif_pos hc.1]
          have hg1 : q.1.1 ≤ a.1 + (s - 1) := hc.2.2.2.1
          have hg3 : s - 1 ≤ q.1.1 := hc.2.2.2.2.2.1
          have hg4 : s - 1 ≤ b.1 - 1 := hc.2.2.2.2.2.2
          have hcb : 0 < b.1 := hc.2.1
          by_cases hbq : b.1 ≤ q.2.1 + (s - 1)
          · rw [dif_pos ⟨hc.2.2.1, hlt_of_gc hc.2.2.2, hg1, hbq, hg3, by dsimp only [p3]; omega⟩]
          · rw [dif_neg (fun h => hbq h.2.2.2.1)]
            symm; refine optVal_eq_zero_of_not K hn 1 y.2.2 q s ?_
            rintro ⟨_, _, h23⟩; exact hbq h23.2.1
        · rw [if_neg hc]
          by_cases h1 : c22
          · rw [dif_pos h1]
            by_cases h2 : 1 ≤ s ∧ s - 1 < n ∧ GCond (p22 h1).1 (p22 h1).2 q.1 q.2 (s - 1)
            · rw [dif_pos h2]
              by_cases h3 : c3
              · exact (hc ⟨h3, h1, h2.1, h2.2.2⟩).elim
              · exact dif_neg h3
            · exact dif_neg h2
          · exact dif_neg h1
      · refine optP_ext K hn 1 _ _ fun q s => ?_
        change optVal K hn 1 (m3_3 z) q s = w23 q s
        simp only [m3_3, optVal_optHom K hn (sh₁ := 1) (sh₂ := 1) f0 rfl, z, optVal_optMk]
        by_cases h3 : b.1 + 1 < n ∧ 1 ≤ s ∧ GCond a b q.1 q.2 (s - 1)
        · rw [dif_pos h3.1,
            dif_pos ⟨h3.2.1, hlt_of_gc h3.2.2,
              by have := h3.2.2; dsimp [GCond, p23, ap] at this ⊢; have := q.1.2; omega⟩,
            dif_pos h3.1, dif_pos ⟨h3.2.1, hlt_of_gc h3.2.2, h3.2.2⟩]
        · rw [hw23_supp q s h3]
          by_cases h1 : c23
          · rw [dif_pos h1]
            by_cases h2 : 1 ≤ s ∧ s - 1 < n ∧ GCond (p23 h1).1 (p23 h1).2 q.1 q.2 (s - 1)
            · rw [dif_pos h2, dif_pos h1]
              exact dif_neg fun h4 => h3 ⟨h1, h4.1, h4.2.2⟩
            · exact dif_neg h2
          · exact dif_neg h1
    · rw [← hz, LinearMap.mem_ker]
      refine Prod.ext (optP_ext K hn 0 _ _ fun q s => ?_)
        (Prod.ext (optP_ext K hn 0 _ _ fun q s => ?_) (optP_ext K hn 1 _ _ fun q s => ?_))
      · change optVal K hn 0 (-m2_11 (m3_1 z) - m2_12 (-m3_2 z)) q s = optVal K hn 0 0 q s
        rw [optVal_zero]
        simp only [map_neg, sub_neg_eq_add, optVal_add, optVal_neg, m2_11, m2_12, m3_1, m3_2,
          optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl, optVal_optHom K hn (sh₁ := 1) (sh₂ :=
              0) f1 rfl,
          optVal_optHom K hn (sh₁ := 1) (sh₂ := 1) f0 rfl]
        by_cases h11 : c11
        · rw [dif_pos h11, dif_pos h11]
          by_cases hs11 : 0 ≤ s ∧ s - 0 < n ∧ GCond (p11 h11).1 (p11 h11).2 q.1 q.2 (s - 0)
          · rw [dif_pos hs11, dif_pos hs11]
            by_cases hz0 : optVal K hn 1 z q s = 0
            · split_ifs <;> simp [hz0]
            · have he3 : ∃ h : c3, 1 ≤ s ∧ GCond a b q.1 q.2 (s - 1) := by
                by_contra hn3; exact hz0 (optVal_eq_zero_of_not K hn 1 z q s hn3)
              rcases he3 with ⟨hc3, hs1, hgc3⟩
              have hgc11 := hs11.2.2; dsimp [GCond, p11] at hgc11 hgc3
              rw [dif_pos (show c21 from ⟨h11, hc3⟩),
                dif_pos ⟨by omega, hs11.2.1, by dsimp [GCond, p21]; omega⟩,
                dif_pos (show c22 by omega),
                dif_pos ⟨hs1, hlt_of_gc hgc3, by dsimp [GCond, p22]; omega⟩, neg_add_cancel]
          · rw [dif_neg hs11, dif_neg hs11, neg_zero, add_zero]
        · rw [dif_neg h11, dif_neg h11, neg_zero, add_zero]
      · change optVal K hn 0 (m2_21 (m3_1 z) - m2_23 (m3_3 z)) q s = optVal K hn 0 0 q s
        rw [optVal_zero]
        simp only [optVal_sub, m2_21, m2_23, m3_1, m3_3,
          optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl, optVal_optHom K hn (sh₁ := 1) (sh₂ :=
              0) f1 rfl,
          optVal_optHom K hn (sh₁ := 1) (sh₂ := 1) f0 rfl]
        by_cases h12 : c12
        · rw [dif_pos h12, dif_pos h12]
          by_cases hs12 : 0 ≤ s ∧ s - 0 < n ∧ GCond (p12 h12).1 (p12 h12).2 q.1 q.2 (s - 0)
          · rw [dif_pos hs12, dif_pos hs12]
            by_cases hz0 : optVal K hn 1 z q s = 0
            · split_ifs <;> simp [hz0]
            · have he3 : ∃ h : c3, 1 ≤ s ∧ GCond a b q.1 q.2 (s - 1) := by
                by_contra hn3; exact hz0 (optVal_eq_zero_of_not K hn 1 z q s hn3)
              rcases he3 with ⟨_, hs1, hgc3⟩
              have hgc12 := hs12.2.2; dsimp [GCond, p12] at hgc12 hgc3
              have h23ok : 1 ≤ s ∧ s - 1 < n ∧ GCond ap b q.1 q.2 (s - 1) :=
                ⟨hs1, hlt_of_gc hgc3, by dsimp [GCond, ap]; have := q.1.2; omega⟩
              by_cases ha : 0 < a.1
              · rw [dif_pos (show c21 from ⟨ha, h12⟩),
                  dif_pos ⟨by omega, hs12.2.1, by dsimp [GCond, p21]; omega⟩,
                  dif_pos h12, dif_pos h23ok, sub_self]
              · -- If a = 0 then q.1.1 ≤ s - 1, contradicting s ≤ q.1.1 in hs12!
                omega
          · rw [dif_neg hs12, dif_neg hs12, sub_self]
        · rw [dif_neg h12, dif_neg h12, sub_self]
      · change optVal K hn 1 (m2_32 (-m3_2 z) + m2_33 (m3_3 z)) q s = optVal K hn 1 0 q s
        rw [optVal_zero]
        simp only [map_neg, optVal_add, optVal_neg, m2_32, m2_33,
          optVal_optHom K hn (pf₁ := p22) (pf₂ := p13) (sh₁ := 1) (sh₂ := 1) f0 rfl,
          optVal_optHom K hn (pf₁ := p23) (pf₂ := p13) (sh₁ := 1) (sh₂ := 1) f0 rfl,
          m3_2, m3_3,
          optVal_optHom K hn (pf₁ := p3) (pf₂ := p22) (sh₁ := 1) (sh₂ := 1) f0 rfl,
          optVal_optHom K hn (pf₁ := p3) (pf₂ := p23) (sh₁ := 1) (sh₂ := 1) f0 rfl]
        by_cases h13 : c13
        · by_cases hs13 : 1 ≤ s ∧ s - 1 < n ∧ GCond (p13 h13).1 (p13 h13).2 q.1 q.2 (s - 1)
          · rw [dif_pos h13, dif_pos hs13]
            by_cases hz0 : optVal K hn 1 z q s = 0
            · split_ifs <;> simp [hz0]
            · have he3 : ∃ h : c3, 1 ≤ s ∧ GCond a b q.1 q.2 (s - 1) := by
                by_contra hn3; exact hz0 (optVal_eq_zero_of_not K hn 1 z q s hn3)
              rcases he3 with ⟨hc3, hs1, hgc3⟩
              dsimp [GCond] at hgc3
              rw [dif_pos h13, dif_pos ⟨hs1, hs13.2.1,
                  by have : 0 < b.1 := h13; have hs13b : s - 1 ≤ b.1 - 1 := hs13.2.2.2.2.2; dsimp
                       [GCond, p22]; omega⟩,
                dif_pos h13, dif_pos hs13, dif_pos hc3,
                dif_pos ⟨hs1, hs13.2.1, by dsimp [GCond, p23, ap]; have := q.1.2; omega⟩,
                neg_add_cancel]
          · rw [dif_pos h13, dif_neg hs13, dif_pos h13, dif_neg hs13, neg_zero, add_zero]
        · rw [dif_neg h13, dif_neg h13, neg_zero, add_zero]
  · -- 4. ker d₁ = range d₂
    ext u
    refine ⟨fun hu => ?_, fun ⟨y, hy⟩ => ?_⟩
    · have hu0 : ∀ q s, optVal K hn 0 (m1_1 u.1 + m1_2 u.2.1 + m1_3 u.2.2) q s = 0 := fun q s => by
        rw [show m1_1 u.1 + m1_2 u.2.1 + m1_3 u.2.2 = d₁ u from rfl,
          LinearMap.mem_ker.mp hu]; exact optVal_zero K hn 0 q s
      let v1 := optVal K hn 0 u.1
      let v2 := optVal K hn 0 u.2.1
      let v3 := optVal K hn 1 u.2.2
      let hasE13 (q : Fin n × Fin n) (s : ℕ) : Prop :=
        0 < b.1 ∧ 1 ≤ s ∧ GCond ap ⟨b.1 - 1, by omega⟩ q.1 q.2 (s - 1)
      have : ∀ q s, Decidable (hasE13 q s) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
      let y1 : OptP K hn c21 p21 := optMk K hn 0 fun q s => if hasE13 q s then 0 else -v1 q s
      let y2 : OptP K hn c22 p22 := optMk K hn 1 fun q s =>
        if s ≤ q.1.1 then -v1 q s else v3 q s
      let y3 : OptP K hn c23 p23 := optMk K hn 1 fun q s => -v2 q s
      have hsum0 : ∀ q s, GCond a b q.1 q.2 s → v1 q s + v2 q s + v3 q s = 0 := by
        intro q s hgc
        have h := hu0 q s
        simp only [optVal_add, m1_1, m1_2, m1_3, optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl,
          optVal_optHom K hn (sh₁ := 1) (sh₂ := 0) f1 rfl, c0, p0, dif_pos trivial] at h
        have hs0 : 0 ≤ s ∧ s - 0 < n ∧ GCond a b q.1 q.2 (s - 0) :=
          ⟨by omega, hlt_of_gc hgc, hgc⟩
        rwa [dif_pos hs0, dif_pos hs0, dif_pos hs0] at h
      refine ⟨(y1, y2, y3), Prod.ext (optP_ext K hn 0 _ _ fun q s => ?_)
        (Prod.ext (optP_ext K hn 0 _ _ fun q s => ?_) (optP_ext K hn 1 _ _ fun q s => ?_))⟩
      · -- component 1: -m2_11 y1 - m2_12 y2 = u.1
        change optVal K hn 0 (-m2_11 y1 - m2_12 y2) q s = v1 q s
        simp only [optVal_sub, optVal_neg, m2_11, m2_12,
          optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl, optVal_optHom K hn (sh₁ := 1) (sh₂ :=
              0) f1 rfl,
          y1, y2, optVal_optMk]
        by_cases h11 : c11
        · by_cases hs11 : 0 ≤ s ∧ s - 0 < n ∧ GCond (p11 h11).1 (p11 h11).2 q.1 q.2 (s - 0)
          · rw [dif_pos h11, dif_pos hs11, dif_pos h11, dif_pos hs11]
            have hgc11 : GCond (p11 h11).1 (p11 h11).2 q.1 q.2 s := hs11.2.2
            have hgc0 : GCond a b q.1 q.2 s := by dsimp [GCond, p11] at hgc11 ⊢; omega
            by_cases he13 : hasE13 q s
            · have hz1 : (if h : c21 then
                  dite (0 ≤ s ∧ s - 0 < n ∧ GCond (p21 h).1 (p21 h).2 q.1 q.2 (s - 0))
                    (fun _ => if hasE13 q s then 0 else -v1 q s) (fun _ => 0)
                  else 0) = 0 := by
                split_ifs <;> rfl
              rw [hz1, neg_zero, zero_sub, dif_pos he13.1,
                dif_pos ⟨he13.2.1, by omega, by dsimp [GCond, p11, p22] at hgc11 ⊢; omega⟩,
                if_pos hgc11.2.2.1, neg_neg]
            · have hz3 : v3 q s = 0 := optVal_eq_zero_of_not K hn 1 u.2.2 q s
                (fun ⟨h1, h2, h3⟩ => he13 ⟨h1, h2, h3⟩)
              have hs0_eq : s = 0 := by
                by_contra hne; apply he13
                dsimp [GCond, p11] at hgc11
                exact ⟨by omega, by omega, by dsimp [GCond, ap]; have := q.1.2; omega⟩
              have hz2 : (if h : c22 then
                  dite (1 ≤ s ∧ s - 1 < n ∧ GCond (p22 h).1 (p22 h).2 q.1 q.2 (s - 1))
                    (fun _ => if s ≤ q.1.1 then -v1 q s else v3 q s) (fun _ => 0)
                  else 0) = 0 := by
                split_ifs <;> first | omega | rfl
              rw [hz2, sub_zero]
              by_cases h12 : b.1 + 1 < n ∧ b.1 + 1 ≤ q.2.1 + s
              · rw [dif_pos (show c21 from ⟨h11, h12.1⟩),
                  dif_pos ⟨by omega, hs11.2.1, by dsimp [GCond, p21, p11] at hgc11 ⊢; omega⟩,
                  if_neg he13, neg_neg]
              · have hv2 : v2 q s = 0 := optVal_eq_zero_of_not K hn 0 u.2.1 q s
                  (by rintro ⟨hb, _, hg⟩; apply h12; dsimp [GCond, p12] at hg; exact ⟨hb, hg.2.1⟩)
                have hv1 : v1 q s = 0 := by
                  have := hsum0 q s hgc0; rw [hv2, hz3] at this; simpa using this
                rw [hv1]; split_ifs <;> simp
          · rw [dif_pos h11, dif_neg hs11, dif_pos h11, dif_neg hs11, neg_zero, sub_zero]
            symm; exact optVal_eq_zero_of_not K hn 0 u.1 q s (fun ⟨_, h1, h2⟩ => hs11 ⟨h1,
                hlt_of_gc h2, h2⟩)
        · rw [dif_neg h11, dif_neg h11, neg_zero, sub_zero]
          symm; exact optVal_eq_zero_of_not K hn 0 u.1 q s (fun ⟨h', _, _⟩ => h11 h')
      · -- component 2: m2_21 y1 - m2_23 y3 = u.2.1
        change optVal K hn 0 (m2_21 y1 - m2_23 y3) q s = v2 q s
        simp only [optVal_sub, m2_21, m2_23, optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl,
          optVal_optHom K hn (sh₁ := 1) (sh₂ := 0) f1 rfl, y1, y3, optVal_optMk]
        by_cases h12 : c12
        · by_cases hs12 : 0 ≤ s ∧ s - 0 < n ∧ GCond (p12 h12).1 (p12 h12).2 q.1 q.2 (s - 0)
          · rw [dif_pos h12, dif_pos hs12, dif_pos h12, dif_pos hs12]
            have hgc12 : GCond (p12 h12).1 (p12 h12).2 q.1 q.2 s := hs12.2.2
            by_cases he13 : hasE13 q s
            · have hz1 : (if h : c21 then
                  dite (0 ≤ s ∧ s - 0 < n ∧ GCond (p21 h).1 (p21 h).2 q.1 q.2 (s - 0))
                    (fun _ => if hasE13 q s then 0 else -v1 q s) (fun _ => 0)
                  else 0) = 0 := by
                split_ifs <;> rfl
              rw [hz1, zero_sub, dif_pos h12,
                dif_pos ⟨he13.2.1, by omega, by
                  have := he13.2.2; dsimp [GCond, p12, p23, ap] at hgc12 this ⊢; have :=
                      q.1.2; omega⟩,
                neg_neg]
            · rcases Nat.eq_zero_or_pos s with rfl | hspos
              · have hz3 : (if h : c23 then
                    dite (1 ≤ 0 ∧ 0 - 1 < n ∧ GCond (p23 h).1 (p23 h).2 q.1 q.2 (0 - 1))
                      (fun _ => -v2 q 0) (fun _ => 0) else 0) = 0 := by
                  split_ifs <;> first | omega | rfl
                have hv3 : v3 q 0 = 0 :=
                    optVal_eq_zero_of_not K hn 1 u.2.2 q 0 (by rintro ⟨_, h, _⟩; omega)
                have hgc0 : GCond a b q.1 q.2 0 := by dsimp [GCond, p12] at hgc12 ⊢; omega
                have h12sum : v2 q 0 = -v1 q 0 := by
                  have := hsum0 q 0 hgc0; rw [hv3, add_zero] at this
                  exact eq_neg_of_add_eq_zero_right this
                rw [hz3, sub_zero, h12sum]
                by_cases hqa : q.1.1 < a.1
                · rw [dif_pos (show c21 from ⟨by omega, h12⟩),
                    dif_pos ⟨by omega, hn, by dsimp [GCond, p21, p12] at hgc12 ⊢; omega⟩,
                    if_neg he13]
                · have hv1 : v1 q 0 = 0 := optVal_eq_zero_of_not K hn 0 u.1 q 0
                    (by rintro ⟨_, _, hg⟩; dsimp [GCond, p11] at hg; omega)
                  rw [hv1, neg_zero]; split_ifs <;> simp
              · -- s ≥ 1 and ¬ hasE13 and hgc12: forces s = b + 1!
                have hsb : s = b.1 + 1 := by
                  by_contra hne; apply he13
                  dsimp [GCond, p12] at hgc12
                  exact ⟨by omega, hspos, by dsimp [GCond, ap]; have := q.1.2; omega⟩
                have hv1 : v1 q s = 0 := optVal_eq_zero_of_not K hn 0 u.1 q s
                  (by rintro ⟨_, _, hg⟩; dsimp [GCond, p11] at hg; omega)
                have hz1 : (if h : c21 then
                    dite (0 ≤ s ∧ s - 0 < n ∧ GCond (p21 h).1 (p21 h).2 q.1 q.2 (s - 0))
                      (fun _ => if hasE13 q s then 0 else -v1 q s) (fun _ => 0)
                    else 0) = 0 := by
                  split_ifs <;> simp [hv1]
                rw [hz1, zero_sub, dif_pos h12,
                  dif_pos ⟨hspos, by omega,
                      by dsimp [GCond, p12, p23, ap] at hgc12 ⊢; have := q.1.2; omega⟩,
                  neg_neg]
          · rw [dif_pos h12, dif_neg hs12, dif_pos h12, dif_neg hs12, sub_self]
            symm; exact optVal_eq_zero_of_not K hn 0 u.2.1 q s (fun ⟨_, h1, h2⟩ => hs12 ⟨h1,
                hlt_of_gc h2, h2⟩)
        · rw [dif_neg h12, dif_neg h12, sub_self]
          symm; exact optVal_eq_zero_of_not K hn 0 u.2.1 q s (fun ⟨h', _, _⟩ => h12 h')
      · -- component 3: m2_32 y2 + m2_33 y3 = u.2.2
        change optVal K hn 1 (m2_32 y2 + m2_33 y3) q s = v3 q s
        simp only [optVal_add, m2_32, m2_33,
          optVal_optHom K hn (pf₁ := p22) (pf₂ := p13) (sh₁ := 1) (sh₂ := 1) f0 rfl,
          optVal_optHom K hn (pf₁ := p23) (pf₂ := p13) (sh₁ := 1) (sh₂ := 1) f0 rfl,
          y2, y3, optVal_optMk]
        by_cases h13 : c13
        · by_cases hs13 : 1 ≤ s ∧ s - 1 < n ∧ GCond (p13 h13).1 (p13 h13).2 q.1 q.2 (s - 1)
          · have hrw3 :
              (if h : c13 then dite (1 ≤ s ∧ s - 1 < n ∧ GCond (p13 h).1 (p13 h).2 q.1 q.2 (s - 1))
                (fun _ => if h2 : c22 then dite (1 ≤ s ∧ s - 1 < n ∧
                    GCond (p22 h2).1 (p22 h2).2 q.1 q.2 (s - 1))
                  (fun _ => if s ≤ q.1.1 then -v1 q s else v3 q s) (fun _ => 0) else 0) (fun _ =>
                      0) else 0) +
              (if h : c13 then dite (1 ≤ s ∧ s - 1 < n ∧ GCond (p13 h).1 (p13 h).2 q.1 q.2 (s - 1))
                (fun _ => if h2 : c23 then dite (1 ≤ s ∧ s - 1 < n ∧
                    GCond (p23 h2).1 (p23 h2).2 q.1 q.2 (s - 1))
                  (fun _ => -v2 q s) (fun _ => 0) else 0) (fun _ => 0) else 0) =
              (if h2 : c22 then dite (1 ≤ s ∧ s - 1 < n ∧
                  GCond (p22 h2).1 (p22 h2).2 q.1 q.2 (s - 1))
                (fun _ => if s ≤ q.1.1 then -v1 q s else v3 q s) (fun _ => 0) else 0) +
              (if h2 : c23 then dite (1 ≤ s ∧ s - 1 < n ∧
                  GCond (p23 h2).1 (p23 h2).2 q.1 q.2 (s - 1))
                (fun _ => -v2 q s) (fun _ => 0) else 0) :=
              congrArg₂ (· +
                  ·) (by rw [dif_pos h13, dif_pos hs13]) (by rw [dif_pos h13, dif_pos hs13])
            rw [hrw3]
            have hgc13 := hs13.2.2
            by_cases hsq : s ≤ q.1.1
            · -- Then GCond a b q.1 q.2 s holds, so v3 = -v1 - v2!
              have hgc0 : GCond a b q.1 q.2 s := by dsimp [GCond, p13, ap] at hgc13 ⊢; omega
              have hv3 : v3 q s = -v1 q s + -v2 q s := by
                have := hsum0 q s hgc0
                calc v3 q s = -(v1 q s + v2 q s) := eq_neg_of_add_eq_zero_right this
                  _ = -v1 q s + -v2 q s := neg_add _ _
              rw [hv3]; congr 1
              · rw [dif_pos h13]
                by_cases h22 : 1 ≤ s ∧ s - 1 < n ∧ GCond a ⟨b.1 - 1, by omega⟩ q.1 q.2 (s - 1)
                · rw [dif_pos h22, if_pos hsq]
                · rw [dif_neg h22]
                  have hv1 : v1 q s = 0 := optVal_eq_zero_of_not K hn 0 u.1 q s
                    (by rintro ⟨ha, _, hg⟩; apply h22
                        exact ⟨hs13.1, hs13.2.1, by dsimp [GCond, p11, p13] at hg hgc13 ⊢; omega⟩)
                  rw [hv1, neg_zero]
              · by_cases h23 : c23
                · rw [dif_pos h23]
                  by_cases hs23 : 1 ≤ s ∧ s - 1 < n ∧ GCond ap b q.1 q.2 (s - 1)
                  · rw [dif_pos hs23]
                  · rw [dif_neg hs23]
                    have hv2 : v2 q s = 0 := optVal_eq_zero_of_not K hn 0 u.2.1 q s
                      (by rintro ⟨_, _, hg⟩; apply hs23
                          exact ⟨hs13.1, hs13.2.1,
                              by dsimp [GCond, p12, p13, ap] at hg hgc13 ⊢; omega⟩)
                    rw [hv2, neg_zero]
                · rw [dif_neg h23]
                  have hv2 : v2 q s = 0 := optVal_eq_zero_of_not K hn 0 u.2.1 q s
                    (fun ⟨h', _, _⟩ => h23 h')
                  rw [hv2, neg_zero]
            · -- s > q.1.1, so q.1.1 = s - 1: E22 holds, v2 = 0!
              have hv2 : v2 q s = 0 := optVal_eq_zero_of_not K hn 0 u.2.1 q s
                (by rintro ⟨_, _, hg⟩; dsimp [GCond] at hg; omega)
              have hz3 : (if h : c23 then
                  dite (1 ≤ s ∧ s - 1 < n ∧ GCond (p23 h).1 (p23 h).2 q.1 q.2 (s - 1))
                    (fun _ => -v2 q s) (fun _ => 0) else 0) = 0 := by
                split_ifs <;> simp [hv2]
              rw [hz3, add_zero, dif_pos h13,
                dif_pos ⟨hs13.1, hs13.2.1, by dsimp [GCond, p13, p22, ap] at hgc13 ⊢; omega⟩,
                if_neg hsq]
          · rw [dif_pos h13, dif_neg hs13, dif_pos h13, dif_neg hs13, add_zero]
            symm; refine optVal_eq_zero_of_not K hn 1 u.2.2 q s ?_
            rintro ⟨_, h1, h2⟩
            exact hs13 ⟨h1, hlt_of_gc h2, h2⟩
        · rw [dif_neg h13, dif_neg h13, add_zero]
          symm; exact optVal_eq_zero_of_not K hn 1 u.2.2 q s (fun ⟨h', _, _⟩ => h13 h')
    · -- d₁ (d₂ y) = 0
      rw [← hy, LinearMap.mem_ker]
      refine optP_ext K hn 0 _ _ fun q s => ?_
      rw [optVal_zero]
      change optVal K hn 0
        (m1_1 (-m2_11 y.1 - m2_12 y.2.1) + m1_2 (m2_21 y.1 - m2_23 y.2.2) +
          m1_3 (m2_32 y.2.1 + m2_33 y.2.2)) q s = 0
      simp only [map_sub, map_neg, map_add, optVal_add, optVal_sub, optVal_neg,
        m1_1, m1_2, m1_3, m2_11, m2_12, m2_21, m2_23, m2_32, m2_33,
        optVal_optHom K hn (sh₁ := 0) (sh₂ := 0) f0 rfl, optVal_optHom K hn (sh₁ := 1) (sh₂ :=
            0) f1 rfl,
        optVal_optHom K hn (sh₁ := 1) (sh₂ := 1) f0 rfl, c0, p0, dif_pos trivial]
      by_cases hs0 : 0 ≤ s ∧ s - 0 < n ∧ GCond a b q.1 q.2 (s - 0)
      · simp only [dif_pos hs0]
        have hgc0 : GCond a b q.1 q.2 s := hs0.2.2
        have k1 :
            -(if h : c11 then if _ : 0 ≤ s ∧ s - 0 < n ∧ GCond (p11 h).1 (p11 h).2 q.1 q.2 (s - 0)
                then optVal K hn 0 y.1 q s else 0 else 0) +
            (if h : c12 then if _ : 0 ≤ s ∧ s - 0 < n ∧ GCond (p12 h).1 (p12 h).2 q.1 q.2 (s - 0)
                then optVal K hn 0 y.1 q s else 0 else 0) = 0 := by
          by_cases hz : optVal K hn 0 y.1 q s = 0
          · split_ifs <;> simp [hz]
          · have he : ∃ h : c21, 0 ≤ s ∧ GCond (p21 h).1 (p21 h).2 q.1 q.2 s := by
              by_contra hn'; exact hz (optVal_eq_zero_of_not K hn 0 y.1 q s hn')
            rcases he with ⟨⟨ha, hb⟩, _, hgc⟩
            rw [dif_pos ha, dif_pos ⟨by omega, hs0.2.1,
                by dsimp [GCond, p11, p21] at hgc hgc0 ⊢; omega⟩,
              dif_pos hb, dif_pos ⟨by omega, hs0.2.1,
                  by dsimp [GCond, p12, p21] at hgc hgc0 ⊢; omega⟩,
              neg_add_cancel]
        have k2 :
            -(if h : c11 then if _ : 0 ≤ s ∧ s - 0 < n ∧ GCond (p11 h).1 (p11 h).2 q.1 q.2 (s - 0)
                then optVal K hn 1 y.2.1 q s else 0 else 0) +
            (if h : c13 then if _ : 1 ≤ s ∧ s - 1 < n ∧ GCond (p13 h).1 (p13 h).2 q.1 q.2 (s - 1)
                then optVal K hn 1 y.2.1 q s else 0 else 0) = 0 := by
          by_cases hz : optVal K hn 1 y.2.1 q s = 0
          · split_ifs <;> simp [hz]
          · have he : ∃ h : c22, 1 ≤ s ∧ GCond (p22 h).1 (p22 h).2 q.1 q.2 (s - 1) := by
              by_contra hn'; exact hz (optVal_eq_zero_of_not K hn 1 y.2.1 q s hn')
            rcases he with ⟨hb, hs1, hgc⟩
            have ha : 0 < a.1 := by dsimp [GCond, p22] at hgc hgc0; omega
            rw [dif_pos ha, dif_pos ⟨by omega, hs0.2.1,
                by dsimp [GCond, p11, p22] at hgc hgc0 ⊢; omega⟩,
              dif_pos hb, dif_pos ⟨hs1, hlt_of_gc hgc,
                  by dsimp [GCond, p13, p22, ap] at hgc ⊢; have := q.1.2; omega⟩,
              neg_add_cancel]
        have k3 :
            -(if h : c12 then if _ : 0 ≤ s ∧ s - 0 < n ∧ GCond (p12 h).1 (p12 h).2 q.1 q.2 (s - 0)
                then optVal K hn 1 y.2.2 q s else 0 else 0) +
            (if h : c13 then if _ : 1 ≤ s ∧ s - 1 < n ∧ GCond (p13 h).1 (p13 h).2 q.1 q.2 (s - 1)
                then optVal K hn 1 y.2.2 q s else 0 else 0) = 0 := by
          by_cases hz : optVal K hn 1 y.2.2 q s = 0
          · split_ifs <;> simp [hz]
          · have he : ∃ h : c23, 1 ≤ s ∧ GCond (p23 h).1 (p23 h).2 q.1 q.2 (s - 1) := by
              by_contra hn'; exact hz (optVal_eq_zero_of_not K hn 1 y.2.2 q s hn')
            rcases he with ⟨hbn, hs1, hgc⟩
            have hb : 0 < b.1 := by dsimp [GCond] at hgc0; omega
            rw [dif_pos hbn, dif_pos ⟨by omega, hs0.2.1,
                by dsimp [GCond, p12, p23, ap] at hgc hgc0 ⊢; omega⟩,
              dif_pos hb, dif_pos ⟨hs1, hlt_of_gc hgc,
                  by dsimp [GCond, p13, p23, ap] at hgc hgc0 ⊢; omega⟩,
              neg_add_cancel]
        have hab : ∀ x1 x2 y1 y2 z1 z2 : K, (-x1 - x2) + (y1 - y2) + (z1 + z2) = (-x1 + y1) +
            (-x2 + z1) + (-y2 + z2) := fun _ _ _ _ _ _ => by abel
        rw [hab, k1, k2, k3, add_zero, add_zero]
      · simp only [dif_neg hs0, add_zero, sub_self, neg_zero]
  · -- 5. d₃ injective
    intro z₁ z₂ hz
    have h3 : m3_3 z₁ = m3_3 z₂ := congrArg (fun y => y.2.2) hz
    refine optP_ext K hn 1 z₁ z₂ fun q s => ?_
    by_cases he : b.1 + 1 < n ∧ 1 ≤ s ∧ GCond a b q.1 q.2 (s - 1)
    · have := congrArg (fun w => optVal K hn 1 w q s) h3
      simp only [m3_3, optVal_optHom K hn (sh₁ := 1) (sh₂ := 1) f0 rfl] at this
      have hs23 : 1 ≤ s ∧ s - 1 < n ∧ GCond ap b q.1 q.2 (s - 1) :=
        ⟨he.2.1, hlt_of_gc he.2.2,
            by have := he.2.2; dsimp [GCond, ap] at this ⊢; have := q.1.2; omega⟩
      rwa [dif_pos he.1, dif_pos hs23, dif_pos he.1, dif_pos hs23] at this
    · rw [optVal_eq_zero_of_not K hn 1 z₁ q s (fun ⟨h1, h2, h3⟩ => he ⟨h1, h2, h3⟩),
        optVal_eq_zero_of_not K hn 1 z₂ q s (fun ⟨h1, h2, h3⟩ => he ⟨h1, h2, h3⟩)]

/-! #### Radical filtration and global dimension `≤ 3` of `Γ_n` -/

private theorem hasProjDimLE_three_of_rad_zero (hn2 : 2 ≤ n) (Y : Type u)
    [AddCommGroup Y] [Module (Gam K n) Y]
    (hrad : ∀ (g : GBas n) (y : Y), 1 ≤ gWt g → eG K g • y = 0) :
    HasProjectiveDimensionLE (ModuleCat.of (Gam K n) Y) 3 := by
  classical
  have hn : 0 < n := by omega
  let : Module K Y := Module.compHom Y (algebraMap K (Gam K n))
  have hksmul : ∀ (c : K) (y : Y), c • y = algebraMap K (Gam K n) c • y := fun _ _ => rfl
  let eLin (p : Fin n × Fin n) : Y →ₗ[K] Y :=
    { toFun := fun y => idemG K hn p • y
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun c y => by
        change idemG K hn p • (algebraMap K (Gam K n) c • y) =
          algebraMap K (Gam K n) c • (idemG K hn p • y)
        rw [← mul_smul, ← mul_smul, Algebra.commutes] }
  let Yp (p : Fin n × Fin n) : Submodule K Y := LinearMap.range (eLin p)
  let Bp (p : Fin n × Fin n) := Module.Basis.ofVectorSpace K (Yp p)
  let Idx : Type u := Σ p : Fin n × Fin n, Module.Basis.ofVectorSpaceIndex K (Yp p)
  have : DecidableEq Idx := Classical.decEq Idx
  let fam : Idx → Type u := fun i => SMod K i.1
  let : ∀ i : Idx, Module (Gam K n) (fam i) := fun i => instModuleGamSMod K hn i.1
  have : ∀ (q : Fin n × Fin n) (x : SMod K q), Decidable (x ≠ 0) := fun _ x =>
      Classical.dec (x ≠ 0)
  have : ∀ (i : Idx) (x : fam i), Decidable (x ≠ 0) := fun _ x => Classical.dec (x ≠ 0)
  have hYp_idem : ∀ (q p : Fin n × Fin n) (z : Yp p),
      idemG K hn q • (z : Y) = if q = p then (z : Y) else 0 := by
    rintro q p ⟨_, y, rfl⟩
    change idemG K hn q • (idemG K hn p • y) = _
    rw [← mul_smul, idemG_mul_idemG]
    split_ifs with h
    · subst h; rfl
    · simp
  let compMap (i : Idx) : fam i →ₗ[Gam K n] Y :=
    { toFun := fun c => algebraMap K (Gam K n) (show K from c) • (Bp i.1 i.2 : Y)
      map_add' := fun a b =>
          by rw [show (show K from a + b) = (show K from a) + (show K from b) from rfl, map_add,
               add_smul]
      map_smul' := fun r c => by
        rw [← (gBasis K).sum_repr r]
        simp only [gBasis_apply]
        let toK : SMod K i.1 →+ K := AddMonoidHom.id K
        have hrhs : algebraMap K (Gam K n) (toK ((∑ g : GBas n,
            (gBasis K).repr r g • eG K g) • c)) •
              (Bp i.1 i.2 : Y) =
            ∑ g : GBas n, algebraMap K (Gam K n) (toK (((gBasis K).repr r g • eG K g) • c)) •
              (Bp i.1 i.2 : Y) := by
          rw [Finset.sum_smul, map_sum toK, map_sum, Finset.sum_smul]
        change algebraMap K (Gam K n) (toK ((∑ g : GBas n, (gBasis K).repr r g • eG K g) • c)) •
            (Bp i.1 i.2 : Y) =
          (∑ g : GBas n, (gBasis K).repr r g • eG K g) •
            (algebraMap K (Gam K n) (toK c) • (Bp i.1 i.2 : Y))
        rw [hrhs, Finset.sum_smul]; symm
        refine Finset.sum_congr rfl fun g _ => ?_
        set a₀ : K := (gBasis K).repr r g
        change (a₀ • eG K g) • (algebraMap K (Gam K n) c • (Bp i.1 i.2 : Y)) =
          algebraMap K (Gam K n) ((a₀ • eG K g) • c) • (Bp i.1 i.2 : Y)
        have h1 : (a₀ • eG K g) • (algebraMap K (Gam K n) c • (Bp i.1 i.2 : Y)) =
            algebraMap K (Gam K n) a₀ • (algebraMap K (Gam K n) c • (eG K g • (Bp i.1 i.2 : Y))) :=
                by
          rw [← mul_smul, ← mul_smul, ← mul_smul, Algebra.smul_def, mul_assoc,
            ← Algebra.commutes (show K from c) (eG K g), ← mul_assoc]
        rw [h1]
        have hact : (show K from (a₀ • eG K g) • c) =
            a₀ * (if g.1.1 = i.1 ∧ g.1.2.1 = i.1 ∧ g.1.2.2.1 = 0 then (show K from c) else 0) := by
          change sAlgHom K hn i.1 (a₀ • eG K g) c = _
          rw [map_smul]
          have : sAlgHom K hn i.1 (eG K g) =
              if g.1.1 = i.1 ∧ g.1.2.1 = i.1 ∧ g.1.2.2.1 = 0 then LinearMap.id else 0 := by
            rw [sAlgHom, AlgHom.ofLinearMap_apply, ← gBasis_apply]
            exact (gBasis K).constr_basis K _ g
          rw [this]
          by_cases hgi : g.1.1 = i.1 ∧ g.1.2.1 = i.1 ∧ g.1.2.2.1 = 0
          · rw [if_pos hgi, if_pos hgi]; rfl
          · rw [if_neg hgi, if_neg hgi, smul_zero, LinearMap.zero_apply, mul_zero]; rfl
        change _ = algebraMap K (Gam K n) (show K from (a₀ • eG K g) • c) • (Bp i.1 i.2 : Y)
        rw [hact, map_mul, mul_smul]
        refine congrArg (algebraMap K (Gam K n) a₀ • ·) ?_
        rcases Nat.eq_zero_or_pos (gWt g) with hwt | hwt
        · rcases (gWt_eq_zero_iff g).mp hwt with ⟨hgp, hgs⟩
          have heg : eG K g = idemG K hn g.1.1 := by
            apply congrArg (eG K); apply Subtype.ext
            exact Prod.ext rfl (Prod.ext hgp.symm (Fin.ext hgs))
          rw [heg, hYp_idem]
          by_cases hgi : g.1.1 = i.1
          · rw [if_pos hgi, if_pos ⟨hgi, hgp.symm.trans hgi, hgs⟩]
          · rw [if_neg hgi, if_neg (fun h => hgi h.1), map_zero, zero_smul, smul_zero]
        · rw [hrad g _ hwt, smul_zero, if_neg, map_zero, zero_smul]
          intro h; have : gWt g = 0 := (gWt_eq_zero_iff g).mpr ⟨h.1.trans h.2.1.symm, h.2.2⟩
          omega }
  let Φ : DirectSum Idx fam →ₗ[Gam K n] Y := DirectSum.toModule (Gam K n) Idx Y compMap
  have hbij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · intro u v huv
      have h0 : Φ (u - v) = 0 := by rw [map_sub, huv, sub_self]
      set w := u - v
      suffices hw : w = 0 from sub_eq_zero.mp hw
      ext ⟨p, b⟩
      change (w ⟨p, b⟩ : K) = 0
      have hpe : idemG K hn p • Φ w = 0 := by rw [h0, smul_zero]
      have hproj : ∀ x : DirectSum Idx fam,
          idemG K hn p • Φ x =
            ∑ i ∈ DFinsupp.support x, if h : i.1 = p then algebraMap K (Gam K n) (show K from
                x i) • (Bp p (h ▸ i.2) : Y) else 0 := by
        intro x
        conv_lhs =>
          rw [show Φ x = ∑ i ∈ DFinsupp.support x, compMap i (x i) by
            induction x using DirectSum.induction_on with
            | zero => simp
            | of i c =>
              have hΦ : Φ (DirectSum.of fam i c) = compMap i c := by
                rw [← DirectSum.lof_eq_of (Gam K n)]; exact DirectSum.toModule_lof (M :=
                    fam) (Gam K n) i c
              rw [hΦ]
              by_cases hc : c = 0
              · subst hc; simp
              · symm
                refine (Finset.sum_eq_single i
                  (fun j _ hji => by rw [DirectSum.of_eq_of_ne i j _ hji, map_zero])
                  (fun hni => (hni ((DFinsupp.mem_support_toFun _ i).mpr (by
                    rw [DirectSum.of_eq_same]; exact hc))).elim)).trans ?_
                rw [DirectSum.of_eq_same]
            | add a₁ a₂ ha₁ ha₂ =>
              rw [map_add, ha₁, ha₂]
              let U := DFinsupp.support a₁ ∪ DFinsupp.support a₂
              have h0 : (∑ i ∈ DFinsupp.support (a₁ + a₂), compMap i ((a₁ + a₂) i)) =
                  ∑ i ∈ U, compMap i ((a₁ + a₂) i) :=
                Finset.sum_subset DFinsupp.support_add fun i _ hi => by
                  rw [DFinsupp.notMem_support_iff.mp hi, map_zero]
              have h1 : (∑ i ∈ DFinsupp.support a₁, compMap i (a₁ i)) = ∑ i ∈ U,
                  compMap i (a₁ i) :=
                Finset.sum_subset Finset.subset_union_left fun i _ hi => by
                  rw [DFinsupp.notMem_support_iff.mp hi, map_zero]
              have h2 : (∑ i ∈ DFinsupp.support a₂, compMap i (a₂ i)) = ∑ i ∈ U,
                  compMap i (a₂ i) :=
                Finset.sum_subset Finset.subset_union_right fun i _ hi => by
                  rw [DFinsupp.notMem_support_iff.mp hi, map_zero]
              rw [h0, h1, h2, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [DirectSum.add_apply, map_add]]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun ⟨q, bq⟩ _ => ?_
        dsimp only [compMap, LinearMap.coe_mk, AddHom.coe_mk]
        change idemG K hn p • (algebraMap K (Gam K n) (x ⟨q, bq⟩) • (Bp q bq : Y)) = _
        rw [← mul_smul, ← Algebra.commutes (show K from x ⟨q, bq⟩) (idemG K hn p), mul_smul,
            hYp_idem]
        by_cases hqp : q = p
        · subst hqp; simp
        · simp [Ne.symm hqp, hqp]
      rw [hproj w] at hpe
      let S : Finset (Module.Basis.ofVectorSpaceIndex K (Yp p)) :=
        (DFinsupp.support w).biUnion fun i => if h : i.1 = p then {h ▸ i.2} else ∅
      have hsumY : (∑ b' ∈ S, (show K from w ⟨p, b'⟩) • Bp p b' : Yp p) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hpe]
        dsimp only [S]
        rw [Finset.sum_biUnion (by
          intro (i₁ : Idx) _ (i₂ : Idx) _ hne
          change Disjoint (if h : i₁.1 = p then ({h ▸ i₁.2} : Finset _) else ∅)
            (if h : i₂.1 = p then ({h ▸ i₂.2} : Finset _) else ∅)
          split_ifs with h1 h2
          · simp only [Finset.disjoint_singleton]
            intro he; apply hne
            rcases i₁ with ⟨p₁, b₁⟩; rcases i₂ with ⟨p₂, b₂⟩
            dsimp only at h1 h2 he; cases h1; cases h2; exact congrArg (Sigma.mk p) he
          · simp
          · simp
          · simp)]
        refine Finset.sum_congr rfl fun ⟨q, bq⟩ _ => ?_
        by_cases hqp : q = p
        · subst hqp; simp; rfl
        · simp [hqp]
      have hrepr : ∑ b' ∈ S, (show K from w ⟨p, b'⟩) * (if b' = b then (1 : K) else 0) = 0 := by
        have h0 := congrArg (fun z => (Bp p).repr z b) hsumY
        rw [map_sum, map_zero, Finsupp.finsetSum_apply, Finsupp.zero_apply] at h0
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self,
          Finsupp.single_apply]
      by_cases hbS : b ∈ S
      · rwa [Finset.sum_eq_single b (fun b' _ hb' => by rw [if_neg hb', mul_zero])
          (fun h => (h hbS).elim), if_pos rfl, mul_one] at hrepr
      · by_contra hne
        apply hbS
        dsimp only [S]; rw [Finset.mem_biUnion]
        exact ⟨⟨p, b⟩, (DFinsupp.mem_support_toFun w ⟨p, b⟩).mpr hne, by simp⟩
    · intro y
      have hy : y = ∑ p : Fin n × Fin n, idemG K hn p • y := by
        rw [← Finset.sum_smul, ← one_eq_sum_idemG K hn, one_smul]
      rw [hy]
      refine Submodule.sum_mem (LinearMap.range Φ) fun p _ => ?_
      let yp : Yp p := ⟨idemG K hn p • y, y, rfl⟩
      have hyp : (yp : Y) = ∑ b ∈ ((Bp p).repr yp).support,
          ((Bp p).repr yp b) • (Bp p b : Y) := by
        have := ((Bp p).linearCombination_repr yp).symm
        rw [Finsupp.linearCombination_apply, Finsupp.sum] at this
        exact (congrArg Subtype.val this).trans (Submodule.coe_sum _ _ _)
      change (yp : Y) ∈ LinearMap.range Φ
      rw [hyp]
      exact Submodule.sum_mem (LinearMap.range Φ) fun b _ =>
        let cv : fam ⟨p, b⟩ := (Bp p).repr yp b
        ⟨DirectSum.lof (Gam K n) Idx fam ⟨p, b⟩ cv,
          (DirectSum.toModule_lof (Gam K n) (⟨p, b⟩ : Idx) cv).trans
            (hksmul ((Bp p).repr yp b) (Bp p b : Y)).symm⟩
  have helem : HasElemProjDimLE (Gam K n) 3 (DirectSum Idx fam) :=
    hasElemProjDimLE_directSum 3 fam (fun i => hasElemProjDimLE_sMod K hn2 i.1)
  have hpd : HasProjectiveDimensionLE (ModuleCat.of (Gam K n) (DirectSum Idx fam)) 3 :=
    hasProjDimLE_of_elem helem
  let eIso : ModuleCat.of (Gam K n) (DirectSum Idx fam) ≅ ModuleCat.of (Gam K n) Y :=
    (LinearEquiv.ofBijective Φ hbij).toModuleIso
  let rIso : Retract (ModuleCat.of (Gam K n) Y) (ModuleCat.of (Gam K n) (DirectSum Idx fam)) :=
    { i := eIso.inv, r := eIso.hom, retract := eIso.inv_hom_id }
  exact rIso.hasProjectiveDimensionLT 4

private theorem globalDim_gam_le_three (hn2 : 2 ≤ n) :
    globalDim (Gam K n) ≤ 3 := by
  have hn : 0 < n := by omega
  refine csInf_le' ⟨3, rfl, fun X => ?_⟩
  let modKX : Module K X := Module.compHom X (algebraMap K (Gam K n))
  let genSet (k : ℕ) : Set X := { y : X | ∃ (g : GBas n) (x : X), k ≤ gWt g ∧ y = eG K g • x }
  let FK (k : ℕ) : Submodule K X := Submodule.span K (genSet k)
  have hmul_mem : ∀ (k d : ℕ) (g : GBas n) (y : X), d ≤ gWt g → y ∈ FK k →
      eG K g • y ∈ FK (k + d) := by
    intro k d g y hdg hy
    refine Submodule.span_induction (p := fun y _ => eG K g • y ∈ FK (k + d)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨g₀, x, hgk, rfl⟩
      rw [← mul_smul, eG_mul]
      split_ifs with hm
      · refine Submodule.subset_span ⟨_, x, ?_, rfl⟩
        unfold gWt at hdg hgk ⊢; dsimp only
        have h1 := g.2; have h0 := g₀.2
        have ha : g.1.1.1.1 = g₀.1.2.1.1.1 := congrArg (fun z => z.1.1) hm.1
        have hb : g.1.1.2.1 = g₀.1.2.1.2.1 := congrArg (fun z => z.2.1) hm.1
        dsimp only [GCond] at h1 h0; omega
      · rw [zero_smul]; exact Submodule.zero_mem _
    · rw [smul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [smul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      change eG K g • (algebraMap K (Gam K n) c • a) ∈ FK (k + d)
      rw [← mul_smul, ← Algebra.commutes, mul_smul]
      exact Submodule.smul_mem (FK (k + d)) c ha
  let F (k : ℕ) : Submodule (Gam K n) X :=
    { carrier := (FK k : Set X)
      add_mem' := (FK k).add_mem'
      zero_mem' := (FK k).zero_mem'
      smul_mem' := fun r y hy => by
        change r • y ∈ FK k
        rw [← (gBasis K).sum_repr r]
        simp only [gBasis_apply, Finset.sum_smul]
        refine Submodule.sum_mem (FK k) fun g _ => ?_
        rw [Algebra.smul_def, mul_smul]
        exact Submodule.smul_mem (FK k) ((gBasis K).repr r g)
          (by simpa using hmul_mem k 0 g y (Nat.zero_le _) hy) }
  have hF_anti : ∀ k, F (k + 1) ≤ F k := fun k =>
    Submodule.span_mono fun _ ⟨g, x, hgk, hy⟩ => ⟨g, x, by omega, hy⟩
  have hF_pd : ∀ j : ℕ, HasProjectiveDimensionLE (ModuleCat.of (Gam K n) (F (5 * n + 1 - j))) 3 :=
      by
    intro j; induction j with
    | zero =>
      simp only [Nat.sub_zero]
      have hbot : F (5 * n + 1) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro y hy
        change y ∈ FK (5 * n + 1) at hy
        refine Submodule.span_induction (p := fun y _ => y = 0) ?_ rfl
          (fun _ _ _ _ ha hb => by rw [ha, hb, add_zero])
          (fun c _ _ ha => by rw [ha, smul_zero]) hy
        rintro _ ⟨g, _, hgk, _⟩; exfalso; have := gWt_le g; omega
      have : Subsingleton (F (5 * n + 1)) :=
        ⟨fun a b => Subtype.ext (by
          have ha : a.1 = 0 :=
              (Submodule.mem_bot (Gam K n)).mp (hbot ▸ a.2 : a.1 ∈ (⊥ : Submodule (Gam K n) X))
          have hb : b.1 = 0 :=
              (Submodule.mem_bot (Gam K n)).mp (hbot ▸ b.2 : b.1 ∈ (⊥ : Submodule (Gam K n) X))
          rw [ha, hb])⟩
      have : Module.Projective (Gam K n) (F (5 * n + 1)) :=
        Module.Projective.of_lifting_property' fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩
      have : Projective (ModuleCat.of (Gam K n) (F (5 * n + 1))) := inferInstance
      infer_instance
    | succ j ih =>
      by_cases hj : j < 5 * n + 1
      · set k := 5 * n + 1 - (j + 1)
        have hk1 : 5 * n + 1 - j = k + 1 := by omega
        rw [hk1] at ih
        let inc : F (k + 1) →ₗ[Gam K n] F k := Submodule.inclusion (hF_anti k)
        let S : Submodule (Gam K n) (F k) := LinearMap.range inc
        have hq_rad : ∀ (g : GBas n) (q : F k ⧸ S), 1 ≤ gWt g → eG K g • q = 0 := by
          intro g q hg
          rcases Submodule.Quotient.mk_surjective S q with ⟨y, rfl⟩
          change Submodule.Quotient.mk (eG K g • y) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact ⟨⟨eG K g • y.1, hmul_mem k 1 g y.1 hg y.2⟩, rfl⟩
        have hQpd : HasProjectiveDimensionLE (ModuleCat.of (Gam K n) (F k ⧸ S)) 3 :=
          hasProjDimLE_three_of_rad_zero K hn2 (F k ⧸ S) hq_rad
        have hKpd : HasProjectiveDimensionLE (ModuleCat.of (Gam K n) (F (k + 1))) 3 := ih
        have hse := shortExact_of_surj inc S.mkQ (Submodule.inclusion_injective (hF_anti k))
          (Submodule.mkQ_surjective S)
          (fun y => by rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; rfl)
        change HasProjectiveDimensionLT (ModuleCat.of (Gam K n) (F k)) 4
        exact hse.hasProjectiveDimensionLT_X₂ 4 inferInstance inferInstance
      · have e1 : 5 * n + 1 - (j + 1) = 0 := by omega
        have e2 : 5 * n + 1 - j = 0 := by omega
        rw [e2] at ih; rwa [e1]
  have hF0 : HasProjectiveDimensionLE (ModuleCat.of (Gam K n) (F 0)) 3 := by
    have := hF_pd (5 * n + 1); rwa [Nat.sub_self] at this
  have htop : F 0 = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx : x = ∑ p : Fin n × Fin n, idemG K hn p • x := by
      rw [← Finset.sum_smul, ← one_eq_sum_idemG K hn, one_smul]
    rw [hx]
    exact Submodule.sum_mem (F 0) fun p _ => Submodule.subset_span ⟨_, x, Nat.zero_le _, rfl⟩
  let eTop : ModuleCat.of (Gam K n) (F 0) ≅ X :=
    ((LinearEquiv.ofTop (F 0) htop).toModuleIso)
  let rTop : Retract X (ModuleCat.of (Gam K n) (F 0)) :=
    { i := eTop.inv, r := eTop.hom, retract := eTop.inv_hom_id }
  exact rTop.hasProjectiveDimensionLT 4

private theorem repDim_le_three (hn2 : 2 ≤ n) :
    repDim K (AuslanderAlgebra K n) ≤ 3 :=
  le_trans
    (csInf_le' ⟨GenCogen K n, inferInstance, inferInstance, inferInstance, inferInstance,
      isGeneratorCogenerator_genCogen K (by omega), rfl⟩)
    (globalDim_gam_le_three K hn2)

end UpperBound

/-! ### Part 4: Auslander's lower bound, `7m`-dimensional indecomposables, and main theorem -/

section LowerBound

variable (K : Type u) [Field K]

/-- Auslander's theorem (1971): if `M` is a finite-dimensional generator-cogenerator for a
finite-dimensional `K`-algebra `A` and `gl.dim(End_A(M)^op) ≤ 2`, then every finite-dimensional
left `A`-module `X` is an `A`-linear direct summand of a finite direct sum `Fin r → M`. -/
private theorem summand_of_globalDim_le_two {A : Type u} [Ring A] [Algebra K A]
    {M : Type u} [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]
    (hgc : IsGeneratorCogenerator K A M)
    (hgld : ∀ Y : ModuleCat.{u} (Module.End A M)ᵐᵒᵖ, HasProjectiveDimensionLE Y 2)
    (X : Type u) [AddCommGroup X] [Module K X] [Module A X] [IsScalarTower K A X]
    [Module.Finite K X] :
    ∃ (r : ℕ) (τ : X →ₗ[A] Fin r → M) (π : (Fin r → M) →ₗ[A] X),
      π.comp τ = LinearMap.id := by
  have : Module.Finite K M := hgc.1
  let Λ : Type u := (Module.End A M)ᵐᵒᵖ
  -- Functor F(U) = Hom_A(M, U) as a left Λ-module via (op e • f) = f ∘ e
  let instModΛ (U : Type u) [AddCommGroup U] [Module A U] : Module Λ (M →ₗ[A] U) :=
    { smul := fun e f => f.comp (MulOpposite.unop e)
      one_smul := fun _ => LinearMap.ext fun _ => rfl
      mul_smul := fun _ _ _ => LinearMap.ext fun _ => rfl
      smul_zero := fun _ => LinearMap.ext fun _ => rfl
      smul_add := fun _ _ _ => LinearMap.ext fun _ => rfl
      add_smul := fun e₁ e₂ f => LinearMap.ext fun m =>
          map_add f (MulOpposite.unop e₁ m) (MulOpposite.unop e₂ m)
      zero_smul := fun f => f.comp_zero }
  let fMap {U V : Type u} [AddCommGroup U] [Module A U] [AddCommGroup V] [Module A V]
      (g : U →ₗ[A] V) :
      @LinearMap Λ Λ _ _ (RingHom.id Λ) (M →ₗ[A] U) (M →ₗ[A] V) _ _ (instModΛ U) (instModΛ V) :=
    letI := instModΛ U; letI := instModΛ V
    { toFun := fun f => g.comp f
      map_add' := fun _ _ => LinearMap.ext fun _ => map_add g _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  have hProjPow : ∀ k : ℕ,
      letI := instModΛ (Fin k → M)
      Module.Projective Λ (M →ₗ[A] (Fin k → M)) := fun k => by
    let := instModΛ (Fin k → M)
    let e : (Fin k → Λ) ≃ₗ[Λ] (M →ₗ[A] (Fin k → M)) :=
      { toFun := fun v =>
          { toFun := fun m i => MulOpposite.unop (v i) m
            map_add' := fun _ _ => funext fun i => map_add (MulOpposite.unop (v i)) _ _
            map_smul' := fun a m => funext fun i => map_smul (MulOpposite.unop (v i)) a m }
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f i => MulOpposite.op ((LinearMap.proj i).comp f)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Module.Projective.of_equiv e
  -- 1. Embed 0 → X → M^{k₀} → M^{k₁} and shift projective dimension twice to get F(X) projective
  rcases (hgc.2 X inferInstance).2 with ⟨k₀, ι, hι⟩
  let C := (Fin k₀ → M) ⧸ LinearMap.range ι
  let : Module K (LinearMap.range ι) :=
    Submodule.module' ((LinearMap.range ι).restrictScalars K)
  let Rsub : Submodule K (Fin k₀ → M) := (LinearMap.range ι).restrictScalars K
  have hfinC : Module.Finite K C :=
    Module.Finite.of_surjective (Rsub.mkQ) (Submodule.mkQ_surjective Rsub)
  rcases (hgc.2 C hfinC).2 with ⟨k₁, j, hj⟩
  let g : (Fin k₀ → M) →ₗ[A] (Fin k₁ → M) := j.comp (LinearMap.range ι).mkQ
  have hker_g : ∀ u : Fin k₀ → M, g u = 0 ↔ ∃ x : X, ι x = u := fun u => by
    change j ((LinearMap.range ι).mkQ u) = 0 ↔ u ∈ LinearMap.range ι
    rw [← map_zero j, hj.eq_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hFX_proj : letI := instModΛ X; Module.Projective Λ (M →ₗ[A] X) := by
    let := instModΛ X
    let := instModΛ (Fin k₀ → M)
    let := instModΛ (Fin k₁ → M)
    let fg := fMap g
    let fi := fMap ι
    have hfi_inj : Function.Injective fi := fun a b hab =>
      LinearMap.ext fun m => hι (LinearMap.congr_fun hab m)
    have hex1 : ∀ f : M →ₗ[A] (Fin k₀ → M), fg f = 0 ↔ ∃ h : M →ₗ[A] X, fi h = f := by
      intro f
      refine ⟨fun hf => ?_, fun ⟨h, hh⟩ => by
        rw [← hh]; apply LinearMap.ext; intro m
        exact (hker_g (ι (h m))).mpr ⟨h m, rfl⟩⟩
      have hm : ∀ m : M, ∃ x : X, ι x = f m := fun m =>
        (hker_g (f m)).mp (LinearMap.congr_fun hf m)
      choose hx hhx using hm
      refine ⟨{ toFun := hx
                map_add' := fun m₁ m₂ => hι (by rw [map_add, hhx, hhx, hhx, map_add])
                map_smul' := fun a m =>
                    hι (by change ι (hx (a • m)) = ι (a • hx m); rw [hhx, map_smul, map_smul, hhx])
                    },
        LinearMap.ext hhx⟩
    let Q := LinearMap.range fg
    let Cok := (M →ₗ[A] (Fin k₁ → M)) ⧸ Q
    have hse2 := shortExact_of_surj (Λ := Λ) Q.subtype Q.mkQ Subtype.val_injective
      (Submodule.mkQ_surjective Q)
      (fun y => ⟨fun hy => ⟨(⟨y, (Submodule.Quotient.mk_eq_zero Q).mp hy⟩ : Q), rfl⟩,
        fun ⟨z, hz⟩ => hz ▸ (Submodule.Quotient.mk_eq_zero Q).mpr z.2⟩)
    have : Module.Projective Λ (M →ₗ[A] (Fin k₁ → M)) := hProjPow k₁
    have : Projective (ModuleCat.of Λ (M →ₗ[A] (Fin k₁ → M))) := inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of Λ Cok) 2 := hgld (ModuleCat.of Λ Cok)
    have hQ_pd : HasProjectiveDimensionLT (ModuleCat.of Λ Q) 2 :=
      hse2.hasProjectiveDimensionLT_X₁ 2 inferInstance inferInstance
    let fgR : (M →ₗ[A] (Fin k₀ → M)) →ₗ[Λ] Q :=
      { toFun := fun f => ⟨fg f, f, rfl⟩
        map_add' := fun a b => Subtype.ext (map_add fg a b)
        map_smul' := fun r a => Subtype.ext (map_smul fg r a) }
    have hfgR_surj : Function.Surjective fgR := by rintro ⟨_, f, hf⟩; exact ⟨f, Subtype.ext hf⟩
    have hse1 := @shortExact_of_surj Λ _ (M →ₗ[A] X) (M →ₗ[A] (Fin k₀ → M)) Q
      _ (instModΛ X) _ (instModΛ (Fin k₀ → M)) _ Q.module fi fgR hfi_inj hfgR_surj
      (fun f => by
        rw [show fgR f = 0 ↔ fg f = 0 from
          ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩]
        exact hex1 f)
    have : Module.Projective Λ (M →ₗ[A] (Fin k₀ → M)) := hProjPow k₀
    have : Projective (ModuleCat.of Λ (M →ₗ[A] (Fin k₀ → M))) := inferInstance
    have hFX_lt : HasProjectiveDimensionLT (ModuleCat.of Λ (M →ₗ[A] X)) 1 :=
      hse1.hasProjectiveDimensionLT_X₁ 1 inferInstance hQ_pd
    have : HasProjectiveDimensionLE (ModuleCat.of Λ (M →ₗ[A] X)) 0 := hFX_lt
    have : Projective (ModuleCat.of Λ (M →ₗ[A] X)) := inferInstance
    exact Module.Projective.of_lifting_property'' fun f hf => by
      have : Epi (ModuleCat.ofHom f) := (ModuleCat.epi_iff_surjective _).mpr hf
      rcases Projective.factors (𝟙 (ModuleCat.of Λ (M →ₗ[A] X))) (ModuleCat.ofHom f) with ⟨h, hh⟩
      exact ⟨h.hom, LinearMap.ext fun z => LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hh) z⟩
  -- 2. Build a finite K-spanning family f₁, ..., f_r of Hom_A(M, X) so F(π) : F(M^r) → F(X) is
  -- onto
  let toKMap : (M →ₗ[A] X) →ₗ[K] (M →ₗ[K] X) :=
    { toFun := fun f => f.restrictScalars K
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfinHom : Module.Finite K (M →ₗ[A] X) :=
    Module.Finite.of_injective toKMap (fun _ _ h => LinearMap.ext fun m => LinearMap.congr_fun h m)
  let bH := Module.finBasis K (M →ₗ[A] X)
  let r := Module.finrank K (M →ₗ[A] X)
  let π : (Fin r → M) →ₗ[A] X :=
    { toFun := fun u => ∑ t : Fin r, bH t (u t)
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun a u => by simp [Finset.smul_sum] }
  let := instModΛ X
  let := instModΛ (Fin r → M)
  have hFπ_surj : Function.Surjective (fMap π) := by
    intro f
    refine ⟨{ toFun := fun m t => (bH.repr f t) • m
              map_add' := fun _ _ => funext fun _ => smul_add _ _ _
              map_smul' := fun a m => funext fun t =>
                (smul_comm a (bH.repr f t) m).symm }, ?_⟩
    apply LinearMap.ext; intro m
    change ∑ t : Fin r, bH t ((bH.repr f t) • m) = f m
    have hkl : ∀ (t : Fin r) (c : K), bH t (c • m) = c • bH t m := fun t c =>
      (bH t).restrictScalars K |>.map_smul c m
    simp_rw [hkl]
    have hrep := LinearMap.congr_fun (bH.sum_repr f) m
    rwa [LinearMap.sum_apply] at hrep
  have : Module.Projective Λ (M →ₗ[A] X) := hFX_proj
  rcases Module.projective_lifting_property (fMap π) LinearMap.id hFπ_surj with ⟨σ, hσ⟩
  have hπσ : ∀ h : M →ₗ[A] X, π.comp (σ h) = h := fun h => LinearMap.congr_fun hσ h
  have hσ_nat : ∀ (h : M →ₗ[A] X) (e : M →ₗ[A] M), σ (h.comp e) = (σ h).comp e :=
    fun h e => σ.map_smul (MulOpposite.op e) h
  -- 3. Descend S(u) = ∑_l σ(q_l)(u_l) along a surjection q : M^s ↠ X to get an A-section τ of π
  rcases (hgc.2 X inferInstance).1 with ⟨s, q, hq⟩
  let ql (l : Fin s) : M →ₗ[A] X := q.comp (LinearMap.single A (fun _ : Fin s => M) l)
  let S : (Fin s → M) →ₗ[A] (Fin r → M) :=
    { toFun := fun u => ∑ l : Fin s, σ (ql l) (u l)
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun a u => by simp [Finset.smul_sum] }
  have hkerS : LinearMap.ker q ≤ LinearMap.ker S := by
    let Kq : Submodule A (Fin s → M) := LinearMap.ker q
    let KqK : Submodule K (Fin s → M) := Kq.restrictScalars K
    have hfinKq : Module.Finite K Kq := inferInstanceAs (Module.Finite K KqK)
    rcases (hgc.2 Kq hfinKq).1 with ⟨t, p, hp⟩
    intro u hu
    rcases hp ⟨u, hu⟩ with ⟨v, hv⟩
    have hu_eq : u = ∑ d : Fin t, (p (Pi.single d (v d))).1 := by
      have := congrArg Subtype.val hv
      rw [← Finset.univ_sum_single v, map_sum, Submodule.coe_sum] at this
      exact this.symm
    rw [LinearMap.mem_ker, hu_eq, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    let ed (l : Fin s) : M →ₗ[A] M :=
      (LinearMap.proj l).comp (Kq.subtype.comp (p.comp (LinearMap.single A (fun _ => M) d)))
    change ∑ l : Fin s, σ (ql l) (ed l (v d)) = 0
    have hcomp : ∑ l : Fin s, (σ (ql l)).comp (ed l) = 0 := by
      simp_rw [← hσ_nat]
      rw [← map_sum]
      suffices hsum0 : ∑ l : Fin s, (ql l).comp (ed l) = 0 by rw [hsum0, map_zero]
      apply LinearMap.ext; intro m
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.zero_apply, ql, ed,
        LinearMap.proj_apply, Submodule.coe_subtype, ← map_sum, LinearMap.single_apply,
        Finset.univ_sum_single]
      exact (p (Pi.single d m)).2
    simpa [LinearMap.sum_apply] using LinearMap.congr_fun hcomp (v d)
  let qEquiv : ((Fin s → M) ⧸ LinearMap.ker q) ≃ₗ[A] X := q.quotKerEquivOfSurjective hq
  let τ : X →ₗ[A] (Fin r → M) :=
      (Submodule.liftQ (LinearMap.ker q) S hkerS).comp qEquiv.symm.toLinearMap
  refine ⟨r, τ, π, LinearMap.ext fun x => ?_⟩
  rcases hq x with ⟨u, rfl⟩
  have hqE : qEquiv.symm (q u) = Submodule.Quotient.mk u :=
    qEquiv.injective (by rw [qEquiv.apply_symm_apply]; rfl)
  change π (Submodule.liftQ (LinearMap.ker q) S hkerS (qEquiv.symm (q u))) = q u
  rw [hqE, Submodule.liftQ_apply]
  change π (∑ l : Fin s, σ (ql l) (u l)) = q u
  rw [map_sum]
  have hterm : ∀ l : Fin s, π (σ (ql l) (u l)) = ql l (u l) :=
    fun l => LinearMap.congr_fun (hπσ (ql l)) (u l)
  simp_rw [hterm, ql, LinearMap.comp_apply, ← map_sum, LinearMap.single_apply,
    Finset.univ_sum_single]

/-! #### Quiver representations into `AuslanderAlgebra K n` and `7m`-dimensional family `W_m` -/

private theorem exists_quiverToAMod {n : ℕ} (hn : 1 ≤ n) (V : Fin n → Type u)
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (α : ∀ (i : ℕ) (hi : i + 1 < n), V ⟨i, by omega⟩ →ₗ[K] V ⟨i + 1, hi⟩)
    (β : ∀ (i : ℕ) (hi : i + 1 < n), V ⟨i + 1, hi⟩ →ₗ[K] V ⟨i, by omega⟩)
    (hrel0 : ∀ h0 : 1 < n, (β 0 h0).comp (α 0 h0) = 0)
    (hrelS : ∀ (i : ℕ) (h2 : i + 2 < n),
      (β (i + 1) h2).comp (α (i + 1) h2) = (α i (by omega)).comp (β i (by omega))) :
    let fz : Fin n := ⟨0, by omega⟩
    ∃ ρ : AuslanderAlgebra K n →ₐ[K] Module.End K (∀ i : Fin n, V i),
      (∀ (i : Fin n) (w : ∀ k, V k),
        ρ (eA K ⟨(i, i, fz), by dsimp [fz]; omega, by dsimp [fz]; omega⟩) w = Pi.single i (w i)) ∧
      (∀ (i : ℕ) (hi : i + 1 < n) (v : V ⟨i, by omega⟩),
        ρ (eA K ⟨(⟨i + 1, hi⟩, ⟨i, by omega⟩, fz), by dsimp [fz]; omega, by dsimp [fz]; omega⟩)
          (Pi.single ⟨i, by omega⟩ v) = Pi.single ⟨i + 1, hi⟩ (α i hi v)) ∧
      (∀ (h1 : 1 < n) (i : ℕ) (hi : i + 1 < n) (v : V ⟨i + 1, hi⟩),
        ρ (eA K ⟨(⟨i, by omega⟩, ⟨i + 1, hi⟩, ⟨1, h1⟩), by dsimp; omega, by dsimp; omega⟩)
          (Pi.single ⟨i + 1, hi⟩ v) = Pi.single ⟨i, by omega⟩ (β i hi v)) := by
  intro fz
  let E := ∀ i : Fin n, V i
  let eE (a : ℕ) : Module.End K E :=
    { toFun := fun w k => if k.1 = a then w k else 0
      map_add' := fun u v => by
        funext k; by_cases h : k.1 = a
        · change (if k.1 = a then u k + v k else 0) =
            (if k.1 = a then u k else 0) + (if k.1 = a then v k else 0)
          simp [h]
        · change (if k.1 = a then _ else (0 : V k)) =
            (if k.1 = a then _ else 0) + (if k.1 = a then _ else 0)
          simp [h]
      map_smul' := fun c u => by
        funext k; by_cases h : k.1 = a
        · change (if k.1 = a then c • u k else 0) = c • (if k.1 = a then u k else 0)
          simp [h]
        · change (if k.1 = a then _ else (0 : V k)) = c • (if k.1 = a then _ else 0)
          simp [h] }
  let αFun (w : E) : E := fun k =>
    match k with
    | ⟨0, _⟩ => 0
    | ⟨a + 1, ha⟩ => α a ha (w ⟨a, by omega⟩)
  let αE : Module.End K E :=
    { toFun := αFun
      map_add' := fun u v => by
        funext ⟨k, hk⟩; rcases k with _ | a
        · exact (add_zero 0).symm
        · exact map_add (α a hk) _ _
      map_smul' := fun c u => by
        funext ⟨k, hk⟩; rcases k with _ | a
        · exact (smul_zero c).symm
        · exact map_smul (α a hk) c _ }
  let βFun (w : E) : E := fun k =>
    match k with
    | ⟨a, _⟩ => if ha : a + 1 < n then β a ha (w ⟨a + 1, ha⟩) else 0
  let βE : Module.End K E :=
    { toFun := βFun
      map_add' := fun u v => by
        funext ⟨a, ha⟩
        change βFun (u + v) ⟨a, ha⟩ = βFun u ⟨a, ha⟩ + βFun v ⟨a, ha⟩
        dsimp only [βFun]
        by_cases h : a + 1 < n
        · rw [dif_pos h, dif_pos h, dif_pos h]; exact map_add (β a h) (u ⟨a + 1, h⟩) (v ⟨a + 1, h⟩)
        · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
      map_smul' := fun c u => by
        funext ⟨a, ha⟩
        change βFun (c • u) ⟨a, ha⟩ = c • βFun u ⟨a, ha⟩
        dsimp only [βFun]
        by_cases h : a + 1 < n
        · rw [dif_pos h, dif_pos h]; exact map_smul (β a h) c (u ⟨a + 1, h⟩)
        · rw [dif_neg h, dif_neg h, smul_zero] }
  have heE_app : ∀ (a : ℕ) (w : E) (k : Fin n), eE a w k = if k.1 = a then w k else 0 :=
    fun _ _ _ => rfl
  have heE_mul : ∀ a b : ℕ, eE a * eE b = if a = b then eE a else 0 := fun a b => by
    apply LinearMap.ext; intro w; funext k
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, heE_app]
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, heE_app]; split_ifs <;> rfl
    · rw [if_neg hab]; change _ = (0 : V k); split_ifs <;> [omega; rfl; rfl]
  have hα_eE : ∀ a : ℕ, αE * eE a = eE (a + 1) * αE := fun a => by
    apply LinearMap.ext; intro w; funext ⟨k, hk⟩
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, heE_app]
    rcases k with _ | b
    · change (0 : V ⟨0, hk⟩) = if 0 = a + 1 then _ else 0; rw [if_neg (by omega)]
    · change α b hk (if b = a then w ⟨b, by omega⟩ else 0) =
        if b + 1 = a + 1 then α b hk (w ⟨b, by omega⟩) else 0
      by_cases hba : b = a
      · rw [if_pos hba, if_pos (by omega)]
      · rw [if_neg hba, if_neg (by omega), map_zero]
  have hβ_eE : ∀ a : ℕ, 0 < a → βE * eE a = eE (a - 1) * βE := fun a ha => by
    apply LinearMap.ext; intro w; funext ⟨b, hb⟩
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, heE_app]
    change (if h : b + 1 < n then β b h (if b + 1 = a then w ⟨b + 1, h⟩ else 0) else (0 : V ⟨b,
        hb⟩)) =
      if b = a - 1 then (if h : b + 1 < n then β b h (w ⟨b + 1, h⟩) else (0 : V ⟨b, hb⟩)) else 0
    by_cases h : b + 1 < n
    · rw [dif_pos h, dif_pos h]
      by_cases hba : b + 1 = a
      · rw [if_pos hba, if_pos (by omega)]
      · rw [if_neg hba, if_neg (by omega), map_zero]
    · rw [dif_neg h]; split_ifs <;> rfl
  have hβ_eE0 : βE * eE 0 = 0 := by
    apply LinearMap.ext; intro w; funext ⟨b, hb⟩
    change (if h : b + 1 < n then β b h (if b + 1 = 0 then w ⟨b + 1, h⟩ else 0) else (0 : V ⟨b,
        hb⟩)) = 0
    by_cases h : b + 1 < n
    · rw [dif_pos h, if_neg (by omega), map_zero]
    · exact dif_neg h
  have hαpow_eE : ∀ u a : ℕ, (αE ^ u) * eE a = eE (a + u) * (αE ^ u) := fun u => by
    induction u with
    | zero => intro a; simp
    | succ u ih =>
      intro a
      calc (αE ^ (u + 1)) * eE a = αE * ((αE ^ u) * eE a) := by rw [pow_succ', mul_assoc]
        _ = (αE * eE (a + u)) * (αE ^ u) := by rw [ih a, mul_assoc]
        _ = eE (a + (u + 1)) * (αE ^ (u + 1)) := by
          rw [hα_eE, show a + u + 1 = a + (u + 1) by omega, mul_assoc, ← pow_succ']
  have hβpow_eE : ∀ s a : ℕ, s ≤ a → (βE ^ s) * eE a = eE (a - s) * (βE ^ s) := fun s => by
    induction s with
    | zero => intro a _; simp
    | succ s ih =>
      intro a h
      calc (βE ^ (s + 1)) * eE a = βE * ((βE ^ s) * eE a) := by rw [pow_succ', mul_assoc]
        _ = (βE * eE (a - s)) * (βE ^ s) := by rw [ih a (by omega), mul_assoc]
        _ = eE (a - (s + 1)) * (βE ^ (s + 1)) := by
          rw [hβ_eE (a - s) (by omega), show a - s - 1 = a - (s + 1) by omega, mul_assoc,
            ← pow_succ']
  have hcomm1 : ∀ a : ℕ, a + 1 < n →
      βE * αE * eE a = if 0 < a then αE * βE * eE a else 0 := fun a han => by
    apply LinearMap.ext; intro w; funext ⟨b, hb⟩
    rcases a with _ | a
    · rw [if_neg (by omega)]
      change (if h : b + 1 < n then β b h (α b h (if b = 0 then w ⟨b, hb⟩ else 0)) else (0 : V ⟨b,
          hb⟩)) = 0
      rcases b with _ | b
      · rw [dif_pos han, if_pos rfl]; exact LinearMap.congr_fun (hrel0 han) (w ⟨0, hb⟩)
      · by_cases h : b + 1 + 1 < n
        · rw [dif_pos h, if_neg (by omega), map_zero, map_zero]
        · exact dif_neg h
    · rw [if_pos (by omega)]
      rcases b with _ | b
      · change (if h : 1 < n then β 0 h (α 0 h (if 0 = a + 1 then w ⟨0, hb⟩ else 0)) else
          (0 : V ⟨0, hb⟩)) = 0
        rw [dif_pos (by omega), if_neg (by omega), map_zero, map_zero]
      · change (if h : b + 1 + 1 < n then β (b + 1) h
            (α (b + 1) h (if b + 1 = a + 1 then w ⟨b + 1, hb⟩ else 0)) else 0) =
          α b hb (if h2 : b + 1 < n then β b h2
            (if b + 1 = a + 1 then w ⟨b + 1, h2⟩ else 0) else 0)
        by_cases hba : b = a
        · subst hba
          rw [dif_pos han, dif_pos hb, if_pos rfl]
          exact LinearMap.congr_fun (hrelS b han) (w ⟨b + 1, hb⟩)
        · rw [dif_pos hb, if_neg (by omega), map_zero, map_zero]
          by_cases h : b + 1 + 1 < n
          · rw [dif_pos h, if_neg (by omega), map_zero, map_zero]
          · exact dif_neg h
  have hcommU : ∀ u a : ℕ, a + u < n →
      βE * (αE ^ u) * eE a = if 0 < a then (αE ^ u) * βE * eE a else 0 := fun u => by
    induction u with
    | zero =>
      intro a _
      simp only [pow_zero, mul_one, one_mul]
      by_cases ha : 0 < a
      · exact (if_pos ha).symm
      · have ha0 : a = 0 := by omega
        subst ha0; rw [if_neg ha]; exact hβ_eE0
    | succ u ih =>
      intro a han
      rcases u with _ | u
      · rw [pow_one]; exact hcomm1 a han
      · have hstep : βE * (αE ^ (u + 2)) * eE a =
            (βE * αE * eE (a + (u + 1))) * ((αE ^ (u + 1)) * eE a) := by
          have heidem : eE a * eE a = eE a := by rw [heE_mul, if_pos rfl]
          calc βE * (αE ^ (u + 2)) * eE a
              = βE * αE * ((αE ^ (u + 1)) * (eE a * eE a)) := by
                rw [heidem, pow_succ']; simp only [mul_assoc]
            _ = βE * αE * (eE (a + (u + 1)) * (αE ^ (u + 1)) * eE a) := by
                rw [← mul_assoc (αE ^ (u + 1)), hαpow_eE]
            _ = (βE * αE * eE (a + (u + 1))) * ((αE ^ (u + 1)) * eE a) := by
                simp only [mul_assoc]
        rw [hstep, hcomm1 (a + (u + 1)) (by omega), if_pos (by omega)]
        have hstep2 : (αE * βE * eE (a + (u + 1))) * ((αE ^ (u + 1)) * eE a) =
            αE * (βE * (αE ^ (u + 1)) * eE a) := by
          have h1 : eE (a + (u + 1)) * ((αE ^ (u + 1)) * eE a) = (αE ^ (u + 1)) * eE a := by
            rw [hαpow_eE, ← mul_assoc, heE_mul, if_pos rfl]
          calc (αE * βE * eE (a + (u + 1))) * ((αE ^ (u + 1)) * eE a)
              = αE * βE * (eE (a + (u + 1)) * ((αE ^ (u + 1)) * eE a)) := by simp only [mul_assoc]
            _ = αE * (βE * (αE ^ (u + 1)) * eE a) := by rw [h1]; simp only [mul_assoc]
        rw [hstep2, ih a (by omega)]
        by_cases ha : 0 < a
        · rw [if_pos ha, if_pos ha, show αE ^ (u + 1 + 1) = αE * αE ^ (u + 1) from pow_succ' _ _]
          simp only [mul_assoc]
        · rw [if_neg ha, if_neg ha, mul_zero]
  have hcommTU : ∀ t u a : ℕ, a + u < n →
      (βE ^ t) * (αE ^ u) * eE a = if t ≤ a then (αE ^ u) * (βE ^ t) * eE a else 0 := fun t => by
    induction t with
    | zero => intro u a _; simp
    | succ t ih =>
      intro u a han
      have h1 : (βE ^ (t + 1)) * (αE ^ u) * eE a = (βE ^ t) * (βE * (αE ^ u) * eE a) := by
        rw [pow_succ]; simp only [mul_assoc]
      rw [h1, hcommU u a han]
      by_cases ha : 0 < a
      · rw [if_pos ha]
        have h2 : (βE ^ t) * ((αE ^ u) * βE * eE a) =
            ((βE ^ t) * (αE ^ u) * eE (a - 1)) * (βE * eE a) := by
          have he : βE * eE a = eE (a - 1) * (βE * eE a) := by
            rw [hβ_eE a ha, ← mul_assoc, heE_mul, if_pos rfl]
          calc (βE ^ t) * ((αE ^ u) * βE * eE a)
              = (βE ^ t) * (αE ^ u) * (βE * eE a) := by simp only [mul_assoc]
            _ = (βE ^ t) * (αE ^ u) * (eE (a - 1) * (βE * eE a)) := by rw [← he]
            _ = ((βE ^ t) * (αE ^ u) * eE (a - 1)) * (βE * eE a) := by simp only [mul_assoc]
        rw [h2, ih u (a - 1) (by omega)]
        by_cases hta : t + 1 ≤ a
        · rw [if_pos (show t ≤ a - 1 by omega), if_pos hta]
          have he : eE (a - 1) * (βE * eE a) = βE * eE a := by
            rw [hβ_eE a ha, ← mul_assoc, heE_mul, if_pos rfl]
          calc ((αE ^ u) * (βE ^ t) * eE (a - 1)) * (βE * eE a)
              = (αE ^ u) * (βE ^ t) * (eE (a - 1) * (βE * eE a)) := by simp only [mul_assoc]
            _ = (αE ^ u) * ((βE ^ t) * βE) * eE a := by rw [he]; simp only [mul_assoc]
            _ = (αE ^ u) * (βE ^ (t + 1)) * eE a := by rw [← pow_succ]
        · rw [if_neg (show ¬ t ≤ a - 1 by omega), if_neg hta, zero_mul]
      · rw [if_neg ha, mul_zero, if_neg (by omega)]
  let act (r : ABas n) : Module.End K E :=
    (αE ^ (r.1.1.1 + r.1.2.2.1 - r.1.2.1.1)) * (βE ^ r.1.2.2.1) * eE r.1.2.1.1
  have hact_left : ∀ r : ABas n, act r = eE r.1.1.1 * act r := fun r => by
    have h1 := r.2.1; have h2 := r.2.2
    let u := r.1.1.1 + r.1.2.2.1 - r.1.2.1.1
    let a := r.1.2.1.1 - r.1.2.2.1
    have hsh : a + u = r.1.1.1 := by omega
    have hpush : act r = eE r.1.1.1 * (αE ^ u) * (βE ^ r.1.2.2.1) := by
      calc act r = (αE ^ u) * ((βE ^ r.1.2.2.1) * eE r.1.2.1.1) := by simp only [act, u, mul_assoc]
        _ = ((αE ^ u) * eE a) * (βE ^ r.1.2.2.1) := by
          rw [hβpow_eE _ _ h2]; simp only [a, mul_assoc]
        _ = eE r.1.1.1 * (αE ^ u) * (βE ^ r.1.2.2.1) := by rw [hαpow_eE, hsh]
    calc act r = eE r.1.1.1 * (αE ^ u) * (βE ^ r.1.2.2.1) := hpush
      _ = (eE r.1.1.1 * eE r.1.1.1) * (αE ^ u) * (βE ^ r.1.2.2.1) := by rw [heE_mul, if_pos rfl]
      _ = eE r.1.1.1 * (eE r.1.1.1 * (αE ^ u) * (βE ^ r.1.2.2.1)) := by simp only [mul_assoc]
      _ = eE r.1.1.1 * act r := by rw [← hpush]
  let L : AuslanderAlgebra K n →ₗ[K] Module.End K E := (aBasis K).constr K act
  have hL : ∀ r : ABas n, L (eA K r) = act r := fun r => by
    simpa only [L, aBasis_apply] using (aBasis K).constr_basis K act r
  let ρ : AuslanderAlgebra K n →ₐ[K] Module.End K E := AlgHom.ofLinearMap L
    (by
      rw [one_eq_sum_eA K, map_sum]
      apply LinearMap.ext; intro w; funext k
      simp only [hL, act, Nat.add_zero, Nat.sub_self, pow_zero, one_mul, LinearMap.sum_apply,
        Module.End.one_apply]
      refine (Finset.sum_apply k Finset.univ _).trans ?_
      simp only [heE_app]
      rw [Finset.sum_eq_single k
        (fun i _ hi => if_neg fun h => hi (Fin.ext h.symm))
        (fun h => (h (Finset.mem_univ k)).elim)]
      exact if_pos rfl)
    (fun x y => by
      rw [← (aBasis K).sum_repr x, ← (aBasis K).sum_repr y]
      simp only [aBasis_apply, Finset.mul_sum, Finset.sum_mul, map_sum, smul_mul_smul_comm,
        map_smul]
      refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ =>
        congrArg (((aBasis K).repr x r₁ * (aBasis K).repr y r₂) • ·) ?_
      change L (eA K r₁ * eA K r₂) = L (eA K r₁) * L (eA K r₂)
      rw [hL, hL, eA_mul]
      have h1a := r₁.2.1; have h1b := r₁.2.2; have h2a := r₂.2.1; have h2b := r₂.2.2
      by_cases hj : r₁.1.2.1 = r₂.1.1
      · have hjv : r₁.1.2.1.1 = r₂.1.1.1 := congrArg Fin.val hj
        let u₁ := r₁.1.1.1 + r₁.1.2.2.1 - r₁.1.2.1.1
        let u₂ := r₂.1.1.1 + r₂.1.2.2.1 - r₂.1.2.1.1
        let a₂ := r₂.1.2.1.1 - r₂.1.2.2.1
        have hprod : act r₁ * act r₂ =
            (αE ^ u₁) * ((βE ^ r₁.1.2.2.1) * (αE ^ u₂) * eE a₂) * (βE ^ r₂.1.2.2.1) *
              eE r₂.1.2.1.1 := by
          have he1 : eE r₁.1.2.1.1 * act r₂ = act r₂ := by rw [hj, ← hact_left r₂]
          have he2 : (βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1 =
              eE a₂ * (βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1 := by
            have := hβpow_eE r₂.1.2.2.1 r₂.1.2.1.1 h2b
            calc (βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1
                = (βE ^ r₂.1.2.2.1) * (eE r₂.1.2.1.1 * eE r₂.1.2.1.1) := by
                  rw [heE_mul, if_pos rfl]
              _ = ((βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1) * eE r₂.1.2.1.1 := by simp only [mul_assoc]
              _ = eE a₂ * (βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1 := by rw [this]
          calc act r₁ * act r₂
              = (αE ^ u₁) * (βE ^ r₁.1.2.2.1) * (eE r₁.1.2.1.1 * act r₂) := by
                simp only [act, u₁, mul_assoc]
            _ = (αE ^ u₁) * (βE ^ r₁.1.2.2.1) * ((αE ^ u₂) *
                ((βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1)) := by
                rw [he1]; simp only [act, u₂, mul_assoc]
            _ = (αE ^ u₁) * ((βE ^ r₁.1.2.2.1) * (αE ^ u₂) * eE a₂) * (βE ^ r₂.1.2.2.1) *
                eE r₂.1.2.1.1 := by rw [he2]; simp only [mul_assoc]
        rw [hprod, hcommTU r₁.1.2.2.1 u₂ a₂ (by have := r₂.1.1.2; omega)]
        by_cases hs : r₁.1.2.2.1 + r₂.1.2.2.1 ≤ r₂.1.2.1.1
        · rw [dif_pos ⟨hj, hs⟩, hL, if_pos (show r₁.1.2.2.1 ≤ a₂ by omega)]
          symm
          have he2 : eE a₂ * ((βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1) =
              (βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1 := by
            rw [hβpow_eE _ _ h2b, ← mul_assoc, heE_mul, if_pos rfl]
          have hsumU : u₁ + u₂ = r₁.1.1.1 + (r₁.1.2.2.1 + r₂.1.2.2.1) - r₂.1.2.1.1 := by omega
          calc (αE ^ u₁) * ((αE ^ u₂) * (βE ^ r₁.1.2.2.1) * eE a₂) * (βE ^ r₂.1.2.2.1) *
                eE r₂.1.2.1.1
              = ((αE ^ u₁) * (αE ^ u₂)) * (βE ^ r₁.1.2.2.1) *
                (eE a₂ * ((βE ^ r₂.1.2.2.1) * eE r₂.1.2.1.1)) := by simp only [mul_assoc]
            _ = (αE ^ (u₁ + u₂)) * ((βE ^ r₁.1.2.2.1) * (βE ^ r₂.1.2.2.1)) * eE r₂.1.2.1.1 := by
                rw [he2, ← pow_add]; simp only [mul_assoc]
            _ = (αE ^ (r₁.1.1.1 + (r₁.1.2.2.1 + r₂.1.2.2.1) - r₂.1.2.1.1)) *
                (βE ^ (r₁.1.2.2.1 + r₂.1.2.2.1)) * eE r₂.1.2.1.1 := by rw [← pow_add, hsumU]
        · rw [dif_neg (fun h => hs h.2), map_zero, if_neg (show ¬ r₁.1.2.2.1 ≤ a₂ by omega),
            mul_zero, zero_mul, zero_mul]
      · rw [dif_neg (fun h => hj h.1), map_zero, hact_left r₂]; symm
        have hne : r₁.1.2.1.1 ≠ r₂.1.1.1 := fun h => hj (Fin.ext h)
        calc act r₁ * (eE r₂.1.1.1 * act r₂)
            = (αE ^ (r₁.1.1.1 + r₁.1.2.2.1 - r₁.1.2.1.1)) * (βE ^ r₁.1.2.2.1) *
              (eE r₁.1.2.1.1 * eE r₂.1.1.1) * act r₂ := by simp only [act, mul_assoc]
          _ = 0 := by rw [heE_mul, if_neg hne, mul_zero, zero_mul])
  refine ⟨ρ, ?_, ?_, ?_⟩
  · intro i w
    change L (eA K _) w = Pi.single i (w i)
    rw [hL]; funext k
    simp only [act, fz, Nat.add_zero, Nat.sub_self, pow_zero, one_mul, heE_app]
    by_cases hk : k = i
    · subst hk; rw [if_pos rfl, Pi.single_eq_same]
    · rw [if_neg (fun h => hk (Fin.ext h)), Pi.single_eq_of_ne hk]
  · intro i hi v
    change L (eA K _) (Pi.single ⟨i, by omega⟩ v) = Pi.single ⟨i + 1, hi⟩ (α i hi v)
    rw [hL]; funext ⟨b, hb⟩
    simp only [act, fz, Nat.add_zero, show i + 1 - i = 1 by omega, pow_one, pow_zero,
      Module.End.mul_eq_comp, LinearMap.comp_apply]
    rcases b with _ | b
    · rw [Pi.single_eq_of_ne (fun h =>
        by have := congrArg Fin.val h; dsimp only at this; omega)]; rfl
    · change α b hb (if b = i then (Pi.single ⟨i, by omega⟩ v : E) ⟨b, by omega⟩ else 0) = _
      by_cases hbi : b = i
      · subst hbi; rw [if_pos rfl, Pi.single_eq_same, Pi.single_eq_same]
      · rw [if_neg hbi, map_zero,
          Pi.single_eq_of_ne (fun h =>
              hbi (by have := congrArg Fin.val h; dsimp only at this; omega))]
  · intro h1 i hi v
    change L (eA K _) (Pi.single ⟨i + 1, hi⟩ v) = Pi.single ⟨i, by omega⟩ (β i hi v)
    rw [hL]; funext ⟨b, hb⟩
    simp only [act, Nat.sub_self, pow_zero, pow_one, Module.End.mul_eq_comp,
      LinearMap.comp_apply]
    change (if h : b + 1 < n then β b h
        (if b + 1 = i + 1 then (Pi.single ⟨i + 1, hi⟩ v : E) ⟨b + 1, h⟩ else 0) else (0 : V ⟨b,
            hb⟩)) = _
    by_cases hbi : b = i
    · subst hbi; rw [dif_pos hi, if_pos rfl, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (fun h => hbi (congrArg Fin.val h))]
      by_cases h : b + 1 < n
      · rw [dif_pos h, if_neg (by omega), map_zero]
      · exact dif_neg h

private def jNilp (m : ℕ) : (Fin m → K) →ₗ[K] (Fin m → K) where
  toFun v k := if hk : 0 < k.1 then v ⟨k.1 - 1, by omega⟩ else 0
  map_add' u v := by
    funext k
    by_cases hk : 0 < k.1
    · change (if h : 0 < k.1 then (u + v : Fin m → K) ⟨k.1 - 1, _⟩ else 0) =
        (if h : 0 < k.1 then u ⟨k.1 - 1, _⟩ else 0) +
        (if h : 0 < k.1 then v ⟨k.1 - 1, _⟩ else 0)
      rw [dif_pos hk, dif_pos hk, dif_pos hk]; rfl
    · change (if h : 0 < k.1 then _ else (0 : K)) =
        (if h : 0 < k.1 then _ else 0) + (if h : 0 < k.1 then _ else 0)
      rw [dif_neg hk, dif_neg hk, dif_neg hk, add_zero]
  map_smul' c u := by
    funext k
    by_cases hk : 0 < k.1
    · change (if h : 0 < k.1 then (c • u : Fin m → K) ⟨k.1 - 1, _⟩ else 0) =
        c * (if h : 0 < k.1 then u ⟨k.1 - 1, _⟩ else 0)
      rw [dif_pos hk, dif_pos hk]; rfl
    · change (if h : 0 < k.1 then _ else (0 : K)) = c * (if h : 0 < k.1 then _ else 0)
      rw [dif_neg hk, dif_neg hk, mul_zero]

private theorem jNilp_comm_injective {m : ℕ} (hm : 1 ≤ m)
    (A : (Fin m → K) →ₗ[K] (Fin m → K))
    (hAJ : A.comp (jNilp K m) = (jNilp K m).comp A)
    (hne : A (Pi.single ⟨0, hm⟩ 1) ⟨0, hm⟩ ≠ 0) :
    Function.Injective A := by
  let Km : Type u := Fin m → K
  let J : Km →ₗ[K] Km := jNilp K m
  let m0 : Fin m := ⟨0, hm⟩
  have hJ_single : ∀ (k : ℕ) (hk : k < m) (c : K),
      (J ^ k) (Pi.single m0 c) = Pi.single ⟨k, hk⟩ c := by
    intro k; induction k with
    | zero => intro hk c; rfl
    | succ k ih =>
      intro hk c
      rw [pow_succ', Module.End.mul_apply, ih (by omega) c]
      funext t
      change (if ht : 0 < t.1 then (Pi.single ⟨k, by omega⟩ c : Km) ⟨t.1 - 1, by omega⟩ else 0) =
        (Pi.single ⟨k + 1, hk⟩ c : Km) t
      by_cases htk : t.1 = k + 1
      · rw [dif_pos (by omega)]
        have ht1 : (⟨t.1 - 1, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        have ht2 : t = ⟨k + 1, hk⟩ := Fin.ext htk
        rw [ht1, Pi.single_eq_same, ht2, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (fun h => htk (congrArg Fin.val h))]
        split_ifs with ht
        · have hne' : (⟨t.1 - 1, by omega⟩ : Fin m) ≠ ⟨k, by omega⟩ := fun h =>
            htk (by have h' : t.1 - 1 = k := congrArg Fin.val h; omega)
          exact Pi.single_eq_of_ne (M := fun _ : Fin m => K) hne' c
        · rfl
  have hJpow_apply : ∀ (k : ℕ) (v : Km) (t : Fin m),
      ((J ^ k) v) t = if hk : k ≤ t.1 then v ⟨t.1 - k, by omega⟩ else 0 := by
    intro k; induction k with
    | zero => intro v t; simp
    | succ k ih =>
      intro v t
      rw [pow_succ', Module.End.mul_apply]
      change (if ht : 0 < t.1 then ((J ^ k) v) ⟨t.1 - 1, by omega⟩ else 0) = _
      by_cases hk : k + 1 ≤ t.1
      · rw [dif_pos (by omega), ih, dif_pos (show k ≤ t.1 - 1 by omega), dif_pos hk]
        congr 1; exact Fin.ext (by dsimp; omega)
      · rw [dif_neg hk]
        split_ifs with ht
        · rw [ih, dif_neg (show ¬ k ≤ t.1 - 1 by omega)]
        · rfl
  have hcomm_Jpow : ∀ (k : ℕ) (x : Km), A ((J ^ k) x) = (J ^ k) (A x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih x]
      exact LinearMap.congr_fun hAJ ((J ^ k) x)
  have hlow_tri : ∀ (v : Km) (t : Fin m),
      A v t = ∑ j : Fin m,
        if h : j.1 ≤ t.1 then v j * A (Pi.single m0 1) ⟨t.1 - j.1, by omega⟩ else 0 := by
    intro v t
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : Pi.single j (v j) = v j • (J ^ j.1) (Pi.single m0 1) := by
      rw [hJ_single j.1 j.2 1, ← Pi.single_smul, smul_eq_mul, mul_one]
    rw [hj, map_smul, Pi.smul_apply, smul_eq_mul, hcomm_Jpow j.1 (Pi.single m0 1), hJpow_apply]
    split_ifs
    · rfl
    · exact mul_zero _
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have hrec : ∀ (k : ℕ) (hk : k < m), v ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have h0 : A v ⟨k, hk⟩ = 0 := by rw [LinearMap.mem_ker.mp hv]; rfl
      rw [hlow_tri v ⟨k, hk⟩, Finset.sum_eq_single ⟨k, hk⟩] at h0
      · simp only [le_rfl, ↓reduceDIte, Nat.sub_self] at h0
        exact (mul_eq_zero.mp h0).resolve_right hne
      · intro j _ hjk
        split_ifs with hle
        · have hlt : j.1 < k := lt_of_le_of_ne hle (fun he => hjk (Fin.ext he))
          rw [ih j.1 hlt j.2, zero_mul]
        · rfl
      · intro h; exact (h (Finset.mem_univ _)).elim
  funext t; exact hrec t.1 t.2

private theorem fs_end_struct {m : ℕ}
    (f0 : (Fin m → K) →ₗ[K] (Fin m → K))
    (f1 f2 f3 : (Fin m → K) × (Fin m → K) →ₗ[K] (Fin m → K) × (Fin m → K))
    (ca1 : ∀ z, f1 (0, z) = (0, f0 z))
    (cb1 : ∀ p, f0 p.1 = (f1 p).1)
    (ca2 : ∀ p, f2 (p.1, 0) = ((f1 p).1, 0))
    (cb2 : ∀ p, f1 (0, p.1) = (0, (f2 p).1))
    (ca3 : ∀ p, f3 (0, p.2 - (p.1 + jNilp K m p.1)) =
      (0, (f2 p).2 - ((f2 p).1 + jNilp K m (f2 p).1)))
    (cb3 : ∀ p, f2 (p.1, p.1) = ((f3 p).1, (f3 p).1)) :
    (∀ u v, (f1 (u, v)).1 = f0 u ∧ f1 (0, v) = (0, f0 v)) ∧
    (∀ x y, f2 (x, y) = (f0 x, f0 y)) ∧
    (∀ u v, (f3 (u, v)).1 = f0 u ∧ f3 (0, v) = (0, f0 v)) ∧
    f0.comp (jNilp K m) = (jNilp K m).comp f0 := by
  let Km : Type u := Fin m → K
  have hf1 : ∀ u v : Km, (f1 (u, v)).1 = f0 u ∧ f1 (0, v) = (0, f0 v) :=
    fun u v => ⟨(cb1 (u, v)).symm, ca1 v⟩
  have hf2_1 : ∀ x : Km, f2 (x, 0) = (f0 x, 0) := fun x => by
    rw [ca2 (x, 0), (hf1 x 0).1]
  have hf2_2 : ∀ y : Km, (f2 (0, y)).1 = 0 := fun y => by
    have h := congrArg Prod.snd (cb2 (0, y))
    simp only [Prod.mk_zero_zero, map_zero, Prod.snd_zero] at h
    exact h.symm
  have hf3_1 : ∀ w : Km, (f3 (w, 0)).1 = f0 w := fun w => by
    have h := congrArg Prod.fst (cb3 (w, 0))
    rw [show (w, w) = (w, (0 : Km)) + (0, w) by simp, map_add, Prod.fst_add,
      hf2_1 w, hf2_2 w, add_zero] at h
    exact h.symm
  have hf2 : ∀ x y : Km, f2 (x, y) = (f0 x, f0 y) := fun x y => by
    have h2y : f2 (0, y) = (0, f0 y) := by
      have h := cb3 (y, 0)
      rw [hf3_1 y, show (y, y) = (y, (0 : Km)) + (0, y) by simp, map_add, hf2_1 y] at h
      exact Prod.ext (hf2_2 y) (by simpa using congrArg Prod.snd h)
    rw [show (x, y) = (x, (0 : Km)) + (0, y) by simp, map_add, hf2_1 x, h2y]; simp
  have hf3_2 : ∀ v : Km, f3 (0, v) = (0, f0 v) := fun v => by
    simpa [hf2] using ca3 (0, v)
  have hf3 : ∀ u v : Km, (f3 (u, v)).1 = f0 u ∧ f3 (0, v) = (0, f0 v) := fun u v =>
    ⟨by rw [show (u, v) = (u, (0 : Km)) + (0, v) by simp, map_add, Prod.fst_add,
          hf3_1 u, hf3_2 v, add_zero],
     hf3_2 v⟩
  have hAJ : f0.comp (jNilp K m) = (jNilp K m).comp f0 := by
    apply LinearMap.ext; intro x
    have h := congrArg Prod.snd (ca3 (x, x + jNilp K m x))
    simp only [sub_self, Prod.mk_zero_zero, map_zero, Prod.snd_zero, hf2] at h
    have h' : f0 (x + jNilp K m x) = f0 x + jNilp K m (f0 x) := sub_eq_zero.mp h.symm
    rw [map_add] at h'
    exact add_left_cancel h'
  exact ⟨hf1, hf2, hf3, hAJ⟩

private theorem finrank_le_of_local_char {n : ℕ} {W : Type u}
    [AddCommGroup W] [Module K W] [Module (AuslanderAlgebra K n) W]
    [IsScalarTower K (AuslanderAlgebra K n) W]
    (eps : (W →ₗ[AuslanderAlgebra K n] W) → K)
    (heps_zero : eps 0 = 0) (heps_id : eps LinearMap.id = 1)
    (heps_add : ∀ f g, eps (f + g) = eps f + eps g)
    (hf_inj : ∀ f, eps f ≠ 0 → Function.Injective f)
    (M : Type u) [AddCommGroup M] [Module K M] [Module (AuslanderAlgebra K n) M]
    [IsScalarTower K (AuslanderAlgebra K n) M] [Module.Finite K M]
    (r : ℕ) (τ : W →ₗ[AuslanderAlgebra K n] Fin r → M)
    (π : (Fin r → M) →ₗ[AuslanderAlgebra K n] W)
    (hπτ : π.comp τ = LinearMap.id) :
    Module.finrank K W ≤ Module.finrank K M := by
  have hsum_id : ∑ t : Fin r,
      (π.comp (LinearMap.single (AuslanderAlgebra K n) (fun _ : Fin r => M) t)).comp
        ((LinearMap.proj t).comp τ) = LinearMap.id := by
    apply LinearMap.ext; intro w
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.id_apply, ← map_sum, LinearMap.single_apply, Finset.univ_sum_single]
    exact LinearMap.congr_fun hπτ w
  have heps_sum : ∀ (S : Finset (Fin r))
      (F : Fin r → (W →ₗ[AuslanderAlgebra K n] W)),
      eps (∑ t ∈ S, F t) = ∑ t ∈ S, eps (F t) := by
    intro S F; induction S using Finset.cons_induction with
    | empty => simpa using heps_zero
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, heps_add, ih]
  have h1 : ∑ t : Fin r,
      eps ((π.comp (LinearMap.single (AuslanderAlgebra K n) (fun _ : Fin r => M) t)).comp
        ((LinearMap.proj t).comp τ)) = 1 := by
    rw [← heps_sum, hsum_id, heps_id]
  have hex : ∃ t : Fin r,
      eps ((π.comp (LinearMap.single (AuslanderAlgebra K n) (fun _ : Fin r => M) t)).comp
        ((LinearMap.proj t).comp τ)) ≠ 0 := by
    by_contra hall; simp only [not_exists, not_not] at hall
    simp [hall] at h1
  rcases hex with ⟨t, ht⟩
  have hinj_comp := hf_inj _ ht
  let τt : W →ₗ[K] M := ((LinearMap.proj t).comp τ).restrictScalars K
  have hinj_τt : Function.Injective τt := fun a b hab =>
    hinj_comp (by
      change π (Pi.single t (τt a)) = π (Pi.single t (τt b))
      rw [hab])
  exact LinearMap.finrank_le_finrank_of_injective hinj_τt

private def fsVKind {n : ℕ} (i : Fin n) : Fin 3 :=
  if i.1 = n - 4 then 1
  else if i.1 = n - 3 ∨ i.1 = n - 2 ∨ i.1 = n - 1 then 2
  else 0

private def fsVType (m : ℕ) : Fin 3 → Type u
  | 0 => PUnit.{u + 1}
  | 1 => Fin m → K
  | 2 => (Fin m → K) × (Fin m → K)

private instance instAddCommGroupFsVType (m : ℕ) : ∀ t : Fin 3, AddCommGroup (fsVType K m t)
  | 0 => inferInstanceAs (AddCommGroup PUnit.{u + 1})
  | 1 => inferInstanceAs (AddCommGroup (Fin m → K))
  | 2 => inferInstanceAs (AddCommGroup ((Fin m → K) × (Fin m → K)))

private instance instModuleKFsVType (m : ℕ) : ∀ t : Fin 3, Module K (fsVType K m t)
  | 0 => inferInstanceAs (Module K PUnit.{u + 1})
  | 1 => inferInstanceAs (Module K (Fin m → K))
  | 2 => inferInstanceAs (Module K ((Fin m → K) × (Fin m → K)))

private instance instFiniteKFsVType (m : ℕ) : ∀ t : Fin 3, Module.Finite K (fsVType K m t)
  | 0 => inferInstanceAs (Module.Finite K PUnit.{u + 1})
  | 1 => inferInstanceAs (Module.Finite K (Fin m → K))
  | 2 => inferInstanceAs (Module.Finite K ((Fin m → K) × (Fin m → K)))

private instance instSubsingletonFsVTypeZero (m : ℕ) : Subsingleton (fsVType K m 0) :=
  inferInstanceAs (Subsingleton PUnit.{u + 1})

private theorem finrank_fsW {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    Module.finrank K (∀ i : Fin n, fsVType K m (fsVKind i)) = 7 * m := by
  let mkVEq {i : Fin n} {t : Fin 3} (h : fsVKind i = t) :
      fsVType K m (fsVKind i) ≃ₗ[K] fsVType K m t :=
    h ▸ LinearEquiv.refl K (fsVType K m (fsVKind i))
  let i0 : Fin n := ⟨n - 4, by omega⟩
  let i1 : Fin n := ⟨n - 3, by omega⟩
  let i2 : Fin n := ⟨n - 2, by omega⟩
  let i3 : Fin n := ⟨n - 1, by omega⟩
  have hk1 : fsVKind i1 = 2 := by dsimp [fsVKind, i1]; split_ifs <;> first | rfl | omega
  have hk2 : fsVKind i2 = 2 := by dsimp [fsVKind, i2]; split_ifs <;> first | rfl | omega
  have hk3 : fsVKind i3 = 2 := by dsimp [fsVKind, i3]; split_ifs <;> first | rfl | omega
  rw [Module.finrank_pi_fintype]
  have hV : ∀ i : Fin n, Module.finrank K (fsVType K m (fsVKind i)) =
      if i = i0 then m else if i = i1 then 2 * m else if i = i2 then 2 * m
      else if i = i3 then 2 * m else 0 := by
    intro i
    by_cases h0 : i = i0
    · subst h0; rw [if_pos rfl, (mkVEq (show fsVKind i0 = 1 from if_pos rfl)).finrank_eq]
      change Module.finrank K (Fin m → K) = m; simp
    · by_cases h1 : i = i1
      · subst h1; rw [if_neg h0, if_pos rfl, (mkVEq hk1).finrank_eq]
        change Module.finrank K ((Fin m → K) × (Fin m → K)) = 2 * m; simp [two_mul]
      · by_cases h2 : i = i2
        · subst h2; rw [if_neg h0, if_neg h1, if_pos rfl, (mkVEq hk2).finrank_eq]
          change Module.finrank K ((Fin m → K) × (Fin m → K)) = 2 * m; simp [two_mul]
        · by_cases h3 : i = i3
          · subst h3; rw [if_neg h0, if_neg h1, if_neg h2, if_pos rfl, (mkVEq hk3).finrank_eq]
            change Module.finrank K ((Fin m → K) × (Fin m → K)) = 2 * m; simp [two_mul]
          · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3]
            have hk0 : fsVKind i = 0 := by
              dsimp only [fsVKind]
              rw [if_neg (fun h => h0 (Fin.ext h)),
                if_neg (by
                  rintro (h | h | h)
                  · exact h1 (Fin.ext h)
                  · exact h2 (Fin.ext h)
                  · exact h3 (Fin.ext h))]
            have : Subsingleton (fsVType K m (fsVKind i)) := (mkVEq hk0).toEquiv.subsingleton
            exact Module.finrank_zero_of_subsingleton
  simp_rw [hV]
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i0, i3] at this; omega
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
  have h23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i2, i3] at this; omega
  let S4 : Finset (Fin n) := {i0, i1, i2, i3}
  rw [← Finset.sum_subset (Finset.subset_univ S4) (by
    intro i _ hi; simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [hi.1, hi.2.1, hi.2.2.1, hi.2.2.2])]
  simp only [S4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, not_or,
    h01, h02, h03, h12, h13, h23, not_false_eq_true, and_self, Finset.sum_singleton,
    if_true, if_neg (Ne.symm h01), if_neg (Ne.symm h02), if_neg (Ne.symm h03),
    if_neg (Ne.symm h12), if_neg (Ne.symm h13), if_neg (Ne.symm h23)]
  omega

private theorem fs_pair_inj {m : ℕ} {A : (Fin m → K) →ₗ[K] (Fin m → K)}
    (hAi : Function.Injective A)
    (g : (Fin m → K) × (Fin m → K) →ₗ[K] (Fin m → K) × (Fin m → K))
    (hg : ∀ u v, (g (u, v)).1 = A u ∧ g (0, v) = (0, A v)) :
    Function.Injective g := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨u, v⟩ huv
  have hu : u = 0 := hAi (by rw [map_zero, ← (hg u v).1, LinearMap.mem_ker.mp huv]; rfl)
  subst hu
  have hv : v = 0 := hAi (by
    have h := congrArg Prod.snd (LinearMap.mem_ker.mp huv)
    rw [(hg 0 v).2] at h; simpa using h)
  subst hv; rfl

private theorem fs_pair_diag_inj {m : ℕ} {A : (Fin m → K) →ₗ[K] (Fin m → K)}
    (hAi : Function.Injective A)
    (g : (Fin m → K) × (Fin m → K) →ₗ[K] (Fin m → K) × (Fin m → K))
    (hg : ∀ x y, g (x, y) = (A x, A y)) :
    Function.Injective g := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨u, v⟩ huv
  have h : (0 : (Fin m → K) × (Fin m → K)) = (A u, A v) := by
    rw [← hg u v, LinearMap.mem_ker.mp huv]
  exact Prod.ext (hAi (by simpa using (congrArg Prod.fst h).symm))
    (hAi (by simpa using (congrArg Prod.snd h).symm))

private theorem exists_large_indec {n : ℕ} (hn : 4 ≤ n) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W)
      (_ : Module (AuslanderAlgebra K n) W) (_ : IsScalarTower K (AuslanderAlgebra K n) W)
      (_ : Module.Finite K W),
      Module.finrank K W = 7 * m ∧
      ∀ (M : Type u) [AddCommGroup M] [Module K M] [Module (AuslanderAlgebra K n) M]
        [IsScalarTower K (AuslanderAlgebra K n) M] [Module.Finite K M]
        (r : ℕ) (τ : W →ₗ[AuslanderAlgebra K n] Fin r → M)
        (π : (Fin r → M) →ₗ[AuslanderAlgebra K n] W),
        π.comp τ = LinearMap.id → 7 * m ≤ Module.finrank K M := by
  let Km : Type u := Fin m → K
  let IJ : Km →ₗ[K] Km := LinearMap.id + jNilp K m
  let V : Fin n → Type u := fun i => fsVType K m (fsVKind i)
  let i0 : Fin n := ⟨n - 4, by omega⟩
  let i1 : Fin n := ⟨n - 3, by omega⟩
  let i2 : Fin n := ⟨n - 2, by omega⟩
  let i3 : Fin n := ⟨n - 1, by omega⟩
  let mkVEq {i : Fin n} {t : Fin 3} (h : fsVKind i = t) : V i ≃ₗ[K] fsVType K m t :=
    h ▸ LinearEquiv.refl K (fsVType K m (fsVKind i))
  let e0 : V i0 ≃ₗ[K] Km := mkVEq (i := i0) (t := 1) (if_pos rfl)
  let e1 : V i1 ≃ₗ[K] Km × Km :=
    mkVEq (i := i1) (t := 2) (by dsimp [fsVKind, i1]; split_ifs <;> first | rfl | omega)
  let e2 : V i2 ≃ₗ[K] Km × Km :=
    mkVEq (i := i2) (t := 2) (by dsimp [fsVKind, i2]; split_ifs <;> first | rfl | omega)
  let e3 : V i3 ≃ₗ[K] Km × Km :=
    mkVEq (i := i3) (t := 2) (by dsimp [fsVKind, i3]; split_ifs <;> first | rfl | omega)
  let a1Map : Km →ₗ[K] Km × Km := LinearMap.inr K Km Km
  let b1Map : Km × Km →ₗ[K] Km := LinearMap.fst K Km Km
  let a2Map : Km × Km →ₗ[K] Km × Km := (LinearMap.inl K Km Km).comp (LinearMap.fst K Km Km)
  let b2Map : Km × Km →ₗ[K] Km × Km := (LinearMap.inr K Km Km).comp (LinearMap.fst K Km Km)
  let a3Map : Km × Km →ₗ[K] Km × Km :=
    (LinearMap.inr K Km Km).comp (LinearMap.snd K Km Km - IJ.comp (LinearMap.fst K Km Km))
  let b3Map : Km × Km →ₗ[K] Km × Km :=
    { toFun := fun p => (p.1, p.1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let vEq {p q : Fin n} (h : p = q) : V p ≃ₗ[K] V q := h ▸ LinearEquiv.refl K (V p)
  let mkEdge {p p' q q' : Fin n} {X Y : Type u}
      [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      (hp : p = p') (hq : q' = q) (eX : V p' ≃ₗ[K] X) (eY : V q' ≃ₗ[K] Y)
      (g : X →ₗ[K] Y) : V p →ₗ[K] V q :=
    (vEq hq).toLinearMap.comp (eY.symm.toLinearMap.comp
      (g.comp (eX.toLinearMap.comp (vEq hp).toLinearMap)))
  let α (i : ℕ) (hi : i + 1 < n) : V ⟨i, by omega⟩ →ₗ[K] V ⟨i + 1, hi⟩ :=
    if h0 : i = n - 4 then
      mkEdge (Fin.ext h0) (Fin.ext (by dsimp [i1]; omega)) e0 e1 a1Map
    else if h1 : i = n - 3 then
      mkEdge (Fin.ext h1) (Fin.ext (by dsimp [i2]; omega)) e1 e2 a2Map
    else if h2 : i = n - 2 then
      mkEdge (Fin.ext h2) (Fin.ext (by dsimp [i3]; omega)) e2 e3 a3Map
    else 0
  let β (i : ℕ) (hi : i + 1 < n) : V ⟨i + 1, hi⟩ →ₗ[K] V ⟨i, by omega⟩ :=
    if h0 : i = n - 4 then
      mkEdge (Fin.ext (by dsimp [i1]; omega)) (Fin.ext h0.symm) e1 e0 b1Map
    else if h1 : i = n - 3 then
      mkEdge (Fin.ext (by dsimp [i2]; omega)) (Fin.ext h1.symm) e2 e1 b2Map
    else if h2 : i = n - 2 then
      mkEdge (Fin.ext (by dsimp [i3]; omega)) (Fin.ext h2.symm) e3 e2 b3Map
    else 0
  have hvEq : ∀ {p q : Fin n} (h : p = q) (h' : q = p) (y : V p), vEq h' (vEq h y) = y := by
    intro p q h h' y; cases h; rfl
  have hvEq_rfl : ∀ {p : Fin n} (h : p = p) (y : V p), vEq h y = y := fun _ _ => rfl
  have hba_simp : ∀ {p p' q r : Fin n} {X Y : Type u}
      [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      (hpa : p = p') (hpb : p' = p) (hq1 : q = r) (hq2 : r = q)
      (eX : V p' ≃ₗ[K] X) (eY : V q ≃ₗ[K] Y) (f : X →ₗ[K] Y) (g : Y →ₗ[K] X),
      (mkEdge hq2 hpb eY eX g).comp (mkEdge hpa hq1 eX eY f) =
        mkEdge hpa hpb eX eX (g.comp f) := by
    intro p p' q r X Y _ _ _ _ hpa hpb hq1 hq2 eX eY f g
    apply LinearMap.ext; intro x
    simp only [mkEdge, LinearMap.comp_apply, LinearEquiv.coe_coe, hvEq,
      LinearEquiv.apply_symm_apply]
  have hb1a1 : b1Map.comp a1Map = 0 := LinearMap.ext fun _ => rfl
  have hb2a2 : b2Map.comp a2Map = a1Map.comp b1Map := LinearMap.ext fun _ => rfl
  have hb3a3 : b3Map.comp a3Map = a2Map.comp b2Map := LinearMap.ext fun _ => rfl
  have hrel0 : ∀ h0 : 1 < n, (β 0 h0).comp (α 0 h0) = 0 := by
    intro h0
    by_cases hc : 0 = n - 4
    · dsimp only [α, β]; rw [dif_pos hc, dif_pos hc, hba_simp, hb1a1]
      simp only [mkEdge, LinearMap.zero_comp, LinearMap.comp_zero]
    · dsimp only [α, β]
      rw [dif_neg hc, dif_neg (by omega), dif_neg (by omega), LinearMap.zero_comp]
  have hrelS : ∀ (i : ℕ) (h2 : i + 2 < n),
      (β (i + 1) h2).comp (α (i + 1) h2) = (α i (by omega)).comp (β i (by omega)) := by
    intro i h2
    by_cases hc0 : i + 1 = n - 4
    · dsimp only [α, β]
      rw [dif_pos hc0, dif_pos hc0, dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), LinearMap.zero_comp, hba_simp, hb1a1]
      simp only [mkEdge, LinearMap.zero_comp, LinearMap.comp_zero]
    · by_cases hc1 : i + 1 = n - 3
      · have hi0 : i = n - 4 := by omega
        dsimp only [α, β]
        rw [dif_neg hc0, dif_pos hc1, dif_neg hc0, dif_pos hc1, dif_pos hi0, dif_pos hi0,
          hba_simp, hba_simp, hb2a2]
      · by_cases hc2 : i + 1 = n - 2
        · have hi1 : i = n - 3 := by omega
          dsimp only [α, β]
          rw [dif_neg hc0, dif_neg hc1, dif_pos hc2, dif_neg hc0, dif_neg hc1, dif_pos hc2,
            dif_neg (by omega), dif_pos hi1, dif_neg (by omega), dif_pos hi1,
            hba_simp, hba_simp, hb3a3]
        · dsimp only [α, β]
          rw [dif_neg hc0, dif_neg hc1, dif_neg hc2, LinearMap.zero_comp,
            dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), LinearMap.zero_comp]
  rcases exists_quiverToAMod K (by omega) V α β hrel0 hrelS with ⟨ρ, hρ_idem, hρ_α, hρ_β⟩
  let W : Type u := ∀ i : Fin n, V i
  let modAW : Module (AuslanderAlgebra K n) W := Module.compHom W ρ.toRingHom
  have towW : IsScalarTower K (AuslanderAlgebra K n) W :=
    ⟨fun c x w => by change ρ (c • x) w = c • ρ x w; rw [map_smul]; rfl⟩
  have hfinrank : Module.finrank K W = 7 * m := finrank_fsW K hn m
  refine ⟨W, inferInstance, inferInstance, modAW, towW, inferInstance, hfinrank, ?_⟩
  let fz : Fin n := ⟨0, by omega⟩
  let fo : Fin n := ⟨1, by omega⟩
  let m0 : Fin m := ⟨0, hm⟩
  let compEnd (f : W →ₗ[AuslanderAlgebra K n] W) (i : Fin n) : V i →ₗ[K] V i :=
    { toFun := fun v => f (Pi.single i v) i
      map_add' := fun u v => by rw [Pi.single_add, map_add, Pi.add_apply]
      map_smul' := fun c u => by
        rw [Pi.single_smul, ← algebraMap_smul (AuslanderAlgebra K n) c, f.map_smul,
          algebraMap_smul, Pi.smul_apply]; rfl }
  have hf_single : ∀ (f : W →ₗ[AuslanderAlgebra K n] W) (i : Fin n) (v : V i),
      f (Pi.single i v) = Pi.single i (compEnd f i v) := by
    intro f i v
    have h := f.map_smul
      (eA K ⟨(i, i, fz), by dsimp [fz]; omega, by dsimp [fz]; omega⟩) (Pi.single i v)
    change f (ρ _ _) = ρ _ (f _) at h
    rw [hρ_idem, hρ_idem, Pi.single_eq_same] at h
    exact h
  have hcomm_α : ∀ (f : W →ₗ[AuslanderAlgebra K n] W) (i : ℕ) (hi : i + 1 < n)
      (v : V ⟨i, by omega⟩),
      compEnd f ⟨i + 1, hi⟩ (α i hi v) = α i hi (compEnd f ⟨i, by omega⟩ v) := by
    intro f i hi v
    have h := f.map_smul
      (eA K ⟨(⟨i + 1, hi⟩, ⟨i, by omega⟩, fz), by dsimp [fz]; omega, by dsimp [fz]; omega⟩)
      (Pi.single ⟨i, by omega⟩ v)
    change f (ρ _ _) = ρ _ (f _) at h
    rw [hρ_α, hf_single, hf_single, hρ_α] at h
    have hi' := congrFun h ⟨i + 1, hi⟩
    rwa [Pi.single_eq_same, Pi.single_eq_same] at hi'
  have hcomm_β : ∀ (f : W →ₗ[AuslanderAlgebra K n] W) (i : ℕ) (hi : i + 1 < n)
      (v : V ⟨i + 1, hi⟩),
      compEnd f ⟨i, by omega⟩ (β i hi v) = β i hi (compEnd f ⟨i + 1, hi⟩ v) := by
    intro f i hi v
    have h := f.map_smul
      (eA K ⟨(⟨i, by omega⟩, ⟨i + 1, hi⟩, fo), by dsimp [fo]; omega, by dsimp [fo]; omega⟩)
      (Pi.single ⟨i + 1, hi⟩ v)
    change f (ρ _ _) = ρ _ (f _) at h
    rw [hρ_β (by omega), hf_single, hf_single, hρ_β (by omega)] at h
    have hi' := congrFun h ⟨i, by omega⟩
    rwa [Pi.single_eq_same, Pi.single_eq_same] at hi'
  have hedge_comm : ∀ (f : W →ₗ[AuslanderAlgebra K n] W) {p p' q q' : Fin n} {X Y : Type u}
      [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
      (hp : p = p') (hq : q' = q) (eX : V p' ≃ₗ[K] X) (eY : V q' ≃ₗ[K] Y) (g : X →ₗ[K] Y),
      (∀ v : V p, compEnd f q (mkEdge hp hq eX eY g v) =
        mkEdge hp hq eX eY g (compEnd f p v)) →
      ∀ x : X, eY (compEnd f q' (eY.symm (g x))) = g (eX (compEnd f p' (eX.symm x))) := by
    intro f p p' q q' X Y _ _ _ _ hp hq eX eY g hfg x
    subst hp; subst hq
    have h := congrArg eY (hfg (eX.symm x))
    simpa only [mkEdge, LinearMap.comp_apply, LinearEquiv.coe_coe, hvEq_rfl,
      LinearEquiv.apply_symm_apply] using h
  let Aof (f : W →ₗ[AuslanderAlgebra K n] W) : Km →ₗ[K] Km :=
    e0.toLinearMap.comp ((compEnd f i0).comp e0.symm.toLinearMap)
  have hstruct : ∀ f : W →ₗ[AuslanderAlgebra K n] W,
      let f1 := e1.toLinearMap.comp ((compEnd f i1).comp e1.symm.toLinearMap)
      let f2 := e2.toLinearMap.comp ((compEnd f i2).comp e2.symm.toLinearMap)
      let f3 := e3.toLinearMap.comp ((compEnd f i3).comp e3.symm.toLinearMap)
      (∀ u v : Km, (f1 (u, v)).1 = Aof f u ∧ f1 (0, v) = (0, Aof f v)) ∧
      (∀ x y : Km, f2 (x, y) = (Aof f x, Aof f y)) ∧
      (∀ u v : Km, (f3 (u, v)).1 = Aof f u ∧ f3 (0, v) = (0, Aof f v)) ∧
      (Aof f).comp (jNilp K m) = (jNilp K m).comp (Aof f) := by
    intro f
    have h4 : n - 4 + 1 < n := by omega
    have h3 : n - 3 + 1 < n := by omega
    have h2 : n - 2 + 1 < n := by omega
    have eq1 : i1 = ⟨n - 4 + 1, h4⟩ := Fin.ext (by dsimp [i1]; omega)
    have eq2 : i2 = ⟨n - 3 + 1, h3⟩ := Fin.ext (by dsimp [i2]; omega)
    have eq3 : i3 = ⟨n - 2 + 1, h2⟩ := Fin.ext (by dsimp [i3]; omega)
    apply fs_end_struct K (Aof f)
      (e1.toLinearMap.comp ((compEnd f i1).comp e1.symm.toLinearMap))
      (e2.toLinearMap.comp ((compEnd f i2).comp e2.symm.toLinearMap))
      (e3.toLinearMap.comp ((compEnd f i3).comp e3.symm.toLinearMap))
    · exact hedge_comm f rfl eq1 e0 e1 a1Map fun v => by
        have hv := hcomm_α f (n - 4) h4 v; dsimp only [α] at hv; rwa [dif_pos rfl] at hv
    · exact hedge_comm f eq1.symm rfl e1 e0 b1Map fun v => by
        have hv := hcomm_β f (n - 4) h4 v; dsimp only [β] at hv; rwa [dif_pos rfl] at hv
    · exact hedge_comm f rfl eq2 e1 e2 a2Map fun v => by
        have hv := hcomm_α f (n - 3) h3 v
        dsimp only [α] at hv; rwa [dif_neg (by omega), dif_pos rfl] at hv
    · exact hedge_comm f eq2.symm rfl e2 e1 b2Map fun v => by
        have hv := hcomm_β f (n - 3) h3 v
        dsimp only [β] at hv; rwa [dif_neg (by omega), dif_pos rfl] at hv
    · exact hedge_comm f rfl eq3 e2 e3 a3Map fun v => by
        have hv := hcomm_α f (n - 2) h2 v
        dsimp only [α] at hv; rwa [dif_neg (by omega), dif_neg (by omega), dif_pos rfl] at hv
    · exact hedge_comm f eq3.symm rfl e3 e2 b3Map fun v => by
        have hv := hcomm_β f (n - 2) h2 v
        dsimp only [β] at hv; rwa [dif_neg (by omega), dif_neg (by omega), dif_pos rfl] at hv
  let eps (f : W →ₗ[AuslanderAlgebra K n] W) : K := Aof f (Pi.single m0 1) m0
  have hf_inj : ∀ f, eps f ≠ 0 → Function.Injective f := by
    intro f hne
    rcases hstruct f with ⟨hf1, hf2, hf3, hAJ⟩
    have hAi : Function.Injective (Aof f) := jNilp_comm_injective K hm (Aof f) hAJ hne
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hcomp_zero : ∀ i : Fin n, compEnd f i (w i) = 0 := fun i => by
      have h : f (∑ j : Fin n, Pi.single j (w j)) = 0 := by
        rw [Finset.univ_sum_single]; exact hw
      rw [map_sum] at h; simp_rw [hf_single] at h
      have hi := congrFun h i
      rwa [Finset.sum_apply, Finset.sum_eq_single i
        (fun j _ hji => Pi.single_eq_of_ne hji.symm _)
        (fun hc => (hc (Finset.mem_univ _)).elim), Pi.single_eq_same] at hi
    have hcz : ∀ {i : Fin n} {X : Type u} [AddCommGroup X] [Module K X] (ei : V i ≃ₗ[K] X),
        Function.Injective (ei.toLinearMap.comp ((compEnd f i).comp ei.symm.toLinearMap)) →
        w i = 0 := fun {i} _ _ _ ei hgi => ei.injective <| by
      rw [map_zero]; apply hgi
      rw [map_zero, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.coe_coe, ei.symm_apply_apply, hcomp_zero i, map_zero]
    funext i
    change w i = 0
    by_cases h0 : i = i0
    · subst h0; exact hcz e0 hAi
    · by_cases h1 : i = i1
      · subst h1; exact hcz e1 (fs_pair_inj K hAi _ hf1)
      · by_cases h2 : i = i2
        · subst h2; exact hcz e2 (fs_pair_diag_inj K hAi _ hf2)
        · by_cases h3 : i = i3
          · subst h3; exact hcz e3 (fs_pair_inj K hAi _ hf3)
          · have hk0 : fsVKind i = 0 := by
              dsimp only [fsVKind]
              rw [if_neg (fun h => h0 (Fin.ext h)), if_neg fun h =>
                h.elim (fun h => h1 (Fin.ext h))
                  (fun h => h.elim (fun h => h2 (Fin.ext h)) (fun h => h3 (Fin.ext h)))]
            have : Subsingleton (V i) := (mkVEq hk0).toEquiv.subsingleton
            exact Subsingleton.elim _ _
  intro M _ _ _ _ _ r τ π hπτ
  rw [← hfinrank]
  exact finrank_le_of_local_char K eps
    (by change e0 ((0 : W) i0) m0 = 0; rw [Pi.zero_apply, map_zero, Pi.zero_apply])
    (by change e0 (compEnd LinearMap.id i0 (e0.symm (Pi.single m0 1))) m0 = 1; simp [compEnd])
    (fun f g => by
      change e0 ((f _ + g _) i0) m0 = e0 (f _ i0) m0 + e0 (g _ i0) m0
      rw [Pi.add_apply, map_add, Pi.add_apply])
    hf_inj M r τ π hπτ

private theorem three_le_repDim {n : ℕ} (hn : 4 ≤ n) :
    (3 : ℕ∞) ≤ repDim K (AuslanderAlgebra K n) := by
  refine le_sInf ?_
  rintro d ⟨M, hM1, hM2, hM3, hM4, hgc, rfl⟩
  let := hM1; let := hM2; let := hM3; have := hM4
  have : Module.Finite K M := hgc.1
  by_contra hlt
  have hle2 : globalDim (Module.End (AuslanderAlgebra K n) M)ᵐᵒᵖ ≤ 2 := by
    rcases d_eq : globalDim (Module.End (AuslanderAlgebra K n) M)ᵐᵒᵖ with _ | k
    · rw [d_eq] at hlt; exact (hlt le_top).elim
    · rw [d_eq] at hlt
      change ¬ ((3 : ℕ) : ℕ∞) ≤ (k : ℕ∞) at hlt
      rw [Nat.cast_le] at hlt
      exact (show ((k : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) from Nat.cast_le.mpr (by omega))
  have hexm : ∃ m : ℕ, m ≤ 2 ∧
      ∀ Y : ModuleCat.{u} (Module.End (AuslanderAlgebra K n) M)ᵐᵒᵖ,
        HasProjectiveDimensionLE Y m := by
    let S : Set ℕ∞ := {d : ℕ∞ | ∃ m : ℕ, d = m ∧
      ∀ Y : ModuleCat.{u} (Module.End (AuslanderAlgebra K n) M)ᵐᵒᵖ,
        HasProjectiveDimensionLE Y m}
    have hne : S.Nonempty := by
      by_contra hem
      change sInf S ≤ ((2 : ℕ) : ℕ∞) at hle2
      rw [Set.not_nonempty_iff_eq_empty.mp hem, sInf_empty] at hle2
      exact ENat.natCast_ne_top 2 (top_le_iff.mp hle2)
    have hmem : sInf S ∈ S := csInf_mem hne
    rcases hmem with ⟨m, hm, hY⟩
    refine ⟨m, ?_, hY⟩
    have : (m : ℕ∞) ≤ 2 := hm ▸ hle2
    exact_mod_cast this
  rcases hexm with ⟨m, hm2, hY⟩
  have hgld : ∀ Y : ModuleCat.{u} (Module.End (AuslanderAlgebra K n) M)ᵐᵒᵖ,
      HasProjectiveDimensionLE Y 2 := fun Y => by
    have := hY Y
    have hmono : ∀ d : ℕ, m ≤ d → HasProjectiveDimensionLE Y d := fun d hd => by
      induction hd with
      | refl => exact hY Y
      | @step k _ ih =>
        have : HasProjectiveDimensionLT Y (k + 1) := ih
        exact CategoryTheory.hasProjectiveDimensionLT_of_ge Y (k + 1) (k + 2) (by omega)
    exact hmono 2 hm2
  let D := Module.finrank K M + 1
  rcases exists_large_indec K hn D (by omega) with
    ⟨W, hW1, hW2, hW3, hW4, hW5, _, hWbound⟩
  let := hW1; let := hW2; let := hW3; have := hW4; have := hW5
  rcases summand_of_globalDim_le_two K hgc hgld W with ⟨r, τ, π, hπτ⟩
  have hbad := hWbound M r τ π hπτ
  omega

end LowerBound

theorem main_proved :
    ∀ (K : Type u) [Field K] (n : ℕ), 4 ≤ n → repDim K (AuslanderAlgebra K n) = 3 := by
  intro K _ n hn
  exact le_antisymm (repDim_le_three K (by omega)) (three_le_repDim K hn)

end MO294871Proof

theorem OMA.solution : type_of% @OMA.S_mo_294871.main :=
  MO294871Proof.main_proved
