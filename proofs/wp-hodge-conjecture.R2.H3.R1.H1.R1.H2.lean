import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H1_R1
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Order.Zorn

/-!
# Prescribing first-order changes on an algebraically independent tuple

Proof of `OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1.H2` by Zorn's lemma on
intermediate fields `L` of `K / ℂ` equipped with a `ℂ`-algebra homomorphism
`D : L →ₐ[ℂ] TrivSqZeroExt K K` satisfying `(D u).fst = u`.
-/

open TrivSqZeroExt
open scoped Polynomial

noncomputable section

namespace HodgeDerivH2

section DualNumbers

variable {K : Type} [Field K]

/-- Construct a dual number `(a, b) ∈ TrivSqZeroExt K K`. -/
def dualMk (a b : K) : TrivSqZeroExt K K :=
  TrivSqZeroExt.inl a + TrivSqZeroExt.inr b

@[simp] lemma dualMk_fst (a b : K) : (dualMk a b).fst = a := by simp [dualMk]
@[simp] lemma dualMk_snd (a b : K) : (dualMk a b).snd = b := by simp [dualMk]

/-- Explicit inverse of a dual number with nonzero first component. -/
def dualInv (z : TrivSqZeroExt K K) : TrivSqZeroExt K K :=
  dualMk z.fst⁻¹ (-(z.snd * (z.fst⁻¹ * z.fst⁻¹)))

lemma mul_dualInv {z : TrivSqZeroExt K K} (hz : z.fst ≠ 0) : z * dualInv z = 1 := by
  ext
  · change z.fst * (dualInv z).fst = 1
    simp [dualInv, mul_inv_cancel₀ hz]
  · change z.fst * (dualInv z).snd + z.snd * (dualInv z).fst = 0
    simp only [dualInv, dualMk_fst, dualMk_snd]
    field_simp [hz]
    ring

lemma dualInv_mul {z : TrivSqZeroExt K K} (hz : z.fst ≠ 0) : dualInv z * z = 1 := by
  rw [mul_comm]
  exact mul_dualInv hz

lemma dualInv_fst (z : TrivSqZeroExt K K) : (dualInv z).fst = z.fst⁻¹ := by
  simp [dualInv]

lemma dualMk_pow_fst (a b : K) (n : ℕ) : (dualMk a b ^ n).fst = a ^ n := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ, fst_mul, hn, dualMk_fst, pow_succ]

lemma dualMk_pow_snd (a b : K) (n : ℕ) : (dualMk a b ^ n).snd = (n : K) * a ^ (n - 1) * b := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [pow_succ, snd_mul, dualMk_pow_fst, hn, dualMk_fst, dualMk_snd]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      push_cast
      ring

end DualNumbers

section FracExtension

variable {K : Type} [Field K] [Algebra ℂ K]

/-- Extend a section `D : A →ₐ[ℂ] TrivSqZeroExt K K` from a `ℂ`-subalgebra `A` of `K`
to the intermediate field of fractions `{a / b | a, b ∈ A, b ≠ 0}`. -/
lemma extend_to_frac (A : Subalgebra ℂ K) (D : A →ₐ[ℂ] TrivSqZeroExt K K)
    (hD : ∀ u : A, (D u).fst = u.1) :
    ∃ (L : IntermediateField ℂ K) (D' : L →ₐ[ℂ] TrivSqZeroExt K K),
      (∀ u : A, u.1 ∈ L) ∧ (∀ u : L, (D' u).fst = u.1) ∧
      ∀ (u : A) (hu : u.1 ∈ L), D' ⟨u.1, hu⟩ = D u := by
  let S : Set K := {x : K | ∃ a b : A, b.1 ≠ 0 ∧ x = a.1 / b.1}
  have hmem_of_A : ∀ a : A, a.1 ∈ S := fun a => ⟨a, 1, one_ne_zero, by simp⟩
  let L : IntermediateField ℂ K :=
    { carrier := S
      algebraMap_mem' := fun c => hmem_of_A (algebraMap ℂ A c)
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
          field_simp [hb₁, hb₂]⟩
      zero_mem' := hmem_of_A 0
      one_mem' := hmem_of_A 1
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, hb₁, rfl⟩ ⟨a₂, b₂, hb₂, rfl⟩
        exact ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          simp only [Subalgebra.coe_mul]
          field_simp [hb₁, hb₂]⟩
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : a.1 = 0
        · simp only [ha, zero_div, inv_zero]
          exact hmem_of_A 0
        · exact ⟨b, a, ha, by simp [inv_div]⟩ }
  have hwd : ∀ (a₁ b₁ a₂ b₂ : A), b₁.1 ≠ 0 → b₂.1 ≠ 0 →
      a₁.1 / b₁.1 = a₂.1 / b₂.1 →
      D a₁ * dualInv (D b₁) = D a₂ * dualInv (D b₂) := by
    intro a₁ b₁ a₂ b₂ hb₁ hb₂ heq
    have hmul : a₁ * b₂ = a₂ * b₁ := by
      apply Subtype.ext
      change a₁.1 * b₂.1 = a₂.1 * b₁.1
      field_simp [hb₁, hb₂] at heq
      rw [heq, mul_comm]
    have hDmul : D a₁ * D b₂ = D a₂ * D b₁ := by
      rw [← map_mul, ← map_mul, hmul]
    have h1 : (D b₁).fst ≠ 0 := by rw [hD]; exact hb₁
    have h2 : (D b₂).fst ≠ 0 := by rw [hD]; exact hb₂
    calc D a₁ * dualInv (D b₁)
        = D a₁ * dualInv (D b₁) * (D b₂ * dualInv (D b₂)) := by rw [mul_dualInv h2, mul_one]
      _ = (D a₁ * D b₂) * (dualInv (D b₁) * dualInv (D b₂)) := by ring
      _ = (D a₂ * D b₁) * (dualInv (D b₁) * dualInv (D b₂)) := by rw [hDmul]
      _ = D a₂ * dualInv (D b₂) * (D b₁ * dualInv (D b₁)) := by ring
      _ = D a₂ * dualInv (D b₂) := by rw [mul_dualInv h1, mul_one]
  let f : L → TrivSqZeroExt K K := fun u =>
    let h := u.2
    D h.choose * dualInv (D h.choose_spec.choose)
  have hf_eq : ∀ (u : L) (a b : A) (hb : b.1 ≠ 0), u.1 = a.1 / b.1 →
      f u = D a * dualInv (D b) := by
    intro u a b hb heq
    exact hwd _ _ a b u.2.choose_spec.choose_spec.1 hb (u.2.choose_spec.choose_spec.2.symm.trans heq)
  let D' : L →ₐ[ℂ] TrivSqZeroExt K K :=
    { toFun := f
      map_one' := by
        rw [hf_eq 1 1 1 one_ne_zero (by simp), map_one]
        simpa using mul_dualInv (z := (1 : TrivSqZeroExt K K)) one_ne_zero
      map_zero' := by
        rw [hf_eq 0 0 1 one_ne_zero (by simp), map_zero, zero_mul]
      map_mul' := by
        intro u v
        obtain ⟨a₁, b₁, hb₁, hu⟩ := u.2
        obtain ⟨a₂, b₂, hb₂, hv⟩ := v.2
        rw [hf_eq u a₁ b₁ hb₁ hu, hf_eq v a₂ b₂ hb₂ hv,
          hf_eq (u * v) (a₁ * a₂) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
            (by change u.1 * v.1 = _; rw [hu, hv]; simp only [Subalgebra.coe_mul]; field_simp [hb₁, hb₂])]
        have h1 : (D b₁).fst ≠ 0 := by rw [hD]; exact hb₁
        have h2 : (D b₂).fst ≠ 0 := by rw [hD]; exact hb₂
        have hinv : dualInv (D (b₁ * b₂)) = dualInv (D b₁) * dualInv (D b₂) := by
          have h12 : (D (b₁ * b₂)).fst ≠ 0 := by rw [hD]; exact mul_ne_zero hb₁ hb₂
          calc dualInv (D (b₁ * b₂))
              = dualInv (D (b₁ * b₂)) * (D b₁ * dualInv (D b₁)) * (D b₂ * dualInv (D b₂)) := by
                rw [mul_dualInv h1, mul_dualInv h2, mul_one, mul_one]
            _ = (dualInv (D (b₁ * b₂)) * (D b₁ * D b₂)) * (dualInv (D b₁) * dualInv (D b₂)) := by ring
            _ = (dualInv (D (b₁ * b₂)) * D (b₁ * b₂)) * (dualInv (D b₁) * dualInv (D b₂)) := by rw [map_mul]
            _ = dualInv (D b₁) * dualInv (D b₂) := by rw [dualInv_mul h12, one_mul]
        rw [map_mul, hinv]
        ring
      map_add' := by
        intro u v
        obtain ⟨a₁, b₁, hb₁, hu⟩ := u.2
        obtain ⟨a₂, b₂, hb₂, hv⟩ := v.2
        rw [hf_eq u a₁ b₁ hb₁ hu, hf_eq v a₂ b₂ hb₂ hv,
          hf_eq (u + v) (a₁ * b₂ + a₂ * b₁) (b₁ * b₂) (mul_ne_zero hb₁ hb₂)
            (by change u.1 + v.1 = _; rw [hu, hv]; simp only [Subalgebra.coe_add, Subalgebra.coe_mul]; field_simp [hb₁, hb₂])]
        have h1 : (D b₁).fst ≠ 0 := by rw [hD]; exact hb₁
        have h2 : (D b₂).fst ≠ 0 := by rw [hD]; exact hb₂
        have hinv : dualInv (D (b₁ * b₂)) = dualInv (D b₁) * dualInv (D b₂) := by
          have h12 : (D (b₁ * b₂)).fst ≠ 0 := by rw [hD]; exact mul_ne_zero hb₁ hb₂
          calc dualInv (D (b₁ * b₂))
              = dualInv (D (b₁ * b₂)) * (D b₁ * dualInv (D b₁)) * (D b₂ * dualInv (D b₂)) := by
                rw [mul_dualInv h1, mul_dualInv h2, mul_one, mul_one]
            _ = (dualInv (D (b₁ * b₂)) * (D b₁ * D b₂)) * (dualInv (D b₁) * dualInv (D b₂)) := by ring
            _ = (dualInv (D (b₁ * b₂)) * D (b₁ * b₂)) * (dualInv (D b₁) * dualInv (D b₂)) := by rw [map_mul]
            _ = dualInv (D b₁) * dualInv (D b₂) := by rw [dualInv_mul h12, one_mul]
        rw [map_add, map_mul, map_mul, hinv]
        calc (D a₁ * D b₂ + D a₂ * D b₁) * (dualInv (D b₁) * dualInv (D b₂))
            = D a₁ * dualInv (D b₁) * (D b₂ * dualInv (D b₂)) +
              D a₂ * dualInv (D b₂) * (D b₁ * dualInv (D b₁)) := by ring
          _ = D a₁ * dualInv (D b₁) + D a₂ * dualInv (D b₂) := by
              rw [mul_dualInv h2, mul_dualInv h1, mul_one, mul_one]
      commutes' := fun c => by
        rw [hf_eq (algebraMap ℂ L c) (algebraMap ℂ A c) 1 one_ne_zero (by simp),
          map_one, D.commutes]
        have h1 : dualInv (1 : TrivSqZeroExt K K) = 1 := by
          simpa using mul_dualInv (z := (1 : TrivSqZeroExt K K)) one_ne_zero
        rw [h1, mul_one] }
  refine ⟨L, D', hmem_of_A, ?_, ?_⟩
  · intro u
    obtain ⟨a, b, hb, hu⟩ := u.2
    change (f u).fst = u.1
    rw [hf_eq u a b hb hu, fst_mul, dualInv_fst, hD, hD, hu, div_eq_mul_inv]
  · intro u hu
    change f ⟨u.1, hu⟩ = D u
    rw [hf_eq ⟨u.1, hu⟩ u 1 one_ne_zero (by simp), map_one]
    have h1 : dualInv (1 : TrivSqZeroExt K K) = 1 := by
      simpa using mul_dualInv (z := (1 : TrivSqZeroExt K K)) one_ne_zero
    rw [h1, mul_one]

end FracExtension

section PolyEval

variable {K : Type} [Field K] [Algebra ℂ K]

lemma eval₂_dual_fst (L : IntermediateField ℂ K) (D : L →ₐ[ℂ] TrivSqZeroExt K K)
    (hD : ∀ u : L, (D u).fst = u.1) (t dt : K) (p : L[X]) :
    (p.eval₂ D.toRingHom (dualMk t dt)).fst = p.eval₂ (algebraMap L K) t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, fst_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, fst_mul, dualMk_pow_fst]
    exact congrArg (· * t ^ n) (hD a)

lemma eval₂_dual_snd (L : IntermediateField ℂ K) (D : L →ₐ[ℂ] TrivSqZeroExt K K)
    (hD : ∀ u : L, (D u).fst = u.1) (t dt : K) (p : L[X]) :
    (p.eval₂ D.toRingHom (dualMk t dt)).snd =
      (p.eval₂ D.toRingHom (dualMk t 0)).snd + (p.derivative.eval₂ (algebraMap L K) t) * dt := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, snd_add, Polynomial.derivative_add, hp, hq]
    ring
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, snd_mul, dualMk_pow_fst, dualMk_pow_snd,
      mul_zero, Polynomial.derivative_monomial, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    have hDa : (D.toRingHom a).fst = a.1 := hD a
    rw [hDa, map_mul, map_natCast]
    change a.1 * ((n : K) * t ^ (n - 1) * dt) + (D.toRingHom a).snd * t ^ n =
      0 + (D.toRingHom a).snd * t ^ n + (a.1 * (n : K)) * t ^ (n - 1) * dt
    ring

end PolyEval

section ExtendStep

variable {K : Type} [Field K] [Algebra ℂ K]

/-- Extend `D : L →ₐ[ℂ] TrivSqZeroExt K K` to an intermediate field containing `L` and `t`. -/
lemma extend_step (L : IntermediateField ℂ K) (D : L →ₐ[ℂ] TrivSqZeroExt K K)
    (hD : ∀ u : L, (D u).fst = u.1) (t : K) :
    ∃ (L' : IntermediateField ℂ K) (D' : L' →ₐ[ℂ] TrivSqZeroExt K K),
      L ≤ L' ∧ t ∈ L' ∧ (∀ u : L', (D' u).fst = u.1) ∧
      ∀ (u : L) (hu : u.1 ∈ L'), D' ⟨u.1, hu⟩ = D u := by
  by_cases hInt : IsIntegral L t
  · -- Algebraic case: since char L = 0, minpoly L t is separable
    have : CharZero L :=
      ⟨fun a b h => Nat.cast_injective (R := ℂ)
        ((algebraMap ℂ L).injective (by simpa using h))⟩
    let p : L[X] := minpoly L t
    have hirr : Irreducible p := minpoly.irreducible hInt
    have hsep : p.Separable := hirr.separable
    have hp_eval : p.eval₂ (algebraMap L K) t = 0 := by
      simpa [Polynomial.aeval_def] using minpoly.aeval L t
    have hp'_ne : p.derivative.eval₂ (algebraMap L K) t ≠ 0 := by
      intro h0
      have hdvd : p ∣ p.derivative := minpoly.dvd L t (by simpa [Polynomial.aeval_def] using h0)
      have hdeg : p.derivative.natDegree < p.natDegree :=
        Polynomial.natDegree_derivative_lt (ne_of_gt (minpoly.natDegree_pos hInt))
      have hd0 : p.derivative = 0 := Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd hdeg
      have hcop : IsCoprime p p.derivative := hsep
      rw [hd0] at hcop
      exact hirr.not_isUnit (isCoprime_zero_right.mp hcop)
    let dt : K := -((p.eval₂ D.toRingHom (dualMk t 0)).snd) / (p.derivative.eval₂ (algebraMap L K) t)
    have hkill : p.eval₂ D.toRingHom (dualMk t dt) = 0 := by
      ext
      · rw [eval₂_dual_fst L D hD t dt p, hp_eval]; rfl
      · rw [eval₂_dual_snd L D hD t dt p]
        change (p.eval₂ D.toRingHom (dualMk t 0)).snd +
          (p.derivative.eval₂ (algebraMap L K) t) *
            (-((p.eval₂ D.toRingHom (dualMk t 0)).snd) / (p.derivative.eval₂ (algebraMap L K) t)) = 0
        rw [mul_div_cancel₀ _ hp'_ne, add_neg_cancel]
    let φ : AdjoinRoot p →+* TrivSqZeroExt K K := AdjoinRoot.lift D.toRingHom (dualMk t dt) hkill
    let e : AdjoinRoot p ≃ₐ[L] IntermediateField.adjoin L ({t} : Set K) :=
      IntermediateField.adjoinRootEquivAdjoin L hInt
    let L' : IntermediateField ℂ K := (IntermediateField.adjoin L ({t} : Set K)).restrictScalars ℂ
    have hL_le : L ≤ L' := by
      intro x hx
      exact (IntermediateField.adjoin L ({t} : Set K)).algebraMap_mem ⟨x, hx⟩
    have ht_mem : t ∈ L' :=
      IntermediateField.subset_adjoin L ({t} : Set K) (Set.mem_singleton t)
    let D' : L' →ₐ[ℂ] TrivSqZeroExt K K :=
      { toFun := fun u => φ (e.symm ⟨u.1, u.2⟩)
        map_one' := by
          have : (⟨(1 : L').1, (1 : L').2⟩ : IntermediateField.adjoin L ({t} : Set K)) = 1 := rfl
          rw [this, map_one, map_one]
        map_zero' := by
          have : (⟨(0 : L').1, (0 : L').2⟩ : IntermediateField.adjoin L ({t} : Set K)) = 0 := rfl
          rw [this, map_zero, map_zero]
        map_mul' := fun u v => by
          change φ (e.symm (⟨u.1, u.2⟩ * ⟨v.1, v.2⟩)) = _
          rw [map_mul, map_mul]
        map_add' := fun u v => by
          change φ (e.symm (⟨u.1, u.2⟩ + ⟨v.1, v.2⟩)) = _
          rw [map_add, map_add]
        commutes' := fun c => by
          have hsub : (⟨(algebraMap ℂ L' c).1, (algebraMap ℂ L' c).2⟩ :
              IntermediateField.adjoin L ({t} : Set K)) = algebraMap L _ (algebraMap ℂ L c) := rfl
          change φ (e.symm ⟨(algebraMap ℂ L' c).1, (algebraMap ℂ L' c).2⟩) = _
          rw [hsub, e.symm.commutes]
          change AdjoinRoot.lift D.toRingHom (dualMk t dt) hkill (AdjoinRoot.of p (algebraMap ℂ L c)) = _
          rw [AdjoinRoot.lift_of]
          exact D.commutes c }
    have hD'_ext : ∀ (u : L) (hu : u.1 ∈ L'), D' ⟨u.1, hu⟩ = D u := by
      intro u hu
      have hsub : (⟨u.1, hu⟩ : IntermediateField.adjoin L ({t} : Set K)) = algebraMap L _ u := rfl
      change φ (e.symm ⟨u.1, hu⟩) = D u
      rw [hsub, e.symm.commutes]
      change AdjoinRoot.lift D.toRingHom (dualMk t dt) hkill (AdjoinRoot.of p u) = D u
      rw [AdjoinRoot.lift_of]
      rfl
    have hD'_fst : ∀ u : L', (D' u).fst = u.1 := by
      intro u
      let g1 : AdjoinRoot p →+* K := (TrivSqZeroExt.fstHom K K K).toRingHom.comp φ
      let g2 : AdjoinRoot p →+* K := (IntermediateField.adjoin L ({t} : Set K)).val.toRingHom.comp e.toRingHom
      have heq : g1 = g2 := by
        apply AdjoinRoot.ringHom_ext
        · ext a
          simp only [g1, g2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          change (AdjoinRoot.lift D.toRingHom (dualMk t dt) hkill (AdjoinRoot.of p a)).fst =
            (e (algebraMap L (AdjoinRoot p) a)).1
          rw [AdjoinRoot.lift_of, e.commutes]
          exact hD a
        · simp only [g1, g2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          change (AdjoinRoot.lift D.toRingHom (dualMk t dt) hkill (AdjoinRoot.root p)).fst =
            (e (AdjoinRoot.root p)).1
          rw [AdjoinRoot.lift_root, dualMk_fst]
          exact congrArg Subtype.val (IntermediateField.adjoinRootEquivAdjoin_apply_root L hInt).symm
      have h := congrFun (congrArg DFunLike.coe heq) (e.symm ⟨u.1, u.2⟩)
      simp only [g1, g2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
      exact h.trans (by
        change (e (e.symm ⟨u.1, u.2⟩)).1 = u.1
        rw [e.apply_symm_apply])
    exact ⟨L', D', hL_le, ht_mem, hD'_fst, hD'_ext⟩
  · -- Transcendental case: Polynomial.aeval t : L[X] →ₐ[L] K is injective
    let ev : L[X] →ₐ[L] K := Polynomial.aeval t
    have hinj : Function.Injective ev := by
      intro p q hpq
      by_contra hne
      have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
      have h0 : ev (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      have halg : IsAlgebraic L t := ⟨p - q, hsub, h0⟩
      exact hInt halg.isIntegral
    let A : Subalgebra ℂ K := ev.range.restrictScalars ℂ
    have hmemA : ∀ u : A, ∃ p : L[X], ev p = u.1 := fun u => u.2
    let D₁ : A →ₐ[ℂ] TrivSqZeroExt K K :=
      { toFun := fun u => (hmemA u).choose.eval₂ D.toRingHom (dualMk t 0)
        map_one' := by
          have heq : (hmemA 1).choose = 1 := hinj (by
            rw [(hmemA 1).choose_spec, map_one]; rfl)
          rw [heq, Polynomial.eval₂_one]
        map_zero' := by
          have heq : (hmemA 0).choose = 0 := hinj (by
            rw [(hmemA 0).choose_spec, map_zero]; rfl)
          rw [heq, Polynomial.eval₂_zero]
        map_mul' := fun u v => by
          have heq : (hmemA (u * v)).choose = (hmemA u).choose * (hmemA v).choose := hinj (by
            rw [(hmemA (u * v)).choose_spec, map_mul, (hmemA u).choose_spec, (hmemA v).choose_spec]; rfl)
          rw [heq, Polynomial.eval₂_mul]
        map_add' := fun u v => by
          have heq : (hmemA (u + v)).choose = (hmemA u).choose + (hmemA v).choose := hinj (by
            rw [(hmemA (u + v)).choose_spec, map_add, (hmemA u).choose_spec, (hmemA v).choose_spec]; rfl)
          rw [heq, Polynomial.eval₂_add]
        commutes' := fun c => by
          have heq : (hmemA (algebraMap ℂ A c)).choose = Polynomial.C (algebraMap ℂ L c) := hinj (by
            rw [(hmemA (algebraMap ℂ A c)).choose_spec]
            simp [ev, Polynomial.aeval_C])
          rw [heq, Polynomial.eval₂_C]
          exact D.commutes c }
    have hD₁_eq : ∀ (p : L[X]) (hp : ev p ∈ A), D₁ ⟨ev p, hp⟩ = p.eval₂ D.toRingHom (dualMk t 0) := by
      intro p hp
      change (hmemA ⟨ev p, hp⟩).choose.eval₂ D.toRingHom (dualMk t 0) = _
      have heq : (hmemA ⟨ev p, hp⟩).choose = p := hinj (hmemA ⟨ev p, hp⟩).choose_spec
      rw [heq]
    have hD₁_fst : ∀ u : A, (D₁ u).fst = u.1 := by
      intro u
      change ((hmemA u).choose.eval₂ D.toRingHom (dualMk t 0)).fst = u.1
      rw [eval₂_dual_fst L D hD t 0]
      have h := (hmemA u).choose_spec
      simpa [ev, Polynomial.aeval_def] using h
    obtain ⟨L', D', hA_sub, hD'_fst, hD'_ext⟩ := extend_to_frac A D₁ hD₁_fst
    have hL_le : L ≤ L' := by
      intro x hx
      have : x ∈ A := ⟨Polynomial.C ⟨x, hx⟩, by simp [ev]⟩
      exact hA_sub ⟨x, this⟩
    have ht_mem : t ∈ L' := by
      have : t ∈ A := ⟨Polynomial.X, by simp [ev]⟩
      exact hA_sub ⟨t, this⟩
    refine ⟨L', D', hL_le, ht_mem, hD'_fst, ?_⟩
    intro u hu
    have hC : ev (Polynomial.C u) ∈ A := ⟨Polynomial.C u, rfl⟩
    have heq_u : (⟨u.1, hu⟩ : L') = ⟨ev (Polynomial.C u), hA_sub ⟨ev (Polynomial.C u), hC⟩⟩ := by
      apply Subtype.ext
      simp [ev]
    rw [heq_u, hD'_ext ⟨ev (Polynomial.C u), hC⟩, hD₁_eq (Polynomial.C u) hC, Polynomial.eval₂_C]
    rfl

end ExtendStep

section Main

/-- A partial `ℂ`-algebra section defined on an intermediate field `L` of `K / ℂ`. -/
structure PartialSection (K : Type) [Field K] [Algebra ℂ K] where
  L : IntermediateField ℂ K
  D : L →ₐ[ℂ] TrivSqZeroExt K K
  fst_eq : ∀ u : L, (D u).fst = u.1

instance (K : Type) [Field K] [Algebra ℂ K] : Preorder (PartialSection K) where
  le p q := ∃ h : p.L ≤ q.L, ∀ (u : p.L), q.D ⟨u.1, h u.2⟩ = p.D u
  le_refl p := ⟨le_rfl, fun _ => rfl⟩
  le_trans p q r hpq hqr := by
    obtain ⟨h1, e1⟩ := hpq
    obtain ⟨h2, e2⟩ := hqr
    exact ⟨h1.trans h2, fun u => (e2 ⟨u.1, h1 u.2⟩).trans (e1 u)⟩

theorem solve_H2 : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1.H2 := by
  intro K σ _ _ x hx b
  -- Step 1: Base section on A₀ = (MvPolynomial.aeval x).range, then its fraction field L₀
  let ev : MvPolynomial σ ℂ →ₐ[ℂ] K := MvPolynomial.aeval x
  let evDual : MvPolynomial σ ℂ →ₐ[ℂ] TrivSqZeroExt K K :=
    MvPolynomial.aeval (fun i => dualMk (x i) (b i))
  let A₀ : Subalgebra ℂ K := ev.range
  have hmemA₀ : ∀ u : A₀, ∃ p : MvPolynomial σ ℂ, ev p = u.1 := fun u => u.2
  let D₀ : A₀ →ₐ[ℂ] TrivSqZeroExt K K :=
    { toFun := fun u => evDual (hmemA₀ u).choose
      map_one' := by
        have h : (hmemA₀ 1).choose = 1 := hx (by rw [(hmemA₀ 1).choose_spec, map_one]; rfl)
        rw [h, map_one]
      map_zero' := by
        have h : (hmemA₀ 0).choose = 0 := hx (by rw [(hmemA₀ 0).choose_spec, map_zero]; rfl)
        rw [h, map_zero]
      map_mul' := fun u v => by
        have h : (hmemA₀ (u * v)).choose = (hmemA₀ u).choose * (hmemA₀ v).choose :=
          hx (by rw [(hmemA₀ (u * v)).choose_spec, map_mul, (hmemA₀ u).choose_spec, (hmemA₀ v).choose_spec]; rfl)
        rw [h, map_mul]
      map_add' := fun u v => by
        have h : (hmemA₀ (u + v)).choose = (hmemA₀ u).choose + (hmemA₀ v).choose :=
          hx (by rw [(hmemA₀ (u + v)).choose_spec, map_add, (hmemA₀ u).choose_spec, (hmemA₀ v).choose_spec]; rfl)
        rw [h, map_add]
      commutes' := fun c => by
        have h : (hmemA₀ (algebraMap ℂ A₀ c)).choose = MvPolynomial.C c :=
          hx (by rw [(hmemA₀ (algebraMap ℂ A₀ c)).choose_spec]; simp)
        rw [h]
        exact MvPolynomial.aeval_C _ c }
  have hD₀_eq : ∀ (p : MvPolynomial σ ℂ) (hp : ev p ∈ A₀), D₀ ⟨ev p, hp⟩ = evDual p := by
    intro p hp
    change evDual (hmemA₀ ⟨ev p, hp⟩).choose = evDual p
    congr 1
    exact hx (hmemA₀ ⟨ev p, hp⟩).choose_spec
  have hD₀_fst : ∀ u : A₀, (D₀ u).fst = u.1 := by
    intro u
    change (evDual (hmemA₀ u).choose).fst = u.1
    have hf : ∀ p : MvPolynomial σ ℂ, (evDual p).fst = ev p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [evDual, ev]; rfl
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp => simp [map_mul, evDual, ev, hp]
    rw [hf, (hmemA₀ u).choose_spec]
  obtain ⟨L₀, D₀', hA₀_sub, hD₀'_fst, hD₀'_ext⟩ := extend_to_frac A₀ D₀ hD₀_fst
  let base : PartialSection K := ⟨L₀, D₀', hD₀'_fst⟩
  -- Step 2: Zorn's lemma on PartialSections extending base
  let S : Set (PartialSection K) := {p | base ≤ p}
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ p ∈ c, p ≤ ub := by
    intro c hc hch y hy
    let U : Set K := ⋃ p ∈ c, (p.L : Set K)
    let LU : IntermediateField ℂ K :=
      { carrier := U
        algebraMap_mem' := fun a => Set.mem_biUnion hy (y.L.algebraMap_mem a)
        add_mem' := by
          intro a b ha hb
          obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨q, hq, hbq⟩ := Set.mem_iUnion₂.mp hb
          rcases hch.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
          · exact Set.mem_biUnion hq (q.L.add_mem (hpq hap) hbq)
          · exact Set.mem_biUnion hp (p.L.add_mem hap (hqp hbq))
        zero_mem' := Set.mem_biUnion hy y.L.zero_mem
        one_mem' := Set.mem_biUnion hy y.L.one_mem
        mul_mem' := by
          intro a b ha hb
          obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨q, hq, hbq⟩ := Set.mem_iUnion₂.mp hb
          rcases hch.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
          · exact Set.mem_biUnion hq (q.L.mul_mem (hpq hap) hbq)
          · exact Set.mem_biUnion hp (p.L.mul_mem hap (hqp hbq))
        inv_mem' := by
          intro a ha
          obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp ha
          exact Set.mem_biUnion hp (p.L.inv_mem hap) }
    have hwd : ∀ (p q : PartialSection K), p ∈ c → q ∈ c →
        ∀ (a : K) (hap : a ∈ p.L) (haq : a ∈ q.L),
        p.D ⟨a, hap⟩ = q.D ⟨a, haq⟩ := by
      intro p q hp hq a hap haq
      rcases hch.total hp hq with ⟨hpq, heq⟩ | ⟨hqp, heq⟩
      · exact (heq ⟨a, hap⟩).symm
      · exact heq ⟨a, haq⟩
    let fU : LU → TrivSqZeroExt K K := fun u =>
      let p := (Set.mem_iUnion₂.mp u.2).choose
      let hau := (Set.mem_iUnion₂.mp u.2).choose_spec.choose_spec
      p.D ⟨u.1, hau⟩
    have hfU_eq : ∀ (p : PartialSection K), p ∈ c → ∀ (u : LU) (hu : u.1 ∈ p.L),
        fU u = p.D ⟨u.1, hu⟩ := by
      intro p hp u hu
      exact hwd _ p (Set.mem_iUnion₂.mp u.2).choose_spec.choose hp u.1 _ hu
    let DU : LU →ₐ[ℂ] TrivSqZeroExt K K :=
      { toFun := fU
        map_one' := by
          rw [hfU_eq y hy 1 y.L.one_mem]
          exact map_one y.D
        map_zero' := by
          rw [hfU_eq y hy 0 y.L.zero_mem]
          exact map_zero y.D
        map_mul' := fun u v => by
          obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp u.2
          obtain ⟨q, hq, hvq⟩ := Set.mem_iUnion₂.mp v.2
          rcases hch.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
          · rw [hfU_eq q hq u (hpq hup), hfU_eq q hq v hvq,
              hfU_eq q hq (u * v) (q.L.mul_mem (hpq hup) hvq), ← map_mul]
            rfl
          · rw [hfU_eq p hp u hup, hfU_eq p hp v (hqp hvq),
              hfU_eq p hp (u * v) (p.L.mul_mem hup (hqp hvq)), ← map_mul]
            rfl
        map_add' := fun u v => by
          obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp u.2
          obtain ⟨q, hq, hvq⟩ := Set.mem_iUnion₂.mp v.2
          rcases hch.total hp hq with ⟨hpq, _⟩ | ⟨hqp, _⟩
          · rw [hfU_eq q hq u (hpq hup), hfU_eq q hq v hvq,
              hfU_eq q hq (u + v) (q.L.add_mem (hpq hup) hvq), ← map_add]
            rfl
          · rw [hfU_eq p hp u hup, hfU_eq p hp v (hqp hvq),
              hfU_eq p hp (u + v) (p.L.add_mem hup (hqp hvq)), ← map_add]
            rfl
        commutes' := fun a => by
          rw [hfU_eq y hy (algebraMap ℂ LU a) (y.L.algebraMap_mem a)]
          exact y.D.commutes a }
    have hfU_fst : ∀ u : LU, (DU u).fst = u.1 := by
      intro u
      obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp u.2
      change (fU u).fst = u.1
      rw [hfU_eq p hp u hup]
      exact p.fst_eq ⟨u.1, hup⟩
    let ub : PartialSection K := ⟨LU, DU, hfU_fst⟩
    have hle_ub : ∀ p ∈ c, p ≤ ub := fun p hp =>
      ⟨fun a ha => Set.mem_biUnion hp ha, fun u => hfU_eq p hp ⟨u.1, Set.mem_biUnion hp u.2⟩ u.2⟩
    exact ⟨ub, le_trans (hc hy) (hle_ub y hy), hle_ub⟩
  obtain ⟨m, hm_mem, hm_max⟩ := zorn_le_nonempty₀ S hchain base (show base ≤ base from le_rfl)
  -- Step 3: Maximality implies m.L = ⊤
  have htop : ∀ t : K, t ∈ m.L := by
    intro t
    obtain ⟨L', D', hle, ht, hfst, hext⟩ := extend_step m.L m.D m.fst_eq t
    let m' : PartialSection K := ⟨L', D', hfst⟩
    have hmm' : m ≤ m' := ⟨hle, fun u => hext u (hle u.2)⟩
    have hm'_mem : m' ∈ S := le_trans hm_mem hmm'
    obtain ⟨hback, _⟩ := hm_max.le_of_ge hm'_mem hmm'
    exact hback ht
  -- Step 4: Transfer m.D to K →ₐ[ℂ] TrivSqZeroExt K K
  let D : K →ₐ[ℂ] TrivSqZeroExt K K :=
    { toFun := fun u => m.D ⟨u, htop u⟩
      map_one' := map_one m.D
      map_zero' := map_zero m.D
      map_mul' := fun u v => map_mul m.D ⟨u, htop u⟩ ⟨v, htop v⟩
      map_add' := fun u v => map_add m.D ⟨u, htop u⟩ ⟨v, htop v⟩
      commutes' := fun c => m.D.commutes c }
  refine ⟨D, fun u => m.fst_eq ⟨u, htop u⟩, ?_⟩
  intro i
  obtain ⟨hle, hext⟩ := hm_mem
  have hxi_A₀ : x i ∈ A₀ := ⟨MvPolynomial.X i, by simp [ev]⟩
  have hxi_L₀ : x i ∈ L₀ := hA₀_sub ⟨x i, hxi_A₀⟩
  change (m.D ⟨x i, htop (x i)⟩).snd = b i
  have h1 : m.D ⟨x i, htop (x i)⟩ = base.D ⟨x i, hxi_L₀⟩ := hext ⟨x i, hxi_L₀⟩
  rw [h1]
  change (D₀' ⟨x i, hxi_L₀⟩).snd = b i
  rw [hD₀'_ext ⟨x i, hxi_A₀⟩ hxi_L₀]
  have hev : (⟨x i, hxi_A₀⟩ : A₀) = ⟨ev (MvPolynomial.X i), by simp [ev]; exact hxi_A₀⟩ := by
    apply Subtype.ext; simp [ev]
  rw [hev, hD₀_eq (MvPolynomial.X i) (by simp [ev]; exact hxi_A₀)]
  simp [evDual]

end Main

end HodgeDerivH2

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H1_R1.H2 :=
  HodgeDerivH2.solve_H2
