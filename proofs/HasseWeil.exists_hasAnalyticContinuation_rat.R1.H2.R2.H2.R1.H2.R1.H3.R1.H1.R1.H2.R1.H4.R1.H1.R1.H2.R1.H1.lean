import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-
# Good reduction points on a Weierstrass curve are closed under addition

Proves `H1` (Silverman VII.2.1): if `P` and `P'` have nonsingular reduction modulo `Q = ker ψ`,
then `P + P'` also has nonsingular reduction modulo `Q`. The proof establishes the valuation-ring
dichotomy for `res` via `IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq`
on `ℚ(z)`, handles finite-finite addition via `WeierstrassCurve.Affine.nonsingular_add`,
infinite-finite addition via `WeierstrassCurve.Affine.Y_eq_of_X_eq` and `nonsingular_neg`,
and rules out infinite-infinite sum being finite via the formal-group coordinates `(-x/y, -1/y)`.
-/

namespace OMA.HasseWeil_AddGood_Proof

open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum
open scoped Classical

private abbrev Qbar := AlgebraicClosure ℚ
private noncomputable abbrev Obar := integralClosure ℤ Qbar

private def resRel {k : Type} [Field k] (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure k) (z : Qbar) (u : AlgebraicClosure k) : Prop :=
  ∃ a b : Obar, b ∉ Q ∧ b.val * z = a.val ∧ ψ a = ψ b * u

private lemma intCast_residueField_ne_zero (v : HeightOneSpectrum (𝓞 ℚ)) {b : ℤ}
    (hb : ¬ ((primesEquiv v).val : ℤ) ∣ b) :
    (b : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) ≠ 0 := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  intro h0
  apply hb
  have h1 : (b : ZMod p) = 0 := by
    have := congrArg e h0
    simpa only [map_intCast, map_zero] using this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h1

private lemma natCast_prime_residueField_eq_zero (v : HeightOneSpectrum (𝓞 ℚ)) :
    (((primesEquiv v).val : ℕ) : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = 0 := by
  let p : Nat.Primes := primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  apply e.injective
  rw [map_natCast, map_zero, ZMod.natCast_self]

private lemma res_of_cres (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) {z : ℚ}
    {u : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)}
    (h : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * z = (a : ℚ) ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (b : _) * u) :
    resRel Q ψ (algebraMap ℚ Qbar z)
      (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))) u) := by
  obtain ⟨a, b, hb, hbz, hbu⟩ := h
  refine ⟨(a : Obar), (b : Obar), ?_, ?_, ?_⟩
  · intro hmem
    rw [← hψ, RingHom.mem_ker, map_intCast] at hmem
    have hbk : (b : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = 0 := by
      apply (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))).injective
      simpa only [map_intCast, map_zero] using hmem
    exact intCast_residueField_ne_zero v hb hbk
  · have h1 := congrArg (algebraMap ℚ Qbar) hbz
    simp only [map_mul, map_intCast] at h1
    have hb' : (b : Obar).val = (b : Qbar) := map_intCast (integralClosure ℤ Qbar).val b
    have ha' : (a : Obar).val = (a : Qbar) := map_intCast (integralClosure ℤ Qbar).val a
    rw [hb', ha']
    exact h1
  · have h1 := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
      (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))) hbu
    simpa only [map_mul, map_intCast] using h1

private lemma notMem_Q_iff {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) (b : Obar) :
    b ∉ Q ↔ ψ b ≠ 0 := by
  rw [← hψ, RingHom.mem_ker]

private lemma res_zero {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) :
    resRel Q ψ 0 0 :=
  ⟨0, 1, (notMem_Q_iff hψ 1).mpr (by rw [map_one]; exact one_ne_zero), by simp, by simp⟩

private lemma res_one {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q) :
    resRel Q ψ 1 1 :=
  ⟨1, 1, (notMem_Q_iff hψ 1).mpr (by rw [map_one]; exact one_ne_zero), by simp, by simp⟩

private lemma res_unique {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {z : Qbar} {u₁ u₂ : AlgebraicClosure k}
    (h₁ : resRel Q ψ z u₁) (h₂ : resRel Q ψ z u₂) : u₁ = u₂ := by
  obtain ⟨a₁, b₁, hb₁, hbz₁, hψ₁⟩ := h₁
  obtain ⟨a₂, b₂, hb₂, hbz₂, hψ₂⟩ := h₂
  have heq_val : (a₁ * b₂).val = (a₂ * b₁).val := by
    change a₁.val * b₂.val = a₂.val * b₁.val
    rw [← hbz₁, ← hbz₂]
    ring
  have heq : a₁ * b₂ = a₂ * b₁ := Subtype.ext heq_val
  have hψeq := congrArg ψ heq
  rw [map_mul, map_mul, hψ₁, hψ₂] at hψeq
  have hnb₁ : ψ b₁ ≠ 0 := (notMem_Q_iff hψ b₁).mp hb₁
  have hnb₂ : ψ b₂ ≠ 0 := (notMem_Q_iff hψ b₂).mp hb₂
  have hmul : (ψ b₁ * ψ b₂) * u₁ = (ψ b₁ * ψ b₂) * u₂ := by linear_combination hψeq
  exact mul_left_cancel₀ (mul_ne_zero hnb₁ hnb₂) hmul

private lemma res_neg {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} {x : Qbar} {u : AlgebraicClosure k}
    (hx : resRel Q ψ x u) : resRel Q ψ (-x) (-u) := by
  obtain ⟨a, b, hb, hbx, hψx⟩ := hx
  refine ⟨-a, b, hb, ?_, ?_⟩
  · change b.val * (-x) = -a.val
    rw [mul_neg, hbx]
  · rw [map_neg, hψx, mul_neg]

private lemma res_add {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x y : Qbar} {u w : AlgebraicClosure k}
    (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) :
    resRel Q ψ (x + y) (u + w) := by
  obtain ⟨a₁, b₁, hb₁, hbx, hψx⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hby, hψy⟩ := hy
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, ?_, ?_, ?_⟩
  · rw [notMem_Q_iff hψ, map_mul]
    exact mul_ne_zero ((notMem_Q_iff hψ b₁).mp hb₁) ((notMem_Q_iff hψ b₂).mp hb₂)
  · change (b₁.val * b₂.val) * (x + y) = a₁.val * b₂.val + a₂.val * b₁.val
    linear_combination b₂.val * hbx + b₁.val * hby
  · rw [map_add, map_mul, map_mul, map_mul, hψx, hψy]
    ring

private lemma res_sub {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x y : Qbar} {u w : AlgebraicClosure k}
    (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) :
    resRel Q ψ (x - y) (u - w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact res_add hψ hx (res_neg hy)

private lemma res_mul {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x y : Qbar} {u w : AlgebraicClosure k}
    (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) :
    resRel Q ψ (x * y) (u * w) := by
  obtain ⟨a₁, b₁, hb₁, hbx, hψx⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hby, hψy⟩ := hy
  refine ⟨a₁ * a₂, b₁ * b₂, ?_, ?_, ?_⟩
  · rw [notMem_Q_iff hψ, map_mul]
    exact mul_ne_zero ((notMem_Q_iff hψ b₁).mp hb₁) ((notMem_Q_iff hψ b₂).mp hb₂)
  · change (b₁.val * b₂.val) * (x * y) = a₁.val * a₂.val
    rw [← hbx, ← hby]
    ring
  · rw [map_mul, map_mul, hψx, hψy]
    ring

private lemma res_pow {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x : Qbar} {u : AlgebraicClosure k} (hx : resRel Q ψ x u) (n : ℕ) :
    resRel Q ψ (x ^ n) (u ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using res_one hψ
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact res_mul hψ ih hx

private lemma res_div {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {x y : Qbar} {u w : AlgebraicClosure k}
    (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) (hw : w ≠ 0) :
    resRel Q ψ (x / y) (u / w) := by
  obtain ⟨a₁, b₁, hb₁, hbx, hψx⟩ := hx
  obtain ⟨a₂, b₂, hb₂, hby, hψy⟩ := hy
  have ha₂_ne : ψ a₂ ≠ 0 := by
    rw [hψy]
    exact mul_ne_zero ((notMem_Q_iff hψ b₂).mp hb₂) hw
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hby
    have ha₂0 : a₂ = 0 := Subtype.ext hby.symm
    exact ha₂_ne (by rw [ha₂0, map_zero])
  refine ⟨a₁ * b₂, b₁ * a₂, ?_, ?_, ?_⟩
  · rw [notMem_Q_iff hψ, map_mul]
    exact mul_ne_zero ((notMem_Q_iff hψ b₁).mp hb₁) ha₂_ne
  · change (b₁.val * a₂.val) * (x / y) = a₁.val * b₂.val
    rw [← hby]
    have hmul : b₁.val * (b₂.val * y) * (x / y) = (b₁.val * x) * b₂.val := by
      field_simp [hy_ne]
    rw [hmul, hbx]
  · rw [map_mul, map_mul, hψx, hψy]
    field_simp [hw]

private lemma not_res_one_zero {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    (h : resRel Q ψ 1 0) : False :=
  one_ne_zero (res_unique hψ (res_one hψ) h)

private lemma res_not_inv_zero {k : Type} [Field k] {Q : Ideal Obar}
    {ψ : Obar →+* AlgebraicClosure k} (hψ : RingHom.ker ψ = Q)
    {z : Qbar} {u : AlgebraicClosure k} (hz : resRel Q ψ z u)
    (hinv : resRel Q ψ z⁻¹ 0) (hz0 : z ≠ 0) : False := by
  have h1 := res_mul hψ hz hinv
  rw [mul_inv_cancel₀ hz0, mul_zero] at h1
  exact not_res_one_zero hψ h1

/- Valuation-ring dichotomy for resRel via the number field ℚ(z). -/

private lemma res_or_inv_zero (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (hψ : RingHom.ker ψ = Q) (z : Qbar) :
    (∃ u, resRel Q ψ z u) ∨ (z ≠ 0 ∧ resRel Q ψ z⁻¹ 0) := by
  by_cases hz0 : z = 0
  · left; exact ⟨0, hz0 ▸ res_zero hψ⟩
  let L₀ : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ {z}
  have : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  have : FiniteDimensional ℚ L₀ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap ℚ L₀).injective
  let : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let f : 𝓞 L₀ →+* Obar :=
    NumberField.RingOfIntegers.mapRingHom (algebraMap L₀ Qbar)
  have hf_val : ∀ x : 𝓞 L₀, (f x).val = ((x : L₀) : Qbar) := fun _ => rfl
  let Q₀ : Ideal (𝓞 L₀) := Q.comap f
  have hQ_prime : Q.IsPrime := hψ ▸ RingHom.ker_isPrime ψ
  have hQ₀_prime : Q₀.IsPrime := Ideal.IsPrime.comap f
  have hQ₀_ne_bot : Q₀ ≠ ⊥ := by
    let p : ℕ := (primesEquiv v).val
    have hp_mem : (p : 𝓞 L₀) ∈ Q₀ := by
      change f (p : 𝓞 L₀) ∈ Q
      rw [← hψ, RingHom.mem_ker, map_natCast, map_natCast]
      have h0 : (p : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = 0 :=
        natCast_prime_residueField_eq_zero v
      have h1 := congrArg (algebraMap (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))
        (AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))) h0
      simpa only [map_natCast, map_zero] using h1
    have hp_ne : (p : 𝓞 L₀) ≠ 0 := Nat.cast_ne_zero.mpr (primesEquiv v).2.ne_zero
    intro hbot
    rw [hbot, Ideal.mem_bot] at hp_mem
    exact hp_ne hp_mem
  let w₀ : HeightOneSpectrum (𝓞 L₀) := ⟨Q₀, hQ₀_prime, hQ₀_ne_bot⟩
  let z₀ : L₀ := ⟨z, IntermediateField.subset_adjoin ℚ {z} rfl⟩
  obtain ⟨n, d, hnd⟩ := w₀.exists_primeCompl_mul_eq_or_mul_eq z₀
  have hd_notQ : f d.1 ∉ Q := d.2
  have hd_ne : ψ (f d.1) ≠ 0 := (notMem_Q_iff hψ (f d.1)).mp hd_notQ
  rcases hnd with h1 | h2
  · left
    have hval := congrArg (algebraMap L₀ Qbar) h1
    simp only [map_mul] at hval
    have hmul : (f d.1).val * z = (f n).val := by
      rw [hf_val, hf_val]
      change ((d.1 : L₀) : Qbar) * (z₀ : Qbar) = ((n : L₀) : Qbar)
      rw [mul_comm]
      exact hval
    refine ⟨ψ (f n) / ψ (f d.1), f n, f d.1, hd_notQ, hmul, ?_⟩
    field_simp [hd_ne]
  · have hval := congrArg (algebraMap L₀ Qbar) h2
    simp only [map_mul] at hval
    have hmul : (f n).val * z = (f d.1).val := by
      rw [hf_val, hf_val]
      change ((n : L₀) : Qbar) * (z₀ : Qbar) = ((d.1 : L₀) : Qbar)
      rw [mul_comm]
      exact hval
    by_cases hnQ : f n ∈ Q
    · right
      refine ⟨hz0, f n, f d.1, hd_notQ, ?_, ?_⟩
      · rw [← hmul, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      · have hψn : ψ (f n) = 0 := (RingHom.mem_ker.mp (hψ.symm ▸ hnQ))
        rw [hψn, mul_zero]
    · left
      have hn_ne : ψ (f n) ≠ 0 := (notMem_Q_iff hψ (f n)).mp hnQ
      refine ⟨ψ (f d.1) / ψ (f n), f d.1, f n, hnQ, hmul, ?_⟩
      field_simp [hn_ne]

/- Integral/infinite coordinate lemmas for points on a curve with integral coefficients. -/

section CurveReduction

private abbrev Kfield (v : HeightOneSpectrum (𝓞 ℚ)) :=
  AlgebraicClosure (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))

private lemma res_y_of_res_x
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* Kfield v) (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ)
    (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (ha₁ : resRel Q ψ (W.toAffine.baseChange Qbar).a₁ (D.toAffine.baseChange (Kfield v)).a₁)
    (ha₂ : resRel Q ψ (W.toAffine.baseChange Qbar).a₂ (D.toAffine.baseChange (Kfield v)).a₂)
    (ha₃ : resRel Q ψ (W.toAffine.baseChange Qbar).a₃ (D.toAffine.baseChange (Kfield v)).a₃)
    (ha₄ : resRel Q ψ (W.toAffine.baseChange Qbar).a₄ (D.toAffine.baseChange (Kfield v)).a₄)
    (ha₆ : resRel Q ψ (W.toAffine.baseChange Qbar).a₆ (D.toAffine.baseChange (Kfield v)).a₆)
    {x y : Qbar} (heq : (W.toAffine.baseChange Qbar).Equation x y)
    {u : Kfield v} (hx : resRel Q ψ x u) :
    ∃ w : Kfield v, resRel Q ψ y w := by
  rcases res_or_inv_zero v Q ψ hψ y with ⟨w, hw⟩ | ⟨hy0, hinv⟩
  · exact ⟨w, hw⟩
  · exfalso
    rw [Affine.equation_iff] at heq
    set W' := W.toAffine.baseChange Qbar
    have hdiv : 1 + W'.a₁ * x * y⁻¹ + W'.a₃ * y⁻¹ =
        (x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆) * (y⁻¹) ^ 2 := by
      field_simp [hy0]
      linear_combination heq
    have hL : resRel Q ψ (1 + W'.a₁ * x * y⁻¹ + W'.a₃ * y⁻¹) 1 := by
      have h1 := res_mul hψ (res_mul hψ ha₁ hx) hinv
      have h2 := res_mul hψ ha₃ hinv
      simpa only [mul_zero, add_zero] using res_add hψ (res_add hψ (res_one hψ) h1) h2
    have hR : resRel Q ψ ((x ^ 3 + W'.a₂ * x ^ 2 + W'.a₄ * x + W'.a₆) * (y⁻¹) ^ 2) 0 := by
      have hx3 := res_pow hψ hx 3
      have hx2 := res_mul hψ ha₂ (res_pow hψ hx 2)
      have hx1 := res_mul hψ ha₄ hx
      have hpoly := res_add hψ (res_add hψ (res_add hψ hx3 hx2) hx1) ha₆
      have hinv2 := res_pow hψ hinv 2
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using res_mul hψ hpoly hinv2
    rw [hdiv] at hL
    exact one_ne_zero (res_unique hψ hL hR)

private lemma res_inv_y_and_div_of_res_inv_x
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* Kfield v) (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ)
    (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (ha₁ : resRel Q ψ (W.toAffine.baseChange Qbar).a₁ (D.toAffine.baseChange (Kfield v)).a₁)
    (ha₂ : resRel Q ψ (W.toAffine.baseChange Qbar).a₂ (D.toAffine.baseChange (Kfield v)).a₂)
    (ha₃ : resRel Q ψ (W.toAffine.baseChange Qbar).a₃ (D.toAffine.baseChange (Kfield v)).a₃)
    (ha₄ : resRel Q ψ (W.toAffine.baseChange Qbar).a₄ (D.toAffine.baseChange (Kfield v)).a₄)
    (ha₆ : resRel Q ψ (W.toAffine.baseChange Qbar).a₆ (D.toAffine.baseChange (Kfield v)).a₆)
    {x y : Qbar} (heq : (W.toAffine.baseChange Qbar).Equation x y)
    (hx0 : x ≠ 0) (hxinv : resRel Q ψ x⁻¹ 0) :
    y ≠ 0 ∧ resRel Q ψ y⁻¹ 0 ∧ resRel Q ψ (x / y) 0 := by
  rw [Affine.equation_iff] at heq
  set W' := W.toAffine.baseChange Qbar
  have hy_inf : y ≠ 0 ∧ resRel Q ψ y⁻¹ 0 := by
    rcases res_or_inv_zero v Q ψ hψ y with ⟨w, hw⟩ | h
    · exfalso
      have hdiv : y ^ 2 * (x⁻¹) ^ 3 + W'.a₁ * y * (x⁻¹) ^ 2 + W'.a₃ * y * (x⁻¹) ^ 3 =
          1 + W'.a₂ * x⁻¹ + W'.a₄ * (x⁻¹) ^ 2 + W'.a₆ * (x⁻¹) ^ 3 := by
        field_simp [hx0]
        linear_combination heq
      have hL : resRel Q ψ (y ^ 2 * (x⁻¹) ^ 3 + W'.a₁ * y * (x⁻¹) ^ 2 + W'.a₃ * y * (x⁻¹) ^ 3) 0 := by
        have ht1 := res_mul hψ (res_pow hψ hw 2) (res_pow hψ hxinv 3)
        have ht2 := res_mul hψ (res_mul hψ ha₁ hw) (res_pow hψ hxinv 2)
        have ht3 := res_mul hψ (res_mul hψ ha₃ hw) (res_pow hψ hxinv 3)
        simpa only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
          using res_add hψ (res_add hψ ht1 ht2) ht3
      have hR : resRel Q ψ (1 + W'.a₂ * x⁻¹ + W'.a₄ * (x⁻¹) ^ 2 + W'.a₆ * (x⁻¹) ^ 3) 1 := by
        have ht1 := res_mul hψ ha₂ hxinv
        have ht2 := res_mul hψ ha₄ (res_pow hψ hxinv 2)
        have ht3 := res_mul hψ ha₆ (res_pow hψ hxinv 3)
        simpa only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
          using res_add hψ (res_add hψ (res_add hψ (res_one hψ) ht1) ht2) ht3
      rw [hdiv] at hL
      exact one_ne_zero (res_unique hψ hR hL)
    · exact h
  rcases hy_inf with ⟨hy0, hyinv⟩
  refine ⟨hy0, hyinv, ?_⟩
  rcases res_or_inv_zero v Q ψ hψ (y / x) with ⟨s, hs⟩ | ⟨_, hinv_yx⟩
  · exfalso
    have hdiv : (y / x) ^ 2 * x⁻¹ + W'.a₁ * (y / x) * x⁻¹ + W'.a₃ * (y / x) * (x⁻¹) ^ 2 =
        1 + W'.a₂ * x⁻¹ + W'.a₄ * (x⁻¹) ^ 2 + W'.a₆ * (x⁻¹) ^ 3 := by
      field_simp [hx0]
      linear_combination heq
    have hL : resRel Q ψ ((y / x) ^ 2 * x⁻¹ + W'.a₁ * (y / x) * x⁻¹ + W'.a₃ * (y / x) * (x⁻¹) ^ 2) 0 := by
      have ht1 := res_mul hψ (res_pow hψ hs 2) hxinv
      have ht2 := res_mul hψ (res_mul hψ ha₁ hs) hxinv
      have ht3 := res_mul hψ (res_mul hψ ha₃ hs) (res_pow hψ hxinv 2)
      simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
        using res_add hψ (res_add hψ ht1 ht2) ht3
    have hR : resRel Q ψ (1 + W'.a₂ * x⁻¹ + W'.a₄ * (x⁻¹) ^ 2 + W'.a₆ * (x⁻¹) ^ 3) 1 := by
      have ht1 := res_mul hψ ha₂ hxinv
      have ht2 := res_mul hψ ha₄ (res_pow hψ hxinv 2)
      have ht3 := res_mul hψ ha₆ (res_pow hψ hxinv 3)
      simpa only [zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
        using res_add hψ (res_add hψ (res_add hψ (res_one hψ) ht1) ht2) ht3
    rw [hdiv] at hL
    exact one_ne_zero (res_unique hψ hR hL)
  · rwa [inv_div] at hinv_yx

private lemma res_equation
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* Kfield v) (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ)
    (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (ha₁ : resRel Q ψ (W.toAffine.baseChange Qbar).a₁ (D.toAffine.baseChange (Kfield v)).a₁)
    (ha₂ : resRel Q ψ (W.toAffine.baseChange Qbar).a₂ (D.toAffine.baseChange (Kfield v)).a₂)
    (ha₃ : resRel Q ψ (W.toAffine.baseChange Qbar).a₃ (D.toAffine.baseChange (Kfield v)).a₃)
    (ha₄ : resRel Q ψ (W.toAffine.baseChange Qbar).a₄ (D.toAffine.baseChange (Kfield v)).a₄)
    (ha₆ : resRel Q ψ (W.toAffine.baseChange Qbar).a₆ (D.toAffine.baseChange (Kfield v)).a₆)
    {x y : Qbar} (heq : (W.toAffine.baseChange Qbar).Equation x y)
    {u w : Kfield v} (hx : resRel Q ψ x u) (hy : resRel Q ψ y w) :
    (D.toAffine.baseChange (Kfield v)).Equation u w := by
  rw [Affine.equation_iff] at heq ⊢
  have hL := res_add hψ (res_add hψ (res_pow hψ hy 2) (res_mul hψ (res_mul hψ ha₁ hx) hy))
    (res_mul hψ ha₃ hy)
  have hR := res_add hψ (res_add hψ (res_add hψ (res_pow hψ hx 3)
    (res_mul hψ ha₂ (res_pow hψ hx 2))) (res_mul hψ ha₄ hx)) ha₆
  rw [heq] at hL
  exact res_unique hψ hL hR

/- Universal slope identities on any Weierstrass curve over a field. -/

private lemma slope_mul_sub_x {F : Type*} [Field F] (W' : Affine F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂)) :
    W'.slope x₁ x₂ y₁ y₂ * (x₁ - x₂) = y₁ - y₂ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W'.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    simp
  · rw [Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]

private lemma slope_mul_sum_y {F : Type*} [Field F] (W' : Affine F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂)) :
    W'.slope x₁ x₂ y₁ y₂ * (y₁ + y₂ + W'.a₁ * x₂ + W'.a₃) =
      x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W'.a₂ * (x₁ + x₂) + W'.a₄ - W'.a₁ * y₁ := by
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W'.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    rw [Affine.slope_of_Y_ne rfl hy]
    have hden : y₁ - W'.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    have hsum : y₁ + y₁ + W'.a₁ * x₁ + W'.a₃ = y₁ - W'.negY x₁ y₁ := by
      rw [Affine.negY]; ring
    rw [hsum, div_mul_cancel₀ _ hden]
    ring
  · rw [Affine.slope_of_X_ne hx]
    have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.equation_iff] at h₁ h₂
    field_simp [hsub]
    linear_combination h₁ - h₂

/- Formal-group identities for Case 4 (two infinite points cannot sum to a finite point). -/

private lemma formal_group_eq {F : Type*} [Field F] (W' : Affine F)
    {x y : F} (h : W'.Equation x y) (hy : y ≠ 0) :
    let z := -x / y
    let w := -1 / y
    w = z ^ 3 + W'.a₁ * z * w + W'.a₂ * z ^ 2 * w + W'.a₃ * w ^ 2 +
      W'.a₄ * z * w ^ 2 + W'.a₆ * w ^ 3 := by
  intro z w
  rw [Affine.equation_iff] at h
  dsimp only [z, w]
  field_simp [hy]
  linear_combination -h

private lemma formal_group_slope_relation {F : Type*} [Field F] (W' : Affine F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : W'.Equation x₁ y₁) (h₂ : W'.Equation x₂ y₂)
    (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂)) :
    let z₁ := -x₁ / y₁
    let w₁ := -1 / y₁
    let z₂ := -x₂ / y₂
    let w₂ := -1 / y₂
    let num := z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + W'.a₁ * w₁ + W'.a₂ * (z₁ + z₂) * w₁ + W'.a₄ * w₁ ^ 2
    let den := 1 - W'.a₁ * z₂ - W'.a₂ * z₂ ^ 2 - W'.a₃ * (w₁ + w₂) -
      W'.a₄ * z₂ * (w₁ + w₂) - W'.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
    den ≠ 0 →
    let α := num / den
    let β := w₁ - α * z₁
    β * W'.slope x₁ x₂ y₁ y₂ = α ∧ α * x₁ - β * y₁ = 1 := by
  intro z₁ w₁ z₂ w₂ num den hden α β
  have h1 := formal_group_eq W' h₁ hy₁
  have h2 := formal_group_eq W' h₂ hy₂
  have hdiff : den * (w₁ - w₂) = num * (z₁ - z₂) := by
    dsimp only [num, den]
    linear_combination h1 - h2
  have hα_x₁ : α * x₁ - β * y₁ = 1 := by
    dsimp only [β, z₁, w₁]
    field_simp [hy₁]
    ring
  refine ⟨?_, hα_x₁⟩
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ ≠ W'.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy12 : y₁ = y₂ := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    subst hy12
    rw [Affine.slope_of_Y_ne rfl hy]
    have hny : y₁ - W'.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.negY] at hny ⊢
    rw [Affine.equation_iff] at h₁
    have hnum_eq : y₁ ^ 2 * num = 3 * x₁ ^ 2 + 2 * W'.a₂ * x₁ + W'.a₄ - W'.a₁ * y₁ := by
      dsimp only [num, z₁, w₁, z₂, w₂]
      field_simp [hy₁]
      ring
    have hden_eq : y₁ ^ 2 * (den * w₁ - num * z₁) = 2 * y₁ + W'.a₁ * x₁ + W'.a₃ := by
      apply mul_left_cancel₀ hy₁
      have h3 : y₁ ^ 3 * (den * w₁ - num * z₁) = y₁ * (2 * y₁ + W'.a₁ * x₁ + W'.a₃) := by
        dsimp only [num, den, z₁, w₁, z₂, w₂]
        field_simp [hy₁]
        linear_combination -3 * h₁
      linear_combination h3
    have hβ_eq : β = (den * w₁ - num * z₁) / den := by
      dsimp only [β, α]
      field_simp [hden]
    have hmul_eq : (den * w₁ - num * z₁) *
        (3 * x₁ ^ 2 + 2 * W'.a₂ * x₁ + W'.a₄ - W'.a₁ * y₁) =
        num * (y₁ - (-y₁ - W'.a₁ * x₁ - W'.a₃)) := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hy₁)
      linear_combination (3 * x₁ ^ 2 + 2 * W'.a₂ * x₁ + W'.a₄ - W'.a₁ * y₁) * hden_eq -
        (2 * y₁ + W'.a₁ * x₁ + W'.a₃) * hnum_eq
    rw [hβ_eq]
    change (den * w₁ - num * z₁) / den *
      ((3 * x₁ ^ 2 + 2 * W'.a₂ * x₁ + W'.a₄ - W'.a₁ * y₁) /
        (y₁ - (-y₁ - W'.a₁ * x₁ - W'.a₃))) = num / den
    rw [div_mul_div_comm, hmul_eq, mul_div_mul_right _ _ hny]
  · have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hα_w : α * (z₁ - z₂) = w₁ - w₂ := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, ← hdiff, mul_div_cancel_left₀ _ hden]
    have hα_x₂ : α * x₂ - β * y₂ = 1 := by
      have hw₂ : w₂ = α * z₂ + β := by
        dsimp only [β]
        linear_combination hα_w
      have h1' : -y₂ * w₂ = 1 := by dsimp only [w₂]; field_simp [hy₂]
      have h2' : -y₂ * z₂ = x₂ := by dsimp only [z₂]; field_simp [hy₂]
      have h3' := congrArg (fun t => -y₂ * t) hw₂
      linear_combination -h3' + h1' - α * h2'
    rw [Affine.slope_of_X_ne hx]
    apply mul_right_cancel₀ hsub
    rw [mul_assoc, div_mul_cancel₀ _ hsub]
    linear_combination -(hα_x₁ - hα_x₂)

/- Main theorem: good points are closed under addition. -/

private lemma good_add
    (v : HeightOneSpectrum (𝓞 ℚ)) (Q : Ideal Obar)
    (ψ : Obar →+* Kfield v) (hψ : RingHom.ker ψ = Q)
    (W : WeierstrassCurve ℚ)
    (D : WeierstrassCurve (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)))
    (ca₁ : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₁ = (a : ℚ) ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (b : _) * D.a₁)
    (ca₂ : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₂ = (a : ℚ) ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (b : _) * D.a₂)
    (ca₃ : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₃ = (a : ℚ) ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (b : _) * D.a₃)
    (ca₄ : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₄ = (a : ℚ) ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (b : _) * D.a₄)
    (ca₆ : ∃ a b : ℤ, ¬ ((primesEquiv v).val : ℤ) ∣ b ∧ (b : ℚ) * W.a₆ = (a : ℚ) ∧
      (a : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = (b : _) * D.a₆)
    (P P' : (W.toAffine.baseChange Qbar).Point)
    (hP : ∀ x y h u w, P = Affine.Point.some x y h → resRel Q ψ x u → resRel Q ψ y w →
      (D.toAffine.baseChange (Kfield v)).Nonsingular u w)
    (hP' : ∀ x y h u w, P' = Affine.Point.some x y h → resRel Q ψ x u → resRel Q ψ y w →
      (D.toAffine.baseChange (Kfield v)).Nonsingular u w) :
    ∀ x₃ y₃ h₃ u₃ w₃, P + P' = Affine.Point.some x₃ y₃ h₃ →
      resRel Q ψ x₃ u₃ → resRel Q ψ y₃ w₃ →
      (D.toAffine.baseChange (Kfield v)).Nonsingular u₃ w₃ := by
  let W' := W.toAffine.baseChange Qbar
  let D' := D.toAffine.baseChange (Kfield v)
  have ha₁ : resRel Q ψ W'.a₁ D'.a₁ := res_of_cres v Q ψ hψ ca₁
  have ha₂ : resRel Q ψ W'.a₂ D'.a₂ := res_of_cres v Q ψ hψ ca₂
  have ha₃ : resRel Q ψ W'.a₃ D'.a₃ := res_of_cres v Q ψ hψ ca₃
  have ha₄ : resRel Q ψ W'.a₄ D'.a₄ := res_of_cres v Q ψ hψ ca₄
  have ha₆ : resRel Q ψ W'.a₆ D'.a₆ := res_of_cres v Q ψ hψ ca₆
  -- Helper for Case 2: one infinite point + one finite good point
  have hcase_inf_fin : ∀ (x₁ y₁ : Qbar) (h₁ : W'.Nonsingular x₁ y₁)
      (x₂ y₂ : Qbar) (h₂ : W'.Nonsingular x₂ y₂)
      (x₃ y₃ : Qbar) (h₃ : W'.Nonsingular x₃ y₃)
      (u₂ w₂ u₃ w₃ : Kfield v),
      Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂ = Affine.Point.some x₃ y₃ h₃ →
      x₁ ≠ 0 → resRel Q ψ x₁⁻¹ 0 →
      resRel Q ψ x₂ u₂ → resRel Q ψ y₂ w₂ → D'.Nonsingular u₂ w₂ →
      resRel Q ψ x₃ u₃ → resRel Q ψ y₃ w₃ →
      D'.Nonsingular u₃ w₃ := by
    intro x₁ y₁ h₁ x₂ y₂ h₂ x₃ y₃ h₃ u₂ w₂ u₃ w₃ hsum hx₁0 hx₁inv hx₂ hy₂ hns₂ hx₃ hy₃
    have hsub : Affine.Point.some x₃ y₃ h₃ + (-Affine.Point.some x₂ y₂ h₂) =
        Affine.Point.some x₁ y₁ h₁ := by
      rw [← hsum, add_neg_cancel_right]
    rw [Affine.Point.neg_some] at hsub
    set y₂' := W'.negY x₂ y₂
    have hy₂' : resRel Q ψ y₂' (D'.negY u₂ w₂) := by
      dsimp only [y₂']
      rw [Affine.negY, Affine.negY]
      exact res_sub hψ (res_sub hψ (res_neg hy₂) (res_mul hψ ha₁ hx₂)) ha₃
    have hxy32 : ¬(x₃ = x₂ ∧ y₃ = W'.negY x₂ y₂') := by
      intro hbad
      rw [Affine.Point.add_of_Y_eq hbad.1 hbad.2] at hsub
      exact Affine.Point.some_ne_zero _ hsub.symm
    rw [Affine.Point.add_some hxy32] at hsub
    simp only [Affine.Point.some.injEq] at hsub
    rcases hsub with ⟨hx₁_eq, _⟩
    set ℓ' := W'.slope x₃ x₂ y₃ y₂'
    have hℓ'_inf : ℓ' ≠ 0 ∧ resRel Q ψ ℓ'⁻¹ 0 := by
      rcases res_or_inv_zero v Q ψ hψ ℓ' with ⟨lam', hlam'⟩ | h
      · exfalso
        have hx₁_res : resRel Q ψ x₁ (D'.addX u₃ u₂ lam') := by
          rw [← hx₁_eq, Affine.addX, Affine.addX]
          exact res_sub hψ (res_sub hψ (res_sub hψ (res_add hψ (res_pow hψ hlam' 2)
            (res_mul hψ ha₁ hlam')) ha₂) hx₃) hx₂
        exact res_not_inv_zero hψ hx₁_res hx₁inv hx₁0
      · exact h
    have hrel := slope_mul_sub_x W' h₃.1 ((Affine.equation_neg x₂ y₂).mpr h₂.1) hxy32
    have hdx : x₃ - x₂ = ℓ'⁻¹ * (y₃ - y₂') := by
      rw [← hrel, inv_mul_cancel_left₀ hℓ'_inf.1]
    have hres_dx1 := res_sub hψ hx₃ hx₂
    have hres_dx2 : resRel Q ψ (x₃ - x₂) 0 := by
      rw [hdx]
      simpa only [zero_mul] using res_mul hψ hℓ'_inf.2 (res_sub hψ hy₃ hy₂')
    have hu32 : u₃ = u₂ := sub_eq_zero.mp (res_unique hψ hres_dx1 hres_dx2)
    have heq₃ : D'.Equation u₃ w₃ :=
      res_equation v Q ψ hψ W D ha₁ ha₂ ha₃ ha₄ ha₆ h₃.1 hx₃ hy₃
    rcases Affine.Y_eq_of_X_eq heq₃ hns₂.1 hu32 with hw32 | hw32
    · rw [hu32, hw32]; exact hns₂
    · rw [hu32, hw32]; exact (Affine.nonsingular_neg u₂ w₂).mpr hns₂
  have hPoint : ∀ Rpt : W'.Point, Rpt = Affine.Point.zero ∨
      ∃ x y h, Rpt = Affine.Point.some x y h := by
    intro Rpt
    cases Rpt with
    | zero => exact Or.inl rfl
    | some x y h => exact Or.inr ⟨x, y, h, rfl⟩
  intro x₃ y₃ h₃ u₃ w₃ hsum hx₃ hy₃
  rcases hPoint P with hPe | ⟨x₁, y₁, h₁, hPe⟩
  · rw [hPe] at hsum
    rw [show Affine.Point.zero = (0 : W'.Point) from rfl, zero_add] at hsum
    exact hP' x₃ y₃ h₃ u₃ w₃ hsum hx₃ hy₃
  · rcases hPoint P' with hP'e | ⟨x₂, y₂, h₂, hP'e⟩
    · rw [hP'e] at hsum
      rw [show Affine.Point.zero = (0 : W'.Point) from rfl, add_zero] at hsum
      exact hP x₃ y₃ h₃ u₃ w₃ hsum hx₃ hy₃
    · rw [hPe, hP'e] at hsum
      rw [hPe] at hP
      rw [hP'e] at hP'
      rcases res_or_inv_zero v Q ψ hψ x₁ with ⟨u₁, hx₁⟩ | ⟨hx₁0, hx₁inv⟩
      · obtain ⟨w₁, hy₁⟩ :=
          res_y_of_res_x v Q ψ hψ W D ha₁ ha₂ ha₃ ha₄ ha₆ h₁.1 hx₁
        have hns₁ : D'.Nonsingular u₁ w₁ := hP x₁ y₁ h₁ u₁ w₁ rfl hx₁ hy₁
        rcases res_or_inv_zero v Q ψ hψ x₂ with ⟨u₂, hx₂⟩ | ⟨hx₂0, hx₂inv⟩
        · -- Case 1: both P and P' have finite reduction
          obtain ⟨w₂, hy₂⟩ :=
            res_y_of_res_x v Q ψ hψ W D ha₁ ha₂ ha₃ ha₄ ha₆ h₂.1 hx₂
          have hns₂ : D'.Nonsingular u₂ w₂ := hP' x₂ y₂ h₂ u₂ w₂ rfl hx₂ hy₂
          have hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂) := by
            intro hbad
            rw [Affine.Point.add_of_Y_eq hbad.1 hbad.2] at hsum
            exact Affine.Point.some_ne_zero _ hsum.symm
          rw [Affine.Point.add_some hxy] at hsum
          simp only [Affine.Point.some.injEq] at hsum
          rcases hsum with ⟨hx₃_eq, hy₃_eq⟩
          set ℓ := W'.slope x₁ x₂ y₁ y₂
          have hℓ_fin : ∃ lam : Kfield v, resRel Q ψ ℓ lam := by
            rcases res_or_inv_zero v Q ψ hψ ℓ with ⟨lam, hlam⟩ | ⟨hℓ0, hℓinv⟩
            · exact ⟨lam, hlam⟩
            · exfalso
              have hdiv : 1 + W'.a₁ * ℓ⁻¹ - W'.a₂ * (ℓ⁻¹) ^ 2 =
                  (x₁ + x₂ + x₃) * (ℓ⁻¹) ^ 2 := by
                have hxadd : ℓ ^ 2 + W'.a₁ * ℓ - W'.a₂ = x₁ + x₂ + x₃ := by
                  rw [← hx₃_eq, Affine.addX]; ring
                field_simp [hℓ0]
                linear_combination hxadd
              have hL : resRel Q ψ (1 + W'.a₁ * ℓ⁻¹ - W'.a₂ * (ℓ⁻¹) ^ 2) 1 := by
                have ht1 := res_mul hψ ha₁ hℓinv
                have ht2 := res_mul hψ ha₂ (res_pow hψ hℓinv 2)
                simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero]
                  using res_sub hψ (res_add hψ (res_one hψ) ht1) ht2
              have hR : resRel Q ψ ((x₁ + x₂ + x₃) * (ℓ⁻¹) ^ 2) 0 := by
                have hs := res_add hψ (res_add hψ hx₁ hx₂) hx₃
                simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero]
                  using res_mul hψ hs (res_pow hψ hℓinv 2)
              rw [hdiv] at hL
              exact one_ne_zero (res_unique hψ hL hR)
          obtain ⟨lam, hlam⟩ := hℓ_fin
          have hid1 : lam * (u₁ - u₂) = w₁ - w₂ := by
            have hL := res_mul hψ hlam (res_sub hψ hx₁ hx₂)
            have hR := res_sub hψ hy₁ hy₂
            rw [slope_mul_sub_x W' h₁.1 h₂.1 hxy] at hL
            exact res_unique hψ hL hR
          have hid2 : lam * (w₁ + w₂ + D'.a₁ * u₂ + D'.a₃) =
              u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2 + D'.a₂ * (u₁ + u₂) + D'.a₄ - D'.a₁ * w₁ := by
            have hL := res_mul hψ hlam (res_add hψ (res_add hψ (res_add hψ hy₁ hy₂)
              (res_mul hψ ha₁ hx₂)) ha₃)
            have hR := res_sub hψ (res_add hψ (res_add hψ (res_add hψ (res_add hψ
              (res_pow hψ hx₁ 2) (res_mul hψ hx₁ hx₂)) (res_pow hψ hx₂ 2))
              (res_mul hψ ha₂ (res_add hψ hx₁ hx₂))) ha₄) (res_mul hψ ha₁ hy₁)
            rw [slope_mul_sum_y W' h₁.1 h₂.1 hxy] at hL
            exact res_unique hψ hL hR
          have huw : ¬(u₁ = u₂ ∧ w₁ = D'.negY u₂ w₂) := by
            rintro ⟨rfl, hneg_w⟩
            rw [sub_self, mul_zero] at hid1
            have hw12 : w₁ = w₂ := sub_eq_zero.mp hid1.symm
            subst hw12
            have hpy : D'.polynomialY.evalEval u₁ w₁ = 0 := by
              rw [Affine.evalEval_polynomialY]
              rw [Affine.negY] at hneg_w
              linear_combination hneg_w
            have hpx : D'.polynomialX.evalEval u₁ w₁ = 0 := by
              rw [Affine.evalEval_polynomialX]
              have hsum0 : w₁ + w₁ + D'.a₁ * u₁ + D'.a₃ = 0 := by
                rw [Affine.negY] at hneg_w
                linear_combination hneg_w
              rw [hsum0, mul_zero] at hid2
              linear_combination hid2
            rcases hns₁.2 with hxne | hyne
            · exact hxne hpx
            · exact hyne hpy
          have hlam_eq : lam = D'.slope u₁ u₂ w₁ w₂ := by
            by_cases hu : u₁ = u₂
            · subst hu
              rw [sub_self, mul_zero] at hid1
              have hw12 : w₁ = w₂ := sub_eq_zero.mp hid1.symm
              subst hw12
              have hwne : w₁ ≠ D'.negY u₁ w₁ := fun h => huw ⟨rfl, h⟩
              rw [Affine.slope_of_Y_ne rfl hwne]
              have hden : w₁ - D'.negY u₁ w₁ ≠ 0 := sub_ne_zero.mpr hwne
              have hsum : w₁ + w₁ + D'.a₁ * u₁ + D'.a₃ = w₁ - D'.negY u₁ w₁ := by
                rw [Affine.negY]; ring
              rw [hsum] at hid2
              apply mul_right_cancel₀ hden
              rw [div_mul_cancel₀ _ hden, hid2]
              ring
            · rw [Affine.slope_of_X_ne hu]
              apply mul_right_cancel₀ (sub_ne_zero.mpr hu)
              rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hu), hid1]
          have hu₃_eq : u₃ = D'.addX u₁ u₂ (D'.slope u₁ u₂ w₁ w₂) := by
            have hres_x₃ : resRel Q ψ x₃ (D'.addX u₁ u₂ lam) := by
              rw [← hx₃_eq, Affine.addX, Affine.addX]
              exact res_sub hψ (res_sub hψ (res_sub hψ (res_add hψ (res_pow hψ hlam 2)
                (res_mul hψ ha₁ hlam)) ha₂) hx₁) hx₂
            rw [← hlam_eq]
            exact res_unique hψ hx₃ hres_x₃
          have hw₃_eq : w₃ = D'.addY u₁ u₂ w₁ (D'.slope u₁ u₂ w₁ w₂) := by
            have hres_y₃ : resRel Q ψ y₃ (D'.addY u₁ u₂ w₁ lam) := by
              have hres_x₃ : resRel Q ψ x₃ (D'.addX u₁ u₂ lam) := by
                rw [← hx₃_eq, Affine.addX, Affine.addX]
                exact res_sub hψ (res_sub hψ (res_sub hψ (res_add hψ (res_pow hψ hlam 2)
                  (res_mul hψ ha₁ hlam)) ha₂) hx₁) hx₂
              rw [← hy₃_eq, Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY,
                Affine.negY, Affine.negY]
              rw [hx₃_eq]
              have hna := res_add hψ (res_mul hψ hlam (res_sub hψ hres_x₃ hx₁)) hy₁
              exact res_sub hψ (res_sub hψ (res_neg hna) (res_mul hψ ha₁ hres_x₃)) ha₃
            rw [← hlam_eq]
            exact res_unique hψ hy₃ hres_y₃
          rw [hu₃_eq, hw₃_eq]
          exact Affine.nonsingular_add hns₁ hns₂ huw
        · -- Case 3: P finite, P' infinite (swap via add_comm)
          rw [add_comm] at hsum
          exact hcase_inf_fin x₂ y₂ h₂ x₁ y₁ h₁ x₃ y₃ h₃ u₁ w₁ u₃ w₃ hsum
            hx₂0 hx₂inv hx₁ hy₁ hns₁ hx₃ hy₃
      · rcases res_or_inv_zero v Q ψ hψ x₂ with ⟨u₂, hx₂⟩ | ⟨hx₂0, hx₂inv⟩
        · -- Case 2: P infinite, P' finite
          obtain ⟨w₂, hy₂⟩ :=
            res_y_of_res_x v Q ψ hψ W D ha₁ ha₂ ha₃ ha₄ ha₆ h₂.1 hx₂
          have hns₂ : D'.Nonsingular u₂ w₂ := hP' x₂ y₂ h₂ u₂ w₂ rfl hx₂ hy₂
          exact hcase_inf_fin x₁ y₁ h₁ x₂ y₂ h₂ x₃ y₃ h₃ u₂ w₂ u₃ w₃ hsum
            hx₁0 hx₁inv hx₂ hy₂ hns₂ hx₃ hy₃
        · -- Case 4: both P and P' infinite -> contradiction via formal group
          exfalso
          obtain ⟨hy₁0, hy₁inv, hxy₁⟩ :=
            res_inv_y_and_div_of_res_inv_x v Q ψ hψ W D ha₁ ha₂ ha₃ ha₄ ha₆ h₁.1 hx₁0 hx₁inv
          obtain ⟨hy₂0, hy₂inv, hxy₂⟩ :=
            res_inv_y_and_div_of_res_inv_x v Q ψ hψ W D ha₁ ha₂ ha₃ ha₄ ha₆ h₂.1 hx₂0 hx₂inv
          have hxy : ¬(x₁ = x₂ ∧ y₁ = W'.negY x₂ y₂) := by
            intro hbad
            rw [Affine.Point.add_of_Y_eq hbad.1 hbad.2] at hsum
            exact Affine.Point.some_ne_zero _ hsum.symm
          rw [Affine.Point.add_some hxy] at hsum
          simp only [Affine.Point.some.injEq] at hsum
          rcases hsum with ⟨hx₃_eq, hy₃_eq⟩
          set z₁ := -x₁ / y₁
          set w₁ := -1 / y₁
          set z₂ := -x₂ / y₂
          set w₂ := -1 / y₂
          have hz₁ : resRel Q ψ z₁ 0 := by
            dsimp only [z₁]
            simpa only [neg_div, neg_zero] using res_neg hxy₁
          have hw₁ : resRel Q ψ w₁ 0 := by
            dsimp only [w₁]
            simpa only [neg_div, one_div, neg_zero] using res_neg hy₁inv
          have hz₂ : resRel Q ψ z₂ 0 := by
            dsimp only [z₂]
            simpa only [neg_div, neg_zero] using res_neg hxy₂
          have hw₂ : resRel Q ψ w₂ 0 := by
            dsimp only [w₂]
            simpa only [neg_div, one_div, neg_zero] using res_neg hy₂inv
          set num := z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + W'.a₁ * w₁ +
            W'.a₂ * (z₁ + z₂) * w₁ + W'.a₄ * w₁ ^ 2
          set den := 1 - W'.a₁ * z₂ - W'.a₂ * z₂ ^ 2 - W'.a₃ * (w₁ + w₂) -
            W'.a₄ * z₂ * (w₁ + w₂) - W'.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
          have hnum : resRel Q ψ num 0 := by
            have ht1 := res_pow hψ hz₁ 2
            have ht2 := res_mul hψ hz₁ hz₂
            have ht3 := res_pow hψ hz₂ 2
            have ht4 := res_mul hψ ha₁ hw₁
            have ht5 := res_mul hψ (res_mul hψ ha₂ (res_add hψ hz₁ hz₂)) hw₁
            have ht6 := res_mul hψ ha₄ (res_pow hψ hw₁ 2)
            simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
              using res_add hψ (res_add hψ (res_add hψ (res_add hψ (res_add hψ ht1 ht2) ht3) ht4) ht5) ht6
          have hden : resRel Q ψ den 1 := by
            have ht1 := res_mul hψ ha₁ hz₂
            have ht2 := res_mul hψ ha₂ (res_pow hψ hz₂ 2)
            have ht3 := res_mul hψ ha₃ (res_add hψ hw₁ hw₂)
            have ht4 := res_mul hψ (res_mul hψ ha₄ hz₂) (res_add hψ hw₁ hw₂)
            have hwsq := res_add hψ (res_add hψ (res_pow hψ hw₁ 2) (res_mul hψ hw₁ hw₂))
              (res_pow hψ hw₂ 2)
            have ht5 := res_mul hψ ha₆ hwsq
            simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, sub_zero]
              using res_sub hψ (res_sub hψ (res_sub hψ (res_sub hψ (res_sub hψ
                (res_one hψ) ht1) ht2) ht3) ht4) ht5
          have hden_ne : den ≠ 0 := by
            intro h0
            rw [h0] at hden
            exact one_ne_zero (res_unique hψ hden (res_zero hψ))
          set α := num / den
          set β := w₁ - α * z₁
          have hα : resRel Q ψ α 0 := by
            simpa only [zero_div] using res_div hψ hnum hden one_ne_zero
          have hβ : resRel Q ψ β 0 := by
            simpa only [mul_zero, sub_zero] using res_sub hψ hw₁ (res_mul hψ hα hz₁)
          obtain ⟨hβℓ, hαx₁⟩ :=
            formal_group_slope_relation W' h₁.1 h₂.1 hy₁0 hy₂0 hxy hden_ne
          have hcomb : α * x₃ + β * (y₃ + W'.a₁ * x₃ + W'.a₃) = 1 := by
            have hy₃' : y₃ + W'.a₁ * x₃ + W'.a₃ = -(W'.slope x₁ x₂ y₁ y₂ * (x₃ - x₁) + y₁) := by
              rw [← hy₃_eq, Affine.addY, Affine.negAddY, Affine.negY, hx₃_eq]
              ring
            rw [hy₃']
            linear_combination -(x₃ - x₁) * hβℓ + hαx₁
          have hres_lhs : resRel Q ψ (α * x₃ + β * (y₃ + W'.a₁ * x₃ + W'.a₃)) 0 := by
            have ht1 := res_mul hψ hα hx₃
            have ht2 := res_mul hψ hβ (res_add hψ (res_add hψ hy₃ (res_mul hψ ha₁ hx₃)) ha₃)
            simpa only [zero_mul, add_zero] using res_add hψ ht1 ht2
          rw [hcomb] at hres_lhs
          exact not_res_one_zero hψ hres_lhs

end CurveReduction

end OMA.HasseWeil_AddGood_Proof

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro v Q ψ hψ E _ R k _ D _ cres W _ _ ca₁ ca₂ ca₃ ca₄ ca₆ res fix good P P' _ _ hP hP'
  exact OMA.HasseWeil_AddGood_Proof.good_add v Q ψ hψ W D ca₁ ca₂ ca₃ ca₄ ca₆ P P' hP hP'
