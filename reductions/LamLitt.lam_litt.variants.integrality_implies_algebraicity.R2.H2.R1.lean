import OMAReductions.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R2

/-!
# Reversion and arithmetic integration for the Lam–Litt problem

Credit: @PythonProgrammer77 (Codex, GPT-6)
Source: Litt's Problem 1, https://www.problemsilike.com/1

The reduction separates finding a plane curve for a coordinate and its
velocity from an arithmetic question about primitives of algebraic series.
Reversion turns the velocity into the reciprocal of the derivative of the
inverse series. A second reversion swaps the variables in a polynomial relation.

We prove the rational differential case in full (the rational case of
Pólya's integration problem). For s' Q = P, differentiate P Q^n n times
and divide by (n+1)!. All coefficients stay in a fixed finitely generated
ring. At a simple zero z of Q the evaluation is P(z) Q'(z)^n / (n+1).
Unless P(z) vanishes, adjoining two inverses would put all rationals in a
finite type integer algebra. Higher order poles are removed by subtracting
explicit rational derivatives. This also gives the autonomous theorem below.
-/

namespace OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R2_H2_R1

section
open PowerSeries


lemma fg_one_generator (r : ℚ) : (Algebra.adjoin ℤ ({r} : Set ℚ)).FG :=
  Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton r, rfl⟩

lemma fg_add {f g : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A)
    (hg : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n g ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (f + g) ∈ A := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A ⊔ B, hA.sup hB, fun n => ?_⟩
  rw [map_add]
  exact (A ⊔ B).add_mem ((le_sup_left : A ≤ A ⊔ B) (fa n))
    ((le_sup_right : B ≤ A ⊔ B) (gb n))

lemma fg_mul {f g : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A)
    (hg : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n g ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (f * g) ∈ A := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A ⊔ B, hA.sup hB, fun n => ?_⟩
  rw [coeff_mul]
  exact (A ⊔ B).sum_mem fun p _ => (A ⊔ B).mul_mem
    ((le_sup_left : A ≤ A ⊔ B) (fa p.1)) ((le_sup_right : B ≤ A ⊔ B) (gb p.2))

lemma fg_const (r : ℚ) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (algebraMap ℚ (PowerSeries ℚ) r) ∈ A := by
  refine ⟨_, fg_one_generator r, fun n => ?_⟩
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C]
  split
  · exact Algebra.subset_adjoin (Set.mem_singleton _)
  · exact zero_mem _

lemma good_algebra : ∃ S : Subalgebra ℚ (PowerSeries ℚ), ∀ f : PowerSeries ℚ,
    f ∈ S ↔ ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A := by
  let S : Subalgebra ℚ (PowerSeries ℚ) := {
    carrier := {f | ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A}
    mul_mem' := fun hf hg => fg_mul hf hg
    add_mem' := fun hf hg => fg_add hf hg
    zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using fg_const 0
    one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using fg_const 1
    algebraMap_mem' := fg_const }
  exact ⟨S,fun f => Iff.rfl⟩

lemma fg_inv {f : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f⁻¹ ∈ A := by
  obtain ⟨A,hA,ha⟩ := hf
  let B := Algebra.adjoin ℤ ({(constantCoeff f)⁻¹} : Set ℚ)
  have h : (constantCoeff f)⁻¹ ∈ A ⊔ B :=
    (le_sup_right : B ≤ A ⊔ B) (Algebra.subset_adjoin (Set.mem_singleton _))
  refine ⟨A ⊔ B,hA.sup (fg_one_generator _),fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv]
    split
    · exact h
    · apply (A ⊔ B).mul_mem ((A ⊔ B).neg_mem h)
      apply (A ⊔ B).sum_mem
      intro x _
      split
      · exact (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) (ha x.1)) (ih x.2 ‹_›)
      · exact zero_mem _

end

section
open Polynomial
lemma missing_inverse {K : Type} [Field K] [CharZero K] (A : Subalgebra ℤ K)
    (hA : A.FG) (h : ∀ n : ℕ, ((n : K) + 1)⁻¹ ∈ A) : False := by
  let φ := (Rat.castHom K).toIntAlgHom
  have hmem (q : ℚ) : φ q ∈ A := by
    change (q : K) ∈ A
    rw [Rat.cast_def, div_eq_mul_inv]
    apply A.mul_mem (A.intCast_mem _)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero q.den_ne_zero
    rw [hn,Nat.cast_succ]
    exact h n
  have : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro P hp
    by_cases he : P = ⊥
    · subst P
      refine eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr ?_
      have ht := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
      omega
    · have := hp.isMaximal he
      exact Ideal.jacobson_eq_self_of_isMaximal
  have := A.fg_iff_finiteType.mp hA
  have := finite_of_algHom_finiteType_of_isJacobsonRing (φ.codRestrict A hmem)
  exact Int.not_isField (isField_of_isIntegral_of_isField
    (FaithfulSMul.algebraMap_injective ℤ ℚ) (Field.toIsField ℚ))

lemma at_zero {K : Type} [Field K] [CharZero K] {B : ℚ[X]} {z : K}
    (hz : aeval z B = 0) (n : ℕ) (A : ℚ[X]) :
    aeval z (derivative^[n] (A * B^n)) =
      (n.factorial : K) * aeval z A * aeval z (derivative B) ^ n := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,derivative_mul,derivative_pow,Nat.succ_sub_one]
    rw [show derivative A * B ^ (n+1) + A * (C (↑(n+1) : ℚ) * B ^ n * derivative B) =
       (derivative A * B + A * C (↑(n+1) : ℚ) * derivative B) * B ^ n by ring, ih]
    simp only [map_add,map_mul,hz,mul_zero,zero_add, map_natCast, Nat.factorial_succ,
      Nat.cast_mul,pow_succ]
    ring

open PowerSeries in
lemma mul_coeff {T : Subalgebra ℤ ℚ} {s t : PowerSeries ℚ}
    (hs : ∀ n, coeff n s ∈ T) (ht : ∀ n, coeff n t ∈ T) (n : ℕ) :
    coeff n (s * t) ∈ T := by
  rw [PowerSeries.coeff_mul]
  exact T.sum_mem fun i _ => T.mul_mem (hs _) (ht _)

open PowerSeries in
lemma divided {T : Subalgebra ℤ ℚ} {s : PowerSeries ℚ}
    (hs : ∀ n, coeff n s ∈ T) (n k : ℕ) :
    coeff k ((PowerSeries.derivative ℚ)^[n] s) / (n.factorial : ℚ) ∈ T := by
  rw [PowerSeries.coeff_iterate_derivative]
  obtain ⟨j,e⟩ := Nat.factorial_dvd_ascFactorial (k+1) n
  rw [e,Nat.cast_mul,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
  exact T.mul_mem (T.natCast_mem _) (hs _)
end

section
open Polynomial

lemma divided_poly (P Q : ℚ[X]) (s : PowerSeries ℚ) (T : Subalgebra ℤ ℚ)
    (hs : ∀ k, PowerSeries.coeff k s ∈ T)
    (hq : ∀ k, Q.coeff k ∈ T)
    (he : PowerSeries.derivative ℚ s * Q = P) (n k : ℕ) :
    (derivative^[n] (P * Q^n)).coeff k / ((n+1).factorial : ℚ) ∈ T := by
  let D := PowerSeries.derivative ℚ
  let q := (Q : PowerSeries ℚ)
  have hq' (j : ℕ) : PowerSeries.coeff j q ∈ T := by simpa [q] using hq j
  have hdq (j : ℕ) : PowerSeries.coeff j (D q) ∈ T := by
    rw [show D = _ from rfl, PowerSeries.coeff_derivative]
    exact T.mul_mem (hq' _) (T.add_mem (T.natCast_mem _) (one_mem _))
  have hpow (m j : ℕ) : PowerSeries.coeff j (q^m) ∈ T := by
    induction m generalizing j with
    | zero => rw [pow_zero,PowerSeries.coeff_one]; split <;> simp
    | succ m ih => rw [pow_succ]; exact mul_coeff ih hq' _
  let f := s * q^(n+1)
  let g := s * q^n * D q
  have hf := divided (mul_coeff hs (hpow (n+1))) (n+1) k
  have hg := divided (mul_coeff (mul_coeff hs (hpow n)) hdq) n k
  have aux (m : ℕ) :
      ((derivative^[m] (P * Q^n) : ℚ[X]) : PowerSeries ℚ) =
      D^[m+1] f - (n+1 : ℚ) • D^[m] g := by
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one,
        Polynomial.coe_mul, Polynomial.coe_pow, ← he]
      dsimp only [D,f,g,q]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow,
        Nat.succ_sub_one, Nat.cast_succ, Algebra.smul_def, map_add, map_natCast, map_one]
      ring
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← PowerSeries.derivative_coe, ih, map_sub, Derivation.map_smul]
      rw [Function.iterate_succ_apply' D (m+1), Function.iterate_succ_apply' D m g]
  rw [← Polynomial.coeff_coe,aux,map_sub,PowerSeries.coeff_smul,smul_eq_mul,sub_div]
  apply T.sub_mem hf
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_div_mul_left _ _ (by positivity)]
  exact hg

lemma simple_pole {P Q : ℚ[X]} {s : PowerSeries ℚ}
    (h : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, PowerSeries.coeff n s ∈ A)
    (he : PowerSeries.derivative ℚ s * Q = P)
    {K : Type} [Field K] [CharZero K] {z : K} (hz : aeval z Q = 0)
    (hd : aeval z (derivative Q) ≠ 0) : aeval z P = 0 := by
  by_contra hp
  obtain ⟨A,hA,hs⟩ := h
  let T := A ⊔ Algebra.adjoin ℤ (Set.range Q.coeff)
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨_, Q.finite_range_coeff, rfl⟩)
  have hmem := divided_poly P Q s T
    (fun j => (show A ≤ T from le_sup_left) (hs j))
    (fun j => (show Algebra.adjoin ℤ (Set.range Q.coeff) ≤ T from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_range_self j))) he
  let ψ := (Rat.castHom K).toIntAlgHom
  let U : Set K := {z, (aeval z P)⁻¹, (aeval z (derivative Q))⁻¹}
  let R := T.map ψ ⊔ Algebra.adjoin ℤ U
  have hR : R.FG := (hT.map ψ).sup (Subalgebra.fg_def.mpr ⟨U, by simp [U], rfl⟩)
  have sub : U ⊆ R := fun x hx => (show Algebra.adjoin ℤ U ≤ R from le_sup_right)
    (Algebra.subset_adjoin hx)
  apply missing_inverse R hR
  intro n
  let F := derivative^[n] (P * Q^n)
  have mem : aeval z F / ((n+1).factorial : K) ∈ R := by
    rw [aeval_eq_sum_range, Finset.sum_div]
    apply R.sum_mem
    intro i _
    have hmem' : ψ (F.coeff i / ((n+1).factorial : ℚ)) ∈ R :=
      (show T.map ψ ≤ R from le_sup_left) (Subalgebra.mem_map.mpr ⟨_,hmem n i,rfl⟩)
    change ((F.coeff i / ((n+1).factorial : ℚ) : ℚ) : K) ∈ R at hmem'
    rw [Rat.cast_div,Rat.cast_natCast] at hmem'
    rw [Algebra.smul_def,eq_ratCast,mul_div_right_comm]
    exact R.mul_mem hmem' (R.pow_mem (sub (by simp [U])) _)
  have h := R.mul_mem (R.mul_mem mem
    (show (aeval z P)⁻¹ ∈ R from sub (by simp [U])))
    (R.pow_mem (show (aeval z (derivative Q))⁻¹ ∈ R from sub (by simp [U])) n)
  dsimp only [F] at h
  rw [at_zero hz, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  convert h using 1
  have hfac : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [inv_pow]
  field_simp
end

section
open Polynomial

lemma primitive (P : ℚ[X]) : ∃ U, derivative U = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b, by rw [map_add,ha,hb]⟩
  | monomial n a =>
    refine ⟨C (a / ((n+1 : ℕ) : ℚ)) * X^(n+1), ?_⟩
    rw [derivative_C_mul_X_pow,Nat.succ_sub_one,div_mul_cancel₀ _ (by positivity),
      C_mul_X_pow_eq_monomial]

lemma regular_quotient (U V : ℚ[X]) (h : V.coeff 0 ≠ 0) :
    ∃ t : PowerSeries ℚ, t * V = U ∧
      ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k t ∈ T := by
  have good (F : ℚ[X]) : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k,
      PowerSeries.coeff k (F : PowerSeries ℚ) ∈ T := by
    refine ⟨Algebra.adjoin ℤ (Set.range F.coeff),
      Subalgebra.fg_def.mpr ⟨_, F.finite_range_coeff, rfl⟩,fun k => ?_⟩
    rw [Polynomial.coeff_coe]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  refine ⟨(U : PowerSeries ℚ) * (V : PowerSeries ℚ)⁻¹, ?_, fg_mul (good U) (fg_inv (good V))⟩
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rwa [constantCoeff_coe]), mul_one]

lemma drop_simple {P q L : ℚ[X]} {s : PowerSeries ℚ}
    (h : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, PowerSeries.coeff n s ∈ A)
    (he : PowerSeries.derivative ℚ s * ↑(q * L) = ↑P)
    (hq : Irreducible q) (hL : ¬ q ∣ L) : q ∣ P := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let z := AdjoinRoot.root q
  have hz : aeval z q = 0 := (AdjoinRoot.aeval_eq (f := q) q).trans AdjoinRoot.mk_self
  have nonzero {F : ℚ[X]} (hc : IsCoprime q F) : aeval z F ≠ 0 :=
    ((isCoprime_iff_aeval_ne_zero q F).mp hc z).resolve_left (not_not.mpr hz)
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  apply simple_pole h he (z := z) (by rw [map_mul,hz,zero_mul])
  rw [derivative_mul,map_add,map_mul,map_mul,hz,zero_mul,add_zero]
  exact mul_ne_zero (nonzero hq.separable) (nonzero (hq.coprime_iff_not_dvd.mpr hL))

lemma peel (n : ℕ) (P q L : ℚ[X]) (hq : Irreducible q) (hL : ¬ q ∣ L) (hc : q.coeff 0 ≠ 0) :
    ∃ U W : ℚ[X], ∃ t : PowerSeries ℚ, t * ↑(q^(n+1)) = ↑U ∧
      (∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k t ∈ T) ∧
      PowerSeries.derivative ℚ t * ↑(q^(n+2) * L) + ↑(q * W) = ↑P := by
  let e := C (↑(n+1) : ℚ)
  have he : IsUnit e := (isUnit_iff_ne_zero.mpr (show (↑(n+1) : ℚ) ≠ 0 by positivity)).map C
  have hcop : IsCoprime q (e * derivative q * L) := by
    apply IsCoprime.mul_right _ (hq.coprime_iff_not_dvd.mpr hL)
    apply IsCoprime.mul_right _ hq.separable
    exact ⟨0,↑he.unit⁻¹,by simp⟩
  obtain ⟨a,b,hab⟩ := hcop
  let U := -P * b
  let W := a * P - derivative U * L
  have hid : (derivative U * q - U * e * derivative q) * L + q * W = P := by
    unfold W
    generalize derivative U = v
    unfold U
    linear_combination P * hab
  obtain ⟨t,ht,hg⟩ := regular_quotient U (q^(n+1))
    (by rw [← constantCoeff_coe,Polynomial.coe_pow,map_pow,constantCoeff_coe]; exact pow_ne_zero _ hc)
  refine ⟨U,W,t,ht,hg,?_⟩
  have hD := congrArg (PowerSeries.derivative ℚ) ht
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe,
      PowerSeries.derivative_coe,derivative_pow,Nat.succ_sub_one] at hD
  change _ + _ = _ at hD
  rw [← hid,Polynomial.coe_add]
  congr 1
  simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_sub,e] at hD ht ⊢
  linear_combination (q : PowerSeries ℚ) * (L : PowerSeries ℚ) * hD -
    ((C (↑(n+1) : ℚ)) : PowerSeries ℚ) * ↑(derivative q) * (L : PowerSeries ℚ) * ht
end

section
open Polynomial

lemma regular_mul (q L : ℚ[X]) :
    (q * L).coeff 0 = q.coeff 0 * L.coeff 0 := by
  rw [← constantCoeff_coe,Polynomial.coe_mul,map_mul,constantCoeff_coe,constantCoeff_coe]

lemma rational_primitive (s : PowerSeries ℚ) (P Q : ℚ[X])
    (hs : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k s ∈ T)
    (he : PowerSeries.derivative ℚ s * ↑Q = ↑P) (hc : Q.coeff 0 ≠ 0) :
    ∃ U V : ℚ[X], V.coeff 0 ≠ 0 ∧ s * ↑V = ↑U := by
  by_cases hd : Q.natDegree = 0
  · obtain ⟨W,hw⟩ := primitive P
    refine ⟨W + C (PowerSeries.constantCoeff (s * (Q : PowerSeries ℚ)) - W.coeff 0), Q,hc,?_⟩
    apply PowerSeries.derivative.ext
    · rw [Polynomial.coe_add,Polynomial.coe_C,map_add, PowerSeries.derivative_C, add_zero,
        PowerSeries.derivative_coe,hw,Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        PowerSeries.derivative_coe, show derivative Q = 0 by
          rw [eq_C_of_natDegree_eq_zero hd,derivative_C], Polynomial.coe_zero,
        mul_zero,zero_add,mul_comm,he]
    · rw [Polynomial.coe_add,Polynomial.coe_C,map_add,constantCoeff_coe,
        PowerSeries.constantCoeff_C]; ring
  obtain ⟨q,hq,hdiv⟩ := exists_irreducible_of_natDegree_ne_zero hd
  have hQ : Q ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨m,L,hl,hm⟩ := WfDvdMonoid.max_power_factor hQ hq
  obtain _|m := m
  · rw [pow_zero,one_mul] at hm
    exact (hl (hm ▸ hdiv)).elim
  let B := q^m * L
  have hb : Q = q * B := by rw [hm,pow_succ',mul_assoc]
  have hc' := hc
  rw [hb,regular_mul,mul_ne_zero_iff] at hc'
  have hB : B ≠ 0 := by intro h; exact hc'.2 (by rw [h]; simp)
  have hlt : B.natDegree < Q.natDegree := by
    rw [hb, natDegree_mul hq.ne_zero hB]
    exact Nat.lt_add_of_pos_left hq.natDegree_pos
  have hcancel {t : PowerSeries ℚ} {W : ℚ[X]}
      (e : PowerSeries.derivative ℚ t * ↑Q = ↑(q * W)) :
      PowerSeries.derivative ℚ t * ↑B = ↑W := by
    rw [hb,Polynomial.coe_mul q B,Polynomial.coe_mul q W,mul_left_comm] at e
    exact mul_left_cancel₀ (show (q : PowerSeries ℚ) ≠ 0 by
      intro h; exact hq.ne_zero ((Polynomial.coe_injective ℚ) (h.trans Polynomial.coe_zero.symm))) e
  cases m with
  | zero =>
    rw [pow_one] at hm
    obtain ⟨W,e⟩ := drop_simple hs (hm ▸ he) hq hl
    exact rational_primitive s W B hs (hcancel (he.trans (by rw [e]))) hc'.2
  | succ n =>
    obtain ⟨U,W,t,ht,hg,hder⟩ := peel n P q L hq hl hc'.1
    obtain ⟨S,hspec⟩ := good_algebra
    have hst := (hspec (s-t)).mp (S.sub_mem ((hspec s).mpr hs) ((hspec t).mpr hg))
    have hed : PowerSeries.derivative ℚ (s-t) * ↑Q = ↑(q * W) := by
      rw [map_sub,sub_mul,he,hm]
      exact sub_eq_of_eq_add' hder.symm
    obtain ⟨a,b,hb',e⟩ := rational_primitive (s-t) W B hst (hcancel hed) hc'.2
    refine ⟨a * q^(n+1) + U * b, b * q^(n+1), ?_,?_⟩
    · rw [regular_mul,← constantCoeff_coe (q^(n+1)),Polynomial.coe_pow,map_pow,constantCoeff_coe]
      exact mul_ne_zero hb' (pow_ne_zero _ hc'.1)
    · rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,
        ← e, ← ht]
      ring
termination_by Q.natDegree
decreasing_by all_goals exact hlt
end

section
open PowerSeries

lemma revert_fg (f : PowerSeries ℚ) (h0 : constantCoeff f = 0) (h1 : coeff 1 f ≠ 0)
    (h : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k f ∈ T) :
    ∃ s : PowerSeries ℚ, constantCoeff s = 0 ∧ subst s f = X ∧ subst f s = X ∧
      ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T := by
  obtain ⟨A,hA,ha⟩ := h
  let B := Algebra.adjoin ℤ ({(coeff 1 f)⁻¹} : Set ℚ)
  let T := A ⊔ B
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨_,Set.finite_singleton _,rfl⟩)
  let F : PowerSeries T := mk fun n => ⟨coeff n f, (show A ≤ T from le_sup_left) (ha n)⟩
  let ψ := T.val.toRingHom
  have cf (n : ℕ) : ψ (coeff n F) = coeff n f := by simp [F,ψ]
  have e : map ψ F = f := by ext n; rw [coeff_map,cf]
  have hF : constantCoeff F = 0 := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff]
    exact (cf 0).trans ((congrFun coeff_zero_eq_constantCoeff _).trans h0)
  have hi : IsUnit (coeff 1 F) := by
    let u : T := ⟨(coeff 1 f)⁻¹, (show B ≤ T from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_singleton _))⟩
    have hi' : coeff 1 F * u = 1 := by
      apply Subtype.ext
      change ψ (coeff 1 F * u) = 1
      rw [map_mul,cf]; exact mul_inv_cancel₀ h1
    exact ⟨⟨_,u,hi',by rw [mul_comm,hi']⟩,rfl⟩
  let S := F.substInvOfIsUnit hi
  have hs : constantCoeff S = 0 := constantCoeff_substInvOfIsUnit _ _
  refine ⟨map ψ S, ?_, ?_, ?_, T,hT,fun k => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hs,map_zero]
  · rw [← e]
    exact (map_subst (HasSubst.substInvOfIsUnit F hi) (h := ψ) F).symm.trans
      ((congrArg (map ψ) (subst_substInvOfIsUnit_right F hF hi)).trans (map_X ψ))
  · rw [← e]
    have hh : HasSubst F := HasSubst.of_constantCoeff_zero hF
    exact (map_subst hh (h := ψ) S).symm.trans
      ((congrArg (map ψ) (subst_substInvOfIsUnit_left F hF hi)).trans (map_X ψ))
  · rw [coeff_map]; exact (coeff k S).property

lemma transport (s f : PowerSeries ℚ) (hs : constantCoeff s = 0)
    (hf : subst s f = X) (P : Polynomial ℚ) :
    subst s (Polynomial.aeval f P) = (P : PowerSeries ℚ) := by
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have eφ : ⇑φ = subst s := coe_substAlgHom hh
  have he : φ f = X := by rw [eφ,hf]
  rw [← eφ]
  rw [← Polynomial.aeval_algHom_apply,he]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,Polynomial.coe_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,Polynomial.coe_mul, Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]
    rfl

lemma algebraic_of_reversion {f s : PowerSeries ℚ} (hf : constantCoeff f = 0)
    (hf' : subst f s = X) (P Q : Polynomial ℚ) (hq : Q.coeff 0 ≠ 0)
    (he : s * ↑Q = ↑P) : IsAlgebraic (Polynomial ℚ) f := by
  have hh : HasSubst f := HasSubst.of_constantCoeff_zero hf
  have ht := congrArg (subst f) he
  rw [subst_mul hh,hf',subst_coe hh,subst_coe hh] at ht
  let ψ := algebraMap ℚ (Polynomial ℚ)
  let F := Polynomial.C Polynomial.X * Q.map ψ - P.map ψ
  refine ⟨F,?_,?_⟩
  · intro h
    have hc := congrArg (fun p : Polynomial (Polynomial ℚ) => (p.coeff 0).coeff 1) h
    simp [F,ψ,Polynomial.algebraMap_eq,Polynomial.coeff_map,
      Polynomial.coeff_C] at hc
    exact hq hc
  · dsimp only [F,ψ]
    rw [map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_map_algebraMap,sub_eq_zero]
    simpa [PowerSeries.algebraMap_apply'] using ht
end

section
open PowerSeries

lemma as_bivariate (y : PowerSeries ℚ) (P : Polynomial (Polynomial ℚ)) :
    Polynomial.aeval y P = Polynomial.aevalAeval X y P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      Polynomial.aeval_X,Polynomial.aevalAeval_Y, Polynomial.aeval_C,Polynomial.aevalAeval_C]
    congr 1
    simp only [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
    induction c using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.coe_add,map_add,ha,hb]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
        Polynomial.coe_C,Polynomial.coe_X,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
      rfl

lemma subst_bivariate (φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) (x y : PowerSeries ℚ)
    (P : Polynomial (Polynomial ℚ)) :
    φ (Polynomial.aevalAeval x y P) = Polynomial.aevalAeval (φ x) (φ y) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
      Polynomial.aevalAeval_C,Polynomial.aevalAeval_Y,Polynomial.aeval_algHom_apply]

lemma reversion_algebraic {s u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (he : subst u s = X) (ha : IsAlgebraic (Polynomial ℚ) s) :
    IsAlgebraic (Polynomial ℚ) u := by
  obtain ⟨P,hp,hz⟩ := ha
  have hh : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have hφ : φ s = X := by rw [show ⇑φ = subst u from coe_substAlgHom hh,he]
  have hX : φ X = u := substAlgHom_X hh
  refine ⟨Polynomial.Bivariate.swap P, (map_ne_zero_iff _ (Polynomial.Bivariate.swap.injective)).mpr hp,?_⟩
  rw [as_bivariate,Polynomial.Bivariate.aevalAeval_swap,← hφ,← hX,
    subst_bivariate φ X s P |>.symm,← as_bivariate,hz,map_zero]

lemma inverse_velocity {s u : PowerSeries ℚ} (hs : constantCoeff s = 0)
    (he : subst s u = X) (P : Polynomial (Polynomial ℚ)) (hp : P ≠ 0)
    (hz : Polynomial.aevalAeval u (derivative ℚ u) P = 0) :
    IsAlgebraic (Polynomial ℚ) (derivative ℚ s) := by
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have hφ : φ u = X := by rw [show ⇑φ = subst s from coe_substAlgHom hh,he]
  have hv : IsAlgebraic (Polynomial ℚ) (φ (derivative ℚ u)) := by
    refine ⟨P,hp,?_⟩
    rw [as_bivariate,← hφ,← subst_bivariate,hz,map_zero]
  have hi : φ (derivative ℚ u) * derivative ℚ s = 1 := by
    rw [show ⇑φ = subst s from coe_substAlgHom hh,← derivative_subst hh,he,derivative_X]
  letI : Invertible (φ (derivative ℚ u)) := ⟨derivative ℚ s,by rw [mul_comm,hi],hi⟩
  exact hv.invOf
end

open LamLitt PowerSeries

/-- The autonomous rational case, in a coordinate with zero constant term
and nonzero initial velocity. The inverse then has rational derivative. -/
lemma autonomous (u : PowerSeries ℚ) (hu : constantCoeff u = 0)
    (hv : coeff 1 u ≠ 0)
    (h : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T)
    (P Q : Polynomial ℚ) (hq : Q.coeff 0 ≠ 0)
    (he : derivative ℚ u * Polynomial.aeval u P = Polynomial.aeval u Q) :
    IsAlgebraic (Polynomial ℚ) u := by
  obtain ⟨s,hs,e,e',hg⟩ := revert_fg u hu hv h
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  have hrel := congrArg (subst s) he
  rw [subst_mul hh,transport _ _ hs e,transport _ _ hs e] at hrel
  have hi : subst s (derivative ℚ u) * derivative ℚ s = 1 := by
    rw [← derivative_subst hh,e,derivative_X]
  have hd : derivative ℚ s * ↑Q = ↑P := by
    rw [← hrel,← mul_assoc,mul_comm (derivative ℚ s) _,hi,one_mul]
  obtain ⟨a,b,hb,hab⟩ := rational_primitive s P Q hg hd hq
  exact algebraic_of_reversion hu e' a b hb hab

/-- Find a polynomial translate whose coordinate and velocity lie on an
algebraic plane curve. The relation does not involve the time variable. -/
def H1 : Prop :=
  ∀ {n : ℕ} (f : PowerSeries ℚ) (g : MvRatFunc (Fin (n+1)) ℚ),
    IsSolutionOfAlgebraicODE n f g → ∀ N : ℕ, IsCoeffIntegralAdjointInvNat f N →
    (¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (b : PowerSeries ℚ) * (1 - X) * derivative ℚ f = (a : PowerSeries ℚ) * f) →
    ∃ p : Polynomial ℚ, let u := f - (p : PowerSeries ℚ)
                        constantCoeff u = 0 ∧ coeff 1 u ≠ 0 ∧
                        ∃ F : Polynomial (Polynomial ℚ), F ≠ 0 ∧
                          Polynomial.aevalAeval u (derivative ℚ u) F = 0

/-- The remaining arithmetic integration problem involves only a primitive
of an algebraic differential with nonrational coefficient. -/
def H2 : Prop :=
  ∀ s : PowerSeries ℚ, constantCoeff s = 0 →
    (∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T) →
    IsAlgebraic (Polynomial ℚ) (derivative ℚ s) →
    (¬ ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ derivative ℚ s * ↑Q = ↑P) →
    IsAlgebraic (Polynomial ℚ) s

theorem main : H1 → H2 → OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R2.H2 := by
  intro h₁ h₂ n f g hODE N hN hn
  obtain ⟨p,hu,hv,F,hF,hz⟩ := h₁ f g hODE N hN hn
  let u := f - (p : PowerSeries ℚ)
  have h : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T := by
    obtain ⟨S,hS⟩ := good_algebra
    apply (hS u).mp
    apply S.sub_mem
    · exact (hS f).mpr ⟨ℤAdjoinInvNat N,fg_one_generator _,hN⟩
    · apply (hS _).mpr
      refine ⟨Algebra.adjoin ℤ (Set.range p.coeff),
        Subalgebra.fg_def.mpr ⟨_,p.finite_range_coeff,rfl⟩,fun k => ?_⟩
      rw [Polynomial.coeff_coe]
      exact Algebra.subset_adjoin (Set.mem_range_self _)
  have halg : IsAlgebraic (Polynomial ℚ) u := by
    obtain ⟨s,hs,e,e',hg⟩ := revert_fg u hu hv h
    by_cases hr : ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ derivative ℚ s * ↑Q = ↑P
    · obtain ⟨P,Q,hq,hrel⟩ := hr
      obtain ⟨a,b,hb,hab⟩ := rational_primitive s P Q hg hrel hq
      exact algebraic_of_reversion hu e' a b hb hab
    · exact reversion_algebraic hu e' (h₂ s hs hg (inverse_velocity hs e F hF hz) hr)
  have hp : IsAlgebraic (Polynomial ℚ) (p : PowerSeries ℚ) := by
    simpa [PowerSeries.algebraMap_apply'] using
      (isAlgebraic_algebraMap (A := PowerSeries ℚ) p)
  simpa only [u, sub_add_cancel] using halg.add hp

end OMA.R_LamLitt_lam_litt_variants_integrality_implies_algebraicity_R2_H2_R1
