import OMAStatements.S_mo_331173
import Mathlib

open CategoryTheory OMA.S_mo_331173

namespace Aux331173

section alg
variable {K : Type} [Field K] {p q : ℕ}

lemma eval_eq (v : Fin 3 → K) :
    MvPolynomial.eval v (equation p q K) = v 1 ^ p * v 2 ^ (q - p) - v 0 ^ q := by
  simp [equation]

lemma param_smul (hpq : p < q) (c : K) (a : Fin 2 → K) : param p q (c • a) = c ^ q • param p q a := by
  have h : c ^ q = c ^ (q - p) * c ^ p := by rw [← pow_add]; congr 1; omega
  ext i
  fin_cases i
  · simp [param, mul_pow, h]; ring
  · simp [param, mul_pow]
  · simp [param, mul_pow]

lemma param_ne (hp : 0 < p) (hpq : p < q) {a : Fin 2 → K} (ha : a ≠ 0) : param p q a ≠ 0 := by
  intro h
  apply ha
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [param] at h1 h2
  ext i
  fin_cases i
  · exact h2.1
  · exact h1.1

lemma param_eq (hpq : p < q) (a : Fin 2 → K) :
    MvPolynomial.eval (param p q a) (equation p q K) = 0 := by
  rw [eval_eq]
  simp only [param, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have : a 0 ^ (q * (q - p)) * a 1 ^ (q * p) = (a 0 ^ (q - p) * a 1 ^ p) ^ q := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm q, mul_comm q]
  rw [← this, ← pow_mul, ← pow_mul]; ring

lemma eval_smul' (hpq : p < q) (c : K) (v : Fin 3 → K) :
    MvPolynomial.eval (c • v) (equation p q K) = c ^ q * MvPolynomial.eval v (equation p q K) := by
  have h : c ^ q = c ^ p * c ^ (q - p) := by rw [← pow_add]; congr 1; omega
  rw [eval_eq, eval_eq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [h]; ring

lemma rep_smul {n : ℕ} (v : Fin n → K) (hv : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ (Projectivization.mk K v hv).rep = c • v := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ (Projectivization.rep_nonzero _) hv).1
    (Projectivization.mk_rep (Projectivization.mk K v hv))
  exact ⟨a, a.ne_zero, ha.symm⟩

lemma eval_rep (hpq : p < q) (v : Fin 3 → K) (hv : v ≠ 0) :
    MvPolynomial.eval (Projectivization.mk K v hv).rep (equation p q K) = 0 ↔
      MvPolynomial.eval v (equation p q K) = 0 := by
  obtain ⟨c, hc, h⟩ := rep_smul v hv
  rw [h, eval_smul' hpq]
  simp [hc]

/-- The normalisation map. -/
def nu (p q : ℕ) (hp : 0 < p) (hpq : p < q) : Line K → Curve p q K :=
  Projectivization.lift
    (fun a => ⟨Projectivization.mk K (param p q a.1) (param_ne hp hpq a.2),
      (eval_rep hpq _ _).2 (param_eq hpq _)⟩) (by
    intro a b t h
    apply Subtype.ext
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    exact ⟨t ^ q, by rw [h, param_smul hpq]⟩)

lemma nu_mk (hp : 0 < p) (hpq : p < q) (a : Fin 2 → K) (ha : a ≠ 0) :
    (nu p q hp hpq (Projectivization.mk K a ha)).1 =
      Projectivization.mk K (param p q a) (param_ne hp hpq ha) := rfl

lemma nu_norm (hp : 0 < p) (hpq : p < q) : IsNormalisation (nu (K := K) p q hp hpq) :=
  fun _ ha => ⟨param_ne hp hpq ha, rfl⟩

lemma eq_of_pow (hc : Nat.Coprime p q) (hp : 0 < p) {x y : K} (h1 : x ^ p = y ^ p) (h2 : x ^ q = y ^ q) :
    x = y := by
  by_cases hy : y = 0
  · subst hy
    rw [zero_pow hp.ne'] at h1
    exact pow_eq_zero_iff hp.ne' |>.1 h1
  · have e1 : (x / y) ^ p = 1 := by rw [div_pow, h1, div_self (pow_ne_zero _ hy)]
    have e2 : (x / y) ^ q = 1 := by rw [div_pow, h2, div_self (pow_ne_zero _ hy)]
    have e3 := pow_gcd_eq_one.2 ⟨e1, e2⟩
    rw [hc.gcd_eq_one, pow_one] at e3
    exact (div_eq_one_iff_eq hy).1 e3

lemma exists_pow (hc : Nat.Coprime p q) (hp : 0 < p) (hq : 0 < q) {x y : K} (h : y ^ p = x ^ q) :
    ∃ t : K, t ^ p = x ∧ t ^ q = y := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow hq.ne'] at h
    exact ⟨0, zero_pow hp.ne', by rw [zero_pow hq.ne', (pow_eq_zero_iff hp.ne').1 h]⟩
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [zero_pow hp.ne'] at h
      exact pow_ne_zero _ hx h.symm
    have hb : (p : ℤ) * Nat.gcdA p q + q * Nat.gcdB p q = 1 := by
      have := Nat.gcd_eq_gcd_ab p q
      rw [hc.gcd_eq_one] at this
      exact_mod_cast this.symm
    set m := Nat.gcdA p q
    set n := Nat.gcdB p q
    have h' : y ^ (p : ℤ) = x ^ (q : ℤ) := by exact_mod_cast h
    refine ⟨x ^ m * y ^ n, ?_, ?_⟩
    · rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm n, zpow_mul y, h', ← zpow_mul,
        ← zpow_add₀ hx, mul_comm m, hb, zpow_one]
    · rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm m, zpow_mul x, ← h', ← zpow_mul,
        ← zpow_add₀ hy, mul_comm n, hb, zpow_one]

lemma nu_inj (hc : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q) :
    Function.Injective (nu (K := K) p q hp hpq) := by
  intro A B
  induction A using Projectivization.ind with
  | h a ha =>
  induction B using Projectivization.ind with
  | h b hb =>
  intro h
  have h' := congrArg Subtype.val h
  rw [nu_mk, nu_mk, Projectivization.mk_eq_mk_iff'] at h'
  obtain ⟨c, hcc⟩ := h'
  have hq : q ≠ 0 := by omega
  have hd : q - p ≠ 0 := by omega
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hcc
    exact param_ne hp hpq ha hcc.symm
  have e0 : c * (b 0 ^ (q - p) * b 1 ^ p) = a 0 ^ (q - p) * a 1 ^ p := by
    simpa [param] using congrFun hcc 0
  have e1 : c * b 1 ^ q = a 1 ^ q := by simpa [param] using congrFun hcc 1
  have e2 : c * b 0 ^ q = a 0 ^ q := by simpa [param] using congrFun hcc 2
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
  by_cases h0 : b 0 = 0
  · have ha0 : a 0 = 0 := by
      rw [h0, zero_pow hq, mul_zero] at e2
      exact (pow_eq_zero_iff hq).1 e2.symm
    have hb1 : b 1 ≠ 0 := by
      intro h1; apply hb; ext i; fin_cases i
      · exact h0
      · exact h1
    refine ⟨a 1 / b 1, ?_⟩
    ext i
    fin_cases i
    · simp [h0, ha0]
    · simp [hb1]
  · have ha0 : a 0 ≠ 0 := by
      intro h1
      rw [h1, zero_pow hq] at e2
      exact mul_ne_zero hc0 (pow_ne_zero _ h0) e2
    have key : a 1 / a 0 = b 1 / b 0 := by
      apply eq_of_pow hc hp
      · rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ ha0) (pow_ne_zero _ h0)]
        have hs : ∀ x : K, x ^ q = x ^ (q - p) * x ^ p := by
          intro x; rw [← pow_add]; congr 1; omega
        rw [hs, hs] at e2
        apply mul_left_cancel₀ (mul_ne_zero hc0 (mul_ne_zero (pow_ne_zero (q - p) h0) (pow_ne_zero (q - p) ha0)))
        linear_combination (a 0 ^ (q - p) * a 1 ^ p) * e2 - (a 0 ^ (q - p) * a 0 ^ p) * e0
      · rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ ha0) (pow_ne_zero _ h0), ← e1, ← e2]
        ring
    refine ⟨a 0 / b 0, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · show a 0 / b 0 * b 1 = a 1
      rw [div_eq_div_iff ha0 h0] at key
      field_simp
      linear_combination -key

lemma nu_surj (hc : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q) :
    Function.Surjective (nu (K := K) p q hp hpq) := by
  rintro ⟨P, hP⟩
  induction P using Projectivization.ind with
  | h v hv =>
  rw [eval_rep hpq, eval_eq, sub_eq_zero] at hP
  have hq : 0 < q := by omega
  have hd : q - p ≠ 0 := by omega
  by_cases h2 : v 2 = 0
  · have h0 : v 0 = 0 := by
      rw [h2, zero_pow hd, mul_zero] at hP
      exact (pow_eq_zero_iff hq.ne').1 hP.symm
    refine ⟨Projectivization.mk K ![0, 1] (fun h => one_ne_zero (congrFun h 1)), ?_⟩
    apply Subtype.ext
    rw [nu_mk]
    symm
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    refine ⟨v 1, ?_⟩
    ext i
    fin_cases i
    · simp [param, h0, hd]
    · simp [param]
    · simp [param, h2, hq.ne']
  · have hs : v 2 ^ q = v 2 ^ p * v 2 ^ (q - p) := by rw [← pow_add]; congr 1; omega
    obtain ⟨t, ht1, ht2⟩ := exists_pow (K := K) (x := v 0 / v 2) (y := v 1 / v 2) hc hp hq (by
      rw [div_pow, div_pow, ← hP, hs]
      have := pow_ne_zero p h2
      have := pow_ne_zero (q - p) h2
      field_simp)
    refine ⟨Projectivization.mk K ![1, t] (fun h => one_ne_zero (congrFun h 0)), ?_⟩
    apply Subtype.ext
    rw [nu_mk]
    symm
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    refine ⟨v 2, ?_⟩
    ext i
    fin_cases i
    · simp [param, ht1]; field_simp
    · simp [param, ht2]; field_simp
    · simp [param]

lemma eval_d0 (v : Fin 3 → K) :
    MvPolynomial.eval v (MvPolynomial.pderiv 0 (equation p q K)) = - (q * v 0 ^ (q - 1)) := by
  simp [equation, MvPolynomial.pderiv_X, Pi.single_apply, Derivation.leibniz, Derivation.leibniz_pow]

lemma eval_d1 (v : Fin 3 → K) :
    MvPolynomial.eval v (MvPolynomial.pderiv 1 (equation p q K)) =
      p * v 1 ^ (p - 1) * v 2 ^ (q - p) := by
  simp [equation, MvPolynomial.pderiv_X, Pi.single_apply, Derivation.leibniz, Derivation.leibniz_pow]
  ring

lemma eval_d2 (v : Fin 3 → K) :
    MvPolynomial.eval v (MvPolynomial.pderiv 2 (equation p q K)) =
      ((q - p : ℕ) : K) * v 2 ^ (q - p - 1) * v 1 ^ p := by
  simp [equation, MvPolynomial.pderiv_X, Pi.single_apply, Derivation.leibniz, Derivation.leibniz_pow]
  ring

lemma smooth_iff (hp : 0 < p) (hpq : p < q) : IsSmoothCurve p q K ↔ q = 2 := by
  constructor
  · intro h
    by_contra hq
    have hq3 : 3 ≤ q := by omega
    by_cases hp2 : 2 ≤ p
    · have hv : (![0, 0, 1] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 2)
      obtain ⟨c, hc, hr⟩ := rep_smul _ hv
      refine h ⟨Projectivization.mk K _ hv, ?_⟩ ?_
      · rw [eval_rep hpq, eval_eq]
        simp [hp.ne', show q ≠ 0 by omega]
      · intro i
        show MvPolynomial.eval (Projectivization.mk K _ hv).rep _ = 0
        rw [hr]
        fin_cases i
        · show MvPolynomial.eval _ (MvPolynomial.pderiv 0 _) = 0
          rw [eval_d0]; simp [show q - 1 ≠ 0 by omega]
        · show MvPolynomial.eval _ (MvPolynomial.pderiv 1 _) = 0
          rw [eval_d1]; simp [show p - 1 ≠ 0 by omega]
        · show MvPolynomial.eval _ (MvPolynomial.pderiv 2 _) = 0
          rw [eval_d2]; simp [hp.ne']
    · have hv : (![0, 1, 0] : Fin 3 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
      obtain ⟨c, hc, hr⟩ := rep_smul _ hv
      refine h ⟨Projectivization.mk K _ hv, ?_⟩ ?_
      · rw [eval_rep hpq, eval_eq]
        simp [show q - p ≠ 0 by omega, show q ≠ 0 by omega]
      · intro i
        show MvPolynomial.eval (Projectivization.mk K _ hv).rep _ = 0
        rw [hr]
        fin_cases i
        · show MvPolynomial.eval _ (MvPolynomial.pderiv 0 _) = 0
          rw [eval_d0]; simp [show q - 1 ≠ 0 by omega]
        · show MvPolynomial.eval _ (MvPolynomial.pderiv 1 _) = 0
          rw [eval_d1]; simp [show q - p ≠ 0 by omega]
        · show MvPolynomial.eval _ (MvPolynomial.pderiv 2 _) = 0
          rw [eval_d2]; simp [show q - p - 1 ≠ 0 by omega]
  · rintro rfl
    have hp1 : p = 1 := by omega
    subst hp1
    rintro ⟨P, hP⟩ hs
    have h1 := hs 1
    have h2 := hs 2
    rw [eval_d1] at h1
    rw [eval_d2] at h2
    rw [eval_eq] at hP
    simp at h1 h2
    simp [h1, h2] at hP
    apply P.rep_nonzero
    ext i
    fin_cases i
    · exact hP
    · exact h2
    · exact h1

end alg

section top
variable {p q : ℕ}

lemma param_cont : Continuous (param p q : (Fin 2 → ℂ) → Fin 3 → ℂ) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact ((continuous_apply 0).pow _).mul ((continuous_apply 1).pow _)
  · exact (continuous_apply 1).pow _
  · exact (continuous_apply 0).pow _

lemma mk_cont (n : ℕ) :
    Continuous (fun v : {v : Fin n → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) :=
  continuous_coinduced_rng

lemma nu_cont (hp : 0 < p) (hpq : p < q) : Continuous (nu (K := ℂ) p q hp hpq) := by
  apply continuous_coinduced_dom.2
  apply Continuous.subtype_mk
  exact (mk_cont 3).comp (Continuous.subtype_mk (param_cont.comp continuous_subtype_val)
    (fun a => param_ne hp hpq a.2))

lemma parallel {v w : Fin 3 → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw ↔ ∀ i j, v i * w j = v j * w i := by
  rw [Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨c, rfl⟩ i j
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hw (funext hcon)
    refine ⟨v j / w j, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_eq_iff hj]
    exact h j i

lemma sph_ne (a : Metric.sphere (0 : Fin 2 → ℂ) 1) : a.1 ≠ 0 := by
  intro h
  have := a.2
  rw [h] at this
  simp at this

lemma nu_closed (hp : 0 < p) (hpq : p < q) : IsClosedMap (nu (K := ℂ) p q hp hpq) := by
  intro A hA
  have hcl : IsClosed (((fun v : {v : Fin 3 → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2)) ⁻¹'
      (Subtype.val '' (nu (K := ℂ) p q hp hpq '' A))) := by
    let T : Set ({v : Fin 3 → ℂ // v ≠ 0} × Metric.sphere (0 : Fin 2 → ℂ) 1) :=
      {x | (∀ i j, x.1.1 i * param p q x.2.1 j = x.1.1 j * param p q x.2.1 i) ∧
        Projectivization.mk ℂ x.2.1 (sph_ne x.2) ∈ A}
    have hT : IsClosed T := by
      apply IsClosed.and
      · simp only [Set.setOf_forall]
        refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
        have c1 : ∀ i, Continuous fun x : {v : Fin 3 → ℂ // v ≠ 0} × Metric.sphere (0 : Fin 2 → ℂ) 1 =>
          x.1.1 i := fun i => (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
        have c2 : ∀ i, Continuous fun x : {v : Fin 3 → ℂ // v ≠ 0} × Metric.sphere (0 : Fin 2 → ℂ) 1 =>
          param p q x.2.1 i := fun i => (continuous_apply i).comp
            (param_cont.comp (continuous_subtype_val.comp continuous_snd))
        exact isClosed_eq ((c1 i).mul (c2 j)) ((c1 j).mul (c2 i))
      · exact hA.preimage ((mk_cont 2).comp
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd) (fun x => sph_ne x.2)))
    have himg := isClosedMap_fst_of_compactSpace T hT
    convert himg using 1
    ext v
    constructor
    · rintro ⟨_, ⟨B, hB, rfl⟩, h⟩
      induction B using Projectivization.ind with
      | h b hb =>
      have hn : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
      have hc : ((‖b‖ : ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
      have hs : (‖b‖ : ℂ)⁻¹ • b ∈ Metric.sphere (0 : Fin 2 → ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ hn]
      have he : Projectivization.mk ℂ ((‖b‖ : ℂ)⁻¹ • b) (sph_ne ⟨_, hs⟩) = Projectivization.mk ℂ b hb :=
        (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨_, rfl⟩
      refine ⟨(v, ⟨_, hs⟩), ⟨?_, ?_⟩, rfl⟩
      · apply (parallel v.2 (param_ne hp hpq (sph_ne ⟨_, hs⟩))).1
        rw [← nu_mk hp hpq _ (sph_ne ⟨_, hs⟩), he]
        exact h.symm
      · show Projectivization.mk ℂ _ _ ∈ A
        rw [he]; exact hB
    · rintro ⟨⟨v', a⟩, ⟨h1, h2⟩, rfl⟩
      refine ⟨_, ⟨_, h2, rfl⟩, ?_⟩
      rw [nu_mk]
      exact ((parallel v'.2 (param_ne hp hpq (sph_ne a))).2 h1).symm
  have hcl' : IsClosed (Subtype.val '' (nu (K := ℂ) p q hp hpq '' A)) :=
    isClosed_coinduced.2 hcl
  have := hcl'.preimage (continuous_subtype_val (p := fun P : Projectivization ℂ (Fin 3 → ℂ) =>
    MvPolynomial.eval P.rep (equation p q ℂ) = 0))
  rwa [Set.preimage_image_eq _ Subtype.val_injective] at this

/-- The homeomorphism. -/
noncomputable def nuHomeo (hc : Nat.Coprime p q) (hp : 0 < p) (hpq : p < q) : Line ℂ ≃ₜ Curve p q ℂ :=
  (Equiv.ofBijective _ ⟨nu_inj hc hp hpq, nu_surj hc hp hpq⟩).toHomeomorphOfContinuousClosed
    (nu_cont hp hpq) (nu_closed hp hpq)

end top

end Aux331173

open Aux331173 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_331173.main := by
  refine ⟨fun p q hp hpq hc => ⟨fun K _ => ⟨nu p q hp hpq, nu_norm hp hpq, nu_inj hc hp hpq,
    nu_surj hc hp hpq⟩, fun K _ => smooth_iff hp hpq, ⟨nuHomeo hc hp hpq, nu_norm hp hpq⟩⟩, ?_⟩
  intro D _ H S hS h
  have h1 := h 1 2 (by norm_num) (by norm_num) (by norm_num)
  have h2 := h 2 3 (by norm_num) (by norm_num) (by norm_num)
  have e : Curve 1 2 ℂ ≃ₜ Curve 2 3 ℂ :=
    (nuHomeo (by norm_num) (by norm_num) (by norm_num)).symm.trans
      (nuHomeo (by norm_num) (by norm_num) (by norm_num))
  have i : H.obj (TopCat.of (Curve 1 2 ℂ)) ≅ H.obj (TopCat.of (Curve 2 3 ℂ)) :=
    H.mapIso (TopCat.isoOfHomeo e)
  have s1 : IsSmoothCurve 1 2 ℂ := (smooth_iff (by norm_num) (by norm_num)).2 rfl
  have s2 : ¬ IsSmoothCurve 2 3 ℂ := fun h =>
    absurd ((smooth_iff (by norm_num) (by norm_num)).1 h) (by norm_num)
  exact s2 (h2.2 ((hS _ _ ⟨i⟩).1 (h1.1 s1)))
